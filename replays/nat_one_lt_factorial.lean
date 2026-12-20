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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 4 5
imp 102 9
all 103
imp 104 9
imp 101 105
all 106
imp 107 105
imp 105 107
imp 109 9
imp 108 110
imp 111 9
all 112"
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
= 59 5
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
* 173 5
s 257
+ 258 1
s 173
* 260 117
s 261
= 259 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 257
= 132 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
imp 256 275
imp 241 276
all 277
all 278
imp 237 89
imp 279 280
imp 281 89
imp 282 89
imp 237 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
+ 51 1
= 292 6
imp 293 89
all 294
imp 295 89
all 296
= 292 17
imp 298 89
all 299
imp 300 89
= 292 5
imp 302 89
all 303
imp 304 89
= 292 69
imp 306 89
all 307
imp 308 89
imp 305 309
imp 301 310
all 311
all 312
* 117 1
= 314 17
imp 315 89
all 316
imp 317 89
= 314 69
imp 319 89
all 320
imp 321 89
imp 318 322
all 323
all 324
all 325
imp 178 113
all 327
all 328
= 25 69
imp 330 89
all 331
imp 332 89
imp 305 333
all 334
all 335
= 8 117
imp 337 89
all 338
imp 339 89
= 59 17
imp 341 89
all 342
imp 343 89
imp 340 344
imp 305 345
all 346
imp 126 89
imp 347 348
imp 349 89
imp 350 89
imp 305 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
s 117
= 7 359
imp 360 89
all 361
imp 362 89
* 359 1
+ 364 5
= 365 17
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 372 89
all 373
imp 374 89
all 375
all 376
* 243 1
+ 378 5
= 379 132
imp 380 89
all 381
imp 382 89
imp 383 89
imp 247 384
imp 385 89
imp 386 256
all 387
all 388
all 389
all 390
imp 256 89
all 392
imp 393 89
all 394
all 395
all 396
imp 305 202
all 398
* 5 5
* 5 400
s 401
= 58 402
imp 403 89
all 404
imp 405 89
imp 305 406
all 407
* 117 17
* 409 59
* 153 70
= 410 411
all 412
all 413
all 414
all 415
= 292 132
imp 417 89
all 418
imp 419 89
= 8 132
imp 421 89
all 422
imp 423 89
v n5
= 59 425
imp 426 89
all 427
imp 428 89
imp 424 429
imp 305 430
all 431
= 25 117
imp 433 89
all 434
imp 435 89
= 7 17
imp 437 89
all 438
imp 439 89
* 173 425
s 441
* 442 5
* 359 425
s 444
* 445 1
s 446
= 443 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 440 454
imp 436 455
imp 432 456
imp 420 457
all 458
all 459
all 460
all 461
s 70
* 5 463
+ 464 1
* 17 465
s 466
s 69
* 468 463
= 467 469
all 470
all 471
all 472
= 59 117
imp 474 89
all 475
imp 476 89
imp 209 477
imp 305 478
all 479
= 7 117
imp 481 89
all 482
imp 483 89
* 6 132
s 485
* 486 1
* 359 132
s 488
* 489 17
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 484 495
all 496
imp 497 89
all 498
imp 499 89
imp 480 500
imp 301 501
all 502
all 503
s 364
+ 409 5
* 505 506
+ 17 507
* 1 506
+ 509 17
* 510 359
+ 511 5
= 508 512
all 513
all 514
all 515
all 516
= 174 489
imp 518 89
all 519
imp 520 89
* 1 489
+ 522 17
= 425 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
* 489 1
= 531 5
imp 532 89
all 533
imp 534 89
+ 425 5
= 536 523
imp 537 89
all 538
imp 539 89
imp 540 89
imp 521 541
imp 542 89
imp 535 543
imp 530 544
all 545
all 546
all 547
all 548
all 549
= 292 117
imp 551 89
all 552
imp 553 89
= 59 132
imp 555 89
all 556
imp 557 89
imp 340 558
imp 305 559
all 560
= 5 523
imp 562 89
all 563
imp 564 89
imp 565 89
imp 521 566
imp 567 89
= 174 425
imp 569 89
all 570
imp 571 89
v n6
* 173 573
s 574
= 7 575
imp 576 89
all 577
imp 578 89
v n7
* 1 575
+ 581 5
= 580 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 579 587
imp 588 89
= 117 582
imp 590 89
all 591
imp 592 89
imp 593 89
imp 579 594
imp 595 89
imp 589 596
imp 572 597
all 598
all 599
imp 600 89
imp 568 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 340 606
imp 561 607
imp 554 608
all 609
all 610
all 611
all 612
imp 256 424
all 614
all 615
all 616
all 617
imp 205 440
all 619
all 620
s 132
+ 622 1
s 425
= 623 624
imp 625 89
all 626
imp 627 89
* 622 5
+ 629 117
= 630 425
* 622 1
+ 632 17
= 633 425
imp 634 209
imp 631 635
imp 628 636
all 637
all 638
all 639
all 640
all 641
all 642
= 174 359
imp 644 89
all 645
imp 646 89
+ 364 17
= 648 132
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
= 365 132
imp 656 89
all 657
imp 658 89
imp 659 89
imp 363 660
imp 661 89
imp 662 109
imp 655 663
all 664
all 665
all 666
all 667
imp 256 386
all 669
all 670
all 671
all 672
= 7 489
imp 674 89
all 675
imp 676 89
+ 522 5
= 425 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 109
imp 530 686
all 687
all 688
all 689
all 690
all 691
= 133 5
imp 693 89
all 694
imp 695 89
* 173 132
s 697
= 7 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 5
= 117 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 589 711
imp 572 712
all 713
all 714
imp 715 89
all 716
imp 717 89
imp 696 718
imp 347 719
imp 305 720
all 721
all 722
all 723
all 724
+ 359 1
s 629
= 726 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 117
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 174 573
imp 741 89
all 742
imp 743 89
* 173 580
s 745
= 7 746
imp 747 89
all 748
imp 749 89
v n8
* 1 746
+ 752 5
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 750 758
imp 759 89
imp 760 256
imp 744 761
all 762
all 763
imp 764 89
imp 740 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
all 775
all 776
* 173 751
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n9
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 589
imp 572 794
all 795
all 796
= 174 117
imp 798 89
all 799
imp 800 89
= 425 704
imp 802 89
all 803
imp 804 89
imp 805 89
imp 702 806
imp 807 89
imp 808 589
imp 801 809
imp 797 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
imp 744 276
all 819
all 820
imp 740 89
imp 821 822
imp 823 89
imp 824 89
imp 237 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
s 573
= 174 834
imp 835 89
all 836
imp 837 89
imp 838 276
all 839
all 840
* 622 117
s 842
+ 843 1
s 622
* 845 5
s 846
= 844 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 842
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
imp 860 89
imp 841 861
imp 862 89
imp 863 89
imp 237 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 833 872
all 873
all 874
imp 833 89
all 876
imp 877 89
all 878
= 70 5
imp 880 89
all 881
imp 882 89
imp 197 113
imp 883 884
all 885
all 886
imp 109 883
all 888
all 889
= 726 224
imp 891 89
all 892
imp 893 89
+ 229 117
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
imp 902 89
imp 279 903
imp 904 89
imp 905 89
imp 237 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
= 1 51
imp 914 915
all 916
= 726 847
imp 918 89
all 919
imp 920 89
+ 852 117
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 89
imp 841 930
imp 931 89
imp 932 89
imp 237 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 174 580
imp 942 89
all 943
imp 944 89
imp 945 276
all 946
all 947
* 624 5
s 949
= 726 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 117
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 948 964
imp 965 89
imp 966 89
imp 237 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
* 173 1
= 5 976
imp 977 89
imp 975 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 941 983
all 984
all 985
= 623 950
imp 987 89
all 988
imp 989 89
+ 955 132
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 998 89
imp 948 999
imp 1000 89
imp 1001 89
imp 237 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 975 109
imp 1010 1011
all 1012
all 1013
all 1014
+ 751 573
= 174 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 276
all 1021
all 1022
+ 573 132
s 1024
* 1025 5
s 1026
= 726 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 117
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 237 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
= 314 5
imp 1053 89
all 1054
imp 1055 89
imp 1052 1056
all 1057
all 1058
imp 833 1059
all 1060
all 1061
= 174 751
imp 1063 89
all 1064
imp 1065 89
imp 1066 276
all 1067
all 1068
* 834 5
s 1070
= 623 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 132
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
imp 1084 89
imp 1069 1085
imp 1086 89
imp 1087 89
imp 237 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 975 883
imp 1096 1097
all 1098
all 1099
imp 113 1100
all 1101
all 1102
imp 833 305
all 1104
all 1105
imp 975 113
imp 1096 1107
all 1108
all 1109
imp 113 1110
all 1111
all 1112
imp 191 89
imp 1114 209
all 1115
all 1116
= 174 51
imp 1118 89
all 1119
imp 1120 89
imp 1121 276
all 1122
all 1123
* 221 5
s 1125
= 222 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 51
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1124 1140
imp 1141 89
imp 1142 89
imp 237 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
= 623 117
imp 1152 89
all 1153
imp 1154 89
s 151
+ 1156 1
= 1157 153
imp 1158 89
all 1159
imp 1160 89
imp 113 1161
imp 301 1162
imp 1155 1163
all 1164
all 1165
all 1166
all 1167
= 726 1071
imp 1169 89
all 1170
imp 1171 89
+ 1076 117
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 1180 89
imp 1069 1181
imp 1182 89
imp 1183 89
imp 237 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 191
imp 1010 1193
all 1194
all 1195
imp 440 1196
imp 305 1197
all 1198
all 1199
= 222 5
imp 1201 89
all 1202
imp 1203 89
imp 833 1204
all 1205
imp 1204 1206
imp 1206 1204
hyp
spec 878 1 1209
= 222 51
imp 1211 89
all 1212
imp 1213 89
spec 186 51 1209
= 8 51
imp 1216 89
all 1217
imp 1218 89
= 222 17
imp 1220 89
all 1221
imp 1222 89
imp 113 1204
imp 1223 1224
all 1225
spec 130 221 1209
spec 1226 1 1227
spec 1225 51 1228
imp 975 1204
spec 1230 1 1209
mp 833 1231 1209
mp 1204 1229 1232
= 726 1126
imp 1234 89
all 1235
imp 1236 89
+ 1131 117
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 89
imp 1124 1246
imp 1247 89
imp 1248 89
imp 237 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 113
imp 1010 1258
imp 1096 1258
all 1260
= 25 51
imp 1262 89
all 1263
imp 1264 89
= 174 784
imp 1266 89
all 1267
imp 1268 89
imp 1269 276
all 1270
all 1271
s 580
* 1273 5
s 1274
= 623 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 132
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
imp 1288 89
imp 1272 1289
imp 1290 89
imp 1291 89
imp 237 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1107
all 1301
all 1302
imp 126 1303
spec 1112 5 1209
spec 1304 51 1305
imp 1223 89
imp 1204 89
imp 1308 1219
spec 1116 51 1209
spec 1309 5 1310
mp 1307 1311 1209
mp 1265 1306 1312
spec 1261 1 1313
spec 1259 51 1314
mp 833 1315 1209
mp 1151 1316 1209
mp 1219 1233 1317
mp 1214 1215 1318
mp 89 1209 1319
intro 1320
gen 1321
mp 877 1210 1322
intro 1323
dne 1324
intro 1325
dne 1326
intro 1327
mp 1208 1209 1328
imp 1151 1230
= 623 1126
imp 1331 89
all 1332
imp 1333 89
+ 1131 132
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1124 1343
imp 1344 89
imp 1345 89
imp 237 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 1193
all 1355
= 292 51
imp 1357 89
all 1358
imp 1359 89
= 726 1275
imp 1361 89
all 1362
imp 1363 89
+ 1280 117
= 17 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 89
imp 1272 1373
imp 1374 89
imp 1375 89
imp 237 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 191
imp 1010 1385
all 1386
all 1387
imp 484 1388
imp 305 1389
spec 1199 5 1209
spec 1390 51 1391
spec 296 0 1209
mp 1360 1392 1393
mp 1223 1394 1209
spec 1356 51 1395
spec 1330 1 1396
mp 1151 1397 1209
mp 833 1398 1209
intro 1399
gen 1400
intro 1401
mp 1207 1329 1402
intro 1403
gen 1404
intro 1405
* 359 17
+ 1407 1
= 1408 5
imp 1409 89
all 1410
imp 1411 89
= 174 1407
imp 1413 89
all 1414
imp 1415 89
= 726 842
imp 1417 89
all 1418
imp 1419 89
+ 842 1
= 1421 5
imp 1422 89
all 1423
imp 1424 89
= 726 5
imp 1426 89
all 1427
imp 1428 89
imp 1425 1429
imp 1420 1430
= 623 17
imp 1432 89
all 1433
imp 1434 89
= 623 5
imp 1436 89
all 1437
imp 1438 89
imp 113 1439
imp 1435 1440
all 1441
spec 130 6 1209
spec 1442 257 1443
spec 1431 1 1444
= 7 842
imp 1446 89
all 1447
imp 1448 89
spec 56 5 1209
= 25 17
imp 1451 89
all 1452
imp 1453 89
= 222 359
imp 1455 89
all 1456
imp 1457 89
= 222 622
imp 1459 89
all 1460
imp 1461 89
* 51 117
s 1463
+ 1464 1
= 1465 629
imp 1466 89
all 1467
imp 1468 89
imp 126 1469
imp 554 1470
imp 1462 1471
= 222 624
imp 1473 89
all 1474
imp 1475 89
* 51 17
s 1477
+ 1478 1
= 1479 949
imp 1480 89
all 1481
imp 1482 89
imp 113 1483
imp 301 1484
imp 1476 1485
all 1486
= 222 117
imp 1488 89
all 1489
imp 1490 89
= 1479 153
imp 1492 89
all 1493
imp 1494 89
imp 113 1495
imp 301 1496
imp 1491 1497
all 1498
all 1499
spec 1167 51 1209
spec 1500 173 1501
spec 1487 5 1502
spec 1472 5 1503
= 222 6
imp 1505 89
all 1506
imp 1507 89
imp 305 1508
spec 180 51 1209
spec 1509 17 1510
mp 554 1511 1209
mp 1458 1504 1512
imp 1192 305
spec 1105 17 1209
spec 1514 5 1515
mp 1010 1516 1209
mp 301 1513 1517
spec 97 5 1209
mp 1454 1518 1519
subst 1449 223 5 1450 1520
mp 1416 1445 1521
= 174 1273
imp 1523 89
all 1524
imp 1525 89
imp 1526 276
all 1527
all 1528
* 624 132
s 1530
+ 1531 1
s 624
* 1533 5
s 1534
= 1532 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 1530
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1529 1549
imp 1550 89
imp 1551 89
imp 237 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
s 751
= 174 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 276
all 1566
all 1567
* 834 425
s 1569
+ 1570 1
s 834
* 1572 5
s 1573
= 1571 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 1569
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1587 89
imp 1568 1588
imp 1589 89
imp 1590 89
imp 237 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1384 1425
imp 1599 1600
s 784
= 174 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 276
all 1607
all 1608
s 1273
* 1610 5
s 1611
= 623 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 132
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
imp 1625 89
imp 1609 1626
imp 1627 89
imp 1628 89
imp 237 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
v n10
= 174 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 276
all 1643
all 1644
* 1561 5
s 1646
= 726 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 117
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 237 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 113
imp 1637 1673
all 1674
= 726 132
imp 1676 89
all 1677
imp 1678 89
s 1638
= 174 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 276
all 1685
all 1686
s 1561
* 1688 5
s 1689
= 623 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 132
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1687 1704
imp 1705 89
imp 1706 89
imp 237 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 1107
all 1716
all 1717
imp 1439 1718
spec 1112 173 1209
spec 1719 117 1720
mp 1679 1721 1209
spec 1675 257 1722
spec 1601 1 1723
* 834 117
s 1725
+ 1726 1
= 1727 1574
imp 1728 89
all 1729
imp 1730 89
+ 1579 1725
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1568 1740
imp 1741 89
imp 1742 89
imp 237 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1192 1751
spec 874 17 1209
spec 1752 5 1753
mp 1010 1754 1209
mp 1560 1724 1755
mp 1192 1756 1209
mp 1412 1522 1757
intro 1758
intro 1759
gen 1760
gen 1761
intro 1762
intro 1763
gen 1764
gen 1765
mp 1200 1406 1766
intro 1767
* 622 17
+ 1769 1
= 1770 153
imp 1771 89
all 1772
imp 1773 89
= 1157 1769
imp 1775 89
all 1776
imp 1777 89
* 425 117
s 1779
+ 1780 1
* 624 117
= 1781 1782
imp 1783 89
all 1784
imp 1785 89
+ 1782 1
= 1787 5
imp 1788 89
all 1789
imp 1790 89
= 1781 5
imp 1792 89
all 1793
imp 1794 89
imp 1791 1795
imp 1786 1796
* 573 132
s 1798
+ 1799 1
= 1800 17
imp 1801 89
all 1802
imp 1803 89
= 1800 5
imp 1805 89
all 1806
imp 1807 89
imp 113 1808
imp 1804 1809
all 1810
* 359 5
s 153
spec 130 1813 1209
spec 1811 1812 1814
spec 1797 70 1815
+ 151 51
+ 1817 1
= 1818 1769
imp 1819 89
all 1820
imp 1821 89
= 1157 1817
imp 1823 89
all 1824
imp 1825 89
+ 1779 51
= 1781 1827
imp 1828 89
all 1829
imp 1830 89
+ 1827 1
= 1832 5
imp 1833 89
all 1834
imp 1835 89
imp 1836 1795
imp 1831 1837
+ 153 51
spec 1811 1839 1814
spec 1838 1812 1840
= 1813 1839
= 1156 1
imp 1843 1795
spec 115 1813 1209
spec 1844 1839 1845
* 5 117
+ 51 1847
= 1 1817
= 1817 1
+ 1847 51
* 17 132
+ 1852 1
+ 1 1852
= 1853 1854
spec 15 1847 1209
spec 1855 51 1856
+ 1 51
= 1817 1858
* 132 1
* 1 132
= 1860 1861
spec 66 117 1209
spec 1862 5 1863
refl 1839
law 1865
subst 1859 153 1847 1864 1866
subst 1850 1851 1848 1857 1867
subst 1849 1839 1848 1868 1866
s 1847
+ 1852 51
= 1 1871
= 1871 1
+ 1847 0
s 1874
+ 1852 0
s 1876
= 1877 198
add0 1847
law 1879
refl 1875
law 1881
subst 1878 1874 1847 1880 1882
addS 1847 0
law 1884
subst 1873 1875 1870 1883 1885
refl 1851
law 1887
subst 1872 1851 1870 1886 1888
= 1156 198
refl 1813
law 1891
subst 1890 153 1847 1864 1892
subst 1843 1870 1851 1889 1893
subst 1843 1851 1848 1857 1894
subst 1843 1848 1839 1869 1895
mp 1842 1846 1896
mp 1826 1841 1897
+ 151 17
+ 1899 1
= 1900 1769
imp 1901 89
all 1902
imp 1903 89
= 1818 1899
imp 1905 89
all 1906
imp 1907 89
+ 1779 117
= 1832 1909
imp 1910 89
all 1911
imp 1912 89
+ 1909 1
= 1914 5
imp 1915 89
all 1916
imp 1917 89
imp 1918 1836
imp 1913 1919
+ 1798 51
+ 1921 1
= 1922 17
imp 1923 89
all 1924
imp 1925 89
= 1922 5
imp 1927 89
all 1928
imp 1929 89
imp 113 1930
imp 1926 1931
all 1932
+ 153 5
spec 130 1839 1209
spec 1933 1934 1935
spec 1920 1812 1936
= 152 151
imp 1938 89
all 1939
imp 1940 89
+ 1779 1
= 1942 1779
imp 1943 89
all 1944
imp 1945 89
+ 1779 5
= 1832 1947
imp 1948 89
all 1949
imp 1950 89
imp 305 1951
imp 1946 1952
+ 1798 1
= 1954 1798
imp 1955 89
all 1956
imp 1957 89
+ 1798 17
+ 1959 1
+ 1798 5
= 1960 1961
imp 1962 89
all 1963
imp 1964 89
imp 113 1965
imp 1958 1966
all 1967
* 580 425
+ 1969 1
= 1970 117
imp 1971 89
all 1972
imp 1973 89
+ 1969 17
+ 1975 1
= 1976 140
imp 1977 89
all 1978
imp 1979 89
imp 113 1980
imp 1974 1981
all 1982
all 1983
spec 149 153 1209
spec 1984 153 1985
spec 1968 51 1986
spec 1953 5 1987
spec 97 153 1209
mp 1941 1988 1989
mp 301 1990 1209
mp 1908 1937 1991
= 1934 1812
= 1899 1
imp 1994 1918
spec 115 1934 1209
spec 1995 1812 1996
+ 5 1847
= 1 1769
= 1769 1
+ 51 117
* 2001 5
+ 51 132
* 2003 17
= 2004 1
+ 223 153
+ 1477 151
= 2007 1
+ 5 153
+ 17 151
= 2010 25
refl 2009
law 2012
subst 2011 153 1847 1864 2013
+ 1 151
= 2007 2015
refl 2006
law 2017
subst 2016 223 5 1450 2018
subst 2008 2009 1998 2014 2019
* 2003 1
+ 55 1860
= 2021 2022
+ 51 5
* 2024 1
+ 55 59
= 2025 2026
all 2027
spec 80 51 1209
spec 2028 117 2029
spec 2023 5 2030
subst 2005 2006 1998 2020 2031
* 1 17
= 1769 2033
= 622 1
+ 117 51
+ 1 132
= 133 2037
spec 15 117 1209
spec 2038 51 2039
+ 132 51
= 1 2041
= 2041 1
+ 117 0
s 2044
+ 132 0
s 2046
= 2047 198
add0 117
law 2049
refl 2045
law 2051
subst 2048 2044 117 2050 2052
addS 117 0
law 2054
subst 2043 2045 359 2053 2055
refl 2036
law 2057
subst 2042 2036 359 2056 2058
subst 2035 2036 2001 2040 2059
refl 1812
law 2061
subst 2034 359 2001 2060 2062
subst 2000 2002 1998 2032 2063
subst 1999 1812 1998 2064 2062
+ 1847 5
spec 1855 5 1856
= 1899 42
refl 1934
law 2069
subst 2068 153 1847 1864 2070
subst 1994 2066 1998 2067 2071
subst 1994 1998 1812 2065 2072
mp 1993 1997 2073
mp 1904 1992 2074
mp 1822 1898 2075
mp 1778 1816 2076
+ 624 1
= 2078 132
imp 2079 89
all 2080
imp 2081 89
* 132 5
= 1787 2083
imp 2084 89
all 2085
imp 2086 89
imp 126 2087
imp 2082 2088
+ 834 1
= 2090 425
imp 2091 89
all 2092
imp 2093 89
* 834 17
+ 2095 1
* 425 5
= 2096 2097
imp 2098 89
all 2099
imp 2100 89
imp 113 2101
imp 2094 2102
all 2103
+ 1273 1
= 2105 117
imp 2106 89
all 2107
imp 2108 89
* 1273 17
+ 2110 1
= 2111 153
imp 2112 89
all 2113
imp 2114 89
imp 113 2115
imp 2109 2116
all 2117
all 2118
spec 162 359 1209
spec 2119 17 2120
spec 2104 5 2121
spec 2089 1 2122
mp 1155 2123 1209
mp 113 2124 1209
mp 1774 2077 2125
intro 2126
intro 2127
intro 2128
gen 2129
gen 2130
gen 2131
gen 2132
mp 1168 1768 2133
intro 2134
* 51 51
spec 56 51 1209
= 1465 1126
imp 2138 89
all 2139
imp 2140 89
+ 1131 1463
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 2149 89
imp 1124 2150
imp 2151 89
imp 2152 89
imp 237 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 914 2161
spec 874 0 1209
spec 2162 51 2163
mp 291 2164 1209
subst 1257 2136 51 2137 2165
mp 1151 2135 2166
intro 2167
imp 209 89
spec 620 1 1209
spec 619 5 2170
mp 2169 2171 1209
mp 191 1209 2172
intro 2173
dne 2174
intro 2175
gen 2176
gen 2177
mp 1117 2168 2178
intro 2179
imp 197 126
imp 1056 2181
spec 886 5 1209
spec 2182 1 2183
= 2078 1275
imp 2185 89
all 2186
imp 2187 89
+ 1280 425
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 89
imp 1272 2197
imp 2198 89
imp 2199 89
imp 237 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1192 1056
imp 2208 2209
= 623 1647
imp 2211 89
all 2212
imp 2213 89
+ 1652 132
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 1645 2223
imp 2224 89
imp 2225 89
imp 237 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 1384 883
imp 2234 2235
all 2236
+ 425 1
= 2238 5
imp 2239 89
all 2240
imp 2241 89
v n11
= 174 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 276
all 2248
all 2249
* 1602 5
s 2251
= 623 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 132
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2250 2266
imp 2267 89
imp 2268 89
imp 237 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 1097
all 2278
all 2279
imp 2242 2280
spec 1102 117 1209
spec 2281 17 2282
mp 137 2283 1209
spec 2237 5 2284
spec 2210 1 2285
mp 1096 2286 1209
mp 975 2287 1209
mp 883 2184 2288
= 0 1
imp 2290 89
imp 305 2291
spec 194 0 1209
spec 2292 1 2293
spec 1514 1 1515
mp 975 2295 1209
mp 305 2294 2296
= 1 5
refl 1
law 2299
subst 2298 1 0 1209 2300
mp 2290 2297 2301
intro 2302
mp 197 2289 2303
intro 2304
intro 2305
gen 2306
gen 2307
intro 2308
gen 2309
gen 2310
mp 1113 2180 2311
intro 2312
imp 941 305
all 2314
imp 1105 2315
all 2316
imp 914 305
all 2318
ind 1105
spec 916 1 1209
mp 914 2321 1209
subst 2298 1 51 2322 2300
subst 305 51 1 2323 1393
intro 2324
gen 2325
mp 2319 2320 2326
= 726 1535
imp 2328 89
all 2329
imp 2330 89
+ 1540 117
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
imp 1529 2340
imp 2341 89
imp 2342 89
imp 237 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 5 364
imp 2352 89
imp 1192 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2351 2358
spec 985 5 1209
spec 2359 1 2360
mp 941 2361 1209
= 1 17
refl 5
law 2364
subst 2363 5 976 1209 2365
= 292 359
imp 2367 89
all 2368
imp 2369 89
= 292 622
imp 2371 89
all 2372
imp 2373 89
= 292 629
imp 2375 89
all 2376
imp 2377 89
imp 305 2378
imp 2374 2379
spec 312 173 1209
spec 2380 1 2381
spec 296 17 1209
mp 2370 2382 2383
spec 1514 1 1209
mp 975 2385 1209
mp 305 2384 2386
subst 305 976 5 2366 2387
intro 2388
mp 977 1209 1209
intro 2390
intro 2391
mp 979 1209 2392
intro 2393
dne 2394
mp 977 2389 2395
intro 2396
mp 975 1209 1209
intro 2398
intro 2399
mp 979 1209 2400
intro 2401
dne 2402
mp 975 2397 2403
intro 2404
mp 980 2405 1209
mp 301 1209 2406
intro 2407
gen 2408
mp 982 2362 2409
intro 2410
dne 2411
intro 2412
gen 2413
intro 2414
gen 2415
mp 2317 2327 2416
mp 1106 2313 2417
intro 2418
+ 784 425
= 174 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 276
all 2425
all 2426
+ 580 117
s 2428
* 2429 5
s 2430
= 623 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 132
= 17 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
imp 2427 2445
imp 2446 89
imp 2447 89
imp 237 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
+ 1638 573
= 174 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 276
all 2462
all 2463
+ 751 132
s 2465
* 2466 5
s 2467
= 726 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 117
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2464 2482
imp 2483 89
imp 2484 89
imp 237 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
= 1860 5
imp 2494 89
all 2495
imp 2496 89
imp 2493 2497
+ 2243 573
= 174 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 276
all 2504
all 2505
+ 784 132
s 2507
* 2508 5
s 2509
= 726 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 117
= 17 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 89
imp 2506 2524
imp 2525 89
imp 2526 89
imp 237 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
* 425 1
= 2536 5
imp 2537 89
all 2538
imp 2539 89
imp 2535 2540
all 2541
v n12
+ 2543 573
= 174 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 276
all 2549
all 2550
+ 1638 132
s 2552
* 2553 5
s 2554
= 726 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 117
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
imp 2551 2569
imp 2570 89
imp 2571 89
imp 237 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 1056
all 2581
all 2582
imp 1672 2583
spec 1061 132 1209
spec 2584 17 2585
mp 2208 2586 1209
spec 2542 1 2587
spec 2498 5 2588
imp 572 276
all 2590
all 2591
s 1812
= 2078 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 425
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2592 2607
imp 2608 89
imp 2609 89
imp 237 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 1 536
refl 133
law 2620
subst 2619 133 117 1209 2621
subst 2618 117 133 2622 1209
mp 2456 2589 2623
mp 318 1209 2624
intro 2625
gen 2626
mp 136 1209 2627
intro 2628
dne 2629
intro 2630
intro 2631
gen 2632
gen 2633
intro 2634
gen 2635
gen 2636
mp 1103 2419 2637
intro 2638
+ 751 834
= 174 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 276
all 2645
all 2646
+ 573 622
s 2648
* 2649 5
s 2650
= 726 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 117
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
imp 2647 2665
imp 2666 89
imp 2667 89
imp 237 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 1056
all 2677
imp 1058 2678
all 2679
+ 580 0
= 174 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 276
all 2686
all 2687
+ 425 0
s 2689
* 2690 5
s 2691
= 726 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 117
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2688 2706
imp 2707 89
imp 2708 89
imp 237 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 883
all 2718
ind 1058
= 17 1
imp 2721 1056
spec 889 5 1209
spec 2722 1 2723
= 2078 1071
imp 2725 89
all 2726
imp 2727 89
+ 1076 425
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 2736 89
imp 1069 2737
imp 2738 89
imp 2739 89
imp 237 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 1192 2721
imp 2748 2749
imp 1384 109
imp 1300 2751
all 2752
spec 1014 17 1209
spec 2753 5 2754
spec 2750 1 2755
mp 1010 2756 1209
= 623 2593
imp 2758 89
all 2759
imp 2760 89
+ 2598 132
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 2592 2770
imp 2771 89
imp 2772 89
imp 237 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
+ 17 0
add0 17
law 2783
subst 2781 2782 17 2784 1209
mp 975 2757 2785
mp 109 2724 2786
intro 2787
gen 2788
mp 2719 2720 2789
+ 784 580
= 174 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 276
all 2796
all 2797
+ 580 425
s 2799
* 2800 5
s 2801
= 726 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 117
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
imp 2815 89
imp 2798 2816
imp 2817 89
imp 2818 89
imp 237 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
s 138
* 2828 1
= 5 2829
imp 2830 89
imp 2827 2831
imp 2832 89
imp 2833 89
all 2834
s 1016
= 174 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 276
all 2841
all 2842
s 1025
* 2844 5
s 2845
= 726 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 117
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2843 2860
imp 2861 89
imp 2862 89
imp 237 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
s 2791
= 174 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 276
all 2877
all 2878
s 2800
* 2880 5
s 2881
= 726 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 117
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2879 2896
imp 2897 89
imp 2898 89
imp 237 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
+ 1638 751
= 174 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 276
all 2913
all 2914
* 2836 5
s 2916
= 726 2917
imp 2918 89
all 2919
imp 2920 89
* 1 2917
+ 2922 117
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2930 89
imp 2915 2931
imp 2932 89
imp 2933 89
imp 237 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
+ 425 117
s 2943
* 2944 1
= 5 2945
imp 2946 89
imp 2942 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2907 2952
spec 985 140 1209
spec 2953 1 2954
+ 117 6
s 140
+ 132 173
= 2958 1
+ 5 117
+ 51 2960
= 1 2828
= 2828 1
+ 2960 51
+ 17 132
+ 2965 51
= 2966 1
+ 5 2001
+ 17 292
+ 51 25
= 2969 2970
+ 117 8
+ 5 118
= 2972 2973
all 2974
spec 34 5 1209
spec 2975 51 2976
spec 2971 117 2977
+ 5 2036
+ 17 2041
= 2980 25
refl 2979
law 2982
subst 2981 2036 2001 2040 2983
+ 2965 1
+ 17 133
= 2985 2986
= 164 2972
all 2988
spec 23 5 1209
spec 2989 117 2990
spec 2987 51 2991
subst 2967 2979 2968 2984 2992
subst 2967 2968 2961 2978 2993
s 2960
= 1 2966
+ 2960 0
s 2997
+ 2965 0
s 2999
= 3000 198
add0 2960
law 3002
refl 2998
law 3004
subst 3001 2997 2960 3003 3005
addS 2960 0
law 3007
subst 2967 2998 2995 3006 3008
refl 2964
law 3010
subst 2996 2964 2995 3009 3011
= 2828 198
spec 2038 5 2039
refl 2957
law 3015
subst 3013 140 2960 3014 3016
subst 2963 2995 2964 3012 3017
subst 2963 2964 2961 2994 3018
subst 2962 2957 2961 3019 3016
+ 117 2024
+ 51 17
+ 132 3022
= 3023 1
+ 51 140
+ 51 138
= 3026 292
refl 3025
law 3028
subst 3027 140 2960 3014 3029
+ 132 292
+ 51 133
= 3031 3032
+ 425 8
+ 5 2238
= 3034 3035
all 3036
spec 34 117 1209
spec 3037 51 3038
spec 3033 5 3039
subst 3024 3025 2961 3030 3040
= 2958 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1209
spec 3045 51 3046
+ 17 51
= 1 3048
= 3048 1
+ 5 0
s 3051
s 2782
= 3053 198
add0 5
law 3055
refl 3052
law 3057
subst 3054 3051 5 3056 3058
addS 5 0
law 3060
subst 3050 3052 6 3059 3061
refl 3044
law 3063
subst 3049 3044 6 3062 3064
subst 3043 3044 2024 3047 3065
refl 2956
law 3067
subst 3042 6 2024 3066 3068
subst 2959 3021 2961 3041 3069
subst 2959 2961 2957 3020 3070
subst 2781 2956 2957 3071 1209
mp 2871 2955 3072
= 1860 17
imp 3074 89
all 3075
imp 3076 89
subst 2363 5 2829 1209 2365
* 1 2828
* 5 2944
= 3080 1
+ 2033 1861
+ 1 3082
* 2944 5
= 1 3084
= 3084 1
+ 51 2965
* 3087 1
+ 117 425
+ 51 3089
* 3090 5
= 3091 1
* 2965 1
+ 55 3093
* 3089 5
+ 223 3095
= 3096 1
+ 1 3093
+ 5 3095
= 3099 8
= 3095 1
+ 70 1860
+ 153 2097
= 3103 1
+ 2033 1860
+ 1847 2097
+ 1847 1
= 3106 3107
* 1 425
= 2536 3109
spec 66 132 1209
spec 3110 1 3111
refl 3105
law 3113
subst 3108 1860 1861 3112 3114
+ 1 2097
= 3103 3116
* 1 117
= 314 3118
spec 66 17 1209
spec 3119 1 3120
refl 3102
law 3122
subst 3117 70 2033 3121 3123
subst 3104 3105 3082 3115 3124
* 3089 1
+ 314 2536
= 3126 3127
+ 132 5
* 3129 1
+ 1860 59
= 3130 3131
all 3132
spec 80 17 1209
spec 3133 132 3134
spec 3128 1 3135
subst 3101 3102 3082 3125 3136
refl 3098
law 3138
subst 3100 3093 3082 3137 3139
+ 1 3095
= 3096 3141
spec 56 1 1209
refl 3094
law 3144
subst 3142 55 1 3143 3145
subst 3097 3098 3083 3140 3146
* 3090 1
+ 55 3126
= 3148 3149
spec 2028 2965 2029
spec 3150 1 3151
subst 3092 3094 3083 3147 3152
= 3084 64
= 2944 1
+ 3089 51
= 3156 1
+ 17 2003
+ 117 292
+ 51 118
= 3159 3160
+ 132 8
+ 5 133
= 3162 3163
all 3164
spec 34 17 1209
spec 3165 51 3166
spec 3161 132 3167
+ 425 51
+ 117 3169
= 3170 118
+ 1 425
= 2238 3172
spec 15 132 1209
spec 3173 51 3174
refl 2980
law 3176
subst 3171 2041 2003 3175 3177
+ 3089 1
+ 117 2238
= 3179 3180
+ 3129 1
= 3182 3162
all 3183
spec 23 17 1209
spec 3184 132 3185
spec 3181 51 3186
subst 3157 2980 3158 3178 3187
subst 3157 3158 3087 3168 3188
s 2965
= 1 3156
+ 3089 0
s 3192
= 3193 198
add0 2965
law 3195
refl 3000
law 3197
subst 3194 2999 2965 3196 3198
addS 2965 0
law 3200
subst 3157 3000 3190 3199 3201
refl 2966
law 3203
subst 3191 2966 3190 3202 3204
= 2944 198
spec 3173 17 3174
refl 2828
law 3208
subst 3206 138 2965 3207 3209
subst 3155 3190 2966 3205 3210
subst 3155 2966 3087 3189 3211
refl 2829
law 3213
subst 3154 2828 3087 3212 3214
subst 3086 3088 3083 3153 3215
subst 3085 2829 3083 3216 3214
* 1 3087
* 5 3090
= 3219 1
* 1 2965
+ 52 3221
* 5 51
* 5 3089
+ 3223 3224
= 3225 1
+ 1 3221
+ 5 3224
= 3228 8
* 5 118
+ 1847 59
= 3230 3231
spec 74 1 1209
spec 73 17 3233
spec 3232 132 3234
refl 3227
law 3236
subst 3229 3221 3082 3235 3237
+ 1 3224
= 3225 3239
spec 53 1 1209
refl 3222
law 3242
subst 3240 52 1 3241 3243
subst 3226 3227 3083 3238 3244
* 5 292
+ 3223 59
= 3246 3247
spec 73 51 3233
spec 3248 2965 3249
subst 3220 3222 3083 3245 3250
= 3080 59
refl 3079
law 3253
subst 3252 2828 3087 3212 3254
subst 3081 3218 3083 3251 3255
subst 3081 3083 2829 3217 3256
= 2536 17
imp 3258 89
all 3259
imp 3260 89
= 2536 69
imp 3262 89
all 3263
imp 3264 89
imp 3261 3265
* 573 1
= 3267 17
imp 3268 89
all 3269
imp 3270 89
= 3267 69
imp 3272 89
all 3273
imp 3274 89
imp 3271 3275
all 3276
spec 325 117 1209
spec 3277 1 3278
spec 3266 2828 3279
imp 2942 2540
spec 3281 1 1209
mp 2827 3282 1209
mp 2497 3280 3283
subst 2540 3079 2829 3257 3284
subst 2540 2829 5 3078 3285
intro 3286
mp 2830 1209 1209
intro 3288
intro 3289
mp 2832 1209 3290
intro 3291
dne 3292
mp 2830 3287 3293
intro 3294
mp 2827 1209 1209
intro 3296
intro 3297
mp 2832 1209 3298
intro 3299
dne 3300
mp 2827 3295 3301
intro 3302
mp 2833 3303 1209
mp 3077 1209 3304
intro 3305
gen 3306
mp 2835 3073 3307
intro 3308
dne 3309
intro 3310
gen 3311
intro 3312
gen 3313
mp 2680 2790 3314
intro 3315
gen 3316
gen 3317
mp 1062 2639 3318
intro 3319
= 623 1535
imp 3321 89
all 3322
imp 3323 89
+ 1540 132
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 1529 3333
imp 3334 89
imp 3335 89
imp 237 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 2351 109
imp 3344 3345
all 3346
all 3347
imp 1014 3348
all 3349
= 623 224
imp 3351 89
all 3352
imp 3353 89
+ 229 132
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 3362 89
imp 279 3363
imp 3364 89
imp 3365 89
imp 237 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 914 109
imp 3374 3375
all 3376
all 3377
ind 1014
spec 916 5 1209
mp 3374 3380 1209
subst 2721 51 1 2323 3381
intro 3382
intro 3383
gen 3384
gen 3385
mp 3378 3379 3386
= 17 364
imp 3388 89
imp 1192 3389
imp 3390 89
imp 3391 89
all 3392
= 726 1574
imp 3394 89
all 3395
imp 3396 89
+ 1579 117
= 17 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 89
imp 1568 3406
imp 3407 89
imp 3408 89
imp 237 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 5 632
imp 3418 89
imp 1384 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3417 3424
spec 985 17 1209
spec 3425 5 3426
mp 3344 3427 1209
= 17 632
imp 3429 89
imp 1384 3430
imp 3431 89
imp 3432 89
all 3433
= 623 1574
imp 3435 89
all 3436
imp 3437 89
+ 1579 132
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 1568 3447
imp 3448 89
imp 3449 89
imp 237 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 726 1612
imp 3459 89
all 3460
imp 3461 89
+ 1617 117
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 3470 89
imp 1609 3471
imp 3472 89
imp 3473 89
imp 237 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
* 624 1
= 5 3483
imp 3484 89
imp 1672 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3482 3490
spec 985 117 1209
spec 3491 5 3492
mp 3458 3493 1209
= 117 17
= 132 1
* 624 17
= 3497 1
= 1 117
mp 3429 1209 1209
intro 3500
intro 3501
mp 3431 1209 3502
intro 3503
dne 3504
refl 17
law 3506
subst 3499 17 632 3505 3507
= 3497 3483
= 2078 1647
imp 3510 89
all 3511
imp 3512 89
+ 1652 425
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 1645 3522
imp 3523 89
imp 3524 89
imp 237 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 1672 2721
imp 3533 3534
= 726 2252
imp 3536 89
all 3537
imp 3538 89
+ 2257 117
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 89
imp 2250 3548
imp 3549 89
imp 3550 89
imp 237 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 109
imp 2277 3560
all 3561
spec 3562 5 1209
spec 3535 1 3563
= 117 629
imp 3565 89
imp 1300 3566
mp 1300 1209 1209
intro 3568
intro 3569
mp 3567 1209 3570
intro 3571
dne 3572
mp 1300 3564 3573
mp 1384 1209 1209
intro 3575
intro 3576
mp 3431 1209 3577
intro 3578
dne 3579
mp 1384 3574 3580
refl 629
law 3582
subst 3509 5 1 3581 3583
subst 3498 632 17 3508 3584
mp 3565 1209 1209
intro 3586
intro 3587
mp 3567 1209 3588
intro 3589
dne 3590
subst 3496 629 17 3585 3591
mp 3495 1209 3592
intro 3593
gen 3594
mp 3434 3494 3595
intro 3596
dne 3597
mp 37 1209 3598
intro 3599
gen 3600
mp 3393 3428 3601
intro 3602
dne 3603
intro 3604
intro 3605
gen 3606
gen 3607
intro 3608
gen 3609
mp 3350 3387 3610
mp 1015 3320 3611
intro 3612
imp 3393 89
= 117 632
imp 3615 89
imp 1384 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
s 3497
= 7 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 5
= 117 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
all 3636
= 425 249
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 247 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
all 3647
spec 396 5 1209
spec 3648 1 3649
spec 394 117 3650
= 132 3483
imp 3652 89
imp 1672 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
spec 3656 1 1209
= 132 230
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 228 3664
imp 3665 89
= 573 249
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 247 3671
imp 3672 89
= 573 268
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 266 3678
imp 3679 89
imp 3673 3680
imp 1066 3681
all 3682
all 3683
= 174 1071
imp 3685 89
all 3686
imp 3687 89
+ 1076 17
= 132 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 3684 3697
imp 3698 89
imp 3699 89
imp 3666 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
spec 1382 17 1209
= 222 1478
imp 3707 89
all 3708
imp 3709 89
* 1 1478
+ 3711 51
= 117 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
* 260 132
s 3720
= 259 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 257
= 425 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
imp 808 3734
imp 945 3735
all 3736
all 3737
imp 3738 3636
imp 3739 89
imp 3740 89
imp 3719 3741
imp 3742 89
spec 3703 5 1209
mp 3719 1209 1209
= 726 1561
imp 3746 89
all 3747
imp 3748 89
= 7 445
imp 3750 89
all 3751
imp 3752 89
* 1 445
+ 3754 5
= 573 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
+ 2593 1
s 359
* 3764 425
s 3765
= 3763 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 1812
= 573 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3762 3779
imp 3749 3780
* 260 573
s 3782
= 259 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 257
= 580 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
imp 589 3796
imp 1606 3797
all 3798
spec 3799 5 1209
spec 3781 1 3800
+ 580 1
= 3802 1273
imp 3803 89
all 3804
imp 3805 89
= 726 751
imp 3807 89
all 3808
imp 3809 89
+ 751 1
= 3811 5
imp 3812 89
all 3813
imp 3814 89
imp 3815 1429
imp 3810 3816
spec 1442 573 1443
spec 3817 834 3818
mp 945 3819 1209
spec 107 573 1209
mp 3806 3820 3821
mp 1526 3801 3822
mp 808 3823 1209
intro 3824
intro 3825
gen 3826
gen 3827
mp 3738 1209 3828
mp 3635 3829 1209
intro 3830
mp 3740 3745 3831
intro 3832
mp 3743 3744 3833
intro 3834
mp 3705 3706 3835
intro 3836
mp 1384 1209 3837
+ 950 1
* 1533 17
s 3840
= 3839 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 949
= 117 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
= 623 3841
imp 3855 89
all 3856
imp 3857 89
+ 3846 132
= 117 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
* 1572 117
s 3867
= 2078 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 425
= 132 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
= 7 3868
imp 3882 89
all 3883
imp 3884 89
+ 3873 5
= 132 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3885 3891
imp 3892 89
imp 3893 3496
imp 3881 3894
* 1610 132
s 3896
= 174 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 17
= 425 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
= 7 3897
imp 3911 89
all 3912
imp 3913 89
+ 3902 5
= 425 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 109
imp 3910 3923
all 3924
= 174 445
imp 3926 89
all 3927
imp 3928 89
+ 3754 17
= 573 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3929 3935
imp 3936 89
imp 3762 109
imp 3937 3938
all 3939
all 3940
= 580 523
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 521 3946
imp 3947 89
= 580 678
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 677 3953
imp 3954 89
imp 3955 109
imp 3948 3956
all 3957
all 3958
all 3959
spec 691 17 1209
spec 3960 5 3961
spec 3941 622 3962
spec 3925 117 3963
spec 3895 632 3964
mp 3866 3965 1209
= 2078 624
imp 3967 89
all 3968
imp 3969 89
= 2090 834
imp 3971 89
all 3972
imp 3973 89
= 7 1726
imp 3975 89
all 3976
imp 3977 89
* 1 1726
+ 3979 5
= 132 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
+ 1071 1
= 3988 3868
imp 3989 89
all 3990
imp 3991 89
+ 3873 1070
= 132 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 3987 4000
imp 3974 4001
imp 1526 3735
all 4003
spec 4004 132 1209
spec 4002 1 4005
spec 97 622 1209
mp 3970 4006 4007
mp 3635 4008 1209
mp 3854 3966 4009
mp 3615 3838 4010
intro 4011
mp 3618 3659 4012
intro 4013
mp 3658 1209 4014
intro 4015
gen 4016
mp 3637 3651 4017
intro 4018
dne 4019
intro 4020
mp 929 1209 1209
intro 4022
intro 4023
mp 931 1209 4024
intro 4025
dne 4026
mp 929 4021 4027
intro 4028
mp 841 1209 1209
intro 4030
intro 4031
mp 931 1209 4032
intro 4033
dne 4034
mp 841 4029 4035
intro 4036
mp 932 1209 1209
intro 4038
intro 4039
mp 934 1209 4040
intro 4041
dne 4042
mp 932 4037 4043
intro 4044
mp 237 1209 1209
intro 4046
intro 4047
mp 934 1209 4048
intro 4049
dne 4050
mp 237 4045 4051
intro 4052
mp 935 4053 1209
mp 3621 1209 4054
intro 4055
gen 4056
mp 937 1209 4057
intro 4058
dne 4059
mp 3614 1209 4060
intro 4061
gen 4062
mp 940 1209 4063
intro 4064
dne 4065
intro 4066
gen 4067
gen 4068
mp 986 3613 4069
intro 4070
= 5 51
= 17 51
= 623 1478
imp 4074 89
all 4075
imp 4076 89
+ 3711 132
= 117 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
= 7 1478
imp 4086 89
all 4087
imp 4088 89
+ 3711 5
= 117 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4089 4095
imp 4096 89
= 117 1
imp 4097 4098
imp 4085 4099
= 174 1464
imp 4101 89
all 4102
imp 4103 89
* 1 1464
+ 4105 17
= 132 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
= 7 1464
imp 4114 89
all 4115
imp 4116 89
+ 4105 5
= 132 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 109
imp 4113 4126
all 4127
= 573 523
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 521 4133
imp 4134 89
= 573 678
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 677 4140
imp 4141 89
imp 4142 109
imp 4135 4143
all 4144
all 4145
all 4146
spec 691 5 1209
spec 4147 1 4148
spec 689 0 4149
spec 4128 17 4150
spec 4100 51 4151
mp 902 4152 1209
mp 237 4153 1209
intro 4154
mp 902 1209 1209
intro 4156
intro 4157
mp 904 1209 4158
intro 4159
dne 4160
mp 902 4155 4161
intro 4162
mp 279 1209 1209
intro 4164
intro 4165
mp 904 1209 4166
intro 4167
dne 4168
mp 279 4163 4169
intro 4170
mp 905 1209 1209
intro 4172
intro 4173
mp 907 1209 4174
intro 4175
dne 4176
mp 905 4171 4177
intro 4178
mp 907 1209 4048
intro 4180
dne 4181
mp 237 4179 4182
intro 4183
mp 908 4184 1209
mp 4073 1209 4185
intro 4186
gen 4187
mp 910 1209 4188
intro 4189
dne 4190
mp 4072 1209 4191
intro 4192
gen 4193
mp 913 1209 4194
intro 4195
dne 4196
intro 4197
gen 4198
mp 917 4071 4199
intro 4200
spec 92 5 1209
subst 1056 5 1 1209 4202
intro 4203
gen 4204
gen 4205
mp 890 4201 4206
intro 4207
+ 153 1
= 4209 17
imp 4210 89
all 4211
imp 4212 89
= 118 153
imp 4214 89
all 4215
imp 4216 89
= 133 151
imp 4218 89
all 4219
imp 4220 89
= 152 5
imp 4222 89
all 4223
imp 4224 89
imp 4225 696
imp 4221 4226
= 2238 17
imp 4228 89
all 4229
imp 4230 89
imp 113 2242
imp 4231 4232
all 4233
spec 130 17 1209
spec 4234 70 4235
spec 4227 5 4236
= 133 2083
imp 4238 89
all 4239
imp 4240 89
imp 305 4241
spec 335 17 1209
spec 4242 1 4243
imp 2291 305
imp 102 4245
spec 215 0 1209
spec 4246 1 4247
spec 102 1 1209
mp 102 4248 4249
refl 0
law 4251
subst 196 0 1 1209 4252
mp 196 1209 4253
intro 4254
mp 2291 4250 4255
mp 305 4244 4256
mp 4217 4237 4257
= 153 1
imp 4259 4225
spec 115 70 1209
spec 4260 5 4261
mp 880 4262 1209
mp 4213 4258 4263
intro 4264
= 5 0
* 17 0
mul0 17
law 4268
= 153 314
refl 70
law 4271
subst 4270 1 0 1209 4272
subst 4259 4267 0 4269 4273
= 1 153
subst 4275 70 5 1209 4272
subst 2721 70 0 4274 4276
mp 4266 1209 4277
intro 4278
mp 197 4265 4279
mp 122 1209 4280
intro 4281
gen 4282
mp 882 1209 4283
intro 4284
dne 4285
intro 4286
intro 4287
gen 4288
gen 4289
mp 887 4208 4290
intro 4291
imp 941 89
all 4293
imp 4294 89
imp 878 4295
all 4296
imp 914 89
all 4298
imp 4299 89
ind 878
spec 4298 51 1209
mp 291 4302 1209
intro 4303
mp 4300 4301 4304
imp 2351 89
all 4306
imp 4307 89
spec 4306 58 1209
s 1782
+ 4310 1
= 4311 1535
imp 4312 89
all 4313
imp 4314 89
+ 1540 1782
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4315 4321
imp 4322 89
imp 4323 89
imp 1529 4324
imp 4325 89
imp 4326 89
imp 237 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 975 4335
spec 874 5 1209
spec 4336 1 4337
mp 833 4338 1209
mp 872 4309 4339
intro 4340
mp 4308 1209 4341
intro 4342
gen 4343
mp 877 1209 4344
intro 4345
dne 4346
intro 4347
gen 4348
mp 4297 4305 4349
mp 879 4292 4350
intro 4351
= 7 442
imp 4353 89
all 4354
imp 4355 89
* 1 442
+ 4357 5
= 573 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 256
imp 1565 4366
all 4367
all 4368
imp 4369 89
imp 1587 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 589 256
imp 1606 4378
all 4379
all 4380
imp 4381 89
imp 3470 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
= 784 753
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 750 4395
imp 4396 89
imp 4397 256
imp 744 4398
all 4399
all 4400
imp 4401 89
imp 740 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
all 4410
all 4411
spec 776 5 1209
spec 4412 1 4413
spec 774 359 4414
spec 4390 1407 4415
* 1273 573
s 4417
+ 4418 1
= 4419 1612
imp 4420 89
all 4421
imp 4422 89
+ 1617 4417
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 89
imp 1609 4432
imp 4433 89
imp 4434 89
imp 237 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
* 1561 580
s 4444
+ 4445 1
= 4446 1690
imp 4447 89
all 4448
imp 4449 89
+ 1695 4444
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 1687 4459
imp 4460 89
imp 4461 89
imp 237 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
= 117 230
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 228 4475
imp 4476 89
= 425 268
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 266 4482
imp 4483 89
imp 3644 4484
imp 1606 4485
all 4486
all 4487
= 117 4424
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4423 4493
imp 4494 89
imp 4495 89
imp 4488 4496
imp 4497 89
imp 4498 89
imp 4477 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
spec 4468 5 1209
spec 4502 1 1209
= 222 1464
imp 4507 89
all 4508
imp 4509 89
+ 4105 51
= 132 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
= 292 834
imp 4519 89
all 4520
imp 4521 89
= 292 1273
imp 4523 89
all 4524
imp 4525 89
* 51 132
s 4527
= 7 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 5
= 425 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
imp 4541 4097
imp 4526 4542
spec 4368 0 1209
spec 4543 51 4544
spec 296 425 1209
mp 4522 4545 4546
mp 4518 4547 1209
mp 237 1209 4548
= 5 580
imp 4550 89
* 260 425
s 4552
= 259 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 257
= 573 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
+ 260 1
= 4567 1561
imp 4568 89
all 4569
imp 4570 89
+ 3764 1
= 4572 1602
imp 4573 89
all 4574
imp 4575 89
* 3764 573
s 4577
= 7 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 5
= 580 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
* 3764 132
s 4592
= 7 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 5
= 425 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4591 4606
imp 4576 4607
imp 760 4365
imp 1684 4609
all 4610
spec 4611 6 1209
spec 4608 58 4612
= 4572 6
imp 4614 89
all 4615
imp 4616 89
imp 1429 4617
spec 180 6 1209
spec 4618 580 4619
mp 1066 4620 1209
mp 4571 4613 4621
= 726 784
imp 4623 89
all 4624
imp 4625 89
* 359 573
s 4627
= 7 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 5
= 580 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
= 3763 4578
imp 4642 89
all 4643
imp 4644 89
+ 4583 1812
= 580 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4645 4651
imp 4652 89
imp 4641 4653
imp 4626 4654
* 260 580
s 4656
= 259 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 257
= 751 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
imp 760 4670
imp 1642 4671
all 4672
spec 4673 5 1209
spec 4655 1 4674
mp 1066 4675 1209
all 4611
s 2243
= 174 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 794
all 4683
all 4684
= 726 1602
imp 4686 89
all 4687
imp 4688 89
imp 685 4641
imp 4689 4690
imp 4685 4691
s 2543
= 174 4693
imp 4694 89
all 4695
imp 4696 89
* 173 784
s 4698
= 7 4699
imp 4700 89
all 4701
imp 4702 89
* 1 4699
+ 4704 5
= 1638 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4703 4710
imp 4711 89
imp 4712 760
imp 4697 4713
all 4714
all 4715
imp 4365 760
imp 1684 4717
imp 4716 4718
all 4719
* 173 1638
s 4721
= 7 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 5
= 2243 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 793
imp 572 4736
all 4737
all 4738
imp 589 793
imp 801 4740
imp 4739 4741
all 4742
all 4743
* 173 2243
s 4745
= 7 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 5
= 2543 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
= 1638 582
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 579 4764
imp 4765 89
imp 4759 4766
imp 572 4767
all 4768
all 4769
= 751 704
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 702 4775
imp 4776 89
imp 4777 4712
imp 801 4778
imp 4770 4779
all 4780
all 4781
all 4782
* 173 2543
s 4784
= 7 4785
imp 4786 89
all 4787
imp 4788 89
v n13
* 1 4785
+ 4791 5
= 4790 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4789 4797
imp 4798 89
imp 4799 589
imp 572 4800
all 4801
all 4802
imp 808 4735
imp 801 4804
imp 4803 4805
all 4806
all 4807
all 4808
all 4809
v n14
= 4811 786
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 783 4816
imp 4817 89
imp 4818 589
imp 572 4819
all 4820
all 4821
= 2543 582
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 579 4827
imp 4828 89
imp 808 4829
imp 801 4830
imp 4822 4831
all 4832
all 4833
all 4834
all 4835
all 4836
spec 817 425 1209
spec 4837 132 4838
spec 4810 117 4839
spec 4783 17 4840
spec 4744 1273 4841
spec 4720 5 4842
spec 4692 1 4843
mp 4677 4844 1209
mp 1565 4845 1209
mp 256 4846 1209
mp 4365 4676 4847
mp 4566 4622 4848
intro 4849
= 25 751
imp 4851 89
all 4852
imp 4853 89
imp 2721 89
imp 4855 1429
imp 126 4856
spec 215 5 1209
spec 4857 580 4858
= 726 6
imp 4860 89
all 4861
imp 4862 89
imp 4863 126
spec 328 5 1209
spec 4864 580 4865
mp 1565 4866 1209
mp 4854 4859 4867
mp 4551 4868 1209
mp 1066 4850 4869
mp 275 1209 4870
intro 4871
* 6 17
s 4873
+ 4874 1
s 6
* 4876 132
s 4877
= 4875 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 4873
= 425 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
subst 2363 5 580 1209 2365
+ 2252 1
s 1602
* 4894 132
s 4895
= 4893 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 2251
= 425 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
* 1561 117
s 4910
= 7 4911
imp 4912 89
all 4913
imp 4914 89
* 1 4911
+ 4916 5
= 132 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4915 4922
imp 4923 89
= 2105 4911
imp 4925 89
all 4926
imp 4927 89
+ 4916 580
= 132 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
+ 1561 1
* 1602 132
s 4938
= 4937 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 751
= 425 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
= 7 4939
imp 4953 89
all 4954
imp 4955 89
+ 4944 5
= 425 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
= 580 1
imp 4964 4965
imp 4952 4966
* 1680 425
s 4968
= 174 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 17
= 573 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
= 7 4969
imp 4983 89
all 4984
imp 4985 89
+ 4974 5
= 573 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 109
imp 4982 4995
all 4996
= 174 4628
imp 4998 89
all 4999
imp 5000 89
+ 4633 17
= 580 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5001 5007
imp 5008 89
imp 4641 109
imp 5009 5010
all 5011
all 5012
= 751 523
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 521 5018
imp 5019 89
= 751 678
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 677 5025
imp 5026 89
imp 5027 109
imp 5020 5028
all 5029
all 5030
all 5031
spec 691 117 1209
spec 5032 17 5033
spec 5013 580 5034
spec 4997 573 5035
spec 4967 1 5036
* 1561 425
s 5038
= 2105 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 580
= 573 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
= 4937 1561
imp 5053 89
all 5054
imp 5055 89
+ 1602 1
= 5057 1602
imp 5058 89
all 5059
imp 5060 89
* 1602 573
s 5062
= 7 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 5
= 580 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
imp 5076 4964
imp 5061 5077
spec 4611 580 1209
spec 5078 573 5079
spec 97 1273 1209
mp 5056 5080 5081
mp 5052 5082 1209
mp 4936 5037 5083
= 174 486
imp 5085 89
all 5086
imp 5087 89
* 1 486
+ 5089 17
= 425 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
subst 5097 5 580 1209 1209
mp 4924 5084 5098
subst 4909 573 1 5099 1209
subst 4891 580 5 4892 5100
mp 275 1209 5101
intro 5102
mp 4551 4872 5103
intro 5104
dne 5105
intro 5106
intro 5107
gen 5108
gen 5109
mp 1568 1209 5110
mp 1587 5111 1209
intro 5112
mp 1590 4549 5113
intro 5114
mp 1593 4506 5115
intro 5116
mp 4504 4505 5117
intro 5118
intro 5119
mp 4369 1209 1209
intro 5121
intro 5122
mp 4371 1209 5123
intro 5124
dne 5125
mp 4369 5120 5126
intro 5127
mp 1587 1209 1209
intro 5129
intro 5130
mp 4371 1209 5131
intro 5132
dne 5133
mp 1587 5128 5134
intro 5135
mp 4372 5136 1209
mp 4470 1209 5137
intro 5138
gen 5139
mp 4374 1209 5140
intro 5141
dne 5142
mp 4443 1209 5143
intro 5144
gen 5145
mp 4377 4416 5146
intro 5147
dne 5148
intro 5149
mp 740 1209 1209
intro 5151
intro 5152
mp 823 1209 5153
intro 5154
dne 5155
mp 740 5150 5156
intro 5157
mp 821 1209 1209
intro 5159
intro 5160
mp 823 1209 5161
intro 5162
dne 5163
mp 821 5158 5164
intro 5165
mp 824 1209 1209
intro 5167
intro 5168
mp 826 1209 5169
intro 5170
dne 5171
mp 824 5166 5172
intro 5173
mp 826 1209 4048
intro 5175
dne 5176
mp 237 5174 5177
intro 5178
mp 827 5179 1209
mp 1599 1209 5180
intro 5181
gen 5182
mp 829 1209 5183
intro 5184
dne 5185
mp 1560 1209 5186
intro 5187
gen 5188
mp 832 1209 5189
intro 5190
dne 5191
intro 5192
gen 5193
gen 5194
mp 875 4352 5195
intro 5196
* 359 580
s 5198
= 7 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 5
= 751 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
imp 5212 89
all 5213
imp 793 89
all 5215
imp 5216 89
= 1638 249
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 247 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
all 5227
spec 396 573 1209
spec 5228 425 5229
spec 5217 5 5230
= 174 5199
imp 5232 89
all 5233
imp 5234 89
+ 5204 17
= 751 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
* 622 751
s 5244
= 7 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5
= 784 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
* 622 573
s 5259
= 174 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 17
= 580 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 7 5260
imp 5274 89
all 5275
imp 5276 89
+ 5265 5
= 580 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 109
imp 5273 5286
* 624 580
s 5288
= 174 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 17
= 751 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
= 7 5289
imp 5303 89
all 5304
imp 5305 89
+ 5294 5
= 751 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 109
imp 5302 5315
all 5316
* 359 751
s 5318
= 174 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 17
= 784 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
= 7 5319
imp 5333 89
all 5334
imp 5335 89
+ 5324 5
= 784 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 109
imp 5332 5345
all 5346
all 5347
= 1638 523
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 521 5353
imp 5354 89
= 1638 678
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 677 5360
imp 5361 89
imp 5362 109
imp 5355 5363
all 5364
all 5365
all 5366
spec 691 425 1209
spec 5367 132 5368
spec 5348 17 5369
spec 5317 1 5370
spec 5287 5 5371
= 623 425
imp 5373 89
all 5374
imp 5375 89
imp 5258 5285
imp 5376 5377
imp 744 4713
all 5379
spec 5380 17 1209
spec 5378 1 5381
mp 1679 5382 1209
mp 5212 5383 1209
mp 3762 5372 5384
mp 3937 5385 1209
subst 5258 1 5 5386 1209
mp 5243 1209 5387
intro 5388
gen 5389
mp 5214 5231 5390
intro 5391
dne 5392
intro 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
gen 5399
gen 5400
gen 5401
gen 5402
mp 818 5197 5403
intro 5404
imp 424 344
imp 305 5406
all 5407
+ 425 17
+ 5409 1
= 5410 5
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5408 5415
imp 5416 89
imp 5417 89
imp 305 5418
imp 5419 89
imp 5420 89
all 5421
+ 573 117
+ 5423 1
= 5424 5
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 347 5429
imp 5430 89
imp 5431 89
imp 305 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
spec 357 118 1209
spec 5437 5 5438
imp 793 256
imp 945 5440
all 5441
all 5442
imp 5443 89
imp 998 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 760 711
imp 744 5453
all 5454
all 5455
imp 5456 89
all 5457
= 8 425
imp 5459 89
all 5460
imp 5461 89
imp 5462 344
imp 305 5463
all 5464
+ 573 1
= 5466 5
imp 5467 89
all 5468
imp 5469 89
imp 793 711
imp 945 5471
all 5472
all 5473
imp 5474 89
all 5475
imp 5476 89
imp 5470 5477
imp 5465 5478
imp 305 5479
= 3802 5
imp 5481 89
all 5482
imp 5483 89
imp 4712 711
imp 572 5485
all 5486
all 5487
imp 5488 89
all 5489
imp 5490 89
imp 5484 5491
imp 347 5492
imp 305 5493
all 5494
= 2243 582
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 579 5500
imp 5501 89
imp 5502 711
imp 572 5503
all 5504
all 5505
imp 5506 89
all 5507
imp 5508 89
imp 3815 5509
imp 347 5510
imp 305 5511
all 5512
all 5513
spec 724 132 1209
spec 5514 117 5515
spec 5495 17 5516
spec 5480 1 5517
mp 305 5518 1209
mp 5408 5519 1209
= 2238 5409
imp 5521 89
all 5522
imp 5523 89
= 5466 5423
imp 5525 89
all 5526
imp 5527 89
imp 5428 5470
imp 5528 5529
= 3802 17
imp 5531 89
all 5532
imp 5533 89
imp 113 5484
imp 5534 5535
all 5536
spec 130 132 1209
spec 5537 3129 5538
spec 5530 1 5539
= 3129 3129
spec 5522 5 1209
refl 3129
law 5543
mp 5541 5542 5544
intro 5545
mp 5524 5540 5546
mp 5414 5547 1209
mp 2242 5520 5548
imp 4712 256
imp 1066 5550
all 5551
all 5552
imp 5553 89
imp 2736 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 623 4310
imp 5563 89
all 5564
imp 5565 89
* 1 4310
+ 5567 132
= 5 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
= 132 4358
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 4356 5580
imp 5581 89
= 117 4358
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 4356 5587
imp 5588 89
imp 5582 5589
imp 945 5590
all 5591
all 5592
imp 5593 89
imp 5575 5594
imp 5595 89
imp 5596 89
all 5597
imp 5462 477
imp 305 5599
all 5600
= 8 573
imp 5602 89
all 5603
imp 5604 89
imp 5605 558
imp 305 5606
all 5607
* 834 132
s 5609
= 174 5610
imp 5611 89
all 5612
imp 5613 89
* 1 5610
+ 5615 17
= 5 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5614 5621
imp 5622 89
= 425 582
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 579 5628
imp 5629 89
imp 5630 596
imp 1066 5631
all 5632
all 5633
imp 5634 89
imp 5623 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 340 5640
imp 5608 5641
imp 554 5642
imp 340 429
imp 305 5644
all 5645
= 5 3930
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 3929 5651
imp 5652 89
= 573 753
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 750 5658
imp 5659 89
= 117 753
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 750 5665
imp 5666 89
imp 5660 5667
imp 572 5668
all 5669
all 5670
imp 5671 89
imp 5653 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 424 5677
imp 5646 5678
imp 420 5679
all 5680
spec 612 1 1209
spec 611 5 5682
spec 5681 117 5683
spec 5643 17 5684
mp 301 5685 1209
mp 5601 5686 1209
= 5424 17
imp 5688 89
all 5689
imp 5690 89
= 118 5423
imp 5692 89
all 5693
imp 5694 89
+ 580 132
= 133 5696
imp 5697 89
all 5698
imp 5699 89
+ 5696 1
= 5701 5
imp 5702 89
all 5703
imp 5704 89
imp 5705 696
imp 5700 5706
spec 4234 5409 4235
spec 5707 5 5708
+ 17 425
= 5710 5409
spec 5693 425 1209
+ 1 117
= 118 5713
spec 15 17 1209
spec 5714 425 5715
mp 5711 5712 5716
intro 5717
mp 5695 5709 5718
mp 5691 5719 1209
mp 122 5687 5720
= 2090 1275
imp 5722 89
all 5723
imp 5724 89
+ 1280 573
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 4735 256
imp 1269 5734
all 5735
all 5736
imp 5737 89
imp 5733 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
spec 5744 1 1209
imp 793 5589
imp 945 5748
all 5749
all 5750
imp 5751 89
imp 5575 5752
imp 5753 89
spec 5557 17 1209
mp 5575 1209 1209
= 425 4634
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 4632 5761
imp 5762 89
= 132 4634
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 4632 5768
imp 5769 89
imp 5763 5770
imp 3810 5771
= 425 753
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 750 5777
imp 5778 89
imp 5660 5779
imp 1269 5780
all 5781
spec 5782 5 1209
spec 5772 1 5783
mp 945 5784 1209
* 359 784
s 5786
= 7 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 5
= 1638 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 5763
imp 3810 5801
imp 4735 5660
imp 1269 5803
all 5804
spec 5805 5 1209
spec 5802 1 5806
mp 945 5807 1209
mp 793 5808 1209
mp 5582 5785 5809
intro 5810
intro 5811
gen 5812
gen 5813
mp 5751 5756 5814
intro 5815
mp 5754 5755 5816
intro 5817
mp 5559 5747 5818
intro 5819
intro 5820
mp 5593 1209 1209
intro 5822
intro 5823
mp 5595 1209 5824
intro 5825
dne 5826
mp 5593 5821 5827
intro 5828
intro 5756
intro 5830
mp 5595 1209 5831
intro 5832
dne 5833
mp 5575 5829 5834
intro 5835
mp 5596 5836 1209
mp 5746 1209 5837
intro 5838
gen 5839
mp 5598 5721 5840
intro 5841
dne 5842
mp 5562 1209 5843
intro 5844
gen 5845
mp 5458 5549 5846
intro 5847
dne 5848
intro 5849
mp 5414 1209 1209
intro 5851
intro 5852
mp 5416 1209 5853
intro 5854
dne 5855
mp 5414 5850 5856
intro 5857
mp 5408 1209 1209
intro 5859
intro 5860
mp 5416 1209 5861
intro 5862
dne 5863
mp 5408 5858 5864
intro 5865
mp 5417 1209 1209
intro 5867
intro 5868
mp 5419 1209 5869
intro 5870
dne 5871
mp 5417 5866 5872
intro 5873
mp 305 1209 1209
intro 5875
intro 5876
mp 5419 1209 5877
intro 5878
dne 5879
mp 305 5874 5880
intro 5881
mp 5420 5882 1209
mp 5452 1209 5883
intro 5884
gen 5885
mp 5422 5439 5886
intro 5887
dne 5888
gen 5889
gen 5890
gen 5891
gen 5892
mp 777 5405 5893
intro 5894
= 174 132
imp 5896 89
all 5897
imp 5898 89
imp 760 5589
imp 5899 5900
all 5901
all 5902
imp 5903 89
all 5904
imp 5905 89
imp 340 5906
all 5907
spec 5907 5 1209
mp 1454 5909 1519
intro 5910
= 174 622
imp 5912 89
all 5913
imp 5914 89
imp 5915 5900
all 5916
all 5917
imp 5918 89
all 5919
imp 5920 89
imp 484 5921
imp 5907 5922
all 5923
= 2 17
imp 5925 89
all 5926
imp 5927 89
imp 241 712
all 5929
all 5930
imp 5931 89
all 5932
imp 5933 89
imp 5928 5934
ind 5907
= 0 249
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 247 5941
imp 5942 89
imp 4365 5943
imp 241 5944
all 5945
all 5946
spec 5932 0 1209
= 174 17
imp 5949 89
all 5950
imp 5951 89
spec 186 5 1209
= 726 0
imp 5954 89
all 5955
imp 5956 89
imp 102 1429
imp 5957 5958
spec 1442 0 1443
spec 5959 5 5960
mp 241 5961 1209
spec 102 5 1209
mp 5928 5962 5963
mp 5952 5953 5964
intro 5965
dne 5966
intro 5967
intro 5968
gen 5969
gen 5970
mp 5947 5948 5971
intro 5972
intro 5973
mp 5935 5936 5974
mp 340 1209 1209
= 174 624
imp 5977 89
all 5978
imp 5979 89
imp 793 596
imp 5980 5981
all 5982
all 5983
imp 5984 89
all 5985
imp 5986 89
imp 4641 89
all 5988
imp 760 89
all 5990
imp 5991 89
= 784 249
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 247 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
all 6002
spec 396 425 1209
spec 6003 132 6004
spec 5992 5 6005
imp 4712 5667
imp 838 6007
all 6008
all 6009
imp 6010 89
all 6011
imp 6012 89
* 622 425
s 6014
= 174 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 17
= 5 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
imp 5779 5667
imp 744 6029
all 6030
all 6031
imp 6032 89
imp 6028 6033
imp 6034 89
imp 6035 89
all 6036
= 292 425
imp 6038 89
all 6039
imp 6040 89
= 59 573
imp 6042 89
all 6043
imp 6044 89
imp 5462 6045
imp 305 6046
all 6047
* 624 573
s 6049
= 174 6050
imp 6051 89
all 6052
imp 6053 89
* 1 6050
+ 6055 17
= 5 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
= 573 786
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 783 6068
imp 6069 89
= 117 786
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 783 6075
imp 6076 89
imp 6070 6077
imp 945 6078
all 6079
all 6080
imp 6081 89
imp 6063 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 5462 6087
imp 6048 6088
imp 6041 6089
= 292 573
imp 6091 89
all 6092
imp 6093 89
= 59 580
imp 6095 89
all 6096
imp 6097 89
imp 340 6098
imp 305 6099
all 6100
= 5 5236
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 5235 6106
imp 6107 89
= 580 4705
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 4703 6113
imp 6114 89
= 117 4705
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 4703 6120
imp 6121 89
imp 6115 6122
imp 572 6123
all 6124
all 6125
imp 6126 89
imp 6108 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 5605 6132
imp 6101 6133
imp 6094 6134
all 6135
= 751 582
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 579 6141
imp 6142 89
imp 6143 596
imp 572 6144
all 6145
all 6146
imp 6147 89
imp 568 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 340 6153
imp 561 6154
imp 554 6155
all 6156
all 6157
spec 612 5 1209
spec 6158 117 6159
spec 6136 17 6160
spec 6090 1 6161
mp 420 6162 1209
= 8 580
imp 6164 89
all 6165
imp 6166 89
imp 6167 6045
imp 305 6168
spec 6169 1 1209
mp 305 6170 1209
= 133 573
imp 6172 89
all 6173
imp 6174 89
= 25 425
imp 6176 89
all 6177
imp 6178 89
imp 2242 113
imp 6179 6180
spec 130 1 1209
spec 129 117 6182
spec 6181 425 6183
mp 424 6184 1209
mp 6175 6185 1209
mp 5605 6171 6186
intro 6187
intro 6188
gen 6189
mp 432 6163 6190
= 3802 132
imp 6192 89
all 6193
imp 6194 89
imp 3815 113
imp 4854 6196
spec 129 573 6182
spec 6197 117 6198
* 622 580
s 6200
= 7 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 5
= 751 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
= 8 751
imp 6215 89
all 6216
imp 6217 89
imp 6214 6218
= 8 784
imp 6220 89
all 6221
imp 6222 89
imp 793 6223
all 6224
= 8 1638
imp 6226 89
all 6227
imp 6228 89
imp 5224 6229
all 6230
all 6231
spec 617 573 1209
spec 6232 425 6233
spec 6225 17 6234
spec 6219 1 6235
mp 4641 6236 1209
mp 6167 6199 6237
mp 6195 6238 1209
mp 424 6191 6239
imp 4735 6077
imp 1526 6241
all 6242
all 6243
imp 6244 89
all 6245
imp 6246 89
spec 6245 1 1209
= 5 425
imp 6249 89
= 726 580
imp 6251 89
all 6252
imp 6253 89
= 573 5337
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 5336 6259
imp 6260 89
= 132 5337
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 5336 6266
imp 6267 89
imp 6261 6268
imp 6254 6269
= 425 4705
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 4703 6275
imp 6276 89
imp 6115 6277
imp 1066 6278
all 6279
spec 6280 5 1209
spec 6270 1 6281
mp 744 6282 1209
* 359 1638
s 6284
= 7 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 5
= 2243 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
imp 6298 6261
imp 6254 6299
imp 4759 6115
imp 1066 6301
all 6302
spec 6303 5 1209
spec 6300 1 6304
mp 744 6305 1209
mp 4712 6306 1209
mp 5779 6283 6307
intro 6308
= 25 573
imp 6310 89
all 6311
imp 6312 89
spec 4857 425 4858
spec 4864 425 4865
mp 838 6315 1209
mp 6313 6314 6316
mp 6250 6317 1209
mp 744 6309 6318
mp 5667 1209 6319
intro 6320
* 6 751
s 6322
= 174 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 17
= 132 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
subst 2363 5 425 1209 2365
* 834 784
s 6338
= 7 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 5
= 1638 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
* 1273 751
s 6353
= 7 6354
imp 6355 89
all 6356
imp 6357 89
* 1 6354
+ 6359 5
= 132 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6358 6365
imp 6366 89
= 623 6339
imp 6368 89
all 6369
imp 6370 89
+ 6344 132
= 1638 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6371 6377
imp 6378 89
* 1273 1638
s 6380
= 2078 6381
imp 6382 89
all 6383
imp 6384 89
* 1 6381
+ 6386 425
= 2243 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6385 6392
imp 6393 89
= 7 6381
imp 6395 89
all 6396
imp 6397 89
+ 6386 5
= 2243 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 3496
imp 6394 6407
* 1561 2243
s 6409
= 174 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 17
= 2543 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
= 7 6410
imp 6424 89
all 6425
imp 6426 89
+ 6415 5
= 2543 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 6435 109
imp 6423 6436
all 6437
* 359 2543
s 6439
= 174 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 17
= 4790 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
= 7 6440
imp 6454 89
all 6455
imp 6456 89
+ 6445 5
= 4790 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
imp 6465 109
imp 6453 6466
all 6467
all 6468
= 4811 523
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 521 6474
imp 6475 89
= 4811 678
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 677 6481
imp 6482 89
imp 6483 109
imp 6476 6484
all 6485
all 6486
all 6487
spec 691 784 1209
spec 6488 751 6489
spec 6469 425 6490
spec 6438 117 6491
spec 6408 1 6492
mp 6379 6493 1209
mp 6352 6494 1209
subst 6367 117 1 6495 1209
intro 6496
* 6 1638
s 6498
= 174 6499
imp 6500 89
all 6501
imp 6502 89
* 1 6499
+ 6504 17
= 2243 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6503 6510
imp 6511 89
= 1 573
refl 425
law 6514
subst 6513 425 5 6337 6515
subst 6512 5 425 6516 1209
mp 6352 6497 6517
subst 6336 425 5 6337 6518
mp 5667 1209 6519
intro 6520
mp 6250 6321 6521
intro 6522
dne 6523
intro 6524
intro 6525
gen 6526
gen 6527
mp 6010 6248 6528
intro 6529
intro 6530
mp 6032 1209 1209
intro 6532
intro 6533
mp 6034 1209 6534
intro 6535
dne 6536
mp 6032 6531 6537
intro 6538
mp 6028 1209 1209
intro 6540
intro 6541
mp 6034 1209 6542
intro 6543
dne 6544
mp 6028 6539 6545
intro 6546
mp 6035 6547 1209
mp 6247 1209 6548
intro 6549
gen 6550
mp 6037 6240 6551
intro 6552
dne 6553
mp 6013 1209 6554
intro 6555
gen 6556
mp 5989 6006 6557
intro 6558
dne 6559
mp 5987 1209 6560
intro 6561
gen 6562
mp 5905 5976 6563
intro 6564
dne 6565
intro 6566
= 25 173
imp 6568 89
all 6569
imp 6570 89
imp 191 113
imp 6571 6572
spec 129 198 6182
spec 6573 17 6574
spec 107 1 1209
mp 107 6575 6576
mp 484 6577 1209
mp 340 6567 6578
intro 6579
intro 6580
gen 6581
mp 5924 5975 6582
mp 5908 5911 6583
intro 6584
intro 6585
intro 6586
gen 6587
gen 6588
gen 6589
gen 6590
mp 725 5895 6591
intro 6592
+ 531 5
= 6594 425
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 677 6599
imp 6600 89
+ 531 17
= 6602 425
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 521 6607
imp 6608 89
= 726 6015
imp 6610 89
all 6611
imp 6612 89
* 6015 1
+ 6614 117
= 6615 573
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
= 7 6015
imp 6623 89
all 6624
imp 6625 89
+ 6614 5
= 6627 573
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6626 6632
imp 6633 89
imp 6634 2721
imp 6622 6635
* 6050 1
+ 6637 17
= 6638 580
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6054 6643
imp 6644 89
= 7 6050
imp 6646 89
all 6647
imp 6648 89
+ 6637 5
= 6650 580
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 109
imp 6645 6658
all 6659
= 648 751
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 647 6665
imp 6666 89
= 365 751
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 363 6672
imp 6673 89
imp 6674 109
imp 6667 6675
all 6676
all 6677
spec 667 132 1209
spec 6678 242 6679
spec 6660 5 6680
spec 6636 1 6681
+ 6020 5
= 573 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6626 6688
imp 6689 89
imp 6690 6634
* 575 1
+ 6692 5
= 6693 580
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 579 6698
imp 6699 89
imp 589 6700
all 6701
= 751 249
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 247 6707
imp 6708 89
= 379 751
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 247 6714
imp 6715 89
imp 6709 6716
all 6717
all 6718
spec 672 132 1209
spec 6719 117 6720
spec 6702 17 6721
spec 6691 5 6722
mp 530 6723 1209
mp 6609 6682 6724
spec 6691 1 6722
mp 685 6726 1209
mp 6601 6725 6727
intro 6728
intro 6729
gen 6730
gen 6731
gen 6732
gen 6733
gen 6734
mp 692 6593 6735
intro 6736
mp 247 1209 1209
intro 6738
intro 6739
mp 255 1209 6740
intro 6741
dne 6742
mp 247 1209 6743
mp 253 1209 1209
intro 6745
intro 6746
mp 255 1209 6747
intro 6748
dne 6749
spec 6604 1 1209
* 489 5
+ 6752 17
= 6753 1
= 1 425
refl 132
law 6756
subst 6755 132 249 1209 6757
= 6753 42
= 531 522
spec 66 243 1209
spec 6760 1 6761
refl 379
law 6763
subst 6759 378 248 6762 6764
subst 6754 249 132 6758 6765
mp 380 6751 6766
intro 6767
mp 6606 1209 6768
intro 6769
gen 6770
mp 252 6750 6771
intro 6772
dne 6773
mp 383 6744 6774
intro 6775
intro 6776
gen 6777
gen 6778
gen 6779
gen 6780
mp 673 6737 6781
intro 6782
imp 634 89
all 6784
+ 629 17
= 630 6786
= 2037 5713
= 132 117
imp 6788 6789
= 3172 13
= 425 5
imp 6791 6792
all 6793
spec 46 117 1209
spec 6794 17 6795
spec 6790 629 6796
+ 3497 132
= 6798 1
= 573 1
+ 3483 117
+ 3497 117
= 6801 6802
imp 340 2721
imp 126 6804
spec 219 5 1209
spec 6805 1 6806
= 726 624
imp 6808 89
all 6809
imp 6810 89
= 623 834
imp 6812 89
all 6813
imp 6814 89
+ 949 117
= 6816 573
+ 3483 132
= 6818 573
imp 6819 209
imp 6817 6820
imp 6815 6821
= 2078 1273
imp 6823 89
all 6824
imp 6825 89
+ 1070 132
= 6827 580
* 834 1
+ 6829 425
= 6830 580
imp 6831 209
imp 6828 6832
imp 6826 6833
all 6834
= 2090 1561
imp 6836 89
all 6837
imp 6838 89
+ 1274 425
= 6840 751
* 1273 1
+ 6842 17
= 6843 751
imp 6844 209
imp 6841 6845
imp 6839 6846
all 6847
all 6848
= 623 1602
imp 6850 89
all 6851
imp 6852 89
+ 1646 117
= 6854 784
* 1561 1
+ 6856 17
= 6857 784
imp 6858 209
imp 6855 6859
imp 6853 6860
all 6861
all 6862
all 6863
= 630 1638
= 633 1638
imp 6866 209
imp 6865 6867
imp 628 6868
all 6869
all 6870
all 6871
all 6872
spec 642 425 1209
spec 6873 132 6874
spec 6864 17 6875
spec 6849 117 6876
spec 6835 1 6877
spec 6822 5 6878
mp 6811 6879 1209
mp 634 6880 1209
mp 631 6881 1209
mp 113 6807 6882
= 2078 834
imp 6884 89
all 6885
imp 6886 89
= 6798 573
= 6801 573
imp 6889 340
imp 6888 6890
imp 6887 6891
= 2090 1273
imp 6893 89
all 6894
imp 6895 89
+ 1070 425
= 6897 580
+ 6829 132
= 6899 580
imp 6900 209
imp 6898 6901
imp 6896 6902
all 6903
= 2105 1561
imp 6905 89
all 6906
imp 6907 89
+ 1274 573
= 6909 751
imp 6910 6845
imp 6908 6911
all 6912
all 6913
spec 6864 117 6875
spec 6914 17 6915
spec 6904 5 6916
spec 6892 1 6917
mp 628 6918 1209
mp 631 6919 1209
mp 634 6920 1209
mp 209 6883 6921
subst 2363 5 1 6922 2365
subst 2298 1 5 6923 2300
refl 6786
law 6925
subst 6803 5 1 6924 6926
= 1 6816
refl 633
law 6929
subst 6928 633 425 1209 6930
subst 6800 633 6786 6927 6931
subst 6799 425 6786 6932 1209
mp 6787 6797 6933
mp 3495 1209 6934
intro 6935
gen 6936
mp 6785 1209 6937
intro 6938
dne 6939
mp 37 1209 6940
intro 6941
gen 6942
mp 651 1209 6943
intro 6944
dne 6945
intro 6946
mp 659 1209 1209
intro 6948
intro 6949
mp 661 1209 6950
intro 6951
dne 6952
mp 659 6947 6953
intro 6954
mp 363 1209 1209
intro 6956
intro 6957
mp 661 1209 6958
intro 6959
dne 6960
mp 363 6955 6961
intro 6962
mp 662 6963 1209
intro 6964
mp 652 1209 1209
intro 6966
intro 6967
mp 654 1209 6968
intro 6969
dne 6970
mp 652 6965 6971
intro 6972
mp 647 1209 1209
intro 6974
intro 6975
mp 654 1209 6976
intro 6977
dne 6978
mp 647 6973 6979
intro 6980
mp 655 6981 1209
intro 6982
intro 6983
gen 6984
gen 6985
gen 6986
gen 6987
mp 668 6783 6988
intro 6989
s 6798
+ 6991 1
= 6992 6798
imp 6993 89
all 6994
imp 6995 89
spec 186 630 1209
+ 6816 1
= 6998 6798
imp 6999 89
all 7000
imp 7001 89
= 6992 6816
imp 7003 89
all 7004
imp 7005 89
+ 1725 425
s 7007
+ 7008 1
+ 2095 132
= 7009 7010
imp 7011 89
all 7012
imp 7013 89
+ 7010 1
= 7015 5
imp 7016 89
all 7017
imp 7018 89
= 7009 5
imp 7020 89
all 7021
imp 7022 89
imp 7019 7023
imp 7014 7024
* 1273 132
+ 7026 573
s 7027
+ 7028 1
= 7029 17
imp 7030 89
all 7031
imp 7032 89
= 7029 5
imp 7034 89
all 7035
imp 7036 89
imp 113 7037
imp 7033 7038
all 7039
s 630
spec 130 7041 1209
spec 7040 633 7042
spec 7025 630 7043
+ 3497 624
+ 7045 1
= 7046 6816
imp 7047 89
all 7048
imp 7049 89
= 6992 7045
imp 7051 89
all 7052
imp 7053 89
+ 1725 834
= 7009 7055
imp 7056 89
all 7057
imp 7058 89
+ 7055 1
= 7060 5
imp 7061 89
all 7062
imp 7063 89
imp 7064 7023
imp 7059 7065
+ 629 622
spec 7040 7067 7042
spec 7066 633 7068
+ 3497 622
+ 7070 1
= 7071 7045
imp 7072 89
all 7073
imp 7074 89
= 6992 7070
imp 7076 89
all 7077
imp 7078 89
+ 1725 624
= 7009 7080
imp 7081 89
all 7082
imp 7083 89
+ 7080 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
imp 7089 7023
imp 7084 7090
+ 629 359
spec 7040 7092 7042
spec 7091 7067 7093
= 7041 7092
= 6991 1
imp 7096 7023
spec 115 7041 1209
spec 7097 7092 7098
= 1 7070
addS 629 117
law 7101
refl 7092
law 7103
subst 7100 7092 7041 7102 7104
mp 7095 7099 7105
mp 7079 7094 7106
+ 3497 1
= 7108 3497
imp 7109 89
all 7110
imp 7111 89
+ 1725 1
= 7113 1725
imp 7114 89
all 7115
imp 7116 89
= 2078 5
imp 7118 89
all 7119
imp 7120 89
+ 1725 5
= 7085 7122
imp 7123 89
all 7124
imp 7125 89
imp 7121 7126
imp 7117 7127
+ 7026 1
= 7129 7026
imp 7130 89
all 7131
imp 7132 89
+ 7026 17
+ 7134 1
+ 7026 5
= 7135 7136
imp 7137 89
all 7138
imp 7139 89
imp 113 7140
imp 7133 7141
all 7142
+ 5038 1
= 7144 117
imp 7145 89
all 7146
imp 7147 89
+ 5038 17
+ 7149 1
= 7150 140
imp 7151 89
all 7152
imp 7153 89
imp 113 7154
imp 7148 7155
all 7156
all 7157
spec 149 629 1209
spec 7158 629 7159
spec 7143 359 7160
spec 7128 622 7161
spec 97 629 1209
mp 7112 7162 7163
mp 628 7164 1209
mp 7075 7107 7165
mp 7054 7069 7166
+ 949 1
= 7168 6816
imp 7169 89
all 7170
imp 7171 89
= 7046 949
imp 7173 89
all 7174
imp 7175 89
= 7060 2095
imp 7177 89
all 7178
imp 7179 89
= 2096 5
imp 7181 89
all 7182
imp 7183 89
imp 7184 7064
imp 7180 7185
+ 7026 1273
+ 7187 1
= 7188 17
imp 7189 89
all 7190
imp 7191 89
= 7188 5
imp 7193 89
all 7194
imp 7195 89
imp 113 7196
imp 7192 7197
all 7198
spec 130 7067 1209
spec 7199 632 7200
spec 7186 633 7201
* 624 173
+ 7203 1
= 7204 949
imp 7205 89
all 7206
imp 7207 89
= 7046 7203
imp 7209 89
all 7210
imp 7211 89
* 834 359
= 7060 7213
imp 7214 89
all 7215
imp 7216 89
+ 7213 1
= 7218 5
imp 7219 89
all 7220
imp 7221 89
imp 7222 7064
imp 7217 7223
* 622 6
spec 7199 7225 7200
spec 7224 632 7226
= 7067 7225
= 7045 1
imp 7229 7064
spec 115 7067 1209
spec 7230 7225 7231
= 1 7203
mulS 622 5
law 7234
refl 7225
law 7236
subst 7233 7225 7067 7235 7237
mp 7228 7232 7238
mp 7212 7227 7239
= 7218 1070
imp 7241 89
all 7242
imp 7243 89
imp 1429 7244
imp 3974 7245
= 2105 1273
imp 7247 89
all 7248
imp 7249 89
= 2111 1274
imp 7251 89
all 7252
imp 7253 89
imp 113 7254
imp 7250 7255
all 7256
= 4937 117
imp 7258 89
all 7259
imp 7260 89
* 1561 17
+ 7262 1
= 7263 153
imp 7264 89
all 7265
imp 7266 89
imp 113 7267
imp 7261 7268
all 7269
all 7270
spec 162 622 1209
spec 7271 622 7272
spec 7257 6 7273
spec 7246 1 7274
mp 3970 7275 4007
mp 191 7276 1209
mp 7208 7240 7277
mp 7176 7202 7278
= 633 633
spec 7170 17 1209
mp 7280 7281 6930
intro 7282
mp 7172 7279 7283
mp 7050 7167 7284
mp 7006 7044 7285
= 633 630
= 6816 1
imp 7288 7019
spec 115 633 1209
spec 7289 630 7290
= 1 6798
refl 630
law 7293
subst 7292 630 425 1209 7294
subst 7288 425 630 7295 1209
mp 7287 7291 7296
mp 7002 7286 7297
mp 6996 6997 7298
intro 7299
mp 191 7300 2172
intro 7301
dne 7302
intro 7303
intro 7304
intro 7305
gen 7306
gen 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 643 6990 7312
intro 7313
imp 2298 89
spec 215 1 1209
spec 214 5 7316
imp 348 340
spec 211 5 1209
spec 7318 1 7319
mp 205 7320 1209
mp 209 7317 7321
imp 2721 126
spec 115 5 1209
spec 7323 1 7324
subst 2298 1 5 1209 2300
mp 109 7325 7326
mp 113 1209 7327
intro 7328
mp 7315 7322 7329
intro 7330
gen 7331
gen 7332
mp 621 7314 7333
intro 7334
+ 5 248
= 7336 132
spec 6177 248 1209
* 5 489
+ 17 7339
= 7340 1
spec 3045 248 3046
subst 7341 249 132 6758 7342
mp 7337 7338 7343
intro 7344
mp 6179 1209 7345
intro 7346
gen 7347
mp 252 6750 7348
intro 7349
dne 7350
intro 7351
gen 7352
gen 7353
gen 7354
gen 7355
mp 618 7335 7356
intro 7357
= 7 132
imp 7359 89
all 7360
imp 7361 89
* 6 425
s 7363
* 7364 1
* 6015 17
s 7366
= 7365 7367
imp 7368 89
all 7369
imp 7370 89
imp 7362 7371
all 7372
imp 7373 89
all 7374
imp 209 429
imp 305 7376
all 7377
* 6 573
s 7379
* 7380 1
* 4628 17
s 7382
= 7381 7383
imp 7384 89
all 7385
imp 7386 89
imp 484 7387
all 7388
imp 7389 89
all 7390
imp 7391 89
imp 7378 7392
imp 420 7393
spec 503 17 1209
spec 7394 5 7395
mp 554 7396 1209
mp 561 7397 1209
+ 6020 117
= 5 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 6613 7404
imp 7405 89
imp 760 5667
imp 744 7407
all 7408
all 7409
imp 7410 89
imp 7406 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
s 6752
* 488 425
+ 7418 17
* 7417 7419
+ 425 7420
= 7421 523
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 521 7426
imp 7427 89
* 6050 117
s 7429
* 6049 580
+ 7431 132
* 7430 7432
+ 580 7433
= 7434 582
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 579 7439
imp 7440 89
imp 589 7441
imp 572 7442
all 7443
all 7444
imp 7445 89
imp 7428 7446
imp 7447 89
s 378
* 242 132
+ 7450 5
* 7449 7451
+ 132 7452
spec 7414 7453 1209
= 25 488
imp 7455 89
all 7456
imp 7457 89
imp 126 4863
spec 180 5 1209
spec 7459 242 7460
= 133 488
imp 7462 89
all 7463
imp 7464 89
= 25 132
imp 7466 89
all 7467
imp 7468 89
= 118 425
imp 7470 89
all 7471
imp 7472 89
imp 2242 126
imp 7473 7474
= 133 17
imp 7476 89
all 7477
imp 7478 89
imp 113 696
imp 7479 7480
all 7481
spec 130 5 1209
spec 7482 117 7483
spec 7475 242 7484
mp 7469 7485 1209
+ 4527 1
= 7487 488
imp 7488 89
all 7489
imp 7490 89
= 133 4527
imp 7492 89
all 7493
imp 7494 89
* 51 425
= 2238 7496
imp 7497 89
all 7498
imp 7499 89
+ 7496 1
= 7501 5
imp 7502 89
all 7503
imp 7504 89
imp 7505 2242
imp 7500 7506
= 5466 17
imp 7508 89
all 7509
imp 7510 89
imp 113 5470
imp 7511 7512
all 7513
spec 130 117 1209
spec 7514 1463 7515
spec 7507 242 7516
= 117 1463
imp 3496 2242
spec 115 117 1209
spec 7519 1463 7520
= 1 4527
spec 56 117 1209
refl 1463
law 7524
subst 7522 1463 117 7523 7525
mp 7518 7521 7526
mp 7495 7517 7527
= 133 132
imp 7529 89
all 7530
imp 7531 89
= 7501 629
imp 7533 89
all 7534
imp 7535 89
imp 2242 7536
imp 2374 7537
= 292 624
imp 7539 89
all 7540
imp 7541 89
+ 1477 1
= 7543 949
imp 7544 89
all 7545
imp 7546 89
imp 113 7547
imp 7542 7548
all 7549
= 7543 153
imp 7551 89
all 7552
imp 7553 89
imp 113 7554
imp 554 7555
all 7556
all 7557
spec 162 51 1209
spec 7558 173 7559
spec 7550 117 7560
spec 7538 117 7561
mp 2370 7562 2383
spec 97 117 1209
mp 7532 7563 7564
mp 7491 7528 7565
mp 7465 7486 7566
mp 7458 7461 7567
mp 521 1209 7568
* 1 7451
+ 7570 132
* 7571 243
+ 7572 5
= 7453 7573
spec 7423 7571 1209
s 531
* 7576 7419
+ 425 7577
* 1 7419
+ 7579 425
* 7580 489
+ 7581 17
= 7578 7582
s 6614
* 6014 573
+ 7585 5
* 7584 7586
+ 573 7587
* 1 7586
+ 7589 573
* 7590 6015
+ 7591 5
= 7588 7592
all 7593
s 6637
* 6049 17
+ 7596 5
* 7595 7597
+ 17 7598
* 1 7597
+ 7600 17
* 7601 6050
+ 7602 5
= 7599 7603
all 7604
all 7605
spec 516 242 1209
spec 7606 132 7607
spec 7594 5 7608
spec 7583 1 7609
mp 7574 7575 7610
intro 7611
mp 7425 7569 7612
intro 7613
mp 7428 1209 7614
= 6692 7433
imp 7616 89
all 7617
imp 7618 89
* 5199 1
= 7620 5
imp 7621 89
all 7622
imp 7623 89
+ 751 5
= 7625 5236
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 5235 7630
imp 7631 89
imp 7624 7632
imp 5243 7633
+ 7585 117
* 7367 7635
= 174 5245
imp 7637 89
all 7638
imp 7639 89
+ 5250 17
= 784 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
* 5245 1
= 7649 5
imp 7650 89
all 7651
imp 7652 89
+ 784 5
= 7654 7641
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7640 7659
imp 7660 89
imp 7653 7661
imp 7648 7662
all 7663
= 174 5787
imp 7665 89
all 7666
imp 7667 89
+ 5792 17
= 1638 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
* 5787 1
= 7677 5
imp 7678 89
all 7679
imp 7680 89
+ 1638 5
= 7682 7669
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7668 7687
imp 7688 89
imp 7681 7689
imp 7676 7690
all 7691
all 7692
= 2243 523
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 521 7698
imp 7699 89
+ 2243 5
= 7701 523
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 521 7706
imp 7707 89
imp 535 7708
imp 7700 7709
all 7710
all 7711
all 7712
spec 549 573 1209
spec 7713 425 7714
spec 7693 5 7715
spec 7664 1 7716
spec 7634 7636 7717
mp 589 7718 1209
= 6692 7430
imp 7720 89
all 7721
imp 7722 89
* 834 580
s 7724
* 7725 132
s 7726
= 7620 7727
imp 7728 89
all 7729
imp 7730 89
* 7727 5
= 7620 7732
imp 7733 89
all 7734
imp 7735 89
imp 7731 7736
= 7649 17
imp 7738 89
all 7739
imp 7740 89
= 7649 69
imp 7742 89
all 7743
imp 7744 89
imp 7741 7745
all 7746
spec 325 7364 1209
spec 7747 7367 7748
spec 7737 7635 7749
= 7 573
imp 7751 89
all 7752
imp 7753 89
* 6 580
s 7755
* 7756 1
= 7757 7727
imp 7758 89
all 7759
imp 7760 89
imp 7754 7761
spec 7762 5 1209
mp 572 7763 1209
mp 7723 7750 7764
mp 7619 7719 7765
intro 7766
intro 7767
gen 7768
gen 7769
mp 7445 7615 7770
intro 7771
mp 7448 7454 7772
intro 7773
mp 7416 1209 7774
intro 7775
gen 7776
mp 7375 7398 7777
intro 7778
dne 7779
intro 7780
intro 7781
intro 7782
gen 7783
gen 7784
gen 7785
gen 7786
mp 613 7358 7787
intro 7788
mp 521 1209 1209
intro 7790
intro 7791
mp 529 1209 7792
intro 7793
dne 7794
mp 521 1209 7795
mp 527 1209 1209
intro 7797
intro 7798
mp 529 1209 7799
intro 7800
dne 7801
+ 573 17
= 7803 7399
imp 7804 89
all 7805
imp 7806 89
= 6614 17
imp 7808 89
all 7809
+ 6055 132
= 2428 7811
imp 7812 89
all 7813
imp 7814 89
* 8 6015
+ 7816 117
= 7803 7817
spec 7813 8 1209
* 18 6050
+ 7820 132
= 5713 7821
* 5 6015
+ 7823 117
= 1 580
refl 573
law 7826
subst 7825 573 7824 1209 7827
* 17 6050
+ 7829 132
+ 7830 1
= 7831 7821
* 6050 5
= 1 7833
refl 6614
law 7835
subst 7834 6614 17 1209 7836
subst 3499 17 6614 7837 3507
+ 7830 7833
= 7839 1
* 132 425
* 1 7841
* 5 7841
* 5 425
+ 7844 117
+ 7843 7845
+ 5 7846
+ 3109 7847
+ 7842 7848
+ 1 7849
= 1 7821
= 7821 1
+ 7843 7844
+ 5 7853
+ 3109 7854
+ 7842 7855
+ 1 7856
+ 7857 117
* 425 573
* 5 7859
* 5 573
* 17 7859
* 17 573
+ 7862 7863
+ 17 7864
+ 7861 7865
+ 7860 7866
+ 5 7867
+ 7868 132
= 7869 1
+ 7856 117
+ 1 7871
+ 7867 132
+ 5 7873
= 7874 8
= 7873 1
+ 7855 117
+ 7842 7877
+ 7866 132
+ 7860 7879
+ 7860 1
= 7880 7881
= 7879 1
+ 7854 117
+ 3109 7884
+ 7865 132
+ 7861 7886
+ 7861 1
= 7887 7888
= 7886 1
+ 7853 117
+ 5 7891
+ 7864 132
+ 17 7893
= 7894 25
+ 7864 1
+ 7863 1
+ 7862 7897
= 7896 7898
* 573 580
* 117 7900
+ 7901 5
+ 7902 1
+ 7901 8
= 7903 7904
all 7905
spec 23 7843 1209
spec 7906 7844 7907
spec 7899 117 7908
refl 7892
law 7910
subst 7895 7891 7846 7909 7911
+ 7865 1
+ 17 7896
= 7913 7914
spec 2989 7853 2990
spec 7915 117 7916
subst 7890 7892 7847 7912 7917
refl 7885
law 7919
subst 7889 7884 7847 7918 7920
+ 7866 1
+ 7861 7913
= 7922 7923
* 17 580
+ 7925 5
+ 7926 1
+ 7925 8
= 7927 7928
all 7929
spec 23 3109 1209
spec 7930 7854 7931
spec 7924 117 7932
subst 7883 7885 7848 7921 7933
refl 7878
law 7935
subst 7882 7877 7848 7934 7936
+ 7867 1
+ 7860 7922
= 7938 7939
* 17 7900
+ 7941 5
+ 7942 1
+ 7941 8
= 7943 7944
all 7945
spec 23 7842 1209
spec 7946 7855 7947
spec 7940 117 7948
subst 7876 7878 7849 7937 7949
refl 7872
law 7951
subst 7875 7871 7849 7950 7952
+ 7868 1
+ 5 7938
= 7954 7955
spec 23 1 1209
spec 22 7856 7957
spec 7956 117 7958
subst 7870 7872 7850 7953 7959
= 7821 2037
= 7820 1
+ 7841 425
+ 51 7963
* 13 7964
+ 5 17
+ 7859 573
+ 51 7967
* 7966 7968
= 7969 1
+ 7842 3109
+ 1 7971
+ 7972 7854
+ 7860 7861
+ 5 7974
+ 7975 7865
= 7976 1
+ 7971 7854
+ 1 7978
+ 7974 7865
+ 5 7980
= 7981 8
+ 7974 1
+ 7860 7888
= 7983 7984
spec 7946 3109 7947
spec 7985 7854 7986
refl 7979
law 7988
subst 7982 7978 7856 7987 7989
+ 7975 1
+ 5 7983
= 7991 7992
spec 22 7971 7957
spec 7993 7854 7994
subst 7977 7979 7857 7990 7995
* 1 7964
* 5 7964
+ 7997 7998
* 5 7968
* 17 7968
+ 8000 8001
= 8002 1
+ 7972 7998
+ 7975 8001
= 8005 7991
= 8001 1
* 5 7963
+ 3223 8008
* 17 51
* 17 7967
+ 8010 8011
= 8012 1
+ 5 8008
+ 17 8011
= 8015 25
+ 7859 1
* 17 8017
+ 7862 70
= 8018 8019
* 117 8
+ 153 314
= 8021 8022
all 8023
spec 74 5 1209
spec 8024 7841 8025
spec 8020 425 8026
refl 8014
law 8028
subst 8016 8008 7853 8027 8029
+ 1 8011
= 8012 8031
spec 53 5 1209
refl 8009
law 8034
subst 8032 3223 5 8033 8035
subst 8013 8014 7854 8030 8036
* 17 292
+ 8010 70
= 8038 8039
spec 8024 51 8025
spec 8040 7963 8041
subst 8007 8009 7854 8037 8042
refl 8004
law 8044
subst 8006 7998 7854 8043 8045
+ 1 8001
= 8002 8047
= 8000 1
* 1 7963
+ 52 8050
* 5 7967
+ 3223 8052
= 8053 1
+ 1 8050
+ 5 8052
= 8056 8
* 5 8017
+ 7860 59
= 8058 8059
spec 73 7841 3233
spec 8060 425 8061
refl 8055
law 8063
subst 8057 8050 7971 8062 8064
+ 1 8052
= 8053 8066
refl 8051
law 8068
subst 8067 52 1 3241 8069
subst 8054 8055 7972 8065 8070
spec 3248 7963 3249
subst 8049 8051 7972 8071 8072
refl 7999
law 8074
subst 8048 7997 7972 8073 8075
subst 8003 8004 7973 8046 8076
* 7966 1
+ 59 70
= 8078 8079
spec 80 1 1209
spec 79 5 8081
spec 8080 7964 8082
subst 7970 7999 7973 8077 8083
subst 7970 7973 7857 7996 8084
* 13 6015
* 7966 6050
= 8087 8078
= 6050 1
+ 7963 51
+ 7967 51
= 8091 1
+ 51 425
+ 7841 8093
+ 7859 292
+ 51 8017
= 8095 8096
+ 7900 8
+ 7900 1
+ 5 8099
= 8098 8100
all 8101
spec 34 7841 1209
spec 8102 51 8103
spec 8097 425 8104
+ 7841 3169
+ 573 51
+ 7859 8107
= 8108 8017
+ 1 573
= 5466 8110
spec 15 425 1209
spec 8111 51 8112
refl 8106
law 8114
subst 8109 3169 8093 8113 8115
+ 7967 1
+ 7859 5466
= 8117 8118
+ 7900 5
+ 8120 1
= 8121 8098
all 8122
spec 23 7841 1209
spec 8123 425 8124
spec 8119 51 8125
subst 8092 8106 8094 8116 8126
subst 8092 8094 7964 8105 8127
s 7963
= 1 8091
+ 7963 0
s 8131
+ 7967 0
s 8133
= 8134 198
add0 7963
law 8136
refl 8132
law 8138
subst 8135 8131 7963 8137 8139
addS 7963 0
law 8141
subst 8092 8132 8129 8140 8142
refl 8090
law 8144
subst 8130 8090 8129 8143 8145
= 6050 198
= 6049 1
* 2003 425
* 8093 573
= 8150 1
+ 425 7841
spec 8111 7841 8112
+ 7496 7841
* 51 573
+ 8155 7859
+ 1 7859
= 8156 8157
spec 56 425 1209
refl 8154
law 8160
subst 8158 7496 425 8159 8161
* 8093 1
+ 55 2536
= 8163 8164
spec 2028 132 2029
spec 8165 425 8166
subst 8151 8154 8152 8162 8167
subst 8151 8152 7963 8153 8168
* 1 573
= 6049 8170
= 624 1
= 1 3169
= 3169 1
= 2690 198
add0 132
law 8176
refl 2047
law 8178
subst 8175 2046 132 8177 8179
addS 132 0
law 8181
subst 8174 2047 622 8180 8182
refl 2041
law 8184
subst 8173 2041 622 8183 8185
subst 8172 2041 2003 3175 8186
refl 6014
law 8188
subst 8171 622 2003 8187 8189
subst 8148 8149 7963 8169 8190
refl 6015
law 8192
subst 8147 6014 7963 8191 8193
subst 8089 8129 8090 8146 8194
subst 8089 8090 7964 8128 8195
refl 8086
law 8197
subst 8088 6015 7964 8196 8198
= 7820 6055
spec 3045 1 3046
refl 7816
law 8202
subst 8200 8 13 8201 8203
subst 7962 8086 7965 8199 8204
subst 7962 7965 7857 8085 8205
refl 7817
law 8207
subst 7961 7816 7857 8206 8208
subst 7852 7858 7850 7960 8209
subst 7851 7817 7850 8210 8208
+ 7847 7972
+ 7863 132
+ 7862 8213
+ 17 8214
+ 8215 7975
= 8216 1
+ 3109 7846
+ 7842 8218
+ 1 8219
+ 5 8220
+ 7861 8214
+ 7860 8222
+ 5 8223
+ 17 8224
= 8225 1
+ 5 8219
+ 1 8227
+ 17 8223
+ 5 8229
= 8230 8
= 8229 1
+ 5 8218
+ 7842 8233
+ 17 8222
+ 7860 8235
= 8236 7881
+ 17 7888
+ 7861 25
= 8238 8239
spec 2975 3109 2976
spec 8240 7846 8241
refl 8234
law 8243
subst 8237 8233 7848 8242 8244
+ 17 7881
+ 7860 25
= 8246 8247
spec 2975 7842 2976
spec 8248 8218 8249
subst 8232 8234 7849 8245 8250
refl 8228
law 8252
subst 8231 8227 7849 8251 8253
spec 2975 1 2976
spec 32 8219 8255
subst 8226 8228 7850 8254 8256
+ 7846 7972
+ 5 8258
+ 8214 7975
+ 17 8260
= 8261 25
= 8260 1
+ 3109 7845
+ 7842 8264
+ 1 8265
+ 7843 8266
+ 7861 8213
+ 7860 8268
+ 5 8269
+ 7862 8270
= 8271 1
+ 7843 8265
+ 1 8273
+ 7862 8269
+ 5 8275
= 8276 8
= 8275 1
+ 7843 8264
+ 7842 8279
+ 7862 8268
+ 7860 8281
= 8282 7881
+ 7862 7888
+ 7862 1
+ 7861 8285
= 8284 8286
+ 7901 1
+ 5 8288
= 7904 8289
all 8290
spec 34 7843 1209
spec 8291 3109 8292
spec 8287 7845 8293
refl 8280
law 8295
subst 8283 8279 8218 8294 8296
+ 7862 7881
+ 7860 8285
= 8298 8299
spec 8291 7842 8292
spec 8300 8264 8301
subst 8278 8280 8219 8297 8302
refl 8274
law 8304
subst 8277 8273 8219 8303 8305
+ 7862 8
+ 5 8285
= 8307 8308
spec 8291 1 8292
spec 8309 8265 8310
subst 8272 8274 8220 8306 8311
+ 7845 7972
+ 7843 8313
+ 8213 7975
+ 7862 8315
= 8316 8285
= 8315 1
+ 3109 117
+ 7842 8319
+ 1 8320
+ 7844 8321
+ 7861 132
+ 7860 8323
+ 5 8324
+ 7863 8325
= 8326 1
+ 7844 8320
+ 1 8328
+ 7863 8324
+ 5 8330
= 8331 8
= 8330 1
+ 7844 8319
+ 7842 8334
+ 7863 8323
+ 7860 8336
= 8337 7881
+ 7863 7888
+ 7861 7897
= 8339 8340
* 117 580
+ 8342 8
+ 8342 1
+ 5 8344
= 8343 8345
all 8346
spec 34 7844 1209
spec 8347 3109 8348
spec 8341 117 8349
refl 8335
law 8351
subst 8338 8334 8264 8350 8352
+ 7863 7881
+ 7860 7897
= 8354 8355
spec 8347 7842 8348
spec 8356 8319 8357
subst 8333 8335 8265 8353 8358
refl 8329
law 8360
subst 8332 8328 8265 8359 8361
+ 7863 8
+ 5 7897
= 8363 8364
spec 8347 1 8348
spec 8365 8320 8366
subst 8327 8329 8266 8362 8367
+ 117 7972
+ 7844 8369
+ 132 7975
+ 7863 8371
= 8372 7897
= 8371 1
+ 117 7971
+ 1 8375
+ 132 7974
+ 5 8377
= 8378 8
= 8377 1
+ 117 3109
+ 7842 8381
+ 132 7861
+ 7860 8383
= 8384 7881
spec 2038 3109 2039
refl 8382
law 8387
subst 8385 8381 8319 8386 8388
+ 132 7881
+ 7860 133
= 8390 8391
spec 3037 7842 3038
spec 8392 3109 8393
subst 8380 8382 8320 8389 8394
refl 8376
law 8396
subst 8379 8375 8320 8395 8397
spec 3037 1 3038
spec 3164 7971 8399
subst 8374 8376 8321 8398 8400
refl 8370
law 8402
subst 8373 8369 8321 8401 8403
+ 8213 1
+ 7863 133
= 8405 8406
+ 8342 5
+ 8408 1
= 8409 8343
all 8410
spec 23 7844 1209
spec 8411 117 8412
spec 8407 7972 8413
subst 8318 8370 8322 8404 8414
subst 8318 8322 8266 8368 8415
refl 8314
law 8417
subst 8317 8313 8266 8416 8418
+ 8214 1
+ 7862 8405
= 8420 8421
spec 7906 7845 7907
spec 8422 7972 8423
subst 8263 8314 8267 8419 8424
subst 8263 8267 8220 8312 8425
refl 8259
law 8427
subst 8262 8258 8220 8426 8428
+ 8215 1
+ 17 8420
= 8430 8431
spec 2989 7846 2990
spec 8432 7972 8433
subst 8217 8259 8221 8429 8434
subst 8217 8221 7850 8257 8435
+ 7847 6614
+ 8215 7833
= 8438 8430
= 7833 1
* 7964 1
* 7968 5
= 8442 1
* 7963 1
+ 55 8444
* 7967 5
+ 223 8446
= 8447 1
+ 1 8444
+ 5 8446
= 8450 8
= 8446 1
* 7841 1
+ 8453 2536
* 7859 5
* 573 5
+ 8455 8456
= 8457 1
+ 7842 2536
+ 7860 8456
= 8460 7881
= 3267 8170
spec 66 425 1209
spec 8462 1 8463
refl 8459
law 8465
subst 8461 2536 3109 8464 8466
+ 1 8456
= 8457 8468
= 8455 1
* 132 3109
* 425 7861
= 8472 1
* 1861 425
* 7844 1
* 5 2536
= 8475 8476
spec 86 1 1209
spec 85 132 8478
spec 8477 425 8479
* 1860 425
* 2097 573
= 8482 8170
refl 8481
law 8484
subst 8483 1860 1861 3112 8485
= 1 8482
* 2097 1
* 425 59
= 8488 8489
* 8456 1
* 573 59
= 8491 8492
all 8493
spec 86 132 1209
spec 8494 1 8495
spec 8490 425 8496
subst 8487 8481 8471 8497 8485
subst 8473 8481 8474 8486 8498
subst 8473 8474 7842 8480 8499
* 132 2536
* 425 8456
= 8502 2536
refl 8501
law 8504
subst 8503 2536 3109 8464 8505
* 7859 1
* 425 3267
= 8507 8508
spec 8494 425 8495
spec 8509 1 8510
subst 8470 8501 8471 8506 8511
subst 8470 8471 7842 8500 8512
refl 8454
law 8514
subst 8469 8453 7842 8513 8515
subst 8458 8459 7971 8467 8516
* 7967 1
+ 8507 3267
= 8518 8519
* 8120 1
* 7900 1
+ 8522 59
= 8521 8523
all 8524
spec 80 7841 1209
spec 8525 425 8526
spec 8520 1 8527
subst 8452 8454 7971 8517 8528
refl 8449
law 8530
subst 8451 8444 7971 8529 8531
+ 1 8446
= 8447 8533
refl 8445
law 8535
subst 8534 55 1 3143 8536
subst 8448 8449 7972 8532 8537
* 7968 1
+ 55 8518
= 8539 8540
spec 2028 7963 2029
spec 8541 1 8542
subst 8443 8445 7972 8538 8543
= 7833 64
subst 8545 6015 7964 8196 7836
subst 8440 8441 7972 8544 8546
refl 8437
law 8548
subst 8439 6614 7972 8547 8549
+ 1 7833
= 7839 8551
= 7830 1
= 7830 2037
= 7829 1
= 7829 70
refl 7823
law 8557
subst 8556 6015 7964 8196 8558
subst 8555 7998 7854 8043 8559
refl 7824
law 8561
subst 8554 7823 7854 8560 8562
subst 8553 7884 7847 7918 8563
+ 7824 6614
refl 8565
law 8566
subst 8552 7824 7847 8564 8567
subst 7840 8437 8212 8550 8568
subst 7840 8212 7850 8436 8569
subst 7840 7850 7817 8211 8570
subst 7832 6614 17 7838 8571
subst 7822 7824 573 7828 8572
mp 7818 7819 8573
intro 8574
mp 7815 1209 8575
intro 8576
gen 8577
mp 7810 1209 8578
intro 8579
dne 8580
mp 7807 1209 8581
intro 8582
gen 8583
mp 526 7802 8584
intro 8585
dne 8586
mp 540 7796 8587
intro 8588
intro 8589
intro 8590
gen 8591
gen 8592
gen 8593
gen 8594
gen 8595
mp 550 7789 8596
intro 8597
* 132 117
+ 8599 17
* 727 8600
+ 117 8601
= 8602 1
* 1 1847
* 17 117
* 1 8605
* 117 117
* 17 8607
* 1 8608
+ 17 8605
+ 5 8610
+ 8609 8611
+ 8606 8612
+ 8604 8613
+ 64 8614
* 5 8600
+ 8616 117
* 8617 622
+ 8618 17
= 1 8619
= 8619 1
+ 8609 8610
+ 8606 8622
+ 8604 8623
+ 64 8624
+ 8625 5
* 5 17
* 5 1852
* 117 132
* 5 8629
* 132 132
* 117 8631
* 5 8632
+ 117 8629
+ 8633 8634
+ 8630 8635
+ 8628 8636
+ 8627 8637
+ 8638 17
= 8639 1
+ 8624 5
+ 64 8641
+ 8637 17
+ 8627 8643
+ 8627 1
= 8644 8645
= 8643 1
+ 8623 5
+ 8604 8648
+ 8636 17
+ 8628 8650
+ 8628 1
= 8651 8652
= 8650 1
+ 8622 5
+ 8606 8655
+ 8635 17
+ 8630 8657
+ 8630 1
= 8658 8659
= 8657 1
+ 8610 5
+ 8609 8662
+ 8634 17
+ 8633 8664
+ 8633 1
= 8665 8666
= 8664 1
+ 5 8605
+ 17 8669
+ 117 25
+ 17 118
= 8671 8672
spec 3165 5 3166
spec 8673 8605 8674
+ 8605 5
+ 17 8676
+ 8629 17
+ 117 8678
= 8679 118
+ 8629 1
+ 1 8629
= 8681 8682
spec 15 8605 1209
spec 8683 5 8684
refl 8677
law 8686
subst 8680 8676 8669 8685 8687
+ 8634 1
+ 117 8681
= 8689 8690
spec 3184 8605 3185
spec 8691 5 8692
subst 8668 8677 8670 8688 8693
subst 8668 8670 8611 8675 8694
refl 8663
law 8696
subst 8667 8662 8611 8695 8697
+ 8635 1
+ 8633 8689
= 8699 8700
* 425 425
* 132 8702
* 17 8703
+ 8704 5
+ 8705 1
+ 8704 8
= 8706 8707
all 8708
spec 23 8609 1209
spec 8709 8610 8710
spec 8701 5 8711
subst 8661 8663 8612 8698 8712
refl 8656
law 8714
subst 8660 8655 8612 8713 8715
+ 8636 1
+ 8630 8699
= 8717 8718
* 17 7841
+ 8720 5
+ 8721 1
+ 8720 8
= 8722 8723
all 8724
spec 23 8606 1209
spec 8725 8622 8726
spec 8719 5 8727
subst 8654 8656 8613 8716 8728
refl 8649
law 8730
subst 8653 8648 8613 8729 8731
+ 8637 1
+ 8628 8717
= 8733 8734
* 117 425
* 17 8736
+ 8737 5
+ 8738 1
+ 8737 8
= 8739 8740
all 8741
spec 23 8604 1209
spec 8742 8623 8743
spec 8735 5 8744
subst 8647 8649 8614 8732 8745
refl 8642
law 8747
subst 8646 8641 8614 8746 8748
+ 8638 1
+ 8627 8733
= 8750 8751
+ 8676 1
+ 8605 8
= 8753 8754
all 8755
spec 23 64 1209
spec 8756 8624 8757
spec 8752 5 8758
subst 8640 8642 8615 8749 8759
= 8619 42
= 8618 1
+ 8606 17
+ 64 8763
* 8764 2001
+ 8630 117
+ 8627 8766
* 8767 2003
= 8768 1
+ 64 8604
+ 8770 8623
+ 8627 8628
+ 8772 1
+ 8627 8652
= 8773 8774
spec 8756 8604 8757
spec 8775 8623 8776
* 64 2001
* 8763 2001
+ 8778 8779
* 8627 2003
* 8766 2003
+ 8781 8782
= 8783 1
+ 8770 8779
+ 8772 8782
= 8786 8773
= 8782 1
+ 8606 8609
+ 8789 8610
+ 8630 8633
+ 8791 1
+ 8630 8666
= 8792 8793
spec 8725 8609 8726
spec 8794 8610 8795
* 8606 2001
* 17 2001
+ 8797 8798
* 8630 2003
* 117 2003
+ 8800 8801
= 8802 1
+ 8789 8798
+ 8791 8801
= 8805 8792
= 8801 1
+ 8010 8605
* 117 51
+ 8809 8629
= 8810 8682
spec 53 17 1209
refl 8808
law 8813
subst 8811 8010 17 8812 8814
* 117 292
+ 8809 314
= 8816 8817
* 132 8
+ 2083 1860
= 8819 8820
all 8821
spec 74 17 1209
spec 8822 51 8823
spec 8818 117 8824
subst 8807 8808 8610 8815 8825
refl 8804
law 8827
subst 8806 8798 8610 8826 8828
+ 1 8801
= 8802 8830
= 8800 1
* 8606 51
* 8606 117
+ 8833 8834
* 8630 51
* 8630 132
+ 8836 8837
= 8838 1
+ 8606 8834
+ 8630 8837
= 8841 8659
= 8837 1
* 8605 117
* 1 8844
* 8629 132
* 5 8846
= 8847 59
* 8629 1
* 117 1860
= 8849 8850
* 2083 1
* 132 59
= 8852 8853
all 8854
spec 86 17 1209
spec 8855 117 8856
spec 8851 117 8857
refl 8845
law 8859
subst 8848 8844 8608 8858 8860
* 8630 1
* 5 8849
= 8862 8863
spec 85 8605 8478
spec 8864 117 8865
subst 8843 8845 8609 8861 8866
refl 8840
law 8868
subst 8842 8834 8609 8867 8869
+ 1 8837
= 8838 8871
spec 53 8606 1209
refl 8835
law 8874
subst 8872 8833 8606 8873 8875
subst 8839 8840 8789 8870 8876
* 8630 292
+ 8836 8862
= 8878 8879
* 8720 8
* 8720 5
* 8720 1
+ 8882 8883
= 8881 8884
all 8885
spec 74 8606 1209
spec 8886 51 8887
spec 8880 117 8888
subst 8832 8835 8789 8877 8889
refl 8799
law 8891
subst 8831 8797 8789 8890 8892
subst 8803 8804 8790 8829 8893
* 8766 1
+ 8862 314
= 8895 8896
* 8721 1
+ 8883 59
= 8898 8899
all 8900
spec 80 8606 1209
spec 8901 17 8902
spec 8897 2001 8903
subst 8788 8799 8790 8894 8904
subst 8788 8790 8623 8796 8905
refl 8785
law 8907
subst 8787 8779 8623 8906 8908
+ 1 8782
= 8783 8910
= 8781 1
* 64 51
* 64 117
+ 8913 8914
* 8627 51
* 8627 132
+ 8916 8917
= 8918 1
+ 64 8914
+ 8627 8917
= 8921 8645
* 8627 1
* 5 70
= 8923 8924
spec 85 5 8478
spec 8925 117 8926
refl 8920
law 8928
subst 8922 8914 8604 8927 8929
+ 1 8917
= 8918 8931
spec 53 64 1209
refl 8915
law 8934
subst 8932 8913 64 8933 8935
subst 8919 8920 8770 8930 8936
* 8627 292
+ 8916 8923
= 8938 8939
* 8605 8
* 8605 5
* 8605 1
+ 8942 8943
= 8941 8944
all 8945
spec 74 64 1209
spec 8946 51 8947
spec 8940 117 8948
subst 8912 8915 8770 8937 8949
refl 8780
law 8951
subst 8911 8778 8770 8950 8952
subst 8784 8785 8771 8909 8953
* 8767 1
+ 8923 8895
= 8955 8956
* 8676 1
+ 8943 59
= 8958 8959
all 8960
spec 80 64 1209
spec 8961 8763 8962
spec 8957 2001 8963
subst 8769 8780 8771 8954 8964
subst 8769 8771 8625 8777 8965
* 8764 359
* 8767 622
= 8968 8955
refl 8967
law 8970
subst 8969 359 2001 2060 8971
* 1 622
= 8618 8973
= 8617 1
+ 64 8606
+ 8976 17
+ 8627 8630
+ 8978 1
+ 8627 8659
= 8979 8980
spec 8756 8606 8757
spec 8981 17 8982
= 8617 5713
= 8616 1
* 1 8669
* 5 25
+ 8627 59
= 8987 8988
spec 73 5 3233
spec 8989 8605 8990
= 8616 59
= 8600 1
= 8600 42
spec 1862 17 1863
refl 506
law 8996
subst 8994 409 8605 8995 8997
subst 8993 8676 8669 8685 8998
refl 509
law 9000
subst 8992 506 8669 8999 9001
subst 8985 8986 8976 8991 9002
refl 510
law 9004
subst 8984 509 8976 9003 9005
subst 8975 8977 8764 8983 9006
refl 511
law 9008
subst 8974 510 8764 9007 9009
subst 8762 8967 8765 8972 9010
subst 8762 8765 8625 8966 9011
refl 512
law 9013
subst 8761 511 8625 9012 9014
subst 8621 8626 8615 8760 9015
subst 8620 512 8615 9016 9014
+ 8609 8669
+ 8606 9018
+ 8604 9019
+ 64 9020
+ 17 9021
+ 17 8629
+ 8633 9023
+ 8630 9024
+ 8628 9025
+ 8627 9026
+ 117 9027
= 9028 1
+ 17 9020
+ 64 9030
+ 117 9026
+ 8627 9032
= 9033 8645
= 9032 1
+ 17 9019
+ 8604 9036
+ 117 9025
+ 8628 9038
= 9039 8652
= 9038 1
+ 17 9018
+ 8606 9042
+ 117 9024
+ 8630 9044
= 9045 8659
= 9044 1
+ 8609 8670
+ 117 9023
+ 8633 9049
= 9050 8666
refl 9048
law 9052
subst 9051 8670 8611 8675 9053
+ 117 8666
+ 8633 118
= 9055 9056
spec 3165 8609 3166
spec 9057 8669 9058
subst 9047 9048 8612 9054 9059
refl 9043
law 9061
subst 9046 9042 8612 9060 9062
+ 117 8659
+ 8630 118
= 9064 9065
spec 3165 8606 3166
spec 9066 9018 9067
subst 9041 9043 8613 9063 9068
refl 9037
law 9070
subst 9040 9036 8613 9069 9071
+ 117 8652
+ 8628 118
= 9073 9074
spec 3165 8604 3166
spec 9075 9019 9076
subst 9035 9037 8614 9072 9077
refl 9031
law 9079
subst 9034 9030 8614 9078 9080
+ 117 8645
+ 8627 118
= 9082 9083
spec 3165 64 3166
spec 9084 9020 9085
subst 9029 9031 8615 9081 9086
= 8602 118
= 8601 1
+ 1 3118
+ 51 9090
* 9091 8669
* 5 132
+ 5 9093
+ 51 9094
* 9095 9023
= 9096 1
+ 8604 8789
+ 64 9098
+ 8669 9099
+ 8628 8791
+ 8627 9101
+ 9023 9102
= 9103 1
+ 8609 8605
+ 8606 9105
+ 8604 9106
+ 64 9107
+ 5 9108
+ 8633 8629
+ 8630 9110
+ 8628 9111
+ 8627 9112
+ 17 9113
= 9114 1
+ 5 9107
+ 64 9116
+ 17 9112
+ 8627 9118
= 9119 8645
= 9118 1
+ 5 9106
+ 8604 9122
+ 17 9111
+ 8628 9124
= 9125 8652
= 9124 1
+ 5 9105
+ 8606 9128
+ 17 9110
+ 8630 9130
= 9131 8659
+ 17 8666
+ 8633 25
= 9133 9134
spec 2975 8609 2976
spec 9135 8605 9136
refl 9129
law 9138
subst 9132 9128 9018 9137 9139
+ 17 8659
+ 8630 25
= 9141 9142
spec 2975 8606 2976
spec 9143 9105 9144
subst 9127 9129 9019 9140 9145
refl 9123
law 9147
subst 9126 9122 9019 9146 9148
+ 17 8652
+ 8628 25
= 9150 9151
spec 2975 8604 2976
spec 9152 9106 9153
subst 9121 9123 9020 9149 9154
refl 9117
law 9156
subst 9120 9116 9020 9155 9157
+ 17 8645
+ 8627 25
= 9159 9160
spec 2975 64 2976
spec 9161 9107 9162
subst 9115 9117 9021 9158 9163
+ 8605 9099
+ 5 9165
+ 8629 9102
+ 17 9167
= 9168 25
= 9167 1
+ 8605 9098
+ 64 9171
+ 8629 9101
+ 8627 9173
= 9174 8645
= 9173 1
+ 8605 8789
+ 8604 9177
+ 8629 8791
+ 8628 9179
= 9180 8652
= 9179 1
+ 8605 8609
+ 8606 9183
+ 8629 8633
+ 8630 9185
= 9186 8659
spec 8683 8609 8684
refl 9184
law 9189
subst 9187 9183 9105 9188 9190
+ 8629 8659
+ 8630 8681
= 9192 9193
+ 7841 8
+ 7841 1
+ 5 9196
= 9195 9197
all 9198
spec 34 8605 1209
spec 9199 8606 9200
spec 9194 8609 9201
subst 9182 9184 9106 9191 9202
refl 9178
law 9204
subst 9181 9177 9106 9203 9205
+ 8629 8652
+ 8628 8681
= 9207 9208
spec 9199 8604 9200
spec 9209 8789 9210
subst 9176 9178 9107 9206 9211
refl 9172
law 9213
subst 9175 9171 9107 9212 9214
+ 8629 8645
+ 8627 8681
= 9216 9217
spec 9199 64 9200
spec 9218 9098 9219
subst 9170 9172 9108 9215 9220
refl 9166
law 9222
subst 9169 9165 9108 9221 9223
+ 9023 1
+ 17 8681
= 9225 9226
spec 2989 8605 2990
spec 9227 9099 9228
subst 9104 9166 9109 9224 9229
subst 9104 9109 9021 9164 9230
* 51 8669
* 9090 8669
+ 9232 9233
* 51 9023
* 9094 9023
+ 9235 9236
= 9237 1
+ 8669 9233
+ 9023 9236
= 9240 9225
= 9236 1
+ 8604 8609
+ 8976 9243
+ 8628 8633
+ 8978 9245
= 9246 1
+ 8606 9243
+ 64 9248
+ 8630 9245
+ 8627 9250
= 9251 8645
+ 8630 8652
+ 8628 8659
= 9253 9254
+ 8720 1
+ 5 9256
= 8723 9257
all 9258
spec 34 8606 1209
spec 9259 8604 9260
spec 9255 8609 9261
refl 9249
law 9263
subst 9252 9248 9098 9262 9264
spec 8981 9243 8982
subst 9247 9249 9099 9265 9266
* 3118 8669
+ 8986 9268
* 5 9023
* 9093 9023
+ 9270 9271
= 9272 1
+ 8976 9268
+ 8978 9271
= 9275 8979
= 9271 1
* 3118 5
* 3118 8605
+ 9278 9279
* 9093 17
* 9093 8629
+ 9281 9282
= 9283 1
+ 8604 9279
+ 8628 9282
= 9286 8652
= 9282 1
* 117 8605
* 1 9289
* 132 8629
* 5 9291
= 9292 59
= 9291 1
* 409 117
* 8599 132
= 9296 1861
refl 9295
law 9298
subst 9297 409 8605 8995 9299
= 1 9296
* 8599 1
* 132 314
= 9302 9303
all 8490
spec 86 117 1209
spec 9305 17 9306
spec 9304 117 9307
subst 9301 9295 9289 9308 9299
subst 9294 9295 8844 9300 9309
subst 9294 8844 8608 8858 9310
refl 9290
law 9312
subst 9293 9289 8608 9311 9313
* 9093 1
* 5 1860
= 9315 9316
spec 85 117 8478
spec 9317 8605 9318
subst 9288 9290 8609 9314 9319
refl 9285
law 9321
subst 9287 9279 8609 9320 9322
+ 1 9282
= 9283 9324
= 9281 1
* 1 153
* 5 151
= 9328 59
refl 9327
law 9330
subst 9329 153 1847 1864 9331
spec 9317 5 9318
subst 9326 9327 8604 9332 9333
refl 9280
law 9335
subst 9325 9278 8604 9334 9336
subst 9284 9285 9243 9323 9337
* 9093 25
+ 9281 9315
= 9339 9340
* 17 425
* 9342 8
* 9342 5
* 9342 1
+ 9344 9345
= 9343 9346
all 9347
spec 74 3118 1209
spec 9348 5 9349
spec 9341 8605 9350
subst 9277 9280 9243 9338 9351
refl 9274
law 9353
subst 9276 9268 9243 9352 9354
+ 1 9271
= 9272 9356
refl 9269
law 9358
subst 9357 8986 8976 8991 9359
subst 9273 9274 9244 9355 9360
* 9094 1
+ 59 9315
= 9362 9363
spec 79 3118 8081
spec 9364 8669 9365
subst 9242 9269 9244 9361 9366
subst 9242 9244 9099 9267 9367
refl 9239
law 9369
subst 9241 9233 9099 9368 9370
+ 1 9236
= 9237 9372
= 9235 1
* 51 8605
+ 223 9375
* 51 8629
+ 1477 9377
= 9378 1
+ 5 9375
+ 17 9377
= 9381 25
spec 56 8605 1209
refl 9380
law 9384
subst 9382 9375 8605 9383 9385
+ 1 9377
= 9378 9387
refl 9376
law 9389
subst 9388 223 5 1450 9390
subst 9379 9380 8669 9386 9391
* 51 25
+ 1477 55
= 9393 9394
* 51 8
+ 223 55
= 9396 9397
all 9398
spec 74 51 1209
spec 9399 5 9400
spec 9395 8605 9401
subst 9374 9376 8669 9392 9402
refl 9234
law 9404
subst 9373 9232 8669 9403 9405
subst 9238 9239 9100 9371 9406
* 9095 1
+ 55 9362
= 9408 9409
spec 2028 9090 2029
spec 9410 8669 9411
subst 9097 9234 9100 9407 9412
subst 9097 9100 9021 9231 9413
* 9091 506
* 9095 8600
= 9416 9408
refl 9415
law 9418
subst 9417 506 8669 8999 9419
* 1 8600
= 8601 9421
= 727 1
+ 9090 51
+ 9094 51
= 9425 1
+ 51 3118
+ 1 9427
+ 5 292
+ 51 8
= 9429 9430
spec 34 1 1209
spec 33 51 9432
spec 9431 3118 9433
+ 3118 51
+ 1 9435
+ 9093 51
+ 5 9437
= 9438 8
+ 9093 1
+ 1 9093
= 9440 9441
spec 15 3118 1209
spec 9442 51 9443
refl 9436
law 9445
subst 9439 9435 9427 9444 9446
+ 9094 1
+ 5 9440
= 9448 9449
spec 22 3118 7957
spec 9450 51 9451
subst 9426 9436 9428 9447 9452
subst 9426 9428 9091 9434 9453
s 9090
= 1 9425
+ 9090 0
s 9457
+ 9094 0
s 9459
= 9460 198
add0 9090
law 9462
refl 9458
law 9464
subst 9461 9457 9090 9463 9465
addS 9090 0
law 9467
subst 9426 9458 9455 9466 9468
refl 9424
law 9470
subst 9456 9424 9455 9469 9471
= 727 198
= 629 1
* 2001 1
* 2003 5
= 9476 1
+ 55 314
+ 223 2083
= 9479 1
+ 1 314
+ 5 2083
= 9482 8
spec 1862 1 1863
refl 9481
law 9485
subst 9483 314 3118 9484 9486
+ 1 2083
= 9479 9488
refl 9478
law 9490
subst 9489 55 1 3143 9491
subst 9480 9481 9090 9487 9492
spec 2023 1 2030
subst 9477 9478 9090 9493 9494
= 629 64
refl 364
law 9497
subst 9496 359 2001 2060 9498
subst 9474 9475 9090 9495 9499
refl 505
law 9501
subst 9473 364 9090 9500 9502
subst 9423 9455 9424 9472 9503
subst 9423 9424 9091 9454 9504
refl 507
law 9506
subst 9422 505 9091 9505 9507
subst 9089 9415 9092 9420 9508
subst 9089 9092 9021 9414 9509
refl 508
law 9511
subst 9088 507 9021 9510 9512
subst 8603 9022 8615 9087 9513
subst 8603 8615 512 9017 9514
gen 9515
gen 9516
gen 9517
gen 9518
mp 517 8598 9519
intro 9520
imp 484 7371
all 9522
imp 9523 89
all 9524
imp 9525 89
imp 209 9526
all 9527
spec 9527 1 1209
spec 97 1 1209
mp 97 9529 9530
intro 9531
imp 363 7371
all 9533
imp 9534 89
all 9535
imp 9536 89
imp 440 9537
imp 9527 9538
all 9539
= 7 0
imp 9541 89
all 9542
imp 9543 89
imp 9544 495
all 9545
imp 9546 89
all 9547
imp 9548 89
imp 102 9549
ind 9527
* 6 117
s 9552
* 9553 1
* 243 0
s 9555
= 9554 9556
imp 9557 89
all 9558
imp 9559 89
imp 9544 9560
all 9561
spec 9547 0 1209
spec 186 1 1209
imp 102 191
imp 241 9565
= 726 17
imp 9567 89
all 9568
imp 9569 89
imp 113 1429
imp 9570 9571
all 9572
spec 130 198 1209
spec 9573 0 9574
spec 9566 1 9575
mp 9544 9576 1209
mp 102 9577 4249
mp 185 9564 9578
intro 9579
dne 9580
intro 9581
gen 9582
mp 9562 9563 9583
intro 9584
intro 9585
mp 9550 9551 9586
spec 6573 5 6574
mp 107 9588 6576
mp 440 9589 1209
mp 209 1209 9590
= 7 622
imp 9592 89
all 9593
imp 9594 89
* 6050 17
s 9596
= 7381 9597
imp 9598 89
all 9599
imp 9600 89
imp 9595 9601
all 9602
imp 9603 89
all 9604
imp 9605 89
* 445 5
= 9607 7584
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
= 118 117
imp 9614 89
all 9615
imp 9616 89
* 575 5
= 9618 7595
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 7362 9625
imp 7532 9626
imp 6048 9627
imp 6041 9628
imp 5605 6098
imp 305 9630
all 9631
* 746 5
s 7620
= 9633 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 440 9641
imp 6179 9642
imp 9632 9643
imp 6094 9644
all 9645
= 292 580
imp 9647 89
all 9648
imp 9649 89
= 59 751
imp 9651 89
all 9652
imp 9653 89
imp 424 9654
imp 305 9655
all 9656
* 779 5
* 5319 1
s 9659
= 9658 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 440 9667
imp 436 9668
imp 9657 9669
imp 9650 9670
all 9671
all 9672
spec 461 117 1209
spec 9673 17 9674
spec 9646 17 9675
spec 9629 5 9676
mp 420 9677 1209
mp 432 9678 1209
spec 97 17 1209
mp 9617 9679 9680
mp 801 9681 1209
= 7 624
imp 9683 89
all 9684
imp 9685 89
* 7725 17
s 9687
= 7757 9688
imp 9689 89
all 9690
imp 9691 89
imp 9686 9692
all 9693
imp 9694 89
all 9695
imp 9696 89
= 7 834
imp 9698 89
all 9699
imp 9700 89
* 6323 1
* 6354 17
s 9703
= 9702 9704
imp 9705 89
all 9706
imp 9707 89
imp 9701 9708
all 9709
imp 9710 89
all 9711
imp 9712 89
* 132 9688
+ 9714 17
* 7725 9715
s 9716
= 7757 9717
imp 9718 89
all 9719
imp 9720 89
imp 9686 9721
all 9722
* 17 7584
+ 9724 1
spec 9711 9725 1209
* 779 1
= 9727 5
imp 9728 89
all 9729
imp 9730 89
s 7833
* 7430 9732
* 117 9732
+ 9734 5
* 6050 9735
s 9736
= 1 9717
* 7725 1
s 9739
* 132 9740
+ 9741 1
* 7725 9742
s 9743
* 7727 9740
= 9744 9745
* 6354 1
s 9747
* 5 9748
+ 9749 1
* 6354 9750
s 9751
* 6354 5
s 9753
* 9754 9748
= 9752 9755
all 9756
spec 472 6050 1209
spec 9757 117 9758
spec 9746 5 9759
refl 9737
law 9761
subst 9738 9737 9733 9760 9762
= 1 132
imp 9764 89
* 7727 9688
= 7757 9766
imp 9767 89
all 9768
imp 9769 89
* 6354 425
s 9771
= 9727 9772
imp 9773 89
all 9774
imp 9775 89
* 9772 5
= 9727 9777
imp 9778 89
all 9779
imp 9780 89
imp 9776 9781
= 7677 17
imp 9783 89
all 9784
imp 9785 89
= 7677 69
imp 9787 89
all 9788
imp 9789 89
imp 9786 9790
all 9791
* 198 573
s 9793
spec 325 9794 1209
spec 9792 7430 9795
spec 9782 9732 9796
= 7 425
imp 9798 89
all 9799
imp 9800 89
= 9702 9772
imp 9802 89
all 9803
imp 9804 89
imp 7754 9805
spec 9806 1 1209
spec 214 132 7316
spec 328 1 1209
spec 327 132 9809
mp 9686 9810 1209
mp 5462 9808 9811
mp 9765 9812 1209
mp 9801 9807 9813
mp 7761 9797 9814
mp 9770 1209 9815
intro 9816
* 6354 117
s 9818
* 9772 9819
= 9702 9820
imp 9821 89
all 9822
imp 9823 89
subst 2298 1 132 1209 2300
* 834 751
s 9826
* 9827 1
= 9828 5
imp 9829 89
all 9830
imp 9831 89
* 9732 7430
= 1 9766
* 7727 1
* 1 7727
= 9835 9836
spec 66 7430 1209
spec 9837 9732 9838
refl 9733
law 9840
subst 9834 9733 9833 9839 9841
* 5289 1
= 9843 9688
imp 9844 89
all 9845
imp 9846 89
= 9828 9819
imp 9848 89
all 9849
imp 9850 89
* 9819 5
= 9828 9852
imp 9853 89
all 9854
imp 9855 89
imp 9851 9856
* 1273 784
s 9858
* 9859 1
= 9860 17
imp 9861 89
all 9862
imp 9863 89
= 9860 69
imp 9865 89
all 9866
imp 9867 89
imp 9864 9868
all 9869
spec 325 5260 1209
spec 9870 9732 9871
spec 9857 7430 9872
* 5260 17
= 9874 9732
spec 9845 17 1209
mp 9875 9876 1209
intro 9877
mp 9847 9873 9878
subst 9832 9833 9733 9842 9879
subst 9824 132 1 9825 9880
mp 9770 1209 9881
intro 9882
mp 9765 9817 9883
intro 9884
dne 9885
subst 9731 9733 9737 9763 9886
intro 9887
gen 9888
mp 9723 9726 9889
intro 9890
mp 9713 1209 9891
intro 9892
gen 9893
mp 9610 1209 9894
intro 9895
dne 9896
mp 9697 1209 9897
intro 9898
gen 9899
mp 9613 9682 9900
intro 9901
dne 9902
mp 9606 1209 9903
intro 9904
gen 9905
mp 9525 9591 9906
intro 9907
dne 9908
intro 9909
intro 9910
gen 9911
mp 9540 9587 9912
mp 9528 9532 9913
intro 9914
intro 9915
gen 9916
gen 9917
mp 504 9521 9918
intro 9919
* 17 1813
+ 9921 5
* 117 9922
s 9923
= 9924 1
* 17 17
* 5 9926
* 1 9927
+ 2033 8627
+ 9928 9929
+ 51 9930
s 409
* 9932 1813
= 1 9933
= 9933 1
+ 51 8627
+ 51 2033
* 9936 9937
+ 51 8605
* 9939 1848
= 9940 1
+ 9928 8627
+ 9937 9942
* 5 8608
+ 9944 8605
+ 1848 9945
= 9946 1
+ 2033 9942
+ 51 9948
+ 1847 9945
+ 51 9950
= 9951 292
+ 9944 1
+ 1847 9953
+ 9944 3107
= 9954 9955
+ 1852 8
+ 5 1853
= 9957 9958
all 9959
spec 34 2033 1209
spec 9960 9928 9961
spec 9956 8627 9962
refl 9949
law 9964
subst 9952 9948 9930 9963 9965
+ 1848 1
+ 51 3107
= 9967 9968
+ 2024 1
= 9970 9430
all 9971
spec 23 51 1209
spec 9972 2033 9973
spec 9969 9942 9974
subst 9947 9949 9931 9966 9975
* 51 9937
* 8627 9937
+ 9977 9978
* 51 1848
* 8605 1848
+ 9980 9981
= 9982 1
+ 9937 9978
+ 1848 9981
= 9985 9967
= 9981 1
+ 8627 9928
+ 8605 1
+ 1 8605
= 9989 9990
spec 15 8627 1209
spec 9991 9928 9992
* 8627 2033
+ 8916 9994
* 8605 51
* 8605 1847
+ 9996 9997
= 9998 1
+ 8627 9994
+ 8605 9997
= 10001 9989
= 9997 1
* 1 9926
* 5 10004
* 5 8607
* 17 10006
= 10007 1
* 64 9926
spec 8925 9926 8926
* 59 9926
* 69 8607
* 1 8607
= 10012 10013
= 70 2033
spec 66 5 1209
spec 10015 1 10016
refl 10011
law 10018
subst 10014 59 64 10017 10019
= 1 10012
* 153 1
* 117 59
= 10022 10023
all 10024
spec 86 5 1209
spec 10025 1 10026
spec 84 9926 10027
subst 10021 10011 10005 10028 10019
subst 10008 10011 10009 10020 10029
subst 10008 10009 9928 10010 10030
* 17 2033
* 5 10032
* 117 1847
* 17 10034
= 10035 70
= 10034 1
* 2033 17
* 1847 1
* 5 314
= 10039 10040
spec 85 17 8478
spec 10041 17 10042
* 70 17
* 153 117
= 10045 3118
refl 10044
law 10047
subst 10046 70 2033 3121 10048
= 1 10045
spec 8855 1 8856
spec 10024 17 10051
subst 10050 10044 10032 10052 10048
subst 10037 10044 10038 10049 10053
subst 10037 10038 10004 10043 10054
refl 10033
law 10056
subst 10036 10032 10004 10055 10057
* 17 314
= 8943 10059
spec 10025 17 10026
spec 10060 2033 10061
subst 10003 10033 10005 10058 10062
subst 10003 10005 9928 10031 10063
refl 10000
law 10065
subst 10002 9994 9928 10064 10066
+ 1 9997
= 9998 10068
spec 53 8627 1209
refl 9995
law 10071
subst 10069 8916 8627 10070 10072
subst 9999 10000 9988 10067 10073
* 8605 292
+ 9996 8943
= 10075 10076
* 8629 8
* 8629 5
+ 10079 8849
= 10078 10080
all 10081
spec 74 8627 1209
spec 10082 51 10083
spec 10077 2033 10084
subst 9987 9995 9988 10074 10085
subst 9987 9988 9942 9993 10086
refl 9984
law 10088
subst 9986 9978 9942 10087 10089
+ 1 9981
= 9982 10091
= 9980 1
* 51 2033
+ 2136 10094
* 51 1847
+ 2136 10096
= 10097 1
+ 51 10094
+ 51 10096
= 10100 292
spec 56 2033 1209
refl 10099
law 10103
subst 10101 10094 2033 10102 10104
+ 1 10096
= 10097 10106
refl 10095
law 10108
subst 10107 2136 51 2137 10109
subst 10098 10099 9937 10105 10110
* 51 292
+ 2136 55
= 10112 10113
spec 9399 51 9400
spec 10114 2033 10115
subst 10093 10095 9937 10111 10116
refl 9979
law 10118
subst 10092 9977 9937 10117 10119
subst 9983 9984 9943 10090 10120
* 9939 1
+ 55 8943
= 10122 10123
spec 2028 8627 2029
spec 10124 9937 10125
subst 9941 9979 9943 10121 10126
subst 9941 9943 9931 9976 10127
* 9936 463
* 9939 1813
= 10130 10122
= 1813 1
+ 2033 51
+ 1 1847
= 3107 10134
spec 15 2033 1209
spec 10135 51 10136
s 2033
= 1 1851
= 1851 1
+ 2033 0
s 10141
= 1875 198
add0 2033
law 10144
refl 10142
law 10146
subst 10143 10141 2033 10145 10147
addS 2033 0
law 10149
subst 10140 10142 10138 10148 10150
refl 10133
law 10152
subst 10139 10133 10138 10151 10153
= 1813 198
refl 463
law 10156
subst 10155 70 2033 3121 10157
subst 10132 10138 10133 10154 10158
subst 10132 10133 9937 10137 10159
refl 10129
law 10161
subst 10131 463 9937 10160 10162
* 1 1813
= 9933 10164
= 9932 1
+ 8627 51
spec 9991 51 9992
s 8627
+ 8605 51
= 1 10170
= 10170 1
+ 8627 0
s 10173
+ 8605 0
s 10175
= 10176 198
add0 8627
law 10178
refl 10174
law 10180
subst 10177 10173 8627 10179 10181
addS 8627 0
law 10183
subst 10172 10174 10169 10182 10184
refl 10167
law 10186
subst 10171 10167 10169 10185 10187
= 9932 198
spec 3119 5 3120
refl 468
law 10191
subst 10189 69 8627 10190 10192
subst 10166 10169 10167 10188 10193
subst 10166 10167 9936 10168 10194
refl 469
law 10196
subst 10165 468 9936 10195 10197
subst 9935 10129 9938 10163 10198
subst 9935 9938 9931 10128 10199
subst 9934 469 9931 10200 10197
+ 9930 51
+ 1847 8605
+ 9944 10203
+ 10204 51
= 10205 1
+ 51 9929
+ 9928 10207
+ 9944 292
+ 51 9953
= 10209 10210
* 17 8632
+ 10212 8
+ 10212 1
+ 5 10214
= 10213 10215
all 10216
spec 34 9928 1209
spec 10217 51 10218
spec 10211 9929 10219
+ 9929 51
+ 9928 10221
+ 10203 51
+ 9944 10223
= 10224 9953
= 10223 1
+ 2033 9936
+ 1847 292
= 10228 9968
spec 9960 51 9961
spec 10229 8627 10230
+ 2033 10167
+ 1847 10170
= 10233 3107
refl 10232
law 10235
subst 10234 10167 9936 10168 10236
+ 10203 1
+ 1847 9989
= 10238 10239
+ 1852 5
+ 10241 1
= 10242 9957
all 10243
spec 23 2033 1209
spec 10244 8627 10245
spec 10240 51 10246
subst 10226 10232 10227 10237 10247
subst 10226 10227 10207 10231 10248
refl 10222
law 10250
subst 10225 10221 10207 10249 10251
+ 10204 1
+ 9944 10238
= 10253 10254
+ 10212 5
+ 10256 1
= 10257 10213
all 10258
spec 23 9928 1209
spec 10259 9929 10260
spec 10255 51 10261
subst 10206 10222 10208 10252 10262
subst 10206 10208 9931 10220 10263
s 9930
= 1 10205
+ 9930 0
s 10267
+ 10204 0
s 10269
= 10270 198
add0 9930
law 10272
refl 10268
law 10274
subst 10271 10267 9930 10273 10275
addS 9930 0
law 10277
subst 10206 10268 10265 10276 10278
refl 10202
law 10280
subst 10266 10202 10265 10279 10281
= 9924 198
= 9923 1
* 1 8627
+ 10285 5
+ 1 10286
* 17 10287
* 5 8605
+ 10289 17
+ 5 10290
* 117 10291
= 10292 1
* 17 10286
+ 70 10294
* 117 10290
+ 153 10296
= 10297 1
+ 2033 10294
+ 1847 10296
= 10300 3107
= 10296 1
* 17 10285
+ 10303 69
* 117 10289
+ 10305 409
= 10306 1
+ 9928 69
+ 9944 409
= 10309 9953
refl 10308
law 10311
subst 10310 69 8627 10190 10312
+ 1 409
= 10306 10314
= 10305 1
* 17 8627
* 1 10317
* 5 9289
= 10319 59
= 9289 1
* 8627 17
spec 10060 17 10061
* 69 17
= 9295 3118
refl 10324
law 10326
subst 10325 69 8627 10190 10327
= 1 9295
* 409 1
* 117 70
= 10330 10331
spec 8855 5 8856
spec 10332 17 10333
subst 10329 10324 10317 10334 10327
subst 10321 10324 10322 10328 10335
subst 10321 10322 9927 10323 10336
refl 10318
law 10338
subst 10320 10317 9927 10337 10339
* 2033 8627
spec 10041 8627 10042
* 70 8627
* 153 8605
= 10344 8606
refl 10343
law 10346
subst 10345 70 2033 3121 10347
= 1 10344
spec 10024 8627 10051
subst 10349 10343 10303 10350 10347
subst 10316 10343 10341 10348 10351
subst 10316 10341 10318 10342 10352
subst 10316 10318 9928 10340 10353
refl 10304
law 10355
subst 10315 10303 9928 10354 10356
subst 10307 10308 9942 10313 10357
+ 10289 1
* 117 10359
+ 10305 314
= 10360 10361
spec 8822 10285 8823
spec 10362 5 10363
subst 10302 10304 9942 10358 10364
refl 10299
law 10366
subst 10301 10294 9942 10365 10367
+ 1 10296
= 10297 10369
refl 10295
law 10371
subst 10370 70 2033 3121 10372
subst 10298 10299 9948 10368 10373
spec 8822 1 8823
spec 8023 10286 10375
subst 10293 10295 9948 10374 10376
subst 10293 9948 9930 9963 10377
= 9923 314
= 9922 1
+ 10286 1
+ 10290 5
= 10382 1
+ 10285 13
+ 10289 8
+ 5 10359
= 10385 10386
* 17 8629
+ 10388 8
+ 10388 1
+ 5 10390
= 10389 10391
all 10392
spec 34 10285 1209
spec 10393 1 10394
spec 10387 5 10395
+ 10285 8
+ 10289 18
= 10398 10359
refl 10397
law 10400
subst 10399 8 13 8201 10401
+ 10290 1
+ 10289 25
= 10403 10404
+ 10388 5
+ 10406 1
= 10407 10389
all 10408
spec 23 10285 1209
spec 10409 5 10410
spec 10405 1 10411
subst 10383 10397 10384 10402 10412
subst 10383 10384 10287 10396 10413
= 9922 13
= 9921 1
* 5 9937
* 17 1848
= 10418 1
+ 5 10285
spec 3045 10285 3046
* 5 2033
+ 3223 10422
* 17 1847
+ 8010 10424
= 10425 1
+ 5 10422
+ 17 10424
= 10428 25
= 10424 1
* 64 17
spec 8925 17 8926
* 59 17
* 69 117
= 10434 3118
refl 10433
law 10436
subst 10435 59 64 10017 10437
= 1 10434
spec 84 17 10027
subst 10439 10433 10422 10440 10437
subst 10430 10433 10431 10438 10441
subst 10430 10431 10285 10432 10442
refl 10427
law 10444
subst 10429 10422 10285 10443 10445
+ 1 10424
= 10425 10447
refl 10423
law 10449
subst 10448 3223 5 8033 10450
subst 10426 10427 10420 10446 10451
spec 8040 2033 8041
subst 10419 10423 10420 10452 10453
subst 10419 10420 10286 10421 10454
= 9921 70
refl 464
law 10457
subst 10456 463 9937 10160 10458
subst 10416 10417 10286 10455 10459
refl 465
law 10461
subst 10415 464 10286 10460 10462
subst 10380 10381 10287 10414 10463
refl 466
law 10465
subst 10379 465 10287 10464 10466
subst 10284 10288 9930 10378 10467
refl 467
law 10469
subst 10283 466 9930 10468 10470
subst 9925 10265 10202 10282 10471
subst 9925 10202 9931 10264 10472
subst 9925 9931 469 10201 10473
gen 10474
gen 10475
gen 10476
mp 473 9920 10477
intro 10478
* 4628 5
* 5260 1
s 10481
= 10480 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
= 58 425
imp 10490 89
all 10491
spec 6047 198 1209
spec 296 1 1209
mp 296 10493 10494
= 118 132
imp 10496 89
all 10497
imp 10498 89
imp 696 191
imp 5899 10500
spec 9573 17 9574
spec 10501 117 10502
+ 198 5
= 10504 17
spec 482 5 1209
+ 6 17
= 10507 1
+ 51 13
+ 173 5
= 1 10510
= 10510 1
+ 3022 5
= 10513 1
+ 51 18
= 10515 292
refl 9430
law 10517
subst 10516 8 13 8201 10518
+ 3022 1
= 10520 2970
spec 9972 5 9973
spec 10521 1 10522
subst 10514 9430 10509 10519 10523
= 10510 13
refl 7
law 10526
subst 10525 6 2024 3066 10527
subst 10512 9970 10509 10524 10528
subst 10511 7 10509 10529 10527
+ 292 5
spec 9972 1 9973
spec 9971 5 10532
= 10507 42
= 6 1
spec 15 1 1209
spec 14 51 10536
= 1 3044
= 3044 1
+ 1 0
s 10540
= 3052 198
add0 1
law 10543
refl 10541
law 10545
subst 10542 10540 1 10544 10546
addS 1 0
law 10548
subst 10539 10541 198 10547 10549
refl 1858
law 10551
subst 10538 1858 198 10550 10552
subst 10535 1858 292 10537 10553
refl 10504
law 10555
subst 10534 198 292 10554 10556
subst 10508 10531 10509 10533 10557
subst 10508 10509 7 10530 10558
subst 10508 7 17 1209 10559
mp 10505 10506 10560
intro 10561
mp 484 10503 10562
mp 10499 10563 1209
mp 7362 10495 10564
* 6201 5
s 9843
= 10566 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
* 4628 1
* 4627 4627
* 4627 10576
s 10577
= 10575 10578
imp 10579 89
all 10580
= 292 4627
imp 10582 89
all 10583
imp 10584 89
spec 407 441 1209
spec 2380 425 2381
mp 2370 10587 2383
mp 6094 10588 1209
mp 10585 10586 10589
* 624 751
s 10591
* 10592 5
s 9828
= 10593 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
* 622 6200
* 1769 10602
+ 10603 5
* 6201 10604
= 10605 10567
imp 10606 89
all 10607
imp 10608 89
* 359 4627
* 1812 10610
+ 10611 1
spec 10599 10612 1209
* 4628 10612
* 5260 10611
s 10615
= 10614 10616
spec 10607 10611 1209
= 10605 1
* 4628 10611
+ 10620 10575
* 6201 10603
+ 10622 10566
= 10623 1
+ 10620 10578
* 6200 6200
* 6200 10626
s 10627
+ 10622 10628
= 10629 1
* 574 10611
s 10631
+ 10620 10632
* 5198 10603
s 10634
+ 10622 10635
= 10636 1
+ 4628 574
* 10638 10611
s 10639
+ 6201 5198
* 10641 10603
s 10642
* 1 10603
s 10644
= 10643 10645
= 1 5289
= 5289 1
+ 359 173
* 10649 573
s 10650
+ 622 359
* 10652 580
s 10653
= 10654 1
+ 4627 574
s 10656
= 1 10641
+ 6201 1
+ 6200 1
s 10660
= 10659 10661
spec 11 4627 1209
spec 10662 574 10663
refl 10638
law 10665
subst 10658 10638 10657 10664 10666
= 10654 198
* 10652 1
+ 632 364
= 10669 10670
+ 624 5
* 10672 1
+ 3483 59
= 10673 10674
all 10675
spec 80 359 1209
spec 10676 173 10677
spec 10671 573 10678
refl 10651
law 10680
subst 10668 10650 10656 10679 10681
subst 10655 10657 10638 10667 10682
* 1 580
s 10684
= 5289 10685
+ 359 17
s 10687
= 1 10652
addS 359 17
law 10690
refl 10649
law 10692
subst 10689 10649 10688 10691 10693
= 624 198
+ 622 117
= 1 10696
refl 10687
law 10698
subst 10697 10687 132 1209 10699
refl 622
law 10701
subst 10695 132 10687 10700 10702
subst 8172 10688 10649 10694 10703
refl 5260
law 10705
subst 10686 622 10649 10704 10706
subst 10648 10651 10638 10683 10707
subst 10647 5260 10638 10708 10706
refl 10640
law 10710
subst 10646 10638 5260 10709 10711
+ 10620 10631
s 10713
+ 10622 10634
s 10715
= 10716 198
= 1 10642
* 10641 1
* 6201 1
* 5198 1
+ 10720 10721
= 10719 10722
+ 10592 5
* 10724 1
* 10592 1
+ 10726 59
= 10725 10727
all 10728
spec 80 4628 1209
spec 10729 574 10730
spec 10723 10611 10731
refl 10639
law 10733
subst 10718 10639 10713 10732 10734
refl 10714
law 10736
subst 10717 10713 10639 10735 10737
addS 10620 10631
law 10739
subst 10637 10714 10640 10738 10740
subst 10637 10640 10616 10712 10741
+ 10622 198
= 10629 10743
= 1 10634
= 10634 1
* 173 1812
* 573 10610
* 10747 10748
* 580 10602
* 1 10750
= 10751 10627
* 359 1769
= 1 10753
= 10753 1
* 359 257
* 622 1407
= 10757 632
refl 10756
law 10759
subst 10758 257 573 1209 10760
+ 10289 1847
+ 8627 10762
+ 5 10763
= 1 10757
= 10757 1
+ 5 8627
* 2001 10767
* 2003 8610
= 10769 1
+ 10767 10762
+ 8610 1
+ 17 9989
= 10772 10773
spec 2989 8627 2990
spec 10774 10762 10775
* 51 10767
* 117 10767
+ 10777 10778
* 51 8610
* 132 8610
+ 10780 10781
= 10782 1
+ 10767 10778
+ 8610 10781
= 10785 10772
= 10781 1
+ 1847 10289
spec 1855 10289 1856
* 117 8627
+ 153 10790
* 132 8605
+ 151 10792
= 10793 1
+ 1847 10790
+ 1852 10792
= 10796 1853
= 10792 1
* 5 409
* 17 8599
= 10800 70
refl 10799
law 10802
subst 10801 409 8605 8995 10803
* 1847 17
* 1852 1
* 17 1860
= 10806 10807
spec 10025 117 10026
spec 10808 17 10809
* 153 17
* 151 117
= 10812 3118
refl 10811
law 10814
subst 10813 153 1847 1864 10815
= 1 10812
* 151 1
* 132 70
= 10818 10819
spec 9305 5 9306
spec 10820 17 10821
subst 10817 10811 10790 10822 10815
subst 10798 10811 10805 10816 10823
subst 10798 10805 10799 10810 10824
subst 10798 10799 10289 10804 10825
refl 10795
law 10827
subst 10797 10790 10289 10826 10828
+ 1 10792
= 10793 10830
refl 10791
law 10832
subst 10831 153 1847 1864 10833
subst 10794 10795 10788 10829 10834
* 132 25
+ 151 1860
= 10836 10837
* 425 8
+ 2097 2536
= 10839 10840
all 10841
spec 74 117 1209
spec 10842 5 10843
spec 10838 8627 10844
subst 10787 10791 10788 10835 10845
subst 10787 10788 10762 10789 10846
refl 10784
law 10848
subst 10786 10778 10762 10847 10849
+ 1 10781
= 10782 10851
= 10780 1
* 51 8627
+ 223 10854
+ 1477 9375
= 10856 1
+ 5 10854
+ 17 9375
= 10859 25
spec 56 8627 1209
refl 10858
law 10862
subst 10860 10854 8627 10861 10863
+ 1 9375
= 10856 10865
refl 10855
law 10867
subst 10866 223 5 1450 10868
subst 10857 10858 10767 10864 10869
spec 9395 8627 9401
subst 10853 10855 10767 10870 10871
refl 10779
law 10873
subst 10852 10777 10767 10872 10874
subst 10783 10784 10771 10850 10875
spec 2023 10767 2030
subst 10770 10779 10771 10876 10877
subst 10770 10771 10764 10776 10878
* 2001 257
* 2003 1407
= 10881 2021
= 1407 1
* 3022 5
* 2001 17
= 10885 1
+ 223 69
+ 1477 409
= 10888 1
+ 5 69
+ 17 409
= 10891 25
refl 10890
law 10893
subst 10892 69 8627 10190 10894
= 10888 10314
refl 10887
law 10897
subst 10896 223 5 1450 10898
subst 10889 10890 10767 10895 10899
= 9475 9478
spec 2028 17 2029
spec 10901 5 10902
subst 10886 10887 10767 10900 10903
= 1407 2033
= 359 1
spec 5714 51 5715
= 1 2036
= 2036 1
= 2045 198
refl 3053
law 10911
subst 10910 2782 17 2784 10912
addS 17 0
law 10914
subst 10909 3053 173 10913 10915
refl 3048
law 10917
subst 10908 3048 173 10916 10918
subst 10906 3048 3022 10907 10919
refl 257
law 10921
subst 10905 173 3022 10920 10922
subst 10883 10884 10767 10904 10923
refl 10880
law 10925
subst 10882 257 10767 10924 10926
* 1 1407
= 10757 10928
subst 10929 359 2001 2060 10760
subst 10766 10880 10768 10927 10930
subst 10766 10768 10764 10879 10931
subst 10765 10756 10764 10932 10760
* 3022 1998
+ 17 1852
* 2001 10935
= 10936 1
+ 8627 10289
+ 1998 10938
+ 8605 10388
+ 10935 10940
= 10941 1
+ 1847 10938
+ 5 10943
+ 1852 10940
+ 17 10945
= 10946 25
= 10945 1
+ 8627 10788
+ 1852 10388
+ 8605 10950
= 10951 9989
refl 10949
law 10953
subst 10952 10788 10762 10789 10954
+ 1852 9989
+ 8605 1853
= 10956 10957
+ 8736 8
+ 8736 1
+ 5 10960
= 10959 10961
all 10962
spec 34 1847 1209
spec 10963 8627 10964
spec 10958 10289 10965
subst 10948 10949 10763 10955 10966
refl 10944
law 10968
subst 10947 10943 10763 10967 10969
+ 10935 1
+ 17 1853
= 10971 10972
spec 2989 1847 2990
spec 10973 10938 10974
subst 10942 10944 10764 10970 10975
* 51 1998
* 17 1998
+ 10977 10978
* 51 10935
* 117 10935
+ 10980 10981
= 10982 1
+ 1998 10978
+ 10935 10981
= 10985 10971
= 10981 1
+ 69 10424
* 117 1852
+ 409 10989
= 10990 1
+ 8627 10424
+ 8605 10989
= 10993 9989
= 10989 1
* 8627 117
spec 10060 117 10061
* 409 132
= 10998 1861
refl 10434
law 11000
subst 10999 69 8627 10190 11001
= 1 10998
spec 10332 117 10333
subst 11003 10434 10424 11004 11001
subst 10995 10434 10996 11002 11005
subst 10995 10996 10289 10997 11006
refl 10992
law 11008
subst 10994 10424 10289 11007 11009
+ 1 10989
= 10990 11011
refl 10988
law 11013
subst 11012 69 8627 10190 11014
subst 10991 10992 10938 11010 11015
* 117 25
+ 409 314
= 11017 11018
spec 8822 5 8823
spec 11019 1847 11020
subst 10987 10988 10938 11016 11021
refl 10984
law 11023
subst 10986 10978 10938 11022 11024
+ 1 10981
= 10982 11026
= 10980 1
+ 223 10096
* 51 1852
+ 1477 11030
= 11031 1
+ 5 10096
+ 17 11030
= 11034 25
spec 56 1847 1209
refl 11033
law 11037
subst 11035 10096 1847 11036 11038
+ 1 11030
= 11031 11040
refl 11029
law 11042
subst 11041 223 5 1450 11043
subst 11032 11033 1998 11039 11044
spec 9395 1847 9401
subst 11028 11029 1998 11045 11046
refl 10979
law 11048
subst 11027 10977 1998 11047 11049
subst 10983 10984 10939 11025 11050
spec 10901 1998 10902
subst 10937 10979 10939 11051 11052
subst 10937 10939 10764 10976 11053
* 3022 1812
* 2001 1769
= 11056 9475
refl 11055
law 11058
subst 11057 1812 1998 2064 11059
* 1 1769
= 10753 11061
refl 10747
law 11063
subst 11062 173 3022 10920 11064
subst 10755 11055 10934 11060 11065
subst 10755 10934 10764 11054 11066
subst 10755 10764 10756 10933 11067
subst 10755 10756 4627 10761 11068
subst 10754 10747 4627 11069 11064
* 6200 1
= 11071 10627
= 1 10750
= 10750 1
* 573 359
* 11075 4627
* 580 622
* 11077 6200
* 1 6200
= 11078 11079
* 580 1
= 11081 10684
spec 66 573 1209
spec 11082 359 11083
refl 11076
law 11085
subst 11080 11075 4627 11084 11086
= 1 11078
* 11077 1
* 580 632
= 11089 11090
* 751 5
* 11092 1
* 751 59
= 11093 11094
all 11095
spec 86 573 1209
spec 11096 359 11097
spec 11091 4627 11098
subst 11088 11076 10748 11099 11086
subst 11074 11076 10576 11087 11100
refl 10748
law 11102
subst 11073 10748 10576 11101 11103
refl 10577
law 11105
subst 11072 10576 10748 11104 11106
subst 10752 4627 10747 11070 11107
* 1769 1
* 5198 11109
* 10753 11081
= 11110 11111
* 5244 59
* 751 1
* 629 11114
= 11113 11115
all 11116
* 3497 59
* 949 70
= 11118 11119
all 11120
all 11121
spec 415 173 1209
spec 11122 573 11123
spec 11117 1812 11124
spec 11112 10610 11125
subst 10746 10749 10577 11108 11126
refl 10631
law 11128
subst 10745 10631 10577 11127 11129
refl 10625
law 11131
subst 10744 10577 10631 11130 11132
subst 10630 10633 10616 10742 11133
+ 10622 1
= 10623 11135
refl 10621
law 11137
subst 11136 10575 10578 1209 11138
subst 10624 10625 10616 11134 11139
+ 10603 1
* 6201 11141
+ 10622 10720
= 11142 11143
* 10592 8
+ 10593 10726
= 11145 11146
all 11147
spec 74 4628 1209
spec 11148 10611 11149
spec 11144 1 11150
subst 10619 10621 10616 11140 11151
mp 10617 10618 11152
intro 11153
mp 10609 10613 11154
intro 11155
mp 10601 1209 11156
intro 11157
gen 11158
mp 10581 10590 11159
intro 11160
dne 11161
mp 10574 1209 11162
intro 11163
gen 11164
mp 10492 10565 11165
intro 11166
dne 11167
mp 10489 1209 11168
intro 11169
gen 11170
mp 439 1209 11171
intro 11172
dne 11173
intro 11174
intro 11175
intro 11176
intro 11177
gen 11178
gen 11179
gen 11180
gen 11181
mp 462 10479 11182
intro 11183
* 8599 69
= 11185 1
* 117 83
* 117 69
* 132 11188
= 11189 1
* 117 8924
* 151 153
= 1 11192
spec 10820 70 10821
refl 411
law 11195
subst 11193 411 11191 11194 11196
= 11189 1860
= 11188 1
* 17 153
= 1 11200
= 11200 1
= 11200 70
refl 8924
law 11204
subst 11203 70 2033 3121 11205
subst 11202 10422 10285 10443 11206
subst 11201 8924 10285 11207 11205
* 17 64
= 10790 1
* 1 69
= 10799 59
refl 11211
law 11213
subst 11212 69 8627 10190 11214
* 2033 5
spec 10041 5 10042
* 70 5
= 10811 2033
refl 11218
law 11220
subst 11219 70 2033 3121 11221
= 1 10811
spec 10024 5 10051
subst 11223 11218 11209 11224 11221
subst 11210 11218 11216 11222 11225
subst 11210 11216 11211 11217 11226
subst 11210 11211 10285 11215 11227
= 11188 314
refl 83
law 11230
subst 11229 59 64 10017 11231
subst 11199 11209 10285 11228 11232
subst 11199 10285 8924 11208 11233
refl 11187
law 11235
subst 11198 83 8924 11234 11236
subst 11190 11191 411 11197 11237
spec 9304 59 9307
subst 11186 11187 411 11238 11239
gen 11240
gen 11241
gen 11242
gen 11243
mp 416 11184 11244
intro 11245
spec 398 1 1209
mp 305 11247 1209
* 17 9926
s 11249
= 976 11250
imp 11251 89
all 11252
imp 11253 89
s 59
* 6 11255
= 11256 402
spec 11252 11255 1209
s 64
* 198 11259
* 1 1
* 1 11261
s 11262
= 11260 11263
subst 2363 5 198 1209 2365
* 6 5
s 11266
* 4876 11267
= 11268 1
+ 11261 11262
+ 11261 11270
+ 11261 11271
+ 1 11272
+ 1 11273
+ 1 11274
+ 51 11275
+ 51 11276
* 198 198
* 198 11278
s 11279
* 6 6
* 6 11281
s 11282
= 1 11283
= 11283 1
+ 11276 51
+ 400 401
+ 400 11287
+ 400 11288
+ 5 11289
+ 5 11290
+ 5 11291
+ 51 11292
+ 11293 51
= 11294 1
+ 11275 51
+ 51 11296
+ 11292 51
+ 51 11298
= 11299 292
= 11298 1
+ 51 11274
+ 1 11302
spec 9431 11274 9433
+ 11274 51
+ 1 11305
+ 11291 51
+ 5 11307
= 11308 8
= 11307 1
+ 51 11273
+ 1 11311
spec 9431 11273 9433
+ 11273 51
+ 1 11314
+ 11290 51
+ 5 11316
= 11317 8
= 11316 1
+ 51 11272
+ 1 11320
spec 9431 11272 9433
+ 11272 51
+ 1 11323
+ 11289 51
+ 5 11325
= 11326 8
= 11325 1
+ 51 11271
+ 11261 11329
+ 400 292
+ 400 1
+ 51 11332
= 11331 11333
+ 9926 8
+ 9926 1
+ 5 11336
= 11335 11337
all 11338
spec 34 11261 1209
spec 11339 51 11340
spec 11334 11271 11341
+ 11271 51
+ 11261 11343
+ 11288 51
+ 400 11345
= 11346 11332
= 11345 1
+ 51 11270
+ 11261 11349
spec 11334 11270 11341
+ 11270 51
+ 11261 11352
+ 11287 51
+ 400 11354
= 11355 11332
= 11354 1
+ 51 11262
+ 11261 11358
spec 11334 11262 11341
+ 11262 51
+ 11261 11361
+ 401 51
+ 400 11363
= 11364 11332
+ 401 1
+ 1 401
= 11366 11367
spec 15 11262 1209
spec 11368 51 11369
refl 11362
law 11371
subst 11365 11361 11358 11370 11372
+ 11287 1
+ 400 11366
= 11374 11375
+ 9926 5
+ 11377 1
= 11378 11335
all 11379
spec 23 11261 1209
spec 11380 11262 11381
spec 11376 51 11382
subst 11357 11362 11359 11373 11383
subst 11357 11359 11349 11360 11384
refl 11353
law 11386
subst 11356 11352 11349 11385 11387
+ 11288 1
+ 400 11374
= 11389 11390
spec 11380 11270 11381
spec 11391 51 11392
subst 11348 11353 11350 11388 11393
subst 11348 11350 11329 11351 11394
refl 11344
law 11396
subst 11347 11343 11329 11395 11397
+ 11289 1
+ 400 11389
= 11399 11400
spec 11380 11271 11381
spec 11401 51 11402
subst 11328 11344 11330 11398 11403
subst 11328 11330 11320 11342 11404
refl 11324
law 11406
subst 11327 11323 11320 11405 11407
+ 11290 1
+ 5 11399
= 11409 11410
spec 22 11272 7957
spec 11411 51 11412
subst 11319 11324 11321 11408 11413
subst 11319 11321 11311 11322 11414
refl 11315
law 11416
subst 11318 11314 11311 11415 11417
+ 11291 1
+ 5 11409
= 11419 11420
spec 22 11273 7957
spec 11421 51 11422
subst 11310 11315 11312 11418 11423
subst 11310 11312 11302 11313 11424
refl 11306
law 11426
subst 11309 11305 11302 11425 11427
+ 11292 1
+ 5 11419
= 11429 11430
spec 22 11274 7957
spec 11431 51 11432
subst 11301 11306 11303 11428 11433
subst 11301 11303 11276 11304 11434
refl 11297
law 11436
subst 11300 11296 11276 11435 11437
+ 11293 1
+ 51 11429
= 11439 11440
spec 9972 11275 9973
spec 11441 51 11442
subst 11295 11297 11277 11438 11443
s 11276
= 1 11294
+ 11276 0
s 11447
+ 11293 0
s 11449
= 11450 198
add0 11276
law 11452
refl 11448
law 11454
subst 11451 11447 11276 11453 11455
addS 11276 0
law 11457
subst 11295 11448 11445 11456 11458
refl 11286
law 11460
subst 11446 11286 11445 11459 11461
= 11283 198
= 11282 1
+ 1 11261
+ 1 11465
+ 51 11466
* 292 11467
+ 5 400
+ 5 11469
+ 51 11470
* 2024 11471
= 11472 1
+ 1 11271
+ 11467 11474
+ 5 11288
+ 11471 11476
= 11477 1
+ 11466 11474
+ 51 11479
+ 11470 11476
+ 51 11481
= 11482 292
= 11481 1
+ 11465 11474
+ 1 11485
+ 11469 11476
+ 5 11487
= 11488 8
= 11487 1
+ 11261 11474
+ 1 11491
+ 400 11476
+ 5 11493
= 11494 8
+ 400 8
+ 5 11332
= 11496 11497
spec 11339 1 11340
spec 11498 11271 11499
refl 11492
law 11501
subst 11495 11491 11273 11500 11502
+ 11469 1
= 11504 11497
spec 22 11261 7957
spec 11505 11474 11506
subst 11490 11492 11274 11503 11507
refl 11486
law 11509
subst 11489 11485 11274 11508 11510
+ 11470 1
+ 5 11504
= 11512 11513
spec 22 11465 7957
spec 11514 11474 11515
subst 11484 11486 11275 11511 11516
refl 11480
law 11518
subst 11483 11479 11275 11517 11519
+ 11471 1
+ 51 11512
= 11521 11522
spec 9972 11466 9973
spec 11523 11474 11524
subst 11478 11480 11276 11520 11525
* 51 11467
* 1 11467
+ 11527 11528
* 51 11471
* 5 11471
+ 11530 11531
= 11532 1
+ 11467 11528
+ 11471 11531
= 11535 11521
= 11531 1
* 1 11466
+ 52 11538
* 5 11470
+ 3223 11540
= 11541 1
+ 1 11538
+ 5 11540
= 11544 8
= 11540 1
* 1 11465
+ 11261 11547
* 5 11469
+ 400 11549
= 11550 11332
* 5 8
+ 400 59
= 11552 11553
spec 73 1 3233
spec 11554 11261 11555
refl 11548
law 11557
subst 11551 11547 11270 11556 11558
spec 11554 11465 11555
subst 11546 11548 11271 11559 11560
refl 11543
law 11562
subst 11545 11538 11271 11561 11563
+ 1 11540
= 11541 11565
refl 11539
law 11567
subst 11566 52 1 3241 11568
subst 11542 11543 11474 11564 11569
spec 3248 11466 3249
subst 11537 11539 11474 11570 11571
refl 11534
law 11573
subst 11536 11528 11474 11572 11574
+ 1 11531
= 11532 11576
= 11530 1
* 51 11466
+ 2136 11579
* 51 11470
+ 2136 11581
= 11582 1
+ 51 11579
+ 51 11581
= 11585 292
= 11581 1
* 51 11465
+ 55 11588
* 51 11469
+ 223 11590
= 11591 1
+ 1 11588
+ 5 11590
= 11594 8
= 11590 1
* 51 11261
+ 55 11597
* 51 400
+ 223 11599
= 11600 1
+ 1 11597
+ 5 11599
= 11603 8
spec 56 11261 1209
refl 11602
law 11606
subst 11604 11597 11261 11605 11607
+ 1 11599
= 11600 11609
refl 11598
law 11611
subst 11610 55 1 3143 11612
subst 11601 11602 11465 11608 11613
spec 9399 1 9400
spec 9398 11261 11615
subst 11596 11598 11465 11614 11616
refl 11593
law 11618
subst 11595 11588 11465 11617 11619
+ 1 11590
= 11591 11621
refl 11589
law 11623
subst 11622 55 1 3143 11624
subst 11592 11593 11466 11620 11625
spec 9398 11465 11615
subst 11587 11589 11466 11626 11627
refl 11584
law 11629
subst 11586 11579 11466 11628 11630
+ 1 11581
= 11582 11632
refl 11580
law 11634
subst 11633 2136 51 2137 11635
subst 11583 11584 11467 11631 11636
spec 10114 11466 10115
subst 11578 11580 11467 11637 11638
refl 11529
law 11640
subst 11577 11527 11467 11639 11641
subst 11533 11534 11475 11575 11642
spec 2028 1 2029
spec 2027 11467 11644
subst 11473 11529 11475 11643 11645
subst 11473 11475 11276 11526 11646
* 292 11278
* 2024 11281
= 11649 2025
= 11281 1
* 292 292
* 2024 2024
= 11653 1
+ 292 11465
spec 9971 11465 10532
* 1 292
+ 10112 11657
* 51 2024
* 5 2024
+ 11659 11660
= 11661 1
+ 292 11657
+ 2024 11660
= 11664 9970
= 11660 1
+ 52 11261
+ 3223 400
+ 1 400
= 11668 11669
refl 11667
law 11671
subst 11670 52 1 3241 11672
spec 3248 1 3249
subst 11666 11667 11465 11673 11674
refl 11663
law 11676
subst 11665 11657 11465 11675 11677
+ 1 11660
= 11661 11679
= 11659 1
+ 2136 223
= 11682 1
+ 51 55
+ 51 223
= 11685 292
refl 11684
law 11687
subst 11686 55 1 3143 11688
+ 1 223
= 11682 11690
refl 10113
law 11692
subst 11691 2136 51 2137 11693
subst 11683 11684 292 11689 11694
spec 10114 1 10115
subst 11681 10113 292 11695 11696
refl 11658
law 11698
subst 11680 10112 292 11697 11699
subst 11662 11663 11655 11678 11700
spec 2027 292 11644
subst 11654 11658 11655 11701 11702
subst 11654 11655 11467 11656 11703
* 292 198
* 2024 6
= 11706 2025
refl 11705
law 11708
subst 11707 198 292 10554 11709
* 1 6
= 11281 11711
refl 11278
law 11713
subst 11712 198 292 10554 11714
subst 11651 11705 11652 11710 11715
subst 11651 11652 11467 11704 11716
refl 11648
law 11718
subst 11650 11278 11467 11717 11719
* 1 11281
= 11282 11721
refl 11279
law 11723
subst 11722 198 292 10554 11724
subst 11464 11648 11468 11720 11725
subst 11464 11468 11276 11647 11726
refl 11280
law 11728
subst 11463 11279 11276 11727 11729
subst 11285 11445 11286 11462 11730
subst 11285 11286 11277 11444 11731
subst 11284 11280 11277 11732 11729
+ 51 292
+ 51 11465
* 11734 11735
+ 51 2024
+ 51 11469
* 11737 11738
= 11739 1
+ 1 11474
+ 51 11741
+ 11735 11742
+ 5 11476
+ 51 11744
+ 11738 11745
= 11746 1
+ 11465 11742
+ 51 11748
+ 11469 11745
+ 51 11750
= 11751 292
= 11750 1
+ 11261 11742
+ 1 11754
+ 400 11745
+ 5 11756
= 11757 8
= 11756 1
+ 11261 11741
+ 51 11760
+ 400 11744
+ 51 11762
= 11763 292
= 11762 1
spec 11498 11474 11499
subst 11765 11492 11274 11503 11766
refl 11761
law 11768
subst 11764 11760 11274 11767 11769
spec 11334 11741 11341
subst 11759 11761 11302 11770 11771
refl 11755
law 11773
subst 11758 11754 11302 11772 11774
spec 11505 11742 11506
subst 11753 11755 11303 11775 11776
subst 11753 11303 11276 11304 11777
refl 11749
law 11779
subst 11752 11748 11276 11778 11780
+ 11738 1
+ 51 11504
= 11782 11783
spec 9972 11465 9973
spec 11784 11742 11785
subst 11747 11749 11277 11781 11786
* 51 11735
* 292 11735
+ 11788 11789
* 51 11738
* 2024 11738
+ 11791 11792
= 11793 1
+ 11735 11789
+ 11738 11792
= 11796 11782
= 11792 1
+ 1 11270
+ 11735 11799
+ 5 11287
+ 11738 11801
= 11802 1
+ 11465 11799
+ 51 11804
+ 11469 11801
+ 51 11806
= 11807 292
= 11806 1
+ 11261 11799
+ 1 11810
+ 400 11801
+ 5 11812
= 11813 8
spec 11498 11270 11499
refl 11811
law 11816
subst 11814 11810 11474 11815 11817
spec 11505 11799 11506
subst 11809 11811 11741 11818 11819
refl 11805
law 11821
subst 11808 11804 11741 11820 11822
spec 11784 11799 11785
subst 11803 11805 11742 11823 11824
* 1 11735
+ 11788 11826
* 5 11738
+ 11791 11828
= 11829 1
+ 11735 11826
+ 11738 11828
= 11832 11782
= 11828 1
+ 52 11547
+ 3223 11549
= 11836 1
+ 1 11547
+ 5 11549
= 11839 8
refl 11838
law 11841
subst 11840 11547 11270 11556 11842
+ 1 11549
= 11836 11844
refl 11835
law 11846
subst 11845 52 1 3241 11847
subst 11837 11838 11799 11843 11848
spec 3248 11465 3249
subst 11834 11835 11799 11849 11850
refl 11831
law 11852
subst 11833 11826 11799 11851 11853
+ 1 11828
= 11829 11855
= 11791 1
+ 2136 11588
+ 2136 11590
= 11859 1
+ 51 11588
+ 51 11590
= 11862 292
refl 11861
law 11864
subst 11863 11588 11465 11617 11865
= 11859 11621
refl 11858
law 11868
subst 11867 2136 51 2137 11869
subst 11860 11861 11735 11866 11870
spec 10114 11465 10115
subst 11857 11858 11735 11871 11872
refl 11827
law 11874
subst 11856 11788 11735 11873 11875
subst 11830 11831 11800 11854 11876
spec 2027 11735 11644
subst 11798 11827 11800 11877 11878
subst 11798 11800 11742 11825 11879
refl 11795
law 11881
subst 11797 11789 11742 11880 11882
+ 1 11792
= 11793 11884
refl 11790
law 11886
subst 11885 11788 11735 11873 11887
subst 11794 11795 11743 11883 11888
* 11737 1
+ 55 2025
= 11890 11891
spec 2028 292 2029
spec 11892 11735 11893
subst 11740 11790 11743 11889 11894
subst 11740 11743 11277 11787 11895
* 198 1
s 11897
* 11734 11898
* 11737 11267
= 11900 11890
= 11267 1
+ 11465 51
+ 11469 51
= 11904 1
+ 51 11261
+ 1 11906
spec 9431 11261 9433
+ 11261 51
+ 1 11909
+ 400 51
+ 5 11911
= 11912 8
= 11332 11669
spec 15 11261 1209
spec 11914 51 11915
refl 11910
law 11917
subst 11913 11909 11906 11916 11918
spec 11505 51 11506
subst 11905 11910 11907 11919 11920
subst 11905 11907 11735 11908 11921
s 11465
= 1 11904
+ 11465 0
s 11925
+ 11469 0
s 11927
= 11928 198
add0 11465
law 11930
refl 11926
law 11932
subst 11929 11925 11465 11931 11933
addS 11465 0
law 11935
subst 11905 11926 11923 11934 11936
refl 11903
law 11938
subst 11924 11903 11923 11937 11939
= 11267 198
= 11266 1
* 292 1
* 2024 5
= 11944 1
+ 55 11261
+ 223 400
= 11947 11669
refl 11946
law 11949
subst 11948 55 1 3143 11950
spec 2027 1 11644
subst 11945 11946 11465 11951 11952
= 11266 64
refl 11897
law 11955
subst 11954 198 292 10554 11956
subst 11942 11943 11465 11953 11957
refl 11898
law 11959
subst 11941 11897 11465 11958 11960
subst 11902 11923 11903 11940 11961
subst 11902 11903 11735 11922 11962
refl 11899
law 11964
subst 11901 11898 11735 11963 11965
* 1 11267
= 11268 11967
s 198
= 4876 1
+ 292 51
+ 2024 51
= 11972 1
+ 51 1858
+ 51 3044
= 11975 292
refl 11974
law 11977
subst 11976 1858 292 10537 11978
spec 9971 51 10532
subst 11973 11974 11734 11979 11980
s 292
= 1 11972
+ 292 0
s 11984
+ 2024 0
s 11986
= 11987 198
add0 292
law 11989
refl 11985
law 11991
subst 11988 11984 292 11990 11992
addS 292 0
law 11994
subst 11973 11985 11982 11993 11995
refl 11971
law 11997
subst 11983 11971 11982 11996 11998
= 4876 198
refl 11969
law 12001
subst 12000 198 292 10554 12002
subst 11970 11982 11971 11999 12003
subst 11970 11971 11734 11981 12004
* 11969 11898
refl 12006
law 12007
subst 11968 11969 11734 12005 12008
subst 11269 11899 11736 11966 12009
subst 11269 11736 11277 11896 12010
subst 11269 11277 11280 11733 12011
subst 11264 198 5 11265 12012
mp 11257 11258 12013
intro 12014
mp 11254 1209 12015
intro 12016
gen 12017
mp 201 11248 12018
intro 12019
dne 12020
intro 12021
gen 12022
mp 408 11246 12023
intro 12024
spec 203 1 1209
mp 305 2294 1209
mp 2290 12027 2301
intro 12028
mp 197 12026 12029
intro 12030
gen 12031
mp 399 12025 12032
intro 12033
imp 386 89
all 12035
= 6594 17
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 677 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
* 198 5
spec 376 12047 1209
spec 12046 17 12048
imp 685 89
all 12050
imp 12051 89
spec 12050 1 1209
imp 6601 685
* 442 1
+ 12055 5
= 12056 573
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 4356 12061
imp 12062 89
imp 12063 4365
all 12064
= 379 580
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 247 12070
imp 12071 89
= 580 249
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 247 12077
imp 12078 89
imp 12072 12079
all 12080
all 12081
spec 390 117 1209
spec 12082 17 12083
spec 12065 5 12084
spec 12054 1 12085
mp 386 12086 1209
mp 256 12053 12087
intro 12088
mp 12052 1209 12089
intro 12090
gen 12091
mp 12036 12049 12092
intro 12093
dne 12094
gen 12095
gen 12096
gen 12097
mp 397 12034 12098
intro 12099
mp 385 1209 6740
intro 12101
dne 12102
mp 247 1209 12103
mp 383 1209 1209
intro 12105
intro 12106
mp 385 1209 12107
intro 12108
dne 12109
spec 525 1 1209
= 425 1
= 1 6753
subst 12113 379 132 1209 6764
subst 12112 379 249 6765 12114
mp 250 12111 12115
intro 12116
mp 527 1209 12117
intro 12118
gen 12119
mp 382 12110 12120
intro 12121
dne 12122
mp 253 12104 12123
intro 12124
intro 12125
gen 12126
gen 12127
gen 12128
gen 12129
mp 391 12100 12130
intro 12131
= 365 173
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
imp 363 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 375 12142
all 12143
= 7 173
imp 12145 89
all 12146
imp 12147 89
+ 976 5
= 12149 0
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
ind 375
+ 58 0
= 12161 0
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 296 12166
imp 12167 89
spec 12157 0 1209
mp 296 1209 10494
* 198 0
+ 12171 0
= 12172 0
spec 12163 0 1209
* 6 0
+ 12175 0
= 12176 1
mul0 198
law 12178
add0 12171
law 12180
subst 12177 12171 0 12179 12181
mp 12173 12174 12182
intro 12183
mp 12165 12170 12184
intro 12185
mp 12168 12169 12186
intro 12187
mp 12159 12160 12188
+ 632 5
= 12190 359
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 9595 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
mp 369 1209 1209
intro 12201
intro 12202
mp 371 1209 12203
intro 12204
dne 12205
+ 3483 5
= 12207 622
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 9686 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
= 6 359
imp 12218 89
= 4567 622
imp 12220 89
all 12221
imp 12222 89
+ 632 173
= 12224 359
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
spec 12215 6 1209
imp 3043 89
= 4572 5
imp 12234 89
all 12235
imp 12236 89
imp 12233 12237
imp 1429 12238
spec 215 6 1209
spec 12239 359 12240
mp 5915 12241 1209
mp 12219 12242 1209
mp 12223 1209 12243
+ 364 6
= 12245 173
spec 12226 1 1209
+ 629 173
= 12248 1
s 365
s 6786
= 12251 198
refl 12250
law 12253
subst 12252 365 17 1209 12254
addS 364 5
law 12256
subst 12249 12250 173 12255 12257
mp 12246 12247 12258
intro 12259
mp 12228 12244 12260
intro 12261
mp 12231 12232 12262
intro 12263
mp 12217 1209 12264
intro 12265
+ 632 0
= 12267 359
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 2374 12272
imp 12273 89
spec 12215 0 1209
spec 296 117 1209
mp 2374 1209 12276
* 359 198
+ 12278 0
= 12279 173
spec 12269 198 1209
+ 7225 0
= 12282 1
+ 364 359
= 7067 1
+ 64 1
+ 64 173
= 12286 12287
= 1 622
= 1 173
refl 6
law 12291
subst 12290 6 359 1209 12292
refl 359
law 12294
subst 12289 359 6 12293 12295
+ 58 6
refl 12297
law 12298
subst 12288 6 359 12296 12299
subst 12285 12245 173 12258 12300
mulS 359 1
law 12302
add0 12278
law 12304
subst 12283 12278 12284 12303 12305
subst 12283 12284 173 12301 12306
mp 12280 12281 12307
intro 12308
mp 12271 12277 12309
intro 12310
mp 12274 12275 12311
intro 12312
mp 12217 1209 12313
intro 12314
mp 12219 12266 12315
intro 12316
dne 12317
mp 12217 1209 12318
intro 12319
gen 12320
mp 368 12206 12321
intro 12322
dne 12323
intro 12324
mp 371 1209 6958
intro 12326
dne 12327
mp 363 12325 12328
mp 12200 1209 12329
intro 12330
gen 12331
mp 374 1209 12332
intro 12333
dne 12334
intro 12335
gen 12336
mp 12144 12189 12337
gen 12338
mp 377 12132 12339
intro 12340
= 8 359
imp 12342 89
all 12343
imp 12344 89
imp 12345 344
imp 305 12346
all 12347
imp 12348 348
imp 12349 89
imp 12350 89
imp 305 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 356 12356
all 12357
= 8 0
imp 12359 89
all 12360
imp 12361 89
imp 12362 344
imp 305 12363
all 12364
imp 12365 205
imp 12366 89
imp 12367 89
imp 305 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
ind 356
= 59 173
imp 12375 89
all 12376
imp 12377 89
imp 12362 12378
imp 305 12379
all 12380
imp 107 89
imp 12381 12382
imp 12383 89
imp 12384 89
imp 296 12385
imp 12386 89
spec 12371 198 1209
= 292 0
imp 12389 89
all 12390
imp 12391 89
spec 186 0 1209
imp 113 305
imp 301 12394
all 12395
spec 130 51 1209
spec 12396 1 12397
spec 12395 0 12398
mp 305 12399 1209
mp 12362 12400 1209
mp 12392 12393 12401
intro 12402
dne 12403
intro 12404
intro 12405
gen 12406
mp 12381 1209 12407
mp 107 12408 6576
intro 12409
mp 12384 12170 12410
intro 12411
mp 12387 12388 12412
intro 12413
mp 12373 12374 12414
= 8 622
imp 12416 89
all 12417
imp 12418 89
imp 12419 344
imp 305 12420
all 12421
imp 696 89
imp 12422 12423
imp 12424 89
imp 12425 89
imp 305 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
* 5 173
= 292 12432
imp 12433 89
all 12434
imp 12435 89
* 17 359
= 59 12437
imp 12438 89
all 12439
imp 12440 89
imp 12345 12441
imp 305 12442
all 12443
= 118 12432
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12444 12449
imp 12450 89
imp 12451 89
imp 12436 12452
imp 12453 89
spec 12429 11711 1209
= 292 173
imp 12456 89
all 12457
imp 12458 89
spec 312 1 1209
spec 311 6 12460
mp 305 12461 1209
spec 296 5 1209
mp 12459 12462 12463
mp 12436 1209 12464
imp 12290 89
= 70 117
imp 12467 89
all 12468
imp 12469 89
= 70 153
imp 12471 89
all 12472
imp 12473 89
imp 12470 12474
spec 325 1 1209
spec 324 5 12476
spec 12475 173 12477
imp 424 477
imp 305 12479
spec 12480 1 1209
mp 305 12481 1209
spec 327 17 9809
spec 214 173 7316
mp 12345 12484 1209
mp 12466 12485 1209
mp 363 12483 12486
mp 340 12482 12487
mp 344 12478 12488
mp 12441 1209 12489
intro 12490
= 64 12432
spec 12439 5 1209
= 2033 12437
subst 2298 1 173 1209 2300
* 1 359
= 364 12496
spec 66 173 1209
spec 12497 5 12498
subst 12494 173 1 12495 12499
mp 12492 12493 12500
intro 12501
mp 12441 1209 12502
intro 12503
mp 12466 12491 12504
intro 12505
dne 12506
intro 12507
intro 12508
gen 12509
mp 12444 1209 12510
= 8 12432
imp 12512 89
all 12513
imp 12514 89
spec 4234 1 4235
spec 7481 11711 12516
mp 126 12517 1209
spec 335 1 1209
spec 334 6 12519
mp 12459 12520 12463
mp 12515 12518 12521
mp 12448 12511 12522
intro 12523
mp 12451 12465 12524
intro 12525
mp 12454 12455 12526
intro 12527
intro 12528
mp 126 1209 1209
intro 12530
intro 12531
mp 349 1209 12532
intro 12533
dne 12534
mp 126 12529 12535
intro 12536
mp 347 1209 1209
intro 12538
intro 12539
mp 349 1209 12540
intro 12541
dne 12542
mp 347 12537 12543
intro 12544
mp 350 1209 1209
intro 12546
intro 12547
mp 352 1209 12548
intro 12549
dne 12550
mp 350 12545 12551
intro 12552
mp 352 1209 5877
intro 12554
dne 12555
mp 305 12553 12556
intro 12557
mp 353 12558 1209
mp 12431 1209 12559
intro 12560
gen 12561
mp 355 1209 12562
intro 12563
dne 12564
intro 12565
gen 12566
mp 12358 12415 12567
gen 12568
mp 358 12341 12569
intro 12570
+ 8010 1
= 12572 69
imp 12573 89
all 12574
imp 12575 89
= 25 8010
imp 12577 89
all 12578
imp 12579 89
= 118 8809
imp 12581 89
all 12582
imp 12583 89
+ 8809 1
= 12585 5
imp 12586 89
all 12587
imp 12588 89
imp 12589 126
imp 12584 12590
spec 7482 3223 7483
spec 12591 59 12592
= 5 3223
spec 7323 3223 7324
= 1 8010
refl 3223
law 12597
subst 12596 3223 5 8033 12598
mp 12594 12595 12599
mp 12580 12593 12600
= 12585 153
imp 12602 89
all 12603
imp 12604 89
imp 305 12605
imp 9617 12606
= 152 2083
imp 12608 89
all 12609
imp 12610 89
imp 113 12611
imp 7532 12612
all 12613
= 2238 117
imp 12615 89
all 12616
imp 12617 89
* 425 17
+ 12619 1
= 12620 153
imp 12621 89
all 12622
imp 12623 89
imp 113 12624
imp 12618 12625
all 12626
all 12627
spec 162 5 1209
spec 12628 5 12629
spec 12614 51 12630
spec 12607 1 12631
mp 1454 12632 1519
mp 305 12633 1209
mp 12576 12601 12634
intro 12635
gen 12636
gen 12637
mp 336 12571 12638
intro 12639
+ 3048 1
= 12641 3044
imp 12642 89
all 12643
imp 12644 89
= 3182 18
imp 12646 89
all 12647
imp 12648 89
imp 12649 7479
all 12650
spec 171 5 1209
spec 12651 1 12652
spec 169 51 12653
= 174 3044
imp 12655 89
all 12656
imp 12657 89
= 12641 173
imp 12659 89
all 12660
imp 12661 89
+ 2036 1
= 12663 359
imp 12664 89
all 12665
imp 12666 89
= 12663 5
imp 12668 89
all 12669
imp 12670 89
imp 1429 12671
imp 12667 12672
+ 2041 1
= 12674 17
imp 12675 89
all 12676
imp 12677 89
= 12674 5
imp 12679 89
all 12680
imp 12681 89
imp 113 12682
imp 12678 12683
all 12684
spec 130 3044 1209
spec 12685 6 12686
spec 12673 1858 12687
= 3044 6
imp 3050 12671
spec 115 3044 1209
spec 12690 6 12691
subst 12290 6 2024 3066 12292
subst 3050 2024 6 12693 3047
mp 12689 12692 12694
mp 12662 12688 12695
= 7 3044
imp 12697 89
all 12698
imp 12699 89
= 726 173
imp 12701 89
all 12702
imp 12703 89
imp 191 1429
imp 12704 12705
spec 1442 198 1443
spec 12706 1858 12707
mp 178 12708 1209
= 198 1858
imp 10535 191
spec 115 198 1209
spec 12711 1858 12712
subst 10538 1858 292 10537 10552
subst 10535 292 1858 12714 10554
mp 12710 12713 12715
mp 12700 12709 12716
mp 12658 12696 12717
mp 12645 12654 12718
intro 12719
gen 12720
gen 12721
mp 329 12640 12722
intro 12723
= 1860 409
imp 12725 89
all 12726
imp 12727 89
* 117 64
= 12729 69
spec 12726 64 1209
* 132 8627
= 12732 1
* 314 5
* 2083 17
= 12735 2033
refl 12734
law 12737
subst 12736 314 17 1209 12738
= 1 12735
spec 9305 1 9306
spec 8854 5 12741
subst 12740 12734 12729 12742 12738
subst 12733 12734 69 12739 12743
mp 12730 12731 12744
intro 12745
mp 12728 1209 12746
intro 12747
gen 12748
mp 317 1209 12749
intro 12750
dne 12751
intro 12752
gen 12753
gen 12754
gen 12755
mp 326 12724 12756
intro 12757
+ 2136 1
= 12759 69
imp 12760 89
all 12761
imp 12762 89
= 292 2136
imp 12764 89
all 12765
imp 12766 89
= 12759 5
imp 12768 89
all 12769
imp 12770 89
imp 12771 305
imp 12767 12772
spec 12396 2136 12397
spec 12773 59 12774
= 51 2136
= 51 1
imp 12777 305
spec 115 51 1209
spec 12778 2136 12779
= 1 2136
refl 2136
law 12782
subst 12781 2136 51 2137 12783
mp 12776 12780 12784
mp 12767 12775 12785
= 12759 153
imp 12787 89
all 12788
imp 12789 89
imp 305 12790
imp 554 12791
= 7543 2083
imp 12793 89
all 12794
imp 12795 89
imp 113 12796
imp 420 12797
all 12798
spec 7558 5 7559
spec 12799 51 12800
spec 12792 1 12801
mp 301 12802 1209
mp 305 12803 1209
mp 12763 12786 12804
intro 12805
intro 12806
gen 12807
gen 12808
mp 313 12758 12809
intro 12810
imp 102 296
spec 180 0 1209
spec 12812 1 12813
mp 102 12814 4249
gen 12815
mp 297 12811 12816
intro 12817
= 51 230
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 228 12823
imp 12824 89
= 51 249
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 247 12830
imp 12831 89
= 51 268
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 266 12837
imp 12838 89
imp 12832 12839
imp 241 12840
all 12841
all 12842
imp 12825 89
imp 12843 12844
imp 12845 89
imp 12846 89
imp 12825 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
spec 289 51 1209
s 2136
= 222 12854
imp 12855 89
all 12856
imp 12857 89
* 1 12854
+ 12859 51
= 51 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12858 12865
imp 12866 89
* 173 51
s 12868
= 7 12869
imp 12870 89
all 12871
imp 12872 89
* 1 12869
+ 12874 5
= 51 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12873 12880
imp 12881 89
* 260 51
s 12883
= 259 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 257
= 51 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
imp 12882 12897
imp 241 12898
all 12899
all 12900
imp 12867 89
imp 12901 12902
imp 12903 89
imp 12904 89
imp 12867 12905
imp 12906 89
spec 12850 51 1209
+ 221 0
= 12909 12854
spec 12856 0 1209
= 12909 1
+ 51 51
= 1 12854
= 12854 1
= 1 12913
= 12913 1
+ 51 0
s 12918
= 12919 198
add0 51
law 12921
refl 12919
law 12923
subst 12920 12918 51 12922 12924
addS 51 0
law 12926
subst 12917 12919 221 12925 12927
refl 12913
law 12929
subst 12916 12913 221 12928 12930
= 12854 198
refl 12854
law 12933
subst 12932 2136 51 2137 12934
subst 12915 221 12913 12931 12935
subst 12914 12854 12913 12936 12934
+ 12913 0
add0 12913
law 12939
= 12909 10540
refl 12909
law 12942
subst 12941 221 12913 12931 12943
subst 12912 12938 12913 12940 12944
subst 12912 12913 12854 12937 12945
mp 12910 12911 12946
intro 12947
mp 12858 1209 12948
* 0 12854
+ 12950 51
= 51 12951
spec 12862 0 1209
= 1 12951
= 12951 1
+ 0 51
spec 3 51 1209
= 12951 1858
= 12950 1
* 0 12913
spec 49 12913 1209
= 12950 48
refl 12950
law 12963
subst 12962 12854 12913 12936 12964
subst 12959 12960 0 12961 12965
refl 12951
law 12967
subst 12958 12950 0 12966 12968
subst 12955 12956 51 12957 12969
subst 12954 12951 51 12970 12968
mp 12952 12953 12971
intro 12972
mp 12864 12949 12973
intro 12974
mp 12867 1209 12975
mp 12901 1209 5971
mp 12867 12977 12975
intro 12978
mp 12904 12976 12979
intro 12980
mp 12907 12908 12981
intro 12982
mp 12852 12853 12983
intro 12984
mp 291 12818 12985
intro 12986
spec 1442 1 1443
spec 9572 5 12988
spec 4857 1 4858
mp 113 12990 1209
mp 192 12991 1209
mp 191 12989 12992
mp 209 12993 1209
mp 5952 5953 12994
intro 12995
dne 12996
intro 12997
intro 12998
gen 12999
gen 13000
mp 220 12987 13001
intro 13002
mp 197 12026 1209
spec 1153 1 1209
+ 622 5
= 13006 1
= 1 138
refl 140
law 13009
subst 13008 140 17 1209 13010
subst 3499 17 140 13011 3507
= 13006 133
+ 51 5713
+ 117 198
+ 132 6
= 1 13016
= 13016 1
+ 132 2024
= 13019 1
+ 51 3129
= 13021 292
spec 2038 1 2039
refl 3160
law 13024
subst 13022 118 5713 13023 13025
spec 3033 1 3039
subst 13020 3160 13014 13026 13027
= 13016 133
refl 13015
law 13030
subst 13029 198 292 10554 13031
subst 13018 3159 13014 13028 13032
subst 13017 13015 13014 13033 13031
+ 2001 1
+ 2003 5
= 13036 1
+ 2003 1
= 13038 3032
spec 9972 117 9973
spec 13039 1 13040
subst 13037 3160 13014 13026 13041
= 13006 13
refl 726
law 13044
subst 13043 359 2001 2060 13045
subst 13007 13035 13014 13042 13046
subst 13007 13014 13015 13034 13047
subst 13013 198 5 11265 13048
subst 13007 140 17 13012 13049
mp 9567 13005 13050
intro 13051
mp 1155 1209 13052
intro 13053
gen 13054
mp 201 13004 13055
intro 13056
dne 13057
mp 9570 1209 13058
intro 13059
= 117 118
= 1 2044
refl 2782
law 13063
subst 13062 2782 17 2784 13064
subst 13061 0 1 2301 13065
subst 4098 25 5 1209 13066
mp 37 1209 13067
intro 13068
dne 13069
mp 9570 1209 13070
intro 13071
mp 197 13060 13072
intro 13073
dne 13074
mp 9570 1209 13075
intro 13076
gen 13077
mp 112 1209 13078
intro 13079
dne 13080
intro 13081
intro 13082
gen 13083
gen 13084
mp 216 13003 13085
intro 13086
= 8 173
imp 13088 89
all 13089
imp 13090 89
imp 1114 13091
all 13092
imp 211 13093
all 13094
imp 102 89
imp 13096 12362
all 13097
ind 211
mp 102 1209 4249
intro 13100
dne 13101
intro 13102
gen 13103
mp 13098 13099 13104
= 25 359
imp 13106 89
all 13107
imp 13108 89
spec 180 1 1209
spec 179 17 13110
imp 12423 424
spec 13112 1 1209
= 623 6
imp 13114 89
all 13115
imp 13116 89
imp 696 13117
spec 180 17 1209
spec 13118 1 13119
mp 126 13120 1209
subst 1439 198 5 11265 13121
mp 9570 1209 13122
intro 13123
mp 348 13113 13124
mp 340 13111 13125
subst 12419 198 5 11265 13126
mp 13109 1209 13127
intro 13128
gen 13129
mp 201 13004 13130
intro 13131
dne 13132
mp 13091 1209 13133
intro 13134
spec 102 6 1209
subst 12345 0 1 2301 13136
mp 13091 1209 13137
intro 13138
mp 197 13135 13139
intro 13140
dne 13141
intro 13142
gen 13143
intro 13144
gen 13145
mp 13095 13105 13146
mp 212 13087 13147
intro 13148
= 198 0
imp 13150 89
= 6 198
imp 13152 89
all 13153
imp 13154 89
imp 13151 13155
imp 203 13156
all 13157
= 0 0
imp 13159 89
= 0 198
imp 13161 89
all 13162
imp 13163 89
imp 13160 13164
ind 203
mp 13159 1209 4252
intro 13167
dne 13168
intro 13169
mp 13165 13166 13170
= 198 198
spec 13153 1 1209
refl 198
law 13174
mp 13172 13173 13175
intro 13176
intro 13177
intro 13178
gen 13179
mp 13158 13171 13180
mp 204 13149 13181
intro 13182
mp 191 12989 1209
spec 115 1 1209
spec 114 5 13185
subst 2363 5 1 1209 2365
mp 2298 13186 13187
mp 209 13184 13188
mp 5952 5953 13189
intro 13190
intro 13191
gen 13192
gen 13193
mp 195 13183 13194
intro 13195
nz 1
law 13197
+ 5 198
= 13199 3051
+ 1 6
= 13201 10540
= 6 0
imp 13202 13203
+ 1 173
= 13205 13
= 173 5
imp 13206 13207
all 13208
spec 46 198 1209
spec 13209 0 13210
spec 13204 5 13211
+ 17 6
= 13213 1
= 1 2782
refl 3051
law 13216
subst 13215 3051 5 3056 13217
subst 10512 5 3051 13218 1209
+ 17 2024
= 13220 1
spec 2971 1 2977
subst 13221 9430 10509 10519 13222
= 13213 25
refl 13199
law 13225
subst 13224 198 292 10554 13226
subst 13214 9429 10509 13223 13227
subst 13214 10509 7 10530 13228
subst 13214 7 3051 13219 13229
mp 13200 13212 13230
mp 13150 13198 13231
mp 89 1209 13232
intro 13233
gen 13234
mp 184 1209 13235
intro 13236
dne 13237
intro 13238
gen 13239
mp 187 13196 13240
intro 13241
spec 12702 1 1209
+ 359 5
= 13244 198
= 1 140
refl 25
law 13247
subst 13246 25 5 1209 13248
subst 2363 5 25 13249 2365
= 13244 1
+ 51 42
s 25
= 1 2957
= 2957 1
+ 42 51
= 2964 1
+ 1 3022
spec 9431 17 9433
+ 1 3048
= 2979 8
refl 13260
law 13262
subst 13261 3048 3022 10907 13263
+ 2960 1
= 13265 2973
spec 22 17 7957
spec 13266 51 13267
subst 13257 13260 13258 13264 13268
subst 13257 13258 13252 13259 13269
s 42
= 1 2964
+ 42 0
s 13273
= 2998 198
add0 42
law 13276
refl 13274
law 13278
subst 13275 13273 42 13277 13279
addS 42 0
law 13281
subst 13257 13274 13271 13280 13282
refl 13256
law 13284
subst 13272 13256 13271 13283 13285
= 2957 198
spec 5714 1 5715
refl 13253
law 13289
subst 13287 25 42 13288 13290
subst 13255 13271 13256 13286 13291
subst 13255 13256 13252 13270 13292
subst 13254 13253 13252 13293 13290
+ 2001 5
= 13295 1
= 3025 292
refl 2970
law 13298
subst 13297 25 42 13288 13299
= 13035 3160
spec 9972 17 9973
spec 13301 1 13302
subst 13296 2970 13252 13300 13303
= 13244 13
refl 174
law 13306
subst 13305 173 3022 10920 13307
subst 13251 10520 13252 13304 13308
subst 13251 13252 13253 13294 13309
subst 13245 25 5 13250 13310
mp 175 13243 13311
intro 13312
mp 12704 1209 13313
intro 13314
gen 13315
mp 112 1209 13316
intro 13317
dne 13318
intro 13319
gen 13320
gen 13321
mp 181 13242 13322
intro 13323
spec 135 1 1209
+ 118 5
= 13326 18
= 3182 118
= 3129 117
imp 13328 13329
= 5410 8
= 5409 5
imp 13331 13332
all 13333
spec 40 118 1209
spec 13334 17 13335
spec 13330 5 13336
+ 3129 17
= 13338 1
+ 1 2960
+ 138 5
= 1 13341
= 13341 1
+ 2965 5
= 13344 1
+ 5 5713
spec 32 117 8255
+ 17 3129
= 13348 25
refl 2973
law 13350
subst 13349 118 5713 13023 13351
spec 2987 1 2991
subst 13345 2973 13346 13352 13353
subst 13345 13346 13340 13347 13354
= 13341 13
refl 164
law 13357
subst 13356 140 2960 3014 13358
subst 13343 13265 13340 13355 13359
subst 13342 164 13340 13360 13358
+ 5713 5
+ 5 132
+ 13363 17
= 13364 1
+ 1 140
+ 5 138
= 13367 8
refl 13366
law 13369
subst 13368 140 2960 3014 13370
+ 13363 1
= 13372 3163
spec 22 117 7957
spec 13373 5 13374
subst 13365 13366 13340 13371 13375
= 13338 42
refl 13326
law 13378
subst 13377 118 5713 13023 13379
subst 13339 13362 13340 13376 13380
subst 13339 13340 164 13361 13381
subst 13339 164 18 1209 13382
mp 13327 13337 13383
mp 119 13325 13384
intro 13385
mp 137 1209 13386
intro 13387
gen 13388
mp 167 1209 13389
intro 13390
dne 13391
intro 13392
gen 13393
gen 13394
gen 13395
mp 172 13324 13396
intro 13397
= 1942 151
imp 13399 89
all 13400
imp 13401 89
= 1954 1779
imp 13403 89
all 13404
imp 13405 89
+ 1847 1860
+ 1779 13407
= 13408 151
spec 13404 13407 1209
+ 1852 64
+ 1798 13411
= 13412 3118
= 1 7803
refl 536
law 13415
subst 13414 536 132 1209 13416
subst 6755 132 536 13417 6757
* 7803 5
+ 1852 13419
+ 1798 13420
* 7803 1
= 13421 13422
= 1 3129
refl 118
law 13425
subst 13424 118 17 1209 13426
subst 3499 17 118 13427 3507
= 13421 1
+ 1847 8736
+ 3109 13430
+ 64 13431
* 536 118
* 7803 3129
= 1 13434
= 13434 1
+ 5 425
* 13437 5713
+ 17 573
* 13439 13363
= 13440 1
+ 64 1847
+ 3109 8736
+ 13442 13443
+ 8627 1852
* 132 573
+ 7861 13446
+ 13445 13447
= 13448 1
+ 1847 13443
+ 64 13450
+ 1852 13447
+ 8627 13452
= 13453 8645
+ 1852 7888
+ 7861 1853
= 13455 13456
spec 10963 3109 10964
spec 13457 8736 13458
refl 13451
law 13460
subst 13454 13450 13431 13459 13461
+ 13445 1
+ 8627 1853
= 13463 13464
spec 8756 1847 8757
spec 13465 13443 13466
subst 13449 13451 13432 13462 13467
* 5 5713
* 425 5713
+ 13469 13470
* 17 13363
* 573 13363
+ 13472 13473
= 13474 1
+ 13442 13470
+ 13445 13473
= 13477 13463
= 13473 1
+ 2536 1779
+ 8456 1798
= 13481 1
+ 3109 1779
+ 7861 1798
= 13484 7888
spec 8462 117 8463
refl 13483
law 13487
subst 13485 1779 8736 13486 13488
+ 1 1798
= 13481 13490
refl 13480
law 13492
subst 13491 2536 3109 8464 13493
subst 13482 13483 13443 13489 13494
* 573 8
+ 8456 3267
= 13496 13497
* 580 8
* 580 5
+ 13500 11081
= 13499 13501
all 13502
spec 74 425 1209
spec 13503 1 13504
spec 13498 117 13505
subst 13479 13480 13443 13495 13506
refl 13476
law 13508
subst 13478 13470 13443 13507 13509
+ 1 13473
= 13474 13511
= 13472 1
+ 59 1847
+ 69 1852
= 13515 1854
refl 13514
law 13517
subst 13516 59 64 10017 13518
spec 8024 1 8025
spec 72 117 13520
subst 13513 13514 13442 13519 13521
refl 13471
law 13523
subst 13512 13469 13442 13522 13524
subst 13475 13476 13444 13510 13525
* 13439 1
+ 70 3267
= 13527 13528
* 140 1
+ 314 59
= 13530 13531
all 13532
spec 80 5 1209
spec 13533 425 13534
spec 13529 5713 13535
subst 13441 13471 13444 13526 13536
subst 13441 13444 13432 13468 13537
* 13437 118
* 13439 3129
= 13540 13527
refl 13539
law 13542
subst 13541 118 5713 13023 13543
* 1 3129
= 13434 13545
spec 8111 5 8112
refl 13433
law 13548
subst 13546 536 13437 13547 13549
subst 13436 13539 13438 13544 13550
subst 13436 13438 13432 13538 13551
subst 13435 13433 13432 13552 13549
+ 3109 1847
+ 64 13554
+ 8736 13555
+ 7861 1852
+ 8627 13557
+ 13446 13558
= 13559 1
+ 8736 13554
+ 64 13561
+ 13446 13557
+ 8627 13563
= 13564 8645
= 13563 1
+ 8736 1847
+ 3109 13567
+ 13446 1852
+ 7861 13569
= 13570 7888
+ 13446 1
+ 1 13446
= 13572 13573
spec 15 8736 1209
spec 13574 1847 13575
refl 13568
law 13577
subst 13571 13567 13430 13576 13578
+ 13446 7888
+ 7861 13572
= 13580 13581
* 425 580
+ 13583 8
+ 13583 1
+ 5 13585
= 13584 13586
all 13587
spec 34 8736 1209
spec 13588 3109 13589
spec 13582 1847 13590
subst 13566 13568 13431 13579 13591
refl 13562
law 13593
subst 13565 13561 13431 13592 13594
+ 13446 8645
+ 8627 13572
= 13596 13597
spec 13588 64 13589
spec 13598 13554 13599
subst 13560 13562 13432 13595 13600
* 536 1
+ 1847 13602
+ 8736 13603
+ 13446 13420
= 13605 13572
= 13420 1
+ 64 3109
+ 1847 13608
+ 8627 7861
+ 1852 13610
= 13611 1
+ 1847 3109
+ 64 13613
+ 1852 7861
+ 8627 13615
= 13616 8645
spec 1855 3109 1856
refl 13614
law 13619
subst 13617 13613 13554 13618 13620
+ 1852 8645
= 13622 13464
spec 10963 64 10964
spec 13623 3109 13624
subst 13612 13614 13555 13621 13625
= 13420 1853
= 13419 1
* 13437 1
* 13439 5
= 13630 1
+ 59 2536
+ 69 8456
= 13633 1
+ 64 2536
+ 8627 8456
= 13636 8645
refl 13635
law 13638
subst 13637 2536 3109 8464 13639
= 13633 8468
refl 13632
law 13642
subst 13641 59 64 10017 13643
subst 13634 13635 13608 13640 13644
spec 13529 1 13535
subst 13631 13632 13608 13645 13646
= 13419 64
refl 13602
law 13649
subst 13648 536 13437 13547 13650
subst 13628 13629 13608 13647 13651
refl 13603
law 13653
subst 13627 13602 13608 13652 13654
subst 13607 13609 13555 13626 13655
refl 13604
law 13657
subst 13606 13603 13555 13656 13658
+ 1 13420
= 13421 13660
+ 1779 13603
refl 13662
law 13663
subst 13661 1779 8736 13486 13664
subst 13429 13604 13556 13659 13665
subst 13429 13556 13432 13601 13666
subst 13429 13432 13433 13553 13667
subst 13423 118 17 13428 13668
subst 13413 536 132 13418 13669
mp 13409 13410 13670
intro 13671
mp 13406 1209 13672
intro 13673
gen 13674
mp 121 1209 13675
intro 13676
dne 13677
mp 13402 1209 13678
intro 13679
gen 13680
mp 136 1209 13681
intro 13682
dne 13683
intro 13684
intro 13685
gen 13686
gen 13687
gen 13688
gen 13689
mp 163 13398 13690
intro 13691
+ 2943 1
= 13693 138
imp 13694 89
all 13695
imp 13696 89
+ 1024 1
= 13698 2943
imp 13699 89
all 13700
imp 13701 89
+ 2943 8
= 13703 138
spec 13700 8 1209
+ 1024 18
= 13706 5713
+ 7803 1
= 13706 13708
= 13706 1
+ 5 3089
+ 1 13711
+ 536 118
+ 7803 3129
= 1 13714
= 13714 1
+ 13437 5713
+ 13439 13363
= 13718 1
+ 1 3089
+ 5 13720
spec 32 3089 8255
+ 425 5713
+ 5 13723
+ 573 13363
+ 17 13725
= 13726 25
= 13725 1
+ 1 2943
+ 5 1024
= 13730 8
spec 8111 117 8112
refl 13729
law 13733
subst 13731 2943 3089 13732 13734
+ 573 8
+ 5 5466
= 13736 13737
+ 580 8
+ 5 3802
= 13739 13740
all 13741
spec 34 425 1209
spec 13742 1 13743
spec 13738 117 13744
subst 13728 13729 13720 13735 13745
refl 13724
law 13747
subst 13727 13723 13720 13746 13748
+ 13439 1
+ 17 5466
= 13750 13751
spec 2989 425 2990
spec 13752 5713 13753
subst 13719 13724 13721 13749 13754
subst 13719 13721 13712 13722 13755
+ 13437 118
+ 13439 3129
= 13758 13750
refl 13757
law 13760
subst 13759 118 5713 13023 13761
+ 1 3129
= 13714 13763
refl 13713
law 13765
subst 13764 536 13437 13547 13766
subst 13716 13757 13717 13762 13767
subst 13716 13717 13712 13756 13768
subst 13715 13713 13712 13769 13766
+ 3089 13
+ 132 573
+ 13772 7966
= 13773 1
+ 1 13437
+ 117 13775
+ 5 13439
+ 132 13777
= 13778 1
+ 117 13437
+ 1 13780
+ 132 13439
+ 5 13782
= 13783 8
+ 132 25
= 13785 2986
spec 3037 5 3038
spec 13786 425 13787
refl 13781
law 13789
subst 13784 13780 13711 13788 13790
spec 3164 13437 8399
subst 13779 13781 13712 13791 13792
+ 425 13
+ 117 13794
+ 573 7966
+ 132 13796
= 13797 133
= 13796 1
+ 1 536
+ 5 7803
= 13801 8
refl 13800
law 13803
subst 13802 536 13437 13547 13804
spec 13738 5 13744
subst 13799 13800 13775 13805 13806
refl 13795
law 13808
subst 13798 13794 13775 13807 13809
+ 13772 1
+ 132 5466
= 13811 13812
+ 536 1
= 13814 3034
all 13815
spec 23 117 1209
spec 13816 425 13817
spec 13813 13 13818
subst 13774 13795 13776 13810 13819
subst 13774 13776 13712 13793 13820
+ 3089 8
+ 13772 18
= 13823 13811
refl 13822
law 13825
subst 13824 8 13 8201 13826
+ 1 18
= 13706 13828
refl 13703
law 13830
subst 13829 2943 3089 13732 13831
subst 13710 13822 13771 13827 13832
subst 13710 13771 13712 13821 13833
subst 13710 13712 13713 13770 13834
subst 13709 118 17 13428 13835
subst 13707 536 132 13418 13836
mp 13704 13705 13837
intro 13838
mp 13702 1209 13839
intro 13840
gen 13841
mp 121 1209 13842
intro 13843
dne 13844
mp 13697 1209 13845
intro 13846
gen 13847
mp 136 1209 13848
intro 13849
dne 13850
intro 13851
intro 13852
gen 13853
gen 13854
gen 13855
gen 13856
mp 150 13692 13857
intro 13858
= 3162 17
spec 12616 8 1209
+ 425 18
= 13862 1
= 13862 13
= 1 5409
subst 13865 3129 117 1209 5544
refl 117
law 13867
subst 9764 117 3129 13866 13868
+ 1 13363
+ 5409 5
= 1 13871
= 13871 1
+ 5710 5
= 13874 1
+ 5 2037
spec 32 132 8255
+ 17 536
= 13878 25
spec 3173 1 3174
refl 3163
law 13881
subst 13879 133 2037 13880 13882
+ 5710 1
+ 17 2238
= 13884 13885
spec 2989 132 2990
spec 13886 1 13887
subst 13875 3163 13876 13883 13888
subst 13875 13876 13870 13877 13889
= 13871 13
spec 3173 5 3174
refl 3182
law 13893
subst 13891 3129 13363 13892 13894
subst 13873 13372 13870 13890 13895
subst 13872 3182 13870 13896 13894
+ 132 13
+ 425 7966
= 13899 1
+ 5 5409
= 13901 8
refl 13763
law 13903
subst 13902 3129 13363 13892 13904
all 13738
spec 34 132 1209
spec 13906 1 13907
spec 3036 5 13908
subst 13900 13763 13870 13905 13909
= 13862 2238
refl 3162
law 13912
subst 13911 8 13 8201 13913
subst 13863 13898 13870 13910 13914
subst 13863 13870 3182 13897 13915
subst 13864 3129 117 13869 13916
subst 13863 118 17 13428 13917
mp 13860 13861 13918
intro 13919
mp 12618 1209 13920
intro 13921
gen 13922
mp 121 1209 13923
intro 13924
dne 13925
mp 7479 1209 13926
intro 13927
gen 13928
mp 121 1209 13929
intro 13930
dne 13931
intro 13932
intro 13933
gen 13934
gen 13935
gen 13936
mp 131 13859 13937
intro 13938
= 3051 1
spec 111 0 1209
= 2782 1
subst 13942 5 1 1209 3056
mp 13940 13941 13943
intro 13944
intro 13945
gen 13946
gen 13947
mp 116 13939 13948
intro 13949
= 1858 198
spec 105 51 1209
= 1 6
subst 13953 198 292 10554 13175
subst 10539 292 198 13954 10537
mp 13951 13952 13955
intro 13956
gen 13957
mp 108 13950 13958
intro 13959
spec 100 1 1209
spec 3 1 1209
mp 3 13961 13962
intro 13963
gen 13964
mp 103 13960 13965
intro 13966
= 10540 1
spec 95 0 1209
mp 13968 13969 10544
intro 13970
gen 13971
mp 98 13967 13972
intro 13973
spec 90 51 1209
mp 53 13975 3241
intro 13976
gen 13977
mp 93 13974 13978
intro 13979
* 69 198
* 5 198
* 17 13982
= 13981 13983
imp 84 13984
all 13985
* 59 0
* 1 0
* 5 13988
= 13987 13989
ind 84
* 69 0
= 13992 1
* 5 0
= 4267 70
= 1 13994
mul0 1
law 13997
refl 13988
law 13999
subst 13996 13988 0 13998 14000
refl 13994
law 14002
subst 13995 0 13988 14001 14003
= 1 4267
mul0 5
law 14006
subst 14005 13994 0 14007 14003
subst 2290 13994 13989 14004 14008
mul0 59
law 14010
subst 13993 0 13989 14009 14011
mp 13990 13991 14012
* 409 6
= 14014 1
+ 82 69
* 409 5
+ 14017 409
= 14018 1
+ 83 69
+ 11188 409
= 14021 1
+ 59 5
* 17 14023
+ 69 17
* 117 14025
= 14026 314
* 17 6
= 1 14028
mulS 5 1
law 14030
refl 13982
law 14032
subst 14029 13982 14023 14031 14033
refl 14024
law 14035
subst 14027 14023 13982 14034 14036
= 1 14026
+ 69 1
* 117 14039
+ 11188 314
= 14040 14041
spec 8822 59 8823
spec 14042 5 14043
subst 14038 14024 14020 14044 14036
subst 14022 14024 13983 14037 14045
= 14018 10314
refl 14016
law 14048
subst 14047 82 83 1209 14049
subst 14019 14020 13983 14046 14050
mulS 69 1
law 14052
subst 14015 14016 13983 14051 14053
intro 14054
gen 14055
mp 13986 14013 14056
gen 14057
gen 14058
mp 87 13980 14059
intro 14060
+ 117 17
* 14062 5
= 14063 1
* 1 18
* 5 14062
= 14066 1
+ 2033 64
+ 1847 8627
= 14069 1
+ 70 64
+ 153 8627
= 14072 4209
spec 66 1 1209
spec 65 5 14074
refl 14071
law 14076
subst 14073 64 59 14075 14077
+ 1 8627
= 14069 14079
spec 65 17 14074
refl 14068
law 14082
subst 14080 2033 70 14081 14083
subst 14070 14071 77 14078 14084
spec 3232 5 3234
subst 14067 14068 77 14085 14086
* 14062 1
* 1 14062
= 14088 14089
spec 66 18 1209
spec 14090 1 14091
subst 14064 14065 77 14087 14092
gen 14093
gen 14094
gen 14095
mp 81 14061 14096
intro 14097
* 17 13199
* 17 198
+ 69 14100
= 14099 14101
imp 72 14102
all 14103
* 5 10540
+ 59 13994
= 14105 14106
ind 72
* 17 3051
= 14109 1
= 69 1
+ 59 0
+ 69 0
= 14113 14039
refl 14112
law 14115
subst 14114 0 13994 14008 14116
= 1 14113
add0 59
law 14119
subst 14118 14112 59 14120 14116
subst 14111 14112 14106 14117 14121
= 14109 70
refl 14105
law 14124
subst 14123 10540 1 10544 14125
subst 14110 59 14106 14122 14126
mp 14107 14108 14127
* 117 13213
= 14129 1
* 17 9
s 18
* 117 14132
= 14133 1
+ 68 17
* 117 18
+ 14136 117
= 14137 1
+ 71 17
+ 409 153
+ 14140 117
= 14141 1
+ 70 17
+ 69 14143
+ 153 117
+ 409 14145
+ 409 1
= 14146 14147
* 117 6
= 1 14149
mulS 17 1
law 14151
refl 14100
law 14153
subst 14150 14100 14143 14152 14154
refl 14144
law 14156
subst 14148 14143 14100 14155 14157
+ 14140 1
+ 409 4209
= 14159 14160
+ 8599 5
+ 14162 1
+ 8599 8
= 14163 14164
all 14165
spec 23 69 1209
spec 14166 70 14167
spec 14161 17 14168
subst 14142 14144 14101 14158 14169
= 14137 5713
refl 14135
law 14172
subst 14171 68 71 1209 14173
subst 14138 14139 14101 14170 14174
mulS 17 8
law 14176
subst 14134 14135 14101 14175 14177
= 14129 314
addS 5 1
law 14180
refl 14099
law 14182
subst 14179 13199 9 14181 14183
subst 14130 14131 14101 14178 14184
intro 14185
gen 14186
mp 14104 14128 14187
gen 14188
gen 14189
mp 75 14098 14190
intro 14191
= 13982 12047
imp 65 14193
all 14194
= 13988 48
ind 65
= 13994 1
* 0 5
= 1 14199
spec 49 1 1209
refl 48
law 14202
subst 14200 48 0 14201 14203
subst 14198 0 48 14204 13998
mp 14196 14197 14205
= 14028 1
= 14025 1
+ 64 5
= 1 4873
spec 62 1 1209
spec 61 5 14211
refl 12047
law 14213
subst 14210 12047 14209 14212 14214
= 14025 42
refl 14023
law 14217
subst 14216 59 64 1209 14218
subst 14208 14209 12047 14215 14219
subst 14207 14023 12047 14220 14031
intro 14221
gen 14222
mp 14195 14206 14223
gen 14224
mp 67 14192 14225
intro 14226
* 6 198
+ 13982 198
= 14228 14229
imp 61 14230
all 14231
+ 13988 0
= 12171 14233
ind 61
= 12175 1
+ 13994 0
= 1 14237
add0 13988
law 14239
refl 14233
law 14241
subst 14238 14233 13988 14240 14242
subst 2290 13988 14233 14243 14001
subst 14236 0 14233 14244 12179
mp 14234 14235 14245
* 173 6
= 14247 1
+ 257 173
= 14249 1
+ 60 6
+ 69 5
+ 14252 173
= 14253 1
+ 60 5
s 14255
+ 14252 17
s 14257
= 14258 1
+ 14023 1
s 14260
+ 14025 5
s 14262
= 14263 1
+ 14023 198
+ 14025 6
= 14266 13201
refl 14265
law 14268
subst 14267 14023 13982 14034 14269
= 1 14266
addS 14023 1
law 14272
subst 14271 14265 14261 14273 14269
subst 14264 14265 14229 14270 14274
= 14258 198
+ 14252 1
+ 14039 5
= 14277 14278
+ 506 1
+ 14147 5
= 14280 14281
all 14282
spec 29 59 1209
spec 14283 1 14284
spec 14279 5 14285
refl 14256
law 14287
subst 14276 14255 14260 14286 14288
subst 14259 14261 14229 14275 14289
addS 60 5
law 14291
subst 14254 14256 14229 14290 14292
= 14249 13205
subst 14294 58 60 1209 12299
subst 14250 14251 14229 14293 14295
mulS 6 1
law 14297
subst 14248 12297 14229 14296 14298
intro 14299
gen 14300
mp 14232 14246 14301
gen 14302
mp 63 14227 14303
intro 14304
* 51 198
= 14306 198
imp 56 14307
all 14308
* 51 0
= 14310 0
ind 56
mul0 51
law 14313
mp 14311 14312 14314
* 51 6
= 14316 1
+ 55 51
+ 223 51
= 14319 1
+ 55 0
s 14321
+ 223 0
s 14323
= 14324 1
s 55
= 224 198
refl 14326
law 14328
subst 14327 55 1 1209 14329
= 14324 198
add0 55
law 14332
refl 14322
law 14334
subst 14331 14321 55 14333 14335
subst 14325 14326 198 14330 14336
addS 55 0
law 14338
subst 14320 14322 198 14337 14339
mulS 51 1
law 14341
subst 14317 14318 198 14340 14342
intro 14343
gen 14344
mp 14309 14315 14345
mp 57 14305 14346
intro 14347
= 3223 1
+ 13988 1
+ 13994 5
= 14351 1
= 14351 13
refl 14350
law 14354
subst 14353 13988 0 13998 14355
subst 14352 2 1 13962 14356
mulS 1 0
law 14358
subst 14349 14350 1 14357 14359
gen 14360
mp 54 14348 14361
intro 14362
* 0 198
= 14364 0
imp 49 14365
all 14366
* 0 0
= 14368 0
ind 49
mul0 0
law 14371
mp 14369 14370 14372
* 0 6
= 14374 1
+ 48 0
+ 14199 0
= 14377 1
add0 48
law 14379
subst 14378 48 0 1209 14380
mulS 0 1
law 14382
subst 14375 14376 0 14381 14383
intro 14384
gen 14385
mp 14367 14373 14386
mp 50 14363 14387
intro 14388
= 118 25
imp 14390 3495
= 133 8
= 132 5
imp 14392 14393
all 14394
spec 40 17 1209
spec 14395 5 14396
spec 14391 1 14397
= 140 1
= 2960 1
spec 14 5 10536
subst 14400 13 8 14401 1209
subst 14399 42 8 14402 13288
mp 36 14398 14403
intro 14404
gen 14405
gen 14406
gen 14407
mp 47 14389 14408
intro 14409
+ 17 198
= 14411 13199
imp 14412 37
imp 38 14413
all 14414
= 3051 10540
imp 14416 109
ind 38
subst 13942 10540 1 10544 1209
subst 2721 3051 1 14419 13218
intro 14420
mp 14417 14418 14421
= 13253 9
inj 25 8
law 14424
= 2956 1
subst 14426 13199 9 14181 1209
= 1 2956
addS 17 1
law 14429
refl 14411
law 14431
subst 14428 14411 13253 14430 14432
subst 13255 14411 9 14427 14433
mp 14423 14425 14434
mp 36 1209 14435
intro 14436
intro 14437
gen 14438
mp 14415 14422 14439
gen 14440
gen 14441
mp 41 14410 14442
intro 14443
+ 117 18
= 14445 1
+ 14062 5
= 14447 1
+ 7966 1
+ 17 117
+ 14450 1
= 14451 8672
spec 2989 17 2990
spec 14452 1 14453
= 14447 13
spec 5714 5 5715
refl 19
law 14457
subst 14455 18 7966 14456 14458
subst 14448 14449 31 14454 14459
= 1 14447
+ 14062 1
= 14462 8671
spec 3184 5 3185
spec 14463 1 14464
subst 14461 19 20 14465 14458
subst 14446 19 31 14460 14466
gen 14467
gen 14468
gen 14469
mp 35 14444 14470
intro 14471
+ 17 13
+ 140 17
= 1 14474
spec 3184 1 3185
spec 2988 5 14476
refl 26
law 14478
subst 14475 26 14473 14477 14479
= 14445 118
refl 20
law 14482
subst 14481 8 13 8201 14483
subst 14446 14473 26 14480 14484
subst 14448 20 26 14485 14465
gen 14486
gen 14487
gen 14488
mp 30 14472 14489
intro 14490
+ 18 198
+ 17 13199
= 14492 14493
imp 21 14494
all 14495
+ 8 0
+ 5 10540
= 14497 14498
ind 21
+ 18 0
= 14501 1
= 18 25
= 1 3051
refl 10540
law 14505
subst 14504 10540 1 10544 14506
refl 8
law 14508
subst 14503 1 10540 14507 14509
add0 8
law 14511
subst 14502 8 14498 14510 14512
mp 14499 14500 14513
+ 14062 6
= 14515 1
s 19
s 14447
= 14518 1
s 20
s 14445
= 14521 1
+ 17 9
+ 117 14132
= 14524 118
= 1 13213
subst 14526 13199 9 14181 13226
refl 14523
law 14528
subst 14525 9 13199 14527 14529
= 1 14524
addS 17 8
law 14532
subst 14531 14523 14520 14533 14529
subst 14522 14523 14493 14530 14534
= 14518 198
refl 14517
law 14537
subst 14536 19 20 1209 14538
subst 14519 14520 14493 14535 14539
addS 18 1
law 14541
subst 14516 14517 14493 14540 14542
intro 14543
gen 14544
mp 14496 14514 14545
gen 14546
gen 14547
mp 24 14491 14548
intro 14549
= 13199 10504
imp 14 14551
all 14552
= 10540 2
ind 14
+ 0 5
= 1 14556
refl 2
law 14558
subst 14557 2 1 13962 14559
subst 13940 1 2 14560 10544
mp 14554 14555 14561
= 14132 1
s 13
= 1 10507
spec 11 1 1209
spec 10 5 14566
subst 14565 10504 14564 14567 10556
= 14132 198
refl 9
law 14570
subst 14569 8 13 1209 14571
subst 14563 14564 10504 14568 14572
subst 13214 9 10504 14573 14181
intro 14574
gen 14575
mp 14553 14562 14576
gen 14577
mp 16 14550 14578
intro 14579
+ 6 198
s 13199
= 14581 14582
imp 10 14583
all 14584
+ 198 0
= 14586 10541
ind 10
+ 6 0
= 14589 1
subst 13152 1 10540 14507 13175
add0 198
law 14592
subst 14590 198 10541 14591 14593
mp 14587 14588 14594
+ 173 6
= 14596 1
s 7
s 10510
= 14599 1
s 9
s 14132
= 14602 198
refl 14601
law 14604
subst 14603 9 13199 14527 14605
= 14599 198
refl 14598
law 14608
subst 14607 7 9 1209 14609
subst 14600 14601 14582 14606 14610
addS 6 1
law 14612
subst 14597 14598 14582 14611 14613
intro 14614
gen 14615
mp 14585 14595 14616
gen 14617
mp 12 14580 14618
intro 14619
+ 0 198
= 14621 198
imp 3 14622
all 14623
+ 0 0
= 14625 0
ind 3
add0 0
law 14628
mp 14626 14627 14629
+ 0 6
= 14631 1
s 2
s 14556
= 14634 198
refl 14633
law 14636
subst 14635 2 1 1209 14637
addS 0 1
law 14639
subst 14632 14633 198 14638 14640
intro 14641
gen 14642
mp 14624 14630 14643
mp 4 14620 14644"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False))) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1))))))) :=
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
