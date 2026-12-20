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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
= 17 0
imp 18 6
all 19
imp 20 6
+ 4 1
v n3
= 22 23
imp 24 6
all 25
imp 26 6
* 4 10
s 28
= 17 29
imp 30 6
all 31
imp 32 6
* 1 29
+ 34 4
= 13 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 13
+ 43 1
v n7
= 44 45
imp 46 6
all 47
imp 48 6
s 10
+ 50 1
* 43 23
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 1 53
+ 58 10
= 0 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
v n9
* 10 67
s 68
+ 69 1
s 43
* 71 23
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 0 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 49 87
all 88
all 89
s 23
+ 91 1
v n5
s 93
* 94 10
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 1 96
+ 101 23
= 13 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 10 1
= 122 0
imp 123 6
all 124
imp 125 6
s 0
+ 127 1
* 10 93
= 128 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 126 134
imp 135 6
imp 136 6
imp 121 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 27 142
imp 21 143
imp 144 6
imp 15 145
imp 146 6
imp 147 6
imp 12 148
imp 149 6
v n6
= 44 151
imp 152 6
all 153
imp 154 6
v n8
* 10 156
s 157
+ 158 1
= 159 73
imp 160 6
all 161
imp 162 6
+ 78 157
= 0 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 163 169
imp 170 6
imp 66 171
imp 155 172
all 173
all 174
* 127 10
s 176
= 92 177
imp 178 6
all 179
imp 180 6
* 1 177
+ 182 23
= 13 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 175 191
imp 192 6
imp 193 6
imp 42 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
+ 23 4
= 122 203
imp 204 6
all 205
imp 206 6
imp 202 207
imp 150 208
all 209
all 210
all 211
all 212"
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
= 113 51
imp 227 89
all 228
imp 229 89
imp 230 191
= 5 0
imp 232 191
* 51 5
s 234
= 217 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
v n6
= 169 249
imp 250 89
all 251
imp 252 89
* 168 112
s 254
= 7 255
imp 256 89
all 257
imp 258 89
* 1 255
+ 260 5
= 127 261
imp 262 89
all 263
imp 264 89
imp 265 89
imp 259 266
imp 267 89
v n8
* 5 269
s 270
+ 271 1
s 168
* 273 112
s 274
= 272 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 270
= 127 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 268 288
imp 253 289
all 290
all 291
s 112
+ 293 1
s 127
* 295 5
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 112
= 17 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
imp 292 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
= 8 112
imp 323 89
all 324
imp 325 89
* 5 127
= 294 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 326 332
imp 333 89
imp 334 89
imp 322 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 226 340
imp 221 341
imp 342 89
imp 233 343
imp 344 89
imp 345 89
imp 231 346
imp 347 89
imp 348 340
imp 226 349
imp 221 350
all 351
all 352
all 353
= 222 5
imp 355 89
all 356
imp 357 89
= 25 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
= 70 5
imp 366 89
all 367
imp 368 89
imp 192 108
imp 369 370
all 371
all 372
= 169 0
imp 374 89
all 375
imp 376 89
v n5
* 5 378
s 379
+ 380 1
= 381 275
imp 382 89
all 383
imp 384 89
+ 280 379
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 268 393
imp 377 394
all 395
all 396
imp 248 89
imp 397 398
imp 399 89
imp 400 89
imp 248 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 222 6
imp 411 89
all 412
imp 413 89
all 414
= 222 69
imp 416 89
all 417
imp 418 89
imp 358 419
imp 226 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 59 17
imp 440 89
all 441
imp 442 89
imp 326 443
imp 358 444
all 445
imp 121 89
imp 446 447
imp 448 89
imp 449 89
imp 358 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
= 7 293
imp 458 89
all 459
imp 460 89
* 293 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 255 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 259 482
imp 483 89
imp 484 268
all 485
all 486
all 487
all 488
imp 268 89
all 490
imp 491 89
all 492
all 493
all 494
imp 358 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 358 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 222 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
= 59 378
imp 523 89
all 524
imp 525 89
imp 522 526
imp 358 527
all 528
= 25 112
imp 530 89
all 531
imp 532 89
= 7 17
imp 534 89
all 535
imp 536 89
* 168 378
s 538
* 539 5
* 293 378
s 541
* 542 1
s 543
= 540 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 537 551
imp 533 552
imp 529 553
imp 518 554
all 555
all 556
all 557
all 558
s 70
* 5 560
+ 561 1
* 17 562
s 563
s 69
* 565 560
= 564 566
all 567
all 568
all 569
= 59 112
imp 571 89
all 572
imp 573 89
imp 204 574
imp 358 575
all 576
= 7 112
imp 578 89
all 579
imp 580 89
* 6 127
s 582
* 583 1
* 293 127
s 585
* 586 17
s 587
= 584 588
imp 589 89
all 590
imp 591 89
imp 581 592
all 593
imp 594 89
all 595
imp 596 89
imp 577 597
imp 226 598
all 599
all 600
s 462
+ 507 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 293
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
= 169 586
imp 615 89
all 616
imp 617 89
* 1 586
+ 619 17
= 378 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
* 586 1
= 628 5
imp 629 89
all 630
imp 631 89
+ 378 5
= 633 620
imp 634 89
all 635
imp 636 89
imp 637 89
imp 618 638
imp 639 89
imp 632 640
imp 627 641
all 642
all 643
all 644
all 645
all 646
= 222 112
imp 648 89
all 649
imp 650 89
= 59 127
imp 652 89
all 653
imp 654 89
imp 326 655
imp 358 656
all 657
= 5 620
imp 659 89
all 660
imp 661 89
imp 662 89
imp 618 663
imp 664 89
= 169 378
imp 666 89
all 667
imp 668 89
* 168 249
s 670
= 7 671
imp 672 89
all 673
imp 674 89
v n7
* 1 671
+ 677 5
= 676 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
= 112 678
imp 686 89
all 687
imp 688 89
imp 689 89
imp 675 690
imp 691 89
imp 685 692
imp 669 693
all 694
all 695
imp 696 89
imp 665 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 326 702
imp 658 703
imp 651 704
all 705
all 706
all 707
all 708
imp 268 522
all 710
all 711
all 712
all 713
imp 200 537
all 715
all 716
+ 295 1
s 378
= 718 719
imp 720 89
all 721
imp 722 89
+ 296 112
= 724 378
* 295 1
+ 726 17
= 727 378
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 293
imp 738 89
all 739
imp 740 89
+ 462 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 463 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 461 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 268 484
all 763
all 764
all 765
all 766
= 7 586
imp 768 89
all 769
imp 770 89
+ 619 5
= 378 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 627 780
all 781
all 782
all 783
all 784
all 785
= 128 5
imp 787 89
all 788
imp 789 89
* 168 127
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 112 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 685 805
imp 669 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 446 813
imp 358 814
all 815
all 816
all 817
all 818
* 168 676
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 269 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 268
imp 253 835
all 836
all 837
imp 838 89
imp 310 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
all 849
all 850
* 168 269
s 852
= 7 853
imp 854 89
all 855
imp 856 89
v n9
* 1 853
+ 859 5
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 857 865
imp 866 89
imp 867 685
imp 669 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 378 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 685
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 676
s 893
+ 894 1
= 895 275
imp 896 89
all 897
imp 898 89
+ 280 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 268 907
imp 253 908
all 909
all 910
imp 911 311
imp 912 89
imp 913 89
imp 248 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 249
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 378
s 931
+ 932 1
s 295
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 248 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
all 964
imp 922 89
all 966
imp 967 89
all 968
all 969
* 5 249
s 971
+ 972 1
= 973 275
imp 974 89
all 975
imp 976 89
+ 280 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 268 985
imp 377 986
all 987
all 988
= 294 235
imp 990 89
all 991
imp 992 89
+ 240 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 248 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 294 936
imp 1018 89
all 1019
imp 1020 89
+ 941 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 930 1030
imp 1031 89
imp 1032 89
imp 248 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 676
imp 1042 89
all 1043
imp 1044 89
imp 1045 289
all 1046
all 1047
* 719 5
s 1049
= 294 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 718 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 248 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 858
s 1118
+ 1119 1
= 1120 275
imp 1121 89
all 1122
imp 1123 89
+ 280 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 268 1132
imp 253 1133
all 1134
all 1135
imp 1136 311
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 269 249
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 378 112
s 1156
+ 1157 1
+ 249 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 248 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 922 1190
all 1191
all 1192
all 1193
= 169 269
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 923 5
s 1202
= 718 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 248 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 248 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 369
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 358
all 1251
all 1252
imp 358 1253
all 1254
= 222 378
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 378
imp 1269 89
all 1270
imp 1271 89
+ 378 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 275
imp 1286 89
all 1287
imp 1288 89
+ 280 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 268 1297
imp 1198 1298
all 1299
all 1300
= 294 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 248 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 378
imp 1326 89
all 1327
imp 1328 89
+ 719 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 518 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 522
imp 533 1352
imp 1351 1353
imp 518 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 348 191
imp 230 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 25 51
imp 1378 89
all 1379
imp 1380 89
imp 1381 191
= 0 0
imp 1383 191
= 217 17
imp 1385 89
all 1386
imp 1387 89
= 222 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 222 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1365 1398
imp 1399 89
imp 1400 89
imp 922 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1392 1406
imp 1388 1407
imp 1408 89
imp 1384 1409
imp 1410 89
imp 1411 89
imp 1382 1412
imp 1413 89
imp 1414 191
all 1415
all 1416
imp 1278 89
+ 112 51
= 8 1419
imp 1420 89
all 1421
imp 1422 89
hyp
= 113 1419
imp 1425 89
all 1426
imp 1427 89
= 25 127
imp 1429 89
all 1430
imp 1431 89
imp 790 108
imp 1432 1433
+ 17 51
spec 125 1 1424
spec 124 17 1436
spec 1434 1435 1437
= 25 17
imp 1439 89
all 1440
imp 1441 89
= 128 51
imp 1443 89
all 1444
imp 1445 89
imp 1446 232
imp 1278 232
= 217 127
imp 1449 89
all 1450
imp 1451 89
= 718 379
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 522 1457
imp 1458 89
imp 1459 89
imp 1242 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 651 1465
imp 1452 1466
imp 1467 89
imp 1448 1468
imp 1469 89
imp 1470 89
imp 1447 1471
imp 1472 89
= 113 112
imp 1474 89
all 1475
imp 1476 89
imp 1242 522
imp 1477 1478
imp 1351 1479
imp 518 1480
+ 249 1
= 1482 51
imp 1483 89
all 1484
imp 1485 89
imp 1486 1280
= 127 0
imp 1488 1280
= 217 249
imp 1490 89
all 1491
imp 1492 89
= 169 858
imp 1494 89
all 1495
imp 1496 89
v n11
* 5 1498
s 1499
+ 1500 1
= 1501 275
imp 1502 89
all 1503
imp 1504 89
+ 280 1499
= 127 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 268 1513
imp 1497 1514
all 1515
all 1516
s 676
* 1518 5
s 1519
= 294 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 112
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1517 1534
imp 1535 89
imp 1536 89
imp 248 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 8 249
imp 1546 89
all 1547
imp 1548 89
+ 923 1
= 1550 893
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1557 89
imp 1545 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1259 1563
imp 1493 1564
imp 1565 89
imp 1489 1566
imp 1567 89
imp 1568 89
imp 1487 1569
imp 1570 89
imp 253 1298
all 1572
all 1573
imp 1574 311
imp 1575 89
imp 1576 89
imp 248 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 1329
imp 1432 1586
imp 1571 1587
imp 1259 1588
all 1589
= 222 249
imp 1591 89
all 1592
imp 1593 89
+ 676 1
= 1595 51
imp 1596 89
all 1597
imp 1598 89
imp 1599 1278
= 378 0
imp 1601 1278
= 217 676
imp 1603 89
all 1604
imp 1605 89
v n12
* 5 1607
s 1608
+ 1609 1
= 1610 275
imp 1611 89
all 1612
imp 1613 89
+ 280 1608
= 127 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1614 1620
imp 1621 89
imp 268 1622
imp 1198 1623
all 1624
all 1625
imp 1626 1314
imp 1627 89
imp 1628 89
imp 248 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 8 676
imp 1638 89
all 1639
imp 1640 89
+ 1518 1
= 1642 270
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1637 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1594 1655
imp 1606 1656
imp 1657 89
imp 1602 1658
imp 1659 89
imp 1660 89
imp 1600 1661
imp 1662 89
imp 253 1514
all 1664
all 1665
imp 1666 311
imp 1667 89
imp 1668 89
imp 248 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 1549
imp 533 1678
imp 1663 1679
imp 1594 1680
all 1681
all 1682
+ 269 1
= 1684 51
imp 1685 89
all 1686
imp 1687 89
imp 1688 1278
= 217 269
imp 1690 89
all 1691
imp 1692 89
v n13
* 5 1694
s 1695
+ 1696 1
= 1697 275
imp 1698 89
all 1699
imp 1700 89
+ 280 1695
= 127 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 268 1709
imp 1198 1710
all 1711
all 1712
imp 1713 1314
imp 1714 89
imp 1715 89
imp 248 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
= 1330 1118
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1329 1729
imp 1730 89
imp 1731 89
imp 1724 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 518 1737
imp 1693 1738
imp 1739 89
imp 1281 1740
imp 1741 89
imp 1742 89
imp 1689 1743
imp 1744 89
imp 253 1623
all 1746
all 1747
imp 1748 311
imp 1749 89
imp 1750 89
imp 248 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 522
imp 533 1760
imp 1745 1761
imp 518 1762
all 1763
all 1764
all 1765
spec 1376 112 1424
spec 1766 17 1767
spec 1683 5 1768
spec 1590 5 1769
spec 1481 1 1770
= 0 17
imp 1772 89
= 2 112
imp 1774 89
all 1775
imp 1776 89
= 0 1
imp 1778 89
imp 1779 358
imp 97 1780
spec 210 0 1424
spec 1781 17 1782
spec 97 17 1424
mp 1777 1783 1784
refl 0
law 1786
subst 191 0 17 1424 1787
mp 1278 1424 1788
intro 1789
mp 1773 1785 1790
mp 651 1771 1791
mp 1473 1792 1424
spec 92 5 1424
mp 1442 1793 1794
mp 322 1795 1424
mp 326 1438 1796
= 1435 1435
spec 1426 51 1424
refl 1435
law 1800
mp 1798 1799 1801
intro 1802
mp 1428 1797 1803
mp 1423 1424 1804
intro 1805
= 1 1435
spec 110 1 1424
spec 109 1435 1808
+ 1 51
= 51 1810
= 1 112
refl 17
law 1813
subst 1812 17 0 1424 1814
+ 0 51
= 1 1816
spec 3 51 1424
refl 1816
law 1819
subst 1817 1816 51 1818 1820
subst 1811 0 17 1815 1821
imp 377 289
all 1823
all 1824
imp 1825 1002
imp 1826 89
imp 1827 89
imp 248 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 377 1133
all 1837
all 1838
imp 1839 1002
imp 1840 89
imp 1841 89
imp 248 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 1014
spec 1016 112 1424
spec 1851 1 1852
imp 669 1133
all 1854
all 1855
* 293 5
s 1857
= 718 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 127
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1856 1872
imp 1873 89
imp 1874 89
imp 248 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1383 232
= 222 379
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1365 1889
imp 1890 89
imp 1891 89
imp 1242 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1392 1897
imp 1452 1898
imp 1899 89
imp 1884 1900
imp 1901 89
imp 1902 89
imp 1447 1903
imp 1904 89
imp 1277 191
= 222 971
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1365 1911
imp 1912 89
imp 1913 89
imp 1585 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1392 1919
imp 1272 1920
imp 1921 89
imp 1384 1922
imp 1923 89
imp 1924 89
imp 1906 1925
imp 1926 89
imp 1927 191
spec 1416 112 1424
spec 1928 5 1929
imp 191 1278
= 169 971
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 204 1936
imp 1937 89
imp 1938 89
imp 1325 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 358 1944
imp 1272 1945
imp 1946 89
imp 1931 1947
imp 1948 89
imp 1949 89
imp 1279 1950
imp 1951 89
subst 1952 17 0 1424 1424
mp 1905 1930 1953
subst 1883 5 0 1954 1424
mp 1836 1853 1955
subst 104 51 1435 1822 1956
mp 1807 1809 1957
mp 1423 1424 1958
intro 1959
mp 1418 1806 1960
intro 1961
dne 1962
intro 1963
intro 1964
gen 1965
gen 1966
gen 1967
gen 1968
intro 1969
mp 1411 1424 1424
intro 1971
intro 1972
mp 1413 1424 1973
intro 1974
dne 1975
mp 1384 1424 1424
intro 1977
intro 1978
mp 1410 1976 1979
intro 1980
dne 1981
mp 1383 1982 1787
intro 1983
gen 1984
gen 1985
mp 1417 1970 1986
intro 1987
imp 1277 89
= 113 127
imp 1990 89
all 1991
imp 1992 89
imp 1045 1298
all 1994
all 1995
imp 1996 1064
imp 1997 89
imp 1998 89
imp 248 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 1329
imp 1993 2008
imp 1571 2009
imp 1259 2010
imp 1493 2011
imp 1599 1488
imp 1601 1488
= 169 1282
imp 2015 89
all 2016
imp 2017 89
imp 2018 1623
all 2019
all 2020
s 269
* 2022 5
s 2023
= 294 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 112
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2021 2038
imp 2039 89
imp 2040 89
imp 248 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 1650
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1594 2054
imp 1606 2055
imp 2056 89
imp 2014 2057
imp 2058 89
imp 2059 89
imp 2013 2060
imp 2061 89
= 25 378
imp 2063 89
all 2064
imp 2065 89
imp 2066 1678
imp 2062 2067
imp 1594 2068
imp 1606 2069
all 2070
= 222 676
imp 2072 89
all 2073
imp 2074 89
= 249 0
imp 2076 1278
= 8 269
imp 2078 89
all 2079
imp 2080 89
+ 2022 1
= 2082 1118
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
imp 2089 89
imp 1724 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2075 2095
imp 1693 2096
imp 2097 89
imp 2077 2098
imp 2099 89
imp 2100 89
imp 1689 2101
imp 2102 89
imp 1759 1641
imp 533 2104
imp 2103 2105
imp 2075 2106
imp 1693 2107
all 2108
all 2109
= 217 858
imp 2111 89
all 2112
imp 2113 89
+ 858 1
= 2115 51
imp 2116 89
all 2117
imp 2118 89
imp 2119 1278
v n14
* 5 2121
s 2122
+ 2123 1
= 2124 275
imp 2125 89
all 2126
imp 2127 89
+ 280 2122
= 127 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
imp 268 2136
imp 1198 2137
all 2138
all 2139
imp 2140 1314
imp 2141 89
imp 2142 89
imp 248 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 1330 1283
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 1329 2156
imp 2157 89
imp 2158 89
imp 2151 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 518 2164
imp 2114 2165
imp 2166 89
imp 1281 2167
imp 2168 89
imp 2169 89
imp 2120 2170
imp 2171 89
imp 253 1710
all 2173
all 2174
imp 2175 311
imp 2176 89
imp 2177 89
imp 248 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 522
imp 533 2187
imp 2172 2188
imp 518 2189
imp 2114 2190
all 2191
all 2192
all 2193
spec 1360 127 1424
spec 2194 112 2195
spec 2110 17 2196
spec 2071 5 2197
spec 2012 1 2198
= 1482 5
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
= 7 249
imp 2205 89
all 2206
imp 2207 89
imp 2204 2208
spec 716 127 1424
spec 2209 51 2210
mp 1989 2211 1424
mp 1272 2199 2212
mp 518 2213 1424
mp 1351 2214 1424
mp 533 2215 1424
mp 1147 2216 1424
mp 522 1424 2217
intro 2218
= 1 5
imp 377 1298
all 2221
all 2222
imp 2223 1002
imp 2224 89
imp 2225 89
imp 248 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 1014
spec 1016 127 1424
spec 2235 1 2236
imp 669 1298
all 2238
all 2239
imp 2240 1872
imp 2241 89
imp 2242 89
imp 248 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 25 0
imp 2252 89
all 2253
imp 2254 89
spec 1366 5 1424
imp 1486 191
imp 1488 191
imp 1677 1558
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 1259 2263
imp 1493 2264
imp 2265 89
imp 2258 2266
imp 2267 89
imp 2268 89
imp 2257 2269
imp 2270 89
imp 2271 191
imp 1486 2272
imp 1599 191
= 294 270
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 326 2279
imp 2280 89
imp 2281 89
imp 1759 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 226 2287
imp 1606 2288
imp 2289 89
imp 233 2290
imp 2291 89
imp 2292 89
imp 2274 2293
imp 2294 89
imp 2295 191
imp 1599 2296
all 2297
spec 1371 127 1424
spec 2298 112 2299
spec 2273 17 2300
mp 1277 2301 1424
mp 1351 2302 1424
subst 121 17 0 2303 1424
mp 2255 2256 2304
subst 2251 5 0 2305 1424
mp 1850 2237 2306
refl 1
law 2308
subst 2220 1 51 2307 2309
subst 1329 51 1 2310 1424
mp 522 1424 2311
intro 2312
mp 1989 2219 2313
intro 2314
dne 2315
intro 2316
intro 2317
intro 2318
intro 2319
gen 2320
gen 2321
gen 2322
gen 2323
gen 2324
mp 1377 1988 2325
intro 2326
mp 231 1424 1424
intro 2328
intro 2329
mp 347 1424 2330
intro 2331
dne 2332
mp 230 2333 1424
intro 2334
intro 2335
gen 2336
gen 2337
gen 2338
mp 1372 2327 2339
intro 2340
spec 214 1 1424
spec 213 0 2342
mp 1365 2343 1424
spec 97 1 1424
mp 97 2344 2345
intro 2346
gen 2347
mp 1367 2341 2348
intro 2349
imp 2271 2263
imp 1259 2351
imp 1493 2352
imp 2295 2287
imp 226 2354
imp 1606 2355
all 2356
spec 353 127 1424
spec 2357 112 2358
spec 2353 17 2359
mp 1272 2360 1424
mp 518 2361 1424
mp 1351 2362 1424
= 128 17
imp 2364 89
all 2365
imp 2366 89
imp 108 790
imp 2367 2368
all 2369
spec 125 5 1424
spec 2370 1 2371
spec 123 127 2372
imp 1996 1100
imp 2374 89
imp 2375 89
imp 248 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
= 128 378
imp 2385 89
all 2386
imp 2387 89
imp 1198 1514
all 2389
all 2390
= 1330 1203
imp 2392 89
all 2393
imp 2394 89
+ 1208 378
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 2391 2404
imp 2405 89
imp 2406 89
imp 248 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 1545 121
imp 2415 2416
imp 2388 2417
imp 2075 2418
= 222 269
imp 2420 89
all 2421
imp 2422 89
= 1273 249
imp 2424 89
all 2425
imp 2426 89
imp 1497 1623
all 2428
all 2429
= 718 1520
imp 2431 89
all 2432
imp 2433 89
+ 1525 127
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 2442 89
imp 2430 2443
imp 2444 89
imp 2445 89
imp 248 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2049 108
imp 2454 2455
imp 2427 2456
imp 2423 2457
all 2458
= 222 858
imp 2460 89
all 2461
imp 2462 89
= 1482 112
imp 2464 89
all 2465
imp 2466 89
imp 2018 1710
all 2468
all 2469
= 718 2024
imp 2471 89
all 2472
imp 2473 89
+ 2029 127
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 2482 89
imp 2470 2483
imp 2484 89
imp 2485 89
imp 248 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 1045 1710
all 2495
all 2496
imp 2497 1064
imp 2498 89
imp 2499 89
imp 248 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 108
imp 2494 2509
imp 2467 2510
imp 2463 2511
all 2512
all 2513
= 222 1282
imp 2515 89
all 2516
imp 2517 89
imp 2140 1217
imp 2519 89
imp 2520 89
imp 248 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 1045 2137
all 2530
all 2531
imp 2532 1064
imp 2533 89
imp 2534 89
imp 248 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 108
imp 2529 2544
imp 132 2545
imp 2518 2546
all 2547
all 2548
all 2549
spec 1267 378 1424
spec 2550 17 2551
spec 2514 112 2552
spec 2459 5 2553
spec 2419 1 2554
= 222 216
imp 2556 89
all 2557
imp 2558 89
= 217 5
imp 2560 89
all 2561
imp 2562 89
imp 2563 358
imp 2559 2564
imp 108 358
imp 226 2566
all 2567
spec 125 51 1424
spec 2568 216 2569
spec 2565 378 2570
spec 102 51 1424
mp 2559 2571 2572
mp 1493 2573 1424
mp 1594 2555 2574
mp 1993 2575 1424
mp 2384 2576 1424
mp 1325 2577 1424
mp 108 2373 2578
mp 1329 2579 1424
intro 2580
mp 1334 1424 1424
intro 2582
intro 2583
mp 1336 1424 2584
intro 2585
dne 2586
mp 1334 2581 2587
intro 2588
mp 1329 1424 1424
intro 2590
intro 2591
mp 1336 1424 2592
intro 2593
dne 2594
mp 1329 2589 2595
intro 2596
mp 1337 1424 1424
intro 2598
intro 2599
mp 1339 1424 2600
intro 2601
dne 2602
mp 1337 2597 2603
intro 2604
mp 1325 1424 1424
intro 2606
intro 2607
mp 1339 1424 2608
intro 2609
dne 2610
mp 1325 2605 2611
intro 2612
mp 1340 2613 1424
mp 2066 1424 2614
intro 2615
gen 2616
mp 1342 2363 2617
intro 2618
dne 2619
intro 2620
intro 2621
intro 2622
intro 2623
intro 2624
gen 2625
gen 2626
gen 2627
gen 2628
gen 2629
mp 1361 2350 2630
intro 2631
= 424 5
imp 2633 89
all 2634
imp 2635 89
imp 192 121
imp 2636 2637
spec 372 5 1424
spec 2638 1 2639
= 1273 127
imp 2641 89
all 2642
imp 2643 89
imp 1497 1298
all 2645
all 2646
= 1330 1520
imp 2648 89
all 2649
imp 2650 89
+ 1525 378
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2647 2660
imp 2661 89
imp 2662 89
imp 248 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 1325 2636
imp 2671 2672
imp 2644 2673
= 1482 378
imp 2675 89
all 2676
imp 2677 89
imp 2018 1514
all 2679
all 2680
imp 2681 2483
imp 2682 89
imp 2683 89
imp 248 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 1545 369
imp 2692 2693
imp 2678 2694
all 2695
= 1595 112
imp 2697 89
all 2698
imp 2699 89
= 169 1498
imp 2701 89
all 2702
imp 2703 89
imp 2704 1623
all 2705
all 2706
s 858
* 2708 5
s 2709
= 718 2710
imp 2711 89
all 2712
imp 2713 89
* 1 2710
+ 2715 127
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2714 2721
imp 2722 89
imp 2723 89
imp 2707 2724
imp 2725 89
imp 2726 89
imp 248 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 1045 1623
all 2736
all 2737
imp 2738 1064
imp 2739 89
imp 2740 89
imp 248 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 369
imp 2735 2750
imp 2700 2751
all 2752
all 2753
imp 1713 1217
imp 2755 89
imp 2756 89
imp 248 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2508 369
imp 2765 2766
imp 132 2767
all 2768
all 2769
all 2770
spec 1249 127 1424
spec 2771 112 2772
spec 2754 17 2773
spec 2696 5 2774
spec 2674 1 2775
mp 132 2776 1424
mp 1228 2777 1424
mp 1242 2778 1424
mp 369 2640 2779
imp 358 1779
spec 189 0 1424
spec 2781 1 2782
imp 1325 358
imp 1677 358
all 2785
spec 1254 127 1424
mp 1259 2787 1424
spec 2786 17 2788
spec 2784 1 2789
mp 1242 2790 1424
mp 358 2783 2791
subst 2220 1 0 1424 2309
mp 1778 2792 2793
intro 2794
mp 192 2780 2795
intro 2796
intro 2797
intro 2798
intro 2799
gen 2800
gen 2801
gen 2802
gen 2803
gen 2804
mp 1268 2632 2805
intro 2806
imp 1041 358
all 2808
imp 1252 2809
all 2810
imp 1013 358
all 2812
ind 1252
imp 377 908
all 2815
all 2816
imp 2817 1002
imp 2818 89
imp 2819 89
imp 248 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 1014
spec 1016 5 1424
spec 2829 1 2830
mp 1013 2831 1424
subst 2220 1 51 2832 2309
spec 92 51 1424
subst 358 51 1 2833 2834
intro 2835
gen 2836
mp 2813 2814 2837
= 169 1518
imp 2839 89
all 2840
imp 2841 89
imp 2842 289
all 2843
all 2844
s 719
* 2846 5
s 2847
= 294 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 112
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2845 2862
imp 2863 89
imp 2864 89
imp 248 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 1201 1314
imp 2874 89
imp 2875 89
imp 248 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
* 1 127
= 5 2885
imp 2886 89
imp 2884 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2873 2892
imp 927 1133
all 2894
all 2895
imp 2896 1030
imp 2897 89
imp 2898 89
imp 248 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
* 1 378
= 5 2908
imp 2909 89
imp 2007 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2907 2915
all 2916
spec 1086 17 1424
spec 2917 5 2918
spec 2893 1 2919
mp 1041 2920 1424
= 1 17
mp 1077 1424 1424
intro 2923
intro 2924
mp 1079 1424 2925
intro 2926
dne 2927
refl 5
law 2929
subst 2922 5 1076 2928 2930
spec 422 1 1424
spec 421 112 2932
imp 2884 358
spec 2934 1 1424
mp 1075 1424 1424
intro 2936
intro 2937
mp 1079 1424 2938
intro 2939
dne 2940
mp 1075 2935 2941
mp 358 2933 2942
mp 518 2943 1424
subst 358 1076 5 2931 2944
mp 226 1424 2945
intro 2946
gen 2947
mp 1082 2921 2948
intro 2949
dne 2950
intro 2951
gen 2952
intro 2953
gen 2954
mp 2811 2838 2955
intro 2956
gen 2957
mp 1255 2807 2958
intro 2959
imp 1677 89
all 2961
imp 1759 89
all 2963
imp 2964 89
spec 969 378 1424
spec 2965 1 2966
* 127 1
= 2968 112
imp 2969 89
all 2970
imp 2971 89
* 378 1
= 2973 5
imp 2974 89
all 2975
imp 2976 89
imp 1517 2660
imp 2978 89
imp 2979 89
imp 248 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
* 249 112
s 2989
+ 2990 1
= 2991 1520
imp 2992 89
all 2993
imp 2994 89
+ 1525 2989
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 3003 89
imp 1517 3004
imp 3005 89
imp 3006 89
imp 248 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
* 676 127
s 3016
+ 3017 1
= 3018 2024
imp 3019 89
all 3020
imp 3021 89
+ 2029 3016
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3022 3028
imp 3029 89
imp 3030 89
imp 2021 3031
imp 3032 89
imp 3033 89
imp 248 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
* 127 5
= 3043 1
imp 2049 3044
imp 3042 3045
imp 2704 1710
all 3047
all 3048
imp 3049 2724
imp 3050 89
imp 3051 89
imp 248 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 294 2710
imp 3061 89
all 3062
imp 3063 89
+ 2715 112
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3064 3070
imp 3071 89
imp 3072 89
imp 3049 3073
imp 3074 89
imp 3075 89
imp 248 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 104
imp 3060 3085
all 3086
imp 2532 1100
imp 3088 89
imp 3089 89
imp 248 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 2543 104
imp 3098 3099
all 3100
all 3101
spec 1116 249 1424
spec 3102 127 3103
spec 3087 424 3104
spec 3046 17 3105
imp 669 1623
all 3107
all 3108
= 3018 1858
imp 3110 89
all 3111
imp 3112 89
+ 1863 3016
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 3109 3122
imp 3123 89
imp 3124 89
imp 248 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 1498 676
= 169 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 1623
all 3139
all 3140
* 676 112
s 3142
+ 3143 1
+ 858 378
s 3145
* 3146 5
s 3147
= 3144 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 3142
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3141 3162
imp 3163 89
imp 3164 89
imp 248 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 2749 3173
+ 1607 249
= 169 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 1710
all 3180
all 3181
* 269 112
s 3183
+ 3184 1
+ 1282 127
s 3186
* 3187 5
s 3188
= 3185 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 3183
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3182 3203
imp 3204 89
imp 3205 89
imp 248 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 2186 3214
all 3215
= 1550 2024
imp 3217 89
all 3218
imp 3219 89
+ 2029 249
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 3228 89
imp 2681 3229
imp 3230 89
imp 3231 89
imp 248 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 2707 3073
imp 3241 89
imp 3242 89
imp 248 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 253 2137
all 3252
all 3253
imp 3254 311
imp 3255 89
imp 3256 89
imp 248 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
+ 1694 249
= 169 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 2137
all 3271
all 3272
+ 1498 127
s 3274
* 3275 5
s 3276
= 1158 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 1156
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 89
imp 3273 3291
imp 3292 89
imp 3293 89
imp 248 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3265 3302
all 3303
all 3304
imp 3251 3305
v n15
* 5 3307
s 3308
+ 3309 1
= 3310 275
imp 3311 89
all 3312
imp 3313 89
+ 280 3308
= 127 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 268 3322
imp 253 3323
all 3324
all 3325
imp 3326 311
imp 3327 89
imp 3328 89
imp 248 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 1152 3323
all 3338
all 3339
imp 3340 1176
imp 3341 89
imp 3342 89
imp 248 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3337 3351
all 3352
all 3353
imp 2186 3354
all 3355
spec 1193 249 1424
spec 3356 378 3357
spec 3306 112 3358
mp 3240 3359 1424
spec 3216 5 3360
spec 3174 1 3361
mp 1677 3362 1424
subst 3133 633 127 1424 3363
mp 3015 3106 3364
mp 2988 3365 1424
= 424 424
= 2968 3043
imp 3368 89
spec 3369 1 1424
refl 424
law 3371
mp 3367 3370 3372
intro 3373
subst 2977 424 17 3366 3374
mp 2972 1424 3375
intro 3376
gen 3377
mp 2962 2967 3378
intro 3379
dne 3380
mp 428 1424 3381
intro 3382
gen 3383
mp 131 1424 3384
intro 3385
dne 3386
intro 3387
intro 3388
intro 3389
gen 3390
gen 3391
gen 3392
gen 3393
gen 3394
mp 1250 2960 3395
intro 3396
+ 269 923
= 169 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 1133
all 3403
all 3404
+ 249 295
s 3406
* 3407 5
s 3408
= 1158 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 1156
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
imp 3422 89
imp 3405 3423
imp 3424 89
imp 3425 89
imp 248 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 2907 3434
all 3435
imp 1189 3436
all 3437
+ 676 0
= 169 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 289
all 3444
all 3445
* 127 112
s 3447
+ 3448 1
+ 378 0
s 3450
* 3451 5
s 3452
= 3449 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 3447
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
imp 3446 3467
imp 3468 89
imp 3469 89
imp 248 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 1836 3478
all 3479
ind 1189
+ 269 0
= 169 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 1133
all 3487
all 3488
+ 249 0
s 3490
* 3491 5
s 3492
= 294 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 112
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 89
imp 3489 3507
imp 3508 89
imp 3509 89
imp 248 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
= 1 69
= 70 17
mp 1836 1853 1424
subst 2220 1 51 3521 2309
spec 53 5 1424
subst 3520 51 1 3522 3523
refl 59
law 3525
subst 3519 59 5 3524 3526
= 1330 1858
imp 3528 89
all 3529
imp 3530 89
+ 1863 378
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 3539 89
imp 1856 3540
imp 3541 89
imp 3542 89
imp 248 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
+ 17 0
+ 112 0
= 1 3553
add0 17
law 3555
refl 3552
law 3557
subst 3554 3552 17 3556 3558
subst 3551 17 3552 3559 1424
subst 3518 5 59 3527 3560
intro 3561
gen 3562
mp 3480 3481 3563
imp 2842 1298
all 3565
all 3566
imp 3567 2862
imp 3568 89
imp 3569 89
imp 248 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 2391 1314
imp 3579 89
imp 3580 89
imp 248 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
* 1 249
= 5 3590
imp 3591 89
imp 3589 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3578 3597
imp 927 1514
all 3599
all 3600
imp 3601 1030
imp 3602 89
imp 3603 89
imp 248 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
* 1 676
= 5 3613
imp 3614 89
imp 2749 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3612 3620
all 3621
spec 1086 127 1424
spec 3622 5 3623
spec 3598 1 3624
mp 2907 3625 1424
+ 858 1518
= 169 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 1298
all 3632
all 3633
* 249 127
s 3635
+ 3636 1
+ 676 719
s 3638
* 3639 5
s 3640
= 3637 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 3635
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 3634 3655
imp 3656 89
imp 3657 89
imp 248 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
+ 1282 2022
= 169 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 1514
all 3672
all 3673
s 3398
* 3675 5
s 3676
= 294 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 112
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 89
imp 3674 3691
imp 3692 89
imp 3693 89
imp 248 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
* 424 378
* 3043 249
= 3704 1
* 112 2908
* 127 971
= 3707 2968
subst 2922 5 2908 1424 2930
refl 3706
law 3710
subst 3708 2908 5 3709 3711
* 1 931
= 1 3707
= 3707 1
* 1076 378
* 327 1
* 5 2968
= 3717 3718
spec 86 1 1424
spec 85 112 3720
spec 3719 378 3721
= 3704 3590
= 2968 2885
spec 66 112 1424
spec 3724 1 3725
refl 3703
law 3727
subst 3723 424 1076 3726 3728
= 1 3704
* 3043 1
* 127 59
= 3731 3732
* 378 5
* 3734 1
* 378 59
= 3735 3736
all 3737
spec 86 112 1424
spec 3738 1 3739
spec 3733 378 3740
subst 3730 3703 3706 3741 3728
subst 3715 3703 3716 3729 3742
subst 3715 3716 3713 3722 3743
subst 3714 3706 3713 3744 3711
subst 3705 3716 3713 3722 3729
subst 3705 3713 3706 3745 3746
subst 3705 3706 148 3712 3747
imp 669 1514
all 3749
all 3750
* 3016 858
s 3752
+ 3753 1
= 3754 1858
imp 3755 89
all 3756
imp 3757 89
+ 1863 3752
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 3751 3767
imp 3768 89
imp 3769 89
imp 248 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
s 133
+ 127 168
+ 378 112
s 3781
= 3782 1
+ 17 127
+ 51 3784
+ 378 293
= 1 3786
= 3786 1
+ 51 17
+ 127 3789
+ 51 112
+ 378 3791
= 3792 1
+ 51 133
+ 51 3781
= 3795 222
+ 1 378
= 1273 3797
spec 15 127 1424
spec 3798 17 3799
refl 3794
law 3801
subst 3796 133 3784 3800 3802
+ 378 222
+ 51 1273
= 3804 3805
+ 249 8
+ 5 1482
= 3807 3808
all 3809
spec 34 127 1424
spec 3810 51 3811
spec 3806 17 3812
subst 3793 3794 3785 3803 3813
= 3786 1273
= 293 1
+ 1 112
= 113 3817
spec 15 17 1424
spec 3818 51 3819
= 1 1419
= 1419 1
s 3552
s 3553
= 3824 193
refl 3823
law 3826
subst 3825 3552 17 3556 3827
addS 17 0
law 3829
subst 3822 3823 168 3828 3830
subst 3821 1435 168 3831 1801
subst 3816 1435 3789 3820 3832
refl 3780
law 3834
subst 3815 168 3789 3833 3835
subst 3788 3790 3785 3814 3836
subst 3787 3780 3785 3837 3835
+ 3784 51
+ 112 378
+ 3840 51
= 3841 1
+ 51 127
+ 17 3843
+ 112 222
+ 51 113
= 3845 3846
+ 127 8
+ 5 128
= 3848 3849
all 3850
spec 34 17 1424
spec 3851 51 3852
spec 3847 127 3853
+ 127 51
+ 17 3855
+ 378 51
+ 112 3857
= 3858 113
spec 3798 51 3799
refl 3856
law 3861
subst 3859 3855 3843 3860 3862
+ 3840 1
+ 112 1273
= 3864 3865
+ 127 5
+ 3867 1
= 3868 3848
all 3869
spec 23 17 1424
spec 3870 127 3871
spec 3866 51 3872
subst 3842 3856 3844 3863 3873
subst 3842 3844 3785 3854 3874
s 3784
= 1 3841
+ 3784 0
s 3878
+ 3840 0
s 3880
= 3881 193
add0 3784
law 3883
refl 3879
law 3885
subst 3882 3878 3784 3884 3886
addS 3784 0
law 3888
subst 3842 3879 3876 3887 3889
refl 3839
law 3891
subst 3877 3839 3876 3890 3892
= 3782 193
refl 3779
law 3895
subst 3894 133 3784 3800 3896
subst 3783 3876 3839 3893 3897
subst 3783 3839 3785 3875 3898
subst 3783 3785 3780 3838 3899
+ 858 676
= 169 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 1298
all 3906
all 3907
+ 676 378
s 3909
* 3910 5
s 3911
= 2991 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 2989
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3908 3926
imp 3927 89
imp 3928 89
imp 248 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
+ 1282 269
= 169 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 1514
all 3943
all 3944
s 1148
* 3946 5
s 3947
= 294 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 112
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 89
imp 3945 3962
imp 3963 89
imp 3964 89
imp 248 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
s 3938
= 169 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 1514
all 3979
all 3980
* 112 858
s 3982
+ 3983 1
s 3946
* 3985 5
s 3986
= 3984 3987
imp 3988 89
all 3989
imp 3990 89
* 1 3987
+ 3992 3982
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3991 3998
imp 3999 89
imp 4000 89
imp 3981 4001
imp 4002 89
imp 4003 89
imp 248 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3973 4012
imp 927 1623
all 4014
all 4015
* 112 1282
s 4017
+ 4018 1
= 4019 936
imp 4020 89
all 4021
imp 4022 89
+ 941 4017
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 4016 4032
imp 4033 89
imp 4034 89
imp 248 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 1759 4043
all 4044
spec 964 378 1424
spec 4045 133 4046
spec 4013 424 4047
= 3144 3948
imp 4049 89
all 4050
imp 4051 89
+ 3953 3142
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 3945 4061
imp 4062 89
imp 4063 89
imp 248 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 3589 4072
spec 4073 1 1424
mp 2007 4074 1424
mp 3937 4048 4075
subst 3778 3779 3780 3900 4076
subst 3702 3703 148 3748 4077
intro 4078
mp 2909 1424 1424
intro 4080
intro 4081
mp 2911 1424 4082
intro 4083
dne 4084
mp 2909 4079 4085
intro 4086
mp 2007 1424 1424
intro 4088
intro 4089
mp 2911 1424 4090
intro 4091
dne 4092
mp 2007 4087 4093
intro 4094
mp 2912 4095 1424
mp 3666 1424 4096
intro 4097
gen 4098
mp 2914 3626 4099
intro 4100
dne 4101
intro 4102
gen 4103
intro 4104
gen 4105
mp 3438 3564 4106
intro 4107
gen 4108
gen 4109
gen 4110
mp 1194 3397 4111
intro 4112
= 718 2848
imp 4114 89
all 4115
imp 4116 89
+ 2853 127
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 89
imp 2845 4126
imp 4127 89
imp 4128 89
imp 248 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 2873 104
imp 4137 4138
all 4139
all 4140
imp 1115 4141
all 4142
= 718 235
imp 4144 89
all 4145
imp 4146 89
+ 240 127
= 17 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4147 4153
imp 4154 89
imp 4155 89
imp 2817 4156
imp 4157 89
imp 4158 89
imp 248 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 2828 104
imp 4167 4168
all 4169
all 4170
ind 1115
= 17 1
imp 1836 1014
spec 1016 17 1424
spec 4174 1 4175
mp 2828 4176 1424
subst 2220 1 51 4177 2309
spec 4174 5 4175
mp 4167 4179 1424
subst 4173 51 1 4178 4180
intro 4181
intro 4182
gen 4183
gen 4184
mp 4171 4172 4185
= 17 2885
imp 4187 89
imp 2884 4188
imp 4189 89
imp 4190 89
all 4191
= 169 2022
imp 4193 89
all 4194
imp 4195 89
imp 4196 1133
all 4197
all 4198
s 923
* 4200 5
s 4201
= 294 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 112
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
imp 4199 4216
imp 4217 89
imp 4218 89
imp 248 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 2647 1534
imp 4228 89
imp 4229 89
imp 248 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 2910
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4227 4243
imp 927 1298
all 4245
all 4246
imp 4247 1030
imp 4248 89
imp 4249 89
imp 248 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 1045 1514
all 4259
all 4260
imp 4261 1064
imp 4262 89
imp 4263 89
imp 248 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 3592
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4258 4277
all 4278
spec 1086 112 1424
spec 4279 17 4280
spec 4244 5 4281
mp 4137 4282 1424
= 17 2908
imp 4284 89
imp 4238 4285
imp 4286 89
imp 4287 89
all 4288
= 718 4202
imp 4290 89
all 4291
imp 4292 89
+ 4207 127
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 89
imp 4199 4302
imp 4303 89
imp 4304 89
imp 248 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 169 2708
imp 4314 89
all 4315
imp 4316 89
imp 4317 1298
all 4318
all 4319
s 1518
* 4321 5
s 4322
= 294 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 112
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
imp 4320 4337
imp 4338 89
imp 4339 89
imp 248 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 2681 2038
imp 4349 89
imp 4350 89
imp 248 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 3592
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4348 4364
spec 3622 112 3623
spec 4365 5 4366
mp 4313 4367 1424
= 112 17
= 127 1
* 17 249
= 4371 1
mp 4284 1424 1424
intro 4373
intro 4374
mp 4286 1424 4375
intro 4376
dne 4377
subst 1812 17 2908 4378 1814
= 4371 3590
imp 2647 2443
imp 4381 89
imp 4382 89
imp 248 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 1330 2024
imp 4392 89
all 4393
imp 4394 89
+ 2029 378
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 89
imp 2681 4404
imp 4405 89
imp 4406 89
imp 248 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4359 4173
imp 4415 4416
imp 3251 104
imp 2735 4418
all 4419
spec 4420 5 1424
spec 4417 1 4421
= 112 379
imp 4423 89
imp 4391 4424
mp 4391 1424 1424
intro 4426
intro 4427
mp 4425 1424 4428
intro 4429
dne 4430
mp 4391 4422 4431
mp 4238 1424 1424
intro 4433
intro 4434
mp 4286 1424 4435
intro 4436
dne 4437
mp 4238 4432 4438
refl 379
law 4440
subst 4380 5 1 4439 4441
subst 4372 2908 17 4379 4442
mp 4423 1424 1424
intro 4444
intro 4445
mp 4425 1424 4446
intro 4447
dne 4448
subst 4370 379 17 4443 4449
mp 4369 1424 4450
intro 4451
gen 4452
mp 4289 4368 4453
intro 4454
dne 4455
mp 37 1424 4456
intro 4457
gen 4458
mp 4192 4283 4459
intro 4460
dne 4461
intro 4462
intro 4463
gen 4464
gen 4465
intro 4466
gen 4467
mp 4143 4186 4468
gen 4469
mp 1117 4113 4470
intro 4471
imp 4192 89
= 112 2908
imp 4474 89
imp 4238 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
* 719 17
s 4481
= 7 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 5
= 112 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
imp 4495 89
all 4496
= 378 261
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 259 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
all 4507
spec 494 5 1424
spec 4508 1 4509
spec 492 112 4510
= 127 3590
imp 4512 89
imp 4359 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
spec 4516 1 1424
= 127 241
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 239 4524
imp 4525 89
= 249 261
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 259 4531
imp 4532 89
= 249 1125
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 1124 4538
imp 4539 89
imp 4533 4540
imp 1198 4541
all 4542
all 4543
= 169 1203
imp 4545 89
all 4546
imp 4547 89
+ 1208 17
= 127 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 4544 4557
imp 4558 89
imp 4559 89
imp 4526 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
spec 4236 17 1424
* 51 17
s 4567
= 217 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 51
= 112 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
* 273 127
s 4582
= 272 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 270
= 378 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
imp 882 4596
imp 1045 4597
all 4598
all 4599
imp 4600 4496
imp 4601 89
imp 4602 89
imp 4581 4603
imp 4604 89
spec 4563 5 1424
mp 4581 1424 1424
= 294 2022
imp 4608 89
all 4609
imp 4610 89
= 7 542
imp 4612 89
all 4613
imp 4614 89
* 1 542
+ 4616 5
= 249 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
s 293
* 4625 378
s 4626
= 1120 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 1118
= 249 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4624 4640
imp 4611 4641
* 273 249
s 4643
= 1285 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 1283
= 676 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 685 4657
imp 4317 4658
all 4659
spec 4660 5 1424
spec 4642 1 4661
= 1595 1518
imp 4663 89
all 4664
imp 4665 89
= 294 269
imp 4667 89
all 4668
imp 4669 89
= 1684 5
imp 4671 89
all 4672
imp 4673 89
= 294 5
imp 4675 89
all 4676
imp 4677 89
imp 4674 4678
imp 4670 4679
= 718 17
imp 4681 89
all 4682
imp 4683 89
= 718 5
imp 4685 89
all 4686
imp 4687 89
imp 108 4688
imp 4684 4689
all 4690
spec 125 6 1424
spec 4691 249 4692
spec 4680 923 4693
mp 1045 4694 1424
spec 102 249 1424
mp 4666 4695 4696
mp 2842 4662 4697
mp 882 4698 1424
intro 4699
intro 4700
gen 4701
gen 4702
mp 4600 1424 4703
mp 4495 4704 1424
intro 4705
mp 4602 4607 4706
intro 4707
mp 4605 4606 4708
intro 4709
mp 4565 4566 4710
intro 4711
mp 4238 1424 4712
* 2846 17
s 4714
= 973 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 971
= 112 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
= 718 4715
imp 4729 89
all 4730
imp 4731 89
+ 4720 127
= 112 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
* 4200 112
s 4741
= 1330 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 378
= 127 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
= 7 4742
imp 4756 89
all 4757
imp 4758 89
+ 4747 5
= 127 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 4767 4370
imp 4755 4768
* 4321 127
s 4770
= 169 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 17
= 378 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
= 7 4771
imp 4785 89
all 4786
imp 4787 89
+ 4776 5
= 378 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 104
imp 4784 4797
all 4798
= 169 542
imp 4800 89
all 4801
imp 4802 89
+ 4616 17
= 249 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4624 104
imp 4811 4812
all 4813
all 4814
= 676 620
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 618 4820
imp 4821 89
= 676 772
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 771 4827
imp 4828 89
imp 4829 104
imp 4822 4830
all 4831
all 4832
all 4833
spec 785 17 1424
spec 4834 5 4835
spec 4815 295 4836
spec 4799 112 4837
spec 4769 2908 4838
mp 4740 4839 1424
= 1330 719
imp 4841 89
all 4842
imp 4843 89
= 1550 923
imp 4845 89
all 4846
imp 4847 89
* 923 112
s 4849
= 7 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 5
= 127 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
= 895 4742
imp 4864 89
all 4865
imp 4866 89
+ 4747 893
= 127 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4863 4875
imp 4848 4876
imp 2842 4597
all 4878
spec 4879 127 1424
spec 4877 1 4880
spec 92 295 1424
mp 4844 4881 4882
mp 4495 4883 1424
mp 4728 4840 4884
mp 4474 4713 4885
intro 4886
mp 4477 4519 4887
intro 4888
mp 4518 1424 4889
intro 4890
gen 4891
mp 4497 4511 4892
intro 4893
dne 4894
intro 4895
mp 1029 1424 1424
intro 4897
intro 4898
mp 1031 1424 4899
intro 4900
dne 4901
mp 1029 4896 4902
intro 4903
mp 930 1424 1424
intro 4905
intro 4906
mp 1031 1424 4907
intro 4908
dne 4909
mp 930 4904 4910
intro 4911
mp 1032 1424 1424
intro 4913
intro 4914
mp 1034 1424 4915
intro 4916
dne 4917
mp 1032 4912 4918
intro 4919
mp 248 1424 1424
intro 4921
intro 4922
mp 1034 1424 4923
intro 4924
dne 4925
mp 248 4920 4926
intro 4927
mp 1035 4928 1424
mp 4480 1424 4929
intro 4930
gen 4931
mp 1037 1424 4932
intro 4933
dne 4934
mp 4473 1424 4935
intro 4936
gen 4937
mp 1040 1424 4938
intro 4939
dne 4940
intro 4941
gen 4942
gen 4943
gen 4944
mp 1087 4472 4945
intro 4946
= 5 51
= 17 51
= 718 4568
imp 4950 89
all 4951
imp 4952 89
+ 4573 127
= 112 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
= 7 4568
imp 4962 89
all 4963
imp 4964 89
+ 4573 5
= 112 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4965 4971
imp 4972 89
= 112 1
imp 4973 4974
imp 4961 4975
* 51 112
s 4977
= 169 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 17
= 127 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
= 7 4978
imp 4992 89
all 4993
imp 4994 89
+ 4983 5
= 127 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
imp 5003 104
imp 4991 5004
all 5005
= 249 620
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 618 5011
imp 5012 89
= 249 772
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 771 5018
imp 5019 89
imp 5020 104
imp 5013 5021
all 5022
all 5023
all 5024
spec 785 5 1424
spec 5025 1 5026
spec 783 0 5027
spec 5006 17 5028
spec 4976 51 5029
mp 1001 5030 1424
mp 248 5031 1424
intro 5032
mp 1001 1424 1424
intro 5034
intro 5035
mp 1003 1424 5036
intro 5037
dne 5038
mp 1001 5033 5039
intro 5040
mp 989 1424 1424
intro 5042
intro 5043
mp 1003 1424 5044
intro 5045
dne 5046
mp 989 5041 5047
intro 5048
mp 1004 1424 1424
intro 5050
intro 5051
mp 1006 1424 5052
intro 5053
dne 5054
mp 1004 5049 5055
intro 5056
mp 1006 1424 4923
intro 5058
dne 5059
mp 248 5057 5060
intro 5061
mp 1007 5062 1424
mp 4949 1424 5063
intro 5064
gen 5065
mp 1009 1424 5066
intro 5067
dne 5068
mp 4948 1424 5069
intro 5070
gen 5071
mp 1012 1424 5072
intro 5073
dne 5074
intro 5075
gen 5076
gen 5077
mp 1017 4947 5078
intro 5079
imp 1041 89
all 5081
imp 5082 89
imp 968 5083
all 5084
imp 1013 89
all 5086
imp 5087 89
ind 968
spec 5086 51 1424
spec 409 1 1424
mp 409 5090 5091
intro 5092
mp 5088 5089 5093
imp 2873 89
all 5095
imp 5096 89
* 1 17
spec 5095 5098 1424
* 112 249
s 5100
+ 5101 1
= 5102 2848
imp 5103 89
all 5104
imp 5105 89
+ 2853 5100
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5106 5112
imp 5113 89
imp 5114 89
imp 2845 5115
imp 5116 89
imp 5117 89
imp 248 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 1075 5126
* 112 676
s 5128
+ 5129 1
= 5130 936
imp 5131 89
all 5132
imp 5133 89
+ 941 5128
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 2896 5143
imp 5144 89
imp 5145 89
imp 248 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 1147 5154
all 5155
spec 964 17 1424
spec 5156 5 5157
spec 5127 1 5158
mp 922 5159 1424
mp 961 5099 5160
intro 5161
mp 5097 1424 5162
intro 5163
gen 5164
mp 967 1424 5165
intro 5166
dne 5167
intro 5168
gen 5169
mp 5085 5094 5170
gen 5171
mp 970 5080 5172
intro 5173
* 127 249
s 5175
+ 5176 1
= 5177 2848
imp 5178 89
all 5179
imp 5180 89
+ 2853 5175
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 2845 5190
imp 5191 89
imp 5192 89
imp 248 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
* 378 676
s 5202
+ 5203 1
= 5204 4202
imp 5205 89
all 5206
imp 5207 89
+ 4207 5202
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5216 89
imp 4199 5217
imp 5218 89
imp 5219 89
imp 248 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
= 7 539
imp 5229 89
all 5230
imp 5231 89
* 1 539
+ 5233 5
= 249 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 268
imp 4196 5242
all 5243
all 5244
imp 5245 89
imp 5216 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 685 268
imp 4317 5254
all 5255
all 5256
imp 5257 89
imp 4336 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
* 17 127
= 858 827
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 825 5272
imp 5273 89
imp 5274 268
imp 253 5275
all 5276
all 5277
imp 5278 89
imp 310 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
all 5287
all 5288
spec 850 5 1424
spec 5289 1 5290
spec 848 293 5291
spec 5266 5267 5292
* 249 269
s 5294
+ 5295 1
= 5296 4323
imp 5297 89
all 5298
imp 5299 89
+ 4328 5294
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 4320 5309
imp 5310 89
imp 5311 89
imp 248 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
s 1282
= 169 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 1514
all 5326
all 5327
* 676 858
s 5329
+ 5330 1
s 2022
* 5332 5
s 5333
= 5331 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 5329
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
imp 5347 89
imp 5328 5348
imp 5349 89
imp 5350 89
imp 248 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
= 112 241
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 239 5364
imp 5365 89
= 378 1290
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 1289 5371
imp 5372 89
imp 4504 5373
imp 4317 5374
all 5375
all 5376
= 112 5301
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5300 5382
imp 5383 89
imp 5384 89
imp 5377 5385
imp 5386 89
imp 5387 89
imp 5366 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
spec 5357 5 1424
spec 5391 1 1424
= 217 4978
imp 5396 89
all 5397
imp 5398 89
+ 4983 51
= 127 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
= 222 923
imp 5408 89
all 5409
imp 5410 89
= 222 1518
imp 5412 89
all 5413
imp 5414 89
* 51 127
s 5416
= 7 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 5
= 378 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5430 4973
imp 5415 5431
spec 5244 0 1424
spec 5432 51 5433
spec 414 378 1424
mp 5411 5434 5435
mp 5407 5436 1424
mp 248 1424 5437
= 5 676
imp 5439 89
* 273 378
s 5441
= 1120 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 1118
= 249 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
+ 273 1
= 5456 2022
imp 5457 89
all 5458
imp 5459 89
+ 4625 1
= 5461 2708
imp 5462 89
all 5463
imp 5464 89
* 4625 249
s 5466
= 7 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 5
= 676 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
* 4625 127
s 5481
= 7 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 5
= 378 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
imp 5480 5495
imp 5465 5496
* 1 269
imp 834 5241
imp 5325 5499
all 5500
spec 5501 6 1424
spec 5497 5498 5502
= 5461 6
imp 5504 89
all 5505
imp 5506 89
imp 4678 5507
spec 175 6 1424
spec 5508 676 5509
mp 1198 5510 1424
mp 5460 5503 5511
= 294 858
imp 5513 89
all 5514
imp 5515 89
* 293 249
s 5517
= 7 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 5
= 676 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
= 1285 5467
imp 5532 89
all 5533
imp 5534 89
+ 5472 1283
= 676 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5535 5541
imp 5542 89
imp 5531 5543
imp 5516 5544
* 273 676
s 5546
= 1501 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 1499
= 269 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 834 5560
imp 2018 5561
all 5562
spec 5563 5 1424
spec 5545 1 5564
mp 1198 5565 1424
all 5501
s 1498
= 169 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 868
all 5573
all 5574
= 294 2708
imp 5576 89
all 5577
imp 5578 89
imp 779 5531
imp 5579 5580
imp 5575 5581
s 1607
= 169 5583
imp 5584 89
all 5585
imp 5586 89
* 168 858
s 5588
= 7 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 5
= 1282 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
imp 5602 834
imp 5587 5603
all 5604
all 5605
imp 5241 834
imp 5325 5607
imp 5606 5608
all 5609
* 168 1282
s 5611
= 7 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 5
= 1498 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
imp 5625 867
imp 669 5626
all 5627
all 5628
imp 685 867
imp 875 5630
imp 5629 5631
all 5632
all 5633
* 168 1498
s 5635
= 7 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 5
= 1607 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
= 1282 678
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 675 5654
imp 5655 89
imp 5649 5656
imp 669 5657
all 5658
all 5659
= 269 798
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 796 5665
imp 5666 89
imp 5667 5602
imp 875 5668
imp 5660 5669
all 5670
all 5671
all 5672
* 168 1607
s 5674
= 7 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 5
= 1694 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
imp 5688 685
imp 669 5689
all 5690
all 5691
imp 882 5625
imp 875 5693
imp 5692 5694
all 5695
all 5696
all 5697
all 5698
= 2121 860
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 857 5704
imp 5705 89
imp 5706 685
imp 669 5707
all 5708
all 5709
= 1607 678
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 675 5715
imp 5716 89
imp 882 5717
imp 875 5718
imp 5710 5719
all 5720
all 5721
all 5722
all 5723
all 5724
spec 891 378 1424
spec 5725 127 5726
spec 5699 112 5727
spec 5673 17 5728
spec 5634 1518 5729
spec 5610 5 5730
spec 5582 1 5731
mp 5567 5732 1424
mp 4196 5733 1424
mp 268 5734 1424
mp 5241 5566 5735
mp 5455 5512 5736
intro 5737
= 25 269
imp 5739 89
all 5740
imp 5741 89
imp 4173 89
imp 5743 4678
imp 121 5744
spec 210 5 1424
spec 5745 676 5746
= 294 6
imp 5748 89
all 5749
imp 5750 89
imp 5751 121
spec 438 5 1424
spec 5752 676 5753
mp 4196 5754 1424
mp 5742 5747 5755
mp 5440 5756 1424
mp 1198 5738 5757
mp 1132 1424 5758
intro 5759
* 17 1282
s 5761
+ 5762 1
s 6
* 5764 127
s 5765
= 5763 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 5761
= 378 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
subst 2922 5 676 1424 2930
s 2708
* 5781 127
s 5782
= 1285 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 1283
= 378 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
* 2022 112
s 5797
= 7 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 5
= 127 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
= 1642 5798
imp 5812 89
all 5813
imp 5814 89
+ 5803 676
= 127 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
* 2708 127
s 5824
= 2082 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 269
= 378 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
= 7 5825
imp 5839 89
all 5840
imp 5841 89
+ 5830 5
= 378 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
= 676 1
imp 5850 5851
imp 5838 5852
* 5321 378
s 5854
= 169 5855
imp 5856 89
all 5857
imp 5858 89
* 1 5855
+ 5860 17
= 249 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5859 5866
imp 5867 89
= 7 5855
imp 5869 89
all 5870
imp 5871 89
+ 5860 5
= 249 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 104
imp 5868 5881
all 5882
= 169 5518
imp 5884 89
all 5885
imp 5886 89
+ 5523 17
= 676 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 5531 104
imp 5895 5896
all 5897
all 5898
= 269 620
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 618 5904
imp 5905 89
= 269 772
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 771 5911
imp 5912 89
imp 5913 104
imp 5906 5914
all 5915
all 5916
all 5917
spec 785 112 1424
spec 5918 17 5919
spec 5899 676 5920
spec 5883 249 5921
spec 5853 1 5922
* 2022 378
s 5924
= 1642 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 676
= 249 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
= 2082 2022
imp 5939 89
all 5940
imp 5941 89
+ 2708 1
= 5943 2708
imp 5944 89
all 5945
imp 5946 89
* 2708 249
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 676 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
imp 5962 5850
imp 5947 5963
spec 5501 676 1424
spec 5964 249 5965
spec 92 1518 1424
mp 5942 5966 5967
mp 5938 5968 1424
mp 5823 5923 5969
= 169 583
imp 5971 89
all 5972
imp 5973 89
* 1 583
+ 5975 17
= 378 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
subst 5983 5 676 1424 1424
mp 5811 5970 5984
subst 5796 249 1 5985 1424
subst 5779 676 5 5780 5986
mp 1132 1424 5987
intro 5988
mp 5440 5760 5989
intro 5990
dne 5991
intro 5992
intro 5993
gen 5994
gen 5995
mp 4199 1424 5996
mp 5216 5997 1424
intro 5998
mp 5219 5438 5999
intro 6000
mp 5222 5395 6001
intro 6002
mp 5393 5394 6003
intro 6004
intro 6005
mp 5245 1424 1424
intro 6007
intro 6008
mp 5247 1424 6009
intro 6010
dne 6011
mp 5245 6006 6012
intro 6013
mp 5216 1424 1424
intro 6015
intro 6016
mp 5247 1424 6017
intro 6018
dne 6019
mp 5216 6014 6020
intro 6021
mp 5248 6022 1424
mp 5359 1424 6023
intro 6024
gen 6025
mp 5250 1424 6026
intro 6027
dne 6028
mp 5320 1424 6029
intro 6030
gen 6031
mp 5253 5293 6032
intro 6033
dne 6034
intro 6035
mp 310 1424 1424
intro 6037
intro 6038
mp 912 1424 6039
intro 6040
dne 6041
mp 310 6036 6042
intro 6043
mp 911 1424 1424
intro 6045
intro 6046
mp 912 1424 6047
intro 6048
dne 6049
mp 911 6044 6050
intro 6051
mp 913 1424 1424
intro 6053
intro 6054
mp 915 1424 6055
intro 6056
dne 6057
mp 913 6052 6058
intro 6059
mp 915 1424 4923
intro 6061
dne 6062
mp 248 6060 6063
intro 6064
mp 916 6065 1424
mp 5228 1424 6066
intro 6067
gen 6068
mp 918 1424 6069
intro 6070
dne 6071
mp 5201 1424 6072
intro 6073
gen 6074
mp 921 1424 6075
intro 6076
dne 6077
intro 6078
gen 6079
gen 6080
gen 6081
mp 965 5174 6082
intro 6083
* 293 676
s 6085
= 7 6086
imp 6087 89
all 6088
imp 6089 89
* 1 6086
+ 6091 5
= 269 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
imp 6099 89
all 6100
imp 867 89
all 6102
imp 6103 89
= 1282 261
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 259 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
all 6114
spec 494 249 1424
spec 6115 378 6116
spec 6104 5 6117
= 169 6086
imp 6119 89
all 6120
imp 6121 89
+ 6091 17
= 269 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6122 6128
imp 6129 89
* 295 269
s 6131
= 7 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 5
= 858 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
* 295 249
s 6146
= 169 6147
imp 6148 89
all 6149
imp 6150 89
* 1 6147
+ 6152 17
= 676 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6151 6158
imp 6159 89
= 7 6147
imp 6161 89
all 6162
imp 6163 89
+ 6152 5
= 676 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 104
imp 6160 6173
* 719 676
s 6175
= 169 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 17
= 269 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
= 7 6176
imp 6190 89
all 6191
imp 6192 89
+ 6181 5
= 269 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 104
imp 6189 6202
all 6203
* 293 269
s 6205
= 169 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 17
= 858 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
= 7 6206
imp 6220 89
all 6221
imp 6222 89
+ 6211 5
= 858 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 104
imp 6219 6232
all 6233
all 6234
= 1282 620
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 618 6240
imp 6241 89
= 1282 772
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 771 6247
imp 6248 89
imp 6249 104
imp 6242 6250
all 6251
all 6252
all 6253
spec 785 378 1424
spec 6254 127 6255
spec 6235 17 6256
spec 6204 1 6257
spec 6174 5 6258
= 294 127
imp 6260 89
all 6261
imp 6262 89
= 718 378
imp 6264 89
all 6265
imp 6266 89
imp 6145 6172
imp 6267 6268
imp 253 5603
all 6270
spec 6271 17 1424
spec 6269 1 6272
mp 6263 6273 1424
mp 6099 6274 1424
mp 4624 6259 6275
mp 4811 6276 1424
subst 6145 1 5 6277 1424
mp 6130 1424 6278
intro 6279
gen 6280
mp 6101 6118 6281
intro 6282
dne 6283
intro 6284
intro 6285
intro 6286
gen 6287
gen 6288
gen 6289
gen 6290
gen 6291
gen 6292
gen 6293
mp 892 6084 6294
intro 6295
imp 522 443
imp 358 6297
all 6298
+ 378 17
+ 6300 1
= 6301 5
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
imp 6308 89
imp 358 6309
imp 6310 89
imp 6311 89
all 6312
+ 249 112
+ 6314 1
= 6315 5
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 446 6320
imp 6321 89
imp 6322 89
imp 358 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
spec 456 113 1424
spec 6328 5 6329
imp 867 268
imp 1045 6331
all 6332
all 6333
imp 6334 89
imp 1099 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 834 805
imp 253 6344
all 6345
all 6346
imp 6347 89
all 6348
= 1273 5
imp 6350 89
all 6351
imp 6352 89
imp 1329 443
imp 358 6354
all 6355
imp 867 805
imp 1045 6357
all 6358
all 6359
imp 6360 89
all 6361
imp 6362 89
imp 2203 6363
imp 6356 6364
imp 358 6365
= 1595 5
imp 6367 89
all 6368
imp 6369 89
imp 5602 805
imp 669 6371
all 6372
all 6373
imp 6374 89
all 6375
imp 6376 89
imp 6370 6377
imp 446 6378
imp 358 6379
all 6380
= 1498 678
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 675 6386
imp 6387 89
imp 6388 805
imp 669 6389
all 6390
all 6391
imp 6392 89
all 6393
imp 6394 89
imp 4674 6395
imp 446 6396
imp 358 6397
all 6398
all 6399
spec 818 127 1424
spec 6400 112 6401
spec 6381 17 6402
spec 6366 1 6403
mp 358 6404 1424
mp 6299 6405 1424
= 1273 6300
imp 6407 89
all 6408
imp 6409 89
= 1482 6314
imp 6411 89
all 6412
imp 6413 89
imp 6319 2203
imp 6414 6415
= 1595 17
imp 6417 89
all 6418
imp 6419 89
imp 108 6370
imp 6420 6421
all 6422
spec 125 127 1424
spec 6423 3867 6424
spec 6416 1 6425
= 3867 3867
spec 6408 5 1424
refl 3867
law 6429
mp 6427 6428 6430
intro 6431
mp 6410 6426 6432
mp 6305 6433 1424
mp 6353 6406 6434
imp 5602 268
imp 1198 6436
all 6437
all 6438
imp 6439 89
imp 2403 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
* 719 112
s 6449
= 718 6450
imp 6451 89
all 6452
imp 6453 89
* 1 6450
+ 6455 127
= 5 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6454 6461
imp 6462 89
= 127 5234
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 5232 6468
imp 6469 89
= 112 5234
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 5232 6475
imp 6476 89
imp 6470 6477
imp 1045 6478
all 6479
all 6480
imp 6481 89
imp 6463 6482
imp 6483 89
imp 6484 89
all 6485
imp 1329 574
imp 358 6487
all 6488
imp 1549 655
imp 358 6490
all 6491
* 923 127
s 6493
= 169 6494
imp 6495 89
all 6496
imp 6497 89
* 1 6494
+ 6499 17
= 5 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6498 6505
imp 6506 89
= 378 678
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 675 6512
imp 6513 89
imp 6514 692
imp 1198 6515
all 6516
all 6517
imp 6518 89
imp 6507 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 326 6524
imp 6492 6525
imp 651 6526
imp 326 526
imp 358 6528
all 6529
= 5 4804
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 4803 6535
imp 6536 89
= 249 827
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 825 6542
imp 6543 89
= 112 827
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 825 6549
imp 6550 89
imp 6544 6551
imp 669 6552
all 6553
all 6554
imp 6555 89
imp 6537 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 522 6561
imp 6530 6562
imp 518 6563
all 6564
spec 708 1 1424
spec 707 5 6566
spec 6565 112 6567
spec 6527 17 6568
mp 226 6569 1424
mp 6489 6570 1424
= 6315 17
imp 6572 89
all 6573
imp 6574 89
= 113 6314
imp 6576 89
all 6577
imp 6578 89
+ 676 127
= 128 6580
imp 6581 89
all 6582
imp 6583 89
+ 6580 1
= 6585 5
imp 6586 89
all 6587
imp 6588 89
imp 6589 790
imp 6584 6590
= 1273 17
imp 6592 89
all 6593
imp 6594 89
imp 108 6353
imp 6595 6596
all 6597
spec 125 17 1424
spec 6598 6300 6599
spec 6591 5 6600
+ 17 378
= 6602 6300
spec 6577 378 1424
spec 3818 378 3819
mp 6603 6604 6605
intro 6606
mp 6579 6601 6607
mp 6575 6608 1424
mp 117 6571 6609
= 1550 1520
imp 6611 89
all 6612
imp 6613 89
+ 1525 249
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 5625 268
imp 1497 6623
all 6624
all 6625
imp 6626 89
imp 6622 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
spec 6633 1 1424
imp 867 6477
imp 1045 6637
all 6638
all 6639
imp 6640 89
imp 6463 6641
imp 6642 89
spec 6443 17 1424
mp 6463 1424 1424
= 378 5524
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 5522 6650
imp 6651 89
= 127 5524
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 5522 6657
imp 6658 89
imp 6652 6659
imp 4670 6660
= 378 827
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 825 6666
imp 6667 89
imp 6544 6668
imp 1497 6669
all 6670
spec 6671 5 1424
spec 6661 1 6672
mp 1045 6673 1424
* 293 858
s 6675
= 7 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 5
= 1282 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
imp 6689 6652
imp 4670 6690
imp 5625 6544
imp 1497 6692
all 6693
spec 6694 5 1424
spec 6691 1 6695
mp 1045 6696 1424
mp 867 6697 1424
mp 6470 6674 6698
intro 6699
intro 6700
gen 6701
gen 6702
mp 6640 6645 6703
intro 6704
mp 6643 6644 6705
intro 6706
mp 6445 6636 6707
intro 6708
intro 6709
mp 6481 1424 1424
intro 6711
intro 6712
mp 6483 1424 6713
intro 6714
dne 6715
mp 6481 6710 6716
intro 6717
intro 6645
intro 6719
mp 6483 1424 6720
intro 6721
dne 6722
mp 6463 6718 6723
intro 6724
mp 6484 6725 1424
mp 6635 1424 6726
intro 6727
gen 6728
mp 6486 6610 6729
intro 6730
dne 6731
mp 6448 1424 6732
intro 6733
gen 6734
mp 6349 6435 6735
intro 6736
dne 6737
intro 6738
mp 6305 1424 1424
intro 6740
intro 6741
mp 6307 1424 6742
intro 6743
dne 6744
mp 6305 6739 6745
intro 6746
mp 6299 1424 1424
intro 6748
intro 6749
mp 6307 1424 6750
intro 6751
dne 6752
mp 6299 6747 6753
intro 6754
mp 6308 1424 1424
intro 6756
intro 6757
mp 6310 1424 6758
intro 6759
dne 6760
mp 6308 6755 6761
intro 6762
mp 358 1424 1424
intro 6764
intro 6765
mp 6310 1424 6766
intro 6767
dne 6768
mp 358 6763 6769
intro 6770
mp 6311 6771 1424
mp 6343 1424 6772
intro 6773
gen 6774
mp 6313 6330 6775
intro 6776
dne 6777
gen 6778
gen 6779
gen 6780
gen 6781
mp 851 6296 6782
intro 6783
= 169 127
imp 6785 89
all 6786
imp 6787 89
imp 834 6477
imp 6788 6789
all 6790
all 6791
imp 6792 89
all 6793
imp 6794 89
imp 326 6795
all 6796
spec 6796 5 1424
mp 1442 6798 1794
intro 6799
= 169 295
imp 6801 89
all 6802
imp 6803 89
imp 6804 6789
all 6805
all 6806
imp 6807 89
all 6808
imp 6809 89
imp 581 6810
imp 6796 6811
all 6812
= 2 17
imp 6814 89
all 6815
imp 6816 89
imp 377 806
all 6818
all 6819
imp 6820 89
all 6821
imp 6822 89
imp 6817 6823
ind 6796
= 0 261
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 259 6830
imp 6831 89
imp 5241 6832
imp 377 6833
all 6834
all 6835
spec 6821 0 1424
= 169 17
imp 6838 89
all 6839
imp 6840 89
spec 181 5 1424
= 294 0
imp 6843 89
all 6844
imp 6845 89
imp 97 4678
imp 6846 6847
spec 4691 0 4692
spec 6848 5 6849
mp 377 6850 1424
spec 97 5 1424
mp 6817 6851 6852
mp 6841 6842 6853
intro 6854
dne 6855
intro 6856
intro 6857
gen 6858
gen 6859
mp 6836 6837 6860
intro 6861
intro 6862
mp 6824 6825 6863
mp 326 1424 1424
= 169 719
imp 6866 89
all 6867
imp 6868 89
imp 867 692
imp 6869 6870
all 6871
all 6872
imp 6873 89
all 6874
imp 6875 89
imp 5531 89
all 6877
imp 834 89
all 6879
imp 6880 89
= 858 261
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 259 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
all 6891
spec 494 378 1424
spec 6892 127 6893
spec 6881 5 6894
imp 5602 6551
imp 927 6896
all 6897
all 6898
imp 6899 89
all 6900
imp 6901 89
* 295 378
s 6903
= 169 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 17
= 5 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
imp 6668 6551
imp 253 6918
all 6919
all 6920
imp 6921 89
imp 6917 6922
imp 6923 89
imp 6924 89
all 6925
= 59 249
imp 6927 89
all 6928
imp 6929 89
imp 1329 6930
imp 358 6931
all 6932
* 719 249
s 6934
= 169 6935
imp 6936 89
all 6937
imp 6938 89
* 1 6935
+ 6940 17
= 5 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6939 6946
imp 6947 89
= 249 860
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 857 6953
imp 6954 89
= 112 860
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 857 6960
imp 6961 89
imp 6955 6962
imp 1045 6963
all 6964
all 6965
imp 6966 89
imp 6948 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 1329 6972
imp 6933 6973
imp 1259 6974
= 59 676
imp 6976 89
all 6977
imp 6978 89
imp 326 6979
imp 358 6980
all 6981
= 5 6123
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6122 6987
imp 6988 89
= 676 5595
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 5593 6994
imp 6995 89
= 112 5595
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 5593 7001
imp 7002 89
imp 6996 7003
imp 669 7004
all 7005
all 7006
imp 7007 89
imp 6989 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 1549 7013
imp 6982 7014
imp 1594 7015
all 7016
= 269 678
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 675 7022
imp 7023 89
imp 7024 692
imp 669 7025
all 7026
all 7027
imp 7028 89
imp 665 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 326 7034
imp 658 7035
imp 651 7036
all 7037
all 7038
spec 708 5 1424
spec 7039 112 7040
spec 7017 17 7041
spec 6975 1 7042
mp 518 7043 1424
imp 1641 6930
imp 358 7045
spec 7046 1 1424
mp 358 7047 1424
= 128 249
imp 7049 89
all 7050
imp 7051 89
imp 6353 108
imp 2066 7053
spec 124 112 1436
spec 7054 378 7055
mp 522 7056 1424
mp 7052 7057 1424
mp 1549 7048 7058
intro 7059
intro 7060
gen 7061
mp 529 7044 7062
= 1595 127
imp 7064 89
all 7065
imp 7066 89
imp 4674 108
imp 5742 7068
spec 124 249 1436
spec 7069 112 7070
* 295 676
s 7072
= 7 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 5
= 269 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
imp 7086 2081
= 8 858
imp 7088 89
all 7089
imp 7090 89
imp 867 7091
all 7092
= 8 1282
imp 7094 89
all 7095
imp 7096 89
imp 6111 7097
all 7098
all 7099
spec 713 249 1424
spec 7100 378 7101
spec 7093 17 7102
spec 7087 1 7103
mp 5531 7104 1424
mp 1641 7071 7105
mp 7067 7106 1424
mp 522 7063 7107
imp 5625 6962
imp 2842 7109
all 7110
all 7111
imp 7112 89
all 7113
imp 7114 89
spec 7113 1 1424
= 5 378
imp 7117 89
= 294 676
imp 7119 89
all 7120
imp 7121 89
= 249 6224
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 6223 7127
imp 7128 89
= 127 6224
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 6223 7134
imp 7135 89
imp 7129 7136
imp 7122 7137
= 378 5595
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 5593 7143
imp 7144 89
imp 6996 7145
imp 1198 7146
all 7147
spec 7148 5 1424
spec 7138 1 7149
mp 253 7150 1424
* 293 1282
s 7152
= 7 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 5
= 1498 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
imp 7166 7129
imp 7122 7167
imp 5649 6996
imp 1198 7169
all 7170
spec 7171 5 1424
spec 7168 1 7172
mp 253 7173 1424
mp 5602 7174 1424
mp 6668 7151 7175
intro 7176
= 25 249
imp 7178 89
all 7179
imp 7180 89
spec 5745 378 5746
spec 5752 378 5753
mp 927 7183 1424
mp 7181 7182 7184
mp 7118 7185 1424
mp 253 7177 7186
mp 6551 1424 7187
intro 7188
* 6 269
s 7190
= 169 7191
imp 7192 89
all 7193
imp 7194 89
* 1 7191
+ 7196 17
= 127 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
subst 2922 5 378 1424 2930
* 923 858
s 7206
= 7 7207
imp 7208 89
all 7209
imp 7210 89
* 1 7207
+ 7212 5
= 1282 7213
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 7211 7218
imp 7219 89
* 1518 269
s 7221
= 7 7222
imp 7223 89
all 7224
imp 7225 89
* 1 7222
+ 7227 5
= 127 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7226 7233
imp 7234 89
= 718 7207
imp 7236 89
all 7237
imp 7238 89
+ 7212 127
= 1282 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
* 1518 1282
s 7248
= 1330 7249
imp 7250 89
all 7251
imp 7252 89
* 1 7249
+ 7254 378
= 1498 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7253 7260
imp 7261 89
= 7 7249
imp 7263 89
all 7264
imp 7265 89
+ 7254 5
= 1498 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
imp 7274 4370
imp 7262 7275
* 2022 1498
s 7277
= 169 7278
imp 7279 89
all 7280
imp 7281 89
* 1 7278
+ 7283 17
= 1607 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7282 7289
imp 7290 89
= 7 7278
imp 7292 89
all 7293
imp 7294 89
+ 7283 5
= 1607 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7295 7301
imp 7302 89
imp 7303 104
imp 7291 7304
all 7305
* 293 1607
s 7307
= 169 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 17
= 1694 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
= 7 7308
imp 7322 89
all 7323
imp 7324 89
+ 7313 5
= 1694 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7325 7331
imp 7332 89
imp 7333 104
imp 7321 7334
all 7335
all 7336
= 2121 620
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 618 7342
imp 7343 89
= 2121 772
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 771 7349
imp 7350 89
imp 7351 104
imp 7344 7352
all 7353
all 7354
all 7355
spec 785 858 1424
spec 7356 269 7357
spec 7337 378 7358
spec 7306 112 7359
spec 7276 1 7360
mp 7247 7361 1424
mp 7220 7362 1424
subst 7235 112 1 7363 1424
intro 7364
* 6 1282
s 7366
= 169 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 17
= 1498 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
= 1 249
refl 378
law 7382
subst 7381 378 5 7205 7383
subst 7380 5 378 7384 1424
mp 7220 7365 7385
subst 7204 378 5 7205 7386
mp 6551 1424 7387
intro 7388
mp 7118 7189 7389
intro 7390
dne 7391
intro 7392
intro 7393
gen 7394
gen 7395
mp 6899 7116 7396
intro 7397
intro 7398
mp 6921 1424 1424
intro 7400
intro 7401
mp 6923 1424 7402
intro 7403
dne 7404
mp 6921 7399 7405
intro 7406
mp 6917 1424 1424
intro 7408
intro 7409
mp 6923 1424 7410
intro 7411
dne 7412
mp 6917 7407 7413
intro 7414
mp 6924 7415 1424
mp 7115 1424 7416
intro 7417
gen 7418
mp 6926 7108 7419
intro 7420
dne 7421
mp 6902 1424 7422
intro 7423
gen 7424
mp 6878 6895 7425
intro 7426
dne 7427
mp 6876 1424 7428
intro 7429
gen 7430
mp 6794 6865 7431
intro 7432
dne 7433
intro 7434
= 25 168
imp 7436 89
all 7437
imp 7438 89
imp 186 108
imp 7439 7440
spec 124 193 1436
spec 7441 17 7442
spec 102 1 1424
mp 102 7443 7444
mp 581 7445 1424
mp 326 7435 7446
intro 7447
intro 7448
gen 7449
mp 6813 6864 7450
mp 6797 6800 7451
intro 7452
intro 7453
intro 7454
gen 7455
gen 7456
gen 7457
gen 7458
mp 819 6784 7459
intro 7460
+ 628 5
= 7462 378
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 771 7467
imp 7468 89
+ 628 17
= 7470 378
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 618 7475
imp 7476 89
= 294 6904
imp 7478 89
all 7479
imp 7480 89
* 6904 1
+ 7482 112
= 7483 249
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7481 7488
imp 7489 89
= 7 6904
imp 7491 89
all 7492
imp 7493 89
+ 7482 5
= 7495 249
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 4173
imp 7490 7503
* 6935 1
+ 7505 17
= 7506 676
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 6939 7511
imp 7512 89
= 7 6935
imp 7514 89
all 7515
imp 7516 89
+ 7505 5
= 7518 676
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 104
imp 7513 7526
all 7527
= 742 269
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 741 7533
imp 7534 89
= 463 269
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 461 7540
imp 7541 89
imp 7542 104
imp 7535 7543
all 7544
all 7545
spec 761 127 1424
spec 7546 254 7547
spec 7528 5 7548
spec 7504 1 7549
+ 6909 5
= 249 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7494 7556
imp 7557 89
imp 7558 7502
* 671 1
+ 7560 5
= 7561 676
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 675 7566
imp 7567 89
imp 685 7568
all 7569
= 269 261
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 259 7575
imp 7576 89
= 477 269
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 259 7582
imp 7583 89
imp 7577 7584
all 7585
all 7586
spec 766 127 1424
spec 7587 112 7588
spec 7570 17 7589
spec 7559 5 7590
mp 627 7591 1424
mp 7477 7550 7592
spec 7559 1 7590
mp 779 7594 1424
mp 7469 7593 7595
intro 7596
intro 7597
gen 7598
gen 7599
gen 7600
gen 7601
gen 7602
mp 786 7461 7603
intro 7604
mp 259 1424 1424
intro 7606
intro 7607
mp 267 1424 7608
intro 7609
dne 7610
mp 259 1424 7611
mp 265 1424 1424
intro 7613
intro 7614
mp 267 1424 7615
intro 7616
dne 7617
spec 7472 1 1424
* 586 5
+ 7620 17
= 7621 1
= 1 378
refl 127
law 7624
subst 7623 127 261 1424 7625
= 7621 42
= 628 619
spec 66 255 1424
spec 7628 1 7629
refl 477
law 7631
subst 7627 476 260 7630 7632
subst 7622 261 127 7626 7633
mp 478 7619 7634
intro 7635
mp 7474 1424 7636
intro 7637
gen 7638
mp 264 7618 7639
intro 7640
dne 7641
mp 481 7612 7642
intro 7643
intro 7644
gen 7645
gen 7646
gen 7647
gen 7648
mp 767 7605 7649
intro 7650
imp 728 89
all 7652
+ 296 17
= 724 7654
+ 1 127
= 7656 3817
= 127 112
imp 7657 7658
= 3797 13
= 378 5
imp 7660 7661
all 7662
spec 46 112 1424
spec 7663 17 7664
spec 7659 296 7665
+ 4481 127
= 7667 1
= 249 1
* 719 1
+ 7670 112
+ 4481 112
= 7671 7672
imp 326 4173
imp 121 7674
spec 214 5 1424
spec 7675 1 7676
= 294 719
imp 7678 89
all 7679
imp 7680 89
= 718 923
imp 7682 89
all 7683
imp 7684 89
+ 1049 112
= 7686 249
+ 7670 127
= 7688 249
imp 7689 204
imp 7687 7690
imp 7685 7691
= 1330 1518
imp 7693 89
all 7694
imp 7695 89
+ 1202 127
= 7697 676
* 923 1
+ 7699 378
= 7700 676
imp 7701 204
imp 7698 7702
imp 7696 7703
all 7704
= 1550 2022
imp 7706 89
all 7707
imp 7708 89
+ 1519 378
= 7710 269
* 1518 1
+ 7712 17
= 7713 269
imp 7714 204
imp 7711 7715
imp 7709 7716
all 7717
all 7718
= 718 2708
imp 7720 89
all 7721
imp 7722 89
+ 2023 112
= 7724 858
* 2022 1
+ 7726 17
= 7727 858
imp 7728 204
imp 7725 7729
imp 7723 7730
all 7731
all 7732
all 7733
= 724 1282
= 727 1282
imp 7736 204
imp 7735 7737
imp 723 7738
all 7739
all 7740
all 7741
all 7742
spec 736 378 1424
spec 7743 127 7744
spec 7734 17 7745
spec 7719 112 7746
spec 7705 1 7747
spec 7692 5 7748
mp 7681 7749 1424
mp 728 7750 1424
mp 725 7751 1424
mp 108 7677 7752
= 1330 923
imp 7754 89
all 7755
imp 7756 89
= 7667 249
= 7671 249
imp 7759 326
imp 7758 7760
imp 7757 7761
= 1550 1518
imp 7763 89
all 7764
imp 7765 89
+ 1202 378
= 7767 676
+ 7699 127
= 7769 676
imp 7770 204
imp 7768 7771
imp 7766 7772
all 7773
= 1642 2022
imp 7775 89
all 7776
imp 7777 89
+ 1519 249
= 7779 269
imp 7780 7715
imp 7778 7781
all 7782
all 7783
spec 7734 112 7745
spec 7784 17 7785
spec 7774 5 7786
spec 7762 1 7787
mp 723 7788 1424
mp 725 7789 1424
mp 728 7790 1424
mp 204 7753 7791
subst 2922 5 1 7792 2930
subst 2220 1 5 7793 2309
refl 7654
law 7795
subst 7673 5 1 7794 7796
= 1 7686
refl 727
law 7799
subst 7798 727 378 1424 7800
subst 7669 727 7654 7797 7801
subst 7668 378 7654 7802 1424
mp 7655 7666 7803
mp 4369 1424 7804
intro 7805
gen 7806
mp 7653 1424 7807
intro 7808
dne 7809
mp 37 1424 7810
intro 7811
gen 7812
mp 745 1424 7813
intro 7814
dne 7815
intro 7816
mp 753 1424 1424
intro 7818
intro 7819
mp 755 1424 7820
intro 7821
dne 7822
mp 753 7817 7823
intro 7824
mp 461 1424 1424
intro 7826
intro 7827
mp 755 1424 7828
intro 7829
dne 7830
mp 461 7825 7831
intro 7832
mp 756 7833 1424
intro 7834
mp 746 1424 1424
intro 7836
intro 7837
mp 748 1424 7838
intro 7839
dne 7840
mp 746 7835 7841
intro 7842
mp 741 1424 1424
intro 7844
intro 7845
mp 748 1424 7846
intro 7847
dne 7848
mp 741 7843 7849
intro 7850
mp 749 7851 1424
intro 7852
intro 7853
gen 7854
gen 7855
gen 7856
gen 7857
mp 762 7651 7858
intro 7859
s 7667
+ 7861 1
= 7862 7667
imp 7863 89
all 7864
imp 7865 89
spec 181 724 1424
+ 7686 1
= 7868 7667
imp 7869 89
all 7870
imp 7871 89
= 7862 7686
imp 7873 89
all 7874
imp 7875 89
+ 4849 378
s 7877
+ 7878 1
* 923 17
+ 7880 127
= 7879 7881
imp 7882 89
all 7883
imp 7884 89
+ 7881 1
= 7886 5
imp 7887 89
all 7888
imp 7889 89
= 7879 5
imp 7891 89
all 7892
imp 7893 89
imp 7890 7894
imp 7885 7895
* 1518 127
+ 7897 249
s 7898
+ 7899 1
= 7900 17
imp 7901 89
all 7902
imp 7903 89
= 7900 5
imp 7905 89
all 7906
imp 7907 89
imp 108 7908
imp 7904 7909
all 7910
s 724
spec 125 7912 1424
spec 7911 727 7913
spec 7896 724 7914
+ 4481 719
+ 7916 1
= 7917 7686
imp 7918 89
all 7919
imp 7920 89
= 7862 7916
imp 7922 89
all 7923
imp 7924 89
+ 4849 923
= 7879 7926
imp 7927 89
all 7928
imp 7929 89
+ 7926 1
= 7931 5
imp 7932 89
all 7933
imp 7934 89
imp 7935 7894
imp 7930 7936
+ 296 295
spec 7911 7938 7913
spec 7937 727 7939
+ 4481 295
+ 7941 1
= 7942 7916
imp 7943 89
all 7944
imp 7945 89
= 7862 7941
imp 7947 89
all 7948
imp 7949 89
+ 4849 719
= 7879 7951
imp 7952 89
all 7953
imp 7954 89
+ 7951 1
= 7956 5
imp 7957 89
all 7958
imp 7959 89
imp 7960 7894
imp 7955 7961
+ 296 293
spec 7911 7963 7913
spec 7962 7938 7964
= 7912 7963
= 7861 1
imp 7967 7894
spec 110 7912 1424
spec 7968 7963 7969
= 1 7941
addS 296 112
law 7972
refl 7963
law 7974
subst 7971 7963 7912 7973 7975
mp 7966 7970 7976
mp 7950 7965 7977
+ 4481 1
= 7979 4481
imp 7980 89
all 7981
imp 7982 89
+ 4849 1
= 7984 4849
imp 7985 89
all 7986
imp 7987 89
= 1330 5
imp 7989 89
all 7990
imp 7991 89
+ 4849 5
= 7956 7993
imp 7994 89
all 7995
imp 7996 89
imp 7992 7997
imp 7988 7998
+ 7897 1
= 8000 7897
imp 8001 89
all 8002
imp 8003 89
+ 7897 17
+ 8005 1
+ 7897 5
= 8006 8007
imp 8008 89
all 8009
imp 8010 89
imp 108 8011
imp 8004 8012
all 8013
+ 5924 1
= 8015 112
imp 8016 89
all 8017
imp 8018 89
+ 5924 17
+ 8020 1
= 8021 135
imp 8022 89
all 8023
imp 8024 89
imp 108 8025
imp 8019 8026
all 8027
all 8028
spec 144 296 1424
spec 8029 296 8030
spec 8014 293 8031
spec 7999 295 8032
spec 92 296 1424
mp 7983 8033 8034
mp 723 8035 1424
mp 7946 7978 8036
mp 7925 7940 8037
+ 1049 1
= 8039 7686
imp 8040 89
all 8041
imp 8042 89
= 7917 1049
imp 8044 89
all 8045
imp 8046 89
= 7931 7880
imp 8048 89
all 8049
imp 8050 89
+ 7880 1
= 8052 5
imp 8053 89
all 8054
imp 8055 89
imp 8056 7935
imp 8051 8057
+ 7897 1518
+ 8059 1
= 8060 17
imp 8061 89
all 8062
imp 8063 89
= 8060 5
imp 8065 89
all 8066
imp 8067 89
imp 108 8068
imp 8064 8069
all 8070
spec 125 7938 1424
spec 8071 726 8072
spec 8058 727 8073
* 719 168
+ 8075 1
= 8076 1049
imp 8077 89
all 8078
imp 8079 89
= 7917 8075
imp 8081 89
all 8082
imp 8083 89
* 923 293
= 7931 8085
imp 8086 89
all 8087
imp 8088 89
+ 8085 1
= 8090 5
imp 8091 89
all 8092
imp 8093 89
imp 8094 7935
imp 8089 8095
* 295 6
spec 8071 8097 8072
spec 8096 726 8098
= 7938 8097
= 7916 1
imp 8101 7935
spec 110 7938 1424
spec 8102 8097 8103
= 1 8075
mulS 295 5
law 8106
refl 8097
law 8108
subst 8105 8097 7938 8107 8109
mp 8100 8104 8110
mp 8084 8099 8111
= 8090 1202
imp 8113 89
all 8114
imp 8115 89
imp 4678 8116
imp 4848 8117
= 1642 1518
imp 8119 89
all 8120
imp 8121 89
* 1518 17
+ 8123 1
= 8124 1519
imp 8125 89
all 8126
imp 8127 89
imp 108 8128
imp 8122 8129
all 8130
= 2082 112
imp 8132 89
all 8133
imp 8134 89
* 2022 17
+ 8136 1
= 8137 148
imp 8138 89
all 8139
imp 8140 89
imp 108 8141
imp 8135 8142
all 8143
all 8144
spec 157 295 1424
spec 8145 295 8146
spec 8131 6 8147
spec 8118 1 8148
mp 4844 8149 4882
mp 186 8150 1424
mp 8080 8112 8151
mp 8047 8074 8152
= 727 727
spec 8041 17 1424
mp 8154 8155 7800
intro 8156
mp 8043 8153 8157
mp 7921 8038 8158
mp 7876 7915 8159
= 727 724
= 7686 1
imp 8162 7890
spec 110 727 1424
spec 8163 724 8164
= 1 7667
refl 724
law 8167
subst 8166 724 378 1424 8168
subst 8162 378 724 8169 1424
mp 8161 8165 8170
mp 7872 8160 8171
mp 7866 7867 8172
intro 8173
imp 204 89
spec 716 1 1424
spec 715 5 8176
mp 8175 8177 1424
mp 186 8174 8178
intro 8179
dne 8180
intro 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
gen 8188
gen 8189
mp 737 7860 8190
intro 8191
imp 2220 89
spec 210 1 1424
spec 209 5 8194
imp 447 326
spec 206 5 1424
spec 8196 1 8197
mp 200 8198 1424
mp 204 8195 8199
imp 4173 121
spec 110 5 1424
spec 8201 1 8202
subst 2220 1 5 1424 2309
mp 104 8203 8204
mp 108 1424 8205
intro 8206
mp 8193 8200 8207
intro 8208
gen 8209
gen 8210
mp 717 8192 8211
intro 8212
+ 5 260
= 8214 127
spec 2064 260 1424
* 5 586
+ 17 8217
= 8218 1
= 25 42
spec 15 5 1424
spec 8220 260 8221
subst 8219 261 127 7626 8222
mp 8215 8216 8223
intro 8224
mp 2066 1424 8225
intro 8226
gen 8227
mp 264 7618 8228
intro 8229
dne 8230
intro 8231
gen 8232
gen 8233
gen 8234
gen 8235
mp 714 8213 8236
intro 8237
= 7 127
imp 8239 89
all 8240
imp 8241 89
* 6 378
s 8243
* 8244 1
* 6904 17
s 8246
= 8245 8247
imp 8248 89
all 8249
imp 8250 89
imp 8242 8251
all 8252
imp 8253 89
all 8254
imp 204 526
imp 358 8256
all 8257
* 6 249
s 8259
* 8260 1
* 5518 17
s 8262
= 8261 8263
imp 8264 89
all 8265
imp 8266 89
imp 581 8267
all 8268
imp 8269 89
all 8270
imp 8271 89
imp 8258 8272
imp 518 8273
spec 600 17 1424
spec 8274 5 8275
mp 651 8276 1424
mp 658 8277 1424
+ 6909 112
= 5 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 7481 8284
imp 8285 89
imp 834 6551
imp 253 8287
all 8288
all 8289
imp 8290 89
imp 8286 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
s 7620
* 585 378
+ 8298 17
* 8297 8299
+ 378 8300
= 8301 620
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 618 8306
imp 8307 89
* 6935 112
s 8309
* 6934 676
+ 8311 127
* 8310 8312
+ 676 8313
= 8314 678
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 675 8319
imp 8320 89
imp 685 8321
imp 669 8322
all 8323
all 8324
imp 8325 89
imp 8308 8326
imp 8327 89
s 476
* 254 127
+ 8330 5
* 8329 8331
+ 127 8332
spec 8294 8333 1424
= 25 585
imp 8335 89
all 8336
imp 8337 89
imp 121 5751
spec 175 5 1424
spec 8339 254 8340
= 128 585
imp 8342 89
all 8343
imp 8344 89
= 113 378
imp 8346 89
all 8347
imp 8348 89
imp 6353 121
imp 8349 8350
spec 2370 112 2371
spec 8351 254 8352
mp 1432 8353 1424
+ 5416 1
= 8355 585
imp 8356 89
all 8357
imp 8358 89
= 128 5416
imp 8360 89
all 8361
imp 8362 89
* 51 378
= 1273 8364
imp 8365 89
all 8366
imp 8367 89
+ 8364 1
= 8369 5
imp 8370 89
all 8371
imp 8372 89
imp 8373 6353
imp 8368 8374
= 1482 17
imp 8376 89
all 8377
imp 8378 89
imp 108 2203
imp 8379 8380
all 8381
spec 125 112 1424
spec 8382 4977 8383
spec 8375 254 8384
= 112 4977
imp 4370 6353
spec 110 112 1424
spec 8387 4977 8388
= 1 5416
spec 56 112 1424
refl 4977
law 8392
subst 8390 4977 112 8391 8393
mp 8386 8389 8394
mp 8363 8385 8395
= 128 127
imp 8397 89
all 8398
imp 8399 89
= 222 293
imp 8401 89
all 8402
imp 8403 89
= 222 295
imp 8405 89
all 8406
imp 8407 89
= 8369 296
imp 8409 89
all 8410
imp 8411 89
imp 6353 8412
imp 8408 8413
= 222 719
imp 8415 89
all 8416
imp 8417 89
+ 4567 1
= 8419 1049
imp 8420 89
all 8421
imp 8422 89
imp 108 8423
imp 8418 8424
all 8425
= 8419 148
imp 8427 89
all 8428
imp 8429 89
imp 108 8430
imp 651 8431
all 8432
all 8433
spec 157 51 1424
spec 8434 168 8435
spec 8426 112 8436
spec 8414 112 8437
spec 414 17 1424
mp 8404 8438 8439
spec 92 112 1424
mp 8400 8440 8441
mp 8359 8396 8442
mp 8345 8354 8443
mp 8338 8341 8444
mp 618 1424 8445
* 1 8331
+ 8447 127
* 8448 255
+ 8449 5
= 8333 8450
spec 8303 8448 1424
s 628
* 8453 8299
+ 378 8454
* 1 8299
+ 8456 378
* 8457 586
+ 8458 17
= 8455 8459
s 7482
* 6903 249
+ 8462 5
* 8461 8463
+ 249 8464
* 1 8463
+ 8466 249
* 8467 6904
+ 8468 5
= 8465 8469
all 8470
s 7505
* 6934 17
+ 8473 5
* 8472 8474
+ 17 8475
* 1 8474
+ 8477 17
* 8478 6935
+ 8479 5
= 8476 8480
all 8481
all 8482
spec 613 254 1424
spec 8483 127 8484
spec 8471 5 8485
spec 8460 1 8486
mp 8451 8452 8487
intro 8488
mp 8305 8446 8489
intro 8490
mp 8308 1424 8491
= 7560 8313
imp 8493 89
all 8494
imp 8495 89
* 6086 1
= 8497 5
imp 8498 89
all 8499
imp 8500 89
+ 269 5
= 8502 6123
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 6122 8507
imp 8508 89
imp 8501 8509
imp 6130 8510
+ 8462 112
* 8247 8512
= 169 6132
imp 8514 89
all 8515
imp 8516 89
+ 6137 17
= 858 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
* 6132 1
= 8526 5
imp 8527 89
all 8528
imp 8529 89
+ 858 5
= 8531 8518
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8517 8536
imp 8537 89
imp 8530 8538
imp 8525 8539
all 8540
= 169 6676
imp 8542 89
all 8543
imp 8544 89
+ 6681 17
= 1282 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8545 8551
imp 8552 89
* 6676 1
= 8554 5
imp 8555 89
all 8556
imp 8557 89
+ 1282 5
= 8559 8546
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8545 8564
imp 8565 89
imp 8558 8566
imp 8553 8567
all 8568
all 8569
= 1498 620
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 618 8575
imp 8576 89
+ 1498 5
= 8578 620
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 618 8583
imp 8584 89
imp 632 8585
imp 8577 8586
all 8587
all 8588
all 8589
spec 646 249 1424
spec 8590 378 8591
spec 8570 5 8592
spec 8541 1 8593
spec 8511 8513 8594
mp 685 8595 1424
= 7560 8310
imp 8597 89
all 8598
imp 8599 89
* 923 676
s 8601
* 8602 127
s 8603
= 8497 8604
imp 8605 89
all 8606
imp 8607 89
* 8604 5
= 8497 8609
imp 8610 89
all 8611
imp 8612 89
imp 8608 8613
= 8526 17
imp 8615 89
all 8616
imp 8617 89
= 8526 69
imp 8619 89
all 8620
imp 8621 89
imp 8618 8622
all 8623
spec 435 8244 1424
spec 8624 8247 8625
spec 8614 8512 8626
* 6 676
s 8628
* 8629 1
= 8630 8604
imp 8631 89
all 8632
imp 8633 89
imp 2208 8634
spec 8635 5 1424
mp 669 8636 1424
mp 8600 8627 8637
mp 8496 8596 8638
intro 8639
intro 8640
gen 8641
gen 8642
mp 8325 8492 8643
intro 8644
mp 8328 8334 8645
intro 8646
mp 8296 1424 8647
intro 8648
gen 8649
mp 8255 8278 8650
intro 8651
dne 8652
intro 8653
intro 8654
intro 8655
gen 8656
gen 8657
gen 8658
gen 8659
mp 709 8238 8660
intro 8661
mp 618 1424 1424
intro 8663
intro 8664
mp 626 1424 8665
intro 8666
dne 8667
mp 618 1424 8668
mp 624 1424 1424
intro 8670
intro 8671
mp 626 1424 8672
intro 8673
dne 8674
+ 249 17
= 8676 8279
imp 8677 89
all 8678
imp 8679 89
= 7482 17
imp 8681 89
all 8682
+ 676 112
+ 6940 127
= 8684 8685
imp 8686 89
all 8687
imp 8688 89
* 8 6904
+ 8690 112
= 8676 8691
spec 8687 8 1424
* 18 6935
+ 8694 127
= 3817 8695
* 5 6904
+ 8697 112
= 1 676
refl 249
law 8700
subst 8699 249 8698 1424 8701
* 17 6935
+ 8703 127
+ 8704 1
= 8705 8695
* 6935 5
= 1 8707
refl 7482
law 8709
subst 8708 7482 17 1424 8710
subst 1812 17 7482 8711 1814
+ 8704 8707
= 8713 1
* 127 378
* 1 8715
* 5 8715
+ 379 112
+ 8717 8718
+ 5 8719
+ 2908 8720
+ 8716 8721
+ 1 8722
= 1 8695
= 8695 1
+ 8717 379
+ 5 8726
+ 2908 8727
+ 8716 8728
+ 1 8729
+ 8730 112
* 378 249
* 5 8732
* 17 8732
+ 8734 4371
+ 17 8735
+ 971 8736
+ 8733 8737
+ 5 8738
+ 8739 127
= 8740 1
+ 8729 112
+ 1 8742
+ 8738 127
+ 5 8744
= 8745 8
= 8744 1
+ 8728 112
+ 8716 8748
+ 8737 127
+ 8733 8750
+ 8733 1
= 8751 8752
= 8750 1
+ 8727 112
+ 2908 8755
+ 8736 127
+ 971 8757
+ 971 1
= 8758 8759
= 8757 1
+ 8726 112
+ 5 8762
+ 8735 127
+ 17 8764
= 8765 25
+ 8735 1
+ 4371 1
+ 8734 8768
= 8767 8769
* 249 676
* 112 8771
+ 8772 5
+ 8773 1
+ 8772 8
= 8774 8775
all 8776
spec 23 8717 1424
spec 8777 379 8778
spec 8770 112 8779
refl 8763
law 8781
subst 8766 8762 8719 8780 8782
+ 8736 1
+ 17 8767
= 8784 8785
+ 112 8
= 159 8787
all 8788
spec 23 5 1424
spec 8789 8726 8790
spec 8786 112 8791
subst 8761 8763 8720 8783 8792
refl 8756
law 8794
subst 8760 8755 8720 8793 8795
+ 8737 1
+ 971 8784
= 8797 8798
* 17 676
+ 8800 5
+ 8801 1
+ 8800 8
= 8802 8803
all 8804
spec 23 2908 1424
spec 8805 8727 8806
spec 8799 112 8807
subst 8754 8756 8721 8796 8808
refl 8749
law 8810
subst 8753 8748 8721 8809 8811
+ 8738 1
+ 8733 8797
= 8813 8814
* 17 8771
+ 8816 5
+ 8817 1
+ 8816 8
= 8818 8819
all 8820
spec 23 8716 1424
spec 8821 8728 8822
spec 8815 112 8823
subst 8747 8749 8722 8812 8824
refl 8743
law 8826
subst 8746 8742 8722 8825 8827
+ 8739 1
+ 5 8813
= 8829 8830
spec 23 1 1424
spec 22 8729 8832
spec 8831 112 8833
subst 8741 8743 8723 8828 8834
= 8695 7656
= 8694 1
+ 8715 378
+ 51 8838
* 13 8839
+ 5 17
+ 8732 249
+ 51 8842
* 8841 8843
= 8844 1
+ 8716 2908
+ 1 8846
+ 8847 8727
+ 8733 971
+ 5 8849
+ 8850 8736
= 8851 1
+ 8846 8727
+ 1 8853
+ 8849 8736
+ 5 8855
= 8856 8
+ 8849 1
+ 8733 8759
= 8858 8859
spec 8821 2908 8822
spec 8860 8727 8861
refl 8854
law 8863
subst 8857 8853 8729 8862 8864
+ 8850 1
+ 5 8858
= 8866 8867
spec 22 8846 8832
spec 8868 8727 8869
subst 8852 8854 8730 8865 8870
* 1 8839
* 5 8839
+ 8872 8873
* 5 8843
* 17 8843
+ 8875 8876
= 8877 1
+ 8847 8873
+ 8850 8876
= 8880 8866
= 8876 1
* 5 51
* 5 8838
+ 8883 8884
* 17 51
* 17 8842
+ 8886 8887
= 8888 1
+ 5 8884
+ 17 8887
= 8891 25
+ 8732 1
* 17 8893
+ 8734 70
= 8894 8895
* 112 8
+ 148 424
= 8897 8898
all 8899
spec 74 5 1424
spec 8900 8715 8901
spec 8896 378 8902
refl 8890
law 8904
subst 8892 8884 8726 8903 8905
+ 1 8887
= 8888 8907
refl 8885
law 8909
subst 8908 8883 5 3523 8910
subst 8889 8890 8727 8906 8911
* 17 222
+ 8886 70
= 8913 8914
spec 8900 51 8901
spec 8915 8838 8916
subst 8882 8885 8727 8912 8917
refl 8879
law 8919
subst 8881 8873 8727 8918 8920
+ 1 8876
= 8877 8922
= 8875 1
* 1 8838
+ 52 8925
* 5 8842
+ 8883 8927
= 8928 1
+ 1 8925
+ 5 8927
= 8931 8
* 5 8893
+ 8733 59
= 8933 8934
spec 74 1 1424
spec 73 8715 8936
spec 8935 378 8937
refl 8930
law 8939
subst 8932 8925 8846 8938 8940
+ 1 8927
= 8928 8942
spec 53 1 1424
refl 8926
law 8945
subst 8943 52 1 8944 8946
subst 8929 8930 8847 8941 8947
* 5 222
+ 8883 59
= 8949 8950
spec 73 51 8936
spec 8951 8838 8952
subst 8924 8926 8847 8948 8953
refl 8874
law 8955
subst 8923 8872 8847 8954 8956
subst 8878 8879 8848 8921 8957
* 8841 1
+ 59 70
= 8959 8960
spec 80 1 1424
spec 79 5 8962
spec 8961 8839 8963
subst 8845 8874 8848 8958 8964
subst 8845 8848 8730 8871 8965
* 13 6904
* 8841 6935
= 8968 8959
= 6935 1
+ 8838 51
+ 8842 51
= 8972 1
+ 51 378
+ 8715 8974
+ 8732 222
+ 51 8893
= 8976 8977
+ 8771 8
+ 8771 1
+ 5 8980
= 8979 8981
all 8982
spec 34 8715 1424
spec 8983 51 8984
spec 8978 378 8985
+ 8715 3857
+ 249 51
+ 8732 8988
= 8989 8893
+ 1 249
= 1482 8991
spec 15 378 1424
spec 8992 51 8993
refl 8987
law 8995
subst 8990 3857 8974 8994 8996
+ 8842 1
+ 8732 1482
= 8998 8999
+ 8771 5
+ 9001 1
= 9002 8979
all 9003
spec 23 8715 1424
spec 9004 378 9005
spec 9000 51 9006
subst 8973 8987 8975 8997 9007
subst 8973 8975 8839 8986 9008
s 8838
= 1 8972
+ 8838 0
s 9012
+ 8842 0
s 9014
= 9015 193
add0 8838
law 9017
refl 9013
law 9019
subst 9016 9012 8838 9018 9020
addS 8838 0
law 9022
subst 8973 9013 9010 9021 9023
refl 8971
law 9025
subst 9011 8971 9010 9024 9026
= 6935 193
= 6934 1
* 3843 378
* 8974 249
= 9031 1
+ 378 8715
spec 8992 8715 8993
+ 8364 8715
* 51 249
+ 9036 8732
+ 1 8732
= 9037 9038
spec 56 378 1424
refl 9035
law 9041
subst 9039 8364 378 9040 9042
* 8974 1
+ 55 2973
= 9044 9045
+ 51 5
* 9047 1
+ 55 59
= 9048 9049
all 9050
spec 80 51 1424
spec 9051 127 9052
spec 9046 378 9053
subst 9032 9035 9033 9043 9054
subst 9032 9033 8838 9034 9055
= 6934 3590
= 719 1
= 1 3857
= 3857 1
+ 127 0
s 9061
= 3451 193
add0 127
law 9064
refl 9062
law 9066
subst 9063 9061 127 9065 9067
addS 127 0
law 9069
subst 9060 9062 295 9068 9070
refl 3855
law 9072
subst 9059 3855 295 9071 9073
subst 9058 3855 3843 3860 9074
refl 6903
law 9076
subst 9057 295 3843 9075 9077
subst 9029 9030 8838 9056 9078
refl 6904
law 9080
subst 9028 6903 8838 9079 9081
subst 8970 9010 8971 9027 9082
subst 8970 8971 8839 9009 9083
refl 8967
law 9085
subst 8969 6904 8839 9084 9086
= 8694 6940
spec 8220 1 8221
refl 8690
law 9090
subst 9088 8 13 9089 9091
subst 8837 8967 8840 9087 9092
subst 8837 8840 8730 8966 9093
refl 8691
law 9095
subst 8836 8690 8730 9094 9096
subst 8725 8731 8723 8835 9097
subst 8724 8691 8723 9098 9096
+ 8720 8847
+ 4371 127
+ 8734 9101
+ 17 9102
+ 9103 8850
= 9104 1
+ 2908 8719
+ 8716 9106
+ 1 9107
+ 5 9108
+ 971 9102
+ 8733 9110
+ 5 9111
+ 17 9112
= 9113 1
+ 5 9107
+ 1 9115
+ 17 9111
+ 5 9117
= 9118 8
= 9117 1
+ 5 9106
+ 8716 9121
+ 17 9110
+ 8733 9123
= 9124 8752
+ 17 8759
+ 971 25
= 9126 9127
+ 5 113
= 8787 9129
all 9130
spec 34 5 1424
spec 9131 2908 9132
spec 9128 8719 9133
refl 9122
law 9135
subst 9125 9121 8721 9134 9136
+ 17 8752
+ 8733 25
= 9138 9139
spec 9131 8716 9132
spec 9140 9106 9141
subst 9120 9122 8722 9137 9142
refl 9116
law 9144
subst 9119 9115 8722 9143 9145
spec 9131 1 9132
spec 32 9107 9147
subst 9114 9116 8723 9146 9148
+ 8719 8847
+ 5 9150
+ 9102 8850
+ 17 9152
= 9153 25
= 9152 1
+ 2908 8718
+ 8716 9156
+ 1 9157
+ 8717 9158
+ 971 9101
+ 8733 9160
+ 5 9161
+ 8734 9162
= 9163 1
+ 8717 9157
+ 1 9165
+ 8734 9161
+ 5 9167
= 9168 8
= 9167 1
+ 8717 9156
+ 8716 9171
+ 8734 9160
+ 8733 9173
= 9174 8752
+ 8734 8759
+ 8734 1
+ 971 9177
= 9176 9178
+ 8772 1
+ 5 9180
= 8775 9181
all 9182
spec 34 8717 1424
spec 9183 2908 9184
spec 9179 8718 9185
refl 9172
law 9187
subst 9175 9171 9106 9186 9188
+ 8734 8752
+ 8733 9177
= 9190 9191
spec 9183 8716 9184
spec 9192 9156 9193
subst 9170 9172 9107 9189 9194
refl 9166
law 9196
subst 9169 9165 9107 9195 9197
+ 8734 8
+ 5 9177
= 9199 9200
spec 9183 1 9184
spec 9201 9157 9202
subst 9164 9166 9108 9198 9203
+ 8718 8847
+ 8717 9205
+ 9101 8850
+ 8734 9207
= 9208 9177
= 9207 1
+ 2908 112
+ 8716 9211
+ 1 9212
+ 379 9213
+ 971 127
+ 8733 9215
+ 5 9216
+ 4371 9217
= 9218 1
+ 379 9212
+ 1 9220
+ 4371 9216
+ 5 9222
= 9223 8
= 9222 1
+ 379 9211
+ 8716 9226
+ 4371 9215
+ 8733 9228
= 9229 8752
+ 4371 8759
+ 971 8768
= 9231 9232
+ 5128 8
+ 5128 1
+ 5 9235
= 9234 9236
all 9237
spec 34 379 1424
spec 9238 2908 9239
spec 9233 112 9240
refl 9227
law 9242
subst 9230 9226 9156 9241 9243
+ 4371 8752
+ 8733 8768
= 9245 9246
spec 9238 8716 9239
spec 9247 9211 9248
subst 9225 9227 9157 9244 9249
refl 9221
law 9251
subst 9224 9220 9157 9250 9252
+ 4371 8
+ 5 8768
= 9254 9255
spec 9238 1 9239
spec 9256 9212 9257
subst 9219 9221 9158 9253 9258
+ 112 8847
+ 379 9260
+ 127 8850
+ 4371 9262
= 9263 8768
= 9262 1
+ 112 8846
+ 1 9266
+ 127 8849
+ 5 9268
= 9269 8
= 9268 1
+ 112 2908
+ 8716 9272
+ 127 971
+ 8733 9274
= 9275 8752
= 128 7656
spec 15 112 1424
spec 9277 2908 9278
refl 9273
law 9280
subst 9276 9272 9211 9279 9281
+ 127 8752
+ 8733 128
= 9283 9284
+ 378 8
+ 5 1273
= 9286 9287
all 9288
spec 34 112 1424
spec 9289 8716 9290
spec 9285 2908 9291
subst 9271 9273 9212 9282 9292
refl 9267
law 9294
subst 9270 9266 9212 9293 9295
spec 9289 1 9290
spec 3850 8846 9297
subst 9265 9267 9213 9296 9298
refl 9261
law 9300
subst 9264 9260 9213 9299 9301
+ 9101 1
+ 4371 128
= 9303 9304
+ 5128 5
+ 9306 1
= 9307 9234
all 9308
spec 23 379 1424
spec 9309 112 9310
spec 9305 8847 9311
subst 9210 9261 9214 9302 9312
subst 9210 9214 9158 9259 9313
refl 9206
law 9315
subst 9209 9205 9158 9314 9316
+ 9102 1
+ 8734 9303
= 9318 9319
spec 8777 8718 8778
spec 9320 8847 9321
subst 9155 9206 9159 9317 9322
subst 9155 9159 9108 9204 9323
refl 9151
law 9325
subst 9154 9150 9108 9324 9326
+ 9103 1
+ 17 9318
= 9328 9329
spec 8789 8719 8790
spec 9330 8847 9331
subst 9105 9151 9109 9327 9332
subst 9105 9109 8723 9149 9333
+ 8720 7482
+ 9103 8707
= 9336 9328
= 8707 1
* 8839 1
* 8843 5
= 9340 1
* 8838 1
+ 55 9342
* 8842 5
+ 234 9344
= 9345 1
+ 1 9342
+ 5 9344
= 9348 8
= 9344 1
* 8715 1
+ 9351 2973
* 8732 5
* 249 5
+ 9353 9354
= 9355 1
+ 8716 2973
+ 8733 9354
= 9358 8752
* 249 1
= 9360 3590
spec 66 378 1424
spec 9361 1 9362
refl 9357
law 9364
subst 9359 2973 2908 9363 9365
+ 1 9354
= 9355 9367
= 9353 1
* 127 2908
* 378 971
= 9371 1
* 2885 378
* 379 1
* 5 2973
= 9374 9375
spec 85 127 3720
spec 9376 378 9377
* 2968 378
* 3734 249
= 9380 3590
= 2973 2908
spec 66 127 1424
spec 9382 1 9383
refl 9379
law 9385
subst 9381 2968 2885 9384 9386
= 1 9380
* 9354 1
* 249 59
= 9389 9390
all 9391
spec 86 127 1424
spec 9392 1 9393
spec 3737 378 9394
subst 9388 9379 9370 9395 9386
subst 9372 9379 9373 9387 9396
subst 9372 9373 8716 9378 9397
* 127 2973
* 378 9354
= 9400 2973
refl 9399
law 9402
subst 9401 2973 2908 9363 9403
* 8732 1
* 378 9360
= 9405 9406
spec 9392 378 9393
spec 9407 1 9408
subst 9369 9399 9370 9404 9409
subst 9369 9370 8716 9398 9410
refl 9352
law 9412
subst 9368 9351 8716 9411 9413
subst 9356 9357 8846 9366 9414
* 8842 1
+ 9405 9360
= 9416 9417
* 9001 1
* 8771 1
+ 9420 59
= 9419 9421
all 9422
spec 80 8715 1424
spec 9423 378 9424
spec 9418 1 9425
subst 9350 9352 8846 9415 9426
refl 9347
law 9428
subst 9349 9342 8846 9427 9429
+ 1 9344
= 9345 9431
spec 56 1 1424
refl 9343
law 9434
subst 9432 55 1 9433 9435
subst 9346 9347 8847 9430 9436
* 8843 1
+ 55 9416
= 9438 9439
spec 9051 8838 9052
spec 9440 1 9441
subst 9341 9343 8847 9437 9442
= 8707 64
subst 9444 6904 8839 9084 8710
subst 9338 9339 8847 9443 9445
refl 9335
law 9447
subst 9337 7482 8847 9446 9448
+ 1 8707
= 8713 9450
= 8704 1
= 8704 7656
= 8703 1
= 8703 70
refl 8697
law 9456
subst 9455 6904 8839 9084 9457
subst 9454 8873 8727 8918 9458
refl 8698
law 9460
subst 9453 8697 8727 9459 9461
subst 9452 8755 8720 8793 9462
+ 8698 7482
refl 9464
law 9465
subst 9451 8698 8720 9463 9466
subst 8714 9335 9100 9449 9467
subst 8714 9100 8723 9334 9468
subst 8714 8723 8691 9099 9469
subst 8706 7482 17 8712 9470
subst 8696 8698 249 8702 9471
mp 8692 8693 9472
intro 9473
mp 8689 1424 9474
intro 9475
gen 9476
mp 8683 1424 9477
intro 9478
dne 9479
mp 8680 1424 9480
intro 9481
gen 9482
mp 623 8675 9483
intro 9484
dne 9485
mp 637 8669 9486
intro 9487
intro 9488
intro 9489
gen 9490
gen 9491
gen 9492
gen 9493
gen 9494
mp 647 8662 9495
intro 9496
+ 3447 17
* 297 9498
+ 112 9499
= 9500 1
* 1 1393
* 17 112
* 1 9503
* 112 112
* 17 9505
* 1 9506
+ 17 9503
+ 5 9508
+ 9507 9509
+ 9504 9510
+ 9502 9511
+ 64 9512
* 5 9498
+ 9514 112
* 9515 295
+ 9516 17
= 1 9517
= 9517 1
+ 9507 9508
+ 9504 9520
+ 9502 9521
+ 64 9522
+ 9523 5
* 5 17
* 5 5267
* 112 127
* 5 9527
* 127 127
* 112 9529
* 5 9530
+ 112 9527
+ 9531 9532
+ 9528 9533
+ 9526 9534
+ 9525 9535
+ 9536 17
= 9537 1
+ 9522 5
+ 64 9539
+ 9535 17
+ 9525 9541
+ 9525 1
= 9542 9543
= 9541 1
+ 9521 5
+ 9502 9546
+ 9534 17
+ 9526 9548
+ 9526 1
= 9549 9550
= 9548 1
+ 9520 5
+ 9504 9553
+ 9533 17
+ 9528 9555
+ 9528 1
= 9556 9557
= 9555 1
+ 9508 5
+ 9507 9560
+ 9532 17
+ 9531 9562
+ 9531 1
= 9563 9564
= 9562 1
+ 5 9503
+ 17 9567
+ 112 25
+ 17 113
= 9569 9570
spec 3851 5 3852
spec 9571 9503 9572
+ 9503 5
+ 17 9574
+ 9527 17
+ 112 9576
= 9577 113
+ 9527 1
+ 1 9527
= 9579 9580
spec 15 9503 1424
spec 9581 5 9582
refl 9575
law 9584
subst 9578 9574 9567 9583 9585
+ 9532 1
+ 112 9579
= 9587 9588
spec 3870 9503 3871
spec 9589 5 9590
subst 9566 9575 9568 9586 9591
subst 9566 9568 9509 9573 9592
refl 9561
law 9594
subst 9565 9560 9509 9593 9595
+ 9533 1
+ 9531 9587
= 9597 9598
* 378 378
* 127 9600
* 17 9601
+ 9602 5
+ 9603 1
+ 9602 8
= 9604 9605
all 9606
spec 23 9507 1424
spec 9607 9508 9608
spec 9599 5 9609
subst 9559 9561 9510 9596 9610
refl 9554
law 9612
subst 9558 9553 9510 9611 9613
+ 9534 1
+ 9528 9597
= 9615 9616
* 17 8715
+ 9618 5
+ 9619 1
+ 9618 8
= 9620 9621
all 9622
spec 23 9504 1424
spec 9623 9520 9624
spec 9617 5 9625
subst 9552 9554 9511 9614 9626
refl 9547
law 9628
subst 9551 9546 9511 9627 9629
+ 9535 1
+ 9526 9615
= 9631 9632
* 17 931
+ 9634 5
+ 9635 1
+ 9634 8
= 9636 9637
all 9638
spec 23 9502 1424
spec 9639 9521 9640
spec 9633 5 9641
subst 9545 9547 9512 9630 9642
refl 9540
law 9644
subst 9544 9539 9512 9643 9645
+ 9536 1
+ 9525 9631
= 9647 9648
+ 9574 1
+ 9503 8
= 9650 9651
all 9652
spec 23 64 1424
spec 9653 9522 9654
spec 9649 5 9655
subst 9538 9540 9513 9646 9656
= 9517 42
= 9516 1
+ 9504 17
+ 64 9660
* 9661 3791
+ 9528 112
+ 9525 9663
* 9664 3843
= 9665 1
+ 64 9502
+ 9667 9521
+ 9525 9526
+ 9669 1
+ 9525 9550
= 9670 9671
spec 9653 9502 9654
spec 9672 9521 9673
* 64 3791
* 9660 3791
+ 9675 9676
* 9525 3843
* 9663 3843
+ 9678 9679
= 9680 1
+ 9667 9676
+ 9669 9679
= 9683 9670
= 9679 1
+ 9504 9507
+ 9686 9508
+ 9528 9531
+ 9688 1
+ 9528 9564
= 9689 9690
spec 9623 9507 9624
spec 9691 9508 9692
* 9504 3791
* 17 3791
+ 9694 9695
* 9528 3843
* 112 3843
+ 9697 9698
= 9699 1
+ 9686 9695
+ 9688 9698
= 9702 9689
= 9698 1
+ 8886 9503
* 112 51
+ 9706 9527
= 9707 9580
spec 53 17 1424
refl 9705
law 9710
subst 9708 8886 17 9709 9711
* 112 222
+ 9706 424
= 9713 9714
* 127 8
+ 3043 2968
= 9716 9717
all 9718
spec 74 17 1424
spec 9719 51 9720
spec 9715 112 9721
subst 9704 9705 9508 9712 9722
refl 9701
law 9724
subst 9703 9695 9508 9723 9725
+ 1 9698
= 9699 9727
= 9697 1
* 9504 51
* 9504 112
+ 9730 9731
* 9528 51
* 9528 127
+ 9733 9734
= 9735 1
+ 9504 9731
+ 9528 9734
= 9738 9557
= 9734 1
* 9503 112
* 1 9741
* 9527 127
* 5 9743
= 9744 59
* 9527 1
* 112 2968
= 9746 9747
all 3733
spec 86 17 1424
spec 9749 112 9750
spec 9748 112 9751
refl 9742
law 9753
subst 9745 9741 9506 9752 9754
* 9528 1
* 5 9746
= 9756 9757
spec 85 9503 3720
spec 9758 112 9759
subst 9740 9742 9507 9755 9760
refl 9737
law 9762
subst 9739 9731 9507 9761 9763
+ 1 9734
= 9735 9765
spec 53 9504 1424
refl 9732
law 9768
subst 9766 9730 9504 9767 9769
subst 9736 9737 9686 9764 9770
* 9528 222
+ 9733 9756
= 9772 9773
* 9618 8
* 9618 5
* 9618 1
+ 9776 9777
= 9775 9778
all 9779
spec 74 9504 1424
spec 9780 51 9781
spec 9774 112 9782
subst 9729 9732 9686 9771 9783
refl 9696
law 9785
subst 9728 9694 9686 9784 9786
subst 9700 9701 9687 9726 9787
* 9663 1
+ 9756 424
= 9789 9790
* 9619 1
+ 9777 59
= 9792 9793
all 9794
spec 80 9504 1424
spec 9795 17 9796
spec 9791 3791 9797
subst 9685 9696 9687 9788 9798
subst 9685 9687 9521 9693 9799
refl 9682
law 9801
subst 9684 9676 9521 9800 9802
+ 1 9679
= 9680 9804
= 9678 1
* 64 51
* 64 112
+ 9807 9808
* 9525 51
* 9525 127
+ 9810 9811
= 9812 1
+ 64 9808
+ 9525 9811
= 9815 9543
* 9525 1
* 5 70
= 9817 9818
spec 85 5 3720
spec 9819 112 9820
refl 9814
law 9822
subst 9816 9808 9502 9821 9823
+ 1 9811
= 9812 9825
spec 53 64 1424
refl 9809
law 9828
subst 9826 9807 64 9827 9829
subst 9813 9814 9667 9824 9830
* 9525 222
+ 9810 9817
= 9832 9833
* 9503 8
* 9503 5
* 9503 1
+ 9836 9837
= 9835 9838
all 9839
spec 74 64 1424
spec 9840 51 9841
spec 9834 112 9842
subst 9806 9809 9667 9831 9843
refl 9677
law 9845
subst 9805 9675 9667 9844 9846
subst 9681 9682 9668 9803 9847
* 9664 1
+ 9817 9789
= 9849 9850
* 9574 1
+ 9837 59
= 9852 9853
all 9854
spec 80 64 1424
spec 9855 9660 9856
spec 9851 3791 9857
subst 9666 9677 9668 9848 9858
subst 9666 9668 9523 9674 9859
* 9661 293
* 9664 295
= 9862 9849
= 295 1
spec 9277 51 9278
= 1 3855
= 3855 1
= 9062 193
add0 112
law 9869
refl 3824
law 9871
subst 9868 3553 112 9870 9872
addS 112 0
law 9874
subst 9867 3824 293 9873 9875
refl 1419
law 9877
subst 9866 1419 293 9876 9878
subst 9864 1419 3791 9865 9879
refl 9861
law 9881
subst 9863 293 3791 9880 9882
* 1 295
= 9516 9884
= 9515 1
+ 64 9504
+ 9887 17
+ 9525 9528
+ 9889 1
+ 9525 9557
= 9890 9891
spec 9653 9504 9654
spec 9892 17 9893
= 9515 3817
= 9514 1
* 1 9567
* 5 25
+ 9525 59
= 9898 9899
spec 73 5 8936
spec 9900 9503 9901
= 9514 59
= 9498 1
= 9498 42
spec 3724 17 3725
refl 603
law 9907
subst 9905 507 9503 9906 9908
subst 9904 9574 9567 9583 9909
refl 606
law 9911
subst 9903 603 9567 9910 9912
subst 9896 9897 9887 9902 9913
refl 607
law 9915
subst 9895 606 9887 9914 9916
subst 9886 9888 9661 9894 9917
refl 608
law 9919
subst 9885 607 9661 9918 9920
subst 9659 9861 9662 9883 9921
subst 9659 9662 9523 9860 9922
refl 609
law 9924
subst 9658 608 9523 9923 9925
subst 9519 9524 9513 9657 9926
subst 9518 609 9513 9927 9925
+ 9507 9567
+ 9504 9929
+ 9502 9930
+ 64 9931
+ 17 9932
+ 17 9527
+ 9531 9934
+ 9528 9935
+ 9526 9936
+ 9525 9937
+ 112 9938
= 9939 1
+ 17 9931
+ 64 9941
+ 112 9937
+ 9525 9943
= 9944 9543
= 9943 1
+ 17 9930
+ 9502 9947
+ 112 9936
+ 9526 9949
= 9950 9550
= 9949 1
+ 17 9929
+ 9504 9953
+ 112 9935
+ 9528 9955
= 9956 9557
= 9955 1
+ 9507 9568
+ 112 9934
+ 9531 9960
= 9961 9564
refl 9959
law 9963
subst 9962 9568 9509 9573 9964
+ 112 9564
+ 9531 113
= 9966 9967
spec 3851 9507 3852
spec 9968 9567 9969
subst 9958 9959 9510 9965 9970
refl 9954
law 9972
subst 9957 9953 9510 9971 9973
+ 112 9557
+ 9528 113
= 9975 9976
spec 3851 9504 3852
spec 9977 9929 9978
subst 9952 9954 9511 9974 9979
refl 9948
law 9981
subst 9951 9947 9511 9980 9982
+ 112 9550
+ 9526 113
= 9984 9985
spec 3851 9502 3852
spec 9986 9930 9987
subst 9946 9948 9512 9983 9988
refl 9942
law 9990
subst 9945 9941 9512 9989 9991
+ 112 9543
+ 9525 113
= 9993 9994
spec 3851 64 3852
spec 9995 9931 9996
subst 9940 9942 9513 9992 9997
= 9500 113
= 9499 1
+ 1 1076
+ 51 10001
* 10002 9567
+ 5 327
+ 51 10004
* 10005 9934
= 10006 1
+ 9502 9686
+ 64 10008
+ 9567 10009
+ 9526 9688
+ 9525 10011
+ 9934 10012
= 10013 1
+ 9507 9503
+ 9504 10015
+ 9502 10016
+ 64 10017
+ 5 10018
+ 9531 9527
+ 9528 10020
+ 9526 10021
+ 9525 10022
+ 17 10023
= 10024 1
+ 5 10017
+ 64 10026
+ 17 10022
+ 9525 10028
= 10029 9543
= 10028 1
+ 5 10016
+ 9502 10032
+ 17 10021
+ 9526 10034
= 10035 9550
= 10034 1
+ 5 10015
+ 9504 10038
+ 17 10020
+ 9528 10040
= 10041 9557
+ 17 9564
+ 9531 25
= 10043 10044
spec 9131 9507 9132
spec 10045 9503 10046
refl 10039
law 10048
subst 10042 10038 9929 10047 10049
+ 17 9557
+ 9528 25
= 10051 10052
spec 9131 9504 9132
spec 10053 10015 10054
subst 10037 10039 9930 10050 10055
refl 10033
law 10057
subst 10036 10032 9930 10056 10058
+ 17 9550
+ 9526 25
= 10060 10061
spec 9131 9502 9132
spec 10062 10016 10063
subst 10031 10033 9931 10059 10064
refl 10027
law 10066
subst 10030 10026 9931 10065 10067
+ 17 9543
+ 9525 25
= 10069 10070
spec 9131 64 9132
spec 10071 10017 10072
subst 10025 10027 9932 10068 10073
+ 9503 10009
+ 5 10075
+ 9527 10012
+ 17 10077
= 10078 25
= 10077 1
+ 9503 10008
+ 64 10081
+ 9527 10011
+ 9525 10083
= 10084 9543
= 10083 1
+ 9503 9686
+ 9502 10087
+ 9527 9688
+ 9526 10089
= 10090 9550
= 10089 1
+ 9503 9507
+ 9504 10093
+ 9527 9531
+ 9528 10095
= 10096 9557
spec 9581 9507 9582
refl 10094
law 10099
subst 10097 10093 10015 10098 10100
+ 9527 9557
+ 9528 9579
= 10102 10103
+ 8715 8
+ 8715 1
+ 5 10106
= 10105 10107
all 10108
spec 34 9503 1424
spec 10109 9504 10110
spec 10104 9507 10111
subst 10092 10094 10016 10101 10112
refl 10088
law 10114
subst 10091 10087 10016 10113 10115
+ 9527 9550
+ 9526 9579
= 10117 10118
spec 10109 9502 10110
spec 10119 9686 10120
subst 10086 10088 10017 10116 10121
refl 10082
law 10123
subst 10085 10081 10017 10122 10124
+ 9527 9543
+ 9525 9579
= 10126 10127
spec 10109 64 10110
spec 10128 10008 10129
subst 10080 10082 10018 10125 10130
refl 10076
law 10132
subst 10079 10075 10018 10131 10133
+ 9934 1
+ 17 9579
= 10135 10136
spec 8789 9503 8790
spec 10137 10009 10138
subst 10014 10076 10019 10134 10139
subst 10014 10019 9932 10074 10140
* 51 9567
* 10001 9567
+ 10142 10143
* 51 9934
* 10004 9934
+ 10145 10146
= 10147 1
+ 9567 10143
+ 9934 10146
= 10150 10135
= 10146 1
+ 9502 9507
+ 9887 10153
+ 9526 9531
+ 9889 10155
= 10156 1
+ 9504 10153
+ 64 10158
+ 9528 10155
+ 9525 10160
= 10161 9543
+ 9528 9550
+ 9526 9557
= 10163 10164
+ 9618 1
+ 5 10166
= 9621 10167
all 10168
spec 34 9504 1424
spec 10169 9502 10170
spec 10165 9507 10171
refl 10159
law 10173
subst 10162 10158 10008 10172 10174
spec 9892 10153 9893
subst 10157 10159 10009 10175 10176
* 1076 9567
+ 9897 10178
* 5 9934
* 327 9934
+ 10180 10181
= 10182 1
+ 9887 10178
+ 9889 10181
= 10185 9890
= 10181 1
* 1076 5
* 1076 9503
+ 10188 10189
* 327 17
* 327 9527
+ 10191 10192
= 10193 1
+ 9502 10189
+ 9526 10192
= 10196 9550
= 10192 1
* 112 9503
* 1 10199
* 127 9527
* 5 10201
= 10202 59
= 10201 1
* 507 112
* 3447 127
= 10206 2885
refl 10205
law 10208
subst 10207 507 9503 9906 10209
= 1 10206
* 3447 1
* 127 424
= 10212 10213
spec 3738 17 3739
spec 10214 112 10215
subst 10211 10205 10199 10216 10209
subst 10204 10205 9741 10210 10217
subst 10204 9741 9506 9752 10218
refl 10200
law 10220
subst 10203 10199 9506 10219 10221
spec 3719 9503 3721
subst 10198 10200 9507 10222 10223
refl 10195
law 10225
subst 10197 10189 9507 10224 10226
+ 1 10192
= 10193 10228
= 10191 1
* 1 148
* 5 146
= 10232 59
spec 3724 5 3725
refl 10231
law 10235
subst 10233 148 1393 10234 10236
spec 3719 5 3721
subst 10230 10231 9502 10237 10238
refl 10190
law 10240
subst 10229 10188 9502 10239 10241
subst 10194 10195 10153 10227 10242
* 327 25
+ 10191 3717
= 10244 10245
* 17 378
* 10247 8
* 10247 5
* 10247 1
+ 10249 10250
= 10248 10251
all 10252
spec 74 1076 1424
spec 10253 5 10254
spec 10246 9503 10255
subst 10187 10190 10153 10243 10256
refl 10184
law 10258
subst 10186 10178 10153 10257 10259
+ 1 10181
= 10182 10261
refl 10179
law 10263
subst 10262 9897 9887 9902 10264
subst 10183 10184 10154 10260 10265
* 10004 1
+ 59 3717
= 10267 10268
spec 79 1076 8962
spec 10269 9567 10270
subst 10152 10179 10154 10266 10271
subst 10152 10154 10009 10177 10272
refl 10149
law 10274
subst 10151 10143 10009 10273 10275
+ 1 10146
= 10147 10277
= 10145 1
* 51 9503
+ 234 10280
* 51 9527
+ 4567 10282
= 10283 1
+ 5 10280
+ 17 10282
= 10286 25
spec 56 9503 1424
refl 10285
law 10289
subst 10287 10280 9503 10288 10290
+ 1 10282
= 10283 10292
spec 56 5 1424
refl 10281
law 10295
subst 10293 234 5 10294 10296
subst 10284 10285 9567 10291 10297
* 51 25
+ 4567 55
= 10299 10300
* 51 8
+ 234 55
= 10302 10303
all 10304
spec 74 51 1424
spec 10305 5 10306
spec 10301 9503 10307
subst 10279 10281 9567 10298 10308
refl 10144
law 10310
subst 10278 10142 9567 10309 10311
subst 10148 10149 10010 10276 10312
* 10005 1
+ 55 10267
= 10314 10315
spec 9051 10001 9052
spec 10316 9567 10317
subst 10007 10144 10010 10313 10318
subst 10007 10010 9932 10141 10319
* 10002 603
* 10005 9498
= 10322 10314
refl 10321
law 10324
subst 10323 603 9567 9910 10325
* 1 9498
= 9499 10327
= 297 1
+ 10001 51
+ 10004 51
= 10331 1
+ 51 1076
+ 1 10333
+ 5 222
+ 51 8
= 10335 10336
spec 34 1 1424
spec 33 51 10338
spec 10337 1076 10339
+ 1076 51
+ 1 10341
+ 327 51
+ 5 10343
= 10344 8
+ 327 1
+ 1 327
= 10346 10347
spec 15 1076 1424
spec 10348 51 10349
refl 10342
law 10351
subst 10345 10341 10333 10350 10352
+ 10004 1
+ 5 10346
= 10354 10355
spec 22 1076 8832
spec 10356 51 10357
subst 10332 10342 10334 10353 10358
subst 10332 10334 10002 10340 10359
s 10001
= 1 10331
+ 10001 0
s 10363
+ 10004 0
s 10365
= 10366 193
add0 10001
law 10368
refl 10364
law 10370
subst 10367 10363 10001 10369 10371
addS 10001 0
law 10373
subst 10332 10364 10361 10372 10374
refl 10330
law 10376
subst 10362 10330 10361 10375 10377
= 297 193
= 296 1
* 3791 1
* 3843 5
= 10382 1
+ 55 424
+ 234 3043
= 10385 1
+ 1 424
+ 5 3043
= 10388 8
refl 10387
law 10390
subst 10389 424 1076 3726 10391
+ 1 3043
= 10385 10393
refl 10384
law 10395
subst 10394 55 1 9433 10396
subst 10386 10387 10001 10392 10397
* 3843 1
+ 55 2968
= 10399 10400
spec 9051 112 9052
spec 10401 1 10402
subst 10383 10384 10001 10398 10403
= 296 64
refl 462
law 10406
subst 10405 293 3791 9880 10407
subst 10380 10381 10001 10404 10408
refl 602
law 10410
subst 10379 462 10001 10409 10411
subst 10329 10361 10330 10378 10412
subst 10329 10330 10002 10360 10413
refl 604
law 10415
subst 10328 602 10002 10414 10416
subst 10000 10321 10003 10326 10417
subst 10000 10003 9932 10320 10418
refl 605
law 10420
subst 9999 604 9932 10419 10421
subst 9501 9933 9513 9998 10422
subst 9501 9513 609 9928 10423
gen 10424
gen 10425
gen 10426
gen 10427
mp 614 9497 10428
intro 10429
imp 581 8251
all 10431
imp 10432 89
all 10433
imp 10434 89
imp 204 10435
all 10436
spec 10436 1 1424
spec 92 1 1424
mp 92 10438 10439
intro 10440
imp 461 8251
all 10442
imp 10443 89
all 10444
imp 10445 89
imp 537 10446
imp 10436 10447
all 10448
= 7 0
imp 10450 89
all 10451
imp 10452 89
imp 10453 592
all 10454
imp 10455 89
all 10456
imp 10457 89
imp 97 10458
ind 10436
* 6 112
s 10461
* 10462 1
* 255 0
s 10464
= 10463 10465
imp 10466 89
all 10467
imp 10468 89
imp 10453 10469
all 10470
spec 10456 0 1424
spec 181 1 1424
imp 97 186
imp 377 10474
= 294 17
imp 10476 89
all 10477
imp 10478 89
imp 108 4678
imp 10479 10480
all 10481
spec 125 193 1424
spec 10482 0 10483
spec 10475 1 10484
mp 10453 10485 1424
mp 97 10486 2345
mp 180 10473 10487
intro 10488
dne 10489
intro 10490
gen 10491
mp 10471 10472 10492
intro 10493
intro 10494
mp 10459 10460 10495
spec 7441 5 7442
mp 102 10497 7444
mp 537 10498 1424
mp 204 1424 10499
= 7 295
imp 10501 89
all 10502
imp 10503 89
* 6935 17
s 10505
= 8261 10506
imp 10507 89
all 10508
imp 10509 89
imp 10504 10510
all 10511
imp 10512 89
all 10513
imp 10514 89
* 542 5
= 10516 8461
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
* 671 5
= 10523 8472
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 8242 10530
imp 8400 10531
imp 6933 10532
imp 1259 10533
imp 1549 6979
imp 358 10535
all 10536
* 821 5
s 8497
= 10538 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 537 10546
imp 2066 10547
imp 10537 10548
imp 1594 10549
all 10550
= 59 269
imp 10552 89
all 10553
imp 10554 89
imp 522 10555
imp 358 10556
all 10557
* 853 5
* 6206 1
s 10560
= 10559 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 537 10568
imp 533 10569
imp 10558 10570
imp 2075 10571
all 10572
all 10573
spec 558 112 1424
spec 10574 17 10575
spec 10551 17 10576
spec 10534 5 10577
mp 518 10578 1424
mp 529 10579 1424
spec 92 17 1424
mp 1477 10580 10581
mp 875 10582 1424
= 7 719
imp 10584 89
all 10585
imp 10586 89
* 8602 17
s 10588
= 8630 10589
imp 10590 89
all 10591
imp 10592 89
imp 10587 10593
all 10594
imp 10595 89
all 10596
imp 10597 89
= 7 923
imp 10599 89
all 10600
imp 10601 89
* 7191 1
* 7222 17
s 10604
= 10603 10605
imp 10606 89
all 10607
imp 10608 89
imp 10602 10609
all 10610
imp 10611 89
all 10612
imp 10613 89
* 127 10589
+ 10615 17
* 8602 10616
s 10617
= 8630 10618
imp 10619 89
all 10620
imp 10621 89
imp 10587 10622
all 10623
* 17 8461
+ 10625 1
spec 10612 10626 1424
* 853 1
= 10628 5
imp 10629 89
all 10630
imp 10631 89
s 8707
* 8310 10633
* 112 10633
+ 10635 5
* 6935 10636
s 10637
= 1 10618
* 8602 1
s 10640
* 127 10641
+ 10642 1
* 8602 10643
s 10644
* 8604 10641
= 10645 10646
* 7222 1
s 10648
* 5 10649
+ 10650 1
* 7222 10651
s 10652
* 7222 5
s 10654
* 10655 10649
= 10653 10656
all 10657
spec 569 6935 1424
spec 10658 112 10659
spec 10647 5 10660
refl 10638
law 10662
subst 10639 10638 10634 10661 10663
= 1 127
imp 10665 89
* 8604 10589
= 8630 10667
imp 10668 89
all 10669
imp 10670 89
* 7222 378
s 10672
= 10628 10673
imp 10674 89
all 10675
imp 10676 89
* 10673 5
= 10628 10678
imp 10679 89
all 10680
imp 10681 89
imp 10677 10682
= 8554 17
imp 10684 89
all 10685
imp 10686 89
= 8554 69
imp 10688 89
all 10689
imp 10690 89
imp 10687 10691
all 10692
* 193 249
s 10694
spec 435 10695 1424
spec 10693 8310 10696
spec 10683 10633 10697
= 7 378
imp 10699 89
all 10700
imp 10701 89
= 10603 10673
imp 10703 89
all 10704
imp 10705 89
imp 2208 10706
spec 10707 1 1424
spec 209 127 8194
spec 438 1 1424
spec 437 127 10710
mp 10587 10711 1424
mp 1329 10709 10712
mp 10666 10713 1424
mp 10702 10708 10714
mp 8634 10698 10715
mp 10671 1424 10716
intro 10717
* 7222 112
s 10719
* 10673 10720
= 10603 10721
imp 10722 89
all 10723
imp 10724 89
subst 2220 1 127 1424 2309
* 923 269
s 10727
* 10728 1
= 10729 5
imp 10730 89
all 10731
imp 10732 89
* 10633 8310
= 1 10667
* 8604 1
* 1 8604
= 10736 10737
spec 66 8310 1424
spec 10738 10633 10739
refl 10634
law 10741
subst 10735 10634 10734 10740 10742
* 6176 1
= 10744 10589
imp 10745 89
all 10746
imp 10747 89
= 10729 10720
imp 10749 89
all 10750
imp 10751 89
* 10720 5
= 10729 10753
imp 10754 89
all 10755
imp 10756 89
imp 10752 10757
* 1518 858
s 10759
* 10760 1
= 10761 17
imp 10762 89
all 10763
imp 10764 89
= 10761 69
imp 10766 89
all 10767
imp 10768 89
imp 10765 10769
all 10770
spec 435 6147 1424
spec 10771 10633 10772
spec 10758 8310 10773
* 6147 17
= 10775 10633
spec 10746 17 1424
mp 10776 10777 1424
intro 10778
mp 10748 10774 10779
subst 10733 10734 10634 10743 10780
subst 10725 127 1 10726 10781
mp 10671 1424 10782
intro 10783
mp 10666 10718 10784
intro 10785
dne 10786
subst 10632 10634 10638 10664 10787
intro 10788
gen 10789
mp 10624 10627 10790
intro 10791
mp 10614 1424 10792
intro 10793
gen 10794
mp 10519 1424 10795
intro 10796
dne 10797
mp 10598 1424 10798
intro 10799
gen 10800
mp 10522 10583 10801
intro 10802
dne 10803
mp 10515 1424 10804
intro 10805
gen 10806
mp 10434 10500 10807
intro 10808
dne 10809
intro 10810
intro 10811
gen 10812
mp 10449 10496 10813
mp 10437 10441 10814
intro 10815
intro 10816
gen 10817
gen 10818
mp 601 10430 10819
intro 10820
s 148
* 17 10822
+ 10823 5
* 112 10824
s 10825
= 10826 1
* 17 17
* 5 10828
* 1 10829
+ 5098 9525
+ 10830 10831
+ 51 10832
s 507
* 10834 10822
= 1 10835
= 10835 1
+ 51 9525
+ 51 5098
* 10838 10839
+ 51 9503
+ 51 1393
* 10841 10842
= 10843 1
+ 10830 9525
+ 10839 10845
* 5 9506
+ 10847 9503
+ 10842 10848
= 10849 1
+ 5098 10845
+ 51 10851
+ 1393 10848
+ 51 10853
= 10854 222
+ 10847 1
+ 1393 10856
+ 1393 1
+ 10847 10858
= 10857 10859
+ 5267 8
+ 5267 1
+ 5 10862
= 10861 10863
all 10864
spec 34 5098 1424
spec 10865 10830 10866
spec 10860 9525 10867
refl 10852
law 10869
subst 10855 10851 10832 10868 10870
+ 10842 1
+ 51 10858
= 10872 10873
+ 9047 1
= 10875 10336
all 10876
spec 23 51 1424
spec 10877 5098 10878
spec 10874 10845 10879
subst 10850 10852 10833 10871 10880
* 51 10839
* 9525 10839
+ 10882 10883
* 51 10842
* 9503 10842
+ 10885 10886
= 10887 1
+ 10839 10883
+ 10842 10886
= 10890 10872
= 10886 1
+ 9525 10830
+ 9503 1
+ 1 9503
= 10894 10895
spec 15 9525 1424
spec 10896 10830 10897
* 9525 5098
+ 9810 10899
* 9503 51
* 9503 1393
+ 10901 10902
= 10903 1
+ 9525 10899
+ 9503 10902
= 10906 10894
= 10902 1
* 1 10828
* 5 10909
* 5 9505
* 17 10911
= 10912 1
* 64 10828
spec 9819 10828 9820
* 59 10828
* 69 9505
* 1 9505
= 10917 10918
= 70 5098
spec 66 5 1424
spec 10920 1 10921
refl 10916
law 10923
subst 10919 59 64 10922 10924
= 1 10917
* 148 1
* 112 59
= 10927 10928
all 10929
spec 86 5 1424
spec 10930 1 10931
spec 84 10828 10932
subst 10926 10916 10910 10933 10924
subst 10913 10916 10914 10925 10934
subst 10913 10914 10830 10915 10935
* 17 5098
* 5 10937
* 112 1393
* 17 10939
= 10940 70
= 10939 1
* 5098 17
* 1393 1
* 5 424
= 10944 10945
spec 85 17 3720
spec 10946 17 10947
* 70 17
* 148 112
= 10950 1076
= 424 1076
spec 66 17 1424
spec 10952 1 10953
refl 10949
law 10955
subst 10951 70 5098 10954 10956
= 1 10950
spec 9749 1 9750
spec 10929 17 10959
subst 10958 10949 10937 10960 10956
subst 10942 10949 10943 10957 10961
subst 10942 10943 10909 10948 10962
refl 10938
law 10964
subst 10941 10937 10909 10963 10965
* 17 424
= 9837 10967
spec 10930 17 10931
spec 10968 5098 10969
subst 10908 10938 10910 10966 10970
subst 10908 10910 10830 10936 10971
refl 10905
law 10973
subst 10907 10899 10830 10972 10974
+ 1 10902
= 10903 10976
spec 53 9525 1424
refl 10900
law 10979
subst 10977 9810 9525 10978 10980
subst 10904 10905 10893 10975 10981
* 9503 222
+ 10901 9837
= 10983 10984
* 9527 8
* 9527 5
+ 10987 9746
= 10986 10988
all 10989
spec 74 9525 1424
spec 10990 51 10991
spec 10985 5098 10992
subst 10892 10900 10893 10982 10993
subst 10892 10893 10845 10898 10994
refl 10889
law 10996
subst 10891 10883 10845 10995 10997
+ 1 10886
= 10887 10999
= 10885 1
* 51 51
* 51 5098
+ 11002 11003
* 51 1393
+ 11002 11005
= 11006 1
+ 51 11003
+ 51 11005
= 11009 222
spec 56 5098 1424
refl 11008
law 11012
subst 11010 11003 5098 11011 11013
+ 1 11005
= 11006 11015
spec 56 51 1424
refl 11004
law 11018
subst 11016 11002 51 11017 11019
subst 11007 11008 10839 11014 11020
* 51 222
+ 11002 55
= 11022 11023
spec 10305 51 10306
spec 11024 5098 11025
subst 11001 11004 10839 11021 11026
refl 10884
law 11028
subst 11000 10882 10839 11027 11029
subst 10888 10889 10846 10998 11030
* 10841 1
+ 55 9837
= 11032 11033
spec 9051 9525 9052
spec 11034 10839 11035
subst 10844 10884 10846 11031 11036
subst 10844 10846 10833 10881 11037
* 10838 560
* 10841 10822
= 11040 11032
= 10822 1
+ 5098 51
+ 1 1393
= 10858 11044
spec 15 5098 1424
spec 11045 51 11046
s 5098
+ 1393 51
= 1 11049
= 11049 1
+ 5098 0
s 11052
+ 1393 0
s 11054
= 11055 193
add0 5098
law 11057
refl 11053
law 11059
subst 11056 11052 5098 11058 11060
addS 5098 0
law 11062
subst 11051 11053 11048 11061 11063
refl 11043
law 11065
subst 11050 11043 11048 11064 11066
= 10822 193
refl 560
law 11069
subst 11068 70 5098 10954 11070
subst 11042 11048 11043 11067 11071
subst 11042 11043 10839 11047 11072
refl 11039
law 11074
subst 11041 560 10839 11073 11075
* 1 10822
= 10835 11077
= 10834 1
+ 9525 51
spec 10896 51 10897
s 9525
+ 9503 51
= 1 11083
= 11083 1
+ 9525 0
s 11086
+ 9503 0
s 11088
= 11089 193
add0 9525
law 11091
refl 11087
law 11093
subst 11090 11086 9525 11092 11094
addS 9525 0
law 11096
subst 11085 11087 11082 11095 11097
refl 11080
law 11099
subst 11084 11080 11082 11098 11100
= 10834 193
spec 10952 5 10953
refl 565
law 11104
subst 11102 69 9525 11103 11105
subst 11079 11082 11080 11101 11106
subst 11079 11080 10838 11081 11107
refl 566
law 11109
subst 11078 565 10838 11108 11110
subst 10837 11039 10840 11076 11111
subst 10837 10840 10833 11038 11112
subst 10836 566 10833 11113 11110
+ 10832 51
+ 1393 9503
+ 10847 11116
+ 11117 51
= 11118 1
+ 51 10831
+ 10830 11120
+ 10847 222
+ 51 10856
= 11122 11123
* 17 9530
+ 11125 8
+ 11125 1
+ 5 11127
= 11126 11128
all 11129
spec 34 10830 1424
spec 11130 51 11131
spec 11124 10831 11132
+ 10831 51
+ 10830 11134
+ 11116 51
+ 10847 11136
= 11137 10856
= 11136 1
+ 5098 10838
+ 1393 222
= 11141 10873
spec 10865 51 10866
spec 11142 9525 11143
+ 5098 11080
+ 1393 11083
= 11146 10858
refl 11145
law 11148
subst 11147 11080 10838 11081 11149
+ 11116 1
+ 1393 10894
= 11151 11152
+ 5267 5
+ 11154 1
= 11155 10861
all 11156
spec 23 5098 1424
spec 11157 9525 11158
spec 11153 51 11159
subst 11139 11145 11140 11150 11160
subst 11139 11140 11120 11144 11161
refl 11135
law 11163
subst 11138 11134 11120 11162 11164
+ 11117 1
+ 10847 11151
= 11166 11167
+ 11125 5
+ 11169 1
= 11170 11126
all 11171
spec 23 10830 1424
spec 11172 10831 11173
spec 11168 51 11174
subst 11119 11135 11121 11165 11175
subst 11119 11121 10833 11133 11176
s 10832
= 1 11118
+ 10832 0
s 11180
+ 11117 0
s 11182
= 11183 193
add0 10832
law 11185
refl 11181
law 11187
subst 11184 11180 10832 11186 11188
addS 10832 0
law 11190
subst 11119 11181 11178 11189 11191
refl 11115
law 11193
subst 11179 11115 11178 11192 11194
= 10826 193
= 10825 1
* 1 9525
+ 11198 5
+ 1 11199
* 17 11200
* 5 9503
+ 11202 17
+ 5 11203
* 112 11204
= 11205 1
* 17 11199
+ 70 11207
* 112 11203
+ 148 11209
= 11210 1
+ 5098 11207
+ 1393 11209
= 11213 10858
= 11209 1
* 17 11198
+ 11216 69
* 112 11202
+ 11218 507
= 11219 1
+ 10830 69
+ 10847 507
= 11222 10856
refl 11221
law 11224
subst 11223 69 9525 11103 11225
+ 1 507
= 11219 11227
= 11218 1
* 17 9525
* 1 11230
* 5 10199
= 11232 59
= 10199 1
* 9525 17
spec 10968 17 10969
* 69 17
= 10205 1076
refl 11237
law 11239
subst 11238 69 9525 11103 11240
= 1 10205
* 507 1
* 112 70
= 11243 11244
spec 9749 5 9750
spec 11245 17 11246
subst 11242 11237 11230 11247 11240
subst 11234 11237 11235 11241 11248
subst 11234 11235 10829 11236 11249
refl 11231
law 11251
subst 11233 11230 10829 11250 11252
* 5098 9525
spec 10946 9525 10947
* 70 9525
* 148 9503
= 11257 9504
refl 11256
law 11259
subst 11258 70 5098 10954 11260
= 1 11257
spec 10929 9525 10959
subst 11262 11256 11216 11263 11260
subst 11229 11256 11254 11261 11264
subst 11229 11254 11231 11255 11265
subst 11229 11231 10830 11253 11266
refl 11217
law 11268
subst 11228 11216 10830 11267 11269
subst 11220 11221 10845 11226 11270
+ 11202 1
* 112 11272
+ 11218 424
= 11273 11274
spec 9719 11198 9720
spec 11275 5 11276
subst 11215 11217 10845 11271 11277
refl 11212
law 11279
subst 11214 11207 10845 11278 11280
+ 1 11209
= 11210 11282
refl 11208
law 11284
subst 11283 70 5098 10954 11285
subst 11211 11212 10851 11281 11286
spec 9719 1 9720
spec 8899 11199 11288
subst 11206 11208 10851 11287 11289
subst 11206 10851 10832 10868 11290
= 10825 424
= 10824 1
+ 11199 1
+ 11203 5
= 11295 1
+ 11198 13
+ 11202 8
+ 5 11272
= 11298 11299
* 17 9527
+ 11301 8
+ 11301 1
+ 5 11303
= 11302 11304
all 11305
spec 34 11198 1424
spec 11306 1 11307
spec 11300 5 11308
+ 11198 8
+ 11202 18
= 11311 11272
refl 11310
law 11313
subst 11312 8 13 9089 11314
+ 11203 1
+ 11202 25
= 11316 11317
+ 11301 5
+ 11319 1
= 11320 11302
all 11321
spec 23 11198 1424
spec 11322 5 11323
spec 11318 1 11324
subst 11296 11310 11297 11315 11325
subst 11296 11297 11200 11309 11326
= 10824 13
= 10823 1
* 5 10839
* 17 10842
= 11331 1
+ 5 11198
spec 8220 11198 8221
* 5 5098
+ 8883 11335
* 17 1393
+ 8886 11337
= 11338 1
+ 5 11335
+ 17 11337
= 11341 25
= 11337 1
* 64 17
spec 9819 17 9820
* 59 17
* 69 112
= 11347 1076
refl 11346
law 11349
subst 11348 59 64 10922 11350
= 1 11347
spec 84 17 10932
subst 11352 11346 11335 11353 11350
subst 11343 11346 11344 11351 11354
subst 11343 11344 11198 11345 11355
refl 11340
law 11357
subst 11342 11335 11198 11356 11358
+ 1 11337
= 11338 11360
refl 11336
law 11362
subst 11361 8883 5 3523 11363
subst 11339 11340 11333 11359 11364
spec 8915 5098 8916
subst 11332 11336 11333 11365 11366
subst 11332 11333 11199 11334 11367
= 10823 70
refl 561
law 11370
subst 11369 560 10839 11073 11371
subst 11329 11330 11199 11368 11372
refl 562
law 11374
subst 11328 561 11199 11373 11375
subst 11293 11294 11200 11327 11376
refl 563
law 11378
subst 11292 562 11200 11377 11379
subst 11197 11201 10832 11291 11380
refl 564
law 11382
subst 11196 563 10832 11381 11383
subst 10827 11178 11115 11195 11384
subst 10827 11115 10833 11177 11385
subst 10827 10833 566 11114 11386
gen 11387
gen 11388
gen 11389
mp 570 10821 11390
intro 11391
* 5518 5
* 6147 1
s 11394
= 11393 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
= 58 378
imp 11403 89
all 11404
spec 6932 193 1424
spec 414 1 1424
mp 414 11406 11407
imp 790 186
imp 6788 11409
spec 10482 17 10483
spec 11410 112 11411
+ 193 5
= 11413 17
spec 579 5 1424
+ 6 17
= 11416 1
+ 51 13
+ 168 5
= 1 11419
= 11419 1
+ 3789 5
= 11422 1
+ 51 18
= 11424 222
refl 10336
law 11426
subst 11425 8 13 9089 11427
+ 3789 1
+ 51 25
= 11429 11430
spec 10877 5 10878
spec 11431 1 11432
subst 11423 10336 11418 11428 11433
= 11419 13
= 168 1
+ 5 51
spec 8220 51 8221
= 1435 1
+ 5 0
s 11440
= 3823 193
add0 5
law 11443
refl 11441
law 11445
subst 11442 11440 5 11444 11446
addS 5 0
law 11448
subst 11439 11441 6 11447 11449
refl 11437
law 11451
subst 1807 11437 6 11450 11452
subst 11436 11437 9047 11438 11453
refl 7
law 11455
subst 11435 6 9047 11454 11456
subst 11421 10875 11418 11434 11457
subst 11420 7 11418 11458 11456
+ 222 5
spec 10877 1 10878
spec 10876 5 11461
= 11416 42
= 6 1
spec 15 1 1424
spec 14 51 11465
= 1 11437
= 11437 1
+ 1 0
s 11469
= 11441 193
add0 1
law 11472
refl 11470
law 11474
subst 11471 11469 1 11473 11475
addS 1 0
law 11477
subst 11468 11470 193 11476 11478
refl 1810
law 11480
subst 11467 1810 193 11479 11481
subst 11464 1810 222 11466 11482
refl 11413
law 11484
subst 11463 193 222 11483 11485
subst 11417 11460 11418 11462 11486
subst 11417 11418 7 11459 11487
subst 11417 7 17 1424 11488
mp 11414 11415 11489
intro 11490
mp 581 11412 11491
mp 1993 11492 1424
mp 8242 11408 11493
* 7073 5
s 10744
= 11495 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
* 5518 1
* 5517 5517
* 5517 11505
s 11506
= 11504 11507
imp 11508 89
all 11509
= 222 5517
imp 11511 89
all 11512
imp 11513 89
spec 505 538 1424
= 222 296
imp 11516 89
all 11517
imp 11518 89
imp 358 11519
imp 8408 11520
spec 422 168 1424
spec 11521 378 11522
mp 8404 11523 8439
mp 1594 11524 1424
mp 11514 11515 11525
* 719 269
s 11527
* 11528 5
s 10729
= 11529 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
* 295 17
* 295 7072
* 11538 11539
+ 11540 5
* 7073 11541
= 11542 11496
imp 11543 89
all 11544
imp 11545 89
* 293 5517
* 1857 11547
+ 11548 1
spec 11535 11549 1424
* 5518 11549
* 6147 11548
s 11552
= 11551 11553
spec 11544 11548 1424
= 11542 1
* 5518 11548
+ 11557 11504
* 7073 11540
+ 11559 11495
= 11560 1
+ 11557 11507
* 7072 7072
* 7072 11563
s 11564
+ 11559 11565
= 11566 1
* 670 11548
s 11568
+ 11557 11569
* 6085 11540
s 11571
+ 11559 11572
= 11573 1
+ 5518 670
* 11575 11548
s 11576
+ 7073 6085
* 11578 11540
s 11579
* 1 11540
s 11581
= 11580 11582
= 1 6176
= 6176 1
+ 293 168
* 11586 249
s 11587
+ 295 293
* 11589 676
s 11590
= 11591 1
+ 5517 670
s 11593
= 1 11578
+ 7073 1
+ 7072 1
s 11597
= 11596 11598
spec 11 5517 1424
spec 11599 670 11600
refl 11575
law 11602
subst 11595 11575 11594 11601 11603
= 11591 193
* 11589 1
+ 726 462
= 11606 11607
+ 719 5
* 11609 1
+ 7670 59
= 11610 11611
all 11612
spec 80 293 1424
spec 11613 168 11614
spec 11608 249 11615
refl 11588
law 11617
subst 11605 11587 11593 11616 11618
subst 11592 11594 11575 11604 11619
s 3613
= 6176 11621
+ 293 17
s 11623
= 1 11589
addS 293 17
law 11626
refl 11586
law 11628
subst 11625 11586 11624 11627 11629
= 719 193
+ 295 112
= 1 11632
refl 11623
law 11634
subst 11633 11623 127 1424 11635
refl 295
law 11637
subst 11631 127 11623 11636 11638
subst 9058 11624 11586 11630 11639
refl 6147
law 11641
subst 11622 295 11586 11640 11642
subst 11585 11588 11575 11620 11643
subst 11584 6147 11575 11644 11642
refl 11577
law 11646
subst 11583 11575 6147 11645 11647
+ 11557 11568
s 11649
+ 11559 11571
s 11651
= 11652 193
= 1 11579
* 11578 1
* 7073 1
* 6085 1
+ 11656 11657
= 11655 11658
+ 11528 5
* 11660 1
* 11528 1
+ 11662 59
= 11661 11663
all 11664
spec 80 5518 1424
spec 11665 670 11666
spec 11659 11548 11667
refl 11576
law 11669
subst 11654 11576 11649 11668 11670
refl 11650
law 11672
subst 11653 11649 11576 11671 11673
addS 11557 11568
law 11675
subst 11574 11650 11577 11674 11676
subst 11574 11577 11553 11648 11677
+ 11559 193
= 11566 11679
= 1 11571
= 11571 1
* 168 1857
* 249 11547
* 11683 11684
* 676 11539
* 1 11686
= 11687 11564
* 293 11538
= 1 11689
= 11689 1
* 168 5
* 293 11692
* 293 17
* 295 11694
= 11695 726
refl 11693
law 11697
subst 11696 11692 249 1424 11698
+ 11202 1393
+ 9525 11700
+ 5 11701
= 1 11695
= 11695 1
+ 5 9525
* 3791 11705
* 3843 9508
= 11707 1
+ 11705 11700
+ 9508 1
+ 17 10894
= 11710 11711
spec 8789 9525 8790
spec 11712 11700 11713
* 51 11705
* 112 11705
+ 11715 11716
* 51 9508
* 127 9508
+ 11718 11719
= 11720 1
+ 11705 11716
+ 9508 11719
= 11723 11710
= 11719 1
+ 1393 11202
+ 1 5267
= 10862 11727
spec 15 1393 1424
spec 11728 11202 11729
* 112 9525
+ 148 11731
* 127 9503
+ 146 11733
= 11734 1
+ 1393 11731
+ 5267 11733
= 11737 10862
= 11733 1
* 5 507
* 17 3447
= 11741 70
refl 11740
law 11743
subst 11742 507 9503 9906 11744
* 1393 17
* 5267 1
* 17 2968
= 11747 11748
spec 10930 112 10931
spec 11749 17 11750
* 148 17
* 146 112
= 11753 1076
refl 11752
law 11755
subst 11754 148 1393 10234 11756
= 1 11753
* 146 1
* 127 70
= 11759 11760
spec 3738 5 3739
spec 11761 17 11762
subst 11758 11752 11731 11763 11756
subst 11739 11752 11746 11757 11764
subst 11739 11746 11740 11751 11765
subst 11739 11740 11202 11745 11766
refl 11736
law 11768
subst 11738 11731 11202 11767 11769
+ 1 11733
= 11734 11771
refl 11732
law 11773
subst 11772 148 1393 10234 11774
subst 11735 11736 11726 11770 11775
* 127 25
+ 146 2968
= 11777 11778
* 378 8
+ 3734 2973
= 11780 11781
all 11782
spec 74 112 1424
spec 11783 5 11784
spec 11779 9525 11785
subst 11725 11732 11726 11776 11786
subst 11725 11726 11700 11730 11787
refl 11722
law 11789
subst 11724 11716 11700 11788 11790
+ 1 11719
= 11720 11792
= 11718 1
* 51 9525
+ 234 11795
+ 4567 10280
= 11797 1
+ 5 11795
+ 17 10280
= 11800 25
spec 56 9525 1424
refl 11799
law 11803
subst 11801 11795 9525 11802 11804
+ 1 10280
= 11797 11806
refl 11796
law 11808
subst 11807 234 5 10294 11809
subst 11798 11799 11705 11805 11810
spec 10301 9525 10307
subst 11794 11796 11705 11811 11812
refl 11717
law 11814
subst 11793 11715 11705 11813 11815
subst 11721 11722 11709 11791 11816
spec 10401 11705 10402
subst 11708 11717 11709 11817 11818
subst 11708 11709 11702 11714 11819
* 3791 11692
* 3843 11694
= 11822 10399
= 11694 1
* 3789 5
* 3791 17
= 11826 1
+ 234 69
+ 4567 507
= 11829 1
+ 5 69
+ 17 507
= 11832 25
refl 11831
law 11834
subst 11833 69 9525 11103 11835
= 11829 11227
refl 11828
law 11838
subst 11837 234 5 10294 11839
subst 11830 11831 11705 11836 11840
= 10381 10384
spec 9051 17 9052
spec 11842 5 11843
subst 11827 11828 11705 11841 11844
= 11694 5098
refl 11692
law 11847
subst 11846 168 3789 3833 11848
subst 11824 11825 11705 11845 11849
refl 11821
law 11851
subst 11823 11692 11705 11850 11852
* 1 11694
= 11695 11854
subst 11855 293 3791 9880 11698
subst 11704 11821 11706 11853 11856
subst 11704 11706 11702 11820 11857
subst 11703 11693 11702 11858 11698
+ 5 1393
* 3789 11860
+ 17 5267
* 3791 11862
= 11863 1
+ 9525 11202
+ 11860 11865
+ 9503 11301
+ 11862 11867
= 11868 1
+ 1393 11865
+ 5 11870
+ 5267 11867
+ 17 11872
= 11873 25
= 11872 1
+ 9525 11726
+ 5267 11301
+ 9503 11877
= 11878 10894
refl 11876
law 11880
subst 11879 11726 11700 11730 11881
+ 5267 10894
+ 9503 10862
= 11883 11884
+ 931 8
+ 931 1
+ 5 11887
= 11886 11888
all 11889
spec 34 1393 1424
spec 11890 9525 11891
spec 11885 11202 11892
subst 11875 11876 11701 11882 11893
refl 11871
law 11895
subst 11874 11870 11701 11894 11896
+ 11862 1
+ 17 10862
= 11898 11899
spec 8789 1393 8790
spec 11900 11865 11901
subst 11869 11871 11702 11897 11902
* 51 11860
* 17 11860
+ 11904 11905
* 51 11862
* 112 11862
+ 11907 11908
= 11909 1
+ 11860 11905
+ 11862 11908
= 11912 11898
= 11908 1
+ 69 11337
* 112 5267
+ 507 11916
= 11917 1
+ 9525 11337
+ 9503 11916
= 11920 10894
= 11916 1
* 9525 112
spec 10968 112 10969
* 507 127
= 11925 2885
refl 11347
law 11927
subst 11926 69 9525 11103 11928
= 1 11925
spec 11245 112 11246
subst 11930 11347 11337 11931 11928
subst 11922 11347 11923 11929 11932
subst 11922 11923 11202 11924 11933
refl 11919
law 11935
subst 11921 11337 11202 11934 11936
+ 1 11916
= 11917 11938
refl 11915
law 11940
subst 11939 69 9525 11103 11941
subst 11918 11919 11865 11937 11942
* 112 25
+ 507 424
= 11944 11945
spec 9719 5 9720
spec 11946 1393 11947
subst 11914 11915 11865 11943 11948
refl 11911
law 11950
subst 11913 11905 11865 11949 11951
+ 1 11908
= 11909 11953
= 11907 1
+ 234 11005
* 51 5267
+ 4567 11957
= 11958 1
+ 5 11005
+ 17 11957
= 11961 25
spec 56 1393 1424
refl 11960
law 11964
subst 11962 11005 1393 11963 11965
+ 1 11957
= 11958 11967
refl 11956
law 11969
subst 11968 234 5 10294 11970
subst 11959 11960 11860 11966 11971
spec 10301 1393 10307
subst 11955 11956 11860 11972 11973
refl 11906
law 11975
subst 11954 11904 11860 11974 11976
subst 11910 11911 11866 11952 11977
spec 11842 11860 11843
subst 11864 11906 11866 11978 11979
subst 11864 11866 11702 11903 11980
* 3789 1857
* 3791 11538
= 11983 10381
= 11538 1
* 3791 5
* 3843 17
= 11987 1
+ 234 148
+ 4567 146
= 11990 1
+ 5 148
+ 17 146
= 11993 25
refl 11992
law 11995
subst 11994 148 1393 10234 11996
+ 1 146
= 11990 11998
refl 11989
law 12000
subst 11999 234 5 10294 12001
subst 11991 11992 11860 11997 12002
spec 10401 5 10402
subst 11988 11989 11860 12003 12004
= 11538 5098
refl 1857
law 12007
subst 12006 293 3791 9880 12008
subst 11985 11986 11860 12005 12009
refl 11982
law 12011
subst 11984 1857 11860 12010 12012
* 1 11538
= 11689 12014
refl 11683
law 12016
subst 12015 168 3789 3833 12017
subst 11691 11982 11861 12013 12018
subst 11691 11861 11702 11981 12019
subst 11691 11702 11693 11859 12020
subst 11691 11693 5517 11699 12021
subst 11690 11683 5517 12022 12017
* 7072 1
= 12024 11564
= 1 11686
= 11686 1
* 249 293
* 12028 5517
* 676 295
* 12030 7072
* 1 7072
= 12031 12032
* 676 1
= 12034 3613
spec 66 249 1424
spec 12035 293 12036
refl 12029
law 12038
subst 12033 12028 5517 12037 12039
= 1 12031
* 12030 1
* 676 726
= 12042 12043
* 269 5
* 12045 1
* 269 59
= 12046 12047
all 12048
spec 86 249 1424
spec 12049 293 12050
spec 12044 5517 12051
subst 12041 12029 11684 12052 12039
subst 12027 12029 11505 12040 12053
refl 11684
law 12055
subst 12026 11684 11505 12054 12056
refl 11506
law 12058
subst 12025 11505 11684 12057 12059
subst 11688 5517 11683 12023 12060
* 11538 1
* 6085 12062
* 11689 12034
= 12063 12064
* 6131 59
* 269 1
* 296 12067
= 12066 12068
all 12069
* 4481 59
* 1049 70
= 12071 12072
all 12073
all 12074
spec 513 168 1424
spec 12075 249 12076
spec 12070 1857 12077
spec 12065 11547 12078
subst 11682 11685 11506 12061 12079
refl 11568
law 12081
subst 11681 11568 11506 12080 12082
refl 11562
law 12084
subst 11680 11506 11568 12083 12085
subst 11567 11570 11553 11678 12086
+ 11559 1
= 11560 12088
refl 11558
law 12090
subst 12089 11504 11507 1424 12091
subst 11561 11562 11553 12087 12092
+ 11540 1
* 7073 12094
+ 11559 11656
= 12095 12096
* 11528 8
+ 11529 11662
= 12098 12099
all 12100
spec 74 5518 1424
spec 12101 11548 12102
spec 12097 1 12103
subst 11556 11558 11553 12093 12104
mp 11554 11555 12105
intro 12106
mp 11546 11550 12107
intro 12108
mp 11537 1424 12109
intro 12110
gen 12111
mp 11510 11526 12112
intro 12113
dne 12114
mp 11503 1424 12115
intro 12116
gen 12117
mp 11405 11494 12118
intro 12119
dne 12120
mp 11402 1424 12121
intro 12122
gen 12123
mp 536 1424 12124
intro 12125
dne 12126
intro 12127
intro 12128
intro 12129
intro 12130
gen 12131
gen 12132
gen 12133
gen 12134
mp 559 11392 12135
intro 12136
* 3447 69
= 12138 1
* 112 83
* 112 69
* 127 12141
= 12142 1
* 112 9818
* 146 148
= 1 12145
spec 11761 70 11762
refl 509
law 12148
subst 12146 509 12144 12147 12149
= 12142 2968
= 12141 1
* 17 148
= 1 12153
= 12153 1
= 12153 70
refl 9818
law 12157
subst 12156 70 5098 10954 12158
subst 12155 11335 11198 11356 12159
subst 12154 9818 11198 12160 12158
* 17 64
= 11731 1
* 1 69
= 11740 59
refl 12164
law 12166
subst 12165 69 9525 11103 12167
* 5098 5
spec 10946 5 10947
* 70 5
= 11752 5098
refl 12171
law 12173
subst 12172 70 5098 10954 12174
= 1 11752
spec 10929 5 10959
subst 12176 12171 12162 12177 12174
subst 12163 12171 12169 12175 12178
subst 12163 12169 12164 12170 12179
subst 12163 12164 11198 12168 12180
= 12141 424
refl 83
law 12183
subst 12182 59 64 10922 12184
subst 12152 12162 11198 12181 12185
subst 12152 11198 9818 12161 12186
refl 12140
law 12188
subst 12151 83 9818 12187 12189
subst 12143 12144 509 12150 12190
spec 10214 59 10215
subst 12139 12140 509 12191 12192
gen 12193
gen 12194
gen 12195
gen 12196
mp 514 12137 12197
intro 12198
spec 496 1 1424
mp 358 12200 1424
* 168 1
* 17 10828
s 12203
= 12202 12204
imp 12205 89
all 12206
imp 12207 89
s 59
* 6 12209
= 12210 500
spec 12206 12209 1424
s 64
* 193 12213
* 1 1
* 1 12215
s 12216
= 12214 12217
subst 2922 5 193 1424 2930
* 6 5
s 12220
* 5764 12221
= 12222 1
+ 12215 12216
+ 12215 12224
+ 12215 12225
+ 1 12226
+ 1 12227
+ 1 12228
+ 51 12229
+ 51 12230
* 193 193
* 193 12232
s 12233
* 6 6
* 6 12235
s 12236
= 1 12237
= 12237 1
+ 12230 51
+ 498 499
+ 498 12241
+ 498 12242
+ 5 12243
+ 5 12244
+ 5 12245
+ 51 12246
+ 12247 51
= 12248 1
+ 12229 51
+ 51 12250
+ 12246 51
+ 51 12252
= 12253 222
= 12252 1
+ 51 12228
+ 1 12256
spec 10337 12228 10339
+ 12228 51
+ 1 12259
+ 12245 51
+ 5 12261
= 12262 8
= 12261 1
+ 51 12227
+ 1 12265
spec 10337 12227 10339
+ 12227 51
+ 1 12268
+ 12244 51
+ 5 12270
= 12271 8
= 12270 1
+ 51 12226
+ 1 12274
spec 10337 12226 10339
+ 12226 51
+ 1 12277
+ 12243 51
+ 5 12279
= 12280 8
= 12279 1
+ 51 12225
+ 12215 12283
+ 498 222
+ 498 1
+ 51 12286
= 12285 12287
+ 10828 8
+ 10828 1
+ 5 12290
= 12289 12291
all 12292
spec 34 12215 1424
spec 12293 51 12294
spec 12288 12225 12295
+ 12225 51
+ 12215 12297
+ 12242 51
+ 498 12299
= 12300 12286
= 12299 1
+ 51 12224
+ 12215 12303
spec 12288 12224 12295
+ 12224 51
+ 12215 12306
+ 12241 51
+ 498 12308
= 12309 12286
= 12308 1
+ 51 12216
+ 12215 12312
spec 12288 12216 12295
+ 12216 51
+ 12215 12315
+ 499 51
+ 498 12317
= 12318 12286
+ 499 1
+ 1 499
= 12320 12321
spec 15 12216 1424
spec 12322 51 12323
refl 12316
law 12325
subst 12319 12315 12312 12324 12326
+ 12241 1
+ 498 12320
= 12328 12329
+ 10828 5
+ 12331 1
= 12332 12289
all 12333
spec 23 12215 1424
spec 12334 12216 12335
spec 12330 51 12336
subst 12311 12316 12313 12327 12337
subst 12311 12313 12303 12314 12338
refl 12307
law 12340
subst 12310 12306 12303 12339 12341
+ 12242 1
+ 498 12328
= 12343 12344
spec 12334 12224 12335
spec 12345 51 12346
subst 12302 12307 12304 12342 12347
subst 12302 12304 12283 12305 12348
refl 12298
law 12350
subst 12301 12297 12283 12349 12351
+ 12243 1
+ 498 12343
= 12353 12354
spec 12334 12225 12335
spec 12355 51 12356
subst 12282 12298 12284 12352 12357
subst 12282 12284 12274 12296 12358
refl 12278
law 12360
subst 12281 12277 12274 12359 12361
+ 12244 1
+ 5 12353
= 12363 12364
spec 22 12226 8832
spec 12365 51 12366
subst 12273 12278 12275 12362 12367
subst 12273 12275 12265 12276 12368
refl 12269
law 12370
subst 12272 12268 12265 12369 12371
+ 12245 1
+ 5 12363
= 12373 12374
spec 22 12227 8832
spec 12375 51 12376
subst 12264 12269 12266 12372 12377
subst 12264 12266 12256 12267 12378
refl 12260
law 12380
subst 12263 12259 12256 12379 12381
+ 12246 1
+ 5 12373
= 12383 12384
spec 22 12228 8832
spec 12385 51 12386
subst 12255 12260 12257 12382 12387
subst 12255 12257 12230 12258 12388
refl 12251
law 12390
subst 12254 12250 12230 12389 12391
+ 12247 1
+ 51 12383
= 12393 12394
spec 10877 12229 10878
spec 12395 51 12396
subst 12249 12251 12231 12392 12397
s 12230
= 1 12248
+ 12230 0
s 12401
+ 12247 0
s 12403
= 12404 193
add0 12230
law 12406
refl 12402
law 12408
subst 12405 12401 12230 12407 12409
addS 12230 0
law 12411
subst 12249 12402 12399 12410 12412
refl 12240
law 12414
subst 12400 12240 12399 12413 12415
= 12237 193
= 12236 1
+ 1 12215
+ 1 12419
+ 51 12420
* 222 12421
+ 5 498
+ 5 12423
+ 51 12424
* 9047 12425
= 12426 1
+ 1 12225
+ 12421 12428
+ 5 12242
+ 12425 12430
= 12431 1
+ 12420 12428
+ 51 12433
+ 12424 12430
+ 51 12435
= 12436 222
= 12435 1
+ 12419 12428
+ 1 12439
+ 12423 12430
+ 5 12441
= 12442 8
= 12441 1
+ 12215 12428
+ 1 12445
+ 498 12430
+ 5 12447
= 12448 8
+ 498 8
+ 5 12286
= 12450 12451
spec 12293 1 12294
spec 12452 12225 12453
refl 12446
law 12455
subst 12449 12445 12227 12454 12456
+ 12423 1
= 12458 12451
spec 22 12215 8832
spec 12459 12428 12460
subst 12444 12446 12228 12457 12461
refl 12440
law 12463
subst 12443 12439 12228 12462 12464
+ 12424 1
+ 5 12458
= 12466 12467
spec 22 12419 8832
spec 12468 12428 12469
subst 12438 12440 12229 12465 12470
refl 12434
law 12472
subst 12437 12433 12229 12471 12473
+ 12425 1
+ 51 12466
= 12475 12476
spec 10877 12420 10878
spec 12477 12428 12478
subst 12432 12434 12230 12474 12479
* 51 12421
* 1 12421
+ 12481 12482
* 51 12425
* 5 12425
+ 12484 12485
= 12486 1
+ 12421 12482
+ 12425 12485
= 12489 12475
= 12485 1
* 1 12420
+ 52 12492
* 5 12424
+ 8883 12494
= 12495 1
+ 1 12492
+ 5 12494
= 12498 8
= 12494 1
* 1 12419
+ 12215 12501
* 5 12423
+ 498 12503
= 12504 12286
* 5 8
+ 498 59
= 12506 12507
spec 73 1 8936
spec 12508 12215 12509
refl 12502
law 12511
subst 12505 12501 12224 12510 12512
spec 12508 12419 12509
subst 12500 12502 12225 12513 12514
refl 12497
law 12516
subst 12499 12492 12225 12515 12517
+ 1 12494
= 12495 12519
refl 12493
law 12521
subst 12520 52 1 8944 12522
subst 12496 12497 12428 12518 12523
spec 8951 12420 8952
subst 12491 12493 12428 12524 12525
refl 12488
law 12527
subst 12490 12482 12428 12526 12528
+ 1 12485
= 12486 12530
= 12484 1
* 51 12420
+ 11002 12533
* 51 12424
+ 11002 12535
= 12536 1
+ 51 12533
+ 51 12535
= 12539 222
= 12535 1
* 51 12419
+ 55 12542
* 51 12423
+ 234 12544
= 12545 1
+ 1 12542
+ 5 12544
= 12548 8
= 12544 1
* 51 12215
+ 55 12551
* 51 498
+ 234 12553
= 12554 1
+ 1 12551
+ 5 12553
= 12557 8
spec 56 12215 1424
refl 12556
law 12560
subst 12558 12551 12215 12559 12561
+ 1 12553
= 12554 12563
refl 12552
law 12565
subst 12564 55 1 9433 12566
subst 12555 12556 12419 12562 12567
spec 10305 1 10306
spec 10304 12215 12569
subst 12550 12552 12419 12568 12570
refl 12547
law 12572
subst 12549 12542 12419 12571 12573
+ 1 12544
= 12545 12575
refl 12543
law 12577
subst 12576 55 1 9433 12578
subst 12546 12547 12420 12574 12579
spec 10304 12419 12569
subst 12541 12543 12420 12580 12581
refl 12538
law 12583
subst 12540 12533 12420 12582 12584
+ 1 12535
= 12536 12586
refl 12534
law 12588
subst 12587 11002 51 11017 12589
subst 12537 12538 12421 12585 12590
spec 11024 12420 11025
subst 12532 12534 12421 12591 12592
refl 12483
law 12594
subst 12531 12481 12421 12593 12595
subst 12487 12488 12429 12529 12596
spec 9051 1 9052
spec 9050 12421 12598
subst 12427 12483 12429 12597 12599
subst 12427 12429 12230 12480 12600
* 222 12232
* 9047 12235
= 12603 9048
= 12235 1
* 222 222
* 9047 9047
= 12607 1
+ 222 12419
spec 10876 12419 11461
* 1 222
+ 11022 12611
* 51 9047
* 5 9047
+ 12613 12614
= 12615 1
+ 222 12611
+ 9047 12614
= 12618 10875
= 12614 1
+ 52 12215
+ 8883 498
+ 1 498
= 12622 12623
refl 12621
law 12625
subst 12624 52 1 8944 12626
spec 8951 1 8952
subst 12620 12621 12419 12627 12628
refl 12617
law 12630
subst 12619 12611 12419 12629 12631
+ 1 12614
= 12615 12633
= 12613 1
+ 11002 234
= 12636 1
+ 51 55
+ 51 234
= 12639 222
refl 12638
law 12641
subst 12640 55 1 9433 12642
+ 1 234
= 12636 12644
refl 11023
law 12646
subst 12645 11002 51 11017 12647
subst 12637 12638 222 12643 12648
spec 11024 1 11025
subst 12635 11023 222 12649 12650
refl 12612
law 12652
subst 12634 11022 222 12651 12653
subst 12616 12617 12609 12632 12654
spec 9050 222 12598
subst 12608 12612 12609 12655 12656
subst 12608 12609 12421 12610 12657
* 222 193
* 9047 6
= 12660 9048
refl 12659
law 12662
subst 12661 193 222 11483 12663
* 1 6
= 12235 12665
refl 12232
law 12667
subst 12666 193 222 11483 12668
subst 12605 12659 12606 12664 12669
subst 12605 12606 12421 12658 12670
refl 12602
law 12672
subst 12604 12232 12421 12671 12673
* 1 12235
= 12236 12675
refl 12233
law 12677
subst 12676 193 222 11483 12678
subst 12418 12602 12422 12674 12679
subst 12418 12422 12230 12601 12680
refl 12234
law 12682
subst 12417 12233 12230 12681 12683
subst 12239 12399 12240 12416 12684
subst 12239 12240 12231 12398 12685
subst 12238 12234 12231 12686 12683
+ 51 222
+ 51 12419
* 12688 12689
+ 51 9047
+ 51 12423
* 12691 12692
= 12693 1
+ 1 12428
+ 51 12695
+ 12689 12696
+ 5 12430
+ 51 12698
+ 12692 12699
= 12700 1
+ 12419 12696
+ 51 12702
+ 12423 12699
+ 51 12704
= 12705 222
= 12704 1
+ 12215 12696
+ 1 12708
+ 498 12699
+ 5 12710
= 12711 8
= 12710 1
+ 12215 12695
+ 51 12714
+ 498 12698
+ 51 12716
= 12717 222
= 12716 1
spec 12452 12428 12453
subst 12719 12446 12228 12457 12720
refl 12715
law 12722
subst 12718 12714 12228 12721 12723
spec 12288 12695 12295
subst 12713 12715 12256 12724 12725
refl 12709
law 12727
subst 12712 12708 12256 12726 12728
spec 12459 12696 12460
subst 12707 12709 12257 12729 12730
subst 12707 12257 12230 12258 12731
refl 12703
law 12733
subst 12706 12702 12230 12732 12734
+ 12692 1
+ 51 12458
= 12736 12737
spec 10877 12419 10878
spec 12738 12696 12739
subst 12701 12703 12231 12735 12740
* 51 12689
* 222 12689
+ 12742 12743
* 51 12692
* 9047 12692
+ 12745 12746
= 12747 1
+ 12689 12743
+ 12692 12746
= 12750 12736
= 12746 1
+ 1 12224
+ 12689 12753
+ 5 12241
+ 12692 12755
= 12756 1
+ 12419 12753
+ 51 12758
+ 12423 12755
+ 51 12760
= 12761 222
= 12760 1
+ 12215 12753
+ 1 12764
+ 498 12755
+ 5 12766
= 12767 8
spec 12452 12224 12453
refl 12765
law 12770
subst 12768 12764 12428 12769 12771
spec 12459 12753 12460
subst 12763 12765 12695 12772 12773
refl 12759
law 12775
subst 12762 12758 12695 12774 12776
spec 12738 12753 12739
subst 12757 12759 12696 12777 12778
* 1 12689
+ 12742 12780
* 5 12692
+ 12745 12782
= 12783 1
+ 12689 12780
+ 12692 12782
= 12786 12736
= 12782 1
+ 52 12501
+ 8883 12503
= 12790 1
+ 1 12501
+ 5 12503
= 12793 8
refl 12792
law 12795
subst 12794 12501 12224 12510 12796
+ 1 12503
= 12790 12798
refl 12789
law 12800
subst 12799 52 1 8944 12801
subst 12791 12792 12753 12797 12802
spec 8951 12419 8952
subst 12788 12789 12753 12803 12804
refl 12785
law 12806
subst 12787 12780 12753 12805 12807
+ 1 12782
= 12783 12809
= 12745 1
+ 11002 12542
+ 11002 12544
= 12813 1
+ 51 12542
+ 51 12544
= 12816 222
refl 12815
law 12818
subst 12817 12542 12419 12571 12819
= 12813 12575
refl 12812
law 12822
subst 12821 11002 51 11017 12823
subst 12814 12815 12689 12820 12824
spec 11024 12419 11025
subst 12811 12812 12689 12825 12826
refl 12781
law 12828
subst 12810 12742 12689 12827 12829
subst 12784 12785 12754 12808 12830
spec 9050 12689 12598
subst 12752 12781 12754 12831 12832
subst 12752 12754 12696 12779 12833
refl 12749
law 12835
subst 12751 12743 12696 12834 12836
+ 1 12746
= 12747 12838
refl 12744
law 12840
subst 12839 12742 12689 12827 12841
subst 12748 12749 12697 12837 12842
* 12691 1
+ 55 9048
= 12844 12845
spec 9051 222 9052
spec 12846 12689 12847
subst 12694 12744 12697 12843 12848
subst 12694 12697 12231 12741 12849
* 193 1
s 12851
* 12688 12852
* 12691 12221
= 12854 12844
= 12221 1
+ 12419 51
+ 12423 51
= 12858 1
+ 51 12215
+ 1 12860
spec 10337 12215 10339
+ 12215 51
+ 1 12863
+ 498 51
+ 5 12865
= 12866 8
= 12286 12623
spec 15 12215 1424
spec 12868 51 12869
refl 12864
law 12871
subst 12867 12863 12860 12870 12872
spec 12459 51 12460
subst 12859 12864 12861 12873 12874
subst 12859 12861 12689 12862 12875
s 12419
= 1 12858
+ 12419 0
s 12879
+ 12423 0
s 12881
= 12882 193
add0 12419
law 12884
refl 12880
law 12886
subst 12883 12879 12419 12885 12887
addS 12419 0
law 12889
subst 12859 12880 12877 12888 12890
refl 12857
law 12892
subst 12878 12857 12877 12891 12893
= 12221 193
= 12220 1
* 222 1
* 9047 5
= 12898 1
+ 55 12215
+ 234 498
= 12901 12623
refl 12900
law 12903
subst 12902 55 1 9433 12904
spec 9050 1 12598
subst 12899 12900 12419 12905 12906
= 12220 64
refl 12851
law 12909
subst 12908 193 222 11483 12910
subst 12896 12897 12419 12907 12911
refl 12852
law 12913
subst 12895 12851 12419 12912 12914
subst 12856 12877 12857 12894 12915
subst 12856 12857 12689 12876 12916
refl 12853
law 12918
subst 12855 12852 12689 12917 12919
* 1 12221
= 12222 12921
s 193
= 5764 1
+ 222 51
+ 9047 51
= 12926 1
+ 51 1810
+ 51 11437
= 12929 222
refl 12928
law 12931
subst 12930 1810 222 11466 12932
spec 10876 51 11461
subst 12927 12928 12688 12933 12934
s 222
= 1 12926
+ 222 0
s 12938
+ 9047 0
s 12940
= 12941 193
add0 222
law 12943
refl 12939
law 12945
subst 12942 12938 222 12944 12946
addS 222 0
law 12948
subst 12927 12939 12936 12947 12949
refl 12925
law 12951
subst 12937 12925 12936 12950 12952
= 5764 193
refl 12923
law 12955
subst 12954 193 222 11483 12956
subst 12924 12936 12925 12953 12957
subst 12924 12925 12688 12935 12958
* 12923 12852
refl 12960
law 12961
subst 12922 12923 12688 12959 12962
subst 12223 12853 12690 12920 12963
subst 12223 12690 12231 12850 12964
subst 12223 12231 12234 12687 12965
subst 12218 193 5 12219 12966
mp 12211 12212 12967
intro 12968
mp 12208 1424 12969
intro 12970
gen 12971
mp 196 12201 12972
intro 12973
dne 12974
intro 12975
gen 12976
mp 506 12199 12977
intro 12978
spec 198 1 1424
mp 358 2783 1424
mp 1778 12981 2793
intro 12982
mp 192 12980 12983
intro 12984
gen 12985
mp 497 12979 12986
intro 12987
imp 484 89
all 12989
= 7462 17
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 771 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
* 193 5
spec 474 13001 1424
spec 13000 17 13002
imp 779 89
all 13004
imp 13005 89
spec 13004 1 1424
imp 7469 779
* 539 1
+ 13009 5
= 13010 249
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 5232 13015
imp 13016 89
imp 13017 5241
all 13018
= 477 676
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 259 13024
imp 13025 89
= 676 261
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 259 13031
imp 13032 89
imp 13026 13033
all 13034
all 13035
spec 488 112 1424
spec 13036 17 13037
spec 13019 5 13038
spec 13008 1 13039
mp 484 13040 1424
mp 268 13007 13041
intro 13042
mp 13006 1424 13043
intro 13044
gen 13045
mp 12990 13003 13046
intro 13047
dne 13048
gen 13049
gen 13050
gen 13051
mp 495 12988 13052
intro 13053
mp 483 1424 7608
intro 13055
dne 13056
mp 259 1424 13057
mp 481 1424 1424
intro 13059
intro 13060
mp 483 1424 13061
intro 13062
dne 13063
spec 622 1 1424
= 378 1
= 1 7621
subst 13067 477 127 1424 7632
subst 13066 477 261 7633 13068
mp 262 13065 13069
intro 13070
mp 624 1424 13071
intro 13072
gen 13073
mp 480 13064 13074
intro 13075
dne 13076
mp 265 13058 13077
intro 13078
intro 13079
gen 13080
gen 13081
gen 13082
gen 13083
mp 489 13054 13084
intro 13085
= 463 168
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 461 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 473 13096
all 13097
= 7 168
imp 13099 89
all 13100
imp 13101 89
+ 12202 5
= 13103 0
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
ind 473
+ 58 0
= 13115 0
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 414 13120
imp 13121 89
spec 13111 0 1424
mp 414 1424 11407
* 193 0
+ 13125 0
= 13126 0
spec 13117 0 1424
* 6 0
+ 13129 0
= 13130 1
mul0 193
law 13132
add0 13125
law 13134
subst 13131 13125 0 13133 13135
mp 13127 13128 13136
intro 13137
mp 13119 13124 13138
intro 13139
mp 13122 13123 13140
intro 13141
mp 13113 13114 13142
+ 726 5
= 13144 293
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 10504 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
mp 467 1424 1424
intro 13155
intro 13156
mp 469 1424 13157
intro 13158
dne 13159
+ 7670 5
= 13161 295
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 10587 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
= 6 293
imp 13172 89
= 5456 295
imp 13174 89
all 13175
imp 13176 89
+ 726 168
= 13178 293
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13177 13183
imp 13184 89
spec 13169 6 1424
imp 11436 89
= 5461 5
imp 13188 89
all 13189
imp 13190 89
imp 13187 13191
imp 4678 13192
spec 210 6 1424
spec 13193 293 13194
mp 6804 13195 1424
mp 13173 13196 1424
mp 13177 1424 13197
+ 462 6
= 13199 168
spec 13180 1 1424
+ 296 168
= 13202 1
s 463
s 7654
= 13205 193
refl 13204
law 13207
subst 13206 463 17 1424 13208
addS 462 5
law 13210
subst 13203 13204 168 13209 13211
mp 13200 13201 13212
intro 13213
mp 13182 13198 13214
intro 13215
mp 13185 13186 13216
intro 13217
mp 13171 1424 13218
intro 13219
+ 726 0
= 13221 293
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 8408 13226
imp 13227 89
spec 13169 0 1424
spec 414 112 1424
mp 8408 1424 13230
* 293 193
+ 13232 0
= 13233 168
spec 13223 193 1424
+ 8097 0
= 13236 1
+ 462 293
= 7938 1
+ 64 1
+ 64 168
= 13240 13241
= 1 295
= 1 168
refl 6
law 13245
subst 13244 6 293 1424 13246
refl 293
law 13248
subst 13243 293 6 13247 13249
+ 58 6
refl 13251
law 13252
subst 13242 6 293 13250 13253
subst 13239 13199 168 13212 13254
mulS 293 1
law 13256
add0 13232
law 13258
subst 13237 13232 13238 13257 13259
subst 13237 13238 168 13255 13260
mp 13234 13235 13261
intro 13262
mp 13225 13231 13263
intro 13264
mp 13228 13229 13265
intro 13266
mp 13171 1424 13267
intro 13268
mp 13173 13220 13269
intro 13270
dne 13271
mp 13171 1424 13272
intro 13273
gen 13274
mp 466 13160 13275
intro 13276
dne 13277
intro 13278
mp 469 1424 7828
intro 13280
dne 13281
mp 461 13279 13282
mp 13154 1424 13283
intro 13284
gen 13285
mp 472 1424 13286
intro 13287
dne 13288
intro 13289
gen 13290
mp 13098 13143 13291
gen 13292
mp 475 13086 13293
intro 13294
= 8 293
imp 13296 89
all 13297
imp 13298 89
imp 13299 443
imp 358 13300
all 13301
imp 13302 447
imp 13303 89
imp 13304 89
imp 358 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 455 13310
all 13311
imp 1365 443
imp 358 13313
all 13314
imp 13315 200
imp 13316 89
imp 13317 89
imp 358 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
ind 455
= 59 168
imp 13325 89
all 13326
imp 13327 89
imp 1365 13328
imp 358 13329
all 13330
imp 102 89
imp 13331 13332
imp 13333 89
imp 13334 89
imp 414 13335
imp 13336 89
spec 13321 193 1424
spec 181 0 1424
spec 2568 1 2569
spec 2567 0 13340
mp 358 13341 1424
mp 1365 13342 1424
mp 1392 13339 13343
intro 13344
dne 13345
intro 13346
intro 13347
gen 13348
mp 13331 1424 13349
mp 102 13350 7444
intro 13351
mp 13334 13124 13352
intro 13353
mp 13337 13338 13354
intro 13355
mp 13323 13324 13356
= 8 295
imp 13358 89
all 13359
imp 13360 89
imp 13361 443
imp 358 13362
all 13363
imp 790 89
imp 13364 13365
imp 13366 89
imp 13367 89
imp 358 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
* 5 168
= 222 13374
imp 13375 89
all 13376
imp 13377 89
* 17 293
= 59 13379
imp 13380 89
all 13381
imp 13382 89
imp 13299 13383
imp 358 13384
all 13385
= 113 13374
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13386 13391
imp 13392 89
imp 13393 89
imp 13378 13394
imp 13395 89
spec 13371 12665 1424
= 222 168
imp 13398 89
all 13399
imp 13400 89
spec 421 6 2932
mp 358 13402 1424
spec 414 5 1424
mp 13401 13403 13404
mp 13378 1424 13405
imp 13244 89
= 70 112
imp 13408 89
all 13409
imp 13410 89
= 70 148
imp 13412 89
all 13413
imp 13414 89
imp 13411 13415
spec 435 1 1424
spec 434 5 13417
spec 13416 168 13418
imp 522 574
imp 358 13420
spec 13421 1 1424
mp 358 13422 1424
spec 437 17 10710
spec 209 168 8194
mp 13299 13425 1424
mp 13407 13426 1424
mp 461 13424 13427
mp 326 13423 13428
mp 443 13419 13429
mp 13383 1424 13430
intro 13431
= 64 13374
spec 13381 5 1424
= 5098 13379
subst 2220 1 168 1424 2309
* 1 293
= 462 13437
spec 66 168 1424
spec 13438 5 13439
subst 13435 168 1 13436 13440
mp 13433 13434 13441
intro 13442
mp 13383 1424 13443
intro 13444
mp 13407 13432 13445
intro 13446
dne 13447
intro 13448
intro 13449
gen 13450
mp 13386 1424 13451
= 8 13374
imp 13453 89
all 13454
imp 13455 89
spec 6598 1 6599
spec 2369 12665 13457
mp 121 13458 1424
spec 364 1 1424
spec 363 6 13460
mp 13401 13461 13404
mp 13456 13459 13462
mp 13390 13452 13463
intro 13464
mp 13393 13406 13465
intro 13466
mp 13396 13397 13467
intro 13468
intro 13469
mp 121 1424 1424
intro 13471
intro 13472
mp 448 1424 13473
intro 13474
dne 13475
mp 121 13470 13476
intro 13477
mp 446 1424 1424
intro 13479
intro 13480
mp 448 1424 13481
intro 13482
dne 13483
mp 446 13478 13484
intro 13485
mp 449 1424 1424
intro 13487
intro 13488
mp 451 1424 13489
intro 13490
dne 13491
mp 449 13486 13492
intro 13493
mp 451 1424 6766
intro 13495
dne 13496
mp 358 13494 13497
intro 13498
mp 452 13499 1424
mp 13373 1424 13500
intro 13501
gen 13502
mp 454 1424 13503
intro 13504
dne 13505
intro 13506
gen 13507
mp 13312 13357 13508
gen 13509
mp 457 13295 13510
intro 13511
+ 1435 1
= 13513 11437
imp 13514 89
all 13515
imp 13516 89
= 3868 18
imp 13518 89
all 13519
imp 13520 89
imp 13521 2367
all 13522
spec 166 5 1424
spec 13523 1 13524
spec 164 51 13525
= 169 11437
imp 13527 89
all 13528
imp 13529 89
= 13513 168
imp 13531 89
all 13532
imp 13533 89
+ 1419 1
= 13535 293
imp 13536 89
all 13537
imp 13538 89
= 13535 5
imp 13540 89
all 13541
imp 13542 89
imp 4678 13543
imp 13539 13544
+ 3855 1
= 13546 17
imp 13547 89
all 13548
imp 13549 89
= 13546 5
imp 13551 89
all 13552
imp 13553 89
imp 108 13554
imp 13550 13555
all 13556
spec 125 11437 1424
spec 13557 6 13558
spec 13545 1810 13559
= 11437 6
imp 11439 13543
spec 110 11437 1424
spec 13562 6 13563
subst 13244 6 9047 11454 13246
subst 11439 9047 6 13565 11438
mp 13561 13564 13566
mp 13534 13560 13567
= 7 11437
imp 13569 89
all 13570
imp 13571 89
= 294 168
imp 13573 89
all 13574
imp 13575 89
imp 186 4678
imp 13576 13577
spec 4691 193 4692
spec 13578 1810 13579
mp 173 13580 1424
= 193 1810
imp 11464 186
spec 110 193 1424
spec 13583 1810 13584
subst 11467 1810 222 11466 11481
subst 11464 222 1810 13586 11483
mp 13582 13585 13587
mp 13572 13581 13588
mp 13530 13568 13589
mp 13517 13526 13590
intro 13591
gen 13592
gen 13593
mp 439 13512 13594
intro 13595
= 2968 507
imp 13597 89
all 13598
imp 13599 89
* 112 64
= 13601 69
spec 13598 64 1424
* 127 9525
= 13604 1
* 424 5
* 3043 17
= 13607 5098
refl 13606
law 13609
subst 13608 424 17 1424 13610
= 1 13607
spec 3733 5 3740
subst 13612 13606 13601 13613 13610
subst 13605 13606 69 13611 13614
mp 13602 13603 13615
intro 13616
mp 13600 1424 13617
intro 13618
gen 13619
mp 427 1424 13620
intro 13621
dne 13622
intro 13623
gen 13624
gen 13625
gen 13626
mp 436 13596 13627
intro 13628
+ 11002 1
= 13630 69
imp 13631 89
all 13632
imp 13633 89
= 222 11002
imp 13635 89
all 13636
imp 13637 89
= 13630 5
imp 13639 89
all 13640
imp 13641 89
imp 13642 358
imp 13638 13643
spec 2568 11002 2569
spec 13644 59 13645
= 51 11002
= 51 1
imp 13648 358
spec 110 51 1424
spec 13649 11002 13650
= 1 11002
refl 11002
law 13653
subst 13652 11002 51 11017 13654
mp 13647 13651 13655
mp 13638 13646 13656
= 13630 148
imp 13658 89
all 13659
imp 13660 89
imp 358 13661
imp 651 13662
= 8419 3043
imp 13664 89
all 13665
imp 13666 89
imp 108 13667
imp 518 13668
all 13669
spec 8434 5 8435
spec 13670 51 13671
spec 13663 1 13672
mp 226 13673 1424
mp 358 13674 1424
mp 13634 13657 13675
intro 13676
intro 13677
gen 13678
gen 13679
mp 423 13629 13680
intro 13681
imp 97 414
spec 175 0 1424
spec 13683 1 13684
mp 97 13685 2345
gen 13686
mp 415 13682 13687
intro 13688
= 51 241
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 239 13694
imp 13695 89
= 51 261
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 259 13701
imp 13702 89
s 327
+ 13704 1
= 13705 275
imp 13706 89
all 13707
imp 13708 89
+ 280 327
= 51 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13709 13715
imp 13716 89
imp 13703 13717
imp 377 13718
all 13719
all 13720
imp 13696 89
imp 13721 13722
imp 13723 89
imp 13724 89
imp 13696 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
spec 407 51 1424
s 11002
= 217 13732
imp 13733 89
all 13734
imp 13735 89
* 1 13732
+ 13737 51
= 51 13738
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 13736 13743
imp 13744 89
* 168 51
s 13746
= 7 13747
imp 13748 89
all 13749
imp 13750 89
* 1 13747
+ 13752 5
= 51 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
s 1393
+ 13761 1
* 273 51
s 13763
= 13762 13764
imp 13765 89
all 13766
imp 13767 89
* 1 13764
+ 13769 1393
= 51 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13768 13775
imp 13776 89
imp 13760 13777
imp 377 13778
all 13779
all 13780
imp 13745 89
imp 13781 13782
imp 13783 89
imp 13784 89
imp 13745 13785
imp 13786 89
spec 13728 51 1424
+ 216 0
= 13789 13732
spec 13734 0 1424
= 13789 1
+ 51 51
= 1 13732
= 13732 1
= 1 13793
= 13793 1
+ 51 0
s 13798
= 13799 193
add0 51
law 13801
refl 13799
law 13803
subst 13800 13798 51 13802 13804
addS 51 0
law 13806
subst 13797 13799 216 13805 13807
refl 13793
law 13809
subst 13796 13793 216 13808 13810
= 13732 193
refl 13732
law 13813
subst 13812 11002 51 11017 13814
subst 13795 216 13793 13811 13815
subst 13794 13732 13793 13816 13814
+ 13793 0
add0 13793
law 13819
= 13789 11469
refl 13789
law 13822
subst 13821 216 13793 13811 13823
subst 13792 13818 13793 13820 13824
subst 13792 13793 13732 13817 13825
mp 13790 13791 13826
intro 13827
mp 13736 1424 13828
* 0 13732
+ 13830 51
= 51 13831
spec 13740 0 1424
= 1 13831
= 13831 1
= 13831 1810
= 13830 1
* 0 13793
spec 49 13793 1424
= 13830 48
refl 13830
law 13841
subst 13840 13732 13793 13816 13842
subst 13837 13838 0 13839 13843
refl 13831
law 13845
subst 13836 13830 0 13844 13846
subst 13835 1816 51 1818 13847
subst 13834 13831 51 13848 13846
mp 13832 13833 13849
intro 13850
mp 13742 13829 13851
intro 13852
mp 13745 1424 13853
mp 13781 1424 6860
mp 13745 13855 13853
intro 13856
mp 13784 13854 13857
intro 13858
mp 13787 13788 13859
intro 13860
mp 13730 13731 13861
intro 13862
gen 13863
mp 410 13689 13864
intro 13865
+ 148 1
= 13867 17
imp 13868 89
all 13869
imp 13870 89
= 113 148
imp 13872 89
all 13873
imp 13874 89
= 128 146
imp 13876 89
all 13877
imp 13878 89
= 147 5
imp 13880 89
all 13881
imp 13882 89
imp 13883 790
imp 13879 13884
spec 6598 70 6599
spec 13885 5 13886
= 128 3043
imp 13888 89
all 13889
imp 13890 89
imp 358 13891
spec 364 17 1424
spec 13892 1 13893
spec 1781 1 1782
mp 97 13895 2345
subst 191 0 1 1424 1787
mp 191 1424 13897
intro 13898
mp 1779 13896 13899
mp 358 13894 13900
mp 13875 13887 13901
= 148 1
imp 13903 13883
spec 110 70 1424
spec 13904 5 13905
mp 366 13906 1424
mp 13871 13902 13907
intro 13908
* 17 0
mul0 17
law 13911
= 148 424
refl 70
law 13914
subst 13913 1 0 1424 13915
subst 13903 13910 0 13912 13916
= 1 148
subst 13918 70 5 1424 13915
subst 4173 70 0 13917 13919
mp 232 1424 13920
intro 13921
mp 192 13909 13922
mp 117 1424 13923
intro 13924
gen 13925
mp 368 1424 13926
intro 13927
dne 13928
intro 13929
intro 13930
gen 13931
gen 13932
mp 373 13866 13933
intro 13934
+ 8886 1
= 13936 69
imp 13937 89
all 13938
imp 13939 89
= 25 8886
imp 13941 89
all 13942
imp 13943 89
= 113 9706
imp 13945 89
all 13946
imp 13947 89
+ 9706 1
= 13949 5
imp 13950 89
all 13951
imp 13952 89
imp 13953 121
imp 13948 13954
spec 2370 8883 2371
spec 13955 59 13956
= 5 8883
spec 8201 8883 8202
= 1 8886
refl 8883
law 13961
subst 13960 8883 5 3523 13962
mp 13958 13959 13963
mp 13944 13957 13964
= 13949 148
imp 13966 89
all 13967
imp 13968 89
imp 358 13969
imp 1477 13970
= 147 3043
imp 13972 89
all 13973
imp 13974 89
imp 108 13975
imp 8400 13976
all 13977
= 1273 112
imp 13979 89
all 13980
imp 13981 89
* 378 17
+ 13983 1
= 13984 148
imp 13985 89
all 13986
imp 13987 89
imp 108 13988
imp 13982 13989
all 13990
all 13991
spec 157 5 1424
spec 13992 5 13993
spec 13978 51 13994
spec 13971 1 13995
mp 1442 13996 1794
mp 358 13997 1424
mp 13940 13965 13998
intro 13999
gen 14000
gen 14001
mp 365 13935 14002
intro 14003
mp 345 1424 1424
intro 14005
intro 14006
mp 347 1424 14007
intro 14008
dne 14009
mp 342 1424 1424
intro 14011
intro 14012
mp 344 14010 14013
intro 14014
dne 14015
mp 221 14016 1424
mp 226 14017 1424
intro 14018
intro 14019
intro 14020
gen 14021
gen 14022
gen 14023
mp 354 14004 14024
intro 14025
spec 4691 1 4692
spec 10481 5 14027
spec 5745 1 5746
mp 108 14029 1424
mp 187 14030 1424
mp 186 14028 14031
mp 204 14032 1424
mp 6841 6842 14033
intro 14034
dne 14035
intro 14036
intro 14037
gen 14038
gen 14039
mp 215 14026 14040
intro 14041
mp 192 12980 1424
= 718 112
imp 14044 89
all 14045
imp 14046 89
spec 14045 1 1424
+ 295 5
= 14049 1
= 1 133
refl 135
law 14052
subst 14051 135 17 1424 14053
subst 1812 17 135 14054 1814
= 14049 128
+ 51 3817
+ 112 193
+ 127 6
= 1 14059
= 14059 1
+ 127 9047
= 14062 1
+ 51 3867
= 14064 222
spec 9277 1 9278
refl 3846
law 14067
subst 14065 113 3817 14066 14068
+ 127 222
+ 51 128
= 14070 14071
spec 9289 51 9290
spec 14072 1 14073
subst 14063 3846 14057 14069 14074
= 14059 128
refl 14058
law 14077
subst 14076 193 222 11483 14078
subst 14061 3845 14057 14075 14079
subst 14060 14058 14057 14080 14078
+ 3791 1
+ 3843 5
= 14083 1
+ 3843 1
= 14085 14071
spec 10877 112 10878
spec 14086 1 14087
subst 14084 3846 14057 14069 14088
= 14049 13
refl 294
law 14091
subst 14090 293 3791 9880 14092
subst 14050 14082 14057 14089 14093
subst 14050 14057 14058 14081 14094
subst 14056 193 5 12219 14095
subst 14050 135 17 14055 14096
mp 10476 14048 14097
intro 14098
mp 14047 1424 14099
intro 14100
gen 14101
mp 196 14043 14102
intro 14103
dne 14104
mp 10479 1424 14105
intro 14106
= 112 113
subst 14108 0 1 2793 3559
subst 4974 25 5 1424 14109
mp 37 1424 14110
intro 14111
dne 14112
mp 10479 1424 14113
intro 14114
mp 192 14107 14115
intro 14116
dne 14117
mp 10479 1424 14118
intro 14119
gen 14120
mp 107 1424 14121
intro 14122
dne 14123
intro 14124
intro 14125
gen 14126
gen 14127
mp 211 14042 14128
intro 14129
imp 186 89
= 8 168
imp 14132 89
all 14133
imp 14134 89
imp 14131 14135
all 14136
imp 206 14137
all 14138
imp 97 89
imp 14140 1365
all 14141
ind 206
mp 97 1424 2345
intro 14144
dne 14145
intro 14146
gen 14147
mp 14142 14143 14148
= 25 293
imp 14150 89
all 14151
imp 14152 89
spec 175 1 1424
spec 174 17 14154
imp 13365 522
spec 14156 1 1424
= 718 6
imp 14158 89
all 14159
imp 14160 89
imp 790 14161
spec 175 17 1424
spec 14162 1 14163
mp 121 14164 1424
subst 4688 193 5 12219 14165
mp 10479 1424 14166
intro 14167
mp 447 14157 14168
mp 326 14155 14169
subst 13361 193 5 12219 14170
mp 14153 1424 14171
intro 14172
gen 14173
mp 196 14043 14174
intro 14175
dne 14176
mp 14135 1424 14177
intro 14178
spec 97 6 1424
subst 13299 0 1 2793 14180
mp 14135 1424 14181
intro 14182
mp 192 14179 14183
intro 14184
dne 14185
intro 14186
gen 14187
intro 14188
gen 14189
mp 14139 14149 14190
mp 207 14130 14191
intro 14192
= 193 0
imp 14194 89
= 6 193
imp 14196 89
all 14197
imp 14198 89
imp 14195 14199
imp 198 14200
all 14201
imp 1383 89
= 0 193
imp 14204 89
all 14205
imp 14206 89
imp 14203 14207
ind 198
mp 1383 1424 1787
intro 14210
dne 14211
intro 14212
mp 14208 14209 14213
= 193 193
spec 14197 1 1424
refl 193
law 14217
mp 14215 14216 14218
intro 14219
intro 14220
intro 14221
gen 14222
mp 14202 14214 14223
mp 199 14193 14224
intro 14225
mp 186 14028 1424
spec 109 5 1808
subst 2922 5 1 1424 2930
mp 2220 14228 14229
mp 204 14227 14230
mp 6841 6842 14231
intro 14232
intro 14233
gen 14234
gen 14235
mp 190 14226 14236
intro 14237
nz 1
law 14239
+ 5 193
= 14241 11440
+ 1 6
= 14243 11469
= 6 0
imp 14244 14245
+ 1 168
= 14247 13
= 168 5
imp 14248 14249
all 14250
spec 46 193 1424
spec 14251 0 14252
spec 14246 5 14253
+ 17 6
= 14255 1
= 1 3552
refl 11440
law 14258
subst 14257 11440 5 11444 14259
subst 11421 5 11440 14260 1424
+ 17 9047
= 14262 1
+ 17 222
= 14264 11430
spec 9131 51 9132
spec 14265 1 14266
subst 14263 10336 11418 11428 14267
= 14255 25
refl 14241
law 14270
subst 14269 193 222 11483 14271
subst 14256 10335 11418 14268 14272
subst 14256 11418 7 11459 14273
subst 14256 7 11440 14261 14274
mp 14242 14254 14275
mp 14194 14240 14276
mp 89 1424 14277
intro 14278
gen 14279
mp 179 1424 14280
intro 14281
dne 14282
intro 14283
gen 14284
mp 182 14238 14285
intro 14286
spec 13574 1 1424
+ 293 5
= 14289 193
= 1 135
refl 25
law 14292
subst 14291 25 5 1424 14293
subst 2922 5 25 14294 2930
= 14289 1
+ 51 42
s 25
s 135
= 1 14299
= 14299 1
+ 42 51
+ 5 112
+ 14303 51
= 14304 1
+ 1 3789
spec 10337 17 10339
+ 1 1435
+ 5 1419
= 14309 8
refl 14308
law 14311
subst 14310 1435 3789 3820 14312
+ 14303 1
= 14314 9129
spec 22 17 8832
spec 14315 51 14316
subst 14305 14308 14306 14313 14317
subst 14305 14306 14297 14307 14318
s 42
= 1 14304
+ 42 0
s 14322
+ 14303 0
s 14324
= 14325 193
add0 42
law 14327
refl 14323
law 14329
subst 14326 14322 42 14328 14330
addS 42 0
law 14332
subst 14305 14323 14320 14331 14333
refl 14302
law 14335
subst 14321 14302 14320 14334 14336
= 14299 193
spec 3818 1 3819
refl 14298
law 14340
subst 14338 25 42 14339 14341
subst 14301 14320 14302 14337 14342
subst 14301 14302 14297 14319 14343
subst 14300 14298 14297 14344 14341
+ 3791 5
= 14346 1
+ 51 135
= 14348 222
refl 11430
law 14350
subst 14349 25 42 14339 14351
= 14082 3846
spec 10877 17 10878
spec 14353 1 14354
subst 14347 11430 14297 14352 14355
= 14289 13
refl 169
law 14358
subst 14357 168 3789 3833 14359
subst 14296 11429 14297 14356 14360
subst 14296 14297 14298 14345 14361
subst 14290 25 5 14295 14362
mp 170 14288 14363
intro 14364
mp 13576 1424 14365
intro 14366
gen 14367
mp 107 1424 14368
intro 14369
dne 14370
intro 14371
gen 14372
gen 14373
mp 176 14287 14374
intro 14375
spec 130 1 1424
+ 113 5
= 14378 18
= 3868 113
= 3867 112
imp 14380 14381
= 6301 8
= 6300 5
imp 14383 14384
all 14385
spec 40 113 1424
spec 14386 17 14387
spec 14382 5 14388
+ 3867 17
= 14390 1
+ 1 14303
+ 133 5
= 1 14393
= 14393 1
+ 3784 5
= 14396 1
+ 5 3817
spec 32 112 9147
+ 17 3867
= 14400 25
refl 9129
law 14402
subst 14401 113 3817 14066 14403
+ 3784 1
+ 17 128
= 14405 14406
spec 8789 112 8790
spec 14407 1 14408
subst 14397 9129 14398 14404 14409
subst 14397 14398 14392 14399 14410
= 14393 13
spec 9277 5 9278
refl 159
law 14414
subst 14412 135 14303 14413 14415
subst 14395 14314 14392 14411 14416
subst 14394 159 14392 14417 14415
+ 3817 5
+ 5 127
+ 14420 17
= 14421 1
+ 1 135
+ 5 133
= 14424 8
refl 14423
law 14426
subst 14425 135 14303 14413 14427
+ 14420 1
= 14429 3849
spec 22 112 8832
spec 14430 5 14431
subst 14422 14423 14392 14428 14432
= 14390 42
refl 14378
law 14435
subst 14434 113 3817 14066 14436
subst 14391 14419 14392 14433 14437
subst 14391 14392 159 14418 14438
subst 14391 159 18 1424 14439
mp 14379 14389 14440
mp 114 14377 14441
intro 14442
mp 132 1424 14443
intro 14444
gen 14445
mp 162 1424 14446
intro 14447
dne 14448
intro 14449
gen 14450
gen 14451
gen 14452
mp 167 14376 14453
intro 14454
+ 1156 1
= 14456 146
imp 14457 89
all 14458
imp 14459 89
+ 3635 1
= 14461 1156
imp 14462 89
all 14463
imp 14464 89
+ 1393 2968
+ 1156 14466
= 14467 146
spec 14463 14466 1424
+ 5267 64
+ 3635 14470
= 14471 1076
= 1 8676
refl 633
law 14474
subst 14473 633 127 1424 14475
subst 7623 127 633 14476 7625
* 8676 5
+ 5267 14478
+ 3635 14479
* 8676 1
= 14480 14481
= 1 3867
refl 113
law 14484
subst 14483 113 17 1424 14485
subst 1812 17 113 14486 1814
= 14480 1
+ 1393 931
+ 2908 14489
+ 64 14490
* 633 113
* 8676 3867
= 1 14493
= 14493 1
+ 5 378
* 14496 3817
+ 17 249
* 14498 14420
= 14499 1
+ 64 1393
+ 2908 931
+ 14501 14502
+ 9525 5267
+ 971 5175
+ 14504 14505
= 14506 1
+ 1393 14502
+ 64 14508
+ 5267 14505
+ 9525 14510
= 14511 9543
+ 5267 8759
+ 971 10862
= 14513 14514
spec 11890 2908 11891
spec 14515 931 14516
refl 14509
law 14518
subst 14512 14508 14490 14517 14519
+ 14504 1
+ 9525 10862
= 14521 14522
spec 9653 1393 9654
spec 14523 14502 14524
subst 14507 14509 14491 14520 14525
* 5 3817
* 378 3817
+ 14527 14528
* 17 14420
* 249 14420
+ 14530 14531
= 14532 1
+ 14501 14528
+ 14504 14531
= 14535 14521
= 14531 1
+ 2973 1156
+ 9354 3635
= 14539 1
+ 2908 1156
+ 971 3635
= 14542 8759
spec 9361 112 9362
refl 14541
law 14545
subst 14543 1156 931 14544 14546
+ 1 3635
= 14539 14548
refl 14538
law 14550
subst 14549 2973 2908 9363 14551
subst 14540 14541 14502 14547 14552
* 249 8
+ 9354 9360
= 14554 14555
* 676 8
* 676 5
+ 14558 12034
= 14557 14559
all 14560
spec 74 378 1424
spec 14561 1 14562
spec 14556 112 14563
subst 14537 14538 14502 14553 14564
refl 14534
law 14566
subst 14536 14528 14502 14565 14567
+ 1 14531
= 14532 14569
= 14530 1
+ 59 1393
+ 69 5267
= 14573 11727
refl 14572
law 14575
subst 14574 59 64 10922 14576
spec 8900 1 8901
spec 72 112 14578
subst 14571 14572 14501 14577 14579
refl 14529
law 14581
subst 14570 14527 14501 14580 14582
subst 14533 14534 14503 14568 14583
* 14498 1
+ 70 9360
= 14585 14586
* 135 1
+ 424 59
= 14588 14589
all 14590
spec 80 5 1424
spec 14591 378 14592
spec 14587 3817 14593
subst 14500 14529 14503 14584 14594
subst 14500 14503 14491 14526 14595
* 14496 113
* 14498 3867
= 14598 14585
refl 14597
law 14600
subst 14599 113 3817 14066 14601
* 1 3867
= 14493 14603
spec 8992 5 8993
refl 14492
law 14606
subst 14604 633 14496 14605 14607
subst 14495 14597 14497 14602 14608
subst 14495 14497 14491 14596 14609
subst 14494 14492 14491 14610 14607
+ 2908 1393
+ 64 14612
+ 931 14613
+ 971 5267
+ 9525 14615
+ 5175 14616
= 14617 1
+ 931 14612
+ 64 14619
+ 5175 14615
+ 9525 14621
= 14622 9543
= 14621 1
+ 931 1393
+ 2908 14625
+ 5175 5267
+ 971 14627
= 14628 8759
+ 5175 1
+ 1 5175
= 14630 14631
spec 15 931 1424
spec 14632 1393 14633
refl 14626
law 14635
subst 14629 14625 14489 14634 14636
+ 5175 8759
+ 971 14630
= 14638 14639
+ 5202 8
+ 5202 1
+ 5 14642
= 14641 14643
all 14644
spec 34 931 1424
spec 14645 2908 14646
spec 14640 1393 14647
subst 14624 14626 14490 14637 14648
refl 14620
law 14650
subst 14623 14619 14490 14649 14651
+ 5175 9543
+ 9525 14630
= 14653 14654
spec 14645 64 14646
spec 14655 14612 14656
subst 14618 14620 14491 14652 14657
* 633 1
+ 1393 14659
+ 931 14660
+ 5175 14479
= 14662 14630
= 14479 1
+ 64 2908
+ 1393 14665
+ 9525 971
+ 5267 14667
= 14668 1
+ 1393 2908
+ 64 14670
+ 5267 971
+ 9525 14672
= 14673 9543
spec 11728 2908 11729
refl 14671
law 14676
subst 14674 14670 14612 14675 14677
+ 5267 9543
= 14679 14522
spec 11890 64 11891
spec 14680 2908 14681
subst 14669 14671 14613 14678 14682
= 14479 10862
= 14478 1
* 14496 1
* 14498 5
= 14687 1
+ 59 2973
+ 69 9354
= 14690 1
+ 64 2973
+ 9525 9354
= 14693 9543
refl 14692
law 14695
subst 14694 2973 2908 9363 14696
= 14690 9367
refl 14689
law 14699
subst 14698 59 64 10922 14700
subst 14691 14692 14665 14697 14701
spec 14587 1 14593
subst 14688 14689 14665 14702 14703
= 14478 64
refl 14659
law 14706
subst 14705 633 14496 14605 14707
subst 14685 14686 14665 14704 14708
refl 14660
law 14710
subst 14684 14659 14665 14709 14711
subst 14664 14666 14613 14683 14712
refl 14661
law 14714
subst 14663 14660 14613 14713 14715
+ 1 14479
= 14480 14717
+ 1156 14660
refl 14719
law 14720
subst 14718 1156 931 14544 14721
subst 14488 14661 14614 14716 14722
subst 14488 14614 14491 14658 14723
subst 14488 14491 14492 14611 14724
subst 14482 113 17 14487 14725
subst 14472 633 127 14477 14726
mp 14468 14469 14727
intro 14728
mp 14465 1424 14729
intro 14730
gen 14731
mp 116 1424 14732
intro 14733
dne 14734
mp 14460 1424 14735
intro 14736
gen 14737
mp 131 1424 14738
intro 14739
dne 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
gen 14746
mp 158 14455 14747
intro 14748
+ 3781 1
= 14750 133
imp 14751 89
all 14752
imp 14753 89
+ 1159 1
= 14755 3781
imp 14756 89
all 14757
imp 14758 89
+ 3781 8
= 14760 133
spec 14757 8 1424
+ 1159 18
= 14763 3817
+ 8676 1
= 14763 14765
= 14763 1
+ 5 3840
+ 1 14768
+ 633 113
+ 8676 3867
= 1 14771
= 14771 1
+ 14496 3817
+ 14498 14420
= 14775 1
+ 1 3840
+ 5 14777
spec 32 3840 9147
+ 378 3817
+ 5 14780
+ 249 14420
+ 17 14782
= 14783 25
= 14782 1
+ 1 3781
+ 5 1159
= 14787 8
spec 8992 112 8993
refl 14786
law 14790
subst 14788 3781 3840 14789 14791
+ 676 8
+ 5 1595
= 14793 14794
all 14795
spec 34 378 1424
spec 14796 1 14797
spec 3809 112 14798
subst 14785 14786 14777 14792 14799
refl 14781
law 14801
subst 14784 14780 14777 14800 14802
+ 14498 1
+ 17 1482
= 14804 14805
spec 8789 378 8790
spec 14806 3817 14807
subst 14776 14781 14778 14803 14808
subst 14776 14778 14769 14779 14809
+ 14496 113
+ 14498 3867
= 14812 14804
refl 14811
law 14814
subst 14813 113 3817 14066 14815
+ 1 3867
= 14771 14817
refl 14770
law 14819
subst 14818 633 14496 14605 14820
subst 14773 14811 14774 14816 14821
subst 14773 14774 14769 14810 14822
subst 14772 14770 14769 14823 14820
+ 3840 13
+ 127 249
+ 14826 8841
= 14827 1
+ 1 14496
+ 112 14829
+ 5 14498
+ 127 14831
= 14832 1
+ 112 14496
+ 1 14834
+ 127 14498
+ 5 14836
= 14837 8
+ 127 25
= 14839 14406
spec 9289 5 9290
spec 14840 378 14841
refl 14835
law 14843
subst 14838 14834 14768 14842 14844
spec 3850 14496 9297
subst 14833 14835 14769 14845 14846
+ 378 13
+ 112 14848
+ 249 8841
+ 127 14850
= 14851 128
= 14850 1
+ 1 633
+ 5 8676
= 14855 8
refl 14854
law 14857
subst 14856 633 14496 14605 14858
spec 3809 5 14798
subst 14853 14854 14829 14859 14860
refl 14849
law 14862
subst 14852 14848 14829 14861 14863
+ 14826 1
+ 127 1482
= 14865 14866
+ 633 1
= 14868 9286
all 14869
spec 23 112 1424
spec 14870 378 14871
spec 14867 13 14872
subst 14828 14849 14830 14864 14873
subst 14828 14830 14769 14847 14874
+ 3840 8
+ 14826 18
= 14877 14865
refl 14876
law 14879
subst 14878 8 13 9089 14880
+ 1 18
= 14763 14882
refl 14760
law 14884
subst 14883 3781 3840 14789 14885
subst 14767 14876 14825 14881 14886
subst 14767 14825 14769 14875 14887
subst 14767 14769 14770 14824 14888
subst 14766 113 17 14487 14889
subst 14764 633 127 14477 14890
mp 14761 14762 14891
intro 14892
mp 14759 1424 14893
intro 14894
gen 14895
mp 116 1424 14896
intro 14897
dne 14898
mp 14754 1424 14899
intro 14900
gen 14901
mp 131 1424 14902
intro 14903
dne 14904
intro 14905
intro 14906
gen 14907
gen 14908
gen 14909
gen 14910
mp 145 14749 14911
intro 14912
= 3848 17
spec 13980 8 1424
+ 378 18
= 14916 1
= 14916 13
= 1 6300
subst 14919 3867 112 1424 6430
refl 112
law 14921
subst 10665 112 3867 14920 14922
+ 1 14420
+ 6300 5
= 1 14925
= 14925 1
+ 6602 5
= 14928 1
+ 5 7656
spec 32 127 9147
+ 17 633
= 14932 25
spec 3798 1 3799
refl 3849
law 14935
subst 14933 128 7656 14934 14936
+ 6602 1
+ 17 1273
= 14938 14939
spec 8789 127 8790
spec 14940 1 14941
subst 14929 3849 14930 14937 14942
subst 14929 14930 14924 14931 14943
= 14925 13
spec 3798 5 3799
refl 3868
law 14947
subst 14945 3867 14420 14946 14948
subst 14927 14429 14924 14944 14949
subst 14926 3868 14924 14950 14948
+ 127 13
+ 378 8841
= 14953 1
+ 5 6300
= 14955 8
refl 14817
law 14957
subst 14956 3867 14420 14946 14958
spec 3810 1 3811
spec 9288 5 14960
subst 14954 14817 14924 14959 14961
= 14916 1273
refl 3848
law 14964
subst 14963 8 13 9089 14965
subst 14917 14952 14924 14962 14966
subst 14917 14924 3868 14951 14967
subst 14918 3867 112 14923 14968
subst 14917 113 17 14487 14969
mp 14914 14915 14970
intro 14971
mp 13982 1424 14972
intro 14973
gen 14974
mp 116 1424 14975
intro 14976
dne 14977
mp 2367 1424 14978
intro 14979
gen 14980
mp 116 1424 14981
intro 14982
dne 14983
intro 14984
intro 14985
gen 14986
gen 14987
gen 14988
mp 126 14913 14989
intro 14990
= 11440 1
spec 106 0 1424
= 3552 1
subst 14994 5 1 1424 11444
mp 14992 14993 14995
intro 14996
intro 14997
gen 14998
gen 14999
mp 111 14991 15000
intro 15001
= 1810 193
spec 100 51 1424
= 1 6
subst 15005 193 222 11483 14218
subst 11468 222 193 15006 11466
mp 15003 15004 15007
intro 15008
gen 15009
mp 103 15002 15010
intro 15011
spec 95 1 1424
spec 3 1 1424
mp 3 15013 15014
intro 15015
gen 15016
mp 98 15012 15017
intro 15018
= 11469 1
spec 90 0 1424
mp 15020 15021 11473
intro 15022
gen 15023
mp 93 15019 15024
intro 15025
* 69 193
* 5 193
* 17 15028
= 15027 15029
imp 84 15030
all 15031
* 59 0
* 1 0
* 5 15034
= 15033 15035
ind 84
* 69 0
= 15038 1
* 5 0
= 13910 70
= 1 15040
mul0 1
law 15043
refl 15034
law 15045
subst 15042 15034 0 15044 15046
refl 15040
law 15048
subst 15041 0 15034 15047 15049
= 1 13910
mul0 5
law 15052
subst 15051 15040 0 15053 15049
subst 1778 15040 15035 15050 15054
mul0 59
law 15056
subst 15039 0 15035 15055 15057
mp 15036 15037 15058
* 507 6
= 15060 1
+ 82 69
* 507 5
+ 15063 507
= 15064 1
+ 83 69
+ 12141 507
= 15067 1
+ 59 5
* 17 15069
+ 69 17
* 112 15071
= 15072 424
* 17 6
= 1 15074
mulS 5 1
law 15076
refl 15028
law 15078
subst 15075 15028 15069 15077 15079
refl 15070
law 15081
subst 15073 15069 15028 15080 15082
= 1 15072
+ 69 1
* 112 15085
+ 12141 424
= 15086 15087
spec 9719 59 9720
spec 15088 5 15089
subst 15084 15070 15066 15090 15082
subst 15068 15070 15029 15083 15091
= 15064 11227
refl 15062
law 15094
subst 15093 82 83 1424 15095
subst 15065 15066 15029 15092 15096
mulS 69 1
law 15098
subst 15061 15062 15029 15097 15099
intro 15100
gen 15101
mp 15032 15059 15102
gen 15103
gen 15104
mp 87 15026 15105
intro 15106
+ 112 17
* 15108 5
= 15109 1
* 1 18
* 5 15108
= 15112 1
+ 5098 64
+ 1393 9525
= 15115 1
+ 70 64
+ 148 9525
= 15118 13867
spec 66 1 1424
spec 65 5 15120
refl 15117
law 15122
subst 15119 64 59 15121 15123
+ 1 9525
= 15115 15125
spec 65 17 15120
refl 15114
law 15128
subst 15126 5098 70 15127 15129
subst 15116 15117 77 15124 15130
* 5 113
+ 1393 59
= 15132 15133
spec 73 17 8936
spec 15134 5 15135
subst 15113 15114 77 15131 15136
* 15108 1
* 1 15108
= 15138 15139
spec 66 18 1424
spec 15140 1 15141
subst 15110 15111 77 15137 15142
gen 15143
gen 15144
gen 15145
mp 81 15107 15146
intro 15147
* 17 14241
* 17 193
+ 69 15150
= 15149 15151
imp 72 15152
all 15153
* 5 11469
+ 59 15040
= 15155 15156
ind 72
* 17 11440
= 15159 1
= 69 1
+ 59 0
+ 69 0
= 15163 15085
refl 15162
law 15165
subst 15164 0 15040 15054 15166
= 1 15163
add0 59
law 15169
subst 15168 15162 59 15170 15166
subst 15161 15162 15156 15167 15171
= 15159 70
refl 15155
law 15174
subst 15173 11469 1 11473 15175
subst 15160 59 15156 15172 15176
mp 15157 15158 15177
* 112 14255
= 15179 1
* 17 9
s 18
* 112 15182
= 15183 1
+ 68 17
* 112 18
+ 15186 112
= 15187 1
+ 71 17
+ 507 148
+ 15190 112
= 15191 1
+ 70 17
+ 69 15193
+ 148 112
+ 507 15195
+ 507 1
= 15196 15197
* 112 6
= 1 15199
mulS 17 1
law 15201
refl 15150
law 15203
subst 15200 15150 15193 15202 15204
refl 15194
law 15206
subst 15198 15193 15150 15205 15207
+ 15190 1
+ 507 13867
= 15209 15210
+ 3447 5
+ 15212 1
+ 3447 8
= 15213 15214
all 15215
spec 23 69 1424
spec 15216 70 15217
spec 15211 17 15218
subst 15192 15194 15151 15208 15219
= 15187 3817
refl 15185
law 15222
subst 15221 68 71 1424 15223
subst 15188 15189 15151 15220 15224
mulS 17 8
law 15226
subst 15184 15185 15151 15225 15227
= 15179 424
addS 5 1
law 15230
refl 15149
law 15232
subst 15229 14241 9 15231 15233
subst 15180 15181 15151 15228 15234
intro 15235
gen 15236
mp 15154 15178 15237
gen 15238
gen 15239
mp 75 15148 15240
intro 15241
= 15028 13001
imp 65 15243
all 15244
= 15034 48
ind 65
= 15040 1
* 0 5
= 1 15249
spec 49 1 1424
refl 48
law 15252
subst 15250 48 0 15251 15253
subst 15248 0 48 15254 15044
mp 15246 15247 15255
= 15074 1
= 15071 1
+ 64 5
* 6 17
= 1 15260
spec 62 1 1424
spec 61 5 15262
refl 13001
law 15264
subst 15261 13001 15259 15263 15265
= 15071 42
refl 15069
law 15268
subst 15267 59 64 1424 15269
subst 15258 15259 13001 15266 15270
subst 15257 15069 13001 15271 15077
intro 15272
gen 15273
mp 15245 15256 15274
gen 15275
mp 67 15242 15276
intro 15277
* 6 193
+ 15028 193
= 15279 15280
imp 61 15281
all 15282
+ 15034 0
= 13125 15284
ind 61
= 13129 1
+ 15040 0
= 1 15288
add0 15034
law 15290
refl 15284
law 15292
subst 15289 15284 15034 15291 15293
subst 1778 15034 15284 15294 15047
subst 15287 0 15284 15295 13133
mp 15285 15286 15296
* 168 6
= 15298 1
+ 11692 168
= 15300 1
+ 60 6
+ 69 5
+ 15303 168
= 15304 1
+ 60 5
s 15306
+ 15303 17
s 15308
= 15309 1
+ 15069 1
s 15311
+ 15071 5
s 15313
= 15314 1
+ 15069 193
+ 15071 6
= 15317 14243
refl 15316
law 15319
subst 15318 15069 15028 15080 15320
= 1 15317
addS 15069 1
law 15323
subst 15322 15316 15312 15324 15320
subst 15315 15316 15280 15321 15325
= 15309 193
+ 15303 1
+ 15085 5
= 15328 15329
+ 603 1
+ 15197 5
= 15331 15332
all 15333
spec 29 59 1424
spec 15334 1 15335
spec 15330 5 15336
refl 15307
law 15338
subst 15327 15306 15311 15337 15339
subst 15310 15312 15280 15326 15340
addS 60 5
law 15342
subst 15305 15307 15280 15341 15343
= 15300 14247
subst 15345 58 60 1424 13253
subst 15301 15302 15280 15344 15346
mulS 6 1
law 15348
subst 15299 13251 15280 15347 15349
intro 15350
gen 15351
mp 15283 15297 15352
gen 15353
mp 63 15278 15354
intro 15355
* 51 193
= 15357 193
imp 56 15358
all 15359
* 51 0
= 15361 0
ind 56
mul0 51
law 15364
mp 15362 15363 15365
* 51 6
= 15367 1
+ 55 51
+ 234 51
= 15370 1
+ 55 0
s 15372
+ 234 0
s 15374
= 15375 1
s 55
= 235 193
refl 15377
law 15379
subst 15378 55 1 1424 15380
= 15375 193
add0 55
law 15383
refl 15373
law 15385
subst 15382 15372 55 15384 15386
subst 15376 15377 193 15381 15387
addS 55 0
law 15389
subst 15371 15373 193 15388 15390
mulS 51 1
law 15392
subst 15368 15369 193 15391 15393
intro 15394
gen 15395
mp 15360 15366 15396
mp 57 15356 15397
intro 15398
= 8883 1
+ 15034 1
+ 15040 5
= 15402 1
= 15402 13
refl 15401
law 15405
subst 15404 15034 0 15044 15406
subst 15403 2 1 15014 15407
mulS 1 0
law 15409
subst 15400 15401 1 15408 15410
gen 15411
mp 54 15399 15412
intro 15413
* 0 193
= 15415 0
imp 49 15416
all 15417
* 0 0
= 15419 0
ind 49
mul0 0
law 15422
mp 15420 15421 15423
* 0 6
= 15425 1
+ 48 0
+ 15249 0
= 15428 1
add0 48
law 15430
subst 15429 48 0 1424 15431
mulS 0 1
law 15433
subst 15426 15427 0 15432 15434
intro 15435
gen 15436
mp 15418 15424 15437
mp 50 15414 15438
intro 15439
= 113 25
imp 15441 4369
= 128 8
= 127 5
imp 15443 15444
all 15445
spec 40 17 1424
spec 15446 5 15447
spec 15442 1 15448
= 135 1
= 14303 1
spec 14 5 11465
subst 15451 13 8 15452 1424
subst 15450 42 8 15453 14339
mp 36 15449 15454
intro 15455
gen 15456
gen 15457
gen 15458
mp 47 15440 15459
intro 15460
+ 17 193
= 15462 14241
imp 15463 37
imp 38 15464
all 15465
= 11440 11469
imp 15467 104
ind 38
subst 14994 11469 1 11473 1424
subst 4173 11440 1 15470 14260
intro 15471
mp 15468 15469 15472
= 14298 9
inj 25 8
law 15475
+ 112 6
= 15477 1
subst 15478 14241 9 15231 1424
= 1 15477
addS 17 1
law 15481
refl 15462
law 15483
subst 15480 15462 14298 15482 15484
subst 14301 15462 9 15479 15485
mp 15474 15476 15486
mp 36 1424 15487
intro 15488
intro 15489
gen 15490
mp 15466 15473 15491
gen 15492
gen 15493
mp 41 15461 15494
intro 15495
+ 112 18
= 15497 1
+ 15108 5
= 15499 1
+ 8841 1
+ 17 112
+ 15502 1
= 15503 9570
spec 8789 17 8790
spec 15504 1 15505
= 15499 13
spec 3818 5 3819
refl 19
law 15509
subst 15507 18 8841 15508 15510
subst 15500 15501 31 15506 15511
= 1 15499
+ 15108 1
= 15514 9569
spec 3870 5 3871
spec 15515 1 15516
subst 15513 19 20 15517 15510
subst 15498 19 31 15512 15518
gen 15519
gen 15520
gen 15521
mp 35 15496 15522
intro 15523
+ 17 13
+ 135 17
= 1 15526
spec 3870 1 3871
spec 8788 5 15528
refl 26
law 15530
subst 15527 26 15525 15529 15531
= 15497 113
refl 20
law 15534
subst 15533 8 13 9089 15535
subst 15498 15525 26 15532 15536
subst 15500 20 26 15537 15517
gen 15538
gen 15539
gen 15540
mp 30 15524 15541
intro 15542
+ 18 193
+ 17 14241
= 15544 15545
imp 21 15546
all 15547
+ 8 0
+ 5 11469
= 15549 15550
ind 21
+ 18 0
= 15553 1
= 18 25
= 1 11440
refl 11469
law 15557
subst 15556 11469 1 11473 15558
refl 8
law 15560
subst 15555 1 11469 15559 15561
add0 8
law 15563
subst 15554 8 15550 15562 15564
mp 15551 15552 15565
+ 15108 6
= 15567 1
s 19
s 15499
= 15570 1
s 20
s 15497
= 15573 1
+ 17 9
+ 112 15182
= 15576 113
= 1 14255
subst 15578 14241 9 15231 14271
refl 15575
law 15580
subst 15577 9 14241 15579 15581
= 1 15576
addS 17 8
law 15584
subst 15583 15575 15572 15585 15581
subst 15574 15575 15545 15582 15586
= 15570 193
refl 15569
law 15589
subst 15588 19 20 1424 15590
subst 15571 15572 15545 15587 15591
addS 18 1
law 15593
subst 15568 15569 15545 15592 15594
intro 15595
gen 15596
mp 15548 15566 15597
gen 15598
gen 15599
mp 24 15543 15600
intro 15601
= 14241 11413
imp 14 15603
all 15604
= 11469 2
ind 14
+ 0 5
= 1 15608
refl 2
law 15610
subst 15609 2 1 15014 15611
subst 14992 1 2 15612 11473
mp 15606 15607 15613
= 15182 1
s 13
= 1 11416
spec 11 1 1424
spec 10 5 15618
subst 15617 11413 15616 15619 11485
= 15182 193
refl 9
law 15622
subst 15621 8 13 1424 15623
subst 15615 15616 11413 15620 15624
subst 14256 9 11413 15625 15231
intro 15626
gen 15627
mp 15605 15614 15628
gen 15629
mp 16 15602 15630
intro 15631
+ 6 193
s 14241
= 15633 15634
imp 10 15635
all 15636
+ 193 0
= 15638 11470
ind 10
+ 6 0
= 15641 1
subst 14196 1 11469 15559 14218
add0 193
law 15644
subst 15642 193 11470 15643 15645
mp 15639 15640 15646
+ 168 6
= 15648 1
s 7
s 11419
= 15651 1
s 9
s 15182
= 15654 193
refl 15653
law 15656
subst 15655 9 14241 15579 15657
= 15651 193
refl 15650
law 15660
subst 15659 7 9 1424 15661
subst 15652 15653 15634 15658 15662
addS 6 1
law 15664
subst 15649 15650 15634 15663 15665
intro 15666
gen 15667
mp 15637 15647 15668
gen 15669
mp 12 15632 15670
intro 15671
+ 0 193
= 15673 193
imp 3 15674
all 15675
+ 0 0
= 15677 0
ind 3
add0 0
law 15680
mp 15678 15679 15681
+ 0 6
= 15683 1
s 2
s 15608
= 15686 193
refl 15685
law 15688
subst 15687 2 1 1424 15689
addS 0 1
law 15691
subst 15684 15685 193 15690 15692
intro 15693
gen 15694
mp 15676 15682 15695
mp 4 15672 15696"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = (n1 + (Nat.succ 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = (n1 + (Nat.succ 0)))))))))) :=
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
