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
v n7
+ 25 2
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
v n8
+ 50 1
* 5 51
s 52
+ 53 3
s 23
* 55 33
s 56
= 54 57
imp 58 9
all 59
imp 60 9
* 3 57
+ 62 52
= 40 63
imp 64 9
all 65
imp 66 9
imp 67 9
imp 61 68
imp 69 9
imp 49 70
imp 30 71
all 72
all 73
s 40
+ 75 3
v n5
+ 77 2
s 78
* 79 5
s 80
= 76 81
imp 82 9
all 83
imp 84 9
* 3 81
+ 86 40
= 13 87
imp 88 9
all 89
imp 90 9
imp 91 9
imp 85 92
imp 93 9
imp 94 9
imp 74 95
imp 96 9
imp 97 9
imp 22 98
imp 99 9
imp 100 9
all 101
imp 102 9
imp 103 9
all 104
imp 105 9
v n9
+ 107 2
= 24 108
imp 109 9
all 110
imp 111 9
* 23 5
s 113
+ 114 3
= 115 57
imp 116 9
all 117
imp 118 9
+ 62 113
= 40 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 49 127
imp 112 128
all 129
all 130
s 26
* 132 5
s 133
= 76 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 40
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 131 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
+ 1 3
+ 25 1
v n6
+ 162 2
+ 161 163
= 160 164
imp 165 9
all 166
imp 167 9
+ 162 1
+ 169 78
= 160 170
imp 168 171
+ 164 3
= 173 1
imp 174 9
all 175
imp 176 9
= 3 0
imp 177 178
imp 179 9
imp 172 180
imp 181 9
= 32 163
imp 183 9
all 184
imp 185 9
= 5 0
imp 186 187
+ 163 3
= 189 5
imp 190 9
all 191
imp 192 9
+ 108 33
= 194 40
= 24 107
imp 196 9
all 197
imp 198 9
imp 199 128
all 200
all 201
s 77
+ 203 3
s 25
* 205 5
s 206
= 204 207
imp 208 9
all 209
imp 210 9
* 3 207
+ 212 77
= 13 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 211 218
imp 219 9
imp 220 9
imp 202 221
imp 222 9
imp 223 9
imp 22 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
v n14
+ 233 2
= 24 234
imp 235 9
all 236
imp 237 9
imp 238 128
all 239
all 240
v n12
+ 242 2
s 243
* 244 5
s 245
= 76 246
imp 247 9
all 248
imp 249 9
* 3 246
+ 251 40
= 13 252
imp 253 9
all 254
imp 255 9
imp 256 9
imp 250 257
imp 258 9
imp 259 9
imp 241 260
imp 261 9
imp 262 9
imp 22 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 9
all 269
imp 270 9
= 24 50
imp 272 9
all 273
imp 274 9
imp 275 128
all 276
all 277
s 33
+ 279 3
s 162
* 281 5
s 282
= 280 283
imp 284 9
all 285
imp 286 9
* 3 283
+ 288 33
= 13 289
imp 290 9
all 291
imp 292 9
imp 293 9
imp 287 294
imp 295 9
imp 296 9
imp 278 297
imp 298 9
imp 299 9
imp 22 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
* 5 3
* 309 77
= 310 13
imp 311 9
imp 308 312
imp 313 9
imp 314 9
imp 271 315
imp 316 9
imp 317 9
imp 232 318
imp 319 9
imp 320 9
imp 195 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 326 9
all 327
imp 328 9
imp 329 9
all 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 193 335
imp 336 9
imp 188 337
imp 338 9
imp 339 9
imp 182 340
imp 341 9
imp 342 9
all 343
imp 344 9
= 13 309
imp 346 9
imp 345 347
imp 348 9
imp 349 9
imp 159 350
imp 351 9
imp 352 9
all 353
imp 354 9
imp 355 9
all 356
imp 357 9
= 24 5
imp 359 9
all 360
imp 361 9
imp 358 362
imp 106 363
all 364
all 365
all 366
all 367"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
imp 447 201
imp 117 191
imp 991 89
imp 990 992
imp 993 89
imp 994 89
all 995
imp 996 89
all 997
all 998
= 0 0
imp 186 1000
+ 127 112
= 1002 274
v n10
= 169 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 924
all 1009
all 1010
+ 635 1
s 762
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 274
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1011 1029
imp 1030 89
imp 1031 89
imp 254 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 169 795
imp 1041 89
all 1042
imp 1043 89
imp 1044 924
all 1045
all 1046
s 591
* 1048 5
s 1049
= 634 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 762
imp 1076 89
all 1077
imp 1078 89
imp 1079 924
all 1080
all 1081
* 861 5
s 1083
= 737 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 254 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 0
= 1110 17
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
imp 1075 1115
imp 1116 89
imp 1117 89
imp 1040 1118
imp 1119 89
imp 1120 89
imp 1003 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 204 1135
imp 1136 89
imp 1001 1137
imp 1138 89
imp 186 1139
all 1140
all 1141
+ 274 112
= 1143 584
v n11
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 924
all 1150
all 1151
s 795
* 1153 5
s 1154
= 1012 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 274
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1152 1169
imp 1170 89
imp 1171 89
imp 254 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 634 1015
imp 1181 89
all 1182
imp 1183 89
+ 1020 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1011 1193
imp 1194 89
imp 1195 89
imp 254 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
+ 1048 1
= 1207 584
imp 1208 89
all 1209
imp 1210 89
= 127 0
imp 1211 1212
+ 584 1
= 1214 591
imp 1215 89
all 1216
imp 1217 89
+ 795 112
= 1219 1004
v n15
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 924
all 1226
all 1227
v n13
s 1229
* 1230 5
s 1231
= 1012 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 274
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 254 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
v n14
= 169 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 924
all 1263
all 1264
v n12
s 1266
* 1267 5
s 1268
= 634 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1265 1283
imp 1284 89
imp 1285 89
imp 254 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 762
= 1295 17
imp 1296 89
imp 1109 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1305 89
imp 1220 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1218 1320
imp 1321 89
imp 1213 1322
imp 1323 89
imp 1206 1324
imp 1109 1325
imp 1204 1326
imp 1180 1327
imp 1144 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
= 7 0
imp 1337 89
all 1338
imp 1339 89
= 51 0
imp 1340 1341
+ 0 112
= 1343 127
= 1012 1050
imp 1345 89
all 1346
imp 1347 89
+ 1055 274
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1047 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 241
imp 1369 89
all 1370
imp 1371 89
+ 246 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 927 1381
imp 1382 89
imp 1383 89
imp 254 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 59 51
= 1393 17
imp 1394 89
imp 1109 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1368 1401
imp 1402 89
imp 1403 89
imp 1344 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 97 1418
imp 1419 89
imp 1342 1420
imp 1421 89
all 1422
imp 186 89
imp 1424 204
all 1425
all 1426
= 737 241
imp 1428 89
all 1429
imp 1430 89
+ 246 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 927 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 1 51
imp 1451 1452
all 1453
= 737 874
imp 1455 89
all 1456
imp 1457 89
+ 879 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 955 1467
imp 1468 89
imp 1469 89
imp 254 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 169 591
imp 1479 89
all 1480
imp 1481 89
imp 1482 924
all 1483
all 1484
* 635 5
s 1486
= 737 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 112
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 254 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
* 168 1
= 5 1513
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1478 1520
all 1521
all 1522
= 634 1487
imp 1524 89
all 1525
imp 1526 89
+ 1492 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1485 1536
imp 1537 89
imp 1538 89
imp 254 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1512 104
imp 1547 1548
all 1549
all 1550
all 1551
imp 1109 1206
imp 1204 1553
imp 1180 1554
imp 1144 1555
imp 1324 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
+ 373 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 274
imp 1573 89
all 1574
imp 1575 89
+ 591 112
= 1577 762
= 169 1229
imp 1579 89
all 1580
imp 1581 89
imp 1582 924
all 1583
all 1584
s 1145
* 1586 5
s 1587
= 1012 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 274
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1585 1602
imp 1603 89
imp 1604 89
imp 254 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 169 1266
imp 1614 89
all 1615
imp 1616 89
imp 1617 924
all 1618
all 1619
s 1004
* 1621 5
s 1622
= 634 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 274
= 1649 17
imp 1650 89
imp 1109 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1613 1657
imp 1658 89
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1576 1674
imp 1675 89
imp 1572 1676
imp 1677 89
= 1012 633
imp 1679 89
all 1680
imp 1681 89
imp 1682 191
= 634 274
imp 1684 89
all 1685
imp 1686 89
+ 1048 112
= 1688 762
= 169 1267
imp 1690 89
all 1691
imp 1692 89
imp 1693 924
all 1694
all 1695
s 1621
* 1697 5
s 1698
= 634 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 127
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1696 1713
imp 1714 89
imp 1715 89
imp 254 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1206 89
imp 1109 1725
imp 1726 89
imp 1727 89
imp 1724 1728
imp 1729 89
imp 1730 89
imp 1613 1731
imp 1732 89
imp 1733 89
imp 1689 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1687 1748
imp 1749 89
imp 1683 1750
imp 1751 89
s 635
+ 1753 1
= 1754 633
imp 1755 89
all 1756
imp 1757 89
imp 1758 216
= 1688 1013
= 169 1230
imp 1761 89
all 1762
imp 1763 89
imp 1764 924
all 1765
all 1766
s 1586
* 1768 5
s 1769
= 1012 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 274
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 254 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 274 127
* 59 1796
= 1797 17
imp 1798 89
imp 1109 1799
imp 1800 89
imp 1801 89
imp 1724 1802
imp 1803 89
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1807 89
imp 1760 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 639 1822
imp 1823 89
imp 1759 1824
imp 1825 89
imp 1752 1826
imp 1678 1827
imp 1566 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 952 235
all 1835
all 1836
= 737 17
imp 1838 89
all 1839
imp 1840 89
imp 1841 191
imp 1204 1728
imp 1843 89
imp 1844 89
imp 1180 1845
imp 1846 89
imp 1847 89
imp 1144 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 447 1862
imp 1863 89
imp 1842 1864
imp 1865 89
imp 1866 191
imp 1841 1867
all 1868
all 1869
all 1870
= 634 112
imp 1872 89
all 1873
imp 1874 89
imp 1875 1571
= 113 127
imp 1877 89
all 1878
imp 1879 89
+ 584 112
= 1881 591
= 1012 1623
imp 1883 89
all 1884
imp 1885 89
+ 1628 274
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 89
imp 1620 1895
imp 1896 89
imp 1897 89
imp 254 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
= 634 1155
imp 1907 89
all 1908
imp 1909 89
+ 1160 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1152 1919
imp 1920 89
imp 1921 89
imp 254 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1654
imp 1931 89
imp 1932 89
imp 1906 1933
imp 1934 89
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1880 1950
imp 1951 89
imp 1876 1952
imp 1953 89
imp 1875 191
imp 1930 1728
imp 1956 89
imp 1957 89
imp 1906 1958
imp 1959 89
imp 1960 89
imp 1882 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1880 1975
imp 1976 89
imp 1955 1977
imp 1978 89
imp 1979 104
imp 1954 1980
all 1981
all 1982
all 1983
all 1984
imp 180 1341
= 1002 127
imp 1075 1398
imp 1988 89
imp 1989 89
imp 1368 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 92 2007
imp 2008 89
imp 1986 2009
imp 2010 89
all 2011
= 634 373
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 737 127
imp 2018 89
all 2019
imp 2020 89
+ 861 112
= 2022 591
= 169 1586
imp 2024 89
all 2025
imp 2026 89
imp 2027 924
all 2028
all 2029
s 1153
* 2031 5
s 2032
= 634 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 254 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1728
imp 2059 89
imp 2060 89
imp 1906 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 872 1
= 2083 373
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 737 633
imp 2089 89
all 2090
imp 2091 89
= 2022 1048
= 1012 1699
imp 2094 89
all 2095
imp 2096 89
+ 1704 274
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1696 2106
imp 2107 89
imp 2108 89
imp 254 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2058 1802
imp 2118 89
imp 2119 89
imp 2117 2120
imp 2121 89
imp 2122 89
imp 2093 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2092 2137
imp 2138 89
imp 2088 2139
imp 2140 89
imp 2082 2141
imp 1954 2142
all 2143
all 2144
all 2145
all 2146
imp 1866 89
all 2148
imp 2149 89
all 2150
all 2151
= 231 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 231 2157
imp 2156 2158
+ 1002 1
= 2160 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 191
imp 2165 89
imp 2159 2166
imp 2167 89
imp 495 1571
= 1881 127
imp 1368 1933
imp 2171 89
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 121 2187
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
all 2201
= 634 1084
imp 2203 89
all 2204
imp 2205 89
+ 1089 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1082 2215
imp 2216 89
imp 2217 89
imp 254 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 274
= 231 2227
imp 2228 89
all 2229
imp 2230 89
= 231 1796
imp 2231 2232
+ 2227 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 274
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 274 1
= 2248 5
imp 2249 89
all 2250
imp 2251 89
+ 762 112
= 2253 127
= 634 1588
imp 2255 89
all 2256
imp 2257 89
+ 1593 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1585 2267
imp 2268 89
imp 2269 89
imp 254 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1654
imp 2279 89
imp 2280 89
imp 1368 2281
imp 2282 89
imp 2283 89
imp 2254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2252 2298
imp 2299 89
imp 2247 2300
imp 2301 89
imp 2302 89
imp 2242 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 17 59
imp 2309 89
imp 2308 2310
imp 2311 89
imp 2312 89
imp 2226 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
* 5 584
s 2327
+ 2328 1
= 2329 280
imp 2330 89
all 2331
imp 2332 89
+ 285 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 273 2341
imp 258 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 254 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1452
all 2357
all 2358
imp 868 1467
imp 2360 89
imp 2361 89
imp 254 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 5 762
s 2371
+ 2372 1
= 2373 280
imp 2374 89
all 2375
imp 2376 89
+ 285 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 273 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 254 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 1 112
= 5 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2370 2408
all 2409
all 2410
all 2411
imp 2389 1536
imp 2413 89
imp 2414 89
imp 254 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2400 104
imp 2423 2424
all 2425
all 2426
all 2427
all 2428
= 169 1048
imp 2430 89
all 2431
imp 2432 89
imp 2433 2386
all 2434
all 2435
* 1753 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2436 2452
imp 2453 89
imp 2454 89
imp 254 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 5 112
= 1 2464
imp 2463 2465
imp 2423 2466
all 2467
all 2468
all 2469
all 2470
s 146
+ 2472 1
= 2473 148
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 319 2478
imp 1875 2479
all 2480
all 2481
all 2482
all 2483
s 133
+ 2485 1
= 2486 135
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 1875 2491
all 2492
all 2493
all 2494
all 2495
imp 860 235
all 2497
all 2498
imp 235 2499
all 2500
imp 1211 191
imp 1294 1728
imp 2503 89
imp 2504 89
imp 1257 2505
imp 2506 89
imp 2507 89
imp 1220 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1218 2522
imp 2523 89
imp 2502 2524
imp 2525 89
= 127 59
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2530 89
imp 1204 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1570 191
imp 1648 1728
imp 2541 89
imp 2542 89
imp 1613 2543
imp 2544 89
imp 2545 89
imp 1578 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 1576 2560
imp 2561 89
imp 2540 2562
imp 2563 89
imp 2564 2309
imp 2226 2565
imp 2539 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 634 0
imp 2573 89
all 2574
imp 2575 89
imp 2576 191
= 2 127
imp 2578 89
all 2579
imp 2580 89
= 1343 591
imp 1392 1728
imp 2583 89
imp 2584 89
imp 1906 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2581 2602
imp 2603 89
imp 2577 2604
imp 2605 89
imp 2606 2310
imp 2607 89
imp 2608 89
imp 1392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1452
all 2618
all 2619
= 18 112
imp 1880 2621
imp 132 1571
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1880 444
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
imp 2232 89
all 2638
imp 2639 89
imp 2640 2153
+ 1796 1
= 2642 51
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 127
imp 2651 89
all 2652
imp 2653 89
= 17 0
imp 2654 2655
= 1577 127
* 59 584
= 2658 17
imp 2659 89
imp 1109 2660
imp 2661 89
imp 2662 89
imp 1648 2663
imp 2664 89
imp 2665 89
imp 1368 2666
imp 2667 89
imp 2668 89
imp 2657 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 707 2683
imp 2684 89
imp 2656 2685
imp 2686 89
imp 2687 89
imp 2650 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2168 2191
imp 2693 2694
all 2695
all 2696
all 2697
all 2698
imp 2654 1571
imp 1368 1657
imp 2701 89
imp 2702 89
imp 2657 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 707 2717
imp 2718 89
imp 2700 2719
imp 2720 89
imp 2721 89
imp 2650 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 104
imp 2693 2728
all 2729
all 2730
all 2731
all 2732
+ 762 591
= 231 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 231 2739
imp 2738 2740
+ 2734 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 191
imp 2747 89
imp 2741 2748
imp 2749 89
= 7 591
imp 2751 89
all 2752
imp 2753 89
imp 2754 1571
+ 591 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
+ 1004 112
= 2761 127
= 634 1232
imp 2763 89
all 2764
imp 2765 89
+ 1237 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1228 2775
imp 2776 89
imp 2777 89
imp 254 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1654
imp 2787 89
imp 2788 89
imp 1368 2789
imp 2790 89
imp 2791 89
imp 2762 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2755 2808
imp 2809 89
imp 2810 89
imp 2750 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2528
imp 2817 89
imp 2818 89
imp 1204 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2308 2309
imp 2226 2828
imp 2827 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 2740 89
all 2836
imp 2837 89
imp 2838 2228
+ 2739 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 191
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 584
imp 2849 89
all 2850
imp 2851 89
imp 2852 1571
= 1214 5
imp 2854 89
all 2855
imp 2856 89
= 1219 127
imp 1294 1654
imp 2859 89
imp 2860 89
imp 1368 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2857 2878
imp 2879 89
imp 2853 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 112 59
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
imp 1075 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 737 274
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
= 2248 112
imp 2907 89
all 2908
imp 2909 89
= 2253 584
imp 2278 1728
imp 2912 89
imp 2913 89
imp 1180 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 2890
imp 2936 89
imp 2937 89
imp 1075 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2168 2946
imp 2901 2947
all 2948
all 2949
all 2950
all 2951
+ 274 0
= 231 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 231 2958
imp 2957 2959
+ 2953 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 1340 1571
imp 1392 1654
imp 2971 89
imp 2972 89
imp 1368 2973
imp 2974 89
imp 2975 89
imp 1344 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 97 2990
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
imp 2969 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2310
imp 3001 89
imp 3002 89
imp 1392 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1452
all 3012
all 3013
imp 2087 191
imp 2117 2061
imp 3016 89
imp 3017 89
imp 2093 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2092 3032
imp 3033 89
imp 3015 3034
imp 3035 89
* 373 5
* 1 168
= 3037 3038
imp 3036 3039
imp 1954 3040
all 3041
all 3042
all 3043
all 3044
+ 127 51
s 3046
+ 3047 1
+ 112 51
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
+ 3049 1
= 3055 3046
imp 3056 89
all 3057
imp 3058 89
+ 584 51
+ 3060 112
+ 591 51
= 3061 3062
+ 1266 51
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 924
all 3069
all 3070
+ 1004 51
s 3072
* 3073 5
s 3074
= 1012 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 274
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 254 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1145 51
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 924
all 3106
all 3107
+ 795 51
s 3109
* 3110 5
s 3111
= 634 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3108 3126
imp 3127 89
imp 3128 89
imp 254 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1728
imp 3138 89
imp 3139 89
imp 3100 3140
imp 3141 89
imp 3142 89
imp 3063 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3059 3157
imp 3158 89
imp 3054 3159
imp 3160 89
* 3049 5
+ 17 51
* 1 3163
= 3162 3164
imp 3161 3165
imp 1954 3166
all 3167
all 3168
all 3169
all 3170
= 169 3109
imp 3172 89
all 3173
imp 3174 89
imp 3175 924
all 3176
all 3177
s 3062
* 3179 5
s 3180
= 634 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 254 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 274 51
= 3208 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
+ 3209 1
= 3215 3060
imp 3216 89
all 3217
imp 3218 89
+ 762 51
+ 3220 112
= 3221 3109
+ 1258 51
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 924
all 3228
all 3229
s 3064
* 3231 5
s 3232
= 1012 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 274
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 254 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 1229 51
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 924
all 3264
all 3265
s 3101
* 3267 5
s 3268
= 634 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 254 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1728
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
imp 3222 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3219 3314
imp 3315 89
imp 3214 3316
imp 3317 89
imp 3318 2890
imp 3319 89
imp 3320 89
imp 3206 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 861 1
= 3330 274
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 2248 584
imp 3336 89
all 3337
imp 3338 89
= 2253 795
= 1012 1269
imp 3341 89
all 3342
imp 3343 89
+ 1274 274
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1265 3353
imp 3354 89
imp 3355 89
imp 254 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2914
imp 3365 89
imp 3366 89
imp 3340 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3339 3381
imp 3382 89
imp 3335 3383
imp 3384 89
imp 3385 2310
imp 3386 89
imp 3387 89
imp 1075 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
* 3049 1
= 5 3397
imp 3396 3398
imp 3329 3399
all 3400
all 3401
all 3402
all 3403
imp 201 994
all 3405
all 3406
all 3407
imp 2564 2310
imp 3409 89
imp 3410 89
imp 2226 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 191
imp 1841 3420
all 3421
all 3422
all 3423
= 169 1153
imp 3425 89
all 3426
imp 3427 89
imp 3428 924
all 3429
all 3430
s 1048
* 3432 5
s 3433
= 634 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 127
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 254 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 231 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 231 3465
imp 3464 3466
+ 3460 1
= 3468 51
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 861
imp 3477 89
all 3478
imp 3479 89
imp 3480 1571
= 3330 5
imp 3482 89
all 3483
imp 3484 89
+ 1153 112
= 3486 127
s 1258
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 924
all 3493
all 3494
s 1267
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 254 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 1654
imp 3524 89
imp 3525 89
imp 1368 3526
imp 3527 89
imp 3528 89
imp 3487 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3485 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
imp 3476 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2890
imp 3554 89
imp 3555 89
imp 3459 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 2888 2310
imp 3565 89
imp 3566 89
imp 1075 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 2157 1
= 5 3576
imp 3575 3577
imp 3564 3578
all 3579
all 3580
all 3581
all 3582
imp 3575 108
imp 2423 3584
all 3585
all 3586
all 3587
all 3588
= 634 2438
imp 3590 89
all 3591
imp 3592 89
+ 2443 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 2436 3602
imp 3603 89
imp 3604 89
imp 254 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3553 2310
imp 3614 89
imp 3615 89
imp 3459 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 186
imp 3613 3625
imp 565 3626
imp 432 3627
all 3628
all 3629
all 3630
all 3631
= 239 112
imp 3633 89
all 3634
imp 3635 89
imp 3575 186
imp 2423 3637
imp 3636 3638
imp 432 3639
all 3640
all 3641
all 3642
all 3643
+ 795 238
= 169 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 924
all 3650
all 3651
+ 591 238
s 3653
* 3654 5
s 3655
= 634 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 127
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
imp 3669 89
imp 3652 3670
imp 3671 89
imp 3672 89
imp 254 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
+ 584 238
+ 3062 3682
= 231 3683
imp 3684 89
all 3685
imp 3686 89
+ 274 238
+ 3060 3688
= 231 3689
imp 3687 3690
+ 3683 1
= 3692 51
imp 3693 89
all 3694
imp 3695 89
imp 3696 191
imp 3697 89
imp 3691 3698
imp 3699 89
= 7 3682
imp 3701 89
all 3702
imp 3703 89
imp 3704 1571
+ 3682 1
= 3706 5
imp 3707 89
all 3708
imp 3709 89
+ 3645 112
= 3711 127
+ 1258 238
= 169 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 924
all 3718
all 3719
+ 1266 238
s 3721
* 3722 5
s 3723
= 634 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 127
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 89
imp 3720 3738
imp 3739 89
imp 3740 89
imp 254 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 1654
imp 3750 89
imp 3751 89
imp 1368 3752
imp 3753 89
imp 3754 89
imp 3712 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3710 3769
imp 3770 89
imp 3705 3771
imp 3772 89
imp 3773 89
imp 3700 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 2310
imp 3780 89
imp 3781 89
imp 3681 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
= 169 3653
imp 3791 89
all 3792
imp 3793 89
* 5 3220
s 3795
+ 3796 1
= 3797 280
imp 3798 89
all 3799
imp 3800 89
+ 285 3795
= 127 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 273 3809
imp 3794 3810
all 3811
all 3812
s 3688
* 3814 5
s 3815
= 634 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 127
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
imp 3829 89
imp 3813 3830
imp 3831 89
imp 3832 89
imp 254 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
+ 112 238
= 239 3842
imp 3843 89
all 3844
imp 3845 89
= 231 3046
imp 3847 89
all 3848
imp 3849 89
= 231 3209
imp 3851 89
all 3852
imp 3853 89
+ 127 238
= 239 3855
imp 3856 89
all 3857
imp 3858 89
+ 762 238
= 169 3860
imp 3861 89
all 3862
imp 3863 89
* 5 3109
s 3865
+ 3866 1
= 3867 280
imp 3868 89
all 3869
imp 3870 89
+ 285 3865
= 127 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 273 3879
imp 3864 3880
all 3881
all 3882
s 3682
* 3884 5
s 3885
= 1012 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 274
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
imp 3883 3900
imp 3901 89
imp 3902 89
imp 254 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
+ 1004 238
= 169 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 924
all 3917
all 3918
s 3860
* 3920 5
s 3921
= 634 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 127
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
imp 3935 89
imp 3919 3936
imp 3937 89
imp 3938 89
imp 254 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
+ 3220 3653
= 231 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 3684
+ 3948 1
= 3954 51
imp 3955 89
all 3956
imp 3957 89
imp 3958 191
imp 3959 89
imp 3953 3960
imp 3961 89
= 7 3653
imp 3963 89
all 3964
imp 3965 89
imp 3966 1571
+ 3653 1
= 3968 5
imp 3969 89
all 3970
imp 3971 89
+ 3912 112
= 3973 127
+ 1221 238
= 169 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 924
all 3980
all 3981
+ 1229 238
s 3983
* 3984 5
s 3985
= 634 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 127
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
imp 3999 89
imp 3982 4000
imp 4001 89
imp 4002 89
imp 254 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 1654
imp 4012 89
imp 4013 89
imp 1368 4014
imp 4015 89
imp 4016 89
imp 3974 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3972 4031
imp 4032 89
imp 3967 4033
imp 4034 89
imp 4035 89
imp 3962 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 2310
imp 4042 89
imp 4043 89
imp 3947 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
= 737 5
imp 4053 89
all 4054
imp 4055 89
imp 4052 4056
imp 3911 4057
imp 3859 4058
imp 3854 4059
= 231 3060
imp 4061 89
all 4062
imp 4063 89
= 239 3688
imp 4065 89
all 4066
imp 4067 89
* 5 3072
s 4069
+ 4070 1
= 4071 280
imp 4072 89
all 4073
imp 4074 89
+ 285 4069
= 127 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 273 4083
imp 3649 4084
all 4085
all 4086
imp 4087 3670
imp 4088 89
imp 4089 89
imp 254 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
+ 1145 238
= 169 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 924
all 4104
all 4105
s 3645
* 4107 5
s 4108
= 634 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 127
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
imp 4122 89
imp 4106 4123
imp 4124 89
imp 4125 89
imp 254 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
+ 3109 3860
= 231 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 3949
+ 4135 1
= 4141 51
imp 4142 89
all 4143
imp 4144 89
imp 4145 191
imp 4146 89
imp 4140 4147
imp 4148 89
= 7 3860
imp 4150 89
all 4151
imp 4152 89
imp 4153 1571
+ 3860 1
= 4155 5
imp 4156 89
all 4157
imp 4158 89
+ 4099 112
= 4160 127
v n16
+ 4162 238
= 169 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 924
all 4168
all 4169
s 3713
* 4171 5
s 4172
= 634 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 127
= 17 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
imp 4186 89
imp 4170 4187
imp 4188 89
imp 4189 89
imp 254 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 1654
imp 4199 89
imp 4200 89
imp 1368 4201
imp 4202 89
imp 4203 89
imp 4161 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4159 4218
imp 4219 89
imp 4154 4220
imp 4221 89
imp 4222 89
imp 4149 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 2310
imp 4229 89
imp 4230 89
imp 4134 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 186
imp 4098 4240
imp 4068 4241
imp 4064 4242
all 4243
= 231 3062
imp 4245 89
all 4246
imp 4247 89
* 5 3101
s 4249
+ 4250 1
= 4251 280
imp 4252 89
all 4253
imp 4254 89
+ 285 4249
= 127 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 273 4263
imp 1482 4264
all 4265
all 4266
imp 4267 1536
imp 4268 89
imp 4269 89
imp 254 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
+ 3072 584
= 231 4279
imp 4280 89
all 4281
imp 4282 89
+ 3109 274
= 231 4284
imp 4283 4285
+ 4279 1
= 4287 51
imp 4288 89
all 4289
imp 4290 89
imp 4291 191
imp 4292 89
imp 4286 4293
imp 4294 89
imp 4295 2883
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 2310
imp 4301 89
imp 4302 89
imp 1075 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 186
imp 4278 4312
imp 3636 4313
imp 4248 4314
all 4315
all 4316
+ 17 238
hyp
spec 3643 3049 4319
spec 4317 4318 4320
spec 4244 5 4321
spec 4060 1 4322
= 231 51
imp 4324 89
all 4325
imp 4326 89
imp 235 235
imp 4327 4328
imp 108 235
imp 319 4330
all 4331
spec 125 51 4319
spec 4332 51 4333
spec 4329 3049 4334
= 51 51
= 51 1
imp 4337 235
spec 110 51 4319
spec 4338 51 4339
refl 51
law 4341
mp 4336 4340 4342
mp 4327 4335 4343
= 634 3046
imp 4345 89
all 4346
imp 4347 89
= 231 633
imp 4349 89
all 4350
imp 4351 89
= 231 635
imp 4353 89
all 4354
imp 4355 89
= 1012 5
imp 4357 89
all 4358
imp 4359 89
imp 4360 235
imp 4356 4361
spec 4332 373 4333
spec 4362 3049 4363
spec 314 112 4319
mp 4352 4364 4365
= 373 3049
= 633 1
imp 4368 4360
spec 110 373 4319
spec 4369 3049 4370
+ 51 112
= 1 3046
+ 1 127
= 128 4374
spec 15 112 4319
spec 4375 51 4376
refl 3049
law 4378
subst 4373 3049 4372 4377 4379
= 3046 1
+ 112 0
s 4382
s 2958
= 4384 193
add0 112
law 4386
refl 4383
law 4388
subst 4385 4382 112 4387 4389
addS 112 0
law 4391
subst 4381 4383 373 4390 4392
subst 4373 3049 373 4393 4379
subst 4368 3049 4372 4377 4394
subst 4368 4372 3049 4380 4395
mp 4367 4371 4396
mp 4348 4366 4397
mp 3850 4344 4398
mp 3850 4323 4399
+ 238 17
= 4401 4318
spec 3844 17 4319
+ 238 112
= 4404 1
+ 51 17
+ 51 4406
= 1 3842
= 3842 1
+ 51 51
+ 17 4410
+ 112 4410
= 4412 1
+ 51 3163
+ 51 3049
= 4415 231
+ 1 112
= 113 4417
spec 15 17 4319
spec 4418 51 4419
refl 4414
law 4421
subst 4416 3163 4406 4420 4422
+ 112 231
+ 51 113
= 4424 4425
+ 127 8
+ 5 128
= 4427 4428
all 4429
spec 34 17 4319
spec 4430 51 4431
spec 4426 51 4432
subst 4413 4414 4407 4423 4433
= 3842 113
= 1 4410
= 4410 1
+ 51 0
s 4438
= 4439 193
add0 51
law 4441
refl 4439
law 4443
subst 4440 4438 51 4442 4444
addS 51 0
law 4446
subst 4437 4439 238 4445 4447
refl 4410
law 4449
subst 4436 4410 238 4448 4450
refl 4318
law 4452
subst 4435 238 4410 4451 4453
subst 4409 4411 4407 4434 4454
subst 4408 4318 4407 4455 4453
+ 4410 17
+ 4410 1
+ 51 231
= 4458 4459
+ 51 5
+ 4461 1
+ 51 8
= 4462 4463
all 4464
spec 23 51 4319
spec 4465 51 4466
spec 4460 17 4467
= 4404 4417
refl 4401
law 4470
subst 4469 238 4410 4451 4471
subst 4405 4457 4407 4468 4472
subst 4405 4407 4318 4456 4473
mp 4402 4403 4474
intro 4475
mp 3846 4400 4476
mp 3841 4477 4319
mp 3790 4478 4319
intro 4479
intro 4480
gen 4481
gen 4482
gen 4483
gen 4484
intro 4485
= 112 193
imp 4487 89
all 4488
spec 236 17 4319
= 231 238
imp 4491 89
all 4492
imp 4493 89
= 239 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 235
imp 4494 4499
spec 4332 238 4333
spec 4500 17 4501
spec 102 51 4319
mp 4494 4502 4503
mp 3636 4504 4319
mp 565 4490 4505
imp 2433 924
all 4507
all 4508
imp 4509 3602
imp 4510 89
imp 4511 89
imp 254 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
+ 762 633
= 231 4521
imp 4522 89
all 4523
imp 4524 89
+ 591 373
= 231 4526
imp 4525 4527
+ 4521 1
= 4529 51
imp 4530 89
all 4531
imp 4532 89
imp 4533 191
imp 4534 89
imp 4528 4535
imp 4536 89
= 7 633
imp 4538 89
all 4539
imp 4540 89
imp 4541 1571
= 634 5
imp 4543 89
all 4544
imp 4545 89
= 1688 127
imp 1724 1654
imp 4548 89
imp 4549 89
imp 1368 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4546 4567
imp 4568 89
imp 4542 4569
imp 4570 89
imp 4571 89
imp 4537 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 2890
imp 4578 89
imp 4579 89
imp 4520 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
= 169 635
imp 4589 89
all 4590
imp 4591 89
* 5 795
s 4593
+ 4594 1
= 4595 280
imp 4596 89
all 4597
imp 4598 89
+ 285 4593
= 127 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 273 4607
imp 4592 4608
all 4609
all 4610
s 373
* 4612 5
s 4613
= 1012 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 274
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 89
imp 4611 4628
imp 4629 89
imp 4630 89
imp 254 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
= 231 274
imp 4640 89
all 4641
imp 4642 89
= 231 584
imp 4644 89
all 4645
imp 4646 89
* 5 1004
s 4648
+ 4649 1
= 4650 280
imp 4651 89
all 4652
imp 4653 89
+ 285 4648
= 127 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 273 4662
imp 865 4663
all 4664
all 4665
= 3330 874
imp 4667 89
all 4668
imp 4669 89
+ 879 584
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4670 4676
imp 4677 89
imp 4678 89
imp 4666 4679
imp 4680 89
imp 4681 89
imp 254 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
= 169 1013
imp 4691 89
all 4692
imp 4693 89
imp 4694 924
all 4695
all 4696
s 861
* 4698 5
s 4699
= 634 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 127
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
imp 4713 89
imp 4697 4714
imp 4715 89
imp 4716 89
imp 254 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
+ 795 635
= 231 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 4522
+ 4726 1
= 4732 51
imp 4733 89
all 4734
imp 4735 89
imp 4736 191
imp 4737 89
imp 4731 4738
imp 4739 89
= 7 635
imp 4741 89
all 4742
imp 4743 89
imp 4744 1571
+ 1013 112
= 4746 127
= 634 1770
imp 4748 89
all 4749
imp 4750 89
+ 1775 127
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4759 89
imp 1767 4760
imp 4761 89
imp 4762 89
imp 254 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 1654
imp 4772 89
imp 4773 89
imp 1368 4774
imp 4775 89
imp 4776 89
imp 4747 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4360 4791
imp 4792 89
imp 4745 4793
imp 4794 89
imp 4795 89
imp 4740 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 2310
imp 4802 89
imp 4803 89
imp 4725 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 4546
imp 4690 4813
imp 319 4814
imp 4647 4815
= 231 591
imp 4817 89
all 4818
imp 4819 89
* 5 1145
s 4821
+ 4822 1
= 4823 280
imp 4824 89
all 4825
imp 4826 89
+ 285 4821
= 127 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 273 4835
imp 2433 4836
all 4837
all 4838
imp 4839 3602
imp 4840 89
imp 4841 89
imp 254 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
+ 1004 861
= 231 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 4727
+ 4851 1
= 4857 51
imp 4858 89
all 4859
imp 4860 89
imp 4861 191
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4865 3548
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 2310
imp 4871 89
imp 4872 89
imp 3459 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 186
imp 4850 4882
imp 565 4883
imp 4820 4884
all 4885
= 231 762
imp 4887 89
all 4888
imp 4889 89
* 5 1266
s 4891
+ 4892 1
= 4893 280
imp 4894 89
all 4895
imp 4896 89
+ 285 4891
= 127 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 273 4905
imp 2433 4906
all 4907
all 4908
imp 4909 3602
imp 4910 89
imp 4911 89
imp 254 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
+ 1145 861
= 231 4921
imp 4922 89
all 4923
imp 4924 89
+ 1004 635
= 231 4926
imp 4925 4927
+ 4921 1
= 4929 51
imp 4930 89
all 4931
imp 4932 89
imp 4933 191
imp 4934 89
imp 4928 4935
imp 4936 89
imp 4937 3548
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 2310
imp 4943 89
imp 4944 89
imp 3459 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 186
imp 4920 4954
imp 565 4955
imp 4890 4956
all 4957
all 4958
spec 3631 127 4319
spec 4959 1 4960
spec 4886 17 4961
spec 4816 5 4962
mp 4643 4963 4319
= 239 6
imp 4965 89
all 4966
imp 4967 89
imp 4968 235
spec 342 51 4319
spec 4969 1 4970
subst 4498 112 193 4319 4319
mp 4968 4971 4972
mp 235 4964 4973
imp 583 4663
all 4975
all 4976
s 3037
= 3330 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 584
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
imp 4991 89
imp 4977 4992
imp 4993 89
imp 4994 89
imp 254 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
subst 5003 112 193 4319 4319
mp 4639 4974 5004
+ 795 127
= 231 5006
imp 5007 89
all 5008
imp 5009 89
= 231 2253
imp 5010 5011
+ 5006 1
= 5013 51
imp 5014 89
all 5015
imp 5016 89
imp 5017 191
imp 5018 89
imp 5012 5019
imp 5020 89
imp 5021 2722
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 2528
imp 5027 89
imp 5028 89
imp 1547 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
subst 5037 112 193 4319 4319
mp 4588 5005 5038
mp 1841 4319 5039
intro 5040
gen 5041
mp 4489 4506 5042
intro 5043
dne 5044
intro 5045
intro 5046
intro 5047
intro 5048
gen 5049
gen 5050
gen 5051
gen 5052
mp 3644 4486 5053
intro 5054
imp 1079 4608
all 5056
all 5057
imp 5058 1098
imp 5059 89
imp 5060 89
imp 254 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 755 4663
all 5072
all 5073
imp 5074 849
imp 5075 89
imp 5076 89
imp 254 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
spec 907 112 4319
spec 5088 17 5089
+ 795 762
= 231 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 2735
+ 5091 1
= 5097 51
imp 5098 89
all 5099
imp 5100 89
imp 5101 191
imp 5102 89
imp 5096 5103
imp 5104 89
= 7 762
imp 5106 89
all 5107
imp 5108 89
imp 5109 1571
+ 762 1
= 5111 5
imp 5112 89
all 5113
imp 5114 89
+ 1145 112
= 5116 127
= 169 4162
imp 5118 89
all 5119
imp 5120 89
imp 5121 924
all 5122
all 5123
* 3488 5
s 5125
= 634 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 127
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5124 5140
imp 5141 89
imp 5142 89
imp 254 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 1654
imp 5152 89
imp 5153 89
imp 1368 5154
imp 5155 89
imp 5156 89
imp 5117 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5115 5171
imp 5172 89
imp 5110 5173
imp 5174 89
imp 5175 89
imp 5105 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 2310
imp 5182 89
imp 5183 89
imp 1930 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
+ 1004 274
= 231 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 5007
+ 5195 1
= 5201 51
imp 5202 89
all 5203
imp 5204 89
imp 5205 191
imp 5206 89
imp 5200 5207
imp 5208 89
imp 5209 2303
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 2310
imp 5215 89
imp 5216 89
imp 2226 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
spec 2325 127 4319
spec 5228 112 5229
* 584 17
s 5231
+ 5232 1
= 5233 112
imp 5234 89
all 5235
imp 5236 89
= 634 5232
imp 5238 89
all 5239
imp 5240 89
* 591 112
s 5242
= 1012 5243
imp 5244 89
all 5245
imp 5246 89
+ 5243 1
= 5248 5
imp 5249 89
all 5250
imp 5251 89
imp 5252 4360
imp 5247 5253
= 3330 17
imp 5255 89
all 5256
imp 5257 89
imp 108 3485
imp 5258 5259
all 5260
* 274 5
s 5262
spec 125 373 4319
spec 5261 5263 5264
spec 5254 17 5265
= 373 5263
spec 4369 5263 4370
= 633 193
= 127 1
= 1 5231
* 584 1
* 1 584
= 5272 5273
spec 66 274 4319
spec 5274 5 5275
refl 5262
law 5277
subst 5271 5262 275 5276 5278
imp 3428 4663
all 5280
all 5281
= 3330 3434
imp 5283 89
all 5284
imp 5285 89
+ 3439 584
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 5282 5295
imp 5296 89
imp 5297 89
imp 254 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 1044 4663
all 5307
all 5308
imp 5309 1064
imp 5310 89
imp 5311 89
imp 254 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 1008 4836
all 5321
all 5322
imp 5323 1029
imp 5324 89
imp 5325 89
imp 254 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
= 169 1621
imp 5335 89
all 5336
imp 5337 89
imp 5338 4836
all 5339
all 5340
s 1013
* 5342 5
s 5343
= 737 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 112
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
imp 5357 89
imp 5341 5358
imp 5359 89
imp 5360 89
imp 254 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
* 17 584
= 1 5370
imp 5369 5371
imp 5334 5372
imp 1149 4906
all 5374
all 5375
imp 5376 1919
imp 5377 89
imp 5378 89
imp 254 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 2027 4906
all 5388
all 5389
= 737 2033
imp 5391 89
all 5392
imp 5393 89
+ 2038 112
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5394 5400
imp 5401 89
imp 5402 89
imp 5390 5403
imp 5404 89
imp 5405 89
imp 254 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 1 830
imp 5414 5415
imp 5387 5416
all 5417
* 5 1229
s 5419
+ 5420 1
= 5421 280
imp 5422 89
all 5423
imp 5424 89
+ 285 5419
= 127 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 273 5433
imp 1482 5434
all 5435
all 5436
imp 5437 1536
imp 5438 89
imp 5439 89
imp 254 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 2433 5434
all 5449
all 5450
imp 5451 2452
imp 5452 89
imp 5453 89
imp 254 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 1 2371
imp 5462 5463
imp 5448 5464
all 5465
all 5466
spec 2470 274 4319
spec 5467 127 5468
spec 5418 5 5469
spec 5373 112 5470
mp 5320 5471 4319
mp 5306 5472 4319
subst 5270 275 5262 5279 5473
refl 373
law 5475
subst 5269 112 5262 5474 5476
mp 5267 5268 5477
mp 5241 5266 5478
* 2227 5
+ 5480 1
= 5481 112
imp 5482 89
all 5483
imp 5484 89
= 5233 5480
imp 5486 89
all 5487
imp 5488 89
* 2739 17
= 5248 5490
imp 5491 89
all 5492
imp 5493 89
+ 5490 1
= 5495 5
imp 5496 89
all 5497
imp 5498 89
imp 5499 5252
imp 5494 5500
* 762 127
s 5502
+ 5503 1
= 5504 17
imp 5505 89
all 5506
imp 5507 89
= 5504 5
imp 5509 89
all 5510
imp 5511 89
imp 108 5512
imp 5508 5513
all 5514
* 1796 1
spec 125 5263 4319
spec 5515 5516 5517
spec 5501 17 5518
= 3330 2227
imp 5520 89
all 5521
imp 5522 89
= 1207 2739
imp 5524 89
all 5525
imp 5526 89
* 2739 5
= 5248 5528
imp 5529 89
all 5530
imp 5531 89
imp 121 5532
imp 565 5533
imp 5527 5534
+ 1013 1
= 5536 2734
imp 5537 89
all 5538
imp 5539 89
* 762 17
s 5541
+ 5542 1
* 2734 5
= 5543 5544
imp 5545 89
all 5546
imp 5547 89
imp 108 5548
imp 319 5549
imp 5540 5550
all 5551
+ 1153 1
= 5553 112
imp 5554 89
all 5555
imp 5556 89
* 795 17
s 5558
+ 5559 1
= 5560 148
imp 5561 89
all 5562
imp 5563 89
imp 108 5564
imp 319 5565
imp 5557 5566
all 5567
all 5568
spec 2483 274 4319
spec 5569 1796 5570
spec 5552 5 5571
spec 5535 1 5572
+ 0 584
s 5574
+ 5575 1
= 5576 2227
imp 5577 89
all 5578
imp 5579 89
= 3330 5575
imp 5581 89
all 5582
imp 5583 89
+ 0 591
s 5585
= 1207 5586
imp 5587 89
all 5588
imp 5589 89
+ 5586 1
= 5591 5
imp 5592 89
all 5593
imp 5594 89
= 1207 5
imp 5596 89
all 5597
imp 5598 89
imp 5595 5599
imp 5590 5600
= 5536 17
imp 5602 89
all 5603
imp 5604 89
= 5536 5
imp 5606 89
all 5607
imp 5608 89
imp 108 5609
imp 5605 5610
all 5611
+ 0 274
s 5613
spec 125 635 4319
spec 5612 5614 5615
spec 5601 1796 5616
= 635 5614
= 861 1
imp 5619 5599
spec 110 635 4319
spec 5620 5614 5621
+ 51 274
= 1 5575
= 5575 1
+ 1 584
= 1214 5626
spec 15 274 4319
spec 5627 51 5628
= 1 3060
= 3060 1
s 2953
+ 584 0
s 5633
= 5634 193
add0 274
law 5636
refl 5632
law 5638
subst 5635 2953 274 5637 5639
addS 274 0
law 5641
subst 5631 5632 635 5640 5642
refl 3209
law 5644
subst 5630 3209 635 5643 5645
= 5575 193
spec 3 274 4319
refl 5614
law 5649
subst 5647 5613 274 5648 5650
subst 5625 635 3209 5646 5651
subst 5625 3209 5623 5629 5652
subst 5624 5614 5623 5653 5650
subst 5619 3209 5623 5629 5646
subst 5619 5623 5614 5654 5655
mp 5618 5622 5656
mp 5584 5617 5657
+ 274 584
+ 5659 1
= 5660 2227
imp 5661 89
all 5662
imp 5663 89
= 5576 5659
imp 5665 89
all 5666
imp 5667 89
+ 584 591
= 5591 5669
imp 5670 89
all 5671
imp 5672 89
+ 5669 1
= 5674 5
imp 5675 89
all 5676
imp 5677 89
imp 5678 5595
imp 5673 5679
+ 0 762
s 5681
+ 5682 1
= 5683 17
imp 5684 89
all 5685
imp 5686 89
= 5683 5
imp 5688 89
all 5689
imp 5690 89
imp 108 5691
imp 5687 5692
all 5693
+ 127 274
spec 125 5614 4319
spec 5694 5695 5696
spec 5680 1796 5697
= 1214 584
imp 5699 89
all 5700
imp 5701 89
+ 584 5
= 5591 5703
imp 5704 89
all 5705
imp 5706 89
imp 2760 5707
imp 4647 5708
+ 0 17
s 5710
+ 5711 1
+ 591 5
= 5712 5713
imp 5714 89
all 5715
imp 5716 89
imp 108 5717
imp 4820 5718
all 5719
= 5712 135
imp 5721 89
all 5722
imp 5723 89
imp 108 5724
imp 565 5725
all 5726
all 5727
spec 2495 0 4319
spec 5728 127 5729
spec 5720 274 5730
spec 5709 274 5731
mp 4643 5732 4319
spec 92 274 4319
mp 5702 5733 5734
mp 5668 5698 5735
= 5695 1796
= 5659 1
imp 5738 5678
spec 110 5695 4319
spec 5739 1796 5740
= 1 2227
spec 5627 127 5628
refl 1796
law 5744
subst 5742 1796 5695 5743 5745
mp 5737 5741 5746
mp 5664 5736 5747
mp 5580 5658 5748
mp 5523 5573 5749
= 737 1015
imp 5751 89
all 5752
imp 5753 89
+ 1020 112
= 17 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
imp 5323 5763
imp 5764 89
imp 5765 89
imp 254 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 235
imp 755 4906
all 5776
all 5777
imp 5778 849
imp 5779 89
imp 5780 89
imp 254 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 235
all 5790
spec 2500 274 4319
mp 4647 5792 4319
spec 5791 127 5793
spec 5775 5 5794
mp 5320 5795 4319
mp 319 5750 5796
+ 1004 795
= 231 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 5092
+ 5798 1
= 5804 51
imp 5805 89
all 5806
imp 5807 89
imp 5808 191
imp 5809 89
imp 5803 5810
imp 5811 89
= 7 795
imp 5813 89
all 5814
imp 5815 89
imp 5816 1571
+ 795 1
= 5818 5
imp 5819 89
all 5820
imp 5821 89
+ 1266 112
= 5823 127
v n17
= 169 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 924
all 5830
all 5831
s 1221
* 5833 5
s 5834
= 634 5835
imp 5836 89
all 5837
imp 5838 89
* 1 5835
+ 5840 127
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
imp 5848 89
imp 5832 5849
imp 5850 89
imp 5851 89
imp 254 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 1654
imp 5861 89
imp 5862 89
imp 1368 5863
imp 5864 89
imp 5865 89
imp 5824 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5822 5880
imp 5881 89
imp 5817 5882
imp 5883 89
imp 5884 89
imp 5812 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 2310
imp 5891 89
imp 5892 89
imp 1648 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 121
imp 5334 5902
+ 1145 1004
= 231 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 5799
+ 5904 1
= 5910 51
imp 5911 89
all 5912
imp 5913 89
imp 5914 191
imp 5915 89
imp 5909 5916
imp 5917 89
= 7 1004
imp 5919 89
all 5920
imp 5921 89
imp 5922 1571
+ 1004 1
= 5924 5
imp 5925 89
all 5926
imp 5927 89
+ 1229 112
= 5929 127
v n18
= 169 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 924
all 5936
all 5937
s 4162
* 5939 5
s 5940
= 634 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 127
= 17 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
imp 5954 89
imp 5938 5955
imp 5956 89
imp 5957 89
imp 254 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 1654
imp 5967 89
imp 5968 89
imp 1368 5969
imp 5970 89
imp 5971 89
imp 5930 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5928 5986
imp 5987 89
imp 5923 5988
imp 5989 89
imp 5990 89
imp 5918 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 2310
imp 5997 89
imp 5998 89
imp 2278 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 108
imp 5387 6008
all 6009
+ 1266 584
= 231 6011
imp 6012 89
all 6013
imp 6014 89
+ 1145 274
= 231 6016
imp 6015 6017
+ 6011 1
= 6019 51
imp 6020 89
all 6021
imp 6022 89
imp 6023 191
imp 6024 89
imp 6018 6025
imp 6026 89
imp 6027 2883
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 2310
imp 6033 89
imp 6034 89
imp 1075 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 108
imp 5448 6044
all 6045
all 6046
spec 3588 274 4319
spec 6047 127 6048
spec 6010 5 6049
spec 5903 1 6050
mp 5320 6051 4319
mp 5192 6052 4319
mp 108 5797 6053
mp 5489 5519 6054
= 5516 17
= 5480 1
imp 6057 5499
spec 110 5516 4319
spec 6058 17 6059
= 1 112
+ 795 1013
= 231 6062
imp 6063 89
all 6064
imp 6065 89
+ 762 1048
= 231 6067
imp 6066 6068
+ 6062 1
= 6070 51
imp 6071 89
all 6072
imp 6073 89
imp 6074 191
imp 6075 89
imp 6069 6076
imp 6077 89
= 7 1013
imp 6079 89
all 6080
imp 6081 89
imp 6082 1571
+ 1586 112
= 6084 127
= 169 5939
imp 6086 89
all 6087
imp 6088 89
imp 6089 924
all 6090
all 6091
s 3488
* 6093 5
s 6094
= 634 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 127
= 17 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
imp 6108 89
imp 6092 6109
imp 6110 89
imp 6111 89
imp 254 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 1654
imp 6121 89
imp 6122 89
imp 1368 6123
imp 6124 89
imp 6125 89
imp 6085 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 5609 6140
imp 6141 89
imp 6083 6142
imp 6143 89
imp 6144 89
imp 6078 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 2528
imp 6151 89
imp 6152 89
imp 2058 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
+ 1004 1153
= 231 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 6063
+ 6162 1
= 6168 51
imp 6169 89
all 6170
imp 6171 89
imp 6172 191
imp 6173 89
imp 6167 6174
imp 6175 89
= 7 1153
imp 6177 89
all 6178
imp 6179 89
imp 6180 1571
= 5553 5
imp 6182 89
all 6183
imp 6184 89
+ 1267 112
= 6186 127
s 5825
= 169 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 924
all 6193
all 6194
s 5833
* 6196 5
s 6197
= 634 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 127
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 6195 6212
imp 6213 89
imp 6214 89
imp 254 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 1654
imp 6224 89
imp 6225 89
imp 1368 6226
imp 6227 89
imp 6228 89
imp 6187 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6185 6243
imp 6244 89
imp 6181 6245
imp 6246 89
imp 6247 89
imp 6176 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
= 274 59
imp 6254 89
imp 6253 6255
imp 6256 89
imp 6257 89
imp 1724 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
* 2227 1
= 112 6267
imp 5901 6268
imp 6266 6269
+ 1145 1621
= 231 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 6163
+ 6271 1
= 6277 51
imp 6278 89
all 6279
imp 6280 89
imp 6281 191
imp 6282 89
imp 6276 6283
imp 6284 89
= 7 1621
imp 6286 89
all 6287
imp 6288 89
imp 6289 1571
+ 1621 1
= 6291 5
imp 6292 89
all 6293
imp 6294 89
+ 1230 112
= 6296 127
s 5931
= 169 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 924
all 6303
all 6304
s 5939
* 6306 5
s 6307
= 634 6308
imp 6309 89
all 6310
imp 6311 89
* 1 6308
+ 6313 127
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6312 6319
imp 6320 89
imp 6321 89
imp 6305 6322
imp 6323 89
imp 6324 89
imp 254 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 1654
imp 6334 89
imp 6335 89
imp 1368 6336
imp 6337 89
imp 6338 89
imp 6297 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6295 6353
imp 6354 89
imp 6290 6355
imp 6356 89
imp 6357 89
imp 6285 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 2890
imp 6364 89
imp 6365 89
imp 4771 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
* 2739 1
= 5 6375
imp 6007 6376
imp 6374 6377
all 6378
+ 1266 861
= 231 6380
imp 6381 89
all 6382
imp 6383 89
+ 1145 635
= 231 6385
imp 6384 6386
+ 6380 1
= 6388 51
imp 6389 89
all 6390
imp 6391 89
imp 6392 191
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 3548
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 2890
imp 6402 89
imp 6403 89
imp 3459 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
+ 762 17
* 6413 1
= 5 6414
imp 6043 6415
imp 6412 6416
all 6417
all 6418
spec 3582 274 4319
spec 6419 127 6420
spec 6379 17 6421
spec 6270 1 6422
mp 6161 6423 4319
mp 5192 6424 4319
refl 17
law 6426
subst 6061 17 5516 6425 6427
mp 6056 6060 6428
mp 5485 6055 6429
mp 5237 5479 6430
mp 1875 4319 6431
intro 6432
gen 6433
mp 5194 5230 6434
intro 6435
dne 6436
mp 1841 4319 6437
intro 6438
gen 6439
mp 5071 5090 6440
intro 6441
dne 6442
intro 6443
intro 6444
intro 6445
intro 6446
gen 6447
gen 6448
gen 6449
gen 6450
mp 3632 5055 6451
intro 6452
imp 3624 108
imp 3613 6454
all 6455
all 6456
imp 3587 6457
all 6458
imp 258 845
all 6460
all 6461
imp 6462 1381
imp 6463 89
imp 6464 89
imp 254 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
= 231 5633
imp 6474 89
all 6475
imp 6476 89
imp 6477 2954
+ 5633 1
= 6479 51
imp 6480 89
all 6481
imp 6482 89
imp 6483 191
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6487 2995
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 2310
imp 6493 89
imp 6494 89
imp 1392 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 108
imp 6473 6504
all 6505
all 6506
ind 3587
= 17 1
imp 6509 121
spec 110 5 4319
spec 6510 1 6511
= 1 5
+ 591 0
= 231 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 6474
+ 6514 1
= 6520 51
imp 6521 89
all 6522
imp 6523 89
imp 6524 191
imp 6525 89
imp 6519 6526
imp 6527 89
imp 6528 2995
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 2310
imp 6534 89
imp 6535 89
imp 1392 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 1452
spec 3013 17 4319
spec 6545 1 6546
mp 6503 6547 4319
refl 1
law 6549
subst 6513 1 51 6548 6550
imp 258 2386
all 6552
all 6553
imp 6554 1440
imp 6555 89
imp 6556 89
imp 254 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 1452
spec 2358 17 4319
spec 6566 5 6567
mp 6473 6568 4319
subst 6509 51 1 6551 6569
mp 104 6512 6570
intro 6571
intro 6572
gen 6573
gen 6574
mp 6507 6508 6575
+ 5231 1
= 6577 112
imp 6578 89
all 6579
imp 6580 89
= 128 5231
imp 6582 89
all 6583
imp 6584 89
= 2248 5242
imp 6586 89
all 6587
imp 6588 89
+ 5242 1
= 6590 5
imp 6591 89
all 6592
imp 6593 89
imp 6594 2252
imp 6589 6595
= 1214 17
imp 6597 89
all 6598
imp 6599 89
imp 108 2857
imp 6600 6601
all 6602
spec 125 112 4319
spec 6603 5262 6604
spec 6596 17 6605
= 112 5262
imp 5270 2252
spec 110 112 4319
spec 6608 5262 6609
mp 6607 6610 5474
mp 6585 6606 6611
= 6577 5480
imp 6613 89
all 6614
imp 6615 89
= 6590 5490
imp 6617 89
all 6618
imp 6619 89
imp 5499 6594
imp 6620 6621
+ 5502 1
= 6623 17
imp 6624 89
all 6625
imp 6626 89
= 6623 5
imp 6628 89
all 6629
imp 6630 89
imp 108 6631
imp 6627 6632
all 6633
spec 125 5262 4319
spec 6634 5516 6635
spec 6622 17 6636
= 1214 2227
imp 6638 89
all 6639
imp 6640 89
= 2756 2739
imp 6642 89
all 6643
imp 6644 89
= 6590 5528
imp 6646 89
all 6647
imp 6648 89
imp 121 6649
imp 6645 6650
= 5111 2734
imp 6652 89
all 6653
imp 6654 89
+ 5541 1
= 6656 5544
imp 6657 89
all 6658
imp 6659 89
imp 108 6660
imp 6655 6661
all 6662
= 5818 112
imp 6664 89
all 6665
imp 6666 89
+ 5558 1
= 6668 148
imp 6669 89
all 6670
imp 6671 89
imp 108 6672
imp 6667 6673
all 6674
all 6675
spec 157 274 4319
spec 6676 1796 6677
spec 6663 5 6678
spec 6651 1 6679
= 1796 1796
spec 6639 127 4319
mp 6681 6682 5745
intro 6683
mp 6641 6680 6684
spec 6010 5 4319
spec 5903 1 6686
mp 5320 6687 4319
mp 5192 6688 4319
mp 108 6685 6689
mp 6616 6637 6690
mp 5485 6691 6429
mp 6581 6612 6692
mp 132 4319 6693
intro 6694
gen 6695
mp 5194 5230 6696
intro 6697
dne 6698
mp 117 4319 6699
intro 6700
gen 6701
mp 5071 5090 6702
intro 6703
dne 6704
intro 6705
intro 6706
gen 6707
gen 6708
intro 6709
gen 6710
mp 6459 6576 6711
gen 6712
mp 3589 6453 6713
intro 6714
= 2157 0
imp 6716 89
= 1002 193
imp 6718 89
all 6719
spec 198 2157 4319
mp 6717 6721 4319
* 1002 5
= 17 6723
= 112 1
+ 1 51
* 6726 5
* 1796 17
= 1 6728
* 1 17
+ 5 51
* 6731 17
= 6730 6732
= 1 1796
refl 1002
law 6735
subst 6734 1002 193 4319 6736
* 6 17
= 6738 1
+ 64 5
= 1 6732
= 6732 1
* 231 5
* 4461 17
= 6744 1
+ 5 64
= 25 42
spec 15 5 4319
spec 6747 64 6748
+ 240 64
* 51 17
* 5 17
+ 6751 6752
+ 1 6752
= 6753 6754
spec 56 5 4319
refl 6750
law 6757
subst 6755 240 5 6756 6758
* 4461 1
+ 55 59
= 6760 6761
all 6762
spec 80 51 4319
spec 6763 1 6764
spec 6762 5 6765
subst 6745 6750 6746 6759 6766
subst 6745 6746 6740 6749 6767
= 6732 6730
spec 15 1 4319
spec 14 51 6770
refl 6727
law 6772
subst 6769 6726 231 6771 6773
subst 6742 6743 6740 6768 6774
subst 6741 6727 6740 6775 6773
= 6738 6730
= 6 1
= 1 6731
= 6731 1
+ 1 0
s 6781
+ 5 0
s 6783
= 6784 193
add0 1
law 6786
refl 6782
law 6788
subst 6785 6781 1 6787 6789
addS 1 0
law 6791
subst 6780 6782 193 6790 6792
refl 6726
law 6794
subst 6779 6726 193 6793 6795
subst 6778 6726 231 6771 6796
* 193 5
refl 6798
law 6799
subst 6777 193 231 6797 6800
subst 6739 6743 6740 6768 6801
subst 6739 6740 6727 6776 6802
subst 6733 193 1002 6737 6803
refl 6723
law 6805
subst 6729 6723 6727 6804 6806
= 737 584
imp 6808 89
all 6809
imp 6810 89
imp 6811 191
= 1214 112
imp 6813 89
all 6814
imp 6815 89
= 1219 584
imp 1180 2505
imp 6818 89
imp 6819 89
imp 6817 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6816 6834
imp 6835 89
imp 6812 6836
imp 6837 89
imp 6838 2890
imp 6839 89
imp 6840 89
imp 1204 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
= 169 3072
imp 6850 89
all 6851
imp 6852 89
imp 6853 924
all 6854
all 6855
s 3220
* 6857 5
s 6858
= 634 6859
imp 6860 89
all 6861
imp 6862 89
* 1 6859
+ 6864 127
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
imp 6872 89
imp 6856 6873
imp 6874 89
imp 6875 89
imp 254 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
s 3049
+ 6885 1
= 6886 3060
imp 6887 89
all 6888
imp 6889 89
imp 6890 191
+ 3060 1
= 6892 3049
imp 6893 89
all 6894
imp 6895 89
+ 3109 112
= 6897 3060
= 1012 3112
imp 6899 89
all 6900
imp 6901 89
+ 3117 274
= 17 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6910 89
imp 3108 6911
imp 6912 89
imp 6913 89
imp 254 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
= 634 3233
imp 6923 89
all 6924
imp 6925 89
+ 3238 127
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 6934 89
imp 3230 6935
imp 6936 89
imp 6937 89
imp 254 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 1728
imp 6947 89
imp 6948 89
imp 6922 6949
imp 6950 89
imp 6951 89
imp 6898 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6896 6966
imp 6967 89
imp 6891 6968
imp 6969 89
imp 6970 2528
imp 6971 89
imp 6972 89
imp 6884 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
= 3048 3062
imp 6982 89
all 6983
imp 6984 89
imp 6985 191
+ 3062 1
= 6987 3046
imp 6988 89
all 6989
imp 6990 89
+ 3072 112
= 6992 3062
+ 1221 51
= 169 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 924
all 6999
all 7000
s 3259
* 7002 5
s 7003
= 634 7004
imp 7005 89
all 7006
imp 7007 89
* 1 7004
+ 7009 127
= 17 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7008 7015
imp 7016 89
imp 7017 89
imp 7001 7018
imp 7019 89
imp 7020 89
imp 254 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 1728
imp 7030 89
imp 7031 89
imp 3100 7032
imp 7033 89
imp 7034 89
imp 6993 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 6991 7049
imp 7050 89
imp 6986 7051
imp 7052 89
imp 7053 6255
imp 7054 89
imp 7055 89
imp 3137 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
= 634 591
imp 7065 89
all 7066
imp 7067 89
imp 7068 191
= 2756 127
imp 7070 89
all 7071
imp 7072 89
= 2761 591
imp 2786 1728
imp 7075 89
imp 7076 89
imp 1906 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7073 7094
imp 7095 89
imp 7069 7096
imp 7097 89
imp 7098 2310
imp 7099 89
imp 7100 89
imp 1930 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
* 6731 1
= 112 7110
imp 7109 7111
imp 7064 7112
= 634 3075
imp 7114 89
all 7115
imp 7116 89
+ 3080 127
= 17 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
imp 7125 89
imp 3071 7126
imp 7127 89
imp 7128 89
imp 254 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
s 3209
+ 7138 1
= 7139 3220
imp 7140 89
all 7141
imp 7142 89
imp 7143 191
+ 3220 1
= 7145 3209
imp 7146 89
all 7147
imp 7148 89
+ 3101 112
= 7150 3220
= 1012 3269
imp 7152 89
all 7153
imp 7154 89
+ 3274 274
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 3266 7164
imp 7165 89
imp 7166 89
imp 254 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
+ 4162 51
= 169 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 924
all 7181
all 7182
s 3223
* 7184 5
s 7185
= 634 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 127
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 89
imp 7183 7200
imp 7201 89
imp 7202 89
imp 254 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 1728
imp 7212 89
imp 7213 89
imp 7175 7214
imp 7215 89
imp 7216 89
imp 7151 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7149 7231
imp 7232 89
imp 7144 7233
imp 7234 89
imp 7235 2890
imp 7236 89
imp 7237 89
imp 7137 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
= 1012 762
imp 7247 89
all 7248
imp 7249 89
imp 7250 191
= 5111 274
imp 7252 89
all 7253
imp 7254 89
= 5116 762
imp 5151 1728
imp 7257 89
imp 7258 89
imp 1613 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7255 7276
imp 7277 89
imp 7251 7278
imp 7279 89
imp 7280 2310
imp 7281 89
imp 7282 89
imp 1648 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
* 3163 1
= 5 7292
imp 7291 7293
imp 7246 7294
all 7295
spec 3403 1 4319
spec 3402 112 7297
spec 7296 17 7298
spec 7113 5 7299
= 737 3062
imp 7301 89
all 7302
imp 7303 89
imp 7304 191
= 6987 112
imp 7306 89
all 7307
imp 7308 89
= 6992 584
imp 1180 7032
imp 7311 89
imp 7312 89
imp 7310 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7309 7327
imp 7328 89
imp 7305 7329
imp 7330 89
imp 7331 6255
imp 7332 89
imp 7333 89
imp 3137 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
subst 6779 6726 231 6771 6795
subst 6778 231 6726 7343 6797
subst 6779 193 1002 6737 7344
s 2734
+ 7346 1
= 7347 112
imp 7348 89
all 7349
imp 7350 89
imp 7351 191
= 113 2734
imp 7353 89
all 7354
imp 7355 89
= 1881 5904
+ 4162 1221
= 169 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 924
all 7363
all 7364
+ 1258 1229
s 7366
* 7367 5
s 7368
= 1012 7369
imp 7370 89
all 7371
imp 7372 89
* 1 7369
+ 7374 274
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
imp 7382 89
imp 7365 7383
imp 7384 89
imp 7385 89
imp 254 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 1958
imp 7395 89
imp 7396 89
imp 7357 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7356 7411
imp 7412 89
imp 7352 7413
imp 7414 89
imp 7415 6255
imp 7416 89
imp 7417 89
imp 1547 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
+ 274 633
= 231 7427
imp 7428 89
all 7429
imp 7430 89
+ 51 1002
+ 127 373
= 7432 7433
imp 7431 7434
+ 7427 1
= 7436 51
imp 7437 89
all 7438
imp 7439 89
= 1002 0
imp 7440 7441
imp 7442 89
imp 7435 7443
imp 7444 89
imp 5338 924
all 7446
all 7447
= 634 5344
imp 7449 89
all 7450
imp 7451 89
+ 5349 127
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
imp 7448 7461
imp 7462 89
imp 7463 89
imp 254 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 6068 89
all 7473
imp 7474 89
imp 7475 3461
+ 6067 1
= 7477 51
imp 7478 89
all 7479
imp 7480 89
imp 7481 191
imp 7482 89
imp 7476 7483
imp 7484 89
= 7 1048
imp 7486 89
all 7487
imp 7488 89
imp 7489 1571
+ 1621 112
= 7491 127
= 169 5833
imp 7493 89
all 7494
imp 7495 89
imp 7496 924
all 7497
all 7498
s 1230
* 7500 5
s 7501
= 634 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 127
= 17 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
imp 7515 89
imp 7499 7516
imp 7517 89
imp 7518 89
imp 254 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 1654
imp 7528 89
imp 7529 89
imp 1368 7530
imp 7531 89
imp 7532 89
imp 7492 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 5599 7547
imp 7548 89
imp 7490 7549
imp 7550 89
imp 7551 89
imp 7485 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 2528
imp 7558 89
imp 7559 89
imp 7472 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 6150 6255
imp 7569 89
imp 7570 89
imp 2058 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 3466 89
all 7580
imp 7581 89
imp 7582 7428
+ 3465 1
= 7584 51
imp 7585 89
all 7586
imp 7587 89
imp 7588 191
imp 7589 89
imp 7583 7590
imp 7591 89
= 737 1048
imp 7593 89
all 7594
imp 7595 89
imp 7596 191
= 1207 112
imp 7598 89
all 7599
imp 7600 89
= 7491 584
imp 7527 1728
imp 7603 89
imp 7604 89
imp 1180 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7601 7622
imp 7623 89
imp 7597 7624
imp 7625 89
imp 7626 6255
imp 7627 89
imp 7628 89
imp 2058 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7592 7637
imp 7579 7638
imp 6253 2890
imp 7640 89
imp 7641 89
imp 1724 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
= 737 1013
imp 7651 89
all 7652
imp 7653 89
imp 7654 191
= 5536 112
imp 7656 89
all 7657
imp 7658 89
= 6084 584
imp 6120 1728
imp 7661 89
imp 7662 89
imp 1180 7663
imp 7664 89
imp 7665 89
imp 7660 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7659 7680
imp 7681 89
imp 7655 7682
imp 7683 89
imp 7684 2890
imp 7685 89
imp 7686 89
imp 1724 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 3476 7695
imp 7650 7696
all 7697
+ 1145 584
= 231 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 5196
+ 7699 1
= 7705 51
imp 7706 89
all 7707
imp 7708 89
imp 7709 191
imp 7710 89
imp 7704 7711
imp 7712 89
imp 7713 2883
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 2890
imp 7719 89
imp 7720 89
imp 1075 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 5011 89
all 7730
imp 7731 89
+ 591 17
= 231 7733
imp 7732 7734
+ 2253 1
= 7736 51
imp 7737 89
all 7738
imp 7739 89
imp 7740 191
imp 7741 89
imp 7735 7742
imp 7743 89
imp 7744 2946
imp 7729 7745
all 7746
all 7747
spec 2951 127 4319
spec 7748 373 7749
spec 7698 17 7750
spec 7639 1002 7751
mp 7568 7752 4319
imp 7428 7592
= 8 3465
= 25 3460
imp 7756 89
all 7757
imp 7758 89
imp 7759 7755
= 3468 17
imp 7761 89
all 7762
imp 7763 89
imp 7764 191
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7755 7768
all 7769
spec 3407 7433 4319
spec 7770 51 7771
spec 7754 1002 7772
+ 51 1796
= 7774 1
+ 112 127
+ 51 7776
= 1 7427
= 7427 1
+ 127 4372
+ 51 127
+ 274 7781
= 7782 1
= 7774 231
+ 1 274
= 2248 7785
spec 15 127 4319
spec 7786 112 7787
refl 7432
law 7789
subst 7784 1002 7776 7788 7790
+ 274 231
+ 51 2248
= 7792 7793
+ 584 8
+ 5 1214
= 7795 7796
all 7797
spec 34 127 4319
spec 7798 51 7799
spec 7794 112 7800
subst 7783 7432 7777 7791 7801
= 7427 2248
refl 7433
law 7804
subst 7803 373 4372 4395 7805
subst 7779 7780 7777 7802 7806
subst 7778 7433 7777 7807 7805
subst 7775 7777 7433 7808 7791
mp 7434 7773 7809
mp 7445 7753 7810
subst 7426 373 3049 4396 7811
subst 7342 1002 6726 7345 7812
mp 6981 7300 7813
imp 2816 2890
imp 7815 89
imp 7816 89
imp 1204 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 5181 2528
imp 7826 89
imp 7827 89
imp 1930 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
= 737 591
imp 7837 89
all 7838
imp 7839 89
imp 7840 191
= 2756 112
imp 7842 89
all 7843
imp 7844 89
= 2761 584
imp 1180 7077
imp 7847 89
imp 7848 89
imp 7846 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7845 7863
imp 7864 89
imp 7841 7865
imp 7866 89
imp 7867 2528
imp 7868 89
imp 7869 89
imp 1930 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 2242 7878
imp 7836 7879
imp 5890 2890
imp 7881 89
imp 7882 89
imp 1648 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
= 737 762
imp 7892 89
all 7893
imp 7894 89
imp 7895 191
= 5111 112
imp 7897 89
all 7898
imp 7899 89
= 5116 584
imp 1180 7259
imp 7902 89
imp 7903 89
imp 7901 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7900 7918
imp 7919 89
imp 7896 7920
imp 7921 89
imp 7922 2890
imp 7923 89
imp 7924 89
imp 1648 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 2848 7933
imp 7891 7934
all 7935
spec 7748 112 7749
spec 7936 5 7937
spec 7880 1 7938
mp 7825 7939 4319
imp 2232 2242
= 8 2227
= 25 2739
imp 7943 89
all 7944
imp 7945 89
imp 7946 7942
= 2840 17
imp 7948 89
all 7949
imp 7950 89
imp 7951 191
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7942 7955
all 7956
spec 3407 1002 4319
spec 7957 51 7958
spec 7941 1 7959
= 4461 1
subst 6734 1002 6726 7345 6736
subst 7961 6726 1002 7962 7343
mp 2153 7960 7963
mp 2650 7940 7964
mp 6849 7814 7965
subst 6725 6727 6723 6807 7966
mp 6724 4319 7967
intro 7968
gen 7969
mp 6720 6722 7970
intro 7971
dne 7972
mp 3577 4319 7973
intro 7974
= 1 6723
= 64 0
= 1 1002
refl 2157
law 7979
subst 7978 2157 0 4319 7980
spec 49 1 4319
subst 7977 0 2157 7981 7982
refl 3576
law 7984
subst 7976 3576 0 7983 7985
s 2227
+ 7987 1
= 7988 635
imp 7989 89
all 7990
imp 7991 89
imp 7992 191
= 1012 2227
imp 7994 89
all 7995
imp 7996 89
= 4746 5091
= 169 7366
imp 7999 89
all 8000
imp 8001 89
imp 8002 924
all 8003
all 8004
+ 1266 1145
s 8006
* 8007 5
s 8008
= 1012 8009
imp 8010 89
all 8011
imp 8012 89
* 1 8009
+ 8014 274
= 17 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
imp 8022 89
imp 8005 8023
imp 8024 89
imp 8025 89
imp 254 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 4771 1728
imp 8035 89
imp 8036 89
imp 8034 8037
imp 8038 89
imp 8039 89
imp 7998 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 7997 8054
imp 8055 89
imp 7993 8056
imp 8057 89
imp 8058 2890
imp 8059 89
imp 8060 89
imp 3459 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
s 1002
+ 8070 1
= 8071 373
imp 8072 89
all 8073
imp 8074 89
s 1796
+ 8076 1
= 8077 633
imp 8078 89
all 8079
imp 8080 89
s 2739
+ 8082 1
= 8083 861
imp 8084 89
all 8085
imp 8086 89
imp 8087 191
= 3330 2739
imp 8089 89
all 8090
imp 8091 89
= 3486 5798
+ 1221 1258
= 169 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 924
all 8099
all 8100
+ 1229 1266
s 8102
* 8103 5
s 8104
= 1012 8105
imp 8106 89
all 8107
imp 8108 89
* 1 8105
+ 8110 274
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8109 8116
imp 8117 89
imp 8118 89
imp 8101 8119
imp 8120 89
imp 8121 89
imp 254 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 3523 1728
imp 8131 89
imp 8132 89
imp 8130 8133
imp 8134 89
imp 8135 89
imp 8093 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8092 8150
imp 8151 89
imp 8088 8152
imp 8153 89
imp 8154 2310
imp 8155 89
imp 8156 89
imp 7472 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 191
imp 8081 8166
= 7988 17
imp 8168 89
all 8169
imp 8170 89
= 7347 127
imp 8172 89
all 8173
imp 8174 89
imp 8175 191
= 128 2734
imp 8177 89
all 8178
imp 8179 89
= 1577 5904
imp 7394 2543
imp 8182 89
imp 8183 89
imp 8181 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8180 8198
imp 8199 89
imp 8176 8200
imp 8201 89
imp 8202 2310
imp 8203 89
imp 8204 89
imp 2226 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 191
imp 8171 8214
all 8215
spec 3423 2157 4319
spec 8216 168 8217
spec 8167 5 8218
spec 314 17 4319
subst 4541 0 2157 7981 8220
mp 8075 8219 8221
= 231 7433
imp 8223 89
all 8224
imp 8225 89
+ 51 2157
+ 112 168
= 8227 8228
imp 8226 8229
+ 7433 1
= 8231 51
imp 8232 89
all 8233
imp 8234 89
imp 8235 6716
imp 8236 89
imp 8230 8237
imp 8238 89
imp 7431 8223
imp 7440 191
imp 8241 89
imp 8240 8242
imp 8243 89
= 737 861
imp 8245 89
all 8246
imp 8247 89
imp 8248 191
= 3330 112
imp 8250 89
all 8251
imp 8252 89
= 3486 584
imp 1180 8133
imp 8255 89
imp 8256 89
imp 8254 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8253 8271
imp 8272 89
imp 8249 8273
imp 8274 89
imp 8275 2528
imp 8276 89
imp 8277 89
imp 7472 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8244 8286
imp 7568 8287
imp 6150 2890
imp 8289 89
imp 8290 89
imp 2058 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 7626 2890
imp 8300 89
imp 8301 89
imp 2058 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 7592 8310
imp 8299 8311
all 8312
+ 1004 584
= 231 8314
imp 8315 89
all 8316
imp 8317 89
+ 795 274
= 231 8319
imp 8318 8320
+ 8314 1
= 8322 51
imp 8323 89
all 8324
imp 8325 89
imp 8326 191
imp 8327 89
imp 8321 8328
imp 8329 89
imp 8330 2883
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 2890
imp 8336 89
imp 8337 89
imp 1075 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
= 231 1577
imp 8347 89
all 8348
imp 8349 89
+ 584 17
= 231 8351
imp 8350 8352
+ 1577 1
= 8354 51
imp 8355 89
all 8356
imp 8357 89
imp 8358 191
imp 8359 89
imp 8353 8360
imp 8361 89
imp 8362 2946
imp 8346 8363
all 8364
all 8365
spec 2951 112 4319
spec 8366 168 8367
spec 8313 5 8368
spec 8288 2157 8369
mp 3564 8370 4319
imp 8223 8244
= 8 7427
= 25 3465
imp 8374 89
all 8375
imp 8376 89
imp 8377 8373
= 7584 17
imp 8379 89
all 8380
imp 8381 89
imp 8382 191
imp 8383 89
imp 8378 8384
imp 8385 89
imp 8373 8386
all 8387
spec 3407 8228 4319
spec 8388 51 8389
spec 8372 2157 8390
= 7432 1
+ 17 112
+ 51 8393
= 1 7433
= 7433 1
+ 112 4406
= 7780 1
= 7432 231
spec 4375 17 4376
refl 8227
law 8401
subst 8399 2157 8393 8400 8402
+ 127 231
+ 51 128
= 8404 8405
+ 274 8
+ 5 2248
= 8407 8408
all 8409
spec 34 112 4319
spec 8410 51 8411
spec 8406 17 8412
subst 8398 8227 8394 8403 8413
= 7433 128
= 373 1
= 1 3049
= 3049 1
+ 17 0
s 8419
= 4383 193
add0 17
law 8422
refl 8420
law 8424
subst 8421 8419 17 8423 8425
addS 17 0
law 8427
subst 8418 8420 168 8426 8428
refl 3163
law 8430
subst 8417 3163 168 8429 8431
subst 8416 3163 4406 4420 8432
refl 8228
law 8434
subst 8415 168 4406 8433 8435
subst 8396 8397 8394 8414 8436
subst 8395 8228 8394 8437 8435
subst 8392 8394 8228 8438 8403
mp 8229 8391 8439
mp 8239 8371 8440
mp 8069 8222 8441
subst 6509 0 3576 7986 8442
mp 3577 4319 8443
intro 8444
mp 6717 7975 8445
intro 8446
dne 8447
intro 8448
intro 8449
gen 8450
gen 8451
gen 8452
gen 8453
mp 3583 6715 8454
intro 8455
imp 1512 89
all 8457
spec 988 5 4319
* 1 0
mul0 1
law 8461
imp 1875 1000
imp 1930 1115
imp 8464 89
imp 8465 89
imp 1906 8466
imp 8467 89
imp 8468 89
imp 1882 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 1880 8483
imp 8484 89
imp 8463 8485
imp 8486 89
imp 3385 2890
imp 8488 89
imp 8489 89
imp 1075 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
= 5536 591
imp 8499 89
all 8500
imp 8501 89
imp 8502 191
= 2756 762
imp 8504 89
all 8505
imp 8506 89
= 2761 1145
= 1012 5126
imp 8509 89
all 8510
imp 8511 89
+ 5131 274
= 17 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8512 8518
imp 8519 89
imp 8520 89
imp 5124 8521
imp 8522 89
imp 8523 89
imp 254 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 7077
imp 8533 89
imp 8534 89
imp 8508 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8507 8549
imp 8550 89
imp 8503 8551
imp 8552 89
imp 8553 6255
imp 8554 89
imp 8555 89
imp 1930 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 3385 2889
imp 1075 8565
imp 8564 8566
all 8567
= 5553 762
imp 8569 89
all 8570
imp 8571 89
imp 8572 191
= 5111 795
imp 8574 89
all 8575
imp 8576 89
= 5116 1266
= 1012 5835
imp 8579 89
all 8580
imp 8581 89
+ 5840 274
= 17 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8590 89
imp 5832 8591
imp 8592 89
imp 8593 89
imp 254 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 7259
imp 8603 89
imp 8604 89
imp 8578 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8577 8619
imp 8620 89
imp 8573 8621
imp 8622 89
imp 8623 2528
imp 8624 89
imp 8625 89
imp 1648 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 2526 2309
imp 1204 8635
imp 8634 8636
all 8637
all 8638
= 6291 584
imp 8640 89
all 8641
imp 8642 89
imp 8643 191
= 1214 1004
imp 8645 89
all 8646
imp 8647 89
= 1219 1229
= 1012 5941
imp 8650 89
all 8651
imp 8652 89
+ 5946 274
= 17 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 89
imp 5938 8662
imp 8663 89
imp 8664 89
imp 254 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 2505
imp 8674 89
imp 8675 89
imp 8649 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8648 8690
imp 8691 89
imp 8644 8692
imp 8693 89
imp 8694 2528
imp 8695 89
imp 8696 89
imp 1204 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
= 5536 127
imp 8706 89
all 8707
imp 8708 89
imp 8709 191
= 128 762
imp 8711 89
all 8712
imp 8713 89
= 1577 1145
imp 8532 2543
imp 8716 89
imp 8717 89
imp 8715 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8714 8732
imp 8733 89
imp 8710 8734
imp 8735 89
imp 8736 2309
imp 2226 8737
imp 8705 8738
all 8739
all 8740
all 8741
spec 2571 112 4319
spec 8742 17 8743
spec 8639 5 8744
spec 8568 1 8745
spec 2567 0 8746
mp 8498 8747 4319
mp 1512 8748 4319
imp 4360 1000
= 8 274
imp 8751 89
all 8752
imp 8753 89
= 1002 762
imp 1613 1118
imp 8756 89
imp 8757 89
imp 8755 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8754 8772
imp 8773 89
imp 8750 8774
imp 8775 89
imp 4360 8776
spec 1141 112 4319
spec 8777 17 8778
mp 1875 8779 4319
mp 8487 8749 8780
subst 6509 8460 0 8462 8781
mp 1571 4319 8782
intro 8783
gen 8784
mp 8458 8459 8785
intro 8786
dne 8787
intro 8788
intro 8789
gen 8790
gen 8791
gen 8792
mp 3424 8456 8793
intro 8794
imp 2631 89
all 8796
= 25 274
imp 8798 89
all 8799
imp 8800 89
imp 8801 433
= 2248 17
imp 8803 89
all 8804
imp 8805 89
imp 8806 191
imp 8807 89
imp 8802 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
spec 998 17 4319
spec 8813 5 8814
imp 1576 1877
= 2248 127
imp 8817 89
all 8818
imp 8819 89
imp 8820 191
imp 8821 89
imp 8816 8822
imp 8823 89
= 25 18
= 13 42
= 5 17
imp 8826 8827
spec 46 1 4319
spec 45 5 8829
spec 8828 17 8830
= 135 1
= 1 2157
refl 18
law 8834
subst 8833 18 112 4319 8835
mp 2627 4319 4319
intro 8837
intro 8838
mp 2630 4319 8839
intro 8840
dne 8841
spec 1878 5 4319
mp 2621 8843 4319
intro 8844
mp 1880 8842 8845
subst 8832 112 18 8836 8846
mp 8825 8831 8847
subst 8824 1 5 8848 4319
mp 2626 4319 8849
intro 8850
gen 8851
mp 8797 8815 8852
intro 8853
dne 8854
intro 8855
gen 8856
gen 8857
gen 8858
mp 3408 8795 8859
intro 8860
imp 1109 89
all 8862
spec 988 17 4319
* 3046 5
= 17 8865
imp 3385 89
all 8867
= 1207 17
imp 8869 89
all 8870
imp 8871 89
imp 8872 191
= 25 591
imp 8874 89
all 8875
imp 8876 89
= 1143 1004
imp 1257 1845
imp 8879 89
imp 8880 89
imp 8878 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8877 8895
imp 8896 89
imp 8873 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
spec 2151 127 4319
spec 8902 112 8903
* 3209 17
= 112 8905
+ 3179 1
= 8907 3060
imp 8908 89
all 8909
imp 8910 89
imp 8911 191
= 6892 3062
imp 8913 89
all 8914
imp 8915 89
= 6897 3072
= 1012 7004
imp 8918 89
all 8919
imp 8920 89
+ 7009 274
= 17 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
imp 7001 8930
imp 8931 89
imp 8932 89
imp 254 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 6949
imp 8942 89
imp 8943 89
imp 8917 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8916 8958
imp 8959 89
imp 8912 8960
imp 8961 89
imp 8962 89
all 8963
+ 6857 1
= 8965 17
imp 8966 89
all 8967
imp 8968 89
imp 8969 191
= 25 3220
imp 8971 89
all 8972
imp 8973 89
= 1143 3101
= 1012 7186
imp 8976 89
all 8977
imp 8978 89
+ 7191 274
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
imp 8987 89
imp 7183 8988
imp 8989 89
imp 8990 89
imp 254 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 1845
imp 9000 89
imp 9001 89
imp 8975 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 8974 9016
imp 9017 89
imp 8970 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
spec 2151 3209 4319
spec 9023 3046 9024
* 3060 112
= 127 9026
= 274 1
* 635 17
* 9029 1
* 861 112
* 9031 5
= 9032 1
* 1 635
* 17 9034
* 5 861
* 112 9036
= 9037 1
* 5 3060
* 17 9039
* 3062 127
= 1 9041
* 3062 1
* 17 3062
* 112 9044
= 9043 9045
= 1 127
imp 1211 1571
imp 1257 2861
imp 9049 89
imp 9050 89
imp 1220 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 1218 9065
imp 9066 89
imp 9048 9067
imp 9068 89
imp 8623 6255
imp 9070 89
imp 9071 89
imp 1648 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
= 6291 795
imp 9081 89
all 9082
imp 9083 89
imp 9084 191
= 5818 1004
imp 9086 89
all 9087
imp 9088 89
= 5823 1229
imp 5860 1728
imp 9091 89
imp 9092 89
imp 8673 9093
imp 9094 89
imp 9095 89
imp 9090 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9089 9110
imp 9111 89
imp 9085 9112
imp 9113 89
= 584 59
imp 9115 89
imp 9114 9116
imp 9117 89
imp 9118 89
imp 2278 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
= 3330 1155
imp 9128 89
all 9129
imp 9130 89
+ 1160 584
= 17 9132
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 9131 9137
imp 9138 89
imp 9139 89
imp 1152 9140
imp 9141 89
imp 9142 89
imp 254 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
= 127 328
imp 8553 9152
imp 9151 9153
imp 9127 9154
+ 1586 1
= 9156 1004
imp 9157 89
all 9158
imp 9159 89
imp 9160 191
= 5924 1145
imp 9162 89
all 9163
imp 9164 89
= 5929 1258
v n19
= 169 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 924
all 9172
all 9173
* 6188 5
s 9175
= 1012 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 274
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 9174 9190
imp 9191 89
imp 9192 89
imp 254 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 5966 1728
imp 9202 89
imp 9203 89
imp 9201 9204
imp 9205 89
imp 9206 89
imp 9166 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9165 9221
imp 9222 89
imp 9161 9223
imp 9224 89
= 591 59
imp 9226 89
imp 9225 9227
imp 9228 89
imp 9229 89
imp 1294 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 8623 6254
imp 1648 9239
imp 9238 9240
all 9241
+ 1267 1
= 9243 1145
imp 9244 89
all 9245
imp 9246 89
imp 9247 191
+ 1145 1
= 9249 1266
imp 9250 89
all 9251
imp 9252 89
+ 1258 112
= 9254 1221
v n20
= 169 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 924
all 9261
all 9262
* 6298 5
s 9264
= 1012 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 274
= 17 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 89
imp 9263 9279
imp 9280 89
imp 9281 89
imp 254 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
= 634 9176
imp 9291 89
all 9292
imp 9293 89
+ 9181 127
= 17 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
imp 9174 9303
imp 9304 89
imp 9305 89
imp 254 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 1728
imp 9315 89
imp 9316 89
imp 9290 9317
imp 9318 89
imp 9319 89
imp 9255 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9253 9334
imp 9335 89
imp 9248 9336
imp 9337 89
imp 9338 2528
imp 9339 89
imp 9340 89
imp 2786 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9114 2309
imp 2278 9350
imp 9349 9351
all 9352
all 9353
+ 1230 1
= 9355 584
imp 9356 89
all 9357
imp 9358 89
imp 9359 191
= 1214 1229
imp 9361 89
all 9362
imp 9363 89
= 1219 4162
v n21
= 169 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 924
all 9371
all 9372
s 9167
* 9374 5
s 9375
= 1012 9376
imp 9377 89
all 9378
imp 9379 89
* 1 9376
+ 9381 274
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9380 9387
imp 9388 89
imp 9389 89
imp 9373 9390
imp 9391 89
imp 9392 89
imp 254 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 2505
imp 9402 89
imp 9403 89
imp 9365 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9364 9418
imp 9419 89
imp 9360 9420
imp 9421 89
imp 9422 2528
imp 9423 89
imp 9424 89
imp 1204 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
= 9156 127
imp 9434 89
all 9435
imp 9436 89
imp 9437 191
= 128 1145
imp 9439 89
all 9440
imp 9441 89
= 1577 1258
imp 9201 2543
imp 9444 89
imp 9445 89
imp 9443 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9442 9460
imp 9461 89
imp 9438 9462
imp 9463 89
imp 9464 2309
imp 2226 9465
imp 9433 9466
all 9467
all 9468
all 9469
spec 2571 584 4319
spec 9470 274 9471
spec 9354 112 9472
spec 9242 17 9473
spec 9155 5 9474
mp 9080 9475 4319
mp 1040 9476 4319
mp 9069 9477 4319
refl 112
law 9479
subst 9047 112 69 9478 9480
* 3062 421
= 9482 1
* 5 5370
+ 6752 9484
= 1 9045
= 9045 1
+ 5 2327
* 17 9488
* 17 591
+ 17 9490
* 112 9491
= 9492 1
* 17 2327
+ 69 9494
* 112 9490
+ 421 9496
= 9497 1
+ 6752 9494
* 17 112
+ 9500 9496
+ 9500 1
= 9501 9502
= 9496 1
* 6752 584
* 9500 1
* 17 328
= 9506 9507
* 148 1
* 112 59
= 9509 9510
all 9511
spec 86 5 4319
spec 9512 17 9513
spec 9508 584 9514
* 69 584
* 421 591
* 1 591
= 9517 9518
= 328 2401
spec 66 17 4319
spec 9520 5 9521
refl 9516
law 9523
subst 9519 69 6752 9522 9524
= 1 9517
* 421 1
* 112 70
= 9527 9528
* 127 5
* 9530 1
* 127 59
= 9531 9532
all 9533
spec 86 17 4319
spec 9534 5 9535
spec 9529 584 9536
subst 9526 9516 9494 9537 9524
subst 9504 9516 9505 9525 9538
subst 9504 9505 9484 9515 9539
refl 9499
law 9541
subst 9503 9494 9484 9540 9542
+ 1 9496
= 9497 9544
refl 9495
law 9546
subst 9545 69 6752 9522 9547
subst 9498 9499 9485 9543 9548
* 112 25
+ 421 328
= 9550 9551
* 127 8
* 127 1
+ 9530 9554
= 9553 9555
all 9556
spec 74 17 4319
spec 9557 5 9558
spec 9552 2327 9559
subst 9493 9495 9485 9549 9560
= 9045 328
= 9044 1
+ 51 584
* 5 9564
+ 51 591
* 17 9566
= 9567 1
* 5 51
+ 9569 2327
* 17 51
+ 9571 9490
+ 1 9490
= 9572 9573
spec 53 5 4319
refl 9570
law 9576
subst 9574 9569 5 9575 9577
* 17 231
+ 9571 70
= 9579 9580
* 112 8
+ 148 328
= 9582 9583
all 9584
spec 74 5 4319
spec 9585 51 9586
spec 9581 584 9587
subst 9568 9570 9488 9578 9588
= 9044 70
+ 1 591
= 2756 9591
spec 15 584 4319
spec 9592 51 9593
refl 9039
law 9595
subst 9590 3060 9564 9594 9596
subst 9563 9565 9488 9589 9597
refl 9040
law 9599
subst 9562 9039 9488 9598 9600
subst 9487 9489 9485 9561 9601
subst 9486 9040 9485 9602 9600
* 9564 6752
* 9566 9500
= 9605 1
* 51 6752
* 584 6752
+ 9607 9608
* 51 9500
* 591 9500
+ 9610 9611
= 9612 1
+ 6752 9608
+ 9500 9611
= 9615 9502
= 9611 1
* 5 5231
* 17 5242
= 9619 70
* 591 1
= 9621 9518
spec 66 584 4319
spec 9622 17 9623
refl 9618
law 9625
subst 9620 5231 5370 9624 9626
* 2327 17
* 9490 1
* 17 9621
= 9629 9630
spec 9512 584 9513
spec 9631 17 9632
* 584 5
* 9634 17
* 591 17
* 9636 112
= 9637 2401
spec 9622 5 9623
refl 9635
law 9640
subst 9638 9634 2327 9639 9641
= 1 9637
* 9636 1
* 591 70
= 9644 9645
* 762 5
* 9647 1
* 762 59
= 9648 9649
all 9650
spec 86 584 4319
spec 9651 5 9652
spec 9646 17 9653
subst 9643 9635 9608 9654 9641
subst 9617 9635 9628 9642 9655
subst 9617 9628 9618 9633 9656
subst 9617 9618 9484 9627 9657
refl 9614
law 9659
subst 9616 9608 9484 9658 9660
+ 1 9611
= 9612 9662
spec 56 6752 4319
refl 9609
law 9665
subst 9663 9607 6752 9664 9666
subst 9613 9614 9485 9661 9667
* 9566 1
+ 55 9621
= 9669 9670
spec 6763 584 6764
spec 9671 6752 9672
subst 9606 9609 9485 9668 9673
* 9564 69
* 9566 421
= 9676 9669
refl 9675
law 9678
subst 9677 69 6752 9522 9679
* 1 421
= 9482 9681
* 3060 69
refl 9683
law 9684
subst 9682 3060 9564 9594 9685
subst 9483 9675 9604 9680 9686
subst 9483 9604 9485 9674 9687
subst 9483 9485 9040 9603 9688
subst 9046 69 112 9481 9689
refl 9026
law 9691
subst 9042 9026 9040 9690 9692
= 9037 328
= 9036 1
* 1 3209
= 9039 1
* 3060 5
* 3062 17
= 9699 1
= 1 9044
subst 9701 9039 9488 9598 9596
* 9564 5
* 9566 17
= 9704 1
+ 240 9634
+ 6751 9636
= 9707 1
+ 5 9634
+ 17 9636
= 9710 25
refl 9709
law 9712
subst 9711 9634 2327 9639 9713
+ 1 9636
= 9707 9715
refl 9706
law 9717
subst 9716 240 5 6756 9718
subst 9708 9709 9488 9714 9719
spec 9671 5 9672
subst 9705 9706 9488 9720 9721
= 9699 6730
refl 9698
law 9724
subst 9723 3060 9564 9594 9725
subst 9700 9703 9488 9722 9726
subst 9700 9488 9039 9702 9727
= 1 9699
imp 8502 2655
imp 2786 2663
imp 9731 89
imp 9732 89
imp 8532 9733
imp 9734 89
imp 9735 89
imp 8508 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 8507 9750
imp 9751 89
imp 9730 9752
imp 9753 89
= 8965 3062
imp 9755 89
all 9756
imp 9757 89
imp 9758 191
= 6987 3220
imp 9760 89
all 9761
imp 9762 89
= 6992 3101
imp 8999 7032
imp 9765 89
imp 9766 89
imp 9764 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9763 9781
imp 9782 89
imp 9759 9783
imp 9784 89
* 1 3060
= 9699 9786
imp 9785 9787
imp 9754 9788
imp 8572 1571
imp 8602 5154
imp 9791 89
imp 9792 89
imp 8578 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 8577 9807
imp 9808 89
imp 9790 9809
imp 9810 89
+ 3110 1
= 9812 3220
imp 9813 89
all 9814
imp 9815 89
imp 9816 191
= 7145 3109
imp 9818 89
all 9819
imp 9820 89
= 7150 3064
+ 5825 51
= 169 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 924
all 9828
all 9829
s 6994
* 9831 5
s 9832
= 1012 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 274
= 17 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
imp 9846 89
imp 9830 9847
imp 9848 89
imp 9849 89
imp 254 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 7214
imp 9859 89
imp 9860 89
imp 9822 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9821 9875
imp 9876 89
imp 9817 9877
imp 9878 89
* 3220 5
* 1 3062
= 9880 9881
imp 9879 9882
imp 9811 9883
all 9884
= 6291 112
imp 9886 89
all 9887
imp 9888 89
imp 9889 1571
= 113 1004
imp 9891 89
all 9892
imp 9893 89
= 1881 1229
imp 8673 1933
imp 9896 89
imp 9897 89
imp 9895 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9894 9912
imp 9913 89
imp 9890 9914
imp 9915 89
+ 3073 1
= 9917 3049
imp 9918 89
all 9919
imp 9920 89
imp 9921 191
= 3055 3072
imp 9923 89
all 9924
imp 9925 89
= 3061 3259
+ 5931 51
= 169 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 924
all 9933
all 9934
s 7176
* 9936 5
s 9937
= 1012 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 274
= 17 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
imp 9951 89
imp 9935 9952
imp 9953 89
imp 9954 89
imp 254 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 3140
imp 9964 89
imp 9965 89
imp 9927 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9926 9980
imp 9981 89
imp 9922 9982
imp 9983 89
* 3109 5
= 9985 3164
imp 9984 9986
imp 9916 9987
all 9988
all 9989
spec 3170 584 4319
spec 9990 274 9991
spec 9885 5 9992
spec 9789 1 9993
mp 9069 9994 4319
mp 8962 9995 4319
subst 9729 9698 9696 9996 9725
subst 9697 9698 9039 9728 9997
* 1 274
+ 1 9999
= 1 9039
* 1 5623
= 9565 1
+ 52 9999
+ 1 2327
= 9570 10005
spec 53 1 4319
refl 10004
law 10008
subst 10006 52 1 10007 10009
* 5 231
+ 9569 59
= 10011 10012
spec 74 1 4319
spec 73 51 10014
spec 10013 274 10015
subst 10003 10004 10000 10010 10016
= 9039 59
refl 9696
law 10019
subst 10018 3209 5623 5629 10020
subst 9697 10002 10000 10017 10021
subst 10001 9696 10000 10022 10020
= 9036 59
refl 9034
law 10025
subst 10024 635 5623 5655 10026
subst 9695 10002 10000 10017 10027
subst 9695 10000 9696 10023 10028
subst 9695 9696 9039 9998 10029
refl 9035
law 10031
subst 9694 9034 9039 10030 10032
subst 9038 9040 9026 9693 10033
* 17 274
* 1 10035
+ 6730 10036
= 1 9037
* 17 10000
* 112 9488
= 10040 1
* 17 9999
+ 70 10042
* 112 2327
+ 148 10044
= 10045 1
+ 6730 10042
+ 2464 10044
+ 2464 1
= 10048 10049
= 10044 1
* 6730 274
* 2464 1
* 5 328
= 10053 10054
spec 86 1 4319
spec 85 17 10056
spec 10055 274 10057
* 70 274
* 148 584
= 10060 5273
spec 9520 1 9521
refl 10059
law 10063
subst 10061 70 6730 10062 10064
= 1 10060
spec 9534 1 9535
spec 9511 274 10067
subst 10066 10059 10042 10068 10064
subst 10051 10059 10052 10065 10069
subst 10051 10052 10036 10058 10070
refl 10047
law 10072
subst 10050 10042 10036 10071 10073
+ 1 10044
= 10045 10075
refl 10043
law 10077
subst 10076 70 6730 10062 10078
subst 10046 10047 10037 10074 10079
spec 9557 1 9558
spec 9584 9999 10081
subst 10041 10043 10037 10080 10082
subst 9694 9034 10000 10028 10032
subst 9038 10039 10037 10083 10084
subst 10038 9035 10037 10085 10032
+ 17 10035
* 10087 1
* 112 584
+ 112 10089
* 10090 5
= 10091 1
* 10035 1
+ 70 10093
* 10089 5
+ 148 10095
= 10096 1
+ 6730 10093
+ 2464 10095
= 10099 10049
= 10095 1
* 274 1
* 17 10102
* 112 9634
= 10104 328
spec 5274 1 5275
refl 10103
law 10107
subst 10105 10102 9999 10106 10108
* 10089 1
* 112 5272
= 10110 10111
spec 9534 274 9535
spec 10112 1 10113
subst 10101 10103 10042 10109 10114
subst 10101 10042 10036 10071 10115
refl 10098
law 10117
subst 10100 10093 10036 10116 10118
+ 1 10095
= 10096 10120
refl 10094
law 10122
subst 10121 70 6730 10062 10123
subst 10097 10098 10037 10119 10124
* 10090 1
+ 328 10110
= 10126 10127
+ 127 5
* 10129 1
+ 9554 59
= 10130 10131
all 10132
spec 80 17 4319
spec 10133 10035 10134
spec 10128 1 10135
subst 10092 10094 10037 10125 10136
= 9032 64
= 9031 1
* 5623 17
* 9564 112
= 10141 1
* 274 17
+ 6751 10143
* 51 112
* 584 112
+ 10145 10146
= 10147 1
+ 17 10143
+ 112 10146
= 10150 113
spec 5274 17 5275
refl 10149
law 10153
subst 10151 10143 10035 10152 10154
+ 1 10146
= 10147 10156
spec 56 17 4319
refl 10144
law 10159
subst 10157 6751 17 10158 10160
subst 10148 10149 10087 10155 10161
* 9564 1
+ 55 5272
= 10163 10164
spec 6763 274 6764
spec 10165 17 10166
subst 10142 10144 10087 10162 10167
= 9031 2401
refl 9029
law 10170
subst 10169 635 5623 5655 10171
subst 10139 10140 10087 10168 10172
refl 9030
law 10174
subst 10138 9029 10087 10173 10175
subst 9033 10088 10037 10137 10176
subst 9033 10037 9035 10086 10177
subst 9033 9035 9026 10034 10178
* 1013 274
s 10180
+ 10181 1
= 10182 6859
imp 10183 89
all 10184
imp 10185 89
+ 6864 10180
= 17 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10186 10192
imp 10193 89
imp 10194 89
imp 6856 10195
imp 10196 89
imp 10197 89
imp 254 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 9879 9116
imp 10207 89
imp 10208 89
imp 7137 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
= 9917 3109
imp 10218 89
all 10219
imp 10220 89
imp 10221 191
+ 3109 1
= 10223 3072
imp 10224 89
all 10225
imp 10226 89
+ 3064 112
= 10228 3259
= 634 9833
imp 10230 89
all 10231
imp 10232 89
+ 9838 127
= 17 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 89
imp 9830 10242
imp 10243 89
imp 10244 89
imp 254 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 1728
imp 10254 89
imp 10255 89
imp 9963 10256
imp 10257 89
imp 10258 89
imp 10229 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10227 10273
imp 10274 89
imp 10222 10275
imp 10276 89
imp 10277 9227
imp 10278 89
imp 10279 89
imp 3294 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
* 1153 584
s 10289
+ 10290 1
= 10291 3112
imp 10292 89
all 10293
imp 10294 89
+ 3117 10289
= 17 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
imp 10303 89
imp 3108 10304
imp 10305 89
imp 10306 89
imp 254 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
* 9031 1
= 274 10316
imp 9785 10317
imp 10315 10318
imp 10288 10319
+ 3267 1
= 10321 3072
imp 10322 89
all 10323
imp 10324 89
imp 10325 191
+ 3072 1
= 10327 3101
imp 10328 89
all 10329
imp 10330 89
+ 3259 112
= 10332 3223
+ 9167 51
= 169 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 924
all 10339
all 10340
s 9823
* 10342 5
s 10343
= 1012 10344
imp 10345 89
all 10346
imp 10347 89
* 1 10344
+ 10349 274
= 17 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10348 10355
imp 10356 89
imp 10357 89
imp 10341 10358
imp 10359 89
imp 10360 89
imp 254 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
= 634 9938
imp 10370 89
all 10371
imp 10372 89
+ 9943 127
= 17 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10373 10379
imp 10380 89
imp 10381 89
imp 9935 10382
imp 10383 89
imp 10384 89
imp 254 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 1728
imp 10394 89
imp 10395 89
imp 10369 10396
imp 10397 89
imp 10398 89
imp 10333 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10331 10413
imp 10414 89
imp 10326 10415
imp 10416 89
= 762 59
imp 10418 89
imp 10417 10419
imp 10420 89
imp 10421 89
imp 6946 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 9879 9115
imp 7137 10431
imp 10430 10432
all 10433
+ 3231 1
= 10435 3101
imp 10436 89
all 10437
imp 10438 89
imp 10439 191
+ 3101 1
= 10441 3064
imp 10442 89
all 10443
imp 10444 89
+ 3223 112
= 10446 6994
+ 9256 51
= 169 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 924
all 10453
all 10454
s 9928
* 10456 5
s 10457
= 1012 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 274
= 17 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 10471 89
imp 10455 10472
imp 10473 89
imp 10474 89
imp 254 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
= 634 10344
imp 10484 89
all 10485
imp 10486 89
+ 10349 127
= 17 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 10487 10493
imp 10494 89
imp 10495 89
imp 10341 10496
imp 10497 89
imp 10498 89
imp 254 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 1728
imp 10508 89
imp 10509 89
imp 10483 10510
imp 10511 89
imp 10512 89
imp 10447 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10445 10527
imp 10528 89
imp 10440 10529
imp 10530 89
imp 10531 2528
imp 10532 89
imp 10533 89
imp 7029 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10277 2309
imp 3294 10543
imp 10542 10544
all 10545
all 10546
+ 7002 1
= 10548 584
imp 10549 89
all 10550
imp 10551 89
imp 10552 191
= 1214 3259
imp 10554 89
all 10555
imp 10556 89
= 1219 7176
+ 9366 51
= 169 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 924
all 10564
all 10565
s 10334
* 10567 5
s 10568
= 1012 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 274
= 17 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
imp 10582 89
imp 10566 10583
imp 10584 89
imp 10585 89
imp 254 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 2505
imp 10595 89
imp 10596 89
imp 10558 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10557 10611
imp 10612 89
imp 10553 10613
imp 10614 89
imp 10615 2528
imp 10616 89
imp 10617 89
imp 1204 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
= 10321 127
imp 10627 89
all 10628
imp 10629 89
imp 10630 191
= 128 3101
imp 10632 89
all 10633
imp 10634 89
= 1577 3223
imp 10369 2543
imp 10637 89
imp 10638 89
imp 10636 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10635 10653
imp 10654 89
imp 10631 10655
imp 10656 89
imp 10657 2309
imp 2226 10658
imp 10626 10659
all 10660
all 10661
all 10662
spec 2571 3060 4319
spec 10663 3209 10664
spec 10547 127 10665
spec 10434 9029 10666
spec 10320 1 10667
mp 10217 10668 4319
imp 583 924
all 10670
all 10671
= 10291 4978
imp 10673 89
all 10674
imp 10675 89
+ 4983 10289
= 17 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
imp 10684 89
imp 10672 10685
imp 10686 89
imp 10687 89
imp 254 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
subst 5630 3209 5623 5629 5645
subst 5619 5623 3209 10697 5655
= 737 1155
imp 10699 89
all 10700
imp 10701 89
+ 1160 112
= 17 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10710 89
imp 1152 10711
imp 10712 89
imp 10713 89
imp 254 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
* 1153 112
s 10723
+ 10724 1
= 10725 2033
imp 10726 89
all 10727
imp 10728 89
+ 2038 10723
= 17 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
imp 10737 89
imp 2030 10738
imp 10739 89
imp 10740 89
imp 254 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10722 10749
spec 984 274 4319
spec 10750 17 10751
mp 1040 10752 4319
subst 10696 635 3209 10698 10753
mp 10206 10669 10754
mp 8962 10755 4319
subst 9028 9030 9026 10179 10756
mp 9027 4319 10757
intro 10758
gen 10759
mp 8964 9025 10760
intro 10761
dne 10762
mp 8906 4319 10763
intro 10764
gen 10765
mp 8868 8904 10766
intro 10767
dne 10768
mp 8866 4319 10769
intro 10770
gen 10771
mp 8863 8864 10772
intro 10773
dne 10774
intro 10775
intro 10776
gen 10777
gen 10778
gen 10779
gen 10780
mp 3404 8861 10781
intro 10782
* 3046 17
= 10784 1
* 633 17
= 10786 1
* 5 373
= 10788 1
+ 1 6730
* 5 3049
= 1 10791
= 10791 1
* 1 4406
* 5 4372
= 10795 1
+ 52 6730
+ 9569 2464
+ 1 2464
= 10798 10799
refl 10797
law 10801
subst 10800 52 1 10007 10802
spec 10013 17 10015
subst 10796 10797 10790 10803 10804
= 10791 59
refl 3164
law 10807
subst 10806 3163 4406 4420 10808
subst 10793 10794 10790 10805 10809
subst 10792 3164 10790 10810 10808
= 10788 59
refl 3038
law 10813
subst 10812 168 4406 8433 10814
subst 10789 10794 10790 10805 10815
subst 10789 10790 3164 10811 10816
imp 1570 2655
imp 1613 2666
imp 10819 89
imp 10820 89
imp 1578 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 1576 10835
imp 10836 89
imp 10818 10837
imp 10838 89
imp 1758 191
imp 1795 1731
imp 10841 89
imp 10842 89
imp 1760 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 639 10857
imp 10858 89
imp 10840 10859
imp 10860 89
* 1 373
= 10786 10862
imp 10861 10863
imp 10839 10864
imp 3334 1571
imp 3364 2281
imp 10867 89
imp 10868 89
imp 3340 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 3339 10883
imp 10884 89
imp 10866 10885
imp 10886 89
+ 4698 1
= 10888 635
imp 10889 89
all 10890
imp 10891 89
imp 10892 191
= 1012 861
imp 10894 89
all 10895
imp 10896 89
= 4746 1153
= 1012 3498
imp 10899 89
all 10900
imp 10901 89
+ 3503 274
= 17 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
imp 10910 89
imp 3495 10911
imp 10912 89
imp 10913 89
imp 254 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 8037
imp 10923 89
imp 10924 89
imp 10898 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10897 10939
imp 10940 89
imp 10893 10941
imp 10942 89
* 1 633
= 1486 10944
imp 10943 10945
imp 10887 10946
all 10947
imp 7601 1571
= 113 591
imp 10950 89
all 10951
imp 10952 89
= 1881 1004
imp 1257 1933
imp 10955 89
imp 10956 89
imp 10954 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10953 10971
imp 10972 89
imp 10949 10973
imp 10974 89
+ 3432 1
= 10976 373
imp 10977 89
all 10978
imp 10979 89
imp 10980 191
= 2022 1621
= 1012 7502
imp 10983 89
all 10984
imp 10985 89
+ 7507 274
= 17 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10986 10992
imp 10993 89
imp 10994 89
imp 7499 10995
imp 10996 89
imp 10997 89
imp 254 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 2061
imp 11007 89
imp 11008 89
imp 10982 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 7596 11023
imp 11024 89
imp 10981 11025
imp 11026 89
= 1083 3038
imp 11027 11028
imp 10975 11029
all 11030
all 11031
spec 3044 112 4319
spec 11032 17 11033
spec 10948 5 11034
spec 10865 1 11035
mp 1954 11036 4319
= 1754 5
imp 11038 89
all 11039
imp 11040 89
imp 11041 1571
= 8 635
imp 11043 89
all 11044
imp 11045 89
= 1002 1013
imp 1075 1654
imp 11048 89
imp 11049 89
imp 1795 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11046 11067
imp 11068 89
imp 11042 11069
imp 11070 89
= 1 373
refl 168
law 11073
subst 11072 168 4406 8433 11074
subst 8418 4406 168 11075 4420
= 7 3046
imp 11077 89
all 11078
imp 11079 89
imp 11080 1571
+ 3046 1
= 11082 5
imp 11083 89
all 11084
imp 11085 89
+ 3062 112
= 11087 127
imp 7137 1654
imp 11089 89
imp 11090 89
imp 1368 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11086 11108
imp 11109 89
imp 11081 11110
imp 11111 89
= 1 633
subst 11113 373 4372 4395 5476
subst 4381 4372 373 11114 4377
subst 11112 3049 373 11115 4319
subst 11071 3163 168 11076 11116
mp 3036 11037 11117
subst 10787 3038 3164 10817 11118
+ 5 2464
= 1 10786
* 4372 5
* 7781 17
= 11123 1
+ 240 148
+ 6751 146
= 11126 1
+ 5 148
+ 17 146
= 11129 25
* 1 127
= 9554 11131
spec 66 112 4319
spec 11132 5 11133
refl 11128
law 11135
subst 11130 148 2464 11134 11136
+ 1 146
= 11126 11138
refl 11125
law 11140
subst 11139 240 5 6756 11141
subst 11127 11128 11120 11137 11142
* 7781 1
+ 55 9554
= 11144 11145
spec 6763 112 6764
spec 11146 5 11147
subst 11124 11125 11120 11143 11148
= 10786 6730
refl 3037
law 11151
subst 11150 373 4372 4395 11152
subst 10787 11122 11120 11149 11153
subst 11121 3037 11120 11154 11152
= 10784 6730
refl 3162
law 11157
subst 11156 3049 4372 4377 11158
subst 10785 11122 11120 11149 11159
subst 10785 11120 3037 11155 11160
subst 10785 3037 3164 11119 11161
intro 11162
intro 11163
gen 11164
gen 11165
gen 11166
gen 11167
mp 3171 10783 11168
intro 11169
imp 1875 89
imp 4360 89
imp 11172 8754
spec 1426 112 4319
spec 11173 17 11174
mp 11171 11175 4319
= 10786 10788
imp 1011 5763
imp 11178 89
imp 11179 89
imp 254 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
spec 988 127 4319
* 635 112
* 17 633
= 11192 11193
* 861 127
* 112 635
= 11195 11196
* 1048 274
* 127 861
= 11198 11199
= 69 193
imp 11201 89
all 11202
= 59 0
imp 11204 89
spec 198 59 4319
= 0 59
= 0 1
imp 11208 89
imp 235 11209
spec 189 0 4319
spec 11210 59 11211
= 231 148
imp 11213 89
all 11214
imp 11215 89
imp 235 11216
imp 565 11217
spec 326 5 4319
spec 11218 1 11219
= 737 1623
imp 11221 89
all 11222
imp 11223 89
+ 1628 112
= 17 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 89
imp 1620 11233
imp 11234 89
imp 11235 89
imp 254 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 235
spec 1836 584 4319
spec 11245 5 11246
mp 1930 11247 4319
mp 319 11220 11248
= 737 1050
imp 11250 89
all 11251
imp 11252 89
+ 1055 112
= 17 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
imp 11261 89
imp 1047 11262
imp 11263 89
imp 11264 89
imp 254 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 235
spec 1836 112 4319
spec 11274 1 11275
mp 1109 11276 4319
mp 235 11249 11277
mp 323 11212 11278
= 1 69
refl 59
law 11281
subst 11280 59 0 4319 11282
mp 11207 11279 11283
intro 11284
mp 11205 11206 11285
* 1013 584
* 274 1048
= 11287 11288
* 11287 193
* 11288 193
= 11290 11291
* 1153 591
* 11293 193
* 584 1013
* 11295 193
= 11294 11296
= 11293 11295
imp 11297 11298
* 1621 762
* 11300 193
= 11301 221
= 11300 5
imp 11302 11303
all 11304
spec 229 11287 4319
spec 11305 11288 11306
spec 11299 1 11307
* 11293 1
* 11295 1
= 11309 11310
* 11293 421
= 11312 1
* 1013 9516
* 11288 69
* 1153 9517
= 11316 1
* 1013 112
* 1153 127
= 11319 1
* 1048 17
* 11321 5
* 11322 274
* 11318 17
* 11324 584
= 11325 1
* 5 10035
* 274 591
* 17 11328
* 5 11329
+ 11327 11330
* 11295 421
= 1 11332
= 11332 1
+ 274 11328
* 11335 6752
* 584 762
+ 584 11337
* 11338 9500
= 11339 1
* 274 6752
* 11328 6752
+ 11341 11342
* 584 9500
* 11337 9500
+ 11344 11345
= 11346 1
+ 11327 11342
* 17 10089
+ 11349 11345
+ 11349 1
= 11350 11351
= 11345 1
* 5 9490
* 274 11354
* 112 762
* 17 11356
* 584 11357
= 11358 1
* 274 9490
* 5 11360
* 584 11356
* 17 11362
= 11363 70
= 11362 1
* 10035 591
spec 10112 591 10113
* 10143 591
* 10146 762
* 1 762
= 11369 11370
refl 11368
law 11372
subst 11371 10143 10035 10152 11373
= 1 11369
* 10146 1
* 584 328
= 11376 11377
* 591 5
* 11379 1
* 591 59
= 11380 11381
all 11382
spec 86 274 4319
spec 11383 17 11384
spec 11378 591 11385
subst 11375 11368 11360 11386 11373
subst 11365 11368 11366 11374 11387
subst 11365 11366 11329 11367 11388
refl 11361
law 11390
subst 11364 11360 11329 11389 11391
* 275 9490
* 5370 1
* 17 5272
= 11394 11395
spec 9512 274 9513
spec 11396 9490 11397
* 5262 9490
* 5231 11356
* 1 11356
= 11400 11401
refl 11399
law 11403
subst 11402 5262 275 5276 11404
= 1 11400
* 5231 1
* 584 70
= 11407 11408
spec 11383 5 11384
spec 11409 9490 11410
subst 11406 11399 11355 11411 11404
subst 11359 11399 11393 11405 11412
subst 11359 11393 11361 11398 11413
subst 11359 11361 11330 11392 11414
* 591 6752
* 274 11416
* 762 9500
* 584 11418
= 11419 5272
= 11418 1
* 5 9636
* 762 112
* 17 11423
= 11424 70
* 762 1
= 11426 11370
spec 66 591 4319
spec 11427 17 11428
refl 11422
law 11430
subst 11425 9636 9490 11429 11431
* 830 17
* 17 762
* 11434 1
* 17 11426
= 11435 11436
spec 9512 591 9513
spec 11437 17 11438
* 11379 17
* 5541 112
= 11441 2401
spec 11427 5 11428
refl 11440
law 11444
subst 11442 11379 830 11443 11445
= 1 11441
* 5541 1
* 762 70
= 11448 11449
* 795 5
* 11451 1
* 795 59
= 11452 11453
all 11454
spec 86 591 4319
spec 11455 5 11456
spec 11450 17 11457
subst 11447 11440 11416 11458 11445
subst 11421 11440 11433 11446 11459
subst 11421 11433 11422 11439 11460
subst 11421 11422 11354 11432 11461
refl 11417
law 11463
subst 11420 11416 11354 11462 11464
* 11337 1
* 584 11426
= 11466 11467
spec 11383 591 11384
spec 11468 6752 11469
subst 11353 11417 11355 11465 11470
subst 11353 11355 11330 11415 11471
refl 11348
law 11473
subst 11352 11342 11330 11472 11474
+ 1 11345
= 11346 11476
= 11344 1
* 5 10143
* 17 10146
= 11480 70
refl 11479
law 11482
subst 11481 10143 10035 10152 11483
* 275 17
spec 11396 17 11397
* 5262 17
* 5231 112
= 11488 2401
refl 11487
law 11490
subst 11489 5262 275 5276 11491
= 1 11488
spec 11409 17 11410
subst 11493 11487 11341 11494 11491
subst 11478 11487 11485 11492 11495
subst 11478 11485 11479 11486 11496
subst 11478 11479 11327 11484 11497
refl 11343
law 11499
subst 11477 11341 11327 11498 11500
subst 11347 11348 11331 11475 11501
* 11338 1
+ 5272 11466
= 11503 11504
* 5713 1
+ 9621 59
= 11506 11507
all 11508
spec 80 274 4319
spec 11509 11328 11510
spec 11505 6752 11511
subst 11340 11343 11331 11502 11512
* 11335 69
* 11338 421
= 11515 11503
refl 11514
law 11517
subst 11516 69 6752 9522 11518
= 11332 9681
= 11295 1
* 274 9566
+ 51 762
* 584 11523
= 11524 1
* 274 51
+ 11526 11328
* 584 51
+ 11528 11337
+ 1 11337
= 11529 11530
spec 53 274 4319
refl 11527
law 11533
subst 11531 11526 274 11532 11534
* 584 231
+ 11528 5272
= 11536 11537
* 591 8
+ 11379 9621
= 11539 11540
all 11541
spec 74 274 4319
spec 11542 51 11543
spec 11538 591 11544
subst 11525 11527 11335 11535 11545
= 11295 5272
= 1013 1
+ 1 762
= 5111 11549
spec 15 591 4319
spec 11550 51 11551
= 1 3220
= 3220 1
s 6514
+ 762 0
s 11556
= 11557 193
add0 591
law 11559
refl 11555
law 11561
subst 11558 6514 591 11560 11562
addS 591 0
law 11564
subst 11554 11555 1048 11563 11565
refl 3062
law 11567
subst 11553 3062 1048 11566 11568
subst 11548 3062 9566 11552 11569
refl 11288
law 11571
subst 11547 1048 9566 11570 11572
subst 11521 11522 11335 11546 11573
refl 11315
law 11575
subst 11520 11288 11335 11574 11576
subst 11334 11514 11336 11519 11577
subst 11334 11336 11331 11513 11578
subst 11333 11315 11331 11579 11576
+ 6752 11354
* 11581 274
+ 9500 11357
* 11583 584
= 11584 1
* 6752 274
* 11354 274
+ 11586 11587
* 9500 584
* 11357 584
+ 11589 11590
= 11591 1
+ 11327 11587
+ 11349 11590
= 11594 11351
= 11590 1
* 9490 274
* 5 11597
* 11356 584
* 17 11599
= 11600 70
= 11599 1
* 591 274
* 17 11603
* 762 584
* 112 11605
= 11606 328
spec 11427 274 11428
refl 11604
law 11609
subst 11607 11603 11328 11608 11610
* 11356 1
* 112 11426
= 11612 11613
spec 9534 591 9535
spec 11614 274 11615
subst 11602 11604 11329 11611 11616
refl 11598
law 11618
subst 11601 11597 11329 11617 11619
* 11357 1
* 17 11612
= 11621 11622
spec 9512 9490 9513
spec 11623 274 11624
subst 11596 11598 11330 11620 11625
refl 11593
law 11627
subst 11595 11587 11330 11626 11628
+ 1 11590
= 11591 11630
spec 9508 274 9514
refl 11588
law 11633
subst 11631 11586 11327 11632 11634
subst 11592 11593 11331 11629 11635
* 11583 1
+ 9506 11621
= 11637 11638
* 112 127
+ 11640 5
* 11641 1
* 11640 1
+ 11643 59
= 11642 11644
all 11645
spec 80 6752 4319
spec 11646 11354 11647
spec 11639 274 11648
subst 11585 11588 11331 11636 11649
= 11325 5273
= 11324 1
* 9491 5
+ 112 11356
* 11654 17
= 11655 1
* 9490 5
+ 69 11657
* 11356 17
+ 421 11659
= 11660 1
+ 6752 11657
+ 9500 11659
= 11663 9502
= 11659 1
* 17 830
* 112 11434
= 11667 1
* 6752 591
spec 9508 591 9514
* 69 591
* 421 762
= 11672 11370
refl 11671
law 11674
subst 11673 69 6752 9522 11675
= 1 11672
spec 9529 591 9536
subst 11677 11671 11666 11678 11675
subst 11668 11671 11669 11676 11679
subst 11668 11669 11354 11670 11680
* 17 11379
* 112 5541
= 11683 328
refl 11682
law 11685
subst 11684 11379 830 11443 11686
spec 11614 5 11615
subst 11665 11682 11666 11687 11688
subst 11665 11666 11354 11681 11689
refl 11662
law 11691
subst 11664 11657 11354 11690 11692
+ 1 11659
= 11660 11694
refl 11658
law 11696
subst 11695 69 6752 9522 11697
subst 11661 11662 11581 11693 11698
* 11654 1
+ 328 11612
= 11700 11701
spec 10133 9490 10134
spec 11702 5 11703
subst 11656 11658 11581 11699 11704
= 11324 6730
= 11318 1
* 11523 112
= 11708 1
+ 10145 11423
= 11710 1
+ 112 11423
= 11712 113
refl 9710
law 11714
subst 11713 9636 9490 11429 11715
+ 1 11423
= 11710 11717
refl 9707
law 11719
subst 11718 6751 17 10158 11720
subst 11711 9710 9491 11716 11721
* 11523 1
+ 55 11426
= 11723 11724
spec 6763 591 6764
spec 11725 17 11726
subst 11709 9707 9491 11722 11727
= 11318 2401
refl 11321
law 11730
subst 11729 1048 9566 11570 11731
subst 11707 9704 9491 11728 11732
refl 11322
law 11734
subst 11706 11321 9491 11733 11735
subst 11652 11653 11581 11705 11736
refl 11323
law 11738
subst 11651 11322 11581 11737 11739
subst 11326 11582 11331 11650 11740
subst 11326 11331 11315 11580 11741
= 1 11325
* 1621 274
s 11744
+ 11745 1
= 11746 1699
imp 11747 89
all 11748
imp 11749 89
+ 1704 11744
= 17 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11750 11756
imp 11757 89
imp 11758 89
imp 1696 11759
imp 11760 89
imp 11761 89
imp 254 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
* 1586 584
s 11771
+ 11772 1
= 11773 1770
imp 11774 89
all 11775
imp 11776 89
+ 1775 11771
= 17 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11777 11783
imp 11784 89
imp 11785 89
imp 1767 11786
imp 11787 89
imp 11788 89
imp 254 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
+ 1048 127
= 11798 1013
+ 2031 1
= 11800 1013
imp 11801 89
all 11802
imp 11803 89
= 274 0
imp 11804 11805
= 5536 1153
imp 11807 89
all 11808
imp 11809 89
= 6084 1267
= 1012 6198
imp 11812 89
all 11813
imp 11814 89
+ 6203 274
= 17 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 11823 89
imp 6195 11824
imp 11825 89
imp 11826 89
imp 254 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
* 59 795
= 11836 17
imp 11837 89
imp 1109 11838
imp 11839 89
imp 11840 89
imp 6120 11841
imp 11842 89
imp 11843 89
imp 11835 11844
imp 11845 89
imp 11846 89
imp 11811 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11810 11861
imp 11862 89
imp 11806 11863
imp 11864 89
+ 1697 1
= 11866 1153
imp 11867 89
all 11868
imp 11869 89
= 584 0
imp 11870 11871
= 5553 1621
imp 11873 89
all 11874
imp 11875 89
= 6186 1230
= 1012 6308
imp 11878 89
all 11879
imp 11880 89
+ 6313 274
= 17 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
imp 11889 89
imp 6305 11890
imp 11891 89
imp 11892 89
imp 254 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
* 59 1004
= 11902 17
imp 11903 89
imp 1109 11904
imp 11905 89
imp 11906 89
imp 6223 11907
imp 11908 89
imp 11909 89
imp 11901 11910
imp 11911 89
imp 11912 89
imp 11877 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11876 11927
imp 11928 89
imp 11872 11929
imp 11930 89
+ 1013 274
= 11932 1153
* 1267 591
s 11934
+ 11935 1
= 11936 3498
imp 11937 89
all 11938
imp 11939 89
+ 3503 11934
= 17 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11940 11946
imp 11947 89
imp 11948 89
imp 3495 11949
imp 11950 89
imp 11951 89
imp 254 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
* 11318 1
* 11961 584
= 11962 11319
imp 11188 11963
imp 11797 11964
imp 11960 11965
imp 11933 11966
imp 11931 11967
+ 1768 1
= 11969 1621
imp 11970 89
all 11971
imp 11972 89
= 591 0
imp 11973 11974
= 6291 1586
imp 11976 89
all 11977
imp 11978 89
= 6296 3488
= 169 9374
imp 11981 89
all 11982
imp 11983 89
imp 11984 924
all 11985
all 11986
s 6188
* 11988 5
s 11989
= 1012 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 274
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 12003 89
imp 11987 12004
imp 12005 89
imp 12006 89
imp 254 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
* 59 1145
= 12016 17
imp 12017 89
imp 1109 12018
imp 12019 89
imp 12020 89
imp 6333 12021
imp 12022 89
imp 12023 89
imp 12015 12024
imp 12025 89
imp 12026 89
imp 11980 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 11979 12041
imp 12042 89
imp 11975 12043
imp 12044 89
+ 1153 584
= 12046 1621
* 1230 762
s 12048
+ 12049 1
= 12050 7502
imp 12051 89
all 12052
imp 12053 89
+ 7507 12048
= 17 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12054 12060
imp 12061 89
imp 12062 89
imp 7499 12063
imp 12064 89
imp 12065 89
imp 254 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
* 59 591
= 12075 11744
imp 10722 12076
imp 3523 12077
imp 12074 12078
imp 12047 12079
imp 12045 12080
all 12081
+ 3496 1
= 12083 1586
imp 12084 89
all 12085
imp 12086 89
= 762 0
imp 12087 12088
= 9156 1267
imp 12090 89
all 12091
imp 12092 89
+ 3488 112
= 12094 5833
s 9256
= 169 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 924
all 12101
all 12102
s 6298
* 12104 5
s 12105
= 1012 12106
imp 12107 89
all 12108
imp 12109 89
* 1 12106
+ 12111 274
= 17 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12110 12117
imp 12118 89
imp 12119 89
imp 12103 12120
imp 12121 89
imp 12122 89
imp 254 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
= 634 11990
imp 12132 89
all 12133
imp 12134 89
+ 11995 127
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12135 12141
imp 12142 89
imp 12143 89
imp 11987 12144
imp 12145 89
imp 12146 89
imp 254 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
* 59 1266
= 12156 17
imp 12157 89
imp 1109 12158
imp 12159 89
imp 12160 89
imp 12155 12161
imp 12162 89
imp 12163 89
imp 12131 12164
imp 12165 89
imp 12166 89
imp 12095 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12093 12181
imp 12182 89
imp 12089 12183
imp 12184 89
+ 1621 591
= 12186 1586
= 1012 6095
imp 12188 89
all 12189
imp 12190 89
+ 6100 274
= 17 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 6092 12200
imp 12201 89
imp 12202 89
imp 254 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 11244 1296
imp 7527 12212
imp 12211 12213
imp 12187 12214
imp 12185 12215
all 12216
all 12217
+ 7500 1
= 12219 1267
imp 12220 89
all 12221
imp 12222 89
= 795 0
imp 12223 12224
= 9243 1230
imp 12226 89
all 12227
imp 12228 89
+ 5833 112
= 12230 5939
s 9366
= 169 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 924
all 12237
all 12238
s 9374
* 12240 5
s 12241
= 1012 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 274
= 17 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 89
imp 12239 12256
imp 12257 89
imp 12258 89
imp 254 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
= 634 12106
imp 12268 89
all 12269
imp 12270 89
+ 12111 127
= 17 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12271 12277
imp 12278 89
imp 12279 89
imp 12103 12280
imp 12281 89
imp 12282 89
imp 254 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
* 59 1229
= 12292 17
imp 12293 89
imp 1109 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
imp 12299 89
imp 12267 12300
imp 12301 89
imp 12302 89
imp 12231 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12229 12317
imp 12318 89
imp 12225 12319
imp 12320 89
imp 1109 11837
imp 6120 12322
imp 11835 12323
imp 11811 12324
imp 12321 12325
all 12326
all 12327
all 12328
+ 6093 1
= 12330 1230
imp 12331 89
all 12332
imp 12333 89
imp 12334 1212
= 9355 3488
imp 12336 89
all 12337
imp 12338 89
+ 5939 112
= 12340 6188
v n22
s 12342
= 169 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 924
all 12348
all 12349
s 12096
* 12351 5
s 12352
= 1012 12353
imp 12354 89
all 12355
imp 12356 89
* 1 12353
+ 12358 274
= 17 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12357 12364
imp 12365 89
imp 12366 89
imp 12350 12367
imp 12368 89
imp 12369 89
imp 254 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
= 634 12242
imp 12379 89
all 12380
imp 12381 89
+ 12247 127
= 17 12383
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 12382 12388
imp 12389 89
imp 12390 89
imp 12239 12391
imp 12392 89
imp 12393 89
imp 254 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 1300
imp 12403 89
imp 12404 89
imp 12378 12405
imp 12406 89
imp 12407 89
imp 12341 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12339 12422
imp 12423 89
imp 12335 12424
imp 12425 89
imp 6223 1553
imp 11901 12427
imp 11877 12428
imp 12426 12429
all 12430
all 12431
all 12432
all 12433
+ 6196 1
= 12435 584
imp 12436 89
all 12437
imp 12438 89
imp 12439 1212
= 1214 5833
imp 12441 89
all 12442
imp 12443 89
= 1219 6298
v n23
s 12446
= 169 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 924
all 12452
all 12453
s 12232
* 12455 5
s 12456
= 1012 12457
imp 12458 89
all 12459
imp 12460 89
* 1 12457
+ 12462 274
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12461 12468
imp 12469 89
imp 12470 89
imp 12454 12471
imp 12472 89
imp 12473 89
imp 254 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 1303
imp 12483 89
imp 12484 89
imp 12445 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12444 12499
imp 12500 89
imp 12440 12501
imp 12502 89
= 1143 3488
imp 12015 1554
imp 12504 12505
imp 12503 12506
all 12507
all 12508
all 12509
all 12510
all 12511
spec 1563 1013 4319
spec 12512 1048 12513
spec 12434 274 12514
spec 12329 127 12515
spec 12218 11318 12516
spec 12082 11321 12517
spec 11968 5 12518
mp 11865 12519 4319
= 11932 1
+ 591 127
s 12522
+ 762 274
s 12524
= 12525 193
refl 12523
law 12527
subst 12526 12522 762 4319 12528
+ 127 591
+ 51 12530
= 1 12525
= 12525 1
+ 12530 51
+ 274 762
+ 12535 51
= 12536 1
+ 127 9566
spec 7794 591 7800
+ 127 3062
+ 274 3220
= 12541 2248
refl 12540
law 12543
subst 12542 3062 9566 11552 12544
+ 12535 1
+ 274 5111
= 12546 12547
+ 5703 1
= 12549 7795
all 12550
spec 23 127 4319
spec 12551 591 12552
spec 12548 51 12553
subst 12537 12540 12538 12545 12554
subst 12537 12538 12531 12539 12555
s 12530
= 1 12536
+ 12530 0
s 12559
+ 12535 0
s 12561
= 12562 193
add0 12530
law 12564
refl 12560
law 12566
subst 12563 12559 12530 12565 12567
addS 12530 0
law 12569
subst 12537 12560 12557 12568 12570
refl 12534
law 12572
subst 12558 12534 12557 12571 12573
spec 11550 127 11551
subst 12526 12522 12530 12575 12528
subst 12533 12557 12534 12574 12576
subst 12533 12534 12531 12556 12577
subst 12532 12523 12531 12578 12528
+ 9566 127
+ 11523 274
= 12581 1
+ 51 12522
+ 51 12524
= 12584 231
refl 12583
law 12586
subst 12585 12522 12530 12575 12587
+ 11523 1
+ 51 5111
= 12589 12590
spec 4465 591 4466
spec 12591 127 12592
subst 12582 12583 12531 12588 12593
= 11932 7785
refl 11798
law 12596
subst 12595 1048 9566 11570 12597
subst 12521 12580 12531 12594 12598
subst 12521 12531 12523 12579 12599
subst 12521 12523 1013 12529 12600
mp 11799 12520 12601
= 3330 1588
imp 12603 89
all 12604
imp 12605 89
+ 1593 584
= 17 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12606 12612
imp 12613 89
imp 12614 89
imp 1585 12615
imp 12616 89
imp 12617 89
imp 254 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
= 737 1269
imp 12627 89
all 12628
imp 12629 89
+ 1274 112
= 17 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
imp 12638 89
imp 1265 12639
imp 12640 89
imp 12641 89
imp 254 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
* 1267 112
s 12651
+ 12652 1
= 12653 3498
imp 12654 89
all 12655
imp 12656 89
+ 3503 12651
= 17 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12657 12663
imp 12664 89
imp 12665 89
imp 3495 12666
imp 12667 89
imp 12668 89
imp 254 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12650 12677
spec 984 762 4319
spec 12678 112 12679
mp 12626 12680 4319
mp 11797 12602 12681
= 737 1588
imp 12683 89
all 12684
imp 12685 89
+ 1593 112
= 17 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12686 12692
imp 12693 89
imp 12694 89
imp 1585 12695
imp 12696 89
imp 12697 89
imp 254 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
* 1586 112
s 12707
+ 12708 1
= 12709 1770
imp 12710 89
all 12711
imp 12712 89
+ 1775 12707
= 17 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12713 12719
imp 12720 89
imp 12721 89
imp 1767 12722
imp 12723 89
imp 12724 89
imp 254 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12706 12733
spec 984 591 4319
spec 12734 17 12735
mp 1906 12736 4319
mp 11770 12682 12737
mp 1075 12738 4319
subst 11743 11323 11318 12739 11739
subst 11320 11323 11315 11742 12740
* 1153 1
= 11316 12742
= 12522 762
imp 8572 11871
imp 5151 11907
imp 12746 89
imp 12747 89
imp 8602 12748
imp 12749 89
imp 12750 89
imp 8578 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 8577 12765
imp 12766 89
imp 12745 12767
imp 12768 89
imp 9084 11974
imp 5860 12021
imp 12771 89
imp 12772 89
imp 8673 12773
imp 12774 89
imp 12775 89
imp 9090 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 9089 12790
imp 12791 89
imp 12770 12792
imp 12793 89
= 12524 795
= 1207 1269
imp 12796 89
all 12797
imp 12798 89
+ 1274 591
= 17 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12799 12805
imp 12806 89
imp 12807 89
imp 1265 12808
imp 12809 89
imp 12810 89
imp 254 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
* 328 591
= 12820 127
imp 11188 12821
imp 12626 12822
imp 12819 12823
imp 12795 12824
imp 12794 12825
imp 9160 12088
imp 5966 12161
imp 12828 89
imp 12829 89
imp 9201 12830
imp 12831 89
imp 12832 89
imp 9166 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 9165 12847
imp 12848 89
imp 12827 12849
imp 12850 89
+ 795 584
= 12852 1004
= 5536 1232
imp 12854 89
all 12855
imp 12856 89
+ 1237 762
= 17 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12857 12863
imp 12864 89
imp 12865 89
imp 1228 12866
imp 12867 89
imp 12868 89
imp 254 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
= 1295 274
imp 10722 12878
imp 1294 12879
imp 12877 12880
imp 12853 12881
imp 12851 12882
all 12883
imp 9247 12224
imp 9314 12297
imp 12886 89
imp 12887 89
imp 9290 12888
imp 12889 89
imp 12890 89
imp 9255 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 9253 12905
imp 12906 89
imp 12885 12907
imp 12908 89
+ 1004 591
= 12910 1145
imp 11244 11837
imp 2786 12912
imp 8532 12913
imp 12911 12914
imp 12909 12915
all 12916
all 12917
= 9355 1266
imp 12919 89
all 12920
imp 12921 89
= 1004 0
imp 12922 12923
+ 1266 1
= 12925 1229
imp 12926 89
all 12927
imp 12928 89
+ 1221 112
= 12930 4162
= 634 9265
imp 12932 89
all 12933
imp 12934 89
+ 9270 127
= 17 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12935 12941
imp 12942 89
imp 12943 89
imp 9263 12944
imp 12945 89
imp 12946 89
imp 254 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
* 59 1258
= 12956 17
imp 12957 89
imp 1109 12958
imp 12959 89
imp 12960 89
imp 12955 12961
imp 12962 89
imp 12963 89
imp 9401 12964
imp 12965 89
imp 12966 89
imp 12931 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12929 12981
imp 12982 89
imp 12924 12983
imp 12984 89
imp 1109 11903
imp 5151 12986
imp 8602 12987
imp 8578 12988
imp 12985 12989
all 12990
all 12991
all 12992
+ 3488 1
= 12994 1229
imp 12995 89
all 12996
imp 12997 89
imp 12998 1212
+ 1229 1
= 13000 1258
imp 13001 89
all 13002
imp 13003 89
+ 4162 112
= 13005 5825
= 169 12342
imp 13007 89
all 13008
imp 13009 89
imp 13010 924
all 13011
all 13012
* 12096 5
s 13014
= 1012 13015
imp 13016 89
all 13017
imp 13018 89
* 1 13015
+ 13020 274
= 17 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13019 13026
imp 13027 89
imp 13028 89
imp 13013 13029
imp 13030 89
imp 13031 89
imp 254 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
= 634 9376
imp 13041 89
all 13042
imp 13043 89
+ 9381 127
= 17 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13044 13050
imp 13051 89
imp 13052 89
imp 9373 13053
imp 13054 89
imp 13055 89
imp 254 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 1300
imp 13065 89
imp 13066 89
imp 13040 13067
imp 13068 89
imp 13069 89
imp 13006 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13004 13084
imp 13085 89
imp 12999 13086
imp 13087 89
imp 5860 1553
imp 8673 13089
imp 9090 13090
imp 13088 13091
all 13092
all 13093
all 13094
all 13095
+ 5833 1
= 13097 584
imp 13098 89
all 13099
imp 13100 89
imp 13101 1212
= 1214 1221
imp 13103 89
all 13104
imp 13105 89
= 1219 5931
= 169 12446
imp 13108 89
all 13109
imp 13110 89
imp 13111 924
all 13112
all 13113
* 12232 5
s 13115
= 1012 13116
imp 13117 89
all 13118
imp 13119 89
* 1 13116
+ 13121 274
= 17 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
imp 13129 89
imp 13114 13130
imp 13131 89
imp 13132 89
imp 254 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 1303
imp 13142 89
imp 13143 89
imp 13107 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13106 13158
imp 13159 89
imp 13102 13160
imp 13161 89
= 1143 1258
imp 9201 1554
imp 13163 13164
imp 13162 13165
all 13166
all 13167
all 13168
all 13169
all 13170
spec 1563 762 4319
spec 13171 591 13172
spec 13096 584 13173
spec 12993 127 13174
spec 12918 112 13175
spec 12884 17 13176
spec 12826 5 13177
mp 12769 13178 4319
mp 12744 13179 4319
mp 12626 13180 4319
mp 1906 13181 4319
mp 1075 13182 4319
refl 11314
law 13184
subst 12743 9516 112 13183 13185
subst 11317 11318 11315 12741 13186
* 17 11337
* 5 13188
+ 9484 13189
= 1 11316
* 11523 9484
+ 51 795
* 112 591
* 17 13194
* 13193 13195
= 13196 1
* 51 9484
* 762 9484
+ 13198 13199
* 51 13195
* 795 13195
+ 13201 13202
= 13203 1
+ 9484 13199
+ 13195 13202
+ 13195 1
= 13206 13207
= 13202 1
* 762 5370
* 5 13210
* 795 13194
* 17 13212
= 13213 70
= 13212 1
* 17 11605
* 795 591
* 112 13217
= 13218 328
* 795 1
* 1 795
= 13220 13221
spec 66 762 4319
spec 13222 584 13223
refl 13216
law 13225
subst 13219 11605 11337 13224 13226
* 11434 584
* 112 795
* 13229 1
* 112 13220
= 13230 13231
spec 9534 762 9535
spec 13232 584 13233
* 5541 584
* 795 112
* 13236 591
= 13237 9518
spec 13222 17 13223
refl 13235
law 13240
subst 13238 5541 11434 13239 13241
= 1 13237
* 13236 1
* 795 328
= 13244 13245
* 1004 5
* 13247 1
* 1004 59
= 13248 13249
all 13250
spec 86 762 4319
spec 13251 17 13252
spec 13246 584 13253
subst 13243 13235 13210 13254 13241
subst 13215 13235 13228 13242 13255
subst 13215 13228 13216 13234 13256
subst 13215 13216 13188 13227 13257
refl 13211
law 13259
subst 13214 13210 13188 13258 13260
* 2371 5370
* 17 795
* 13263 1
* 17 13220
= 13264 13265
spec 9512 762 9513
spec 13266 5370 13267
* 9647 5370
* 5558 13194
* 1 13194
= 13270 13271
spec 13222 5 13223
refl 13269
law 13274
subst 13272 9647 2371 13273 13275
= 1 13270
* 5558 1
* 795 70
= 13278 13279
spec 13251 5 13252
spec 13280 5370 13281
subst 13277 13269 13199 13282 13275
subst 13209 13269 13262 13276 13283
subst 13209 13262 13211 13268 13284
subst 13209 13211 13189 13261 13285
refl 13205
law 13287
subst 13208 13199 13189 13286 13288
+ 1 13202
= 13203 13290
spec 56 9484 4319
refl 13200
law 13293
subst 13291 13198 9484 13292 13294
subst 13204 13205 13190 13289 13295
* 13193 1
+ 55 13220
= 13297 13298
spec 6763 762 6764
spec 13299 9484 13300
subst 13197 13200 13190 13296 13301
* 11523 9516
* 13193 9517
= 13304 13297
= 9517 1
subst 13306 9505 9484 9515 9525
refl 13303
law 13308
subst 13305 9516 9484 13307 13309
* 1 9517
= 11316 13311
= 1153 1
+ 1 795
= 5818 13314
spec 15 762 4319
spec 13315 51 13316
= 1 3109
= 3109 1
+ 795 0
s 13320
= 13321 193
add0 762
law 13323
refl 11557
law 13325
subst 13322 11556 762 13324 13326
addS 762 0
law 13328
subst 13319 11557 1013 13327 13329
refl 3220
law 13331
subst 13318 3220 1013 13330 13332
subst 13313 3220 11523 13317 13333
subst 13312 1013 11523 13334 13185
subst 11317 13303 13192 13310 13335
subst 11317 13192 13190 13302 13336
subst 13191 11314 13190 13337 13185
* 11338 6752
* 591 795
+ 591 13340
* 13341 9500
= 13342 1
* 11337 6752
+ 9608 13344
* 13340 9500
+ 9611 13346
= 13347 1
+ 9484 13344
+ 13195 13346
= 13350 13207
= 13346 1
* 5 11434
* 584 13353
* 17 13229
* 591 13355
= 13356 1
* 584 11434
* 5 13358
* 591 13229
* 17 13360
= 13361 70
= 13360 1
* 5370 762
* 13194 1
* 112 9621
= 13365 13366
spec 9534 584 9535
spec 13367 762 13368
* 5231 762
* 5242 795
= 13371 13221
refl 13370
law 13373
subst 13372 5231 5370 9624 13374
= 1 13371
* 5242 1
* 591 328
= 13377 13378
spec 9651 17 9652
spec 13379 762 13380
subst 13376 13370 13358 13381 13374
subst 13363 13370 13364 13375 13382
subst 13363 13364 13188 13369 13383
refl 13359
law 13385
subst 13362 13358 13188 13384 13386
* 2327 11434
spec 9631 11434 9632
* 9634 11434
* 9636 13229
* 1 13229
= 13391 13392
refl 13390
law 13394
subst 13393 9634 2327 9639 13395
= 1 13391
spec 9646 11434 9653
subst 13397 13390 13354 13398 13395
subst 13357 13390 13388 13396 13399
subst 13357 13388 13359 13389 13400
subst 13357 13359 13189 13387 13401
* 762 6752
* 584 13403
* 795 9500
* 591 13405
= 13406 9621
= 13405 1
* 5 5541
* 17 13236
= 13410 70
refl 13409
law 13412
subst 13411 5541 11434 13239 13413
* 2371 17
spec 13266 17 13267
* 9647 17
* 5558 112
= 13418 2401
refl 13417
law 13420
subst 13419 9647 2371 13273 13421
= 1 13418
spec 13280 17 13281
subst 13423 13417 13403 13424 13421
subst 13408 13417 13415 13422 13425
subst 13408 13415 13409 13416 13426
subst 13408 13409 13353 13414 13427
refl 13404
law 13429
subst 13407 13403 13353 13428 13430
* 13340 1
* 591 13220
= 13432 13433
spec 9651 762 9652
spec 13434 6752 13435
subst 13352 13404 13354 13431 13436
subst 13352 13354 13189 13402 13437
refl 13349
law 13439
subst 13351 13344 13189 13438 13440
+ 1 13346
= 13347 13442
refl 13345
law 13444
subst 13443 9608 9484 9658 13445
subst 13348 13349 13190 13441 13446
* 13341 1
+ 9621 13432
= 13448 13449
+ 762 5
* 13451 1
+ 11426 59
= 13452 13453
all 13454
spec 80 584 4319
spec 13455 11337 13456
spec 13450 6752 13457
subst 13343 13345 13190 13447 13458
* 11338 69
* 13341 421
= 13461 13448
refl 13460
law 13463
subst 13462 69 6752 9522 13464
= 11312 9681
= 11293 1
* 11523 584
* 13193 591
= 13469 1
* 51 584
+ 13471 11605
* 51 591
+ 13473 13217
= 13474 1
+ 584 11605
+ 591 13217
= 13477 2756
refl 13476
law 13479
subst 13478 11605 11337 13224 13480
+ 1 13217
= 13474 13482
spec 56 584 4319
refl 13472
law 13485
subst 13483 13471 584 13484 13486
subst 13475 13476 11338 13481 13487
spec 13299 584 13300
subst 13470 13472 11338 13488 13489
= 11293 9518
refl 11287
law 13492
subst 13491 1013 11523 13334 13493
subst 13467 13468 11338 13490 13494
* 11287 69
refl 13496
law 13497
subst 13466 11287 11338 13495 13498
subst 11313 13460 13339 13465 13499
subst 11313 13339 13190 13459 13500
subst 11313 13190 11314 13338 13501
subst 11313 11314 11315 13187 13502
subst 11311 69 193 4319 13503
mp 11292 11308 13504
mp 11289 4319 13505
intro 13506
gen 13507
mp 11203 11286 13508
intro 13509
dne 13510
mp 11200 4319 13511
intro 13512
gen 13513
mp 8863 8864 13514
intro 13515
dne 13516
mp 11197 4319 13517
intro 13518
gen 13519
mp 11190 11191 13520
intro 13521
dne 13522
mp 11194 4319 13523
intro 13524
gen 13525
mp 11190 11191 13526
intro 13527
dne 13528
mp 11177 4319 13529
intro 13530
gen 13531
mp 1879 11176 13532
intro 13533
dne 13534
mp 3039 4319 13535
intro 13536
= 643 10788
= 1 17
imp 2564 191
imp 1570 13540
imp 5258 191
= 25 584
imp 13543 89
all 13544
imp 13545 89
= 1143 795
imp 3364 1845
imp 13548 89
imp 13549 89
imp 13547 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13546 13564
imp 13565 89
imp 13542 13566
imp 13567 89
imp 13568 191
imp 5258 13569
all 13570
spec 1870 112 4319
spec 13571 17 13572
spec 13541 5 13573
mp 1875 13574 4319
mp 1954 13575 4319
refl 5
law 13577
subst 13539 5 0 13576 13578
* 633 0
= 13580 10862
imp 10861 191
imp 1758 13582
= 10888 17
imp 13584 89
all 13585
imp 13586 89
imp 13587 191
= 25 861
imp 13589 89
all 13590
imp 13591 89
= 1143 1153
imp 10922 1845
imp 13594 89
imp 13595 89
imp 13593 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13592 13610
imp 13611 89
imp 13588 13612
imp 13613 89
imp 13614 191
imp 13587 13615
all 13616
spec 1870 373 4319
spec 13617 168 13618
spec 13583 1 13619
= 1754 6
imp 13621 89
all 13622
imp 13623 89
imp 4360 13624
spec 175 373 4319
spec 13625 17 13626
mp 1875 13627 4319
mp 2087 13620 13628
mp 3036 13629 4319
subst 6513 1 0 13630 6550
= 13580 1
* 0 168
* 0 373
= 1 13634
= 13634 1
* 0 4406
spec 49 4406 4319
= 13634 48
refl 13633
law 13640
subst 13639 168 4406 8433 13641
subst 13636 13637 0 13638 13642
subst 13635 13633 0 13643 13641
* 4372 0
mul0 4372
law 13646
= 13580 8460
* 373 0
refl 13649
law 13650
subst 13648 373 4372 4395 13651
subst 13632 13645 0 13647 13652
subst 13632 0 13633 13644 13653
subst 13581 0 1 13631 13654
subst 13538 0 5 13579 13655
mp 3039 4319 13656
intro 13657
mp 11171 13537 13658
intro 13659
dne 13660
intro 13661
intro 13662
gen 13663
gen 13664
gen 13665
gen 13666
mp 3045 11170 13667
intro 13668
imp 565 316
= 113 51
imp 13671 89
all 13672
imp 13673 89
imp 13674 191
imp 13675 89
imp 13670 13676
imp 13677 89
imp 13678 89
all 13679
= 25 127
imp 13681 89
all 13682
imp 13683 89
imp 13684 351
= 128 17
imp 13686 89
all 13687
imp 13688 89
imp 13689 191
imp 13690 89
imp 13685 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
spec 998 5 4319
spec 13696 51 13697
= 5 51
= 737 0
imp 13700 89
all 13701
imp 13702 89
imp 13703 191
= 2 112
imp 13705 89
all 13706
imp 13707 89
= 1343 584
imp 1180 2585
imp 13710 89
imp 13711 89
imp 13709 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13708 13726
imp 13727 89
imp 13704 13728
imp 13729 89
imp 13730 2890
imp 13731 89
imp 13732 89
imp 1392 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
spec 2619 1 4319
spec 2618 5 13742
= 231 4382
imp 13744 89
all 13745
imp 13746 89
= 231 8419
imp 13747 13748
+ 4382 1
= 13750 51
imp 13751 89
all 13752
imp 13753 89
imp 13754 191
imp 13755 89
imp 13749 13756
imp 13757 89
imp 6492 2890
imp 13759 89
imp 13760 89
imp 1392 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 6533 2528
imp 13770 89
imp 13771 89
imp 1392 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 2959 89
all 13781
imp 13782 89
imp 13783 13744
+ 2958 1
= 13785 51
imp 13786 89
all 13787
imp 13788 89
imp 13789 191
imp 13790 89
imp 13784 13791
imp 13792 89
imp 13730 2528
imp 13794 89
imp 13795 89
imp 1392 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13793 13804
imp 13780 13805
= 231 11556
imp 13807 89
all 13808
imp 13809 89
imp 13810 6515
+ 11556 1
= 13812 51
imp 13813 89
all 13814
imp 13815 89
imp 13816 191
imp 13817 89
imp 13811 13818
imp 13819 89
imp 13820 2995
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 2890
imp 13826 89
imp 13827 89
imp 1392 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 2969 13741
imp 13836 13837
all 13838
= 231 12852
imp 13840 89
all 13841
imp 13842 89
= 231 12524
imp 13843 13844
+ 12852 1
= 13846 51
imp 13847 89
all 13848
imp 13849 89
imp 13850 191
imp 13851 89
imp 13845 13852
imp 13853 89
imp 13854 2883
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 2890
imp 13860 89
imp 13861 89
imp 1075 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
= 231 1881
imp 13871 89
all 13872
imp 13873 89
+ 274 17
= 231 13875
imp 13874 13876
+ 1881 1
= 13878 51
imp 13879 89
all 13880
imp 13881 89
imp 13882 191
imp 13883 89
imp 13877 13884
imp 13885 89
imp 13886 2946
imp 13870 13887
all 13888
all 13889
spec 2951 17 4319
spec 13890 0 13891
spec 13839 5 13892
spec 13806 1 13893
mp 13769 13894 4319
imp 235 7961
= 8 51
imp 13897 89
all 13898
imp 13899 89
imp 13900 1571
imp 13901 89
imp 13896 13902
imp 13903 89
= 1 4382
refl 8419
law 13906
subst 13905 8419 17 8423 13907
subst 13904 17 8419 13908 4319
mp 13758 13895 13909
mp 13741 13743 13910
mp 13699 4319 13911
intro 13912
gen 13913
mp 13680 13698 13914
intro 13915
dne 13916
intro 13917
gen 13918
gen 13919
mp 3014 13669 13920
intro 13921
= 634 584
imp 13923 89
all 13924
imp 13925 89
imp 13926 191
= 1214 127
imp 13928 89
all 13929
imp 13930 89
= 1219 591
imp 1906 2505
imp 13933 89
imp 13934 89
imp 13932 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13931 13949
imp 13950 89
imp 13927 13951
imp 13952 89
imp 13953 2528
imp 13954 89
imp 13955 89
imp 1204 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 2888 89
all 13965
imp 7744 2192
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
spec 2201 127 4319
spec 13974 112 13975
= 1012 591
imp 13977 89
all 13978
imp 13979 89
imp 13980 191
= 2756 274
imp 13982 89
all 13983
imp 13984 89
= 2761 762
imp 1613 7077
imp 13987 89
imp 13988 89
imp 13986 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 13985 14003
imp 14004 89
imp 13981 14005
imp 14006 89
imp 14007 6255
imp 14008 89
imp 14009 89
imp 1930 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
= 127 70
imp 14019 89
imp 13953 14020
imp 14021 89
imp 14022 89
imp 1040 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
spec 14016 5 4319
spec 14026 1 4319
mp 1075 4319 4319
= 4406 1796
imp 2231 14032
imp 2238 2655
imp 14034 89
imp 14033 14035
imp 14036 89
imp 2754 2655
imp 1368 9733
imp 14039 89
imp 14040 89
imp 2762 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 2760 14055
imp 14056 89
imp 14038 14057
imp 14058 89
imp 14059 89
imp 2750 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 2848 2882
imp 14065 14066
imp 5109 2655
imp 5151 2663
imp 14069 89
imp 14070 89
imp 1368 14071
imp 14072 89
imp 14073 89
imp 5117 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 5115 14088
imp 14089 89
imp 14068 14090
imp 14091 89
imp 14092 89
imp 5105 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 2750 2810
imp 14098 14099
all 14100
+ 1004 127
= 231 14102
imp 14103 89
all 14104
imp 14105 89
= 231 1219
imp 14106 14107
+ 14102 1
= 14109 51
imp 14110 89
all 14111
imp 14112 89
imp 14113 191
imp 14114 89
imp 14108 14115
imp 14116 89
imp 14117 2688
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 14107 89
all 14123
imp 14124 89
= 231 6413
imp 14125 14126
+ 1219 1
= 14128 51
imp 14129 89
all 14130
imp 14131 89
imp 14132 191
imp 14133 89
imp 14127 14134
imp 14135 89
imp 14136 2191
imp 14122 14137
all 14138
all 14139
spec 2698 274 4319
spec 14140 127 14141
spec 14101 1 14142
spec 14067 17 14143
mp 2888 14144 4319
mp 14037 14145 4319
mp 2935 4319 14146
imp 5181 6255
imp 14148 89
imp 14149 89
imp 1930 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 5890 9116
imp 14159 89
imp 14160 89
imp 1648 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 2816 14019
imp 1040 14170
imp 14169 14171
imp 5996 9227
imp 14173 89
imp 14174 89
imp 2278 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 5181 6254
imp 1930 14184
imp 14183 14185
all 14186
= 231 8006
imp 14188 89
all 14189
imp 14190 89
imp 14191 5905
+ 8006 1
= 14193 51
imp 14194 89
all 14195
imp 14196 89
imp 14197 191
imp 14198 89
imp 14192 14199
imp 14200 89
= 7 1145
imp 14202 89
all 14203
imp 14204 89
imp 14205 1571
= 9249 5
imp 14207 89
all 14208
imp 14209 89
= 9254 127
imp 9314 1654
imp 14212 89
imp 14213 89
imp 1368 14214
imp 14215 89
imp 14216 89
imp 14211 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14210 14231
imp 14232 89
imp 14206 14233
imp 14234 89
imp 14235 89
imp 14201 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 2528
imp 14242 89
imp 14243 89
imp 1294 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 5890 2309
imp 1648 14253
imp 14252 14254
all 14255
all 14256
+ 1229 591
= 231 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 6012
+ 14258 1
= 14264 51
imp 14265 89
all 14266
imp 14267 89
imp 14268 191
imp 14269 89
imp 14263 14270
imp 14271 89
imp 14272 2811
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 2528
imp 14278 89
imp 14279 89
imp 1204 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 6017 89
all 14289
imp 14290 89
imp 14291 14103
+ 6016 1
= 14293 51
imp 14294 89
all 14295
imp 14296 89
imp 14297 191
imp 14298 89
imp 14292 14299
imp 14300 89
imp 14301 2303
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 2309
imp 2226 14307
imp 14288 14308
all 14309
all 14310
all 14311
spec 2834 274 4319
spec 14312 127 14313
spec 14257 112 14314
spec 14187 5 14315
spec 14172 1 14316
mp 14158 14317 4319
mp 1075 14318 4319
mp 2888 14319 4319
mp 2889 14147 14320
intro 14321
mp 2937 14031 14322
intro 14323
mp 2940 14030 14324
intro 14325
mp 14028 14029 14326
intro 14327
mp 14018 4319 14328
intro 14329
gen 14330
mp 13966 13976 14331
intro 14332
dne 14333
mp 13964 4319 14334
intro 14335
gen 14336
mp 8863 8864 14337
intro 14338
dne 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
gen 14345
mp 2952 13922 14346
intro 14347
= 112 69
= 127 421
* 127 112
= 64 14351
= 3330 1015
imp 14353 89
all 14354
imp 14355 89
+ 1020 584
= 17 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14356 14362
imp 14363 89
imp 14364 89
imp 1011 14365
imp 14366 89
imp 14367 89
imp 254 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 10722 6509
imp 1180 14377
imp 11244 104
imp 1648 14379
all 14380
spec 1551 274 4319
spec 14381 5 14382
spec 14378 112 14383
mp 1204 14384 4319
mp 14376 14385 4319
subst 13539 5 112 14386 13578
= 9554 14351
= 112 0
imp 2754 14389
= 12075 17
imp 14391 89
imp 1109 14392
imp 14393 89
imp 14394 89
imp 2786 14395
imp 14396 89
imp 14397 89
imp 1368 14398
imp 14399 89
imp 14400 89
imp 2762 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 2760 14415
imp 14416 89
imp 14390 14417
imp 14418 89
imp 14419 89
imp 2750 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 5181 104
imp 14098 14426
imp 5816 2655
imp 5860 2663
imp 14429 89
imp 14430 89
imp 1368 14431
imp 14432 89
imp 14433 89
imp 5824 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 5822 14448
imp 14449 89
imp 14428 14450
imp 14451 89
imp 14452 89
imp 5812 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 5890 104
imp 14458 14459
all 14460
+ 1145 127
= 231 14462
imp 14463 89
all 14464
imp 14465 89
= 231 2761
imp 14466 14467
+ 14462 1
= 14469 51
imp 14470 89
all 14471
imp 14472 89
imp 14473 191
imp 14474 89
imp 14468 14475
imp 14476 89
imp 14477 2688
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14477 2722
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 104
imp 14482 14488
all 14489
all 14490
spec 2732 584 4319
spec 14491 274 14492
spec 14461 1 14493
spec 14427 17 14494
mp 2816 14495 4319
mp 14425 14496 4319
subst 6513 1 17 14497 6550
refl 421
law 14499
subst 14388 17 1 14498 14500
subst 14352 112 5 14387 14501
subst 9028 59 421 14502 4319
intro 14503
mp 2527 4319 4319
intro 14505
intro 14506
mp 2817 4319 14507
intro 14508
dne 14509
mp 2527 14504 14510
intro 14511
mp 2816 4319 4319
intro 14513
intro 14514
mp 2817 4319 14515
intro 14516
dne 14517
mp 2816 14512 14518
intro 14519
mp 2818 4319 4319
intro 14521
intro 14522
mp 2820 4319 14523
intro 14524
dne 14525
mp 2818 14520 14526
intro 14527
mp 1204 4319 4319
intro 14529
intro 14530
mp 2820 4319 14531
intro 14532
dne 14533
mp 1204 14528 14534
intro 14535
mp 2821 14536 4319
mp 14350 4319 14537
intro 14538
gen 14539
mp 2823 4319 14540
intro 14541
dne 14542
mp 14349 4319 14543
intro 14544
gen 14545
mp 2826 4319 14546
intro 14547
dne 14548
intro 14549
intro 14550
intro 14551
gen 14552
gen 14553
gen 14554
gen 14555
gen 14556
mp 2835 14348 14557
intro 14558
imp 583 14389
= 2253 274
imp 2278 14395
imp 14562 89
imp 14563 89
imp 1040 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 8806 14581
imp 14582 89
imp 14560 14583
imp 14584 89
imp 583 191
imp 1040 2914
imp 14587 89
imp 14588 89
imp 14561 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 8806 14603
imp 14604 89
imp 14586 14605
imp 14606 89
imp 14607 6725
imp 14585 14608
imp 6811 1571
imp 1180 2861
imp 14611 89
imp 14612 89
imp 6817 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 6816 14627
imp 14628 89
imp 14610 14629
imp 14630 89
imp 6838 104
imp 14631 14632
all 14633
spec 1984 1 4319
spec 1983 112 14635
spec 14634 17 14636
spec 14609 5 14637
mp 2687 14638 4319
imp 2246 2655
imp 2278 2663
imp 14641 89
imp 14642 89
imp 1368 14643
imp 14644 89
imp 14645 89
imp 2254 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 2252 14660
imp 14661 89
imp 14640 14662
imp 14663 89
imp 14664 89
imp 2242 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 2852 14389
imp 1294 14395
imp 14672 89
imp 14673 89
imp 1368 14674
imp 14675 89
imp 14676 89
imp 2858 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 2857 14691
imp 14692 89
imp 14671 14693
imp 14694 89
imp 14695 89
imp 2848 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 2242 14664
imp 14701 14702
all 14067
imp 5021 2688
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 7744 2191
imp 14709 14710
all 14711
all 14712
spec 2698 127 4319
spec 14713 112 14714
spec 14704 5 14715
spec 14703 1 14716
mp 14670 14717 4319
mp 2650 14718 4319
mp 2721 14639 14719
intro 14720
mp 2687 4319 4319
intro 14722
intro 14723
mp 2689 4319 14724
intro 14725
dne 14726
mp 2687 14721 14727
intro 14728
mp 2650 4319 4319
intro 14730
intro 14731
mp 2689 4319 14732
intro 14733
dne 14734
mp 2650 14729 14735
intro 14736
mp 2690 14737 4319
mp 37 4319 14738
intro 14739
gen 14740
mp 2692 4319 14741
intro 14742
dne 14743
intro 14744
intro 14745
gen 14746
gen 14747
gen 14748
gen 14749
mp 2733 14559 14750
intro 14751
= 169 127
imp 14753 89
all 14754
imp 14755 89
imp 14756 2655
= 1577 274
imp 1040 2666
imp 14759 89
imp 14760 89
imp 14758 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 13689 14775
imp 14776 89
imp 14757 14777
imp 14778 89
imp 2246 14389
imp 1368 14564
imp 14781 89
imp 14782 89
imp 2254 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 2252 14797
imp 14798 89
imp 14780 14799
imp 14800 89
= 4461 1002
imp 2640 14802
imp 2646 1571
imp 14804 89
imp 14803 14805
imp 14806 89
= 4461 1796
imp 2231 14808
imp 2238 1571
imp 14810 89
imp 14809 14811
imp 14812 89
imp 2242 104
imp 14813 14814
= 4461 2227
imp 2838 14816
imp 2844 1571
imp 14818 89
imp 14817 14819
imp 14820 89
imp 2848 104
imp 14821 14822
all 14823
= 18 2739
imp 7356 14825
= 2742 112
imp 14827 89
all 14828
imp 14829 89
imp 14830 1571
imp 14831 89
imp 14826 14832
imp 14833 89
imp 7356 7943
imp 14830 191
imp 14836 89
imp 14835 14837
imp 14838 89
imp 14839 104
imp 14834 14840
all 14841
all 14842
spec 2636 1002 4319
spec 14843 51 14844
spec 14824 1 14845
spec 14815 5 14846
mp 2650 14847 4319
mp 14807 14848 4319
subst 14801 1 5 14849 4319
intro 14850
mp 2687 14851 14727
intro 14852
mp 2650 14853 14735
intro 14854
mp 2690 14855 4319
mp 14779 4319 14856
intro 14857
gen 14858
mp 2692 4319 14859
intro 14860
dne 14861
intro 14862
intro 14863
gen 14864
gen 14865
gen 14866
gen 14867
mp 2699 14752 14868
intro 14869
imp 132 89
= 18 25
= 4417 13
= 112 5
imp 14873 14874
all 14875
spec 46 5 4319
spec 14876 1 14877
spec 44 17 14878
= 2157 1
= 1 135
imp 2252 89
imp 14882 8754
spec 206 112 4319
spec 14883 17 14884
mp 14871 14885 4319
mp 1880 8842 14886
refl 25
law 14888
subst 14881 25 112 14887 14889
mp 2622 4319 4319
intro 14891
intro 14892
mp 2625 4319 14893
intro 14894
dne 14895
mp 1880 14896 14886
subst 14880 112 25 14890 14897
mp 14872 14879 14898
mp 104 4319 14899
intro 14900
mp 2628 4319 4319
intro 14902
intro 14903
mp 2630 4319 14904
intro 14905
dne 14906
mp 132 14907 4319
subst 6513 1 0 14908 6550
mp 2623 4319 4319
intro 14910
intro 14911
mp 2625 4319 14912
intro 14913
dne 14914
mp 132 14915 4319
subst 6509 0 1 14909 14916
mp 104 4319 14917
intro 14918
mp 14871 14901 14919
intro 14920
dne 14921
intro 14922
intro 14923
gen 14924
gen 14925
gen 14926
gen 14927
mp 2637 14870 14928
intro 14929
* 51 51
spec 56 51 4319
imp 258 1341
= 2 17
imp 14934 89
all 14935
imp 14936 89
= 1343 274
imp 1040 1401
imp 14939 89
imp 14940 89
imp 14938 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14937 14955
imp 14956 89
imp 14933 14957
imp 14958 89
= 1012 0
imp 14960 89
all 14961
imp 14962 89
imp 14963 191
= 2 274
imp 14965 89
all 14966
imp 14967 89
= 1343 762
imp 1613 2585
imp 14970 89
imp 14971 89
imp 14969 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14968 14986
imp 14987 89
imp 14964 14988
imp 14989 89
imp 14990 2890
imp 14991 89
imp 14992 89
imp 1392 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
= 5 55
imp 13730 15002
imp 938 15003
imp 15001 15004
= 3330 0
imp 15006 89
all 15007
imp 15008 89
imp 15009 191
= 2 584
imp 15011 89
all 15012
imp 15013 89
= 1343 795
imp 3364 2585
imp 15016 89
imp 15017 89
imp 15015 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15014 15032
imp 15033 89
imp 15010 15034
imp 15035 89
imp 15036 2528
imp 15037 89
imp 15038 89
imp 1392 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 2606 2309
imp 1392 15048
imp 15047 15049
all 15050
= 1207 0
imp 15052 89
all 15053
imp 15054 89
imp 15055 191
= 2 591
imp 15057 89
all 15058
imp 15059 89
= 1343 1004
imp 1257 2585
imp 15062 89
imp 15063 89
imp 15061 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15060 15078
imp 15079 89
imp 15056 15080
imp 15081 89
imp 15082 2528
imp 15083 89
imp 15084 89
imp 1392 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 14990 2309
imp 1392 15094
imp 15093 15095
all 15096
all 15097
= 5536 584
imp 15099 89
all 15100
imp 15101 89
imp 15102 191
= 1214 762
imp 15104 89
all 15105
imp 15106 89
= 1219 1145
imp 8532 2505
imp 15109 89
imp 15110 89
imp 15108 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15107 15125
imp 15126 89
imp 15103 15127
imp 15128 89
imp 15129 2528
imp 15130 89
imp 15131 89
imp 1204 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
= 3330 127
imp 15141 89
all 15142
imp 15143 89
imp 15144 191
= 128 584
imp 15146 89
all 15147
imp 15148 89
= 1577 795
imp 3364 2543
imp 15151 89
imp 15152 89
imp 15150 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15149 15167
imp 15168 89
imp 15145 15169
imp 15170 89
imp 15171 2309
imp 2226 15172
imp 15140 15173
all 15174
all 15175
all 15176
spec 2571 5 4319
spec 15177 0 15178
spec 15098 1 15179
spec 15051 51 15180
spec 15005 51 15181
mp 2617 15182 4319
mp 938 15183 4319
spec 1422 5 4319
mp 14959 15184 15185
subst 104 14931 51 14932 15186
intro 15187
gen 15188
gen 15189
mp 2620 14930 15190
intro 15191
imp 1211 2655
imp 1294 2663
imp 15194 89
imp 15195 89
imp 1257 15196
imp 15197 89
imp 15198 89
imp 1220 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 1218 15213
imp 15214 89
imp 15193 15215
imp 15216 89
imp 8502 1571
imp 8532 2789
imp 15219 89
imp 15220 89
imp 8508 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 8507 15235
imp 15236 89
imp 15218 15237
imp 15238 89
imp 8553 104
imp 15239 15240
imp 8623 104
imp 9811 15242
all 15243
imp 9889 191
imp 8673 1958
imp 15246 89
imp 15247 89
imp 9895 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 9894 15262
imp 15263 89
imp 15245 15264
imp 15265 89
imp 15266 104
imp 9916 15267
all 15268
all 15269
spec 1984 584 4319
spec 15270 274 15271
spec 15244 1 15272
spec 15241 17 15273
mp 2526 15274 4319
mp 15217 15275 4319
subst 6513 1 17 15276 6550
subst 14388 17 1 15277 14500
subst 14352 112 5 14387 15278
subst 9028 59 421 15279 4319
intro 15280
mp 2529 4319 14507
intro 15282
dne 15283
mp 2527 15281 15284
intro 15285
mp 2526 4319 4319
intro 15287
intro 15288
mp 2529 4319 15289
intro 15290
dne 15291
mp 2526 15286 15292
intro 15293
mp 2530 4319 4319
intro 15295
intro 15296
mp 2532 4319 15297
intro 15298
dne 15299
mp 2530 15294 15300
intro 15301
mp 2532 4319 14531
intro 15303
dne 15304
mp 1204 15302 15305
intro 15306
mp 2533 15307 4319
mp 14350 4319 15308
intro 15309
gen 15310
mp 2535 4319 15311
intro 15312
dne 15313
mp 14349 4319 15314
intro 15315
gen 15316
mp 2538 4319 15317
intro 15318
dne 15319
intro 15320
intro 15321
intro 15322
gen 15323
gen 15324
gen 15325
gen 15326
gen 15327
mp 2572 15192 15328
intro 15329
imp 2370 235
all 15331
imp 2498 15332
all 15333
imp 2356 235
all 15335
ind 2498
imp 6462 1440
imp 15338 89
imp 15339 89
imp 254 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 1452
spec 2358 5 4319
spec 15349 1 15350
mp 2356 15351 4319
subst 6513 1 51 15352 6550
spec 92 51 4319
subst 235 51 1 15353 15354
intro 15355
gen 15356
mp 15336 15337 15357
= 5 11131
imp 15359 89
imp 5069 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 2463 15365
imp 865 4608
all 15367
all 15368
imp 15369 1467
imp 15370 89
imp 15371 89
imp 254 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 1482 4663
all 15381
all 15382
imp 15383 1501
imp 15384 89
imp 15385 89
imp 254 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
= 5 9999
imp 15395 89
imp 15394 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15380 15401
all 15402
spec 2411 17 4319
spec 15403 5 15404
spec 15366 1 15405
mp 2370 15406 4319
mp 2402 4319 4319
intro 15408
intro 15409
mp 2404 4319 15410
intro 15411
dne 15412
subst 13539 5 2401 15413 13578
spec 326 1 4319
spec 325 112 15415
imp 5069 235
spec 15417 1 4319
mp 2400 4319 4319
intro 15419
intro 15420
mp 2404 4319 15421
intro 15422
dne 15423
mp 2400 15418 15424
mp 235 15416 15425
mp 432 15426 4319
subst 235 2401 5 15414 15427
mp 319 4319 15428
intro 15429
gen 15430
mp 2407 15407 15431
intro 15432
dne 15433
intro 15434
gen 15435
intro 15436
gen 15437
mp 15334 15358 15438
intro 15439
gen 15440
mp 2501 15330 15441
intro 15442
+ 633 17
+ 15444 1
= 15445 135
imp 15446 89
all 15447
imp 15448 89
= 2486 15444
imp 15450 89
all 15451
imp 15452 89
s 1143
+ 15454 1
+ 635 112
= 15455 15456
imp 15457 89
all 15458
imp 15459 89
+ 15456 1
= 15461 5
imp 15462 89
all 15463
imp 15464 89
= 15455 5
imp 15466 89
all 15467
imp 15468 89
imp 15465 15469
imp 15460 15470
+ 584 127
s 15472
+ 15473 1
= 15474 17
imp 15475 89
all 15476
imp 15477 89
= 15474 5
imp 15479 89
all 15480
imp 15481 89
imp 108 15482
imp 15478 15483
all 15484
+ 373 5
s 135
spec 125 15487 4319
spec 15485 15486 15488
spec 15471 25 15489
= 15487 15486
= 2485 1
imp 15492 15469
spec 110 15487 4319
spec 15493 15486 15494
= 1 15444
s 128
= 634 15497
spec 11 112 4319
spec 15498 5 15499
refl 15486
law 15501
subst 15496 15486 15487 15500 15502
mp 15491 15495 15503
mp 15453 15490 15504
= 15461 10129
imp 15506 89
all 15507
imp 15508 89
imp 121 15509
imp 1570 15510
+ 861 17
+ 15512 1
= 15513 547
imp 15514 89
all 15515
imp 15516 89
imp 108 15517
imp 3334 15518
all 15519
+ 1048 17
+ 15521 1
= 15522 135
imp 15523 89
all 15524
imp 15525 89
imp 108 15526
imp 7601 15527
all 15528
all 15529
spec 144 373 4319
spec 15530 17 15531
spec 15520 5 15532
spec 15511 1 15533
mp 1875 15534 4319
mp 108 15535 4319
mp 15449 15505 15536
intro 15537
intro 15538
gen 15539
gen 15540
gen 15541
gen 15542
mp 2496 15443 15543
intro 15544
+ 10786 1
= 15546 148
imp 15547 89
all 15548
imp 15549 89
= 2473 10786
imp 15551 89
all 15552
imp 15553 89
* 274 112
s 15555
+ 15556 1
= 15557 11192
imp 15558 89
all 15559
imp 15560 89
+ 11192 1
= 15562 5
imp 15563 89
all 15564
imp 15565 89
= 15557 5
imp 15567 89
all 15568
imp 15569 89
imp 15566 15570
imp 15561 15571
* 584 127
s 15573
+ 15574 1
= 15575 17
imp 15576 89
all 15577
imp 15578 89
= 15575 5
imp 15580 89
all 15581
imp 15582 89
imp 108 15583
imp 15579 15584
all 15585
s 148
spec 125 15587 4319
spec 15586 3037 15588
spec 15572 70 15589
+ 146 51
+ 15591 1
= 15592 10786
imp 15593 89
all 15594
imp 15595 89
= 2473 15591
imp 15597 89
all 15598
imp 15599 89
+ 15555 51
= 15557 15601
imp 15602 89
all 15603
imp 15604 89
+ 15601 1
= 15606 5
imp 15607 89
all 15608
imp 15609 89
imp 15610 15570
imp 15605 15611
+ 148 51
spec 15586 15613 15588
spec 15612 3037 15614
= 15587 15613
= 2472 1
imp 15617 15570
spec 110 15587 4319
spec 15618 15613 15619
+ 51 2464
= 1 15591
= 15591 1
+ 2464 51
* 17 127
+ 15625 1
+ 1 15625
= 15626 15627
spec 15 2464 4319
spec 15628 51 15629
= 15591 6726
refl 15613
law 15632
subst 15631 148 2464 11134 15633
subst 15623 15624 15621 15630 15634
subst 15622 15613 15621 15635 15633
s 2464
+ 15625 51
= 1 15638
= 15638 1
+ 2464 0
s 15641
+ 15625 0
s 15643
= 15644 193
add0 2464
law 15646
refl 15642
law 15648
subst 15645 15641 2464 15647 15649
addS 2464 0
law 15651
subst 15640 15642 15637 15650 15652
refl 15624
law 15654
subst 15639 15624 15637 15653 15655
= 2472 193
refl 15587
law 15658
subst 15657 148 2464 11134 15659
subst 15617 15637 15624 15656 15660
subst 15617 15624 15621 15630 15661
subst 15617 15621 15613 15636 15662
mp 15616 15620 15663
mp 15600 15615 15664
+ 146 17
+ 15666 1
= 15667 10786
imp 15668 89
all 15669
imp 15670 89
= 15592 15666
imp 15672 89
all 15673
imp 15674 89
+ 15555 112
= 15606 15676
imp 15677 89
all 15678
imp 15679 89
+ 15676 1
= 15681 5
imp 15682 89
all 15683
imp 15684 89
imp 15685 15610
imp 15680 15686
+ 15573 51
+ 15688 1
= 15689 17
imp 15690 89
all 15691
imp 15692 89
= 15689 5
imp 15694 89
all 15695
imp 15696 89
imp 108 15697
imp 15693 15698
all 15699
+ 148 5
spec 125 15613 4319
spec 15700 15701 15702
spec 15687 3037 15703
= 147 146
imp 15705 89
all 15706
imp 15707 89
+ 15555 1
= 15709 15555
imp 15710 89
all 15711
imp 15712 89
+ 15555 5
= 15606 15714
imp 15715 89
all 15716
imp 15717 89
imp 235 15718
imp 15713 15719
+ 15573 1
= 15721 15573
imp 15722 89
all 15723
imp 15724 89
+ 15573 17
+ 15726 1
+ 15573 5
= 15727 15728
imp 15729 89
all 15730
imp 15731 89
imp 108 15732
imp 15725 15733
all 15734
+ 11603 1
= 15736 112
imp 15737 89
all 15738
imp 15739 89
+ 11603 17
+ 15741 1
= 15742 135
imp 15743 89
all 15744
imp 15745 89
imp 108 15746
imp 15740 15747
all 15748
all 15749
spec 144 148 4319
spec 15750 148 15751
spec 15735 51 15752
spec 15720 5 15753
spec 92 148 4319
mp 15708 15754 15755
mp 319 15756 4319
mp 15675 15704 15757
= 15701 3037
= 15666 1
imp 15760 15685
spec 110 15701 4319
spec 15761 3037 15762
+ 2464 5
spec 15628 5 15629
= 15666 42
refl 15701
law 15767
subst 15766 148 2464 11134 15768
subst 15760 15764 11120 15765 15769
subst 15760 11120 3037 11155 15770
mp 15759 15763 15771
mp 15671 15758 15772
mp 15596 15665 15773
mp 15554 15590 15774
= 15562 9530
imp 15776 89
all 15777
imp 15778 89
imp 121 15779
imp 1570 15780
* 861 17
+ 15782 1
= 15783 5262
imp 15784 89
all 15785
imp 15786 89
imp 108 15787
imp 3334 15788
all 15789
+ 11321 1
= 15791 148
imp 15792 89
all 15793
imp 15794 89
imp 108 15795
imp 7601 15796
all 15797
all 15798
spec 157 373 4319
spec 15799 17 15800
spec 15790 5 15801
spec 15781 1 15802
mp 1875 15803 4319
mp 108 15804 4319
mp 15550 15775 15805
intro 15806
intro 15807
intro 15808
gen 15809
gen 15810
gen 15811
gen 15812
mp 2484 15545 15813
intro 15814
* 127 584
s 15816
+ 15817 1
= 15818 2438
imp 15819 89
all 15820
imp 15821 89
+ 2443 15816
= 17 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 15830 89
imp 2436 15831
imp 15832 89
imp 15833 89
imp 254 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 4694 4608
all 15843
all 15844
imp 15845 4714
imp 15846 89
imp 15847 89
imp 254 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
= 737 4700
imp 15857 89
all 15858
imp 15859 89
+ 4705 112
= 17 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15860 15866
imp 15867 89
imp 15868 89
imp 15845 15869
imp 15870 89
imp 15871 89
imp 254 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 104
imp 15856 15881
imp 5282 3448
imp 15883 89
imp 15884 89
imp 254 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
= 737 3434
imp 15894 89
all 15895
imp 15896 89
+ 3439 112
= 17 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15897 15903
imp 15904 89
imp 15905 89
imp 5282 15906
imp 15907 89
imp 15908 89
imp 254 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 104
imp 15893 15918
all 15919
imp 1482 4836
all 15921
all 15922
imp 15923 1536
imp 15924 89
imp 15925 89
imp 254 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15923 1501
imp 15935 89
imp 15936 89
imp 254 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 104
imp 15934 15946
all 15947
all 15948
spec 2428 112 4319
spec 15949 168 15950
spec 15920 1 15951
spec 15882 2464 15952
mp 2463 15953 4319
s 13194
+ 15955 1
= 15956 4700
imp 15957 89
all 15958
imp 15959 89
+ 4705 13194
= 17 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15960 15966
imp 15967 89
imp 15968 89
imp 15845 15969
imp 15970 89
imp 15971 89
imp 254 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 5069 15980
s 11356
+ 15982 1
= 15983 874
imp 15984 89
all 15985
imp 15986 89
+ 879 11356
= 17 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15987 15993
imp 15994 89
imp 15995 89
imp 4666 15996
imp 15997 89
imp 15998 89
imp 254 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 5085 16007
all 16008
spec 902 112 4319
spec 16009 17 16010
spec 15981 5 16011
mp 2423 16012 4319
mp 15842 15954 16013
intro 16014
intro 16015
gen 16016
gen 16017
gen 16018
gen 16019
mp 2471 15815 16020
intro 16021
imp 2463 104
imp 3613 16023
all 16024
all 16025
imp 2427 16026
all 16027
imp 15348 104
imp 6473 16029
all 16030
all 16031
ind 2427
spec 6566 1 6567
mp 15348 16034 4319
subst 6513 1 51 16035 6550
subst 6509 51 1 16036 6569
intro 16037
intro 16038
gen 16039
gen 16040
mp 16032 16033 16041
= 17 11131
imp 16043 89
imp 5069 16044
imp 16045 89
imp 16046 89
all 16047
imp 5309 11262
imp 16049 89
imp 16050 89
imp 254 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 15396
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 15880 16064
imp 4666 1467
imp 16066 89
imp 16067 89
imp 254 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
= 5 5273
imp 16077 89
imp 15945 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16076 16083
all 16084
spec 2411 112 4319
spec 16085 17 16086
spec 16065 5 16087
mp 3613 16088 4319
= 17 9999
imp 16090 89
imp 16059 16091
imp 16092 89
imp 16093 89
all 16094
imp 5774 16078
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 15917 16100
imp 865 4836
all 16102
all 16103
imp 16104 1467
imp 16105 89
imp 16106 89
imp 254 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 1482 4906
all 16116
all 16117
imp 16118 1501
imp 16119 89
imp 16120 89
imp 254 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
= 5 9518
imp 16130 89
imp 16129 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16115 16136
all 16137
spec 2411 127 4319
spec 16138 112 16139
spec 16101 5 16140
mp 15856 16141 4319
= 112 17
= 5370 1
mp 16090 4319 4319
intro 16145
intro 16146
mp 16092 4319 16147
intro 16148
dne 16149
subst 6061 17 9999 16150 6427
= 5370 5273
imp 5774 6509
imp 5334 16153
imp 5376 10711
imp 16155 89
imp 16156 89
imp 254 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 104
imp 5387 16166
all 16167
spec 16168 5 4319
spec 16154 1 16169
= 112 275
imp 16171 89
imp 5320 16172
mp 5320 4319 4319
intro 16174
intro 16175
mp 16173 4319 16176
intro 16177
dne 16178
mp 5320 16170 16179
mp 16059 4319 4319
intro 16181
intro 16182
mp 16092 4319 16183
intro 16184
dne 16185
mp 16059 16180 16186
refl 275
law 16188
subst 16152 5 1 16187 16189
subst 16144 9999 17 16151 16190
mp 16171 4319 4319
intro 16192
intro 16193
mp 16173 4319 16194
intro 16195
dne 16196
subst 5270 275 17 16191 16197
mp 16143 4319 16198
intro 16199
gen 16200
mp 16095 16142 16201
intro 16202
dne 16203
mp 37 4319 16204
intro 16205
gen 16206
mp 16048 16089 16207
intro 16208
dne 16209
intro 16210
intro 16211
gen 16212
gen 16213
intro 16214
gen 16215
mp 16028 16042 16216
gen 16217
mp 2429 16022 16218
intro 16219
imp 16048 89
= 112 9999
imp 16222 89
imp 16059 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
s 9029
= 7 16229
imp 16230 89
all 16231
imp 16232 89
* 1 16229
+ 16234 5
= 112 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16233 16240
imp 16241 89
imp 16242 89
all 16243
= 274 266
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 264 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
all 16254
spec 410 5 4319
spec 16255 1 16256
spec 408 112 16257
= 127 5273
imp 16259 89
imp 5774 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
spec 16263 1 4319
= 127 247
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 245 16271
imp 16272 89
= 584 266
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 264 16278
imp 16279 89
= 584 4600
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
imp 4599 16285
imp 16286 89
imp 16280 16287
imp 1079 16288
all 16289
all 16290
= 169 1084
imp 16292 89
all 16293
imp 16294 89
+ 1089 17
= 127 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
imp 16303 89
imp 16291 16304
imp 16305 89
imp 16306 89
imp 16273 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
spec 16057 17 4319
s 6751
= 239 16314
imp 16315 89
all 16316
imp 16317 89
* 1 16314
+ 16319 51
= 112 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16318 16325
imp 16326 89
* 278 127
s 16328
= 2373 16329
imp 16330 89
all 16331
imp 16332 89
* 1 16329
+ 16334 2371
= 274 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16333 16340
imp 16341 89
imp 819 16342
imp 1482 16343
all 16344
all 16345
imp 16346 16243
imp 16347 89
imp 16348 89
imp 16327 16349
imp 16350 89
spec 16310 5 4319
mp 16327 4319 4319
= 7 456
imp 16354 89
all 16355
imp 16356 89
* 1 456
+ 16358 5
= 584 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16357 16364
imp 16365 89
* 4612 274
s 16367
= 4595 16368
imp 16369 89
all 16370
imp 16371 89
* 1 16368
+ 16373 4593
= 584 16374
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 16372 16379
imp 16380 89
imp 16366 16381
imp 7654 16382
* 278 584
s 16384
= 4650 16385
imp 16386 89
all 16387
imp 16388 89
* 1 16385
+ 16390 4648
= 591 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16389 16396
imp 16397 89
imp 600 16398
imp 3428 16399
all 16400
spec 16401 5 4319
spec 16383 1 16402
= 2756 1048
imp 16404 89
all 16405
imp 16406 89
imp 5115 4056
imp 7895 16408
= 634 17
imp 16410 89
all 16411
imp 16412 89
imp 108 4546
imp 16413 16414
all 16415
spec 125 6 4319
spec 16416 584 16417
spec 16409 861 16418
mp 1482 16419 4319
spec 102 584 4319
mp 16407 16420 16421
mp 2433 16403 16422
mp 819 16423 4319
intro 16424
intro 16425
gen 16426
gen 16427
mp 16346 4319 16428
mp 16242 16429 4319
intro 16430
mp 16348 16353 16431
intro 16432
mp 16351 16352 16433
intro 16434
mp 16312 16313 16435
intro 16436
mp 16059 4319 16437
* 1753 17
s 16439
= 2329 16440
imp 16441 89
all 16442
imp 16443 89
* 1 16440
+ 16445 2327
= 112 16446
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
imp 16444 16451
imp 16452 89
= 634 16440
imp 16454 89
all 16455
imp 16456 89
+ 16445 127
= 112 16458
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
imp 16457 16463
imp 16464 89
* 4698 112
s 16466
= 1012 16467
imp 16468 89
all 16469
imp 16470 89
* 1 16467
+ 16472 274
= 127 16473
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 16471 16478
imp 16479 89
= 7 16467
imp 16481 89
all 16482
imp 16483 89
+ 16472 5
= 127 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16484 16490
imp 16491 89
imp 16492 5270
imp 16480 16493
* 3432 127
s 16495
= 169 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 17
= 274 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
= 7 16496
imp 16510 89
all 16511
imp 16512 89
+ 16501 5
= 274 16514
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 16513 16519
imp 16520 89
imp 16521 104
imp 16509 16522
all 16523
= 169 456
imp 16525 89
all 16526
imp 16527 89
+ 16358 17
= 584 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16528 16534
imp 16535 89
imp 16366 104
imp 16536 16537
all 16538
all 16539
= 591 534
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 532 16545
imp 16546 89
= 591 689
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 688 16552
imp 16553 89
imp 16554 104
imp 16547 16555
all 16556
all 16557
all 16558
spec 702 17 4319
spec 16559 5 16560
spec 16540 633 16561
spec 16524 112 16562
spec 16494 9999 16563
mp 16465 16564 4319
= 1012 635
imp 16566 89
all 16567
imp 16568 89
= 3330 861
imp 16570 89
all 16571
imp 16572 89
s 9031
= 7 16574
imp 16575 89
all 16576
imp 16577 89
* 1 16574
+ 16579 5
= 127 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 16578 16585
imp 16586 89
= 832 16467
imp 16588 89
all 16589
imp 16590 89
+ 16472 830
= 127 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16591 16597
imp 16598 89
imp 16587 16599
imp 16573 16600
imp 2433 16343
all 16602
spec 16603 127 4319
spec 16601 1 16604
spec 92 633 4319
mp 16569 16605 16606
mp 16242 16607 4319
mp 16453 16565 16608
mp 16222 16438 16609
intro 16610
mp 16225 16266 16611
intro 16612
mp 16265 4319 16613
intro 16614
gen 16615
mp 16244 16258 16616
intro 16617
dne 16618
intro 16619
mp 1466 4319 4319
intro 16621
intro 16622
mp 2360 4319 16623
intro 16624
dne 16625
mp 1466 16620 16626
intro 16627
mp 868 4319 4319
intro 16629
intro 16630
mp 2360 4319 16631
intro 16632
dne 16633
mp 868 16628 16634
intro 16635
mp 2361 4319 4319
intro 16637
intro 16638
mp 2363 4319 16639
intro 16640
dne 16641
mp 2361 16636 16642
intro 16643
mp 254 4319 4319
intro 16645
intro 16646
mp 2363 4319 16647
intro 16648
dne 16649
mp 254 16644 16650
intro 16651
mp 2364 16652 4319
mp 16228 4319 16653
intro 16654
gen 16655
mp 2366 4319 16656
intro 16657
dne 16658
mp 16221 4319 16659
intro 16660
gen 16661
mp 2369 4319 16662
intro 16663
dne 16664
intro 16665
gen 16666
gen 16667
gen 16668
mp 2412 16220 16669
intro 16670
= 17 51
= 634 16314
imp 16673 89
all 16674
imp 16675 89
+ 16319 127
= 112 16677
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 16676 16682
imp 16683 89
= 7 16314
imp 16685 89
all 16686
imp 16687 89
+ 16319 5
= 112 16689
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16688 16694
imp 16695 89
imp 16696 6725
imp 16684 16697
s 10145
= 169 16699
imp 16700 89
all 16701
imp 16702 89
* 1 16699
+ 16704 17
= 127 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
= 7 16699
imp 16713 89
all 16714
imp 16715 89
+ 16704 5
= 127 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
imp 16724 104
imp 16712 16725
all 16726
= 584 534
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 532 16732
imp 16733 89
= 584 689
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 688 16739
imp 16740 89
imp 16741 104
imp 16734 16742
all 16743
all 16744
all 16745
spec 702 5 4319
spec 16746 1 16747
spec 700 0 16748
spec 16727 17 16749
spec 16698 51 16750
mp 1439 16751 4319
mp 254 16752 4319
intro 16753
mp 1439 4319 4319
intro 16755
intro 16756
mp 2346 4319 16757
intro 16758
dne 16759
mp 1439 16754 16760
intro 16761
mp 2345 4319 4319
intro 16763
intro 16764
mp 2346 4319 16765
intro 16766
dne 16767
mp 2345 16762 16768
intro 16769
mp 2347 4319 4319
intro 16771
intro 16772
mp 2349 4319 16773
intro 16774
dne 16775
mp 2347 16770 16776
intro 16777
mp 2349 4319 16647
intro 16779
dne 16780
mp 254 16778 16781
intro 16782
mp 2350 16783 4319
mp 16672 4319 16784
intro 16785
gen 16786
mp 2352 4319 16787
intro 16788
dne 16789
mp 13699 4319 16790
intro 16791
gen 16792
mp 2355 4319 16793
intro 16794
dne 16795
intro 16796
gen 16797
gen 16798
mp 2359 16671 16799
intro 16800
spec 988 1 4319
imp 3575 89
all 16803
imp 16804 89
imp 2727 89
all 16806
imp 13886 2192
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
spec 2201 17 4319
spec 16815 5 16816
imp 2816 2310
imp 16818 89
imp 16819 89
imp 1204 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
= 421 59
imp 16832 89
imp 2888 16833
imp 16834 89
imp 16835 89
imp 1075 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
spec 16829 59 4319
= 1012 1084
imp 16846 89
all 16847
imp 16848 89
+ 1089 274
= 17 16850
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 16849 16855
imp 16856 89
imp 16857 89
imp 1082 16858
imp 16859 89
imp 16860 89
imp 254 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
= 69 70
imp 16870 89
imp 2308 16871
imp 16872 89
imp 16873 89
imp 16869 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
spec 16842 5 4319
= 59 59
imp 16881 89
imp 2727 16882
imp 16883 89
imp 16884 89
imp 1547 16885
imp 16886 89
spec 16877 1 4319
mp 1547 4319 4319
mp 2727 4319 4319
mp 16881 16890 11282
intro 16891
mp 16884 16889 16892
intro 16893
mp 16887 16888 16894
intro 16895
mp 16879 16880 16896
intro 16897
mp 16844 16845 16898
intro 16899
mp 16831 4319 16900
intro 16901
gen 16902
mp 16807 16817 16903
intro 16904
dne 16905
mp 16805 4319 16906
intro 16907
gen 16908
mp 987 16802 16909
intro 16910
dne 16911
gen 16912
gen 16913
mp 2326 16801 16914
intro 16915
imp 2158 89
all 16917
imp 16918 89
= 231 18
imp 16919 16920
+ 2157 1
= 16922 51
imp 16923 89
all 16924
imp 16925 89
imp 16926 191
imp 16927 89
imp 16921 16928
imp 16929 89
imp 16930 89
all 16931
= 25 1002
imp 16933 89
all 16934
imp 16935 89
= 8 2157
imp 16936 16937
= 2160 17
imp 16939 89
all 16940
imp 16941 89
imp 16942 191
imp 16943 89
imp 16938 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
spec 998 8 4319
spec 16949 51 16950
imp 16807 89
imp 812 191
= 1881 274
imp 1040 1958
imp 16955 89
imp 16956 89
imp 16954 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 117 16971
imp 16972 89
imp 16953 16973
imp 16974 89
imp 16975 89
all 16976
spec 2151 1 4319
spec 2150 5 16978
imp 2308 89
all 16980
imp 16981 89
spec 16980 1 4319
= 4461 2157
imp 2156 16984
imp 2164 1571
imp 16986 89
imp 16985 16987
imp 16988 89
imp 16989 16976
imp 16990 89
spec 2725 5 4319
mp 16989 4319 4319
mp 16975 16993 4319
intro 16994
mp 16991 16992 16995
intro 16996
mp 2727 16983 16997
intro 16998
mp 16982 4319 16999
intro 17000
gen 17001
mp 16977 16979 17002
intro 17003
dne 17004
mp 16952 4319 17005
intro 17006
gen 17007
mp 16932 16951 17008
intro 17009
dne 17010
gen 17011
gen 17012
mp 2202 16916 17013
intro 17014
+ 4612 1
= 17016 17
imp 17017 89
all 17018
imp 17019 89
imp 17020 191
= 25 373
imp 17022 89
all 17023
imp 17024 89
= 1143 861
= 1012 2033
imp 17027 89
all 17028
imp 17029 89
+ 2038 274
= 17 17031
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 17030 17036
imp 17037 89
imp 17038 89
imp 2030 17039
imp 17040 89
imp 17041 89
imp 254 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 1845
imp 17051 89
imp 17052 89
imp 17026 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17025 17067
imp 17068 89
imp 17021 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
all 17074
imp 2151 17075
all 17076
imp 319 191
= 25 0
imp 17079 89
all 17080
imp 17081 89
= 1143 0
= 1012 241
imp 17084 89
all 17085
imp 17086 89
+ 246 274
= 17 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17087 17093
imp 17094 89
imp 17095 89
imp 927 17096
imp 17097 89
imp 17098 89
imp 254 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 1845
imp 17108 89
imp 17109 89
imp 17083 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17082 17124
imp 17125 89
imp 17078 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
all 17131
ind 2151
imp 235 1000
imp 216 89
all 17135
imp 17136 89
imp 17107 1118
imp 17138 89
imp 17139 89
imp 7441 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17137 17154
imp 17155 89
imp 17134 17156
imp 17157 89
spec 17129 0 4319
imp 235 17158
spec 1141 0 4319
spec 17160 1 17161
imp 11209 235
imp 97 17163
spec 210 0 4319
spec 17164 1 17165
spec 97 1 4319
mp 97 17166 17167
refl 0
law 17169
subst 191 0 1 4319 17170
mp 191 4319 17171
intro 17172
mp 11209 17168 17173
mp 235 17162 17174
mp 17158 17159 17175
intro 17176
mp 17131 4319 17177
intro 17178
imp 235 1341
imp 17107 1990
imp 17181 89
imp 17182 89
imp 7441 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17137 17197
imp 17198 89
imp 17180 17199
imp 17200 89
spec 17129 51 4319
subst 6513 1 0 4319 6550
spec 1422 0 4319
subst 17201 0 1 17203 17204
mp 17201 17202 17205
intro 17206
mp 17131 4319 17207
intro 17208
mp 192 17179 17209
intro 17210
dne 17211
gen 17212
mp 17132 17133 17213
spec 198 1 4319
mp 192 17215 4319
= 2083 112
imp 17217 89
all 17218
imp 17219 89
imp 17220 191
= 113 633
imp 17222 89
all 17223
imp 17224 89
= 1881 1048
imp 2117 1958
imp 17227 89
imp 17228 89
imp 17226 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17225 17243
imp 17244 89
imp 17221 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 16413 191
= 1143 591
imp 1906 1845
imp 17253 89
imp 17254 89
imp 17252 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 13684 17269
imp 17270 89
imp 17251 17271
imp 17272 89
imp 17273 89
all 17274
= 1012 17
imp 17276 89
all 17277
imp 17278 89
imp 17279 191
= 1143 762
imp 1613 1845
imp 17282 89
imp 17283 89
imp 17281 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 8801 17298
imp 17299 89
imp 17280 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
spec 17305 1 4319
= 1754 127
imp 17307 89
all 17308
imp 17309 89
imp 17310 191
= 128 635
imp 17312 89
all 17313
imp 17314 89
= 1577 1013
imp 1795 2543
imp 17317 89
imp 17318 89
imp 17316 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17315 17333
imp 17334 89
imp 17311 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
= 1012 373
imp 17341 89
all 17342
imp 17343 89
imp 17344 191
= 2022 762
imp 1613 2061
imp 17347 89
imp 17348 89
imp 17346 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 2905 17363
imp 17364 89
imp 17345 17365
imp 17366 89
imp 17367 89
all 17368
imp 13568 89
all 17370
imp 17371 89
spec 17372 6 4319
= 10888 274
imp 17374 89
all 17375
imp 17376 89
imp 17377 191
= 2248 861
imp 17379 89
all 17380
imp 17381 89
= 2253 1153
imp 10922 2914
imp 17384 89
imp 17385 89
imp 17383 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17382 17400
imp 17401 89
imp 17378 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17310 216
imp 1648 1802
imp 17409 89
imp 17410 89
imp 1795 17411
imp 17412 89
imp 17413 89
imp 17316 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17315 17428
imp 17429 89
imp 17408 17430
imp 17431 89
spec 17405 8 4319
= 10888 5
imp 17434 89
all 17435
imp 17436 89
= 18 0
imp 17437 17438
= 8 861
imp 17440 89
all 17441
imp 17442 89
= 1002 1153
* 59 2227
= 17445 17
imp 17446 89
imp 1109 17447
imp 17448 89
imp 17449 89
imp 1075 17450
imp 17451 89
imp 17452 89
imp 10922 17453
imp 17454 89
imp 17455 89
imp 17444 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17443 17470
imp 17471 89
imp 17439 17472
imp 17473 89
subst 9047 112 168 4319 9480
= 1012 112
imp 17476 89
all 17477
imp 17478 89
imp 17479 1571
= 113 274
imp 17481 89
all 17482
imp 17483 89
= 1881 762
imp 1613 1933
imp 17486 89
imp 17487 89
imp 17485 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17484 17502
imp 17503 89
imp 17480 17504
imp 17505 89
imp 15144 2655
imp 3364 2666
imp 17508 89
imp 17509 89
imp 15150 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 15149 17524
imp 17525 89
imp 17507 17526
imp 17527 89
= 3330 633
imp 17529 89
all 17530
imp 17531 89
imp 17532 191
= 1688 795
imp 3364 1731
imp 17535 89
imp 17536 89
imp 17534 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 13926 17551
imp 17552 89
imp 17533 17553
imp 17554 89
= 10888 633
imp 17556 89
all 17557
imp 17558 89
imp 17559 17079
= 634 861
imp 17561 89
all 17562
imp 17563 89
= 1688 1153
* 59 15472
= 17566 17
imp 17567 89
imp 1109 17568
imp 17569 89
imp 17570 89
imp 1724 17571
imp 17572 89
imp 17573 89
imp 10922 17574
imp 17575 89
imp 17576 89
imp 17565 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17564 17591
imp 17592 89
imp 17560 17593
imp 17594 89
imp 17555 17595
imp 17528 17596
= 1207 274
imp 17598 89
all 17599
imp 17600 89
imp 17601 1571
= 2248 591
imp 17603 89
all 17604
imp 17605 89
= 2253 1004
imp 1257 2281
imp 17608 89
imp 17609 89
imp 17607 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17606 17624
imp 17625 89
imp 17602 17626
imp 17627 89
= 1207 635
imp 17629 89
all 17630
imp 17631 89
imp 17632 191
= 4746 1004
imp 1257 8037
imp 17635 89
imp 17636 89
imp 17634 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 13980 17651
imp 17652 89
imp 17633 17653
imp 17654 89
= 10976 635
imp 17656 89
all 17657
imp 17658 89
imp 17659 216
= 1012 1048
imp 17661 89
all 17662
imp 17663 89
= 4746 1621
imp 4771 1802
imp 17666 89
imp 17667 89
imp 11006 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17664 17685
imp 17686 89
imp 17660 17687
imp 17688 89
imp 17655 17689
imp 17628 17690
all 17691
imp 7659 1571
= 113 762
imp 17694 89
all 17695
imp 17696 89
= 1881 1145
imp 8532 1933
imp 17699 89
imp 17700 89
imp 17698 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17697 17715
imp 17716 89
imp 17693 17717
imp 17718 89
= 5536 373
imp 17720 89
all 17721
imp 17722 89
imp 17723 191
= 2022 1145
imp 8532 2061
imp 17726 89
imp 17727 89
imp 17725 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 7895 17742
imp 17743 89
imp 17724 17744
imp 17745 89
+ 5342 1
= 17747 373
imp 17748 89
all 17749
imp 17750 89
imp 17751 216
= 2022 1586
imp 12211 2120
imp 17754 89
imp 17755 89
imp 17753 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 7654 17770
imp 17771 89
imp 17752 17772
imp 17773 89
imp 17746 17774
imp 17719 17775
all 17776
all 17777
spec 2146 127 4319
spec 17778 17 17779
spec 17692 5 17780
spec 17597 1 17781
mp 17506 17782 4319
mp 17367 17783 4319
subst 17474 168 112 17475 17784
mp 17432 17433 17785
intro 17786
mp 17407 4319 17787
intro 17788
gen 17789
mp 17369 17373 17790
intro 17791
dne 17792
mp 17340 4319 17793
intro 17794
gen 17795
mp 17275 17306 17796
intro 17797
dne 17798
mp 17250 4319 17799
intro 17800
gen 17801
mp 196 17216 17802
intro 17803
dne 17804
mp 17074 4319 17805
intro 17806
+ 278 1
= 17808 5
imp 17809 89
all 17810
imp 17811 89
imp 17812 1341
= 8 168
imp 17814 89
all 17815
imp 17816 89
= 1002 635
= 1012 5344
imp 17819 89
all 17820
imp 17821 89
+ 5349 274
= 17 17823
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
imp 17822 17828
imp 17829 89
imp 17830 89
imp 7448 17831
imp 17832 89
imp 17833 89
imp 254 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 1990
imp 17843 89
imp 17844 89
imp 17818 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17817 17859
imp 17860 89
imp 17813 17861
imp 17862 89
spec 17072 51 4319
= 17016 5
imp 17865 89
all 17866
imp 17867 89
imp 17868 1341
= 8 373
imp 17870 89
all 17871
imp 17872 89
= 1002 861
imp 17050 1990
imp 17875 89
imp 17876 89
imp 17874 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17873 17891
imp 17892 89
imp 17869 17893
imp 17894 89
spec 1422 6 4319
subst 17895 0 1 17203 17896
mp 17863 17864 17897
intro 17898
mp 17074 4319 17899
intro 17900
mp 192 17807 17901
intro 17902
dne 17903
gen 17904
intro 17905
gen 17906
mp 17077 17214 17907
mp 2152 17015 17908
intro 17909
imp 16143 89
= 17 112
imp 17912 89
imp 6725 89
imp 17914 4546
imp 707 17915
spec 210 17 4319
spec 17916 112 17917
mp 1880 17918 11176
subst 6061 17 112 4319 6427
mp 16143 4319 17920
intro 17921
mp 17913 17919 17922
imp 1758 17438
imp 1724 17450
imp 17925 89
imp 17926 89
imp 1795 17927
imp 17928 89
imp 17929 89
imp 1760 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 639 17944
imp 17945 89
imp 17924 17946
imp 17947 89
imp 1682 1571
imp 1613 4550
imp 17950 89
imp 17951 89
imp 1689 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 1687 17966
imp 17967 89
imp 17949 17968
imp 17969 89
+ 633 5
= 17971 274
imp 3334 14389
imp 3364 14564
imp 17974 89
imp 17975 89
imp 3340 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 3339 17990
imp 17991 89
imp 17973 17992
imp 17993 89
= 3330 635
imp 17995 89
all 17996
imp 17997 89
imp 17998 191
= 1012 584
imp 18000 89
all 18001
imp 18002 89
= 4746 795
imp 3364 8037
imp 18005 89
imp 18006 89
imp 18004 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18003 18021
imp 18022 89
imp 17999 18023
imp 18024 89
= 113 0
imp 10892 18026
* 59 12522
= 18028 17
imp 18029 89
imp 1109 18030
imp 18031 89
imp 18032 89
imp 4771 18033
imp 18034 89
imp 18035 89
imp 10922 18036
imp 18037 89
imp 18038 89
imp 10898 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 10897 18053
imp 18054 89
imp 18027 18055
imp 18056 89
imp 18025 18057
imp 17994 18058
imp 17972 18059
+ 635 17
= 18061 584
= 1207 861
imp 18063 89
all 18064
imp 18065 89
imp 18066 191
= 3330 591
imp 18068 89
all 18069
imp 18070 89
= 3486 1004
imp 1257 8133
imp 18073 89
imp 18074 89
imp 18072 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18071 18089
imp 18090 89
imp 18067 18091
imp 18092 89
= 10976 861
imp 18094 89
all 18095
imp 18096 89
imp 18097 216
= 3330 1048
imp 18099 89
all 18100
imp 18101 89
= 3486 1621
imp 3523 1802
imp 18104 89
imp 18105 89
imp 11006 18106
imp 18107 89
imp 18108 89
imp 18103 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18102 18123
imp 18124 89
imp 18098 18125
imp 18126 89
imp 18093 18127
imp 9069 18128
imp 18062 18129
all 18130
= 15512 591
= 5536 1048
imp 18133 89
all 18134
imp 18135 89
imp 18136 191
= 1207 762
imp 18138 89
all 18139
imp 18140 89
= 7491 1145
imp 8532 7605
imp 18143 89
imp 18144 89
imp 18142 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18141 18159
imp 18160 89
imp 18137 18161
imp 18162 89
= 17747 1048
imp 18164 89
all 18165
imp 18166 89
imp 18167 216
= 1207 1013
imp 18169 89
all 18170
imp 18171 89
= 7491 1586
imp 7527 1802
imp 18174 89
imp 18175 89
imp 12211 18176
imp 18177 89
imp 18178 89
imp 18173 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18172 18193
imp 18194 89
imp 18168 18195
imp 18196 89
imp 18163 18197
imp 15239 18198
imp 18132 18199
all 18200
all 18201
= 1565 762
= 5553 127
imp 18204 89
all 18205
imp 18206 89
imp 18207 1571
= 128 795
imp 18209 89
all 18210
imp 18211 89
= 1577 1266
imp 8602 1657
imp 18214 89
imp 18215 89
imp 18213 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18212 18230
imp 18231 89
imp 18208 18232
imp 18233 89
= 5553 633
imp 18235 89
all 18236
imp 18237 89
imp 18238 191
= 634 795
imp 18240 89
all 18241
imp 18242 89
= 1688 1266
imp 8602 1731
imp 18245 89
imp 18246 89
imp 18244 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18243 18261
imp 18262 89
imp 18239 18263
imp 18264 89
= 11800 633
imp 18266 89
all 18267
imp 18268 89
imp 18269 216
= 634 1153
imp 18271 89
all 18272
imp 18273 89
= 1688 1267
imp 11835 1805
imp 18276 89
imp 18277 89
imp 18275 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18274 18292
imp 18293 89
imp 18270 18294
imp 18295 89
imp 18265 18296
imp 18234 18297
imp 18203 18298
all 18299
all 18300
all 18301
spec 1833 127 4319
spec 18302 112 18303
spec 18202 1 18304
spec 18131 17 18305
spec 18060 5 18306
mp 2018 18307 4319
mp 10839 18308 4319
mp 17970 18309 4319
mp 17948 4319 18310
intro 18311
gen 18312
mp 2020 17923 18313
intro 18314
dne 18315
mp 2141 4319 18316
intro 18317
= 1 18
= 13 51
= 737 112
imp 18321 89
all 18322
imp 18323 89
imp 18324 1341
= 113 112
imp 18326 89
all 18327
imp 18328 89
= 1881 584
imp 1930 1398
imp 18331 89
imp 18332 89
imp 1180 18333
imp 18334 89
imp 18335 89
imp 18330 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18329 18350
imp 18351 89
imp 18325 18352
imp 18353 89
imp 18324 1571
imp 1180 1933
imp 18356 89
imp 18357 89
imp 18330 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18329 18372
imp 18373 89
imp 18355 18374
imp 18375 89
= 634 127
imp 18377 89
all 18378
imp 18379 89
imp 18380 2655
= 128 127
imp 18382 89
all 18383
imp 18384 89
= 1577 591
imp 1906 2666
imp 18387 89
imp 18388 89
imp 18386 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18385 18403
imp 18404 89
imp 18381 18405
imp 18406 89
imp 18380 191
imp 1906 2543
imp 18409 89
imp 18410 89
imp 18386 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18385 18425
imp 18426 89
imp 18408 18427
imp 18428 89
imp 18429 6509
imp 18407 18430
= 1012 274
imp 18432 89
all 18433
imp 18434 89
imp 18435 1571
= 2248 274
imp 18437 89
all 18438
imp 18439 89
= 2253 762
imp 1613 2281
imp 18442 89
imp 18443 89
imp 18441 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
imp 18440 18458
imp 18459 89
imp 18436 18460
imp 18461 89
imp 18435 191
imp 1613 2914
imp 18464 89
imp 18465 89
imp 18441 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 18440 18480
imp 18481 89
imp 18463 18482
imp 18483 89
imp 18484 104
imp 18462 18485
all 18486
imp 8253 1571
= 113 584
imp 18489 89
all 18490
imp 18491 89
= 1881 795
imp 3364 1933
imp 18494 89
imp 18495 89
imp 18493 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18492 18510
imp 18511 89
imp 18488 18512
imp 18513 89
imp 8253 191
imp 3364 1958
imp 18516 89
imp 18517 89
imp 18493 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
imp 18492 18532
imp 18533 89
imp 18515 18534
imp 18535 89
imp 18536 104
imp 18514 18537
all 18538
all 18539
spec 1984 17 4319
spec 18540 17 18541
spec 18487 5 18542
spec 18431 51 18543
subst 2687 112 17 4319 4319
mp 18376 18544 18545
spec 2011 17 4319
mp 18354 18546 18547
subst 13539 5 51 18548 13578
imp 1752 191
imp 1682 18550
spec 13571 168 13572
spec 18551 1 18552
subst 9047 112 17 4319 9480
spec 92 168 4319
subst 4541 17 112 18554 18555
mp 2016 18553 18556
mp 2082 18557 4319
subst 6513 1 0 18558 6550
subst 4324 0 1 18559 4442
subst 18320 51 5 18549 18560
refl 8
law 18562
subst 18319 8 51 18561 18563
imp 4541 1341
imp 1724 1398
imp 18566 89
imp 18567 89
imp 1368 18568
imp 18569 89
imp 18570 89
imp 4547 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 4546 18585
imp 18586 89
imp 18565 18587
imp 18588 89
= 373 193
subst 18590 17 112 18554 11074
spec 2011 168 4319
subst 18589 168 373 18591 18592
subst 10861 51 8 18564 18593
mp 2141 4319 18594
intro 18595
mp 17911 18318 18596
intro 18597
dne 18598
mp 2141 4319 18599
intro 18600
= 13 0
= 2 0
= 113 373
imp 18604 89
all 18605
imp 18606 89
imp 707 4360
imp 1570 18608
spec 5261 17 5264
spec 18609 168 18610
mp 1875 18611 4319
spec 102 17 4319
mp 18607 18612 18613
mp 2016 18553 18614
mp 2082 18615 4319
subst 6513 1 0 18616 6550
add0 0
law 18618
subst 18603 0 1 18617 18619
subst 18602 0 5 13579 18620
subst 18319 8 0 18621 18563
imp 11041 1000
imp 1795 1118
imp 18624 89
imp 18625 89
imp 11047 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 11046 18640
imp 18641 89
imp 18623 18642
imp 18643 89
imp 11041 18644
spec 1141 373 4319
spec 18645 168 18646
mp 2087 18647 13628
subst 10861 0 8 18622 18648
mp 2141 4319 18649
intro 18650
mp 11171 18601 18651
intro 18652
dne 18653
intro 18654
intro 18655
gen 18656
gen 18657
gen 18658
gen 18659
mp 2147 17910 18660
intro 18661
= 169 17
imp 18663 89
all 18664
imp 18665 89
imp 18666 1341
= 25 17
imp 18668 89
all 18669
imp 18670 89
= 1143 274
imp 1204 1398
imp 18673 89
imp 18674 89
imp 1040 18675
imp 18676 89
imp 18677 89
imp 18672 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
all 18690
imp 18691 89
imp 18671 18692
imp 18693 89
imp 18667 18694
imp 18695 89
* 52 51
= 18697 1
= 6783 5
= 8419 17
= 1393 5
imp 18701 18354
imp 1451 18702
imp 1547 18703
imp 1547 18704
imp 18700 18705
= 4382 112
imp 18380 1341
imp 1648 1398
imp 18709 89
imp 18710 89
imp 1906 18711
imp 18712 89
imp 18713 89
imp 18386 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
imp 18385 18728
imp 18729 89
imp 18708 18730
imp 18731 89
imp 1394 18732
imp 1451 18733
imp 2226 18734
imp 16869 18735
imp 18707 18736
all 18737
= 2958 127
imp 18435 1341
imp 2278 1398
imp 18741 89
imp 18742 89
imp 1613 18743
imp 18744 89
imp 18745 89
imp 18441 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18440 18760
imp 18761 89
imp 18740 18762
imp 18763 89
imp 1394 18764
imp 1451 18765
imp 1075 18766
imp 1368 18767
imp 18739 18768
all 18769
all 18770
= 3330 584
imp 18772 89
all 18773
imp 18774 89
imp 18775 1341
= 1219 795
imp 1294 1398
imp 18778 89
imp 18779 89
imp 3364 18780
imp 18781 89
imp 18782 89
imp 18777 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 5702 18797
imp 18798 89
imp 18776 18799
imp 18800 89
imp 1394 18801
imp 1109 18802
imp 1204 18803
imp 1040 18804
imp 18672 18805
all 18806
all 18807
all 18808
= 1207 591
imp 18810 89
all 18811
imp 18812 89
imp 18813 1212
= 2756 591
imp 18815 89
all 18816
imp 18817 89
= 2761 1004
imp 2786 1300
imp 18820 89
imp 18821 89
imp 1257 18822
imp 18823 89
imp 18824 89
imp 18819 18825
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18818 18839
imp 18840 89
imp 18814 18841
imp 18842 89
imp 1206 18843
imp 1109 18844
imp 1930 18845
imp 1180 18846
imp 18330 18847
all 18848
all 18849
all 18850
all 18851
imp 15102 1212
imp 8532 1303
imp 18854 89
imp 18855 89
imp 15108 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 15107 18870
imp 18871 89
imp 18853 18872
imp 18873 89
imp 1206 18874
imp 1109 18875
imp 1204 18876
imp 1906 18877
imp 17252 18878
all 18879
all 18880
all 18881
all 18882
all 18883
spec 1335 5 4319
spec 18884 5 18885
spec 18852 51 18886
spec 18809 0 18887
spec 18771 1 18888
spec 18738 1 18889
spec 18706 51 18890
add0 5
law 18892
mp 18699 18891 18893
mp 952 18894 4319
mp 952 18895 4319
mp 938 18896 4319
* 9569 51
= 18898 1
= 18898 52
refl 18697
law 18901
subst 18900 52 1 10007 18902
subst 18899 52 1 10007 18903
mp 18698 18897 18904
mp 18696 4319 18905
intro 18906
gen 18907
mp 987 16802 18908
intro 18909
dne 18910
gen 18911
mp 2012 18662 18912
intro 18913
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 18918 18919
* 591 193
= 18921 18918
= 591 584
imp 18922 18923
* 762 193
= 18925 221
= 762 5
imp 18926 18927
all 18928
spec 229 584 4319
spec 18929 274 18930
spec 18924 1 18931
= 9621 5272
* 591 421
= 18934 1
* 274 69
* 69 274
* 421 584
= 18938 1
* 584 421
= 1 18940
= 18940 1
= 18940 5272
refl 18936
law 18944
subst 18943 69 6752 9522 18945
subst 18942 11341 11327 11498 18946
subst 18941 18936 11327 18947 18945
= 18938 5273
refl 18937
law 18950
subst 18949 69 6752 9522 18951
subst 18939 11586 11327 11632 18952
subst 18939 11327 18936 18948 18953
= 1 18938
imp 8572 11805
imp 5151 11841
imp 18957 89
imp 18958 89
imp 8602 18959
imp 18960 89
imp 18961 89
imp 8578 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 8577 18976
imp 18977 89
imp 18956 18978
imp 18979 89
imp 9084 11871
imp 5860 11907
imp 18982 89
imp 18983 89
imp 8673 18984
imp 18985 89
imp 18986 89
imp 9090 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 9089 19001
imp 19002 89
imp 18981 19003
imp 19004 89
* 328 584
= 19006 127
imp 11188 19007
imp 12626 19008
imp 12819 19009
imp 12795 19010
imp 19005 19011
imp 9160 11974
imp 5966 12021
imp 19014 89
imp 19015 89
imp 9201 19016
imp 19017 89
imp 19018 89
imp 9166 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 9165 19033
imp 19034 89
imp 19013 19035
imp 19036 89
= 12075 274
imp 10722 19038
imp 1294 19039
imp 12877 19040
imp 12853 19041
imp 19037 19042
all 19043
imp 9247 12088
imp 9314 12161
imp 19046 89
imp 19047 89
imp 9290 19048
imp 19049 89
imp 19050 89
imp 9255 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 9253 19065
imp 19066 89
imp 19045 19067
imp 19068 89
imp 2786 12212
imp 8532 19070
imp 12911 19071
imp 19069 19072
all 19073
all 19074
imp 12922 12224
imp 12955 12297
imp 19077 89
imp 19078 89
imp 9401 19079
imp 19080 89
imp 19081 89
imp 12931 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 12929 19096
imp 19097 89
imp 19076 19098
imp 19099 89
imp 5151 12322
imp 8602 19101
imp 8578 19102
imp 19100 19103
all 19104
all 19105
all 19106
spec 13096 274 13173
spec 19107 127 19108
spec 19075 112 19109
spec 19044 17 19110
spec 19012 5 19111
mp 18980 19112 4319
mp 12744 19113 4319
mp 12626 19114 4319
mp 1906 19115 4319
mp 1075 19116 4319
subst 18955 18937 112 19117 18951
subst 5270 18937 18936 18954 19118
subst 13306 112 18936 19119 13183
subst 9526 9516 9484 13307 9524
= 18934 9621
* 584 69
refl 19123
law 19124
subst 19122 69 6752 9522 19125
subst 18935 9608 9484 9658 19126
subst 18935 9484 9516 19121 19127
subst 18935 9516 18936 19120 19128
subst 18933 69 193 4319 19129
mp 18920 18932 19130
mp 18917 4319 19131
intro 19132
gen 19133
mp 11203 11286 19134
intro 19135
dne 19136
mp 18916 4319 19137
intro 19138
gen 19139
mp 8863 8864 19140
intro 19141
dne 19142
mp 18915 4319 19143
intro 19144
gen 19145
mp 11190 11191 19146
intro 19147
dne 19148
mp 16143 4319 19149
intro 19150
gen 19151
mp 11190 11191 19152
intro 19153
dne 19154
mp 37 4319 19155
intro 19156
gen 19157
mp 1879 11176 19158
intro 19159
dne 19160
mp 104 4319 19161
intro 19162
spec 13541 1 13573
mp 1875 19164 4319
mp 1979 19165 4319
subst 6513 1 0 19166 6550
subst 6509 0 1 19167 13576
mp 104 4319 19168
intro 19169
mp 11171 19163 19170
intro 19171
dne 19172
intro 19173
intro 19174
gen 19175
gen 19176
gen 19177
gen 19178
mp 1985 18914 19179
intro 19180
mp 1842 4319 4319
intro 19182
intro 19183
mp 1865 4319 19184
intro 19185
dne 19186
mp 1841 19187 4319
intro 19188
intro 19189
gen 19190
gen 19191
gen 19192
mp 1871 19181 19193
intro 19194
imp 1478 235
all 19196
imp 1836 19197
all 19198
imp 1451 235
all 19200
ind 1836
spec 1453 1 4319
mp 1451 19203 4319
subst 6513 1 51 19204 6550
spec 314 0 4319
subst 235 51 1 19205 19206
intro 19207
gen 19208
mp 19201 19202 19209
imp 4509 2452
imp 19211 89
imp 19212 89
imp 254 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
= 5 378
imp 19222 89
imp 1109 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19221 19228
spec 1522 5 4319
spec 19229 1 19230
mp 1478 19231 4319
subst 13539 5 1513 4319 13578
= 231 373
imp 19234 89
all 19235
imp 19236 89
= 231 640
imp 19238 89
all 19239
imp 19240 89
imp 235 19241
imp 4352 19242
spec 326 168 4319
spec 19243 1 19244
mp 19237 19245 8220
imp 1109 235
spec 19247 1 4319
mp 1512 19248 4319
mp 235 19246 19249
subst 235 1513 5 19233 19250
intro 19251
mp 1514 4319 4319
intro 19253
intro 19254
mp 1516 4319 19255
intro 19256
dne 19257
mp 1514 19252 19258
intro 19259
mp 1512 4319 4319
intro 19261
intro 19262
mp 1516 4319 19263
intro 19264
dne 19265
mp 1512 19260 19266
intro 19267
mp 1517 19268 4319
mp 319 4319 19269
intro 19270
gen 19271
mp 1519 19232 19272
intro 19273
dne 19274
intro 19275
gen 19276
intro 19277
gen 19278
mp 19199 19210 19279
mp 1837 19195 19280
intro 19281
imp 10892 17438
imp 4771 17450
imp 19284 89
imp 19285 89
imp 10922 19286
imp 19287 89
imp 19288 89
imp 10898 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 10897 19303
imp 19304 89
imp 19283 19305
imp 19306 89
imp 18097 6716
* 59 2739
= 19309 17
imp 19310 89
imp 1109 19311
imp 19312 89
imp 19313 89
imp 3523 19314
imp 19315 89
imp 19316 89
imp 11006 19317
imp 19318 89
imp 19319 89
imp 18103 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 18102 19334
imp 19335 89
imp 19308 19336
imp 19337 89
imp 18167 7441
* 59 2734
= 19340 17
imp 19341 89
imp 1109 19342
imp 19343 89
imp 19344 89
imp 7527 19345
imp 19346 89
imp 19347 89
imp 12211 19348
imp 19349 89
imp 19350 89
imp 18173 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 18172 19365
imp 19366 89
imp 19339 19367
imp 19368 89
* 635 1
* 1083 19370
* 19371 1002
= 19372 11321
s 11318
+ 19374 1
= 19375 5344
imp 19376 89
all 19377
imp 19378 89
+ 5349 11318
= 17 19380
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19379 19385
imp 19386 89
imp 19387 89
imp 7448 19388
imp 19389 89
imp 19390 89
imp 254 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
s 11319
+ 19400 1
= 19401 2033
imp 19402 89
all 19403
imp 19404 89
+ 2038 11319
= 17 19406
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
imp 19405 19411
imp 19412 89
imp 19413 89
imp 2030 19414
imp 19415 89
imp 19416 89
imp 254 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
+ 861 635
= 19426 1048
+ 1048 861
= 19428 1013
imp 2030 5403
imp 19430 89
imp 19431 89
imp 254 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
* 11321 1
* 19441 1796
= 19442 11318
= 1796 0
imp 11804 19444
* 59 5091
= 19446 17
imp 19447 89
imp 1109 19448
imp 19449 89
imp 19450 89
imp 6120 19451
imp 19452 89
imp 19453 89
imp 11835 19454
imp 19455 89
imp 19456 89
imp 11811 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
imp 11810 19471
imp 19472 89
imp 19445 19473
imp 19474 89
imp 19443 19475
imp 19440 19476
imp 11770 19477
imp 11797 19478
imp 19429 19479
+ 1013 1048
= 19481 1153
= 737 1699
imp 19483 89
all 19484
imp 19485 89
+ 1704 112
= 17 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19486 19492
imp 19493 89
imp 19494 89
imp 1696 19495
imp 19496 89
imp 19497 89
imp 254 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
= 17445 11319
= 2227 0
imp 11870 19508
* 59 5798
= 19510 17
imp 19511 89
imp 1109 19512
imp 19513 89
imp 19514 89
imp 6223 19515
imp 19516 89
imp 19517 89
imp 11901 19518
imp 19519 89
imp 19520 89
imp 11877 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 11876 19535
imp 19536 89
imp 19509 19537
imp 19538 89
imp 19507 19539
imp 19506 19540
imp 4771 19541
imp 11960 19542
imp 19482 19543
all 19544
+ 1153 1013
= 19546 1621
= 737 1770
imp 19548 89
all 19549
imp 19550 89
+ 1775 112
= 17 19552
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
imp 19551 19557
imp 19558 89
imp 19559 89
imp 1767 19560
imp 19561 89
imp 19562 89
imp 254 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
= 2739 0
imp 11973 19572
* 59 5904
= 19574 17
imp 19575 89
imp 1109 19576
imp 19577 89
imp 19578 89
imp 6333 19579
imp 19580 89
imp 19581 89
imp 12015 19582
imp 19583 89
imp 19584 89
imp 11980 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 11979 19599
imp 19600 89
imp 19573 19601
imp 19602 89
imp 19310 19603
imp 19571 19604
imp 3523 19605
imp 11006 19606
imp 19547 19607
all 19608
all 19609
= 2734 0
imp 12087 19611
* 59 8006
= 19613 17
imp 19614 89
imp 1109 19615
imp 19616 89
imp 19617 89
imp 12155 19618
imp 19619 89
imp 19620 89
imp 12131 19621
imp 19622 89
imp 19623 89
imp 12095 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
imp 12093 19638
imp 19639 89
imp 19612 19640
imp 19641 89
imp 19341 19642
imp 1109 19643
imp 7527 19644
imp 12211 19645
imp 18173 19646
all 19647
all 19648
all 19649
imp 12223 1212
imp 12291 1300
imp 19652 89
imp 19653 89
imp 12267 19654
imp 19655 89
imp 19656 89
imp 12231 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 12229 19671
imp 19672 89
imp 19651 19673
imp 19674 89
imp 1206 19675
imp 1109 19676
imp 6120 19677
imp 11835 19678
imp 11811 19679
all 19680
all 19681
all 19682
all 19683
= 1143 1230
= 12330 584
imp 19686 89
all 19687
imp 19688 89
imp 19689 1212
= 1214 3488
imp 19691 89
all 19692
imp 19693 89
= 1219 6188
imp 12378 1303
imp 19696 89
imp 19697 89
imp 19695 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 19694 19712
imp 19713 89
imp 19690 19714
imp 19715 89
imp 1206 19716
imp 1109 19717
imp 1204 19718
imp 11901 19719
imp 19685 19720
all 19721
all 19722
all 19723
all 19724
all 19725
spec 1335 1048 4319
spec 19726 861 19727
spec 19684 1002 19728
spec 19650 635 19729
spec 19610 11321 19730
spec 19545 1083 19731
spec 19480 19370 19732
= 19428 1
+ 861 274
s 19735
+ 1048 584
s 19737
= 19738 193
refl 19736
law 19740
subst 19739 19735 591 4319 19741
+ 51 5659
+ 51 19743
= 1 19738
= 19738 1
+ 19743 51
+ 51 5669
+ 19748 51
= 19749 1
+ 5659 51
+ 51 19751
+ 5669 51
+ 51 19753
= 19754 231
= 19753 1
+ 274 9564
+ 584 231
+ 51 1214
= 19758 19759
+ 591 8
+ 5 2756
= 19761 19762
all 19763
spec 34 274 4319
spec 19764 51 19765
spec 19760 584 19766
+ 274 3060
+ 584 3062
= 19769 1214
refl 19768
law 19771
subst 19770 3060 9564 9594 19772
+ 584 2756
= 5674 19774
+ 5713 1
= 19776 19761
all 19777
spec 23 274 4319
spec 19778 584 19779
spec 19775 51 19780
subst 19756 19768 19757 19773 19781
subst 19756 19757 19743 19767 19782
refl 19752
law 19784
subst 19755 19751 19743 19783 19785
+ 19748 1
+ 51 5674
= 19787 19788
spec 4465 5659 4466
spec 19789 51 19790
subst 19750 19752 19744 19786 19791
s 19743
= 1 19749
+ 19743 0
s 19795
+ 19748 0
s 19797
= 19798 193
add0 19743
law 19800
refl 19796
law 19802
subst 19799 19795 19743 19801 19803
addS 19743 0
law 19805
subst 19750 19796 19793 19804 19806
refl 19747
law 19808
subst 19794 19747 19793 19807 19809
= 19737 1
+ 9564 274
+ 9566 584
= 19813 1
+ 51 2227
+ 51 2739
= 19816 231
spec 9592 274 9593
refl 19815
law 19819
subst 19817 2227 5659 19818 19820
+ 9566 1
+ 51 2756
= 19822 19823
spec 4465 584 4466
spec 19824 274 19825
subst 19814 19815 19743 19821 19826
= 19737 5626
= 1048 1
= 1 3062
= 3062 1
= 11555 193
add0 584
law 19833
refl 5634
law 19835
subst 19832 5633 584 19834 19836
addS 584 0
law 19838
subst 19831 5634 861 19837 19839
refl 3060
law 19841
subst 19830 3060 861 19840 19842
subst 19829 3060 9564 9594 19843
refl 19735
law 19845
subst 19828 861 9564 19844 19846
subst 19811 19812 19743 19827 19847
subst 19739 19735 19743 19848 19741
subst 19746 19793 19747 19810 19849
subst 19746 19747 19744 19792 19850
subst 19745 19736 19744 19851 19741
+ 9564 5623
+ 9566 9564
= 19854 1
+ 584 5623
+ 51 19856
+ 591 9564
+ 51 19858
= 19859 231
= 19858 1
+ 591 231
= 19862 19823
+ 762 8
+ 5 5111
= 19864 19865
all 19866
spec 34 584 4319
spec 19867 51 19868
spec 19863 274 19869
subst 19861 19815 19743 19821 19870
refl 19857
law 19872
subst 19860 19856 19743 19871 19873
spec 19824 5623 19825
subst 19855 19857 19744 19874 19875
+ 9564 635
+ 9566 861
= 19878 19822
refl 19877
law 19880
subst 19879 635 5623 5655 19881
+ 1 861
= 19428 19883
refl 19426
law 19885
subst 19884 861 9564 19844 19886
subst 19734 19877 19853 19882 19887
subst 19734 19853 19744 19876 19888
subst 19734 19744 19736 19852 19889
subst 19734 19736 1048 19742 19890
mp 19427 19733 19891
mp 11770 19892 12737
* 1621 112
s 19894
+ 19895 1
= 19896 1699
imp 19897 89
all 19898
imp 19899 89
+ 1704 19894
= 17 19901
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
imp 19900 19906
imp 19907 89
imp 19908 89
imp 1696 19909
imp 19910 89
imp 19911 89
imp 254 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 11244 19920
spec 984 584 4319
spec 19921 5 19922
mp 1930 19923 4319
mp 19425 19893 19924
spec 10750 1 10751
mp 11188 19926 4319
mp 19399 19925 19927
* 11321 1083
* 19929 1796
= 19930 1
* 5 19370
* 19932 127
* 861 19933
* 1083 1
* 19935 112
* 635 19936
+ 19934 19937
* 17 1083
* 19939 274
* 1048 19940
* 11322 127
* 861 19942
+ 19941 19943
= 19944 1
+ 15782 9029
* 1048 112
+ 19947 9031
* 193 112
= 19948 19949
= 1 762
= 1 19737
subst 19952 19735 591 4319 19846
refl 591
law 19954
subst 19951 591 19735 19953 19955
= 19948 1
+ 10035 5370
+ 17 19958
+ 17 19959
* 19736 17
* 19738 112
= 1 19962
= 19962 1
* 19744 17
+ 51 19748
* 19966 112
= 19967 1
* 19743 17
+ 6751 19969
* 19748 112
+ 10145 19971
= 19972 1
+ 17 19969
+ 112 19971
= 19975 113
= 19971 1
* 5659 17
+ 6751 19978
* 5669 112
+ 10145 19980
= 19981 1
+ 17 19978
+ 112 19980
= 19984 113
= 19980 1
+ 10143 5231
+ 10146 5242
= 19988 1
+ 10035 5231
+ 10089 5242
+ 10089 1
= 19991 19992
refl 19990
law 19994
subst 19993 5231 5370 9624 19995
+ 1 5242
= 19988 19997
refl 19987
law 19999
subst 19998 10143 10035 10152 20000
subst 19989 19990 19958 19996 20001
* 5669 1
+ 5272 9621
= 20003 20004
spec 11509 584 11510
spec 20005 17 20006
subst 19986 19987 19958 20002 20007
refl 19983
law 20009
subst 19985 19978 19958 20008 20010
+ 1 19980
= 19981 20012
refl 19979
law 20014
subst 20013 6751 17 10158 20015
subst 19982 19983 19959 20011 20016
* 19748 1
+ 55 20003
= 20018 20019
spec 6763 5659 6764
spec 20020 17 20021
subst 19977 19979 19959 20017 20022
refl 19974
law 20024
subst 19976 19969 19959 20023 20025
+ 1 19971
= 19972 20027
refl 19970
law 20029
subst 20028 6751 17 10158 20030
subst 19973 19974 19960 20026 20031
* 19966 1
+ 55 20018
= 20033 20034
spec 6763 19743 6764
spec 20035 17 20036
subst 19968 19970 19960 20032 20037
= 19962 2401
refl 19961
law 20040
subst 20039 19736 19744 19851 20041
subst 19964 19965 19960 20038 20042
subst 19963 19961 19960 20043 20041
+ 17 5370
+ 20045 10087
+ 112 13194
+ 20047 10090
= 20048 1
+ 5370 10087
+ 17 20050
+ 13194 10090
+ 112 20052
= 20053 113
= 20052 1
+ 5370 10035
+ 17 20056
+ 13194 10089
+ 112 20058
= 20059 113
+ 13194 1
+ 1 13194
= 20061 20062
spec 15 5370 4319
spec 20063 10035 20064
refl 20057
law 20066
subst 20060 20056 19958 20065 20067
+ 13194 113
+ 112 20061
= 20069 20070
* 127 762
+ 20072 8
+ 20072 1
+ 5 20074
= 20073 20075
all 20076
spec 34 5370 4319
spec 20077 17 20078
spec 20071 10035 20079
subst 20055 20057 19959 20068 20080
refl 20051
law 20082
subst 20054 20050 19959 20081 20083
+ 20047 1
= 20085 20070
+ 10129 1
= 20087 4427
all 20088
spec 23 17 4319
spec 20089 5370 20090
spec 20086 10087 20091
subst 20049 20051 19960 20084 20092
+ 20045 9029
+ 20047 9031
= 20095 20085
refl 20094
law 20097
subst 20096 9029 10087 10173 20098
+ 1 9031
= 19948 20100
= 19947 1
* 9564 17
* 9566 112
= 20104 1
+ 6751 5231
+ 10145 5242
= 20107 1
+ 17 5231
+ 112 5242
= 20110 113
refl 20109
law 20112
subst 20111 5231 5370 9624 20113
= 20107 19997
refl 20106
law 20116
subst 20115 6751 17 10158 20117
subst 20108 20109 20045 20114 20118
spec 9671 17 9672
subst 20105 20106 20045 20119 20120
= 19947 2401
refl 15782
law 20123
subst 20122 861 9564 19844 20124
subst 20102 20103 20045 20121 20125
refl 19946
law 20127
subst 20101 15782 20045 20126 20128
subst 19957 20094 20046 20099 20129
subst 19957 20046 19960 20093 20130
subst 19957 19960 19961 20044 20131
subst 19950 19735 591 19956 20132
* 1048 1
+ 20134 19943
= 20135 19948
= 1 19940
= 3465 591
imp 8502 1212
imp 8532 18822
imp 20140 89
imp 20141 89
imp 8508 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 8507 20156
imp 20157 89
imp 20139 20158
imp 20159 89
= 3460 762
= 10059 112
imp 19440 20162
imp 1906 20163
imp 12626 20164
imp 20161 20165
imp 18980 20166
= 6067 795
= 2658 127
imp 19506 20169
imp 2278 20170
imp 12819 20171
imp 20168 20172
imp 19005 20173
all 20174
= 6062 1004
imp 19571 14391
imp 1294 20177
imp 1257 20178
imp 20176 20179
imp 19037 20180
all 20181
all 20182
imp 1109 1296
imp 2786 20184
imp 8532 20185
imp 8508 20186
imp 19069 20187
all 20188
all 20189
all 20190
imp 12922 1212
imp 12955 1300
imp 20193 89
imp 20194 89
imp 9401 20195
imp 20196 89
imp 20197 89
imp 12931 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 12929 20212
imp 20213 89
imp 20192 20214
imp 20215 89
imp 5151 1553
imp 8602 20217
imp 8578 20218
imp 20216 20219
all 20220
all 20221
all 20222
all 20223
= 12994 584
imp 20225 89
all 20226
imp 20227 89
imp 20228 1212
= 1214 1258
imp 20230 89
all 20231
imp 20232 89
= 1219 5825
imp 13040 1303
imp 20235 89
imp 20236 89
imp 20234 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20233 20251
imp 20252 89
imp 20229 20253
imp 20254 89
= 1143 1229
imp 8673 1554
imp 20256 20257
imp 20255 20258
all 20259
all 20260
all 20261
all 20262
all 20263
spec 1563 591 4319
spec 20264 584 20265
spec 20224 127 20266
spec 20191 635 20267
spec 20183 17 20268
spec 20175 5 20269
spec 20167 19370 20270
mp 20160 20271 4319
= 3460 1
subst 19952 19735 19743 19848 19846
= 3460 2756
refl 3465
law 20276
subst 20275 635 5623 5655 20277
subst 20273 19856 19743 19871 20278
subst 20273 19743 19735 20274 20279
subst 20273 19735 591 4319 20280
mp 20138 20272 20281
mp 1906 20282 4319
mp 1930 20283 4319
mp 19399 20284 19927
refl 19933
law 20286
subst 20137 19933 17 20285 20287
* 861 1
+ 19947 20289
= 20290 19948
= 1 19942
= 19735 591
imp 18136 14389
imp 7527 14395
imp 20295 89
imp 20296 89
imp 8532 20297
imp 20298 89
imp 20299 89
imp 18142 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 18141 20314
imp 20315 89
imp 20294 20316
imp 20317 89
= 5553 1013
imp 20319 89
all 20320
imp 20321 89
imp 20322 1212
= 5536 795
imp 20324 89
all 20325
imp 20326 89
= 6084 1266
imp 6120 1300
imp 20329 89
imp 20330 89
imp 8602 20331
imp 20332 89
imp 20333 89
imp 20328 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
all 20346
imp 20347 89
imp 20327 20348
imp 20349 89
imp 20323 20350
imp 20351 89
= 19737 762
* 19441 127
= 20354 112
imp 10722 20355
imp 11770 20356
imp 12626 20357
imp 20353 20358
imp 20352 20359
= 6291 1153
imp 20361 89
all 20362
imp 20363 89
imp 20364 11805
= 5553 1004
imp 20366 89
all 20367
imp 20368 89
= 6186 1229
imp 6223 11841
imp 20371 89
imp 20372 89
imp 8673 20373
imp 20374 89
imp 20375 89
imp 20370 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20369 20390
imp 20391 89
imp 20365 20392
imp 20393 89
+ 1013 591
= 20395 795
= 1649 127
imp 11244 20397
imp 4771 20398
imp 12819 20399
imp 20396 20400
imp 20394 20401
all 20402
= 9156 1621
imp 20404 89
all 20405
imp 20406 89
imp 20407 11871
= 6291 1145
imp 20409 89
all 20410
imp 20411 89
= 6296 1258
imp 6333 11907
imp 20414 89
imp 20415 89
imp 9201 20416
imp 20417 89
imp 20418 89
imp 20413 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 20412 20433
imp 20434 89
imp 20408 20435
imp 20436 89
+ 1153 762
= 20438 1004
imp 12706 2659
imp 3523 20440
imp 1257 20441
imp 20439 20442
imp 20437 20443
all 20444
all 20445
= 9243 1586
imp 20447 89
all 20448
imp 20449 89
imp 20450 11974
= 9156 1266
imp 20452 89
all 20453
imp 20454 89
= 12094 1221
imp 12155 12021
imp 20457 89
imp 20458 89
imp 9290 20459
imp 20460 89
imp 20461 89
imp 20456 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20455 20476
imp 20477 89
imp 20451 20478
imp 20479 89
imp 1109 14391
imp 7527 20481
imp 8532 20482
imp 18142 20483
imp 20480 20484
all 20485
all 20486
all 20487
= 9355 1267
imp 20489 89
all 20490
imp 20491 89
imp 20492 1212
= 9243 1229
imp 20494 89
all 20495
imp 20496 89
= 12230 4162
imp 9401 19654
imp 20499 89
imp 20500 89
imp 20498 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20497 20515
imp 20516 89
imp 20493 20517
imp 20518 89
imp 6120 1553
imp 8602 20520
imp 20328 20521
imp 20519 20522
all 20523
all 20524
all 20525
all 20526
spec 20264 861 20265
spec 20527 112 20528
spec 20488 274 20529
spec 20446 17 20530
spec 20403 1083 20531
spec 20360 1 20532
mp 20318 20533 4319
mp 20293 20534 4319
mp 1906 20535 4319
mp 19425 20536 19924
mp 11188 20537 4319
refl 19936
law 20539
subst 20292 19936 17 20538 20540
subst 20291 17 19936 20541 20128
subst 20136 17 19933 20288 20542
subst 19945 19946 11321 20133 20543
* 1 2464
* 5 869
* 1 20546
* 274 584
* 112 20548
* 5 20549
* 1 20550
* 5 10089
* 1 20552
* 5 127
* 1 20554
* 127 274
* 5 20556
* 1 20557
* 127 20548
* 5 20559
* 1 20560
* 5 15816
* 1 20562
+ 20561 20563
+ 20558 20564
+ 20555 20565
+ 20553 20566
+ 20551 20567
+ 20547 20568
+ 20545 20569
= 1 19944
+ 20551 20553
+ 20547 20572
+ 20545 20573
+ 20566 20574
* 17 20548
* 5 20576
* 584 591
* 274 20578
* 17 20579
* 5 20580
+ 20581 11330
+ 20577 20582
+ 11327 20583
* 5 15625
* 17 15816
* 5 20586
* 127 20578
* 17 20588
* 5 20589
* 127 591
* 17 20591
* 5 20592
+ 20590 20593
+ 20587 20594
+ 20585 20595
+ 20584 20596
= 20597 1
+ 20553 20565
+ 20551 20599
+ 20547 20600
+ 20545 20601
+ 20555 20602
+ 20593 20583
+ 20590 20604
+ 20587 20605
+ 20585 20606
+ 11327 20607
= 20608 1
+ 20555 20601
+ 20545 20610
+ 11327 20606
+ 20585 20612
+ 20585 1
= 20613 20614
= 20612 1
+ 20555 20600
+ 20547 20617
+ 11327 20605
+ 20587 20619
+ 20587 1
= 20620 20621
= 20619 1
+ 20555 20599
+ 20551 20624
+ 11327 20604
+ 20590 20626
+ 20590 1
= 20627 20628
+ 20593 1
+ 11327 20630
+ 11327 1
+ 20593 20632
= 20631 20633
+ 11349 8
+ 5 11351
= 20635 20636
all 20637
spec 34 20555 4319
spec 20638 20553 20639
spec 20634 20565 20640
refl 20625
law 20642
subst 20629 20624 20567 20641 20643
+ 11327 20628
+ 20590 20632
= 20645 20646
spec 20638 20551 20639
spec 20647 20599 20648
subst 20623 20625 20568 20644 20649
refl 20618
law 20651
subst 20622 20617 20568 20650 20652
+ 11327 20621
+ 20587 20632
= 20654 20655
spec 20638 20547 20639
spec 20656 20600 20657
subst 20616 20618 20569 20653 20658
refl 20611
law 20660
subst 20615 20610 20569 20659 20661
+ 11327 20614
+ 20585 20632
= 20663 20664
spec 20638 20545 20639
spec 20665 20601 20666
subst 20609 20611 20570 20662 20667
+ 20565 20574
+ 20555 20669
+ 20583 20596
+ 11327 20671
= 20672 20632
= 20671 1
+ 20553 20564
+ 20551 20675
+ 20547 20676
+ 20545 20677
+ 20558 20678
+ 20593 20582
+ 20590 20680
+ 20587 20681
+ 20585 20682
+ 20577 20683
= 20684 1
+ 20558 20677
+ 20545 20686
+ 20577 20682
+ 20585 20688
= 20689 20614
= 20688 1
+ 20558 20676
+ 20547 20692
+ 20577 20681
+ 20587 20694
= 20695 20621
= 20694 1
+ 20558 20675
+ 20551 20698
+ 20577 20680
+ 20590 20700
= 20701 20628
+ 20577 20630
+ 20577 1
+ 20593 20704
= 20703 20705
* 112 20578
* 17 20707
+ 20708 8
+ 20708 1
+ 5 20710
= 20709 20711
all 20712
spec 34 20558 4319
spec 20713 20553 20714
spec 20706 20564 20715
refl 20699
law 20717
subst 20702 20698 20599 20716 20718
+ 20577 20628
+ 20590 20704
= 20720 20721
spec 20713 20551 20714
spec 20722 20675 20723
subst 20697 20699 20600 20719 20724
refl 20693
law 20726
subst 20696 20692 20600 20725 20727
+ 20577 20621
+ 20587 20704
= 20729 20730
spec 20713 20547 20714
spec 20731 20676 20732
subst 20691 20693 20601 20728 20733
refl 20687
law 20735
subst 20690 20686 20601 20734 20736
+ 20577 20614
+ 20585 20704
= 20738 20739
spec 20713 20545 20714
spec 20740 20677 20741
subst 20685 20687 20602 20737 20742
+ 20564 20574
+ 20558 20744
+ 20582 20596
+ 20577 20746
= 20747 20704
= 20746 1
+ 20553 20563
+ 20551 20750
+ 20547 20751
+ 20545 20752
+ 20561 20753
+ 20593 11330
+ 20590 20755
+ 20587 20756
+ 20585 20757
+ 20581 20758
= 20759 1
+ 20561 20752
+ 20545 20761
+ 20581 20757
+ 20585 20763
= 20764 20614
= 20763 1
+ 20561 20751
+ 20547 20767
+ 20581 20756
+ 20587 20769
= 20770 20621
= 20769 1
+ 20561 20750
+ 20551 20773
+ 20581 20755
+ 20590 20775
= 20776 20628
+ 20581 20630
+ 20581 1
+ 20593 20779
= 20778 20780
* 591 762
* 584 20782
* 112 20783
* 17 20784
+ 20785 8
+ 20785 1
+ 5 20787
= 20786 20788
all 20789
spec 34 20561 4319
spec 20790 20553 20791
spec 20781 20563 20792
refl 20774
law 20794
subst 20777 20773 20675 20793 20795
+ 20581 20628
+ 20590 20779
= 20797 20798
spec 20790 20551 20791
spec 20799 20750 20800
subst 20772 20774 20676 20796 20801
refl 20768
law 20803
subst 20771 20767 20676 20802 20804
+ 20581 20621
+ 20587 20779
= 20806 20807
spec 20790 20547 20791
spec 20808 20751 20809
subst 20766 20768 20677 20805 20810
refl 20762
law 20812
subst 20765 20761 20677 20811 20813
+ 20581 20614
+ 20585 20779
= 20815 20816
spec 20790 20545 20791
spec 20817 20752 20818
subst 20760 20762 20678 20814 20819
+ 20563 20574
+ 20561 20821
+ 11330 20596
+ 20581 20823
= 20824 20779
= 20823 1
+ 20563 20573
+ 20545 20827
+ 11330 20595
+ 20585 20829
= 20830 20614
= 20829 1
+ 20563 20572
+ 20547 20833
+ 11330 20594
+ 20587 20835
= 20836 20621
= 20835 1
+ 20563 20553
+ 20551 20839
+ 11330 20593
+ 20590 20841
= 20842 20628
+ 11330 1
+ 1 11330
= 20844 20845
spec 15 20563 4319
spec 20846 20553 20847
refl 20840
law 20849
subst 20843 20839 20750 20848 20850
+ 11330 20628
+ 20590 20844
= 20852 20853
* 112 11337
* 17 20855
+ 20856 8
+ 20856 1
+ 5 20858
= 20857 20859
all 20860
spec 34 20563 4319
spec 20861 20551 20862
spec 20854 20553 20863
subst 20838 20840 20751 20851 20864
refl 20834
law 20866
subst 20837 20833 20751 20865 20867
+ 11330 20621
+ 20587 20844
= 20869 20870
spec 20861 20547 20862
spec 20871 20572 20872
subst 20832 20834 20752 20868 20873
refl 20828
law 20875
subst 20831 20827 20752 20874 20876
+ 11330 20614
+ 20585 20844
= 20878 20879
spec 20861 20545 20862
spec 20880 20573 20881
subst 20826 20828 20753 20877 20882
refl 20822
law 20884
subst 20825 20821 20753 20883 20885
+ 20582 1
+ 20581 20844
= 20887 20888
+ 20785 5
+ 20890 1
= 20891 20786
all 20892
spec 23 20561 4319
spec 20893 20563 20894
spec 20889 20574 20895
subst 20749 20822 20754 20886 20896
subst 20749 20754 20678 20820 20897
refl 20745
law 20899
subst 20748 20744 20678 20898 20900
+ 20583 1
+ 20577 20887
= 20902 20903
+ 20708 5
+ 20905 1
= 20906 20709
all 20907
spec 23 20558 4319
spec 20908 20564 20909
spec 20904 20574 20910
subst 20674 20745 20679 20901 20911
subst 20674 20679 20602 20743 20912
refl 20670
law 20914
subst 20673 20669 20602 20913 20915
+ 20584 1
+ 11327 20902
= 20917 20918
+ 11349 5
+ 20920 1
= 20921 20635
all 20922
spec 23 20555 4319
spec 20923 20565 20924
spec 20919 20574 20925
subst 20598 20670 20603 20916 20926
subst 20598 20603 20570 20668 20927
+ 20566 19937
+ 20584 19943
= 20930 20917
= 19943 1
+ 20545 20553
* 5623 20933
+ 20585 20593
* 9564 20935
= 20936 1
+ 20547 20551
+ 20933 20938
+ 20587 20590
+ 20935 20940
= 20941 1
+ 20553 20938
+ 20545 20943
+ 20593 20940
+ 20585 20945
= 20946 20614
= 20945 1
+ 20553 20551
+ 20547 20949
+ 20593 20590
+ 20587 20951
= 20952 20621
+ 1 20593
= 20630 20954
spec 15 20553 4319
spec 20955 20551 20956
refl 20950
law 20958
subst 20953 20949 20572 20957 20959
+ 20593 20621
+ 20587 20630
= 20961 20962
* 274 762
* 112 20964
* 17 20965
+ 20966 8
+ 20966 1
+ 5 20968
= 20967 20969
all 20970
spec 34 20553 4319
spec 20971 20547 20972
spec 20963 20551 20973
subst 20948 20950 20573 20960 20974
refl 20944
law 20976
subst 20947 20943 20573 20975 20977
+ 20935 1
+ 20585 20630
= 20979 20980
* 17 869
+ 20982 5
+ 20983 1
+ 20982 8
= 20984 20985
all 20986
spec 23 20545 4319
spec 20987 20553 20988
spec 20981 20938 20989
subst 20942 20944 20574 20978 20990
* 51 20933
* 274 20933
+ 20992 20993
* 51 20935
* 584 20935
+ 20995 20996
= 20997 1
+ 20933 20993
+ 20935 20996
= 21000 20979
= 20996 1
* 274 20545
* 274 20553
+ 21003 21004
* 584 20585
* 584 20593
+ 21006 21007
= 21008 1
+ 20547 21004
+ 20587 21007
= 21011 20621
= 21007 1
* 274 20552
* 1 21014
* 584 20592
* 5 21016
= 21017 59
= 21016 1
* 274 10089
* 5 21020
* 584 20591
* 17 21022
= 21023 70
= 21022 1
* 869 584
* 15816 1
* 127 5272
= 21027 21028
* 5262 1
* 274 59
= 21030 21031
all 21032
spec 86 112 4319
spec 21033 274 21034
spec 21029 584 21035
* 15555 584
* 15573 591
= 21038 9518
spec 5274 112 5275
refl 21037
law 21041
subst 21039 15555 869 21040 21042
= 1 21038
* 15573 1
* 584 9554
= 21045 21046
spec 11383 112 11384
spec 21047 584 21048
subst 21044 21037 21020 21049 21042
subst 21025 21037 21026 21043 21050
subst 21025 21026 20549 21036 21051
refl 21021
law 21053
subst 21024 21020 20549 21052 21054
* 275 10089
spec 11396 10089 11397
* 5262 10089
* 5231 20591
* 1 20591
= 21059 21060
refl 21058
law 21062
subst 21061 5262 275 5276 21063
= 1 21059
spec 11409 10089 11410
subst 21065 21058 21014 21066 21063
subst 21019 21058 21056 21064 21067
subst 21019 21056 21021 21057 21068
subst 21019 21021 20550 21055 21069
refl 21015
law 21071
subst 21018 21014 20550 21070 21072
* 9999 20552
* 2327 1
* 5 5272
= 21075 21076
spec 85 274 10056
spec 21077 20552 21078
* 10102 20552
* 9634 20592
* 1 20592
= 21081 21082
refl 21080
law 21084
subst 21083 10102 9999 10106 21085
= 1 21081
* 9634 1
* 584 59
= 21088 21089
spec 11383 1 11384
spec 21090 20552 21091
subst 21087 21080 21004 21092 21085
subst 21013 21080 21074 21086 21093
subst 21013 21074 21015 21079 21094
subst 21013 21015 20551 21073 21095
refl 21010
law 21097
subst 21012 21004 20551 21096 21098
+ 1 21007
= 21008 21100
= 21006 1
* 274 2464
* 1 21103
* 584 15625
* 5 21105
= 21106 59
= 21105 1
* 5 15555
* 17 15573
= 21110 70
refl 21109
law 21112
subst 21111 15555 869 21040 21113
* 275 112
spec 11396 112 11397
* 5262 112
* 5231 127
= 21118 11131
refl 21117
law 21120
subst 21119 5262 275 5276 21121
= 1 21118
spec 11409 112 11410
subst 21123 21117 21103 21124 21121
subst 21108 21117 21115 21122 21125
subst 21108 21115 21109 21116 21126
subst 21108 21109 20546 21114 21127
refl 21104
law 21129
subst 21107 21103 20546 21128 21130
* 9999 2464
spec 21077 2464 21078
* 10102 2464
* 9634 15625
* 1 15625
= 21135 21136
refl 21134
law 21138
subst 21137 10102 9999 10106 21139
= 1 21135
spec 21090 2464 21091
subst 21141 21134 21003 21142 21139
subst 21102 21134 21132 21140 21143
subst 21102 21132 21104 21133 21144
subst 21102 21104 20547 21131 21145
refl 21005
law 21147
subst 21101 21003 20547 21146 21148
subst 21009 21010 20938 21099 21149
* 584 20614
+ 21006 5272
= 21151 21152
spec 11542 20545 11543
spec 21153 20553 21154
subst 21002 21005 20938 21150 21155
refl 20999
law 21157
subst 21001 20993 20938 21156 21158
+ 1 20996
= 20997 21160
= 20995 1
* 51 20545
* 51 20553
+ 21163 21164
* 51 20585
* 51 20593
+ 21166 21167
= 21168 1
+ 20545 21164
+ 20585 21167
= 21171 20614
spec 56 20553 4319
refl 21170
law 21174
subst 21172 21164 20553 21173 21175
+ 1 21167
= 21168 21177
spec 56 20545 4319
refl 21165
law 21180
subst 21178 21163 20545 21179 21181
subst 21169 21170 20933 21176 21182
* 51 20614
+ 21166 55
= 21184 21185
* 51 8
+ 240 55
= 21187 21188
all 21189
spec 74 51 4319
spec 21190 20545 21191
spec 21186 20553 21192
subst 21162 21165 20933 21183 21193
refl 20994
law 21195
subst 21161 20992 20933 21194 21196
subst 20998 20999 20939 21159 21197
spec 10165 20933 10166
subst 20937 20994 20939 21198 21199
subst 20937 20939 20574 20991 21200
* 5623 19936
* 9564 19942
= 21203 10163
= 19942 1
* 1 2327
+ 64 21206
* 21207 112
* 11581 127
= 21209 1
* 64 112
* 21206 112
+ 21211 21212
* 6752 127
* 11354 127
+ 21214 21215
= 21216 1
+ 20545 21212
+ 20585 21215
= 21219 20614
= 21215 1
* 2327 112
* 1 21222
* 9490 127
* 5 21224
= 21225 59
= 21224 1
* 5 10146
* 591 127
* 17 21229
= 21230 70
spec 9622 112 9623
refl 21228
law 21233
subst 21231 10146 10089 21232 21234
spec 9631 112 9632
subst 21227 21228 20552 21235 21236
refl 21223
law 21238
subst 21226 21222 20552 21237 21239
* 11354 1
* 5 9629
= 21241 21242
spec 85 2327 10056
spec 21243 112 21244
subst 21221 21223 20553 21240 21245
refl 21218
law 21247
subst 21220 21212 20553 21246 21248
+ 1 21215
= 21216 21250
* 6752 1
* 5 70
= 21252 21253
spec 85 5 10056
spec 21254 112 21255
refl 21213
law 21257
subst 21251 21211 20545 21256 21258
subst 21217 21218 20933 21249 21259
* 11581 1
+ 21252 21241
= 21261 21262
+ 9500 5
* 21264 1
+ 9506 59
= 21265 21266
all 21267
spec 80 64 4319
spec 21268 21206 21269
spec 21263 112 21270
subst 21210 21213 20933 21260 21271
= 19942 11131
= 11322 1
* 9488 1
= 11653 1
+ 59 21075
= 11658 1
+ 64 21075
+ 6752 1
= 11662 21280
= 11657 1
* 5 5273
= 11666 1
* 64 584
spec 21254 584 21255
= 11671 9518
= 70 6730
spec 66 5 4319
spec 21288 1 21289
refl 2658
law 21291
subst 21287 59 64 21290 21292
= 1 11671
spec 9512 1 9513
spec 84 584 21295
subst 21294 2658 21283 21296 21292
subst 21284 2658 21285 21293 21297
subst 21284 21285 21206 21286 21298
= 11682 70
spec 9622 1 9623
refl 21076
law 21302
subst 21300 5272 5273 21301 21303
spec 9631 1 9632
subst 21282 21076 21283 21304 21305
subst 21282 21283 21206 21299 21306
refl 21279
law 21308
subst 21281 21075 21206 21307 21309
+ 1 11657
= 11658 21311
refl 21277
law 21313
subst 21312 59 64 21290 21314
subst 21278 21279 21207 21310 21315
* 9491 1
+ 70 9629
= 21317 21318
* 135 1
+ 328 59
= 21320 21321
all 21322
spec 80 5 4319
spec 21323 2327 21324
spec 21319 1 21325
subst 21276 21277 21207 21316 21326
= 11322 64
= 11321 1
= 11321 6730
refl 1083
law 21331
subst 21330 861 9564 19844 21332
subst 21329 9703 9488 9722 21333
refl 19935
law 21335
subst 21328 1083 9488 21334 21336
subst 21274 21275 21207 21327 21337
subst 21273 19935 21207 21338 20540
subst 21205 21208 20933 21272 21339
refl 21202
law 21341
subst 21204 19936 20933 21340 21342
* 1 19942
= 19943 21344
refl 19937
law 21346
subst 21345 635 5623 5655 21347
subst 20932 21202 20934 21343 21348
subst 20932 20934 20574 21201 21349
refl 20929
law 21351
subst 20931 19937 20574 21350 21352
+ 1 19943
= 19944 21354
= 19941 1
+ 20555 20558
* 9564 21357
+ 11327 20577
* 9566 21359
= 21360 1
+ 21357 20564
+ 21359 1
+ 11327 20704
= 21363 21364
spec 20923 20558 20924
spec 21365 20564 21366
* 51 21357
* 584 21357
+ 21368 21369
* 51 21359
* 591 21359
+ 21371 21372
= 21373 1
+ 21357 21369
+ 21359 21372
= 21376 21363
= 21372 1
+ 20563 20561
spec 20846 20561 20847
* 584 20555
* 584 20558
+ 21381 21382
* 591 11327
* 591 20577
+ 21384 21385
= 21386 1
+ 20563 21382
+ 11330 21385
= 21389 20844
= 21385 1
* 584 20557
* 1 21392
* 591 20576
* 5 21394
= 21395 59
= 21394 1
* 584 20556
* 5 21398
* 591 20548
* 17 21400
= 21401 70
= 21400 1
* 584 274
* 127 21404
* 591 584
* 274 21406
= 21407 10102
spec 9622 274 9623
refl 21405
law 21410
subst 21408 21404 20548 21409 21411
* 15816 274
* 11328 1
* 274 9621
= 21414 21415
all 21090
spec 86 127 4319
spec 21417 584 21418
spec 21416 274 21419
* 15573 274
* 11603 584
= 21422 5273
spec 9622 127 9623
refl 21421
law 21425
subst 21423 15573 15816 21424 21426
= 1 21422
* 11603 1
* 591 10102
= 21429 21430
spec 9651 127 9652
spec 21431 274 21432
subst 21428 21421 21398 21433 21426
subst 21403 21421 21413 21427 21434
subst 21403 21413 21405 21420 21435
subst 21403 21405 20559 21412 21436
refl 21399
law 21438
subst 21402 21398 20559 21437 21439
* 2327 20556
spec 9631 20556 9632
* 9634 20556
* 9636 20548
* 1 20548
= 21444 21445
refl 21443
law 21447
subst 21446 9634 2327 9639 21448
= 1 21444
spec 9646 20556 9653
subst 21450 21443 21392 21451 21448
subst 21397 21443 21441 21449 21452
subst 21397 21441 21399 21442 21453
subst 21397 21399 20560 21440 21454
refl 21393
law 21456
subst 21396 21392 20560 21455 21457
* 5273 20557
* 830 1
* 5 9621
= 21460 21461
spec 85 584 10056
spec 21462 20557 21463
* 5272 20557
* 11379 20576
* 1 20576
= 21466 21467
refl 21465
law 21469
subst 21468 5272 5273 21301 21470
= 1 21466
spec 9651 1 9652
spec 11382 20557 21473
subst 21472 21465 21382 21474 21470
subst 21391 21465 21459 21471 21475
subst 21391 21459 21393 21464 21476
subst 21391 21393 20561 21458 21477
refl 21388
law 21479
subst 21390 21382 20561 21478 21480
+ 1 21385
= 21386 21482
= 21384 1
* 584 20554
* 1 21485
* 591 10035
* 5 21487
= 21488 59
= 21487 1
* 5 15573
= 11604 70
refl 21491
law 21493
subst 21492 15573 15816 21424 21494
* 2327 127
spec 9631 127 9632
* 9634 127
* 9636 274
= 21499 9999
refl 21498
law 21501
subst 21500 9634 2327 9639 21502
= 1 21499
spec 9646 127 9653
subst 21504 21498 21485 21505 21502
subst 21490 21498 21496 21503 21506
subst 21490 21496 21491 21497 21507
subst 21490 21491 20562 21495 21508
refl 21486
law 21510
subst 21489 21485 20562 21509 21511
* 5273 20554
spec 21462 20554 21463
* 5272 20554
* 11379 10035
= 21516 10036
refl 21515
law 21518
subst 21517 5272 5273 21301 21519
= 1 21516
spec 11382 20554 21473
subst 21521 21515 21381 21522 21519
subst 21484 21515 21513 21520 21523
subst 21484 21513 21486 21514 21524
subst 21484 21486 20563 21512 21525
refl 21383
law 21527
subst 21483 21381 20563 21526 21528
subst 21387 21388 21379 21481 21529
* 591 20632
+ 21384 9621
= 21531 21532
* 762 8
+ 9647 11426
= 21534 21535
all 21536
spec 74 584 4319
spec 21537 20555 21538
spec 21533 20558 21539
subst 21378 21383 21379 21530 21540
subst 21378 21379 20564 21380 21541
refl 21375
law 21543
subst 21377 21369 20564 21542 21544
+ 1 21372
= 21373 21546
= 21371 1
* 51 20555
* 51 20558
+ 21549 21550
* 51 11327
* 51 20577
+ 21552 21553
= 21554 1
+ 20555 21550
+ 11327 21553
= 21557 20632
spec 56 20558 4319
refl 21556
law 21560
subst 21558 21550 20558 21559 21561
+ 1 21553
= 21554 21563
spec 56 20555 4319
refl 21551
law 21566
subst 21564 21549 20555 21565 21567
subst 21555 21556 21357 21562 21568
* 51 20632
+ 21552 55
= 21570 21571
spec 21190 20555 21191
spec 21572 20558 21573
subst 21548 21551 21357 21569 21574
refl 21370
law 21576
subst 21547 21368 21357 21575 21577
subst 21374 21375 21362 21545 21578
spec 9671 21357 9672
subst 21361 21370 21362 21579 21580
subst 21361 21362 20566 21367 21581
* 9564 19933
* 9566 19940
= 21584 9669
= 19940 1
* 1 275
+ 64 21587
* 21588 127
* 9485 274
= 21590 1
* 64 127
* 21587 127
+ 21592 21593
* 9484 274
+ 11586 21595
= 21596 1
+ 20555 21593
+ 11327 21595
= 21599 20632
= 21595 1
* 275 127
* 1 21602
* 5370 274
* 5 21604
= 21605 59
= 21604 1
* 274 127
* 5 21608
* 17 21404
= 21610 70
spec 5274 127 5275
refl 21609
law 21613
subst 21611 21608 20556 21612 21614
spec 11396 127 11397
subst 21607 21609 20557 21615 21616
refl 21603
law 21618
subst 21606 21602 20557 21617 21619
* 9484 1
* 5 11394
= 21621 21622
spec 85 275 10056
spec 21623 127 21624
subst 21601 21603 20558 21620 21625
refl 21598
law 21627
subst 21600 21593 20558 21626 21628
+ 1 21595
= 21596 21630
spec 21254 127 21255
refl 21594
law 21633
subst 21631 21592 20555 21632 21634
subst 21597 21598 21357 21629 21635
* 9485 1
+ 21252 21621
= 21637 21638
spec 21268 21587 21269
spec 21639 127 21640
subst 21591 21594 21357 21636 21641
= 19940 9999
= 19939 1
* 5 10000
= 9489 1
* 5 9999
+ 59 21647
= 9495 1
+ 64 21647
= 9499 21280
= 9494 1
* 64 274
spec 21254 274 21255
= 9516 5273
refl 1649
law 21656
subst 21655 59 64 21290 21657
= 1 9516
spec 84 274 21295
subst 21659 1649 21647 21660 21657
subst 21652 1649 21653 21658 21661
subst 21652 21653 21587 21654 21662
refl 21650
law 21664
subst 21651 21647 21587 21663 21665
+ 1 9494
= 9495 21667
refl 21648
law 21669
subst 21668 59 64 21290 21670
subst 21649 21650 21588 21666 21671
spec 9585 1 9586
spec 72 9999 21673
subst 21646 21648 21588 21672 21674
= 19939 70
= 1083 1
* 5623 1
= 9703 1
+ 55 10102
= 9706 1
+ 1 10102
= 9709 8
refl 21682
law 21684
subst 21683 10102 9999 10106 21685
+ 1 9634
= 9706 21687
spec 56 1 4319
refl 21680
law 21690
subst 21688 55 1 21689 21691
subst 21681 21682 10000 21686 21692
spec 10165 1 10166
subst 21679 21680 10000 21693 21694
= 1083 64
refl 19370
law 21697
subst 21696 635 5623 5655 21698
subst 21677 21678 10000 21695 21699
refl 19932
law 21701
subst 21676 19370 10000 21700 21702
subst 21644 21645 21588 21675 21703
subst 21643 19932 21588 21704 20287
subst 21586 21589 21357 21642 21705
refl 21583
law 21707
subst 21585 19933 21357 21706 21708
* 1 19940
= 19941 21710
refl 19934
law 21712
subst 21711 861 9564 19844 21713
subst 21356 21583 21358 21709 21714
subst 21356 21358 20566 21582 21715
refl 19938
law 21717
subst 21355 19934 20566 21716 21718
subst 19945 20929 20575 21353 21719
subst 19945 20575 20570 20928 21720
subst 20571 19938 20570 21721 21718
* 5 20548
* 1 21723
+ 21724 21206
+ 21587 21725
+ 64 21726
* 21727 7776
* 17 20578
* 5 21729
+ 21730 11354
+ 9484 21731
+ 6752 21732
* 21733 5695
= 21734 1
+ 20545 20555
+ 21736 20601
+ 20585 11327
+ 21738 20606
= 21739 1
+ 21738 1
= 21741 20664
spec 20987 20555 20988
spec 21742 20601 21743
subst 21740 20611 20570 20662 21744
* 64 7776
* 21726 7776
+ 21746 21747
* 6752 5695
* 21732 5695
+ 21749 21750
= 21751 1
+ 21736 21747
+ 21738 21750
= 21754 21741
= 21750 1
+ 20547 20558
+ 21757 20676
+ 20587 20577
+ 21759 20681
= 21760 1
+ 21759 1
= 21762 20730
* 112 11328
* 17 21764
+ 21765 5
+ 21766 1
+ 21765 8
= 21767 21768
all 21769
spec 23 20547 4319
spec 21770 20558 21771
spec 21763 20676 21772
subst 21761 20693 20601 20728 21773
* 21587 7776
* 21725 7776
+ 21775 21776
* 9484 5695
* 21731 5695
+ 21778 21779
= 21780 1
+ 21757 21776
+ 21759 21779
= 21783 21762
= 21779 1
+ 20551 20561
+ 21786 20750
+ 20590 20581
+ 21788 20755
= 21789 1
+ 21788 1
= 21791 20798
* 274 20782
* 112 21793
* 17 21794
+ 21795 5
+ 21796 1
+ 21795 8
= 21797 21798
all 21799
spec 23 20551 4319
spec 21800 20561 21801
spec 21792 20750 21802
subst 21790 20774 20676 20796 21803
* 21724 7776
* 21206 7776
+ 21805 21806
* 21730 5695
* 11354 5695
+ 21808 21809
= 21810 1
+ 21786 21806
+ 21788 21809
= 21813 21791
= 21809 1
* 21206 127
+ 21212 21816
+ 21215 11587
= 21818 1
+ 20553 21816
+ 20593 11587
= 21821 20630
= 11587 1
* 1 21496
= 11598 59
= 11597 1
subst 21826 21491 20562 21495 21497
refl 21824
law 21828
subst 21825 21496 20562 21827 21829
spec 21243 127 21244
subst 21823 21824 20563 21830 21831
refl 21820
law 21833
subst 21822 21816 20563 21832 21834
+ 1 11587
= 21818 21836
refl 21817
law 21838
subst 21837 21212 20553 21246 21839
subst 21819 21820 20750 21835 21840
* 11354 128
+ 21215 21241
= 21842 21843
* 11357 8
* 11357 5
+ 21846 11621
= 21845 21847
all 21848
spec 74 21206 4319
spec 21849 112 21850
spec 21844 127 21851
subst 21815 21817 20750 21841 21852
refl 21812
law 21854
subst 21814 21806 20750 21853 21855
+ 1 21809
= 21810 21857
= 21808 1
* 21724 112
* 21724 127
+ 21860 21861
* 21730 127
* 21730 274
+ 21863 21864
= 21865 1
+ 20551 21861
+ 20590 21864
= 21868 20628
= 21864 1
* 21723 127
* 1 21871
* 21729 274
* 5 21873
= 21874 59
= 21873 1
* 20548 127
* 5 21877
* 20578 274
* 17 21879
= 21880 70
= 21879 1
* 274 15816
* 584 11328
= 21884 1
* 20556 584
* 20548 1
* 274 5272
= 21887 21888
spec 21417 274 21418
spec 21889 584 21890
* 21608 584
* 21404 591
= 21893 9518
refl 21892
law 21895
subst 21894 21608 20556 21612 21896
= 1 21893
* 21404 1
* 584 10102
= 21899 21900
spec 11383 127 11384
spec 21901 584 21902
subst 21898 21892 21883 21903 21896
subst 21885 21892 21886 21897 21904
subst 21885 21886 20559 21891 21905
* 274 15573
* 584 11603
= 21908 5272
refl 21907
law 21910
subst 21909 15573 15816 21424 21911
* 20578 1
* 584 9621
= 21913 21914
spec 11383 584 11384
spec 21915 127 21916
subst 21882 21907 21883 21912 21917
subst 21882 21883 20559 21906 21918
refl 21878
law 21920
subst 21881 21877 20559 21919 21921
* 21729 1
* 17 21913
= 21923 21924
spec 9512 20548 9513
spec 21925 127 21926
subst 21876 21878 20560 21922 21927
refl 21872
law 21929
subst 21875 21871 20560 21928 21930
* 21730 1
* 5 21923
= 21932 21933
spec 85 21723 10056
spec 21934 127 21935
subst 21870 21872 20561 21931 21936
refl 21867
law 21938
subst 21869 21861 20561 21937 21939
+ 1 21864
= 21865 21941
= 21863 1
* 21723 112
* 1 21944
* 21729 127
* 5 21946
= 21947 59
= 21946 1
* 20548 112
* 5 21950
* 20578 127
* 17 21952
= 21953 70
= 21952 1
* 274 10146
* 584 21229
= 21957 5272
refl 21956
law 21959
subst 21958 10146 10089 21232 21960
spec 21915 112 21916
subst 21955 21956 21020 21961 21962
subst 21955 21020 20549 21052 21963
refl 21951
law 21965
subst 21954 21950 20549 21964 21966
spec 21925 112 21926
subst 21949 21951 20550 21967 21968
refl 21945
law 21970
subst 21948 21944 20550 21969 21971
spec 21934 112 21935
subst 21943 21945 20551 21972 21973
refl 21862
law 21975
subst 21942 21860 20551 21974 21976
subst 21866 21867 21786 21940 21977
* 21730 128
+ 21863 21932
= 21979 21980
* 112 20782
* 17 21982
* 21983 8
* 21983 5
* 21983 1
+ 21985 21986
= 21984 21987
all 21988
spec 74 21724 4319
spec 21989 112 21990
spec 21981 127 21991
subst 21859 21862 21786 21978 21992
refl 21807
law 21994
subst 21858 21805 21786 21993 21995
subst 21811 21812 21787 21856 21996
* 21731 1
+ 21932 21241
= 21998 21999
+ 21983 5
* 22001 1
+ 21986 59
= 22002 22003
all 22004
spec 80 21724 4319
spec 22005 21206 22006
spec 22000 7776 22007
subst 21785 21807 21787 21997 22008
subst 21785 21787 20676 21804 22009
refl 21782
law 22011
subst 21784 21776 20676 22010 22012
+ 1 21779
= 21780 22014
= 21778 1
* 21587 112
+ 22017 21593
* 9484 127
+ 22019 21595
= 22020 1
+ 20547 21593
+ 20587 21595
= 22023 20621
refl 22022
law 22025
subst 22024 21593 20558 21626 22026
= 22020 21630
= 22019 1
* 1 21115
* 5370 127
* 5 22031
= 22032 59
= 22031 1
subst 22034 21109 20546 21114 21116
refl 22030
law 22036
subst 22033 21115 20546 22035 22037
spec 21623 112 21624
subst 22029 22030 20547 22038 22039
refl 22018
law 22041
subst 22028 22017 20547 22040 22042
subst 22021 22022 21757 22027 22043
* 9484 128
+ 22019 21621
= 22045 22046
* 13195 8
* 13195 5
* 13195 1
+ 22049 22050
= 22048 22051
all 22052
spec 74 21587 4319
spec 22053 112 22054
spec 22047 127 22055
subst 22016 22018 21757 22044 22056
refl 21777
law 22058
subst 22015 21775 21757 22057 22059
subst 21781 21782 21758 22013 22060
* 21732 1
+ 21621 21998
= 22062 22063
+ 13195 5
* 22065 1
+ 22050 59
= 22066 22067
all 22068
spec 80 21587 4319
spec 22069 21725 22070
spec 22064 7776 22071
subst 21756 21777 21758 22061 22072
subst 21756 21758 20601 21774 22073
refl 21753
law 22075
subst 21755 21747 20601 22074 22076
+ 1 21750
= 21751 22078
= 21749 1
+ 21211 21592
+ 21214 11586
= 22082 1
+ 20545 21592
+ 20585 11586
= 22085 20614
refl 22084
law 22087
subst 22086 21592 20555 21632 22088
+ 1 11586
= 22082 22090
refl 22081
law 22092
subst 22091 21211 20545 21256 22093
subst 22083 22084 21736 22089 22094
* 6752 128
+ 21214 21252
= 22096 22097
* 9500 8
* 9500 5
+ 22100 9506
= 22099 22101
all 22102
spec 74 64 4319
spec 22103 112 22104
spec 22098 127 22105
subst 22080 22081 21736 22095 22106
refl 21748
law 22108
subst 22079 21746 21736 22107 22109
subst 21752 21753 21737 22077 22110
* 21733 1
+ 21252 22062
= 22112 22113
spec 21268 21726 21269
spec 22114 7776 22115
subst 21735 21748 21737 22111 22116
subst 21735 21737 20570 21745 22117
* 21727 1002
* 21733 1796
= 22120 22112
refl 22119
law 22122
subst 22121 1002 7776 7788 22123
* 1 1796
= 19930 22125
= 19929 1
* 9488 10000
* 9491 9488
= 22129 1
+ 21588 21725
+ 9485 1
+ 9484 1
+ 6752 22133
= 22132 22134
+ 21264 1
+ 9500 8
= 22136 22137
all 22138
spec 23 64 4319
spec 22139 21587 22140
spec 22135 21725 22141
* 2327 10000
+ 21645 22143
* 9490 9488
+ 9489 22145
= 22146 1
+ 21588 22143
+ 9485 22145
= 22149 22132
= 22145 1
+ 21206 21724
+ 11354 1
+ 1 11354
= 22153 22154
spec 15 21206 4319
spec 22155 21724 22156
* 2327 9999
+ 21075 22158
* 9490 2327
+ 11657 22160
= 22161 1
+ 21206 22158
+ 11354 22160
= 22164 22153
= 22160 1
* 5 21445
* 5 20578
* 17 22168
= 22169 1
* 64 20548
spec 21254 20548 21255
* 59 20548
* 69 20578
* 1 20578
= 22174 22175
refl 22173
law 22177
subst 22176 59 64 21290 22178
= 1 22174
spec 84 20548 21295
subst 22180 22173 22167 22181 22178
subst 22170 22173 22171 22179 22182
subst 22170 22171 21724 22172 22183
* 584 9999
* 5 22185
* 591 2327
* 17 22187
= 22188 70
= 22187 1
* 1 21404
* 5 21406
= 22192 59
refl 22191
law 22194
subst 22193 21404 20548 21409 22195
* 5273 274
spec 21462 274 21463
* 5272 274
* 11379 584
= 22200 5273
refl 22199
law 22202
subst 22201 5272 5273 21301 22203
= 1 22200
spec 11382 274 21473
subst 22205 22199 22185 22206 22203
subst 22190 22199 22197 22204 22207
subst 22190 22197 22191 22198 22208
subst 22190 22191 21445 22196 22209
refl 22186
law 22211
subst 22189 22185 21445 22210 22212
spec 9631 9999 9632
subst 22166 22186 22167 22213 22214
subst 22166 22167 21724 22184 22215
refl 22163
law 22217
subst 22165 22158 21724 22216 22218
+ 1 22160
= 22161 22220
refl 22159
law 22222
subst 22221 21075 21206 21307 22223
subst 22162 22163 22152 22219 22224
* 9490 8
+ 11657 9629
= 22226 22227
* 11356 8
* 11356 5
+ 22230 11612
= 22229 22231
all 22232
spec 74 2327 4319
spec 22233 1 22234
spec 22228 9999 22235
subst 22151 22159 22152 22225 22236
subst 22151 22152 21725 22157 22237
refl 22148
law 22239
subst 22150 22143 21725 22238 22240
+ 1 22145
= 22146 22242
refl 22144
law 22244
subst 22243 21645 21588 21675 22245
subst 22147 22148 22131 22241 22246
spec 21319 10000 21325
subst 22130 22144 22131 22247 22248
subst 22130 22131 21727 22142 22249
* 9488 19370
* 9491 1083
= 22252 21317
refl 22251
law 22254
subst 22253 19370 10000 21700 22255
* 1 1083
= 19929 22257
refl 19371
law 22259
subst 22258 1083 9488 21334 22260
subst 22127 22251 22128 22256 22261
subst 22127 22128 21727 22250 22262
refl 19372
law 22264
subst 22126 19371 21727 22263 22265
subst 19931 22119 21728 22124 22266
subst 19931 21728 20570 22118 22267
subst 19931 20570 19938 21722 22268
subst 19931 19938 11321 20544 22269
mp 19373 19928 22270
mp 19369 4319 22271
intro 22272
gen 22273
mp 11190 11191 22274
intro 22275
dne 22276
mp 19338 4319 22277
intro 22278
gen 22279
mp 11190 11191 22280
intro 22281
dne 22282
mp 19307 4319 22283
intro 22284
gen 22285
mp 11190 11191 22286
intro 22287
dne 22288
intro 22289
intro 22290
intro 22291
gen 22292
gen 22293
gen 22294
gen 22295
gen 22296
mp 1834 19282 22297
intro 22298
mp 1321 4319 4319
intro 22300
intro 22301
mp 1323 4319 22302
intro 22303
dne 22304
spec 1216 112 4319
mp 1144 22306 4319
intro 22307
mp 1218 22305 22308
= 18937 112
= 18938 127
* 14351 591
= 22312 274
* 21608 762
= 22314 584
* 21404 795
= 22316 1
= 1 591
= 5553 1232
imp 22319 89
all 22320
imp 22321 89
+ 1237 795
= 17 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22322 22328
imp 22329 89
imp 22330 89
imp 1228 22331
imp 22332 89
imp 22333 89
imp 254 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
= 6291 5126
imp 22343 89
all 22344
imp 22345 89
+ 5131 1004
= 17 22347
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
imp 22346 22352
imp 22353 89
imp 22354 89
imp 5124 22355
imp 22356 89
imp 22357 89
imp 254 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
= 737 5126
imp 22367 89
all 22368
imp 22369 89
+ 5131 112
= 17 22371
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
imp 22370 22376
imp 22377 89
imp 22378 89
imp 5124 22379
imp 22380 89
imp 22381 89
imp 254 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
= 591 1
imp 22390 22391
imp 22366 22392
= 737 5835
imp 22394 89
all 22395
imp 22396 89
+ 5840 112
= 17 22398
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
imp 22397 22403
imp 22404 89
imp 22405 89
imp 5832 22406
imp 22407 89
imp 22408 89
imp 254 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 104
imp 5860 22418
all 22419
spec 1551 1004 4319
spec 22420 584 22421
spec 22393 17 22422
mp 22342 22423 4319
mp 1257 22424 4319
refl 584
law 22426
subst 22318 584 17 22425 22427
* 9999 795
= 22429 112
= 1 584
= 5536 1269
imp 22432 89
all 22433
imp 22434 89
+ 1274 762
= 17 22436
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
imp 22435 22441
imp 22442 89
imp 22443 89
imp 1265 22444
imp 22445 89
imp 22446 89
imp 254 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
= 737 1232
imp 22456 89
all 22457
imp 22458 89
+ 1237 112
= 17 22460
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 22459 22465
imp 22466 89
imp 22467 89
imp 1228 22468
imp 22469 89
imp 22470 89
imp 254 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
= 584 1
imp 22479 22480
imp 22342 22481
imp 22390 104
imp 5151 22483
all 22484
spec 1551 795 4319
spec 22485 274 22486
spec 22482 5 22487
mp 22455 22488 4319
mp 1294 22489 4319
refl 274
law 22491
subst 22431 274 5 22490 22492
* 70 795
= 22494 112
= 1 274
= 1207 1623
imp 22497 89
all 22498
imp 22499 89
+ 1628 591
= 17 22501
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 22500 22506
imp 22507 89
imp 22508 89
imp 1620 22509
imp 22510 89
imp 22511 89
imp 254 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 22517 89
all 22518
imp 22519 89
= 5536 1588
imp 22521 89
all 22522
imp 22523 89
+ 1593 762
= 17 22525
imp 22526 89
all 22527
imp 22528 89
imp 22529 89
imp 22524 22530
imp 22531 89
imp 22532 89
imp 1585 22533
imp 22534 89
imp 22535 89
imp 254 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 12706 9028
imp 22544 22545
imp 12650 104
imp 1294 22547
all 22548
spec 1551 591 4319
spec 22549 127 22550
spec 22546 1 22551
mp 22520 22552 4319
= 634 4978
imp 22554 89
all 22555
imp 22556 89
+ 4983 127
= 17 22558
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 22557 22563
imp 22564 89
imp 22565 89
imp 10672 22566
imp 22567 89
imp 22568 89
imp 254 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
+ 795 591
= 1219 22578
= 4374 11549
= 127 762
imp 22580 22581
= 7785 13
= 274 5
imp 22583 22584
all 22585
spec 46 112 4319
spec 22586 591 22587
spec 22582 795 22588
= 14102 1
+ 1004 762
= 1 22591
refl 22578
law 22593
subst 22592 22578 1004 4319 22594
subst 22590 1004 22578 22595 4319
mp 22579 22589 22596
subst 22577 112 591 22597 4319
mp 11244 22553 22598
refl 127
law 22600
subst 22496 127 1 22599 22601
subst 22495 1 127 22602 4319
subst 22430 5 274 22493 22603
subst 22317 17 584 22428 22604
intro 22605
mp 1296 4319 4319
intro 22607
intro 22608
mp 1298 4319 22609
intro 22610
dne 22611
mp 1296 22606 22612
intro 22613
mp 1109 4319 4319
intro 22615
intro 22616
mp 1298 4319 22617
intro 22618
dne 22619
mp 1109 22614 22620
intro 22621
mp 1299 4319 4319
intro 22623
intro 22624
mp 1301 4319 22625
intro 22626
dne 22627
mp 1299 22622 22628
intro 22629
mp 1294 4319 4319
intro 22631
intro 22632
mp 1301 4319 22633
intro 22634
dne 22635
mp 1294 22630 22636
intro 22637
mp 1302 4319 4319
intro 22639
intro 22640
mp 1304 4319 22641
intro 22642
dne 22643
mp 1302 22638 22644
intro 22645
mp 1257 4319 4319
intro 22647
intro 22648
mp 1304 4319 22649
intro 22650
dne 22651
mp 1257 22646 22652
intro 22653
mp 1305 4319 4319
intro 22655
intro 22656
mp 1307 4319 22657
intro 22658
dne 22659
mp 1305 22654 22660
intro 22661
mp 1220 4319 4319
intro 22663
intro 22664
mp 1307 4319 22665
intro 22666
dne 22667
mp 1220 22662 22668
intro 22669
mp 1308 22670 4319
mp 22315 4319 22671
intro 22672
gen 22673
mp 1310 4319 22674
intro 22675
dne 22676
mp 22313 4319 22677
intro 22678
gen 22679
mp 1313 4319 22680
intro 22681
dne 22682
mp 22311 4319 22683
intro 22684
gen 22685
mp 1316 4319 22686
intro 22687
dne 22688
mp 22310 4319 22689
intro 22690
gen 22691
mp 1319 22309 22692
intro 22693
dne 22694
intro 22695
intro 22696
intro 22697
intro 22698
intro 22699
gen 22700
gen 22701
gen 22702
gen 22703
gen 22704
gen 22705
gen 22706
mp 1564 22299 22707
intro 22708
imp 19221 104
imp 4520 22710
all 22711
all 22712
imp 1551 22713
all 22714
imp 1451 104
imp 1392 22716
all 22717
all 22718
ind 1551
spec 1453 5 4319
mp 1392 22721 4319
subst 6509 51 1 19205 22722
intro 22723
intro 22724
gen 22725
gen 22726
mp 22719 22720 22727
= 17 378
imp 22729 89
imp 1109 22730
imp 22731 89
imp 22732 89
all 22733
imp 4697 15869
imp 22735 89
imp 22736 89
imp 254 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
= 5 643
imp 22746 89
imp 11273 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
imp 22745 22752
spec 1522 17 4319
spec 22753 5 22754
mp 4520 22755 4319
= 17 643
imp 22757 89
imp 11273 22758
imp 22759 89
imp 22760 89
all 22761
imp 3431 15906
imp 22763 89
imp 22764 89
imp 254 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
= 5 19370
imp 22774 89
imp 11188 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
imp 22773 22780
spec 1522 112 4319
spec 22781 5 22782
mp 4725 22783 4319
= 9029 1
mp 22757 4319 4319
intro 22786
intro 22787
mp 22759 4319 22788
intro 22789
dne 22790
subst 6061 17 643 22791 6427
= 9029 19370
imp 11188 6509
imp 1040 22794
imp 10722 104
imp 1930 22796
all 22797
spec 22798 5 4319
spec 22795 1 22799
= 112 640
imp 22801 89
imp 1075 22802
intro 14031
intro 22804
mp 22803 4319 22805
intro 22806
dne 22807
mp 1075 22800 22808
mp 11273 4319 4319
intro 22810
intro 22811
mp 22759 4319 22812
intro 22813
dne 22814
mp 11273 22809 22815
refl 640
law 22817
subst 22793 5 1 22816 22818
subst 22785 643 17 22792 22819
mp 22801 4319 4319
intro 22821
intro 22822
mp 22803 4319 22823
intro 22824
dne 22825
subst 5270 640 17 22820 22826
mp 16143 4319 22827
intro 22828
gen 22829
mp 22762 22784 22830
intro 22831
dne 22832
mp 37 4319 22833
intro 22834
gen 22835
mp 22734 22756 22836
intro 22837
dne 22838
intro 22839
intro 22840
gen 22841
gen 22842
intro 22843
gen 22844
mp 22715 22728 22845
mp 1552 22709 22846
intro 22847
imp 22734 89
= 112 643
imp 22850 89
imp 11273 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
= 127 19370
imp 22857 89
imp 11188 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
spec 22861 1 4319
= 584 916
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
imp 915 22869
imp 22870 89
imp 16280 22871
imp 1079 22872
all 22873
all 22874
imp 22875 16304
imp 22876 89
imp 22877 89
imp 16273 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
spec 11271 17 4319
= 911 16329
imp 22885 89
all 22886
imp 22887 89
+ 16334 909
= 274 22889
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
imp 22888 22894
imp 22895 89
imp 819 22896
imp 1482 22897
all 22898
all 22899
imp 22900 16243
imp 22901 89
imp 22902 89
imp 16327 22903
imp 22904 89
spec 22881 5 4319
+ 4978 1
= 22907 16368
imp 22908 89
all 22909
imp 22910 89
+ 16373 3037
= 584 22912
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
imp 22911 22917
imp 22918 89
imp 16366 22919
imp 7654 22920
= 911 16385
imp 22922 89
all 22923
imp 22924 89
+ 16390 909
= 591 22926
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
imp 22925 22931
imp 22932 89
imp 600 22933
imp 3428 22934
all 22935
spec 22936 5 4319
spec 22921 1 22937
mp 2433 22938 16422
mp 819 22939 4319
intro 22940
intro 22941
gen 22942
gen 22943
mp 22900 4319 22944
mp 16242 22945 4319
intro 22946
mp 22902 16353 22947
intro 22948
mp 22905 22906 22949
intro 22950
mp 22883 22884 22951
intro 22952
mp 11273 4319 22953
+ 1487 1
= 22955 16440
imp 22956 89
all 22957
imp 22958 89
+ 16445 1486
= 112 22960
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
imp 22959 22965
imp 22966 89
spec 16494 643 16563
mp 16465 22968 4319
+ 1084 1
= 22970 16467
imp 22971 89
all 22972
imp 22973 89
+ 16472 1083
= 127 22975
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
imp 22974 22980
imp 22981 89
imp 16587 22982
imp 16573 22983
imp 2433 22897
all 22985
spec 22986 127 4319
spec 22984 1 22987
mp 16569 22988 16606
mp 16242 22989 4319
mp 22967 22969 22990
mp 22850 22954 22991
intro 22992
mp 22853 22864 22993
intro 22994
mp 22863 4319 22995
intro 22996
gen 22997
mp 16244 16258 22998
intro 22999
dne 23000
intro 23001
mp 1468 4319 16623
intro 23003
dne 23004
mp 1466 23002 23005
intro 23006
mp 955 4319 4319
intro 23008
intro 23009
mp 1468 4319 23010
intro 23011
dne 23012
mp 955 23007 23013
intro 23014
mp 1469 4319 4319
intro 23016
intro 23017
mp 1471 4319 23018
intro 23019
dne 23020
mp 1469 23015 23021
intro 23022
mp 1471 4319 16647
intro 23024
dne 23025
mp 254 23023 23026
intro 23027
mp 1472 23028 4319
mp 22856 4319 23029
intro 23030
gen 23031
mp 1474 4319 23032
intro 23033
dne 23034
mp 22849 4319 23035
intro 23036
gen 23037
mp 1477 4319 23038
intro 23039
dne 23040
intro 23041
gen 23042
gen 23043
mp 1523 22848 23044
intro 23045
mp 1441 4319 16757
intro 23047
dne 23048
mp 1439 16754 23049
intro 23050
mp 927 4319 4319
intro 23052
intro 23053
mp 1441 4319 23054
intro 23055
dne 23056
mp 927 23051 23057
intro 23058
mp 1442 4319 4319
intro 23060
intro 23061
mp 1444 4319 23062
intro 23063
dne 23064
mp 1442 23059 23065
intro 23066
mp 1444 4319 16647
intro 23068
dne 23069
mp 254 23067 23070
intro 23071
mp 1445 23072 4319
mp 16672 4319 23073
intro 23074
gen 23075
mp 1447 4319 23076
intro 23077
dne 23078
mp 13699 4319 23079
intro 23080
gen 23081
mp 1450 4319 23082
intro 23083
dne 23084
intro 23085
gen 23086
mp 1454 23046 23087
intro 23088
imp 204 89
spec 631 1 4319
spec 630 5 23091
mp 23090 23092 4319
mp 186 4319 23093
intro 23094
dne 23095
intro 23096
gen 23097
gen 23098
mp 1427 23089 23099
intro 23100
* 55 51
= 23102 1
+ 0 5
= 23104 5
= 5710 17
= 23102 5
imp 13703 1341
imp 1180 1401
imp 23109 89
imp 23110 89
imp 13709 23111
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 13708 23125
imp 23126 89
imp 23108 23127
imp 23128 89
imp 23107 23129
imp 1512 23130
imp 938 23131
imp 1547 23132
imp 23106 23133
= 1343 112
imp 2576 1341
imp 1906 1401
imp 23137 89
imp 23138 89
imp 2582 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
imp 2581 23153
imp 23154 89
imp 23136 23155
imp 23156 89
imp 1394 23157
imp 1109 23158
imp 1392 23159
imp 16869 23160
imp 23135 23161
all 23162
+ 0 127
= 23164 127
imp 14963 1341
imp 1613 1401
imp 23167 89
imp 23168 89
imp 14969 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 14968 23183
imp 23184 89
imp 23166 23185
imp 23186 89
imp 1394 23187
imp 11273 23188
imp 1392 23189
imp 1368 23190
imp 23165 23191
all 23192
all 23193
imp 15009 1341
imp 3364 1401
imp 23196 89
imp 23197 89
imp 15015 23198
imp 23199 89
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
imp 15014 23212
imp 23213 89
imp 23195 23214
imp 23215 89
imp 1394 23216
imp 1109 23217
imp 1392 23218
imp 1040 23219
imp 14938 23220
all 23221
all 23222
all 23223
imp 15055 1212
imp 1392 1300
imp 23226 89
imp 23227 89
imp 1257 23228
imp 23229 89
imp 23230 89
imp 15061 23231
imp 23232 89
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 15060 23245
imp 23246 89
imp 23225 23247
imp 23248 89
imp 1206 23249
imp 1109 23250
imp 1392 23251
imp 1180 23252
imp 13709 23253
all 23254
all 23255
all 23256
all 23257
spec 18884 0 18885
spec 23258 51 23259
spec 23224 5 23260
spec 23194 1 23261
spec 23163 51 23262
spec 23134 1 23263
spec 3 5 4319
mp 23105 23264 23265
mp 952 23266 4319
mp 938 23267 4319
mp 952 23268 4319
* 240 51
= 23270 1
= 23270 52
refl 23102
law 23273
subst 23272 55 1 21689 23274
subst 23271 52 1 10007 23275
mp 23103 23269 23276
mp 14959 4319 23277
intro 23278
gen 23279
mp 987 16802 23280
intro 23281
dne 23282
gen 23283
mp 1423 23101 23284
intro 23285
spec 181 584 4319
imp 2760 5609
imp 8502 23288
= 5553 17
imp 23290 89
all 23291
imp 23292 89
imp 108 6185
imp 23293 23294
all 23295
spec 125 861 4319
spec 23296 274 23297
spec 23289 584 23298
mp 1211 23299 4319
mp 1218 23300 22308
mp 18813 23287 23301
intro 23302
dne 23303
intro 23304
mp 1213 4319 23305
+ 762 584
= 23307 795
imp 10722 14392
imp 23309 89
imp 23310 89
imp 2278 23311
imp 23312 89
imp 23313 89
imp 3364 23314
imp 23315 89
imp 23316 89
imp 23308 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
all 23326
imp 23327 89
spec 1318 112 4319
+ 591 274
= 23330 762
= 1207 1588
imp 23332 89
all 23333
imp 23334 89
+ 1593 591
= 17 23336
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
imp 23335 23341
imp 23342 89
imp 23343 89
imp 1585 23344
imp 23345 89
imp 23346 89
imp 254 23347
imp 23348 89
imp 23349 89
all 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 20169 89
imp 11188 23356
imp 23357 89
imp 23358 89
imp 1648 23359
imp 23360 89
imp 23361 89
imp 23355 23362
imp 23363 89
imp 23364 89
imp 23331 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
spec 23326 17 4319
= 15472 591
= 3330 1623
imp 23376 89
all 23377
imp 23378 89
+ 1628 584
= 17 23380
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
imp 23379 23385
imp 23386 89
imp 23387 89
imp 1620 23388
imp 23389 89
imp 23390 89
imp 254 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 20162 89
imp 11273 23400
imp 23401 89
imp 23402 89
imp 1180 23403
imp 23404 89
imp 23405 89
imp 23399 23406
imp 23407 89
imp 23408 89
imp 23375 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
spec 23371 5 4319
spec 23412 1 4319
mp 1144 4319 4319
mp 1180 4319 4319
mp 1206 22615 4319
intro 23419
mp 1727 14529 23420
intro 23421
mp 1844 23418 23422
intro 23423
mp 1847 23417 23424
intro 23425
mp 1850 23416 23426
intro 23427
mp 23414 23415 23428
intro 23429
mp 23373 23374 23430
intro 23431
mp 23328 23329 23432
intro 23433
intro 23434
mp 1321 23306 23435
intro 23436
intro 23437
intro 23438
intro 23439
intro 23440
intro 23441
gen 23442
gen 23443
gen 23444
gen 23445
gen 23446
gen 23447
gen 23448
mp 1336 23286 23449
intro 23450
intro 17170
mp 1001 4319 23452
spec 181 5 4319
imp 108 4056
imp 1841 23455
spec 16416 1 16417
spec 23456 5 23457
mp 186 23458 4319
mp 204 23459 4319
mp 18666 23454 23460
intro 23461
dne 23462
intro 23463
mp 1136 23453 23464
intro 23465
intro 23466
gen 23467
gen 23468
mp 1142 23451 23469
intro 23470
imp 362 354
spec 206 5 4319
spec 23472 1 23473
mp 200 23474 4319
imp 8797 89
spec 8796 1 4319
intro 4319
mp 990 4319 23478
mp 117 4319 4319
intro 23480
dne 23481
intro 23482
mp 991 23479 23483
intro 23484
mp 994 23477 23485
intro 23486
mp 23476 4319 23487
intro 23488
gen 23489
mp 203 23475 23490
intro 23491
dne 23492
mp 997 4319 23493
intro 23494
= 6781 5
imp 204 23496
imp 108 1000
imp 23498 89
imp 23497 23499
imp 23500 89
spec 995 0 4319
= 6783 1
spec 214 1 4319
spec 213 5 23504
mp 204 23505 4319
mp 108 23506 4319
subst 23503 1 5 23507 6787
intro 23508
mp 23497 4319 23509
mp 23498 23510 23452
intro 23511
mp 23501 23502 23512
intro 23513
mp 997 4319 23514
intro 23515
mp 200 23495 23516
intro 23517
dne 23518
gen 23519
gen 23520
mp 999 23471 23521
intro 23522
imp 1478 89
all 23524
imp 23525 89
imp 988 23526
all 23527
imp 1451 89
all 23529
imp 23530 89
ind 988
spec 23529 51 4319
mp 938 23533 4319
intro 23534
mp 23531 23532 23535
imp 19221 89
all 23537
imp 23538 89
spec 23537 58 4319
s 11192
+ 23541 1
= 23542 2438
imp 23543 89
all 23544
imp 23545 89
+ 2443 11192
= 17 23547
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 23546 23552
imp 23553 89
imp 23554 89
imp 4509 23555
imp 23556 89
imp 23557 89
imp 254 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
imp 1512 23566
spec 984 5 4319
spec 23567 1 23568
mp 952 23569 4319
mp 982 23540 23570
intro 23571
mp 23539 4319 23572
intro 23573
gen 23574
mp 987 4319 23575
intro 23576
dne 23577
intro 23578
gen 23579
mp 23528 23536 23580
mp 989 23523 23581
intro 23582
* 635 127
s 23584
+ 23585 1
= 23586 2438
imp 23587 89
all 23588
imp 23589 89
+ 2443 23584
= 17 23591
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 23590 23596
imp 23597 89
imp 23598 89
imp 4509 23599
imp 23600 89
imp 23601 89
imp 254 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
* 861 274
s 23611
+ 23612 1
= 23613 4700
imp 23614 89
all 23615
imp 23616 89
+ 4705 23611
= 17 23618
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
imp 23617 23623
imp 23624 89
imp 23625 89
imp 4697 23626
imp 23627 89
imp 23628 89
imp 254 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
= 7 453
imp 23638 89
all 23639
imp 23640 89
* 1 453
+ 23642 5
= 584 23643
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
imp 23641 23648
imp 23649 89
imp 23650 273
imp 4694 23651
all 23652
all 23653
imp 23654 89
imp 23625 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
all 23661
imp 600 273
imp 3428 23663
all 23664
all 23665
imp 23666 89
imp 15905 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
* 373 17
= 795 764
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
imp 761 23681
imp 23682 89
imp 23683 273
imp 755 23684
all 23685
all 23686
imp 23687 89
imp 751 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
all 23696
all 23697
spec 787 5 4319
spec 23698 1 23699
spec 785 373 23700
spec 23675 23676 23701
* 1048 584
s 23703
+ 23704 1
= 23705 3434
imp 23706 89
all 23707
imp 23708 89
+ 3439 23703
= 17 23710
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 23709 23715
imp 23716 89
imp 23717 89
imp 3431 23718
imp 23719 89
imp 23720 89
imp 254 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
* 1013 591
s 23730
+ 23731 1
= 23732 5344
imp 23733 89
all 23734
imp 23735 89
+ 5349 23730
= 17 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23736 23742
imp 23743 89
imp 23744 89
imp 7448 23745
imp 23746 89
imp 23747 89
imp 254 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
= 112 247
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 245 23761
imp 23762 89
= 274 916
imp 23764 89
all 23765
imp 23766 89
imp 23767 89
imp 915 23768
imp 23769 89
imp 16251 23770
imp 3428 23771
all 23772
all 23773
= 112 23710
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23709 23779
imp 23780 89
imp 23781 89
imp 23774 23782
imp 23783 89
imp 23784 89
imp 23763 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
spec 23754 5 4319
spec 23788 1 4319
= 239 16699
imp 23793 89
all 23794
imp 23795 89
+ 16704 51
= 127 23797
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
imp 23796 23802
imp 23803 89
= 231 861
imp 23805 89
all 23806
imp 23807 89
= 231 1048
imp 23809 89
all 23810
imp 23811 89
* 51 127
s 23813
= 7 23814
imp 23815 89
all 23816
imp 23817 89
* 1 23814
+ 23819 5
= 274 23820
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
imp 23818 23825
imp 23826 89
imp 23827 16696
imp 23812 23828
spec 23653 0 4319
spec 23829 51 23830
spec 314 274 4319
mp 23808 23831 23832
mp 23804 23833 4319
mp 254 4319 23834
= 5 591
imp 23836 89
* 278 274
s 23838
= 911 23839
imp 23840 89
all 23841
imp 23842 89
* 1 23839
+ 23844 909
= 584 23845
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 23843 23850
imp 23851 89
= 17808 1013
imp 23853 89
all 23854
imp 23855 89
= 17016 1153
imp 23857 89
all 23858
imp 23859 89
* 4612 584
s 23861
= 7 23862
imp 23863 89
all 23864
imp 23865 89
* 1 23862
+ 23867 5
= 591 23868
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 23866 23873
imp 23874 89
* 4612 127
s 23876
= 7 23877
imp 23878 89
all 23879
imp 23880 89
* 1 23877
+ 23882 5
= 274 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23881 23888
imp 23889 89
imp 23875 23890
imp 23860 23891
imp 771 23650
imp 5338 23893
all 23894
spec 23895 6 4319
spec 23892 58 23896
= 17016 6
imp 23898 89
all 23899
imp 23900 89
imp 4056 23901
spec 175 6 4319
spec 23902 591 23903
mp 1079 23904 4319
mp 23856 23897 23905
= 737 795
imp 23907 89
all 23908
imp 23909 89
* 373 584
s 23911
= 7 23912
imp 23913 89
all 23914
imp 23915 89
* 1 23912
+ 23917 5
= 591 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
= 22907 23862
imp 23926 89
all 23927
imp 23928 89
+ 23867 3037
= 591 23930
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 23929 23935
imp 23936 89
imp 23925 23937
imp 23910 23938
* 278 591
s 23940
= 911 23941
imp 23942 89
all 23943
imp 23944 89
* 1 23941
+ 23946 909
= 762 23947
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 23945 23952
imp 23953 89
imp 771 23954
imp 1008 23955
all 23956
spec 23957 5 4319
spec 23939 1 23958
mp 1079 23959 4319
all 23895
imp 2027 805
all 23962
all 23963
= 737 1153
imp 23965 89
all 23966
imp 23967 89
imp 696 23925
imp 23968 23969
imp 23964 23970
* 168 795
s 23972
= 7 23973
imp 23974 89
all 23975
imp 23976 89
* 1 23973
+ 23978 5
= 1004 23979
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
imp 23977 23984
imp 23985 89
imp 23986 771
imp 1693 23987
all 23988
all 23989
imp 23650 771
imp 5338 23991
imp 23990 23992
all 23993
* 168 1004
s 23995
= 7 23996
imp 23997 89
all 23998
imp 23999 89
* 1 23996
+ 24001 5
= 1145 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24000 24007
imp 24008 89
imp 24009 804
imp 583 24010
all 24011
all 24012
imp 600 804
imp 812 24014
imp 24013 24015
all 24016
all 24017
* 168 1145
s 24019
= 7 24020
imp 24021 89
all 24022
imp 24023 89
* 1 24020
+ 24025 5
= 1266 24026
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
imp 24024 24031
imp 24032 89
= 1004 593
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 590 24038
imp 24039 89
imp 24033 24040
imp 583 24041
all 24042
all 24043
= 762 715
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
imp 713 24049
imp 24050 89
imp 24051 23986
imp 812 24052
imp 24044 24053
all 24054
all 24055
all 24056
* 168 1266
s 24058
= 7 24059
imp 24060 89
all 24061
imp 24062 89
* 1 24059
+ 24064 5
= 1229 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24063 24070
imp 24071 89
imp 24072 600
imp 583 24073
all 24074
all 24075
imp 819 24009
imp 812 24077
imp 24076 24078
all 24079
all 24080
all 24081
all 24082
= 1258 797
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 794 24088
imp 24089 89
imp 24090 600
imp 583 24091
all 24092
all 24093
= 1266 593
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 590 24099
imp 24100 89
imp 819 24101
imp 812 24102
imp 24094 24103
all 24104
all 24105
all 24106
all 24107
all 24108
spec 828 274 4319
spec 24109 127 24110
spec 24083 112 24111
spec 24057 17 24112
spec 24018 1048 24113
spec 23994 5 24114
spec 23971 1 24115
mp 23961 24116 4319
mp 4694 24117 4319
mp 273 24118 4319
mp 23650 23960 24119
mp 23852 23906 24120
intro 24121
= 25 762
imp 24123 89
all 24124
imp 24125 89
imp 6509 89
imp 24127 4056
imp 121 24128
spec 210 5 4319
spec 24129 591 24130
= 737 6
imp 24132 89
all 24133
imp 24134 89
imp 24135 121
spec 342 5 4319
spec 24136 591 24137
mp 4694 24138 4319
mp 24126 24131 24139
mp 23837 24140 4319
mp 1079 24122 24141
mp 923 4319 24142
intro 24143
s 6738
+ 24145 1
s 6
* 24147 127
s 24148
= 24146 24149
imp 24150 89
all 24151
imp 24152 89
* 1 24149
+ 24154 6738
= 274 24155
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
imp 24153 24160
imp 24161 89
subst 13539 5 591 4319 13578
+ 1155 1
* 2031 127
s 24165
= 24164 24166
imp 24167 89
all 24168
imp 24169 89
* 1 24166
+ 24171 1154
= 274 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 24170 24177
imp 24178 89
= 7 19374
imp 24180 89
all 24181
imp 24182 89
* 1 19374
+ 24184 5
= 127 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24183 24190
imp 24191 89
= 1207 19374
imp 24193 89
all 24194
imp 24195 89
+ 24184 591
= 127 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 24196 24202
imp 24203 89
= 5536 19400
imp 24205 89
all 24206
imp 24207 89
* 1 19400
+ 24209 762
= 274 24210
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 24208 24215
imp 24216 89
= 7 19400
imp 24218 89
all 24219
imp 24220 89
+ 24209 5
= 274 24222
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
imp 24221 24227
imp 24228 89
imp 24229 22391
imp 24217 24230
= 169 11745
imp 24232 89
all 24233
imp 24234 89
* 1 11745
+ 24236 17
= 584 24237
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
imp 24235 24242
imp 24243 89
= 7 11745
imp 24245 89
all 24246
imp 24247 89
+ 24236 5
= 584 24249
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 24248 24254
imp 24255 89
imp 24256 104
imp 24244 24257
all 24258
= 169 23912
imp 24260 89
all 24261
imp 24262 89
+ 23917 17
= 591 24264
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 24263 24269
imp 24270 89
imp 23925 104
imp 24271 24272
all 24273
all 24274
= 762 534
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
imp 532 24280
imp 24281 89
= 762 689
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 688 24287
imp 24288 89
imp 24289 104
imp 24282 24290
all 24291
all 24292
all 24293
spec 702 112 4319
spec 24294 17 24295
spec 24275 591 24296
spec 24259 584 24297
spec 24231 1 24298
= 1207 10181
imp 24300 89
all 24301
imp 24302 89
* 1 10181
+ 24304 591
= 584 24305
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 24303 24310
imp 24311 89
= 5536 1013
imp 24313 89
all 24314
imp 24315 89
= 5553 1153
imp 24317 89
all 24318
imp 24319 89
= 7 10290
imp 24321 89
all 24322
imp 24323 89
* 1 10290
+ 24325 5
= 591 24326
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
imp 24324 24331
imp 24332 89
imp 24333 24229
imp 24320 24334
spec 23895 591 4319
spec 24335 584 24336
spec 92 1048 4319
mp 24316 24337 24338
mp 24312 24339 4319
mp 24204 24299 24340
= 169 497
imp 24342 89
all 24343
imp 24344 89
* 1 497
+ 24346 17
= 274 24347
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
imp 24345 24352
imp 24353 89
subst 24354 5 591 4319 4319
mp 24192 24341 24355
subst 24179 584 1 24356 4319
subst 24162 591 5 24163 24357
mp 923 4319 24358
intro 24359
mp 23837 24144 24360
intro 24361
dne 24362
intro 24363
intro 24364
gen 24365
gen 24366
mp 4697 4319 24367
mp 23625 24368 4319
intro 24369
mp 23628 23835 24370
intro 24371
mp 23631 23792 24372
intro 24373
mp 23790 23791 24374
intro 24375
intro 24376
mp 23654 4319 4319
intro 24378
intro 24379
mp 23656 4319 24380
intro 24381
dne 24382
mp 23654 24377 24383
intro 24384
mp 23625 4319 4319
intro 24386
intro 24387
mp 23656 4319 24388
intro 24389
dne 24390
mp 23625 24385 24391
intro 24392
mp 23657 24393 4319
mp 23756 4319 24394
intro 24395
gen 24396
mp 23659 4319 24397
intro 24398
dne 24399
mp 23729 4319 24400
intro 24401
gen 24402
mp 23662 23702 24403
intro 24404
dne 24405
intro 24406
mp 751 4319 4319
intro 24408
intro 24409
mp 942 4319 24410
intro 24411
dne 24412
mp 751 24407 24413
intro 24414
mp 941 4319 4319
intro 24416
intro 24417
mp 942 4319 24418
intro 24419
dne 24420
mp 941 24415 24421
intro 24422
mp 943 4319 4319
intro 24424
intro 24425
mp 945 4319 24426
intro 24427
dne 24428
mp 943 24423 24429
intro 24430
mp 945 4319 16647
intro 24432
dne 24433
mp 254 24431 24434
intro 24435
mp 946 24436 4319
mp 23637 4319 24437
intro 24438
gen 24439
mp 948 4319 24440
intro 24441
dne 24442
mp 23610 4319 24443
intro 24444
gen 24445
mp 951 4319 24446
intro 24447
dne 24448
intro 24449
gen 24450
gen 24451
mp 985 23583 24452
intro 24453
= 51 247
imp 24455 89
all 24456
imp 24457 89
imp 24458 89
imp 245 24459
imp 24460 89
= 51 266
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
imp 264 24466
imp 24467 89
= 51 916
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 915 24473
imp 24474 89
imp 24468 24475
imp 258 24476
all 24477
all 24478
imp 24461 89
imp 24479 24480
imp 24481 89
imp 24482 89
imp 24461 24483
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
spec 936 51 4319
s 14931
= 239 24490
imp 24491 89
all 24492
imp 24493 89
* 1 24490
+ 24495 51
= 51 24496
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
imp 24494 24501
imp 24502 89
* 168 51
s 24504
= 7 24505
imp 24506 89
all 24507
imp 24508 89
* 1 24505
+ 24510 5
= 51 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24509 24516
imp 24517 89
* 278 51
s 24519
= 911 24520
imp 24521 89
all 24522
imp 24523 89
* 1 24520
+ 24525 909
= 51 24526
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
imp 24524 24531
imp 24532 89
imp 24518 24533
imp 258 24534
all 24535
all 24536
imp 24503 89
imp 24537 24538
imp 24539 89
imp 24540 89
imp 24503 24541
imp 24542 89
spec 24486 51 4319
+ 238 0
= 24545 24490
spec 24492 0 4319
= 24545 1
= 1 24490
= 24490 1
= 24490 193
refl 24490
law 24552
subst 24551 14931 51 14932 24553
subst 24550 238 4410 4451 24554
subst 24549 24490 4410 24555 24553
+ 4410 0
add0 4410
law 24558
= 24545 6781
refl 24545
law 24561
subst 24560 238 4410 4451 24562
subst 24548 24557 4410 24559 24563
subst 24548 4410 24490 24556 24564
mp 24546 24547 24565
intro 24566
mp 24494 4319 24567
* 0 24490
+ 24569 51
= 51 24570
spec 24498 0 4319
= 1 24570
= 24570 1
+ 0 51
spec 3 51 4319
= 24570 6726
= 24569 1
* 0 4410
spec 49 4410 4319
= 24569 48
refl 24569
law 24582
subst 24581 24490 4410 24555 24583
subst 24578 24579 0 24580 24584
refl 24570
law 24586
subst 24577 24569 0 24585 24587
subst 24574 24575 51 24576 24588
subst 24573 24570 51 24589 24587
mp 24571 24572 24590
intro 24591
mp 24500 24568 24592
intro 24593
mp 24503 4319 24594
imp 97 4056
imp 13703 24596
spec 16416 0 16417
spec 24597 5 24598
mp 258 24599 4319
spec 97 5 4319
mp 14937 24600 24601
mp 18666 23454 24602
intro 24603
dne 24604
intro 24605
intro 24606
gen 24607
gen 24608
mp 24537 4319 24609
mp 24503 24610 24594
intro 24611
mp 24540 24595 24612
intro 24613
mp 24543 24544 24614
intro 24615
mp 24488 24489 24616
intro 24617
mp 938 24454 24618
intro 24619
imp 2370 89
all 24621
imp 24622 89
imp 906 24623
all 24624
imp 2356 89
all 24626
imp 24627 89
ind 906
spec 24626 51 4319
spec 309 1 4319
mp 309 24630 24631
intro 24632
mp 24628 24629 24633
imp 2463 89
all 24635
imp 24636 89
spec 24635 6730 4319
s 10089
+ 24639 1
= 24640 2438
imp 24641 89
all 24642
imp 24643 89
+ 2443 10089
= 17 24645
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 24644 24650
imp 24651 89
imp 24652 89
imp 2436 24653
imp 24654 89
imp 24655 89
imp 254 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 2400 24664
imp 755 4608
all 24666
all 24667
imp 24668 849
imp 24669 89
imp 24670 89
imp 254 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
= 15956 874
imp 24680 89
all 24681
imp 24682 89
+ 879 13194
= 17 24684
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
imp 24683 24689
imp 24690 89
imp 24691 89
imp 15369 24692
imp 24693 89
imp 24694 89
imp 254 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
imp 24679 24703
all 24704
spec 902 17 4319
spec 24705 5 24706
spec 24665 1 24707
mp 860 24708 4319
mp 899 24638 24709
intro 24710
mp 24637 4319 24711
intro 24712
gen 24713
mp 905 4319 24714
intro 24715
dne 24716
intro 24717
gen 24718
mp 24625 24634 24719
gen 24720
mp 908 24620 24721
intro 24722
s 11328
+ 24724 1
= 24725 4700
imp 24726 89
all 24727
imp 24728 89
+ 4705 11328
= 17 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24729 24735
imp 24736 89
imp 24737 89
imp 15845 24738
imp 24739 89
imp 24740 89
imp 254 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 24737 23655
imp 24750 89
imp 24751 89
all 24752
imp 24753 89
imp 24754 89
all 24755
spec 23675 15625 23701
s 11337
+ 24758 1
= 24759 3434
imp 24760 89
all 24761
imp 24762 89
+ 3439 11337
= 17 24764
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 24763 24769
imp 24770 89
imp 24771 89
imp 5282 24772
imp 24773 89
imp 24774 89
imp 254 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
s 13340
+ 24784 1
= 24785 5344
imp 24786 89
all 24787
imp 24788 89
+ 5349 13340
= 17 24790
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 24789 24795
imp 24796 89
imp 24797 89
imp 5341 24798
imp 24799 89
imp 24800 89
imp 254 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
= 274 4655
imp 24810 89
all 24811
imp 24812 89
imp 24813 89
imp 4654 24814
imp 24815 89
imp 16251 24816
imp 3428 24817
all 24818
all 24819
= 112 24764
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
imp 24763 24825
imp 24826 89
imp 24827 89
imp 24820 24828
imp 24829 89
imp 24830 89
imp 23763 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
spec 24807 5 4319
spec 24834 1 4319
= 4595 23839
imp 24839 89
all 24840
imp 24841 89
+ 23844 4593
= 584 24843
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
imp 24842 24848
imp 24849 89
spec 23892 11370 23896
mp 23856 24851 23905
= 4650 23862
imp 24853 89
all 24854
imp 24855 89
+ 23867 4648
= 591 24857
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 24856 24862
imp 24863 89
imp 23925 24864
imp 23910 24865
= 4823 23941
imp 24867 89
all 24868
imp 24869 89
+ 23946 4821
= 762 24871
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
imp 24870 24876
imp 24877 89
imp 771 24878
imp 1008 24879
all 24880
spec 24881 5 4319
spec 24866 1 24882
mp 1079 24883 4319
mp 23650 24884 24119
mp 24850 24852 24885
intro 24886
mp 1079 24887 24141
mp 4607 4319 24888
intro 24889
* 17 1004
s 24891
+ 24892 1
= 24893 24149
imp 24894 89
all 24895
imp 24896 89
+ 24154 24891
= 274 24898
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 24897 24903
imp 24904 89
= 4650 24166
imp 24906 89
all 24907
imp 24908 89
+ 24171 4648
= 274 24910
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 24909 24915
imp 24916 89
subst 24917 584 1 24356 4319
subst 24905 591 5 24163 24918
mp 4607 4319 24919
intro 24920
mp 23837 24890 24921
intro 24922
dne 24923
intro 24924
intro 24925
gen 24926
gen 24927
mp 15845 4319 24928
mp 24737 24929 4319
intro 24930
mp 24740 23835 24931
intro 24932
mp 24743 24838 24933
intro 24934
mp 24836 24837 24935
intro 24936
intro 24937
mp 24750 4319 24380
intro 24939
dne 24940
mp 23654 24938 24941
intro 24942
mp 24737 4319 4319
intro 24944
intro 24945
mp 24750 4319 24946
intro 24947
dne 24948
mp 24737 24943 24949
intro 24950
mp 24751 24951 4319
mp 24809 4319 24952
intro 24953
gen 24954
mp 24753 4319 24955
intro 24956
dne 24957
mp 24783 4319 24958
intro 24959
gen 24960
mp 24756 24757 24961
intro 24962
dne 24963
intro 24964
mp 850 4319 24410
intro 24966
dne 24967
mp 751 24965 24968
intro 24969
mp 848 4319 4319
intro 24971
intro 24972
mp 850 4319 24973
intro 24974
dne 24975
mp 848 24970 24976
intro 24977
mp 851 4319 4319
intro 24979
intro 24980
mp 853 4319 24981
intro 24982
dne 24983
mp 851 24978 24984
intro 24985
mp 853 4319 16647
intro 24987
dne 24988
mp 254 24986 24989
intro 24990
mp 854 24991 4319
mp 24749 4319 24992
intro 24993
gen 24994
mp 856 4319 24995
intro 24996
dne 24997
mp 15842 4319 24998
intro 24999
gen 25000
mp 859 4319 25001
intro 25002
dne 25003
intro 25004
gen 25005
gen 25006
gen 25007
mp 903 24723 25008
intro 25009
* 373 591
s 25011
= 7 25012
imp 25013 89
all 25014
imp 25015 89
* 1 25012
+ 25017 5
= 762 25018
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
imp 25016 25023
imp 25024 89
imp 25025 89
all 25026
imp 804 89
all 25028
imp 25029 89
= 1004 266
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
imp 264 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
all 25040
spec 410 584 4319
spec 25041 274 25042
spec 25030 5 25043
= 169 25012
imp 25045 89
all 25046
imp 25047 89
+ 25017 17
= 762 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25048 25054
imp 25055 89
* 633 762
s 25057
= 7 25058
imp 25059 89
all 25060
imp 25061 89
* 1 25058
+ 25063 5
= 795 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25062 25069
imp 25070 89
* 633 584
s 25072
= 169 25073
imp 25074 89
all 25075
imp 25076 89
* 1 25073
+ 25078 17
= 591 25079
imp 25080 89
all 25081
imp 25082 89
imp 25083 89
imp 25077 25084
imp 25085 89
= 7 25073
imp 25087 89
all 25088
imp 25089 89
+ 25078 5
= 591 25091
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 25090 25096
imp 25097 89
imp 25098 104
imp 25086 25099
* 635 591
s 25101
= 169 25102
imp 25103 89
all 25104
imp 25105 89
* 1 25102
+ 25107 17
= 762 25108
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
imp 25106 25113
imp 25114 89
= 7 25102
imp 25116 89
all 25117
imp 25118 89
+ 25107 5
= 762 25120
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
imp 25119 25125
imp 25126 89
imp 25127 104
imp 25115 25128
all 25129
* 373 762
s 25131
= 169 25132
imp 25133 89
all 25134
imp 25135 89
* 1 25132
+ 25137 17
= 795 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25136 25143
imp 25144 89
= 7 25132
imp 25146 89
all 25147
imp 25148 89
+ 25137 5
= 795 25150
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 25149 25155
imp 25156 89
imp 25157 104
imp 25145 25158
all 25159
all 25160
= 1004 534
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
imp 532 25166
imp 25167 89
= 1004 689
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 688 25173
imp 25174 89
imp 25175 104
imp 25168 25176
all 25177
all 25178
all 25179
spec 702 274 4319
spec 25180 127 25181
spec 25161 17 25182
spec 25130 1 25183
spec 25100 5 25184
imp 25071 25098
imp 1687 25186
imp 755 23987
all 25188
spec 25189 17 4319
spec 25187 1 25190
mp 2021 25191 4319
mp 25025 25192 4319
mp 16366 25185 25193
mp 16536 25194 4319
subst 25071 1 5 25195 4319
mp 25056 4319 25196
intro 25197
gen 25198
mp 25027 25044 25199
intro 25200
dne 25201
intro 25202
intro 25203
intro 25204
gen 25205
gen 25206
gen 25207
gen 25208
gen 25209
gen 25210
gen 25211
mp 829 25010 25212
intro 25213
imp 436 358
imp 235 25215
all 25216
+ 13875 1
= 25218 5
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 25217 25223
imp 25224 89
imp 25225 89
imp 235 25226
imp 25227 89
imp 25228 89
all 25229
= 13878 5
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 361 25235
imp 25236 89
imp 25237 89
imp 235 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
spec 371 113 4319
spec 25243 5 25244
imp 804 273
imp 1482 25246
all 25247
all 25248
imp 25249 89
imp 1535 25250
imp 25251 89
imp 25252 89
all 25253
imp 25254 89
imp 25255 89
all 25256
imp 25257 89
imp 771 722
imp 755 25259
all 25260
all 25261
imp 25262 89
all 25263
imp 8754 358
imp 235 25265
all 25266
imp 804 722
imp 1482 25268
all 25269
all 25270
imp 25271 89
all 25272
imp 25273 89
imp 2857 25274
imp 25267 25275
imp 235 25276
imp 23986 722
imp 583 25278
all 25279
all 25280
imp 25281 89
all 25282
imp 25283 89
imp 2760 25284
imp 361 25285
imp 235 25286
all 25287
= 1145 593
imp 25289 89
all 25290
imp 25291 89
imp 25292 89
imp 590 25293
imp 25294 89
imp 25295 722
imp 583 25296
all 25297
all 25298
imp 25299 89
all 25300
imp 25301 89
imp 5115 25302
imp 361 25303
imp 235 25304
all 25305
all 25306
spec 735 127 4319
spec 25307 112 25308
spec 25288 17 25309
spec 25277 1 25310
mp 235 25311 4319
mp 25217 25312 4319
= 2248 13875
imp 25314 89
all 25315
imp 25316 89
= 1214 1881
imp 25318 89
all 25319
imp 25320 89
imp 25234 2857
imp 25321 25322
= 2756 17
imp 25324 89
all 25325
imp 25326 89
imp 108 2760
imp 25327 25328
all 25329
spec 125 127 4319
spec 25330 10129 25331
spec 25323 1 25332
= 10129 10129
spec 25315 5 4319
refl 10129
law 25336
mp 25334 25335 25337
intro 25338
mp 25317 25333 25339
mp 25222 25340 4319
mp 2252 25313 25341
imp 23986 273
imp 1079 25343
all 25344
all 25345
imp 25346 89
imp 16857 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
all 25353
imp 25354 89
= 634 23541
imp 25356 89
all 25357
imp 25358 89
* 1 23541
+ 25360 127
= 5 25361
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
imp 25359 25366
imp 25367 89
= 127 23643
imp 25369 89
all 25370
imp 25371 89
imp 25372 89
imp 23641 25373
imp 25374 89
= 112 23643
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 23641 25380
imp 25381 89
imp 25375 25382
imp 1482 25383
all 25384
all 25385
imp 25386 89
imp 25368 25387
imp 25388 89
imp 25389 89
all 25390
imp 8754 488
imp 235 25392
all 25393
= 8 584
imp 25395 89
all 25396
imp 25397 89
imp 25398 569
imp 235 25399
all 25400
s 11195
= 169 25402
imp 25403 89
all 25404
imp 25405 89
* 1 25402
+ 25407 17
= 5 25408
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
imp 25406 25413
imp 25414 89
= 274 593
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
imp 590 25420
imp 25421 89
imp 25422 607
imp 1079 25423
all 25424
all 25425
imp 25426 89
imp 25415 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 354 25432
imp 25401 25433
imp 565 25434
imp 354 440
imp 235 25436
all 25437
= 5 16529
imp 25439 89
all 25440
imp 25441 89
imp 25442 89
imp 16528 25443
imp 25444 89
= 584 764
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
imp 761 25450
imp 25451 89
= 112 764
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
imp 761 25457
imp 25458 89
imp 25452 25459
imp 583 25460
all 25461
all 25462
imp 25463 89
imp 25445 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 436 25469
imp 25438 25470
imp 432 25471
all 25472
spec 623 1 4319
spec 622 5 25474
spec 25473 112 25475
spec 25435 17 25476
mp 319 25477 4319
mp 25394 25478 4319
= 13878 17
imp 25480 89
all 25481
imp 25482 89
= 113 1881
imp 25484 89
all 25485
imp 25486 89
= 128 12522
imp 25488 89
all 25489
imp 25490 89
+ 12522 1
= 25492 5
imp 25493 89
all 25494
imp 25495 89
imp 25496 707
imp 25491 25497
imp 108 2252
imp 8806 25499
all 25500
spec 125 17 4319
spec 25501 13875 25502
spec 25498 5 25503
+ 17 274
= 25505 13875
spec 25485 274 4319
spec 4418 274 4419
mp 25506 25507 25508
intro 25509
mp 25487 25504 25510
mp 25483 25511 4319
mp 117 25479 25512
= 3330 1050
imp 25514 89
all 25515
imp 25516 89
+ 1055 584
= 17 25518
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
imp 25517 25523
imp 25524 89
imp 24009 273
imp 1044 25526
all 25527
all 25528
imp 25529 89
imp 25525 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
spec 25536 1 4319
imp 804 25382
imp 1482 25540
all 25541
all 25542
imp 25543 89
imp 25368 25544
imp 25545 89
spec 25350 17 4319
mp 25368 4319 4319
= 274 23918
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
imp 23916 25553
imp 25554 89
= 127 23918
imp 25556 89
all 25557
imp 25558 89
imp 25559 89
imp 23916 25560
imp 25561 89
imp 25555 25562
imp 7895 25563
= 274 764
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
imp 761 25569
imp 25570 89
imp 25452 25571
imp 1044 25572
all 25573
spec 25574 5 4319
spec 25564 1 25575
mp 1482 25576 4319
* 373 795
s 25578
= 7 25579
imp 25580 89
all 25581
imp 25582 89
* 1 25579
+ 25584 5
= 1004 25585
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 25583 25590
imp 25591 89
imp 25592 25555
imp 7895 25593
imp 24009 25452
imp 1044 25595
all 25596
spec 25597 5 4319
spec 25594 1 25598
mp 1482 25599 4319
mp 804 25600 4319
mp 25375 25577 25601
intro 25602
intro 25603
gen 25604
gen 25605
mp 25543 25548 25606
intro 25607
mp 25546 25547 25608
intro 25609
mp 25352 25539 25610
intro 25611
intro 25612
mp 25386 4319 4319
intro 25614
intro 25615
mp 25388 4319 25616
intro 25617
dne 25618
mp 25386 25613 25619
intro 25620
intro 25548
intro 25622
mp 25388 4319 25623
intro 25624
dne 25625
mp 25368 25621 25626
intro 25627
mp 25389 25628 4319
mp 25538 4319 25629
intro 25630
gen 25631
mp 25391 25513 25632
intro 25633
dne 25634
mp 25355 4319 25635
intro 25636
gen 25637
mp 25264 25342 25638
intro 25639
dne 25640
intro 25641
mp 25222 4319 4319
intro 25643
intro 25644
mp 25224 4319 25645
intro 25646
dne 25647
mp 25222 25642 25648
intro 25649
mp 25217 4319 4319
intro 25651
intro 25652
mp 25224 4319 25653
intro 25654
dne 25655
mp 25217 25650 25656
intro 25657
mp 25225 4319 4319
intro 25659
intro 25660
mp 25227 4319 25661
intro 25662
dne 25663
mp 25225 25658 25664
intro 25665
mp 235 4319 4319
intro 25667
intro 25668
mp 25227 4319 25669
intro 25670
dne 25671
mp 235 25666 25672
intro 25673
mp 25228 25674 4319
mp 25258 4319 25675
intro 25676
gen 25677
mp 25230 25245 25678
intro 25679
dne 25680
gen 25681
gen 25682
gen 25683
gen 25684
mp 788 25214 25685
intro 25686
imp 771 25382
imp 14756 25688
all 25689
all 25690
imp 25691 89
all 25692
imp 25693 89
imp 354 25694
all 25695
spec 25695 5 4319
spec 92 5 4319
mp 18671 25697 25698
intro 25699
= 169 633
imp 25701 89
all 25702
imp 25703 89
imp 25704 25688
all 25705
all 25706
imp 25707 89
all 25708
imp 25709 89
imp 495 25710
imp 25695 25711
all 25712
imp 258 723
all 25714
all 25715
imp 25716 89
all 25717
imp 25718 89
imp 14937 25719
ind 25695
= 0 266
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 264 25726
imp 25727 89
imp 23650 25728
imp 258 25729
all 25730
all 25731
spec 25717 0 4319
mp 25732 25733 24609
intro 25734
intro 25735
mp 25720 25721 25736
mp 354 4319 4319
imp 804 607
imp 4592 25739
all 25740
all 25741
imp 25742 89
all 25743
imp 25744 89
imp 23925 89
all 25746
imp 771 89
all 25748
imp 25749 89
= 795 266
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
imp 264 25755
imp 25756 89
imp 25757 89
all 25758
imp 25759 89
all 25760
spec 410 274 4319
spec 25761 127 25762
spec 25750 5 25763
imp 23986 25459
imp 865 25765
all 25766
all 25767
imp 25768 89
all 25769
imp 25770 89
* 633 274
s 25772
= 169 25773
imp 25774 89
all 25775
imp 25776 89
* 1 25773
+ 25778 17
= 5 25779
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 25777 25784
imp 25785 89
imp 25571 25459
imp 755 25787
all 25788
all 25789
imp 25790 89
imp 25786 25791
imp 25792 89
imp 25793 89
all 25794
= 59 584
imp 25796 89
all 25797
imp 25798 89
imp 8754 25799
imp 235 25800
all 25801
* 635 584
s 25803
= 169 25804
imp 25805 89
all 25806
imp 25807 89
* 1 25804
+ 25809 17
= 5 25810
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
imp 25808 25815
imp 25816 89
= 584 797
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
imp 794 25822
imp 25823 89
= 112 797
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
imp 794 25829
imp 25830 89
imp 25824 25831
imp 1482 25832
all 25833
all 25834
imp 25835 89
imp 25817 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 8754 25841
imp 25802 25842
imp 4643 25843
= 59 591
imp 25845 89
all 25846
imp 25847 89
imp 354 25848
imp 235 25849
all 25850
= 5 25049
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 25048 25856
imp 25857 89
= 591 23979
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
imp 23977 25863
imp 25864 89
= 112 23979
imp 25866 89
all 25867
imp 25868 89
imp 25869 89
imp 23977 25870
imp 25871 89
imp 25865 25872
imp 583 25873
all 25874
all 25875
imp 25876 89
imp 25858 25877
imp 25878 89
imp 25879 89
all 25880
imp 25881 89
imp 25398 25882
imp 25851 25883
imp 4647 25884
all 25885
= 762 593
imp 25887 89
all 25888
imp 25889 89
imp 25890 89
imp 590 25891
imp 25892 89
imp 25893 607
imp 583 25894
all 25895
all 25896
imp 25897 89
imp 579 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 354 25903
imp 572 25904
imp 565 25905
all 25906
all 25907
spec 623 5 4319
spec 25908 112 25909
spec 25886 17 25910
spec 25844 1 25911
mp 432 25912 4319
= 8 591
imp 25914 89
all 25915
imp 25916 89
imp 25917 25799
imp 235 25918
spec 25919 1 4319
mp 235 25920 4319
imp 2252 108
imp 8801 25922
spec 125 1 4319
spec 124 112 25924
spec 25923 274 25925
mp 436 25926 4319
mp 15149 25927 4319
mp 25398 25921 25928
intro 25929
intro 25930
gen 25931
mp 443 25913 25932
imp 5115 108
imp 24126 25934
spec 124 584 25924
spec 25935 112 25936
* 633 591
s 25938
= 7 25939
imp 25940 89
all 25941
imp 25942 89
* 1 25939
+ 25944 5
= 762 25945
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
imp 25943 25950
imp 25951 89
= 8 762
imp 25953 89
all 25954
imp 25955 89
imp 25952 25956
= 8 795
imp 25958 89
all 25959
imp 25960 89
imp 804 25961
all 25962
= 8 1004
imp 25964 89
all 25965
imp 25966 89
imp 25037 25967
all 25968
all 25969
spec 628 584 4319
spec 25970 274 25971
spec 25963 17 25972
spec 25957 1 25973
mp 23925 25974 4319
mp 25917 25937 25975
mp 7073 25976 4319
mp 436 25933 25977
imp 24009 25831
imp 2433 25979
all 25980
all 25981
imp 25982 89
all 25983
imp 25984 89
spec 25983 1 4319
= 5 274
imp 25987 89
= 584 25150
imp 25989 89
all 25990
imp 25991 89
imp 25992 89
imp 25149 25993
imp 25994 89
= 127 25150
imp 25996 89
all 25997
imp 25998 89
imp 25999 89
imp 25149 26000
imp 26001 89
imp 25995 26002
imp 7840 26003
= 274 23979
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 23977 26009
imp 26010 89
imp 25865 26011
imp 1079 26012
all 26013
spec 26014 5 4319
spec 26004 1 26015
mp 755 26016 4319
* 373 1004
s 26018
= 7 26019
imp 26020 89
all 26021
imp 26022 89
* 1 26019
+ 26024 5
= 1145 26025
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
imp 26023 26030
imp 26031 89
imp 26032 25995
imp 7840 26033
imp 24033 25865
imp 1079 26035
all 26036
spec 26037 5 4319
spec 26034 1 26038
mp 755 26039 4319
mp 23986 26040 4319
mp 25571 26017 26041
intro 26042
spec 24129 274 24130
spec 24136 274 24137
mp 865 26045 4319
mp 13546 26044 26046
mp 25988 26047 4319
mp 755 26043 26048
mp 25459 4319 26049
intro 26050
* 6 762
s 26052
= 169 26053
imp 26054 89
all 26055
imp 26056 89
* 1 26053
+ 26058 17
= 127 26059
imp 26060 89
all 26061
imp 26062 89
imp 26063 89
imp 26057 26064
imp 26065 89
subst 13539 5 274 4319 13578
* 861 795
s 26068
= 7 26069
imp 26070 89
all 26071
imp 26072 89
* 1 26069
+ 26074 5
= 1004 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26073 26080
imp 26081 89
* 1048 762
s 26083
= 7 26084
imp 26085 89
all 26086
imp 26087 89
* 1 26084
+ 26089 5
= 127 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26088 26095
imp 26096 89
= 634 26069
imp 26098 89
all 26099
imp 26100 89
+ 26074 127
= 1004 26102
imp 26103 89
all 26104
imp 26105 89
imp 26106 89
imp 26101 26107
imp 26108 89
* 1048 1004
s 26110
= 1012 26111
imp 26112 89
all 26113
imp 26114 89
* 1 26111
+ 26116 274
= 1145 26117
imp 26118 89
all 26119
imp 26120 89
imp 26121 89
imp 26115 26122
imp 26123 89
= 7 26111
imp 26125 89
all 26126
imp 26127 89
+ 26116 5
= 1145 26129
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
imp 26128 26134
imp 26135 89
imp 26136 5270
imp 26124 26137
* 1013 1145
s 26139
= 169 26140
imp 26141 89
all 26142
imp 26143 89
* 1 26140
+ 26145 17
= 1266 26146
imp 26147 89
all 26148
imp 26149 89
imp 26150 89
imp 26144 26151
imp 26152 89
= 7 26140
imp 26154 89
all 26155
imp 26156 89
+ 26145 5
= 1266 26158
imp 26159 89
all 26160
imp 26161 89
imp 26162 89
imp 26157 26163
imp 26164 89
imp 26165 104
imp 26153 26166
all 26167
* 373 1266
s 26169
= 169 26170
imp 26171 89
all 26172
imp 26173 89
* 1 26170
+ 26175 17
= 1229 26176
imp 26177 89
all 26178
imp 26179 89
imp 26180 89
imp 26174 26181
imp 26182 89
= 7 26170
imp 26184 89
all 26185
imp 26186 89
+ 26175 5
= 1229 26188
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
imp 26187 26193
imp 26194 89
imp 26195 104
imp 26183 26196
all 26197
all 26198
= 1258 534
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
imp 532 26204
imp 26205 89
= 1258 689
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
imp 688 26211
imp 26212 89
imp 26213 104
imp 26206 26214
all 26215
all 26216
all 26217
spec 702 795 4319
spec 26218 762 26219
spec 26199 274 26220
spec 26168 112 26221
spec 26138 1 26222
mp 26109 26223 4319
mp 26082 26224 4319
subst 26097 112 1 26225 4319
intro 26226
* 6 1004
s 26228
= 169 26229
imp 26230 89
all 26231
imp 26232 89
* 1 26229
+ 26234 17
= 1145 26235
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
imp 26233 26240
imp 26241 89
subst 22431 274 5 26067 22492
subst 26242 5 274 26243 4319
mp 26082 26227 26244
subst 26066 274 5 26067 26245
mp 25459 4319 26246
intro 26247
mp 25988 26051 26248
intro 26249
dne 26250
intro 26251
intro 26252
gen 26253
gen 26254
mp 25768 25986 26255
intro 26256
intro 26257
mp 25790 4319 4319
intro 26259
intro 26260
mp 25792 4319 26261
intro 26262
dne 26263
mp 25790 26258 26264
intro 26265
mp 25786 4319 4319
intro 26267
intro 26268
mp 25792 4319 26269
intro 26270
dne 26271
mp 25786 26266 26272
intro 26273
mp 25793 26274 4319
mp 25985 4319 26275
intro 26276
gen 26277
mp 25795 25978 26278
intro 26279
dne 26280
mp 25771 4319 26281
intro 26282
gen 26283
mp 25747 25764 26284
intro 26285
dne 26286
mp 25745 4319 26287
intro 26288
gen 26289
mp 25693 25738 26290
intro 26291
dne 26292
intro 26293
= 25 168
imp 26295 89
all 26296
imp 26297 89
imp 186 108
imp 26298 26299
spec 124 193 25924
spec 26300 17 26301
spec 102 1 4319
mp 102 26302 26303
mp 495 26304 4319
mp 354 26294 26305
intro 26306
intro 26307
gen 26308
mp 25713 25737 26309
mp 25696 25700 26310
intro 26311
intro 26312
intro 26313
gen 26314
gen 26315
gen 26316
gen 26317
mp 736 25687 26318
intro 26319
+ 542 5
= 26321 274
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 688 26326
imp 26327 89
+ 542 17
= 26329 274
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 532 26334
imp 26335 89
= 737 25773
imp 26337 89
all 26338
imp 26339 89
* 25773 1
+ 26341 112
= 26342 584
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
imp 26340 26347
imp 26348 89
= 7 25773
imp 26350 89
all 26351
imp 26352 89
+ 26341 5
= 26354 584
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 26353 26359
imp 26360 89
imp 26361 6509
imp 26349 26362
* 25804 1
+ 26364 17
= 26365 591
imp 26366 89
all 26367
imp 26368 89
imp 26369 89
imp 25808 26370
imp 26371 89
= 7 25804
imp 26373 89
all 26374
imp 26375 89
+ 26364 5
= 26377 591
imp 26378 89
all 26379
imp 26380 89
imp 26381 89
imp 26376 26382
imp 26383 89
imp 26384 104
imp 26372 26385
all 26386
= 659 762
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
imp 658 26392
imp 26393 89
= 379 762
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 377 26399
imp 26400 89
imp 26401 104
imp 26394 26402
all 26403
all 26404
spec 678 127 4319
spec 26405 259 26406
spec 26387 5 26407
spec 26363 1 26408
+ 25778 5
= 584 26410
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 26353 26415
imp 26416 89
imp 26417 26361
* 586 1
+ 26419 5
= 26420 591
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
imp 590 26425
imp 26426 89
imp 600 26427
all 26428
= 762 266
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
imp 264 26434
imp 26435 89
= 393 762
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
imp 264 26441
imp 26442 89
imp 26436 26443
all 26444
all 26445
spec 683 127 4319
spec 26446 112 26447
spec 26429 17 26448
spec 26418 5 26449
mp 541 26450 4319
mp 26336 26409 26451
spec 26418 1 26449
mp 696 26453 4319
mp 26328 26452 26454
intro 26455
intro 26456
gen 26457
gen 26458
gen 26459
gen 26460
gen 26461
mp 703 26320 26462
intro 26463
mp 264 4319 4319
intro 26465
intro 26466
mp 272 4319 26467
intro 26468
dne 26469
mp 264 4319 26470
mp 270 4319 4319
intro 26472
intro 26473
mp 272 4319 26474
intro 26475
dne 26476
spec 26331 1 4319
* 500 5
+ 26479 17
= 26480 1
subst 22496 127 266 4319 22601
= 26480 42
= 542 533
spec 66 260 4319
spec 26484 1 26485
refl 393
law 26487
subst 26483 392 265 26486 26488
subst 26481 266 127 26482 26489
mp 394 26478 26490
intro 26491
mp 26333 4319 26492
intro 26493
gen 26494
mp 269 26477 26495
intro 26496
dne 26497
mp 397 26471 26498
intro 26499
intro 26500
gen 26501
gen 26502
gen 26503
gen 26504
mp 684 26464 26505
intro 26506
imp 645 89
all 26508
+ 640 17
= 641 26510
= 4374 4417
imp 26512 18915
spec 22586 17 22587
spec 26513 640 26514
+ 9029 127
= 26516 1
+ 19370 112
+ 9029 112
= 26518 26519
imp 354 6509
imp 121 26521
spec 214 5 4319
spec 26522 1 26523
= 737 635
imp 26525 89
all 26526
imp 26527 89
+ 1486 112
= 26529 584
+ 19370 127
= 26531 584
imp 26532 204
imp 26530 26533
imp 17564 26534
+ 1083 127
= 26536 591
+ 20289 274
= 26538 591
imp 26539 204
imp 26537 26540
imp 17664 26541
all 26542
= 3330 1013
imp 26544 89
all 26545
imp 26546 89
+ 1049 274
= 26548 762
+ 20134 17
= 26550 762
imp 26551 204
imp 26549 26552
imp 26547 26553
all 26554
all 26555
+ 1014 112
= 26557 795
* 1013 1
+ 26559 17
= 26560 795
imp 26561 204
imp 26558 26562
imp 18274 26563
all 26564
all 26565
all 26566
= 641 1004
= 644 1004
imp 26569 204
imp 26568 26570
imp 639 26571
all 26572
all 26573
all 26574
all 26575
spec 653 274 4319
spec 26576 127 26577
spec 26567 17 26578
spec 26556 112 26579
spec 26543 1 26580
spec 26535 5 26581
mp 26528 26582 4319
mp 645 26583 4319
mp 642 26584 4319
mp 108 26524 26585
= 26516 584
= 26518 584
imp 26588 354
imp 26587 26589
imp 10897 26590
+ 1083 274
= 26592 591
+ 20289 127
= 26594 591
imp 26595 204
imp 26593 26596
imp 18102 26597
all 26598
+ 1049 584
= 26600 762
imp 26601 26552
imp 18172 26602
all 26603
all 26604
spec 26567 112 26578
spec 26605 17 26606
spec 26599 5 26607
spec 26591 1 26608
mp 639 26609 4319
mp 642 26610 4319
mp 645 26611 4319
mp 204 26586 26612
subst 13539 5 1 26613 13578
subst 6513 1 5 26614 6550
refl 26510
law 26616
subst 26520 5 1 26615 26617
= 1 26529
refl 644
law 26620
subst 26619 644 274 4319 26621
subst 22480 644 26510 26618 26622
subst 26517 274 26510 26623 4319
mp 26511 26515 26624
mp 16143 4319 26625
intro 26626
gen 26627
mp 26509 4319 26628
intro 26629
dne 26630
mp 37 4319 26631
intro 26632
gen 26633
mp 662 4319 26634
intro 26635
dne 26636
intro 26637
mp 670 4319 4319
intro 26639
intro 26640
mp 672 4319 26641
intro 26642
dne 26643
mp 670 26638 26644
intro 26645
mp 377 4319 4319
intro 26647
intro 26648
mp 672 4319 26649
intro 26650
dne 26651
mp 377 26646 26652
intro 26653
mp 673 26654 4319
intro 26655
mp 663 4319 4319
intro 26657
intro 26658
mp 665 4319 26659
intro 26660
dne 26661
mp 663 26656 26662
intro 26663
mp 658 4319 4319
intro 26665
intro 26666
mp 665 4319 26667
intro 26668
dne 26669
mp 658 26664 26670
intro 26671
mp 666 26672 4319
intro 26673
intro 26674
gen 26675
gen 26676
gen 26677
gen 26678
mp 679 26507 26679
intro 26680
s 26516
+ 26682 1
= 26683 26516
imp 26684 89
all 26685
imp 26686 89
spec 181 641 4319
+ 26529 1
= 26689 26516
imp 26690 89
all 26691
imp 26692 89
= 26683 26529
imp 26694 89
all 26695
imp 26696 89
+ 9031 274
s 26698
+ 26699 1
+ 15782 127
= 26700 26701
imp 26702 89
all 26703
imp 26704 89
+ 26701 1
= 26706 5
imp 26707 89
all 26708
imp 26709 89
= 26700 5
imp 26711 89
all 26712
imp 26713 89
imp 26710 26714
imp 26705 26715
* 1048 127
+ 26717 584
s 26718
+ 26719 1
= 26720 17
imp 26721 89
all 26722
imp 26723 89
= 26720 5
imp 26725 89
all 26726
imp 26727 89
imp 108 26728
imp 26724 26729
all 26730
s 641
spec 125 26732 4319
spec 26731 644 26733
spec 26716 641 26734
+ 9029 635
+ 26736 1
= 26737 26529
imp 26738 89
all 26739
imp 26740 89
= 26683 26736
imp 26742 89
all 26743
imp 26744 89
+ 9031 861
= 26700 26746
imp 26747 89
all 26748
imp 26749 89
+ 26746 1
= 26751 5
imp 26752 89
all 26753
imp 26754 89
imp 26755 26714
imp 26750 26756
+ 640 633
spec 26731 26758 26733
spec 26757 644 26759
+ 9029 633
+ 26761 1
= 26762 26736
imp 26763 89
all 26764
imp 26765 89
= 26683 26761
imp 26767 89
all 26768
imp 26769 89
+ 9031 635
= 26700 26771
imp 26772 89
all 26773
imp 26774 89
+ 26771 1
= 26776 5
imp 26777 89
all 26778
imp 26779 89
imp 26780 26714
imp 26775 26781
+ 640 373
spec 26731 26783 26733
spec 26782 26758 26784
= 26732 26783
= 26682 1
imp 26787 26714
spec 110 26732 4319
spec 26788 26783 26789
= 1 26761
addS 640 112
law 26792
refl 26783
law 26794
subst 26791 26783 26732 26793 26795
mp 26786 26790 26796
mp 26770 26785 26797
+ 9029 1
= 26799 9029
imp 26800 89
all 26801
imp 26802 89
+ 9031 1
= 26804 9031
imp 26805 89
all 26806
imp 26807 89
+ 9031 5
= 26776 26809
imp 26810 89
all 26811
imp 26812 89
imp 4360 26813
imp 26808 26814
+ 26717 1
= 26816 26717
imp 26817 89
all 26818
imp 26819 89
+ 26717 17
+ 26821 1
+ 26717 5
= 26822 26823
imp 26824 89
all 26825
imp 26826 89
imp 108 26827
imp 26820 26828
all 26829
+ 10180 1
= 26831 112
imp 26832 89
all 26833
imp 26834 89
+ 10180 17
+ 26836 1
= 26837 135
imp 26838 89
all 26839
imp 26840 89
imp 108 26841
imp 26835 26842
all 26843
all 26844
spec 144 640 4319
spec 26845 640 26846
spec 26830 373 26847
spec 26815 633 26848
spec 92 640 4319
mp 26803 26849 26850
mp 639 26851 4319
mp 26766 26798 26852
mp 26745 26760 26853
+ 1486 1
= 26855 26529
imp 26856 89
all 26857
imp 26858 89
= 26737 1486
imp 26860 89
all 26861
imp 26862 89
= 26751 15782
imp 26864 89
all 26865
imp 26866 89
= 15783 5
imp 26868 89
all 26869
imp 26870 89
imp 26871 26755
imp 26867 26872
+ 26717 1048
+ 26874 1
= 26875 17
imp 26876 89
all 26877
imp 26878 89
= 26875 5
imp 26880 89
all 26881
imp 26882 89
imp 108 26883
imp 26879 26884
all 26885
spec 125 26758 4319
spec 26886 643 26887
spec 26873 644 26888
* 635 168
+ 26890 1
= 26891 1486
imp 26892 89
all 26893
imp 26894 89
= 26737 26890
imp 26896 89
all 26897
imp 26898 89
* 861 373
= 26751 26900
imp 26901 89
all 26902
imp 26903 89
+ 26900 1
= 26905 5
imp 26906 89
all 26907
imp 26908 89
imp 26909 26755
imp 26904 26910
* 633 6
spec 26886 26912 26887
spec 26911 643 26913
= 26758 26912
= 26736 1
imp 26916 26755
spec 110 26758 4319
spec 26917 26912 26918
= 1 26890
mulS 633 5
law 26921
refl 26912
law 26923
subst 26920 26912 26758 26922 26924
mp 26915 26919 26925
mp 26899 26914 26926
= 26905 1083
imp 26928 89
all 26929
imp 26930 89
imp 4056 26931
imp 16573 26932
= 1207 1048
imp 26934 89
all 26935
imp 26936 89
= 15791 1049
imp 26938 89
all 26939
imp 26940 89
imp 108 26941
imp 26937 26942
all 26943
* 1013 17
+ 26945 1
= 26946 148
imp 26947 89
all 26948
imp 26949 89
imp 108 26950
imp 7659 26951
all 26952
all 26953
spec 157 633 4319
spec 26954 633 26955
spec 26944 6 26956
spec 26933 1 26957
mp 16569 26958 16606
mp 186 26959 4319
mp 26895 26927 26960
mp 26863 26889 26961
= 644 644
spec 26857 17 4319
mp 26963 26964 26621
intro 26965
mp 26859 26962 26966
mp 26741 26854 26967
mp 26697 26735 26968
= 644 641
= 26529 1
imp 26971 26710
spec 110 644 4319
spec 26972 641 26973
= 1 26516
refl 641
law 26976
subst 26975 641 274 4319 26977
subst 26971 274 641 26978 4319
mp 26970 26974 26979
mp 26693 26969 26980
mp 26687 26688 26981
intro 26982
mp 186 26983 23093
intro 26984
dne 26985
intro 26986
intro 26987
intro 26988
gen 26989
gen 26990
gen 26991
gen 26992
gen 26993
gen 26994
mp 654 26681 26995
intro 26996
imp 6513 89
spec 210 1 4319
spec 209 5 26999
mp 204 27000 23475
subst 6513 1 5 4319 6550
mp 104 6512 27002
mp 108 4319 27003
intro 27004
mp 26998 27001 27005
intro 27006
gen 27007
gen 27008
mp 632 26997 27009
intro 27010
+ 5 265
= 27012 127
spec 8799 265 4319
* 5 500
+ 17 27015
= 27016 1
spec 6747 265 6748
subst 27017 266 127 26482 27018
mp 27013 27014 27019
intro 27020
mp 8801 4319 27021
intro 27022
gen 27023
mp 269 26477 27024
intro 27025
dne 27026
intro 27027
gen 27028
gen 27029
gen 27030
gen 27031
mp 629 27011 27032
intro 27033
* 6 274
s 27035
* 27036 1
* 25773 17
s 27038
= 27037 27039
imp 27040 89
all 27041
imp 27042 89
imp 2654 27043
all 27044
imp 27045 89
all 27046
imp 204 440
imp 235 27048
all 27049
* 6 584
s 27051
* 27052 1
* 23912 17
s 27054
= 27053 27055
imp 27056 89
all 27057
imp 27058 89
imp 495 27059
all 27060
imp 27061 89
all 27062
imp 27063 89
imp 27050 27064
imp 432 27065
spec 514 17 4319
spec 27066 5 27067
mp 565 27068 4319
mp 572 27069 4319
+ 25778 112
= 5 27071
imp 27072 89
all 27073
imp 27074 89
imp 27075 89
imp 26340 27076
imp 27077 89
imp 771 25459
imp 755 27079
all 27080
all 27081
imp 27082 89
imp 27078 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
s 26479
* 499 274
+ 27090 17
* 27089 27091
+ 274 27092
= 27093 534
imp 27094 89
all 27095
imp 27096 89
imp 27097 89
imp 532 27098
imp 27099 89
* 25804 112
s 27101
* 25803 591
+ 27103 127
* 27102 27104
+ 591 27105
= 27106 593
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
imp 590 27111
imp 27112 89
imp 600 27113
imp 583 27114
all 27115
all 27116
imp 27117 89
imp 27100 27118
imp 27119 89
s 392
* 259 127
+ 27122 5
* 27121 27123
+ 127 27124
spec 27086 27125 4319
= 25 499
imp 27127 89
all 27128
imp 27129 89
imp 121 24135
spec 175 5 4319
spec 27131 259 27132
= 128 499
imp 27134 89
all 27135
imp 27136 89
imp 2252 121
imp 17484 27138
imp 108 707
imp 13689 27140
all 27141
spec 125 5 4319
spec 27142 112 27143
spec 27139 259 27144
mp 13684 27145 4319
+ 23813 1
= 27147 499
imp 27148 89
all 27149
imp 27150 89
= 128 23813
imp 27152 89
all 27153
imp 27154 89
* 51 274
= 2248 27156
imp 27157 89
all 27158
imp 27159 89
+ 27156 1
= 27161 5
imp 27162 89
all 27163
imp 27164 89
imp 27165 2252
imp 27160 27166
spec 6603 10145 6604
spec 27167 259 27168
= 112 10145
spec 6608 10145 6609
= 1 23813
spec 56 112 4319
refl 10145
law 27174
subst 27172 10145 112 27173 27175
mp 27170 27171 27176
mp 27155 27169 27177
= 27161 640
imp 27179 89
all 27180
imp 27181 89
imp 2252 27182
imp 4352 27183
+ 6751 1
= 27185 1486
imp 27186 89
all 27187
imp 27188 89
imp 108 27189
imp 4356 27190
all 27191
= 27185 148
imp 27193 89
all 27194
imp 27195 89
imp 108 27196
imp 565 27197
all 27198
all 27199
spec 157 51 4319
spec 27200 168 27201
spec 27192 112 27202
spec 27184 112 27203
mp 19237 27204 8220
spec 92 112 4319
mp 18385 27205 27206
mp 27151 27178 27207
mp 27137 27146 27208
mp 27130 27133 27209
mp 532 4319 27210
* 1 27123
+ 27212 127
* 27213 260
+ 27214 5
= 27125 27215
spec 27095 27213 4319
s 542
* 27218 27091
+ 274 27219
* 1 27091
+ 27221 274
* 27222 500
+ 27223 17
= 27220 27224
s 26341
* 25772 584
+ 27227 5
* 27226 27228
+ 584 27229
* 1 27228
+ 27231 584
* 27232 25773
+ 27233 5
= 27230 27234
all 27235
s 26364
* 25803 17
+ 27238 5
* 27237 27239
+ 17 27240
* 1 27239
+ 27242 17
* 27243 25804
+ 27244 5
= 27241 27245
all 27246
all 27247
spec 527 259 4319
spec 27248 127 27249
spec 27236 5 27250
spec 27225 1 27251
mp 27216 27217 27252
intro 27253
mp 27097 27211 27254
intro 27255
mp 27100 4319 27256
= 26419 27105
imp 27258 89
all 27259
imp 27260 89
* 25012 1
= 27262 5
imp 27263 89
all 27264
imp 27265 89
= 13451 25049
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
imp 25048 27271
imp 27272 89
imp 27266 27273
imp 25056 27274
+ 27227 112
* 27039 27276
= 169 25058
imp 27278 89
all 27279
imp 27280 89
+ 25063 17
= 795 27282
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
imp 27281 27287
imp 27288 89
* 25058 1
= 27290 5
imp 27291 89
all 27292
imp 27293 89
+ 795 5
= 27295 27282
imp 27296 89
all 27297
imp 27298 89
imp 27299 89
imp 27281 27300
imp 27301 89
imp 27294 27302
imp 27289 27303
all 27304
= 169 25579
imp 27306 89
all 27307
imp 27308 89
+ 25584 17
= 1004 27310
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 27309 27315
imp 27316 89
* 25579 1
= 27318 5
imp 27319 89
all 27320
imp 27321 89
+ 1004 5
= 27323 27310
imp 27324 89
all 27325
imp 27326 89
imp 27327 89
imp 27309 27328
imp 27329 89
imp 27322 27330
imp 27317 27331
all 27332
all 27333
= 1145 534
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
imp 532 27339
imp 27340 89
+ 1145 5
= 27342 534
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 532 27347
imp 27348 89
imp 546 27349
imp 27341 27350
all 27351
all 27352
all 27353
spec 560 584 4319
spec 27354 274 27355
spec 27334 5 27356
spec 27305 1 27357
spec 27275 27277 27358
mp 600 27359 4319
= 26419 27102
imp 27361 89
all 27362
imp 27363 89
* 861 591
s 27365
* 27366 127
s 27367
= 27262 27368
imp 27369 89
all 27370
imp 27371 89
* 27368 5
= 27262 27373
imp 27374 89
all 27375
imp 27376 89
imp 27372 27377
= 27290 17
imp 27379 89
all 27380
imp 27381 89
= 27290 69
imp 27383 89
all 27384
imp 27385 89
imp 27382 27386
all 27387
spec 339 27036 4319
spec 27388 27039 27389
spec 27378 27276 27390
* 6 591
s 27392
* 27393 1
= 27394 27368
imp 27395 89
all 27396
imp 27397 89
imp 2852 27398
spec 27399 5 4319
mp 583 27400 4319
mp 27364 27391 27401
mp 27261 27360 27402
intro 27403
intro 27404
gen 27405
gen 27406
mp 27117 27257 27407
intro 27408
mp 27120 27126 27409
intro 27410
mp 27088 4319 27411
intro 27412
gen 27413
mp 27047 27070 27414
intro 27415
dne 27416
intro 27417
intro 27418
intro 27419
gen 27420
gen 27421
gen 27422
gen 27423
mp 624 27034 27424
intro 27425
mp 532 4319 4319
intro 27427
intro 27428
mp 540 4319 27429
intro 27430
dne 27431
mp 532 4319 27432
mp 538 4319 4319
intro 27434
intro 27435
mp 540 4319 27436
intro 27437
dne 27438
= 8351 27071
imp 27440 89
all 27441
imp 27442 89
= 26341 17
imp 27444 89
all 27445
+ 25809 127
= 1577 27447
imp 27448 89
all 27449
imp 27450 89
* 8 25773
+ 27452 112
= 8351 27453
spec 27449 8 4319
* 18 25804
+ 27456 127
= 4417 27457
* 5 25773
+ 27459 112
subst 22318 584 27460 4319 22427
* 17 25804
+ 27462 127
+ 27463 1
= 27464 27457
* 25804 5
= 1 27466
refl 26341
law 27468
subst 27467 26341 17 4319 27469
subst 6061 17 26341 27470 6427
+ 27463 27466
= 27472 1
* 1 20556
+ 275 112
+ 20557 27475
+ 5 27476
+ 9999 27477
+ 27474 27478
+ 1 27479
= 1 27457
= 27457 1
+ 20557 275
+ 5 27483
+ 9999 27484
+ 27474 27485
+ 1 27486
+ 27487 112
+ 20576 5370
+ 17 27489
+ 2327 27490
+ 21723 27491
+ 5 27492
+ 27493 127
= 27494 1
+ 27486 112
+ 1 27496
+ 27492 127
+ 5 27498
= 27499 8
= 27498 1
+ 27485 112
+ 27474 27502
+ 27491 127
+ 21723 27504
+ 21723 1
= 27505 27506
= 27504 1
+ 27484 112
+ 9999 27509
+ 27490 127
+ 2327 27511
+ 2327 1
= 27512 27513
= 27511 1
+ 27483 112
+ 5 27516
+ 27489 127
+ 17 27518
= 27519 25
+ 27489 1
+ 5370 1
+ 20576 27522
= 27521 27523
+ 20707 5
+ 27525 1
+ 20707 8
= 27526 27527
all 27528
spec 23 20557 4319
spec 27529 275 27530
spec 27524 112 27531
refl 27517
law 27533
subst 27520 27516 27476 27532 27534
+ 27490 1
+ 17 27521
= 27536 27537
+ 112 8
= 159 27539
all 27540
spec 23 5 4319
spec 27541 27483 27542
spec 27538 112 27543
subst 27515 27517 27477 27535 27544
refl 27510
law 27546
subst 27514 27509 27477 27545 27547
+ 27491 1
+ 2327 27536
= 27549 27550
+ 9490 5
+ 27552 1
+ 9490 8
= 27553 27554
all 27555
spec 23 9999 4319
spec 27556 27484 27557
spec 27551 112 27558
subst 27508 27510 27478 27548 27559
refl 27503
law 27561
subst 27507 27502 27478 27560 27562
+ 27492 1
+ 21723 27549
= 27564 27565
+ 21729 5
+ 27567 1
+ 21729 8
= 27568 27569
all 27570
spec 23 27474 4319
spec 27571 27485 27572
spec 27566 112 27573
subst 27501 27503 27479 27563 27574
refl 27497
law 27576
subst 27500 27496 27479 27575 27577
+ 27493 1
+ 5 27564
= 27579 27580
spec 23 1 4319
spec 22 27486 27582
spec 27581 112 27583
subst 27495 27497 27480 27578 27584
= 27457 4374
= 27456 1
+ 20556 274
+ 51 27588
* 13 27589
+ 5 17
+ 20548 584
+ 51 27592
* 27591 27593
= 27594 1
+ 27474 9999
+ 1 27596
+ 27597 27484
+ 21723 2327
+ 5 27599
+ 27600 27490
= 27601 1
+ 27596 27484
+ 1 27603
+ 27599 27490
+ 5 27605
= 27606 8
+ 27599 1
+ 21723 27513
= 27608 27609
spec 27571 9999 27572
spec 27610 27484 27611
refl 27604
law 27613
subst 27607 27603 27486 27612 27614
+ 27600 1
+ 5 27608
= 27616 27617
spec 22 27596 27582
spec 27618 27484 27619
subst 27602 27604 27487 27615 27620
* 1 27589
* 5 27589
+ 27622 27623
* 5 27593
* 17 27593
+ 27625 27626
= 27627 1
+ 27597 27623
+ 27600 27626
= 27630 27616
= 27626 1
* 5 27588
+ 9569 27633
* 17 27592
+ 9571 27635
= 27636 1
+ 5 27633
+ 17 27635
= 27639 25
+ 20548 1
* 17 27641
+ 20576 70
= 27642 27643
spec 9585 20556 9586
spec 27644 274 27645
refl 27638
law 27647
subst 27640 27633 27483 27646 27648
+ 1 27635
= 27636 27650
refl 27634
law 27652
subst 27651 9569 5 9575 27653
subst 27637 27638 27484 27649 27654
spec 9581 27588 9587
subst 27632 27634 27484 27655 27656
refl 27629
law 27658
subst 27631 27623 27484 27657 27659
+ 1 27626
= 27627 27661
= 27625 1
* 1 27588
+ 52 27664
* 5 27592
+ 9569 27666
= 27667 1
+ 1 27664
+ 5 27666
= 27670 8
* 5 27641
+ 21723 59
= 27672 27673
spec 73 20556 10014
spec 27674 274 27675
refl 27669
law 27677
subst 27671 27664 27596 27676 27678
+ 1 27666
= 27667 27680
refl 27665
law 27682
subst 27681 52 1 10007 27683
subst 27668 27669 27597 27679 27684
spec 10013 27588 10015
subst 27663 27665 27597 27685 27686
refl 27624
law 27688
subst 27662 27622 27597 27687 27689
subst 27628 27629 27598 27660 27690
* 27591 1
+ 59 70
= 27692 27693
spec 80 1 4319
spec 79 5 27695
spec 27694 27589 27696
subst 27595 27624 27598 27691 27697
subst 27595 27598 27487 27621 27698
* 13 25773
* 27591 25804
= 27701 27692
= 25804 1
+ 27588 51
+ 27592 51
= 27705 1
+ 20556 5623
+ 20548 231
+ 51 27641
= 27708 27709
+ 20578 8
+ 20578 1
+ 5 27712
= 27711 27713
all 27714
spec 34 20556 4319
spec 27715 51 27716
spec 27710 274 27717
+ 20556 3209
+ 20548 3060
= 27720 27641
refl 27719
law 27722
subst 27721 3209 5623 5629 27723
+ 27592 1
+ 20548 1214
= 27725 27726
+ 20578 5
+ 27728 1
= 27729 27711
all 27730
spec 23 20556 4319
spec 27731 274 27732
spec 27727 51 27733
subst 27706 27719 27707 27724 27734
subst 27706 27707 27589 27718 27735
s 27588
= 1 27705
+ 27588 0
s 27739
+ 27592 0
s 27741
= 27742 193
add0 27588
law 27744
refl 27740
law 27746
subst 27743 27739 27588 27745 27747
addS 27588 0
law 27749
subst 27706 27740 27737 27748 27750
refl 27704
law 27752
subst 27738 27704 27737 27751 27753
= 25804 193
= 25803 1
* 7781 274
* 5623 584
= 27758 1
+ 274 20556
spec 5627 20556 5628
+ 27156 20556
+ 13471 20548
+ 1 20548
= 27763 27764
spec 56 274 4319
refl 27762
law 27767
subst 27765 27156 274 27766 27768
= 21678 21680
spec 6763 127 6764
spec 27770 274 27771
subst 27759 27762 27760 27769 27772
subst 27759 27760 27588 27761 27773
= 25803 5273
= 635 1
spec 7786 51 7787
= 1 3209
= 3209 1
= 5632 193
add0 127
law 27781
refl 4384
law 27783
subst 27780 2958 127 27782 27784
addS 127 0
law 27786
subst 27779 4384 633 27785 27787
refl 3046
law 27789
subst 27778 3046 633 27788 27790
subst 27776 3046 7781 27777 27791
refl 25772
law 27793
subst 27775 633 7781 27792 27794
subst 27756 27757 27588 27774 27795
refl 25773
law 27797
subst 27755 25772 27588 27796 27798
subst 27703 27737 27704 27754 27799
subst 27703 27704 27589 27736 27800
refl 27700
law 27802
subst 27702 25773 27589 27801 27803
= 27456 25809
spec 6747 1 6748
refl 27452
law 27807
subst 27805 8 13 27806 27808
subst 27587 27700 27590 27804 27809
subst 27587 27590 27487 27699 27810
refl 27453
law 27812
subst 27586 27452 27487 27811 27813
subst 27482 27488 27480 27585 27814
subst 27481 27453 27480 27815 27813
+ 27477 27597
+ 5370 127
+ 20576 27818
+ 17 27819
+ 27820 27600
= 27821 1
+ 9999 27476
+ 27474 27823
+ 1 27824
+ 5 27825
+ 2327 27819
+ 21723 27827
+ 5 27828
+ 17 27829
= 27830 1
+ 5 27824
+ 1 27832
+ 17 27828
+ 5 27834
= 27835 8
= 27834 1
+ 5 27823
+ 27474 27838
+ 17 27827
+ 21723 27840
= 27841 27506
+ 17 27513
+ 2327 25
= 27843 27844
+ 5 113
= 27539 27846
all 27847
spec 34 5 4319
spec 27848 9999 27849
spec 27845 27476 27850
refl 27839
law 27852
subst 27842 27838 27478 27851 27853
+ 17 27506
+ 21723 25
= 27855 27856
spec 27848 27474 27849
spec 27857 27823 27858
subst 27837 27839 27479 27854 27859
refl 27833
law 27861
subst 27836 27832 27479 27860 27862
spec 27848 1 27849
spec 32 27824 27864
subst 27831 27833 27480 27863 27865
+ 27476 27597
+ 5 27867
+ 27819 27600
+ 17 27869
= 27870 25
= 27869 1
+ 9999 27475
+ 27474 27873
+ 1 27874
+ 20557 27875
+ 2327 27818
+ 21723 27877
+ 5 27878
+ 20576 27879
= 27880 1
+ 20557 27874
+ 1 27882
+ 20576 27878
+ 5 27884
= 27885 8
= 27884 1
+ 20557 27873
+ 27474 27888
+ 20576 27877
+ 21723 27890
= 27891 27506
+ 20576 27513
+ 20576 1
+ 2327 27894
= 27893 27895
+ 20707 1
+ 5 27897
= 27527 27898
all 27899
spec 34 20557 4319
spec 27900 9999 27901
spec 27896 27475 27902
refl 27889
law 27904
subst 27892 27888 27823 27903 27905
+ 20576 27506
+ 21723 27894
= 27907 27908
spec 27900 27474 27901
spec 27909 27873 27910
subst 27887 27889 27824 27906 27911
refl 27883
law 27913
subst 27886 27882 27824 27912 27914
+ 20576 8
+ 5 27894
= 27916 27917
spec 27900 1 27901
spec 27918 27874 27919
subst 27881 27883 27825 27915 27920
+ 27475 27597
+ 20557 27922
+ 27818 27600
+ 20576 27924
= 27925 27894
= 27924 1
+ 9999 112
+ 27474 27928
+ 1 27929
+ 275 27930
+ 2327 127
+ 21723 27932
+ 5 27933
+ 5370 27934
= 27935 1
+ 275 27929
+ 1 27937
+ 5370 27933
+ 5 27939
= 27940 8
= 27939 1
+ 275 27928
+ 27474 27943
+ 5370 27932
+ 21723 27945
= 27946 27506
+ 5370 27513
+ 2327 27522
= 27948 27949
+ 13194 8
+ 5 20061
= 27951 27952
all 27953
spec 34 275 4319
spec 27954 9999 27955
spec 27950 112 27956
refl 27944
law 27958
subst 27947 27943 27873 27957 27959
+ 5370 27506
+ 21723 27522
= 27961 27962
spec 27954 27474 27955
spec 27963 27928 27964
subst 27942 27944 27874 27960 27965
refl 27938
law 27967
subst 27941 27937 27874 27966 27968
+ 5370 8
+ 5 27522
= 27970 27971
spec 27954 1 27955
spec 27972 27929 27973
subst 27936 27938 27875 27969 27974
+ 112 27597
+ 275 27976
+ 127 27600
+ 5370 27978
= 27979 27522
= 27978 1
+ 112 27596
+ 1 27982
+ 127 27599
+ 5 27984
= 27985 8
= 27984 1
+ 112 9999
+ 27474 27988
+ 127 2327
+ 21723 27990
= 27991 27506
spec 4375 9999 4376
refl 27989
law 27994
subst 27992 27988 27928 27993 27995
+ 127 27506
+ 21723 128
= 27997 27998
spec 8410 27474 8411
spec 27999 9999 28000
subst 27987 27989 27929 27996 28001
refl 27983
law 28003
subst 27986 27982 27929 28002 28004
spec 8410 1 8411
spec 4429 27596 28006
subst 27981 27983 27930 28005 28007
refl 27977
law 28009
subst 27980 27976 27930 28008 28010
+ 27818 1
+ 5370 128
= 28012 28013
+ 13194 5
+ 28015 1
= 28016 27951
all 28017
spec 23 275 4319
spec 28018 112 28019
spec 28014 27597 28020
subst 27927 27977 27931 28011 28021
subst 27927 27931 27875 27975 28022
refl 27923
law 28024
subst 27926 27922 27875 28023 28025
+ 27819 1
+ 20576 28012
= 28027 28028
spec 27529 27475 27530
spec 28029 27597 28030
subst 27872 27923 27876 28026 28031
subst 27872 27876 27825 27921 28032
refl 27868
law 28034
subst 27871 27867 27825 28033 28035
+ 27820 1
+ 17 28027
= 28037 28038
spec 27541 27476 27542
spec 28039 27597 28040
subst 27822 27868 27826 28036 28041
subst 27822 27826 27480 27866 28042
+ 27477 26341
+ 27820 27466
= 28045 28037
= 27466 1
* 27589 1
* 27593 5
= 28049 1
* 27588 1
+ 55 28051
* 27592 5
+ 240 28053
= 28054 1
+ 1 28051
+ 5 28053
= 28057 8
= 28053 1
* 20556 1
+ 28060 10102
* 20548 5
+ 28062 9634
= 28063 1
+ 27474 10102
+ 21723 9634
= 28066 27506
refl 28065
law 28068
subst 28067 10102 9999 10106 28069
= 28063 21687
= 28062 1
* 127 9999
* 274 2327
= 28074 1
* 11131 274
* 275 1
* 5 10102
= 28077 28078
spec 85 127 10056
spec 28079 274 28080
* 9554 274
* 5262 584
= 28083 5273
= 10102 9999
spec 66 127 4319
spec 28085 1 28086
refl 28082
law 28088
subst 28084 9554 11131 28087 28089
= 1 28083
spec 21417 1 21418
spec 21032 274 28092
subst 28091 28082 28073 28093 28089
subst 28075 28082 28076 28090 28094
subst 28075 28076 27474 28081 28095
* 127 10102
* 274 9634
= 28098 10102
refl 28097
law 28100
subst 28099 10102 9999 10106 28101
spec 21889 1 21890
subst 28072 28097 28073 28102 28103
subst 28072 28073 27474 28096 28104
refl 28061
law 28106
subst 28071 28060 27474 28105 28107
subst 28064 28065 27596 28070 28108
* 27592 1
+ 21887 5272
= 28110 28111
* 27728 1
+ 21913 59
= 28113 28114
all 28115
spec 80 20556 4319
spec 28116 274 28117
spec 28112 1 28118
subst 28059 28061 27596 28109 28119
refl 28056
law 28121
subst 28058 28051 27596 28120 28122
+ 1 28053
= 28054 28124
refl 28052
law 28126
subst 28125 55 1 21689 28127
subst 28055 28056 27597 28123 28128
* 27593 1
+ 55 28110
= 28130 28131
spec 6763 27588 6764
spec 28132 1 28133
subst 28050 28052 27597 28129 28134
= 27466 64
subst 28136 25773 27589 27801 27469
subst 28047 28048 27597 28135 28137
refl 28044
law 28139
subst 28046 26341 27597 28138 28140
+ 1 27466
= 27472 28142
= 27463 1
= 27463 4374
= 27462 1
= 27462 70
refl 27459
law 28148
subst 28147 25773 27589 27801 28149
subst 28146 27623 27484 27657 28150
refl 27460
law 28152
subst 28145 27459 27484 28151 28153
subst 28144 27509 27477 27545 28154
+ 27460 26341
refl 28156
law 28157
subst 28143 27460 27477 28155 28158
subst 27473 28044 27817 28141 28159
subst 27473 27817 27480 28043 28160
subst 27473 27480 27453 27816 28161
subst 27465 26341 17 27471 28162
subst 27458 27460 584 27461 28163
mp 27454 27455 28164
intro 28165
mp 27451 4319 28166
intro 28167
gen 28168
mp 27446 4319 28169
intro 28170
dne 28171
mp 27443 4319 28172
intro 28173
gen 28174
mp 537 27439 28175
intro 28176
dne 28177
mp 551 27433 28178
intro 28179
intro 28180
intro 28181
gen 28182
gen 28183
gen 28184
gen 28185
gen 28186
mp 561 27426 28187
intro 28188
+ 14351 17
* 738 28190
+ 112 28191
= 28192 1
* 1 9500
* 112 112
* 17 28195
* 1 28196
+ 17 9500
+ 5 28198
+ 28197 28199
+ 28194 28200
+ 20545 28201
+ 64 28202
* 5 28190
+ 28204 112
* 28205 633
+ 28206 17
= 1 28207
= 28207 1
+ 28197 28198
+ 28194 28210
+ 20545 28211
+ 64 28212
+ 28213 5
* 5 11640
* 127 127
* 112 28216
* 5 28217
+ 112 11640
+ 28218 28219
+ 28215 28220
+ 20585 28221
+ 6752 28222
+ 28223 17
= 28224 1
+ 28212 5
+ 64 28226
+ 28222 17
+ 6752 28228
= 28229 21280
= 28228 1
+ 28211 5
+ 20545 28232
+ 28221 17
+ 20585 28234
= 28235 20614
= 28234 1
+ 28210 5
+ 28194 28238
+ 28220 17
+ 28215 28240
+ 28215 1
= 28241 28242
= 28240 1
+ 28198 5
+ 28197 28245
+ 28219 17
+ 28218 28247
+ 28218 1
= 28248 28249
= 28247 1
+ 5 9500
+ 17 28252
+ 112 25
+ 17 113
= 28254 28255
spec 4430 5 4431
spec 28256 9500 28257
+ 17 21264
+ 11640 17
+ 112 28260
= 28261 113
+ 11640 1
+ 1 11640
= 28263 28264
spec 15 9500 4319
spec 28265 5 28266
refl 28259
law 28268
subst 28262 21264 28252 28267 28269
+ 28219 1
+ 112 28263
= 28271 28272
spec 20089 9500 20090
spec 28273 5 28274
subst 28251 28259 28253 28270 28275
subst 28251 28253 28199 28258 28276
refl 28246
law 28278
subst 28250 28245 28199 28277 28279
+ 28220 1
+ 28218 28271
= 28281 28282
* 274 274
* 127 28284
* 17 28285
+ 28286 5
+ 28287 1
+ 28286 8
= 28288 28289
all 28290
spec 23 28197 4319
spec 28291 28198 28292
spec 28283 5 28293
subst 28244 28246 28200 28280 28294
refl 28239
law 28296
subst 28243 28238 28200 28295 28297
+ 28221 1
+ 28215 28281
= 28299 28300
* 17 20556
+ 28302 5
+ 28303 1
+ 28302 8
= 28304 28305
all 28306
spec 23 28194 4319
spec 28307 28210 28308
spec 28301 5 28309
subst 28237 28239 28201 28298 28310
refl 28233
law 28312
subst 28236 28232 28201 28311 28313
+ 28222 1
+ 20585 28299
= 28315 28316
spec 20987 28211 20988
spec 28317 5 28318
subst 28231 28233 28202 28314 28319
refl 28227
law 28321
subst 28230 28226 28202 28320 28322
+ 28223 1
+ 6752 28315
= 28324 28325
spec 22139 28212 22140
spec 28326 5 28327
subst 28225 28227 28203 28323 28328
= 28207 42
= 28206 1
+ 28194 17
+ 64 28332
* 28333 4372
+ 28215 112
+ 6752 28335
* 28336 7781
= 28337 1
+ 64 20545
+ 28339 28211
+ 6752 20585
+ 28341 1
+ 6752 20614
= 28342 28343
spec 22139 20545 22140
spec 28344 28211 28345
* 64 4372
* 28332 4372
+ 28347 28348
* 6752 7781
* 28335 7781
+ 28350 28351
= 28352 1
+ 28339 28348
+ 28341 28351
= 28355 28342
= 28351 1
+ 28194 28197
+ 28358 28198
+ 28215 28218
+ 28360 1
+ 28215 28249
= 28361 28362
spec 28307 28197 28308
spec 28363 28198 28364
* 28194 4372
* 17 4372
+ 28366 28367
* 28215 7781
* 112 7781
+ 28369 28370
= 28371 1
+ 28358 28367
+ 28360 28370
= 28374 28361
= 28370 1
+ 9571 9500
* 112 51
+ 28378 11640
= 28379 28264
spec 53 17 4319
refl 28377
law 28382
subst 28380 9571 17 28381 28383
* 112 231
+ 28378 328
= 28385 28386
spec 9557 51 9558
spec 28387 112 28388
subst 28376 28377 28198 28384 28389
refl 28373
law 28391
subst 28375 28367 28198 28390 28392
+ 1 28370
= 28371 28394
= 28369 1
* 28194 51
* 28194 112
+ 28397 28398
* 28215 51
* 28215 127
+ 28400 28401
= 28402 1
+ 28194 28398
+ 28215 28401
= 28405 28242
= 28401 1
* 9500 112
* 1 28408
* 11640 127
* 5 28410
= 28411 59
* 112 9554
= 11643 28413
spec 9534 112 9535
spec 28414 112 28415
refl 28409
law 28417
subst 28412 28408 28196 28416 28418
* 28215 1
* 5 11643
= 28420 28421
spec 85 9500 10056
spec 28422 112 28423
subst 28407 28409 28197 28419 28424
refl 28404
law 28426
subst 28406 28398 28197 28425 28427
+ 1 28401
= 28402 28429
spec 53 28194 4319
refl 28399
law 28432
subst 28430 28397 28194 28431 28433
subst 28403 28404 28358 28428 28434
* 28215 231
+ 28400 28420
= 28436 28437
* 28302 8
* 28302 5
* 28302 1
+ 28440 28441
= 28439 28442
all 28443
spec 74 28194 4319
spec 28444 51 28445
spec 28438 112 28446
subst 28396 28399 28358 28435 28447
refl 28368
law 28449
subst 28395 28366 28358 28448 28450
subst 28372 28373 28359 28393 28451
* 28335 1
+ 28420 328
= 28453 28454
* 28303 1
+ 28441 59
= 28456 28457
all 28458
spec 80 28194 4319
spec 28459 17 28460
spec 28455 4372 28461
subst 28357 28368 28359 28452 28462
subst 28357 28359 28211 28365 28463
refl 28354
law 28465
subst 28356 28348 28211 28464 28466
+ 1 28351
= 28352 28468
= 28350 1
* 64 51
+ 28471 21211
* 6752 51
+ 28473 21214
= 28474 1
+ 64 21211
+ 6752 21214
= 28477 21280
refl 28476
law 28479
subst 28478 21211 20545 21256 28480
+ 1 21214
= 28474 28482
spec 53 64 4319
refl 28472
law 28485
subst 28483 28471 64 28484 28486
subst 28475 28476 28339 28481 28487
* 6752 231
+ 28473 21252
= 28489 28490
spec 22103 51 22104
spec 28491 112 28492
subst 28470 28472 28339 28488 28493
refl 28349
law 28495
subst 28469 28347 28339 28494 28496
subst 28353 28354 28340 28467 28497
* 28336 1
+ 21252 28453
= 28499 28500
spec 21268 28332 21269
spec 28501 4372 28502
subst 28338 28349 28340 28498 28503
subst 28338 28340 28213 28346 28504
* 28333 373
* 28336 633
= 28507 28499
refl 28506
law 28509
subst 28508 373 4372 4395 28510
= 28206 10944
= 28205 1
+ 64 28194
+ 28514 17
+ 6752 28215
+ 28516 1
+ 6752 28242
= 28517 28518
spec 22139 28194 22140
spec 28519 17 28520
= 28205 4417
= 28204 1
* 1 28252
* 5 25
+ 6752 59
= 28525 28526
spec 73 5 10014
spec 28527 9500 28528
= 28204 59
= 28190 1
= 28190 42
spec 11132 17 11133
refl 517
law 28534
subst 28532 421 9500 28533 28535
subst 28531 21264 28252 28267 28536
refl 520
law 28538
subst 28530 517 28252 28537 28539
subst 28523 28524 28514 28529 28540
refl 521
law 28542
subst 28522 520 28514 28541 28543
subst 28513 28515 28333 28521 28544
refl 522
law 28546
subst 28512 521 28333 28545 28547
subst 28331 28506 28334 28511 28548
subst 28331 28334 28213 28505 28549
refl 523
law 28551
subst 28330 522 28213 28550 28552
subst 28209 28214 28203 28329 28553
subst 28208 523 28203 28554 28552
+ 28197 28252
+ 28194 28556
+ 20545 28557
+ 64 28558
+ 17 28559
+ 17 11640
+ 28218 28561
+ 28215 28562
+ 20585 28563
+ 6752 28564
+ 112 28565
= 28566 1
+ 17 28558
+ 64 28568
+ 112 28564
+ 6752 28570
= 28571 21280
= 28570 1
+ 17 28557
+ 20545 28574
+ 112 28563
+ 20585 28576
= 28577 20614
= 28576 1
+ 17 28556
+ 28194 28580
+ 112 28562
+ 28215 28582
= 28583 28242
= 28582 1
+ 28197 28253
+ 112 28561
+ 28218 28587
= 28588 28249
refl 28586
law 28590
subst 28589 28253 28199 28258 28591
+ 112 28249
+ 28218 113
= 28593 28594
spec 4430 28197 4431
spec 28595 28252 28596
subst 28585 28586 28200 28592 28597
refl 28581
law 28599
subst 28584 28580 28200 28598 28600
+ 112 28242
+ 28215 113
= 28602 28603
spec 4430 28194 4431
spec 28604 28556 28605
subst 28579 28581 28201 28601 28606
refl 28575
law 28608
subst 28578 28574 28201 28607 28609
+ 112 20614
+ 20585 113
= 28611 28612
spec 4430 20545 4431
spec 28613 28557 28614
subst 28573 28575 28202 28610 28615
refl 28569
law 28617
subst 28572 28568 28202 28616 28618
+ 112 21280
+ 6752 113
= 28620 28621
spec 4430 64 4431
spec 28622 28558 28623
subst 28567 28569 28203 28619 28624
= 28192 113
= 28191 1
+ 1 2401
+ 51 28628
* 28629 28252
+ 5 20554
+ 51 28631
* 28632 28561
= 28633 1
+ 20545 28358
+ 64 28635
+ 28252 28636
+ 20585 28360
+ 6752 28638
+ 28561 28639
= 28640 1
+ 28197 9500
+ 28194 28642
+ 20545 28643
+ 64 28644
+ 5 28645
+ 28218 11640
+ 28215 28647
+ 20585 28648
+ 6752 28649
+ 17 28650
= 28651 1
+ 5 28644
+ 64 28653
+ 17 28649
+ 6752 28655
= 28656 21280
= 28655 1
+ 5 28643
+ 20545 28659
+ 17 28648
+ 20585 28661
= 28662 20614
= 28661 1
+ 5 28642
+ 28194 28665
+ 17 28647
+ 28215 28667
= 28668 28242
+ 17 28249
+ 28218 25
= 28670 28671
spec 27848 28197 27849
spec 28672 9500 28673
refl 28666
law 28675
subst 28669 28665 28556 28674 28676
+ 17 28242
+ 28215 25
= 28678 28679
spec 27848 28194 27849
spec 28680 28642 28681
subst 28664 28666 28557 28677 28682
refl 28660
law 28684
subst 28663 28659 28557 28683 28685
+ 17 20614
+ 20585 25
= 28687 28688
spec 27848 20545 27849
spec 28689 28643 28690
subst 28658 28660 28558 28686 28691
refl 28654
law 28693
subst 28657 28653 28558 28692 28694
+ 17 21280
+ 6752 25
= 28696 28697
spec 27848 64 27849
spec 28698 28644 28699
subst 28652 28654 28559 28695 28700
+ 9500 28636
+ 5 28702
+ 11640 28639
+ 17 28704
= 28705 25
= 28704 1
+ 9500 28635
+ 64 28708
+ 11640 28638
+ 6752 28710
= 28711 21280
= 28710 1
+ 9500 28358
+ 20545 28714
+ 11640 28360
+ 20585 28716
= 28717 20614
= 28716 1
+ 9500 28197
+ 28194 28720
+ 11640 28218
+ 28215 28722
= 28723 28242
spec 28265 28197 28266
refl 28721
law 28726
subst 28724 28720 28642 28725 28727
+ 11640 28242
+ 28215 28263
= 28729 28730
+ 20556 8
+ 20556 1
+ 5 28733
= 28732 28734
all 28735
spec 34 9500 4319
spec 28736 28194 28737
spec 28731 28197 28738
subst 28719 28721 28643 28728 28739
refl 28715
law 28741
subst 28718 28714 28643 28740 28742
+ 11640 20614
+ 20585 28263
= 28744 28745
spec 28736 20545 28737
spec 28746 28358 28747
subst 28713 28715 28644 28743 28748
refl 28709
law 28750
subst 28712 28708 28644 28749 28751
+ 11640 21280
+ 6752 28263
= 28753 28754
spec 28736 64 28737
spec 28755 28635 28756
subst 28707 28709 28645 28752 28757
refl 28703
law 28759
subst 28706 28702 28645 28758 28760
+ 28561 1
+ 17 28263
= 28762 28763
spec 27541 9500 27542
spec 28764 28636 28765
subst 28641 28703 28646 28761 28766
subst 28641 28646 28559 28701 28767
* 51 28252
* 28628 28252
+ 28769 28770
* 51 28561
* 28631 28561
+ 28772 28773
= 28774 1
+ 28252 28770
+ 28561 28773
= 28777 28762
= 28773 1
+ 20545 28197
+ 28514 28780
+ 20585 28218
+ 28516 28782
= 28783 1
+ 28194 28780
+ 64 28785
+ 28215 28782
+ 6752 28787
= 28788 21280
+ 28215 20614
+ 20585 28242
= 28790 28791
+ 28302 1
+ 5 28793
= 28305 28794
all 28795
spec 34 28194 4319
spec 28796 20545 28797
spec 28792 28197 28798
refl 28786
law 28800
subst 28789 28785 28635 28799 28801
spec 28519 28780 28520
subst 28784 28786 28636 28802 28803
* 2401 28252
+ 28524 28805
* 5 28561
* 20554 28561
+ 28807 28808
= 28809 1
+ 28514 28805
+ 28516 28808
= 28812 28517
= 28808 1
* 2401 5
* 2401 9500
+ 28815 28816
* 20554 17
* 20554 11640
+ 28818 28819
= 28820 1
+ 20545 28816
+ 20585 28819
= 28823 20614
= 28819 1
* 112 9500
* 1 28826
* 127 11640
* 5 28828
= 28829 59
= 28828 1
* 421 112
* 14351 127
= 28833 11131
refl 28832
law 28835
subst 28834 421 9500 28533 28836
= 1 28833
* 14351 1
* 127 328
= 28839 28840
spec 21033 17 21034
spec 28841 112 28842
subst 28838 28832 28826 28843 28836
subst 28831 28832 28408 28837 28844
subst 28831 28408 28196 28416 28845
refl 28827
law 28847
subst 28830 28826 28196 28846 28848
* 20554 1
* 5 9554
= 28850 28851
spec 85 112 10056
spec 28852 9500 28853
subst 28825 28827 28197 28849 28854
refl 28822
law 28856
subst 28824 28816 28197 28855 28857
+ 1 28819
= 28820 28859
= 28818 1
* 1 148
* 5 146
= 28863 59
refl 28862
law 28865
subst 28864 148 2464 11134 28866
spec 28852 5 28853
subst 28861 28862 20545 28867 28868
refl 28817
law 28870
subst 28860 28815 20545 28869 28871
subst 28821 28822 28780 28858 28872
* 20554 25
+ 28818 28850
= 28874 28875
* 10035 8
* 10035 5
+ 28878 10093
= 28877 28879
all 28880
spec 74 2401 4319
spec 28881 5 28882
spec 28876 9500 28883
subst 28814 28817 28780 28873 28884
refl 28811
law 28886
subst 28813 28805 28780 28885 28887
+ 1 28808
= 28809 28889
refl 28806
law 28891
subst 28890 28524 28514 28529 28892
subst 28810 28811 28781 28888 28893
* 28631 1
+ 59 28850
= 28895 28896
spec 79 2401 27695
spec 28897 28252 28898
subst 28779 28806 28781 28894 28899
subst 28779 28781 28636 28804 28900
refl 28776
law 28902
subst 28778 28770 28636 28901 28903
+ 1 28773
= 28774 28905
= 28772 1
+ 240 9610
* 51 11640
+ 6751 28909
= 28910 1
+ 5 9610
+ 17 28909
= 28913 25
spec 56 9500 4319
refl 28912
law 28916
subst 28914 9610 9500 28915 28917
+ 1 28909
= 28910 28919
refl 28908
law 28921
subst 28920 240 5 6756 28922
subst 28911 28912 28252 28918 28923
* 51 25
+ 6751 55
= 28925 28926
spec 21190 5 21191
spec 28927 9500 28928
subst 28907 28908 28252 28924 28929
refl 28771
law 28931
subst 28906 28769 28252 28930 28932
subst 28775 28776 28637 28904 28933
* 28632 1
+ 55 28895
= 28935 28936
spec 6763 28628 6764
spec 28937 28252 28938
subst 28634 28771 28637 28934 28939
subst 28634 28637 28559 28768 28940
* 28629 517
* 28632 28190
= 28943 28935
refl 28942
law 28945
subst 28944 517 28252 28537 28946
* 1 28190
= 28191 28948
= 738 1
+ 28628 51
+ 28631 51
= 28952 1
+ 51 2401
+ 1 28954
+ 5 231
= 28956 4463
spec 34 1 4319
spec 33 51 28958
spec 28957 2401 28959
+ 2401 51
+ 1 28961
+ 20554 51
+ 5 28963
= 28964 8
+ 20554 1
+ 1 20554
= 28966 28967
spec 15 2401 4319
spec 28968 51 28969
refl 28962
law 28971
subst 28965 28961 28954 28970 28972
+ 28631 1
+ 5 28966
= 28974 28975
spec 22 2401 27582
spec 28976 51 28977
subst 28953 28962 28955 28973 28978
subst 28953 28955 28629 28960 28979
s 28628
= 1 28952
+ 28628 0
s 28983
+ 28631 0
s 28985
= 28986 193
add0 28628
law 28988
refl 28984
law 28990
subst 28987 28983 28628 28989 28991
addS 28628 0
law 28993
subst 28953 28984 28981 28992 28994
refl 28951
law 28996
subst 28982 28951 28981 28995 28997
= 738 193
= 640 1
* 4372 1
* 7781 5
= 29002 1
+ 55 328
+ 240 9530
= 29005 1
+ 1 328
+ 5 9530
= 29008 8
spec 11132 1 11133
refl 29007
law 29011
subst 29009 328 2401 29010 29012
+ 1 9530
= 29005 29014
refl 29004
law 29016
subst 29015 55 1 21689 29017
subst 29006 29007 28628 29013 29018
spec 11146 1 11147
subst 29003 29004 28628 29019 29020
= 640 64
refl 378
law 29023
subst 29022 373 4372 4395 29024
subst 29000 29001 28628 29021 29025
refl 516
law 29027
subst 28999 378 28628 29026 29028
subst 28950 28981 28951 28998 29029
subst 28950 28951 28629 28980 29030
refl 518
law 29032
subst 28949 516 28629 29031 29033
subst 28627 28942 28630 28947 29034
subst 28627 28630 28559 28941 29035
refl 519
law 29037
subst 28626 518 28559 29036 29038
subst 28193 28560 28203 28625 29039
subst 28193 28203 523 28555 29040
gen 29041
gen 29042
gen 29043
gen 29044
mp 528 28189 29045
intro 29046
imp 495 27043
all 29048
imp 29049 89
all 29050
imp 29051 89
imp 204 29052
all 29053
spec 29053 1 4319
spec 92 1 4319
mp 92 29055 29056
intro 29057
imp 377 27043
all 29059
imp 29060 89
all 29061
imp 29062 89
imp 451 29063
imp 29053 29064
all 29065
imp 1340 506
all 29067
imp 29068 89
all 29069
imp 29070 89
imp 97 29071
ind 29053
* 6 112
s 29074
* 29075 1
* 260 0
s 29077
= 29076 29078
imp 29079 89
all 29080
imp 29081 89
imp 1340 29082
all 29083
spec 29069 0 4319
spec 181 1 4319
imp 97 186
imp 258 29087
all 23456
spec 125 193 4319
spec 29089 0 29090
spec 29088 1 29091
mp 1340 29092 4319
mp 97 29093 17167
mp 180 29086 29094
intro 29095
dne 29096
intro 29097
gen 29098
mp 29084 29085 29099
intro 29100
intro 29101
mp 29072 29073 29102
spec 26300 5 26301
mp 102 29104 26303
mp 451 29105 4319
mp 204 4319 29106
* 25804 17
s 29108
= 27053 29109
imp 29110 89
all 29111
imp 29112 89
imp 4541 29113
all 29114
imp 29115 89
all 29116
imp 29117 89
* 456 5
= 29119 27226
imp 29120 89
all 29121
imp 29122 89
imp 29123 89
all 29124
* 586 5
= 29126 27237
imp 29127 89
all 29128
imp 29129 89
imp 29130 89
all 29131
imp 29132 89
imp 2654 29133
imp 18385 29134
imp 25802 29135
imp 4643 29136
imp 25398 25848
imp 235 29138
all 29139
* 757 5
s 27262
= 29141 29142
imp 29143 89
all 29144
imp 29145 89
imp 29146 89
all 29147
imp 29148 89
imp 451 29149
imp 8801 29150
imp 29140 29151
imp 4647 29152
all 29153
= 59 762
imp 29155 89
all 29156
imp 29157 89
imp 436 29158
imp 235 29159
all 29160
* 790 5
* 25132 1
s 29163
= 29162 29164
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
all 29169
imp 29170 89
imp 451 29171
imp 447 29172
imp 29161 29173
imp 4820 29174
all 29175
all 29176
spec 472 112 4319
spec 29177 17 29178
spec 29154 17 29179
spec 29137 5 29180
mp 432 29181 4319
mp 443 29182 4319
spec 92 17 4319
mp 18329 29183 29184
mp 812 29185 4319
* 27366 17
s 29187
= 27394 29188
imp 29189 89
all 29190
imp 29191 89
imp 4744 29192
all 29193
imp 29194 89
all 29195
imp 29196 89
* 26053 1
* 26084 17
s 29199
= 29198 29200
imp 29201 89
all 29202
imp 29203 89
imp 3480 29204
all 29205
imp 29206 89
all 29207
imp 29208 89
* 127 29188
+ 29210 17
* 27366 29211
s 29212
= 27394 29213
imp 29214 89
all 29215
imp 29216 89
imp 4744 29217
all 29218
* 17 27226
+ 29220 1
spec 29207 29221 4319
* 790 1
= 29223 5
imp 29224 89
all 29225
imp 29226 89
s 27466
* 27102 29228
* 112 29228
+ 29230 5
* 25804 29231
s 29232
= 1 29213
* 27366 1
s 29235
* 127 29236
+ 29237 1
* 27366 29238
s 29239
* 27368 29236
= 29240 29241
* 26084 1
s 29243
* 5 29244
+ 29245 1
* 26084 29246
s 29247
* 26084 5
s 29249
* 29250 29244
= 29248 29251
all 29252
spec 483 25804 4319
spec 29253 112 29254
spec 29242 5 29255
refl 29233
law 29257
subst 29234 29233 29229 29256 29258
imp 9047 89
* 27368 29188
= 27394 29261
imp 29262 89
all 29263
imp 29264 89
* 26084 274
s 29266
= 29223 29267
imp 29268 89
all 29269
imp 29270 89
* 29267 5
= 29223 29272
imp 29273 89
all 29274
imp 29275 89
imp 29271 29276
= 27318 17
imp 29278 89
all 29279
imp 29280 89
= 27318 69
imp 29282 89
all 29283
imp 29284 89
imp 29281 29285
all 29286
* 193 584
s 29288
spec 339 29289 4319
spec 29287 27102 29290
spec 29277 29228 29291
= 29198 29267
imp 29293 89
all 29294
imp 29295 89
imp 2852 29296
spec 29297 1 4319
spec 209 127 26999
spec 342 1 4319
spec 341 127 29300
mp 4744 29301 4319
mp 8754 29299 29302
mp 29260 29303 4319
mp 2246 29298 29304
mp 27398 29292 29305
mp 29265 4319 29306
intro 29307
* 26084 112
s 29309
* 29267 29310
= 29198 29311
imp 29312 89
all 29313
imp 29314 89
subst 6513 1 127 4319 6550
* 861 762
s 29317
* 29318 1
= 29319 5
imp 29320 89
all 29321
imp 29322 89
* 29228 27102
= 1 29261
* 27368 1
* 1 27368
= 29326 29327
spec 66 27102 4319
spec 29328 29228 29329
refl 29229
law 29331
subst 29325 29229 29324 29330 29332
* 25102 1
= 29334 29188
imp 29335 89
all 29336
imp 29337 89
= 29319 29310
imp 29339 89
all 29340
imp 29341 89
* 29310 5
= 29319 29343
imp 29344 89
all 29345
imp 29346 89
imp 29342 29347
* 1048 795
s 29349
* 29350 1
= 29351 17
imp 29352 89
all 29353
imp 29354 89
= 29351 69
imp 29356 89
all 29357
imp 29358 89
imp 29355 29359
all 29360
spec 339 25073 4319
spec 29361 29228 29362
spec 29348 27102 29363
* 25073 17
= 29365 29228
spec 29336 17 4319
mp 29366 29367 4319
intro 29368
mp 29338 29364 29369
subst 29323 29324 29229 29333 29370
subst 29315 127 1 29316 29371
mp 29265 4319 29372
intro 29373
mp 29260 29308 29374
intro 29375
dne 29376
subst 29227 29229 29233 29259 29377
intro 29378
gen 29379
mp 29219 29222 29380
intro 29381
mp 29209 4319 29382
intro 29383
gen 29384
mp 29122 4319 29385
intro 29386
dne 29387
mp 29197 4319 29388
intro 29389
gen 29390
mp 29125 29186 29391
intro 29392
dne 29393
mp 29118 4319 29394
intro 29395
gen 29396
mp 29051 29107 29397
intro 29398
dne 29399
intro 29400
intro 29401
gen 29402
mp 29066 29103 29403
mp 29054 29058 29404
intro 29405
intro 29406
gen 29407
gen 29408
mp 515 29047 29409
intro 29410
* 17 15587
+ 29412 5
* 112 29413
s 29414
= 29415 1
* 17 17
* 5 29417
* 1 29418
+ 6730 6752
+ 29419 29420
+ 51 29421
s 421
* 29423 15587
= 1 29424
= 29424 1
+ 51 6752
+ 51 6730
* 29427 29428
+ 51 9500
* 29430 15621
= 29431 1
+ 29419 6752
+ 29428 29433
* 5 28196
+ 29435 9500
+ 15621 29436
= 29437 1
+ 6730 29433
+ 51 29439
+ 2464 29436
+ 51 29441
= 29442 231
+ 29435 1
+ 2464 29444
+ 29435 10049
= 29445 29446
+ 15625 8
+ 5 15626
= 29448 29449
all 29450
spec 34 6730 4319
spec 29451 29419 29452
spec 29447 6752 29453
refl 29440
law 29455
subst 29443 29439 29421 29454 29456
+ 15621 1
+ 51 10049
= 29458 29459
spec 4465 6730 4466
spec 29460 29433 29461
subst 29438 29440 29422 29457 29462
* 51 29428
* 6752 29428
+ 29464 29465
* 51 15621
* 9500 15621
+ 29467 29468
= 29469 1
+ 29428 29465
+ 15621 29468
= 29472 29458
= 29468 1
+ 6752 29419
+ 1 9500
= 9502 29476
spec 15 6752 4319
spec 29477 29419 29478
* 6752 6730
+ 28473 29480
* 9500 51
* 9500 2464
+ 29482 29483
= 29484 1
+ 6752 29480
+ 9500 29483
= 29487 9502
= 29483 1
* 1 29417
* 5 29490
* 5 28195
* 17 29492
= 29493 1
* 64 29417
spec 21254 29417 21255
* 59 29417
* 69 28195
* 1 28195
= 29498 29499
refl 29497
law 29501
subst 29500 59 64 21290 29502
= 1 29498
spec 84 29417 21295
subst 29504 29497 29491 29505 29502
subst 29494 29497 29495 29503 29506
subst 29494 29495 29419 29496 29507
* 17 6730
* 5 29509
* 112 2464
* 17 29511
= 29512 70
= 29511 1
* 6730 17
spec 10055 17 10057
* 70 17
* 148 112
= 29518 2401
refl 29517
law 29520
subst 29519 70 6730 10062 29521
= 1 29518
spec 9511 17 10067
subst 29523 29517 29509 29524 29521
subst 29514 29517 29515 29522 29525
subst 29514 29515 29490 29516 29526
refl 29510
law 29528
subst 29513 29509 29490 29527 29529
spec 9508 6730 9514
subst 29489 29510 29491 29530 29531
subst 29489 29491 29419 29508 29532
refl 29486
law 29534
subst 29488 29480 29419 29533 29535
+ 1 29483
= 29484 29537
spec 53 6752 4319
refl 29481
law 29540
subst 29538 28473 6752 29539 29541
subst 29485 29486 29475 29536 29542
* 9500 231
+ 29482 9506
= 29544 29545
* 11640 8
* 11640 5
+ 29548 11643
= 29547 29549
all 29550
spec 74 6752 4319
spec 29551 51 29552
spec 29546 6730 29553
subst 29474 29481 29475 29543 29554
subst 29474 29475 29433 29479 29555
refl 29471
law 29557
subst 29473 29465 29433 29556 29558
+ 1 29468
= 29469 29560
= 29467 1
* 51 6730
+ 14931 29563
* 51 2464
+ 14931 29565
= 29566 1
+ 51 29563
+ 51 29565
= 29569 231
spec 56 6730 4319
refl 29568
law 29572
subst 29570 29563 6730 29571 29573
+ 1 29565
= 29566 29575
refl 29564
law 29577
subst 29576 14931 51 14932 29578
subst 29567 29568 29428 29574 29579
* 51 231
+ 14931 55
= 29581 29582
spec 21190 51 21191
spec 29583 6730 29584
subst 29562 29564 29428 29580 29585
refl 29466
law 29587
subst 29561 29464 29428 29586 29588
subst 29470 29471 29434 29559 29589
* 29430 1
+ 55 9506
= 29591 29592
spec 6763 6752 6764
spec 29593 29428 29594
subst 29432 29466 29434 29590 29595
subst 29432 29434 29422 29463 29596
* 29427 474
* 29430 15587
= 29599 29591
= 15587 1
+ 6730 51
= 10049 10799
spec 15 6730 4319
spec 29603 51 29604
s 6730
= 1 15624
= 15624 1
+ 6730 0
s 29609
= 15642 193
add0 6730
law 29612
refl 29610
law 29614
subst 29611 29609 6730 29613 29615
addS 6730 0
law 29617
subst 29608 29610 29606 29616 29618
refl 29602
law 29620
subst 29607 29602 29606 29619 29621
= 15587 193
refl 474
law 29624
subst 29623 70 6730 10062 29625
subst 29601 29606 29602 29622 29626
subst 29601 29602 29428 29605 29627
refl 29598
law 29629
subst 29600 474 29428 29628 29630
* 1 15587
= 29424 29632
= 29423 1
+ 6752 51
spec 29477 51 29478
s 6752
+ 9500 51
= 1 29638
= 29638 1
+ 6752 0
s 29641
+ 9500 0
s 29643
= 29644 193
add0 6752
law 29646
refl 29642
law 29648
subst 29645 29641 6752 29647 29649
addS 6752 0
law 29651
subst 29640 29642 29637 29650 29652
refl 29635
law 29654
subst 29639 29635 29637 29653 29655
= 29423 193
refl 479
law 29658
subst 29657 69 6752 9522 29659
subst 29634 29637 29635 29656 29660
subst 29634 29635 29427 29636 29661
refl 480
law 29663
subst 29633 479 29427 29662 29664
subst 29426 29598 29429 29631 29665
subst 29426 29429 29422 29597 29666
subst 29425 480 29422 29667 29664
+ 29421 51
+ 2464 9500
+ 29435 29670
+ 29671 51
= 29672 1
+ 51 29420
+ 29419 29674
+ 29435 231
+ 51 29444
= 29676 29677
* 17 28217
+ 29679 8
+ 29679 1
+ 5 29681
= 29680 29682
all 29683
spec 34 29419 4319
spec 29684 51 29685
spec 29678 29420 29686
+ 29420 51
+ 29419 29688
+ 29670 51
+ 29435 29690
= 29691 29444
= 29690 1
+ 6730 29427
+ 2464 231
= 29695 29459
spec 29451 51 29452
spec 29696 6752 29697
+ 6730 29635
+ 2464 29638
= 29700 10049
refl 29699
law 29702
subst 29701 29635 29427 29636 29703
+ 29670 1
+ 2464 9502
= 29705 29706
+ 15625 5
+ 29708 1
= 29709 29448
all 29710
spec 23 6730 4319
spec 29711 6752 29712
spec 29707 51 29713
subst 29693 29699 29694 29704 29714
subst 29693 29694 29674 29698 29715
refl 29689
law 29717
subst 29692 29688 29674 29716 29718
+ 29671 1
+ 29435 29705
= 29720 29721
+ 29679 5
+ 29723 1
= 29724 29680
all 29725
spec 23 29419 4319
spec 29726 29420 29727
spec 29722 51 29728
subst 29673 29689 29675 29719 29729
subst 29673 29675 29422 29687 29730
s 29421
= 1 29672
+ 29421 0
s 29734
+ 29671 0
s 29736
= 29737 193
add0 29421
law 29739
refl 29735
law 29741
subst 29738 29734 29421 29740 29742
addS 29421 0
law 29744
subst 29673 29735 29732 29743 29745
refl 29669
law 29747
subst 29733 29669 29732 29746 29748
= 29415 193
= 29414 1
* 1 6752
+ 29752 5
+ 1 29753
* 17 29754
* 5 9500
+ 29756 17
+ 5 29757
* 112 29758
= 29759 1
* 17 29753
+ 70 29761
* 112 29757
+ 148 29763
= 29764 1
+ 6730 29761
+ 2464 29763
= 29767 10049
= 29763 1
* 17 29752
+ 29770 69
* 112 29756
+ 29772 421
= 29773 1
+ 29419 69
+ 29435 421
= 29776 29444
refl 29775
law 29778
subst 29777 69 6752 9522 29779
+ 1 421
= 29773 29781
= 29772 1
* 17 6752
* 1 29784
* 5 28826
= 29786 59
= 28826 1
* 6752 17
spec 9508 17 9514
* 69 17
= 28832 2401
refl 29791
law 29793
subst 29792 69 6752 9522 29794
= 1 28832
spec 9529 17 9536
subst 29796 29791 29784 29797 29794
subst 29788 29791 29789 29795 29798
subst 29788 29789 29418 29790 29799
refl 29785
law 29801
subst 29787 29784 29418 29800 29802
* 6730 6752
spec 10055 6752 10057
* 70 6752
* 148 9500
= 29807 28194
refl 29806
law 29809
subst 29808 70 6730 10062 29810
= 1 29807
spec 9511 6752 10067
subst 29812 29806 29770 29813 29810
subst 29783 29806 29804 29811 29814
subst 29783 29804 29785 29805 29815
subst 29783 29785 29419 29803 29816
refl 29771
law 29818
subst 29782 29770 29419 29817 29819
subst 29774 29775 29433 29780 29820
+ 29756 1
* 112 29822
+ 29772 328
= 29823 29824
spec 9557 29752 9558
spec 29825 5 29826
subst 29769 29771 29433 29821 29827
refl 29766
law 29829
subst 29768 29761 29433 29828 29830
+ 1 29763
= 29764 29832
refl 29762
law 29834
subst 29833 70 6730 10062 29835
subst 29765 29766 29439 29831 29836
spec 9584 29753 10081
subst 29760 29762 29439 29837 29838
subst 29760 29439 29421 29454 29839
= 29414 328
= 29413 1
+ 29753 1
+ 29757 5
= 29844 1
+ 29752 13
+ 29756 8
+ 5 29822
= 29847 29848
* 17 11640
+ 29850 8
+ 29850 1
+ 5 29852
= 29851 29853
all 29854
spec 34 29752 4319
spec 29855 1 29856
spec 29849 5 29857
+ 29752 8
+ 29756 18
= 29860 29822
refl 29859
law 29862
subst 29861 8 13 27806 29863
+ 29757 1
+ 29756 25
= 29865 29866
+ 29850 5
+ 29868 1
= 29869 29851
all 29870
spec 23 29752 4319
spec 29871 5 29872
spec 29867 1 29873
subst 29845 29859 29846 29864 29874
subst 29845 29846 29754 29858 29875
= 29413 13
= 29412 1
* 5 29428
* 17 15621
= 29880 1
+ 5 29752
spec 6747 29752 6748
* 5 6730
+ 9569 29884
* 17 2464
+ 9571 29886
= 29887 1
+ 5 29884
+ 17 29886
= 29890 25
= 29886 1
* 64 17
spec 21254 17 21255
* 59 17
* 69 112
= 29896 2401
refl 29895
law 29898
subst 29897 59 64 21290 29899
= 1 29896
spec 84 17 21295
subst 29901 29895 29884 29902 29899
subst 29892 29895 29893 29900 29903
subst 29892 29893 29752 29894 29904
refl 29889
law 29906
subst 29891 29884 29752 29905 29907
+ 1 29886
= 29887 29909
refl 29885
law 29911
subst 29910 9569 5 9575 29912
subst 29888 29889 29882 29908 29913
spec 9581 6730 9587
subst 29881 29885 29882 29914 29915
subst 29881 29882 29753 29883 29916
= 29412 70
refl 475
law 29919
subst 29918 474 29428 29628 29920
subst 29878 29879 29753 29917 29921
refl 476
law 29923
subst 29877 475 29753 29922 29924
subst 29842 29843 29754 29876 29925
refl 477
law 29927
subst 29841 476 29754 29926 29928
subst 29751 29755 29421 29840 29929
refl 478
law 29931
subst 29750 477 29421 29930 29932
subst 29416 29732 29669 29749 29933
subst 29416 29669 29422 29731 29934
subst 29416 29422 480 29668 29935
gen 29936
gen 29937
gen 29938
mp 484 29411 29939
intro 29940
* 23912 5
* 25073 1
s 29943
= 29942 29944
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
all 29949
imp 29950 89
= 58 274
imp 29952 89
all 29953
spec 25801 193 4319
spec 314 1 4319
mp 314 29955 29956
imp 707 186
imp 14756 29958
spec 29089 17 29090
spec 29959 112 29960
+ 193 5
= 29962 17
spec 493 5 4319
+ 6 17
= 29965 1
+ 51 13
+ 168 5
= 1 29968
= 29968 1
+ 4406 5
= 29971 1
+ 51 18
= 29973 231
refl 4463
law 29975
subst 29974 8 13 27806 29976
+ 4406 1
+ 51 25
= 29978 29979
spec 4465 5 4466
spec 29980 1 29981
subst 29972 4463 29967 29977 29982
= 29968 13
= 168 1
spec 6747 51 6748
= 1 3163
= 3163 1
= 8420 193
refl 6784
law 29990
subst 29989 6783 5 18893 29991
addS 5 0
law 29993
subst 29988 6784 6 29992 29994
refl 6731
law 29996
subst 29987 6731 6 29995 29997
subst 29985 6731 4461 29986 29998
refl 7
law 30000
subst 29984 6 4461 29999 30001
subst 29970 4462 29967 29983 30002
subst 29969 7 29967 30003 30001
+ 231 5
spec 4465 1 4466
spec 4464 5 30006
= 29965 42
refl 29962
law 30009
subst 30008 193 231 6797 30010
subst 29966 30005 29967 30007 30011
subst 29966 29967 7 30004 30012
subst 29966 7 17 4319 30013
mp 29963 29964 30014
intro 30015
mp 495 29961 30016
mp 1880 30017 4319
mp 2654 29957 30018
* 25939 5
s 29334
= 30020 30021
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
* 23912 1
* 23911 23911
* 23911 30030
s 30031
= 30029 30032
imp 30033 89
all 30034
= 231 23911
imp 30036 89
all 30037
imp 30038 89
spec 419 452 4319
spec 19243 274 19244
mp 19237 30041 8220
mp 4647 30042 4319
mp 30039 30040 30043
* 635 762
s 30045
* 30046 5
s 29319
= 30047 30048
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
* 633 25938
* 10786 30056
+ 30057 5
* 25939 30058
= 30059 30021
imp 30060 89
all 30061
imp 30062 89
* 373 23911
* 3037 30064
+ 30065 1
spec 30053 30066 4319
* 23912 30066
* 25073 30065
s 30069
= 30068 30070
spec 30061 30065 4319
= 30059 1
* 23912 30065
+ 30074 30029
* 25939 30057
+ 30076 30020
= 30077 1
+ 30074 30032
* 25938 25938
* 25938 30080
s 30081
+ 30076 30082
= 30083 1
* 585 30065
s 30085
+ 30074 30086
* 25011 30057
s 30088
+ 30076 30089
= 30090 1
+ 23912 585
* 30092 30065
s 30093
+ 25939 25011
* 30095 30057
s 30096
* 1 30057
s 30098
= 30097 30099
= 1 25102
= 25102 1
+ 373 168
* 30103 584
s 30104
+ 633 373
* 30106 591
s 30107
= 30108 1
+ 23911 585
s 30110
= 1 30095
+ 25939 1
+ 25938 1
s 30114
= 30113 30115
spec 11 23911 4319
spec 30116 585 30117
refl 30092
law 30119
subst 30112 30092 30111 30118 30120
= 30108 193
* 30106 1
+ 643 378
= 30123 30124
+ 635 5
* 30126 1
+ 19370 59
= 30127 30128
all 30129
spec 80 373 4319
spec 30130 168 30131
spec 30125 584 30132
refl 30105
law 30134
subst 30122 30104 30110 30133 30135
subst 30109 30111 30092 30121 30136
s 9518
= 25102 30138
s 1565
= 1 30106
addS 373 17
law 30142
refl 30103
law 30144
subst 30141 30103 30140 30143 30145
= 635 193
+ 633 112
= 1 30148
refl 1565
law 30150
subst 30149 1565 127 4319 30151
refl 633
law 30153
subst 30147 127 1565 30152 30154
subst 27776 30140 30103 30146 30155
refl 25073
law 30157
subst 30139 633 30103 30156 30158
subst 30102 30105 30092 30137 30159
subst 30101 25073 30092 30160 30158
refl 30094
law 30162
subst 30100 30092 25073 30161 30163
+ 30074 30085
s 30165
+ 30076 30088
s 30167
= 30168 193
= 1 30096
* 30095 1
* 25939 1
* 25011 1
+ 30172 30173
= 30171 30174
+ 30046 5
* 30176 1
* 30046 1
+ 30178 59
= 30177 30179
all 30180
spec 80 23912 4319
spec 30181 585 30182
spec 30175 30065 30183
refl 30093
law 30185
subst 30170 30093 30165 30184 30186
refl 30166
law 30188
subst 30169 30165 30093 30187 30189
addS 30074 30085
law 30191
subst 30091 30166 30094 30190 30192
subst 30091 30094 30070 30164 30193
+ 30076 193
= 30083 30195
= 1 30088
= 30088 1
* 168 3037
* 584 30064
* 30199 30200
* 591 30056
* 1 30202
= 30203 30081
* 373 10786
= 1 30205
= 30205 1
* 373 909
* 633 23676
= 30209 643
refl 30208
law 30211
subst 30210 909 584 4319 30212
+ 29756 2464
+ 6752 30214
+ 5 30215
= 1 30209
= 30209 1
+ 5 6752
* 4372 30219
* 7781 28198
= 30221 1
+ 30219 30214
+ 28198 1
+ 17 9502
= 30224 30225
spec 27541 6752 27542
spec 30226 30214 30227
* 51 30219
* 112 30219
+ 30229 30230
* 51 28198
* 127 28198
+ 30232 30233
= 30234 1
+ 30219 30230
+ 28198 30233
= 30237 30224
= 30233 1
+ 2464 29756
spec 15628 29756 15629
* 112 6752
+ 148 30242
* 127 9500
+ 146 30244
= 30245 1
+ 2464 30242
+ 15625 30244
= 30248 15626
= 30244 1
* 5 421
* 17 14351
= 30252 70
refl 30251
law 30254
subst 30253 421 9500 28533 30255
* 2464 17
* 15625 1
* 17 9554
= 30258 30259
spec 9512 112 9513
spec 30260 17 30261
* 148 17
* 146 112
= 30264 2401
refl 30263
law 30266
subst 30265 148 2464 11134 30267
= 1 30264
* 146 1
* 127 70
= 30270 30271
spec 21033 5 21034
spec 30272 17 30273
subst 30269 30263 30242 30274 30267
subst 30250 30263 30257 30268 30275
subst 30250 30257 30251 30262 30276
subst 30250 30251 29756 30256 30277
refl 30247
law 30279
subst 30249 30242 29756 30278 30280
+ 1 30244
= 30245 30282
refl 30243
law 30284
subst 30283 148 2464 11134 30285
subst 30246 30247 30240 30281 30286
* 127 25
+ 146 9554
= 30288 30289
* 274 8
+ 5262 10102
= 30291 30292
all 30293
spec 74 112 4319
spec 30294 5 30295
spec 30290 6752 30296
subst 30239 30243 30240 30287 30297
subst 30239 30240 30214 30241 30298
refl 30236
law 30300
subst 30238 30230 30214 30299 30301
+ 1 30233
= 30234 30303
= 30232 1
+ 240 9607
+ 6751 9610
= 30307 1
+ 5 9607
+ 17 9610
= 30310 25
refl 30309
law 30312
subst 30311 9607 6752 9664 30313
+ 1 9610
= 30307 30315
refl 30306
law 30317
subst 30316 240 5 6756 30318
subst 30308 30309 30219 30314 30319
spec 28927 6752 28928
subst 30305 30306 30219 30320 30321
refl 30231
law 30323
subst 30304 30229 30219 30322 30324
subst 30235 30236 30223 30302 30325
spec 11146 30219 11147
subst 30222 30231 30223 30326 30327
subst 30222 30223 30216 30228 30328
* 4372 909
* 7781 23676
= 30331 11144
= 23676 1
* 4406 5
* 4372 17
= 30335 1
+ 240 69
+ 6751 421
= 30338 1
+ 5 69
+ 17 421
= 30341 25
refl 30340
law 30343
subst 30342 69 6752 9522 30344
= 30338 29781
refl 30337
law 30347
subst 30346 240 5 6756 30348
subst 30339 30340 30219 30345 30349
= 29001 29004
spec 6763 17 6764
spec 30351 5 30352
subst 30336 30337 30219 30350 30353
= 23676 6730
refl 909
law 30356
subst 30355 168 4406 8433 30357
subst 30333 30334 30219 30354 30358
refl 30330
law 30360
subst 30332 909 30219 30359 30361
* 1 23676
= 30209 30363
subst 30364 373 4372 4395 30212
subst 30218 30330 30220 30362 30365
subst 30218 30220 30216 30329 30366
subst 30217 30208 30216 30367 30212
* 4406 11120
+ 17 15625
* 4372 30370
= 30371 1
+ 6752 29756
+ 11120 30373
+ 9500 29850
+ 30370 30375
= 30376 1
+ 2464 30373
+ 5 30378
+ 15625 30375
+ 17 30380
= 30381 25
= 30380 1
+ 6752 30240
+ 15625 29850
+ 9500 30385
= 30386 9502
refl 30384
law 30388
subst 30387 30240 30214 30241 30389
+ 15625 9502
+ 9500 15626
= 30391 30392
+ 869 8
+ 869 1
+ 5 30395
= 30394 30396
all 30397
spec 34 2464 4319
spec 30398 6752 30399
spec 30393 29756 30400
subst 30383 30384 30215 30390 30401
refl 30379
law 30403
subst 30382 30378 30215 30402 30404
+ 30370 1
+ 17 15626
= 30406 30407
spec 27541 2464 27542
spec 30408 30373 30409
subst 30377 30379 30216 30405 30410
* 51 11120
* 17 11120
+ 30412 30413
* 51 30370
* 112 30370
+ 30415 30416
= 30417 1
+ 11120 30413
+ 30370 30416
= 30420 30406
= 30416 1
+ 69 29886
* 112 15625
+ 421 30424
= 30425 1
+ 6752 29886
+ 9500 30424
= 30428 9502
= 30424 1
* 6752 112
spec 9508 112 9514
* 421 127
= 30433 11131
refl 29896
law 30435
subst 30434 69 6752 9522 30436
= 1 30433
spec 9529 112 9536
subst 30438 29896 29886 30439 30436
subst 30430 29896 30431 30437 30440
subst 30430 30431 29756 30432 30441
refl 30427
law 30443
subst 30429 29886 29756 30442 30444
+ 1 30424
= 30425 30446
refl 30423
law 30448
subst 30447 69 6752 9522 30449
subst 30426 30427 30373 30445 30450
spec 9552 2464 9559
subst 30422 30423 30373 30451 30452
refl 30419
law 30454
subst 30421 30413 30373 30453 30455
+ 1 30416
= 30417 30457
= 30415 1
+ 240 29565
* 51 15625
+ 6751 30461
= 30462 1
+ 5 29565
+ 17 30461
= 30465 25
spec 56 2464 4319
refl 30464
law 30468
subst 30466 29565 2464 30467 30469
+ 1 30461
= 30462 30471
refl 30460
law 30473
subst 30472 240 5 6756 30474
subst 30463 30464 11120 30470 30475
spec 28927 2464 28928
subst 30459 30460 11120 30476 30477
refl 30414
law 30479
subst 30458 30412 11120 30478 30480
subst 30418 30419 30374 30456 30481
spec 30351 11120 30352
subst 30372 30414 30374 30482 30483
subst 30372 30374 30216 30411 30484
* 4406 3037
* 4372 10786
= 30487 29001
refl 30486
law 30489
subst 30488 3037 11120 11154 30490
* 1 10786
= 30205 30492
refl 30199
law 30494
subst 30493 168 4406 8433 30495
subst 30207 30486 30369 30491 30496
subst 30207 30369 30216 30485 30497
subst 30207 30216 30208 30368 30498
subst 30207 30208 23911 30213 30499
subst 30206 30199 23911 30500 30495
* 25938 1
= 30502 30081
= 1 30202
= 30202 1
* 584 373
* 30506 23911
* 591 633
* 30508 25938
* 1 25938
= 30509 30510
spec 9622 373 9623
refl 30507
law 30513
subst 30511 30506 23911 30512 30514
= 1 30509
* 30508 1
* 591 643
= 30517 30518
spec 9651 373 9652
spec 30519 23911 30520
subst 30516 30507 30200 30521 30514
subst 30505 30507 30030 30515 30522
refl 30200
law 30524
subst 30504 30200 30030 30523 30525
refl 30031
law 30527
subst 30503 30030 30200 30526 30528
subst 30204 23911 30199 30501 30529
* 10786 1
* 25011 30531
* 30205 9621
= 30532 30533
* 25057 59
* 640 11426
= 30535 30536
all 30537
* 9029 59
* 1486 70
= 30539 30540
all 30541
all 30542
spec 427 168 4319
spec 30543 584 30544
spec 30538 3037 30545
spec 30534 30064 30546
subst 30198 30201 30031 30530 30547
refl 30085
law 30549
subst 30197 30085 30031 30548 30550
refl 30079
law 30552
subst 30196 30031 30085 30551 30553
subst 30084 30087 30070 30194 30554
+ 30076 1
= 30077 30556
refl 30075
law 30558
subst 30557 30029 30032 4319 30559
subst 30078 30079 30070 30555 30560
+ 30057 1
* 25939 30562
+ 30076 30172
= 30563 30564
* 30046 8
+ 30047 30178
= 30566 30567
all 30568
spec 74 23912 4319
spec 30569 30065 30570
spec 30565 1 30571
subst 30073 30075 30070 30561 30572
mp 30071 30072 30573
intro 30574
mp 30063 30067 30575
intro 30576
mp 30055 4319 30577
intro 30578
gen 30579
mp 30035 30044 30580
intro 30581
dne 30582
mp 30028 4319 30583
intro 30584
gen 30585
mp 29954 30019 30586
intro 30587
dne 30588
mp 29951 4319 30589
intro 30590
gen 30591
mp 450 4319 30592
intro 30593
dne 30594
intro 30595
intro 30596
intro 30597
intro 30598
gen 30599
gen 30600
gen 30601
gen 30602
mp 473 29941 30603
intro 30604
* 14351 69
= 30606 1
* 112 83
* 112 69
* 127 30609
= 30610 1
* 112 21253
* 146 148
= 1 30613
spec 30272 70 30273
refl 423
law 30616
subst 30614 423 30612 30615 30617
= 30610 9554
= 30609 1
* 17 148
= 1 30621
= 30621 1
= 30621 70
refl 21253
law 30625
subst 30624 70 6730 10062 30626
subst 30623 29884 29752 29905 30627
subst 30622 21253 29752 30628 30626
* 17 64
= 30242 1
* 1 69
= 30251 59
refl 30632
law 30634
subst 30633 69 6752 9522 30635
* 6730 5
spec 10055 5 10057
* 70 5
= 30263 6730
refl 30639
law 30641
subst 30640 70 6730 10062 30642
= 1 30263
spec 9511 5 10067
subst 30644 30639 30630 30645 30642
subst 30631 30639 30637 30643 30646
subst 30631 30637 30632 30638 30647
subst 30631 30632 29752 30636 30648
= 30609 328
refl 83
law 30651
subst 30650 59 64 21290 30652
subst 30620 30630 29752 30649 30653
subst 30620 29752 21253 30629 30654
refl 30608
law 30656
subst 30619 83 21253 30655 30657
subst 30611 30612 423 30618 30658
spec 28841 59 28842
subst 30607 30608 423 30659 30660
gen 30661
gen 30662
gen 30663
gen 30664
mp 428 30605 30665
intro 30666
spec 236 1 4319
mp 235 30668 4319
* 17 29417
s 30670
= 1513 30671
imp 30672 89
all 30673
imp 30674 89
s 59
* 6 30676
= 30677 414
spec 30673 30676 4319
s 64
* 193 30680
* 1 1
* 1 30682
s 30683
= 30681 30684
subst 13539 5 193 4319 13578
* 6 5
s 30687
* 24147 30688
= 30689 1
+ 30682 30683
+ 30682 30691
+ 30682 30692
+ 1 30693
+ 1 30694
+ 1 30695
+ 51 30696
+ 51 30697
* 193 193
* 193 30699
s 30700
* 6 6
* 6 30702
s 30703
= 1 30704
= 30704 1
+ 30697 51
+ 412 413
+ 412 30708
+ 412 30709
+ 5 30710
+ 5 30711
+ 5 30712
+ 51 30713
+ 30714 51
= 30715 1
+ 30696 51
+ 51 30717
+ 30713 51
+ 51 30719
= 30720 231
= 30719 1
+ 51 30695
+ 1 30723
spec 28957 30695 28959
+ 30695 51
+ 1 30726
+ 30712 51
+ 5 30728
= 30729 8
= 30728 1
+ 51 30694
+ 1 30732
spec 28957 30694 28959
+ 30694 51
+ 1 30735
+ 30711 51
+ 5 30737
= 30738 8
= 30737 1
+ 51 30693
+ 1 30741
spec 28957 30693 28959
+ 30693 51
+ 1 30744
+ 30710 51
+ 5 30746
= 30747 8
= 30746 1
+ 51 30692
+ 30682 30750
+ 412 231
+ 412 1
+ 51 30753
= 30752 30754
+ 29417 8
+ 29417 1
+ 5 30757
= 30756 30758
all 30759
spec 34 30682 4319
spec 30760 51 30761
spec 30755 30692 30762
+ 30692 51
+ 30682 30764
+ 30709 51
+ 412 30766
= 30767 30753
= 30766 1
+ 51 30691
+ 30682 30770
spec 30755 30691 30762
+ 30691 51
+ 30682 30773
+ 30708 51
+ 412 30775
= 30776 30753
= 30775 1
+ 51 30683
+ 30682 30779
spec 30755 30683 30762
+ 30683 51
+ 30682 30782
+ 413 51
+ 412 30784
= 30785 30753
+ 413 1
+ 1 413
= 30787 30788
spec 15 30683 4319
spec 30789 51 30790
refl 30783
law 30792
subst 30786 30782 30779 30791 30793
+ 30708 1
+ 412 30787
= 30795 30796
+ 29417 5
+ 30798 1
= 30799 30756
all 30800
spec 23 30682 4319
spec 30801 30683 30802
spec 30797 51 30803
subst 30778 30783 30780 30794 30804
subst 30778 30780 30770 30781 30805
refl 30774
law 30807
subst 30777 30773 30770 30806 30808
+ 30709 1
+ 412 30795
= 30810 30811
spec 30801 30691 30802
spec 30812 51 30813
subst 30769 30774 30771 30809 30814
subst 30769 30771 30750 30772 30815
refl 30765
law 30817
subst 30768 30764 30750 30816 30818
+ 30710 1
+ 412 30810
= 30820 30821
spec 30801 30692 30802
spec 30822 51 30823
subst 30749 30765 30751 30819 30824
subst 30749 30751 30741 30763 30825
refl 30745
law 30827
subst 30748 30744 30741 30826 30828
+ 30711 1
+ 5 30820
= 30830 30831
spec 22 30693 27582
spec 30832 51 30833
subst 30740 30745 30742 30829 30834
subst 30740 30742 30732 30743 30835
refl 30736
law 30837
subst 30739 30735 30732 30836 30838
+ 30712 1
+ 5 30830
= 30840 30841
spec 22 30694 27582
spec 30842 51 30843
subst 30731 30736 30733 30839 30844
subst 30731 30733 30723 30734 30845
refl 30727
law 30847
subst 30730 30726 30723 30846 30848
+ 30713 1
+ 5 30840
= 30850 30851
spec 22 30695 27582
spec 30852 51 30853
subst 30722 30727 30724 30849 30854
subst 30722 30724 30697 30725 30855
refl 30718
law 30857
subst 30721 30717 30697 30856 30858
+ 30714 1
+ 51 30850
= 30860 30861
spec 4465 30696 4466
spec 30862 51 30863
subst 30716 30718 30698 30859 30864
s 30697
= 1 30715
+ 30697 0
s 30868
+ 30714 0
s 30870
= 30871 193
add0 30697
law 30873
refl 30869
law 30875
subst 30872 30868 30697 30874 30876
addS 30697 0
law 30878
subst 30716 30869 30866 30877 30879
refl 30707
law 30881
subst 30867 30707 30866 30880 30882
= 30704 193
= 30703 1
+ 1 30682
+ 1 30886
+ 51 30887
* 231 30888
+ 5 412
+ 5 30890
+ 51 30891
* 4461 30892
= 30893 1
+ 1 30692
+ 30888 30895
+ 5 30709
+ 30892 30897
= 30898 1
+ 30887 30895
+ 51 30900
+ 30891 30897
+ 51 30902
= 30903 231
= 30902 1
+ 30886 30895
+ 1 30906
+ 30890 30897
+ 5 30908
= 30909 8
= 30908 1
+ 30682 30895
+ 1 30912
+ 412 30897
+ 5 30914
= 30915 8
+ 412 8
+ 5 30753
= 30917 30918
spec 30760 1 30761
spec 30919 30692 30920
refl 30913
law 30922
subst 30916 30912 30694 30921 30923
+ 30890 1
= 30925 30918
spec 22 30682 27582
spec 30926 30895 30927
subst 30911 30913 30695 30924 30928
refl 30907
law 30930
subst 30910 30906 30695 30929 30931
+ 30891 1
+ 5 30925
= 30933 30934
spec 22 30886 27582
spec 30935 30895 30936
subst 30905 30907 30696 30932 30937
refl 30901
law 30939
subst 30904 30900 30696 30938 30940
+ 30892 1
+ 51 30933
= 30942 30943
spec 4465 30887 4466
spec 30944 30895 30945
subst 30899 30901 30697 30941 30946
* 51 30888
* 1 30888
+ 30948 30949
* 51 30892
* 5 30892
+ 30951 30952
= 30953 1
+ 30888 30949
+ 30892 30952
= 30956 30942
= 30952 1
* 1 30887
+ 52 30959
* 5 30891
+ 9569 30961
= 30962 1
+ 1 30959
+ 5 30961
= 30965 8
= 30961 1
* 1 30886
+ 30682 30968
* 5 30890
+ 412 30970
= 30971 30753
* 5 8
+ 412 59
= 30973 30974
spec 73 1 10014
spec 30975 30682 30976
refl 30969
law 30978
subst 30972 30968 30691 30977 30979
spec 30975 30886 30976
subst 30967 30969 30692 30980 30981
refl 30964
law 30983
subst 30966 30959 30692 30982 30984
+ 1 30961
= 30962 30986
refl 30960
law 30988
subst 30987 52 1 10007 30989
subst 30963 30964 30895 30985 30990
spec 10013 30887 10015
subst 30958 30960 30895 30991 30992
refl 30955
law 30994
subst 30957 30949 30895 30993 30995
+ 1 30952
= 30953 30997
= 30951 1
* 51 30887
+ 14931 31000
* 51 30891
+ 14931 31002
= 31003 1
+ 51 31000
+ 51 31002
= 31006 231
= 31002 1
* 51 30886
+ 55 31009
* 51 30890
+ 240 31011
= 31012 1
+ 1 31009
+ 5 31011
= 31015 8
= 31011 1
* 51 30682
+ 55 31018
* 51 412
+ 240 31020
= 31021 1
+ 1 31018
+ 5 31020
= 31024 8
spec 56 30682 4319
refl 31023
law 31027
subst 31025 31018 30682 31026 31028
+ 1 31020
= 31021 31030
refl 31019
law 31032
subst 31031 55 1 21689 31033
subst 31022 31023 30886 31029 31034
spec 21190 1 21191
spec 21189 30682 31036
subst 31017 31019 30886 31035 31037
refl 31014
law 31039
subst 31016 31009 30886 31038 31040
+ 1 31011
= 31012 31042
refl 31010
law 31044
subst 31043 55 1 21689 31045
subst 31013 31014 30887 31041 31046
spec 21189 30886 31036
subst 31008 31010 30887 31047 31048
refl 31005
law 31050
subst 31007 31000 30887 31049 31051
+ 1 31002
= 31003 31053
refl 31001
law 31055
subst 31054 14931 51 14932 31056
subst 31004 31005 30888 31052 31057
spec 29583 30887 29584
subst 30999 31001 30888 31058 31059
refl 30950
law 31061
subst 30998 30948 30888 31060 31062
subst 30954 30955 30896 30996 31063
spec 6762 30888 6765
subst 30894 30950 30896 31064 31065
subst 30894 30896 30697 30947 31066
* 231 30699
* 4461 30702
= 31069 6760
= 30702 1
* 231 231
* 4461 4461
= 31073 1
+ 231 30886
spec 4464 30886 30006
* 1 231
+ 29581 31077
* 51 4461
* 5 4461
+ 31079 31080
= 31081 1
+ 231 31077
+ 4461 31080
= 31084 4462
= 31080 1
+ 52 30682
+ 9569 412
+ 1 412
= 31088 31089
refl 31087
law 31091
subst 31090 52 1 10007 31092
spec 10013 1 10015
subst 31086 31087 30886 31093 31094
refl 31083
law 31096
subst 31085 31077 30886 31095 31097
+ 1 31080
= 31081 31099
= 31079 1
+ 14931 240
= 31102 1
+ 51 55
+ 51 240
= 31105 231
refl 31104
law 31107
subst 31106 55 1 21689 31108
+ 1 240
= 31102 31110
refl 29582
law 31112
subst 31111 14931 51 14932 31113
subst 31103 31104 231 31109 31114
spec 29583 1 29584
subst 31101 29582 231 31115 31116
refl 31078
law 31118
subst 31100 29581 231 31117 31119
subst 31082 31083 31075 31098 31120
spec 6762 231 6765
subst 31074 31078 31075 31121 31122
subst 31074 31075 30888 31076 31123
* 231 193
* 4461 6
= 31126 6760
refl 31125
law 31128
subst 31127 193 231 6797 31129
* 1 6
= 30702 31131
refl 30699
law 31133
subst 31132 193 231 6797 31134
subst 31071 31125 31072 31130 31135
subst 31071 31072 30888 31124 31136
refl 31068
law 31138
subst 31070 30699 30888 31137 31139
* 1 30702
= 30703 31141
refl 30700
law 31143
subst 31142 193 231 6797 31144
subst 30885 31068 30889 31140 31145
subst 30885 30889 30697 31067 31146
refl 30701
law 31148
subst 30884 30700 30697 31147 31149
subst 30706 30866 30707 30883 31150
subst 30706 30707 30698 30865 31151
subst 30705 30701 30698 31152 31149
+ 51 30886
* 4459 31154
+ 51 4461
+ 51 30890
* 31156 31157
= 31158 1
+ 1 30895
+ 51 31160
+ 31154 31161
+ 5 30897
+ 51 31163
+ 31157 31164
= 31165 1
+ 30886 31161
+ 51 31167
+ 30890 31164
+ 51 31169
= 31170 231
= 31169 1
+ 30682 31161
+ 1 31173
+ 412 31164
+ 5 31175
= 31176 8
= 31175 1
+ 30682 31160
+ 51 31179
+ 412 31163
+ 51 31181
= 31182 231
= 31181 1
spec 30919 30895 30920
subst 31184 30913 30695 30924 31185
refl 31180
law 31187
subst 31183 31179 30695 31186 31188
spec 30755 31160 30762
subst 31178 31180 30723 31189 31190
refl 31174
law 31192
subst 31177 31173 30723 31191 31193
spec 30926 31161 30927
subst 31172 31174 30724 31194 31195
subst 31172 30724 30697 30725 31196
refl 31168
law 31198
subst 31171 31167 30697 31197 31199
+ 31157 1
+ 51 30925
= 31201 31202
spec 4465 30886 4466
spec 31203 31161 31204
subst 31166 31168 30698 31200 31205
* 51 31154
* 231 31154
+ 31207 31208
* 51 31157
* 4461 31157
+ 31210 31211
= 31212 1
+ 31154 31208
+ 31157 31211
= 31215 31201
= 31211 1
+ 1 30691
+ 31154 31218
+ 5 30708
+ 31157 31220
= 31221 1
+ 30886 31218
+ 51 31223
+ 30890 31220
+ 51 31225
= 31226 231
= 31225 1
+ 30682 31218
+ 1 31229
+ 412 31220
+ 5 31231
= 31232 8
spec 30919 30691 30920
refl 31230
law 31235
subst 31233 31229 30895 31234 31236
spec 30926 31218 30927
subst 31228 31230 31160 31237 31238
refl 31224
law 31240
subst 31227 31223 31160 31239 31241
spec 31203 31218 31204
subst 31222 31224 31161 31242 31243
* 1 31154
+ 31207 31245
* 5 31157
+ 31210 31247
= 31248 1
+ 31154 31245
+ 31157 31247
= 31251 31201
= 31247 1
+ 52 30968
+ 9569 30970
= 31255 1
+ 1 30968
+ 5 30970
= 31258 8
refl 31257
law 31260
subst 31259 30968 30691 30977 31261
+ 1 30970
= 31255 31263
refl 31254
law 31265
subst 31264 52 1 10007 31266
subst 31256 31257 31218 31262 31267
spec 10013 30886 10015
subst 31253 31254 31218 31268 31269
refl 31250
law 31271
subst 31252 31245 31218 31270 31272
+ 1 31247
= 31248 31274
= 31210 1
+ 14931 31009
+ 14931 31011
= 31278 1
+ 51 31009
+ 51 31011
= 31281 231
refl 31280
law 31283
subst 31282 31009 30886 31038 31284
= 31278 31042
refl 31277
law 31287
subst 31286 14931 51 14932 31288
subst 31279 31280 31154 31285 31289
spec 29583 30886 29584
subst 31276 31277 31154 31290 31291
refl 31246
law 31293
subst 31275 31207 31154 31292 31294
subst 31249 31250 31219 31273 31295
spec 6762 31154 6765
subst 31217 31246 31219 31296 31297
subst 31217 31219 31161 31244 31298
refl 31214
law 31300
subst 31216 31208 31161 31299 31301
+ 1 31211
= 31212 31303
refl 31209
law 31305
subst 31304 31207 31154 31292 31306
subst 31213 31214 31162 31302 31307
* 31156 1
+ 55 6760
= 31309 31310
spec 6763 231 6764
spec 31311 31154 31312
subst 31159 31209 31162 31308 31313
subst 31159 31162 30698 31206 31314
* 193 1
s 31316
* 4459 31317
* 31156 30688
= 31319 31309
= 30688 1
+ 30886 51
+ 30890 51
= 31323 1
+ 51 30682
+ 1 31325
spec 28957 30682 28959
+ 30682 51
+ 1 31328
+ 412 51
+ 5 31330
= 31331 8
= 30753 31089
spec 15 30682 4319
spec 31333 51 31334
refl 31329
law 31336
subst 31332 31328 31325 31335 31337
spec 30926 51 30927
subst 31324 31329 31326 31338 31339
subst 31324 31326 31154 31327 31340
s 30886
= 1 31323
+ 30886 0
s 31344
+ 30890 0
s 31346
= 31347 193
add0 30886
law 31349
refl 31345
law 31351
subst 31348 31344 30886 31350 31352
addS 30886 0
law 31354
subst 31324 31345 31342 31353 31355
refl 31322
law 31357
subst 31343 31322 31342 31356 31358
= 30688 193
= 30687 1
* 231 1
* 4461 5
= 31363 1
+ 55 30682
+ 240 412
= 31366 31089
refl 31365
law 31368
subst 31367 55 1 21689 31369
spec 6762 1 6765
subst 31364 31365 30886 31370 31371
= 30687 64
refl 31316
law 31374
subst 31373 193 231 6797 31375
subst 31361 31362 30886 31372 31376
refl 31317
law 31378
subst 31360 31316 30886 31377 31379
subst 31321 31342 31322 31359 31380
subst 31321 31322 31154 31341 31381
refl 31318
law 31383
subst 31320 31317 31154 31382 31384
* 1 30688
= 30689 31386
s 193
= 24147 1
+ 231 51
+ 4461 51
= 31391 1
+ 51 6726
+ 51 6731
= 31394 231
refl 31393
law 31396
subst 31395 6726 231 6771 31397
spec 4464 51 30006
subst 31392 31393 4459 31398 31399
s 231
= 1 31391
+ 231 0
s 31403
+ 4461 0
s 31405
= 31406 193
add0 231
law 31408
refl 31404
law 31410
subst 31407 31403 231 31409 31411
addS 231 0
law 31413
subst 31392 31404 31401 31412 31414
refl 31390
law 31416
subst 31402 31390 31401 31415 31417
= 24147 193
refl 31388
law 31420
subst 31419 193 231 6797 31421
subst 31389 31401 31390 31418 31422
subst 31389 31390 4459 31400 31423
* 31388 31317
refl 31425
law 31426
subst 31387 31388 4459 31424 31427
subst 30690 31318 31155 31385 31428
subst 30690 31155 30698 31315 31429
subst 30690 30698 30701 31153 31430
subst 30685 193 5 30686 31431
mp 30678 30679 31432
intro 31433
mp 30675 4319 31434
intro 31435
gen 31436
mp 196 30669 31437
intro 31438
dne 31439
intro 31440
gen 31441
mp 420 30667 31442
intro 31443
imp 400 89
all 31445
= 26321 17
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
imp 688 31451
imp 31452 89
imp 31453 89
all 31454
imp 31455 89
spec 390 6798 4319
spec 31456 17 31457
imp 696 89
all 31459
imp 31460 89
spec 31459 1 4319
imp 26328 696
* 453 1
+ 31464 5
= 31465 584
imp 31466 89
all 31467
imp 31468 89
imp 31469 89
imp 23641 31470
imp 31471 89
imp 31472 23650
all 31473
= 393 591
imp 31475 89
all 31476
imp 31477 89
imp 31478 89
imp 264 31479
imp 31480 89
= 591 266
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
imp 264 31486
imp 31487 89
imp 31481 31488
all 31489
all 31490
spec 404 112 4319
spec 31491 17 31492
spec 31474 5 31493
spec 31463 1 31494
mp 400 31495 4319
mp 273 31462 31496
intro 31497
mp 31461 4319 31498
intro 31499
gen 31500
mp 31446 31458 31501
intro 31502
dne 31503
gen 31504
gen 31505
gen 31506
mp 411 31444 31507
intro 31508
mp 399 4319 26467
intro 31510
dne 31511
mp 264 4319 31512
mp 397 4319 4319
intro 31514
intro 31515
mp 399 4319 31516
intro 31517
dne 31518
spec 536 1 4319
= 1 26480
subst 31521 393 127 4319 26488
subst 9028 393 266 26489 31522
mp 267 31520 31523
intro 31524
mp 538 4319 31525
intro 31526
gen 31527
mp 396 31519 31528
intro 31529
dne 31530
mp 270 31513 31531
intro 31532
intro 31533
gen 31534
gen 31535
gen 31536
gen 31537
mp 405 31509 31538
intro 31539
= 379 168
imp 31541 89
all 31542
imp 31543 89
imp 31544 89
imp 377 31545
imp 31546 89
imp 31547 89
all 31548
imp 31549 89
imp 389 31550
all 31551
= 7 168
imp 31553 89
all 31554
imp 31555 89
+ 1513 5
= 31557 0
imp 31558 89
all 31559
imp 31560 89
imp 31561 89
imp 31556 31562
imp 31563 89
imp 31564 89
all 31565
imp 31566 89
ind 389
+ 58 0
= 31569 0
imp 31570 89
all 31571
imp 31572 89
imp 31573 89
imp 314 31574
imp 31575 89
spec 31565 0 4319
mp 314 4319 29956
* 193 0
+ 31579 0
= 31580 0
spec 31571 0 4319
* 6 0
+ 31583 0
= 31584 1
mul0 193
law 31586
add0 31579
law 31588
subst 31585 31579 0 31587 31589
mp 31581 31582 31590
intro 31591
mp 31573 31578 31592
intro 31593
mp 31576 31577 31594
intro 31595
mp 31567 31568 31596
+ 643 5
= 31598 373
imp 31599 89
all 31600
imp 31601 89
imp 31602 89
imp 4541 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
mp 383 4319 4319
intro 31609
intro 31610
mp 385 4319 31611
intro 31612
dne 31613
+ 19370 5
= 31615 633
imp 31616 89
all 31617
imp 31618 89
imp 31619 89
imp 4744 31620
imp 31621 89
imp 31622 89
all 31623
imp 31624 89
= 6 373
imp 31626 89
= 17808 633
imp 31628 89
all 31629
imp 31630 89
+ 643 168
= 31632 373
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
imp 31631 31637
imp 31638 89
spec 31623 6 4319
imp 29985 89
imp 31641 17868
imp 4056 31642
spec 210 6 4319
spec 31643 373 31644
mp 25704 31645 4319
mp 31627 31646 4319
mp 31631 4319 31647
+ 378 6
= 31649 168
spec 31634 1 4319
+ 640 168
= 31652 1
s 379
s 26510
= 31655 193
refl 31654
law 31657
subst 31656 379 17 4319 31658
addS 378 5
law 31660
subst 31653 31654 168 31659 31661
mp 31650 31651 31662
intro 31663
mp 31636 31648 31664
intro 31665
mp 31639 31640 31666
intro 31667
mp 31625 4319 31668
intro 31669
+ 643 0
= 31671 373
imp 31672 89
all 31673
imp 31674 89
imp 31675 89
imp 4352 31676
imp 31677 89
spec 31623 0 4319
mp 4352 4319 4365
* 373 193
+ 31681 0
= 31682 168
spec 31673 193 4319
+ 26912 0
= 31685 1
+ 378 373
= 26758 1
+ 64 1
+ 64 168
= 31689 31690
= 1 168
refl 6
law 31693
subst 31692 6 373 4319 31694
subst 11113 373 6 31695 5476
+ 58 6
refl 31697
law 31698
subst 31691 6 373 31696 31699
subst 31688 31649 168 31662 31700
mulS 373 1
law 31702
add0 31681
law 31704
subst 31686 31681 31687 31703 31705
subst 31686 31687 168 31701 31706
mp 31683 31684 31707
intro 31708
mp 31675 31680 31709
intro 31710
mp 31678 31679 31711
intro 31712
mp 31625 4319 31713
intro 31714
mp 31627 31670 31715
intro 31716
dne 31717
mp 31625 4319 31718
intro 31719
gen 31720
mp 382 31614 31721
intro 31722
dne 31723
intro 31724
mp 385 4319 26649
intro 31726
dne 31727
mp 377 31725 31728
mp 31608 4319 31729
intro 31730
gen 31731
mp 388 4319 31732
intro 31733
dne 31734
intro 31735
gen 31736
mp 31552 31597 31737
gen 31738
mp 391 31540 31739
intro 31740
imp 17873 358
imp 235 31742
all 31743
imp 31744 362
imp 31745 89
imp 31746 89
imp 235 31747
imp 31748 89
imp 31749 89
all 31750
imp 31751 89
imp 370 31752
all 31753
imp 17137 358
imp 235 31755
all 31756
imp 31757 200
imp 31758 89
imp 31759 89
imp 235 31760
imp 31761 89
imp 31762 89
all 31763
imp 31764 89
ind 370
= 59 168
imp 31767 89
all 31768
imp 31769 89
imp 17137 31770
imp 235 31771
all 31772
imp 102 89
imp 31773 31774
imp 31775 89
imp 31776 89
imp 314 31777
imp 31778 89
spec 31763 193 4319
= 231 0
imp 31781 89
all 31782
imp 31783 89
spec 181 0 4319
spec 4332 1 4333
spec 4331 0 31786
mp 235 31787 4319
mp 17137 31788 4319
mp 31784 31785 31789
intro 31790
dne 31791
intro 31792
intro 31793
gen 31794
mp 31773 4319 31795
mp 102 31796 26303
intro 31797
mp 31776 31578 31798
intro 31799
mp 31779 31780 31800
intro 31801
mp 31765 31766 31802
= 8 633
imp 31804 89
all 31805
imp 31806 89
imp 31807 358
imp 235 31808
all 31809
imp 707 89
imp 31810 31811
imp 31812 89
imp 31813 89
imp 235 31814
imp 31815 89
imp 31816 89
all 31817
imp 31818 89
* 5 168
= 231 31820
imp 31821 89
all 31822
imp 31823 89
* 17 373
= 59 31825
imp 31826 89
all 31827
imp 31828 89
imp 17873 31829
imp 235 31830
all 31831
= 113 31820
imp 31833 89
all 31834
imp 31835 89
imp 31836 89
imp 31832 31837
imp 31838 89
imp 31839 89
imp 31824 31840
imp 31841 89
spec 31817 31131 4319
= 231 168
imp 31844 89
all 31845
imp 31846 89
spec 325 6 15415
mp 235 31848 4319
spec 314 5 4319
mp 31847 31849 31850
mp 31824 4319 31851
imp 31692 89
= 70 112
imp 31854 89
all 31855
imp 31856 89
= 70 148
imp 31858 89
all 31859
imp 31860 89
imp 31857 31861
spec 339 1 4319
spec 338 5 31863
spec 31862 168 31864
imp 436 488
imp 235 31866
spec 31867 1 4319
mp 235 31868 4319
spec 341 17 29300
spec 209 168 26999
mp 17873 31871 4319
mp 31853 31872 4319
mp 377 31870 31873
mp 354 31869 31874
mp 358 31865 31875
mp 31829 4319 31876
intro 31877
= 64 31820
spec 31827 5 4319
= 6730 31825
subst 6513 1 168 4319 6550
= 378 10862
spec 66 168 4319
spec 31883 5 31884
subst 31881 168 1 31882 31885
mp 31879 31880 31886
intro 31887
mp 31829 4319 31888
intro 31889
mp 31853 31878 31890
intro 31891
dne 31892
intro 31893
intro 31894
gen 31895
mp 31832 4319 31896
= 8 31820
imp 31898 89
all 31899
imp 31900 89
spec 25501 1 25502
spec 27141 31131 31902
mp 121 31903 4319
spec 349 1 4319
spec 348 6 31905
mp 31847 31906 31850
mp 31901 31904 31907
mp 31836 31897 31908
intro 31909
mp 31839 31852 31910
intro 31911
mp 31842 31843 31912
intro 31913
intro 31914
mp 121 4319 4319
intro 31916
intro 31917
mp 363 4319 31918
intro 31919
dne 31920
mp 121 31915 31921
intro 31922
mp 361 4319 4319
intro 31924
intro 31925
mp 363 4319 31926
intro 31927
dne 31928
mp 361 31923 31929
intro 31930
mp 364 4319 4319
intro 31932
intro 31933
mp 366 4319 31934
intro 31935
dne 31936
mp 364 31931 31937
intro 31938
mp 366 4319 25669
intro 31940
dne 31941
mp 235 31939 31942
intro 31943
mp 367 31944 4319
mp 31819 4319 31945
intro 31946
gen 31947
mp 369 4319 31948
intro 31949
dne 31950
intro 31951
gen 31952
mp 31754 31803 31953
gen 31954
mp 372 31741 31955
intro 31956
+ 9571 1
= 31958 69
imp 31959 89
all 31960
imp 31961 89
= 25 9571
imp 31963 89
all 31964
imp 31965 89
= 113 28378
imp 31967 89
all 31968
imp 31969 89
+ 28378 1
= 31971 5
imp 31972 89
all 31973
imp 31974 89
imp 31975 121
imp 31970 31976
spec 27142 9569 27143
spec 31977 59 31978
= 5 9569
spec 6510 9569 6511
= 1 9571
refl 9569
law 31983
subst 31982 9569 5 9575 31984
mp 31980 31981 31985
mp 31966 31979 31986
= 31971 148
imp 31988 89
all 31989
imp 31990 89
imp 235 31991
imp 18329 31992
= 147 9530
imp 31994 89
all 31995
imp 31996 89
imp 108 31997
imp 18385 31998
all 31999
+ 10143 1
= 32001 148
imp 32002 89
all 32003
imp 32004 89
imp 108 32005
imp 2910 32006
all 32007
all 32008
spec 157 5 4319
spec 32009 5 32010
spec 32000 51 32011
spec 31993 1 32012
mp 18671 32013 25698
mp 235 32014 4319
mp 31962 31987 32015
intro 32016
gen 32017
gen 32018
mp 350 31957 32019
intro 32020
+ 3163 1
= 32022 6731
imp 32023 89
all 32024
imp 32025 89
= 20087 18
imp 32027 89
all 32028
imp 32029 89
imp 32030 13689
all 32031
spec 166 5 4319
spec 32032 1 32033
spec 164 51 32034
= 169 6731
imp 32036 89
all 32037
imp 32038 89
= 32022 168
imp 32040 89
all 32041
imp 32042 89
= 3055 373
imp 32044 89
all 32045
imp 32046 89
= 3055 5
imp 32048 89
all 32049
imp 32050 89
imp 4056 32051
imp 32047 32052
= 11082 17
imp 32054 89
all 32055
imp 32056 89
imp 108 11086
imp 32057 32058
all 32059
spec 125 6731 4319
spec 32060 6 32061
spec 32053 6726 32062
= 6731 6
imp 29988 32051
spec 110 6731 4319
spec 32065 6 32066
subst 31692 6 4461 29999 31694
subst 29988 4461 6 32068 29986
mp 32064 32067 32069
mp 32043 32063 32070
= 7 6731
imp 32072 89
all 32073
imp 32074 89
= 737 168
imp 32076 89
all 32077
imp 32078 89
imp 186 4056
imp 32079 32080
spec 16416 193 16417
spec 32081 6726 32082
mp 173 32083 4319
= 193 6726
imp 6778 186
spec 110 193 4319
spec 32086 6726 32087
mp 32085 32088 7344
mp 32075 32084 32089
mp 32039 32071 32090
mp 32026 32035 32091
intro 32092
gen 32093
gen 32094
mp 343 32021 32095
intro 32096
= 9554 421
imp 32098 89
all 32099
imp 32100 89
* 112 64
= 32102 69
spec 32099 64 4319
* 127 6752
= 32105 1
* 328 5
* 9530 17
= 32108 6730
refl 32107
law 32110
subst 32109 328 17 4319 32111
= 1 32108
spec 21033 1 21034
spec 9533 5 32114
subst 32113 32107 32102 32115 32111
subst 32106 32107 69 32112 32116
mp 32103 32104 32117
intro 32118
mp 32101 4319 32119
intro 32120
gen 32121
mp 331 4319 32122
intro 32123
dne 32124
intro 32125
gen 32126
gen 32127
gen 32128
mp 340 32097 32129
intro 32130
+ 14931 1
= 32132 69
imp 32133 89
all 32134
imp 32135 89
= 231 14931
imp 32137 89
all 32138
imp 32139 89
= 32132 5
imp 32141 89
all 32142
imp 32143 89
imp 32144 235
imp 32140 32145
spec 4332 14931 4333
spec 32146 59 32147
= 51 14931
spec 4338 14931 4339
= 1 14931
refl 14931
law 32152
subst 32151 14931 51 14932 32153
mp 32149 32150 32154
mp 32140 32148 32155
= 32132 148
imp 32157 89
all 32158
imp 32159 89
imp 235 32160
imp 565 32161
= 27185 9530
imp 32163 89
all 32164
imp 32165 89
imp 108 32166
imp 432 32167
all 32168
spec 27200 5 27201
spec 32169 51 32170
spec 32162 1 32171
mp 319 32172 4319
mp 235 32173 4319
mp 32136 32156 32174
intro 32175
intro 32176
gen 32177
gen 32178
mp 327 32131 32179
intro 32180
imp 97 314
spec 175 0 4319
spec 32182 1 32183
mp 97 32184 17167
gen 32185
mp 315 32181 32186
intro 32187
s 20554
+ 32189 1
= 32190 280
imp 32191 89
all 32192
imp 32193 89
+ 285 20554
= 51 32195
imp 32196 89
all 32197
imp 32198 89
imp 32199 89
imp 32194 32200
imp 32201 89
imp 24468 32202
imp 258 32203
all 32204
all 32205
imp 32206 24480
imp 32207 89
imp 32208 89
imp 24461 32209
imp 32210 89
imp 32211 89
all 32212
imp 32213 89
spec 307 51 4319
+ 15637 1
= 32216 24520
imp 32217 89
all 32218
imp 32219 89
+ 24525 2464
= 51 32221
imp 32222 89
all 32223
imp 32224 89
imp 32225 89
imp 32220 32226
imp 32227 89
imp 24518 32228
imp 258 32229
all 32230
all 32231
imp 32232 24538
imp 32233 89
imp 32234 89
imp 24503 32235
imp 32236 89
spec 32212 51 4319
mp 32232 4319 24609
mp 24503 32239 24594
intro 32240
mp 32234 24595 32241
intro 32242
mp 32237 32238 32243
intro 32244
mp 32214 32215 32245
intro 32246
gen 32247
mp 310 32188 32248
intro 32249
spec 11210 1 11211
mp 235 32251 4319
mp 11208 32252 17203
intro 32253
mp 192 17215 32254
intro 32255
gen 32256
mp 237 32250 32257
intro 32258
imp 117 89
= 221 220
* 112 193
= 220 32262
imp 32263 17912
imp 1880 32264
= 32262 221
imp 32266 14874
imp 13689 32267
all 32268
spec 226 5 4319
spec 32269 17 32270
spec 32265 1 32271
imp 31811 436
spec 206 17 4319
spec 32273 5 32274
mp 32260 32275 4319
mp 447 32272 32276
* 112 6
= 1 32278
refl 220
law 32280
subst 32279 220 221 4319 32281
mp 32261 32277 32282
subst 13539 5 17 32283 13578
mp 37 4319 32284
intro 32285
= 32262 220
imp 32287 16143
imp 132 32288
* 127 193
= 32290 221
= 127 5
imp 32291 32292
imp 8806 32293
all 32294
spec 226 17 4319
spec 32295 5 32296
spec 32289 1 32297
mp 117 32298 4319
mp 222 32299 4319
mp 37 4319 32300
intro 32301
mp 32260 32286 32302
intro 32303
dne 32304
intro 32305
gen 32306
gen 32307
gen 32308
mp 230 32259 32309
intro 32310
= 31131 0
= 127 128
= 1 2958
refl 4382
law 32315
subst 32314 4382 112 4387 32316
subst 32313 0 1 17203 32317
subst 5270 113 17 4319 32318
intro 32319
= 31689 0
= 21280 0
imp 32322 191
spec 218 64 4319
spec 32323 1 32324
+ 6752 5
= 32326 1
= 1 31820
mulS 1 5
law 32329
refl 31131
law 32331
subst 32328 31131 31689 32330 32332
subst 32327 31131 0 4319 32333
mp 32321 32325 32334
mp 191 32320 32335
intro 32336
+ 32278 31131
+ 32278 0
= 32338 32339
+ 1 31820
= 32341 6781
= 31820 0
imp 32342 32343
+ 1 31825
= 32345 13
= 31825 5
imp 32346 32347
all 32348
spec 46 31131 4319
spec 32349 0 32350
spec 32344 32278 32351
* 127 168
+ 32353 31820
= 32354 1
* 113 6
* 10129 168
= 32357 1
* 17 6
* 112 168
= 32360 1
+ 32353 0
= 1 32362
add0 32278
law 32364
refl 32339
law 32366
subst 32363 32339 32278 32365 32367
= 1 32353
refl 32278
law 32370
subst 32369 32278 32359 4319 32371
subst 32361 32278 32339 32368 32372
= 32357 3038
refl 32356
law 32375
subst 32374 113 17 4319 32376
subst 32358 32359 32339 32373 32377
+ 2464 112
+ 64 32379
+ 1 32380
= 1 32357
* 4417 4461
+ 5 127
* 32384 4406
= 32385 1
+ 1 64
+ 32387 32379
+ 30219 1
+ 5 21280
= 32389 32390
spec 22 64 27582
spec 32391 32379 32392
* 1 4461
* 112 4461
+ 32394 32395
* 5 4406
* 127 4406
+ 32397 32398
= 32399 1
+ 32387 32395
+ 30219 32398
= 32402 32389
= 32398 1
+ 112 2464
spec 4375 2464 4376
+ 28378 148
* 127 51
+ 32408 146
= 32409 1
+ 112 148
+ 127 146
= 32412 128
refl 32411
law 32414
subst 32413 148 2464 11134 32415
= 32409 11138
spec 53 112 4319
refl 32407
law 32419
subst 32417 28378 112 32418 32420
subst 32410 32411 32405 32416 32421
* 127 231
+ 32408 9554
= 32423 32424
spec 30294 51 30295
spec 32425 5 32426
subst 32404 32407 32405 32422 32427
subst 32404 32405 32379 32406 32428
refl 32401
law 32430
subst 32403 32395 32379 32429 32431
+ 1 32398
= 32399 32433
= 32397 1
+ 52 64
+ 9569 6752
= 32437 6754
refl 32436
law 32439
subst 32438 52 1 10007 32440
spec 10013 5 10015
subst 32435 32436 32387 32441 32442
refl 32396
law 32444
subst 32434 32394 32387 32443 32445
subst 32400 32401 32388 32432 32446
* 32384 1
+ 59 9554
= 32448 32449
spec 79 112 27695
spec 32450 4461 32451
subst 32386 32396 32388 32447 32452
subst 32386 32388 32381 32393 32453
* 4417 6
* 32384 168
= 32456 32448
refl 32455
law 32458
subst 32457 6 4461 29999 32459
spec 4375 1 4376
subst 32374 113 4417 32461 32376
subst 32358 32455 32383 32460 32462
subst 32358 32383 32381 32454 32463
subst 32382 32356 32381 32464 32376
+ 32379 32387
+ 15625 127
+ 32467 30219
= 32468 1
+ 64 112
+ 1 32470
+ 2464 32471
+ 6752 127
+ 5 32473
+ 15625 32474
= 32475 1
+ 2464 32470
+ 1 32477
+ 15625 32473
+ 5 32479
= 32480 8
+ 15625 21280
+ 6752 15626
= 32482 32483
spec 30398 64 30399
spec 32484 112 32485
refl 32478
law 32487
subst 32481 32477 32380 32486 32488
spec 30398 1 30399
spec 29450 32470 32490
subst 32476 32478 32381 32489 32491
+ 112 32387
+ 2464 32493
+ 127 30219
+ 15625 32495
= 32496 15626
= 32495 1
+ 112 64
+ 1 32499
+ 127 6752
+ 5 32501
= 32502 8
spec 4375 64 4376
refl 32500
law 32505
subst 32503 32499 32470 32504 32506
spec 4429 64 28006
subst 32498 32500 32471 32507 32508
refl 32494
law 32510
subst 32497 32493 32471 32509 32511
+ 32467 1
+ 15625 128
= 32513 32514
+ 869 5
+ 32516 1
= 32517 30394
all 32518
spec 23 2464 4319
spec 32519 112 32520
spec 32515 32387 32521
subst 32469 32494 32472 32512 32522
subst 32469 32472 32381 32492 32523
+ 32379 31131
+ 32467 31820
= 32526 32513
= 31820 1
= 31820 59
subst 32529 6 4461 29999 32332
subst 32528 32394 32387 32443 32530
refl 32525
law 32532
subst 32527 31131 32387 32531 32533
= 32354 32341
= 32353 1
= 32353 9554
subst 32537 6 4461 29999 32371
subst 32536 32395 32379 32429 32538
refl 32338
law 32540
subst 32535 32278 32379 32539 32541
subst 32355 32525 32466 32534 32542
subst 32355 32466 32381 32524 32543
subst 32355 32381 32356 32465 32544
subst 32355 32356 32339 32378 32545
mp 32340 32352 32546
mp 32312 32337 32547
mp 16143 4319 32548
intro 32549
gen 32550
mp 116 4319 32551
intro 32552
dne 32553
intro 32554
intro 32555
gen 32556
gen 32557
gen 32558
mp 227 32311 32559
intro 32560
+ 5 193
= 32562 0
= 193 0
imp 32563 32564
imp 217 32565
all 32566
= 6781 0
imp 32568 1000
ind 217
mp 32569 32570 23452
= 9 0
nz 8
law 32573
s 18
= 32575 1
+ 17 6
= 1 32577
addS 5 1
law 32579
refl 32562
law 32581
subst 32578 32562 9 32580 32582
subst 32576 32562 0 4319 32583
mp 32572 32574 32584
intro 32585
dne 32586
intro 32587
intro 32588
gen 32589
mp 32567 32571 32590
gen 32591
mp 219 32561 32592
intro 32593
spec 24129 1 24130
mp 108 32595 4319
mp 187 32596 4319
mp 186 23458 32597
mp 204 32598 4319
mp 18666 23454 32599
intro 32600
dne 32601
intro 32602
intro 32603
gen 32604
gen 32605
mp 215 32594 32606
intro 32607
spec 1873 1 4319
= 17971 1
= 1 133
refl 135
law 32612
subst 32611 135 17 4319 32613
subst 6061 17 135 32614 6427
= 17971 128
+ 51 4417
+ 112 193
+ 127 6
= 1 32619
= 32619 1
+ 127 4461
= 32622 1
+ 51 10129
= 32624 231
refl 4425
law 32626
subst 32625 113 4417 32461 32627
spec 8406 1 8412
subst 32623 4425 32617 32628 32629
= 32619 128
refl 32618
law 32632
subst 32631 193 231 6797 32633
subst 32621 4424 32617 32630 32634
subst 32620 32618 32617 32635 32633
+ 4372 1
+ 7781 5
= 32638 1
+ 7781 1
= 32640 8405
spec 4465 112 4466
spec 32641 1 32642
subst 32639 4425 32617 32628 32643
= 17971 13
refl 737
law 32646
subst 32645 373 4372 4395 32647
subst 32610 32637 32617 32644 32648
subst 32610 32617 32618 32636 32649
subst 32616 193 5 30686 32650
subst 32610 135 17 32615 32651
mp 1838 32609 32652
intro 32653
mp 1875 4319 32654
intro 32655
gen 32656
mp 196 17216 32657
intro 32658
dne 32659
mp 1841 4319 32660
intro 32661
= 112 113
subst 32663 0 1 17203 13908
subst 6725 25 5 4319 32664
mp 37 4319 32665
intro 32666
dne 32667
mp 1841 4319 32668
intro 32669
mp 192 32662 32670
intro 32671
dne 32672
mp 1841 4319 32673
intro 32674
gen 32675
mp 107 4319 32676
intro 32677
dne 32678
intro 32679
intro 32680
gen 32681
gen 32682
mp 211 32608 32683
intro 32684
imp 1424 17817
all 32686
imp 206 32687
all 32688
imp 97 89
imp 32690 17137
all 32691
ind 206
mp 97 4319 17167
intro 32694
dne 32695
intro 32696
gen 32697
mp 32692 32693 32698
spec 175 1 4319
spec 174 17 32700
spec 32273 1 4319
= 634 6
imp 32703 89
all 32704
imp 32705 89
imp 707 32706
spec 175 17 4319
spec 32707 1 32708
mp 121 32709 4319
subst 4546 193 5 30686 32710
mp 1841 4319 32711
intro 32712
mp 362 32702 32713
mp 354 32701 32714
subst 31807 193 5 30686 32715
mp 17025 4319 32716
intro 32717
gen 32718
mp 196 17216 32719
intro 32720
dne 32721
mp 17817 4319 32722
intro 32723
spec 97 6 4319
subst 17873 0 1 17203 32725
mp 17817 4319 32726
intro 32727
mp 192 32724 32728
intro 32729
dne 32730
intro 32731
gen 32732
intro 32733
gen 32734
mp 32689 32699 32735
mp 207 32685 32736
intro 32737
imp 32564 89
= 6 193
imp 32740 89
all 32741
imp 32742 89
imp 32739 32743
imp 198 32744
all 32745
imp 1000 89
= 0 193
imp 32748 89
all 32749
imp 32750 89
imp 32747 32751
ind 198
mp 1000 4319 17170
intro 32754
dne 32755
intro 32756
mp 32752 32753 32757
= 193 193
spec 32741 1 4319
refl 193
law 32761
mp 32759 32760 32762
intro 32763
intro 32764
intro 32765
gen 32766
mp 32746 32758 32767
mp 199 32738 32768
intro 32769
spec 110 1 4319
spec 109 5 32771
subst 13539 5 1 4319 13578
mp 6513 32772 32773
mp 204 23459 32774
mp 18666 23454 32775
intro 32776
intro 32777
gen 32778
gen 32779
mp 190 32770 32780
intro 32781
nz 1
law 32783
= 32562 6783
+ 1 6
= 32786 6781
= 6 0
imp 32787 32788
+ 1 168
= 32790 13
= 168 5
imp 32791 32792
all 32793
spec 46 193 4319
spec 32794 0 32795
spec 32789 5 32796
= 32577 1
= 1 8419
refl 6783
law 32800
subst 32799 6783 5 18893 32801
subst 29970 5 6783 32802 4319
+ 17 4461
= 32804 1
+ 17 231
= 32806 29979
spec 27848 51 27849
spec 32807 1 32808
subst 32805 4463 29967 29977 32809
= 32577 25
subst 32811 193 231 6797 32582
subst 32798 28956 29967 32810 32812
subst 32798 29967 7 30004 32813
subst 32798 7 6783 32803 32814
mp 32785 32797 32815
mp 32564 32784 32816
mp 89 4319 32817
intro 32818
gen 32819
mp 179 4319 32820
intro 32821
dne 32822
intro 32823
gen 32824
mp 182 32782 32825
intro 32826
spec 32077 1 4319
= 15486 193
subst 14881 25 5 4319 14889
subst 13539 5 25 32830 13578
= 15486 1
+ 51 42
s 25
= 1 15487
= 15487 1
+ 42 51
+ 5 112
+ 32838 51
= 32839 1
+ 1 4406
spec 28957 17 28959
+ 1 3163
+ 5 3049
= 32844 8
refl 32843
law 32846
subst 32845 3163 4406 4420 32847
+ 32838 1
= 32849 27846
spec 22 17 27582
spec 32850 51 32851
subst 32840 32843 32841 32848 32852
subst 32840 32841 32833 32842 32853
s 42
= 1 32839
+ 42 0
s 32857
+ 32838 0
s 32859
= 32860 193
add0 42
law 32862
refl 32858
law 32864
subst 32861 32857 42 32863 32865
addS 42 0
law 32867
subst 32840 32858 32855 32866 32868
refl 32837
law 32870
subst 32856 32837 32855 32869 32871
= 15487 193
spec 4418 1 4419
refl 32834
law 32875
subst 32873 25 42 32874 32876
subst 32836 32855 32837 32872 32877
subst 32836 32837 32833 32854 32878
subst 32835 32834 32833 32879 32876
+ 4372 5
= 32881 1
+ 51 135
= 32883 231
refl 29979
law 32885
subst 32884 25 42 32874 32886
= 32637 4425
spec 4465 17 4466
spec 32888 1 32889
subst 32882 29979 32833 32887 32890
= 15486 13
refl 169
law 32893
subst 32892 168 4406 8433 32894
subst 32832 29978 32833 32891 32895
subst 32832 32833 32834 32880 32896
subst 32829 25 5 32831 32897
mp 170 32828 32898
intro 32899
mp 32079 4319 32900
intro 32901
gen 32902
mp 107 4319 32903
intro 32904
dne 32905
intro 32906
gen 32907
gen 32908
mp 176 32827 32909
intro 32910
spec 130 1 4319
+ 113 5
= 32913 18
= 20087 113
= 10129 112
imp 32915 32916
= 25218 8
= 13875 5
imp 32918 32919
all 32920
spec 40 113 4319
spec 32921 17 32922
spec 32917 5 32923
+ 10129 17
= 32925 1
+ 1 32838
+ 133 5
= 1 32928
= 32928 1
+ 17 127
+ 32931 5
= 32932 1
+ 5 4417
spec 32 112 27864
+ 17 10129
= 32936 25
refl 27846
law 32938
subst 32937 113 4417 32461 32939
+ 32931 1
+ 17 128
= 32941 32942
spec 27541 112 27542
spec 32943 1 32944
subst 32933 27846 32934 32940 32945
subst 32933 32934 32927 32935 32946
= 32928 13
spec 4375 5 4376
refl 159
law 32950
subst 32948 135 32838 32949 32951
subst 32930 32849 32927 32947 32952
subst 32929 159 32927 32953 32951
+ 4417 5
+ 32384 17
= 32956 1
+ 1 135
+ 5 133
= 32959 8
refl 32958
law 32961
subst 32960 135 32838 32949 32962
+ 32384 1
= 32964 4428
spec 22 112 27582
spec 32965 5 32966
subst 32957 32958 32927 32963 32967
= 32925 42
refl 32913
law 32970
subst 32969 113 4417 32461 32971
subst 32926 32955 32927 32968 32972
subst 32926 32927 159 32954 32973
subst 32926 159 18 4319 32974
mp 32914 32924 32975
mp 114 32912 32976
intro 32977
mp 132 4319 32978
intro 32979
gen 32980
mp 162 4319 32981
intro 32982
dne 32983
intro 32984
gen 32985
gen 32986
gen 32987
mp 167 32911 32988
intro 32989
= 15709 146
imp 32991 89
all 32992
imp 32993 89
= 15721 15555
imp 32995 89
all 32996
imp 32997 89
+ 2464 9554
+ 15555 32999
= 33000 146
spec 32996 32999 4319
+ 15625 64
+ 15573 33003
= 33004 2401
= 1 8351
refl 547
law 33007
subst 33006 547 127 4319 33008
subst 22496 127 547 33009 22601
* 8351 5
+ 15625 33011
+ 15573 33012
* 8351 1
= 33013 33014
= 1 10129
refl 113
law 33017
subst 33016 113 17 4319 33018
subst 6061 17 113 33019 6427
= 33013 1
+ 2464 869
+ 9999 33022
+ 64 33023
* 547 113
* 8351 10129
= 1 33026
= 33026 1
+ 5 274
* 33029 4417
+ 17 584
* 33031 32384
= 33032 1
+ 64 2464
+ 9999 869
+ 33034 33035
+ 6752 15625
+ 2327 15816
+ 33037 33038
= 33039 1
+ 2464 33035
+ 64 33041
+ 15625 33038
+ 6752 33043
= 33044 21280
+ 15625 27513
+ 2327 15626
= 33046 33047
spec 30398 9999 30399
spec 33048 869 33049
refl 33042
law 33051
subst 33045 33041 33023 33050 33052
+ 33037 1
= 33054 32483
spec 22139 2464 22140
spec 33055 33035 33056
subst 33040 33042 33024 33053 33057
* 5 4417
* 274 4417
+ 33059 33060
* 17 32384
* 584 32384
+ 33062 33063
= 33064 1
+ 33034 33060
+ 33037 33063
= 33067 33054
= 33063 1
+ 10102 15555
+ 9634 15573
= 33071 1
+ 9999 15555
+ 2327 15573
= 33074 27513
refl 33073
law 33076
subst 33075 15555 869 21040 33077
+ 1 15573
= 33071 33079
refl 33070
law 33081
subst 33080 10102 9999 10106 33082
subst 33072 33073 33035 33078 33083
* 584 8
+ 9634 5272
= 33085 33086
spec 11542 1 11543
spec 33087 112 33088
subst 33069 33070 33035 33084 33089
refl 33066
law 33091
subst 33068 33060 33035 33090 33092
+ 1 33063
= 33064 33094
= 33062 1
+ 59 2464
+ 69 15625
= 33098 15627
refl 33097
law 33100
subst 33099 59 64 21290 33101
spec 72 112 21673
subst 33096 33097 33034 33102 33103
refl 33061
law 33105
subst 33095 33059 33034 33104 33106
subst 33065 33066 33036 33093 33107
* 33031 1
+ 70 5272
= 33109 33110
spec 21323 274 21324
spec 33111 4417 33112
subst 33033 33061 33036 33108 33113
subst 33033 33036 33024 33058 33114
* 33029 113
* 33031 10129
= 33117 33109
refl 33116
law 33119
subst 33118 113 4417 32461 33120
* 1 10129
= 33026 33122
spec 5627 5 5628
refl 33025
law 33125
subst 33123 547 33029 33124 33126
subst 33028 33116 33030 33121 33127
subst 33028 33030 33024 33115 33128
subst 33027 33025 33024 33129 33126
+ 9999 2464
+ 64 33131
+ 869 33132
+ 2327 15625
+ 6752 33134
+ 15816 33135
= 33136 1
+ 869 33131
+ 64 33138
+ 15816 33134
+ 6752 33140
= 33141 21280
= 33140 1
+ 869 2464
+ 9999 33144
+ 15816 15625
+ 2327 33146
= 33147 27513
+ 15816 1
+ 1 15816
= 33149 33150
spec 15 869 4319
spec 33151 2464 33152
refl 33145
law 33154
subst 33148 33144 33022 33153 33155
+ 15816 27513
+ 2327 33149
= 33157 33158
+ 11328 8
+ 11328 1
+ 5 33161
= 33160 33162
all 33163
spec 34 869 4319
spec 33164 9999 33165
spec 33159 2464 33166
subst 33143 33145 33023 33156 33167
refl 33139
law 33169
subst 33142 33138 33023 33168 33170
+ 15816 21280
+ 6752 33149
= 33172 33173
spec 33164 64 33165
spec 33174 33131 33175
subst 33137 33139 33024 33171 33176
* 547 1
+ 2464 33178
+ 869 33179
+ 15816 33012
= 33181 33149
= 33012 1
+ 64 9999
+ 2464 33184
+ 6752 2327
+ 15625 33186
= 33187 1
+ 2464 9999
+ 64 33189
+ 15625 2327
+ 6752 33191
= 33192 21280
spec 15628 9999 15629
refl 33190
law 33195
subst 33193 33189 33131 33194 33196
spec 32484 9999 32485
subst 33188 33190 33132 33197 33198
= 33012 15626
= 33011 1
* 33029 1
* 33031 5
= 33203 1
+ 59 10102
+ 69 9634
= 33206 1
+ 64 10102
+ 6752 9634
= 33209 21280
refl 33208
law 33211
subst 33210 10102 9999 10106 33212
= 33206 21687
refl 33205
law 33215
subst 33214 59 64 21290 33216
subst 33207 33208 33184 33213 33217
spec 33111 1 33112
subst 33204 33205 33184 33218 33219
= 33011 64
refl 33178
law 33222
subst 33221 547 33029 33124 33223
subst 33201 33202 33184 33220 33224
refl 33179
law 33226
subst 33200 33178 33184 33225 33227
subst 33183 33185 33132 33199 33228
refl 33180
law 33230
subst 33182 33179 33132 33229 33231
+ 1 33012
= 33013 33233
+ 15555 33179
refl 33235
law 33236
subst 33234 15555 869 21040 33237
subst 33021 33180 33133 33232 33238
subst 33021 33133 33024 33177 33239
subst 33021 33024 33025 33130 33240
subst 33015 113 17 33020 33241
subst 33005 547 127 33010 33242
mp 33001 33002 33243
intro 33244
mp 32998 4319 33245
intro 33246
gen 33247
mp 116 4319 33248
intro 33249
dne 33250
mp 32994 4319 33251
intro 33252
gen 33253
mp 131 4319 33254
intro 33255
dne 33256
intro 33257
intro 33258
gen 33259
gen 33260
gen 33261
gen 33262
mp 158 32990 33263
intro 33264
+ 1143 1
= 33266 133
imp 33267 89
all 33268
imp 33269 89
+ 15472 1
= 33271 1143
imp 33272 89
all 33273
imp 33274 89
+ 1143 8
= 33276 133
spec 33273 8 4319
+ 15472 18
= 33279 4417
+ 8351 1
= 33279 33281
= 33279 1
+ 112 274
+ 5 33284
+ 1 33285
+ 547 113
+ 8351 10129
= 1 33288
= 33288 1
+ 33029 4417
+ 33031 32384
= 33292 1
+ 1 33284
+ 5 33294
spec 32 33284 27864
+ 274 4417
+ 5 33297
+ 584 32384
+ 17 33299
= 33300 25
= 33299 1
+ 1 1143
+ 5 15472
= 33304 8
spec 5627 112 5628
refl 33303
law 33307
subst 33305 1143 33284 33306 33308
spec 19764 1 19765
spec 7797 112 33310
subst 33302 33303 33294 33309 33311
refl 33298
law 33313
subst 33301 33297 33294 33312 33314
+ 33031 1
+ 17 1214
= 33316 33317
spec 27541 274 27542
spec 33318 4417 33319
subst 33293 33298 33295 33315 33320
subst 33293 33295 33286 33296 33321
+ 33029 113
+ 33031 10129
= 33324 33316
refl 33323
law 33326
subst 33325 113 4417 32461 33327
+ 1 10129
= 33288 33329
refl 33287
law 33331
subst 33330 547 33029 33124 33332
subst 33290 33323 33291 33328 33333
subst 33290 33291 33286 33322 33334
subst 33289 33287 33286 33335 33332
+ 33284 13
+ 127 584
+ 33338 27591
= 33339 1
+ 1 33029
+ 112 33341
+ 5 33031
+ 127 33343
= 33344 1
+ 112 33029
+ 1 33346
+ 127 33031
+ 5 33348
= 33349 8
+ 127 25
= 33351 32942
spec 8410 5 8411
spec 33352 274 33353
refl 33347
law 33355
subst 33350 33346 33285 33354 33356
spec 4429 33029 28006
subst 33345 33347 33286 33357 33358
+ 274 13
+ 112 33360
+ 584 27591
+ 127 33362
= 33363 128
= 33362 1
+ 1 547
+ 5 8351
= 33367 8
refl 33366
law 33369
subst 33368 547 33029 33124 33370
spec 7797 5 33310
subst 33365 33366 33341 33371 33372
refl 33361
law 33374
subst 33364 33360 33341 33373 33375
+ 33338 1
+ 127 1214
= 33377 33378
+ 547 1
= 33380 8407
all 33381
spec 23 112 4319
spec 33382 274 33383
spec 33379 13 33384
subst 33340 33361 33342 33376 33385
subst 33340 33342 33286 33359 33386
+ 33284 8
+ 33338 18
= 33389 33377
refl 33388
law 33391
subst 33390 8 13 27806 33392
+ 1 18
= 33279 33394
refl 33276
law 33396
subst 33395 1143 33284 33306 33397
subst 33283 33388 33337 33393 33398
subst 33283 33337 33286 33387 33399
subst 33283 33286 33287 33336 33400
subst 33282 113 17 33020 33401
subst 33280 547 127 33010 33402
mp 33277 33278 33403
intro 33404
mp 33275 4319 33405
intro 33406
gen 33407
mp 116 4319 33408
intro 33409
dne 33410
mp 33270 4319 33411
intro 33412
gen 33413
mp 131 4319 33414
intro 33415
dne 33416
intro 33417
intro 33418
gen 33419
gen 33420
gen 33421
gen 33422
mp 145 33265 33423
intro 33424
= 4427 17
spec 2908 8 4319
+ 274 18
= 33428 1
= 33428 13
= 1 13875
subst 33431 10129 112 4319 25337
subst 9047 112 10129 33432 9480
+ 1 32384
+ 13875 5
= 1 33435
= 33435 1
+ 25505 5
= 33438 1
+ 5 4374
spec 32 127 27864
+ 17 547
= 33442 25
spec 7786 1 7787
refl 4428
law 33445
subst 33443 128 4374 33444 33446
+ 25505 1
+ 17 2248
= 33448 33449
spec 27541 127 27542
spec 33450 1 33451
subst 33439 4428 33440 33447 33452
subst 33439 33440 33434 33441 33453
= 33435 13
spec 7786 5 7787
refl 20087
law 33457
subst 33455 10129 32384 33456 33458
subst 33437 32964 33434 33454 33459
subst 33436 20087 33434 33460 33458
+ 127 13
+ 274 27591
= 33463 1
+ 5 13875
= 33465 8
refl 33329
law 33467
subst 33466 10129 32384 33456 33468
spec 7798 1 7799
spec 8409 5 33470
subst 33464 33329 33434 33469 33471
= 33428 2248
refl 4427
law 33474
subst 33473 8 13 27806 33475
subst 33429 33462 33434 33472 33476
subst 33429 33434 20087 33461 33477
subst 33430 10129 112 33433 33478
subst 33429 113 17 33020 33479
mp 33426 33427 33480
intro 33481
mp 2910 4319 33482
intro 33483
gen 33484
mp 116 4319 33485
intro 33486
dne 33487
mp 13689 4319 33488
intro 33489
gen 33490
mp 116 4319 33491
intro 33492
dne 33493
intro 33494
intro 33495
gen 33496
gen 33497
gen 33498
mp 126 33425 33499
intro 33500
spec 106 0 4319
= 8419 1
subst 33503 5 1 4319 18893
mp 23503 33502 33504
intro 33505
intro 33506
gen 33507
gen 33508
mp 111 33501 33509
intro 33510
= 6726 193
spec 100 51 4319
= 1 6
subst 33514 193 231 6797 32762
subst 6780 231 193 33515 6771
mp 33512 33513 33516
intro 33517
gen 33518
mp 103 33511 33519
intro 33520
spec 95 1 4319
spec 3 1 4319
mp 3 33522 33523
intro 33524
gen 33525
mp 98 33521 33526
intro 33527
= 6781 1
spec 90 0 4319
mp 33529 33530 6787
intro 33531
gen 33532
mp 93 33528 33533
intro 33534
* 69 193
* 17 221
= 33536 33537
imp 84 33538
all 33539
* 5 8460
= 1110 33541
ind 84
* 69 0
= 33544 1
* 5 0
* 17 0
= 33547 70
= 1 33546
refl 8460
law 33550
subst 33549 8460 0 8462 33551
refl 33546
law 33553
subst 33548 0 8460 33552 33554
= 1 33547
mul0 5
law 33557
subst 33556 33546 0 33558 33554
subst 11208 33546 33541 33555 33559
mul0 59
law 33561
subst 33545 0 33541 33560 33562
mp 33542 33543 33563
* 421 6
= 33565 1
+ 82 69
* 421 5
+ 33568 421
= 33569 1
+ 83 69
+ 30609 421
= 33572 1
+ 59 5
* 17 33574
+ 69 17
* 112 33576
= 33577 328
= 1 32359
mulS 5 1
law 33580
refl 221
law 33582
subst 33579 221 33574 33581 33583
refl 33575
law 33585
subst 33578 33574 221 33584 33586
= 1 33577
+ 69 1
* 112 33589
+ 30609 328
= 33590 33591
spec 9557 59 9558
spec 33592 5 33593
subst 33588 33575 33571 33594 33586
subst 33573 33575 33537 33587 33595
= 33569 29781
refl 33567
law 33598
subst 33597 82 83 4319 33599
subst 33570 33571 33537 33596 33600
mulS 69 1
law 33602
subst 33566 33567 33537 33601 33603
intro 33604
gen 33605
mp 33540 33564 33606
gen 33607
gen 33608
mp 87 33535 33609
intro 33610
* 2157 5
= 33612 1
* 1 18
* 5 2157
= 33615 1
+ 6730 64
+ 2464 6752
= 33618 1
+ 70 64
+ 148 6752
+ 148 1
= 33621 33622
spec 66 1 4319
spec 65 5 33624
refl 33620
law 33626
subst 33623 64 59 33625 33627
= 33618 6754
spec 65 17 33624
refl 33617
law 33631
subst 33629 6730 70 33630 33632
subst 33619 33620 77 33628 33633
* 5 113
+ 2464 59
= 33635 33636
spec 73 17 10014
spec 33637 5 33638
subst 33616 33617 77 33634 33639
* 1 2157
= 3576 33641
spec 66 18 4319
spec 33642 1 33643
subst 33613 33614 77 33640 33644
gen 33645
gen 33646
gen 33647
mp 81 33611 33648
intro 33649
* 17 32562
+ 69 220
= 33651 33652
imp 72 33653
all 33654
* 5 6781
+ 59 33546
= 33656 33657
ind 72
* 17 6783
= 33660 1
= 69 1
+ 59 0
+ 69 0
= 33664 33589
refl 33663
law 33666
subst 33665 0 33546 33559 33667
= 1 33664
add0 59
law 33670
subst 33669 33663 59 33671 33667
subst 33662 33663 33657 33668 33672
= 33660 70
refl 33656
law 33675
subst 33674 6781 1 6787 33676
subst 33661 59 33657 33673 33677
mp 33658 33659 33678
* 112 32577
= 33680 1
* 17 9
* 112 32575
= 33683 1
+ 68 17
* 112 18
+ 33686 112
= 33687 1
+ 71 17
+ 421 148
+ 33690 112
= 33691 1
+ 70 17
+ 69 33693
+ 148 112
+ 421 33695
+ 421 1
= 33696 33697
mulS 17 1
law 33699
subst 32279 220 33693 33700 32281
refl 33694
law 33702
subst 33698 33693 220 33701 33703
+ 33690 1
+ 421 33622
= 33705 33706
+ 14351 5
+ 33708 1
+ 14351 8
= 33709 33710
all 33711
spec 23 69 4319
spec 33712 70 33713
spec 33707 17 33714
subst 33692 33694 33652 33704 33715
= 33687 4417
refl 33685
law 33718
subst 33717 68 71 4319 33719
subst 33688 33689 33652 33716 33720
mulS 17 8
law 33722
subst 33684 33685 33652 33721 33723
= 33680 328
refl 33651
law 33726
subst 33725 32562 9 32580 33727
subst 33681 33682 33652 33724 33728
intro 33729
gen 33730
mp 33655 33679 33731
gen 33732
gen 33733
mp 75 33650 33734
intro 33735
= 221 6798
imp 65 33737
all 33738
= 8460 48
ind 65
= 33546 1
* 0 5
= 1 33743
refl 48
law 33745
subst 33744 48 0 7982 33746
subst 33742 0 48 33747 8462
mp 33740 33741 33748
= 32359 1
= 33576 1
= 1 6738
spec 62 1 4319
spec 61 5 33753
subst 33752 6798 6740 33754 6800
= 33576 42
refl 33574
law 33757
subst 33756 59 64 4319 33758
subst 33751 6740 6798 33755 33759
subst 33750 33574 6798 33760 33581
intro 33761
gen 33762
mp 33739 33749 33763
gen 33764
mp 67 33736 33765
intro 33766
* 6 193
+ 221 193
= 33768 33769
imp 61 33770
all 33771
+ 8460 0
= 31579 33773
ind 61
= 31583 1
+ 33546 0
= 1 33777
add0 8460
law 33779
refl 33773
law 33781
subst 33778 33773 8460 33780 33782
subst 11208 8460 33773 33783 33552
subst 33776 0 33773 33784 31587
mp 33774 33775 33785
* 168 6
= 33787 1
+ 909 168
= 33789 1
+ 60 6
+ 69 5
+ 33792 168
= 33793 1
+ 60 5
s 33795
+ 33792 17
s 33797
= 33798 1
+ 33574 1
s 33800
+ 33576 5
s 33802
= 33803 1
+ 33574 193
+ 33576 6
= 33806 32786
refl 33805
law 33808
subst 33807 33574 221 33584 33809
= 1 33806
addS 33574 1
law 33812
subst 33811 33805 33801 33813 33809
subst 33804 33805 33769 33810 33814
= 33798 193
+ 33792 1
+ 33589 5
= 33817 33818
+ 517 1
+ 33697 5
= 33820 33821
all 33822
spec 29 59 4319
spec 33823 1 33824
spec 33819 5 33825
refl 33796
law 33827
subst 33816 33795 33800 33826 33828
subst 33799 33801 33769 33815 33829
addS 60 5
law 33831
subst 33794 33796 33769 33830 33832
= 33789 32790
subst 33834 58 60 4319 31699
subst 33790 33791 33769 33833 33835
mulS 6 1
law 33837
subst 33788 31697 33769 33836 33838
intro 33839
gen 33840
mp 33772 33786 33841
gen 33842
mp 63 33767 33843
intro 33844
* 51 193
= 33846 193
imp 56 33847
all 33848
* 51 0
= 33850 0
ind 56
mul0 51
law 33853
mp 33851 33852 33854
* 51 6
= 33856 1
+ 55 51
+ 240 51
= 33859 1
+ 55 0
s 33861
+ 240 0
s 33863
= 33864 1
s 55
= 241 193
refl 33866
law 33868
subst 33867 55 1 4319 33869
= 33864 193
add0 55
law 33872
refl 33862
law 33874
subst 33871 33861 55 33873 33875
subst 33865 33866 193 33870 33876
addS 55 0
law 33878
subst 33860 33862 193 33877 33879
mulS 51 1
law 33881
subst 33857 33858 193 33880 33882
intro 33883
gen 33884
mp 33849 33855 33885
mp 57 33845 33886
intro 33887
= 9569 1
+ 8460 1
+ 33546 5
= 33891 1
= 33891 13
refl 33890
law 33894
subst 33893 8460 0 8462 33895
subst 33892 2 1 33523 33896
mulS 1 0
law 33898
subst 33889 33890 1 33897 33899
gen 33900
mp 54 33888 33901
intro 33902
* 0 193
= 33904 0
imp 49 33905
all 33906
* 0 0
= 33908 0
ind 49
mul0 0
law 33911
mp 33909 33910 33912
* 0 6
= 33914 1
+ 48 0
+ 33743 0
= 33917 1
add0 48
law 33919
subst 33918 48 0 4319 33920
mulS 0 1
law 33922
subst 33915 33916 0 33921 33923
intro 33924
gen 33925
mp 33907 33913 33926
mp 50 33903 33927
intro 33928
= 113 25
imp 33930 16143
= 128 8
imp 33932 32292
all 33933
spec 40 17 4319
spec 33934 5 33935
spec 33931 1 33936
= 32838 1
spec 14 5 6770
subst 33938 13 8 33939 4319
subst 8832 42 8 33940 32874
mp 36 33937 33941
intro 33942
gen 33943
gen 33944
gen 33945
mp 47 33929 33946
intro 33947
+ 17 193
= 33949 32562
imp 33950 37
imp 38 33951
all 33952
= 6783 6781
imp 33954 104
ind 38
subst 33503 6781 1 6787 4319
subst 6509 6783 1 33957 32802
intro 33958
mp 33955 33956 33959
= 32834 9
inj 25 8
law 33962
+ 112 6
= 33964 1
subst 33965 32562 9 32580 4319
= 1 33964
addS 17 1
law 33968
refl 33949
law 33970
subst 33967 33949 32834 33969 33971
subst 32836 33949 9 33966 33972
mp 33961 33963 33973
mp 36 4319 33974
intro 33975
intro 33976
gen 33977
mp 33953 33960 33978
gen 33979
gen 33980
mp 41 33948 33981
intro 33982
+ 112 18
= 33984 1
+ 2157 5
= 33986 1
+ 27591 1
+ 8393 1
= 33989 28255
spec 27541 17 27542
spec 33990 1 33991
= 33986 13
spec 4418 5 4419
refl 19
law 33995
subst 33993 18 27591 33994 33996
subst 33987 33988 31 33992 33997
= 1 33986
= 16922 28254
spec 20089 5 20090
spec 34000 1 34001
subst 33999 19 20 34002 33996
subst 33985 19 31 33998 34003
gen 34004
gen 34005
gen 34006
mp 35 33983 34007
intro 34008
+ 17 13
+ 135 17
= 1 34011
spec 20089 1 20090
spec 27540 5 34013
refl 26
law 34015
subst 34012 26 34010 34014 34016
= 33984 113
refl 20
law 34019
subst 34018 8 13 27806 34020
subst 33985 34010 26 34017 34021
subst 33987 20 26 34022 34002
gen 34023
gen 34024
gen 34025
mp 30 34009 34026
intro 34027
+ 18 193
+ 17 32562
= 34029 34030
imp 21 34031
all 34032
+ 8 0
+ 5 6781
= 34034 34035
ind 21
+ 18 0
= 34038 1
= 1 6783
refl 6781
law 34041
subst 34040 6781 1 6787 34042
subst 14872 1 6781 34043 18563
add0 8
law 34045
subst 34039 8 34035 34044 34046
mp 34036 34037 34047
+ 2157 6
= 34049 1
s 19
s 33986
= 34052 1
s 20
s 33984
= 34055 1
+ 17 9
+ 112 32575
= 34058 113
refl 34057
law 34060
subst 34059 9 32562 32583 34061
= 1 34058
addS 17 8
law 34064
subst 34063 34057 34054 34065 34061
subst 34056 34057 34030 34062 34066
= 34052 193
refl 34051
law 34069
subst 34068 19 20 4319 34070
subst 34053 34054 34030 34067 34071
addS 18 1
law 34073
subst 34050 34051 34030 34072 34074
intro 34075
gen 34076
mp 34033 34048 34077
gen 34078
gen 34079
mp 24 34028 34080
intro 34081
= 32562 29962
imp 14 34083
all 34084
= 6781 2
ind 14
= 1 23104
refl 2
law 34089
subst 34088 2 1 33523 34090
subst 23503 1 2 34091 6787
mp 34086 34087 34092
s 13
= 1 29965
spec 11 1 4319
spec 10 5 34096
subst 34095 29962 34094 34097 30010
= 32575 193
refl 9
law 34100
subst 34099 8 13 4319 34101
subst 32576 34094 29962 34098 34102
subst 32798 9 29962 34103 32580
intro 34104
gen 34105
mp 34085 34093 34106
gen 34107
mp 16 34082 34108
intro 34109
+ 6 193
s 32562
= 34111 34112
imp 10 34113
all 34114
+ 193 0
= 34116 6782
ind 10
+ 6 0
= 34119 1
subst 32740 1 6781 34043 32762
add0 193
law 34122
subst 34120 193 6782 34121 34123
mp 34117 34118 34124
+ 168 6
= 34126 1
s 7
s 29968
= 34129 1
s 9
s 32575
= 34132 193
refl 34131
law 34134
subst 34133 9 32562 32583 34135
= 34129 193
refl 34128
law 34138
subst 34137 7 9 4319 34139
subst 34130 34131 34112 34136 34140
addS 6 1
law 34142
subst 34127 34128 34112 34141 34143
intro 34144
gen 34145
mp 34115 34125 34146
gen 34147
mp 12 34110 34148
intro 34149
+ 0 193
= 34151 193
imp 3 34152
all 34153
+ 0 0
= 34155 0
ind 3
mp 34156 34157 18619
+ 0 6
= 34159 1
s 2
s 23104
= 34162 193
refl 34161
law 34164
subst 34163 2 1 4319 34165
addS 0 1
law 34167
subst 34160 34161 193 34166 34168
intro 34169
gen 34170
mp 34154 34158 34171
mp 4 34150 34172"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0)))))) → ((((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0)))))) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + (n1 + (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n1 + (Nat.succ (Nat.succ 0))))) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))) :=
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
