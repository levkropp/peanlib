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
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
v n4
+ 17 3
v n5
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
v n3
+ 25 12
+ 17 1
= 26 27
imp 24 28
+ 20 3
= 30 17
imp 31 7
all 32
imp 33 7
= 12 0
imp 34 35
imp 36 7
imp 29 37
imp 38 7
* 1 5
s 40
= 4 41
imp 42 7
all 43
imp 44 7
* 3 41
+ 46 1
= 12 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 45 52
imp 53 7
s 12
+ 55 3
v n8
= 56 57
imp 58 7
all 59
imp 60 7
s 5
+ 62 3
* 55 25
s 64
= 63 65
imp 66 7
all 67
imp 68 7
* 3 65
+ 70 5
= 17 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 69 76
imp 77 7
v n7
* 5 79
s 80
+ 81 3
s 55
* 83 25
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 17 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 78 98
imp 61 99
all 100
all 101
s 17
+ 103 3
v n6
s 105
* 106 5
s 107
= 104 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 17
= 12 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 121 7
imp 102 122
imp 123 7
imp 124 7
imp 54 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
v n10
= 56 134
imp 135 7
all 136
imp 137 7
* 55 5
s 139
+ 140 3
= 141 85
imp 142 7
all 143
imp 144 7
+ 90 139
= 17 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 145 151
imp 152 7
imp 78 153
imp 138 154
all 155
all 156
s 57
* 158 5
s 159
= 104 160
imp 161 7
all 162
imp 163 7
* 3 160
+ 165 17
= 12 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 164 171
imp 172 7
imp 173 7
imp 157 174
imp 175 7
imp 176 7
imp 54 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 182 7
all 183
imp 184 7
s 79
+ 186 3
= 187 105
imp 188 7
all 189
imp 190 7
= 3 0
imp 191 192
+ 105 3
= 194 79
imp 195 7
all 196
imp 197 7
v n9
+ 199 25
= 200 134
v n15
= 56 202
imp 203 7
all 204
imp 205 7
imp 206 154
all 207
all 208
s 19
+ 210 3
v n13
s 212
* 213 5
s 214
= 211 215
imp 216 7
all 217
imp 218 7
* 3 215
+ 220 19
= 12 221
imp 222 7
all 223
imp 224 7
imp 225 7
imp 219 226
imp 227 7
imp 228 7
imp 209 229
imp 230 7
imp 231 7
imp 54 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 237 7
all 238
imp 239 7
v n14
= 56 241
imp 242 7
all 243
imp 244 7
imp 245 154
all 246
all 247
v n12
s 249
* 250 5
s 251
= 104 252
imp 253 7
all 254
imp 255 7
* 3 252
+ 257 17
= 12 258
imp 259 7
all 260
imp 261 7
imp 262 7
imp 256 263
imp 264 7
imp 265 7
imp 248 266
imp 267 7
imp 268 7
imp 54 269
imp 270 7
imp 271 7
all 272
imp 273 7
imp 274 7
all 275
imp 276 7
imp 61 154
all 278
all 279
s 25
+ 281 3
= 282 108
imp 283 7
all 284
imp 285 7
+ 113 25
= 12 287
imp 288 7
all 289
imp 290 7
imp 291 7
imp 286 292
imp 293 7
imp 294 7
imp 280 295
imp 296 7
imp 297 7
imp 54 298
imp 299 7
imp 300 7
all 301
imp 302 7
imp 303 7
all 304
imp 305 7
* 5 3
* 307 17
= 308 12
imp 309 7
imp 306 310
imp 311 7
imp 312 7
imp 277 313
imp 314 7
imp 315 7
imp 240 316
imp 317 7
imp 318 7
imp 201 319
imp 320 7
imp 321 7
all 322
imp 323 7
imp 324 7
all 325
imp 326 7
imp 327 7
all 328
imp 329 7
imp 330 7
all 331
imp 332 7
imp 198 333
imp 334 7
imp 193 335
imp 336 7
= 12 307
imp 338 7
imp 337 339
imp 340 7
imp 341 7
imp 185 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 347 7
all 348
imp 349 7
= 56 5
imp 351 7
all 352
imp 353 7
imp 350 354
imp 133 355
imp 39 356
all 357
all 358
all 359
imp 16 360
imp 10 361
all 362
all 363"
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
imp 3385 2890
imp 3645 89
imp 3646 89
imp 1075 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3396 104
imp 3655 3656
all 3657
all 3658
all 3659
all 3660
= 113 3046
imp 3662 89
all 3663
imp 3664 89
= 18 3049
imp 3665 3666
+ 3046 1
= 3668 112
imp 3669 89
all 3670
imp 3671 89
imp 3672 1571
imp 3673 89
imp 3667 3674
imp 3675 89
+ 274 584
= 231 3677
imp 3678 89
all 3679
imp 3680 89
+ 127 274
= 231 3682
imp 3681 3683
+ 3677 1
= 3685 51
imp 3686 89
all 3687
imp 3688 89
imp 3689 191
imp 3690 89
imp 3684 3691
imp 3692 89
imp 3693 2883
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 2310
imp 3699 89
imp 3700 89
imp 1075 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3396 3709
imp 3676 3710
imp 1880 3711
all 3712
all 3713
all 3714
all 3715
= 239 127
imp 3717 89
all 3718
imp 3719 89
= 128 3209
imp 3721 89
all 3722
imp 3723 89
= 2157 3046
imp 3724 3725
= 3215 127
imp 3727 89
all 3728
imp 3729 89
imp 3730 2655
imp 3731 89
imp 3726 3732
imp 3733 89
imp 1079 845
all 3735
all 3736
imp 3737 2215
imp 3738 89
imp 3739 89
imp 254 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 2526 2310
imp 3749 89
imp 3750 89
imp 1204 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 186
imp 3748 3760
imp 3734 3761
imp 1576 3762
imp 3720 3763
all 3764
all 3765
all 3766
all 3767
all 3768
= 239 274
imp 3770 89
all 3771
imp 3772 89
= 2248 3060
imp 3774 89
all 3775
imp 3776 89
= 1002 3209
imp 3777 3778
+ 3060 1
= 3780 274
imp 3781 89
all 3782
imp 3783 89
= 112 0
imp 3784 3785
imp 3786 89
imp 3779 3787
imp 3788 89
imp 1044 2386
all 3790
all 3791
imp 3792 1357
imp 3793 89
imp 3794 89
imp 254 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
+ 1013 1
= 3804 591
imp 3805 89
all 3806
imp 3807 89
imp 3808 191
= 2756 762
imp 3810 89
all 3811
imp 3812 89
= 2761 1145
v n16
= 169 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 924
all 3820
all 3821
* 3488 5
s 3823
= 1012 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 274
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3822 3838
imp 3839 89
imp 3840 89
imp 254 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 2786 1728
imp 3850 89
imp 3851 89
imp 3849 3852
imp 3853 89
imp 3854 89
imp 3814 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3813 3869
imp 3870 89
imp 3809 3871
imp 3872 89
imp 3873 2310
imp 3874 89
imp 3875 89
imp 1930 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
= 737 5
imp 3885 89
all 3886
imp 3887 89
imp 3884 3888
imp 3803 3889
imp 3789 3890
imp 3339 3891
imp 3773 3892
= 239 584
imp 3894 89
all 3895
imp 3896 89
= 1214 3062
imp 3898 89
all 3899
imp 3900 89
= 1796 3060
imp 3901 3902
+ 3062 1
= 3904 584
imp 3905 89
all 3906
imp 3907 89
imp 3908 1212
imp 3909 89
imp 3903 3910
imp 3911 89
* 5 795
s 3913
+ 3914 1
= 3915 280
imp 3916 89
all 3917
imp 3918 89
+ 285 3913
= 127 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3919 3925
imp 3926 89
imp 273 3927
imp 1008 3928
all 3929
all 3930
imp 3931 1193
imp 3932 89
imp 3933 89
imp 254 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
+ 1153 1
= 3943 762
imp 3944 89
all 3945
imp 3946 89
imp 3947 191
+ 762 1
= 3949 795
imp 3950 89
all 3951
imp 3952 89
+ 1145 112
= 3954 1266
v n17
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 924
all 3961
all 3962
s 1221
* 3964 5
s 3965
= 1012 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 274
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 89
imp 3963 3980
imp 3981 89
imp 3982 89
imp 254 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
= 634 3824
imp 3992 89
all 3993
imp 3994 89
+ 3829 127
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 4003 89
imp 3822 4004
imp 4005 89
imp 4006 89
imp 254 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 1728
imp 4016 89
imp 4017 89
imp 3991 4018
imp 4019 89
imp 4020 89
imp 3955 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 3953 4035
imp 4036 89
imp 3948 4037
imp 4038 89
imp 4039 2310
imp 4040 89
imp 4041 89
imp 1648 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 186
imp 3942 4051
imp 3912 4052
imp 1218 4053
imp 3897 4054
all 4055
= 239 591
imp 4057 89
all 4058
imp 4059 89
= 2756 3220
imp 4061 89
all 4062
imp 4063 89
+ 584 17
= 4065 3062
imp 4064 4066
+ 3220 1
= 4068 591
imp 4069 89
all 4070
imp 4071 89
imp 4072 2655
imp 4073 89
imp 4067 4074
imp 4075 89
imp 1149 845
all 4077
all 4078
imp 4079 1919
imp 4080 89
imp 4081 89
imp 254 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
+ 1621 1
= 4091 795
imp 4092 89
all 4093
imp 4094 89
imp 4095 191
+ 795 1
= 4097 1004
imp 4098 89
all 4099
imp 4100 89
+ 1266 112
= 4102 1229
v n18
= 169 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 924
all 4109
all 4110
s 3815
* 4112 5
s 4113
= 1012 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 274
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4111 4128
imp 4129 89
imp 4130 89
imp 254 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 634 3966
imp 4140 89
all 4141
imp 4142 89
+ 3971 127
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
imp 4151 89
imp 3963 4152
imp 4153 89
imp 4154 89
imp 254 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 1728
imp 4164 89
imp 4165 89
imp 4139 4166
imp 4167 89
imp 4168 89
imp 4103 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4101 4183
imp 4184 89
imp 4096 4185
imp 4186 89
imp 4187 2310
imp 4188 89
imp 4189 89
imp 2278 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 186
imp 4090 4199
imp 4076 4200
imp 3813 4201
imp 4060 4202
all 4203
all 4204
= 128 795
imp 4206 89
all 4207
imp 4208 89
= 128 3109
imp 4210 89
all 4211
imp 4212 89
= 2157 3220
imp 4213 4214
+ 3109 1
= 4216 127
imp 4217 89
all 4218
imp 4219 89
imp 4220 2655
imp 4221 89
imp 4215 4222
imp 4223 89
+ 1586 1
= 4225 584
imp 4226 89
all 4227
imp 4228 89
imp 4229 191
= 1214 1145
imp 4231 89
all 4232
imp 4233 89
= 1219 1258
v n19
= 169 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 924
all 4241
all 4242
s 3956
* 4244 5
s 4245
= 1012 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 274
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
imp 4259 89
imp 4243 4260
imp 4261 89
imp 4262 89
imp 254 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 2505
imp 4272 89
imp 4273 89
imp 4235 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4234 4288
imp 4289 89
imp 4230 4290
imp 4291 89
imp 4292 2310
imp 4293 89
imp 4294 89
imp 1204 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 186
imp 3748 4304
imp 4224 4305
imp 4209 4306
imp 3720 4307
all 4308
all 4309
all 4310
hyp
spec 3768 127 4312
spec 4311 112 4313
spec 4205 17 4314
spec 4056 5 4315
spec 3893 1 4316
mp 3720 4317 4312
mp 1576 4318 4312
mp 3734 4319 4312
mp 3748 4320 4312
mp 3759 4321 4312
intro 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
intro 4328
intro 4329
gen 4330
gen 4331
intro 4332
+ 584 591
= 231 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 3678
+ 4334 1
= 4340 51
imp 4341 89
all 4342
imp 4343 89
imp 4344 191
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 2811
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 2310
imp 4354 89
imp 4355 89
imp 1204 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
+ 591 762
= 231 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 4335
+ 4365 1
= 4371 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 191
imp 4376 89
imp 4370 4377
imp 4378 89
= 7 762
imp 4380 89
all 4381
imp 4382 89
imp 4383 1571
= 3949 5
imp 4385 89
all 4386
imp 4387 89
= 3954 127
imp 4015 1654
imp 4390 89
imp 4391 89
imp 1368 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4388 4409
imp 4410 89
imp 4384 4411
imp 4412 89
imp 4413 89
imp 4379 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 2310
imp 4420 89
imp 4421 89
imp 1930 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 3888
imp 3803 4431
imp 3773 4432
imp 432 4433
= 231 274
imp 4435 89
all 4436
imp 4437 89
+ 762 795
= 231 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 4366
+ 4439 1
= 4445 51
imp 4446 89
all 4447
imp 4448 89
imp 4449 191
imp 4450 89
imp 4444 4451
imp 4452 89
= 7 795
imp 4454 89
all 4455
imp 4456 89
imp 4457 1571
= 4097 5
imp 4459 89
all 4460
imp 4461 89
= 4102 127
imp 4163 1654
imp 4464 89
imp 4465 89
imp 1368 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4462 4483
imp 4484 89
imp 4458 4485
imp 4486 89
imp 4487 89
imp 4453 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 2310
imp 4494 89
imp 4495 89
imp 1648 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 186
imp 3942 4505
imp 3897 4506
imp 4438 4507
all 4508
= 231 584
imp 4510 89
all 4511
imp 4512 89
* 5 1004
s 4514
+ 4515 1
= 4516 280
imp 4517 89
all 4518
imp 4519 89
+ 285 4514
= 127 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 273 4528
imp 1482 4529
all 4530
all 4531
imp 4532 1536
imp 4533 89
imp 4534 89
imp 254 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
+ 795 584
= 231 4544
imp 4545 89
all 4546
imp 4547 89
+ 762 274
= 231 4549
imp 4548 4550
+ 4544 1
= 4552 51
imp 4553 89
all 4554
imp 4555 89
imp 4556 191
imp 4557 89
imp 4551 4558
imp 4559 89
imp 4560 2883
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 2310
imp 4566 89
imp 4567 89
imp 1075 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 186
imp 4543 4577
imp 3636 4578
imp 4513 4579
all 4580
all 4581
spec 3643 17 4312
spec 4582 112 4583
spec 4509 5 4584
spec 4434 1 4585
= 0 17
imp 4587 89
= 2 112
imp 4589 89
all 4590
imp 4591 89
= 0 1
imp 4593 89
imp 4594 235
imp 97 4595
spec 210 0 4312
spec 4596 17 4597
spec 97 17 4312
mp 4592 4598 4599
= 1012 274
imp 4601 89
all 4602
imp 4603 89
spec 181 127 4312
imp 2252 3485
imp 3334 4606
= 1207 17
imp 4608 89
all 4609
imp 4610 89
= 1207 5
imp 4612 89
all 4613
imp 4614 89
imp 108 4615
imp 4611 4616
all 4617
spec 125 633 4312
spec 4618 112 4619
spec 4607 127 4620
= 633 112
= 635 1
imp 4623 3485
spec 110 633 4312
spec 4624 112 4625
= 3209 1
= 128 127
= 1 112
refl 17
law 4630
subst 4629 17 0 4312 4631
add0 112
law 4633
subst 4628 0 17 4632 4634
= 1 1002
mp 3726 4312 4312
intro 4637
intro 4638
mp 3733 4312 4639
intro 4640
dne 4641
= 2248 3209
imp 4643 89
all 4644
imp 4645 89
imp 2857 2252
imp 3339 4647
= 1214 17
imp 4649 89
all 4650
imp 4651 89
imp 108 2857
imp 4652 4653
all 4654
spec 125 112 4312
spec 4655 127 4656
spec 4648 3046 4657
mp 1576 4658 4312
= 3046 3046
spec 4644 51 4312
refl 3046
law 4662
mp 4660 4661 4663
intro 4664
mp 4646 4659 4665
mp 3724 4642 4666
refl 2157
law 4668
subst 4636 2157 3046 4667 4669
subst 4627 2157 112 4635 4670
+ 51 127
= 1 3209
+ 1 274
= 2248 4674
spec 15 127 4312
spec 4675 51 4676
subst 4673 3046 4672 4677 4663
s 2958
s 2953
= 4680 193
add0 127
law 4682
refl 4679
law 4684
subst 4681 2958 127 4683 4685
addS 127 0
law 4687
subst 4627 4679 633 4686 4688
subst 4673 3046 633 4689 4663
subst 4623 3046 4672 4677 4690
subst 4623 4672 3046 4678 4691
subst 4623 3046 112 4671 4692
mp 4622 4626 4693
mp 1570 4621 4694
mp 1576 4695 4312
mp 4604 4605 4696
intro 4697
refl 0
law 4699
subst 191 0 17 4312 4700
mp 2655 4698 4701
intro 4702
mp 4588 4600 4703
mp 565 4586 4704
mp 3720 4705 4312
mp 3748 4706 4312
imp 3884 4430
imp 3789 4708
imp 3339 4709
= 547 3060
imp 3901 4711
imp 3908 1571
imp 4713 89
imp 4712 4714
imp 4715 89
+ 274 795
= 231 4717
imp 4718 89
all 4719
imp 4720 89
+ 127 762
= 231 4722
imp 4721 4723
+ 4717 1
= 4725 51
imp 4726 89
all 4727
imp 4728 89
imp 4729 191
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 4488
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 2310
imp 4739 89
imp 4740 89
imp 1648 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4050 4749
imp 4716 4750
imp 1218 4751
all 4752
= 113 762
imp 4754 89
all 4755
imp 4756 89
= 113 3220
imp 4758 89
all 4759
imp 4760 89
= 18 3062
imp 4761 4762
= 4068 112
imp 4764 89
all 4765
imp 4766 89
imp 4767 1571
imp 4768 89
imp 4763 4769
imp 4770 89
= 4091 274
imp 4772 89
all 4773
imp 4774 89
imp 4775 191
= 2248 1004
imp 4777 89
all 4778
imp 4779 89
= 2253 1229
imp 4139 2914
imp 4782 89
imp 4783 89
imp 4781 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4780 4798
imp 4799 89
imp 4776 4800
imp 4801 89
imp 4802 2310
imp 4803 89
imp 4804 89
imp 1075 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 3709
imp 4771 4814
imp 4757 4815
all 4816
all 4817
spec 3715 127 4312
spec 4818 112 4819
spec 4753 17 4820
spec 4710 1 4821
mp 1576 4822 4312
mp 3734 4823 4312
mp 3759 4824 4312
mp 4364 4707 4825
intro 4826
intro 4827
intro 4828
intro 4829
intro 4830
gen 4831
gen 4832
gen 4833
gen 4834
gen 4835
mp 3769 4333 4836
intro 4837
imp 4364 89
all 4839
+ 591 274
= 231 4841
imp 4842 89
all 4843
imp 4844 89
+ 584 127
= 231 4846
imp 4845 4847
+ 4841 1
= 4849 51
imp 4850 89
all 4851
imp 4852 89
imp 4853 191
imp 4854 89
imp 4848 4855
imp 4856 89
imp 4857 2303
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 2310
imp 4863 89
imp 4864 89
imp 2226 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
spec 2325 5 4312
spec 4876 17 4877
imp 4353 2890
imp 4879 89
imp 4880 89
imp 1204 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 2526 2890
imp 4890 89
imp 4891 89
imp 1204 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 3873 2890
imp 4901 89
imp 4902 89
imp 1930 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 3884 104
imp 4911 4912
imp 4039 2890
imp 4914 89
imp 4915 89
imp 1648 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4050 104
imp 4924 4925
all 4926
imp 4802 2890
imp 4928 89
imp 4929 89
imp 1075 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4813 104
imp 4938 4939
all 4940
all 4941
spec 3660 127 4312
spec 4942 112 4943
spec 4927 1 4944
spec 4913 5 4945
+ 112 127
= 231 4947
imp 4948 89
all 4949
imp 4950 89
+ 17 112
= 4672 4952
imp 4951 4953
+ 4947 1
= 4955 51
imp 4956 89
all 4957
imp 4958 89
imp 4959 1212
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4419 2890
imp 4964 89
imp 4965 89
imp 1930 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 3683 89
all 4975
imp 4976 89
imp 4977 4948
+ 3682 1
= 4979 51
imp 4980 89
all 4981
imp 4982 89
imp 4983 191
imp 4984 89
imp 4978 4985
imp 4986 89
= 737 591
imp 4988 89
all 4989
imp 4990 89
imp 4991 191
= 2756 112
imp 4993 89
all 4994
imp 4995 89
= 2761 584
imp 1180 3852
imp 4998 89
imp 4999 89
imp 4997 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 4996 5014
imp 5015 89
imp 4992 5016
imp 5017 89
imp 5018 2890
imp 5019 89
imp 5020 89
imp 1930 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4987 5029
imp 4974 5030
imp 4493 2890
imp 5032 89
imp 5033 89
imp 1648 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
= 737 762
imp 5043 89
all 5044
imp 5045 89
imp 5046 191
= 3949 112
imp 5048 89
all 5049
imp 5050 89
= 3954 584
imp 1180 4018
imp 5053 89
imp 5054 89
imp 5052 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5051 5069
imp 5070 89
imp 5047 5071
imp 5072 89
imp 5073 2890
imp 5074 89
imp 5075 89
imp 1648 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 3693 5084
imp 5042 5085
all 5086
imp 4565 2890
imp 5088 89
imp 5089 89
imp 1075 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
= 231 1881
imp 5099 89
all 5100
imp 5101 89
+ 274 17
= 231 5103
imp 5102 5104
+ 1881 1
= 5106 51
imp 5107 89
all 5108
imp 5109 89
imp 5110 191
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 2946
imp 5098 5115
all 5116
all 5117
spec 2951 17 4312
spec 5118 112 5119
spec 5087 1 5120
spec 5031 127 5121
mp 4364 5122 4312
imp 4948 4987
= 8 3682
= 25 3677
imp 5126 89
all 5127
imp 5128 89
imp 5129 5125
= 3685 17
imp 5131 89
all 5132
imp 5133 89
imp 5134 191
imp 5135 89
imp 5130 5136
imp 5137 89
imp 5125 5138
all 5139
spec 3407 4952 4312
spec 5140 51 5141
spec 5124 127 5142
+ 51 274
= 5144 1
+ 1 127
= 128 5146
spec 15 112 4312
spec 5147 17 5148
subst 4627 2157 4952 5149 4670
subst 5145 3046 4952 5150 4678
mp 4953 5143 5151
mp 4963 5123 5152
mp 3759 4946 5153
mp 4900 5154 4312
subst 4430 1 5 5155 4312
mp 4889 4312 5156
intro 5157
gen 5158
mp 4840 4878 5159
intro 5160
dne 5161
intro 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 3716 4838 5169
intro 5170
imp 1109 89
all 5172
spec 988 17 4312
imp 3385 89
all 5175
imp 4611 191
= 25 591
imp 5178 89
all 5179
imp 5180 89
= 1143 1004
imp 1257 1845
imp 5183 89
imp 5184 89
imp 5182 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5181 5199
imp 5200 89
imp 5177 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
spec 2151 127 4312
spec 5206 112 5207
= 112 17
= 127 1
imp 3873 2528
imp 5211 89
imp 5212 89
imp 1930 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 274 59
imp 5222 89
imp 4039 5223
imp 5224 89
imp 5225 89
imp 1648 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
= 112 70
imp 2526 5235
imp 1040 5236
imp 5234 5237
= 584 59
imp 5239 89
imp 4187 5240
imp 5241 89
imp 5242 89
imp 2278 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 3873 2527
imp 1930 5252
imp 5251 5253
all 5254
= 4225 1004
imp 5256 89
all 5257
imp 5258 89
imp 5259 191
+ 1004 1
= 5261 1145
imp 5262 89
all 5263
imp 5264 89
+ 1229 112
= 5266 1258
= 634 4114
imp 5268 89
all 5269
imp 5270 89
+ 4119 127
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 89
imp 4111 5280
imp 5281 89
imp 5282 89
imp 254 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 1728
imp 5292 89
imp 5293 89
imp 4271 5294
imp 5295 89
imp 5296 89
imp 5267 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5265 5311
imp 5312 89
imp 5260 5313
imp 5314 89
imp 5315 2528
imp 5316 89
imp 5317 89
imp 1294 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 4039 2309
imp 1648 5327
imp 5326 5328
all 5329
all 5330
+ 1267 1
= 5332 584
imp 5333 89
all 5334
imp 5335 89
imp 5336 191
= 1214 1266
imp 5338 89
all 5339
imp 5340 89
= 1219 1221
v n20
= 169 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 924
all 5348
all 5349
s 4104
* 5351 5
s 5352
= 1012 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 274
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 89
imp 5350 5367
imp 5368 89
imp 5369 89
imp 254 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 2505
imp 5379 89
imp 5380 89
imp 5342 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5341 5395
imp 5396 89
imp 5337 5397
imp 5398 89
imp 5399 2528
imp 5400 89
imp 5401 89
imp 1204 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
= 4091 127
imp 5411 89
all 5412
imp 5413 89
imp 5414 191
= 128 1004
imp 5416 89
all 5417
imp 5418 89
= 1577 1229
imp 4139 2543
imp 5421 89
imp 5422 89
imp 5420 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5419 5437
imp 5438 89
imp 5415 5439
imp 5440 89
imp 5441 2309
imp 2226 5442
imp 5410 5443
all 5444
all 5445
all 5446
spec 2571 274 4312
spec 5447 127 5448
spec 5331 17 5449
spec 5255 5 5450
spec 5238 1 5451
mp 5221 5452 4312
mp 1075 5453 4312
mp 3385 5454 4312
subst 4629 17 59 5455 4631
imp 3873 5223
imp 5457 89
imp 5458 89
imp 1930 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 4039 5240
imp 5468 89
imp 5469 89
imp 1648 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 127 70
imp 2526 5479
imp 1040 5480
imp 5478 5481
= 591 59
imp 5483 89
imp 4187 5484
imp 5485 89
imp 5486 89
imp 2278 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 3873 5222
imp 1930 5496
imp 5495 5497
all 5498
spec 5331 112 5449
spec 5499 5 5500
spec 5482 1 5501
mp 5467 5502 4312
mp 1075 5503 4312
mp 3385 5504 4312
subst 5210 59 17 5456 5505
mp 5209 4312 5506
intro 5507
gen 5508
mp 5176 5208 5509
intro 5510
dne 5511
mp 37 4312 5512
intro 5513
gen 5514
mp 5173 5174 5515
intro 5516
dne 5517
intro 5518
intro 5519
gen 5520
gen 5521
gen 5522
gen 5523
mp 3661 5171 5524
intro 5525
= 112 193
imp 5527 89
all 5528
spec 236 17 4312
= 231 238
imp 5531 89
all 5532
imp 5533 89
= 239 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 235
imp 5534 5539
imp 108 235
imp 319 5541
all 5542
spec 125 51 4312
spec 5543 238 5544
spec 5540 17 5545
spec 102 51 4312
mp 5534 5546 5547
mp 3636 5548 4312
mp 565 5530 5549
imp 2433 924
all 5551
all 5552
imp 5553 3602
imp 5554 89
imp 5555 89
imp 254 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
+ 762 633
= 231 5565
imp 5566 89
all 5567
imp 5568 89
+ 591 373
= 231 5570
imp 5569 5571
+ 5565 1
= 5573 51
imp 5574 89
all 5575
imp 5576 89
imp 5577 191
imp 5578 89
imp 5572 5579
imp 5580 89
= 7 633
imp 5582 89
all 5583
imp 5584 89
imp 5585 1571
= 634 5
imp 5587 89
all 5588
imp 5589 89
= 1688 127
imp 1724 1654
imp 5592 89
imp 5593 89
imp 1368 5594
imp 5595 89
imp 5596 89
imp 5591 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5590 5611
imp 5612 89
imp 5586 5613
imp 5614 89
imp 5615 89
imp 5581 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 2890
imp 5622 89
imp 5623 89
imp 5564 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
= 169 635
imp 5633 89
all 5634
imp 5635 89
imp 5636 3928
all 5637
all 5638
s 373
* 5640 5
s 5641
= 1012 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 274
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
imp 5655 89
imp 5639 5656
imp 5657 89
imp 5658 89
imp 254 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 865 4529
all 5668
all 5669
= 3330 874
imp 5671 89
all 5672
imp 5673 89
+ 879 584
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5682 89
imp 5670 5683
imp 5684 89
imp 5685 89
imp 254 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
= 169 1013
imp 5695 89
all 5696
imp 5697 89
imp 5698 924
all 5699
all 5700
s 861
* 5702 5
s 5703
= 634 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 127
= 17 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
imp 5717 89
imp 5701 5718
imp 5719 89
imp 5720 89
imp 254 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
+ 795 635
= 231 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 5566
+ 5730 1
= 5736 51
imp 5737 89
all 5738
imp 5739 89
imp 5740 191
imp 5741 89
imp 5735 5742
imp 5743 89
= 7 635
imp 5745 89
all 5746
imp 5747 89
imp 5748 1571
= 1012 5
imp 5750 89
all 5751
imp 5752 89
+ 1013 112
= 5754 127
= 634 1770
imp 5756 89
all 5757
imp 5758 89
+ 1775 127
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
imp 5767 89
imp 1767 5768
imp 5769 89
imp 5770 89
imp 254 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 1654
imp 5780 89
imp 5781 89
imp 1368 5782
imp 5783 89
imp 5784 89
imp 5755 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5753 5799
imp 5800 89
imp 5749 5801
imp 5802 89
imp 5803 89
imp 5744 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 2310
imp 5810 89
imp 5811 89
imp 5729 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 5590
imp 5694 5821
imp 319 5822
imp 4513 5823
= 231 591
imp 5825 89
all 5826
imp 5827 89
* 5 1145
s 5829
+ 5830 1
= 5831 280
imp 5832 89
all 5833
imp 5834 89
+ 285 5829
= 127 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 273 5843
imp 2433 5844
all 5845
all 5846
imp 5847 3602
imp 5848 89
imp 5849 89
imp 254 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
+ 1004 861
= 231 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 5731
+ 5859 1
= 5865 51
imp 5866 89
all 5867
imp 5868 89
imp 5869 191
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 3548
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 2310
imp 5879 89
imp 5880 89
imp 3459 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 186
imp 5858 5890
imp 565 5891
imp 5828 5892
all 5893
= 231 762
imp 5895 89
all 5896
imp 5897 89
* 5 1266
s 5899
+ 5900 1
= 5901 280
imp 5902 89
all 5903
imp 5904 89
+ 285 5899
= 127 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 273 5913
imp 2433 5914
all 5915
all 5916
imp 5917 3602
imp 5918 89
imp 5919 89
imp 254 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
+ 1145 861
= 231 5929
imp 5930 89
all 5931
imp 5932 89
+ 1004 635
= 231 5934
imp 5933 5935
+ 5929 1
= 5937 51
imp 5938 89
all 5939
imp 5940 89
imp 5941 191
imp 5942 89
imp 5936 5943
imp 5944 89
imp 5945 3548
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 2310
imp 5951 89
imp 5952 89
imp 3459 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 186
imp 5928 5962
imp 565 5963
imp 5898 5964
all 5965
all 5966
spec 3631 127 4312
spec 5967 1 5968
spec 5894 17 5969
spec 5824 5 5970
mp 4438 5971 4312
= 239 6
imp 5973 89
all 5974
imp 5975 89
imp 5976 235
spec 342 51 4312
spec 5977 1 5978
subst 5538 112 193 4312 4312
mp 5976 5979 5980
mp 235 5972 5981
imp 583 4529
all 5983
all 5984
s 3037
= 3330 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 584
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
imp 5999 89
imp 5985 6000
imp 6001 89
imp 6002 89
imp 254 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
subst 6011 112 193 4312 4312
mp 5667 5982 6012
+ 795 127
= 231 6014
imp 6015 89
all 6016
imp 6017 89
= 231 2253
imp 6018 6019
+ 6014 1
= 6021 51
imp 6022 89
all 6023
imp 6024 89
imp 6025 191
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 2722
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 2528
imp 6035 89
imp 6036 89
imp 1547 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
subst 6045 112 193 4312 4312
mp 5632 6013 6046
mp 1841 4312 6047
intro 6048
gen 6049
mp 5529 5550 6050
intro 6051
dne 6052
intro 6053
intro 6054
intro 6055
intro 6056
gen 6057
gen 6058
gen 6059
gen 6060
mp 3644 5526 6061
intro 6062
imp 1079 3928
all 6064
all 6065
imp 6066 1098
imp 6067 89
imp 6068 89
imp 254 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 755 4529
all 6080
all 6081
imp 6082 849
imp 6083 89
imp 6084 89
imp 254 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
spec 907 112 4312
spec 6096 17 6097
+ 795 762
= 231 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 2735
+ 6099 1
= 6105 51
imp 6106 89
all 6107
imp 6108 89
imp 6109 191
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 4414
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 2310
imp 6119 89
imp 6120 89
imp 1930 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
+ 1004 274
= 231 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 6015
+ 6132 1
= 6138 51
imp 6139 89
all 6140
imp 6141 89
imp 6142 191
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 2303
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 2310
imp 6152 89
imp 6153 89
imp 2226 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
spec 2325 127 4312
spec 6165 112 6166
* 584 17
s 6168
+ 6169 1
= 6170 112
imp 6171 89
all 6172
imp 6173 89
= 634 6169
imp 6175 89
all 6176
imp 6177 89
* 591 112
s 6179
= 1012 6180
imp 6181 89
all 6182
imp 6183 89
+ 6180 1
= 6185 5
imp 6186 89
all 6187
imp 6188 89
imp 6189 5753
imp 6184 6190
= 3330 17
imp 6192 89
all 6193
imp 6194 89
imp 108 3485
imp 6195 6196
all 6197
* 274 5
s 6199
spec 125 373 4312
spec 6198 6200 6201
spec 6191 17 6202
= 373 6200
= 633 1
imp 6205 5753
spec 110 373 4312
spec 6206 6200 6207
= 633 193
= 1 6168
* 584 1
* 1 584
= 6211 6212
spec 66 274 4312
spec 6213 5 6214
refl 6199
law 6216
subst 6210 6199 275 6215 6217
imp 3428 4529
all 6219
all 6220
= 3330 3434
imp 6222 89
all 6223
imp 6224 89
+ 3439 584
= 17 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6225 6231
imp 6232 89
imp 6233 89
imp 6221 6234
imp 6235 89
imp 6236 89
imp 254 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 1044 4529
all 6246
all 6247
imp 6248 1064
imp 6249 89
imp 6250 89
imp 254 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 1008 5844
all 6260
all 6261
imp 6262 1029
imp 6263 89
imp 6264 89
imp 254 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
= 169 1621
imp 6274 89
all 6275
imp 6276 89
imp 6277 5844
all 6278
all 6279
s 1013
* 6281 5
s 6282
= 737 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 112
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 6296 89
imp 6280 6297
imp 6298 89
imp 6299 89
imp 254 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
* 17 584
= 1 6309
imp 6308 6310
imp 6273 6311
imp 1149 5914
all 6313
all 6314
imp 6315 1919
imp 6316 89
imp 6317 89
imp 254 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 2027 5914
all 6327
all 6328
= 737 2033
imp 6330 89
all 6331
imp 6332 89
+ 2038 112
= 17 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6333 6339
imp 6340 89
imp 6341 89
imp 6329 6342
imp 6343 89
imp 6344 89
imp 254 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
= 1 830
imp 6353 6354
imp 6326 6355
all 6356
* 5 1229
s 6358
+ 6359 1
= 6360 280
imp 6361 89
all 6362
imp 6363 89
+ 285 6358
= 127 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6364 6370
imp 6371 89
imp 273 6372
imp 1482 6373
all 6374
all 6375
imp 6376 1536
imp 6377 89
imp 6378 89
imp 254 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 2433 6373
all 6388
all 6389
imp 6390 2452
imp 6391 89
imp 6392 89
imp 254 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
= 1 2371
imp 6401 6402
imp 6387 6403
all 6404
all 6405
spec 2470 274 4312
spec 6406 127 6407
spec 6357 5 6408
spec 6312 112 6409
mp 6259 6410 4312
mp 6245 6411 4312
subst 5210 275 6199 6218 6412
refl 373
law 6414
subst 6209 112 6199 6413 6415
mp 6204 6208 6416
mp 6178 6203 6417
* 2227 5
+ 6419 1
= 6420 112
imp 6421 89
all 6422
imp 6423 89
= 6170 6419
imp 6425 89
all 6426
imp 6427 89
* 2739 17
= 6185 6429
imp 6430 89
all 6431
imp 6432 89
+ 6429 1
= 6434 5
imp 6435 89
all 6436
imp 6437 89
imp 6438 6189
imp 6433 6439
* 762 127
s 6441
+ 6442 1
= 6443 17
imp 6444 89
all 6445
imp 6446 89
= 6443 5
imp 6448 89
all 6449
imp 6450 89
imp 108 6451
imp 6447 6452
all 6453
* 1796 1
spec 125 6200 4312
spec 6454 6455 6456
spec 6440 17 6457
= 3330 2227
imp 6459 89
all 6460
imp 6461 89
= 1207 2739
imp 6463 89
all 6464
imp 6465 89
* 2739 5
= 6185 6467
imp 6468 89
all 6469
imp 6470 89
imp 121 6471
imp 565 6472
imp 6466 6473
= 3804 2734
imp 6475 89
all 6476
imp 6477 89
* 762 17
s 6479
+ 6480 1
* 2734 5
= 6481 6482
imp 6483 89
all 6484
imp 6485 89
imp 108 6486
imp 319 6487
imp 6478 6488
all 6489
= 3943 112
imp 6491 89
all 6492
imp 6493 89
* 795 17
s 6495
+ 6496 1
= 6497 148
imp 6498 89
all 6499
imp 6500 89
imp 108 6501
imp 319 6502
imp 6494 6503
all 6504
all 6505
spec 2483 274 4312
spec 6506 1796 6507
spec 6490 5 6508
spec 6474 1 6509
+ 0 584
s 6511
+ 6512 1
= 6513 2227
imp 6514 89
all 6515
imp 6516 89
= 3330 6512
imp 6518 89
all 6519
imp 6520 89
+ 0 591
s 6522
= 1207 6523
imp 6524 89
all 6525
imp 6526 89
+ 6523 1
= 6528 5
imp 6529 89
all 6530
imp 6531 89
imp 6532 4615
imp 6527 6533
= 3804 17
imp 6535 89
all 6536
imp 6537 89
= 3804 5
imp 6539 89
all 6540
imp 6541 89
imp 108 6542
imp 6538 6543
all 6544
+ 0 274
s 6546
spec 125 635 4312
spec 6545 6547 6548
spec 6534 1796 6549
= 635 6547
= 861 1
imp 6552 4615
spec 110 635 4312
spec 6553 6547 6554
= 1 6512
= 6512 1
+ 1 584
= 1214 6558
spec 15 274 4312
spec 6559 51 6560
= 1 3060
= 3060 1
+ 584 0
s 6564
= 6565 193
add0 274
law 6567
refl 4680
law 6569
subst 6566 2953 274 6568 6570
addS 274 0
law 6572
subst 6563 4680 635 6571 6573
refl 3209
law 6575
subst 6562 3209 635 6574 6576
= 6512 193
spec 3 274 4312
refl 6547
law 6580
subst 6578 6546 274 6579 6581
subst 6557 635 3209 6577 6582
subst 6557 3209 5144 6561 6583
subst 6556 6547 5144 6584 6581
subst 6552 3209 5144 6561 6577
subst 6552 5144 6547 6585 6586
mp 6551 6555 6587
mp 6521 6550 6588
= 3685 2227
imp 6590 89
all 6591
imp 6592 89
= 6513 3677
imp 6594 89
all 6595
imp 6596 89
= 6528 4334
imp 6598 89
all 6599
imp 6600 89
= 4340 5
imp 6602 89
all 6603
imp 6604 89
imp 6605 6532
imp 6601 6606
+ 0 762
s 6608
+ 6609 1
= 6610 17
imp 6611 89
all 6612
imp 6613 89
= 6610 5
imp 6615 89
all 6616
imp 6617 89
imp 108 6618
imp 6614 6619
all 6620
spec 125 6547 4312
spec 6621 3682 6622
spec 6607 1796 6623
= 1214 584
imp 6625 89
all 6626
imp 6627 89
+ 584 5
= 6528 6629
imp 6630 89
all 6631
imp 6632 89
imp 2760 6633
imp 4513 6634
+ 0 17
s 6636
+ 6637 1
+ 591 5
= 6638 6639
imp 6640 89
all 6641
imp 6642 89
imp 108 6643
imp 5828 6644
all 6645
= 6638 135
imp 6647 89
all 6648
imp 6649 89
imp 108 6650
imp 565 6651
all 6652
all 6653
spec 2495 0 4312
spec 6654 127 6655
spec 6646 274 6656
spec 6635 274 6657
mp 4438 6658 4312
spec 92 274 4312
mp 6628 6659 6660
mp 6597 6624 6661
= 3682 1796
= 3677 1
imp 6664 6605
spec 110 3682 4312
spec 6665 1796 6666
= 1 2227
spec 6559 127 6560
refl 1796
law 6670
subst 6668 1796 3682 6669 6671
mp 6663 6667 6672
mp 6593 6662 6673
mp 6517 6589 6674
mp 6462 6510 6675
= 737 1015
imp 6677 89
all 6678
imp 6679 89
+ 1020 112
= 17 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6688 89
imp 6262 6689
imp 6690 89
imp 6691 89
imp 254 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 235
imp 755 5914
all 6702
all 6703
imp 6704 849
imp 6705 89
imp 6706 89
imp 254 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 235
all 6716
spec 2500 274 4312
mp 4513 6718 4312
spec 6717 127 6719
spec 6701 5 6720
mp 6259 6721 4312
mp 319 6676 6722
+ 1004 795
= 231 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 6100
+ 6724 1
= 6730 51
imp 6731 89
all 6732
imp 6733 89
imp 6734 191
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 4488
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 2310
imp 6744 89
imp 6745 89
imp 1648 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 121
imp 6273 6755
+ 1145 1004
= 231 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 6725
+ 6757 1
= 6763 51
imp 6764 89
all 6765
imp 6766 89
imp 6767 191
imp 6768 89
imp 6762 6769
imp 6770 89
= 7 1004
imp 6772 89
all 6773
imp 6774 89
imp 6775 1571
= 5261 5
imp 6777 89
all 6778
imp 6779 89
= 5266 127
imp 5291 1654
imp 6782 89
imp 6783 89
imp 1368 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6780 6801
imp 6802 89
imp 6776 6803
imp 6804 89
imp 6805 89
imp 6771 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 2310
imp 6812 89
imp 6813 89
imp 2278 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 108
imp 6326 6823
all 6824
+ 1266 584
= 231 6826
imp 6827 89
all 6828
imp 6829 89
+ 1145 274
= 231 6831
imp 6830 6832
+ 6826 1
= 6834 51
imp 6835 89
all 6836
imp 6837 89
imp 6838 191
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 2883
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 2310
imp 6848 89
imp 6849 89
imp 1075 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 108
imp 6387 6859
all 6860
all 6861
spec 3588 274 4312
spec 6862 127 6863
spec 6825 5 6864
spec 6756 1 6865
mp 6259 6866 4312
mp 6129 6867 4312
mp 108 6723 6868
mp 6428 6458 6869
= 6455 17
= 6419 1
imp 6872 6438
spec 110 6455 4312
spec 6873 17 6874
+ 795 1013
= 231 6876
imp 6877 89
all 6878
imp 6879 89
+ 762 1048
= 231 6881
imp 6880 6882
+ 6876 1
= 6884 51
imp 6885 89
all 6886
imp 6887 89
imp 6888 191
imp 6889 89
imp 6883 6890
imp 6891 89
= 7 1013
imp 6893 89
all 6894
imp 6895 89
imp 6896 1571
+ 1586 112
= 6898 127
= 169 4112
imp 6900 89
all 6901
imp 6902 89
imp 6903 924
all 6904
all 6905
s 3488
* 6907 5
s 6908
= 634 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 127
= 17 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
imp 6922 89
imp 6906 6923
imp 6924 89
imp 6925 89
imp 254 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 1654
imp 6935 89
imp 6936 89
imp 1368 6937
imp 6938 89
imp 6939 89
imp 6899 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6542 6954
imp 6955 89
imp 6897 6956
imp 6957 89
imp 6958 89
imp 6892 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 2528
imp 6965 89
imp 6966 89
imp 2058 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
+ 1004 1153
= 231 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 6877
+ 6976 1
= 6982 51
imp 6983 89
all 6984
imp 6985 89
imp 6986 191
imp 6987 89
imp 6981 6988
imp 6989 89
= 7 1153
imp 6991 89
all 6992
imp 6993 89
imp 6994 1571
= 3943 5
imp 6996 89
all 6997
imp 6998 89
+ 1267 112
= 7000 127
= 169 4244
imp 7002 89
all 7003
imp 7004 89
imp 7005 924
all 7006
all 7007
s 3964
* 7009 5
s 7010
= 634 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 127
= 17 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
imp 7024 89
imp 7008 7025
imp 7026 89
imp 7027 89
imp 254 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 1654
imp 7037 89
imp 7038 89
imp 1368 7039
imp 7040 89
imp 7041 89
imp 7001 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6999 7056
imp 7057 89
imp 6995 7058
imp 7059 89
imp 7060 89
imp 6990 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 5223
imp 7067 89
imp 7068 89
imp 1724 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
* 2227 1
= 112 7078
imp 6754 7079
imp 7077 7080
+ 1145 1621
= 231 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 6977
+ 7082 1
= 7088 51
imp 7089 89
all 7090
imp 7091 89
imp 7092 191
imp 7093 89
imp 7087 7094
imp 7095 89
= 7 1621
imp 7097 89
all 7098
imp 7099 89
imp 7100 1571
= 4091 5
imp 7102 89
all 7103
imp 7104 89
+ 1230 112
= 7106 127
= 169 5351
imp 7108 89
all 7109
imp 7110 89
imp 7111 924
all 7112
all 7113
s 4112
* 7115 5
s 7116
= 634 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 127
= 17 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
imp 7130 89
imp 7114 7131
imp 7132 89
imp 7133 89
imp 254 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 1654
imp 7143 89
imp 7144 89
imp 1368 7145
imp 7146 89
imp 7147 89
imp 7107 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7105 7162
imp 7163 89
imp 7101 7164
imp 7165 89
imp 7166 89
imp 7096 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 2890
imp 7173 89
imp 7174 89
imp 5779 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
* 2739 1
= 5 7184
imp 6822 7185
imp 7183 7186
all 7187
+ 1266 861
= 231 7189
imp 7190 89
all 7191
imp 7192 89
+ 1145 635
= 231 7194
imp 7193 7195
+ 7189 1
= 7197 51
imp 7198 89
all 7199
imp 7200 89
imp 7201 191
imp 7202 89
imp 7196 7203
imp 7204 89
imp 7205 3548
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 2890
imp 7211 89
imp 7212 89
imp 3459 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
+ 762 17
* 7222 1
= 5 7223
imp 6858 7224
imp 7221 7225
all 7226
all 7227
spec 3582 274 4312
spec 7228 127 7229
spec 7188 17 7230
spec 7081 1 7231
mp 6975 7232 4312
mp 6129 7233 4312
subst 4629 17 6455 7234 4631
mp 6871 6875 7235
mp 6424 6870 7236
mp 6174 6418 7237
mp 1875 4312 7238
intro 7239
gen 7240
mp 6131 6167 7241
intro 7242
dne 7243
mp 1841 4312 7244
intro 7245
gen 7246
mp 6079 6098 7247
intro 7248
dne 7249
intro 7250
intro 7251
intro 7252
intro 7253
gen 7254
gen 7255
gen 7256
gen 7257
mp 3632 6063 7258
intro 7259
imp 3624 108
imp 3613 7261
all 7262
all 7263
imp 3587 7264
all 7265
imp 258 845
all 7267
all 7268
imp 7269 1381
imp 7270 89
imp 7271 89
imp 254 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
= 231 6564
imp 7281 89
all 7282
imp 7283 89
imp 7284 2954
+ 6564 1
= 7286 51
imp 7287 89
all 7288
imp 7289 89
imp 7290 191
imp 7291 89
imp 7285 7292
imp 7293 89
imp 7294 2995
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 2310
imp 7300 89
imp 7301 89
imp 1392 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 108
imp 7280 7311
all 7312
all 7313
ind 3587
= 17 1
imp 7316 121
spec 110 5 4312
spec 7317 1 7318
= 1 5
+ 591 0
= 231 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 7281
+ 7321 1
= 7327 51
imp 7328 89
all 7329
imp 7330 89
imp 7331 191
imp 7332 89
imp 7326 7333
imp 7334 89
imp 7335 2995
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 2310
imp 7341 89
imp 7342 89
imp 1392 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 1452
spec 3013 17 4312
spec 7352 1 7353
mp 7310 7354 4312
refl 1
law 7356
subst 7320 1 51 7355 7357
imp 258 2386
all 7359
all 7360
imp 7361 1440
imp 7362 89
imp 7363 89
imp 254 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 1452
spec 2358 17 4312
spec 7373 5 7374
mp 7280 7375 4312
subst 7316 51 1 7358 7376
mp 104 7319 7377
intro 7378
intro 7379
gen 7380
gen 7381
mp 7314 7315 7382
+ 6168 1
= 7384 112
imp 7385 89
all 7386
imp 7387 89
= 128 6168
imp 7389 89
all 7390
imp 7391 89
= 2248 6179
imp 7393 89
all 7394
imp 7395 89
+ 6179 1
= 7397 5
imp 7398 89
all 7399
imp 7400 89
imp 7401 2252
imp 7396 7402
spec 4655 6199 4656
spec 7403 17 7404
= 112 6199
imp 5210 2252
spec 110 112 4312
spec 7407 6199 7408
mp 7406 7409 6413
mp 7392 7405 7410
= 7384 6419
imp 7412 89
all 7413
imp 7414 89
= 7397 6429
imp 7416 89
all 7417
imp 7418 89
imp 6438 7401
imp 7419 7420
+ 6441 1
= 7422 17
imp 7423 89
all 7424
imp 7425 89
= 7422 5
imp 7427 89
all 7428
imp 7429 89
imp 108 7430
imp 7426 7431
all 7432
spec 125 6199 4312
spec 7433 6455 7434
spec 7421 17 7435
= 1214 2227
imp 7437 89
all 7438
imp 7439 89
= 2756 2739
imp 7441 89
all 7442
imp 7443 89
= 7397 6467
imp 7445 89
all 7446
imp 7447 89
imp 121 7448
imp 7444 7449
= 3949 2734
imp 7451 89
all 7452
imp 7453 89
+ 6479 1
= 7455 6482
imp 7456 89
all 7457
imp 7458 89
imp 108 7459
imp 7454 7460
all 7461
= 4097 112
imp 7463 89
all 7464
imp 7465 89
+ 6495 1
= 7467 148
imp 7468 89
all 7469
imp 7470 89
imp 108 7471
imp 7466 7472
all 7473
all 7474
spec 157 274 4312
spec 7475 1796 7476
spec 7462 5 7477
spec 7450 1 7478
= 1796 1796
spec 7438 127 4312
mp 7480 7481 6671
intro 7482
mp 7440 7479 7483
spec 6825 5 4312
spec 6756 1 7485
mp 6259 7486 4312
mp 6129 7487 4312
mp 108 7484 7488
mp 7415 7436 7489
mp 6424 7490 7236
mp 7388 7411 7491
mp 132 4312 7492
intro 7493
gen 7494
mp 6131 6167 7495
intro 7496
dne 7497
mp 117 4312 7498
intro 7499
gen 7500
mp 6079 6098 7501
intro 7502
dne 7503
intro 7504
intro 7505
gen 7506
gen 7507
intro 7508
gen 7509
mp 7266 7383 7510
gen 7511
mp 3589 7260 7512
intro 7513
= 2157 0
imp 7515 89
= 1002 193
imp 7517 89
all 7518
spec 198 2157 4312
mp 7516 7520 4312
* 1002 5
= 17 7522
= 112 1
+ 1 51
* 7525 5
* 1796 17
= 1 7527
* 1 17
+ 5 51
* 7530 17
= 7529 7531
= 1 1796
refl 1002
law 7534
subst 7533 1002 193 4312 7535
* 6 17
= 7537 1
+ 64 5
= 1 7531
= 7531 1
* 231 5
+ 51 5
* 7543 17
= 7544 1
+ 5 64
= 25 42
spec 15 5 4312
spec 7547 64 7548
+ 240 64
* 51 17
* 5 17
+ 7551 7552
+ 1 7552
= 7553 7554
spec 56 5 4312
refl 7550
law 7557
subst 7555 240 5 7556 7558
* 7543 1
+ 55 59
= 7560 7561
all 7562
spec 80 51 4312
spec 7563 1 7564
spec 7562 5 7565
subst 7545 7550 7546 7559 7566
subst 7545 7546 7539 7549 7567
= 7531 7529
spec 15 1 4312
spec 14 51 7570
refl 7526
law 7572
subst 7569 7525 231 7571 7573
subst 7541 7542 7539 7568 7574
subst 7540 7526 7539 7575 7573
= 7537 7529
= 6 1
= 1 7530
= 7530 1
+ 1 0
s 7581
+ 5 0
s 7583
= 7584 193
add0 1
law 7586
refl 7582
law 7588
subst 7585 7581 1 7587 7589
addS 1 0
law 7591
subst 7580 7582 193 7590 7592
refl 7525
law 7594
subst 7579 7525 193 7593 7595
subst 7578 7525 231 7571 7596
* 193 5
refl 7598
law 7599
subst 7577 193 231 7597 7600
subst 7538 7542 7539 7568 7601
subst 7538 7539 7526 7576 7602
subst 7532 193 1002 7536 7603
refl 7522
law 7605
subst 7528 7522 7526 7604 7606
= 737 584
imp 7608 89
all 7609
imp 7610 89
imp 7611 191
= 1214 112
imp 7613 89
all 7614
imp 7615 89
= 1219 584
imp 1180 2505
imp 7618 89
imp 7619 89
imp 7617 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7616 7634
imp 7635 89
imp 7612 7636
imp 7637 89
imp 7638 2890
imp 7639 89
imp 7640 89
imp 1204 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
= 169 3072
imp 7650 89
all 7651
imp 7652 89
imp 7653 924
all 7654
all 7655
s 3220
* 7657 5
s 7658
= 634 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 127
= 17 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
imp 7672 89
imp 7656 7673
imp 7674 89
imp 7675 89
imp 254 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
s 3049
+ 7685 1
= 7686 3060
imp 7687 89
all 7688
imp 7689 89
imp 7690 191
= 3780 3049
imp 7692 89
all 7693
imp 7694 89
+ 3109 112
= 7696 3060
= 1012 3112
imp 7698 89
all 7699
imp 7700 89
+ 3117 274
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
imp 7709 89
imp 3108 7710
imp 7711 89
imp 7712 89
imp 254 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
= 634 3233
imp 7722 89
all 7723
imp 7724 89
+ 3238 127
= 17 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
imp 7733 89
imp 3230 7734
imp 7735 89
imp 7736 89
imp 254 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 1728
imp 7746 89
imp 7747 89
imp 7721 7748
imp 7749 89
imp 7750 89
imp 7697 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7695 7765
imp 7766 89
imp 7691 7767
imp 7768 89
imp 7769 2528
imp 7770 89
imp 7771 89
imp 7684 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
= 3048 3062
imp 7781 89
all 7782
imp 7783 89
imp 7784 191
= 3904 3046
imp 7786 89
all 7787
imp 7788 89
+ 3072 112
= 7790 3062
+ 1221 51
= 169 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 924
all 7797
all 7798
s 3259
* 7800 5
s 7801
= 634 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 127
= 17 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
imp 7815 89
imp 7799 7816
imp 7817 89
imp 7818 89
imp 254 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 1728
imp 7828 89
imp 7829 89
imp 3100 7830
imp 7831 89
imp 7832 89
imp 7791 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7789 7847
imp 7848 89
imp 7785 7849
imp 7850 89
imp 7851 5223
imp 7852 89
imp 7853 89
imp 3137 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
= 634 591
imp 7863 89
all 7864
imp 7865 89
imp 7866 191
= 2756 127
imp 7868 89
all 7869
imp 7870 89
= 2761 591
imp 1906 3852
imp 7873 89
imp 7874 89
imp 7872 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7871 7889
imp 7890 89
imp 7867 7891
imp 7892 89
imp 7893 2310
imp 7894 89
imp 7895 89
imp 1930 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
* 7530 1
= 112 7905
imp 7904 7906
imp 7862 7907
= 634 3075
imp 7909 89
all 7910
imp 7911 89
+ 3080 127
= 17 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7920 89
imp 3071 7921
imp 7922 89
imp 7923 89
imp 254 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
s 3209
+ 7933 1
= 7934 3220
imp 7935 89
all 7936
imp 7937 89
imp 7938 191
= 4068 3209
imp 7940 89
all 7941
imp 7942 89
+ 3101 112
= 7944 3220
= 1012 3269
imp 7946 89
all 7947
imp 7948 89
+ 3274 274
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 3266 7958
imp 7959 89
imp 7960 89
imp 254 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
+ 3815 51
= 169 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 924
all 7975
all 7976
s 3223
* 7978 5
s 7979
= 634 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 127
= 17 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
imp 7993 89
imp 7977 7994
imp 7995 89
imp 7996 89
imp 254 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 1728
imp 8006 89
imp 8007 89
imp 7969 8008
imp 8009 89
imp 8010 89
imp 7945 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 7943 8025
imp 8026 89
imp 7939 8027
imp 8028 89
imp 8029 2890
imp 8030 89
imp 8031 89
imp 7932 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
= 1012 762
imp 8041 89
all 8042
imp 8043 89
imp 8044 191
= 3949 274
imp 8046 89
all 8047
imp 8048 89
= 3954 762
imp 1613 4018
imp 8051 89
imp 8052 89
imp 8050 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8049 8067
imp 8068 89
imp 8045 8069
imp 8070 89
imp 8071 2310
imp 8072 89
imp 8073 89
imp 1648 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
* 3163 1
= 5 8083
imp 8082 8084
imp 8040 8085
all 8086
spec 3403 1 4312
spec 3402 112 8088
spec 8087 17 8089
spec 7908 5 8090
= 737 3062
imp 8092 89
all 8093
imp 8094 89
imp 8095 191
= 3904 112
imp 8097 89
all 8098
imp 8099 89
= 7790 584
imp 1180 7830
imp 8102 89
imp 8103 89
imp 8101 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8100 8118
imp 8119 89
imp 8096 8120
imp 8121 89
imp 8122 5223
imp 8123 89
imp 8124 89
imp 3137 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
subst 7579 7525 231 7571 7595
subst 7578 231 7525 8134 7597
subst 7579 193 1002 7536 8135
s 2734
+ 8137 1
= 8138 112
imp 8139 89
all 8140
imp 8141 89
imp 8142 191
= 113 2734
imp 8144 89
all 8145
imp 8146 89
= 1881 6757
+ 3815 1221
= 169 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 924
all 8154
all 8155
+ 1258 1229
s 8157
* 8158 5
s 8159
= 1012 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 274
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
imp 8173 89
imp 8156 8174
imp 8175 89
imp 8176 89
imp 254 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 1958
imp 8186 89
imp 8187 89
imp 8148 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8147 8202
imp 8203 89
imp 8143 8204
imp 8205 89
imp 8206 5223
imp 8207 89
imp 8208 89
imp 1547 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
+ 51 112
= 1 3046
spec 5147 51 5148
refl 3049
law 8221
subst 8219 3049 8218 8220 8222
= 3046 1
+ 112 0
s 8225
= 4679 193
refl 8226
law 8228
subst 8227 8225 112 4634 8229
addS 112 0
law 8231
subst 8224 8226 373 8230 8232
subst 8219 3049 373 8233 8222
subst 6205 3049 8218 8220 8234
subst 6205 8218 3049 8223 8235
+ 274 633
= 231 8237
imp 8238 89
all 8239
imp 8240 89
+ 51 1002
+ 127 373
= 8242 8243
imp 8241 8244
+ 8237 1
= 8246 51
imp 8247 89
all 8248
imp 8249 89
= 1002 0
imp 8250 8251
imp 8252 89
imp 8245 8253
imp 8254 89
imp 6277 924
all 8256
all 8257
= 634 6283
imp 8259 89
all 8260
imp 8261 89
+ 6288 127
= 17 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 8270 89
imp 8258 8271
imp 8272 89
imp 8273 89
imp 254 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 6882 89
all 8283
imp 8284 89
imp 8285 3461
+ 6881 1
= 8287 51
imp 8288 89
all 8289
imp 8290 89
imp 8291 191
imp 8292 89
imp 8286 8293
imp 8294 89
= 7 1048
imp 8296 89
all 8297
imp 8298 89
imp 8299 1571
+ 1621 112
= 8301 127
= 169 3964
imp 8303 89
all 8304
imp 8305 89
imp 8306 924
all 8307
all 8308
s 1230
* 8310 5
s 8311
= 634 8312
imp 8313 89
all 8314
imp 8315 89
* 1 8312
+ 8317 127
= 17 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
imp 8325 89
imp 8309 8326
imp 8327 89
imp 8328 89
imp 254 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 1654
imp 8338 89
imp 8339 89
imp 1368 8340
imp 8341 89
imp 8342 89
imp 8302 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 4615 8357
imp 8358 89
imp 8300 8359
imp 8360 89
imp 8361 89
imp 8295 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 2528
imp 8368 89
imp 8369 89
imp 8282 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 6964 5223
imp 8379 89
imp 8380 89
imp 2058 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 3466 89
all 8390
imp 8391 89
imp 8392 8238
+ 3465 1
= 8394 51
imp 8395 89
all 8396
imp 8397 89
imp 8398 191
imp 8399 89
imp 8393 8400
imp 8401 89
= 737 1048
imp 8403 89
all 8404
imp 8405 89
imp 8406 191
= 1207 112
imp 8408 89
all 8409
imp 8410 89
= 8301 584
imp 8337 1728
imp 8413 89
imp 8414 89
imp 1180 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8411 8432
imp 8433 89
imp 8407 8434
imp 8435 89
imp 8436 5223
imp 8437 89
imp 8438 89
imp 2058 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8402 8447
imp 8389 8448
imp 7066 2890
imp 8450 89
imp 8451 89
imp 1724 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
= 737 1013
imp 8461 89
all 8462
imp 8463 89
imp 8464 191
= 3804 112
imp 8466 89
all 8467
imp 8468 89
= 6898 584
imp 6934 1728
imp 8471 89
imp 8472 89
imp 1180 8473
imp 8474 89
imp 8475 89
imp 8470 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8469 8490
imp 8491 89
imp 8465 8492
imp 8493 89
imp 8494 2890
imp 8495 89
imp 8496 89
imp 1724 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 3476 8505
imp 8460 8506
all 8507
+ 1145 584
= 231 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 6133
+ 8509 1
= 8515 51
imp 8516 89
all 8517
imp 8518 89
imp 8519 191
imp 8520 89
imp 8514 8521
imp 8522 89
imp 8523 2883
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 2890
imp 8529 89
imp 8530 89
imp 1075 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 6019 89
all 8540
imp 8541 89
+ 591 17
= 231 8543
imp 8542 8544
+ 2253 1
= 8546 51
imp 8547 89
all 8548
imp 8549 89
imp 8550 191
imp 8551 89
imp 8545 8552
imp 8553 89
imp 8554 2946
imp 8539 8555
all 8556
all 8557
spec 2951 127 4312
spec 8558 373 8559
spec 8508 17 8560
spec 8449 1002 8561
mp 8378 8562 4312
imp 8238 8402
= 8 3465
= 25 3460
imp 8566 89
all 8567
imp 8568 89
imp 8569 8565
= 3468 17
imp 8571 89
all 8572
imp 8573 89
imp 8574 191
imp 8575 89
imp 8570 8576
imp 8577 89
imp 8565 8578
all 8579
spec 3407 8243 4312
spec 8580 51 8581
spec 8564 1002 8582
+ 51 1796
= 8584 1
+ 51 4947
= 1 8237
= 8237 1
+ 127 8218
+ 274 4672
= 8590 1
= 8584 231
spec 4675 112 4676
refl 8242
law 8594
subst 8592 1002 4947 8593 8595
+ 274 231
+ 51 2248
= 8597 8598
+ 584 8
+ 5 1214
= 8600 8601
all 8602
spec 34 127 4312
spec 8603 51 8604
spec 8599 112 8605
subst 8591 8242 8586 8596 8606
= 8237 2248
refl 8243
law 8609
subst 8608 373 8218 8235 8610
subst 8588 8589 8586 8607 8611
subst 8587 8243 8586 8612 8610
subst 8585 8586 8243 8613 8596
mp 8244 8583 8614
mp 8255 8563 8615
subst 8217 373 3049 8236 8616
subst 8133 1002 7525 8136 8617
mp 7780 8091 8618
imp 2816 2890
imp 8620 89
imp 8621 89
imp 1204 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 6118 2528
imp 8631 89
imp 8632 89
imp 1930 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 5018 2528
imp 8642 89
imp 8643 89
imp 1930 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 2242 8652
imp 8641 8653
imp 6743 2890
imp 8655 89
imp 8656 89
imp 1648 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 2848 5084
imp 8665 8666
all 8667
spec 8558 112 8559
spec 8668 5 8669
spec 8654 1 8670
mp 8630 8671 4312
imp 2232 2242
= 8 2227
= 25 2739
imp 8675 89
all 8676
imp 8677 89
imp 8678 8674
= 2840 17
imp 8680 89
all 8681
imp 8682 89
imp 8683 191
imp 8684 89
imp 8679 8685
imp 8686 89
imp 8674 8687
all 8688
spec 3407 1002 4312
spec 8689 51 8690
spec 8673 1 8691
= 7543 1
subst 7533 1002 7525 8136 7535
subst 8693 7525 1002 8694 8134
mp 2153 8692 8695
mp 2650 8672 8696
mp 7649 8619 8697
subst 7524 7526 7522 7607 8698
mp 7523 4312 8699
intro 8700
gen 8701
mp 7519 7521 8702
intro 8703
dne 8704
mp 3577 4312 8705
intro 8706
= 1 7522
= 64 0
subst 4636 2157 0 4312 4669
spec 49 1 4312
subst 8709 0 2157 8710 8711
refl 3576
law 8713
subst 8708 3576 0 8712 8714
s 2227
+ 8716 1
= 8717 635
imp 8718 89
all 8719
imp 8720 89
imp 8721 191
= 1012 2227
imp 8723 89
all 8724
imp 8725 89
= 5754 6099
= 169 8157
imp 8728 89
all 8729
imp 8730 89
imp 8731 924
all 8732
all 8733
+ 1266 1145
s 8735
* 8736 5
s 8737
= 1012 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 274
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
imp 8751 89
imp 8734 8752
imp 8753 89
imp 8754 89
imp 254 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 5779 1728
imp 8764 89
imp 8765 89
imp 8763 8766
imp 8767 89
imp 8768 89
imp 8727 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8726 8783
imp 8784 89
imp 8722 8785
imp 8786 89
imp 8787 2890
imp 8788 89
imp 8789 89
imp 3459 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
s 1002
+ 8799 1
= 8800 373
imp 8801 89
all 8802
imp 8803 89
s 1796
+ 8805 1
= 8806 633
imp 8807 89
all 8808
imp 8809 89
s 2739
+ 8811 1
= 8812 861
imp 8813 89
all 8814
imp 8815 89
imp 8816 191
= 3330 2739
imp 8818 89
all 8819
imp 8820 89
= 3486 6724
+ 1221 1258
= 169 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 924
all 8828
all 8829
+ 1229 1266
s 8831
* 8832 5
s 8833
= 1012 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 274
= 17 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
imp 8847 89
imp 8830 8848
imp 8849 89
imp 8850 89
imp 254 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 3523 1728
imp 8860 89
imp 8861 89
imp 8859 8862
imp 8863 89
imp 8864 89
imp 8822 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8821 8879
imp 8880 89
imp 8817 8881
imp 8882 89
imp 8883 2310
imp 8884 89
imp 8885 89
imp 8282 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 191
imp 8810 8895
= 8717 17
imp 8897 89
all 8898
imp 8899 89
= 8138 127
imp 8901 89
all 8902
imp 8903 89
imp 8904 191
= 128 2734
imp 8906 89
all 8907
imp 8908 89
= 1577 6757
imp 8185 2543
imp 8911 89
imp 8912 89
imp 8910 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8909 8927
imp 8928 89
imp 8905 8929
imp 8930 89
imp 8931 2310
imp 8932 89
imp 8933 89
imp 2226 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 191
imp 8900 8943
all 8944
spec 3423 2157 4312
spec 8945 168 8946
spec 8896 5 8947
spec 314 17 4312
subst 5585 0 2157 8710 8949
mp 8804 8948 8950
= 231 8243
imp 8952 89
all 8953
imp 8954 89
+ 51 2157
+ 112 168
= 8956 8957
imp 8955 8958
+ 8243 1
= 8960 51
imp 8961 89
all 8962
imp 8963 89
imp 8964 7515
imp 8965 89
imp 8959 8966
imp 8967 89
imp 8241 8952
imp 8250 191
imp 8970 89
imp 8969 8971
imp 8972 89
= 737 861
imp 8974 89
all 8975
imp 8976 89
imp 8977 191
= 3330 112
imp 8979 89
all 8980
imp 8981 89
= 3486 584
imp 1180 8862
imp 8984 89
imp 8985 89
imp 8983 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 8982 9000
imp 9001 89
imp 8978 9002
imp 9003 89
imp 9004 2528
imp 9005 89
imp 9006 89
imp 8282 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 8973 9015
imp 8378 9016
imp 6964 2890
imp 9018 89
imp 9019 89
imp 2058 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 8436 2890
imp 9029 89
imp 9030 89
imp 2058 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 8402 9039
imp 9028 9040
all 9041
+ 1004 584
= 231 9043
imp 9044 89
all 9045
imp 9046 89
+ 795 274
= 231 9048
imp 9047 9049
+ 9043 1
= 9051 51
imp 9052 89
all 9053
imp 9054 89
imp 9055 191
imp 9056 89
imp 9050 9057
imp 9058 89
imp 9059 2883
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 2890
imp 9065 89
imp 9066 89
imp 1075 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
= 231 1577
imp 9076 89
all 9077
imp 9078 89
= 231 4065
imp 9079 9080
+ 1577 1
= 9082 51
imp 9083 89
all 9084
imp 9085 89
imp 9086 191
imp 9087 89
imp 9081 9088
imp 9089 89
imp 9090 2946
imp 9075 9091
all 9092
all 9093
spec 2951 112 4312
spec 9094 168 9095
spec 9042 5 9096
spec 9017 2157 9097
mp 3564 9098 4312
imp 8952 8973
= 8 8237
= 25 3465
imp 9102 89
all 9103
imp 9104 89
imp 9105 9101
= 8394 17
imp 9107 89
all 9108
imp 9109 89
imp 9110 191
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9101 9114
all 9115
spec 3407 8957 4312
spec 9116 51 9117
spec 9100 2157 9118
= 8242 1
+ 51 4952
= 1 8243
= 8243 1
+ 51 17
+ 112 9124
= 8589 1
= 8242 231
refl 8956
law 9128
subst 9127 2157 4952 5149 9129
+ 127 231
+ 51 128
= 9131 9132
+ 274 8
+ 5 2248
= 9134 9135
all 9136
spec 34 112 4312
spec 9137 51 9138
spec 9133 17 9139
subst 9126 8956 9121 9130 9140
= 8243 128
= 373 1
+ 1 112
= 113 9144
spec 15 17 4312
spec 9145 51 9146
= 1 3049
= 3049 1
+ 17 0
s 9150
= 8226 193
add0 17
law 9153
refl 9151
law 9155
subst 9152 9150 17 9154 9156
addS 17 0
law 9158
subst 9149 9151 168 9157 9159
refl 3163
law 9161
subst 9148 3163 168 9160 9162
subst 9143 3163 9124 9147 9163
refl 8957
law 9165
subst 9142 168 9124 9164 9166
subst 9123 9125 9121 9141 9167
subst 9122 8957 9121 9168 9166
subst 9120 9121 8957 9169 9130
mp 8958 9119 9170
mp 8968 9099 9171
mp 8798 8951 9172
subst 7316 0 3576 8715 9173
mp 3577 4312 9174
intro 9175
mp 7516 8707 9176
intro 9177
dne 9178
intro 9179
intro 9180
gen 9181
gen 9182
gen 9183
gen 9184
mp 3583 7514 9185
intro 9186
imp 1512 89
all 9188
spec 988 5 4312
* 1 0
mul0 1
law 9192
imp 1875 1000
imp 1930 1115
imp 9195 89
imp 9196 89
imp 1906 9197
imp 9198 89
imp 9199 89
imp 1882 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 1880 9214
imp 9215 89
imp 9194 9216
imp 9217 89
imp 3385 2889
imp 1075 9219
imp 5467 9220
all 9221
imp 4039 2528
imp 9223 89
imp 9224 89
imp 1648 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 2526 2309
imp 1204 9234
imp 9233 9235
all 9236
all 9237
= 4091 584
imp 9239 89
all 9240
imp 9241 89
imp 9242 191
= 1214 1004
imp 9244 89
all 9245
imp 9246 89
= 1219 1229
imp 4139 2505
imp 9249 89
imp 9250 89
imp 9248 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9247 9265
imp 9266 89
imp 9243 9267
imp 9268 89
imp 9269 2528
imp 9270 89
imp 9271 89
imp 1204 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
= 3804 127
imp 9281 89
all 9282
imp 9283 89
imp 9284 191
= 128 762
imp 9286 89
all 9287
imp 9288 89
= 1577 1145
imp 3849 2543
imp 9291 89
imp 9292 89
imp 9290 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9289 9307
imp 9308 89
imp 9285 9309
imp 9310 89
imp 9311 2309
imp 2226 9312
imp 9280 9313
all 9314
all 9315
all 9316
spec 2571 112 4312
spec 9317 17 9318
spec 9238 5 9319
spec 9222 1 9320
spec 2567 0 9321
mp 3655 9322 4312
mp 1512 9323 4312
imp 5753 1000
= 8 274
imp 9326 89
all 9327
imp 9328 89
= 1002 762
imp 1613 1118
imp 9331 89
imp 9332 89
imp 9330 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9329 9347
imp 9348 89
imp 9325 9349
imp 9350 89
imp 5753 9351
spec 1141 112 4312
spec 9352 17 9353
mp 1875 9354 4312
mp 9218 9324 9355
subst 7316 9191 0 9193 9356
mp 1571 4312 9357
intro 9358
gen 9359
mp 9189 9190 9360
intro 9361
dne 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
mp 3424 9187 9368
intro 9369
imp 2631 89
all 9371
= 25 274
imp 9373 89
all 9374
imp 9375 89
imp 9376 433
= 2248 17
imp 9378 89
all 9379
imp 9380 89
imp 9381 191
imp 9382 89
imp 9377 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
spec 998 17 4312
spec 9388 5 9389
imp 1576 1877
= 2248 127
imp 9392 89
all 9393
imp 9394 89
imp 9395 191
imp 9396 89
imp 9391 9397
imp 9398 89
= 25 18
= 13 42
= 5 17
imp 9401 9402
spec 46 1 4312
spec 45 5 9404
spec 9403 17 9405
= 135 1
= 1 2157
refl 18
law 9409
subst 9408 18 112 4312 9410
mp 2627 4312 4312
intro 9412
intro 9413
mp 2630 4312 9414
intro 9415
dne 9416
spec 1878 5 4312
mp 2621 9418 4312
intro 9419
mp 1880 9417 9420
subst 9407 112 18 9411 9421
mp 9400 9406 9422
subst 9399 1 5 9423 4312
mp 2626 4312 9424
intro 9425
gen 9426
mp 9372 9390 9427
intro 9428
dne 9429
intro 9430
gen 9431
gen 9432
gen 9433
mp 3408 9370 9434
intro 9435
* 3046 5
= 17 9437
* 3209 17
= 112 9439
+ 3179 1
= 9441 3060
imp 9442 89
all 9443
imp 9444 89
imp 9445 191
= 3780 3062
imp 9447 89
all 9448
imp 9449 89
= 7696 3072
= 1012 7802
imp 9452 89
all 9453
imp 9454 89
+ 7807 274
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 7799 9464
imp 9465 89
imp 9466 89
imp 254 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 7748
imp 9476 89
imp 9477 89
imp 9451 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9450 9492
imp 9493 89
imp 9446 9494
imp 9495 89
imp 9496 89
all 9497
+ 7657 1
= 9499 17
imp 9500 89
all 9501
imp 9502 89
imp 9503 191
= 25 3220
imp 9505 89
all 9506
imp 9507 89
= 1143 3101
= 1012 7980
imp 9510 89
all 9511
imp 9512 89
+ 7985 274
= 17 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9513 9519
imp 9520 89
imp 9521 89
imp 7977 9522
imp 9523 89
imp 9524 89
imp 254 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 1845
imp 9534 89
imp 9535 89
imp 9509 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9508 9550
imp 9551 89
imp 9504 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
spec 2151 3209 4312
spec 9557 3046 9558
* 3060 112
= 127 9560
= 274 1
* 635 17
* 9563 1
* 861 112
* 9565 5
= 9566 1
* 1 635
* 17 9568
* 5 861
* 112 9570
= 9571 1
* 5 3060
* 17 9573
* 3062 127
= 1 9575
* 3062 1
* 17 3062
* 112 9578
= 9577 9579
= 1 127
imp 1211 1571
imp 1257 2861
imp 9583 89
imp 9584 89
imp 1220 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 1218 9599
imp 9600 89
imp 9582 9601
imp 9602 89
= 3330 1155
imp 9604 89
all 9605
imp 9606 89
+ 1160 584
= 17 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9607 9613
imp 9614 89
imp 9615 89
imp 1152 9616
imp 9617 89
imp 9618 89
imp 254 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
= 127 328
imp 3873 9628
imp 9627 9629
imp 5251 9630
imp 5315 5484
imp 9632 89
imp 9633 89
imp 1294 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 4039 5222
imp 1648 9643
imp 9642 9644
all 9645
= 5332 1145
imp 9647 89
all 9648
imp 9649 89
imp 9650 191
+ 1145 1
= 9652 1266
imp 9653 89
all 9654
imp 9655 89
+ 1258 112
= 9657 1221
= 634 4246
imp 9659 89
all 9660
imp 9661 89
+ 4251 127
= 17 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 9670 89
imp 4243 9671
imp 9672 89
imp 9673 89
imp 254 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 1728
imp 9683 89
imp 9684 89
imp 5378 9685
imp 9686 89
imp 9687 89
imp 9658 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9656 9702
imp 9703 89
imp 9651 9704
imp 9705 89
imp 9706 2528
imp 9707 89
imp 9708 89
imp 2786 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 4187 2309
imp 2278 9718
imp 9717 9719
all 9720
all 9721
+ 1230 1
= 9723 584
imp 9724 89
all 9725
imp 9726 89
imp 9727 191
= 1214 1229
imp 9729 89
all 9730
imp 9731 89
= 1219 3815
v n21
= 169 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 924
all 9739
all 9740
s 4236
* 9742 5
s 9743
= 1012 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 274
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9757 89
imp 9741 9758
imp 9759 89
imp 9760 89
imp 254 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 2505
imp 9770 89
imp 9771 89
imp 9733 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9732 9786
imp 9787 89
imp 9728 9788
imp 9789 89
imp 9790 2528
imp 9791 89
imp 9792 89
imp 1204 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
= 4225 127
imp 9802 89
all 9803
imp 9804 89
imp 9805 191
= 128 1145
imp 9807 89
all 9808
imp 9809 89
= 1577 1258
imp 4271 2543
imp 9812 89
imp 9813 89
imp 9811 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9810 9828
imp 9829 89
imp 9806 9830
imp 9831 89
imp 9832 2309
imp 2226 9833
imp 9801 9834
all 9835
all 9836
all 9837
spec 2571 584 4312
spec 9838 274 9839
spec 9722 112 9840
spec 9646 17 9841
spec 9631 5 9842
mp 5234 9843 4312
mp 1040 9844 4312
mp 9603 9845 4312
refl 112
law 9847
subst 9581 112 69 9846 9848
* 3062 421
= 9850 1
* 5 6309
+ 7552 9852
= 1 9579
= 9579 1
+ 5 2327
* 17 9856
* 17 591
+ 17 9858
* 112 9859
= 9860 1
* 17 2327
+ 69 9862
* 112 9858
+ 421 9864
= 9865 1
+ 7552 9862
* 17 112
+ 9868 9864
+ 9868 1
= 9869 9870
= 9864 1
* 7552 584
* 9868 1
* 17 328
= 9874 9875
* 148 1
* 112 59
= 9877 9878
all 9879
spec 86 5 4312
spec 9880 17 9881
spec 9876 584 9882
* 69 584
* 421 591
* 1 591
= 9885 9886
= 328 2401
spec 66 17 4312
spec 9888 5 9889
refl 9884
law 9891
subst 9887 69 7552 9890 9892
= 1 9885
* 421 1
* 112 70
= 9895 9896
* 127 5
* 9898 1
* 127 59
= 9899 9900
all 9901
spec 86 17 4312
spec 9902 5 9903
spec 9897 584 9904
subst 9894 9884 9862 9905 9892
subst 9872 9884 9873 9893 9906
subst 9872 9873 9852 9883 9907
refl 9867
law 9909
subst 9871 9862 9852 9908 9910
+ 1 9864
= 9865 9912
refl 9863
law 9914
subst 9913 69 7552 9890 9915
subst 9866 9867 9853 9911 9916
* 112 25
+ 421 328
= 9918 9919
* 127 8
* 127 1
+ 9898 9922
= 9921 9923
all 9924
spec 74 17 4312
spec 9925 5 9926
spec 9920 2327 9927
subst 9861 9863 9853 9917 9928
= 9579 328
= 9578 1
+ 51 584
* 5 9932
+ 51 591
* 17 9934
= 9935 1
* 5 51
+ 9937 2327
* 17 51
+ 9939 9858
+ 1 9858
= 9940 9941
spec 53 5 4312
refl 9938
law 9944
subst 9942 9937 5 9943 9945
* 17 231
+ 9939 70
= 9947 9948
* 112 8
+ 148 328
= 9950 9951
all 9952
spec 74 5 4312
spec 9953 51 9954
spec 9949 584 9955
subst 9936 9938 9856 9946 9956
= 9578 70
+ 1 591
= 2756 9959
spec 15 584 4312
spec 9960 51 9961
refl 9573
law 9963
subst 9958 3060 9932 9962 9964
subst 9931 9933 9856 9957 9965
refl 9574
law 9967
subst 9930 9573 9856 9966 9968
subst 9855 9857 9853 9929 9969
subst 9854 9574 9853 9970 9968
* 9932 7552
* 9934 9868
= 9973 1
* 51 7552
* 584 7552
+ 9975 9976
* 51 9868
* 591 9868
+ 9978 9979
= 9980 1
+ 7552 9976
+ 9868 9979
= 9983 9870
= 9979 1
* 5 6168
* 17 6179
= 9987 70
* 591 1
= 9989 9886
spec 66 584 4312
spec 9990 17 9991
refl 9986
law 9993
subst 9988 6168 6309 9992 9994
* 2327 17
* 9858 1
* 17 9989
= 9997 9998
spec 9880 584 9881
spec 9999 17 10000
* 584 5
* 10002 17
* 591 17
* 10004 112
= 10005 2401
spec 9990 5 9991
refl 10003
law 10008
subst 10006 10002 2327 10007 10009
= 1 10005
* 10004 1
* 591 70
= 10012 10013
* 762 5
* 10015 1
* 762 59
= 10016 10017
all 10018
spec 86 584 4312
spec 10019 5 10020
spec 10014 17 10021
subst 10011 10003 9976 10022 10009
subst 9985 10003 9996 10010 10023
subst 9985 9996 9986 10001 10024
subst 9985 9986 9852 9995 10025
refl 9982
law 10027
subst 9984 9976 9852 10026 10028
+ 1 9979
= 9980 10030
spec 56 7552 4312
refl 9977
law 10033
subst 10031 9975 7552 10032 10034
subst 9981 9982 9853 10029 10035
* 9934 1
+ 55 9989
= 10037 10038
spec 7563 584 7564
spec 10039 7552 10040
subst 9974 9977 9853 10036 10041
* 9932 69
* 9934 421
= 10044 10037
refl 10043
law 10046
subst 10045 69 7552 9890 10047
* 1 421
= 9850 10049
* 3060 69
refl 10051
law 10052
subst 10050 3060 9932 9962 10053
subst 9851 10043 9972 10048 10054
subst 9851 9972 9853 10042 10055
subst 9851 9853 9574 9971 10056
subst 9580 69 112 9849 10057
refl 9560
law 10059
subst 9576 9560 9574 10058 10060
= 9571 328
= 9570 1
* 1 3209
= 9573 1
* 3060 5
* 3062 17
= 10067 1
= 1 9578
subst 10069 9573 9856 9966 9964
* 9932 5
* 9934 17
= 10072 1
+ 240 10002
+ 7551 10004
= 10075 1
+ 5 10002
+ 17 10004
= 10078 25
refl 10077
law 10080
subst 10079 10002 2327 10007 10081
+ 1 10004
= 10075 10083
refl 10074
law 10085
subst 10084 240 5 7556 10086
subst 10076 10077 9856 10082 10087
spec 10039 5 10040
subst 10073 10074 9856 10088 10089
= 10067 7529
refl 10066
law 10092
subst 10091 3060 9932 9962 10093
subst 10068 10071 9856 10090 10094
subst 10068 9856 9573 10070 10095
= 1 10067
imp 3808 2655
imp 2786 2663
imp 10099 89
imp 10100 89
imp 3849 10101
imp 10102 89
imp 10103 89
imp 3814 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 3813 10118
imp 10119 89
imp 10098 10120
imp 10121 89
= 9499 3062
imp 10123 89
all 10124
imp 10125 89
imp 10126 191
= 3904 3220
imp 10128 89
all 10129
imp 10130 89
= 7790 3101
imp 9533 7830
imp 10133 89
imp 10134 89
imp 10132 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10131 10149
imp 10150 89
imp 10127 10151
imp 10152 89
* 1 3060
= 10067 10154
imp 10153 10155
imp 10122 10156
imp 3947 1571
imp 3991 4392
imp 10159 89
imp 10160 89
imp 3955 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 3953 10175
imp 10176 89
imp 10158 10177
imp 10178 89
+ 3110 1
= 10180 3220
imp 10181 89
all 10182
imp 10183 89
imp 10184 191
= 4068 3109
imp 10186 89
all 10187
imp 10188 89
= 7944 3064
+ 3956 51
= 169 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 924
all 10196
all 10197
s 7792
* 10199 5
s 10200
= 1012 10201
imp 10202 89
all 10203
imp 10204 89
* 1 10201
+ 10206 274
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10205 10212
imp 10213 89
imp 10214 89
imp 10198 10215
imp 10216 89
imp 10217 89
imp 254 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 8008
imp 10227 89
imp 10228 89
imp 10190 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10189 10243
imp 10244 89
imp 10185 10245
imp 10246 89
* 3220 5
* 1 3062
= 10248 10249
imp 10247 10250
imp 10179 10251
all 10252
= 4091 112
imp 10254 89
all 10255
imp 10256 89
imp 10257 1571
= 113 1004
imp 10259 89
all 10260
imp 10261 89
= 1881 1229
imp 4139 1933
imp 10264 89
imp 10265 89
imp 10263 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10262 10280
imp 10281 89
imp 10258 10282
imp 10283 89
+ 3073 1
= 10285 3049
imp 10286 89
all 10287
imp 10288 89
imp 10289 191
= 3055 3072
imp 10291 89
all 10292
imp 10293 89
= 3061 3259
+ 4104 51
= 169 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 924
all 10301
all 10302
s 7970
* 10304 5
s 10305
= 1012 10306
imp 10307 89
all 10308
imp 10309 89
* 1 10306
+ 10311 274
= 17 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10310 10317
imp 10318 89
imp 10319 89
imp 10303 10320
imp 10321 89
imp 10322 89
imp 254 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 3140
imp 10332 89
imp 10333 89
imp 10295 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10294 10348
imp 10349 89
imp 10290 10350
imp 10351 89
* 3109 5
= 10353 3164
imp 10352 10354
imp 10284 10355
all 10356
all 10357
spec 3170 584 4312
spec 10358 274 10359
spec 10253 5 10360
spec 10157 1 10361
mp 9603 10362 4312
mp 9496 10363 4312
subst 10097 10066 10064 10364 10093
subst 10065 10066 9573 10096 10365
* 1 274
+ 1 10367
= 1 9573
* 1 5144
= 9933 1
+ 52 10367
+ 1 2327
= 9938 10373
spec 53 1 4312
refl 10372
law 10376
subst 10374 52 1 10375 10377
* 5 231
+ 9937 59
= 10379 10380
spec 74 1 4312
spec 73 51 10382
spec 10381 274 10383
subst 10371 10372 10368 10378 10384
= 9573 59
refl 10064
law 10387
subst 10386 3209 5144 6561 10388
subst 10065 10370 10368 10385 10389
subst 10369 10064 10368 10390 10388
= 9570 59
refl 9568
law 10393
subst 10392 635 5144 6586 10394
subst 10063 10370 10368 10385 10395
subst 10063 10368 10064 10391 10396
subst 10063 10064 9573 10366 10397
refl 9569
law 10399
subst 10062 9568 9573 10398 10400
subst 9572 9574 9560 10061 10401
* 17 274
* 1 10403
+ 7529 10404
= 1 9571
* 17 10368
* 112 9856
= 10408 1
* 17 10367
+ 70 10410
* 112 2327
+ 148 10412
= 10413 1
+ 7529 10410
+ 2464 10412
+ 2464 1
= 10416 10417
= 10412 1
* 7529 274
* 2464 1
* 5 328
= 10421 10422
spec 86 1 4312
spec 85 17 10424
spec 10423 274 10425
* 70 274
* 148 584
= 10428 6212
spec 9888 1 9889
refl 10427
law 10431
subst 10429 70 7529 10430 10432
= 1 10428
spec 9902 1 9903
spec 9879 274 10435
subst 10434 10427 10410 10436 10432
subst 10419 10427 10420 10433 10437
subst 10419 10420 10404 10426 10438
refl 10415
law 10440
subst 10418 10410 10404 10439 10441
+ 1 10412
= 10413 10443
refl 10411
law 10445
subst 10444 70 7529 10430 10446
subst 10414 10415 10405 10442 10447
spec 9925 1 9926
spec 9952 10367 10449
subst 10409 10411 10405 10448 10450
subst 10062 9568 10368 10396 10400
subst 9572 10407 10405 10451 10452
subst 10406 9569 10405 10453 10400
+ 17 10403
* 10455 1
* 112 584
+ 112 10457
* 10458 5
= 10459 1
* 10403 1
+ 70 10461
* 10457 5
+ 148 10463
= 10464 1
+ 7529 10461
+ 2464 10463
= 10467 10417
= 10463 1
* 274 1
* 17 10470
* 112 10002
= 10472 328
spec 6213 1 6214
refl 10471
law 10475
subst 10473 10470 10367 10474 10476
* 10457 1
* 112 6211
= 10478 10479
spec 9902 274 9903
spec 10480 1 10481
subst 10469 10471 10410 10477 10482
subst 10469 10410 10404 10439 10483
refl 10466
law 10485
subst 10468 10461 10404 10484 10486
+ 1 10463
= 10464 10488
refl 10462
law 10490
subst 10489 70 7529 10430 10491
subst 10465 10466 10405 10487 10492
* 10458 1
+ 328 10478
= 10494 10495
+ 127 5
* 10497 1
+ 9922 59
= 10498 10499
all 10500
spec 80 17 4312
spec 10501 10403 10502
spec 10496 1 10503
subst 10460 10462 10405 10493 10504
= 9566 64
= 9565 1
* 5144 17
* 9932 112
= 10509 1
* 274 17
+ 7551 10511
* 51 112
* 584 112
+ 10513 10514
= 10515 1
+ 17 10511
+ 112 10514
= 10518 113
spec 6213 17 6214
refl 10517
law 10521
subst 10519 10511 10403 10520 10522
+ 1 10514
= 10515 10524
spec 56 17 4312
refl 10512
law 10527
subst 10525 7551 17 10526 10528
subst 10516 10517 10455 10523 10529
* 9932 1
+ 55 6211
= 10531 10532
spec 7563 274 7564
spec 10533 17 10534
subst 10510 10512 10455 10530 10535
= 9565 2401
refl 9563
law 10538
subst 10537 635 5144 6586 10539
subst 10507 10508 10455 10536 10540
refl 9564
law 10542
subst 10506 9563 10455 10541 10543
subst 9567 10456 10405 10505 10544
subst 9567 10405 9569 10454 10545
subst 9567 9569 9560 10402 10546
* 1013 274
s 10548
+ 10549 1
= 10550 7659
imp 10551 89
all 10552
imp 10553 89
+ 7664 10548
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 10562 89
imp 7656 10563
imp 10564 89
imp 10565 89
imp 254 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10247 5240
imp 10575 89
imp 10576 89
imp 7932 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
= 10285 3109
imp 10586 89
all 10587
imp 10588 89
imp 10589 191
= 4216 3072
imp 10591 89
all 10592
imp 10593 89
+ 3064 112
= 10595 3259
= 634 10201
imp 10597 89
all 10598
imp 10599 89
+ 10206 127
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10600 10606
imp 10607 89
imp 10608 89
imp 10198 10609
imp 10610 89
imp 10611 89
imp 254 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 1728
imp 10621 89
imp 10622 89
imp 10331 10623
imp 10624 89
imp 10625 89
imp 10596 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10594 10640
imp 10641 89
imp 10590 10642
imp 10643 89
imp 10644 5484
imp 10645 89
imp 10646 89
imp 3294 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
* 1153 584
s 10656
+ 10657 1
= 10658 3112
imp 10659 89
all 10660
imp 10661 89
+ 3117 10656
= 17 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10670 89
imp 3108 10671
imp 10672 89
imp 10673 89
imp 254 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
* 9565 1
= 274 10683
imp 10153 10684
imp 10682 10685
imp 10655 10686
+ 3267 1
= 10688 3072
imp 10689 89
all 10690
imp 10691 89
imp 10692 191
+ 3072 1
= 10694 3101
imp 10695 89
all 10696
imp 10697 89
+ 3259 112
= 10699 3223
+ 4236 51
= 169 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 924
all 10706
all 10707
s 10191
* 10709 5
s 10710
= 1012 10711
imp 10712 89
all 10713
imp 10714 89
* 1 10711
+ 10716 274
= 17 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10715 10722
imp 10723 89
imp 10724 89
imp 10708 10725
imp 10726 89
imp 10727 89
imp 254 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
= 634 10306
imp 10737 89
all 10738
imp 10739 89
+ 10311 127
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10740 10746
imp 10747 89
imp 10748 89
imp 10303 10749
imp 10750 89
imp 10751 89
imp 254 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 1728
imp 10761 89
imp 10762 89
imp 10736 10763
imp 10764 89
imp 10765 89
imp 10700 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10698 10780
imp 10781 89
imp 10693 10782
imp 10783 89
= 762 59
imp 10785 89
imp 10784 10786
imp 10787 89
imp 10788 89
imp 7745 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10247 5239
imp 7932 10798
imp 10797 10799
all 10800
+ 3231 1
= 10802 3101
imp 10803 89
all 10804
imp 10805 89
imp 10806 191
+ 3101 1
= 10808 3064
imp 10809 89
all 10810
imp 10811 89
+ 3223 112
= 10813 7792
+ 5343 51
= 169 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 924
all 10820
all 10821
s 10296
* 10823 5
s 10824
= 1012 10825
imp 10826 89
all 10827
imp 10828 89
* 1 10825
+ 10830 274
= 17 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10829 10836
imp 10837 89
imp 10838 89
imp 10822 10839
imp 10840 89
imp 10841 89
imp 254 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
= 634 10711
imp 10851 89
all 10852
imp 10853 89
+ 10716 127
= 17 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 10862 89
imp 10708 10863
imp 10864 89
imp 10865 89
imp 254 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 1728
imp 10875 89
imp 10876 89
imp 10850 10877
imp 10878 89
imp 10879 89
imp 10814 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10812 10894
imp 10895 89
imp 10807 10896
imp 10897 89
imp 10898 2528
imp 10899 89
imp 10900 89
imp 7827 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10644 2309
imp 3294 10910
imp 10909 10911
all 10912
all 10913
+ 7800 1
= 10915 584
imp 10916 89
all 10917
imp 10918 89
imp 10919 191
= 1214 3259
imp 10921 89
all 10922
imp 10923 89
= 1219 7970
+ 9734 51
= 169 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 924
all 10931
all 10932
s 10701
* 10934 5
s 10935
= 1012 10936
imp 10937 89
all 10938
imp 10939 89
* 1 10936
+ 10941 274
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10940 10947
imp 10948 89
imp 10949 89
imp 10933 10950
imp 10951 89
imp 10952 89
imp 254 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 2505
imp 10962 89
imp 10963 89
imp 10925 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10924 10978
imp 10979 89
imp 10920 10980
imp 10981 89
imp 10982 2528
imp 10983 89
imp 10984 89
imp 1204 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
= 10688 127
imp 10994 89
all 10995
imp 10996 89
imp 10997 191
= 128 3101
imp 10999 89
all 11000
imp 11001 89
= 1577 3223
imp 10736 2543
imp 11004 89
imp 11005 89
imp 11003 11006
imp 11007 89
imp 11008 89
all 11009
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
imp 11002 11020
imp 11021 89
imp 10998 11022
imp 11023 89
imp 11024 2309
imp 2226 11025
imp 10993 11026
all 11027
all 11028
all 11029
spec 2571 3060 4312
spec 11030 3209 11031
spec 10914 127 11032
spec 10801 9563 11033
spec 10687 1 11034
mp 10585 11035 4312
imp 583 924
all 11037
all 11038
= 10658 5986
imp 11040 89
all 11041
imp 11042 89
+ 5991 10656
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11043 11049
imp 11050 89
imp 11051 89
imp 11039 11052
imp 11053 89
imp 11054 89
imp 254 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
subst 6562 3209 5144 6561 6576
subst 6552 5144 3209 11064 6586
= 737 1155
imp 11066 89
all 11067
imp 11068 89
+ 1160 112
= 17 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11077 89
imp 1152 11078
imp 11079 89
imp 11080 89
imp 254 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
* 1153 112
s 11090
+ 11091 1
= 11092 2033
imp 11093 89
all 11094
imp 11095 89
+ 2038 11090
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 89
imp 2030 11105
imp 11106 89
imp 11107 89
imp 254 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11089 11116
spec 984 274 4312
spec 11117 17 11118
mp 1040 11119 4312
subst 11063 635 3209 11065 11120
mp 10574 11036 11121
mp 9496 11122 4312
subst 9562 9564 9560 10547 11123
mp 9561 4312 11124
intro 11125
gen 11126
mp 9498 9559 11127
intro 11128
dne 11129
mp 9440 4312 11130
intro 11131
gen 11132
mp 5176 5208 11133
intro 11134
dne 11135
mp 9438 4312 11136
intro 11137
gen 11138
mp 5173 5174 11139
intro 11140
dne 11141
intro 11142
intro 11143
gen 11144
gen 11145
gen 11146
gen 11147
mp 3404 9436 11148
intro 11149
* 3046 17
= 11151 1
* 633 17
= 11153 1
* 5 373
= 11155 1
+ 1 7529
* 5 3049
= 1 11158
= 11158 1
* 1 9124
* 5 8218
= 11162 1
+ 52 7529
+ 9937 2464
+ 1 2464
= 11165 11166
refl 11164
law 11168
subst 11167 52 1 10375 11169
spec 10381 17 10383
subst 11163 11164 11157 11170 11171
= 11158 59
refl 3164
law 11174
subst 11173 3163 9124 9147 11175
subst 11160 11161 11157 11172 11176
subst 11159 3164 11157 11177 11175
= 11155 59
refl 3038
law 11180
subst 11179 168 9124 9164 11181
subst 11156 11161 11157 11172 11182
subst 11156 11157 3164 11178 11183
imp 1570 2655
imp 1613 2666
imp 11186 89
imp 11187 89
imp 1578 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 1576 11202
imp 11203 89
imp 11185 11204
imp 11205 89
imp 1758 191
imp 1795 1731
imp 11208 89
imp 11209 89
imp 1760 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 639 11224
imp 11225 89
imp 11207 11226
imp 11227 89
* 1 373
= 11153 11229
imp 11228 11230
imp 11206 11231
imp 3334 1571
imp 3364 2281
imp 11234 89
imp 11235 89
imp 3340 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 3339 11250
imp 11251 89
imp 11233 11252
imp 11253 89
+ 5702 1
= 11255 635
imp 11256 89
all 11257
imp 11258 89
imp 11259 191
= 1012 861
imp 11261 89
all 11262
imp 11263 89
= 5754 1153
= 1012 3498
imp 11266 89
all 11267
imp 11268 89
+ 3503 274
= 17 11270
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 11269 11275
imp 11276 89
imp 11277 89
imp 3495 11278
imp 11279 89
imp 11280 89
imp 254 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 8766
imp 11290 89
imp 11291 89
imp 11265 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11264 11306
imp 11307 89
imp 11260 11308
imp 11309 89
* 1 633
= 1486 11311
imp 11310 11312
imp 11254 11313
all 11314
imp 8411 1571
= 113 591
imp 11317 89
all 11318
imp 11319 89
= 1881 1004
imp 1257 1933
imp 11322 89
imp 11323 89
imp 11321 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11320 11338
imp 11339 89
imp 11316 11340
imp 11341 89
+ 3432 1
= 11343 373
imp 11344 89
all 11345
imp 11346 89
imp 11347 191
= 2022 1621
= 1012 8312
imp 11350 89
all 11351
imp 11352 89
+ 8317 274
= 17 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 11361 89
imp 8309 11362
imp 11363 89
imp 11364 89
imp 254 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 2061
imp 11374 89
imp 11375 89
imp 11349 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 8406 11390
imp 11391 89
imp 11348 11392
imp 11393 89
= 1083 3038
imp 11394 11395
imp 11342 11396
all 11397
all 11398
spec 3044 112 4312
spec 11399 17 11400
spec 11315 5 11401
spec 11232 1 11402
mp 1954 11403 4312
= 1754 5
imp 11405 89
all 11406
imp 11407 89
imp 11408 1571
= 8 635
imp 11410 89
all 11411
imp 11412 89
= 1002 1013
imp 1075 1654
imp 11415 89
imp 11416 89
imp 1795 11417
imp 11418 89
imp 11419 89
imp 11414 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11413 11434
imp 11435 89
imp 11409 11436
imp 11437 89
= 1 373
refl 168
law 11440
subst 11439 168 9124 9164 11441
subst 9149 9124 168 11442 9147
= 7 3046
imp 11444 89
all 11445
imp 11446 89
imp 11447 1571
= 3668 5
imp 11449 89
all 11450
imp 11451 89
+ 3062 112
= 11453 127
imp 7932 1654
imp 11455 89
imp 11456 89
imp 1368 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11452 11474
imp 11475 89
imp 11448 11476
imp 11477 89
= 1 633
subst 11479 373 8218 8235 6415
subst 8224 8218 373 11480 8220
subst 11478 3049 373 11481 4312
subst 11438 3163 168 11443 11482
mp 3036 11404 11483
subst 11154 3038 3164 11184 11484
+ 5 2464
= 1 11153
* 8218 5
* 4672 17
= 11489 1
+ 240 148
+ 7551 146
= 11492 1
+ 5 148
+ 17 146
= 11495 25
* 1 127
= 9922 11497
spec 66 112 4312
spec 11498 5 11499
refl 11494
law 11501
subst 11496 148 2464 11500 11502
+ 1 146
= 11492 11504
refl 11491
law 11506
subst 11505 240 5 7556 11507
subst 11493 11494 11486 11503 11508
* 4672 1
+ 55 9922
= 11510 11511
spec 7563 112 7564
spec 11512 5 11513
subst 11490 11491 11486 11509 11514
= 11153 7529
refl 3037
law 11517
subst 11516 373 8218 8235 11518
subst 11154 11488 11486 11515 11519
subst 11487 3037 11486 11520 11518
= 11151 7529
refl 3162
law 11523
subst 11522 3049 8218 8220 11524
subst 11152 11488 11486 11515 11525
subst 11152 11486 3037 11521 11526
subst 11152 3037 3164 11485 11527
intro 11528
intro 11529
gen 11530
gen 11531
gen 11532
gen 11533
mp 3171 11150 11534
intro 11535
imp 1875 89
imp 5753 89
imp 11538 9329
spec 1426 112 4312
spec 11539 17 11540
mp 11537 11541 4312
= 11153 11155
imp 1011 6689
imp 11544 89
imp 11545 89
imp 254 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
spec 988 127 4312
* 635 112
* 17 633
= 11558 11559
* 861 127
* 112 635
= 11561 11562
* 1048 274
* 127 861
= 11564 11565
= 69 193
imp 11567 89
all 11568
= 59 0
imp 11570 89
spec 198 59 4312
= 0 59
imp 235 4594
spec 189 0 4312
spec 11574 59 11575
= 231 148
imp 11577 89
all 11578
imp 11579 89
imp 235 11580
imp 565 11581
spec 326 5 4312
spec 11582 1 11583
= 737 1623
imp 11585 89
all 11586
imp 11587 89
+ 1628 112
= 17 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
imp 11596 89
imp 1620 11597
imp 11598 89
imp 11599 89
imp 254 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 235
spec 1836 584 4312
spec 11609 5 11610
mp 1930 11611 4312
mp 319 11584 11612
= 737 1050
imp 11614 89
all 11615
imp 11616 89
+ 1055 112
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11617 11623
imp 11624 89
imp 11625 89
imp 1047 11626
imp 11627 89
imp 11628 89
imp 254 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 235
spec 1836 112 4312
spec 11638 1 11639
mp 1109 11640 4312
mp 235 11613 11641
mp 323 11576 11642
= 1 69
refl 59
law 11645
subst 11644 59 0 4312 11646
mp 11573 11643 11647
intro 11648
mp 11571 11572 11649
* 1013 584
* 274 1048
= 11651 11652
* 11651 193
* 11652 193
= 11654 11655
* 1153 591
* 11657 193
* 584 1013
* 11659 193
= 11658 11660
= 11657 11659
imp 11661 11662
* 1621 762
* 11664 193
= 11665 221
= 11664 5
imp 11666 11667
all 11668
spec 229 11651 4312
spec 11669 11652 11670
spec 11663 1 11671
* 11657 1
* 11659 1
= 11673 11674
* 11657 421
= 11676 1
* 1013 9884
* 11652 69
* 1153 9885
= 11680 1
* 1013 112
* 1153 127
= 11683 1
* 1048 17
* 11685 5
* 11686 274
* 11682 17
* 11688 584
= 11689 1
* 5 10403
* 274 591
* 17 11692
* 5 11693
+ 11691 11694
* 11659 421
= 1 11696
= 11696 1
+ 274 11692
* 11699 7552
* 584 762
+ 584 11701
* 11702 9868
= 11703 1
* 274 7552
* 11692 7552
+ 11705 11706
* 584 9868
* 11701 9868
+ 11708 11709
= 11710 1
+ 11691 11706
* 17 10457
+ 11713 11709
+ 11713 1
= 11714 11715
= 11709 1
* 5 9858
* 274 11718
* 112 762
* 17 11720
* 584 11721
= 11722 1
* 274 9858
* 5 11724
* 584 11720
* 17 11726
= 11727 70
= 11726 1
* 10403 591
spec 10480 591 10481
* 10511 591
* 10514 762
* 1 762
= 11733 11734
refl 11732
law 11736
subst 11735 10511 10403 10520 11737
= 1 11733
* 10514 1
* 584 328
= 11740 11741
* 591 5
* 11743 1
* 591 59
= 11744 11745
all 11746
spec 86 274 4312
spec 11747 17 11748
spec 11742 591 11749
subst 11739 11732 11724 11750 11737
subst 11729 11732 11730 11738 11751
subst 11729 11730 11693 11731 11752
refl 11725
law 11754
subst 11728 11724 11693 11753 11755
* 275 9858
* 6309 1
* 17 6211
= 11758 11759
spec 9880 274 9881
spec 11760 9858 11761
* 6199 9858
* 6168 11720
* 1 11720
= 11764 11765
refl 11763
law 11767
subst 11766 6199 275 6215 11768
= 1 11764
* 6168 1
* 584 70
= 11771 11772
spec 11747 5 11748
spec 11773 9858 11774
subst 11770 11763 11719 11775 11768
subst 11723 11763 11757 11769 11776
subst 11723 11757 11725 11762 11777
subst 11723 11725 11694 11756 11778
* 591 7552
* 274 11780
* 762 9868
* 584 11782
= 11783 6211
= 11782 1
* 5 10004
* 762 112
* 17 11787
= 11788 70
* 762 1
= 11790 11734
spec 66 591 4312
spec 11791 17 11792
refl 11786
law 11794
subst 11789 10004 9858 11793 11795
* 830 17
* 17 762
* 11798 1
* 17 11790
= 11799 11800
spec 9880 591 9881
spec 11801 17 11802
* 11743 17
* 6479 112
= 11805 2401
spec 11791 5 11792
refl 11804
law 11808
subst 11806 11743 830 11807 11809
= 1 11805
* 6479 1
* 762 70
= 11812 11813
* 795 5
* 11815 1
* 795 59
= 11816 11817
all 11818
spec 86 591 4312
spec 11819 5 11820
spec 11814 17 11821
subst 11811 11804 11780 11822 11809
subst 11785 11804 11797 11810 11823
subst 11785 11797 11786 11803 11824
subst 11785 11786 11718 11796 11825
refl 11781
law 11827
subst 11784 11780 11718 11826 11828
* 11701 1
* 584 11790
= 11830 11831
spec 11747 591 11748
spec 11832 7552 11833
subst 11717 11781 11719 11829 11834
subst 11717 11719 11694 11779 11835
refl 11712
law 11837
subst 11716 11706 11694 11836 11838
+ 1 11709
= 11710 11840
= 11708 1
* 5 10511
* 17 10514
= 11844 70
refl 11843
law 11846
subst 11845 10511 10403 10520 11847
* 275 17
spec 11760 17 11761
* 6199 17
* 6168 112
= 11852 2401
refl 11851
law 11854
subst 11853 6199 275 6215 11855
= 1 11852
spec 11773 17 11774
subst 11857 11851 11705 11858 11855
subst 11842 11851 11849 11856 11859
subst 11842 11849 11843 11850 11860
subst 11842 11843 11691 11848 11861
refl 11707
law 11863
subst 11841 11705 11691 11862 11864
subst 11711 11712 11695 11839 11865
* 11702 1
+ 6211 11830
= 11867 11868
* 6639 1
+ 9989 59
= 11870 11871
all 11872
spec 80 274 4312
spec 11873 11692 11874
spec 11869 7552 11875
subst 11704 11707 11695 11866 11876
* 11699 69
* 11702 421
= 11879 11867
refl 11878
law 11881
subst 11880 69 7552 9890 11882
= 11696 10049
= 11659 1
* 274 9934
+ 51 762
* 584 11887
= 11888 1
* 274 51
+ 11890 11692
* 584 51
+ 11892 11701
+ 1 11701
= 11893 11894
spec 53 274 4312
refl 11891
law 11897
subst 11895 11890 274 11896 11898
* 584 231
+ 11892 6211
= 11900 11901
* 591 8
+ 11743 9989
= 11903 11904
all 11905
spec 74 274 4312
spec 11906 51 11907
spec 11902 591 11908
subst 11889 11891 11699 11899 11909
= 11659 6211
= 1013 1
+ 1 762
= 3949 11913
spec 15 591 4312
spec 11914 51 11915
= 1 3220
= 3220 1
s 7321
+ 762 0
s 11920
= 11921 193
add0 591
law 11923
refl 11919
law 11925
subst 11922 7321 591 11924 11926
addS 591 0
law 11928
subst 11918 11919 1048 11927 11929
refl 3062
law 11931
subst 11917 3062 1048 11930 11932
subst 11912 3062 9934 11916 11933
refl 11652
law 11935
subst 11911 1048 9934 11934 11936
subst 11885 11886 11699 11910 11937
refl 11679
law 11939
subst 11884 11652 11699 11938 11940
subst 11698 11878 11700 11883 11941
subst 11698 11700 11695 11877 11942
subst 11697 11679 11695 11943 11940
+ 7552 11718
* 11945 274
+ 9868 11721
* 11947 584
= 11948 1
* 7552 274
* 11718 274
+ 11950 11951
* 9868 584
* 11721 584
+ 11953 11954
= 11955 1
+ 11691 11951
+ 11713 11954
= 11958 11715
= 11954 1
* 9858 274
* 5 11961
* 11720 584
* 17 11963
= 11964 70
= 11963 1
* 591 274
* 17 11967
* 762 584
* 112 11969
= 11970 328
spec 11791 274 11792
refl 11968
law 11973
subst 11971 11967 11692 11972 11974
* 11720 1
* 112 11790
= 11976 11977
spec 9902 591 9903
spec 11978 274 11979
subst 11966 11968 11693 11975 11980
refl 11962
law 11982
subst 11965 11961 11693 11981 11983
* 11721 1
* 17 11976
= 11985 11986
spec 9880 9858 9881
spec 11987 274 11988
subst 11960 11962 11694 11984 11989
refl 11957
law 11991
subst 11959 11951 11694 11990 11992
+ 1 11954
= 11955 11994
spec 9876 274 9882
refl 11952
law 11997
subst 11995 11950 11691 11996 11998
subst 11956 11957 11695 11993 11999
* 11947 1
+ 9874 11985
= 12001 12002
* 112 127
+ 12004 5
* 12005 1
* 12004 1
+ 12007 59
= 12006 12008
all 12009
spec 80 7552 4312
spec 12010 11718 12011
spec 12003 274 12012
subst 11949 11952 11695 12000 12013
= 11689 6212
= 11688 1
* 9859 5
+ 112 11720
* 12018 17
= 12019 1
* 9858 5
+ 69 12021
* 11720 17
+ 421 12023
= 12024 1
+ 7552 12021
+ 9868 12023
= 12027 9870
= 12023 1
* 17 830
* 112 11798
= 12031 1
* 7552 591
spec 9876 591 9882
* 69 591
* 421 762
= 12036 11734
refl 12035
law 12038
subst 12037 69 7552 9890 12039
= 1 12036
spec 9897 591 9904
subst 12041 12035 12030 12042 12039
subst 12032 12035 12033 12040 12043
subst 12032 12033 11718 12034 12044
* 17 11743
* 112 6479
= 12047 328
refl 12046
law 12049
subst 12048 11743 830 11807 12050
spec 11978 5 11979
subst 12029 12046 12030 12051 12052
subst 12029 12030 11718 12045 12053
refl 12026
law 12055
subst 12028 12021 11718 12054 12056
+ 1 12023
= 12024 12058
refl 12022
law 12060
subst 12059 69 7552 9890 12061
subst 12025 12026 11945 12057 12062
* 12018 1
+ 328 11976
= 12064 12065
spec 10501 9858 10502
spec 12066 5 12067
subst 12020 12022 11945 12063 12068
= 11688 7529
= 11682 1
* 11887 112
= 12072 1
+ 10513 11787
= 12074 1
+ 112 11787
= 12076 113
refl 10078
law 12078
subst 12077 10004 9858 11793 12079
+ 1 11787
= 12074 12081
refl 10075
law 12083
subst 12082 7551 17 10526 12084
subst 12075 10078 9859 12080 12085
* 11887 1
+ 55 11790
= 12087 12088
spec 7563 591 7564
spec 12089 17 12090
subst 12073 10075 9859 12086 12091
= 11682 2401
refl 11685
law 12094
subst 12093 1048 9934 11934 12095
subst 12071 10072 9859 12092 12096
refl 11686
law 12098
subst 12070 11685 9859 12097 12099
subst 12016 12017 11945 12069 12100
refl 11687
law 12102
subst 12015 11686 11945 12101 12103
subst 11690 11946 11695 12014 12104
subst 11690 11695 11679 11944 12105
= 1 11689
* 1621 274
s 12108
+ 12109 1
= 12110 1699
imp 12111 89
all 12112
imp 12113 89
+ 1704 12108
= 17 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
imp 12122 89
imp 1696 12123
imp 12124 89
imp 12125 89
imp 254 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
* 1586 584
s 12135
+ 12136 1
= 12137 1770
imp 12138 89
all 12139
imp 12140 89
+ 1775 12135
= 17 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12141 12147
imp 12148 89
imp 12149 89
imp 1767 12150
imp 12151 89
imp 12152 89
imp 254 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
+ 1048 127
= 12162 1013
+ 2031 1
= 12164 1013
imp 12165 89
all 12166
imp 12167 89
= 274 0
imp 12168 12169
= 3804 1153
imp 12171 89
all 12172
imp 12173 89
= 6898 1267
= 1012 7011
imp 12176 89
all 12177
imp 12178 89
+ 7016 274
= 17 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
imp 12187 89
imp 7008 12188
imp 12189 89
imp 12190 89
imp 254 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
* 59 795
= 12200 17
imp 12201 89
imp 1109 12202
imp 12203 89
imp 12204 89
imp 6934 12205
imp 12206 89
imp 12207 89
imp 12199 12208
imp 12209 89
imp 12210 89
imp 12175 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12174 12225
imp 12226 89
imp 12170 12227
imp 12228 89
+ 1697 1
= 12230 1153
imp 12231 89
all 12232
imp 12233 89
= 584 0
imp 12234 12235
= 3943 1621
imp 12237 89
all 12238
imp 12239 89
= 7000 1230
= 1012 7117
imp 12242 89
all 12243
imp 12244 89
+ 7122 274
= 17 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12245 12251
imp 12252 89
imp 12253 89
imp 7114 12254
imp 12255 89
imp 12256 89
imp 254 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
* 59 1004
= 12266 17
imp 12267 89
imp 1109 12268
imp 12269 89
imp 12270 89
imp 7036 12271
imp 12272 89
imp 12273 89
imp 12265 12274
imp 12275 89
imp 12276 89
imp 12241 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12240 12291
imp 12292 89
imp 12236 12293
imp 12294 89
+ 1013 274
= 12296 1153
* 1267 591
s 12298
+ 12299 1
= 12300 3498
imp 12301 89
all 12302
imp 12303 89
+ 3503 12298
= 17 12305
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 12304 12310
imp 12311 89
imp 12312 89
imp 3495 12313
imp 12314 89
imp 12315 89
imp 254 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
* 11682 1
* 12325 584
= 12326 11683
imp 11554 12327
imp 12161 12328
imp 12324 12329
imp 12297 12330
imp 12295 12331
+ 1768 1
= 12333 1621
imp 12334 89
all 12335
imp 12336 89
= 591 0
imp 12337 12338
= 4091 1586
imp 12340 89
all 12341
imp 12342 89
= 7106 3488
= 169 9742
imp 12345 89
all 12346
imp 12347 89
imp 12348 924
all 12349
all 12350
s 4244
* 12352 5
s 12353
= 1012 12354
imp 12355 89
all 12356
imp 12357 89
* 1 12354
+ 12359 274
= 17 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 12358 12365
imp 12366 89
imp 12367 89
imp 12351 12368
imp 12369 89
imp 12370 89
imp 254 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
* 59 1145
= 12380 17
imp 12381 89
imp 1109 12382
imp 12383 89
imp 12384 89
imp 7142 12385
imp 12386 89
imp 12387 89
imp 12379 12388
imp 12389 89
imp 12390 89
imp 12344 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12343 12405
imp 12406 89
imp 12339 12407
imp 12408 89
+ 1153 584
= 12410 1621
* 1230 762
s 12412
+ 12413 1
= 12414 8312
imp 12415 89
all 12416
imp 12417 89
+ 8317 12412
= 17 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12418 12424
imp 12425 89
imp 12426 89
imp 8309 12427
imp 12428 89
imp 12429 89
imp 254 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
* 59 591
= 12439 12108
imp 11089 12440
imp 3523 12441
imp 12438 12442
imp 12411 12443
imp 12409 12444
all 12445
+ 3496 1
= 12447 1586
imp 12448 89
all 12449
imp 12450 89
= 762 0
imp 12451 12452
= 4225 1267
imp 12454 89
all 12455
imp 12456 89
+ 3488 112
= 12458 3964
s 5343
= 169 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 924
all 12465
all 12466
s 5351
* 12468 5
s 12469
= 1012 12470
imp 12471 89
all 12472
imp 12473 89
* 1 12470
+ 12475 274
= 17 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12474 12481
imp 12482 89
imp 12483 89
imp 12467 12484
imp 12485 89
imp 12486 89
imp 254 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
= 634 12354
imp 12496 89
all 12497
imp 12498 89
+ 12359 127
= 17 12500
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 12499 12505
imp 12506 89
imp 12507 89
imp 12351 12508
imp 12509 89
imp 12510 89
imp 254 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
* 59 1266
= 12520 17
imp 12521 89
imp 1109 12522
imp 12523 89
imp 12524 89
imp 12519 12525
imp 12526 89
imp 12527 89
imp 12495 12528
imp 12529 89
imp 12530 89
imp 12459 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12457 12545
imp 12546 89
imp 12453 12547
imp 12548 89
+ 1621 591
= 12550 1586
= 1012 6909
imp 12552 89
all 12553
imp 12554 89
+ 6914 274
= 17 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12555 12561
imp 12562 89
imp 12563 89
imp 6906 12564
imp 12565 89
imp 12566 89
imp 254 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 11608 1296
imp 8337 12576
imp 12575 12577
imp 12551 12578
imp 12549 12579
all 12580
all 12581
+ 8310 1
= 12583 1267
imp 12584 89
all 12585
imp 12586 89
= 795 0
imp 12587 12588
= 5332 1230
imp 12590 89
all 12591
imp 12592 89
+ 3964 112
= 12594 4112
s 9734
= 169 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 924
all 12601
all 12602
s 9742
* 12604 5
s 12605
= 1012 12606
imp 12607 89
all 12608
imp 12609 89
* 1 12606
+ 12611 274
= 17 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12610 12617
imp 12618 89
imp 12619 89
imp 12603 12620
imp 12621 89
imp 12622 89
imp 254 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
= 634 12470
imp 12632 89
all 12633
imp 12634 89
+ 12475 127
= 17 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12635 12641
imp 12642 89
imp 12643 89
imp 12467 12644
imp 12645 89
imp 12646 89
imp 254 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
* 59 1229
= 12656 17
imp 12657 89
imp 1109 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 12663 89
imp 12631 12664
imp 12665 89
imp 12666 89
imp 12595 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12593 12681
imp 12682 89
imp 12589 12683
imp 12684 89
imp 1109 12201
imp 6934 12686
imp 12199 12687
imp 12175 12688
imp 12685 12689
all 12690
all 12691
all 12692
+ 6907 1
= 12694 1230
imp 12695 89
all 12696
imp 12697 89
imp 12698 1212
= 9723 3488
imp 12700 89
all 12701
imp 12702 89
+ 4112 112
= 12704 4244
v n22
s 12706
= 169 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 924
all 12712
all 12713
s 12460
* 12715 5
s 12716
= 1012 12717
imp 12718 89
all 12719
imp 12720 89
* 1 12717
+ 12722 274
= 17 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12721 12728
imp 12729 89
imp 12730 89
imp 12714 12731
imp 12732 89
imp 12733 89
imp 254 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
= 634 12606
imp 12743 89
all 12744
imp 12745 89
+ 12611 127
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
imp 12754 89
imp 12603 12755
imp 12756 89
imp 12757 89
imp 254 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 1300
imp 12767 89
imp 12768 89
imp 12742 12769
imp 12770 89
imp 12771 89
imp 12705 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12703 12786
imp 12787 89
imp 12699 12788
imp 12789 89
imp 7036 1553
imp 12265 12791
imp 12241 12792
imp 12790 12793
all 12794
all 12795
all 12796
all 12797
+ 7009 1
= 12799 584
imp 12800 89
all 12801
imp 12802 89
imp 12803 1212
= 1214 3964
imp 12805 89
all 12806
imp 12807 89
= 1219 5351
v n23
s 12810
= 169 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 924
all 12816
all 12817
s 12596
* 12819 5
s 12820
= 1012 12821
imp 12822 89
all 12823
imp 12824 89
* 1 12821
+ 12826 274
= 17 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12825 12832
imp 12833 89
imp 12834 89
imp 12818 12835
imp 12836 89
imp 12837 89
imp 254 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 1303
imp 12847 89
imp 12848 89
imp 12809 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12808 12863
imp 12864 89
imp 12804 12865
imp 12866 89
= 1143 3488
imp 12379 1554
imp 12868 12869
imp 12867 12870
all 12871
all 12872
all 12873
all 12874
all 12875
spec 1563 1013 4312
spec 12876 1048 12877
spec 12798 274 12878
spec 12693 127 12879
spec 12582 11682 12880
spec 12446 11685 12881
spec 12332 5 12882
mp 12229 12883 4312
= 12296 1
+ 591 127
s 12886
s 4549
= 12888 193
refl 12887
law 12890
subst 12889 12886 762 4312 12891
+ 127 591
+ 51 12893
= 1 12888
= 12888 1
+ 12893 51
+ 274 762
+ 12898 51
= 12899 1
+ 127 9934
spec 8599 591 8605
+ 127 3062
+ 274 3220
= 12904 2248
refl 12903
law 12906
subst 12905 3062 9934 11916 12907
+ 12898 1
+ 274 3949
= 12909 12910
+ 6629 1
= 12912 8600
all 12913
spec 23 127 4312
spec 12914 591 12915
spec 12911 51 12916
subst 12900 12903 12901 12908 12917
subst 12900 12901 12894 12902 12918
s 12893
= 1 12899
+ 12893 0
s 12922
+ 12898 0
s 12924
= 12925 193
add0 12893
law 12927
refl 12923
law 12929
subst 12926 12922 12893 12928 12930
addS 12893 0
law 12932
subst 12900 12923 12920 12931 12933
refl 12897
law 12935
subst 12921 12897 12920 12934 12936
spec 11914 127 11915
subst 12889 12886 12893 12938 12891
subst 12896 12920 12897 12937 12939
subst 12896 12897 12894 12919 12940
subst 12895 12887 12894 12941 12891
+ 9934 127
+ 11887 274
= 12944 1
+ 51 12886
+ 51 4549
= 12947 231
refl 12946
law 12949
subst 12948 12886 12893 12938 12950
+ 11887 1
+ 51 3949
= 12952 12953
+ 7543 1
+ 51 8
= 12955 12956
all 12957
spec 23 51 4312
spec 12958 591 12959
spec 12954 127 12960
subst 12945 12946 12894 12951 12961
= 12296 4674
refl 12162
law 12964
subst 12963 1048 9934 11934 12965
subst 12885 12943 12894 12962 12966
subst 12885 12894 12887 12942 12967
subst 12885 12887 1013 12892 12968
mp 12163 12884 12969
= 3330 1588
imp 12971 89
all 12972
imp 12973 89
+ 1593 584
= 17 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12974 12980
imp 12981 89
imp 12982 89
imp 1585 12983
imp 12984 89
imp 12985 89
imp 254 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
= 737 1269
imp 12995 89
all 12996
imp 12997 89
+ 1274 112
= 17 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12998 13004
imp 13005 89
imp 13006 89
imp 1265 13007
imp 13008 89
imp 13009 89
imp 254 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
* 1267 112
s 13019
+ 13020 1
= 13021 3498
imp 13022 89
all 13023
imp 13024 89
+ 3503 13019
= 17 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
imp 13033 89
imp 3495 13034
imp 13035 89
imp 13036 89
imp 254 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13018 13045
spec 984 762 4312
spec 13046 112 13047
mp 12994 13048 4312
mp 12161 12970 13049
= 737 1588
imp 13051 89
all 13052
imp 13053 89
+ 1593 112
= 17 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13054 13060
imp 13061 89
imp 13062 89
imp 1585 13063
imp 13064 89
imp 13065 89
imp 254 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
* 1586 112
s 13075
+ 13076 1
= 13077 1770
imp 13078 89
all 13079
imp 13080 89
+ 1775 13075
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 1767 13090
imp 13091 89
imp 13092 89
imp 254 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13074 13101
spec 984 591 4312
spec 13102 17 13103
mp 1906 13104 4312
mp 12134 13050 13105
mp 1075 13106 4312
subst 12107 11687 11682 13107 12103
subst 11684 11687 11679 12106 13108
* 1153 1
= 11680 13110
= 12886 762
imp 3947 12235
imp 4015 12271
imp 13114 89
imp 13115 89
imp 3991 13116
imp 13117 89
imp 13118 89
imp 3955 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 3953 13133
imp 13134 89
imp 13113 13135
imp 13136 89
imp 4095 12338
imp 4163 12385
imp 13139 89
imp 13140 89
imp 4139 13141
imp 13142 89
imp 13143 89
imp 4103 13144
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
imp 4101 13158
imp 13159 89
imp 13138 13160
imp 13161 89
= 4549 795
= 1207 1269
imp 13164 89
all 13165
imp 13166 89
+ 1274 591
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13167 13173
imp 13174 89
imp 13175 89
imp 1265 13176
imp 13177 89
imp 13178 89
imp 254 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
* 328 591
= 13188 127
imp 11554 13189
imp 12994 13190
imp 13187 13191
imp 13163 13192
imp 13162 13193
imp 5259 12452
imp 5291 12525
imp 13196 89
imp 13197 89
imp 4271 13198
imp 13199 89
imp 13200 89
imp 5267 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 5265 13215
imp 13216 89
imp 13195 13217
imp 13218 89
= 4544 1004
= 3804 1232
imp 13221 89
all 13222
imp 13223 89
+ 1237 762
= 17 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
imp 13232 89
imp 1228 13233
imp 13234 89
imp 13235 89
imp 254 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
= 1295 274
imp 11089 13245
imp 1294 13246
imp 13244 13247
imp 13220 13248
imp 13219 13249
all 13250
imp 9650 12588
imp 9682 12661
imp 13253 89
imp 13254 89
imp 5378 13255
imp 13256 89
imp 13257 89
imp 9658 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 9656 13272
imp 13273 89
imp 13252 13274
imp 13275 89
+ 1004 591
= 13277 1145
imp 11608 12201
imp 2786 13279
imp 3849 13280
imp 13278 13281
imp 13276 13282
all 13283
all 13284
= 9723 1266
imp 13286 89
all 13287
imp 13288 89
= 1004 0
imp 13289 13290
+ 1266 1
= 13292 1229
imp 13293 89
all 13294
imp 13295 89
+ 1221 112
= 13297 3815
= 634 5353
imp 13299 89
all 13300
imp 13301 89
+ 5358 127
= 17 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 89
imp 5350 13311
imp 13312 89
imp 13313 89
imp 254 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
* 59 1258
= 13323 17
imp 13324 89
imp 1109 13325
imp 13326 89
imp 13327 89
imp 13322 13328
imp 13329 89
imp 13330 89
imp 9769 13331
imp 13332 89
imp 13333 89
imp 13298 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13296 13348
imp 13349 89
imp 13291 13350
imp 13351 89
imp 1109 12267
imp 4015 13353
imp 3991 13354
imp 3955 13355
imp 13352 13356
all 13357
all 13358
all 13359
+ 3488 1
= 13361 1229
imp 13362 89
all 13363
imp 13364 89
imp 13365 1212
+ 1229 1
= 13367 1258
imp 13368 89
all 13369
imp 13370 89
+ 3815 112
= 13372 3956
= 169 12706
imp 13374 89
all 13375
imp 13376 89
imp 13377 924
all 13378
all 13379
* 12460 5
s 13381
= 1012 13382
imp 13383 89
all 13384
imp 13385 89
* 1 13382
+ 13387 274
= 17 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13386 13393
imp 13394 89
imp 13395 89
imp 13380 13396
imp 13397 89
imp 13398 89
imp 254 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
= 634 9744
imp 13408 89
all 13409
imp 13410 89
+ 9749 127
= 17 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13411 13417
imp 13418 89
imp 13419 89
imp 9741 13420
imp 13421 89
imp 13422 89
imp 254 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 1300
imp 13432 89
imp 13433 89
imp 13407 13434
imp 13435 89
imp 13436 89
imp 13373 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13371 13451
imp 13452 89
imp 13366 13453
imp 13454 89
imp 4163 1553
imp 4139 13456
imp 4103 13457
imp 13455 13458
all 13459
all 13460
all 13461
all 13462
+ 3964 1
= 13464 584
imp 13465 89
all 13466
imp 13467 89
imp 13468 1212
= 1214 1221
imp 13470 89
all 13471
imp 13472 89
= 1219 4104
= 169 12810
imp 13475 89
all 13476
imp 13477 89
imp 13478 924
all 13479
all 13480
* 12596 5
s 13482
= 1012 13483
imp 13484 89
all 13485
imp 13486 89
* 1 13483
+ 13488 274
= 17 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13487 13494
imp 13495 89
imp 13496 89
imp 13481 13497
imp 13498 89
imp 13499 89
imp 254 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 1303
imp 13509 89
imp 13510 89
imp 13474 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13473 13525
imp 13526 89
imp 13469 13527
imp 13528 89
= 1143 1258
imp 4271 1554
imp 13530 13531
imp 13529 13532
all 13533
all 13534
all 13535
all 13536
all 13537
spec 1563 762 4312
spec 13538 591 13539
spec 13463 584 13540
spec 13360 127 13541
spec 13285 112 13542
spec 13251 17 13543
spec 13194 5 13544
mp 13137 13545 4312
mp 13112 13546 4312
mp 12994 13547 4312
mp 1906 13548 4312
mp 1075 13549 4312
refl 11678
law 13551
subst 13111 9884 112 13550 13552
subst 11681 11682 11679 13109 13553
* 17 11701
* 5 13555
+ 9852 13556
= 1 11680
* 11887 9852
+ 51 795
* 112 591
* 17 13561
* 13560 13562
= 13563 1
* 51 9852
* 762 9852
+ 13565 13566
* 51 13562
* 795 13562
+ 13568 13569
= 13570 1
+ 9852 13566
+ 13562 13569
+ 13562 1
= 13573 13574
= 13569 1
* 762 6309
* 5 13577
* 795 13561
* 17 13579
= 13580 70
= 13579 1
* 17 11969
* 795 591
* 112 13584
= 13585 328
* 795 1
* 1 795
= 13587 13588
spec 66 762 4312
spec 13589 584 13590
refl 13583
law 13592
subst 13586 11969 11701 13591 13593
* 11798 584
* 112 795
* 13596 1
* 112 13587
= 13597 13598
spec 9902 762 9903
spec 13599 584 13600
* 6479 584
* 795 112
* 13603 591
= 13604 9886
spec 13589 17 13590
refl 13602
law 13607
subst 13605 6479 11798 13606 13608
= 1 13604
* 13603 1
* 795 328
= 13611 13612
* 1004 5
* 13614 1
* 1004 59
= 13615 13616
all 13617
spec 86 762 4312
spec 13618 17 13619
spec 13613 584 13620
subst 13610 13602 13577 13621 13608
subst 13582 13602 13595 13609 13622
subst 13582 13595 13583 13601 13623
subst 13582 13583 13555 13594 13624
refl 13578
law 13626
subst 13581 13577 13555 13625 13627
* 2371 6309
* 17 795
* 13630 1
* 17 13587
= 13631 13632
spec 9880 762 9881
spec 13633 6309 13634
* 10015 6309
* 6495 13561
* 1 13561
= 13637 13638
spec 13589 5 13590
refl 13636
law 13641
subst 13639 10015 2371 13640 13642
= 1 13637
* 6495 1
* 795 70
= 13645 13646
spec 13618 5 13619
spec 13647 6309 13648
subst 13644 13636 13566 13649 13642
subst 13576 13636 13629 13643 13650
subst 13576 13629 13578 13635 13651
subst 13576 13578 13556 13628 13652
refl 13572
law 13654
subst 13575 13566 13556 13653 13655
+ 1 13569
= 13570 13657
spec 56 9852 4312
refl 13567
law 13660
subst 13658 13565 9852 13659 13661
subst 13571 13572 13557 13656 13662
* 13560 1
+ 55 13587
= 13664 13665
spec 7563 762 7564
spec 13666 9852 13667
subst 13564 13567 13557 13663 13668
* 11887 9884
* 13560 9885
= 13671 13664
= 9885 1
subst 13673 9873 9852 9883 9893
refl 13670
law 13675
subst 13672 9884 9852 13674 13676
* 1 9885
= 11680 13678
= 1153 1
+ 1 795
= 4097 13681
spec 15 762 4312
spec 13682 51 13683
= 1 3109
= 3109 1
+ 795 0
s 13687
= 13688 193
add0 762
law 13690
refl 11921
law 13692
subst 13689 11920 762 13691 13693
addS 762 0
law 13695
subst 13686 11921 1013 13694 13696
refl 3220
law 13698
subst 13685 3220 1013 13697 13699
subst 13680 3220 11887 13684 13700
subst 13679 1013 11887 13701 13552
subst 11681 13670 13559 13677 13702
subst 11681 13559 13557 13669 13703
subst 13558 11678 13557 13704 13552
* 11702 7552
* 591 795
+ 591 13707
* 13708 9868
= 13709 1
* 11701 7552
+ 9976 13711
* 13707 9868
+ 9979 13713
= 13714 1
+ 9852 13711
+ 13562 13713
= 13717 13574
= 13713 1
* 5 11798
* 584 13720
* 17 13596
* 591 13722
= 13723 1
* 584 11798
* 5 13725
* 591 13596
* 17 13727
= 13728 70
= 13727 1
* 6309 762
* 13561 1
* 112 9989
= 13732 13733
spec 9902 584 9903
spec 13734 762 13735
* 6168 762
* 6179 795
= 13738 13588
refl 13737
law 13740
subst 13739 6168 6309 9992 13741
= 1 13738
* 6179 1
* 591 328
= 13744 13745
spec 10019 17 10020
spec 13746 762 13747
subst 13743 13737 13725 13748 13741
subst 13730 13737 13731 13742 13749
subst 13730 13731 13555 13736 13750
refl 13726
law 13752
subst 13729 13725 13555 13751 13753
* 2327 11798
spec 9999 11798 10000
* 10002 11798
* 10004 13596
* 1 13596
= 13758 13759
refl 13757
law 13761
subst 13760 10002 2327 10007 13762
= 1 13758
spec 10014 11798 10021
subst 13764 13757 13721 13765 13762
subst 13724 13757 13755 13763 13766
subst 13724 13755 13726 13756 13767
subst 13724 13726 13556 13754 13768
* 762 7552
* 584 13770
* 795 9868
* 591 13772
= 13773 9989
= 13772 1
* 5 6479
* 17 13603
= 13777 70
refl 13776
law 13779
subst 13778 6479 11798 13606 13780
* 2371 17
spec 13633 17 13634
* 10015 17
* 6495 112
= 13785 2401
refl 13784
law 13787
subst 13786 10015 2371 13640 13788
= 1 13785
spec 13647 17 13648
subst 13790 13784 13770 13791 13788
subst 13775 13784 13782 13789 13792
subst 13775 13782 13776 13783 13793
subst 13775 13776 13720 13781 13794
refl 13771
law 13796
subst 13774 13770 13720 13795 13797
* 13707 1
* 591 13587
= 13799 13800
spec 10019 762 10020
spec 13801 7552 13802
subst 13719 13771 13721 13798 13803
subst 13719 13721 13556 13769 13804
refl 13716
law 13806
subst 13718 13711 13556 13805 13807
+ 1 13713
= 13714 13809
refl 13712
law 13811
subst 13810 9976 9852 10026 13812
subst 13715 13716 13557 13808 13813
* 13708 1
+ 9989 13799
= 13815 13816
+ 762 5
* 13818 1
+ 11790 59
= 13819 13820
all 13821
spec 80 584 4312
spec 13822 11701 13823
spec 13817 7552 13824
subst 13710 13712 13557 13814 13825
* 11702 69
* 13708 421
= 13828 13815
refl 13827
law 13830
subst 13829 69 7552 9890 13831
= 11676 10049
= 11657 1
* 11887 584
* 13560 591
= 13836 1
* 51 584
+ 13838 11969
* 51 591
+ 13840 13584
= 13841 1
+ 584 11969
+ 591 13584
= 13844 2756
refl 13843
law 13846
subst 13845 11969 11701 13591 13847
+ 1 13584
= 13841 13849
spec 56 584 4312
refl 13839
law 13852
subst 13850 13838 584 13851 13853
subst 13842 13843 11702 13848 13854
spec 13666 584 13667
subst 13837 13839 11702 13855 13856
= 11657 9886
refl 11651
law 13859
subst 13858 1013 11887 13701 13860
subst 13834 13835 11702 13857 13861
* 11651 69
refl 13863
law 13864
subst 13833 11651 11702 13862 13865
subst 11677 13827 13706 13832 13866
subst 11677 13706 13557 13826 13867
subst 11677 13557 11678 13705 13868
subst 11677 11678 11679 13554 13869
subst 11675 69 193 4312 13870
mp 11656 11672 13871
mp 11653 4312 13872
intro 13873
gen 13874
mp 11569 11650 13875
intro 13876
dne 13877
mp 11566 4312 13878
intro 13879
gen 13880
mp 5173 5174 13881
intro 13882
dne 13883
mp 11563 4312 13884
intro 13885
gen 13886
mp 11556 11557 13887
intro 13888
dne 13889
mp 11560 4312 13890
intro 13891
gen 13892
mp 11556 11557 13893
intro 13894
dne 13895
mp 11543 4312 13896
intro 13897
gen 13898
mp 1879 11542 13899
intro 13900
dne 13901
mp 3039 4312 13902
intro 13903
= 643 11155
= 1 17
imp 2564 191
imp 1570 13907
imp 6195 191
= 25 584
imp 13910 89
all 13911
imp 13912 89
= 1143 795
imp 3364 1845
imp 13915 89
imp 13916 89
imp 13914 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13913 13931
imp 13932 89
imp 13909 13933
imp 13934 89
imp 13935 191
imp 6195 13936
all 13937
spec 1870 112 4312
spec 13938 17 13939
spec 13908 5 13940
mp 1875 13941 4312
mp 1954 13942 4312
refl 5
law 13944
subst 13906 5 0 13943 13945
* 633 0
= 13947 11229
imp 11228 191
imp 1758 13949
= 11255 17
imp 13951 89
all 13952
imp 13953 89
imp 13954 191
= 25 861
imp 13956 89
all 13957
imp 13958 89
= 1143 1153
imp 11289 1845
imp 13961 89
imp 13962 89
imp 13960 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13959 13977
imp 13978 89
imp 13955 13979
imp 13980 89
imp 13981 191
imp 13954 13982
all 13983
spec 1870 373 4312
spec 13984 168 13985
spec 13950 1 13986
= 1754 6
imp 13988 89
all 13989
imp 13990 89
imp 5753 13991
spec 175 373 4312
spec 13992 17 13993
mp 1875 13994 4312
mp 2087 13987 13995
mp 3036 13996 4312
subst 7320 1 0 13997 7357
= 13947 1
* 0 168
* 0 373
= 1 14001
= 14001 1
* 0 9124
spec 49 9124 4312
= 14001 48
refl 14000
law 14007
subst 14006 168 9124 9164 14008
subst 14003 14004 0 14005 14009
subst 14002 14000 0 14010 14008
* 8218 0
mul0 8218
law 14013
= 13947 9191
* 373 0
refl 14016
law 14017
subst 14015 373 8218 8235 14018
subst 13999 14012 0 14014 14019
subst 13999 0 14000 14011 14020
subst 13948 0 1 13998 14021
subst 13905 0 5 13946 14022
mp 3039 4312 14023
intro 14024
mp 11537 13904 14025
intro 14026
dne 14027
intro 14028
intro 14029
gen 14030
gen 14031
gen 14032
gen 14033
mp 3045 11536 14034
intro 14035
imp 565 316
= 113 51
imp 14038 89
all 14039
imp 14040 89
imp 14041 191
imp 14042 89
imp 14037 14043
imp 14044 89
imp 14045 89
all 14046
= 25 127
imp 14048 89
all 14049
imp 14050 89
imp 14051 351
= 128 17
imp 14053 89
all 14054
imp 14055 89
imp 14056 191
imp 14057 89
imp 14052 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
spec 998 5 4312
spec 14063 51 14064
= 5 51
= 737 0
imp 14067 89
all 14068
imp 14069 89
imp 14070 191
= 1343 584
imp 1180 2585
imp 14073 89
imp 14074 89
imp 14072 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 4592 14089
imp 14090 89
imp 14071 14091
imp 14092 89
imp 14093 2890
imp 14094 89
imp 14095 89
imp 1392 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
spec 2619 1 4312
spec 2618 5 14105
= 231 8225
imp 14107 89
all 14108
imp 14109 89
= 231 9150
imp 14110 14111
+ 8225 1
= 14113 51
imp 14114 89
all 14115
imp 14116 89
imp 14117 191
imp 14118 89
imp 14112 14119
imp 14120 89
imp 7299 2890
imp 14122 89
imp 14123 89
imp 1392 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 7340 2528
imp 14133 89
imp 14134 89
imp 1392 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 2959 89
all 14144
imp 14145 89
imp 14146 14107
+ 2958 1
= 14148 51
imp 14149 89
all 14150
imp 14151 89
imp 14152 191
imp 14153 89
imp 14147 14154
imp 14155 89
imp 14093 2528
imp 14157 89
imp 14158 89
imp 1392 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14156 14167
imp 14143 14168
= 231 11920
imp 14170 89
all 14171
imp 14172 89
imp 14173 7322
+ 11920 1
= 14175 51
imp 14176 89
all 14177
imp 14178 89
imp 14179 191
imp 14180 89
imp 14174 14181
imp 14182 89
imp 14183 2995
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 2890
imp 14189 89
imp 14190 89
imp 1392 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 2969 14104
imp 14199 14200
all 14201
spec 5118 0 5119
spec 14202 5 14203
spec 14169 1 14204
mp 14132 14205 4312
imp 235 8693
= 8 51
imp 14208 89
all 14209
imp 14210 89
imp 14211 1571
imp 14212 89
imp 14207 14213
imp 14214 89
= 1 8225
refl 9150
law 14217
subst 14216 9150 17 9154 14218
subst 14215 17 9150 14219 4312
mp 14121 14206 14220
mp 14104 14106 14221
mp 14066 4312 14222
intro 14223
gen 14224
mp 14047 14065 14225
intro 14226
dne 14227
intro 14228
gen 14229
gen 14230
mp 3014 14036 14231
intro 14232
= 634 584
imp 14234 89
all 14235
imp 14236 89
imp 14237 191
= 1214 127
imp 14239 89
all 14240
imp 14241 89
= 1219 591
imp 1906 2505
imp 14244 89
imp 14245 89
imp 14243 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14242 14260
imp 14261 89
imp 14238 14262
imp 14263 89
imp 14264 2528
imp 14265 89
imp 14266 89
imp 1204 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 2888 89
all 14276
imp 8554 2192
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
spec 2201 127 4312
spec 14285 112 14286
= 1012 591
imp 14288 89
all 14289
imp 14290 89
imp 14291 191
= 2756 274
imp 14293 89
all 14294
imp 14295 89
= 2761 762
imp 1613 3852
imp 14298 89
imp 14299 89
imp 14297 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14296 14314
imp 14315 89
imp 14292 14316
imp 14317 89
imp 14318 5223
imp 14319 89
imp 14320 89
imp 1930 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 5479 89
imp 14264 14330
imp 14331 89
imp 14332 89
imp 1040 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
spec 14327 5 4312
spec 14336 1 4312
mp 1075 4312 4312
= 9124 1796
imp 2231 14342
imp 2238 2655
imp 14344 89
imp 14343 14345
imp 14346 89
imp 2754 2655
imp 1368 10101
imp 14349 89
imp 14350 89
imp 2762 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 2760 14365
imp 14366 89
imp 14348 14367
imp 14368 89
imp 14369 89
imp 2750 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 2848 2882
imp 14375 14376
imp 4383 2655
imp 4015 2663
imp 14379 89
imp 14380 89
imp 1368 14381
imp 14382 89
imp 14383 89
imp 4389 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 4388 14398
imp 14399 89
imp 14378 14400
imp 14401 89
imp 14402 89
imp 6113 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 2750 2810
imp 14408 14409
all 14410
+ 1004 127
= 231 14412
imp 14413 89
all 14414
imp 14415 89
= 231 1219
imp 14416 14417
+ 14412 1
= 14419 51
imp 14420 89
all 14421
imp 14422 89
imp 14423 191
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 2688
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14417 89
all 14433
imp 14434 89
= 231 7222
imp 14435 14436
+ 1219 1
= 14438 51
imp 14439 89
all 14440
imp 14441 89
imp 14442 191
imp 14443 89
imp 14437 14444
imp 14445 89
imp 14446 2191
imp 14432 14447
all 14448
all 14449
spec 2698 274 4312
spec 14450 127 14451
spec 14411 1 14452
spec 14377 17 14453
mp 2888 14454 4312
mp 14347 14455 4312
mp 2935 4312 14456
imp 6118 5223
imp 14458 89
imp 14459 89
imp 1930 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 6743 5240
imp 14469 89
imp 14470 89
imp 1648 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 2816 5479
imp 1040 14480
imp 14479 14481
imp 6811 5484
imp 14483 89
imp 14484 89
imp 2278 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 6118 5222
imp 1930 14494
imp 14493 14495
all 14496
= 231 8735
imp 14498 89
all 14499
imp 14500 89
imp 14501 6758
+ 8735 1
= 14503 51
imp 14504 89
all 14505
imp 14506 89
imp 14507 191
imp 14508 89
imp 14502 14509
imp 14510 89
= 7 1145
imp 14512 89
all 14513
imp 14514 89
imp 14515 1571
= 9652 5
imp 14517 89
all 14518
imp 14519 89
= 9657 127
imp 9682 1654
imp 14522 89
imp 14523 89
imp 1368 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14520 14541
imp 14542 89
imp 14516 14543
imp 14544 89
imp 14545 89
imp 14511 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 2528
imp 14552 89
imp 14553 89
imp 1294 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 6743 2309
imp 1648 14563
imp 14562 14564
all 14565
all 14566
+ 1229 591
= 231 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 6827
+ 14568 1
= 14574 51
imp 14575 89
all 14576
imp 14577 89
imp 14578 191
imp 14579 89
imp 14573 14580
imp 14581 89
imp 14582 2811
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 2528
imp 14588 89
imp 14589 89
imp 1204 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 6832 89
all 14599
imp 14600 89
imp 14601 14413
+ 6831 1
= 14603 51
imp 14604 89
all 14605
imp 14606 89
imp 14607 191
imp 14608 89
imp 14602 14609
imp 14610 89
imp 14611 2303
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14616 2309
imp 2226 14617
imp 14598 14618
all 14619
all 14620
all 14621
spec 2834 274 4312
spec 14622 127 14623
spec 14567 112 14624
spec 14497 5 14625
spec 14482 1 14626
mp 14468 14627 4312
mp 1075 14628 4312
mp 2888 14629 4312
mp 2889 14457 14630
intro 14631
mp 2937 14341 14632
intro 14633
mp 2940 14340 14634
intro 14635
mp 14338 14339 14636
intro 14637
mp 14329 4312 14638
intro 14639
gen 14640
mp 14277 14287 14641
intro 14642
dne 14643
mp 14275 4312 14644
intro 14645
gen 14646
mp 5173 5174 14647
intro 14648
dne 14649
intro 14650
intro 14651
gen 14652
gen 14653
gen 14654
gen 14655
mp 2952 14233 14656
intro 14657
= 112 69
= 127 421
* 127 112
= 64 14661
= 3330 1015
imp 14663 89
all 14664
imp 14665 89
+ 1020 584
= 17 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14666 14672
imp 14673 89
imp 14674 89
imp 1011 14675
imp 14676 89
imp 14677 89
imp 254 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 11089 7316
imp 1180 14687
imp 11608 104
imp 1648 14689
all 14690
spec 1551 274 4312
spec 14691 5 14692
spec 14688 112 14693
mp 1204 14694 4312
mp 14686 14695 4312
subst 13906 5 112 14696 13945
= 9922 14661
imp 2754 3785
= 12439 17
imp 14700 89
imp 1109 14701
imp 14702 89
imp 14703 89
imp 2786 14704
imp 14705 89
imp 14706 89
imp 1368 14707
imp 14708 89
imp 14709 89
imp 2762 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 2760 14724
imp 14725 89
imp 14699 14726
imp 14727 89
imp 14728 89
imp 2750 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 6118 104
imp 14408 14735
imp 4457 2655
imp 4163 2663
imp 14738 89
imp 14739 89
imp 1368 14740
imp 14741 89
imp 14742 89
imp 4463 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 4462 14757
imp 14758 89
imp 14737 14759
imp 14760 89
imp 14761 89
imp 6738 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 6743 104
imp 14767 14768
all 14769
+ 1145 127
= 231 14771
imp 14772 89
all 14773
imp 14774 89
= 231 2761
imp 14775 14776
+ 14771 1
= 14778 51
imp 14779 89
all 14780
imp 14781 89
imp 14782 191
imp 14783 89
imp 14777 14784
imp 14785 89
imp 14786 2688
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14786 2722
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 104
imp 14791 14797
all 14798
all 14799
spec 2732 584 4312
spec 14800 274 14801
spec 14770 1 14802
spec 14736 17 14803
mp 2816 14804 4312
mp 14734 14805 4312
subst 7320 1 17 14806 7357
refl 421
law 14808
subst 14698 17 1 14807 14809
subst 14662 112 5 14697 14810
subst 9562 59 421 14811 4312
intro 14812
mp 2527 4312 4312
intro 14814
intro 14815
mp 2817 4312 14816
intro 14817
dne 14818
mp 2527 14813 14819
intro 14820
mp 2816 4312 4312
intro 14822
intro 14823
mp 2817 4312 14824
intro 14825
dne 14826
mp 2816 14821 14827
intro 14828
mp 2818 4312 4312
intro 14830
intro 14831
mp 2820 4312 14832
intro 14833
dne 14834
mp 2818 14829 14835
intro 14836
mp 1204 4312 4312
intro 14838
intro 14839
mp 2820 4312 14840
intro 14841
dne 14842
mp 1204 14837 14843
intro 14844
mp 2821 14845 4312
mp 14660 4312 14846
intro 14847
gen 14848
mp 2823 4312 14849
intro 14850
dne 14851
mp 14659 4312 14852
intro 14853
gen 14854
mp 2826 4312 14855
intro 14856
dne 14857
intro 14858
intro 14859
intro 14860
gen 14861
gen 14862
gen 14863
gen 14864
gen 14865
mp 2835 14658 14866
intro 14867
imp 583 3785
= 2253 274
imp 2278 14704
imp 14871 89
imp 14872 89
imp 1040 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 9381 14890
imp 14891 89
imp 14869 14892
imp 14893 89
imp 583 191
imp 1040 2914
imp 14896 89
imp 14897 89
imp 14870 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 9381 14912
imp 14913 89
imp 14895 14914
imp 14915 89
imp 14916 7524
imp 14894 14917
imp 7611 1571
imp 1180 2861
imp 14920 89
imp 14921 89
imp 7617 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 7616 14936
imp 14937 89
imp 14919 14938
imp 14939 89
imp 7638 104
imp 14940 14941
all 14942
spec 1984 1 4312
spec 1983 112 14944
spec 14943 17 14945
spec 14918 5 14946
mp 2687 14947 4312
imp 2246 2655
imp 2278 2663
imp 14950 89
imp 14951 89
imp 1368 14952
imp 14953 89
imp 14954 89
imp 2254 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 2252 14969
imp 14970 89
imp 14949 14971
imp 14972 89
imp 14973 89
imp 2242 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 2852 3785
imp 1294 14704
imp 14981 89
imp 14982 89
imp 1368 14983
imp 14984 89
imp 14985 89
imp 2858 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 2857 15000
imp 15001 89
imp 14980 15002
imp 15003 89
imp 15004 89
imp 2848 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 2242 14973
imp 15010 15011
all 14377
imp 6029 2688
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
imp 8554 2191
imp 15018 15019
all 15020
all 15021
spec 2698 127 4312
spec 15022 112 15023
spec 15013 5 15024
spec 15012 1 15025
mp 14979 15026 4312
mp 2650 15027 4312
mp 2721 14948 15028
intro 15029
mp 2687 4312 4312
intro 15031
intro 15032
mp 2689 4312 15033
intro 15034
dne 15035
mp 2687 15030 15036
intro 15037
mp 2650 4312 4312
intro 15039
intro 15040
mp 2689 4312 15041
intro 15042
dne 15043
mp 2650 15038 15044
intro 15045
mp 2690 15046 4312
mp 37 4312 15047
intro 15048
gen 15049
mp 2692 4312 15050
intro 15051
dne 15052
intro 15053
intro 15054
gen 15055
gen 15056
gen 15057
gen 15058
mp 2733 14868 15059
intro 15060
= 169 127
imp 15062 89
all 15063
imp 15064 89
imp 15065 2655
= 1577 274
imp 1040 2666
imp 15068 89
imp 15069 89
imp 15067 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 14056 15084
imp 15085 89
imp 15066 15086
imp 15087 89
imp 2246 3785
imp 1368 14873
imp 15090 89
imp 15091 89
imp 2254 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 2252 15106
imp 15107 89
imp 15089 15108
imp 15109 89
= 7543 1002
imp 2640 15111
imp 2646 1571
imp 15113 89
imp 15112 15114
imp 15115 89
= 7543 1796
imp 2231 15117
imp 2238 1571
imp 15119 89
imp 15118 15120
imp 15121 89
imp 2242 104
imp 15122 15123
= 7543 2227
imp 2838 15125
imp 2844 1571
imp 15127 89
imp 15126 15128
imp 15129 89
imp 2848 104
imp 15130 15131
all 15132
= 18 2739
imp 8147 15134
= 2742 112
imp 15136 89
all 15137
imp 15138 89
imp 15139 1571
imp 15140 89
imp 15135 15141
imp 15142 89
imp 8147 8675
imp 15139 191
imp 15145 89
imp 15144 15146
imp 15147 89
imp 15148 104
imp 15143 15149
all 15150
all 15151
spec 2636 1002 4312
spec 15152 51 15153
spec 15133 1 15154
spec 15124 5 15155
mp 2650 15156 4312
mp 15116 15157 4312
subst 15110 1 5 15158 4312
intro 15159
mp 2687 15160 15036
intro 15161
mp 2650 15162 15044
intro 15163
mp 2690 15164 4312
mp 15088 4312 15165
intro 15166
gen 15167
mp 2692 4312 15168
intro 15169
dne 15170
intro 15171
intro 15172
gen 15173
gen 15174
gen 15175
gen 15176
mp 2699 15061 15177
intro 15178
imp 132 89
= 18 25
= 9144 13
= 112 5
imp 15182 15183
all 15184
spec 46 5 4312
spec 15185 1 15186
spec 44 17 15187
= 2157 1
= 1 135
imp 2252 89
imp 15191 9329
spec 206 112 4312
spec 15192 17 15193
mp 15180 15194 4312
mp 1880 9417 15195
refl 25
law 15197
subst 15190 25 112 15196 15198
mp 2622 4312 4312
intro 15200
intro 15201
mp 2625 4312 15202
intro 15203
dne 15204
mp 1880 15205 15195
subst 15189 112 25 15199 15206
mp 15181 15188 15207
mp 104 4312 15208
intro 15209
mp 2628 4312 4312
intro 15211
intro 15212
mp 2630 4312 15213
intro 15214
dne 15215
mp 132 15216 4312
subst 7320 1 0 15217 7357
mp 2623 4312 4312
intro 15219
intro 15220
mp 2625 4312 15221
intro 15222
dne 15223
mp 132 15224 4312
subst 7316 0 1 15218 15225
mp 104 4312 15226
intro 15227
mp 15180 15210 15228
intro 15229
dne 15230
intro 15231
intro 15232
gen 15233
gen 15234
gen 15235
gen 15236
mp 2637 15179 15237
intro 15238
* 51 51
spec 56 51 4312
imp 258 1341
= 2 17
imp 15243 89
all 15244
imp 15245 89
= 1343 274
imp 1040 1401
imp 15248 89
imp 15249 89
imp 15247 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15246 15264
imp 15265 89
imp 15242 15266
imp 15267 89
= 1012 0
imp 15269 89
all 15270
imp 15271 89
imp 15272 191
= 2 274
imp 15274 89
all 15275
imp 15276 89
= 1343 762
imp 1613 2585
imp 15279 89
imp 15280 89
imp 15278 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15277 15295
imp 15296 89
imp 15273 15297
imp 15298 89
imp 15299 2890
imp 15300 89
imp 15301 89
imp 1392 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
= 5 55
imp 14093 15311
imp 938 15312
imp 15310 15313
= 3330 0
imp 15315 89
all 15316
imp 15317 89
imp 15318 191
= 2 584
imp 15320 89
all 15321
imp 15322 89
= 1343 795
imp 3364 2585
imp 15325 89
imp 15326 89
imp 15324 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15323 15341
imp 15342 89
imp 15319 15343
imp 15344 89
imp 15345 2528
imp 15346 89
imp 15347 89
imp 1392 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 2606 2309
imp 1392 15357
imp 15356 15358
all 15359
= 1207 0
imp 15361 89
all 15362
imp 15363 89
imp 15364 191
= 2 591
imp 15366 89
all 15367
imp 15368 89
= 1343 1004
imp 1257 2585
imp 15371 89
imp 15372 89
imp 15370 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15369 15387
imp 15388 89
imp 15365 15389
imp 15390 89
imp 15391 2528
imp 15392 89
imp 15393 89
imp 1392 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15299 2309
imp 1392 15403
imp 15402 15404
all 15405
all 15406
= 3804 584
imp 15408 89
all 15409
imp 15410 89
imp 15411 191
= 1214 762
imp 15413 89
all 15414
imp 15415 89
= 1219 1145
imp 3849 2505
imp 15418 89
imp 15419 89
imp 15417 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15416 15434
imp 15435 89
imp 15412 15436
imp 15437 89
imp 15438 2528
imp 15439 89
imp 15440 89
imp 1204 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
= 3330 127
imp 15450 89
all 15451
imp 15452 89
imp 15453 191
= 128 584
imp 15455 89
all 15456
imp 15457 89
= 1577 795
imp 3364 2543
imp 15460 89
imp 15461 89
imp 15459 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15458 15476
imp 15477 89
imp 15454 15478
imp 15479 89
imp 15480 2309
imp 2226 15481
imp 15449 15482
all 15483
all 15484
all 15485
spec 2571 5 4312
spec 15486 0 15487
spec 15407 1 15488
spec 15360 51 15489
spec 15314 51 15490
mp 2617 15491 4312
mp 938 15492 4312
spec 1422 5 4312
mp 15268 15493 15494
subst 104 15240 51 15241 15495
intro 15496
gen 15497
gen 15498
mp 2620 15239 15499
intro 15500
imp 1211 2655
imp 1294 2663
imp 15503 89
imp 15504 89
imp 1257 15505
imp 15506 89
imp 15507 89
imp 1220 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 1218 15522
imp 15523 89
imp 15502 15524
imp 15525 89
imp 3808 1571
imp 3849 2789
imp 15528 89
imp 15529 89
imp 3814 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 3813 15544
imp 15545 89
imp 15527 15546
imp 15547 89
imp 3873 104
imp 15548 15549
imp 4039 104
imp 10179 15551
all 15552
imp 10257 191
imp 4139 1958
imp 15555 89
imp 15556 89
imp 10263 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 10262 15571
imp 15572 89
imp 15554 15573
imp 15574 89
imp 15575 104
imp 10284 15576
all 15577
all 15578
spec 1984 584 4312
spec 15579 274 15580
spec 15553 1 15581
spec 15550 17 15582
mp 2526 15583 4312
mp 15526 15584 4312
subst 7320 1 17 15585 7357
subst 14698 17 1 15586 14809
subst 14662 112 5 14697 15587
subst 9562 59 421 15588 4312
intro 15589
mp 2529 4312 14816
intro 15591
dne 15592
mp 2527 15590 15593
intro 15594
mp 2526 4312 4312
intro 15596
intro 15597
mp 2529 4312 15598
intro 15599
dne 15600
mp 2526 15595 15601
intro 15602
mp 2530 4312 4312
intro 15604
intro 15605
mp 2532 4312 15606
intro 15607
dne 15608
mp 2530 15603 15609
intro 15610
mp 2532 4312 14840
intro 15612
dne 15613
mp 1204 15611 15614
intro 15615
mp 2533 15616 4312
mp 14660 4312 15617
intro 15618
gen 15619
mp 2535 4312 15620
intro 15621
dne 15622
mp 14659 4312 15623
intro 15624
gen 15625
mp 2538 4312 15626
intro 15627
dne 15628
intro 15629
intro 15630
intro 15631
gen 15632
gen 15633
gen 15634
gen 15635
gen 15636
mp 2572 15501 15637
intro 15638
imp 2370 235
all 15640
imp 2498 15641
all 15642
imp 2356 235
all 15644
ind 2498
imp 7269 1440
imp 15647 89
imp 15648 89
imp 254 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 1452
spec 2358 5 4312
spec 15658 1 15659
mp 2356 15660 4312
subst 7320 1 51 15661 7357
spec 92 51 4312
subst 235 51 1 15662 15663
intro 15664
gen 15665
mp 15645 15646 15666
= 5 11497
imp 15668 89
imp 6077 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 2463 15674
imp 865 3928
all 15676
all 15677
imp 15678 1467
imp 15679 89
imp 15680 89
imp 254 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 4532 1501
imp 15690 89
imp 15691 89
imp 254 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
= 5 10367
imp 15701 89
imp 15700 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15689 15707
all 15708
spec 2411 17 4312
spec 15709 5 15710
spec 15675 1 15711
mp 2370 15712 4312
mp 2402 4312 4312
intro 15714
intro 15715
mp 2404 4312 15716
intro 15717
dne 15718
subst 13906 5 2401 15719 13945
spec 326 1 4312
spec 325 112 15721
imp 6077 235
spec 15723 1 4312
mp 2400 4312 4312
intro 15725
intro 15726
mp 2404 4312 15727
intro 15728
dne 15729
mp 2400 15724 15730
mp 235 15722 15731
mp 432 15732 4312
subst 235 2401 5 15720 15733
mp 319 4312 15734
intro 15735
gen 15736
mp 2407 15713 15737
intro 15738
dne 15739
intro 15740
gen 15741
intro 15742
gen 15743
mp 15643 15667 15744
intro 15745
gen 15746
mp 2501 15639 15747
intro 15748
+ 633 17
+ 15750 1
= 15751 135
imp 15752 89
all 15753
imp 15754 89
= 2486 15750
imp 15756 89
all 15757
imp 15758 89
s 1143
+ 15760 1
+ 635 112
= 15761 15762
imp 15763 89
all 15764
imp 15765 89
+ 15762 1
= 15767 5
imp 15768 89
all 15769
imp 15770 89
= 15761 5
imp 15772 89
all 15773
imp 15774 89
imp 15771 15775
imp 15766 15776
s 4846
+ 15778 1
= 15779 17
imp 15780 89
all 15781
imp 15782 89
= 15779 5
imp 15784 89
all 15785
imp 15786 89
imp 108 15787
imp 15783 15788
all 15789
+ 373 5
s 135
spec 125 15792 4312
spec 15790 15791 15793
spec 15777 25 15794
= 15792 15791
= 2485 1
imp 15797 15775
spec 110 15792 4312
spec 15798 15791 15799
= 1 15750
s 128
= 634 15802
spec 11 112 4312
spec 15803 5 15804
refl 15791
law 15806
subst 15801 15791 15792 15805 15807
mp 15796 15800 15808
mp 15759 15795 15809
= 15767 10497
imp 15811 89
all 15812
imp 15813 89
imp 121 15814
imp 1570 15815
+ 861 17
+ 15817 1
= 15818 547
imp 15819 89
all 15820
imp 15821 89
imp 108 15822
imp 3334 15823
all 15824
+ 1048 17
+ 15826 1
= 15827 135
imp 15828 89
all 15829
imp 15830 89
imp 108 15831
imp 8411 15832
all 15833
all 15834
spec 144 373 4312
spec 15835 17 15836
spec 15825 5 15837
spec 15816 1 15838
mp 1875 15839 4312
mp 108 15840 4312
mp 15755 15810 15841
intro 15842
intro 15843
gen 15844
gen 15845
gen 15846
gen 15847
mp 2496 15749 15848
intro 15849
+ 11153 1
= 15851 148
imp 15852 89
all 15853
imp 15854 89
= 2473 11153
imp 15856 89
all 15857
imp 15858 89
* 274 112
s 15860
+ 15861 1
= 15862 11558
imp 15863 89
all 15864
imp 15865 89
+ 11558 1
= 15867 5
imp 15868 89
all 15869
imp 15870 89
= 15862 5
imp 15872 89
all 15873
imp 15874 89
imp 15871 15875
imp 15866 15876
* 584 127
s 15878
+ 15879 1
= 15880 17
imp 15881 89
all 15882
imp 15883 89
= 15880 5
imp 15885 89
all 15886
imp 15887 89
imp 108 15888
imp 15884 15889
all 15890
s 148
spec 125 15892 4312
spec 15891 3037 15893
spec 15877 70 15894
+ 146 51
+ 15896 1
= 15897 11153
imp 15898 89
all 15899
imp 15900 89
= 2473 15896
imp 15902 89
all 15903
imp 15904 89
+ 15860 51
= 15862 15906
imp 15907 89
all 15908
imp 15909 89
+ 15906 1
= 15911 5
imp 15912 89
all 15913
imp 15914 89
imp 15915 15875
imp 15910 15916
+ 148 51
spec 15891 15918 15893
spec 15917 3037 15919
= 15892 15918
= 2472 1
imp 15922 15875
spec 110 15892 4312
spec 15923 15918 15924
+ 51 2464
= 1 15896
= 15896 1
+ 2464 51
* 17 127
+ 15930 1
+ 1 15930
= 15931 15932
spec 15 2464 4312
spec 15933 51 15934
= 15896 7525
refl 15918
law 15937
subst 15936 148 2464 11500 15938
subst 15928 15929 15926 15935 15939
subst 15927 15918 15926 15940 15938
s 2464
+ 15930 51
= 1 15943
= 15943 1
+ 2464 0
s 15946
+ 15930 0
s 15948
= 15949 193
add0 2464
law 15951
refl 15947
law 15953
subst 15950 15946 2464 15952 15954
addS 2464 0
law 15956
subst 15945 15947 15942 15955 15957
refl 15929
law 15959
subst 15944 15929 15942 15958 15960
= 2472 193
refl 15892
law 15963
subst 15962 148 2464 11500 15964
subst 15922 15942 15929 15961 15965
subst 15922 15929 15926 15935 15966
subst 15922 15926 15918 15941 15967
mp 15921 15925 15968
mp 15905 15920 15969
+ 146 17
+ 15971 1
= 15972 11153
imp 15973 89
all 15974
imp 15975 89
= 15897 15971
imp 15977 89
all 15978
imp 15979 89
+ 15860 112
= 15911 15981
imp 15982 89
all 15983
imp 15984 89
+ 15981 1
= 15986 5
imp 15987 89
all 15988
imp 15989 89
imp 15990 15915
imp 15985 15991
+ 15878 51
+ 15993 1
= 15994 17
imp 15995 89
all 15996
imp 15997 89
= 15994 5
imp 15999 89
all 16000
imp 16001 89
imp 108 16002
imp 15998 16003
all 16004
+ 148 5
spec 125 15918 4312
spec 16005 16006 16007
spec 15992 3037 16008
= 147 146
imp 16010 89
all 16011
imp 16012 89
+ 15860 1
= 16014 15860
imp 16015 89
all 16016
imp 16017 89
+ 15860 5
= 15911 16019
imp 16020 89
all 16021
imp 16022 89
imp 235 16023
imp 16018 16024
+ 15878 1
= 16026 15878
imp 16027 89
all 16028
imp 16029 89
+ 15878 17
+ 16031 1
+ 15878 5
= 16032 16033
imp 16034 89
all 16035
imp 16036 89
imp 108 16037
imp 16030 16038
all 16039
+ 11967 1
= 16041 112
imp 16042 89
all 16043
imp 16044 89
+ 11967 17
+ 16046 1
= 16047 135
imp 16048 89
all 16049
imp 16050 89
imp 108 16051
imp 16045 16052
all 16053
all 16054
spec 144 148 4312
spec 16055 148 16056
spec 16040 51 16057
spec 16025 5 16058
spec 92 148 4312
mp 16013 16059 16060
mp 319 16061 4312
mp 15980 16009 16062
= 16006 3037
= 15971 1
imp 16065 15990
spec 110 16006 4312
spec 16066 3037 16067
+ 2464 5
spec 15933 5 15934
= 15971 42
refl 16006
law 16072
subst 16071 148 2464 11500 16073
subst 16065 16069 11486 16070 16074
subst 16065 11486 3037 11521 16075
mp 16064 16068 16076
mp 15976 16063 16077
mp 15901 15970 16078
mp 15859 15895 16079
= 15867 9898
imp 16081 89
all 16082
imp 16083 89
imp 121 16084
imp 1570 16085
* 861 17
+ 16087 1
= 16088 6199
imp 16089 89
all 16090
imp 16091 89
imp 108 16092
imp 3334 16093
all 16094
+ 11685 1
= 16096 148
imp 16097 89
all 16098
imp 16099 89
imp 108 16100
imp 8411 16101
all 16102
all 16103
spec 157 373 4312
spec 16104 17 16105
spec 16095 5 16106
spec 16086 1 16107
mp 1875 16108 4312
mp 108 16109 4312
mp 15855 16080 16110
intro 16111
intro 16112
intro 16113
gen 16114
gen 16115
gen 16116
gen 16117
mp 2484 15850 16118
intro 16119
* 127 584
s 16121
+ 16122 1
= 16123 2438
imp 16124 89
all 16125
imp 16126 89
+ 2443 16121
= 17 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 89
imp 2436 16136
imp 16137 89
imp 16138 89
imp 254 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 5698 3928
all 16148
all 16149
imp 16150 5718
imp 16151 89
imp 16152 89
imp 254 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
= 737 5704
imp 16162 89
all 16163
imp 16164 89
+ 5709 112
= 17 16166
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16165 16171
imp 16172 89
imp 16173 89
imp 16150 16174
imp 16175 89
imp 16176 89
imp 254 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 104
imp 16161 16186
imp 6221 3448
imp 16188 89
imp 16189 89
imp 254 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
= 737 3434
imp 16199 89
all 16200
imp 16201 89
+ 3439 112
= 17 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 16210 89
imp 6221 16211
imp 16212 89
imp 16213 89
imp 254 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 104
imp 16198 16223
all 16224
imp 1482 5844
all 16226
all 16227
imp 16228 1536
imp 16229 89
imp 16230 89
imp 254 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16228 1501
imp 16240 89
imp 16241 89
imp 254 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 104
imp 16239 16251
all 16252
all 16253
spec 2428 112 4312
spec 16254 168 16255
spec 16225 1 16256
spec 16187 2464 16257
mp 2463 16258 4312
s 13561
+ 16260 1
= 16261 5704
imp 16262 89
all 16263
imp 16264 89
+ 5709 13561
= 17 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16265 16271
imp 16272 89
imp 16273 89
imp 16150 16274
imp 16275 89
imp 16276 89
imp 254 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 6077 16285
s 11720
+ 16287 1
= 16288 874
imp 16289 89
all 16290
imp 16291 89
+ 879 11720
= 17 16293
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
imp 16292 16298
imp 16299 89
imp 16300 89
imp 5670 16301
imp 16302 89
imp 16303 89
imp 254 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 6093 16312
all 16313
spec 902 112 4312
spec 16314 17 16315
spec 16286 5 16316
mp 2423 16317 4312
mp 16147 16259 16318
intro 16319
intro 16320
gen 16321
gen 16322
gen 16323
gen 16324
mp 2471 16120 16325
intro 16326
imp 2463 104
imp 3613 16328
all 16329
all 16330
imp 2427 16331
all 16332
imp 15657 104
imp 7280 16334
all 16335
all 16336
ind 2427
spec 7373 1 7374
mp 15657 16339 4312
subst 7320 1 51 16340 7357
subst 7316 51 1 16341 7376
intro 16342
intro 16343
gen 16344
gen 16345
mp 16337 16338 16346
= 17 11497
imp 16348 89
imp 6077 16349
imp 16350 89
imp 16351 89
all 16352
imp 6248 11626
imp 16354 89
imp 16355 89
imp 254 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 15702
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16185 16369
imp 5670 1467
imp 16371 89
imp 16372 89
imp 254 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
= 5 6212
imp 16382 89
imp 16250 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16381 16388
all 16389
spec 2411 112 4312
spec 16390 17 16391
spec 16370 5 16392
mp 3613 16393 4312
= 17 10367
imp 16395 89
imp 16364 16396
imp 16397 89
imp 16398 89
all 16399
imp 6700 16383
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16222 16405
imp 865 5844
all 16407
all 16408
imp 16409 1467
imp 16410 89
imp 16411 89
imp 254 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 1482 5914
all 16421
all 16422
imp 16423 1501
imp 16424 89
imp 16425 89
imp 254 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
= 5 9886
imp 16435 89
imp 16434 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16420 16441
all 16442
spec 2411 127 4312
spec 16443 112 16444
spec 16406 5 16445
mp 16161 16446 4312
= 6309 1
mp 16395 4312 4312
intro 16449
intro 16450
mp 16397 4312 16451
intro 16452
dne 16453
subst 4629 17 10367 16454 4631
= 6309 6212
imp 6700 7316
imp 6273 16457
imp 6315 11078
imp 16459 89
imp 16460 89
imp 254 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16469 104
imp 6326 16470
all 16471
spec 16472 5 4312
spec 16458 1 16473
= 112 275
imp 16475 89
imp 6259 16476
mp 6259 4312 4312
intro 16478
intro 16479
mp 16477 4312 16480
intro 16481
dne 16482
mp 6259 16474 16483
mp 16364 4312 4312
intro 16485
intro 16486
mp 16397 4312 16487
intro 16488
dne 16489
mp 16364 16484 16490
refl 275
law 16492
subst 16456 5 1 16491 16493
subst 16448 10367 17 16455 16494
mp 16475 4312 4312
intro 16496
intro 16497
mp 16477 4312 16498
intro 16499
dne 16500
subst 5210 275 17 16495 16501
mp 5209 4312 16502
intro 16503
gen 16504
mp 16400 16447 16505
intro 16506
dne 16507
mp 37 4312 16508
intro 16509
gen 16510
mp 16353 16394 16511
intro 16512
dne 16513
intro 16514
intro 16515
gen 16516
gen 16517
intro 16518
gen 16519
mp 16333 16347 16520
gen 16521
mp 2429 16327 16522
intro 16523
imp 16353 89
= 112 10367
imp 16526 89
imp 16364 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
s 9563
= 7 16533
imp 16534 89
all 16535
imp 16536 89
* 1 16533
+ 16538 5
= 112 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
imp 16546 89
all 16547
= 274 266
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 264 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
all 16558
spec 410 5 4312
spec 16559 1 16560
spec 408 112 16561
= 127 6212
imp 16563 89
imp 6700 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
spec 16567 1 4312
= 127 247
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 245 16575
imp 16576 89
= 584 266
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 264 16582
imp 16583 89
= 584 3920
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 3919 16589
imp 16590 89
imp 16584 16591
imp 1079 16592
all 16593
all 16594
= 169 1084
imp 16596 89
all 16597
imp 16598 89
+ 1089 17
= 127 16600
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16599 16605
imp 16606 89
imp 16607 89
imp 16595 16608
imp 16609 89
imp 16610 89
imp 16577 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
spec 16362 17 4312
s 7551
= 239 16618
imp 16619 89
all 16620
imp 16621 89
* 1 16618
+ 16623 51
= 112 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16622 16629
imp 16630 89
* 278 127
s 16632
= 2373 16633
imp 16634 89
all 16635
imp 16636 89
* 1 16633
+ 16638 2371
= 274 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16637 16644
imp 16645 89
imp 819 16646
imp 1482 16647
all 16648
all 16649
imp 16650 16547
imp 16651 89
imp 16652 89
imp 16631 16653
imp 16654 89
spec 16614 5 4312
mp 16631 4312 4312
= 7 456
imp 16658 89
all 16659
imp 16660 89
* 1 456
+ 16662 5
= 584 16663
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 16661 16668
imp 16669 89
* 5640 274
s 16671
= 3915 16672
imp 16673 89
all 16674
imp 16675 89
* 1 16672
+ 16677 3913
= 584 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16676 16683
imp 16684 89
imp 16670 16685
imp 8464 16686
* 278 584
s 16688
= 4516 16689
imp 16690 89
all 16691
imp 16692 89
* 1 16689
+ 16694 4514
= 591 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 16693 16700
imp 16701 89
imp 600 16702
imp 3428 16703
all 16704
spec 16705 5 4312
spec 16687 1 16706
= 2756 1048
imp 16708 89
all 16709
imp 16710 89
imp 4388 3888
imp 5046 16712
= 634 17
imp 16714 89
all 16715
imp 16716 89
imp 108 5590
imp 16717 16718
all 16719
spec 125 6 4312
spec 16720 584 16721
spec 16713 861 16722
mp 1482 16723 4312
spec 102 584 4312
mp 16711 16724 16725
mp 2433 16707 16726
mp 819 16727 4312
intro 16728
intro 16729
gen 16730
gen 16731
mp 16650 4312 16732
mp 16546 16733 4312
intro 16734
mp 16652 16657 16735
intro 16736
mp 16655 16656 16737
intro 16738
mp 16616 16617 16739
intro 16740
mp 16364 4312 16741
* 1753 17
s 16743
= 2329 16744
imp 16745 89
all 16746
imp 16747 89
* 1 16744
+ 16749 2327
= 112 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16748 16755
imp 16756 89
= 634 16744
imp 16758 89
all 16759
imp 16760 89
+ 16749 127
= 112 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 16761 16767
imp 16768 89
* 5702 112
s 16770
= 1012 16771
imp 16772 89
all 16773
imp 16774 89
* 1 16771
+ 16776 274
= 127 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 16775 16782
imp 16783 89
= 7 16771
imp 16785 89
all 16786
imp 16787 89
+ 16776 5
= 127 16789
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 16788 16794
imp 16795 89
imp 16796 5210
imp 16784 16797
* 3432 127
s 16799
= 169 16800
imp 16801 89
all 16802
imp 16803 89
* 1 16800
+ 16805 17
= 274 16806
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 16804 16811
imp 16812 89
= 7 16800
imp 16814 89
all 16815
imp 16816 89
+ 16805 5
= 274 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16817 16823
imp 16824 89
imp 16825 104
imp 16813 16826
all 16827
= 169 456
imp 16829 89
all 16830
imp 16831 89
+ 16662 17
= 584 16833
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
imp 16832 16838
imp 16839 89
imp 16670 104
imp 16840 16841
all 16842
all 16843
= 591 534
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 532 16849
imp 16850 89
= 591 689
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 688 16856
imp 16857 89
imp 16858 104
imp 16851 16859
all 16860
all 16861
all 16862
spec 702 17 4312
spec 16863 5 16864
spec 16844 633 16865
spec 16828 112 16866
spec 16798 10367 16867
mp 16769 16868 4312
= 1012 635
imp 16870 89
all 16871
imp 16872 89
= 3330 861
imp 16874 89
all 16875
imp 16876 89
s 9565
= 7 16878
imp 16879 89
all 16880
imp 16881 89
* 1 16878
+ 16883 5
= 127 16884
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 16882 16889
imp 16890 89
= 832 16771
imp 16892 89
all 16893
imp 16894 89
+ 16776 830
= 127 16896
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 16895 16901
imp 16902 89
imp 16891 16903
imp 16877 16904
imp 2433 16647
all 16906
spec 16907 127 4312
spec 16905 1 16908
spec 92 633 4312
mp 16873 16909 16910
mp 16546 16911 4312
mp 16757 16869 16912
mp 16526 16742 16913
intro 16914
mp 16529 16570 16915
intro 16916
mp 16569 4312 16917
intro 16918
gen 16919
mp 16548 16562 16920
intro 16921
dne 16922
intro 16923
mp 1466 4312 4312
intro 16925
intro 16926
mp 2360 4312 16927
intro 16928
dne 16929
mp 1466 16924 16930
intro 16931
mp 868 4312 4312
intro 16933
intro 16934
mp 2360 4312 16935
intro 16936
dne 16937
mp 868 16932 16938
intro 16939
mp 2361 4312 4312
intro 16941
intro 16942
mp 2363 4312 16943
intro 16944
dne 16945
mp 2361 16940 16946
intro 16947
mp 254 4312 4312
intro 16949
intro 16950
mp 2363 4312 16951
intro 16952
dne 16953
mp 254 16948 16954
intro 16955
mp 2364 16956 4312
mp 16532 4312 16957
intro 16958
gen 16959
mp 2366 4312 16960
intro 16961
dne 16962
mp 16525 4312 16963
intro 16964
gen 16965
mp 2369 4312 16966
intro 16967
dne 16968
intro 16969
gen 16970
gen 16971
gen 16972
mp 2412 16524 16973
intro 16974
= 17 51
= 634 16618
imp 16977 89
all 16978
imp 16979 89
+ 16623 127
= 112 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16980 16986
imp 16987 89
= 7 16618
imp 16989 89
all 16990
imp 16991 89
+ 16623 5
= 112 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 7524
imp 16988 17001
s 10513
= 169 17003
imp 17004 89
all 17005
imp 17006 89
* 1 17003
+ 17008 17
= 127 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17007 17014
imp 17015 89
= 7 17003
imp 17017 89
all 17018
imp 17019 89
+ 17008 5
= 127 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
imp 17028 104
imp 17016 17029
all 17030
= 584 534
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 532 17036
imp 17037 89
= 584 689
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
imp 688 17043
imp 17044 89
imp 17045 104
imp 17038 17046
all 17047
all 17048
all 17049
spec 702 5 4312
spec 17050 1 17051
spec 700 0 17052
spec 17031 17 17053
spec 17002 51 17054
mp 1439 17055 4312
mp 254 17056 4312
intro 17057
mp 1439 4312 4312
intro 17059
intro 17060
mp 2346 4312 17061
intro 17062
dne 17063
mp 1439 17058 17064
intro 17065
mp 2345 4312 4312
intro 17067
intro 17068
mp 2346 4312 17069
intro 17070
dne 17071
mp 2345 17066 17072
intro 17073
mp 2347 4312 4312
intro 17075
intro 17076
mp 2349 4312 17077
intro 17078
dne 17079
mp 2347 17074 17080
intro 17081
mp 2349 4312 16951
intro 17083
dne 17084
mp 254 17082 17085
intro 17086
mp 2350 17087 4312
mp 16976 4312 17088
intro 17089
gen 17090
mp 2352 4312 17091
intro 17092
dne 17093
mp 14066 4312 17094
intro 17095
gen 17096
mp 2355 4312 17097
intro 17098
dne 17099
intro 17100
gen 17101
gen 17102
mp 2359 16975 17103
intro 17104
spec 988 1 4312
imp 3575 89
all 17107
imp 17108 89
imp 2727 89
all 17110
imp 5114 2192
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
spec 2201 17 4312
spec 17119 5 17120
imp 2816 2310
imp 17122 89
imp 17123 89
imp 1204 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
= 421 59
imp 17136 89
imp 2888 17137
imp 17138 89
imp 17139 89
imp 1075 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
spec 17133 59 4312
= 1012 1084
imp 17150 89
all 17151
imp 17152 89
+ 1089 274
= 17 17154
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 17153 17159
imp 17160 89
imp 17161 89
imp 1082 17162
imp 17163 89
imp 17164 89
imp 254 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
= 69 70
imp 17174 89
imp 2308 17175
imp 17176 89
imp 17177 89
imp 17173 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
spec 17146 5 4312
= 59 59
imp 17185 89
imp 2727 17186
imp 17187 89
imp 17188 89
imp 1547 17189
imp 17190 89
spec 17181 1 4312
mp 1547 4312 4312
mp 2727 4312 4312
mp 17185 17194 11646
intro 17195
mp 17188 17193 17196
intro 17197
mp 17191 17192 17198
intro 17199
mp 17183 17184 17200
intro 17201
mp 17148 17149 17202
intro 17203
mp 17135 4312 17204
intro 17205
gen 17206
mp 17111 17121 17207
intro 17208
dne 17209
mp 17109 4312 17210
intro 17211
gen 17212
mp 987 17106 17213
intro 17214
dne 17215
gen 17216
gen 17217
mp 2326 17105 17218
intro 17219
imp 2158 89
all 17221
imp 17222 89
= 231 18
imp 17223 17224
+ 2157 1
= 17226 51
imp 17227 89
all 17228
imp 17229 89
imp 17230 191
imp 17231 89
imp 17225 17232
imp 17233 89
imp 17234 89
all 17235
= 25 1002
imp 17237 89
all 17238
imp 17239 89
= 8 2157
imp 17240 17241
= 2160 17
imp 17243 89
all 17244
imp 17245 89
imp 17246 191
imp 17247 89
imp 17242 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
spec 998 8 4312
spec 17253 51 17254
imp 17111 89
imp 812 191
= 1881 274
imp 1040 1958
imp 17259 89
imp 17260 89
imp 17258 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 117 17275
imp 17276 89
imp 17257 17277
imp 17278 89
imp 17279 89
all 17280
spec 2151 1 4312
spec 2150 5 17282
imp 2308 89
all 17284
imp 17285 89
spec 17284 1 4312
= 7543 2157
imp 2156 17288
imp 2164 1571
imp 17290 89
imp 17289 17291
imp 17292 89
imp 17293 17280
imp 17294 89
spec 2725 5 4312
mp 17293 4312 4312
mp 17279 17297 4312
intro 17298
mp 17295 17296 17299
intro 17300
mp 2727 17287 17301
intro 17302
mp 17286 4312 17303
intro 17304
gen 17305
mp 17281 17283 17306
intro 17307
dne 17308
mp 17256 4312 17309
intro 17310
gen 17311
mp 17236 17255 17312
intro 17313
dne 17314
gen 17315
gen 17316
mp 2202 17220 17317
intro 17318
+ 5640 1
= 17320 17
imp 17321 89
all 17322
imp 17323 89
imp 17324 191
= 25 373
imp 17326 89
all 17327
imp 17328 89
= 1143 861
= 1012 2033
imp 17331 89
all 17332
imp 17333 89
+ 2038 274
= 17 17335
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 17334 17340
imp 17341 89
imp 17342 89
imp 2030 17343
imp 17344 89
imp 17345 89
imp 254 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 17354 1845
imp 17355 89
imp 17356 89
imp 17330 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17329 17371
imp 17372 89
imp 17325 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
all 17378
imp 2151 17379
all 17380
imp 319 191
= 25 0
imp 17383 89
all 17384
imp 17385 89
= 1143 0
= 1012 241
imp 17388 89
all 17389
imp 17390 89
+ 246 274
= 17 17392
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 17391 17397
imp 17398 89
imp 17399 89
imp 927 17400
imp 17401 89
imp 17402 89
imp 254 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 1845
imp 17412 89
imp 17413 89
imp 17387 17414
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
imp 17386 17428
imp 17429 89
imp 17382 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
all 17435
ind 2151
imp 235 1000
imp 216 89
all 17439
imp 17440 89
imp 17411 1118
imp 17442 89
imp 17443 89
imp 8251 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17441 17458
imp 17459 89
imp 17438 17460
imp 17461 89
spec 17433 0 4312
imp 235 17462
spec 1141 0 4312
spec 17464 1 17465
spec 4596 1 4597
spec 97 1 4312
mp 97 17467 17468
subst 191 0 1 4312 4700
mp 191 4312 17470
intro 17471
mp 4594 17469 17472
mp 235 17466 17473
mp 17462 17463 17474
intro 17475
mp 17435 4312 17476
intro 17477
imp 235 1341
imp 17411 1990
imp 17480 89
imp 17481 89
imp 8251 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17441 17496
imp 17497 89
imp 17479 17498
imp 17499 89
spec 17433 51 4312
subst 7320 1 0 4312 7357
spec 1422 0 4312
subst 17500 0 1 17502 17503
mp 17500 17501 17504
intro 17505
mp 17435 4312 17506
intro 17507
mp 192 17478 17508
intro 17509
dne 17510
gen 17511
mp 17436 17437 17512
spec 198 1 4312
mp 192 17514 4312
= 2083 112
imp 17516 89
all 17517
imp 17518 89
imp 17519 191
= 113 633
imp 17521 89
all 17522
imp 17523 89
= 1881 1048
imp 2117 1958
imp 17526 89
imp 17527 89
imp 17525 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17524 17542
imp 17543 89
imp 17520 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 16717 191
= 1143 591
imp 1906 1845
imp 17552 89
imp 17553 89
imp 17551 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 14051 17568
imp 17569 89
imp 17550 17570
imp 17571 89
imp 17572 89
all 17573
= 1012 17
imp 17575 89
all 17576
imp 17577 89
imp 17578 191
= 1143 762
imp 1613 1845
imp 17581 89
imp 17582 89
imp 17580 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 9376 17597
imp 17598 89
imp 17579 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
spec 17604 1 4312
= 1754 127
imp 17606 89
all 17607
imp 17608 89
imp 17609 191
= 128 635
imp 17611 89
all 17612
imp 17613 89
= 1577 1013
imp 1795 2543
imp 17616 89
imp 17617 89
imp 17615 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17614 17632
imp 17633 89
imp 17610 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
= 1012 373
imp 17640 89
all 17641
imp 17642 89
imp 17643 191
= 2022 762
imp 1613 2061
imp 17646 89
imp 17647 89
imp 17645 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 2905 17662
imp 17663 89
imp 17644 17664
imp 17665 89
imp 17666 89
all 17667
imp 13935 89
all 17669
imp 17670 89
spec 17671 6 4312
= 11255 274
imp 17673 89
all 17674
imp 17675 89
imp 17676 191
= 2248 861
imp 17678 89
all 17679
imp 17680 89
= 2253 1153
imp 11289 2914
imp 17683 89
imp 17684 89
imp 17682 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17681 17699
imp 17700 89
imp 17677 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17609 216
imp 1648 1802
imp 17708 89
imp 17709 89
imp 1795 17710
imp 17711 89
imp 17712 89
imp 17615 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17614 17727
imp 17728 89
imp 17707 17729
imp 17730 89
spec 17704 8 4312
= 11255 5
imp 17733 89
all 17734
imp 17735 89
= 18 0
imp 17736 17737
= 8 861
imp 17739 89
all 17740
imp 17741 89
= 1002 1153
* 59 2227
= 17744 17
imp 17745 89
imp 1109 17746
imp 17747 89
imp 17748 89
imp 1075 17749
imp 17750 89
imp 17751 89
imp 11289 17752
imp 17753 89
imp 17754 89
imp 17743 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17742 17769
imp 17770 89
imp 17738 17771
imp 17772 89
subst 9581 112 168 4312 9848
= 1012 112
imp 17775 89
all 17776
imp 17777 89
imp 17778 1571
= 113 274
imp 17780 89
all 17781
imp 17782 89
= 1881 762
imp 1613 1933
imp 17785 89
imp 17786 89
imp 17784 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17783 17801
imp 17802 89
imp 17779 17803
imp 17804 89
imp 15453 2655
imp 3364 2666
imp 17807 89
imp 17808 89
imp 15459 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 15458 17823
imp 17824 89
imp 17806 17825
imp 17826 89
= 3330 633
imp 17828 89
all 17829
imp 17830 89
imp 17831 191
= 1688 795
imp 3364 1731
imp 17834 89
imp 17835 89
imp 17833 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 14237 17850
imp 17851 89
imp 17832 17852
imp 17853 89
= 11255 633
imp 17855 89
all 17856
imp 17857 89
imp 17858 17383
= 634 861
imp 17860 89
all 17861
imp 17862 89
= 1688 1153
* 59 4846
= 17865 17
imp 17866 89
imp 1109 17867
imp 17868 89
imp 17869 89
imp 1724 17870
imp 17871 89
imp 17872 89
imp 11289 17873
imp 17874 89
imp 17875 89
imp 17864 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17863 17890
imp 17891 89
imp 17859 17892
imp 17893 89
imp 17854 17894
imp 17827 17895
= 1207 274
imp 17897 89
all 17898
imp 17899 89
imp 17900 1571
= 2248 591
imp 17902 89
all 17903
imp 17904 89
= 2253 1004
imp 1257 2281
imp 17907 89
imp 17908 89
imp 17906 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17905 17923
imp 17924 89
imp 17901 17925
imp 17926 89
= 1207 635
imp 17928 89
all 17929
imp 17930 89
imp 17931 191
= 5754 1004
imp 1257 8766
imp 17934 89
imp 17935 89
imp 17933 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 14291 17950
imp 17951 89
imp 17932 17952
imp 17953 89
= 11343 635
imp 17955 89
all 17956
imp 17957 89
imp 17958 216
= 1012 1048
imp 17960 89
all 17961
imp 17962 89
= 5754 1621
imp 5779 1802
imp 17965 89
imp 17966 89
imp 11373 17967
imp 17968 89
imp 17969 89
imp 17964 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17963 17984
imp 17985 89
imp 17959 17986
imp 17987 89
imp 17954 17988
imp 17927 17989
all 17990
imp 8469 1571
= 1881 1145
imp 3849 1933
imp 17994 89
imp 17995 89
imp 17993 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 4757 18010
imp 18011 89
imp 17992 18012
imp 18013 89
= 3804 373
imp 18015 89
all 18016
imp 18017 89
imp 18018 191
= 2022 1145
imp 3849 2061
imp 18021 89
imp 18022 89
imp 18020 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 5046 18037
imp 18038 89
imp 18019 18039
imp 18040 89
+ 6281 1
= 18042 373
imp 18043 89
all 18044
imp 18045 89
imp 18046 216
= 2022 1586
imp 12575 2120
imp 18049 89
imp 18050 89
imp 18048 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 8464 18065
imp 18066 89
imp 18047 18067
imp 18068 89
imp 18041 18069
imp 18014 18070
all 18071
all 18072
spec 2146 127 4312
spec 18073 17 18074
spec 17991 5 18075
spec 17896 1 18076
mp 17805 18077 4312
mp 17666 18078 4312
subst 17773 168 112 17774 18079
mp 17731 17732 18080
intro 18081
mp 17706 4312 18082
intro 18083
gen 18084
mp 17668 17672 18085
intro 18086
dne 18087
mp 17639 4312 18088
intro 18089
gen 18090
mp 17574 17605 18091
intro 18092
dne 18093
mp 17549 4312 18094
intro 18095
gen 18096
mp 196 17515 18097
intro 18098
dne 18099
mp 17378 4312 18100
intro 18101
+ 278 1
= 18103 5
imp 18104 89
all 18105
imp 18106 89
imp 18107 1341
= 8 168
imp 18109 89
all 18110
imp 18111 89
= 1002 635
= 1012 6283
imp 18114 89
all 18115
imp 18116 89
+ 6288 274
= 17 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18117 18123
imp 18124 89
imp 18125 89
imp 8258 18126
imp 18127 89
imp 18128 89
imp 254 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 18137 1990
imp 18138 89
imp 18139 89
imp 18113 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18112 18154
imp 18155 89
imp 18108 18156
imp 18157 89
spec 17376 51 4312
= 17320 5
imp 18160 89
all 18161
imp 18162 89
imp 18163 1341
= 8 373
imp 18165 89
all 18166
imp 18167 89
= 1002 861
imp 17354 1990
imp 18170 89
imp 18171 89
imp 18169 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18168 18186
imp 18187 89
imp 18164 18188
imp 18189 89
spec 1422 6 4312
subst 18190 0 1 17502 18191
mp 18158 18159 18192
intro 18193
mp 17378 4312 18194
intro 18195
mp 192 18102 18196
intro 18197
dne 18198
gen 18199
intro 18200
gen 18201
mp 17381 17513 18202
mp 2152 17319 18203
intro 18204
imp 5209 89
= 17 112
imp 18207 89
imp 7524 89
imp 18209 5590
imp 707 18210
spec 210 17 4312
spec 18211 112 18212
mp 1880 18213 11542
subst 4629 17 112 4312 4631
mp 5209 4312 18215
intro 18216
mp 18208 18214 18217
imp 1758 17737
imp 1724 17749
imp 18220 89
imp 18221 89
imp 1795 18222
imp 18223 89
imp 18224 89
imp 1760 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 639 18239
imp 18240 89
imp 18219 18241
imp 18242 89
imp 1682 1571
imp 1613 5594
imp 18245 89
imp 18246 89
imp 1689 18247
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
imp 1687 18261
imp 18262 89
imp 18244 18263
imp 18264 89
+ 633 5
= 18266 274
imp 3334 3785
imp 3364 14873
imp 18269 89
imp 18270 89
imp 3340 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 3339 18285
imp 18286 89
imp 18268 18287
imp 18288 89
= 3330 635
imp 18290 89
all 18291
imp 18292 89
imp 18293 191
= 1012 584
imp 18295 89
all 18296
imp 18297 89
= 5754 795
imp 3364 8766
imp 18300 89
imp 18301 89
imp 18299 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18298 18316
imp 18317 89
imp 18294 18318
imp 18319 89
= 113 0
imp 11259 18321
* 59 12886
= 18323 17
imp 18324 89
imp 1109 18325
imp 18326 89
imp 18327 89
imp 5779 18328
imp 18329 89
imp 18330 89
imp 11289 18331
imp 18332 89
imp 18333 89
imp 11265 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 11264 18348
imp 18349 89
imp 18322 18350
imp 18351 89
imp 18320 18352
imp 18289 18353
imp 18267 18354
+ 635 17
= 18356 584
= 1207 861
imp 18358 89
all 18359
imp 18360 89
imp 18361 191
= 3330 591
imp 18363 89
all 18364
imp 18365 89
= 3486 1004
imp 1257 8862
imp 18368 89
imp 18369 89
imp 18367 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18366 18384
imp 18385 89
imp 18362 18386
imp 18387 89
= 11343 861
imp 18389 89
all 18390
imp 18391 89
imp 18392 216
= 3330 1048
imp 18394 89
all 18395
imp 18396 89
= 3486 1621
imp 3523 1802
imp 18399 89
imp 18400 89
imp 11373 18401
imp 18402 89
imp 18403 89
imp 18398 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18397 18418
imp 18419 89
imp 18393 18420
imp 18421 89
imp 18388 18422
imp 9603 18423
imp 18357 18424
all 18425
= 15817 591
= 3804 1048
imp 18428 89
all 18429
imp 18430 89
imp 18431 191
= 1207 762
imp 18433 89
all 18434
imp 18435 89
= 8301 1145
imp 3849 8415
imp 18438 89
imp 18439 89
imp 18437 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 18436 18454
imp 18455 89
imp 18432 18456
imp 18457 89
= 18042 1048
imp 18459 89
all 18460
imp 18461 89
imp 18462 216
= 1207 1013
imp 18464 89
all 18465
imp 18466 89
= 8301 1586
imp 8337 1802
imp 18469 89
imp 18470 89
imp 12575 18471
imp 18472 89
imp 18473 89
imp 18468 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18467 18488
imp 18489 89
imp 18463 18490
imp 18491 89
imp 18458 18492
imp 15548 18493
imp 18427 18494
all 18495
all 18496
= 1565 762
= 3943 127
imp 18499 89
all 18500
imp 18501 89
imp 18502 1571
= 1577 1266
imp 3991 1657
imp 18505 89
imp 18506 89
imp 18504 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 4209 18521
imp 18522 89
imp 18503 18523
imp 18524 89
= 3943 633
imp 18526 89
all 18527
imp 18528 89
imp 18529 191
= 634 795
imp 18531 89
all 18532
imp 18533 89
= 1688 1266
imp 3991 1731
imp 18536 89
imp 18537 89
imp 18535 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18534 18552
imp 18553 89
imp 18530 18554
imp 18555 89
= 12164 633
imp 18557 89
all 18558
imp 18559 89
imp 18560 216
= 634 1153
imp 18562 89
all 18563
imp 18564 89
= 1688 1267
imp 12199 1805
imp 18567 89
imp 18568 89
imp 18566 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18565 18583
imp 18584 89
imp 18561 18585
imp 18586 89
imp 18556 18587
imp 18525 18588
imp 18498 18589
all 18590
all 18591
all 18592
spec 1833 127 4312
spec 18593 112 18594
spec 18497 1 18595
spec 18426 17 18596
spec 18355 5 18597
mp 2018 18598 4312
mp 11206 18599 4312
mp 18265 18600 4312
mp 18243 4312 18601
intro 18602
gen 18603
mp 2020 18218 18604
intro 18605
dne 18606
mp 2141 4312 18607
intro 18608
= 1 18
= 13 51
= 737 112
imp 18612 89
all 18613
imp 18614 89
imp 18615 1341
= 113 112
imp 18617 89
all 18618
imp 18619 89
= 1881 584
imp 1930 1398
imp 18622 89
imp 18623 89
imp 1180 18624
imp 18625 89
imp 18626 89
imp 18621 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18620 18641
imp 18642 89
imp 18616 18643
imp 18644 89
imp 18615 1571
imp 1180 1933
imp 18647 89
imp 18648 89
imp 18621 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18620 18663
imp 18664 89
imp 18646 18665
imp 18666 89
= 634 127
imp 18668 89
all 18669
imp 18670 89
imp 18671 2655
imp 4628 89
all 18673
imp 18674 89
= 1577 591
imp 1906 2666
imp 18677 89
imp 18678 89
imp 18676 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18675 18693
imp 18694 89
imp 18672 18695
imp 18696 89
imp 18671 191
imp 1906 2543
imp 18699 89
imp 18700 89
imp 18676 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18675 18715
imp 18716 89
imp 18698 18717
imp 18718 89
imp 18719 7316
imp 18697 18720
imp 4604 1571
= 2248 274
imp 18723 89
all 18724
imp 18725 89
= 2253 762
imp 1613 2281
imp 18728 89
imp 18729 89
imp 18727 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 18726 18744
imp 18745 89
imp 18722 18746
imp 18747 89
imp 4604 191
imp 1613 2914
imp 18750 89
imp 18751 89
imp 18727 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18726 18766
imp 18767 89
imp 18749 18768
imp 18769 89
imp 18770 104
imp 18748 18771
all 18772
imp 8982 1571
= 113 584
imp 18775 89
all 18776
imp 18777 89
= 1881 795
imp 3364 1933
imp 18780 89
imp 18781 89
imp 18779 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 18778 18796
imp 18797 89
imp 18774 18798
imp 18799 89
imp 8982 191
imp 3364 1958
imp 18802 89
imp 18803 89
imp 18779 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18778 18818
imp 18819 89
imp 18801 18820
imp 18821 89
imp 18822 104
imp 18800 18823
all 18824
all 18825
spec 1984 17 4312
spec 18826 17 18827
spec 18773 5 18828
spec 18721 51 18829
subst 2687 112 17 4312 4312
mp 18667 18830 18831
spec 2011 17 4312
mp 18645 18832 18833
subst 13906 5 51 18834 13945
= 231 51
imp 1752 191
imp 1682 18837
spec 13938 168 13939
spec 18838 1 18839
subst 9581 112 17 4312 9848
spec 92 168 4312
subst 5585 17 112 18841 18842
mp 2016 18840 18843
mp 2082 18844 4312
subst 7320 1 0 18845 7357
add0 51
law 18847
subst 18836 0 1 18846 18848
subst 18611 51 5 18835 18849
refl 8
law 18851
subst 18610 8 51 18850 18852
imp 5585 1341
imp 1724 1398
imp 18855 89
imp 18856 89
imp 1368 18857
imp 18858 89
imp 18859 89
imp 5591 18860
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 5590 18874
imp 18875 89
imp 18854 18876
imp 18877 89
= 373 193
subst 18879 17 112 18841 11441
spec 2011 168 4312
subst 18878 168 373 18880 18881
subst 11228 51 8 18853 18882
mp 2141 4312 18883
intro 18884
mp 18206 18609 18885
intro 18886
dne 18887
mp 2141 4312 18888
intro 18889
= 13 0
= 2 0
= 113 373
imp 18893 89
all 18894
imp 18895 89
imp 707 5753
imp 1570 18897
spec 6198 17 6201
spec 18898 168 18899
mp 1875 18900 4312
spec 102 17 4312
mp 18896 18901 18902
mp 2016 18840 18903
mp 2082 18904 4312
subst 7320 1 0 18905 7357
add0 0
law 18907
subst 18892 0 1 18906 18908
subst 18891 0 5 13946 18909
subst 18610 8 0 18910 18852
imp 11408 1000
imp 1795 1118
imp 18913 89
imp 18914 89
imp 11414 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 11413 18929
imp 18930 89
imp 18912 18931
imp 18932 89
imp 11408 18933
spec 1141 373 4312
spec 18934 168 18935
mp 2087 18936 13995
subst 11228 0 8 18911 18937
mp 2141 4312 18938
intro 18939
mp 11537 18890 18940
intro 18941
dne 18942
intro 18943
intro 18944
gen 18945
gen 18946
gen 18947
gen 18948
mp 2147 18205 18949
intro 18950
= 169 17
imp 18952 89
all 18953
imp 18954 89
imp 18955 1341
= 25 17
imp 18957 89
all 18958
imp 18959 89
= 1143 274
imp 1204 1398
imp 18962 89
imp 18963 89
imp 1040 18964
imp 18965 89
imp 18966 89
imp 18961 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18960 18981
imp 18982 89
imp 18956 18983
imp 18984 89
* 52 51
= 18986 1
= 7583 5
= 9150 17
= 1393 5
imp 18990 18645
imp 1451 18991
imp 1547 18992
imp 1547 18993
imp 18989 18994
= 8225 112
imp 18671 1341
imp 1648 1398
imp 18998 89
imp 18999 89
imp 1906 19000
imp 19001 89
imp 19002 89
imp 18676 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 18675 19017
imp 19018 89
imp 18997 19019
imp 19020 89
imp 1394 19021
imp 1451 19022
imp 2226 19023
imp 17173 19024
imp 18996 19025
all 19026
= 2958 127
imp 4604 1341
imp 2278 1398
imp 19030 89
imp 19031 89
imp 1613 19032
imp 19033 89
imp 19034 89
imp 18727 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 18726 19049
imp 19050 89
imp 19029 19051
imp 19052 89
imp 1394 19053
imp 1451 19054
imp 1075 19055
imp 1368 19056
imp 19028 19057
all 19058
all 19059
= 3330 584
imp 19061 89
all 19062
imp 19063 89
imp 19064 1341
= 1219 795
imp 1294 1398
imp 19067 89
imp 19068 89
imp 3364 19069
imp 19070 89
imp 19071 89
imp 19066 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 6628 19086
imp 19087 89
imp 19065 19088
imp 19089 89
imp 1394 19090
imp 1109 19091
imp 1204 19092
imp 1040 19093
imp 18961 19094
all 19095
all 19096
all 19097
= 1207 591
imp 19099 89
all 19100
imp 19101 89
imp 19102 1212
= 2756 591
imp 19104 89
all 19105
imp 19106 89
= 2761 1004
imp 2786 1300
imp 19109 89
imp 19110 89
imp 1257 19111
imp 19112 89
imp 19113 89
imp 19108 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19107 19128
imp 19129 89
imp 19103 19130
imp 19131 89
imp 1206 19132
imp 1109 19133
imp 1930 19134
imp 1180 19135
imp 18621 19136
all 19137
all 19138
all 19139
all 19140
imp 15411 1212
imp 3849 1303
imp 19143 89
imp 19144 89
imp 15417 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 15416 19159
imp 19160 89
imp 19142 19161
imp 19162 89
imp 1206 19163
imp 1109 19164
imp 1204 19165
imp 1906 19166
imp 17551 19167
all 19168
all 19169
all 19170
all 19171
all 19172
spec 1335 5 4312
spec 19173 5 19174
spec 19141 51 19175
spec 19098 0 19176
spec 19060 1 19177
spec 19027 1 19178
spec 18995 51 19179
add0 5
law 19181
mp 18988 19180 19182
mp 952 19183 4312
mp 952 19184 4312
mp 938 19185 4312
* 9937 51
= 19187 1
= 19187 52
refl 18986
law 19190
subst 19189 52 1 10375 19191
subst 19188 52 1 10375 19192
mp 18987 19186 19193
mp 18985 4312 19194
intro 19195
gen 19196
mp 987 17106 19197
intro 19198
dne 19199
gen 19200
mp 2012 18951 19201
intro 19202
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 19207 19208
* 591 193
= 19210 19207
= 591 584
imp 19211 19212
* 762 193
= 19214 221
= 762 5
imp 19215 19216
all 19217
spec 229 584 4312
spec 19218 274 19219
spec 19213 1 19220
= 9989 6211
* 591 421
= 19223 1
* 274 69
* 69 274
* 421 584
= 19227 1
* 584 421
= 1 19229
= 19229 1
= 19229 6211
refl 19225
law 19233
subst 19232 69 7552 9890 19234
subst 19231 11705 11691 11862 19235
subst 19230 19225 11691 19236 19234
= 19227 6212
refl 19226
law 19239
subst 19238 69 7552 9890 19240
subst 19228 11950 11691 11996 19241
subst 19228 11691 19225 19237 19242
= 1 19227
imp 3947 12169
imp 4015 12205
imp 19246 89
imp 19247 89
imp 3991 19248
imp 19249 89
imp 19250 89
imp 3955 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 3953 19265
imp 19266 89
imp 19245 19267
imp 19268 89
imp 4095 12235
imp 4163 12271
imp 19271 89
imp 19272 89
imp 4139 19273
imp 19274 89
imp 19275 89
imp 4103 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 4101 19290
imp 19291 89
imp 19270 19292
imp 19293 89
* 328 584
= 19295 127
imp 11554 19296
imp 12994 19297
imp 13187 19298
imp 13163 19299
imp 19294 19300
imp 5259 12338
imp 5291 12385
imp 19303 89
imp 19304 89
imp 4271 19305
imp 19306 89
imp 19307 89
imp 5267 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 5265 19322
imp 19323 89
imp 19302 19324
imp 19325 89
= 12439 274
imp 11089 19327
imp 1294 19328
imp 13244 19329
imp 13220 19330
imp 19326 19331
all 19332
imp 9650 12452
imp 9682 12525
imp 19335 89
imp 19336 89
imp 5378 19337
imp 19338 89
imp 19339 89
imp 9658 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 9656 19354
imp 19355 89
imp 19334 19356
imp 19357 89
imp 2786 12576
imp 3849 19359
imp 13278 19360
imp 19358 19361
all 19362
all 19363
imp 13289 12588
imp 13322 12661
imp 19366 89
imp 19367 89
imp 9769 19368
imp 19369 89
imp 19370 89
imp 13298 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 13296 19385
imp 19386 89
imp 19365 19387
imp 19388 89
imp 4015 12686
imp 3991 19390
imp 3955 19391
imp 19389 19392
all 19393
all 19394
all 19395
spec 13463 274 13540
spec 19396 127 19397
spec 19364 112 19398
spec 19333 17 19399
spec 19301 5 19400
mp 19269 19401 4312
mp 13112 19402 4312
mp 12994 19403 4312
mp 1906 19404 4312
mp 1075 19405 4312
subst 19244 19226 112 19406 19240
subst 5210 19226 19225 19243 19407
subst 13673 112 19225 19408 13550
subst 9894 9884 9852 13674 9892
= 19223 9989
* 584 69
refl 19412
law 19413
subst 19411 69 7552 9890 19414
subst 19224 9976 9852 10026 19415
subst 19224 9852 9884 19410 19416
subst 19224 9884 19225 19409 19417
subst 19222 69 193 4312 19418
mp 19209 19221 19419
mp 19206 4312 19420
intro 19421
gen 19422
mp 11569 11650 19423
intro 19424
dne 19425
mp 19205 4312 19426
intro 19427
gen 19428
mp 5173 5174 19429
intro 19430
dne 19431
mp 19204 4312 19432
intro 19433
gen 19434
mp 11556 11557 19435
intro 19436
dne 19437
mp 5209 4312 19438
intro 19439
gen 19440
mp 11556 11557 19441
intro 19442
dne 19443
mp 37 4312 19444
intro 19445
gen 19446
mp 1879 11542 19447
intro 19448
dne 19449
mp 104 4312 19450
intro 19451
spec 13908 1 13940
mp 1875 19453 4312
mp 1979 19454 4312
subst 7320 1 0 19455 7357
subst 7316 0 1 19456 13943
mp 104 4312 19457
intro 19458
mp 11537 19452 19459
intro 19460
dne 19461
intro 19462
intro 19463
gen 19464
gen 19465
gen 19466
gen 19467
mp 1985 19203 19468
intro 19469
mp 1842 4312 4312
intro 19471
intro 19472
mp 1865 4312 19473
intro 19474
dne 19475
mp 1841 19476 4312
intro 19477
intro 19478
gen 19479
gen 19480
gen 19481
mp 1871 19470 19482
intro 19483
imp 1478 235
all 19485
imp 1836 19486
all 19487
imp 1451 235
all 19489
ind 1836
spec 1453 1 4312
mp 1451 19492 4312
subst 7320 1 51 19493 7357
spec 314 0 4312
subst 235 51 1 19494 19495
intro 19496
gen 19497
mp 19490 19491 19498
imp 5553 2452
imp 19500 89
imp 19501 89
imp 254 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
= 5 378
imp 19511 89
imp 1109 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19510 19517
spec 1522 5 4312
spec 19518 1 19519
mp 1478 19520 4312
subst 13906 5 1513 4312 13945
= 231 373
imp 19523 89
all 19524
imp 19525 89
= 231 633
imp 19527 89
all 19528
imp 19529 89
= 231 640
imp 19531 89
all 19532
imp 19533 89
imp 235 19534
imp 19530 19535
spec 326 168 4312
spec 19536 1 19537
mp 19526 19538 8949
imp 1109 235
spec 19540 1 4312
mp 1512 19541 4312
mp 235 19539 19542
subst 235 1513 5 19522 19543
intro 19544
mp 1514 4312 4312
intro 19546
intro 19547
mp 1516 4312 19548
intro 19549
dne 19550
mp 1514 19545 19551
intro 19552
mp 1512 4312 4312
intro 19554
intro 19555
mp 1516 4312 19556
intro 19557
dne 19558
mp 1512 19553 19559
intro 19560
mp 1517 19561 4312
mp 319 4312 19562
intro 19563
gen 19564
mp 1519 19521 19565
intro 19566
dne 19567
intro 19568
gen 19569
intro 19570
gen 19571
mp 19488 19499 19572
mp 1837 19484 19573
intro 19574
imp 11259 17737
imp 5779 17749
imp 19577 89
imp 19578 89
imp 11289 19579
imp 19580 89
imp 19581 89
imp 11265 19582
imp 19583 89
imp 19584 89
all 19585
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
imp 11264 19596
imp 19597 89
imp 19576 19598
imp 19599 89
imp 18392 7515
* 59 2739
= 19602 17
imp 19603 89
imp 1109 19604
imp 19605 89
imp 19606 89
imp 3523 19607
imp 19608 89
imp 19609 89
imp 11373 19610
imp 19611 89
imp 19612 89
imp 18398 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 18397 19627
imp 19628 89
imp 19601 19629
imp 19630 89
imp 18462 8251
* 59 2734
= 19633 17
imp 19634 89
imp 1109 19635
imp 19636 89
imp 19637 89
imp 8337 19638
imp 19639 89
imp 19640 89
imp 12575 19641
imp 19642 89
imp 19643 89
imp 18468 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 18467 19658
imp 19659 89
imp 19632 19660
imp 19661 89
* 635 1
* 1083 19663
* 19664 1002
= 19665 11685
s 11682
+ 19667 1
= 19668 6283
imp 19669 89
all 19670
imp 19671 89
+ 6288 11682
= 17 19673
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19672 19678
imp 19679 89
imp 19680 89
imp 8258 19681
imp 19682 89
imp 19683 89
imp 254 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
s 11683
+ 19693 1
= 19694 2033
imp 19695 89
all 19696
imp 19697 89
+ 2038 11683
= 17 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 19698 19704
imp 19705 89
imp 19706 89
imp 2030 19707
imp 19708 89
imp 19709 89
imp 254 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
+ 861 635
= 19719 1048
+ 1048 861
= 19721 1013
imp 2030 6342
imp 19723 89
imp 19724 89
imp 254 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
* 11685 1
* 19734 1796
= 19735 11682
= 1796 0
imp 12168 19737
* 59 6099
= 19739 17
imp 19740 89
imp 1109 19741
imp 19742 89
imp 19743 89
imp 6934 19744
imp 19745 89
imp 19746 89
imp 12199 19747
imp 19748 89
imp 19749 89
imp 12175 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 12174 19764
imp 19765 89
imp 19738 19766
imp 19767 89
imp 19736 19768
imp 19733 19769
imp 12134 19770
imp 12161 19771
imp 19722 19772
+ 1013 1048
= 19774 1153
= 737 1699
imp 19776 89
all 19777
imp 19778 89
+ 1704 112
= 17 19780
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 19779 19785
imp 19786 89
imp 19787 89
imp 1696 19788
imp 19789 89
imp 19790 89
imp 254 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
= 17744 11683
= 2227 0
imp 12234 19801
* 59 6724
= 19803 17
imp 19804 89
imp 1109 19805
imp 19806 89
imp 19807 89
imp 7036 19808
imp 19809 89
imp 19810 89
imp 12265 19811
imp 19812 89
imp 19813 89
imp 12241 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
all 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
imp 12240 19828
imp 19829 89
imp 19802 19830
imp 19831 89
imp 19800 19832
imp 19799 19833
imp 5779 19834
imp 12324 19835
imp 19775 19836
all 19837
+ 1153 1013
= 19839 1621
= 737 1770
imp 19841 89
all 19842
imp 19843 89
+ 1775 112
= 17 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19844 19850
imp 19851 89
imp 19852 89
imp 1767 19853
imp 19854 89
imp 19855 89
imp 254 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
= 2739 0
imp 12337 19865
* 59 6757
= 19867 17
imp 19868 89
imp 1109 19869
imp 19870 89
imp 19871 89
imp 7142 19872
imp 19873 89
imp 19874 89
imp 12379 19875
imp 19876 89
imp 19877 89
imp 12344 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
all 19890
imp 19891 89
imp 12343 19892
imp 19893 89
imp 19866 19894
imp 19895 89
imp 19603 19896
imp 19864 19897
imp 3523 19898
imp 11373 19899
imp 19840 19900
all 19901
all 19902
= 2734 0
imp 12451 19904
* 59 8735
= 19906 17
imp 19907 89
imp 1109 19908
imp 19909 89
imp 19910 89
imp 12519 19911
imp 19912 89
imp 19913 89
imp 12495 19914
imp 19915 89
imp 19916 89
imp 12459 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 12457 19931
imp 19932 89
imp 19905 19933
imp 19934 89
imp 19634 19935
imp 1109 19936
imp 8337 19937
imp 12575 19938
imp 18468 19939
all 19940
all 19941
all 19942
imp 12587 1212
imp 12655 1300
imp 19945 89
imp 19946 89
imp 12631 19947
imp 19948 89
imp 19949 89
imp 12595 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 12593 19964
imp 19965 89
imp 19944 19966
imp 19967 89
imp 1206 19968
imp 1109 19969
imp 6934 19970
imp 12199 19971
imp 12175 19972
all 19973
all 19974
all 19975
all 19976
= 1143 1230
= 12694 584
imp 19979 89
all 19980
imp 19981 89
imp 19982 1212
= 1214 3488
imp 19984 89
all 19985
imp 19986 89
= 1219 4244
imp 12742 1303
imp 19989 89
imp 19990 89
imp 19988 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 19987 20005
imp 20006 89
imp 19983 20007
imp 20008 89
imp 1206 20009
imp 1109 20010
imp 1204 20011
imp 12265 20012
imp 19978 20013
all 20014
all 20015
all 20016
all 20017
all 20018
spec 1335 1048 4312
spec 20019 861 20020
spec 19977 1002 20021
spec 19943 635 20022
spec 19903 11685 20023
spec 19838 1083 20024
spec 19773 19663 20025
= 19721 1
+ 861 274
s 20028
+ 1048 584
s 20030
= 20031 193
refl 20029
law 20033
subst 20032 20028 591 4312 20034
+ 51 3677
+ 51 20036
= 1 20031
= 20031 1
+ 20036 51
+ 51 4334
+ 20041 51
= 20042 1
+ 3677 51
+ 51 20044
+ 4334 51
+ 51 20046
= 20047 231
= 20046 1
+ 274 9932
+ 584 231
+ 51 1214
= 20051 20052
+ 591 8
+ 5 2756
= 20054 20055
all 20056
spec 34 274 4312
spec 20057 51 20058
spec 20053 584 20059
+ 274 3060
+ 584 3062
= 20062 1214
refl 20061
law 20064
subst 20063 3060 9932 9962 20065
+ 584 2756
= 4340 20067
+ 6639 1
= 20069 20054
all 20070
spec 23 274 4312
spec 20071 584 20072
spec 20068 51 20073
subst 20049 20061 20050 20066 20074
subst 20049 20050 20036 20060 20075
refl 20045
law 20077
subst 20048 20044 20036 20076 20078
+ 20041 1
+ 51 4340
= 20080 20081
spec 12958 3677 12959
spec 20082 51 20083
subst 20043 20045 20037 20079 20084
s 20036
= 1 20042
+ 20036 0
s 20088
+ 20041 0
s 20090
= 20091 193
add0 20036
law 20093
refl 20089
law 20095
subst 20092 20088 20036 20094 20096
addS 20036 0
law 20098
subst 20043 20089 20086 20097 20099
refl 20040
law 20101
subst 20087 20040 20086 20100 20102
= 20030 1
+ 9932 274
+ 9934 584
= 20106 1
+ 51 2227
+ 51 2739
= 20109 231
spec 9960 274 9961
refl 20108
law 20112
subst 20110 2227 3677 20111 20113
+ 9934 1
+ 51 2756
= 20115 20116
spec 12958 584 12959
spec 20117 274 20118
subst 20107 20108 20036 20114 20119
= 20030 6558
= 1048 1
= 1 3062
= 3062 1
= 11919 193
add0 584
law 20126
refl 6565
law 20128
subst 20125 6564 584 20127 20129
addS 584 0
law 20131
subst 20124 6565 861 20130 20132
refl 3060
law 20134
subst 20123 3060 861 20133 20135
subst 20122 3060 9932 9962 20136
refl 20028
law 20138
subst 20121 861 9932 20137 20139
subst 20104 20105 20036 20120 20140
subst 20032 20028 20036 20141 20034
subst 20039 20086 20040 20103 20142
subst 20039 20040 20037 20085 20143
subst 20038 20029 20037 20144 20034
+ 9932 5144
+ 9934 9932
= 20147 1
+ 584 5144
+ 51 20149
+ 591 9932
+ 51 20151
= 20152 231
= 20151 1
+ 591 231
= 20155 20116
+ 762 8
+ 5 3949
= 20157 20158
all 20159
spec 34 584 4312
spec 20160 51 20161
spec 20156 274 20162
subst 20154 20108 20036 20114 20163
refl 20150
law 20165
subst 20153 20149 20036 20164 20166
spec 20117 5144 20118
subst 20148 20150 20037 20167 20168
+ 9932 635
+ 9934 861
= 20171 20115
refl 20170
law 20173
subst 20172 635 5144 6586 20174
+ 1 861
= 19721 20176
refl 19719
law 20178
subst 20177 861 9932 20137 20179
subst 20027 20170 20146 20175 20180
subst 20027 20146 20037 20169 20181
subst 20027 20037 20029 20145 20182
subst 20027 20029 1048 20035 20183
mp 19720 20026 20184
mp 12134 20185 13105
* 1621 112
s 20187
+ 20188 1
= 20189 1699
imp 20190 89
all 20191
imp 20192 89
+ 1704 20187
= 17 20194
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
imp 20193 20199
imp 20200 89
imp 20201 89
imp 1696 20202
imp 20203 89
imp 20204 89
imp 254 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
imp 11608 20213
spec 984 584 4312
spec 20214 5 20215
mp 1930 20216 4312
mp 19718 20186 20217
spec 11117 1 11118
mp 11554 20219 4312
mp 19692 20218 20220
* 11685 1083
* 20222 1796
= 20223 1
* 5 19663
* 20225 127
* 861 20226
* 1083 1
* 20228 112
* 635 20229
+ 20227 20230
* 17 1083
* 20232 274
* 1048 20233
* 11686 127
* 861 20235
+ 20234 20236
= 20237 1
+ 16087 9563
* 1048 112
+ 20240 9565
* 193 112
= 20241 20242
= 1 762
= 1 20030
subst 20245 20028 591 4312 20139
refl 591
law 20247
subst 20244 591 20028 20246 20248
= 20241 1
+ 10403 6309
+ 17 20251
+ 17 20252
* 20029 17
* 20031 112
= 1 20255
= 20255 1
* 20037 17
+ 51 20041
* 20259 112
= 20260 1
* 20036 17
+ 7551 20262
* 20041 112
+ 10513 20264
= 20265 1
+ 17 20262
+ 112 20264
= 20268 113
= 20264 1
* 3677 17
+ 7551 20271
* 4334 112
+ 10513 20273
= 20274 1
+ 17 20271
+ 112 20273
= 20277 113
= 20273 1
+ 10511 6168
+ 10514 6179
= 20281 1
+ 10403 6168
+ 10457 6179
+ 10457 1
= 20284 20285
refl 20283
law 20287
subst 20286 6168 6309 9992 20288
+ 1 6179
= 20281 20290
refl 20280
law 20292
subst 20291 10511 10403 10520 20293
subst 20282 20283 20251 20289 20294
* 4334 1
+ 6211 9989
= 20296 20297
spec 11873 584 11874
spec 20298 17 20299
subst 20279 20280 20251 20295 20300
refl 20276
law 20302
subst 20278 20271 20251 20301 20303
+ 1 20273
= 20274 20305
refl 20272
law 20307
subst 20306 7551 17 10526 20308
subst 20275 20276 20252 20304 20309
* 20041 1
+ 55 20296
= 20311 20312
spec 7563 3677 7564
spec 20313 17 20314
subst 20270 20272 20252 20310 20315
refl 20267
law 20317
subst 20269 20262 20252 20316 20318
+ 1 20264
= 20265 20320
refl 20263
law 20322
subst 20321 7551 17 10526 20323
subst 20266 20267 20253 20319 20324
* 20259 1
+ 55 20311
= 20326 20327
spec 7563 20036 7564
spec 20328 17 20329
subst 20261 20263 20253 20325 20330
= 20255 2401
refl 20254
law 20333
subst 20332 20029 20037 20144 20334
subst 20257 20258 20253 20331 20335
subst 20256 20254 20253 20336 20334
+ 17 6309
+ 20338 10455
+ 112 13561
+ 20340 10458
= 20341 1
+ 6309 10455
+ 17 20343
+ 13561 10458
+ 112 20345
= 20346 113
= 20345 1
+ 6309 10403
+ 17 20349
+ 13561 10457
+ 112 20351
= 20352 113
+ 13561 1
+ 1 13561
= 20354 20355
spec 15 6309 4312
spec 20356 10403 20357
refl 20350
law 20359
subst 20353 20349 20251 20358 20360
+ 13561 113
+ 112 20354
= 20362 20363
* 127 762
+ 20365 8
+ 20365 1
+ 5 20367
= 20366 20368
all 20369
spec 34 6309 4312
spec 20370 17 20371
spec 20364 10403 20372
subst 20348 20350 20252 20361 20373
refl 20344
law 20375
subst 20347 20343 20252 20374 20376
+ 20340 1
= 20378 20363
+ 10497 1
+ 127 8
= 20380 20381
all 20382
spec 23 17 4312
spec 20383 6309 20384
spec 20379 10455 20385
subst 20342 20344 20253 20377 20386
+ 20338 9563
+ 20340 9565
= 20389 20378
refl 20388
law 20391
subst 20390 9563 10455 10541 20392
+ 1 9565
= 20241 20394
= 20240 1
* 9932 17
* 9934 112
= 20398 1
+ 7551 6168
+ 10513 6179
= 20401 1
+ 17 6168
+ 112 6179
= 20404 113
refl 20403
law 20406
subst 20405 6168 6309 9992 20407
= 20401 20290
refl 20400
law 20410
subst 20409 7551 17 10526 20411
subst 20402 20403 20338 20408 20412
spec 10039 17 10040
subst 20399 20400 20338 20413 20414
= 20240 2401
refl 16087
law 20417
subst 20416 861 9932 20137 20418
subst 20396 20397 20338 20415 20419
refl 20239
law 20421
subst 20395 16087 20338 20420 20422
subst 20250 20388 20339 20393 20423
subst 20250 20339 20253 20387 20424
subst 20250 20253 20254 20337 20425
subst 20243 20028 591 20249 20426
* 1048 1
+ 20428 20236
= 20429 20241
= 1 20233
= 3465 591
imp 3808 1212
imp 3849 19111
imp 20434 89
imp 20435 89
imp 3814 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 3813 20450
imp 20451 89
imp 20433 20452
imp 20453 89
= 3460 762
= 10427 112
imp 19733 20456
imp 1906 20457
imp 12994 20458
imp 20455 20459
imp 19269 20460
= 6881 795
= 2658 127
imp 19799 20463
imp 2278 20464
imp 13187 20465
imp 20462 20466
imp 19294 20467
all 20468
= 6876 1004
imp 19864 14700
imp 1294 20471
imp 1257 20472
imp 20470 20473
imp 19326 20474
all 20475
all 20476
imp 1109 1296
imp 2786 20478
imp 3849 20479
imp 3814 20480
imp 19358 20481
all 20482
all 20483
all 20484
imp 13289 1212
imp 13322 1300
imp 20487 89
imp 20488 89
imp 9769 20489
imp 20490 89
imp 20491 89
imp 13298 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 13296 20506
imp 20507 89
imp 20486 20508
imp 20509 89
imp 4015 1553
imp 3991 20511
imp 3955 20512
imp 20510 20513
all 20514
all 20515
all 20516
all 20517
= 13361 584
imp 20519 89
all 20520
imp 20521 89
imp 20522 1212
= 1214 1258
imp 20524 89
all 20525
imp 20526 89
= 1219 3956
imp 13407 1303
imp 20529 89
imp 20530 89
imp 20528 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20527 20545
imp 20546 89
imp 20523 20547
imp 20548 89
= 1143 1229
imp 4139 1554
imp 20550 20551
imp 20549 20552
all 20553
all 20554
all 20555
all 20556
all 20557
spec 1563 591 4312
spec 20558 584 20559
spec 20518 127 20560
spec 20485 635 20561
spec 20477 17 20562
spec 20469 5 20563
spec 20461 19663 20564
mp 20454 20565 4312
= 3460 1
subst 20245 20028 20036 20141 20139
= 3460 2756
refl 3465
law 20570
subst 20569 635 5144 6586 20571
subst 20567 20149 20036 20164 20572
subst 20567 20036 20028 20568 20573
subst 20567 20028 591 4312 20574
mp 20432 20566 20575
mp 1906 20576 4312
mp 1930 20577 4312
mp 19692 20578 20220
refl 20226
law 20580
subst 20431 20226 17 20579 20581
* 861 1
+ 20240 20583
= 20584 20241
= 1 20235
= 20028 591
imp 18431 3785
imp 8337 14704
imp 20589 89
imp 20590 89
imp 3849 20591
imp 20592 89
imp 20593 89
imp 18437 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 18436 20608
imp 20609 89
imp 20588 20610
imp 20611 89
= 3943 1013
imp 20613 89
all 20614
imp 20615 89
imp 20616 1212
= 3804 795
imp 20618 89
all 20619
imp 20620 89
= 6898 1266
imp 6934 1300
imp 20623 89
imp 20624 89
imp 3991 20625
imp 20626 89
imp 20627 89
imp 20622 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
all 20640
imp 20641 89
imp 20621 20642
imp 20643 89
imp 20617 20644
imp 20645 89
= 20030 762
* 19734 127
= 20648 112
imp 11089 20649
imp 12134 20650
imp 12994 20651
imp 20647 20652
imp 20646 20653
= 4091 1153
imp 20655 89
all 20656
imp 20657 89
imp 20658 12169
= 3943 1004
imp 20660 89
all 20661
imp 20662 89
= 7000 1229
imp 7036 12205
imp 20665 89
imp 20666 89
imp 4139 20667
imp 20668 89
imp 20669 89
imp 20664 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20663 20684
imp 20685 89
imp 20659 20686
imp 20687 89
+ 1013 591
= 20689 795
= 1649 127
imp 11608 20691
imp 5779 20692
imp 13187 20693
imp 20690 20694
imp 20688 20695
all 20696
= 4225 1621
imp 20698 89
all 20699
imp 20700 89
imp 20701 12235
= 4091 1145
imp 20703 89
all 20704
imp 20705 89
= 7106 1258
imp 7142 12271
imp 20708 89
imp 20709 89
imp 4271 20710
imp 20711 89
imp 20712 89
imp 20707 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20706 20727
imp 20728 89
imp 20702 20729
imp 20730 89
+ 1153 762
= 20732 1004
imp 13074 2659
imp 3523 20734
imp 1257 20735
imp 20733 20736
imp 20731 20737
all 20738
all 20739
= 5332 1586
imp 20741 89
all 20742
imp 20743 89
imp 20744 12338
= 4225 1266
imp 20746 89
all 20747
imp 20748 89
= 12458 1221
imp 12519 12385
imp 20751 89
imp 20752 89
imp 5378 20753
imp 20754 89
imp 20755 89
imp 20750 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20749 20770
imp 20771 89
imp 20745 20772
imp 20773 89
imp 1109 14700
imp 8337 20775
imp 3849 20776
imp 18437 20777
imp 20774 20778
all 20779
all 20780
all 20781
= 9723 1267
imp 20783 89
all 20784
imp 20785 89
imp 20786 1212
= 5332 1229
imp 20788 89
all 20789
imp 20790 89
= 12594 3815
imp 9769 19947
imp 20793 89
imp 20794 89
imp 20792 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20791 20809
imp 20810 89
imp 20787 20811
imp 20812 89
imp 6934 1553
imp 3991 20814
imp 20622 20815
imp 20813 20816
all 20817
all 20818
all 20819
all 20820
spec 20558 861 20559
spec 20821 112 20822
spec 20782 274 20823
spec 20740 17 20824
spec 20697 1083 20825
spec 20654 1 20826
mp 20612 20827 4312
mp 20587 20828 4312
mp 1906 20829 4312
mp 19718 20830 20217
mp 11554 20831 4312
refl 20229
law 20833
subst 20586 20229 17 20832 20834
subst 20585 17 20229 20835 20422
subst 20430 17 20226 20582 20836
subst 20238 20239 11685 20427 20837
* 1 2464
* 5 869
* 1 20840
* 274 584
* 112 20842
* 5 20843
* 1 20844
* 5 10457
* 1 20846
* 5 127
* 1 20848
* 127 274
* 5 20850
* 1 20851
* 127 20842
* 5 20853
* 1 20854
* 5 16121
* 1 20856
+ 20855 20857
+ 20852 20858
+ 20849 20859
+ 20847 20860
+ 20845 20861
+ 20841 20862
+ 20839 20863
= 1 20237
+ 20845 20847
+ 20841 20866
+ 20839 20867
+ 20860 20868
* 17 20842
* 5 20870
* 584 591
* 274 20872
* 17 20873
* 5 20874
+ 20875 11694
+ 20871 20876
+ 11691 20877
* 5 15930
* 17 16121
* 5 20880
* 127 20872
* 17 20882
* 5 20883
* 127 591
* 17 20885
* 5 20886
+ 20884 20887
+ 20881 20888
+ 20879 20889
+ 20878 20890
= 20891 1
+ 20847 20859
+ 20845 20893
+ 20841 20894
+ 20839 20895
+ 20849 20896
+ 20887 20877
+ 20884 20898
+ 20881 20899
+ 20879 20900
+ 11691 20901
= 20902 1
+ 20849 20895
+ 20839 20904
+ 11691 20900
+ 20879 20906
+ 20879 1
= 20907 20908
= 20906 1
+ 20849 20894
+ 20841 20911
+ 11691 20899
+ 20881 20913
+ 20881 1
= 20914 20915
= 20913 1
+ 20849 20893
+ 20845 20918
+ 11691 20898
+ 20884 20920
+ 20884 1
= 20921 20922
+ 20887 1
+ 11691 20924
+ 11691 1
+ 20887 20926
= 20925 20927
+ 11713 8
+ 5 11715
= 20929 20930
all 20931
spec 34 20849 4312
spec 20932 20847 20933
spec 20928 20859 20934
refl 20919
law 20936
subst 20923 20918 20861 20935 20937
+ 11691 20922
+ 20884 20926
= 20939 20940
spec 20932 20845 20933
spec 20941 20893 20942
subst 20917 20919 20862 20938 20943
refl 20912
law 20945
subst 20916 20911 20862 20944 20946
+ 11691 20915
+ 20881 20926
= 20948 20949
spec 20932 20841 20933
spec 20950 20894 20951
subst 20910 20912 20863 20947 20952
refl 20905
law 20954
subst 20909 20904 20863 20953 20955
+ 11691 20908
+ 20879 20926
= 20957 20958
spec 20932 20839 20933
spec 20959 20895 20960
subst 20903 20905 20864 20956 20961
+ 20859 20868
+ 20849 20963
+ 20877 20890
+ 11691 20965
= 20966 20926
= 20965 1
+ 20847 20858
+ 20845 20969
+ 20841 20970
+ 20839 20971
+ 20852 20972
+ 20887 20876
+ 20884 20974
+ 20881 20975
+ 20879 20976
+ 20871 20977
= 20978 1
+ 20852 20971
+ 20839 20980
+ 20871 20976
+ 20879 20982
= 20983 20908
= 20982 1
+ 20852 20970
+ 20841 20986
+ 20871 20975
+ 20881 20988
= 20989 20915
= 20988 1
+ 20852 20969
+ 20845 20992
+ 20871 20974
+ 20884 20994
= 20995 20922
+ 20871 20924
+ 20871 1
+ 20887 20998
= 20997 20999
* 112 20872
* 17 21001
+ 21002 8
+ 21002 1
+ 5 21004
= 21003 21005
all 21006
spec 34 20852 4312
spec 21007 20847 21008
spec 21000 20858 21009
refl 20993
law 21011
subst 20996 20992 20893 21010 21012
+ 20871 20922
+ 20884 20998
= 21014 21015
spec 21007 20845 21008
spec 21016 20969 21017
subst 20991 20993 20894 21013 21018
refl 20987
law 21020
subst 20990 20986 20894 21019 21021
+ 20871 20915
+ 20881 20998
= 21023 21024
spec 21007 20841 21008
spec 21025 20970 21026
subst 20985 20987 20895 21022 21027
refl 20981
law 21029
subst 20984 20980 20895 21028 21030
+ 20871 20908
+ 20879 20998
= 21032 21033
spec 21007 20839 21008
spec 21034 20971 21035
subst 20979 20981 20896 21031 21036
+ 20858 20868
+ 20852 21038
+ 20876 20890
+ 20871 21040
= 21041 20998
= 21040 1
+ 20847 20857
+ 20845 21044
+ 20841 21045
+ 20839 21046
+ 20855 21047
+ 20887 11694
+ 20884 21049
+ 20881 21050
+ 20879 21051
+ 20875 21052
= 21053 1
+ 20855 21046
+ 20839 21055
+ 20875 21051
+ 20879 21057
= 21058 20908
= 21057 1
+ 20855 21045
+ 20841 21061
+ 20875 21050
+ 20881 21063
= 21064 20915
= 21063 1
+ 20855 21044
+ 20845 21067
+ 20875 21049
+ 20884 21069
= 21070 20922
+ 20875 20924
+ 20875 1
+ 20887 21073
= 21072 21074
* 591 762
* 584 21076
* 112 21077
* 17 21078
+ 21079 8
+ 21079 1
+ 5 21081
= 21080 21082
all 21083
spec 34 20855 4312
spec 21084 20847 21085
spec 21075 20857 21086
refl 21068
law 21088
subst 21071 21067 20969 21087 21089
+ 20875 20922
+ 20884 21073
= 21091 21092
spec 21084 20845 21085
spec 21093 21044 21094
subst 21066 21068 20970 21090 21095
refl 21062
law 21097
subst 21065 21061 20970 21096 21098
+ 20875 20915
+ 20881 21073
= 21100 21101
spec 21084 20841 21085
spec 21102 21045 21103
subst 21060 21062 20971 21099 21104
refl 21056
law 21106
subst 21059 21055 20971 21105 21107
+ 20875 20908
+ 20879 21073
= 21109 21110
spec 21084 20839 21085
spec 21111 21046 21112
subst 21054 21056 20972 21108 21113
+ 20857 20868
+ 20855 21115
+ 11694 20890
+ 20875 21117
= 21118 21073
= 21117 1
+ 20857 20867
+ 20839 21121
+ 11694 20889
+ 20879 21123
= 21124 20908
= 21123 1
+ 20857 20866
+ 20841 21127
+ 11694 20888
+ 20881 21129
= 21130 20915
= 21129 1
+ 20857 20847
+ 20845 21133
+ 11694 20887
+ 20884 21135
= 21136 20922
+ 11694 1
+ 1 11694
= 21138 21139
spec 15 20857 4312
spec 21140 20847 21141
refl 21134
law 21143
subst 21137 21133 21044 21142 21144
+ 11694 20922
+ 20884 21138
= 21146 21147
* 112 11701
* 17 21149
+ 21150 8
+ 21150 1
+ 5 21152
= 21151 21153
all 21154
spec 34 20857 4312
spec 21155 20845 21156
spec 21148 20847 21157
subst 21132 21134 21045 21145 21158
refl 21128
law 21160
subst 21131 21127 21045 21159 21161
+ 11694 20915
+ 20881 21138
= 21163 21164
spec 21155 20841 21156
spec 21165 20866 21166
subst 21126 21128 21046 21162 21167
refl 21122
law 21169
subst 21125 21121 21046 21168 21170
+ 11694 20908
+ 20879 21138
= 21172 21173
spec 21155 20839 21156
spec 21174 20867 21175
subst 21120 21122 21047 21171 21176
refl 21116
law 21178
subst 21119 21115 21047 21177 21179
+ 20876 1
+ 20875 21138
= 21181 21182
+ 21079 5
+ 21184 1
= 21185 21080
all 21186
spec 23 20855 4312
spec 21187 20857 21188
spec 21183 20868 21189
subst 21043 21116 21048 21180 21190
subst 21043 21048 20972 21114 21191
refl 21039
law 21193
subst 21042 21038 20972 21192 21194
+ 20877 1
+ 20871 21181
= 21196 21197
+ 21002 5
+ 21199 1
= 21200 21003
all 21201
spec 23 20852 4312
spec 21202 20858 21203
spec 21198 20868 21204
subst 20968 21039 20973 21195 21205
subst 20968 20973 20896 21037 21206
refl 20964
law 21208
subst 20967 20963 20896 21207 21209
+ 20878 1
+ 11691 21196
= 21211 21212
+ 11713 5
+ 21214 1
= 21215 20929
all 21216
spec 23 20849 4312
spec 21217 20859 21218
spec 21213 20868 21219
subst 20892 20964 20897 21210 21220
subst 20892 20897 20864 20962 21221
+ 20860 20230
+ 20878 20236
= 21224 21211
= 20236 1
+ 20839 20847
* 5144 21227
+ 20879 20887
* 9932 21229
= 21230 1
+ 20841 20845
+ 21227 21232
+ 20881 20884
+ 21229 21234
= 21235 1
+ 20847 21232
+ 20839 21237
+ 20887 21234
+ 20879 21239
= 21240 20908
= 21239 1
+ 20847 20845
+ 20841 21243
+ 20887 20884
+ 20881 21245
= 21246 20915
+ 1 20887
= 20924 21248
spec 15 20847 4312
spec 21249 20845 21250
refl 21244
law 21252
subst 21247 21243 20866 21251 21253
+ 20887 20915
+ 20881 20924
= 21255 21256
* 274 762
* 112 21258
* 17 21259
+ 21260 8
+ 21260 1
+ 5 21262
= 21261 21263
all 21264
spec 34 20847 4312
spec 21265 20841 21266
spec 21257 20845 21267
subst 21242 21244 20867 21254 21268
refl 21238
law 21270
subst 21241 21237 20867 21269 21271
+ 21229 1
+ 20879 20924
= 21273 21274
* 17 869
+ 21276 5
+ 21277 1
+ 21276 8
= 21278 21279
all 21280
spec 23 20839 4312
spec 21281 20847 21282
spec 21275 21232 21283
subst 21236 21238 20868 21272 21284
* 51 21227
* 274 21227
+ 21286 21287
* 51 21229
* 584 21229
+ 21289 21290
= 21291 1
+ 21227 21287
+ 21229 21290
= 21294 21273
= 21290 1
* 274 20839
* 274 20847
+ 21297 21298
* 584 20879
* 584 20887
+ 21300 21301
= 21302 1
+ 20841 21298
+ 20881 21301
= 21305 20915
= 21301 1
* 274 20846
* 1 21308
* 584 20886
* 5 21310
= 21311 59
= 21310 1
* 274 10457
* 5 21314
* 584 20885
* 17 21316
= 21317 70
= 21316 1
* 869 584
* 16121 1
* 127 6211
= 21321 21322
* 6199 1
* 274 59
= 21324 21325
all 21326
spec 86 112 4312
spec 21327 274 21328
spec 21323 584 21329
* 15860 584
* 15878 591
= 21332 9886
spec 6213 112 6214
refl 21331
law 21335
subst 21333 15860 869 21334 21336
= 1 21332
* 15878 1
* 584 9922
= 21339 21340
spec 11747 112 11748
spec 21341 584 21342
subst 21338 21331 21314 21343 21336
subst 21319 21331 21320 21337 21344
subst 21319 21320 20843 21330 21345
refl 21315
law 21347
subst 21318 21314 20843 21346 21348
* 275 10457
spec 11760 10457 11761
* 6199 10457
* 6168 20885
* 1 20885
= 21353 21354
refl 21352
law 21356
subst 21355 6199 275 6215 21357
= 1 21353
spec 11773 10457 11774
subst 21359 21352 21308 21360 21357
subst 21313 21352 21350 21358 21361
subst 21313 21350 21315 21351 21362
subst 21313 21315 20844 21349 21363
refl 21309
law 21365
subst 21312 21308 20844 21364 21366
* 10367 20846
* 2327 1
* 5 6211
= 21369 21370
spec 85 274 10424
spec 21371 20846 21372
* 10470 20846
* 10002 20886
* 1 20886
= 21375 21376
refl 21374
law 21378
subst 21377 10470 10367 10474 21379
= 1 21375
* 10002 1
* 584 59
= 21382 21383
spec 11747 1 11748
spec 21384 20846 21385
subst 21381 21374 21298 21386 21379
subst 21307 21374 21368 21380 21387
subst 21307 21368 21309 21373 21388
subst 21307 21309 20845 21367 21389
refl 21304
law 21391
subst 21306 21298 20845 21390 21392
+ 1 21301
= 21302 21394
= 21300 1
* 274 2464
* 1 21397
* 584 15930
* 5 21399
= 21400 59
= 21399 1
* 5 15860
* 17 15878
= 21404 70
refl 21403
law 21406
subst 21405 15860 869 21334 21407
* 275 112
spec 11760 112 11761
* 6199 112
* 6168 127
= 21412 11497
refl 21411
law 21414
subst 21413 6199 275 6215 21415
= 1 21412
spec 11773 112 11774
subst 21417 21411 21397 21418 21415
subst 21402 21411 21409 21416 21419
subst 21402 21409 21403 21410 21420
subst 21402 21403 20840 21408 21421
refl 21398
law 21423
subst 21401 21397 20840 21422 21424
* 10367 2464
spec 21371 2464 21372
* 10470 2464
* 10002 15930
* 1 15930
= 21429 21430
refl 21428
law 21432
subst 21431 10470 10367 10474 21433
= 1 21429
spec 21384 2464 21385
subst 21435 21428 21297 21436 21433
subst 21396 21428 21426 21434 21437
subst 21396 21426 21398 21427 21438
subst 21396 21398 20841 21425 21439
refl 21299
law 21441
subst 21395 21297 20841 21440 21442
subst 21303 21304 21232 21393 21443
* 584 20908
+ 21300 6211
= 21445 21446
spec 11906 20839 11907
spec 21447 20847 21448
subst 21296 21299 21232 21444 21449
refl 21293
law 21451
subst 21295 21287 21232 21450 21452
+ 1 21290
= 21291 21454
= 21289 1
* 51 20839
* 51 20847
+ 21457 21458
* 51 20879
* 51 20887
+ 21460 21461
= 21462 1
+ 20839 21458
+ 20879 21461
= 21465 20908
spec 56 20847 4312
refl 21464
law 21468
subst 21466 21458 20847 21467 21469
+ 1 21461
= 21462 21471
spec 56 20839 4312
refl 21459
law 21474
subst 21472 21457 20839 21473 21475
subst 21463 21464 21227 21470 21476
* 51 20908
+ 21460 55
= 21478 21479
* 51 8
+ 240 55
= 21481 21482
all 21483
spec 74 51 4312
spec 21484 20839 21485
spec 21480 20847 21486
subst 21456 21459 21227 21477 21487
refl 21288
law 21489
subst 21455 21286 21227 21488 21490
subst 21292 21293 21233 21453 21491
spec 10533 21227 10534
subst 21231 21288 21233 21492 21493
subst 21231 21233 20868 21285 21494
* 5144 20229
* 9932 20235
= 21497 10531
= 20235 1
* 1 2327
+ 64 21500
* 21501 112
* 11945 127
= 21503 1
* 64 112
* 21500 112
+ 21505 21506
* 7552 127
* 11718 127
+ 21508 21509
= 21510 1
+ 20839 21506
+ 20879 21509
= 21513 20908
= 21509 1
* 2327 112
* 1 21516
* 9858 127
* 5 21518
= 21519 59
= 21518 1
* 5 10514
* 591 127
* 17 21523
= 21524 70
spec 9990 112 9991
refl 21522
law 21527
subst 21525 10514 10457 21526 21528
spec 9999 112 10000
subst 21521 21522 20846 21529 21530
refl 21517
law 21532
subst 21520 21516 20846 21531 21533
* 11718 1
* 5 9997
= 21535 21536
spec 85 2327 10424
spec 21537 112 21538
subst 21515 21517 20847 21534 21539
refl 21512
law 21541
subst 21514 21506 20847 21540 21542
+ 1 21509
= 21510 21544
* 7552 1
* 5 70
= 21546 21547
spec 85 5 10424
spec 21548 112 21549
refl 21507
law 21551
subst 21545 21505 20839 21550 21552
subst 21511 21512 21227 21543 21553
* 11945 1
+ 21546 21535
= 21555 21556
+ 9868 5
* 21558 1
+ 9874 59
= 21559 21560
all 21561
spec 80 64 4312
spec 21562 21500 21563
spec 21557 112 21564
subst 21504 21507 21227 21554 21565
= 20235 11497
= 11686 1
* 9856 1
= 12017 1
+ 59 21369
= 12022 1
+ 64 21369
+ 7552 1
= 12026 21574
= 12021 1
* 5 6212
= 12030 1
* 64 584
spec 21548 584 21549
= 12035 9886
= 70 7529
spec 66 5 4312
spec 21582 1 21583
refl 2658
law 21585
subst 21581 59 64 21584 21586
= 1 12035
spec 9880 1 9881
spec 84 584 21589
subst 21588 2658 21577 21590 21586
subst 21578 2658 21579 21587 21591
subst 21578 21579 21500 21580 21592
= 12046 70
spec 9990 1 9991
refl 21370
law 21596
subst 21594 6211 6212 21595 21597
spec 9999 1 10000
subst 21576 21370 21577 21598 21599
subst 21576 21577 21500 21593 21600
refl 21573
law 21602
subst 21575 21369 21500 21601 21603
+ 1 12021
= 12022 21605
refl 21571
law 21607
subst 21606 59 64 21584 21608
subst 21572 21573 21501 21604 21609
* 9859 1
+ 70 9997
= 21611 21612
* 135 1
+ 328 59
= 21614 21615
all 21616
spec 80 5 4312
spec 21617 2327 21618
spec 21613 1 21619
subst 21570 21571 21501 21610 21620
= 11686 64
= 11685 1
= 11685 7529
refl 1083
law 21625
subst 21624 861 9932 20137 21626
subst 21623 10071 9856 10090 21627
refl 20228
law 21629
subst 21622 1083 9856 21628 21630
subst 21568 21569 21501 21621 21631
subst 21567 20228 21501 21632 20834
subst 21499 21502 21227 21566 21633
refl 21496
law 21635
subst 21498 20229 21227 21634 21636
* 1 20235
= 20236 21638
refl 20230
law 21640
subst 21639 635 5144 6586 21641
subst 21226 21496 21228 21637 21642
subst 21226 21228 20868 21495 21643
refl 21223
law 21645
subst 21225 20230 20868 21644 21646
+ 1 20236
= 20237 21648
= 20234 1
+ 20849 20852
* 9932 21651
+ 11691 20871
* 9934 21653
= 21654 1
+ 21651 20858
+ 21653 1
+ 11691 20998
= 21657 21658
spec 21217 20852 21218
spec 21659 20858 21660
* 51 21651
* 584 21651
+ 21662 21663
* 51 21653
* 591 21653
+ 21665 21666
= 21667 1
+ 21651 21663
+ 21653 21666
= 21670 21657
= 21666 1
+ 20857 20855
spec 21140 20855 21141
* 584 20849
* 584 20852
+ 21675 21676
* 591 11691
* 591 20871
+ 21678 21679
= 21680 1
+ 20857 21676
+ 11694 21679
= 21683 21138
= 21679 1
* 584 20851
* 1 21686
* 591 20870
* 5 21688
= 21689 59
= 21688 1
* 584 20850
* 5 21692
* 591 20842
* 17 21694
= 21695 70
= 21694 1
* 584 274
* 127 21698
* 591 584
* 274 21700
= 21701 10470
spec 9990 274 9991
refl 21699
law 21704
subst 21702 21698 20842 21703 21705
* 16121 274
* 11692 1
* 274 9989
= 21708 21709
all 21384
spec 86 127 4312
spec 21711 584 21712
spec 21710 274 21713
* 15878 274
* 11967 584
= 21716 6212
spec 9990 127 9991
refl 21715
law 21719
subst 21717 15878 16121 21718 21720
= 1 21716
* 11967 1
* 591 10470
= 21723 21724
spec 10019 127 10020
spec 21725 274 21726
subst 21722 21715 21692 21727 21720
subst 21697 21715 21707 21721 21728
subst 21697 21707 21699 21714 21729
subst 21697 21699 20853 21706 21730
refl 21693
law 21732
subst 21696 21692 20853 21731 21733
* 2327 20850
spec 9999 20850 10000
* 10002 20850
* 10004 20842
* 1 20842
= 21738 21739
refl 21737
law 21741
subst 21740 10002 2327 10007 21742
= 1 21738
spec 10014 20850 10021
subst 21744 21737 21686 21745 21742
subst 21691 21737 21735 21743 21746
subst 21691 21735 21693 21736 21747
subst 21691 21693 20854 21734 21748
refl 21687
law 21750
subst 21690 21686 20854 21749 21751
* 6212 20851
* 830 1
* 5 9989
= 21754 21755
spec 85 584 10424
spec 21756 20851 21757
* 6211 20851
* 11743 20870
* 1 20870
= 21760 21761
refl 21759
law 21763
subst 21762 6211 6212 21595 21764
= 1 21760
spec 10019 1 10020
spec 11746 20851 21767
subst 21766 21759 21676 21768 21764
subst 21685 21759 21753 21765 21769
subst 21685 21753 21687 21758 21770
subst 21685 21687 20855 21752 21771
refl 21682
law 21773
subst 21684 21676 20855 21772 21774
+ 1 21679
= 21680 21776
= 21678 1
* 584 20848
* 1 21779
* 591 10403
* 5 21781
= 21782 59
= 21781 1
* 5 15878
= 11968 70
refl 21785
law 21787
subst 21786 15878 16121 21718 21788
* 2327 127
spec 9999 127 10000
* 10002 127
* 10004 274
= 21793 10367
refl 21792
law 21795
subst 21794 10002 2327 10007 21796
= 1 21793
spec 10014 127 10021
subst 21798 21792 21779 21799 21796
subst 21784 21792 21790 21797 21800
subst 21784 21790 21785 21791 21801
subst 21784 21785 20856 21789 21802
refl 21780
law 21804
subst 21783 21779 20856 21803 21805
* 6212 20848
spec 21756 20848 21757
* 6211 20848
* 11743 10403
= 21810 10404
refl 21809
law 21812
subst 21811 6211 6212 21595 21813
= 1 21810
spec 11746 20848 21767
subst 21815 21809 21675 21816 21813
subst 21778 21809 21807 21814 21817
subst 21778 21807 21780 21808 21818
subst 21778 21780 20857 21806 21819
refl 21677
law 21821
subst 21777 21675 20857 21820 21822
subst 21681 21682 21673 21775 21823
* 591 20926
+ 21678 9989
= 21825 21826
* 762 8
+ 10015 11790
= 21828 21829
all 21830
spec 74 584 4312
spec 21831 20849 21832
spec 21827 20852 21833
subst 21672 21677 21673 21824 21834
subst 21672 21673 20858 21674 21835
refl 21669
law 21837
subst 21671 21663 20858 21836 21838
+ 1 21666
= 21667 21840
= 21665 1
* 51 20849
* 51 20852
+ 21843 21844
* 51 11691
* 51 20871
+ 21846 21847
= 21848 1
+ 20849 21844
+ 11691 21847
= 21851 20926
spec 56 20852 4312
refl 21850
law 21854
subst 21852 21844 20852 21853 21855
+ 1 21847
= 21848 21857
spec 56 20849 4312
refl 21845
law 21860
subst 21858 21843 20849 21859 21861
subst 21849 21850 21651 21856 21862
* 51 20926
+ 21846 55
= 21864 21865
spec 21484 20849 21485
spec 21866 20852 21867
subst 21842 21845 21651 21863 21868
refl 21664
law 21870
subst 21841 21662 21651 21869 21871
subst 21668 21669 21656 21839 21872
spec 10039 21651 10040
subst 21655 21664 21656 21873 21874
subst 21655 21656 20860 21661 21875
* 9932 20226
* 9934 20233
= 21878 10037
= 20233 1
* 1 275
+ 64 21881
* 21882 127
* 9853 274
= 21884 1
* 64 127
* 21881 127
+ 21886 21887
* 9852 274
+ 11950 21889
= 21890 1
+ 20849 21887
+ 11691 21889
= 21893 20926
= 21889 1
* 275 127
* 1 21896
* 6309 274
* 5 21898
= 21899 59
= 21898 1
* 274 127
* 5 21902
* 17 21698
= 21904 70
spec 6213 127 6214
refl 21903
law 21907
subst 21905 21902 20850 21906 21908
spec 11760 127 11761
subst 21901 21903 20851 21909 21910
refl 21897
law 21912
subst 21900 21896 20851 21911 21913
* 9852 1
* 5 11758
= 21915 21916
spec 85 275 10424
spec 21917 127 21918
subst 21895 21897 20852 21914 21919
refl 21892
law 21921
subst 21894 21887 20852 21920 21922
+ 1 21889
= 21890 21924
spec 21548 127 21549
refl 21888
law 21927
subst 21925 21886 20849 21926 21928
subst 21891 21892 21651 21923 21929
* 9853 1
+ 21546 21915
= 21931 21932
spec 21562 21881 21563
spec 21933 127 21934
subst 21885 21888 21651 21930 21935
= 20233 10367
= 20232 1
* 5 10368
= 9857 1
* 5 10367
+ 59 21941
= 9863 1
+ 64 21941
= 9867 21574
= 9862 1
* 64 274
spec 21548 274 21549
= 9884 6212
refl 1649
law 21950
subst 21949 59 64 21584 21951
= 1 9884
spec 84 274 21589
subst 21953 1649 21941 21954 21951
subst 21946 1649 21947 21952 21955
subst 21946 21947 21881 21948 21956
refl 21944
law 21958
subst 21945 21941 21881 21957 21959
+ 1 9862
= 9863 21961
refl 21942
law 21963
subst 21962 59 64 21584 21964
subst 21943 21944 21882 21960 21965
spec 9953 1 9954
spec 72 10367 21967
subst 21940 21942 21882 21966 21968
= 20232 70
= 1083 1
* 5144 1
= 10071 1
+ 55 10470
= 10074 1
+ 1 10470
= 10077 8
refl 21976
law 21978
subst 21977 10470 10367 10474 21979
+ 1 10002
= 10074 21981
spec 56 1 4312
refl 21974
law 21984
subst 21982 55 1 21983 21985
subst 21975 21976 10368 21980 21986
spec 10533 1 10534
subst 21973 21974 10368 21987 21988
= 1083 64
refl 19663
law 21991
subst 21990 635 5144 6586 21992
subst 21971 21972 10368 21989 21993
refl 20225
law 21995
subst 21970 19663 10368 21994 21996
subst 21938 21939 21882 21969 21997
subst 21937 20225 21882 21998 20581
subst 21880 21883 21651 21936 21999
refl 21877
law 22001
subst 21879 20226 21651 22000 22002
* 1 20233
= 20234 22004
refl 20227
law 22006
subst 22005 861 9932 20137 22007
subst 21650 21877 21652 22003 22008
subst 21650 21652 20860 21876 22009
refl 20231
law 22011
subst 21649 20227 20860 22010 22012
subst 20238 21223 20869 21647 22013
subst 20238 20869 20864 21222 22014
subst 20865 20231 20864 22015 22012
* 5 20842
* 1 22017
+ 22018 21500
+ 21881 22019
+ 64 22020
* 22021 4947
* 17 20872
* 5 22023
+ 22024 11718
+ 9852 22025
+ 7552 22026
* 22027 3682
= 22028 1
+ 20839 20849
+ 22030 20895
+ 20879 11691
+ 22032 20900
= 22033 1
+ 22032 1
= 22035 20958
spec 21281 20849 21282
spec 22036 20895 22037
subst 22034 20905 20864 20956 22038
* 64 4947
* 22020 4947
+ 22040 22041
* 7552 3682
* 22026 3682
+ 22043 22044
= 22045 1
+ 22030 22041
+ 22032 22044
= 22048 22035
= 22044 1
+ 20841 20852
+ 22051 20970
+ 20881 20871
+ 22053 20975
= 22054 1
+ 22053 1
= 22056 21024
* 112 11692
* 17 22058
+ 22059 5
+ 22060 1
+ 22059 8
= 22061 22062
all 22063
spec 23 20841 4312
spec 22064 20852 22065
spec 22057 20970 22066
subst 22055 20987 20895 21022 22067
* 21881 4947
* 22019 4947
+ 22069 22070
* 9852 3682
* 22025 3682
+ 22072 22073
= 22074 1
+ 22051 22070
+ 22053 22073
= 22077 22056
= 22073 1
+ 20845 20855
+ 22080 21044
+ 20884 20875
+ 22082 21049
= 22083 1
+ 22082 1
= 22085 21092
* 274 21076
* 112 22087
* 17 22088
+ 22089 5
+ 22090 1
+ 22089 8
= 22091 22092
all 22093
spec 23 20845 4312
spec 22094 20855 22095
spec 22086 21044 22096
subst 22084 21068 20970 21090 22097
* 22018 4947
* 21500 4947
+ 22099 22100
* 22024 3682
* 11718 3682
+ 22102 22103
= 22104 1
+ 22080 22100
+ 22082 22103
= 22107 22085
= 22103 1
* 21500 127
+ 21506 22110
+ 21509 11951
= 22112 1
+ 20847 22110
+ 20887 11951
= 22115 20924
= 11951 1
* 1 21790
= 11962 59
= 11961 1
subst 22120 21785 20856 21789 21791
refl 22118
law 22122
subst 22119 21790 20856 22121 22123
spec 21537 127 21538
subst 22117 22118 20857 22124 22125
refl 22114
law 22127
subst 22116 22110 20857 22126 22128
+ 1 11951
= 22112 22130
refl 22111
law 22132
subst 22131 21506 20847 21540 22133
subst 22113 22114 21044 22129 22134
* 11718 128
+ 21509 21535
= 22136 22137
* 11721 8
* 11721 5
+ 22140 11985
= 22139 22141
all 22142
spec 74 21500 4312
spec 22143 112 22144
spec 22138 127 22145
subst 22109 22111 21044 22135 22146
refl 22106
law 22148
subst 22108 22100 21044 22147 22149
+ 1 22103
= 22104 22151
= 22102 1
* 22018 112
* 22018 127
+ 22154 22155
* 22024 127
* 22024 274
+ 22157 22158
= 22159 1
+ 20845 22155
+ 20884 22158
= 22162 20922
= 22158 1
* 22017 127
* 1 22165
* 22023 274
* 5 22167
= 22168 59
= 22167 1
* 20842 127
* 5 22171
* 20872 274
* 17 22173
= 22174 70
= 22173 1
* 274 16121
* 584 11692
= 22178 1
* 20850 584
* 20842 1
* 274 6211
= 22181 22182
spec 21711 274 21712
spec 22183 584 22184
* 21902 584
* 21698 591
= 22187 9886
refl 22186
law 22189
subst 22188 21902 20850 21906 22190
= 1 22187
* 21698 1
* 584 10470
= 22193 22194
spec 11747 127 11748
spec 22195 584 22196
subst 22192 22186 22177 22197 22190
subst 22179 22186 22180 22191 22198
subst 22179 22180 20853 22185 22199
* 274 15878
* 584 11967
= 22202 6211
refl 22201
law 22204
subst 22203 15878 16121 21718 22205
* 20872 1
* 584 9989
= 22207 22208
spec 11747 584 11748
spec 22209 127 22210
subst 22176 22201 22177 22206 22211
subst 22176 22177 20853 22200 22212
refl 22172
law 22214
subst 22175 22171 20853 22213 22215
* 22023 1
* 17 22207
= 22217 22218
spec 9880 20842 9881
spec 22219 127 22220
subst 22170 22172 20854 22216 22221
refl 22166
law 22223
subst 22169 22165 20854 22222 22224
* 22024 1
* 5 22217
= 22226 22227
spec 85 22017 10424
spec 22228 127 22229
subst 22164 22166 20855 22225 22230
refl 22161
law 22232
subst 22163 22155 20855 22231 22233
+ 1 22158
= 22159 22235
= 22157 1
* 22017 112
* 1 22238
* 22023 127
* 5 22240
= 22241 59
= 22240 1
* 20842 112
* 5 22244
* 20872 127
* 17 22246
= 22247 70
= 22246 1
* 274 10514
* 584 21523
= 22251 6211
refl 22250
law 22253
subst 22252 10514 10457 21526 22254
spec 22209 112 22210
subst 22249 22250 21314 22255 22256
subst 22249 21314 20843 21346 22257
refl 22245
law 22259
subst 22248 22244 20843 22258 22260
spec 22219 112 22220
subst 22243 22245 20844 22261 22262
refl 22239
law 22264
subst 22242 22238 20844 22263 22265
spec 22228 112 22229
subst 22237 22239 20845 22266 22267
refl 22156
law 22269
subst 22236 22154 20845 22268 22270
subst 22160 22161 22080 22234 22271
* 22024 128
+ 22157 22226
= 22273 22274
* 112 21076
* 17 22276
* 22277 8
* 22277 5
* 22277 1
+ 22279 22280
= 22278 22281
all 22282
spec 74 22018 4312
spec 22283 112 22284
spec 22275 127 22285
subst 22153 22156 22080 22272 22286
refl 22101
law 22288
subst 22152 22099 22080 22287 22289
subst 22105 22106 22081 22150 22290
* 22025 1
+ 22226 21535
= 22292 22293
+ 22277 5
* 22295 1
+ 22280 59
= 22296 22297
all 22298
spec 80 22018 4312
spec 22299 21500 22300
spec 22294 4947 22301
subst 22079 22101 22081 22291 22302
subst 22079 22081 20970 22098 22303
refl 22076
law 22305
subst 22078 22070 20970 22304 22306
+ 1 22073
= 22074 22308
= 22072 1
* 21881 112
+ 22311 21887
* 9852 127
+ 22313 21889
= 22314 1
+ 20841 21887
+ 20881 21889
= 22317 20915
refl 22316
law 22319
subst 22318 21887 20852 21920 22320
= 22314 21924
= 22313 1
* 1 21409
* 6309 127
* 5 22325
= 22326 59
= 22325 1
subst 22328 21403 20840 21408 21410
refl 22324
law 22330
subst 22327 21409 20840 22329 22331
spec 21917 112 21918
subst 22323 22324 20841 22332 22333
refl 22312
law 22335
subst 22322 22311 20841 22334 22336
subst 22315 22316 22051 22321 22337
* 9852 128
+ 22313 21915
= 22339 22340
* 13562 8
* 13562 5
* 13562 1
+ 22343 22344
= 22342 22345
all 22346
spec 74 21881 4312
spec 22347 112 22348
spec 22341 127 22349
subst 22310 22312 22051 22338 22350
refl 22071
law 22352
subst 22309 22069 22051 22351 22353
subst 22075 22076 22052 22307 22354
* 22026 1
+ 21915 22292
= 22356 22357
+ 13562 5
* 22359 1
+ 22344 59
= 22360 22361
all 22362
spec 80 21881 4312
spec 22363 22019 22364
spec 22358 4947 22365
subst 22050 22071 22052 22355 22366
subst 22050 22052 20895 22068 22367
refl 22047
law 22369
subst 22049 22041 20895 22368 22370
+ 1 22044
= 22045 22372
= 22043 1
+ 21505 21886
+ 21508 11950
= 22376 1
+ 20839 21886
+ 20879 11950
= 22379 20908
refl 22378
law 22381
subst 22380 21886 20849 21926 22382
+ 1 11950
= 22376 22384
refl 22375
law 22386
subst 22385 21505 20839 21550 22387
subst 22377 22378 22030 22383 22388
* 7552 128
+ 21508 21546
= 22390 22391
* 9868 8
* 9868 5
+ 22394 9874
= 22393 22395
all 22396
spec 74 64 4312
spec 22397 112 22398
spec 22392 127 22399
subst 22374 22375 22030 22389 22400
refl 22042
law 22402
subst 22373 22040 22030 22401 22403
subst 22046 22047 22031 22371 22404
* 22027 1
+ 21546 22356
= 22406 22407
spec 21562 22020 21563
spec 22408 4947 22409
subst 22029 22042 22031 22405 22410
subst 22029 22031 20864 22039 22411
* 22021 1002
* 22027 1796
= 22414 22406
refl 22413
law 22416
subst 22415 1002 4947 8593 22417
* 1 1796
= 20223 22419
= 20222 1
* 9856 10368
* 9859 9856
= 22423 1
+ 21882 22019
+ 9853 1
+ 9852 1
+ 7552 22427
= 22426 22428
+ 21558 1
+ 9868 8
= 22430 22431
all 22432
spec 23 64 4312
spec 22433 21881 22434
spec 22429 22019 22435
* 2327 10368
+ 21939 22437
* 9858 9856
+ 9857 22439
= 22440 1
+ 21882 22437
+ 9853 22439
= 22443 22426
= 22439 1
+ 21500 22018
+ 11718 1
+ 1 11718
= 22447 22448
spec 15 21500 4312
spec 22449 22018 22450
* 2327 10367
+ 21369 22452
* 9858 2327
+ 12021 22454
= 22455 1
+ 21500 22452
+ 11718 22454
= 22458 22447
= 22454 1
* 5 21739
* 5 20872
* 17 22462
= 22463 1
* 64 20842
spec 21548 20842 21549
* 59 20842
* 69 20872
* 1 20872
= 22468 22469
refl 22467
law 22471
subst 22470 59 64 21584 22472
= 1 22468
spec 84 20842 21589
subst 22474 22467 22461 22475 22472
subst 22464 22467 22465 22473 22476
subst 22464 22465 22018 22466 22477
* 584 10367
* 5 22479
* 591 2327
* 17 22481
= 22482 70
= 22481 1
* 1 21698
* 5 21700
= 22486 59
refl 22485
law 22488
subst 22487 21698 20842 21703 22489
* 6212 274
spec 21756 274 21757
* 6211 274
* 11743 584
= 22494 6212
refl 22493
law 22496
subst 22495 6211 6212 21595 22497
= 1 22494
spec 11746 274 21767
subst 22499 22493 22479 22500 22497
subst 22484 22493 22491 22498 22501
subst 22484 22491 22485 22492 22502
subst 22484 22485 21739 22490 22503
refl 22480
law 22505
subst 22483 22479 21739 22504 22506
spec 9999 10367 10000
subst 22460 22480 22461 22507 22508
subst 22460 22461 22018 22478 22509
refl 22457
law 22511
subst 22459 22452 22018 22510 22512
+ 1 22454
= 22455 22514
refl 22453
law 22516
subst 22515 21369 21500 21601 22517
subst 22456 22457 22446 22513 22518
* 9858 8
+ 12021 9997
= 22520 22521
* 11720 8
* 11720 5
+ 22524 11976
= 22523 22525
all 22526
spec 74 2327 4312
spec 22527 1 22528
spec 22522 10367 22529
subst 22445 22453 22446 22519 22530
subst 22445 22446 22019 22451 22531
refl 22442
law 22533
subst 22444 22437 22019 22532 22534
+ 1 22439
= 22440 22536
refl 22438
law 22538
subst 22537 21939 21882 21969 22539
subst 22441 22442 22425 22535 22540
spec 21613 10368 21619
subst 22424 22438 22425 22541 22542
subst 22424 22425 22021 22436 22543
* 9856 19663
* 9859 1083
= 22546 21611
refl 22545
law 22548
subst 22547 19663 10368 21994 22549
* 1 1083
= 20222 22551
refl 19664
law 22553
subst 22552 1083 9856 21628 22554
subst 22421 22545 22422 22550 22555
subst 22421 22422 22021 22544 22556
refl 19665
law 22558
subst 22420 19664 22021 22557 22559
subst 20224 22413 22022 22418 22560
subst 20224 22022 20864 22412 22561
subst 20224 20864 20231 22016 22562
subst 20224 20231 11685 20838 22563
mp 19666 20221 22564
mp 19662 4312 22565
intro 22566
gen 22567
mp 11556 11557 22568
intro 22569
dne 22570
mp 19631 4312 22571
intro 22572
gen 22573
mp 11556 11557 22574
intro 22575
dne 22576
mp 19600 4312 22577
intro 22578
gen 22579
mp 11556 11557 22580
intro 22581
dne 22582
intro 22583
intro 22584
intro 22585
gen 22586
gen 22587
gen 22588
gen 22589
gen 22590
mp 1834 19575 22591
intro 22592
mp 1321 4312 4312
intro 22594
intro 22595
mp 1323 4312 22596
intro 22597
dne 22598
spec 1216 112 4312
mp 1144 22600 4312
intro 22601
mp 1218 22599 22602
= 19226 112
= 19227 127
* 14661 591
= 22606 274
* 21902 762
= 22608 584
* 21698 795
= 22610 1
= 1 591
= 3943 1232
imp 22613 89
all 22614
imp 22615 89
+ 1237 795
= 17 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
imp 22616 22622
imp 22623 89
imp 22624 89
imp 1228 22625
imp 22626 89
imp 22627 89
imp 254 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
= 4091 3824
imp 22637 89
all 22638
imp 22639 89
+ 3829 1004
= 17 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22640 22646
imp 22647 89
imp 22648 89
imp 3822 22649
imp 22650 89
imp 22651 89
imp 254 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
= 737 3824
imp 22661 89
all 22662
imp 22663 89
+ 3829 112
= 17 22665
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 22664 22670
imp 22671 89
imp 22672 89
imp 3822 22673
imp 22674 89
imp 22675 89
imp 254 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
= 591 1
imp 22684 22685
imp 22660 22686
= 737 3966
imp 22688 89
all 22689
imp 22690 89
+ 3971 112
= 17 22692
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
imp 22691 22697
imp 22698 89
imp 22699 89
imp 3963 22700
imp 22701 89
imp 22702 89
imp 254 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 104
imp 4163 22712
all 22713
spec 1551 1004 4312
spec 22714 584 22715
spec 22687 17 22716
mp 22636 22717 4312
mp 1257 22718 4312
refl 584
law 22720
subst 22612 584 17 22719 22721
* 10367 795
= 22723 112
= 1 584
= 3804 1269
imp 22726 89
all 22727
imp 22728 89
+ 1274 762
= 17 22730
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 22729 22735
imp 22736 89
imp 22737 89
imp 1265 22738
imp 22739 89
imp 22740 89
imp 254 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
= 737 1232
imp 22750 89
all 22751
imp 22752 89
+ 1237 112
= 17 22754
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 22753 22759
imp 22760 89
imp 22761 89
imp 1228 22762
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
= 584 1
imp 22773 22774
imp 22636 22775
imp 22684 104
imp 4015 22777
all 22778
spec 1551 795 4312
spec 22779 274 22780
spec 22776 5 22781
mp 22749 22782 4312
mp 1294 22783 4312
refl 274
law 22785
subst 22725 274 5 22784 22786
* 70 795
= 22788 112
= 1 274
= 1207 1623
imp 22791 89
all 22792
imp 22793 89
+ 1628 591
= 17 22795
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
imp 22794 22800
imp 22801 89
imp 22802 89
imp 1620 22803
imp 22804 89
imp 22805 89
imp 254 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
= 3804 1588
imp 22815 89
all 22816
imp 22817 89
+ 1593 762
= 17 22819
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
imp 22818 22824
imp 22825 89
imp 22826 89
imp 1585 22827
imp 22828 89
imp 22829 89
imp 254 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 13074 9562
imp 22838 22839
imp 13018 104
imp 1294 22841
all 22842
spec 1551 591 4312
spec 22843 127 22844
spec 22840 1 22845
mp 22814 22846 4312
= 634 5986
imp 22848 89
all 22849
imp 22850 89
+ 5991 127
= 17 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 22859 89
imp 11039 22860
imp 22861 89
imp 22862 89
imp 254 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
+ 795 591
= 1219 22872
= 5146 11913
= 127 762
imp 22874 22875
= 4674 13
= 274 5
imp 22877 22878
all 22879
spec 46 112 4312
spec 22880 591 22881
spec 22876 795 22882
= 14412 1
+ 1004 762
= 1 22885
refl 22872
law 22887
subst 22886 22872 1004 4312 22888
subst 22884 1004 22872 22889 4312
mp 22873 22883 22890
subst 22871 112 591 22891 4312
mp 11608 22847 22892
refl 127
law 22894
subst 22790 127 1 22893 22895
subst 22789 1 127 22896 4312
subst 22724 5 274 22787 22897
subst 22611 17 584 22722 22898
intro 22899
mp 1296 4312 4312
intro 22901
intro 22902
mp 1298 4312 22903
intro 22904
dne 22905
mp 1296 22900 22906
intro 22907
mp 1109 4312 4312
intro 22909
intro 22910
mp 1298 4312 22911
intro 22912
dne 22913
mp 1109 22908 22914
intro 22915
mp 1299 4312 4312
intro 22917
intro 22918
mp 1301 4312 22919
intro 22920
dne 22921
mp 1299 22916 22922
intro 22923
mp 1294 4312 4312
intro 22925
intro 22926
mp 1301 4312 22927
intro 22928
dne 22929
mp 1294 22924 22930
intro 22931
mp 1302 4312 4312
intro 22933
intro 22934
mp 1304 4312 22935
intro 22936
dne 22937
mp 1302 22932 22938
intro 22939
mp 1257 4312 4312
intro 22941
intro 22942
mp 1304 4312 22943
intro 22944
dne 22945
mp 1257 22940 22946
intro 22947
mp 1305 4312 4312
intro 22949
intro 22950
mp 1307 4312 22951
intro 22952
dne 22953
mp 1305 22948 22954
intro 22955
mp 1220 4312 4312
intro 22957
intro 22958
mp 1307 4312 22959
intro 22960
dne 22961
mp 1220 22956 22962
intro 22963
mp 1308 22964 4312
mp 22609 4312 22965
intro 22966
gen 22967
mp 1310 4312 22968
intro 22969
dne 22970
mp 22607 4312 22971
intro 22972
gen 22973
mp 1313 4312 22974
intro 22975
dne 22976
mp 22605 4312 22977
intro 22978
gen 22979
mp 1316 4312 22980
intro 22981
dne 22982
mp 22604 4312 22983
intro 22984
gen 22985
mp 1319 22603 22986
intro 22987
dne 22988
intro 22989
intro 22990
intro 22991
intro 22992
intro 22993
gen 22994
gen 22995
gen 22996
gen 22997
gen 22998
gen 22999
gen 23000
mp 1564 22593 23001
intro 23002
imp 19510 104
imp 5564 23004
all 23005
all 23006
imp 1551 23007
all 23008
imp 1451 104
imp 1392 23010
all 23011
all 23012
ind 1551
spec 1453 5 4312
mp 1392 23015 4312
subst 7316 51 1 19494 23016
intro 23017
intro 23018
gen 23019
gen 23020
mp 23013 23014 23021
= 17 378
imp 23023 89
imp 1109 23024
imp 23025 89
imp 23026 89
all 23027
imp 5701 16174
imp 23029 89
imp 23030 89
imp 254 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
= 5 643
imp 23040 89
imp 11637 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 23039 23046
spec 1522 17 4312
spec 23047 5 23048
mp 5564 23049 4312
= 17 643
imp 23051 89
imp 11637 23052
imp 23053 89
imp 23054 89
all 23055
imp 3431 16211
imp 23057 89
imp 23058 89
imp 254 23059
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
= 5 19663
imp 23068 89
imp 11554 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23067 23074
spec 1522 112 4312
spec 23075 5 23076
mp 5729 23077 4312
= 9563 1
mp 23051 4312 4312
intro 23080
intro 23081
mp 23053 4312 23082
intro 23083
dne 23084
subst 4629 17 643 23085 4631
= 9563 19663
imp 11554 7316
imp 1040 23088
imp 11089 104
imp 1930 23090
all 23091
spec 23092 5 4312
spec 23089 1 23093
= 112 640
imp 23095 89
imp 1075 23096
intro 14341
intro 23098
mp 23097 4312 23099
intro 23100
dne 23101
mp 1075 23094 23102
mp 11637 4312 4312
intro 23104
intro 23105
mp 23053 4312 23106
intro 23107
dne 23108
mp 11637 23103 23109
refl 640
law 23111
subst 23087 5 1 23110 23112
subst 23079 643 17 23086 23113
mp 23095 4312 4312
intro 23115
intro 23116
mp 23097 4312 23117
intro 23118
dne 23119
subst 5210 640 17 23114 23120
mp 5209 4312 23121
intro 23122
gen 23123
mp 23056 23078 23124
intro 23125
dne 23126
mp 37 4312 23127
intro 23128
gen 23129
mp 23028 23050 23130
intro 23131
dne 23132
intro 23133
intro 23134
gen 23135
gen 23136
intro 23137
gen 23138
mp 23009 23022 23139
mp 1552 23003 23140
intro 23141
imp 23028 89
= 112 643
imp 23144 89
imp 11637 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
= 127 19663
imp 23151 89
imp 11554 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
spec 23155 1 4312
= 584 916
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
imp 915 23163
imp 23164 89
imp 16584 23165
imp 1079 23166
all 23167
all 23168
imp 23169 16608
imp 23170 89
imp 23171 89
imp 16577 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
spec 11635 17 4312
= 911 16633
imp 23179 89
all 23180
imp 23181 89
+ 16638 909
= 274 23183
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 23182 23188
imp 23189 89
imp 819 23190
imp 1482 23191
all 23192
all 23193
imp 23194 16547
imp 23195 89
imp 23196 89
imp 16631 23197
imp 23198 89
spec 23175 5 4312
+ 5986 1
= 23201 16672
imp 23202 89
all 23203
imp 23204 89
+ 16677 3037
= 584 23206
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
imp 23205 23211
imp 23212 89
imp 16670 23213
imp 8464 23214
= 911 16689
imp 23216 89
all 23217
imp 23218 89
+ 16694 909
= 591 23220
imp 23221 89
all 23222
imp 23223 89
imp 23224 89
imp 23219 23225
imp 23226 89
imp 600 23227
imp 3428 23228
all 23229
spec 23230 5 4312
spec 23215 1 23231
mp 2433 23232 16726
mp 819 23233 4312
intro 23234
intro 23235
gen 23236
gen 23237
mp 23194 4312 23238
mp 16546 23239 4312
intro 23240
mp 23196 16657 23241
intro 23242
mp 23199 23200 23243
intro 23244
mp 23177 23178 23245
intro 23246
mp 11637 4312 23247
+ 1487 1
= 23249 16744
imp 23250 89
all 23251
imp 23252 89
+ 16749 1486
= 112 23254
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
imp 23253 23259
imp 23260 89
spec 16798 643 16867
mp 16769 23262 4312
+ 1084 1
= 23264 16771
imp 23265 89
all 23266
imp 23267 89
+ 16776 1083
= 127 23269
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 23268 23274
imp 23275 89
imp 16891 23276
imp 16877 23277
imp 2433 23191
all 23279
spec 23280 127 4312
spec 23278 1 23281
mp 16873 23282 16910
mp 16546 23283 4312
mp 23261 23263 23284
mp 23144 23248 23285
intro 23286
mp 23147 23158 23287
intro 23288
mp 23157 4312 23289
intro 23290
gen 23291
mp 16548 16562 23292
intro 23293
dne 23294
intro 23295
mp 1468 4312 16927
intro 23297
dne 23298
mp 1466 23296 23299
intro 23300
mp 955 4312 4312
intro 23302
intro 23303
mp 1468 4312 23304
intro 23305
dne 23306
mp 955 23301 23307
intro 23308
mp 1469 4312 4312
intro 23310
intro 23311
mp 1471 4312 23312
intro 23313
dne 23314
mp 1469 23309 23315
intro 23316
mp 1471 4312 16951
intro 23318
dne 23319
mp 254 23317 23320
intro 23321
mp 1472 23322 4312
mp 23150 4312 23323
intro 23324
gen 23325
mp 1474 4312 23326
intro 23327
dne 23328
mp 23143 4312 23329
intro 23330
gen 23331
mp 1477 4312 23332
intro 23333
dne 23334
intro 23335
gen 23336
gen 23337
mp 1523 23142 23338
intro 23339
mp 1441 4312 17061
intro 23341
dne 23342
mp 1439 17058 23343
intro 23344
mp 927 4312 4312
intro 23346
intro 23347
mp 1441 4312 23348
intro 23349
dne 23350
mp 927 23345 23351
intro 23352
mp 1442 4312 4312
intro 23354
intro 23355
mp 1444 4312 23356
intro 23357
dne 23358
mp 1442 23353 23359
intro 23360
mp 1444 4312 16951
intro 23362
dne 23363
mp 254 23361 23364
intro 23365
mp 1445 23366 4312
mp 16976 4312 23367
intro 23368
gen 23369
mp 1447 4312 23370
intro 23371
dne 23372
mp 14066 4312 23373
intro 23374
gen 23375
mp 1450 4312 23376
intro 23377
dne 23378
intro 23379
gen 23380
mp 1454 23340 23381
intro 23382
imp 204 89
spec 631 1 4312
spec 630 5 23385
mp 23384 23386 4312
mp 186 4312 23387
intro 23388
dne 23389
intro 23390
gen 23391
gen 23392
mp 1427 23383 23393
intro 23394
* 55 51
= 23396 1
+ 0 5
= 23398 5
= 6636 17
= 23396 5
imp 14070 1341
imp 1180 1401
imp 23403 89
imp 23404 89
imp 14072 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 4592 23419
imp 23420 89
imp 23402 23421
imp 23422 89
imp 23401 23423
imp 1512 23424
imp 938 23425
imp 1547 23426
imp 23400 23427
= 1343 112
imp 2576 1341
imp 1906 1401
imp 23431 89
imp 23432 89
imp 2582 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 2581 23447
imp 23448 89
imp 23430 23449
imp 23450 89
imp 1394 23451
imp 1109 23452
imp 1392 23453
imp 17173 23454
imp 23429 23455
all 23456
+ 0 127
= 23458 127
imp 15272 1341
imp 1613 1401
imp 23461 89
imp 23462 89
imp 15278 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 15277 23477
imp 23478 89
imp 23460 23479
imp 23480 89
imp 1394 23481
imp 11637 23482
imp 1392 23483
imp 1368 23484
imp 23459 23485
all 23486
all 23487
imp 15318 1341
imp 3364 1401
imp 23490 89
imp 23491 89
imp 15324 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 15323 23506
imp 23507 89
imp 23489 23508
imp 23509 89
imp 1394 23510
imp 1109 23511
imp 1392 23512
imp 1040 23513
imp 15247 23514
all 23515
all 23516
all 23517
imp 15364 1212
imp 1392 1300
imp 23520 89
imp 23521 89
imp 1257 23522
imp 23523 89
imp 23524 89
imp 15370 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
all 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 15369 23539
imp 23540 89
imp 23519 23541
imp 23542 89
imp 1206 23543
imp 1109 23544
imp 1392 23545
imp 1180 23546
imp 14072 23547
all 23548
all 23549
all 23550
all 23551
spec 19173 0 19174
spec 23552 51 23553
spec 23518 5 23554
spec 23488 1 23555
spec 23457 51 23556
spec 23428 1 23557
spec 3 5 4312
mp 23399 23558 23559
mp 952 23560 4312
mp 938 23561 4312
mp 952 23562 4312
* 240 51
= 23564 1
= 23564 52
refl 23396
law 23567
subst 23566 55 1 21983 23568
subst 23565 52 1 10375 23569
mp 23397 23563 23570
mp 15268 4312 23571
intro 23572
gen 23573
mp 987 17106 23574
intro 23575
dne 23576
gen 23577
mp 1423 23395 23578
intro 23579
spec 181 584 4312
imp 2760 6542
imp 3808 23582
= 3943 17
imp 23584 89
all 23585
imp 23586 89
imp 108 6999
imp 23587 23588
all 23589
spec 125 861 4312
spec 23590 274 23591
spec 23583 584 23592
mp 1211 23593 4312
mp 1218 23594 22602
mp 19102 23581 23595
intro 23596
dne 23597
intro 23598
mp 1213 4312 23599
+ 762 584
= 23601 795
imp 11089 14701
imp 23603 89
imp 23604 89
imp 2278 23605
imp 23606 89
imp 23607 89
imp 3364 23608
imp 23609 89
imp 23610 89
imp 23602 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
spec 1318 112 4312
= 4841 762
= 1207 1588
imp 23625 89
all 23626
imp 23627 89
+ 1593 591
= 17 23629
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
imp 23628 23634
imp 23635 89
imp 23636 89
imp 1585 23637
imp 23638 89
imp 23639 89
imp 254 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 20463 89
imp 11554 23649
imp 23650 89
imp 23651 89
imp 1648 23652
imp 23653 89
imp 23654 89
imp 23648 23655
imp 23656 89
imp 23657 89
imp 23624 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
spec 23620 17 4312
= 4846 591
= 3330 1623
imp 23669 89
all 23670
imp 23671 89
+ 1628 584
= 17 23673
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
imp 23672 23678
imp 23679 89
imp 23680 89
imp 1620 23681
imp 23682 89
imp 23683 89
imp 254 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 20456 89
imp 11637 23693
imp 23694 89
imp 23695 89
imp 1180 23696
imp 23697 89
imp 23698 89
imp 23692 23699
imp 23700 89
imp 23701 89
imp 23668 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
spec 23664 5 4312
spec 23705 1 4312
mp 1144 4312 4312
mp 1180 4312 4312
mp 1206 22909 4312
intro 23712
mp 1727 14838 23713
intro 23714
mp 1844 23711 23715
intro 23716
mp 1847 23710 23717
intro 23718
mp 1850 23709 23719
intro 23720
mp 23707 23708 23721
intro 23722
mp 23666 23667 23723
intro 23724
mp 23622 23623 23725
intro 23726
intro 23727
mp 1321 23600 23728
intro 23729
intro 23730
intro 23731
intro 23732
intro 23733
intro 23734
gen 23735
gen 23736
gen 23737
gen 23738
gen 23739
gen 23740
gen 23741
mp 1336 23580 23742
intro 23743
intro 4700
mp 1001 4312 23745
spec 181 5 4312
imp 108 3888
imp 1841 23748
spec 16720 1 16721
spec 23749 5 23750
mp 186 23751 4312
mp 204 23752 4312
mp 18955 23747 23753
intro 23754
dne 23755
intro 23756
mp 1136 23746 23757
intro 23758
intro 23759
gen 23760
gen 23761
mp 1142 23744 23762
intro 23763
imp 362 354
spec 206 5 4312
spec 23765 1 23766
mp 200 23767 4312
imp 9372 89
spec 9371 1 4312
intro 4312
mp 990 4312 23771
mp 117 4312 4312
intro 23773
dne 23774
intro 23775
mp 991 23772 23776
intro 23777
mp 994 23770 23778
intro 23779
mp 23769 4312 23780
intro 23781
gen 23782
mp 203 23768 23783
intro 23784
dne 23785
mp 997 4312 23786
intro 23787
= 7581 5
imp 204 23789
imp 108 1000
imp 23791 89
imp 23790 23792
imp 23793 89
spec 995 0 4312
= 7583 1
spec 214 1 4312
spec 213 5 23797
mp 204 23798 4312
mp 108 23799 4312
subst 23796 1 5 23800 7587
intro 23801
mp 23790 4312 23802
mp 23791 23803 23745
intro 23804
mp 23794 23795 23805
intro 23806
mp 997 4312 23807
intro 23808
mp 200 23788 23809
intro 23810
dne 23811
gen 23812
gen 23813
mp 999 23764 23814
intro 23815
imp 1478 89
all 23817
imp 23818 89
imp 988 23819
all 23820
imp 1451 89
all 23822
imp 23823 89
ind 988
spec 23822 51 4312
mp 938 23826 4312
intro 23827
mp 23824 23825 23828
imp 19510 89
all 23830
imp 23831 89
spec 23830 58 4312
s 11558
+ 23834 1
= 23835 2438
imp 23836 89
all 23837
imp 23838 89
+ 2443 11558
= 17 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 23839 23845
imp 23846 89
imp 23847 89
imp 5553 23848
imp 23849 89
imp 23850 89
imp 254 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 1512 23859
spec 984 5 4312
spec 23860 1 23861
mp 952 23862 4312
mp 982 23833 23863
intro 23864
mp 23832 4312 23865
intro 23866
gen 23867
mp 987 4312 23868
intro 23869
dne 23870
intro 23871
gen 23872
mp 23821 23829 23873
mp 989 23816 23874
intro 23875
* 635 127
s 23877
+ 23878 1
= 23879 2438
imp 23880 89
all 23881
imp 23882 89
+ 2443 23877
= 17 23884
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
imp 23883 23889
imp 23890 89
imp 23891 89
imp 5553 23892
imp 23893 89
imp 23894 89
imp 254 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
* 861 274
s 23904
+ 23905 1
= 23906 5704
imp 23907 89
all 23908
imp 23909 89
+ 5709 23904
= 17 23911
imp 23912 89
all 23913
imp 23914 89
imp 23915 89
imp 23910 23916
imp 23917 89
imp 23918 89
imp 5701 23919
imp 23920 89
imp 23921 89
imp 254 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
= 7 453
imp 23931 89
all 23932
imp 23933 89
* 1 453
+ 23935 5
= 584 23936
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 23934 23941
imp 23942 89
imp 23943 273
imp 5698 23944
all 23945
all 23946
imp 23947 89
imp 23918 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
all 23954
imp 600 273
imp 3428 23956
all 23957
all 23958
imp 23959 89
imp 16210 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
* 373 17
= 795 764
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 761 23974
imp 23975 89
imp 23976 273
imp 755 23977
all 23978
all 23979
imp 23980 89
imp 751 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
all 23989
all 23990
spec 787 5 4312
spec 23991 1 23992
spec 785 373 23993
spec 23968 23969 23994
* 1048 584
s 23996
+ 23997 1
= 23998 3434
imp 23999 89
all 24000
imp 24001 89
+ 3439 23996
= 17 24003
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
imp 24002 24008
imp 24009 89
imp 24010 89
imp 3431 24011
imp 24012 89
imp 24013 89
imp 254 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
* 1013 591
s 24023
+ 24024 1
= 24025 6283
imp 24026 89
all 24027
imp 24028 89
+ 6288 24023
= 17 24030
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 24029 24035
imp 24036 89
imp 24037 89
imp 8258 24038
imp 24039 89
imp 24040 89
imp 254 24041
imp 24042 89
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
= 112 247
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
imp 245 24054
imp 24055 89
= 274 916
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 915 24061
imp 24062 89
imp 16555 24063
imp 3428 24064
all 24065
all 24066
= 112 24003
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
imp 24002 24072
imp 24073 89
imp 24074 89
imp 24067 24075
imp 24076 89
imp 24077 89
imp 24056 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
spec 24047 5 4312
spec 24081 1 4312
= 239 17003
imp 24086 89
all 24087
imp 24088 89
+ 17008 51
= 127 24090
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
imp 24089 24095
imp 24096 89
= 231 861
imp 24098 89
all 24099
imp 24100 89
= 231 1048
imp 24102 89
all 24103
imp 24104 89
* 51 127
s 24106
= 7 24107
imp 24108 89
all 24109
imp 24110 89
* 1 24107
+ 24112 5
= 274 24113
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
imp 24111 24118
imp 24119 89
imp 24120 17000
imp 24105 24121
spec 23946 0 4312
spec 24122 51 24123
spec 314 274 4312
mp 24101 24124 24125
mp 24097 24126 4312
mp 254 4312 24127
= 5 591
imp 24129 89
* 278 274
s 24131
= 911 24132
imp 24133 89
all 24134
imp 24135 89
* 1 24132
+ 24137 909
= 584 24138
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
imp 24136 24143
imp 24144 89
= 18103 1013
imp 24146 89
all 24147
imp 24148 89
= 17320 1153
imp 24150 89
all 24151
imp 24152 89
* 5640 584
s 24154
= 7 24155
imp 24156 89
all 24157
imp 24158 89
* 1 24155
+ 24160 5
= 591 24161
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
imp 24159 24166
imp 24167 89
* 5640 127
s 24169
= 7 24170
imp 24171 89
all 24172
imp 24173 89
* 1 24170
+ 24175 5
= 274 24176
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 24174 24181
imp 24182 89
imp 24168 24183
imp 24153 24184
imp 771 23943
imp 6277 24186
all 24187
spec 24188 6 4312
spec 24185 58 24189
= 17320 6
imp 24191 89
all 24192
imp 24193 89
imp 3888 24194
spec 175 6 4312
spec 24195 591 24196
mp 1079 24197 4312
mp 24149 24190 24198
= 737 795
imp 24200 89
all 24201
imp 24202 89
* 373 584
s 24204
= 7 24205
imp 24206 89
all 24207
imp 24208 89
* 1 24205
+ 24210 5
= 591 24211
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
imp 24209 24216
imp 24217 89
= 23201 24155
imp 24219 89
all 24220
imp 24221 89
+ 24160 3037
= 591 24223
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
imp 24222 24228
imp 24229 89
imp 24218 24230
imp 24203 24231
* 278 591
s 24233
= 911 24234
imp 24235 89
all 24236
imp 24237 89
* 1 24234
+ 24239 909
= 762 24240
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
imp 24238 24245
imp 24246 89
imp 771 24247
imp 1008 24248
all 24249
spec 24250 5 4312
spec 24232 1 24251
mp 1079 24252 4312
all 24188
imp 2027 805
all 24255
all 24256
= 737 1153
imp 24258 89
all 24259
imp 24260 89
imp 696 24218
imp 24261 24262
imp 24257 24263
* 168 795
s 24265
= 7 24266
imp 24267 89
all 24268
imp 24269 89
* 1 24266
+ 24271 5
= 1004 24272
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
imp 24270 24277
imp 24278 89
imp 24279 771
imp 1693 24280
all 24281
all 24282
imp 23943 771
imp 6277 24284
imp 24283 24285
all 24286
* 168 1004
s 24288
= 7 24289
imp 24290 89
all 24291
imp 24292 89
* 1 24289
+ 24294 5
= 1145 24295
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24293 24300
imp 24301 89
imp 24302 804
imp 583 24303
all 24304
all 24305
imp 600 804
imp 812 24307
imp 24306 24308
all 24309
all 24310
* 168 1145
s 24312
= 7 24313
imp 24314 89
all 24315
imp 24316 89
* 1 24313
+ 24318 5
= 1266 24319
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
imp 24317 24324
imp 24325 89
= 1004 593
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
imp 590 24331
imp 24332 89
imp 24326 24333
imp 583 24334
all 24335
all 24336
= 762 715
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 713 24342
imp 24343 89
imp 24344 24279
imp 812 24345
imp 24337 24346
all 24347
all 24348
all 24349
* 168 1266
s 24351
= 7 24352
imp 24353 89
all 24354
imp 24355 89
* 1 24352
+ 24357 5
= 1229 24358
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
imp 24356 24363
imp 24364 89
imp 24365 600
imp 583 24366
all 24367
all 24368
imp 819 24302
imp 812 24370
imp 24369 24371
all 24372
all 24373
all 24374
all 24375
= 1258 797
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
imp 794 24381
imp 24382 89
imp 24383 600
imp 583 24384
all 24385
all 24386
= 1266 593
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
imp 590 24392
imp 24393 89
imp 819 24394
imp 812 24395
imp 24387 24396
all 24397
all 24398
all 24399
all 24400
all 24401
spec 828 274 4312
spec 24402 127 24403
spec 24376 112 24404
spec 24350 17 24405
spec 24311 1048 24406
spec 24287 5 24407
spec 24264 1 24408
mp 24254 24409 4312
mp 5698 24410 4312
mp 273 24411 4312
mp 23943 24253 24412
mp 24145 24199 24413
intro 24414
= 25 762
imp 24416 89
all 24417
imp 24418 89
imp 7316 89
imp 24420 3888
imp 121 24421
spec 210 5 4312
spec 24422 591 24423
= 737 6
imp 24425 89
all 24426
imp 24427 89
imp 24428 121
spec 342 5 4312
spec 24429 591 24430
mp 5698 24431 4312
mp 24419 24424 24432
mp 24130 24433 4312
mp 1079 24415 24434
mp 923 4312 24435
intro 24436
s 7537
+ 24438 1
s 6
* 24440 127
s 24441
= 24439 24442
imp 24443 89
all 24444
imp 24445 89
* 1 24442
+ 24447 7537
= 274 24448
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
imp 24446 24453
imp 24454 89
subst 13906 5 591 4312 13945
+ 1155 1
* 2031 127
s 24458
= 24457 24459
imp 24460 89
all 24461
imp 24462 89
* 1 24459
+ 24464 1154
= 274 24465
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
imp 24463 24470
imp 24471 89
= 7 19667
imp 24473 89
all 24474
imp 24475 89
* 1 19667
+ 24477 5
= 127 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24476 24483
imp 24484 89
= 1207 19667
imp 24486 89
all 24487
imp 24488 89
+ 24477 591
= 127 24490
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 24489 24495
imp 24496 89
= 3804 19693
imp 24498 89
all 24499
imp 24500 89
* 1 19693
+ 24502 762
= 274 24503
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
imp 24501 24508
imp 24509 89
= 7 19693
imp 24511 89
all 24512
imp 24513 89
+ 24502 5
= 274 24515
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
imp 24514 24520
imp 24521 89
imp 24522 22685
imp 24510 24523
= 169 12109
imp 24525 89
all 24526
imp 24527 89
* 1 12109
+ 24529 17
= 584 24530
imp 24531 89
all 24532
imp 24533 89
imp 24534 89
imp 24528 24535
imp 24536 89
= 7 12109
imp 24538 89
all 24539
imp 24540 89
+ 24529 5
= 584 24542
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24541 24547
imp 24548 89
imp 24549 104
imp 24537 24550
all 24551
= 169 24205
imp 24553 89
all 24554
imp 24555 89
+ 24210 17
= 591 24557
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
imp 24556 24562
imp 24563 89
imp 24218 104
imp 24564 24565
all 24566
all 24567
= 762 534
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 532 24573
imp 24574 89
= 762 689
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
imp 688 24580
imp 24581 89
imp 24582 104
imp 24575 24583
all 24584
all 24585
all 24586
spec 702 112 4312
spec 24587 17 24588
spec 24568 591 24589
spec 24552 584 24590
spec 24524 1 24591
= 1207 10549
imp 24593 89
all 24594
imp 24595 89
* 1 10549
+ 24597 591
= 584 24598
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 24596 24603
imp 24604 89
= 3804 1013
imp 24606 89
all 24607
imp 24608 89
= 3943 1153
imp 24610 89
all 24611
imp 24612 89
= 7 10657
imp 24614 89
all 24615
imp 24616 89
* 1 10657
+ 24618 5
= 591 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24617 24624
imp 24625 89
imp 24626 24522
imp 24613 24627
spec 24188 591 4312
spec 24628 584 24629
spec 92 1048 4312
mp 24609 24630 24631
mp 24605 24632 4312
mp 24497 24592 24633
= 169 497
imp 24635 89
all 24636
imp 24637 89
* 1 497
+ 24639 17
= 274 24640
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24638 24645
imp 24646 89
subst 24647 5 591 4312 4312
mp 24485 24634 24648
subst 24472 584 1 24649 4312
subst 24455 591 5 24456 24650
mp 923 4312 24651
intro 24652
mp 24130 24437 24653
intro 24654
dne 24655
intro 24656
intro 24657
gen 24658
gen 24659
mp 5701 4312 24660
mp 23918 24661 4312
intro 24662
mp 23921 24128 24663
intro 24664
mp 23924 24085 24665
intro 24666
mp 24083 24084 24667
intro 24668
intro 24669
mp 23947 4312 4312
intro 24671
intro 24672
mp 23949 4312 24673
intro 24674
dne 24675
mp 23947 24670 24676
intro 24677
mp 23918 4312 4312
intro 24679
intro 24680
mp 23949 4312 24681
intro 24682
dne 24683
mp 23918 24678 24684
intro 24685
mp 23950 24686 4312
mp 24049 4312 24687
intro 24688
gen 24689
mp 23952 4312 24690
intro 24691
dne 24692
mp 24022 4312 24693
intro 24694
gen 24695
mp 23955 23995 24696
intro 24697
dne 24698
intro 24699
mp 751 4312 4312
intro 24701
intro 24702
mp 942 4312 24703
intro 24704
dne 24705
mp 751 24700 24706
intro 24707
mp 941 4312 4312
intro 24709
intro 24710
mp 942 4312 24711
intro 24712
dne 24713
mp 941 24708 24714
intro 24715
mp 943 4312 4312
intro 24717
intro 24718
mp 945 4312 24719
intro 24720
dne 24721
mp 943 24716 24722
intro 24723
mp 945 4312 16951
intro 24725
dne 24726
mp 254 24724 24727
intro 24728
mp 946 24729 4312
mp 23930 4312 24730
intro 24731
gen 24732
mp 948 4312 24733
intro 24734
dne 24735
mp 23903 4312 24736
intro 24737
gen 24738
mp 951 4312 24739
intro 24740
dne 24741
intro 24742
gen 24743
gen 24744
mp 985 23876 24745
intro 24746
= 51 247
imp 24748 89
all 24749
imp 24750 89
imp 24751 89
imp 245 24752
imp 24753 89
= 51 266
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 264 24759
imp 24760 89
= 51 916
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
imp 915 24766
imp 24767 89
imp 24761 24768
imp 258 24769
all 24770
all 24771
imp 24754 89
imp 24772 24773
imp 24774 89
imp 24775 89
imp 24754 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
spec 936 51 4312
s 15240
= 239 24783
imp 24784 89
all 24785
imp 24786 89
* 1 24783
+ 24788 51
= 51 24789
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 24787 24794
imp 24795 89
* 168 51
s 24797
= 7 24798
imp 24799 89
all 24800
imp 24801 89
* 1 24798
+ 24803 5
= 51 24804
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
imp 24802 24809
imp 24810 89
* 278 51
s 24812
= 911 24813
imp 24814 89
all 24815
imp 24816 89
* 1 24813
+ 24818 909
= 51 24819
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
imp 24817 24824
imp 24825 89
imp 24811 24826
imp 258 24827
all 24828
all 24829
imp 24796 89
imp 24830 24831
imp 24832 89
imp 24833 89
imp 24796 24834
imp 24835 89
spec 24779 51 4312
+ 238 0
= 24838 24783
spec 24785 0 4312
= 24838 1
+ 51 51
= 1 24783
= 24783 1
= 1 24842
= 24842 1
+ 51 0
s 24847
= 24848 193
refl 24848
law 24850
subst 24849 24847 51 18848 24851
addS 51 0
law 24853
subst 24846 24848 238 24852 24854
refl 24842
law 24856
subst 24845 24842 238 24855 24857
= 24783 193
refl 24783
law 24860
subst 24859 15240 51 15241 24861
subst 24844 238 24842 24858 24862
subst 24843 24783 24842 24863 24861
+ 24842 0
add0 24842
law 24866
= 24838 7581
refl 24838
law 24869
subst 24868 238 24842 24858 24870
subst 24841 24865 24842 24867 24871
subst 24841 24842 24783 24864 24872
mp 24839 24840 24873
intro 24874
mp 24787 4312 24875
* 0 24783
+ 24877 51
= 51 24878
spec 24791 0 4312
= 1 24878
= 24878 1
+ 0 51
spec 3 51 4312
= 24878 7525
= 24877 1
* 0 24842
spec 49 24842 4312
= 24877 48
refl 24877
law 24890
subst 24889 24783 24842 24863 24891
subst 24886 24887 0 24888 24892
refl 24878
law 24894
subst 24885 24877 0 24893 24895
subst 24882 24883 51 24884 24896
subst 24881 24878 51 24897 24895
mp 24879 24880 24898
intro 24899
mp 24793 24876 24900
intro 24901
mp 24796 4312 24902
imp 97 3888
imp 14070 24904
spec 16720 0 16721
spec 24905 5 24906
mp 258 24907 4312
spec 97 5 4312
mp 15246 24908 24909
mp 18955 23747 24910
intro 24911
dne 24912
intro 24913
intro 24914
gen 24915
gen 24916
mp 24830 4312 24917
mp 24796 24918 24902
intro 24919
mp 24833 24903 24920
intro 24921
mp 24836 24837 24922
intro 24923
mp 24781 24782 24924
intro 24925
mp 938 24747 24926
intro 24927
imp 2370 89
all 24929
imp 24930 89
imp 906 24931
all 24932
imp 2356 89
all 24934
imp 24935 89
ind 906
spec 24934 51 4312
spec 309 1 4312
mp 309 24938 24939
intro 24940
mp 24936 24937 24941
imp 2463 89
all 24943
imp 24944 89
spec 24943 7529 4312
s 10457
+ 24947 1
= 24948 2438
imp 24949 89
all 24950
imp 24951 89
+ 2443 10457
= 17 24953
imp 24954 89
all 24955
imp 24956 89
imp 24957 89
imp 24952 24958
imp 24959 89
imp 24960 89
imp 2436 24961
imp 24962 89
imp 24963 89
imp 254 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
all 24970
imp 24971 89
imp 2400 24972
imp 755 3928
all 24974
all 24975
imp 24976 849
imp 24977 89
imp 24978 89
imp 254 24979
imp 24980 89
imp 24981 89
all 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
= 16261 874
imp 24988 89
all 24989
imp 24990 89
+ 879 13561
= 17 24992
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 24991 24997
imp 24998 89
imp 24999 89
imp 15678 25000
imp 25001 89
imp 25002 89
imp 254 25003
imp 25004 89
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
all 25009
imp 25010 89
imp 24987 25011
all 25012
spec 902 17 4312
spec 25013 5 25014
spec 24973 1 25015
mp 860 25016 4312
mp 899 24946 25017
intro 25018
mp 24945 4312 25019
intro 25020
gen 25021
mp 905 4312 25022
intro 25023
dne 25024
intro 25025
gen 25026
mp 24933 24942 25027
gen 25028
mp 908 24928 25029
intro 25030
s 11692
+ 25032 1
= 25033 5704
imp 25034 89
all 25035
imp 25036 89
+ 5709 11692
= 17 25038
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 25037 25043
imp 25044 89
imp 25045 89
imp 16150 25046
imp 25047 89
imp 25048 89
imp 254 25049
imp 25050 89
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
all 25055
imp 25056 89
imp 25045 23948
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
all 25063
spec 23968 15930 23994
s 11701
+ 25066 1
= 25067 3434
imp 25068 89
all 25069
imp 25070 89
+ 3439 11701
= 17 25072
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
imp 25071 25077
imp 25078 89
imp 25079 89
imp 6221 25080
imp 25081 89
imp 25082 89
imp 254 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
all 25089
imp 25090 89
s 13707
+ 25092 1
= 25093 6283
imp 25094 89
all 25095
imp 25096 89
+ 6288 13707
= 17 25098
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
imp 25097 25103
imp 25104 89
imp 25105 89
imp 6280 25106
imp 25107 89
imp 25108 89
imp 254 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
= 274 4521
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
imp 4520 25122
imp 25123 89
imp 16555 25124
imp 3428 25125
all 25126
all 25127
= 112 25072
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
imp 25071 25133
imp 25134 89
imp 25135 89
imp 25128 25136
imp 25137 89
imp 25138 89
imp 24056 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
spec 25115 5 4312
spec 25142 1 4312
= 3915 24132
imp 25147 89
all 25148
imp 25149 89
+ 24137 3913
= 584 25151
imp 25152 89
all 25153
imp 25154 89
imp 25155 89
imp 25150 25156
imp 25157 89
spec 24185 11734 24189
mp 24149 25159 24198
= 4516 24155
imp 25161 89
all 25162
imp 25163 89
+ 24160 4514
= 591 25165
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
imp 25164 25170
imp 25171 89
imp 24218 25172
imp 24203 25173
= 5831 24234
imp 25175 89
all 25176
imp 25177 89
+ 24239 5829
= 762 25179
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
imp 25178 25184
imp 25185 89
imp 771 25186
imp 1008 25187
all 25188
spec 25189 5 4312
spec 25174 1 25190
mp 1079 25191 4312
mp 23943 25192 24412
mp 25158 25160 25193
intro 25194
mp 1079 25195 24434
mp 3927 4312 25196
intro 25197
* 17 1004
s 25199
+ 25200 1
= 25201 24442
imp 25202 89
all 25203
imp 25204 89
+ 24447 25199
= 274 25206
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 25205 25211
imp 25212 89
= 4516 24459
imp 25214 89
all 25215
imp 25216 89
+ 24464 4514
= 274 25218
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 25217 25223
imp 25224 89
subst 25225 584 1 24649 4312
subst 25213 591 5 24456 25226
mp 3927 4312 25227
intro 25228
mp 24130 25198 25229
intro 25230
dne 25231
intro 25232
intro 25233
gen 25234
gen 25235
mp 16150 4312 25236
mp 25045 25237 4312
intro 25238
mp 25048 24128 25239
intro 25240
mp 25051 25146 25241
intro 25242
mp 25144 25145 25243
intro 25244
intro 25245
mp 25058 4312 24673
intro 25247
dne 25248
mp 23947 25246 25249
intro 25250
mp 25045 4312 4312
intro 25252
intro 25253
mp 25058 4312 25254
intro 25255
dne 25256
mp 25045 25251 25257
intro 25258
mp 25059 25259 4312
mp 25117 4312 25260
intro 25261
gen 25262
mp 25061 4312 25263
intro 25264
dne 25265
mp 25091 4312 25266
intro 25267
gen 25268
mp 25064 25065 25269
intro 25270
dne 25271
intro 25272
mp 850 4312 24703
intro 25274
dne 25275
mp 751 25273 25276
intro 25277
mp 848 4312 4312
intro 25279
intro 25280
mp 850 4312 25281
intro 25282
dne 25283
mp 848 25278 25284
intro 25285
mp 851 4312 4312
intro 25287
intro 25288
mp 853 4312 25289
intro 25290
dne 25291
mp 851 25286 25292
intro 25293
mp 853 4312 16951
intro 25295
dne 25296
mp 254 25294 25297
intro 25298
mp 854 25299 4312
mp 25057 4312 25300
intro 25301
gen 25302
mp 856 4312 25303
intro 25304
dne 25305
mp 16147 4312 25306
intro 25307
gen 25308
mp 859 4312 25309
intro 25310
dne 25311
intro 25312
gen 25313
gen 25314
gen 25315
mp 903 25031 25316
intro 25317
* 373 591
s 25319
= 7 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 5
= 762 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
imp 25333 89
all 25334
imp 804 89
all 25336
imp 25337 89
= 1004 266
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 264 25343
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
all 25348
spec 410 584 4312
spec 25349 274 25350
spec 25338 5 25351
= 169 25320
imp 25353 89
all 25354
imp 25355 89
+ 25325 17
= 762 25357
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 25356 25362
imp 25363 89
* 633 762
s 25365
= 7 25366
imp 25367 89
all 25368
imp 25369 89
* 1 25366
+ 25371 5
= 795 25372
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
imp 25370 25377
imp 25378 89
* 633 584
s 25380
= 169 25381
imp 25382 89
all 25383
imp 25384 89
* 1 25381
+ 25386 17
= 591 25387
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
imp 25385 25392
imp 25393 89
= 7 25381
imp 25395 89
all 25396
imp 25397 89
+ 25386 5
= 591 25399
imp 25400 89
all 25401
imp 25402 89
imp 25403 89
imp 25398 25404
imp 25405 89
imp 25406 104
imp 25394 25407
* 635 591
s 25409
= 169 25410
imp 25411 89
all 25412
imp 25413 89
* 1 25410
+ 25415 17
= 762 25416
imp 25417 89
all 25418
imp 25419 89
imp 25420 89
imp 25414 25421
imp 25422 89
= 7 25410
imp 25424 89
all 25425
imp 25426 89
+ 25415 5
= 762 25428
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
imp 25427 25433
imp 25434 89
imp 25435 104
imp 25423 25436
all 25437
* 373 762
s 25439
= 169 25440
imp 25441 89
all 25442
imp 25443 89
* 1 25440
+ 25445 17
= 795 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25444 25451
imp 25452 89
= 7 25440
imp 25454 89
all 25455
imp 25456 89
+ 25445 5
= 795 25458
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 25457 25463
imp 25464 89
imp 25465 104
imp 25453 25466
all 25467
all 25468
= 1004 534
imp 25470 89
all 25471
imp 25472 89
imp 25473 89
imp 532 25474
imp 25475 89
= 1004 689
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
imp 688 25481
imp 25482 89
imp 25483 104
imp 25476 25484
all 25485
all 25486
all 25487
spec 702 274 4312
spec 25488 127 25489
spec 25469 17 25490
spec 25438 1 25491
spec 25408 5 25492
imp 25379 25406
imp 1687 25494
imp 755 24280
all 25496
spec 25497 17 4312
spec 25495 1 25498
mp 2021 25499 4312
mp 25333 25500 4312
mp 16670 25493 25501
mp 16840 25502 4312
subst 25379 1 5 25503 4312
mp 25364 4312 25504
intro 25505
gen 25506
mp 25335 25352 25507
intro 25508
dne 25509
intro 25510
intro 25511
intro 25512
gen 25513
gen 25514
gen 25515
gen 25516
gen 25517
gen 25518
gen 25519
mp 829 25318 25520
intro 25521
imp 436 358
imp 235 25523
all 25524
+ 5103 1
= 25526 5
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
imp 25525 25531
imp 25532 89
imp 25533 89
imp 235 25534
imp 25535 89
imp 25536 89
all 25537
= 5106 5
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 361 25543
imp 25544 89
imp 25545 89
imp 235 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
spec 371 113 4312
spec 25551 5 25552
imp 804 273
imp 1482 25554
all 25555
all 25556
imp 25557 89
imp 1535 25558
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 25563 89
all 25564
imp 25565 89
imp 771 722
imp 755 25567
all 25568
all 25569
imp 25570 89
all 25571
imp 9329 358
imp 235 25573
all 25574
imp 804 722
imp 1482 25576
all 25577
all 25578
imp 25579 89
all 25580
imp 25581 89
imp 2857 25582
imp 25575 25583
imp 235 25584
imp 24279 722
imp 583 25586
all 25587
all 25588
imp 25589 89
all 25590
imp 25591 89
imp 2760 25592
imp 361 25593
imp 235 25594
all 25595
= 1145 593
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
imp 590 25601
imp 25602 89
imp 25603 722
imp 583 25604
all 25605
all 25606
imp 25607 89
all 25608
imp 25609 89
imp 4388 25610
imp 361 25611
imp 235 25612
all 25613
all 25614
spec 735 127 4312
spec 25615 112 25616
spec 25596 17 25617
spec 25585 1 25618
mp 235 25619 4312
mp 25525 25620 4312
= 2248 5103
imp 25622 89
all 25623
imp 25624 89
= 1214 1881
imp 25626 89
all 25627
imp 25628 89
imp 25542 2857
imp 25629 25630
= 2756 17
imp 25632 89
all 25633
imp 25634 89
imp 108 2760
imp 25635 25636
all 25637
spec 125 127 4312
spec 25638 10497 25639
spec 25631 1 25640
= 10497 10497
spec 25623 5 4312
refl 10497
law 25644
mp 25642 25643 25645
intro 25646
mp 25625 25641 25647
mp 25530 25648 4312
mp 2252 25621 25649
imp 24279 273
imp 1079 25651
all 25652
all 25653
imp 25654 89
imp 17161 25655
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
= 634 23834
imp 25664 89
all 25665
imp 25666 89
* 1 23834
+ 25668 127
= 5 25669
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
imp 25667 25674
imp 25675 89
= 127 23936
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 23934 25681
imp 25682 89
= 112 23936
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 23934 25688
imp 25689 89
imp 25683 25690
imp 1482 25691
all 25692
all 25693
imp 25694 89
imp 25676 25695
imp 25696 89
imp 25697 89
all 25698
imp 9329 488
imp 235 25700
all 25701
= 8 584
imp 25703 89
all 25704
imp 25705 89
imp 25706 569
imp 235 25707
all 25708
s 11561
= 169 25710
imp 25711 89
all 25712
imp 25713 89
* 1 25710
+ 25715 17
= 5 25716
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
imp 25714 25721
imp 25722 89
= 274 593
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
imp 590 25728
imp 25729 89
imp 25730 607
imp 1079 25731
all 25732
all 25733
imp 25734 89
imp 25723 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 354 25740
imp 25709 25741
imp 565 25742
imp 354 440
imp 235 25744
all 25745
= 5 16833
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
imp 16832 25751
imp 25752 89
= 584 764
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 761 25758
imp 25759 89
= 112 764
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 761 25765
imp 25766 89
imp 25760 25767
imp 583 25768
all 25769
all 25770
imp 25771 89
imp 25753 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 436 25777
imp 25746 25778
imp 432 25779
all 25780
spec 623 1 4312
spec 622 5 25782
spec 25781 112 25783
spec 25743 17 25784
mp 319 25785 4312
mp 25702 25786 4312
= 5106 17
imp 25788 89
all 25789
imp 25790 89
= 113 1881
imp 25792 89
all 25793
imp 25794 89
= 128 12886
imp 25796 89
all 25797
imp 25798 89
+ 12886 1
= 25800 5
imp 25801 89
all 25802
imp 25803 89
imp 25804 707
imp 25799 25805
imp 108 2252
imp 9381 25807
all 25808
spec 125 17 4312
spec 25809 5103 25810
spec 25806 5 25811
+ 17 274
= 25813 5103
spec 25793 274 4312
spec 9145 274 9146
mp 25814 25815 25816
intro 25817
mp 25795 25812 25818
mp 25791 25819 4312
mp 117 25787 25820
= 3330 1050
imp 25822 89
all 25823
imp 25824 89
+ 1055 584
= 17 25826
imp 25827 89
all 25828
imp 25829 89
imp 25830 89
imp 25825 25831
imp 25832 89
imp 24302 273
imp 1044 25834
all 25835
all 25836
imp 25837 89
imp 25833 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
spec 25844 1 4312
imp 804 25690
imp 1482 25848
all 25849
all 25850
imp 25851 89
imp 25676 25852
imp 25853 89
spec 25658 17 4312
mp 25676 4312 4312
= 274 24211
imp 25857 89
all 25858
imp 25859 89
imp 25860 89
imp 24209 25861
imp 25862 89
= 127 24211
imp 25864 89
all 25865
imp 25866 89
imp 25867 89
imp 24209 25868
imp 25869 89
imp 25863 25870
imp 5046 25871
= 274 764
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
imp 761 25877
imp 25878 89
imp 25760 25879
imp 1044 25880
all 25881
spec 25882 5 4312
spec 25872 1 25883
mp 1482 25884 4312
* 373 795
s 25886
= 7 25887
imp 25888 89
all 25889
imp 25890 89
* 1 25887
+ 25892 5
= 1004 25893
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 25891 25898
imp 25899 89
imp 25900 25863
imp 5046 25901
imp 24302 25760
imp 1044 25903
all 25904
spec 25905 5 4312
spec 25902 1 25906
mp 1482 25907 4312
mp 804 25908 4312
mp 25683 25885 25909
intro 25910
intro 25911
gen 25912
gen 25913
mp 25851 25856 25914
intro 25915
mp 25854 25855 25916
intro 25917
mp 25660 25847 25918
intro 25919
intro 25920
mp 25694 4312 4312
intro 25922
intro 25923
mp 25696 4312 25924
intro 25925
dne 25926
mp 25694 25921 25927
intro 25928
intro 25856
intro 25930
mp 25696 4312 25931
intro 25932
dne 25933
mp 25676 25929 25934
intro 25935
mp 25697 25936 4312
mp 25846 4312 25937
intro 25938
gen 25939
mp 25699 25821 25940
intro 25941
dne 25942
mp 25663 4312 25943
intro 25944
gen 25945
mp 25572 25650 25946
intro 25947
dne 25948
intro 25949
mp 25530 4312 4312
intro 25951
intro 25952
mp 25532 4312 25953
intro 25954
dne 25955
mp 25530 25950 25956
intro 25957
mp 25525 4312 4312
intro 25959
intro 25960
mp 25532 4312 25961
intro 25962
dne 25963
mp 25525 25958 25964
intro 25965
mp 25533 4312 4312
intro 25967
intro 25968
mp 25535 4312 25969
intro 25970
dne 25971
mp 25533 25966 25972
intro 25973
mp 235 4312 4312
intro 25975
intro 25976
mp 25535 4312 25977
intro 25978
dne 25979
mp 235 25974 25980
intro 25981
mp 25536 25982 4312
mp 25566 4312 25983
intro 25984
gen 25985
mp 25538 25553 25986
intro 25987
dne 25988
gen 25989
gen 25990
gen 25991
gen 25992
mp 788 25522 25993
intro 25994
imp 771 25690
imp 15065 25996
all 25997
all 25998
imp 25999 89
all 26000
imp 26001 89
imp 354 26002
all 26003
spec 26003 5 4312
spec 92 5 4312
mp 18960 26005 26006
intro 26007
= 169 633
imp 26009 89
all 26010
imp 26011 89
imp 26012 25996
all 26013
all 26014
imp 26015 89
all 26016
imp 26017 89
imp 495 26018
imp 26003 26019
all 26020
imp 258 723
all 26022
all 26023
imp 26024 89
all 26025
imp 26026 89
imp 15246 26027
ind 26003
= 0 266
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
imp 264 26034
imp 26035 89
imp 23943 26036
imp 258 26037
all 26038
all 26039
spec 26025 0 4312
mp 26040 26041 24917
intro 26042
intro 26043
mp 26028 26029 26044
mp 354 4312 4312
imp 804 607
imp 5636 26047
all 26048
all 26049
imp 26050 89
all 26051
imp 26052 89
imp 24218 89
all 26054
imp 771 89
all 26056
imp 26057 89
= 795 266
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
imp 264 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
all 26068
spec 410 274 4312
spec 26069 127 26070
spec 26058 5 26071
imp 24279 25767
imp 865 26073
all 26074
all 26075
imp 26076 89
all 26077
imp 26078 89
* 633 274
s 26080
= 169 26081
imp 26082 89
all 26083
imp 26084 89
* 1 26081
+ 26086 17
= 5 26087
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 26085 26092
imp 26093 89
imp 25879 25767
imp 755 26095
all 26096
all 26097
imp 26098 89
imp 26094 26099
imp 26100 89
imp 26101 89
all 26102
= 59 584
imp 26104 89
all 26105
imp 26106 89
imp 9329 26107
imp 235 26108
all 26109
* 635 584
s 26111
= 169 26112
imp 26113 89
all 26114
imp 26115 89
* 1 26112
+ 26117 17
= 5 26118
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
imp 26116 26123
imp 26124 89
= 584 797
imp 26126 89
all 26127
imp 26128 89
imp 26129 89
imp 794 26130
imp 26131 89
= 112 797
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
imp 794 26137
imp 26138 89
imp 26132 26139
imp 1482 26140
all 26141
all 26142
imp 26143 89
imp 26125 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
imp 9329 26149
imp 26110 26150
imp 4438 26151
= 59 591
imp 26153 89
all 26154
imp 26155 89
imp 354 26156
imp 235 26157
all 26158
= 5 25357
imp 26160 89
all 26161
imp 26162 89
imp 26163 89
imp 25356 26164
imp 26165 89
= 591 24272
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
imp 24270 26171
imp 26172 89
= 112 24272
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
imp 24270 26178
imp 26179 89
imp 26173 26180
imp 583 26181
all 26182
all 26183
imp 26184 89
imp 26166 26185
imp 26186 89
imp 26187 89
all 26188
imp 26189 89
imp 25706 26190
imp 26159 26191
imp 4513 26192
all 26193
= 762 593
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 590 26199
imp 26200 89
imp 26201 607
imp 583 26202
all 26203
all 26204
imp 26205 89
imp 579 26206
imp 26207 89
imp 26208 89
all 26209
imp 26210 89
imp 354 26211
imp 572 26212
imp 565 26213
all 26214
all 26215
spec 623 5 4312
spec 26216 112 26217
spec 26194 17 26218
spec 26152 1 26219
mp 432 26220 4312
= 8 591
imp 26222 89
all 26223
imp 26224 89
imp 26225 26107
imp 235 26226
spec 26227 1 4312
mp 235 26228 4312
imp 2252 108
imp 9376 26230
spec 125 1 4312
spec 124 112 26232
spec 26231 274 26233
mp 436 26234 4312
mp 15458 26235 4312
mp 25706 26229 26236
intro 26237
intro 26238
gen 26239
mp 443 26221 26240
imp 4388 108
imp 24419 26242
spec 124 584 26232
spec 26243 112 26244
* 633 591
s 26246
= 7 26247
imp 26248 89
all 26249
imp 26250 89
* 1 26247
+ 26252 5
= 762 26253
imp 26254 89
all 26255
imp 26256 89
imp 26257 89
imp 26251 26258
imp 26259 89
= 8 762
imp 26261 89
all 26262
imp 26263 89
imp 26260 26264
= 8 795
imp 26266 89
all 26267
imp 26268 89
imp 804 26269
all 26270
= 8 1004
imp 26272 89
all 26273
imp 26274 89
imp 25345 26275
all 26276
all 26277
spec 628 584 4312
spec 26278 274 26279
spec 26271 17 26280
spec 26265 1 26281
mp 24218 26282 4312
mp 26225 26245 26283
mp 7871 26284 4312
mp 436 26241 26285
imp 24302 26139
imp 2433 26287
all 26288
all 26289
imp 26290 89
all 26291
imp 26292 89
spec 26291 1 4312
= 5 274
imp 26295 89
= 584 25458
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
imp 25457 26301
imp 26302 89
= 127 25458
imp 26304 89
all 26305
imp 26306 89
imp 26307 89
imp 25457 26308
imp 26309 89
imp 26303 26310
imp 4991 26311
= 274 24272
imp 26313 89
all 26314
imp 26315 89
imp 26316 89
imp 24270 26317
imp 26318 89
imp 26173 26319
imp 1079 26320
all 26321
spec 26322 5 4312
spec 26312 1 26323
mp 755 26324 4312
* 373 1004
s 26326
= 7 26327
imp 26328 89
all 26329
imp 26330 89
* 1 26327
+ 26332 5
= 1145 26333
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
imp 26331 26338
imp 26339 89
imp 26340 26303
imp 4991 26341
imp 24326 26173
imp 1079 26343
all 26344
spec 26345 5 4312
spec 26342 1 26346
mp 755 26347 4312
mp 24279 26348 4312
mp 25879 26325 26349
intro 26350
spec 24422 274 24423
spec 24429 274 24430
mp 865 26353 4312
mp 13913 26352 26354
mp 26296 26355 4312
mp 755 26351 26356
mp 25767 4312 26357
intro 26358
* 6 762
s 26360
= 169 26361
imp 26362 89
all 26363
imp 26364 89
* 1 26361
+ 26366 17
= 127 26367
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
imp 26365 26372
imp 26373 89
subst 13906 5 274 4312 13945
* 861 795
s 26376
= 7 26377
imp 26378 89
all 26379
imp 26380 89
* 1 26377
+ 26382 5
= 1004 26383
imp 26384 89
all 26385
imp 26386 89
imp 26387 89
imp 26381 26388
imp 26389 89
* 1048 762
s 26391
= 7 26392
imp 26393 89
all 26394
imp 26395 89
* 1 26392
+ 26397 5
= 127 26398
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
imp 26396 26403
imp 26404 89
= 634 26377
imp 26406 89
all 26407
imp 26408 89
+ 26382 127
= 1004 26410
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 26409 26415
imp 26416 89
* 1048 1004
s 26418
= 1012 26419
imp 26420 89
all 26421
imp 26422 89
* 1 26419
+ 26424 274
= 1145 26425
imp 26426 89
all 26427
imp 26428 89
imp 26429 89
imp 26423 26430
imp 26431 89
= 7 26419
imp 26433 89
all 26434
imp 26435 89
+ 26424 5
= 1145 26437
imp 26438 89
all 26439
imp 26440 89
imp 26441 89
imp 26436 26442
imp 26443 89
imp 26444 5210
imp 26432 26445
* 1013 1145
s 26447
= 169 26448
imp 26449 89
all 26450
imp 26451 89
* 1 26448
+ 26453 17
= 1266 26454
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 26452 26459
imp 26460 89
= 7 26448
imp 26462 89
all 26463
imp 26464 89
+ 26453 5
= 1266 26466
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
imp 26465 26471
imp 26472 89
imp 26473 104
imp 26461 26474
all 26475
* 373 1266
s 26477
= 169 26478
imp 26479 89
all 26480
imp 26481 89
* 1 26478
+ 26483 17
= 1229 26484
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
imp 26482 26489
imp 26490 89
= 7 26478
imp 26492 89
all 26493
imp 26494 89
+ 26483 5
= 1229 26496
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
imp 26495 26501
imp 26502 89
imp 26503 104
imp 26491 26504
all 26505
all 26506
= 1258 534
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
imp 532 26512
imp 26513 89
= 1258 689
imp 26515 89
all 26516
imp 26517 89
imp 26518 89
imp 688 26519
imp 26520 89
imp 26521 104
imp 26514 26522
all 26523
all 26524
all 26525
spec 702 795 4312
spec 26526 762 26527
spec 26507 274 26528
spec 26476 112 26529
spec 26446 1 26530
mp 26417 26531 4312
mp 26390 26532 4312
subst 26405 112 1 26533 4312
intro 26534
* 6 1004
s 26536
= 169 26537
imp 26538 89
all 26539
imp 26540 89
* 1 26537
+ 26542 17
= 1145 26543
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
imp 26541 26548
imp 26549 89
subst 22725 274 5 26375 22786
subst 26550 5 274 26551 4312
mp 26390 26535 26552
subst 26374 274 5 26375 26553
mp 25767 4312 26554
intro 26555
mp 26296 26359 26556
intro 26557
dne 26558
intro 26559
intro 26560
gen 26561
gen 26562
mp 26076 26294 26563
intro 26564
intro 26565
mp 26098 4312 4312
intro 26567
intro 26568
mp 26100 4312 26569
intro 26570
dne 26571
mp 26098 26566 26572
intro 26573
mp 26094 4312 4312
intro 26575
intro 26576
mp 26100 4312 26577
intro 26578
dne 26579
mp 26094 26574 26580
intro 26581
mp 26101 26582 4312
mp 26293 4312 26583
intro 26584
gen 26585
mp 26103 26286 26586
intro 26587
dne 26588
mp 26079 4312 26589
intro 26590
gen 26591
mp 26055 26072 26592
intro 26593
dne 26594
mp 26053 4312 26595
intro 26596
gen 26597
mp 26001 26046 26598
intro 26599
dne 26600
intro 26601
= 25 168
imp 26603 89
all 26604
imp 26605 89
imp 186 108
imp 26606 26607
spec 124 193 26232
spec 26608 17 26609
spec 102 1 4312
mp 102 26610 26611
mp 495 26612 4312
mp 354 26602 26613
intro 26614
intro 26615
gen 26616
mp 26021 26045 26617
mp 26004 26008 26618
intro 26619
intro 26620
intro 26621
gen 26622
gen 26623
gen 26624
gen 26625
mp 736 25995 26626
intro 26627
+ 542 5
= 26629 274
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 688 26634
imp 26635 89
+ 542 17
= 26637 274
imp 26638 89
all 26639
imp 26640 89
imp 26641 89
imp 532 26642
imp 26643 89
= 737 26081
imp 26645 89
all 26646
imp 26647 89
* 26081 1
+ 26649 112
= 26650 584
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
imp 26648 26655
imp 26656 89
= 7 26081
imp 26658 89
all 26659
imp 26660 89
+ 26649 5
= 26662 584
imp 26663 89
all 26664
imp 26665 89
imp 26666 89
imp 26661 26667
imp 26668 89
imp 26669 7316
imp 26657 26670
* 26112 1
+ 26672 17
= 26673 591
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 26116 26678
imp 26679 89
= 7 26112
imp 26681 89
all 26682
imp 26683 89
+ 26672 5
= 26685 591
imp 26686 89
all 26687
imp 26688 89
imp 26689 89
imp 26684 26690
imp 26691 89
imp 26692 104
imp 26680 26693
all 26694
= 659 762
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
imp 658 26700
imp 26701 89
= 379 762
imp 26703 89
all 26704
imp 26705 89
imp 26706 89
imp 377 26707
imp 26708 89
imp 26709 104
imp 26702 26710
all 26711
all 26712
spec 678 127 4312
spec 26713 259 26714
spec 26695 5 26715
spec 26671 1 26716
+ 26086 5
= 584 26718
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
imp 26661 26723
imp 26724 89
imp 26725 26669
* 586 1
+ 26727 5
= 26728 591
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
imp 590 26733
imp 26734 89
imp 600 26735
all 26736
= 762 266
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
imp 264 26742
imp 26743 89
= 393 762
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 264 26749
imp 26750 89
imp 26744 26751
all 26752
all 26753
spec 683 127 4312
spec 26754 112 26755
spec 26737 17 26756
spec 26726 5 26757
mp 541 26758 4312
mp 26644 26717 26759
spec 26726 1 26757
mp 696 26761 4312
mp 26636 26760 26762
intro 26763
intro 26764
gen 26765
gen 26766
gen 26767
gen 26768
gen 26769
mp 703 26628 26770
intro 26771
mp 264 4312 4312
intro 26773
intro 26774
mp 272 4312 26775
intro 26776
dne 26777
mp 264 4312 26778
mp 270 4312 4312
intro 26780
intro 26781
mp 272 4312 26782
intro 26783
dne 26784
spec 26639 1 4312
* 500 5
+ 26787 17
= 26788 1
subst 22790 127 266 4312 22895
= 26788 42
= 542 533
spec 66 260 4312
spec 26792 1 26793
refl 393
law 26795
subst 26791 392 265 26794 26796
subst 26789 266 127 26790 26797
mp 394 26786 26798
intro 26799
mp 26641 4312 26800
intro 26801
gen 26802
mp 269 26785 26803
intro 26804
dne 26805
mp 397 26779 26806
intro 26807
intro 26808
gen 26809
gen 26810
gen 26811
gen 26812
mp 684 26772 26813
intro 26814
imp 645 89
all 26816
+ 640 17
= 641 26818
= 5146 9144
imp 26820 19204
spec 22880 17 22881
spec 26821 640 26822
+ 9563 127
= 26824 1
+ 19663 112
+ 9563 112
= 26826 26827
imp 354 7316
imp 121 26829
spec 214 5 4312
spec 26830 1 26831
= 737 635
imp 26833 89
all 26834
imp 26835 89
+ 1486 112
= 26837 584
+ 19663 127
= 26839 584
imp 26840 204
imp 26838 26841
imp 17863 26842
+ 1083 127
= 26844 591
+ 20583 274
= 26846 591
imp 26847 204
imp 26845 26848
imp 17963 26849
all 26850
= 3330 1013
imp 26852 89
all 26853
imp 26854 89
+ 1049 274
= 26856 762
+ 20428 17
= 26858 762
imp 26859 204
imp 26857 26860
imp 26855 26861
all 26862
all 26863
+ 1014 112
= 26865 795
* 1013 1
+ 26867 17
= 26868 795
imp 26869 204
imp 26866 26870
imp 18565 26871
all 26872
all 26873
all 26874
= 641 1004
= 644 1004
imp 26877 204
imp 26876 26878
imp 639 26879
all 26880
all 26881
all 26882
all 26883
spec 653 274 4312
spec 26884 127 26885
spec 26875 17 26886
spec 26864 112 26887
spec 26851 1 26888
spec 26843 5 26889
mp 26836 26890 4312
mp 645 26891 4312
mp 642 26892 4312
mp 108 26832 26893
= 26824 584
= 26826 584
imp 26896 354
imp 26895 26897
imp 11264 26898
+ 1083 274
= 26900 591
+ 20583 127
= 26902 591
imp 26903 204
imp 26901 26904
imp 18397 26905
all 26906
+ 1049 584
= 26908 762
imp 26909 26860
imp 18467 26910
all 26911
all 26912
spec 26875 112 26886
spec 26913 17 26914
spec 26907 5 26915
spec 26899 1 26916
mp 639 26917 4312
mp 642 26918 4312
mp 645 26919 4312
mp 204 26894 26920
subst 13906 5 1 26921 13945
subst 7320 1 5 26922 7357
refl 26818
law 26924
subst 26828 5 1 26923 26925
= 1 26837
refl 644
law 26928
subst 26927 644 274 4312 26929
subst 22774 644 26818 26926 26930
subst 26825 274 26818 26931 4312
mp 26819 26823 26932
mp 5209 4312 26933
intro 26934
gen 26935
mp 26817 4312 26936
intro 26937
dne 26938
mp 37 4312 26939
intro 26940
gen 26941
mp 662 4312 26942
intro 26943
dne 26944
intro 26945
mp 670 4312 4312
intro 26947
intro 26948
mp 672 4312 26949
intro 26950
dne 26951
mp 670 26946 26952
intro 26953
mp 377 4312 4312
intro 26955
intro 26956
mp 672 4312 26957
intro 26958
dne 26959
mp 377 26954 26960
intro 26961
mp 673 26962 4312
intro 26963
mp 663 4312 4312
intro 26965
intro 26966
mp 665 4312 26967
intro 26968
dne 26969
mp 663 26964 26970
intro 26971
mp 658 4312 4312
intro 26973
intro 26974
mp 665 4312 26975
intro 26976
dne 26977
mp 658 26972 26978
intro 26979
mp 666 26980 4312
intro 26981
intro 26982
gen 26983
gen 26984
gen 26985
gen 26986
mp 679 26815 26987
intro 26988
s 26824
+ 26990 1
= 26991 26824
imp 26992 89
all 26993
imp 26994 89
spec 181 641 4312
+ 26837 1
= 26997 26824
imp 26998 89
all 26999
imp 27000 89
= 26991 26837
imp 27002 89
all 27003
imp 27004 89
+ 9565 274
s 27006
+ 27007 1
+ 16087 127
= 27008 27009
imp 27010 89
all 27011
imp 27012 89
+ 27009 1
= 27014 5
imp 27015 89
all 27016
imp 27017 89
= 27008 5
imp 27019 89
all 27020
imp 27021 89
imp 27018 27022
imp 27013 27023
* 1048 127
+ 27025 584
s 27026
+ 27027 1
= 27028 17
imp 27029 89
all 27030
imp 27031 89
= 27028 5
imp 27033 89
all 27034
imp 27035 89
imp 108 27036
imp 27032 27037
all 27038
s 641
spec 125 27040 4312
spec 27039 644 27041
spec 27024 641 27042
+ 9563 635
+ 27044 1
= 27045 26837
imp 27046 89
all 27047
imp 27048 89
= 26991 27044
imp 27050 89
all 27051
imp 27052 89
+ 9565 861
= 27008 27054
imp 27055 89
all 27056
imp 27057 89
+ 27054 1
= 27059 5
imp 27060 89
all 27061
imp 27062 89
imp 27063 27022
imp 27058 27064
+ 640 633
spec 27039 27066 27041
spec 27065 644 27067
+ 9563 633
+ 27069 1
= 27070 27044
imp 27071 89
all 27072
imp 27073 89
= 26991 27069
imp 27075 89
all 27076
imp 27077 89
+ 9565 635
= 27008 27079
imp 27080 89
all 27081
imp 27082 89
+ 27079 1
= 27084 5
imp 27085 89
all 27086
imp 27087 89
imp 27088 27022
imp 27083 27089
+ 640 373
spec 27039 27091 27041
spec 27090 27066 27092
= 27040 27091
= 26990 1
imp 27095 27022
spec 110 27040 4312
spec 27096 27091 27097
= 1 27069
addS 640 112
law 27100
refl 27091
law 27102
subst 27099 27091 27040 27101 27103
mp 27094 27098 27104
mp 27078 27093 27105
+ 9563 1
= 27107 9563
imp 27108 89
all 27109
imp 27110 89
+ 9565 1
= 27112 9565
imp 27113 89
all 27114
imp 27115 89
+ 9565 5
= 27084 27117
imp 27118 89
all 27119
imp 27120 89
imp 5753 27121
imp 27116 27122
+ 27025 1
= 27124 27025
imp 27125 89
all 27126
imp 27127 89
+ 27025 17
+ 27129 1
+ 27025 5
= 27130 27131
imp 27132 89
all 27133
imp 27134 89
imp 108 27135
imp 27128 27136
all 27137
+ 10548 1
= 27139 112
imp 27140 89
all 27141
imp 27142 89
+ 10548 17
+ 27144 1
= 27145 135
imp 27146 89
all 27147
imp 27148 89
imp 108 27149
imp 27143 27150
all 27151
all 27152
spec 144 640 4312
spec 27153 640 27154
spec 27138 373 27155
spec 27123 633 27156
spec 92 640 4312
mp 27111 27157 27158
mp 639 27159 4312
mp 27074 27106 27160
mp 27053 27068 27161
+ 1486 1
= 27163 26837
imp 27164 89
all 27165
imp 27166 89
= 27045 1486
imp 27168 89
all 27169
imp 27170 89
= 27059 16087
imp 27172 89
all 27173
imp 27174 89
= 16088 5
imp 27176 89
all 27177
imp 27178 89
imp 27179 27063
imp 27175 27180
+ 27025 1048
+ 27182 1
= 27183 17
imp 27184 89
all 27185
imp 27186 89
= 27183 5
imp 27188 89
all 27189
imp 27190 89
imp 108 27191
imp 27187 27192
all 27193
spec 125 27066 4312
spec 27194 643 27195
spec 27181 644 27196
* 635 168
+ 27198 1
= 27199 1486
imp 27200 89
all 27201
imp 27202 89
= 27045 27198
imp 27204 89
all 27205
imp 27206 89
* 861 373
= 27059 27208
imp 27209 89
all 27210
imp 27211 89
+ 27208 1
= 27213 5
imp 27214 89
all 27215
imp 27216 89
imp 27217 27063
imp 27212 27218
* 633 6
spec 27194 27220 27195
spec 27219 643 27221
= 27066 27220
= 27044 1
imp 27224 27063
spec 110 27066 4312
spec 27225 27220 27226
= 1 27198
mulS 633 5
law 27229
refl 27220
law 27231
subst 27228 27220 27066 27230 27232
mp 27223 27227 27233
mp 27207 27222 27234
= 27213 1083
imp 27236 89
all 27237
imp 27238 89
imp 3888 27239
imp 16877 27240
= 1207 1048
imp 27242 89
all 27243
imp 27244 89
= 16096 1049
imp 27246 89
all 27247
imp 27248 89
imp 108 27249
imp 27245 27250
all 27251
* 1013 17
+ 27253 1
= 27254 148
imp 27255 89
all 27256
imp 27257 89
imp 108 27258
imp 8469 27259
all 27260
all 27261
spec 157 633 4312
spec 27262 633 27263
spec 27252 6 27264
spec 27241 1 27265
mp 16873 27266 16910
mp 186 27267 4312
mp 27203 27235 27268
mp 27171 27197 27269
= 644 644
spec 27165 17 4312
mp 27271 27272 26929
intro 27273
mp 27167 27270 27274
mp 27049 27162 27275
mp 27005 27043 27276
= 644 641
= 26837 1
imp 27279 27018
spec 110 644 4312
spec 27280 641 27281
= 1 26824
refl 641
law 27284
subst 27283 641 274 4312 27285
subst 27279 274 641 27286 4312
mp 27278 27282 27287
mp 27001 27277 27288
mp 26995 26996 27289
intro 27290
mp 186 27291 23387
intro 27292
dne 27293
intro 27294
intro 27295
intro 27296
gen 27297
gen 27298
gen 27299
gen 27300
gen 27301
gen 27302
mp 654 26989 27303
intro 27304
imp 7320 89
spec 210 1 4312
spec 209 5 27307
mp 204 27308 23768
subst 7320 1 5 4312 7357
mp 104 7319 27310
mp 108 4312 27311
intro 27312
mp 27306 27309 27313
intro 27314
gen 27315
gen 27316
mp 632 27305 27317
intro 27318
+ 5 265
= 27320 127
spec 9374 265 4312
* 5 500
+ 17 27323
= 27324 1
spec 7547 265 7548
subst 27325 266 127 26790 27326
mp 27321 27322 27327
intro 27328
mp 9376 4312 27329
intro 27330
gen 27331
mp 269 26785 27332
intro 27333
dne 27334
intro 27335
gen 27336
gen 27337
gen 27338
gen 27339
mp 629 27319 27340
intro 27341
* 6 274
s 27343
* 27344 1
* 26081 17
s 27346
= 27345 27347
imp 27348 89
all 27349
imp 27350 89
imp 2654 27351
all 27352
imp 27353 89
all 27354
imp 204 440
imp 235 27356
all 27357
* 6 584
s 27359
* 27360 1
* 24205 17
s 27362
= 27361 27363
imp 27364 89
all 27365
imp 27366 89
imp 495 27367
all 27368
imp 27369 89
all 27370
imp 27371 89
imp 27358 27372
imp 432 27373
spec 514 17 4312
spec 27374 5 27375
mp 565 27376 4312
mp 572 27377 4312
+ 26086 112
= 5 27379
imp 27380 89
all 27381
imp 27382 89
imp 27383 89
imp 26648 27384
imp 27385 89
imp 771 25767
imp 755 27387
all 27388
all 27389
imp 27390 89
imp 27386 27391
imp 27392 89
imp 27393 89
all 27394
imp 27395 89
s 26787
* 499 274
+ 27398 17
* 27397 27399
+ 274 27400
= 27401 534
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
imp 532 27406
imp 27407 89
* 26112 112
s 27409
* 26111 591
+ 27411 127
* 27410 27412
+ 591 27413
= 27414 593
imp 27415 89
all 27416
imp 27417 89
imp 27418 89
imp 590 27419
imp 27420 89
imp 600 27421
imp 583 27422
all 27423
all 27424
imp 27425 89
imp 27408 27426
imp 27427 89
s 392
* 259 127
+ 27430 5
* 27429 27431
+ 127 27432
spec 27394 27433 4312
= 25 499
imp 27435 89
all 27436
imp 27437 89
imp 121 24428
spec 175 5 4312
spec 27439 259 27440
= 128 499
imp 27442 89
all 27443
imp 27444 89
imp 2252 121
imp 17783 27446
imp 108 707
imp 14056 27448
all 27449
spec 125 5 4312
spec 27450 112 27451
spec 27447 259 27452
mp 14051 27453 4312
+ 24106 1
= 27455 499
imp 27456 89
all 27457
imp 27458 89
= 128 24106
imp 27460 89
all 27461
imp 27462 89
* 51 274
= 2248 27464
imp 27465 89
all 27466
imp 27467 89
+ 27464 1
= 27469 5
imp 27470 89
all 27471
imp 27472 89
imp 27473 2252
imp 27468 27474
spec 4655 10513 4656
spec 27475 259 27476
= 112 10513
spec 7407 10513 7408
= 1 24106
spec 56 112 4312
refl 10513
law 27482
subst 27480 10513 112 27481 27483
mp 27478 27479 27484
mp 27463 27477 27485
= 27469 640
imp 27487 89
all 27488
imp 27489 89
imp 2252 27490
imp 19530 27491
= 231 635
imp 27493 89
all 27494
imp 27495 89
+ 7551 1
= 27497 1486
imp 27498 89
all 27499
imp 27500 89
imp 108 27501
imp 27496 27502
all 27503
= 27497 148
imp 27505 89
all 27506
imp 27507 89
imp 108 27508
imp 565 27509
all 27510
all 27511
spec 157 51 4312
spec 27512 168 27513
spec 27504 112 27514
spec 27492 112 27515
mp 19526 27516 8949
spec 92 112 4312
mp 18675 27517 27518
mp 27459 27486 27519
mp 27445 27454 27520
mp 27438 27441 27521
mp 532 4312 27522
* 1 27431
+ 27524 127
* 27525 260
+ 27526 5
= 27433 27527
spec 27403 27525 4312
s 542
* 27530 27399
+ 274 27531
* 1 27399
+ 27533 274
* 27534 500
+ 27535 17
= 27532 27536
s 26649
* 26080 584
+ 27539 5
* 27538 27540
+ 584 27541
* 1 27540
+ 27543 584
* 27544 26081
+ 27545 5
= 27542 27546
all 27547
s 26672
* 26111 17
+ 27550 5
* 27549 27551
+ 17 27552
* 1 27551
+ 27554 17
* 27555 26112
+ 27556 5
= 27553 27557
all 27558
all 27559
spec 527 259 4312
spec 27560 127 27561
spec 27548 5 27562
spec 27537 1 27563
mp 27528 27529 27564
intro 27565
mp 27405 27523 27566
intro 27567
mp 27408 4312 27568
= 26727 27413
imp 27570 89
all 27571
imp 27572 89
* 25320 1
= 27574 5
imp 27575 89
all 27576
imp 27577 89
= 13818 25357
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
imp 25356 27583
imp 27584 89
imp 27578 27585
imp 25364 27586
+ 27539 112
* 27347 27588
= 169 25366
imp 27590 89
all 27591
imp 27592 89
+ 25371 17
= 795 27594
imp 27595 89
all 27596
imp 27597 89
imp 27598 89
imp 27593 27599
imp 27600 89
* 25366 1
= 27602 5
imp 27603 89
all 27604
imp 27605 89
+ 795 5
= 27607 27594
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
imp 27593 27612
imp 27613 89
imp 27606 27614
imp 27601 27615
all 27616
= 169 25887
imp 27618 89
all 27619
imp 27620 89
+ 25892 17
= 1004 27622
imp 27623 89
all 27624
imp 27625 89
imp 27626 89
imp 27621 27627
imp 27628 89
* 25887 1
= 27630 5
imp 27631 89
all 27632
imp 27633 89
+ 1004 5
= 27635 27622
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
imp 27621 27640
imp 27641 89
imp 27634 27642
imp 27629 27643
all 27644
all 27645
= 1145 534
imp 27647 89
all 27648
imp 27649 89
imp 27650 89
imp 532 27651
imp 27652 89
+ 1145 5
= 27654 534
imp 27655 89
all 27656
imp 27657 89
imp 27658 89
imp 532 27659
imp 27660 89
imp 546 27661
imp 27653 27662
all 27663
all 27664
all 27665
spec 560 584 4312
spec 27666 274 27667
spec 27646 5 27668
spec 27617 1 27669
spec 27587 27589 27670
mp 600 27671 4312
= 26727 27410
imp 27673 89
all 27674
imp 27675 89
* 861 591
s 27677
* 27678 127
s 27679
= 27574 27680
imp 27681 89
all 27682
imp 27683 89
* 27680 5
= 27574 27685
imp 27686 89
all 27687
imp 27688 89
imp 27684 27689
= 27602 17
imp 27691 89
all 27692
imp 27693 89
= 27602 69
imp 27695 89
all 27696
imp 27697 89
imp 27694 27698
all 27699
spec 339 27344 4312
spec 27700 27347 27701
spec 27690 27588 27702
* 6 591
s 27704
* 27705 1
= 27706 27680
imp 27707 89
all 27708
imp 27709 89
imp 2852 27710
spec 27711 5 4312
mp 583 27712 4312
mp 27676 27703 27713
mp 27573 27672 27714
intro 27715
intro 27716
gen 27717
gen 27718
mp 27425 27569 27719
intro 27720
mp 27428 27434 27721
intro 27722
mp 27396 4312 27723
intro 27724
gen 27725
mp 27355 27378 27726
intro 27727
dne 27728
intro 27729
intro 27730
intro 27731
gen 27732
gen 27733
gen 27734
gen 27735
mp 624 27342 27736
intro 27737
mp 532 4312 4312
intro 27739
intro 27740
mp 540 4312 27741
intro 27742
dne 27743
mp 532 4312 27744
mp 538 4312 4312
intro 27746
intro 27747
mp 540 4312 27748
intro 27749
dne 27750
= 4065 27379
imp 27752 89
all 27753
imp 27754 89
= 26649 17
imp 27756 89
all 27757
+ 26117 127
= 1577 27759
imp 27760 89
all 27761
imp 27762 89
* 8 26081
+ 27764 112
= 4065 27765
spec 27761 8 4312
* 18 26112
+ 27768 127
= 9144 27769
* 5 26081
+ 27771 112
subst 22612 584 27772 4312 22721
* 17 26112
+ 27774 127
+ 27775 1
= 27776 27769
* 26112 5
= 1 27778
refl 26649
law 27780
subst 27779 26649 17 4312 27781
subst 4629 17 26649 27782 4631
+ 27775 27778
= 27784 1
* 1 20850
+ 275 112
+ 20851 27787
+ 5 27788
+ 10367 27789
+ 27786 27790
+ 1 27791
= 1 27769
= 27769 1
+ 20851 275
+ 5 27795
+ 10367 27796
+ 27786 27797
+ 1 27798
+ 27799 112
+ 20870 6309
+ 17 27801
+ 2327 27802
+ 22017 27803
+ 5 27804
+ 27805 127
= 27806 1
+ 27798 112
+ 1 27808
+ 27804 127
+ 5 27810
= 27811 8
= 27810 1
+ 27797 112
+ 27786 27814
+ 27803 127
+ 22017 27816
+ 22017 1
= 27817 27818
= 27816 1
+ 27796 112
+ 10367 27821
+ 27802 127
+ 2327 27823
+ 2327 1
= 27824 27825
= 27823 1
+ 27795 112
+ 5 27828
+ 27801 127
+ 17 27830
= 27831 25
+ 27801 1
+ 6309 1
+ 20870 27834
= 27833 27835
+ 21001 5
+ 27837 1
+ 21001 8
= 27838 27839
all 27840
spec 23 20851 4312
spec 27841 275 27842
spec 27836 112 27843
refl 27829
law 27845
subst 27832 27828 27788 27844 27846
+ 27802 1
+ 17 27833
= 27848 27849
+ 112 8
= 159 27851
all 27852
spec 23 5 4312
spec 27853 27795 27854
spec 27850 112 27855
subst 27827 27829 27789 27847 27856
refl 27822
law 27858
subst 27826 27821 27789 27857 27859
+ 27803 1
+ 2327 27848
= 27861 27862
+ 9858 5
+ 27864 1
+ 9858 8
= 27865 27866
all 27867
spec 23 10367 4312
spec 27868 27796 27869
spec 27863 112 27870
subst 27820 27822 27790 27860 27871
refl 27815
law 27873
subst 27819 27814 27790 27872 27874
+ 27804 1
+ 22017 27861
= 27876 27877
+ 22023 5
+ 27879 1
+ 22023 8
= 27880 27881
all 27882
spec 23 27786 4312
spec 27883 27797 27884
spec 27878 112 27885
subst 27813 27815 27791 27875 27886
refl 27809
law 27888
subst 27812 27808 27791 27887 27889
+ 27805 1
+ 5 27876
= 27891 27892
spec 23 1 4312
spec 22 27798 27894
spec 27893 112 27895
subst 27807 27809 27792 27890 27896
= 27769 5146
= 27768 1
+ 20850 274
+ 51 27900
* 13 27901
+ 5 17
+ 20842 584
+ 51 27904
* 27903 27905
= 27906 1
+ 27786 10367
+ 1 27908
+ 27909 27796
+ 22017 2327
+ 5 27911
+ 27912 27802
= 27913 1
+ 27908 27796
+ 1 27915
+ 27911 27802
+ 5 27917
= 27918 8
+ 27911 1
+ 22017 27825
= 27920 27921
spec 27883 10367 27884
spec 27922 27796 27923
refl 27916
law 27925
subst 27919 27915 27798 27924 27926
+ 27912 1
+ 5 27920
= 27928 27929
spec 22 27908 27894
spec 27930 27796 27931
subst 27914 27916 27799 27927 27932
* 1 27901
* 5 27901
+ 27934 27935
* 5 27905
* 17 27905
+ 27937 27938
= 27939 1
+ 27909 27935
+ 27912 27938
= 27942 27928
= 27938 1
* 5 27900
+ 9937 27945
* 17 27904
+ 9939 27947
= 27948 1
+ 5 27945
+ 17 27947
= 27951 25
+ 20842 1
* 17 27953
+ 20870 70
= 27954 27955
spec 9953 20850 9954
spec 27956 274 27957
refl 27950
law 27959
subst 27952 27945 27795 27958 27960
+ 1 27947
= 27948 27962
refl 27946
law 27964
subst 27963 9937 5 9943 27965
subst 27949 27950 27796 27961 27966
spec 9949 27900 9955
subst 27944 27946 27796 27967 27968
refl 27941
law 27970
subst 27943 27935 27796 27969 27971
+ 1 27938
= 27939 27973
= 27937 1
* 1 27900
+ 52 27976
* 5 27904
+ 9937 27978
= 27979 1
+ 1 27976
+ 5 27978
= 27982 8
* 5 27953
+ 22017 59
= 27984 27985
spec 73 20850 10382
spec 27986 274 27987
refl 27981
law 27989
subst 27983 27976 27908 27988 27990
+ 1 27978
= 27979 27992
refl 27977
law 27994
subst 27993 52 1 10375 27995
subst 27980 27981 27909 27991 27996
spec 10381 27900 10383
subst 27975 27977 27909 27997 27998
refl 27936
law 28000
subst 27974 27934 27909 27999 28001
subst 27940 27941 27910 27972 28002
* 27903 1
+ 59 70
= 28004 28005
spec 80 1 4312
spec 79 5 28007
spec 28006 27901 28008
subst 27907 27936 27910 28003 28009
subst 27907 27910 27799 27933 28010
* 13 26081
* 27903 26112
= 28013 28004
= 26112 1
+ 27900 51
+ 27904 51
= 28017 1
+ 20850 5144
+ 20842 231
+ 51 27953
= 28020 28021
+ 20872 8
+ 20872 1
+ 5 28024
= 28023 28025
all 28026
spec 34 20850 4312
spec 28027 51 28028
spec 28022 274 28029
+ 20850 3209
+ 20842 3060
= 28032 27953
refl 28031
law 28034
subst 28033 3209 5144 6561 28035
+ 27904 1
+ 20842 1214
= 28037 28038
+ 20872 5
+ 28040 1
= 28041 28023
all 28042
spec 23 20850 4312
spec 28043 274 28044
spec 28039 51 28045
subst 28018 28031 28019 28036 28046
subst 28018 28019 27901 28030 28047
s 27900
= 1 28017
+ 27900 0
s 28051
+ 27904 0
s 28053
= 28054 193
add0 27900
law 28056
refl 28052
law 28058
subst 28055 28051 27900 28057 28059
addS 27900 0
law 28061
subst 28018 28052 28049 28060 28062
refl 28016
law 28064
subst 28050 28016 28049 28063 28065
= 26112 193
= 26111 1
* 4672 274
* 5144 584
= 28070 1
+ 274 20850
spec 6559 20850 6560
+ 27464 20850
+ 13838 20842
+ 1 20842
= 28075 28076
spec 56 274 4312
refl 28074
law 28079
subst 28077 27464 274 28078 28080
= 21972 21974
spec 7563 127 7564
spec 28082 274 28083
subst 28071 28074 28072 28081 28084
subst 28071 28072 27900 28073 28085
= 26111 6212
refl 26080
law 28088
subst 28087 633 4672 4691 28089
subst 28068 28069 27900 28086 28090
refl 26081
law 28092
subst 28067 26080 27900 28091 28093
subst 28015 28049 28016 28066 28094
subst 28015 28016 27901 28048 28095
refl 28012
law 28097
subst 28014 26081 27901 28096 28098
= 27768 26117
spec 7547 1 7548
refl 27764
law 28102
subst 28100 8 13 28101 28103
subst 27899 28012 27902 28099 28104
subst 27899 27902 27799 28011 28105
refl 27765
law 28107
subst 27898 27764 27799 28106 28108
subst 27794 27800 27792 27897 28109
subst 27793 27765 27792 28110 28108
+ 27789 27909
+ 6309 127
+ 20870 28113
+ 17 28114
+ 28115 27912
= 28116 1
+ 10367 27788
+ 27786 28118
+ 1 28119
+ 5 28120
+ 2327 28114
+ 22017 28122
+ 5 28123
+ 17 28124
= 28125 1
+ 5 28119
+ 1 28127
+ 17 28123
+ 5 28129
= 28130 8
= 28129 1
+ 5 28118
+ 27786 28133
+ 17 28122
+ 22017 28135
= 28136 27818
+ 17 27825
+ 2327 25
= 28138 28139
+ 5 113
= 27851 28141
all 28142
spec 34 5 4312
spec 28143 10367 28144
spec 28140 27788 28145
refl 28134
law 28147
subst 28137 28133 27790 28146 28148
+ 17 27818
+ 22017 25
= 28150 28151
spec 28143 27786 28144
spec 28152 28118 28153
subst 28132 28134 27791 28149 28154
refl 28128
law 28156
subst 28131 28127 27791 28155 28157
spec 28143 1 28144
spec 32 28119 28159
subst 28126 28128 27792 28158 28160
+ 27788 27909
+ 5 28162
+ 28114 27912
+ 17 28164
= 28165 25
= 28164 1
+ 10367 27787
+ 27786 28168
+ 1 28169
+ 20851 28170
+ 2327 28113
+ 22017 28172
+ 5 28173
+ 20870 28174
= 28175 1
+ 20851 28169
+ 1 28177
+ 20870 28173
+ 5 28179
= 28180 8
= 28179 1
+ 20851 28168
+ 27786 28183
+ 20870 28172
+ 22017 28185
= 28186 27818
+ 20870 27825
+ 20870 1
+ 2327 28189
= 28188 28190
+ 21001 1
+ 5 28192
= 27839 28193
all 28194
spec 34 20851 4312
spec 28195 10367 28196
spec 28191 27787 28197
refl 28184
law 28199
subst 28187 28183 28118 28198 28200
+ 20870 27818
+ 22017 28189
= 28202 28203
spec 28195 27786 28196
spec 28204 28168 28205
subst 28182 28184 28119 28201 28206
refl 28178
law 28208
subst 28181 28177 28119 28207 28209
+ 20870 8
+ 5 28189
= 28211 28212
spec 28195 1 28196
spec 28213 28169 28214
subst 28176 28178 28120 28210 28215
+ 27787 27909
+ 20851 28217
+ 28113 27912
+ 20870 28219
= 28220 28189
= 28219 1
+ 10367 112
+ 27786 28223
+ 1 28224
+ 275 28225
+ 2327 127
+ 22017 28227
+ 5 28228
+ 6309 28229
= 28230 1
+ 275 28224
+ 1 28232
+ 6309 28228
+ 5 28234
= 28235 8
= 28234 1
+ 275 28223
+ 27786 28238
+ 6309 28227
+ 22017 28240
= 28241 27818
+ 6309 27825
+ 2327 27834
= 28243 28244
+ 13561 8
+ 5 20354
= 28246 28247
all 28248
spec 34 275 4312
spec 28249 10367 28250
spec 28245 112 28251
refl 28239
law 28253
subst 28242 28238 28168 28252 28254
+ 6309 27818
+ 22017 27834
= 28256 28257
spec 28249 27786 28250
spec 28258 28223 28259
subst 28237 28239 28169 28255 28260
refl 28233
law 28262
subst 28236 28232 28169 28261 28263
+ 6309 8
+ 5 27834
= 28265 28266
spec 28249 1 28250
spec 28267 28224 28268
subst 28231 28233 28170 28264 28269
+ 112 27909
+ 275 28271
+ 127 27912
+ 6309 28273
= 28274 27834
= 28273 1
+ 112 27908
+ 1 28277
+ 127 27911
+ 5 28279
= 28280 8
= 28279 1
+ 112 10367
+ 27786 28283
+ 127 2327
+ 22017 28285
= 28286 27818
spec 5147 10367 5148
refl 28284
law 28289
subst 28287 28283 28223 28288 28290
+ 127 27818
+ 22017 128
= 28292 28293
spec 9137 27786 9138
spec 28294 10367 28295
subst 28282 28284 28224 28291 28296
refl 28278
law 28298
subst 28281 28277 28224 28297 28299
+ 5 128
= 20381 28301
spec 9137 1 9138
spec 28302 27908 28303
subst 28276 28278 28225 28300 28304
refl 28272
law 28306
subst 28275 28271 28225 28305 28307
+ 28113 1
+ 6309 128
= 28309 28310
+ 13561 5
+ 28312 1
= 28313 28246
all 28314
spec 23 275 4312
spec 28315 112 28316
spec 28311 27909 28317
subst 28222 28272 28226 28308 28318
subst 28222 28226 28170 28270 28319
refl 28218
law 28321
subst 28221 28217 28170 28320 28322
+ 28114 1
+ 20870 28309
= 28324 28325
spec 27841 27787 27842
spec 28326 27909 28327
subst 28167 28218 28171 28323 28328
subst 28167 28171 28120 28216 28329
refl 28163
law 28331
subst 28166 28162 28120 28330 28332
+ 28115 1
+ 17 28324
= 28334 28335
spec 27853 27788 27854
spec 28336 27909 28337
subst 28117 28163 28121 28333 28338
subst 28117 28121 27792 28161 28339
+ 27789 26649
+ 28115 27778
= 28342 28334
= 27778 1
* 27901 1
* 27905 5
= 28346 1
* 27900 1
+ 55 28348
* 27904 5
+ 240 28350
= 28351 1
+ 1 28348
+ 5 28350
= 28354 8
= 28350 1
* 20850 1
+ 28357 10470
* 20842 5
+ 28359 10002
= 28360 1
+ 27786 10470
+ 22017 10002
= 28363 27818
refl 28362
law 28365
subst 28364 10470 10367 10474 28366
= 28360 21981
= 28359 1
* 127 10367
* 274 2327
= 28371 1
* 11497 274
* 275 1
* 5 10470
= 28374 28375
spec 85 127 10424
spec 28376 274 28377
* 9922 274
* 6199 584
= 28380 6212
= 10470 10367
spec 66 127 4312
spec 28382 1 28383
refl 28379
law 28385
subst 28381 9922 11497 28384 28386
= 1 28380
spec 21711 1 21712
spec 21326 274 28389
subst 28388 28379 28370 28390 28386
subst 28372 28379 28373 28387 28391
subst 28372 28373 27786 28378 28392
* 127 10470
* 274 10002
= 28395 10470
refl 28394
law 28397
subst 28396 10470 10367 10474 28398
spec 22183 1 22184
subst 28369 28394 28370 28399 28400
subst 28369 28370 27786 28393 28401
refl 28358
law 28403
subst 28368 28357 27786 28402 28404
subst 28361 28362 27908 28367 28405
* 27904 1
+ 22181 6211
= 28407 28408
* 28040 1
+ 22207 59
= 28410 28411
all 28412
spec 80 20850 4312
spec 28413 274 28414
spec 28409 1 28415
subst 28356 28358 27908 28406 28416
refl 28353
law 28418
subst 28355 28348 27908 28417 28419
+ 1 28350
= 28351 28421
refl 28349
law 28423
subst 28422 55 1 21983 28424
subst 28352 28353 27909 28420 28425
* 27905 1
+ 55 28407
= 28427 28428
spec 7563 27900 7564
spec 28429 1 28430
subst 28347 28349 27909 28426 28431
= 27778 64
subst 28433 26081 27901 28096 27781
subst 28344 28345 27909 28432 28434
refl 28341
law 28436
subst 28343 26649 27909 28435 28437
+ 1 27778
= 27784 28439
= 27775 1
= 27775 5146
= 27774 1
= 27774 70
refl 27771
law 28445
subst 28444 26081 27901 28096 28446
subst 28443 27935 27796 27969 28447
refl 27772
law 28449
subst 28442 27771 27796 28448 28450
subst 28441 27821 27789 27857 28451
+ 27772 26649
refl 28453
law 28454
subst 28440 27772 27789 28452 28455
subst 27785 28341 28112 28438 28456
subst 27785 28112 27792 28340 28457
subst 27785 27792 27765 28111 28458
subst 27777 26649 17 27783 28459
subst 27770 27772 584 27773 28460
mp 27766 27767 28461
intro 28462
mp 27763 4312 28463
intro 28464
gen 28465
mp 27758 4312 28466
intro 28467
dne 28468
mp 27755 4312 28469
intro 28470
gen 28471
mp 537 27751 28472
intro 28473
dne 28474
mp 551 27745 28475
intro 28476
intro 28477
intro 28478
gen 28479
gen 28480
gen 28481
gen 28482
gen 28483
mp 561 27738 28484
intro 28485
+ 14661 17
* 738 28487
+ 112 28488
= 28489 1
* 1 9868
* 112 112
* 17 28492
* 1 28493
+ 17 9868
+ 5 28495
+ 28494 28496
+ 28491 28497
+ 20839 28498
+ 64 28499
* 5 28487
+ 28501 112
* 28502 633
+ 28503 17
= 1 28504
= 28504 1
+ 28494 28495
+ 28491 28507
+ 20839 28508
+ 64 28509
+ 28510 5
* 5 12004
* 127 127
* 112 28513
* 5 28514
+ 112 12004
+ 28515 28516
+ 28512 28517
+ 20879 28518
+ 7552 28519
+ 28520 17
= 28521 1
+ 28509 5
+ 64 28523
+ 28519 17
+ 7552 28525
= 28526 21574
= 28525 1
+ 28508 5
+ 20839 28529
+ 28518 17
+ 20879 28531
= 28532 20908
= 28531 1
+ 28507 5
+ 28491 28535
+ 28517 17
+ 28512 28537
+ 28512 1
= 28538 28539
= 28537 1
+ 28495 5
+ 28494 28542
+ 28516 17
+ 28515 28544
+ 28515 1
= 28545 28546
= 28544 1
+ 5 9868
+ 17 28549
+ 112 25
+ 17 113
= 28551 28552
all 28302
spec 34 17 4312
spec 28554 5 28555
spec 28553 9868 28556
+ 17 21558
+ 12004 17
+ 112 28559
= 28560 113
+ 12004 1
+ 1 12004
= 28562 28563
spec 15 9868 4312
spec 28564 5 28565
refl 28558
law 28567
subst 28561 21558 28549 28566 28568
+ 28516 1
+ 112 28562
= 28570 28571
spec 20383 9868 20384
spec 28572 5 28573
subst 28548 28558 28550 28569 28574
subst 28548 28550 28496 28557 28575
refl 28543
law 28577
subst 28547 28542 28496 28576 28578
+ 28517 1
+ 28515 28570
= 28580 28581
* 274 274
* 127 28583
* 17 28584
+ 28585 5
+ 28586 1
+ 28585 8
= 28587 28588
all 28589
spec 23 28494 4312
spec 28590 28495 28591
spec 28582 5 28592
subst 28541 28543 28497 28579 28593
refl 28536
law 28595
subst 28540 28535 28497 28594 28596
+ 28518 1
+ 28512 28580
= 28598 28599
* 17 20850
+ 28601 5
+ 28602 1
+ 28601 8
= 28603 28604
all 28605
spec 23 28491 4312
spec 28606 28507 28607
spec 28600 5 28608
subst 28534 28536 28498 28597 28609
refl 28530
law 28611
subst 28533 28529 28498 28610 28612
+ 28519 1
+ 20879 28598
= 28614 28615
spec 21281 28508 21282
spec 28616 5 28617
subst 28528 28530 28499 28613 28618
refl 28524
law 28620
subst 28527 28523 28499 28619 28621
+ 28520 1
+ 7552 28614
= 28623 28624
spec 22433 28509 22434
spec 28625 5 28626
subst 28522 28524 28500 28622 28627
= 28504 42
= 28503 1
+ 28491 17
+ 64 28631
* 28632 8218
+ 28512 112
+ 7552 28634
* 28635 4672
= 28636 1
+ 64 20839
+ 28638 28508
+ 7552 20879
+ 28640 1
+ 7552 20908
= 28641 28642
spec 22433 20839 22434
spec 28643 28508 28644
* 64 8218
* 28631 8218
+ 28646 28647
* 7552 4672
* 28634 4672
+ 28649 28650
= 28651 1
+ 28638 28647
+ 28640 28650
= 28654 28641
= 28650 1
+ 28491 28494
+ 28657 28495
+ 28512 28515
+ 28659 1
+ 28512 28546
= 28660 28661
spec 28606 28494 28607
spec 28662 28495 28663
* 28491 8218
* 17 8218
+ 28665 28666
* 28512 4672
* 112 4672
+ 28668 28669
= 28670 1
+ 28657 28666
+ 28659 28669
= 28673 28660
= 28669 1
+ 9939 9868
* 112 51
+ 28677 12004
= 28678 28563
spec 53 17 4312
refl 28676
law 28681
subst 28679 9939 17 28680 28682
* 112 231
+ 28677 328
= 28684 28685
spec 9925 51 9926
spec 28686 112 28687
subst 28675 28676 28495 28683 28688
refl 28672
law 28690
subst 28674 28666 28495 28689 28691
+ 1 28669
= 28670 28693
= 28668 1
* 28491 51
* 28491 112
+ 28696 28697
* 28512 51
* 28512 127
+ 28699 28700
= 28701 1
+ 28491 28697
+ 28512 28700
= 28704 28539
= 28700 1
* 9868 112
* 1 28707
* 12004 127
* 5 28709
= 28710 59
* 112 9922
= 12007 28712
spec 9902 112 9903
spec 28713 112 28714
refl 28708
law 28716
subst 28711 28707 28493 28715 28717
* 28512 1
* 5 12007
= 28719 28720
spec 85 9868 10424
spec 28721 112 28722
subst 28706 28708 28494 28718 28723
refl 28703
law 28725
subst 28705 28697 28494 28724 28726
+ 1 28700
= 28701 28728
spec 53 28491 4312
refl 28698
law 28731
subst 28729 28696 28491 28730 28732
subst 28702 28703 28657 28727 28733
* 28512 231
+ 28699 28719
= 28735 28736
* 28601 8
* 28601 5
* 28601 1
+ 28739 28740
= 28738 28741
all 28742
spec 74 28491 4312
spec 28743 51 28744
spec 28737 112 28745
subst 28695 28698 28657 28734 28746
refl 28667
law 28748
subst 28694 28665 28657 28747 28749
subst 28671 28672 28658 28692 28750
* 28634 1
+ 28719 328
= 28752 28753
* 28602 1
+ 28740 59
= 28755 28756
all 28757
spec 80 28491 4312
spec 28758 17 28759
spec 28754 8218 28760
subst 28656 28667 28658 28751 28761
subst 28656 28658 28508 28664 28762
refl 28653
law 28764
subst 28655 28647 28508 28763 28765
+ 1 28650
= 28651 28767
= 28649 1
* 64 51
+ 28770 21505
* 7552 51
+ 28772 21508
= 28773 1
+ 64 21505
+ 7552 21508
= 28776 21574
refl 28775
law 28778
subst 28777 21505 20839 21550 28779
+ 1 21508
= 28773 28781
spec 53 64 4312
refl 28771
law 28784
subst 28782 28770 64 28783 28785
subst 28774 28775 28638 28780 28786
* 7552 231
+ 28772 21546
= 28788 28789
spec 22397 51 22398
spec 28790 112 28791
subst 28769 28771 28638 28787 28792
refl 28648
law 28794
subst 28768 28646 28638 28793 28795
subst 28652 28653 28639 28766 28796
* 28635 1
+ 21546 28752
= 28798 28799
spec 21562 28631 21563
spec 28800 8218 28801
subst 28637 28648 28639 28797 28802
subst 28637 28639 28510 28645 28803
* 28632 373
* 28635 633
= 28806 28798
refl 28805
law 28808
subst 28807 373 8218 8235 28809
= 28503 11311
= 28502 1
+ 64 28491
+ 28813 17
+ 7552 28512
+ 28815 1
+ 7552 28539
= 28816 28817
spec 22433 28491 22434
spec 28818 17 28819
= 28502 9144
= 28501 1
* 1 28549
* 5 25
+ 7552 59
= 28824 28825
spec 73 5 10382
spec 28826 9868 28827
= 28501 59
= 28487 1
= 28487 42
spec 11498 17 11499
refl 517
law 28833
subst 28831 421 9868 28832 28834
subst 28830 21558 28549 28566 28835
refl 520
law 28837
subst 28829 517 28549 28836 28838
subst 28822 28823 28813 28828 28839
refl 521
law 28841
subst 28821 520 28813 28840 28842
subst 28812 28814 28632 28820 28843
refl 522
law 28845
subst 28811 521 28632 28844 28846
subst 28630 28805 28633 28810 28847
subst 28630 28633 28510 28804 28848
refl 523
law 28850
subst 28629 522 28510 28849 28851
subst 28506 28511 28500 28628 28852
subst 28505 523 28500 28853 28851
+ 28494 28549
+ 28491 28855
+ 20839 28856
+ 64 28857
+ 17 28858
+ 17 12004
+ 28515 28860
+ 28512 28861
+ 20879 28862
+ 7552 28863
+ 112 28864
= 28865 1
+ 17 28857
+ 64 28867
+ 112 28863
+ 7552 28869
= 28870 21574
= 28869 1
+ 17 28856
+ 20839 28873
+ 112 28862
+ 20879 28875
= 28876 20908
= 28875 1
+ 17 28855
+ 28491 28879
+ 112 28861
+ 28512 28881
= 28882 28539
= 28881 1
+ 28494 28550
+ 112 28860
+ 28515 28886
= 28887 28546
refl 28885
law 28889
subst 28888 28550 28496 28557 28890
+ 112 28546
+ 28515 113
= 28892 28893
spec 28554 28494 28555
spec 28894 28549 28895
subst 28884 28885 28497 28891 28896
refl 28880
law 28898
subst 28883 28879 28497 28897 28899
+ 112 28539
+ 28512 113
= 28901 28902
spec 28554 28491 28555
spec 28903 28855 28904
subst 28878 28880 28498 28900 28905
refl 28874
law 28907
subst 28877 28873 28498 28906 28908
+ 112 20908
+ 20879 113
= 28910 28911
spec 28554 20839 28555
spec 28912 28856 28913
subst 28872 28874 28499 28909 28914
refl 28868
law 28916
subst 28871 28867 28499 28915 28917
+ 112 21574
+ 7552 113
= 28919 28920
spec 28554 64 28555
spec 28921 28857 28922
subst 28866 28868 28500 28918 28923
= 28489 113
= 28488 1
+ 1 2401
+ 51 28927
* 28928 28549
+ 5 20848
+ 51 28930
* 28931 28860
= 28932 1
+ 20839 28657
+ 64 28934
+ 28549 28935
+ 20879 28659
+ 7552 28937
+ 28860 28938
= 28939 1
+ 28494 9868
+ 28491 28941
+ 20839 28942
+ 64 28943
+ 5 28944
+ 28515 12004
+ 28512 28946
+ 20879 28947
+ 7552 28948
+ 17 28949
= 28950 1
+ 5 28943
+ 64 28952
+ 17 28948
+ 7552 28954
= 28955 21574
= 28954 1
+ 5 28942
+ 20839 28958
+ 17 28947
+ 20879 28960
= 28961 20908
= 28960 1
+ 5 28941
+ 28491 28964
+ 17 28946
+ 28512 28966
= 28967 28539
+ 17 28546
+ 28515 25
= 28969 28970
spec 28143 28494 28144
spec 28971 9868 28972
refl 28965
law 28974
subst 28968 28964 28855 28973 28975
+ 17 28539
+ 28512 25
= 28977 28978
spec 28143 28491 28144
spec 28979 28941 28980
subst 28963 28965 28856 28976 28981
refl 28959
law 28983
subst 28962 28958 28856 28982 28984
+ 17 20908
+ 20879 25
= 28986 28987
spec 28143 20839 28144
spec 28988 28942 28989
subst 28957 28959 28857 28985 28990
refl 28953
law 28992
subst 28956 28952 28857 28991 28993
+ 17 21574
+ 7552 25
= 28995 28996
spec 28143 64 28144
spec 28997 28943 28998
subst 28951 28953 28858 28994 28999
+ 9868 28935
+ 5 29001
+ 12004 28938
+ 17 29003
= 29004 25
= 29003 1
+ 9868 28934
+ 64 29007
+ 12004 28937
+ 7552 29009
= 29010 21574
= 29009 1
+ 9868 28657
+ 20839 29013
+ 12004 28659
+ 20879 29015
= 29016 20908
= 29015 1
+ 9868 28494
+ 28491 29019
+ 12004 28515
+ 28512 29021
= 29022 28539
spec 28564 28494 28565
refl 29020
law 29025
subst 29023 29019 28941 29024 29026
+ 12004 28539
+ 28512 28562
= 29028 29029
+ 20850 8
+ 20850 1
+ 5 29032
= 29031 29033
all 29034
spec 34 9868 4312
spec 29035 28491 29036
spec 29030 28494 29037
subst 29018 29020 28942 29027 29038
refl 29014
law 29040
subst 29017 29013 28942 29039 29041
+ 12004 20908
+ 20879 28562
= 29043 29044
spec 29035 20839 29036
spec 29045 28657 29046
subst 29012 29014 28943 29042 29047
refl 29008
law 29049
subst 29011 29007 28943 29048 29050
+ 12004 21574
+ 7552 28562
= 29052 29053
spec 29035 64 29036
spec 29054 28934 29055
subst 29006 29008 28944 29051 29056
refl 29002
law 29058
subst 29005 29001 28944 29057 29059
+ 28860 1
+ 17 28562
= 29061 29062
spec 27853 9868 27854
spec 29063 28935 29064
subst 28940 29002 28945 29060 29065
subst 28940 28945 28858 29000 29066
* 51 28549
* 28927 28549
+ 29068 29069
* 51 28860
* 28930 28860
+ 29071 29072
= 29073 1
+ 28549 29069
+ 28860 29072
= 29076 29061
= 29072 1
+ 20839 28494
+ 28813 29079
+ 20879 28515
+ 28815 29081
= 29082 1
+ 28491 29079
+ 64 29084
+ 28512 29081
+ 7552 29086
= 29087 21574
+ 28512 20908
+ 20879 28539
= 29089 29090
+ 28601 1
+ 5 29092
= 28604 29093
all 29094
spec 34 28491 4312
spec 29095 20839 29096
spec 29091 28494 29097
refl 29085
law 29099
subst 29088 29084 28934 29098 29100
spec 28818 29079 28819
subst 29083 29085 28935 29101 29102
* 2401 28549
+ 28823 29104
* 5 28860
* 20848 28860
+ 29106 29107
= 29108 1
+ 28813 29104
+ 28815 29107
= 29111 28816
= 29107 1
* 2401 5
* 2401 9868
+ 29114 29115
* 20848 17
* 20848 12004
+ 29117 29118
= 29119 1
+ 20839 29115
+ 20879 29118
= 29122 20908
= 29118 1
* 112 9868
* 1 29125
* 127 12004
* 5 29127
= 29128 59
= 29127 1
* 421 112
* 14661 127
= 29132 11497
refl 29131
law 29134
subst 29133 421 9868 28832 29135
= 1 29132
* 14661 1
* 127 328
= 29138 29139
spec 21327 17 21328
spec 29140 112 29141
subst 29137 29131 29125 29142 29135
subst 29130 29131 28707 29136 29143
subst 29130 28707 28493 28715 29144
refl 29126
law 29146
subst 29129 29125 28493 29145 29147
* 20848 1
* 5 9922
= 29149 29150
spec 85 112 10424
spec 29151 9868 29152
subst 29124 29126 28494 29148 29153
refl 29121
law 29155
subst 29123 29115 28494 29154 29156
+ 1 29118
= 29119 29158
= 29117 1
* 1 148
* 5 146
= 29162 59
refl 29161
law 29164
subst 29163 148 2464 11500 29165
spec 29151 5 29152
subst 29160 29161 20839 29166 29167
refl 29116
law 29169
subst 29159 29114 20839 29168 29170
subst 29120 29121 29079 29157 29171
* 20848 25
+ 29117 29149
= 29173 29174
* 10403 8
* 10403 5
+ 29177 10461
= 29176 29178
all 29179
spec 74 2401 4312
spec 29180 5 29181
spec 29175 9868 29182
subst 29113 29116 29079 29172 29183
refl 29110
law 29185
subst 29112 29104 29079 29184 29186
+ 1 29107
= 29108 29188
refl 29105
law 29190
subst 29189 28823 28813 28828 29191
subst 29109 29110 29080 29187 29192
* 28930 1
+ 59 29149
= 29194 29195
spec 79 2401 28007
spec 29196 28549 29197
subst 29078 29105 29080 29193 29198
subst 29078 29080 28935 29103 29199
refl 29075
law 29201
subst 29077 29069 28935 29200 29202
+ 1 29072
= 29073 29204
= 29071 1
+ 240 9978
* 51 12004
+ 7551 29208
= 29209 1
+ 5 9978
+ 17 29208
= 29212 25
spec 56 9868 4312
refl 29211
law 29215
subst 29213 9978 9868 29214 29216
+ 1 29208
= 29209 29218
refl 29207
law 29220
subst 29219 240 5 7556 29221
subst 29210 29211 28549 29217 29222
* 51 25
+ 7551 55
= 29224 29225
spec 21484 5 21485
spec 29226 9868 29227
subst 29206 29207 28549 29223 29228
refl 29070
law 29230
subst 29205 29068 28549 29229 29231
subst 29074 29075 28936 29203 29232
* 28931 1
+ 55 29194
= 29234 29235
spec 7563 28927 7564
spec 29236 28549 29237
subst 28933 29070 28936 29233 29238
subst 28933 28936 28858 29067 29239
* 28928 517
* 28931 28487
= 29242 29234
refl 29241
law 29244
subst 29243 517 28549 28836 29245
* 1 28487
= 28488 29247
= 738 1
+ 28927 51
+ 28930 51
= 29251 1
+ 51 2401
+ 1 29253
+ 5 231
= 29255 12956
spec 34 1 4312
spec 33 51 29257
spec 29256 2401 29258
+ 2401 51
+ 1 29260
+ 20848 51
+ 5 29262
= 29263 8
+ 20848 1
+ 1 20848
= 29265 29266
spec 15 2401 4312
spec 29267 51 29268
refl 29261
law 29270
subst 29264 29260 29253 29269 29271
+ 28930 1
+ 5 29265
= 29273 29274
spec 22 2401 27894
spec 29275 51 29276
subst 29252 29261 29254 29272 29277
subst 29252 29254 28928 29259 29278
s 28927
= 1 29251
+ 28927 0
s 29282
+ 28930 0
s 29284
= 29285 193
add0 28927
law 29287
refl 29283
law 29289
subst 29286 29282 28927 29288 29290
addS 28927 0
law 29292
subst 29252 29283 29280 29291 29293
refl 29250
law 29295
subst 29281 29250 29280 29294 29296
= 738 193
= 640 1
* 8218 1
* 4672 5
= 29301 1
+ 55 328
+ 240 9898
= 29304 1
+ 1 328
+ 5 9898
= 29307 8
spec 11498 1 11499
refl 29306
law 29310
subst 29308 328 2401 29309 29311
+ 1 9898
= 29304 29313
refl 29303
law 29315
subst 29314 55 1 21983 29316
subst 29305 29306 28927 29312 29317
spec 11512 1 11513
subst 29302 29303 28927 29318 29319
= 640 64
refl 378
law 29322
subst 29321 373 8218 8235 29323
subst 29299 29300 28927 29320 29324
refl 516
law 29326
subst 29298 378 28927 29325 29327
subst 29249 29280 29250 29297 29328
subst 29249 29250 28928 29279 29329
refl 518
law 29331
subst 29248 516 28928 29330 29332
subst 28926 29241 28929 29246 29333
subst 28926 28929 28858 29240 29334
refl 519
law 29336
subst 28925 518 28858 29335 29337
subst 28490 28859 28500 28924 29338
subst 28490 28500 523 28854 29339
gen 29340
gen 29341
gen 29342
gen 29343
mp 528 28486 29344
intro 29345
imp 495 27351
all 29347
imp 29348 89
all 29349
imp 29350 89
imp 204 29351
all 29352
spec 29352 1 4312
spec 92 1 4312
mp 92 29354 29355
intro 29356
imp 377 27351
all 29358
imp 29359 89
all 29360
imp 29361 89
imp 451 29362
imp 29352 29363
all 29364
imp 1340 506
all 29366
imp 29367 89
all 29368
imp 29369 89
imp 97 29370
ind 29352
* 6 112
s 29373
* 29374 1
* 260 0
s 29376
= 29375 29377
imp 29378 89
all 29379
imp 29380 89
imp 1340 29381
all 29382
spec 29368 0 4312
spec 181 1 4312
imp 97 186
imp 258 29386
all 23749
spec 125 193 4312
spec 29388 0 29389
spec 29387 1 29390
mp 1340 29391 4312
mp 97 29392 17468
mp 180 29385 29393
intro 29394
dne 29395
intro 29396
gen 29397
mp 29383 29384 29398
intro 29399
intro 29400
mp 29371 29372 29401
spec 26608 5 26609
mp 102 29403 26611
mp 451 29404 4312
mp 204 4312 29405
* 26112 17
s 29407
= 27361 29408
imp 29409 89
all 29410
imp 29411 89
imp 5585 29412
all 29413
imp 29414 89
all 29415
imp 29416 89
* 456 5
= 29418 27538
imp 29419 89
all 29420
imp 29421 89
imp 29422 89
all 29423
* 586 5
= 29425 27549
imp 29426 89
all 29427
imp 29428 89
imp 29429 89
all 29430
imp 29431 89
imp 2654 29432
imp 18675 29433
imp 26110 29434
imp 4438 29435
imp 25706 26156
imp 235 29437
all 29438
* 757 5
s 27574
= 29440 29441
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
all 29446
imp 29447 89
imp 451 29448
imp 9376 29449
imp 29439 29450
imp 4513 29451
all 29452
= 59 762
imp 29454 89
all 29455
imp 29456 89
imp 436 29457
imp 235 29458
all 29459
* 790 5
* 25440 1
s 29462
= 29461 29463
imp 29464 89
all 29465
imp 29466 89
imp 29467 89
all 29468
imp 29469 89
imp 451 29470
imp 447 29471
imp 29460 29472
imp 5828 29473
all 29474
all 29475
spec 472 112 4312
spec 29476 17 29477
spec 29453 17 29478
spec 29436 5 29479
mp 432 29480 4312
mp 443 29481 4312
spec 92 17 4312
mp 18620 29482 29483
mp 812 29484 4312
* 27678 17
s 29486
= 27706 29487
imp 29488 89
all 29489
imp 29490 89
imp 5748 29491
all 29492
imp 29493 89
all 29494
imp 29495 89
* 26361 1
* 26392 17
s 29498
= 29497 29499
imp 29500 89
all 29501
imp 29502 89
imp 3480 29503
all 29504
imp 29505 89
all 29506
imp 29507 89
* 127 29487
+ 29509 17
* 27678 29510
s 29511
= 27706 29512
imp 29513 89
all 29514
imp 29515 89
imp 5748 29516
all 29517
* 17 27538
+ 29519 1
spec 29506 29520 4312
* 790 1
= 29522 5
imp 29523 89
all 29524
imp 29525 89
s 27778
* 27410 29527
* 112 29527
+ 29529 5
* 26112 29530
s 29531
= 1 29512
* 27678 1
s 29534
* 127 29535
+ 29536 1
* 27678 29537
s 29538
* 27680 29535
= 29539 29540
* 26392 1
s 29542
* 5 29543
+ 29544 1
* 26392 29545
s 29546
* 26392 5
s 29548
* 29549 29543
= 29547 29550
all 29551
spec 483 26112 4312
spec 29552 112 29553
spec 29541 5 29554
refl 29532
law 29556
subst 29533 29532 29528 29555 29557
imp 9581 89
* 27680 29487
= 27706 29560
imp 29561 89
all 29562
imp 29563 89
* 26392 274
s 29565
= 29522 29566
imp 29567 89
all 29568
imp 29569 89
* 29566 5
= 29522 29571
imp 29572 89
all 29573
imp 29574 89
imp 29570 29575
= 27630 17
imp 29577 89
all 29578
imp 29579 89
= 27630 69
imp 29581 89
all 29582
imp 29583 89
imp 29580 29584
all 29585
* 193 584
s 29587
spec 339 29588 4312
spec 29586 27410 29589
spec 29576 29527 29590
= 29497 29566
imp 29592 89
all 29593
imp 29594 89
imp 2852 29595
spec 29596 1 4312
spec 209 127 27307
spec 342 1 4312
spec 341 127 29599
mp 5748 29600 4312
mp 9329 29598 29601
mp 29559 29602 4312
mp 2246 29597 29603
mp 27710 29591 29604
mp 29564 4312 29605
intro 29606
* 26392 112
s 29608
* 29566 29609
= 29497 29610
imp 29611 89
all 29612
imp 29613 89
subst 7320 1 127 4312 7357
* 861 762
s 29616
* 29617 1
= 29618 5
imp 29619 89
all 29620
imp 29621 89
* 29527 27410
= 1 29560
* 27680 1
* 1 27680
= 29625 29626
spec 66 27410 4312
spec 29627 29527 29628
refl 29528
law 29630
subst 29624 29528 29623 29629 29631
* 25410 1
= 29633 29487
imp 29634 89
all 29635
imp 29636 89
= 29618 29609
imp 29638 89
all 29639
imp 29640 89
* 29609 5
= 29618 29642
imp 29643 89
all 29644
imp 29645 89
imp 29641 29646
* 1048 795
s 29648
* 29649 1
= 29650 17
imp 29651 89
all 29652
imp 29653 89
= 29650 69
imp 29655 89
all 29656
imp 29657 89
imp 29654 29658
all 29659
spec 339 25381 4312
spec 29660 29527 29661
spec 29647 27410 29662
* 25381 17
= 29664 29527
spec 29635 17 4312
mp 29665 29666 4312
intro 29667
mp 29637 29663 29668
subst 29622 29623 29528 29632 29669
subst 29614 127 1 29615 29670
mp 29564 4312 29671
intro 29672
mp 29559 29607 29673
intro 29674
dne 29675
subst 29526 29528 29532 29558 29676
intro 29677
gen 29678
mp 29518 29521 29679
intro 29680
mp 29508 4312 29681
intro 29682
gen 29683
mp 29421 4312 29684
intro 29685
dne 29686
mp 29496 4312 29687
intro 29688
gen 29689
mp 29424 29485 29690
intro 29691
dne 29692
mp 29417 4312 29693
intro 29694
gen 29695
mp 29350 29406 29696
intro 29697
dne 29698
intro 29699
intro 29700
gen 29701
mp 29365 29402 29702
mp 29353 29357 29703
intro 29704
intro 29705
gen 29706
gen 29707
mp 515 29346 29708
intro 29709
* 17 15892
+ 29711 5
* 112 29712
s 29713
= 29714 1
* 17 17
* 5 29716
* 1 29717
+ 7529 7552
+ 29718 29719
+ 51 29720
s 421
* 29722 15892
= 1 29723
= 29723 1
+ 51 7552
+ 51 7529
* 29726 29727
+ 51 9868
* 29729 15926
= 29730 1
+ 29718 7552
+ 29727 29732
* 5 28493
+ 29734 9868
+ 15926 29735
= 29736 1
+ 7529 29732
+ 51 29738
+ 2464 29735
+ 51 29740
= 29741 231
+ 29734 1
+ 2464 29743
+ 29734 10417
= 29744 29745
+ 15930 8
+ 5 15931
= 29747 29748
all 29749
spec 34 7529 4312
spec 29750 29718 29751
spec 29746 7552 29752
refl 29739
law 29754
subst 29742 29738 29720 29753 29755
+ 15926 1
+ 51 10417
= 29757 29758
spec 12958 7529 12959
spec 29759 29732 29760
subst 29737 29739 29721 29756 29761
* 51 29727
* 7552 29727
+ 29763 29764
* 51 15926
* 9868 15926
+ 29766 29767
= 29768 1
+ 29727 29764
+ 15926 29767
= 29771 29757
= 29767 1
+ 7552 29718
+ 1 9868
= 9870 29775
spec 15 7552 4312
spec 29776 29718 29777
* 7552 7529
+ 28772 29779
* 9868 51
* 9868 2464
+ 29781 29782
= 29783 1
+ 7552 29779
+ 9868 29782
= 29786 9870
= 29782 1
* 1 29716
* 5 29789
* 5 28492
* 17 29791
= 29792 1
* 64 29716
spec 21548 29716 21549
* 59 29716
* 69 28492
* 1 28492
= 29797 29798
refl 29796
law 29800
subst 29799 59 64 21584 29801
= 1 29797
spec 84 29716 21589
subst 29803 29796 29790 29804 29801
subst 29793 29796 29794 29802 29805
subst 29793 29794 29718 29795 29806
* 17 7529
* 5 29808
* 112 2464
* 17 29810
= 29811 70
= 29810 1
* 7529 17
spec 10423 17 10425
* 70 17
* 148 112
= 29817 2401
refl 29816
law 29819
subst 29818 70 7529 10430 29820
= 1 29817
spec 9879 17 10435
subst 29822 29816 29808 29823 29820
subst 29813 29816 29814 29821 29824
subst 29813 29814 29789 29815 29825
refl 29809
law 29827
subst 29812 29808 29789 29826 29828
spec 9876 7529 9882
subst 29788 29809 29790 29829 29830
subst 29788 29790 29718 29807 29831
refl 29785
law 29833
subst 29787 29779 29718 29832 29834
+ 1 29782
= 29783 29836
spec 53 7552 4312
refl 29780
law 29839
subst 29837 28772 7552 29838 29840
subst 29784 29785 29774 29835 29841
* 9868 231
+ 29781 9874
= 29843 29844
* 12004 8
* 12004 5
+ 29847 12007
= 29846 29848
all 29849
spec 74 7552 4312
spec 29850 51 29851
spec 29845 7529 29852
subst 29773 29780 29774 29842 29853
subst 29773 29774 29732 29778 29854
refl 29770
law 29856
subst 29772 29764 29732 29855 29857
+ 1 29767
= 29768 29859
= 29766 1
* 51 7529
+ 15240 29862
* 51 2464
+ 15240 29864
= 29865 1
+ 51 29862
+ 51 29864
= 29868 231
spec 56 7529 4312
refl 29867
law 29871
subst 29869 29862 7529 29870 29872
+ 1 29864
= 29865 29874
refl 29863
law 29876
subst 29875 15240 51 15241 29877
subst 29866 29867 29727 29873 29878
* 51 231
+ 15240 55
= 29880 29881
spec 21484 51 21485
spec 29882 7529 29883
subst 29861 29863 29727 29879 29884
refl 29765
law 29886
subst 29860 29763 29727 29885 29887
subst 29769 29770 29733 29858 29888
* 29729 1
+ 55 9874
= 29890 29891
spec 7563 7552 7564
spec 29892 29727 29893
subst 29731 29765 29733 29889 29894
subst 29731 29733 29721 29762 29895
* 29726 474
* 29729 15892
= 29898 29890
= 15892 1
+ 7529 51
= 10417 11166
spec 15 7529 4312
spec 29902 51 29903
s 7529
= 1 15929
= 15929 1
+ 7529 0
s 29908
= 15947 193
add0 7529
law 29911
refl 29909
law 29913
subst 29910 29908 7529 29912 29914
addS 7529 0
law 29916
subst 29907 29909 29905 29915 29917
refl 29901
law 29919
subst 29906 29901 29905 29918 29920
= 15892 193
refl 474
law 29923
subst 29922 70 7529 10430 29924
subst 29900 29905 29901 29921 29925
subst 29900 29901 29727 29904 29926
refl 29897
law 29928
subst 29899 474 29727 29927 29929
* 1 15892
= 29723 29931
= 29722 1
+ 7552 51
spec 29776 51 29777
s 7552
+ 9868 51
= 1 29937
= 29937 1
+ 7552 0
s 29940
+ 9868 0
s 29942
= 29943 193
add0 7552
law 29945
refl 29941
law 29947
subst 29944 29940 7552 29946 29948
addS 7552 0
law 29950
subst 29939 29941 29936 29949 29951
refl 29934
law 29953
subst 29938 29934 29936 29952 29954
= 29722 193
refl 479
law 29957
subst 29956 69 7552 9890 29958
subst 29933 29936 29934 29955 29959
subst 29933 29934 29726 29935 29960
refl 480
law 29962
subst 29932 479 29726 29961 29963
subst 29725 29897 29728 29930 29964
subst 29725 29728 29721 29896 29965
subst 29724 480 29721 29966 29963
+ 29720 51
+ 2464 9868
+ 29734 29969
+ 29970 51
= 29971 1
+ 51 29719
+ 29718 29973
+ 29734 231
+ 51 29743
= 29975 29976
* 17 28514
+ 29978 8
+ 29978 1
+ 5 29980
= 29979 29981
all 29982
spec 34 29718 4312
spec 29983 51 29984
spec 29977 29719 29985
+ 29719 51
+ 29718 29987
+ 29969 51
+ 29734 29989
= 29990 29743
= 29989 1
+ 7529 29726
+ 2464 231
= 29994 29758
spec 29750 51 29751
spec 29995 7552 29996
+ 7529 29934
+ 2464 29937
= 29999 10417
refl 29998
law 30001
subst 30000 29934 29726 29935 30002
+ 29969 1
+ 2464 9870
= 30004 30005
+ 15930 5
+ 30007 1
= 30008 29747
all 30009
spec 23 7529 4312
spec 30010 7552 30011
spec 30006 51 30012
subst 29992 29998 29993 30003 30013
subst 29992 29993 29973 29997 30014
refl 29988
law 30016
subst 29991 29987 29973 30015 30017
+ 29970 1
+ 29734 30004
= 30019 30020
+ 29978 5
+ 30022 1
= 30023 29979
all 30024
spec 23 29718 4312
spec 30025 29719 30026
spec 30021 51 30027
subst 29972 29988 29974 30018 30028
subst 29972 29974 29721 29986 30029
s 29720
= 1 29971
+ 29720 0
s 30033
+ 29970 0
s 30035
= 30036 193
add0 29720
law 30038
refl 30034
law 30040
subst 30037 30033 29720 30039 30041
addS 29720 0
law 30043
subst 29972 30034 30031 30042 30044
refl 29968
law 30046
subst 30032 29968 30031 30045 30047
= 29714 193
= 29713 1
* 1 7552
+ 30051 5
+ 1 30052
* 17 30053
* 5 9868
+ 30055 17
+ 5 30056
* 112 30057
= 30058 1
* 17 30052
+ 70 30060
* 112 30056
+ 148 30062
= 30063 1
+ 7529 30060
+ 2464 30062
= 30066 10417
= 30062 1
* 17 30051
+ 30069 69
* 112 30055
+ 30071 421
= 30072 1
+ 29718 69
+ 29734 421
= 30075 29743
refl 30074
law 30077
subst 30076 69 7552 9890 30078
+ 1 421
= 30072 30080
= 30071 1
* 17 7552
* 1 30083
* 5 29125
= 30085 59
= 29125 1
* 7552 17
spec 9876 17 9882
* 69 17
= 29131 2401
refl 30090
law 30092
subst 30091 69 7552 9890 30093
= 1 29131
spec 9897 17 9904
subst 30095 30090 30083 30096 30093
subst 30087 30090 30088 30094 30097
subst 30087 30088 29717 30089 30098
refl 30084
law 30100
subst 30086 30083 29717 30099 30101
* 7529 7552
spec 10423 7552 10425
* 70 7552
* 148 9868
= 30106 28491
refl 30105
law 30108
subst 30107 70 7529 10430 30109
= 1 30106
spec 9879 7552 10435
subst 30111 30105 30069 30112 30109
subst 30082 30105 30103 30110 30113
subst 30082 30103 30084 30104 30114
subst 30082 30084 29718 30102 30115
refl 30070
law 30117
subst 30081 30069 29718 30116 30118
subst 30073 30074 29732 30079 30119
+ 30055 1
* 112 30121
+ 30071 328
= 30122 30123
spec 9925 30051 9926
spec 30124 5 30125
subst 30068 30070 29732 30120 30126
refl 30065
law 30128
subst 30067 30060 29732 30127 30129
+ 1 30062
= 30063 30131
refl 30061
law 30133
subst 30132 70 7529 10430 30134
subst 30064 30065 29738 30130 30135
spec 9952 30052 10449
subst 30059 30061 29738 30136 30137
subst 30059 29738 29720 29753 30138
= 29713 328
= 29712 1
+ 30052 1
+ 30056 5
= 30143 1
+ 30051 13
+ 30055 8
+ 5 30121
= 30146 30147
* 17 12004
+ 30149 8
+ 30149 1
+ 5 30151
= 30150 30152
all 30153
spec 34 30051 4312
spec 30154 1 30155
spec 30148 5 30156
+ 30051 8
+ 30055 18
= 30159 30121
refl 30158
law 30161
subst 30160 8 13 28101 30162
+ 30056 1
+ 30055 25
= 30164 30165
+ 30149 5
+ 30167 1
= 30168 30150
all 30169
spec 23 30051 4312
spec 30170 5 30171
spec 30166 1 30172
subst 30144 30158 30145 30163 30173
subst 30144 30145 30053 30157 30174
= 29712 13
= 29711 1
* 5 29727
* 17 15926
= 30179 1
+ 5 30051
spec 7547 30051 7548
* 5 7529
+ 9937 30183
* 17 2464
+ 9939 30185
= 30186 1
+ 5 30183
+ 17 30185
= 30189 25
= 30185 1
* 64 17
spec 21548 17 21549
* 59 17
* 69 112
= 30195 2401
refl 30194
law 30197
subst 30196 59 64 21584 30198
= 1 30195
spec 84 17 21589
subst 30200 30194 30183 30201 30198
subst 30191 30194 30192 30199 30202
subst 30191 30192 30051 30193 30203
refl 30188
law 30205
subst 30190 30183 30051 30204 30206
+ 1 30185
= 30186 30208
refl 30184
law 30210
subst 30209 9937 5 9943 30211
subst 30187 30188 30181 30207 30212
spec 9949 7529 9955
subst 30180 30184 30181 30213 30214
subst 30180 30181 30052 30182 30215
= 29711 70
refl 475
law 30218
subst 30217 474 29727 29927 30219
subst 30177 30178 30052 30216 30220
refl 476
law 30222
subst 30176 475 30052 30221 30223
subst 30141 30142 30053 30175 30224
refl 477
law 30226
subst 30140 476 30053 30225 30227
subst 30050 30054 29720 30139 30228
refl 478
law 30230
subst 30049 477 29720 30229 30231
subst 29715 30031 29968 30048 30232
subst 29715 29968 29721 30030 30233
subst 29715 29721 480 29967 30234
gen 30235
gen 30236
gen 30237
mp 484 29710 30238
intro 30239
* 24205 5
* 25381 1
s 30242
= 30241 30243
imp 30244 89
all 30245
imp 30246 89
imp 30247 89
all 30248
imp 30249 89
= 58 274
imp 30251 89
all 30252
spec 26109 193 4312
spec 314 1 4312
mp 314 30254 30255
imp 707 186
imp 15065 30257
spec 29388 17 29389
spec 30258 112 30259
+ 193 5
= 30261 17
spec 493 5 4312
+ 6 17
= 30264 1
+ 51 13
+ 168 5
= 1 30267
= 30267 1
+ 9124 5
= 30270 1
+ 51 18
= 30272 231
refl 12956
law 30274
subst 30273 8 13 28101 30275
+ 9124 1
+ 51 25
= 30277 30278
spec 12958 5 12959
spec 30279 1 30280
subst 30271 12956 30266 30276 30281
= 30267 13
= 168 1
spec 7547 51 7548
= 1 3163
= 3163 1
= 9151 193
refl 7584
law 30289
subst 30288 7583 5 19182 30290
addS 5 0
law 30292
subst 30287 7584 6 30291 30293
refl 7530
law 30295
subst 30286 7530 6 30294 30296
subst 30284 7530 7543 30285 30297
refl 7
law 30299
subst 30283 6 7543 30298 30300
subst 30269 12955 30266 30282 30301
subst 30268 7 30266 30302 30300
+ 231 5
spec 12958 1 12959
spec 12957 5 30305
= 30264 42
refl 30261
law 30308
subst 30307 193 231 7597 30309
subst 30265 30304 30266 30306 30310
subst 30265 30266 7 30303 30311
subst 30265 7 17 4312 30312
mp 30262 30263 30313
intro 30314
mp 495 30260 30315
mp 1880 30316 4312
mp 2654 30256 30317
* 26247 5
s 29633
= 30319 30320
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
all 30325
imp 30326 89
* 24205 1
* 24204 24204
* 24204 30329
s 30330
= 30328 30331
imp 30332 89
all 30333
= 231 24204
imp 30335 89
all 30336
imp 30337 89
spec 419 452 4312
spec 19536 274 19537
mp 19526 30340 8949
mp 4513 30341 4312
mp 30338 30339 30342
* 635 762
s 30344
* 30345 5
s 29618
= 30346 30347
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
all 30352
imp 30353 89
* 633 26246
* 11153 30355
+ 30356 5
* 26247 30357
= 30358 30320
imp 30359 89
all 30360
imp 30361 89
* 373 24204
* 3037 30363
+ 30364 1
spec 30352 30365 4312
* 24205 30365
* 25381 30364
s 30368
= 30367 30369
spec 30360 30364 4312
= 30358 1
* 24205 30364
+ 30373 30328
* 26247 30356
+ 30375 30319
= 30376 1
+ 30373 30331
* 26246 26246
* 26246 30379
s 30380
+ 30375 30381
= 30382 1
* 585 30364
s 30384
+ 30373 30385
* 25319 30356
s 30387
+ 30375 30388
= 30389 1
+ 24205 585
* 30391 30364
s 30392
+ 26247 25319
* 30394 30356
s 30395
* 1 30356
s 30397
= 30396 30398
= 1 25410
= 25410 1
+ 373 168
* 30402 584
s 30403
+ 633 373
* 30405 591
s 30406
= 30407 1
+ 24204 585
s 30409
= 1 30394
+ 26247 1
+ 26246 1
s 30413
= 30412 30414
spec 11 24204 4312
spec 30415 585 30416
refl 30391
law 30418
subst 30411 30391 30410 30417 30419
= 30407 193
* 30405 1
+ 643 378
= 30422 30423
+ 635 5
* 30425 1
+ 19663 59
= 30426 30427
all 30428
spec 80 373 4312
spec 30429 168 30430
spec 30424 584 30431
refl 30404
law 30433
subst 30421 30403 30409 30432 30434
subst 30408 30410 30391 30420 30435
s 9886
= 25410 30437
s 1565
= 1 30405
addS 373 17
law 30441
refl 30402
law 30443
subst 30440 30402 30439 30442 30444
= 635 193
+ 633 112
= 1 30447
refl 1565
law 30449
subst 30448 1565 127 4312 30450
refl 633
law 30452
subst 30446 127 1565 30451 30453
subst 4623 30439 30402 30445 30454
refl 25381
law 30456
subst 30438 633 30402 30455 30457
subst 30401 30404 30391 30436 30458
subst 30400 25381 30391 30459 30457
refl 30393
law 30461
subst 30399 30391 25381 30460 30462
+ 30373 30384
s 30464
+ 30375 30387
s 30466
= 30467 193
= 1 30395
* 30394 1
* 26247 1
* 25319 1
+ 30471 30472
= 30470 30473
+ 30345 5
* 30475 1
* 30345 1
+ 30477 59
= 30476 30478
all 30479
spec 80 24205 4312
spec 30480 585 30481
spec 30474 30364 30482
refl 30392
law 30484
subst 30469 30392 30464 30483 30485
refl 30465
law 30487
subst 30468 30464 30392 30486 30488
addS 30373 30384
law 30490
subst 30390 30465 30393 30489 30491
subst 30390 30393 30369 30463 30492
+ 30375 193
= 30382 30494
= 1 30387
= 30387 1
* 168 3037
* 584 30363
* 30498 30499
* 591 30355
* 1 30501
= 30502 30380
* 373 11153
= 1 30504
= 30504 1
* 373 909
* 633 23969
= 30508 643
refl 30507
law 30510
subst 30509 909 584 4312 30511
+ 30055 2464
+ 7552 30513
+ 5 30514
= 1 30508
= 30508 1
+ 5 7552
* 8218 30518
* 4672 28495
= 30520 1
+ 30518 30513
+ 28495 1
+ 17 9870
= 30523 30524
spec 27853 7552 27854
spec 30525 30513 30526
* 51 30518
* 112 30518
+ 30528 30529
* 51 28495
* 127 28495
+ 30531 30532
= 30533 1
+ 30518 30529
+ 28495 30532
= 30536 30523
= 30532 1
+ 2464 30055
spec 15933 30055 15934
* 112 7552
+ 148 30541
* 127 9868
+ 146 30543
= 30544 1
+ 2464 30541
+ 15930 30543
= 30547 15931
= 30543 1
* 5 421
* 17 14661
= 30551 70
refl 30550
law 30553
subst 30552 421 9868 28832 30554
* 2464 17
* 15930 1
* 17 9922
= 30557 30558
spec 9880 112 9881
spec 30559 17 30560
* 148 17
* 146 112
= 30563 2401
refl 30562
law 30565
subst 30564 148 2464 11500 30566
= 1 30563
* 146 1
* 127 70
= 30569 30570
spec 21327 5 21328
spec 30571 17 30572
subst 30568 30562 30541 30573 30566
subst 30549 30562 30556 30567 30574
subst 30549 30556 30550 30561 30575
subst 30549 30550 30055 30555 30576
refl 30546
law 30578
subst 30548 30541 30055 30577 30579
+ 1 30543
= 30544 30581
refl 30542
law 30583
subst 30582 148 2464 11500 30584
subst 30545 30546 30539 30580 30585
* 127 25
+ 146 9922
= 30587 30588
* 274 8
+ 6199 10470
= 30590 30591
all 30592
spec 74 112 4312
spec 30593 5 30594
spec 30589 7552 30595
subst 30538 30542 30539 30586 30596
subst 30538 30539 30513 30540 30597
refl 30535
law 30599
subst 30537 30529 30513 30598 30600
+ 1 30532
= 30533 30602
= 30531 1
+ 240 9975
+ 7551 9978
= 30606 1
+ 5 9975
+ 17 9978
= 30609 25
refl 30608
law 30611
subst 30610 9975 7552 10032 30612
+ 1 9978
= 30606 30614
refl 30605
law 30616
subst 30615 240 5 7556 30617
subst 30607 30608 30518 30613 30618
spec 29226 7552 29227
subst 30604 30605 30518 30619 30620
refl 30530
law 30622
subst 30603 30528 30518 30621 30623
subst 30534 30535 30522 30601 30624
spec 11512 30518 11513
subst 30521 30530 30522 30625 30626
subst 30521 30522 30515 30527 30627
* 8218 909
* 4672 23969
= 30630 11510
= 23969 1
* 9124 5
* 8218 17
= 30634 1
+ 240 69
+ 7551 421
= 30637 1
+ 5 69
+ 17 421
= 30640 25
refl 30639
law 30642
subst 30641 69 7552 9890 30643
= 30637 30080
refl 30636
law 30646
subst 30645 240 5 7556 30647
subst 30638 30639 30518 30644 30648
= 29300 29303
spec 7563 17 7564
spec 30650 5 30651
subst 30635 30636 30518 30649 30652
= 23969 7529
refl 909
law 30655
subst 30654 168 9124 9164 30656
subst 30632 30633 30518 30653 30657
refl 30629
law 30659
subst 30631 909 30518 30658 30660
* 1 23969
= 30508 30662
subst 30663 373 8218 8235 30511
subst 30517 30629 30519 30661 30664
subst 30517 30519 30515 30628 30665
subst 30516 30507 30515 30666 30511
* 9124 11486
+ 17 15930
* 8218 30669
= 30670 1
+ 7552 30055
+ 11486 30672
+ 9868 30149
+ 30669 30674
= 30675 1
+ 2464 30672
+ 5 30677
+ 15930 30674
+ 17 30679
= 30680 25
= 30679 1
+ 7552 30539
+ 15930 30149
+ 9868 30684
= 30685 9870
refl 30683
law 30687
subst 30686 30539 30513 30540 30688
+ 15930 9870
+ 9868 15931
= 30690 30691
+ 869 8
+ 869 1
+ 5 30694
= 30693 30695
all 30696
spec 34 2464 4312
spec 30697 7552 30698
spec 30692 30055 30699
subst 30682 30683 30514 30689 30700
refl 30678
law 30702
subst 30681 30677 30514 30701 30703
+ 30669 1
+ 17 15931
= 30705 30706
spec 27853 2464 27854
spec 30707 30672 30708
subst 30676 30678 30515 30704 30709
* 51 11486
* 17 11486
+ 30711 30712
* 51 30669
* 112 30669
+ 30714 30715
= 30716 1
+ 11486 30712
+ 30669 30715
= 30719 30705
= 30715 1
+ 69 30185
* 112 15930
+ 421 30723
= 30724 1
+ 7552 30185
+ 9868 30723
= 30727 9870
= 30723 1
* 7552 112
spec 9876 112 9882
* 421 127
= 30732 11497
refl 30195
law 30734
subst 30733 69 7552 9890 30735
= 1 30732
spec 9897 112 9904
subst 30737 30195 30185 30738 30735
subst 30729 30195 30730 30736 30739
subst 30729 30730 30055 30731 30740
refl 30726
law 30742
subst 30728 30185 30055 30741 30743
+ 1 30723
= 30724 30745
refl 30722
law 30747
subst 30746 69 7552 9890 30748
subst 30725 30726 30672 30744 30749
spec 9920 2464 9927
subst 30721 30722 30672 30750 30751
refl 30718
law 30753
subst 30720 30712 30672 30752 30754
+ 1 30715
= 30716 30756
= 30714 1
+ 240 29864
* 51 15930
+ 7551 30760
= 30761 1
+ 5 29864
+ 17 30760
= 30764 25
spec 56 2464 4312
refl 30763
law 30767
subst 30765 29864 2464 30766 30768
+ 1 30760
= 30761 30770
refl 30759
law 30772
subst 30771 240 5 7556 30773
subst 30762 30763 11486 30769 30774
spec 29226 2464 29227
subst 30758 30759 11486 30775 30776
refl 30713
law 30778
subst 30757 30711 11486 30777 30779
subst 30717 30718 30673 30755 30780
spec 30650 11486 30651
subst 30671 30713 30673 30781 30782
subst 30671 30673 30515 30710 30783
* 9124 3037
* 8218 11153
= 30786 29300
refl 30785
law 30788
subst 30787 3037 11486 11520 30789
* 1 11153
= 30504 30791
refl 30498
law 30793
subst 30792 168 9124 9164 30794
subst 30506 30785 30668 30790 30795
subst 30506 30668 30515 30784 30796
subst 30506 30515 30507 30667 30797
subst 30506 30507 24204 30512 30798
subst 30505 30498 24204 30799 30794
* 26246 1
= 30801 30380
= 1 30501
= 30501 1
* 584 373
* 30805 24204
* 591 633
* 30807 26246
* 1 26246
= 30808 30809
spec 9990 373 9991
refl 30806
law 30812
subst 30810 30805 24204 30811 30813
= 1 30808
* 30807 1
* 591 643
= 30816 30817
spec 10019 373 10020
spec 30818 24204 30819
subst 30815 30806 30499 30820 30813
subst 30804 30806 30329 30814 30821
refl 30499
law 30823
subst 30803 30499 30329 30822 30824
refl 30330
law 30826
subst 30802 30329 30499 30825 30827
subst 30503 24204 30498 30800 30828
* 11153 1
* 25319 30830
* 30504 9989
= 30831 30832
* 25365 59
* 640 11790
= 30834 30835
all 30836
* 9563 59
* 1486 70
= 30838 30839
all 30840
all 30841
spec 427 168 4312
spec 30842 584 30843
spec 30837 3037 30844
spec 30833 30363 30845
subst 30497 30500 30330 30829 30846
refl 30384
law 30848
subst 30496 30384 30330 30847 30849
refl 30378
law 30851
subst 30495 30330 30384 30850 30852
subst 30383 30386 30369 30493 30853
+ 30375 1
= 30376 30855
refl 30374
law 30857
subst 30856 30328 30331 4312 30858
subst 30377 30378 30369 30854 30859
+ 30356 1
* 26247 30861
+ 30375 30471
= 30862 30863
* 30345 8
+ 30346 30477
= 30865 30866
all 30867
spec 74 24205 4312
spec 30868 30364 30869
spec 30864 1 30870
subst 30372 30374 30369 30860 30871
mp 30370 30371 30872
intro 30873
mp 30362 30366 30874
intro 30875
mp 30354 4312 30876
intro 30877
gen 30878
mp 30334 30343 30879
intro 30880
dne 30881
mp 30327 4312 30882
intro 30883
gen 30884
mp 30253 30318 30885
intro 30886
dne 30887
mp 30250 4312 30888
intro 30889
gen 30890
mp 450 4312 30891
intro 30892
dne 30893
intro 30894
intro 30895
intro 30896
intro 30897
gen 30898
gen 30899
gen 30900
gen 30901
mp 473 30240 30902
intro 30903
* 14661 69
= 30905 1
* 112 83
* 112 69
* 127 30908
= 30909 1
* 112 21547
* 146 148
= 1 30912
spec 30571 70 30572
refl 423
law 30915
subst 30913 423 30911 30914 30916
= 30909 9922
= 30908 1
* 17 148
= 1 30920
= 30920 1
= 30920 70
refl 21547
law 30924
subst 30923 70 7529 10430 30925
subst 30922 30183 30051 30204 30926
subst 30921 21547 30051 30927 30925
* 17 64
= 30541 1
* 1 69
= 30550 59
refl 30931
law 30933
subst 30932 69 7552 9890 30934
* 7529 5
spec 10423 5 10425
* 70 5
= 30562 7529
refl 30938
law 30940
subst 30939 70 7529 10430 30941
= 1 30562
spec 9879 5 10435
subst 30943 30938 30929 30944 30941
subst 30930 30938 30936 30942 30945
subst 30930 30936 30931 30937 30946
subst 30930 30931 30051 30935 30947
= 30908 328
refl 83
law 30950
subst 30949 59 64 21584 30951
subst 30919 30929 30051 30948 30952
subst 30919 30051 21547 30928 30953
refl 30907
law 30955
subst 30918 83 21547 30954 30956
subst 30910 30911 423 30917 30957
spec 29140 59 29141
subst 30906 30907 423 30958 30959
gen 30960
gen 30961
gen 30962
gen 30963
mp 428 30904 30964
intro 30965
spec 236 1 4312
mp 235 30967 4312
* 17 29716
s 30969
= 1513 30970
imp 30971 89
all 30972
imp 30973 89
s 59
* 6 30975
= 30976 414
spec 30972 30975 4312
s 64
* 193 30979
* 1 1
* 1 30981
s 30982
= 30980 30983
subst 13906 5 193 4312 13945
* 6 5
s 30986
* 24440 30987
= 30988 1
+ 30981 30982
+ 30981 30990
+ 30981 30991
+ 1 30992
+ 1 30993
+ 1 30994
+ 51 30995
+ 51 30996
* 193 193
* 193 30998
s 30999
* 6 6
* 6 31001
s 31002
= 1 31003
= 31003 1
+ 30996 51
+ 412 413
+ 412 31007
+ 412 31008
+ 5 31009
+ 5 31010
+ 5 31011
+ 51 31012
+ 31013 51
= 31014 1
+ 30995 51
+ 51 31016
+ 31012 51
+ 51 31018
= 31019 231
= 31018 1
+ 51 30994
+ 1 31022
spec 29256 30994 29258
+ 30994 51
+ 1 31025
+ 31011 51
+ 5 31027
= 31028 8
= 31027 1
+ 51 30993
+ 1 31031
spec 29256 30993 29258
+ 30993 51
+ 1 31034
+ 31010 51
+ 5 31036
= 31037 8
= 31036 1
+ 51 30992
+ 1 31040
spec 29256 30992 29258
+ 30992 51
+ 1 31043
+ 31009 51
+ 5 31045
= 31046 8
= 31045 1
+ 51 30991
+ 30981 31049
+ 412 231
+ 412 1
+ 51 31052
= 31051 31053
+ 29716 8
+ 29716 1
+ 5 31056
= 31055 31057
all 31058
spec 34 30981 4312
spec 31059 51 31060
spec 31054 30991 31061
+ 30991 51
+ 30981 31063
+ 31008 51
+ 412 31065
= 31066 31052
= 31065 1
+ 51 30990
+ 30981 31069
spec 31054 30990 31061
+ 30990 51
+ 30981 31072
+ 31007 51
+ 412 31074
= 31075 31052
= 31074 1
+ 51 30982
+ 30981 31078
spec 31054 30982 31061
+ 30982 51
+ 30981 31081
+ 413 51
+ 412 31083
= 31084 31052
+ 413 1
+ 1 413
= 31086 31087
spec 15 30982 4312
spec 31088 51 31089
refl 31082
law 31091
subst 31085 31081 31078 31090 31092
+ 31007 1
+ 412 31086
= 31094 31095
+ 29716 5
+ 31097 1
= 31098 31055
all 31099
spec 23 30981 4312
spec 31100 30982 31101
spec 31096 51 31102
subst 31077 31082 31079 31093 31103
subst 31077 31079 31069 31080 31104
refl 31073
law 31106
subst 31076 31072 31069 31105 31107
+ 31008 1
+ 412 31094
= 31109 31110
spec 31100 30990 31101
spec 31111 51 31112
subst 31068 31073 31070 31108 31113
subst 31068 31070 31049 31071 31114
refl 31064
law 31116
subst 31067 31063 31049 31115 31117
+ 31009 1
+ 412 31109
= 31119 31120
spec 31100 30991 31101
spec 31121 51 31122
subst 31048 31064 31050 31118 31123
subst 31048 31050 31040 31062 31124
refl 31044
law 31126
subst 31047 31043 31040 31125 31127
+ 31010 1
+ 5 31119
= 31129 31130
spec 22 30992 27894
spec 31131 51 31132
subst 31039 31044 31041 31128 31133
subst 31039 31041 31031 31042 31134
refl 31035
law 31136
subst 31038 31034 31031 31135 31137
+ 31011 1
+ 5 31129
= 31139 31140
spec 22 30993 27894
spec 31141 51 31142
subst 31030 31035 31032 31138 31143
subst 31030 31032 31022 31033 31144
refl 31026
law 31146
subst 31029 31025 31022 31145 31147
+ 31012 1
+ 5 31139
= 31149 31150
spec 22 30994 27894
spec 31151 51 31152
subst 31021 31026 31023 31148 31153
subst 31021 31023 30996 31024 31154
refl 31017
law 31156
subst 31020 31016 30996 31155 31157
+ 31013 1
+ 51 31149
= 31159 31160
spec 12958 30995 12959
spec 31161 51 31162
subst 31015 31017 30997 31158 31163
s 30996
= 1 31014
+ 30996 0
s 31167
+ 31013 0
s 31169
= 31170 193
add0 30996
law 31172
refl 31168
law 31174
subst 31171 31167 30996 31173 31175
addS 30996 0
law 31177
subst 31015 31168 31165 31176 31178
refl 31006
law 31180
subst 31166 31006 31165 31179 31181
= 31003 193
= 31002 1
+ 1 30981
+ 1 31185
+ 51 31186
* 231 31187
+ 5 412
+ 5 31189
+ 51 31190
* 7543 31191
= 31192 1
+ 1 30991
+ 31187 31194
+ 5 31008
+ 31191 31196
= 31197 1
+ 31186 31194
+ 51 31199
+ 31190 31196
+ 51 31201
= 31202 231
= 31201 1
+ 31185 31194
+ 1 31205
+ 31189 31196
+ 5 31207
= 31208 8
= 31207 1
+ 30981 31194
+ 1 31211
+ 412 31196
+ 5 31213
= 31214 8
+ 412 8
+ 5 31052
= 31216 31217
spec 31059 1 31060
spec 31218 30991 31219
refl 31212
law 31221
subst 31215 31211 30993 31220 31222
+ 31189 1
= 31224 31217
spec 22 30981 27894
spec 31225 31194 31226
subst 31210 31212 30994 31223 31227
refl 31206
law 31229
subst 31209 31205 30994 31228 31230
+ 31190 1
+ 5 31224
= 31232 31233
spec 22 31185 27894
spec 31234 31194 31235
subst 31204 31206 30995 31231 31236
refl 31200
law 31238
subst 31203 31199 30995 31237 31239
+ 31191 1
+ 51 31232
= 31241 31242
spec 12958 31186 12959
spec 31243 31194 31244
subst 31198 31200 30996 31240 31245
* 51 31187
* 1 31187
+ 31247 31248
* 51 31191
* 5 31191
+ 31250 31251
= 31252 1
+ 31187 31248
+ 31191 31251
= 31255 31241
= 31251 1
* 1 31186
+ 52 31258
* 5 31190
+ 9937 31260
= 31261 1
+ 1 31258
+ 5 31260
= 31264 8
= 31260 1
* 1 31185
+ 30981 31267
* 5 31189
+ 412 31269
= 31270 31052
* 5 8
+ 412 59
= 31272 31273
spec 73 1 10382
spec 31274 30981 31275
refl 31268
law 31277
subst 31271 31267 30990 31276 31278
spec 31274 31185 31275
subst 31266 31268 30991 31279 31280
refl 31263
law 31282
subst 31265 31258 30991 31281 31283
+ 1 31260
= 31261 31285
refl 31259
law 31287
subst 31286 52 1 10375 31288
subst 31262 31263 31194 31284 31289
spec 10381 31186 10383
subst 31257 31259 31194 31290 31291
refl 31254
law 31293
subst 31256 31248 31194 31292 31294
+ 1 31251
= 31252 31296
= 31250 1
* 51 31186
+ 15240 31299
* 51 31190
+ 15240 31301
= 31302 1
+ 51 31299
+ 51 31301
= 31305 231
= 31301 1
* 51 31185
+ 55 31308
* 51 31189
+ 240 31310
= 31311 1
+ 1 31308
+ 5 31310
= 31314 8
= 31310 1
* 51 30981
+ 55 31317
* 51 412
+ 240 31319
= 31320 1
+ 1 31317
+ 5 31319
= 31323 8
spec 56 30981 4312
refl 31322
law 31326
subst 31324 31317 30981 31325 31327
+ 1 31319
= 31320 31329
refl 31318
law 31331
subst 31330 55 1 21983 31332
subst 31321 31322 31185 31328 31333
spec 21484 1 21485
spec 21483 30981 31335
subst 31316 31318 31185 31334 31336
refl 31313
law 31338
subst 31315 31308 31185 31337 31339
+ 1 31310
= 31311 31341
refl 31309
law 31343
subst 31342 55 1 21983 31344
subst 31312 31313 31186 31340 31345
spec 21483 31185 31335
subst 31307 31309 31186 31346 31347
refl 31304
law 31349
subst 31306 31299 31186 31348 31350
+ 1 31301
= 31302 31352
refl 31300
law 31354
subst 31353 15240 51 15241 31355
subst 31303 31304 31187 31351 31356
spec 29882 31186 29883
subst 31298 31300 31187 31357 31358
refl 31249
law 31360
subst 31297 31247 31187 31359 31361
subst 31253 31254 31195 31295 31362
spec 7562 31187 7565
subst 31193 31249 31195 31363 31364
subst 31193 31195 30996 31246 31365
* 231 30998
* 7543 31001
= 31368 7560
= 31001 1
* 231 231
* 7543 7543
= 31372 1
+ 231 31185
spec 12957 31185 30305
* 1 231
+ 29880 31376
* 51 7543
* 5 7543
+ 31378 31379
= 31380 1
+ 231 31376
+ 7543 31379
= 31383 12955
= 31379 1
+ 52 30981
+ 9937 412
+ 1 412
= 31387 31388
refl 31386
law 31390
subst 31389 52 1 10375 31391
spec 10381 1 10383
subst 31385 31386 31185 31392 31393
refl 31382
law 31395
subst 31384 31376 31185 31394 31396
+ 1 31379
= 31380 31398
= 31378 1
+ 15240 240
= 31401 1
+ 51 55
+ 51 240
= 31404 231
refl 31403
law 31406
subst 31405 55 1 21983 31407
+ 1 240
= 31401 31409
refl 29881
law 31411
subst 31410 15240 51 15241 31412
subst 31402 31403 231 31408 31413
spec 29882 1 29883
subst 31400 29881 231 31414 31415
refl 31377
law 31417
subst 31399 29880 231 31416 31418
subst 31381 31382 31374 31397 31419
spec 7562 231 7565
subst 31373 31377 31374 31420 31421
subst 31373 31374 31187 31375 31422
* 231 193
* 7543 6
= 31425 7560
refl 31424
law 31427
subst 31426 193 231 7597 31428
* 1 6
= 31001 31430
refl 30998
law 31432
subst 31431 193 231 7597 31433
subst 31370 31424 31371 31429 31434
subst 31370 31371 31187 31423 31435
refl 31367
law 31437
subst 31369 30998 31187 31436 31438
* 1 31001
= 31002 31440
refl 30999
law 31442
subst 31441 193 231 7597 31443
subst 31184 31367 31188 31439 31444
subst 31184 31188 30996 31366 31445
refl 31000
law 31447
subst 31183 30999 30996 31446 31448
subst 31005 31165 31006 31182 31449
subst 31005 31006 30997 31164 31450
subst 31004 31000 30997 31451 31448
+ 51 231
+ 51 31185
* 31453 31454
+ 51 7543
+ 51 31189
* 31456 31457
= 31458 1
+ 1 31194
+ 51 31460
+ 31454 31461
+ 5 31196
+ 51 31463
+ 31457 31464
= 31465 1
+ 31185 31461
+ 51 31467
+ 31189 31464
+ 51 31469
= 31470 231
= 31469 1
+ 30981 31461
+ 1 31473
+ 412 31464
+ 5 31475
= 31476 8
= 31475 1
+ 30981 31460
+ 51 31479
+ 412 31463
+ 51 31481
= 31482 231
= 31481 1
spec 31218 31194 31219
subst 31484 31212 30994 31223 31485
refl 31480
law 31487
subst 31483 31479 30994 31486 31488
spec 31054 31460 31061
subst 31478 31480 31022 31489 31490
refl 31474
law 31492
subst 31477 31473 31022 31491 31493
spec 31225 31461 31226
subst 31472 31474 31023 31494 31495
subst 31472 31023 30996 31024 31496
refl 31468
law 31498
subst 31471 31467 30996 31497 31499
+ 31457 1
+ 51 31224
= 31501 31502
spec 12958 31185 12959
spec 31503 31461 31504
subst 31466 31468 30997 31500 31505
* 51 31454
* 231 31454
+ 31507 31508
* 51 31457
* 7543 31457
+ 31510 31511
= 31512 1
+ 31454 31508
+ 31457 31511
= 31515 31501
= 31511 1
+ 1 30990
+ 31454 31518
+ 5 31007
+ 31457 31520
= 31521 1
+ 31185 31518
+ 51 31523
+ 31189 31520
+ 51 31525
= 31526 231
= 31525 1
+ 30981 31518
+ 1 31529
+ 412 31520
+ 5 31531
= 31532 8
spec 31218 30990 31219
refl 31530
law 31535
subst 31533 31529 31194 31534 31536
spec 31225 31518 31226
subst 31528 31530 31460 31537 31538
refl 31524
law 31540
subst 31527 31523 31460 31539 31541
spec 31503 31518 31504
subst 31522 31524 31461 31542 31543
* 1 31454
+ 31507 31545
* 5 31457
+ 31510 31547
= 31548 1
+ 31454 31545
+ 31457 31547
= 31551 31501
= 31547 1
+ 52 31267
+ 9937 31269
= 31555 1
+ 1 31267
+ 5 31269
= 31558 8
refl 31557
law 31560
subst 31559 31267 30990 31276 31561
+ 1 31269
= 31555 31563
refl 31554
law 31565
subst 31564 52 1 10375 31566
subst 31556 31557 31518 31562 31567
spec 10381 31185 10383
subst 31553 31554 31518 31568 31569
refl 31550
law 31571
subst 31552 31545 31518 31570 31572
+ 1 31547
= 31548 31574
= 31510 1
+ 15240 31308
+ 15240 31310
= 31578 1
+ 51 31308
+ 51 31310
= 31581 231
refl 31580
law 31583
subst 31582 31308 31185 31337 31584
= 31578 31341
refl 31577
law 31587
subst 31586 15240 51 15241 31588
subst 31579 31580 31454 31585 31589
spec 29882 31185 29883
subst 31576 31577 31454 31590 31591
refl 31546
law 31593
subst 31575 31507 31454 31592 31594
subst 31549 31550 31519 31573 31595
spec 7562 31454 7565
subst 31517 31546 31519 31596 31597
subst 31517 31519 31461 31544 31598
refl 31514
law 31600
subst 31516 31508 31461 31599 31601
+ 1 31511
= 31512 31603
refl 31509
law 31605
subst 31604 31507 31454 31592 31606
subst 31513 31514 31462 31602 31607
* 31456 1
+ 55 7560
= 31609 31610
spec 7563 231 7564
spec 31611 31454 31612
subst 31459 31509 31462 31608 31613
subst 31459 31462 30997 31506 31614
* 193 1
s 31616
* 31453 31617
* 31456 30987
= 31619 31609
= 30987 1
+ 31185 51
+ 31189 51
= 31623 1
+ 51 30981
+ 1 31625
spec 29256 30981 29258
+ 30981 51
+ 1 31628
+ 412 51
+ 5 31630
= 31631 8
= 31052 31388
spec 15 30981 4312
spec 31633 51 31634
refl 31629
law 31636
subst 31632 31628 31625 31635 31637
spec 31225 51 31226
subst 31624 31629 31626 31638 31639
subst 31624 31626 31454 31627 31640
s 31185
= 1 31623
+ 31185 0
s 31644
+ 31189 0
s 31646
= 31647 193
add0 31185
law 31649
refl 31645
law 31651
subst 31648 31644 31185 31650 31652
addS 31185 0
law 31654
subst 31624 31645 31642 31653 31655
refl 31622
law 31657
subst 31643 31622 31642 31656 31658
= 30987 193
= 30986 1
* 231 1
* 7543 5
= 31663 1
+ 55 30981
+ 240 412
= 31666 31388
refl 31665
law 31668
subst 31667 55 1 21983 31669
spec 7562 1 7565
subst 31664 31665 31185 31670 31671
= 30986 64
refl 31616
law 31674
subst 31673 193 231 7597 31675
subst 31661 31662 31185 31672 31676
refl 31617
law 31678
subst 31660 31616 31185 31677 31679
subst 31621 31642 31622 31659 31680
subst 31621 31622 31454 31641 31681
refl 31618
law 31683
subst 31620 31617 31454 31682 31684
* 1 30987
= 30988 31686
s 193
= 24440 1
+ 231 51
+ 7543 51
= 31691 1
+ 51 7525
+ 51 7530
= 31694 231
refl 31693
law 31696
subst 31695 7525 231 7571 31697
spec 12957 51 30305
subst 31692 31693 31453 31698 31699
s 231
= 1 31691
+ 231 0
s 31703
+ 7543 0
s 31705
= 31706 193
add0 231
law 31708
refl 31704
law 31710
subst 31707 31703 231 31709 31711
addS 231 0
law 31713
subst 31692 31704 31701 31712 31714
refl 31690
law 31716
subst 31702 31690 31701 31715 31717
= 24440 193
refl 31688
law 31720
subst 31719 193 231 7597 31721
subst 31689 31701 31690 31718 31722
subst 31689 31690 31453 31700 31723
* 31688 31617
refl 31725
law 31726
subst 31687 31688 31453 31724 31727
subst 30989 31618 31455 31685 31728
subst 30989 31455 30997 31615 31729
subst 30989 30997 31000 31452 31730
subst 30984 193 5 30985 31731
mp 30977 30978 31732
intro 31733
mp 30974 4312 31734
intro 31735
gen 31736
mp 196 30968 31737
intro 31738
dne 31739
intro 31740
gen 31741
mp 420 30966 31742
intro 31743
imp 400 89
all 31745
= 26629 17
imp 31747 89
all 31748
imp 31749 89
imp 31750 89
imp 688 31751
imp 31752 89
imp 31753 89
all 31754
imp 31755 89
spec 390 7598 4312
spec 31756 17 31757
imp 696 89
all 31759
imp 31760 89
spec 31759 1 4312
imp 26636 696
* 453 1
+ 31764 5
= 31765 584
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
imp 23934 31770
imp 31771 89
imp 31772 23943
all 31773
= 393 591
imp 31775 89
all 31776
imp 31777 89
imp 31778 89
imp 264 31779
imp 31780 89
= 591 266
imp 31782 89
all 31783
imp 31784 89
imp 31785 89
imp 264 31786
imp 31787 89
imp 31781 31788
all 31789
all 31790
spec 404 112 4312
spec 31791 17 31792
spec 31774 5 31793
spec 31763 1 31794
mp 400 31795 4312
mp 273 31762 31796
intro 31797
mp 31761 4312 31798
intro 31799
gen 31800
mp 31746 31758 31801
intro 31802
dne 31803
gen 31804
gen 31805
gen 31806
mp 411 31744 31807
intro 31808
mp 399 4312 26775
intro 31810
dne 31811
mp 264 4312 31812
mp 397 4312 4312
intro 31814
intro 31815
mp 399 4312 31816
intro 31817
dne 31818
spec 536 1 4312
= 1 26788
subst 31821 393 127 4312 26796
subst 9562 393 266 26797 31822
mp 267 31820 31823
intro 31824
mp 538 4312 31825
intro 31826
gen 31827
mp 396 31819 31828
intro 31829
dne 31830
mp 270 31813 31831
intro 31832
intro 31833
gen 31834
gen 31835
gen 31836
gen 31837
mp 405 31809 31838
intro 31839
= 379 168
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
imp 377 31845
imp 31846 89
imp 31847 89
all 31848
imp 31849 89
imp 389 31850
all 31851
= 7 168
imp 31853 89
all 31854
imp 31855 89
+ 1513 5
= 31857 0
imp 31858 89
all 31859
imp 31860 89
imp 31861 89
imp 31856 31862
imp 31863 89
imp 31864 89
all 31865
imp 31866 89
ind 389
+ 58 0
= 31869 0
imp 31870 89
all 31871
imp 31872 89
imp 31873 89
imp 314 31874
imp 31875 89
spec 31865 0 4312
mp 314 4312 30255
* 193 0
+ 31879 0
= 31880 0
spec 31871 0 4312
* 6 0
+ 31883 0
= 31884 1
mul0 193
law 31886
add0 31879
law 31888
subst 31885 31879 0 31887 31889
mp 31881 31882 31890
intro 31891
mp 31873 31878 31892
intro 31893
mp 31876 31877 31894
intro 31895
mp 31867 31868 31896
+ 643 5
= 31898 373
imp 31899 89
all 31900
imp 31901 89
imp 31902 89
imp 5585 31903
imp 31904 89
imp 31905 89
all 31906
imp 31907 89
mp 383 4312 4312
intro 31909
intro 31910
mp 385 4312 31911
intro 31912
dne 31913
+ 19663 5
= 31915 633
imp 31916 89
all 31917
imp 31918 89
imp 31919 89
imp 5748 31920
imp 31921 89
imp 31922 89
all 31923
imp 31924 89
= 6 373
imp 31926 89
= 18103 633
imp 31928 89
all 31929
imp 31930 89
+ 643 168
= 31932 373
imp 31933 89
all 31934
imp 31935 89
imp 31936 89
imp 31931 31937
imp 31938 89
spec 31923 6 4312
imp 30284 89
imp 31941 18163
imp 3888 31942
spec 210 6 4312
spec 31943 373 31944
mp 26012 31945 4312
mp 31927 31946 4312
mp 31931 4312 31947
+ 378 6
= 31949 168
spec 31934 1 4312
+ 640 168
= 31952 1
s 379
s 26818
= 31955 193
refl 31954
law 31957
subst 31956 379 17 4312 31958
addS 378 5
law 31960
subst 31953 31954 168 31959 31961
mp 31950 31951 31962
intro 31963
mp 31936 31948 31964
intro 31965
mp 31939 31940 31966
intro 31967
mp 31925 4312 31968
intro 31969
+ 643 0
= 31971 373
imp 31972 89
all 31973
imp 31974 89
imp 31975 89
imp 19530 31976
imp 31977 89
spec 31923 0 4312
spec 314 112 4312
mp 19530 4312 31980
* 373 193
+ 31982 0
= 31983 168
spec 31973 193 4312
+ 27220 0
= 31986 1
+ 378 373
= 27066 1
+ 64 1
+ 64 168
= 31990 31991
= 1 168
refl 6
law 31994
subst 31993 6 373 4312 31995
subst 11479 373 6 31996 6415
+ 58 6
refl 31998
law 31999
subst 31992 6 373 31997 32000
subst 31989 31949 168 31962 32001
mulS 373 1
law 32003
add0 31982
law 32005
subst 31987 31982 31988 32004 32006
subst 31987 31988 168 32002 32007
mp 31984 31985 32008
intro 32009
mp 31975 31981 32010
intro 32011
mp 31978 31979 32012
intro 32013
mp 31925 4312 32014
intro 32015
mp 31927 31970 32016
intro 32017
dne 32018
mp 31925 4312 32019
intro 32020
gen 32021
mp 382 31914 32022
intro 32023
dne 32024
intro 32025
mp 385 4312 26957
intro 32027
dne 32028
mp 377 32026 32029
mp 31908 4312 32030
intro 32031
gen 32032
mp 388 4312 32033
intro 32034
dne 32035
intro 32036
gen 32037
mp 31852 31897 32038
gen 32039
mp 391 31840 32040
intro 32041
imp 18168 358
imp 235 32043
all 32044
imp 32045 362
imp 32046 89
imp 32047 89
imp 235 32048
imp 32049 89
imp 32050 89
all 32051
imp 32052 89
imp 370 32053
all 32054
imp 17441 358
imp 235 32056
all 32057
imp 32058 200
imp 32059 89
imp 32060 89
imp 235 32061
imp 32062 89
imp 32063 89
all 32064
imp 32065 89
ind 370
= 59 168
imp 32068 89
all 32069
imp 32070 89
imp 17441 32071
imp 235 32072
all 32073
imp 102 89
imp 32074 32075
imp 32076 89
imp 32077 89
imp 314 32078
imp 32079 89
spec 32064 193 4312
= 231 0
imp 32082 89
all 32083
imp 32084 89
spec 181 0 4312
spec 5543 1 5544
spec 5542 0 32087
mp 235 32088 4312
mp 17441 32089 4312
mp 32085 32086 32090
intro 32091
dne 32092
intro 32093
intro 32094
gen 32095
mp 32074 4312 32096
mp 102 32097 26611
intro 32098
mp 32077 31878 32099
intro 32100
mp 32080 32081 32101
intro 32102
mp 32066 32067 32103
= 8 633
imp 32105 89
all 32106
imp 32107 89
imp 32108 358
imp 235 32109
all 32110
imp 707 89
imp 32111 32112
imp 32113 89
imp 32114 89
imp 235 32115
imp 32116 89
imp 32117 89
all 32118
imp 32119 89
* 5 168
= 231 32121
imp 32122 89
all 32123
imp 32124 89
* 17 373
= 59 32126
imp 32127 89
all 32128
imp 32129 89
imp 18168 32130
imp 235 32131
all 32132
= 113 32121
imp 32134 89
all 32135
imp 32136 89
imp 32137 89
imp 32133 32138
imp 32139 89
imp 32140 89
imp 32125 32141
imp 32142 89
spec 32118 31430 4312
= 231 168
imp 32145 89
all 32146
imp 32147 89
spec 325 6 15721
mp 235 32149 4312
spec 314 5 4312
mp 32148 32150 32151
mp 32125 4312 32152
imp 31993 89
= 70 112
imp 32155 89
all 32156
imp 32157 89
= 70 148
imp 32159 89
all 32160
imp 32161 89
imp 32158 32162
spec 339 1 4312
spec 338 5 32164
spec 32163 168 32165
imp 436 488
imp 235 32167
spec 32168 1 4312
mp 235 32169 4312
spec 341 17 29599
spec 209 168 27307
mp 18168 32172 4312
mp 32154 32173 4312
mp 377 32171 32174
mp 354 32170 32175
mp 358 32166 32176
mp 32130 4312 32177
intro 32178
= 64 32121
spec 32128 5 4312
= 7529 32126
subst 7320 1 168 4312 7357
= 378 11229
spec 66 168 4312
spec 32184 5 32185
subst 32182 168 1 32183 32186
mp 32180 32181 32187
intro 32188
mp 32130 4312 32189
intro 32190
mp 32154 32179 32191
intro 32192
dne 32193
intro 32194
intro 32195
gen 32196
mp 32133 4312 32197
= 8 32121
imp 32199 89
all 32200
imp 32201 89
spec 25809 1 25810
spec 27449 31430 32203
mp 121 32204 4312
spec 349 1 4312
spec 348 6 32206
mp 32148 32207 32151
mp 32202 32205 32208
mp 32137 32198 32209
intro 32210
mp 32140 32153 32211
intro 32212
mp 32143 32144 32213
intro 32214
intro 32215
mp 121 4312 4312
intro 32217
intro 32218
mp 363 4312 32219
intro 32220
dne 32221
mp 121 32216 32222
intro 32223
mp 361 4312 4312
intro 32225
intro 32226
mp 363 4312 32227
intro 32228
dne 32229
mp 361 32224 32230
intro 32231
mp 364 4312 4312
intro 32233
intro 32234
mp 366 4312 32235
intro 32236
dne 32237
mp 364 32232 32238
intro 32239
mp 366 4312 25977
intro 32241
dne 32242
mp 235 32240 32243
intro 32244
mp 367 32245 4312
mp 32120 4312 32246
intro 32247
gen 32248
mp 369 4312 32249
intro 32250
dne 32251
intro 32252
gen 32253
mp 32055 32104 32254
gen 32255
mp 372 32042 32256
intro 32257
+ 9939 1
= 32259 69
imp 32260 89
all 32261
imp 32262 89
= 25 9939
imp 32264 89
all 32265
imp 32266 89
= 113 28677
imp 32268 89
all 32269
imp 32270 89
+ 28677 1
= 32272 5
imp 32273 89
all 32274
imp 32275 89
imp 32276 121
imp 32271 32277
spec 27450 9937 27451
spec 32278 59 32279
= 5 9937
spec 7317 9937 7318
= 1 9939
refl 9937
law 32284
subst 32283 9937 5 9943 32285
mp 32281 32282 32286
mp 32267 32280 32287
= 32272 148
imp 32289 89
all 32290
imp 32291 89
imp 235 32292
imp 18620 32293
= 147 9898
imp 32295 89
all 32296
imp 32297 89
imp 108 32298
imp 18675 32299
all 32300
+ 10511 1
= 32302 148
imp 32303 89
all 32304
imp 32305 89
imp 108 32306
imp 2910 32307
all 32308
all 32309
spec 157 5 4312
spec 32310 5 32311
spec 32301 51 32312
spec 32294 1 32313
mp 18960 32314 26006
mp 235 32315 4312
mp 32263 32288 32316
intro 32317
gen 32318
gen 32319
mp 350 32258 32320
intro 32321
+ 3163 1
= 32323 7530
imp 32324 89
all 32325
imp 32326 89
= 20380 18
imp 32328 89
all 32329
imp 32330 89
imp 32331 14056
all 32332
spec 166 5 4312
spec 32333 1 32334
spec 164 51 32335
= 169 7530
imp 32337 89
all 32338
imp 32339 89
= 32323 168
imp 32341 89
all 32342
imp 32343 89
= 3055 373
imp 32345 89
all 32346
imp 32347 89
= 3055 5
imp 32349 89
all 32350
imp 32351 89
imp 3888 32352
imp 32348 32353
= 3668 17
imp 32355 89
all 32356
imp 32357 89
imp 108 11452
imp 32358 32359
all 32360
spec 125 7530 4312
spec 32361 6 32362
spec 32354 7525 32363
= 7530 6
imp 30287 32352
spec 110 7530 4312
spec 32366 6 32367
subst 31993 6 7543 30298 31995
subst 30287 7543 6 32369 30285
mp 32365 32368 32370
mp 32344 32364 32371
= 7 7530
imp 32373 89
all 32374
imp 32375 89
= 737 168
imp 32377 89
all 32378
imp 32379 89
imp 186 3888
imp 32380 32381
spec 16720 193 16721
spec 32382 7525 32383
mp 173 32384 4312
= 193 7525
imp 7578 186
spec 110 193 4312
spec 32387 7525 32388
mp 32386 32389 8135
mp 32376 32385 32390
mp 32340 32372 32391
mp 32327 32336 32392
intro 32393
gen 32394
gen 32395
mp 343 32322 32396
intro 32397
= 9922 421
imp 32399 89
all 32400
imp 32401 89
* 112 64
= 32403 69
spec 32400 64 4312
* 127 7552
= 32406 1
* 328 5
* 9898 17
= 32409 7529
refl 32408
law 32411
subst 32410 328 17 4312 32412
= 1 32409
spec 21327 1 21328
spec 9901 5 32415
subst 32414 32408 32403 32416 32412
subst 32407 32408 69 32413 32417
mp 32404 32405 32418
intro 32419
mp 32402 4312 32420
intro 32421
gen 32422
mp 331 4312 32423
intro 32424
dne 32425
intro 32426
gen 32427
gen 32428
gen 32429
mp 340 32398 32430
intro 32431
+ 15240 1
= 32433 69
imp 32434 89
all 32435
imp 32436 89
= 231 15240
imp 32438 89
all 32439
imp 32440 89
= 32433 5
imp 32442 89
all 32443
imp 32444 89
imp 32445 235
imp 32441 32446
spec 5543 15240 5544
spec 32447 59 32448
= 51 15240
= 51 1
imp 32451 235
spec 110 51 4312
spec 32452 15240 32453
= 1 15240
refl 15240
law 32456
subst 32455 15240 51 15241 32457
mp 32450 32454 32458
mp 32441 32449 32459
= 32433 148
imp 32461 89
all 32462
imp 32463 89
imp 235 32464
imp 565 32465
= 27497 9898
imp 32467 89
all 32468
imp 32469 89
imp 108 32470
imp 432 32471
all 32472
spec 27512 5 27513
spec 32473 51 32474
spec 32466 1 32475
mp 319 32476 4312
mp 235 32477 4312
mp 32437 32460 32478
intro 32479
intro 32480
gen 32481
gen 32482
mp 327 32432 32483
intro 32484
imp 97 314
spec 175 0 4312
spec 32486 1 32487
mp 97 32488 17468
gen 32489
mp 315 32485 32490
intro 32491
s 20848
+ 32493 1
= 32494 280
imp 32495 89
all 32496
imp 32497 89
+ 285 20848
= 51 32499
imp 32500 89
all 32501
imp 32502 89
imp 32503 89
imp 32498 32504
imp 32505 89
imp 24761 32506
imp 258 32507
all 32508
all 32509
imp 32510 24773
imp 32511 89
imp 32512 89
imp 24754 32513
imp 32514 89
imp 32515 89
all 32516
imp 32517 89
spec 307 51 4312
+ 15942 1
= 32520 24813
imp 32521 89
all 32522
imp 32523 89
+ 24818 2464
= 51 32525
imp 32526 89
all 32527
imp 32528 89
imp 32529 89
imp 32524 32530
imp 32531 89
imp 24811 32532
imp 258 32533
all 32534
all 32535
imp 32536 24831
imp 32537 89
imp 32538 89
imp 24796 32539
imp 32540 89
spec 32516 51 4312
mp 32536 4312 24917
mp 24796 32543 24902
intro 32544
mp 32538 24903 32545
intro 32546
mp 32541 32542 32547
intro 32548
mp 32518 32519 32549
intro 32550
gen 32551
mp 310 32492 32552
intro 32553
spec 11574 1 11575
mp 235 32555 4312
mp 4593 32556 17502
intro 32557
mp 192 17514 32558
intro 32559
gen 32560
mp 237 32554 32561
intro 32562
imp 117 89
= 221 220
* 112 193
= 220 32566
imp 32567 18207
imp 1880 32568
= 32566 221
imp 32570 15183
imp 14056 32571
all 32572
spec 226 5 4312
spec 32573 17 32574
spec 32569 1 32575
imp 32112 436
spec 206 17 4312
spec 32577 5 32578
mp 32564 32579 4312
mp 447 32576 32580
* 112 6
= 1 32582
refl 220
law 32584
subst 32583 220 221 4312 32585
mp 32565 32581 32586
subst 13906 5 17 32587 13945
mp 37 4312 32588
intro 32589
= 32566 220
imp 32591 5209
imp 132 32592
* 127 193
= 32594 221
= 127 5
imp 32595 32596
imp 9381 32597
all 32598
spec 226 17 4312
spec 32599 5 32600
spec 32593 1 32601
mp 117 32602 4312
mp 222 32603 4312
mp 37 4312 32604
intro 32605
mp 32564 32590 32606
intro 32607
dne 32608
intro 32609
gen 32610
gen 32611
gen 32612
mp 230 32563 32613
intro 32614
= 31430 0
= 127 128
= 1 2958
refl 8225
law 32619
subst 32618 8225 112 4634 32620
subst 32617 0 1 17502 32621
subst 5210 113 17 4312 32622
intro 32623
= 31990 0
= 21574 0
imp 32626 191
spec 218 64 4312
spec 32627 1 32628
+ 7552 5
= 32630 1
= 1 32121
mulS 1 5
law 32633
refl 31430
law 32635
subst 32632 31430 31990 32634 32636
subst 32631 31430 0 4312 32637
mp 32625 32629 32638
mp 191 32624 32639
intro 32640
+ 32582 31430
+ 32582 0
= 32642 32643
+ 1 32121
= 32645 7581
= 32121 0
imp 32646 32647
+ 1 32126
= 32649 13
= 32126 5
imp 32650 32651
all 32652
spec 46 31430 4312
spec 32653 0 32654
spec 32648 32582 32655
* 127 168
+ 32657 32121
= 32658 1
* 113 6
* 10497 168
= 32661 1
* 17 6
* 112 168
= 32664 1
+ 32657 0
= 1 32666
add0 32582
law 32668
refl 32643
law 32670
subst 32667 32643 32582 32669 32671
= 1 32657
refl 32582
law 32674
subst 32673 32582 32663 4312 32675
subst 32665 32582 32643 32672 32676
= 32661 3038
refl 32660
law 32679
subst 32678 113 17 4312 32680
subst 32662 32663 32643 32677 32681
+ 2464 112
+ 64 32683
+ 1 32684
= 1 32661
* 9144 7543
+ 5 127
* 32688 9124
= 32689 1
+ 1 64
+ 32691 32683
+ 30518 1
+ 5 21574
= 32693 32694
spec 22 64 27894
spec 32695 32683 32696
* 1 7543
* 112 7543
+ 32698 32699
* 5 9124
* 127 9124
+ 32701 32702
= 32703 1
+ 32691 32699
+ 30518 32702
= 32706 32693
= 32702 1
+ 112 2464
spec 5147 2464 5148
+ 28677 148
* 127 51
+ 32712 146
= 32713 1
+ 112 148
+ 127 146
= 32716 128
refl 32715
law 32718
subst 32717 148 2464 11500 32719
= 32713 11504
spec 53 112 4312
refl 32711
law 32723
subst 32721 28677 112 32722 32724
subst 32714 32715 32709 32720 32725
* 127 231
+ 32712 9922
= 32727 32728
spec 30593 51 30594
spec 32729 5 32730
subst 32708 32711 32709 32726 32731
subst 32708 32709 32683 32710 32732
refl 32705
law 32734
subst 32707 32699 32683 32733 32735
+ 1 32702
= 32703 32737
= 32701 1
+ 52 64
+ 9937 7552
= 32741 7554
refl 32740
law 32743
subst 32742 52 1 10375 32744
spec 10381 5 10383
subst 32739 32740 32691 32745 32746
refl 32700
law 32748
subst 32738 32698 32691 32747 32749
subst 32704 32705 32692 32736 32750
* 32688 1
+ 59 9922
= 32752 32753
spec 79 112 28007
spec 32754 7543 32755
subst 32690 32700 32692 32751 32756
subst 32690 32692 32685 32697 32757
* 9144 6
* 32688 168
= 32760 32752
refl 32759
law 32762
subst 32761 6 7543 30298 32763
spec 5147 1 5148
subst 32678 113 9144 32765 32680
subst 32662 32759 32687 32764 32766
subst 32662 32687 32685 32758 32767
subst 32686 32660 32685 32768 32680
+ 32683 32691
+ 15930 127
+ 32771 30518
= 32772 1
+ 64 112
+ 1 32774
+ 2464 32775
+ 7552 127
+ 5 32777
+ 15930 32778
= 32779 1
+ 2464 32774
+ 1 32781
+ 15930 32777
+ 5 32783
= 32784 8
+ 15930 21574
+ 7552 15931
= 32786 32787
spec 30697 64 30698
spec 32788 112 32789
refl 32782
law 32791
subst 32785 32781 32684 32790 32792
spec 30697 1 30698
spec 29749 32774 32794
subst 32780 32782 32685 32793 32795
+ 112 32691
+ 2464 32797
+ 127 30518
+ 15930 32799
= 32800 15931
= 32799 1
+ 112 64
+ 1 32803
+ 127 7552
+ 5 32805
= 32806 8
spec 5147 64 5148
refl 32804
law 32809
subst 32807 32803 32774 32808 32810
spec 28302 64 28303
subst 32802 32804 32775 32811 32812
refl 32798
law 32814
subst 32801 32797 32775 32813 32815
+ 32771 1
+ 15930 128
= 32817 32818
+ 869 5
+ 32820 1
= 32821 30693
all 32822
spec 23 2464 4312
spec 32823 112 32824
spec 32819 32691 32825
subst 32773 32798 32776 32816 32826
subst 32773 32776 32685 32796 32827
+ 32683 31430
+ 32771 32121
= 32830 32817
= 32121 1
= 32121 59
subst 32833 6 7543 30298 32636
subst 32832 32698 32691 32747 32834
refl 32829
law 32836
subst 32831 31430 32691 32835 32837
= 32658 32645
= 32657 1
= 32657 9922
subst 32841 6 7543 30298 32675
subst 32840 32699 32683 32733 32842
refl 32642
law 32844
subst 32839 32582 32683 32843 32845
subst 32659 32829 32770 32838 32846
subst 32659 32770 32685 32828 32847
subst 32659 32685 32660 32769 32848
subst 32659 32660 32643 32682 32849
mp 32644 32656 32850
mp 32616 32641 32851
mp 5209 4312 32852
intro 32853
gen 32854
mp 116 4312 32855
intro 32856
dne 32857
intro 32858
intro 32859
gen 32860
gen 32861
gen 32862
mp 227 32615 32863
intro 32864
+ 5 193
= 32866 0
= 193 0
imp 32867 32868
imp 217 32869
all 32870
= 7581 0
imp 32872 1000
ind 217
mp 32873 32874 23745
= 9 0
nz 8
law 32877
s 18
= 32879 1
+ 17 6
= 1 32881
addS 5 1
law 32883
refl 32866
law 32885
subst 32882 32866 9 32884 32886
subst 32880 32866 0 4312 32887
mp 32876 32878 32888
intro 32889
dne 32890
intro 32891
intro 32892
gen 32893
mp 32871 32875 32894
gen 32895
mp 219 32865 32896
intro 32897
spec 24422 1 24423
mp 108 32899 4312
mp 187 32900 4312
mp 186 23751 32901
mp 204 32902 4312
mp 18955 23747 32903
intro 32904
dne 32905
intro 32906
intro 32907
gen 32908
gen 32909
mp 215 32898 32910
intro 32911
spec 1873 1 4312
= 18266 1
= 1 133
refl 135
law 32916
subst 32915 135 17 4312 32917
subst 4629 17 135 32918 4631
= 18266 128
+ 51 9144
+ 112 193
+ 127 6
= 1 32923
= 32923 1
+ 112 231
+ 127 7543
= 32927 1
+ 51 113
+ 51 10497
= 32930 231
refl 32929
law 32932
subst 32931 113 9144 32765 32933
spec 9133 1 9139
subst 32928 32929 32921 32934 32935
= 32923 128
refl 32922
law 32938
subst 32937 193 231 7597 32939
subst 32925 32926 32921 32936 32940
subst 32924 32922 32921 32941 32939
+ 8218 1
+ 4672 5
= 32944 1
+ 4672 1
= 32946 9132
spec 12958 112 12959
spec 32947 1 32948
subst 32945 32929 32921 32934 32949
= 18266 13
refl 737
law 32952
subst 32951 373 8218 8235 32953
subst 32914 32943 32921 32950 32954
subst 32914 32921 32922 32942 32955
subst 32920 193 5 30985 32956
subst 32914 135 17 32919 32957
mp 1838 32913 32958
intro 32959
mp 1875 4312 32960
intro 32961
gen 32962
mp 196 17515 32963
intro 32964
dne 32965
mp 1841 4312 32966
intro 32967
= 112 113
subst 32969 0 1 17502 14219
subst 7524 25 5 4312 32970
mp 37 4312 32971
intro 32972
dne 32973
mp 1841 4312 32974
intro 32975
mp 192 32968 32976
intro 32977
dne 32978
mp 1841 4312 32979
intro 32980
gen 32981
mp 107 4312 32982
intro 32983
dne 32984
intro 32985
intro 32986
gen 32987
gen 32988
mp 211 32912 32989
intro 32990
imp 1424 18112
all 32992
imp 206 32993
all 32994
imp 97 89
imp 32996 17441
all 32997
ind 206
mp 97 4312 17468
intro 33000
dne 33001
intro 33002
gen 33003
mp 32998 32999 33004
spec 175 1 4312
spec 174 17 33006
spec 32577 1 4312
= 634 6
imp 33009 89
all 33010
imp 33011 89
imp 707 33012
spec 175 17 4312
spec 33013 1 33014
mp 121 33015 4312
subst 5590 193 5 30985 33016
mp 1841 4312 33017
intro 33018
mp 362 33008 33019
mp 354 33007 33020
subst 32108 193 5 30985 33021
mp 17329 4312 33022
intro 33023
gen 33024
mp 196 17515 33025
intro 33026
dne 33027
mp 18112 4312 33028
intro 33029
spec 97 6 4312
subst 18168 0 1 17502 33031
mp 18112 4312 33032
intro 33033
mp 192 33030 33034
intro 33035
dne 33036
intro 33037
gen 33038
intro 33039
gen 33040
mp 32995 33005 33041
mp 207 32991 33042
intro 33043
imp 32868 89
= 6 193
imp 33046 89
all 33047
imp 33048 89
imp 33045 33049
imp 198 33050
all 33051
imp 1000 89
= 0 193
imp 33054 89
all 33055
imp 33056 89
imp 33053 33057
ind 198
mp 1000 4312 4700
intro 33060
dne 33061
intro 33062
mp 33058 33059 33063
= 193 193
spec 33047 1 4312
refl 193
law 33067
mp 33065 33066 33068
intro 33069
intro 33070
intro 33071
gen 33072
mp 33052 33064 33073
mp 199 33044 33074
intro 33075
spec 110 1 4312
spec 109 5 33077
subst 13906 5 1 4312 13945
mp 7320 33078 33079
mp 204 23752 33080
mp 18955 23747 33081
intro 33082
intro 33083
gen 33084
gen 33085
mp 190 33076 33086
intro 33087
nz 1
law 33089
= 32866 7583
+ 1 6
= 33092 7581
= 6 0
imp 33093 33094
+ 1 168
= 33096 13
= 168 5
imp 33097 33098
all 33099
spec 46 193 4312
spec 33100 0 33101
spec 33095 5 33102
= 32881 1
= 1 9150
refl 7583
law 33106
subst 33105 7583 5 19182 33107
subst 30269 5 7583 33108 4312
+ 17 7543
= 33110 1
+ 17 231
= 33112 30278
spec 28143 51 28144
spec 33113 1 33114
subst 33111 12956 30266 30276 33115
= 32881 25
subst 33117 193 231 7597 32886
subst 33104 29255 30266 33116 33118
subst 33104 30266 7 30303 33119
subst 33104 7 7583 33109 33120
mp 33091 33103 33121
mp 32868 33090 33122
mp 89 4312 33123
intro 33124
gen 33125
mp 179 4312 33126
intro 33127
dne 33128
intro 33129
gen 33130
mp 182 33088 33131
intro 33132
spec 32378 1 4312
= 15791 193
subst 15190 25 5 4312 15198
subst 13906 5 25 33136 13945
= 15791 1
+ 51 42
s 25
= 1 15792
= 15792 1
+ 42 51
+ 5 112
+ 33144 51
= 33145 1
+ 1 9124
spec 29256 17 29258
+ 1 3163
+ 5 3049
= 33150 8
refl 33149
law 33152
subst 33151 3163 9124 9147 33153
+ 33144 1
= 33155 28141
spec 22 17 27894
spec 33156 51 33157
subst 33146 33149 33147 33154 33158
subst 33146 33147 33139 33148 33159
s 42
= 1 33145
+ 42 0
s 33163
+ 33144 0
s 33165
= 33166 193
add0 42
law 33168
refl 33164
law 33170
subst 33167 33163 42 33169 33171
addS 42 0
law 33173
subst 33146 33164 33161 33172 33174
refl 33143
law 33176
subst 33162 33143 33161 33175 33177
= 15792 193
spec 9145 1 9146
refl 33140
law 33181
subst 33179 25 42 33180 33182
subst 33142 33161 33143 33178 33183
subst 33142 33143 33139 33160 33184
subst 33141 33140 33139 33185 33182
+ 8218 5
= 33187 1
+ 51 135
= 33189 231
refl 30278
law 33191
subst 33190 25 42 33180 33192
= 32943 32929
spec 12958 17 12959
spec 33194 1 33195
subst 33188 30278 33139 33193 33196
= 15791 13
refl 169
law 33199
subst 33198 168 9124 9164 33200
subst 33138 30277 33139 33197 33201
subst 33138 33139 33140 33186 33202
subst 33135 25 5 33137 33203
mp 170 33134 33204
intro 33205
mp 32380 4312 33206
intro 33207
gen 33208
mp 107 4312 33209
intro 33210
dne 33211
intro 33212
gen 33213
gen 33214
mp 176 33133 33215
intro 33216
spec 130 1 4312
+ 113 5
= 33219 18
= 20380 113
= 10497 112
imp 33221 33222
= 25526 8
= 5103 5
imp 33224 33225
all 33226
spec 40 113 4312
spec 33227 17 33228
spec 33223 5 33229
+ 10497 17
= 33231 1
+ 1 33144
+ 133 5
= 1 33234
= 33234 1
+ 17 127
+ 33237 5
= 33238 1
+ 5 9144
spec 32 112 28159
+ 17 10497
= 33242 25
refl 28141
law 33244
subst 33243 113 9144 32765 33245
+ 33237 1
+ 17 128
= 33247 33248
spec 27853 112 27854
spec 33249 1 33250
subst 33239 28141 33240 33246 33251
subst 33239 33240 33233 33241 33252
= 33234 13
spec 5147 5 5148
refl 159
law 33256
subst 33254 135 33144 33255 33257
subst 33236 33155 33233 33253 33258
subst 33235 159 33233 33259 33257
+ 9144 5
+ 32688 17
= 33262 1
+ 1 135
+ 5 133
= 33265 8
refl 33264
law 33267
subst 33266 135 33144 33255 33268
+ 32688 1
= 33270 28301
spec 22 112 27894
spec 33271 5 33272
subst 33263 33264 33233 33269 33273
= 33231 42
refl 33219
law 33276
subst 33275 113 9144 32765 33277
subst 33232 33261 33233 33274 33278
subst 33232 33233 159 33260 33279
subst 33232 159 18 4312 33280
mp 33220 33230 33281
mp 114 33218 33282
intro 33283
mp 132 4312 33284
intro 33285
gen 33286
mp 162 4312 33287
intro 33288
dne 33289
intro 33290
gen 33291
gen 33292
gen 33293
mp 167 33217 33294
intro 33295
= 16014 146
imp 33297 89
all 33298
imp 33299 89
= 16026 15860
imp 33301 89
all 33302
imp 33303 89
+ 2464 9922
+ 15860 33305
= 33306 146
spec 33302 33305 4312
+ 15930 64
+ 15878 33309
= 33310 2401
= 1 4065
refl 547
law 33313
subst 33312 547 127 4312 33314
subst 22790 127 547 33315 22895
* 4065 5
+ 15930 33317
+ 15878 33318
* 4065 1
= 33319 33320
= 1 10497
refl 113
law 33323
subst 33322 113 17 4312 33324
subst 4629 17 113 33325 4631
= 33319 1
+ 2464 869
+ 10367 33328
+ 64 33329
* 547 113
* 4065 10497
= 1 33332
= 33332 1
+ 5 274
* 33335 9144
+ 17 584
* 33337 32688
= 33338 1
+ 64 2464
+ 10367 869
+ 33340 33341
+ 7552 15930
+ 2327 16121
+ 33343 33344
= 33345 1
+ 2464 33341
+ 64 33347
+ 15930 33344
+ 7552 33349
= 33350 21574
+ 15930 27825
+ 2327 15931
= 33352 33353
spec 30697 10367 30698
spec 33354 869 33355
refl 33348
law 33357
subst 33351 33347 33329 33356 33358
+ 33343 1
= 33360 32787
spec 22433 2464 22434
spec 33361 33341 33362
subst 33346 33348 33330 33359 33363
* 5 9144
* 274 9144
+ 33365 33366
* 17 32688
* 584 32688
+ 33368 33369
= 33370 1
+ 33340 33366
+ 33343 33369
= 33373 33360
= 33369 1
+ 10470 15860
+ 10002 15878
= 33377 1
+ 10367 15860
+ 2327 15878
= 33380 27825
refl 33379
law 33382
subst 33381 15860 869 21334 33383
+ 1 15878
= 33377 33385
refl 33376
law 33387
subst 33386 10470 10367 10474 33388
subst 33378 33379 33341 33384 33389
* 584 8
+ 10002 6211
= 33391 33392
spec 11906 1 11907
spec 33393 112 33394
subst 33375 33376 33341 33390 33395
refl 33372
law 33397
subst 33374 33366 33341 33396 33398
+ 1 33369
= 33370 33400
= 33368 1
+ 59 2464
+ 69 15930
= 33404 15932
refl 33403
law 33406
subst 33405 59 64 21584 33407
spec 72 112 21967
subst 33402 33403 33340 33408 33409
refl 33367
law 33411
subst 33401 33365 33340 33410 33412
subst 33371 33372 33342 33399 33413
* 33337 1
+ 70 6211
= 33415 33416
spec 21617 274 21618
spec 33417 9144 33418
subst 33339 33367 33342 33414 33419
subst 33339 33342 33330 33364 33420
* 33335 113
* 33337 10497
= 33423 33415
refl 33422
law 33425
subst 33424 113 9144 32765 33426
* 1 10497
= 33332 33428
spec 6559 5 6560
refl 33331
law 33431
subst 33429 547 33335 33430 33432
subst 33334 33422 33336 33427 33433
subst 33334 33336 33330 33421 33434
subst 33333 33331 33330 33435 33432
+ 10367 2464
+ 64 33437
+ 869 33438
+ 2327 15930
+ 7552 33440
+ 16121 33441
= 33442 1
+ 869 33437
+ 64 33444
+ 16121 33440
+ 7552 33446
= 33447 21574
= 33446 1
+ 869 2464
+ 10367 33450
+ 16121 15930
+ 2327 33452
= 33453 27825
+ 16121 1
+ 1 16121
= 33455 33456
spec 15 869 4312
spec 33457 2464 33458
refl 33451
law 33460
subst 33454 33450 33328 33459 33461
+ 16121 27825
+ 2327 33455
= 33463 33464
+ 11692 8
+ 11692 1
+ 5 33467
= 33466 33468
all 33469
spec 34 869 4312
spec 33470 10367 33471
spec 33465 2464 33472
subst 33449 33451 33329 33462 33473
refl 33445
law 33475
subst 33448 33444 33329 33474 33476
+ 16121 21574
+ 7552 33455
= 33478 33479
spec 33470 64 33471
spec 33480 33437 33481
subst 33443 33445 33330 33477 33482
* 547 1
+ 2464 33484
+ 869 33485
+ 16121 33318
= 33487 33455
= 33318 1
+ 64 10367
+ 2464 33490
+ 7552 2327
+ 15930 33492
= 33493 1
+ 2464 10367
+ 64 33495
+ 15930 2327
+ 7552 33497
= 33498 21574
spec 15933 10367 15934
refl 33496
law 33501
subst 33499 33495 33437 33500 33502
spec 32788 10367 32789
subst 33494 33496 33438 33503 33504
= 33318 15931
= 33317 1
* 33335 1
* 33337 5
= 33509 1
+ 59 10470
+ 69 10002
= 33512 1
+ 64 10470
+ 7552 10002
= 33515 21574
refl 33514
law 33517
subst 33516 10470 10367 10474 33518
= 33512 21981
refl 33511
law 33521
subst 33520 59 64 21584 33522
subst 33513 33514 33490 33519 33523
spec 33417 1 33418
subst 33510 33511 33490 33524 33525
= 33317 64
refl 33484
law 33528
subst 33527 547 33335 33430 33529
subst 33507 33508 33490 33526 33530
refl 33485
law 33532
subst 33506 33484 33490 33531 33533
subst 33489 33491 33438 33505 33534
refl 33486
law 33536
subst 33488 33485 33438 33535 33537
+ 1 33318
= 33319 33539
+ 15860 33485
refl 33541
law 33542
subst 33540 15860 869 21334 33543
subst 33327 33486 33439 33538 33544
subst 33327 33439 33330 33483 33545
subst 33327 33330 33331 33436 33546
subst 33321 113 17 33326 33547
subst 33311 547 127 33316 33548
mp 33307 33308 33549
intro 33550
mp 33304 4312 33551
intro 33552
gen 33553
mp 116 4312 33554
intro 33555
dne 33556
mp 33300 4312 33557
intro 33558
gen 33559
mp 131 4312 33560
intro 33561
dne 33562
intro 33563
intro 33564
gen 33565
gen 33566
gen 33567
gen 33568
mp 158 33296 33569
intro 33570
+ 1143 1
= 33572 133
imp 33573 89
all 33574
imp 33575 89
+ 4846 1
= 33577 1143
imp 33578 89
all 33579
imp 33580 89
+ 1143 8
= 33582 133
spec 33579 8 4312
+ 4846 18
= 33585 9144
+ 4065 1
= 33585 33587
= 33585 1
+ 112 274
+ 5 33590
+ 1 33591
+ 547 113
+ 4065 10497
= 1 33594
= 33594 1
+ 33335 9144
+ 33337 32688
= 33598 1
+ 1 33590
+ 5 33600
spec 32 33590 28159
+ 274 9144
+ 5 33603
+ 584 32688
+ 17 33605
= 33606 25
= 33605 1
+ 1 1143
+ 5 4846
= 33610 8
spec 6559 112 6560
refl 33609
law 33613
subst 33611 1143 33590 33612 33614
spec 20057 1 20058
spec 8602 112 33616
subst 33608 33609 33600 33615 33617
refl 33604
law 33619
subst 33607 33603 33600 33618 33620
+ 33337 1
+ 17 1214
= 33622 33623
spec 27853 274 27854
spec 33624 9144 33625
subst 33599 33604 33601 33621 33626
subst 33599 33601 33592 33602 33627
+ 33335 113
+ 33337 10497
= 33630 33622
refl 33629
law 33632
subst 33631 113 9144 32765 33633
+ 1 10497
= 33594 33635
refl 33593
law 33637
subst 33636 547 33335 33430 33638
subst 33596 33629 33597 33634 33639
subst 33596 33597 33592 33628 33640
subst 33595 33593 33592 33641 33638
+ 33590 13
+ 127 584
+ 33644 27903
= 33645 1
+ 1 33335
+ 112 33647
+ 5 33337
+ 127 33649
= 33650 1
+ 112 33335
+ 1 33652
+ 127 33337
+ 5 33654
= 33655 8
+ 127 25
= 33657 33248
spec 9137 5 9138
spec 33658 274 33659
refl 33653
law 33661
subst 33656 33652 33591 33660 33662
spec 28302 33335 28303
subst 33651 33653 33592 33663 33664
+ 274 13
+ 112 33666
+ 584 27903
+ 127 33668
= 33669 128
= 33668 1
+ 1 547
+ 5 4065
= 33673 8
refl 33672
law 33675
subst 33674 547 33335 33430 33676
spec 8602 5 33616
subst 33671 33672 33647 33677 33678
refl 33667
law 33680
subst 33670 33666 33647 33679 33681
+ 33644 1
+ 127 1214
= 33683 33684
+ 547 1
= 33686 9134
all 33687
spec 23 112 4312
spec 33688 274 33689
spec 33685 13 33690
subst 33646 33667 33648 33682 33691
subst 33646 33648 33592 33665 33692
+ 33590 8
+ 33644 18
= 33695 33683
refl 33694
law 33697
subst 33696 8 13 28101 33698
+ 1 18
= 33585 33700
refl 33582
law 33702
subst 33701 1143 33590 33612 33703
subst 33589 33694 33643 33699 33704
subst 33589 33643 33592 33693 33705
subst 33589 33592 33593 33642 33706
subst 33588 113 17 33326 33707
subst 33586 547 127 33316 33708
mp 33583 33584 33709
intro 33710
mp 33581 4312 33711
intro 33712
gen 33713
mp 116 4312 33714
intro 33715
dne 33716
mp 33576 4312 33717
intro 33718
gen 33719
mp 131 4312 33720
intro 33721
dne 33722
intro 33723
intro 33724
gen 33725
gen 33726
gen 33727
gen 33728
mp 145 33571 33729
intro 33730
= 20381 17
spec 2908 8 4312
+ 274 18
= 33734 1
= 33734 13
= 1 5103
subst 33737 10497 112 4312 25645
subst 9581 112 10497 33738 9848
+ 1 32688
+ 5103 5
= 1 33741
= 33741 1
+ 25813 5
= 33744 1
+ 5 5146
spec 32 127 28159
+ 17 547
= 33748 25
spec 4675 1 4676
refl 28301
law 33751
subst 33749 128 5146 33750 33752
+ 25813 1
+ 17 2248
= 33754 33755
spec 27853 127 27854
spec 33756 1 33757
subst 33745 28301 33746 33753 33758
subst 33745 33746 33740 33747 33759
= 33741 13
spec 4675 5 4676
refl 20380
law 33763
subst 33761 10497 32688 33762 33764
subst 33743 33270 33740 33760 33765
subst 33742 20380 33740 33766 33764
+ 127 13
+ 274 27903
= 33769 1
+ 5 5103
= 33771 8
refl 33635
law 33773
subst 33772 10497 32688 33762 33774
spec 8603 1 8604
spec 9136 5 33776
subst 33770 33635 33740 33775 33777
= 33734 2248
refl 20381
law 33780
subst 33779 8 13 28101 33781
subst 33735 33768 33740 33778 33782
subst 33735 33740 20380 33767 33783
subst 33736 10497 112 33739 33784
subst 33735 113 17 33326 33785
mp 33732 33733 33786
intro 33787
mp 2910 4312 33788
intro 33789
gen 33790
mp 116 4312 33791
intro 33792
dne 33793
mp 14056 4312 33794
intro 33795
gen 33796
mp 116 4312 33797
intro 33798
dne 33799
intro 33800
intro 33801
gen 33802
gen 33803
gen 33804
mp 126 33731 33805
intro 33806
spec 106 0 4312
= 9150 1
subst 33809 5 1 4312 19182
mp 23796 33808 33810
intro 33811
intro 33812
gen 33813
gen 33814
mp 111 33807 33815
intro 33816
= 7525 193
spec 100 51 4312
= 1 6
subst 33820 193 231 7597 33068
subst 7580 231 193 33821 7571
mp 33818 33819 33822
intro 33823
gen 33824
mp 103 33817 33825
intro 33826
spec 95 1 4312
spec 3 1 4312
mp 3 33828 33829
intro 33830
gen 33831
mp 98 33827 33832
intro 33833
= 7581 1
spec 90 0 4312
mp 33835 33836 7587
intro 33837
gen 33838
mp 93 33834 33839
intro 33840
* 69 193
* 17 221
= 33842 33843
imp 84 33844
all 33845
* 5 9191
= 1110 33847
ind 84
* 69 0
= 33850 1
* 5 0
* 17 0
= 33853 70
= 1 33852
refl 9191
law 33856
subst 33855 9191 0 9193 33857
refl 33852
law 33859
subst 33854 0 9191 33858 33860
= 1 33853
mul0 5
law 33863
subst 33862 33852 0 33864 33860
subst 4593 33852 33847 33861 33865
mul0 59
law 33867
subst 33851 0 33847 33866 33868
mp 33848 33849 33869
* 421 6
= 33871 1
+ 82 69
* 421 5
+ 33874 421
= 33875 1
+ 83 69
+ 30908 421
= 33878 1
+ 59 5
* 17 33880
+ 69 17
* 112 33882
= 33883 328
= 1 32663
mulS 5 1
law 33886
refl 221
law 33888
subst 33885 221 33880 33887 33889
refl 33881
law 33891
subst 33884 33880 221 33890 33892
= 1 33883
+ 69 1
* 112 33895
+ 30908 328
= 33896 33897
spec 9925 59 9926
spec 33898 5 33899
subst 33894 33881 33877 33900 33892
subst 33879 33881 33843 33893 33901
= 33875 30080
refl 33873
law 33904
subst 33903 82 83 4312 33905
subst 33876 33877 33843 33902 33906
mulS 69 1
law 33908
subst 33872 33873 33843 33907 33909
intro 33910
gen 33911
mp 33846 33870 33912
gen 33913
gen 33914
mp 87 33841 33915
intro 33916
* 2157 5
= 33918 1
* 1 18
* 5 2157
= 33921 1
+ 7529 64
+ 2464 7552
= 33924 1
+ 70 64
+ 148 7552
+ 148 1
= 33927 33928
spec 66 1 4312
spec 65 5 33930
refl 33926
law 33932
subst 33929 64 59 33931 33933
= 33924 7554
spec 65 17 33930
refl 33923
law 33937
subst 33935 7529 70 33936 33938
subst 33925 33926 77 33934 33939
* 5 113
+ 2464 59
= 33941 33942
spec 73 17 10382
spec 33943 5 33944
subst 33922 33923 77 33940 33945
* 1 2157
= 3576 33947
spec 66 18 4312
spec 33948 1 33949
subst 33919 33920 77 33946 33950
gen 33951
gen 33952
gen 33953
mp 81 33917 33954
intro 33955
* 17 32866
+ 69 220
= 33957 33958
imp 72 33959
all 33960
* 5 7581
+ 59 33852
= 33962 33963
ind 72
* 17 7583
= 33966 1
= 69 1
+ 59 0
+ 69 0
= 33970 33895
refl 33969
law 33972
subst 33971 0 33852 33865 33973
= 1 33970
add0 59
law 33976
subst 33975 33969 59 33977 33973
subst 33968 33969 33963 33974 33978
= 33966 70
refl 33962
law 33981
subst 33980 7581 1 7587 33982
subst 33967 59 33963 33979 33983
mp 33964 33965 33984
* 112 32881
= 33986 1
* 17 9
* 112 32879
= 33989 1
+ 68 17
* 112 18
+ 33992 112
= 33993 1
+ 71 17
+ 421 148
+ 33996 112
= 33997 1
+ 70 17
+ 69 33999
+ 148 112
+ 421 34001
+ 421 1
= 34002 34003
mulS 17 1
law 34005
subst 32583 220 33999 34006 32585
refl 34000
law 34008
subst 34004 33999 220 34007 34009
+ 33996 1
+ 421 33928
= 34011 34012
+ 14661 5
+ 34014 1
+ 14661 8
= 34015 34016
all 34017
spec 23 69 4312
spec 34018 70 34019
spec 34013 17 34020
subst 33998 34000 33958 34010 34021
= 33993 9144
refl 33991
law 34024
subst 34023 68 71 4312 34025
subst 33994 33995 33958 34022 34026
mulS 17 8
law 34028
subst 33990 33991 33958 34027 34029
= 33986 328
refl 33957
law 34032
subst 34031 32866 9 32884 34033
subst 33987 33988 33958 34030 34034
intro 34035
gen 34036
mp 33961 33985 34037
gen 34038
gen 34039
mp 75 33956 34040
intro 34041
= 221 7598
imp 65 34043
all 34044
= 9191 48
ind 65
= 33852 1
* 0 5
= 1 34049
refl 48
law 34051
subst 34050 48 0 8711 34052
subst 34048 0 48 34053 9193
mp 34046 34047 34054
= 32663 1
= 33882 1
= 1 7537
spec 62 1 4312
spec 61 5 34059
subst 34058 7598 7539 34060 7600
= 33882 42
refl 33880
law 34063
subst 34062 59 64 4312 34064
subst 34057 7539 7598 34061 34065
subst 34056 33880 7598 34066 33887
intro 34067
gen 34068
mp 34045 34055 34069
gen 34070
mp 67 34042 34071
intro 34072
* 6 193
+ 221 193
= 34074 34075
imp 61 34076
all 34077
+ 9191 0
= 31879 34079
ind 61
= 31883 1
+ 33852 0
= 1 34083
add0 9191
law 34085
refl 34079
law 34087
subst 34084 34079 9191 34086 34088
subst 4593 9191 34079 34089 33858
subst 34082 0 34079 34090 31887
mp 34080 34081 34091
* 168 6
= 34093 1
+ 909 168
= 34095 1
+ 60 6
+ 69 5
+ 34098 168
= 34099 1
+ 60 5
s 34101
+ 34098 17
s 34103
= 34104 1
+ 33880 1
s 34106
+ 33882 5
s 34108
= 34109 1
+ 33880 193
+ 33882 6
= 34112 33092
refl 34111
law 34114
subst 34113 33880 221 33890 34115
= 1 34112
addS 33880 1
law 34118
subst 34117 34111 34107 34119 34115
subst 34110 34111 34075 34116 34120
= 34104 193
+ 34098 1
+ 33895 5
= 34123 34124
+ 517 1
+ 34003 5
= 34126 34127
all 34128
spec 29 59 4312
spec 34129 1 34130
spec 34125 5 34131
refl 34102
law 34133
subst 34122 34101 34106 34132 34134
subst 34105 34107 34075 34121 34135
addS 60 5
law 34137
subst 34100 34102 34075 34136 34138
= 34095 33096
subst 34140 58 60 4312 32000
subst 34096 34097 34075 34139 34141
mulS 6 1
law 34143
subst 34094 31998 34075 34142 34144
intro 34145
gen 34146
mp 34078 34092 34147
gen 34148
mp 63 34073 34149
intro 34150
* 51 193
= 34152 193
imp 56 34153
all 34154
* 51 0
= 34156 0
ind 56
mul0 51
law 34159
mp 34157 34158 34160
* 51 6
= 34162 1
+ 55 51
+ 240 51
= 34165 1
+ 55 0
s 34167
+ 240 0
s 34169
= 34170 1
s 55
= 241 193
refl 34172
law 34174
subst 34173 55 1 4312 34175
= 34170 193
add0 55
law 34178
refl 34168
law 34180
subst 34177 34167 55 34179 34181
subst 34171 34172 193 34176 34182
addS 55 0
law 34184
subst 34166 34168 193 34183 34185
mulS 51 1
law 34187
subst 34163 34164 193 34186 34188
intro 34189
gen 34190
mp 34155 34161 34191
mp 57 34151 34192
intro 34193
= 9937 1
+ 9191 1
+ 33852 5
= 34197 1
= 34197 13
refl 34196
law 34200
subst 34199 9191 0 9193 34201
subst 34198 2 1 33829 34202
mulS 1 0
law 34204
subst 34195 34196 1 34203 34205
gen 34206
mp 54 34194 34207
intro 34208
* 0 193
= 34210 0
imp 49 34211
all 34212
* 0 0
= 34214 0
ind 49
mul0 0
law 34217
mp 34215 34216 34218
* 0 6
= 34220 1
+ 48 0
+ 34049 0
= 34223 1
add0 48
law 34225
subst 34224 48 0 4312 34226
mulS 0 1
law 34228
subst 34221 34222 0 34227 34229
intro 34230
gen 34231
mp 34213 34219 34232
mp 50 34209 34233
intro 34234
= 113 25
imp 34236 5209
= 128 8
imp 34238 32596
all 34239
spec 40 17 4312
spec 34240 5 34241
spec 34237 1 34242
= 33144 1
spec 14 5 7570
subst 34244 13 8 34245 4312
subst 9407 42 8 34246 33180
mp 36 34243 34247
intro 34248
gen 34249
gen 34250
gen 34251
mp 47 34235 34252
intro 34253
+ 17 193
= 34255 32866
imp 34256 37
imp 38 34257
all 34258
= 7583 7581
imp 34260 104
ind 38
subst 33809 7581 1 7587 4312
subst 7316 7583 1 34263 33108
intro 34264
mp 34261 34262 34265
= 33140 9
inj 25 8
law 34268
+ 112 6
= 34270 1
subst 34271 32866 9 32884 4312
= 1 34270
addS 17 1
law 34274
refl 34255
law 34276
subst 34273 34255 33140 34275 34277
subst 33142 34255 9 34272 34278
mp 34267 34269 34279
mp 36 4312 34280
intro 34281
intro 34282
gen 34283
mp 34259 34266 34284
gen 34285
gen 34286
mp 41 34254 34287
intro 34288
+ 112 18
= 34290 1
+ 2157 5
= 34292 1
+ 27903 1
+ 4952 1
= 34295 28552
spec 27853 17 27854
spec 34296 1 34297
= 34292 13
spec 9145 5 9146
refl 19
law 34301
subst 34299 18 27903 34300 34302
subst 34293 34294 31 34298 34303
= 1 34292
= 17226 28551
spec 20383 5 20384
spec 34306 1 34307
subst 34305 19 20 34308 34302
subst 34291 19 31 34304 34309
gen 34310
gen 34311
gen 34312
mp 35 34289 34313
intro 34314
+ 17 13
+ 135 17
= 1 34317
spec 20383 1 20384
spec 27852 5 34319
refl 26
law 34321
subst 34318 26 34316 34320 34322
= 34290 113
refl 20
law 34325
subst 34324 8 13 28101 34326
subst 34291 34316 26 34323 34327
subst 34293 20 26 34328 34308
gen 34329
gen 34330
gen 34331
mp 30 34315 34332
intro 34333
+ 18 193
+ 17 32866
= 34335 34336
imp 21 34337
all 34338
+ 8 0
+ 5 7581
= 34340 34341
ind 21
+ 18 0
= 34344 1
= 1 7583
refl 7581
law 34347
subst 34346 7581 1 7587 34348
subst 15181 1 7581 34349 18852
add0 8
law 34351
subst 34345 8 34341 34350 34352
mp 34342 34343 34353
+ 2157 6
= 34355 1
s 19
s 34292
= 34358 1
s 20
s 34290
= 34361 1
+ 17 9
+ 112 32879
= 34364 113
refl 34363
law 34366
subst 34365 9 32866 32887 34367
= 1 34364
addS 17 8
law 34370
subst 34369 34363 34360 34371 34367
subst 34362 34363 34336 34368 34372
= 34358 193
refl 34357
law 34375
subst 34374 19 20 4312 34376
subst 34359 34360 34336 34373 34377
addS 18 1
law 34379
subst 34356 34357 34336 34378 34380
intro 34381
gen 34382
mp 34339 34354 34383
gen 34384
gen 34385
mp 24 34334 34386
intro 34387
= 32866 30261
imp 14 34389
all 34390
= 7581 2
ind 14
= 1 23398
refl 2
law 34395
subst 34394 2 1 33829 34396
subst 23796 1 2 34397 7587
mp 34392 34393 34398
s 13
= 1 30264
spec 11 1 4312
spec 10 5 34402
subst 34401 30261 34400 34403 30309
= 32879 193
refl 9
law 34406
subst 34405 8 13 4312 34407
subst 32880 34400 30261 34404 34408
subst 33104 9 30261 34409 32884
intro 34410
gen 34411
mp 34391 34399 34412
gen 34413
mp 16 34388 34414
intro 34415
+ 6 193
s 32866
= 34417 34418
imp 10 34419
all 34420
+ 193 0
= 34422 7582
ind 10
+ 6 0
= 34425 1
subst 33046 1 7581 34349 33068
add0 193
law 34428
subst 34426 193 7582 34427 34429
mp 34423 34424 34430
+ 168 6
= 34432 1
s 7
s 30267
= 34435 1
s 9
s 32879
= 34438 193
refl 34437
law 34440
subst 34439 9 32866 32887 34441
= 34435 193
refl 34434
law 34444
subst 34443 7 9 4312 34445
subst 34436 34437 34418 34442 34446
addS 6 1
law 34448
subst 34433 34434 34418 34447 34449
intro 34450
gen 34451
mp 34421 34431 34452
gen 34453
mp 12 34416 34454
intro 34455
+ 0 193
= 34457 193
imp 3 34458
all 34459
+ 0 0
= 34461 0
ind 3
mp 34462 34463 18908
+ 0 6
= 34465 1
s 2
s 23398
= 34468 193
refl 34467
law 34470
subst 34469 2 1 4312 34471
addS 0 1
law 34473
subst 34466 34467 193 34472 34474
intro 34475
gen 34476
mp 34460 34464 34477
mp 4 34456 34478"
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
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))))) :=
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
