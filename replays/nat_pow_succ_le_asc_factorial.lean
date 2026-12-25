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
v n8
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 39
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 39
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n9
= 24 104
imp 105 9
all 106
imp 107 9
* 23 5
s 109
+ 110 3
= 111 55
imp 112 9
all 113
imp 114 9
+ 60 109
= 39 116
imp 117 9
all 118
imp 119 9
imp 120 9
imp 115 121
imp 122 9
imp 48 123
imp 108 124
all 125
all 126
s 25
* 128 5
s 129
= 74 130
imp 131 9
all 132
imp 133 9
* 3 130
+ 135 39
= 13 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 134 141
imp 142 9
imp 143 9
imp 127 144
imp 145 9
imp 146 9
imp 22 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 152 9
all 153
imp 154 9
+ 1 3
v n6
+ 25 157
= 156 158
imp 159 9
all 160
imp 161 9
+ 157 75
= 156 163
imp 162 164
+ 158 3
= 166 1
imp 167 9
all 168
imp 169 9
= 3 0
imp 170 171
imp 172 9
imp 165 173
imp 174 9
= 31 157
imp 176 9
all 177
imp 178 9
= 5 0
imp 179 180
+ 157 3
= 182 5
imp 183 9
all 184
imp 185 9
+ 104 32
= 187 39
+ 76 3
= 189 130
imp 190 9
all 191
imp 192 9
+ 135 75
= 13 194
imp 195 9
all 196
imp 197 9
imp 198 9
imp 193 199
imp 200 9
imp 201 9
imp 127 202
imp 203 9
imp 204 9
imp 22 205
imp 206 9
imp 207 9
all 208
imp 209 9
imp 210 9
all 211
imp 212 9
v n14
= 24 214
imp 215 9
all 216
imp 217 9
imp 218 124
all 219
all 220
v n12
s 222
* 223 5
s 224
= 74 225
imp 226 9
all 227
imp 228 9
* 3 225
+ 230 39
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 229 236
imp 237 9
imp 238 9
imp 221 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
= 24 49
imp 251 9
all 252
imp 253 9
imp 254 124
all 255
all 256
s 32
+ 258 3
s 157
* 260 5
s 261
= 259 262
imp 263 9
all 264
imp 265 9
* 3 262
+ 267 32
= 13 268
imp 269 9
all 270
imp 271 9
imp 272 9
imp 266 273
imp 274 9
imp 275 9
imp 257 276
imp 277 9
imp 278 9
imp 22 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
* 5 3
* 288 75
= 289 13
imp 290 9
imp 287 291
imp 292 9
imp 293 9
imp 250 294
imp 295 9
imp 296 9
imp 213 297
imp 298 9
imp 299 9
imp 188 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 308 9
all 309
imp 310 9
imp 311 9
all 312
imp 313 9
imp 186 314
imp 315 9
imp 181 316
imp 317 9
imp 318 9
imp 175 319
imp 320 9
imp 321 9
all 322
imp 323 9
= 13 288
imp 325 9
imp 324 326
imp 327 9
imp 328 9
imp 155 329
imp 330 9
imp 331 9
all 332
imp 333 9
imp 334 9
all 335
imp 336 9
+ 13 3
= 338 5
imp 339 9
all 340
imp 341 9
imp 337 342
imp 103 343
all 344
all 345
all 346
all 347"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
v n6
* 5 377
s 378
+ 379 1
s 168
* 381 112
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 378
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 307 396
imp 376 397
all 398
all 399
+ 261 1
= 401 359
imp 402 89
all 403
imp 404 89
+ 364 112
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 89
imp 400 414
imp 415 89
imp 416 89
imp 372 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 1 51
imp 425 426
all 427
all 428
= 25 112
imp 430 89
all 431
imp 432 89
imp 433 201
imp 117 191
imp 435 89
imp 434 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
* 168 5
s 444
+ 445 1
= 446 383
imp 447 89
all 448
imp 449 89
+ 388 444
= 127 451
imp 452 89
all 453
imp 454 89
imp 455 89
imp 450 456
imp 457 89
imp 307 458
imp 376 459
all 460
all 461
imp 462 414
imp 463 89
imp 464 89
imp 372 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 426
all 474
+ 51 1
= 476 6
imp 477 89
all 478
imp 479 89
all 480
= 279 17
imp 482 89
all 483
imp 484 89
imp 485 89
imp 278 486
imp 487 89
imp 488 89
all 489
imp 490 89
all 491
all 492
imp 316 307
all 494
all 495
all 496
all 497
imp 307 89
all 499
imp 500 89
all 501
all 502
all 503
s 377
= 169 505
imp 506 89
all 507
imp 508 89
imp 509 459
all 510
all 511
s 238
* 513 5
s 514
= 401 515
imp 516 89
all 517
imp 518 89
* 1 515
+ 520 112
= 17 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 519 526
imp 527 89
imp 528 89
imp 512 529
imp 530 89
imp 531 89
imp 372 532
imp 533 89
imp 534 89
all 535
imp 536 89
imp 537 89
all 538
imp 539 89
v n7
= 169 541
imp 542 89
all 543
imp 544 89
imp 545 459
all 546
all 547
* 241 5
s 549
= 401 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 112
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
imp 563 89
imp 548 564
imp 565 89
imp 566 89
imp 372 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
* 168 1
= 5 576
imp 577 89
imp 575 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 540 583
all 584
all 585
= 239 550
imp 587 89
all 588
imp 589 89
+ 555 127
= 17 591
imp 592 89
all 593
imp 594 89
imp 595 89
imp 590 596
imp 597 89
imp 598 89
imp 548 599
imp 600 89
imp 601 89
imp 372 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 575 104
imp 610 611
all 612
all 613
all 614
imp 186 89
imp 616 204
all 617
all 618
imp 372 89
imp 462 620
imp 621 89
imp 622 89
imp 372 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
= 476 17
imp 632 89
all 633
imp 634 89
= 476 5
imp 636 89
all 637
imp 638 89
= 476 69
imp 640 89
all 641
imp 642 89
imp 639 643
imp 635 644
all 645
all 646
* 112 1
= 648 17
imp 649 89
all 650
imp 651 89
= 648 69
imp 653 89
all 654
imp 655 89
imp 652 656
all 657
all 658
all 659
imp 173 108
all 661
all 662
= 25 69
imp 664 89
all 665
imp 666 89
imp 639 667
all 668
all 669
= 8 112
imp 671 89
all 672
imp 673 89
= 59 17
imp 675 89
all 676
imp 677 89
imp 674 678
imp 639 679
all 680
imp 121 89
imp 681 682
imp 683 89
imp 684 89
imp 639 685
imp 686 89
imp 687 89
all 688
imp 689 89
all 690
all 691
imp 639 197
all 693
* 5 5
* 5 695
s 696
= 58 697
imp 698 89
all 699
imp 700 89
imp 639 701
all 702
* 112 17
* 704 59
* 148 70
= 705 706
all 707
all 708
all 709
all 710
= 476 127
imp 712 89
all 713
imp 714 89
= 8 127
imp 716 89
all 717
imp 718 89
= 59 240
imp 720 89
all 721
imp 722 89
imp 719 723
imp 639 724
all 725
* 168 240
s 727
* 728 5
* 261 240
s 730
* 731 1
s 732
= 729 733
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 234 740
imp 433 741
imp 726 742
imp 715 743
all 744
all 745
all 746
all 747
s 70
* 5 749
+ 750 1
* 17 751
s 752
s 69
* 754 749
= 753 755
all 756
all 757
all 758
= 59 112
imp 760 89
all 761
imp 762 89
imp 204 763
imp 639 764
all 765
= 7 112
imp 767 89
all 768
imp 769 89
* 6 127
s 771
* 772 1
* 323 17
s 774
= 773 775
imp 776 89
all 777
imp 778 89
imp 770 779
all 780
imp 781 89
all 782
imp 783 89
imp 766 784
imp 635 785
all 786
all 787
s 266
+ 704 5
* 789 790
+ 17 791
* 1 790
+ 793 17
* 794 261
+ 795 5
= 792 796
all 797
all 798
all 799
all 800
* 323 1
= 802 5
imp 803 89
all 804
imp 805 89
+ 240 5
= 807 329
imp 808 89
all 809
imp 810 89
imp 811 89
imp 327 812
imp 813 89
imp 806 814
imp 336 815
all 816
all 817
all 818
all 819
all 820
= 476 112
imp 822 89
all 823
imp 824 89
= 59 127
imp 826 89
all 827
imp 828 89
imp 674 829
imp 639 830
all 831
= 5 329
imp 833 89
all 834
imp 835 89
imp 836 89
imp 327 837
imp 838 89
= 169 240
imp 840 89
all 841
imp 842 89
* 168 377
s 844
= 7 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 5
= 541 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 112 851
imp 859 89
all 860
imp 861 89
imp 862 89
imp 849 863
imp 864 89
imp 858 865
imp 843 866
all 867
all 868
imp 869 89
imp 839 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 674 875
imp 832 876
imp 825 877
all 878
all 879
all 880
all 881
imp 307 719
all 883
all 884
all 885
all 886
= 128 5
imp 888 89
all 889
imp 890 89
* 168 127
s 892
= 7 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 5
= 112 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
imp 858 906
imp 843 907
all 908
all 909
imp 910 89
all 911
imp 912 89
imp 891 913
imp 681 914
imp 639 915
all 916
all 917
all 918
all 919
s 246
= 401 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 112
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
= 169 377
imp 935 89
all 936
imp 937 89
* 168 541
s 939
= 7 940
imp 941 89
all 942
imp 943 89
v n8
* 1 940
+ 946 5
= 945 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 944 952
imp 953 89
imp 954 307
imp 938 955
all 956
all 957
imp 958 89
imp 934 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
all 967
all 968
all 969
all 970
* 168 945
s 972
= 7 973
imp 974 89
all 975
imp 976 89
v n9
* 1 973
+ 979 5
= 978 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 977 985
imp 986 89
imp 987 858
imp 843 988
all 989
all 990
= 169 112
imp 992 89
all 993
imp 994 89
= 240 899
imp 996 89
all 997
imp 998 89
imp 999 89
imp 897 1000
imp 1001 89
imp 1002 858
imp 995 1003
imp 991 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 938 459
all 1013
all 1014
imp 934 89
imp 1015 1016
imp 1017 89
imp 1018 89
imp 372 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
* 238 112
s 1028
+ 1029 1
= 1030 515
imp 1031 89
all 1032
imp 1033 89
+ 520 1028
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 1042 89
imp 512 1043
imp 1044 89
imp 1045 89
imp 372 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1027 1054
all 1055
all 1056
imp 1027 89
all 1058
imp 1059 89
all 1060
imp 1027 639
all 1062
all 1063
s 541
+ 1065 1
= 1066 377
imp 1067 89
all 1068
imp 1069 89
= 127 0
imp 1070 1071
+ 377 1
= 1073 541
imp 1074 89
all 1075
imp 1076 89
+ 978 112
v n10
= 1078 1079
v n15
= 169 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 459
all 1086
all 1087
+ 241 1
v n13
s 1090
* 1091 5
s 1092
= 1089 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 240
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
imp 1088 1107
imp 1108 89
imp 1109 89
imp 372 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
v n14
= 169 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 459
all 1124
all 1125
v n12
s 1127
* 1128 5
s 1129
= 239 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 127
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1126 1144
imp 1145 89
imp 1146 89
imp 372 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
= 169 945
imp 1156 89
all 1157
imp 1158 89
imp 1159 459
all 1160
all 1161
* 505 5
s 1163
= 401 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 112
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1162 1178
imp 1179 89
imp 1180 89
imp 372 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
* 59 945
= 1190 17
imp 1191 89
imp 1189 1192
imp 1193 89
imp 1194 89
imp 1155 1195
imp 1196 89
imp 1197 89
imp 1118 1198
imp 1199 89
imp 1200 89
imp 1080 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1077 1215
imp 1216 89
imp 1072 1217
imp 1218 89
+ 240 112
= 1220 377
v n11
= 169 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 459
all 1227
all 1228
s 978
* 1230 5
s 1231
= 1089 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 240
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1229 1246
imp 1247 89
imp 1248 89
imp 372 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
= 169 1079
imp 1258 89
all 1259
imp 1260 89
imp 1261 459
all 1262
all 1263
s 945
* 1265 5
s 1266
= 239 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 89
imp 1264 1281
imp 1282 89
imp 1283 89
imp 372 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 127
= 1293 17
imp 1189 1294
imp 1292 1295
imp 1257 1296
imp 1221 1297
imp 1219 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
all 1305
= 401 17
imp 1307 89
all 1308
imp 1309 89
imp 1310 191
imp 1294 89
imp 1189 1312
imp 1313 89
imp 1314 89
imp 1292 1315
imp 1316 89
imp 1317 89
imp 1257 1318
imp 1319 89
imp 1320 89
imp 1221 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 433 1335
imp 1336 89
imp 1311 1337
imp 1338 89
imp 1339 191
imp 1310 1340
all 1341
all 1342
all 1343
= 239 112
imp 1345 89
all 1346
imp 1347 89
= 5 0
imp 1348 1349
= 113 127
imp 1351 89
all 1352
imp 1353 89
+ 377 112
= 1355 541
= 169 1127
imp 1357 89
all 1358
imp 1359 89
imp 1360 459
all 1361
all 1362
s 1079
* 1364 5
s 1365
= 1089 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 240
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 89
imp 1363 1380
imp 1381 89
imp 1382 89
imp 372 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
= 239 1232
imp 1392 89
all 1393
imp 1394 89
+ 1237 127
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 89
imp 1229 1404
imp 1405 89
imp 1406 89
imp 372 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
* 59 240
= 1416 17
imp 1417 89
imp 1189 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
imp 1423 89
imp 1391 1424
imp 1425 89
imp 1426 89
imp 1356 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1354 1441
imp 1442 89
imp 1350 1443
imp 1444 89
imp 1348 191
imp 1415 1315
imp 1447 89
imp 1448 89
imp 1391 1449
imp 1450 89
imp 1451 89
imp 1356 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1354 1466
imp 1467 89
imp 1446 1468
imp 1469 89
imp 1470 104
imp 1445 1471
all 1472
all 1473
all 1474
all 1475
imp 1070 191
imp 1155 1315
imp 1478 89
imp 1479 89
imp 1118 1480
imp 1481 89
imp 1482 89
imp 1080 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1077 1497
imp 1498 89
imp 1477 1499
imp 1500 89
= 127 59
imp 1502 89
imp 1501 1503
imp 1504 89
imp 1505 89
imp 1292 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 239 1164
imp 1515 89
all 1516
imp 1517 89
+ 1169 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1162 1527
imp 1528 89
imp 1529 89
imp 372 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 1089 127
imp 1539 89
all 1540
imp 1541 89
imp 1542 191
= 128 240
imp 1544 89
all 1545
imp 1546 89
+ 541 112
= 1548 945
= 169 1090
imp 1550 89
all 1551
imp 1552 89
imp 1553 459
all 1554
all 1555
s 1222
* 1557 5
s 1558
= 1089 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 240
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1556 1573
imp 1574 89
imp 1575 89
imp 372 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 239 1366
imp 1585 89
all 1586
imp 1587 89
+ 1371 127
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1363 1597
imp 1598 89
imp 1599 89
imp 372 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 1315
imp 1609 89
imp 1610 89
imp 1584 1611
imp 1612 89
imp 1613 89
imp 1549 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1547 1628
imp 1629 89
imp 1543 1630
imp 1631 89
= 17 59
imp 1632 1633
imp 1538 1634
imp 1514 1635
all 1636
all 1637
all 1638
all 1639
all 1640
imp 1294 1219
imp 1189 1642
imp 1292 1643
imp 1257 1644
imp 1221 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
= 7 0
imp 1654 89
all 1655
imp 1656 89
= 51 0
imp 1657 1658
+ 0 112
= 1660 127
= 169 978
imp 1662 89
all 1663
imp 1664 89
imp 1665 459
all 1666
all 1667
* 1065 5
s 1669
= 1089 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 240
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1668 1684
imp 1685 89
imp 1686 89
imp 372 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
= 239 359
imp 1696 89
all 1697
imp 1698 89
+ 364 127
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 1707 89
imp 462 1708
imp 1709 89
imp 1710 89
imp 372 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
* 59 51
= 1720 17
imp 1721 89
imp 1189 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1695 1728
imp 1729 89
imp 1730 89
imp 1661 1731
imp 1732 89
imp 1733 89
all 1734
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
imp 97 1745
imp 1746 89
imp 1659 1747
imp 1748 89
all 1749
= 239 0
imp 1751 89
all 1752
imp 1753 89
imp 1754 191
= 2 127
imp 1756 89
all 1757
imp 1758 89
= 1660 541
imp 1719 1315
imp 1761 89
imp 1762 89
imp 1391 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1759 1780
imp 1781 89
imp 1755 1782
imp 1783 89
imp 1633 89
imp 1784 1785
imp 1786 89
imp 1787 89
imp 1719 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 426
all 1797
all 1798
= 0 0
imp 186 1800
+ 127 112
= 1802 240
= 1089 1267
imp 1804 89
all 1805
imp 1806 89
+ 1272 240
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1264 1816
imp 1817 89
imp 1818 89
imp 372 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 239 1670
imp 1828 89
all 1829
imp 1830 89
+ 1675 127
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 1668 1840
imp 1841 89
imp 1842 89
imp 372 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
* 59 0
= 1852 17
imp 1853 89
imp 1189 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 1859 89
imp 1827 1860
imp 1861 89
imp 1862 89
imp 1803 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 204 1877
imp 1878 89
imp 1801 1879
imp 1880 89
imp 186 1881
all 1882
all 1883
+ 261 17
= 1885 127
imp 1542 1349
imp 1608 1421
imp 1888 89
imp 1889 89
imp 1584 1890
imp 1891 89
imp 1892 89
imp 1549 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1547 1907
imp 1908 89
imp 1887 1909
imp 1910 89
= 1089 238
imp 1912 89
all 1913
imp 1914 89
imp 1915 191
= 239 240
imp 1917 89
all 1918
imp 1919 89
+ 1065 112
= 1921 945
= 169 1128
imp 1923 89
all 1924
imp 1925 89
imp 1926 459
all 1927
all 1928
s 1364
* 1930 5
s 1931
= 239 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 127
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 89
imp 1929 1946
imp 1947 89
imp 1948 89
imp 372 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 1315
imp 1958 89
imp 1959 89
imp 1584 1960
imp 1961 89
imp 1962 89
imp 1922 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1920 1977
imp 1978 89
imp 1916 1979
imp 1980 89
s 241
+ 1982 1
= 1983 238
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 1921 1265
= 169 1091
imp 1990 89
all 1991
imp 1992 89
imp 1993 459
all 1994
all 1995
s 1557
* 1997 5
s 1998
= 1089 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 240
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
imp 2012 89
imp 1996 2013
imp 2014 89
imp 2015 89
imp 372 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
+ 240 127
* 59 2025
= 2026 17
imp 2027 89
imp 1189 2028
imp 2029 89
imp 2030 89
imp 1957 2031
imp 2032 89
imp 2033 89
imp 2024 2034
imp 2035 89
imp 2036 89
imp 1989 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 245 2051
imp 2052 89
imp 1988 2053
imp 2054 89
imp 1981 2055
imp 1911 2056
imp 1886 2057
all 2058
all 2059
all 2060
all 2061
all 2062
imp 180 1658
= 1802 127
imp 1851 1725
imp 2066 89
imp 2067 89
imp 1695 2068
imp 2069 89
imp 2070 89
imp 2065 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 92 2085
imp 2086 89
imp 2064 2087
imp 2088 89
all 2089
= 239 261
imp 2091 89
all 2092
imp 2093 89
imp 2094 191
= 401 127
imp 2096 89
all 2097
imp 2098 89
+ 505 112
= 2100 541
= 169 1557
imp 2102 89
all 2103
imp 2104 89
imp 2105 459
all 2106
all 2107
s 1230
* 2109 5
s 2110
= 239 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 127
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2108 2125
imp 2126 89
imp 2127 89
imp 372 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 1315
imp 2137 89
imp 2138 89
imp 1391 2139
imp 2140 89
imp 2141 89
imp 2101 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2099 2156
imp 2157 89
imp 2095 2158
imp 2159 89
+ 513 1
= 2161 261
imp 2162 89
all 2163
imp 2164 89
imp 2165 216
= 401 238
imp 2167 89
all 2168
imp 2169 89
= 2100 1065
= 1089 1932
imp 2172 89
all 2173
imp 2174 89
+ 1937 240
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 1929 2184
imp 2185 89
imp 2186 89
imp 372 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2136 2031
imp 2196 89
imp 2197 89
imp 2195 2198
imp 2199 89
imp 2200 89
imp 2171 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2170 2215
imp 2216 89
imp 2166 2217
imp 2218 89
imp 2160 2219
imp 1445 2220
all 2221
all 2222
all 2223
all 2224
imp 1339 89
all 2226
imp 2227 89
all 2228
all 2229
= 476 1802
imp 2231 89
all 2232
imp 2233 89
+ 112 17
= 476 2235
imp 2234 2236
+ 1802 1
= 2238 51
imp 2239 89
all 2240
imp 2241 89
imp 2242 191
imp 2243 89
imp 2237 2244
imp 2245 89
imp 770 1349
= 1355 127
imp 1695 1424
imp 2249 89
imp 2250 89
imp 2248 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 121 2265
imp 2266 89
imp 2247 2267
imp 2268 89
imp 2269 89
imp 2246 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
all 2278
all 2279
= 18 112
imp 1354 2281
imp 132 1349
imp 2283 89
imp 2282 2284
imp 2285 89
imp 1354 430
imp 132 191
imp 2288 89
imp 2287 2289
imp 2290 89
imp 2291 104
imp 2286 2292
all 2293
all 2294
all 2295
all 2296
= 476 2025
imp 2298 89
all 2299
imp 2300 89
imp 2301 2231
+ 2025 1
= 2303 51
imp 2304 89
all 2305
imp 2306 89
imp 2307 191
imp 2308 89
imp 2302 2309
imp 2310 89
= 7 127
imp 2312 89
all 2313
imp 2314 89
= 17 0
imp 2315 2316
= 1548 127
* 59 377
= 2319 17
imp 2320 89
imp 1189 2321
imp 2322 89
imp 2323 89
imp 1608 2324
imp 2325 89
imp 2326 89
imp 1695 2327
imp 2328 89
imp 2329 89
imp 2318 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 891 2344
imp 2345 89
imp 2317 2346
imp 2347 89
imp 2348 89
imp 2311 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2246 2269
imp 2354 2355
all 2356
all 2357
all 2358
all 2359
imp 2315 1349
imp 1695 1890
imp 2362 89
imp 2363 89
imp 2318 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 891 2378
imp 2379 89
imp 2361 2380
imp 2381 89
imp 2382 89
imp 2311 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 104
imp 2354 2389
all 2390
all 2391
all 2392
all 2393
+ 945 541
= 476 2395
imp 2396 89
all 2397
imp 2398 89
+ 541 377
= 476 2400
imp 2399 2401
+ 2395 1
= 2403 51
imp 2404 89
all 2405
imp 2406 89
imp 2407 191
imp 2408 89
imp 2402 2409
imp 2410 89
= 7 541
imp 2412 89
all 2413
imp 2414 89
imp 2415 1349
+ 541 1
= 2417 5
imp 2418 89
all 2419
imp 2420 89
+ 1079 112
= 2422 127
= 239 1093
imp 2424 89
all 2425
imp 2426 89
+ 1098 127
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 1088 2436
imp 2437 89
imp 2438 89
imp 372 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 1421
imp 2448 89
imp 2449 89
imp 1695 2450
imp 2451 89
imp 2452 89
imp 2423 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2421 2467
imp 2468 89
imp 2416 2469
imp 2470 89
imp 2471 89
imp 2411 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1503
imp 2478 89
imp 2479 89
imp 1292 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
+ 377 240
= 476 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 2298
+ 2489 1
= 2495 51
imp 2496 89
all 2497
imp 2498 89
imp 2499 191
imp 2500 89
imp 2494 2501
imp 2502 89
= 7 240
imp 2504 89
all 2505
imp 2506 89
imp 2507 1349
+ 240 1
= 2509 5
imp 2510 89
all 2511
imp 2512 89
+ 945 112
= 2514 127
= 239 1559
imp 2516 89
all 2517
imp 2518 89
+ 1564 127
= 17 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
imp 2527 89
imp 1556 2528
imp 2529 89
imp 2530 89
imp 372 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 1421
imp 2540 89
imp 2541 89
imp 1695 2542
imp 2543 89
imp 2544 89
imp 2515 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2513 2559
imp 2560 89
imp 2508 2561
imp 2562 89
imp 2563 89
imp 2503 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 1633
imp 1538 2570
imp 2488 2571
all 2572
all 2573
all 2574
all 2575
all 2576
imp 2401 89
all 2578
imp 2579 89
imp 2580 2490
+ 2400 1
= 2582 51
imp 2583 89
all 2584
imp 2585 89
imp 2586 191
imp 2587 89
imp 2581 2588
imp 2589 89
= 7 377
imp 2591 89
all 2592
imp 2593 89
imp 2594 1349
= 1073 5
imp 2596 89
all 2597
imp 2598 89
= 1078 127
imp 1155 1421
imp 2601 89
imp 2602 89
imp 1695 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2599 2620
imp 2621 89
imp 2595 2622
imp 2623 89
imp 2624 89
imp 2590 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
= 112 59
imp 2631 89
imp 2630 2632
imp 2633 89
imp 2634 89
imp 1851 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 401 240
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
= 2509 112
imp 2649 89
all 2650
imp 2651 89
= 2514 377
imp 2539 1315
imp 2654 89
imp 2655 89
imp 1257 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2652 2673
imp 2674 89
imp 2648 2675
imp 2676 89
imp 2677 2632
imp 2678 89
imp 2679 89
imp 1851 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2246 2688
imp 2643 2689
all 2690
all 2691
all 2692
all 2693
+ 240 0
= 476 2695
imp 2696 89
all 2697
imp 2698 89
+ 127 0
= 476 2700
imp 2699 2701
+ 2695 1
= 2703 51
imp 2704 89
all 2705
imp 2706 89
imp 2707 191
imp 2708 89
imp 2702 2709
imp 2710 89
imp 1657 1349
imp 1719 1421
imp 2713 89
imp 2714 89
imp 1695 2715
imp 2716 89
imp 2717 89
imp 1661 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 97 2732
imp 2733 89
imp 2712 2734
imp 2735 89
imp 2736 89
imp 2711 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 1785
imp 2743 89
imp 2744 89
imp 1719 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 426
all 2754
all 2755
* 5 240
s 2757
+ 2758 1
= 2759 383
imp 2760 89
all 2761
imp 2762 89
+ 388 2757
= 127 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 307 2771
imp 376 2772
all 2773
all 2774
imp 2775 620
imp 2776 89
imp 2777 89
imp 372 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
all 2786
* 5 541
s 2788
+ 2789 1
= 2790 383
imp 2791 89
all 2792
imp 2793 89
+ 388 2788
= 127 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 307 2802
imp 938 2803
all 2804
all 2805
imp 2806 1016
imp 2807 89
imp 2808 89
imp 372 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 509 2803
all 2818
all 2819
* 112 240
s 2821
+ 2822 1
= 2823 515
imp 2824 89
all 2825
imp 2826 89
+ 520 2821
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2820 2836
imp 2837 89
imp 2838 89
imp 372 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2817 2847
all 2848
all 2849
all 2850
imp 2817 89
all 2852
imp 2853 89
all 2854
all 2855
imp 2569 1785
imp 2857 89
imp 2858 89
imp 1538 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
all 2870
all 2871
imp 2820 529
imp 2873 89
imp 2874 89
imp 372 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
* 5 945
s 2884
+ 2885 1
= 2886 383
imp 2887 89
all 2888
imp 2889 89
+ 388 2884
= 127 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 307 2898
imp 545 2899
all 2900
all 2901
imp 2902 564
imp 2903 89
imp 2904 89
imp 372 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
* 1 112
= 5 2914
imp 2915 89
imp 2913 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2883 2921
all 2922
all 2923
all 2924
imp 2902 599
imp 2926 89
imp 2927 89
imp 372 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2913 104
imp 2936 2937
all 2938
all 2939
all 2940
all 2941
= 169 1065
imp 2943 89
all 2944
imp 2945 89
imp 2946 2899
all 2947
all 2948
* 1982 5
s 2950
= 401 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 112
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 89
imp 2949 2965
imp 2966 89
imp 2967 89
imp 372 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
* 5 112
= 1 2977
imp 2976 2978
imp 2936 2979
all 2980
all 2981
all 2982
all 2983
imp 2165 191
imp 2195 2139
imp 2986 89
imp 2987 89
imp 2171 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2170 3002
imp 3003 89
imp 2985 3004
imp 3005 89
* 261 5
* 1 168
= 3007 3008
imp 3006 3009
imp 1445 3010
all 3011
all 3012
all 3013
all 3014
+ 127 51
s 3016
+ 3017 1
+ 112 51
= 3018 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 191
+ 3019 1
= 3025 3016
imp 3026 89
all 3027
imp 3028 89
+ 377 51
+ 3030 112
+ 541 51
= 3031 3032
+ 1127 51
= 169 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 459
all 3039
all 3040
+ 1079 51
s 3042
* 3043 5
s 3044
= 1089 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 240
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 89
imp 3041 3059
imp 3060 89
imp 3061 89
imp 372 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
+ 1222 51
= 169 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 459
all 3076
all 3077
+ 978 51
s 3079
* 3080 5
s 3081
= 239 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 127
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3078 3096
imp 3097 89
imp 3098 89
imp 372 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 1315
imp 3108 89
imp 3109 89
imp 3070 3110
imp 3111 89
imp 3112 89
imp 3033 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3029 3127
imp 3128 89
imp 3024 3129
imp 3130 89
* 3019 5
+ 17 51
* 1 3133
= 3132 3134
imp 3131 3135
imp 1445 3136
all 3137
all 3138
all 3139
all 3140
= 169 3079
imp 3142 89
all 3143
imp 3144 89
imp 3145 459
all 3146
all 3147
s 3032
* 3149 5
s 3150
= 239 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 127
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
imp 3164 89
imp 3148 3165
imp 3166 89
imp 3167 89
imp 372 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
s 3030
+ 3177 1
+ 240 51
= 3178 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 191
+ 3179 1
= 3185 3030
imp 3186 89
all 3187
imp 3188 89
+ 945 51
+ 3190 112
= 3191 3079
+ 1119 51
= 169 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 459
all 3198
all 3199
s 3034
* 3201 5
s 3202
= 1089 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 240
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
imp 3216 89
imp 3200 3217
imp 3218 89
imp 3219 89
imp 372 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
+ 1090 51
= 169 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 459
all 3234
all 3235
s 3071
* 3237 5
s 3238
= 239 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 127
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3236 3253
imp 3254 89
imp 3255 89
imp 372 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 1315
imp 3265 89
imp 3266 89
imp 3228 3267
imp 3268 89
imp 3269 89
imp 3192 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3189 3284
imp 3285 89
imp 3184 3286
imp 3287 89
imp 3288 2632
imp 3289 89
imp 3290 89
imp 3176 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
+ 505 1
= 3300 240
imp 3301 89
all 3302
imp 3303 89
imp 3304 191
= 2509 377
imp 3306 89
all 3307
imp 3308 89
= 2514 978
= 1089 1130
imp 3311 89
all 3312
imp 3313 89
+ 1135 240
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
imp 1126 3323
imp 3324 89
imp 3325 89
imp 372 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 2656
imp 3335 89
imp 3336 89
imp 3310 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3309 3351
imp 3352 89
imp 3305 3353
imp 3354 89
imp 3355 1785
imp 3356 89
imp 3357 89
imp 1851 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
* 3019 1
= 5 3367
imp 3366 3368
imp 3299 3369
all 3370
all 3371
all 3372
all 3373
imp 201 438
all 3375
all 3376
all 3377
imp 1632 1785
imp 3379 89
imp 3380 89
imp 1538 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 191
imp 1310 3390
all 3391
all 3392
all 3393
= 169 1230
imp 3395 89
all 3396
imp 3397 89
imp 3398 459
all 3399
all 3400
s 1065
* 3402 5
s 3403
= 239 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 127
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3401 3418
imp 3419 89
imp 3420 89
imp 372 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
+ 541 505
= 476 3430
imp 3431 89
all 3432
imp 3433 89
+ 377 241
= 476 3435
imp 3434 3436
+ 3430 1
= 3438 51
imp 3439 89
all 3440
imp 3441 89
imp 3442 191
imp 3443 89
imp 3437 3444
imp 3445 89
= 7 505
imp 3447 89
all 3448
imp 3449 89
imp 3450 1349
= 3300 5
imp 3452 89
all 3453
imp 3454 89
+ 1230 112
= 3456 127
s 1119
= 169 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 459
all 3463
all 3464
s 1128
* 3466 5
s 3467
= 239 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 127
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
imp 3481 89
imp 3465 3482
imp 3483 89
imp 3484 89
imp 372 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 1421
imp 3494 89
imp 3495 89
imp 1695 3496
imp 3497 89
imp 3498 89
imp 3457 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3455 3513
imp 3514 89
imp 3451 3515
imp 3516 89
imp 3517 89
imp 3446 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 2632
imp 3524 89
imp 3525 89
imp 3429 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 2630 1785
imp 3535 89
imp 3536 89
imp 1851 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
* 2235 1
= 5 3546
imp 3545 3547
imp 3534 3548
all 3549
all 3550
all 3551
all 3552
imp 3545 108
imp 2936 3554
all 3555
all 3556
= 239 2951
imp 3558 89
all 3559
imp 3560 89
+ 2956 127
= 17 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3561 3567
imp 3568 89
imp 3569 89
imp 2949 3570
imp 3571 89
imp 3572 89
imp 372 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3523 1785
imp 3582 89
imp 3583 89
imp 3429 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 108
imp 3581 3593
all 3594
all 3595
imp 3557 3596
all 3597
imp 376 2803
all 3599
all 3600
imp 3601 1708
imp 3602 89
imp 3603 89
imp 372 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
+ 377 0
= 476 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 2696
+ 3613 1
= 3619 51
imp 3620 89
all 3621
imp 3622 89
imp 3623 191
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 2737
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 1785
imp 3633 89
imp 3634 89
imp 1719 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 108
imp 3612 3644
all 3645
all 3646
ind 3557
= 17 1
imp 3649 121
hyp
spec 110 5 3651
spec 3650 1 3652
= 1 5
+ 541 0
= 476 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 3614
+ 3655 1
= 3661 51
imp 3662 89
all 3663
imp 3664 89
imp 3665 191
imp 3666 89
imp 3660 3667
imp 3668 89
imp 3669 2737
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 1785
imp 3675 89
imp 3676 89
imp 1719 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 426
spec 2755 17 3651
spec 3686 1 3687
mp 3643 3688 3651
refl 1
law 3690
subst 3654 1 51 3689 3691
imp 376 2899
all 3693
all 3694
imp 3695 414
imp 3696 89
imp 3697 89
imp 372 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 426
spec 428 17 3651
spec 3707 5 3708
mp 3612 3709 3651
subst 3649 51 1 3692 3710
mp 104 3653 3711
intro 3712
intro 3713
gen 3714
gen 3715
mp 3647 3648 3716
* 5 978
s 3718
+ 3719 1
= 3720 383
imp 3721 89
all 3722
imp 3723 89
+ 388 3718
= 127 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 307 3732
imp 1159 3733
all 3734
all 3735
imp 3736 1178
imp 3737 89
imp 3738 89
imp 372 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
* 5 1079
s 3750
+ 3751 1
= 3752 383
imp 3753 89
all 3754
imp 3755 89
+ 388 3750
= 127 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 307 3764
imp 938 3765
all 3766
all 3767
imp 3768 1016
imp 3769 89
imp 3770 89
imp 372 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
spec 2855 112 3651
spec 3782 17 3783
+ 978 945
= 476 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 2396
+ 3785 1
= 3791 51
imp 3792 89
all 3793
imp 3794 89
imp 3795 191
imp 3796 89
imp 3790 3797
imp 3798 89
= 7 945
imp 3800 89
all 3801
imp 3802 89
imp 3803 1349
+ 945 1
= 3805 5
imp 3806 89
all 3807
imp 3808 89
+ 1222 112
= 3810 127
v n16
= 169 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 459
all 3817
all 3818
* 3458 5
s 3820
= 239 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 127
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3819 3835
imp 3836 89
imp 3837 89
imp 372 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 1421
imp 3847 89
imp 3848 89
imp 1695 3849
imp 3850 89
imp 3851 89
imp 3811 3852
imp 3853 89
imp 3854 89
all 3855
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
imp 3809 3866
imp 3867 89
imp 3804 3868
imp 3869 89
imp 3870 89
imp 3799 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 1785
imp 3877 89
imp 3878 89
imp 1415 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
+ 1079 240
= 476 3890
imp 3891 89
all 3892
imp 3893 89
+ 978 127
= 476 3895
imp 3894 3896
+ 3890 1
= 3898 51
imp 3899 89
all 3900
imp 3901 89
imp 3902 191
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 2564
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 1785
imp 3912 89
imp 3913 89
imp 1538 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
spec 2871 127 3651
spec 3925 112 3926
* 377 17
+ 3928 1
= 3929 112
imp 3930 89
all 3931
imp 3932 89
= 128 3928
imp 3934 89
all 3935
imp 3936 89
* 541 112
= 2509 3938
imp 3939 89
all 3940
imp 3941 89
+ 3938 1
= 3943 5
imp 3944 89
all 3945
imp 3946 89
imp 3947 2513
imp 3942 3948
= 1073 17
imp 3950 89
all 3951
imp 3952 89
imp 108 2599
imp 3953 3954
all 3955
* 240 5
spec 125 112 3651
spec 3956 3957 3958
spec 3949 17 3959
= 112 3957
= 127 1
imp 3962 2513
spec 110 112 3651
spec 3963 3957 3964
= 1 3928
* 377 1
* 1 377
= 3967 3968
spec 66 240 3651
spec 3969 5 3970
refl 3957
law 3972
subst 3966 3957 2757 3971 3973
imp 3398 3765
all 3975
all 3976
= 3300 3404
imp 3978 89
all 3979
imp 3980 89
+ 3409 377
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
imp 3989 89
imp 3977 3990
imp 3991 89
imp 3992 89
imp 372 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1665 3765
all 4002
all 4003
imp 4004 1840
imp 4005 89
imp 4006 89
imp 372 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
* 5 1222
s 4016
+ 4017 1
= 4018 383
imp 4019 89
all 4020
imp 4021 89
+ 388 4016
= 127 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4022 4028
imp 4029 89
imp 307 4030
imp 1261 4031
all 4032
all 4033
imp 4034 1816
imp 4035 89
imp 4036 89
imp 372 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
= 169 1364
imp 4046 89
all 4047
imp 4048 89
imp 4049 4031
all 4050
all 4051
s 1265
* 4053 5
s 4054
= 401 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 112
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 89
imp 4052 4069
imp 4070 89
imp 4071 89
imp 372 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
* 17 377
= 1 4081
imp 4080 4082
imp 4045 4083
* 5 1127
s 4085
+ 4086 1
= 4087 383
imp 4088 89
all 4089
imp 4090 89
+ 388 4085
= 127 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 307 4099
imp 1226 4100
all 4101
all 4102
imp 4103 1404
imp 4104 89
imp 4105 89
imp 372 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 2105 4100
all 4115
all 4116
= 401 2111
imp 4118 89
all 4119
imp 4120 89
+ 2116 112
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 4129 89
imp 4117 4130
imp 4131 89
imp 4132 89
imp 372 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
= 1 2788
imp 4141 4142
imp 4114 4143
all 4144
* 5 1090
s 4146
+ 4147 1
= 4148 383
imp 4149 89
all 4150
imp 4151 89
+ 388 4146
= 127 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 307 4160
imp 545 4161
all 4162
all 4163
imp 4164 599
imp 4165 89
imp 4166 89
imp 372 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 2946 4161
all 4176
all 4177
imp 4178 2965
imp 4179 89
imp 4180 89
imp 372 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
= 1 2884
imp 4189 4190
imp 4175 4191
all 4192
all 4193
spec 2983 240 3651
spec 4194 127 4195
spec 4145 5 4196
spec 4084 112 4197
mp 4015 4198 3651
mp 4001 4199 3651
subst 3962 2757 3957 3974 4200
mp 3961 3965 4201
mp 3937 3960 4202
* 2489 5
+ 4204 1
= 4205 112
imp 4206 89
all 4207
imp 4208 89
= 3929 4204
imp 4210 89
all 4211
imp 4212 89
* 2400 17
= 3943 4214
imp 4215 89
all 4216
imp 4217 89
+ 4214 1
= 4219 5
imp 4220 89
all 4221
imp 4222 89
imp 4223 3947
imp 4218 4224
* 945 127
+ 4226 1
= 4227 17
imp 4228 89
all 4229
imp 4230 89
= 4227 5
imp 4232 89
all 4233
imp 4234 89
imp 108 4235
imp 4231 4236
all 4237
* 2025 1
spec 125 3957 3651
spec 4238 4239 4240
spec 4225 17 4241
= 1073 2489
imp 4243 89
all 4244
imp 4245 89
= 2417 2400
imp 4247 89
all 4248
imp 4249 89
* 2400 5
= 3943 4251
imp 4252 89
all 4253
imp 4254 89
imp 121 4255
imp 4250 4256
= 3805 2395
imp 4258 89
all 4259
imp 4260 89
* 945 17
+ 4262 1
* 2395 5
= 4263 4264
imp 4265 89
all 4266
imp 4267 89
imp 108 4268
imp 4261 4269
all 4270
+ 978 1
= 4272 112
imp 4273 89
all 4274
imp 4275 89
* 978 17
+ 4277 1
= 4278 148
imp 4279 89
all 4280
imp 4281 89
imp 108 4282
imp 4276 4283
all 4284
all 4285
spec 157 240 3651
spec 4286 2025 4287
spec 4271 5 4288
spec 4257 1 4289
= 2025 2025
spec 4244 127 3651
refl 2025
law 4293
mp 4291 4292 4294
intro 4295
mp 4246 4290 4296
+ 1079 978
= 476 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 3786
+ 4298 1
= 4304 51
imp 4305 89
all 4306
imp 4307 89
imp 4308 191
imp 4309 89
imp 4303 4310
imp 4311 89
= 7 978
imp 4313 89
all 4314
imp 4315 89
imp 4316 1349
= 4272 5
imp 4318 89
all 4319
imp 4320 89
+ 1127 112
= 4322 127
v n17
= 169 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 459
all 4329
all 4330
s 1081
* 4332 5
s 4333
= 239 4334
imp 4335 89
all 4336
imp 4337 89
* 1 4334
+ 4339 127
= 17 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4338 4345
imp 4346 89
imp 4347 89
imp 4331 4348
imp 4349 89
imp 4350 89
imp 372 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 1421
imp 4360 89
imp 4361 89
imp 1695 4362
imp 4363 89
imp 4364 89
imp 4323 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4321 4379
imp 4380 89
imp 4317 4381
imp 4382 89
imp 4383 89
imp 4312 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 1785
imp 4390 89
imp 4391 89
imp 1608 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 121
imp 4045 4401
+ 1222 1079
= 476 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 4299
+ 4403 1
= 4409 51
imp 4410 89
all 4411
imp 4412 89
imp 4413 191
imp 4414 89
imp 4408 4415
imp 4416 89
= 7 1079
imp 4418 89
all 4419
imp 4420 89
imp 4421 1349
+ 1079 1
= 4423 5
imp 4424 89
all 4425
imp 4426 89
+ 1090 112
= 4428 127
v n18
= 169 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 459
all 4435
all 4436
s 3812
* 4438 5
s 4439
= 239 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 127
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
imp 4453 89
imp 4437 4454
imp 4455 89
imp 4456 89
imp 372 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 1421
imp 4466 89
imp 4467 89
imp 1695 4468
imp 4469 89
imp 4470 89
imp 4429 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4427 4485
imp 4486 89
imp 4422 4487
imp 4488 89
imp 4489 89
imp 4417 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 1785
imp 4496 89
imp 4497 89
imp 2539 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 108
imp 4114 4507
all 4508
spec 4509 5 3651
spec 4402 1 4510
mp 4015 4511 3651
mp 3887 4512 3651
mp 108 4297 4513
mp 4213 4242 4514
= 4239 17
= 4204 1
imp 4517 4223
spec 110 4239 3651
spec 4518 17 4519
= 1 112
+ 978 1265
= 476 4522
imp 4523 89
all 4524
imp 4525 89
+ 945 1065
= 476 4527
imp 4526 4528
+ 4522 1
= 4530 51
imp 4531 89
all 4532
imp 4533 89
imp 4534 191
imp 4535 89
imp 4529 4536
imp 4537 89
= 7 1265
imp 4539 89
all 4540
imp 4541 89
imp 4542 1349
+ 1265 1
= 4544 5
imp 4545 89
all 4546
imp 4547 89
+ 1557 112
= 4549 127
= 169 4438
imp 4551 89
all 4552
imp 4553 89
imp 4554 459
all 4555
all 4556
s 3458
* 4558 5
s 4559
= 239 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 127
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
imp 4573 89
imp 4557 4574
imp 4575 89
imp 4576 89
imp 372 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 1421
imp 4586 89
imp 4587 89
imp 1695 4588
imp 4589 89
imp 4590 89
imp 4550 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4548 4605
imp 4606 89
imp 4543 4607
imp 4608 89
imp 4609 89
imp 4538 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 1503
imp 4616 89
imp 4617 89
imp 2136 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
+ 1079 1230
= 476 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 4523
+ 4627 1
= 4633 51
imp 4634 89
all 4635
imp 4636 89
imp 4637 191
imp 4638 89
imp 4632 4639
imp 4640 89
= 7 1230
imp 4642 89
all 4643
imp 4644 89
imp 4645 1349
+ 1230 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
+ 1128 112
= 4652 127
s 4324
= 169 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 459
all 4659
all 4660
s 4332
* 4662 5
s 4663
= 239 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 127
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4661 4678
imp 4679 89
imp 4680 89
imp 372 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 1421
imp 4690 89
imp 4691 89
imp 1695 4692
imp 4693 89
imp 4694 89
imp 4653 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4651 4709
imp 4710 89
imp 4646 4711
imp 4712 89
imp 4713 89
imp 4641 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
= 240 59
imp 4720 89
imp 4719 4721
imp 4722 89
imp 4723 89
imp 1957 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
* 2489 1
= 112 4733
imp 4400 4734
imp 4732 4735
= 239 1999
imp 4737 89
all 4738
imp 4739 89
+ 2004 127
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 89
imp 1996 4749
imp 4750 89
imp 4751 89
imp 372 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
+ 1222 1364
= 476 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 4628
+ 4761 1
= 4767 51
imp 4768 89
all 4769
imp 4770 89
imp 4771 191
imp 4772 89
imp 4766 4773
imp 4774 89
= 7 1364
imp 4776 89
all 4777
imp 4778 89
imp 4779 1349
+ 1364 1
= 4781 5
imp 4782 89
all 4783
imp 4784 89
+ 1091 112
= 4786 127
s 4430
= 169 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 459
all 4793
all 4794
s 4438
* 4796 5
s 4797
= 239 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 127
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4795 4812
imp 4813 89
imp 4814 89
imp 372 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 1421
imp 4824 89
imp 4825 89
imp 1695 4826
imp 4827 89
imp 4828 89
imp 4787 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4785 4843
imp 4844 89
imp 4780 4845
imp 4846 89
imp 4847 89
imp 4775 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 2632
imp 4854 89
imp 4855 89
imp 4760 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
* 2400 1
= 5 4865
imp 4506 4866
imp 4864 4867
all 4868
+ 1127 505
= 476 4870
imp 4871 89
all 4872
imp 4873 89
+ 1222 241
= 476 4875
imp 4874 4876
+ 4870 1
= 4878 51
imp 4879 89
all 4880
imp 4881 89
imp 4882 191
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 3518
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 2632
imp 4892 89
imp 4893 89
imp 3429 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
+ 1127 377
= 476 4903
imp 4904 89
all 4905
imp 4906 89
+ 1222 240
= 476 4908
imp 4907 4909
+ 4903 1
= 4911 51
imp 4912 89
all 4913
imp 4914 89
imp 4915 191
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 2625
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 1785
imp 4925 89
imp 4926 89
imp 1851 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
+ 945 17
* 4936 1
= 5 4937
imp 4935 4938
imp 4902 4939
all 4940
all 4941
spec 3552 240 3651
spec 4942 127 4943
spec 4869 17 4944
spec 4736 1 4945
mp 4626 4946 3651
mp 3887 4947 3651
refl 17
law 4949
subst 4521 17 4239 4948 4950
mp 4516 4520 4951
mp 4209 4515 4952
mp 3933 4203 4953
mp 132 3651 4954
intro 4955
gen 4956
mp 3889 3927 4957
intro 4958
dne 4959
mp 117 3651 4960
intro 4961
gen 4962
mp 3749 3784 4963
intro 4964
dne 4965
intro 4966
intro 4967
gen 4968
gen 4969
intro 4970
gen 4971
mp 3598 3717 4972
gen 4973
intro 4974
= 2235 0
imp 4976 89
= 1802 193
imp 4978 89
all 4979
spec 198 2235 3651
mp 4977 4981 3651
* 1802 5
= 17 4983
= 112 1
+ 1 51
* 4986 5
* 2025 17
= 1 4988
* 1 17
+ 5 51
* 4991 17
= 4990 4992
= 1 2025
refl 1802
law 4995
subst 4994 1802 193 3651 4996
* 6 17
= 4998 1
+ 64 5
= 1 4992
= 4992 1
* 476 5
+ 51 5
* 5004 17
= 5005 1
+ 5 64
= 25 42
spec 15 5 3651
spec 5008 64 5009
+ 358 64
* 51 17
* 5 17
+ 5012 5013
+ 1 5013
= 5014 5015
spec 56 5 3651
refl 5011
law 5018
subst 5016 358 5 5017 5019
* 5004 1
+ 55 59
= 5021 5022
all 5023
spec 80 51 3651
spec 5024 1 5025
spec 5023 5 5026
subst 5006 5011 5007 5020 5027
subst 5006 5007 5000 5010 5028
= 4992 4990
spec 15 1 3651
spec 14 51 5031
refl 4987
law 5033
subst 5030 4986 476 5032 5034
subst 5002 5003 5000 5029 5035
subst 5001 4987 5000 5036 5034
= 4998 4990
= 6 1
= 1 4991
= 4991 1
+ 1 0
s 5042
+ 5 0
s 5044
= 5045 193
add0 1
law 5047
refl 5043
law 5049
subst 5046 5042 1 5048 5050
addS 1 0
law 5052
subst 5041 5043 193 5051 5053
refl 4986
law 5055
subst 5040 4986 193 5054 5056
subst 5039 4986 476 5032 5057
* 193 5
refl 5059
law 5060
subst 5038 193 476 5058 5061
subst 4999 5003 5000 5029 5062
subst 4999 5000 4987 5037 5063
subst 4993 193 1802 4997 5064
refl 4983
law 5066
subst 4989 4983 4987 5065 5067
= 401 377
imp 5069 89
all 5070
imp 5071 89
imp 5072 191
= 1073 112
imp 5074 89
all 5075
imp 5076 89
= 1078 377
imp 1257 1480
imp 5079 89
imp 5080 89
imp 5078 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5077 5095
imp 5096 89
imp 5073 5097
imp 5098 89
imp 5099 2632
imp 5100 89
imp 5101 89
imp 1292 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 169 3042
imp 5111 89
all 5112
imp 5113 89
imp 5114 459
all 5115
all 5116
s 3190
* 5118 5
s 5119
= 239 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 127
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
imp 5133 89
imp 5117 5134
imp 5135 89
imp 5136 89
imp 372 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
s 3019
+ 5146 1
= 5147 3030
imp 5148 89
all 5149
imp 5150 89
imp 5151 191
+ 3030 1
= 5153 3019
imp 5154 89
all 5155
imp 5156 89
+ 3079 112
= 5158 3030
= 1089 3082
imp 5160 89
all 5161
imp 5162 89
+ 3087 240
= 17 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
imp 3078 5172
imp 5173 89
imp 5174 89
imp 372 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
= 239 3203
imp 5184 89
all 5185
imp 5186 89
+ 3208 127
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5187 5193
imp 5194 89
imp 5195 89
imp 3200 5196
imp 5197 89
imp 5198 89
imp 372 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 1315
imp 5208 89
imp 5209 89
imp 5183 5210
imp 5211 89
imp 5212 89
imp 5159 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5157 5227
imp 5228 89
imp 5152 5229
imp 5230 89
imp 5231 1503
imp 5232 89
imp 5233 89
imp 5145 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
= 3018 3032
imp 5243 89
all 5244
imp 5245 89
imp 5246 191
+ 3032 1
= 5248 3016
imp 5249 89
all 5250
imp 5251 89
+ 3042 112
= 5253 3032
+ 1081 51
= 169 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 459
all 5260
all 5261
s 3229
* 5263 5
s 5264
= 239 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 127
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5262 5279
imp 5280 89
imp 5281 89
imp 372 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 1315
imp 5291 89
imp 5292 89
imp 3070 5293
imp 5294 89
imp 5295 89
imp 5254 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5252 5310
imp 5311 89
imp 5247 5312
imp 5313 89
imp 5314 4721
imp 5315 89
imp 5316 89
imp 3107 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
= 239 541
imp 5326 89
all 5327
imp 5328 89
imp 5329 191
= 2417 127
imp 5331 89
all 5332
imp 5333 89
= 2422 541
imp 2447 1315
imp 5336 89
imp 5337 89
imp 1391 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5334 5355
imp 5356 89
imp 5330 5357
imp 5358 89
imp 5359 1785
imp 5360 89
imp 5361 89
imp 1415 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
* 4991 1
= 112 5371
imp 5370 5372
imp 5325 5373
= 239 3045
imp 5375 89
all 5376
imp 5377 89
+ 3050 127
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
imp 5386 89
imp 3041 5387
imp 5388 89
imp 5389 89
imp 372 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
s 3179
+ 5399 1
= 5400 3190
imp 5401 89
all 5402
imp 5403 89
imp 5404 191
+ 3190 1
= 5406 3179
imp 5407 89
all 5408
imp 5409 89
+ 3071 112
= 5411 3190
= 1089 3239
imp 5413 89
all 5414
imp 5415 89
+ 3244 240
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 3236 5425
imp 5426 89
imp 5427 89
imp 372 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
+ 3812 51
= 169 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 459
all 5442
all 5443
s 3193
* 5445 5
s 5446
= 239 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 127
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5444 5461
imp 5462 89
imp 5463 89
imp 372 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 1315
imp 5473 89
imp 5474 89
imp 5436 5475
imp 5476 89
imp 5477 89
imp 5412 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5410 5492
imp 5493 89
imp 5405 5494
imp 5495 89
imp 5496 2632
imp 5497 89
imp 5498 89
imp 5398 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
= 1089 945
imp 5508 89
all 5509
imp 5510 89
imp 5511 191
= 3805 240
imp 5513 89
all 5514
imp 5515 89
= 3810 945
imp 3846 1315
imp 5518 89
imp 5519 89
imp 1584 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5516 5537
imp 5538 89
imp 5512 5539
imp 5540 89
imp 5541 1785
imp 5542 89
imp 5543 89
imp 1608 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
* 3133 1
= 5 5553
imp 5552 5554
imp 5507 5555
all 5556
spec 3373 1 3651
spec 3372 112 5558
spec 5557 17 5559
spec 5374 5 5560
= 401 3032
imp 5562 89
all 5563
imp 5564 89
imp 5565 191
= 5248 112
imp 5567 89
all 5568
imp 5569 89
= 5253 377
imp 1257 5293
imp 5572 89
imp 5573 89
imp 5571 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5570 5588
imp 5589 89
imp 5566 5590
imp 5591 89
imp 5592 4721
imp 5593 89
imp 5594 89
imp 3107 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
subst 5040 4986 476 5032 5056
subst 5039 476 4986 5604 5058
subst 5040 193 1802 4997 5605
s 2395
+ 5607 1
= 5608 112
imp 5609 89
all 5610
imp 5611 89
imp 5612 191
= 113 2395
imp 5614 89
all 5615
imp 5616 89
= 1355 4403
+ 3812 1081
= 169 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 459
all 5624
all 5625
+ 1119 1090
s 5627
* 5628 5
s 5629
= 1089 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 240
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
imp 5643 89
imp 5626 5644
imp 5645 89
imp 5646 89
imp 372 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 1449
imp 5656 89
imp 5657 89
imp 5618 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5617 5672
imp 5673 89
imp 5613 5674
imp 5675 89
imp 5676 4721
imp 5677 89
imp 5678 89
imp 610 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 238 1
+ 51 112
= 1 3016
+ 1 127
= 128 5691
spec 15 112 3651
spec 5692 51 5693
refl 3019
law 5695
subst 5690 3019 5689 5694 5696
= 3016 1
+ 112 0
s 5699
s 2700
= 5701 193
add0 112
law 5703
refl 5700
law 5705
subst 5702 5699 112 5704 5706
addS 112 0
law 5708
subst 5698 5700 261 5707 5709
subst 5690 3019 261 5710 5696
subst 5688 3019 5689 5694 5711
subst 5688 5689 3019 5697 5712
+ 240 238
= 476 5714
imp 5715 89
all 5716
imp 5717 89
+ 51 1802
+ 127 261
= 5719 5720
imp 5718 5721
+ 5714 1
= 5723 51
imp 5724 89
all 5725
imp 5726 89
= 1802 0
imp 5727 5728
imp 5729 89
imp 5722 5730
imp 5731 89
imp 4049 459
all 5733
all 5734
= 239 4055
imp 5736 89
all 5737
imp 5738 89
+ 4060 127
= 17 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 5747 89
imp 5735 5748
imp 5749 89
imp 5750 89
imp 372 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 4528 89
all 5760
imp 5761 89
imp 5762 3431
+ 4527 1
= 5764 51
imp 5765 89
all 5766
imp 5767 89
imp 5768 191
imp 5769 89
imp 5763 5770
imp 5771 89
= 7 1065
imp 5773 89
all 5774
imp 5775 89
imp 5776 1349
= 1066 5
imp 5778 89
all 5779
imp 5780 89
+ 1364 112
= 5782 127
= 169 4332
imp 5784 89
all 5785
imp 5786 89
imp 5787 459
all 5788
all 5789
s 1091
* 5791 5
s 5792
= 239 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 127
= 17 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
imp 5806 89
imp 5790 5807
imp 5808 89
imp 5809 89
imp 372 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 1421
imp 5819 89
imp 5820 89
imp 1695 5821
imp 5822 89
imp 5823 89
imp 5783 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5781 5838
imp 5839 89
imp 5777 5840
imp 5841 89
imp 5842 89
imp 5772 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 1503
imp 5849 89
imp 5850 89
imp 5759 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 4615 4721
imp 5860 89
imp 5861 89
imp 2136 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 3436 89
all 5871
imp 5872 89
imp 5873 5715
+ 3435 1
= 5875 51
imp 5876 89
all 5877
imp 5878 89
imp 5879 191
imp 5880 89
imp 5874 5881
imp 5882 89
= 401 1065
imp 5884 89
all 5885
imp 5886 89
imp 5887 191
= 1066 112
imp 5889 89
all 5890
imp 5891 89
= 5782 377
imp 5818 1315
imp 5894 89
imp 5895 89
imp 1257 5896
imp 5897 89
imp 5898 89
imp 5893 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5892 5913
imp 5914 89
imp 5888 5915
imp 5916 89
imp 5917 4721
imp 5918 89
imp 5919 89
imp 2136 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5883 5928
imp 5870 5929
imp 4719 2632
imp 5931 89
imp 5932 89
imp 1957 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 401 1265
imp 5942 89
all 5943
imp 5944 89
imp 5945 191
= 4544 112
imp 5947 89
all 5948
imp 5949 89
= 4549 377
imp 4585 1315
imp 5952 89
imp 5953 89
imp 1257 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5950 5971
imp 5972 89
imp 5946 5973
imp 5974 89
imp 5975 2632
imp 5976 89
imp 5977 89
imp 1957 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 3446 5986
imp 5941 5987
all 5988
+ 1222 377
= 476 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 3891
+ 5990 1
= 5996 51
imp 5997 89
all 5998
imp 5999 89
imp 6000 191
imp 6001 89
imp 5995 6002
imp 6003 89
imp 6004 2625
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 2632
imp 6010 89
imp 6011 89
imp 1851 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
= 476 2514
imp 6021 89
all 6022
imp 6023 89
+ 541 17
= 476 6025
imp 6024 6026
+ 2514 1
= 6028 51
imp 6029 89
all 6030
imp 6031 89
imp 6032 191
imp 6033 89
imp 6027 6034
imp 6035 89
imp 6036 2688
imp 6020 6037
all 6038
all 6039
spec 2693 127 3651
spec 6040 261 6041
spec 5989 17 6042
spec 5930 1802 6043
mp 5859 6044 3651
imp 5715 5883
= 8 3435
= 25 3430
imp 6048 89
all 6049
imp 6050 89
imp 6051 6047
= 3438 17
imp 6053 89
all 6054
imp 6055 89
imp 6056 191
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6047 6060
all 6061
spec 3377 5720 3651
spec 6062 51 6063
spec 6046 1802 6064
+ 51 2025
= 6066 1
+ 112 127
+ 51 6068
= 1 5714
= 5714 1
+ 127 5689
+ 51 127
+ 240 6073
= 6074 1
= 6066 476
+ 1 240
= 2509 6077
spec 15 127 3651
spec 6078 112 6079
refl 5719
law 6081
subst 6076 1802 6068 6080 6082
+ 240 476
+ 51 2509
= 6084 6085
+ 377 8
+ 5 1073
= 6087 6088
all 6089
spec 34 127 3651
spec 6090 51 6091
spec 6086 112 6092
subst 6075 5719 6069 6083 6093
= 5714 2509
refl 5720
law 6096
subst 6095 261 5689 5712 6097
subst 6071 6072 6069 6094 6098
subst 6070 5720 6069 6099 6097
subst 6067 6069 5720 6100 6083
mp 5721 6065 6101
mp 5732 6045 6102
subst 5687 261 3019 5713 6103
subst 5603 1802 4986 5606 6104
mp 5242 5561 6105
imp 2477 2632
imp 6107 89
imp 6108 89
imp 1292 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 3876 1503
imp 6118 89
imp 6119 89
imp 1415 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
= 401 541
imp 6129 89
all 6130
imp 6131 89
imp 6132 191
= 2417 112
imp 6134 89
all 6135
imp 6136 89
= 2422 377
imp 1257 5338
imp 6139 89
imp 6140 89
imp 6138 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6137 6155
imp 6156 89
imp 6133 6157
imp 6158 89
imp 6159 1503
imp 6160 89
imp 6161 89
imp 1415 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 2503 6170
imp 6128 6171
imp 4389 2632
imp 6173 89
imp 6174 89
imp 1608 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
= 401 945
imp 6184 89
all 6185
imp 6186 89
imp 6187 191
= 3805 112
imp 6189 89
all 6190
imp 6191 89
= 3810 377
imp 1257 5520
imp 6194 89
imp 6195 89
imp 6193 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6192 6210
imp 6211 89
imp 6188 6212
imp 6213 89
imp 6214 2632
imp 6215 89
imp 6216 89
imp 1608 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 2590 6225
imp 6183 6226
all 6227
spec 6040 112 6041
spec 6228 5 6229
spec 6172 1 6230
mp 6117 6231 3651
imp 2298 2503
= 8 2489
= 25 2400
imp 6235 89
all 6236
imp 6237 89
imp 6238 6234
= 2582 17
imp 6240 89
all 6241
imp 6242 89
imp 6243 191
imp 6244 89
imp 6239 6245
imp 6246 89
imp 6234 6247
all 6248
spec 3377 1802 3651
spec 6249 51 6250
spec 6233 1 6251
= 5004 1
subst 4994 1802 4986 5606 4996
subst 6253 4986 1802 6254 5604
mp 2231 6252 6255
mp 2311 6232 6256
mp 5110 6106 6257
subst 4985 4987 4983 5068 6258
mp 4984 3651 6259
intro 6260
gen 6261
mp 4980 4982 6262
intro 6263
dne 6264
mp 3547 3651 6265
intro 6266
= 1 4983
= 64 0
= 1 1802
refl 2235
law 6271
subst 6270 2235 0 3651 6272
spec 49 1 3651
subst 6269 0 2235 6273 6274
refl 3546
law 6276
subst 6268 3546 0 6275 6277
s 2489
+ 6279 1
= 6280 241
imp 6281 89
all 6282
imp 6283 89
imp 6284 191
= 1089 2489
imp 6286 89
all 6287
imp 6288 89
+ 1265 112
= 6290 3785
= 169 5627
imp 6292 89
all 6293
imp 6294 89
imp 6295 459
all 6296
all 6297
+ 1127 1222
s 6299
* 6300 5
s 6301
= 1089 6302
imp 6303 89
all 6304
imp 6305 89
* 1 6302
+ 6307 240
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 89
imp 6298 6316
imp 6317 89
imp 6318 89
imp 372 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 4760 1315
imp 6328 89
imp 6329 89
imp 6327 6330
imp 6331 89
imp 6332 89
imp 6291 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6289 6347
imp 6348 89
imp 6285 6349
imp 6350 89
imp 6351 2632
imp 6352 89
imp 6353 89
imp 3429 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
s 1802
+ 6363 1
= 6364 261
imp 6365 89
all 6366
imp 6367 89
s 2025
+ 6369 1
= 6370 238
imp 6371 89
all 6372
imp 6373 89
s 2400
+ 6375 1
= 6376 505
imp 6377 89
all 6378
imp 6379 89
imp 6380 191
= 3300 2400
imp 6382 89
all 6383
imp 6384 89
= 3456 4298
+ 1081 1119
= 169 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 459
all 6392
all 6393
+ 1090 1127
s 6395
* 6396 5
s 6397
= 1089 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 240
= 17 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
imp 6411 89
imp 6394 6412
imp 6413 89
imp 6414 89
imp 372 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 3493 1315
imp 6424 89
imp 6425 89
imp 6423 6426
imp 6427 89
imp 6428 89
imp 6386 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6385 6443
imp 6444 89
imp 6381 6445
imp 6446 89
imp 6447 1785
imp 6448 89
imp 6449 89
imp 5759 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 191
imp 6374 6459
= 6280 17
imp 6461 89
all 6462
imp 6463 89
= 5608 127
imp 6465 89
all 6466
imp 6467 89
imp 6468 191
= 128 2395
imp 6470 89
all 6471
imp 6472 89
= 1548 4403
imp 5655 1611
imp 6475 89
imp 6476 89
imp 6474 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6473 6491
imp 6492 89
imp 6469 6493
imp 6494 89
imp 6495 1785
imp 6496 89
imp 6497 89
imp 1538 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 191
imp 6464 6507
all 6508
spec 3393 2235 3651
spec 6509 168 6510
spec 6460 5 6511
= 7 238
imp 6513 89
all 6514
imp 6515 89
spec 480 17 3651
subst 6516 0 2235 6273 6517
mp 6368 6512 6518
= 476 5720
imp 6520 89
all 6521
imp 6522 89
+ 51 2235
+ 112 168
= 6524 6525
imp 6523 6526
+ 5720 1
= 6528 51
imp 6529 89
all 6530
imp 6531 89
imp 6532 4976
imp 6533 89
imp 6527 6534
imp 6535 89
imp 5718 6520
imp 5727 191
imp 6538 89
imp 6537 6539
imp 6540 89
= 401 505
imp 6542 89
all 6543
imp 6544 89
imp 6545 191
= 3300 112
imp 6547 89
all 6548
imp 6549 89
= 3456 377
imp 1257 6426
imp 6552 89
imp 6553 89
imp 6551 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6550 6568
imp 6569 89
imp 6546 6570
imp 6571 89
imp 6572 1503
imp 6573 89
imp 6574 89
imp 5759 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6541 6583
imp 5859 6584
imp 4615 2632
imp 6586 89
imp 6587 89
imp 2136 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 5917 2632
imp 6597 89
imp 6598 89
imp 2136 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 5883 6607
imp 6596 6608
all 6609
+ 1079 377
= 476 6611
imp 6612 89
all 6613
imp 6614 89
+ 978 240
= 476 6616
imp 6615 6617
+ 6611 1
= 6619 51
imp 6620 89
all 6621
imp 6622 89
imp 6623 191
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 2625
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 2632
imp 6633 89
imp 6634 89
imp 1851 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
= 476 1548
imp 6644 89
all 6645
imp 6646 89
+ 377 17
= 476 6648
imp 6647 6649
+ 1548 1
= 6651 51
imp 6652 89
all 6653
imp 6654 89
imp 6655 191
imp 6656 89
imp 6650 6657
imp 6658 89
imp 6659 2688
imp 6643 6660
all 6661
all 6662
spec 2693 112 3651
spec 6663 168 6664
spec 6610 5 6665
spec 6585 2235 6666
mp 3534 6667 3651
imp 6520 6541
= 8 5714
= 25 3435
imp 6671 89
all 6672
imp 6673 89
imp 6674 6670
= 5875 17
imp 6676 89
all 6677
imp 6678 89
imp 6679 191
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6670 6683
all 6684
spec 3377 6525 3651
spec 6685 51 6686
spec 6669 2235 6687
= 5719 1
+ 17 112
+ 51 6690
= 1 5720
= 5720 1
+ 51 17
+ 112 6694
= 6072 1
= 5719 476
spec 5692 17 5693
refl 6524
law 6699
subst 6697 2235 6690 6698 6700
+ 127 476
+ 51 128
= 6702 6703
+ 240 8
+ 5 2509
= 6705 6706
all 6707
spec 34 112 3651
spec 6708 51 6709
spec 6704 17 6710
subst 6696 6524 6691 6701 6711
= 5720 128
= 261 1
+ 1 112
= 113 6715
spec 15 17 3651
spec 6716 51 6717
= 1 3019
= 3019 1
+ 17 0
s 6721
= 5700 193
add0 17
law 6724
refl 6722
law 6726
subst 6723 6721 17 6725 6727
addS 17 0
law 6729
subst 6720 6722 168 6728 6730
refl 3133
law 6732
subst 6719 3133 168 6731 6733
subst 6714 3133 6694 6718 6734
refl 6525
law 6736
subst 6713 168 6694 6735 6737
subst 6693 6695 6691 6712 6738
subst 6692 6525 6691 6739 6737
subst 6689 6691 6525 6740 6701
mp 6526 6688 6741
mp 6536 6668 6742
mp 6362 6519 6743
subst 3649 0 3546 6278 6744
mp 3547 3651 6745
intro 6746
mp 4977 6267 6747
intro 6748
dne 6749
intro 6750
intro 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 3553 4975 6756
intro 6757
imp 575 89
all 6759
spec 1060 5 3651
* 1 0
mul0 1
law 6763
imp 1348 1800
imp 1415 1857
imp 6766 89
imp 6767 89
imp 1391 6768
imp 6769 89
imp 6770 89
imp 1356 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 1354 6785
imp 6786 89
imp 6765 6787
imp 6788 89
imp 3355 2632
imp 6790 89
imp 6791 89
imp 1851 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
= 4544 541
imp 6801 89
all 6802
imp 6803 89
imp 6804 191
= 2417 945
imp 6806 89
all 6807
imp 6808 89
= 2422 1222
= 1089 3821
imp 6811 89
all 6812
imp 6813 89
+ 3826 240
= 17 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 89
imp 3819 6823
imp 6824 89
imp 6825 89
imp 372 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 5338
imp 6835 89
imp 6836 89
imp 6810 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6809 6851
imp 6852 89
imp 6805 6853
imp 6854 89
imp 6855 4721
imp 6856 89
imp 6857 89
imp 1415 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 3355 2631
imp 1851 6867
imp 6866 6868
all 6869
= 4647 945
imp 6871 89
all 6872
imp 6873 89
imp 6874 191
= 3805 978
imp 6876 89
all 6877
imp 6878 89
= 3810 1127
= 1089 4334
imp 6881 89
all 6882
imp 6883 89
+ 4339 240
= 17 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6884 6890
imp 6891 89
imp 6892 89
imp 4331 6893
imp 6894 89
imp 6895 89
imp 372 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 5520
imp 6905 89
imp 6906 89
imp 6880 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6879 6921
imp 6922 89
imp 6875 6923
imp 6924 89
imp 6925 1503
imp 6926 89
imp 6927 89
imp 1608 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 1501 1633
imp 1292 6937
imp 6936 6938
all 6939
all 6940
= 4781 377
imp 6942 89
all 6943
imp 6944 89
imp 6945 191
= 1073 1079
imp 6947 89
all 6948
imp 6949 89
= 1078 1090
= 1089 4440
imp 6952 89
all 6953
imp 6954 89
+ 4445 240
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 4437 6964
imp 6965 89
imp 6966 89
imp 372 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 1480
imp 6976 89
imp 6977 89
imp 6951 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6950 6992
imp 6993 89
imp 6946 6994
imp 6995 89
imp 6996 1503
imp 6997 89
imp 6998 89
imp 1292 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
= 4544 127
imp 7008 89
all 7009
imp 7010 89
imp 7011 191
= 128 945
imp 7013 89
all 7014
imp 7015 89
= 1548 1222
imp 6834 1611
imp 7018 89
imp 7019 89
imp 7017 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7016 7034
imp 7035 89
imp 7012 7036
imp 7037 89
imp 7038 1633
imp 1538 7039
imp 7007 7040
all 7041
all 7042
all 7043
spec 1640 112 3651
spec 7044 17 7045
spec 6941 5 7046
spec 6870 1 7047
spec 1636 0 7048
mp 6800 7049 3651
mp 575 7050 3651
= 1089 5
imp 7052 89
all 7053
imp 7054 89
imp 7055 1800
= 8 240
imp 7057 89
all 7058
imp 7059 89
= 1802 945
imp 1584 1860
imp 7062 89
imp 7063 89
imp 7061 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7060 7078
imp 7079 89
imp 7056 7080
imp 7081 89
imp 7055 7082
spec 1883 112 3651
spec 7083 17 7084
mp 1348 7085 3651
mp 6789 7051 7086
subst 3649 6762 0 6764 7087
mp 1349 3651 7088
intro 7089
gen 7090
mp 6760 6761 7091
intro 7092
dne 7093
intro 7094
intro 7095
gen 7096
gen 7097
gen 7098
mp 3394 6758 7099
intro 7100
imp 2291 89
all 7102
= 25 240
imp 7104 89
all 7105
imp 7106 89
imp 7107 716
= 2509 17
imp 7109 89
all 7110
imp 7111 89
imp 7112 191
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
spec 442 17 3651
spec 7119 5 7120
imp 1547 1351
= 2509 127
imp 7123 89
all 7124
imp 7125 89
imp 7126 191
imp 7127 89
imp 7122 7128
imp 7129 89
= 25 18
= 13 42
= 5 17
imp 7132 7133
spec 46 1 3651
spec 45 5 7135
spec 7134 17 7136
= 135 1
= 1 2235
refl 18
law 7140
subst 7139 18 112 3651 7141
mp 2287 3651 3651
intro 7143
intro 7144
mp 2290 3651 7145
intro 7146
dne 7147
spec 1352 5 3651
mp 2281 7149 3651
intro 7150
mp 1354 7148 7151
subst 7138 112 18 7142 7152
mp 7131 7137 7153
subst 7130 1 5 7154 3651
mp 2286 3651 7155
intro 7156
gen 7157
mp 7103 7121 7158
intro 7159
dne 7160
intro 7161
gen 7162
gen 7163
gen 7164
mp 3378 7101 7165
intro 7166
imp 1189 89
all 7168
spec 1060 17 3651
* 3016 5
= 17 7171
imp 3355 89
all 7173
= 1066 17
imp 7175 89
all 7176
imp 7177 89
imp 7178 191
= 25 541
imp 7180 89
all 7181
imp 7182 89
= 1220 1079
imp 1118 1318
imp 7185 89
imp 7186 89
imp 7184 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7183 7201
imp 7202 89
imp 7179 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
spec 2229 127 3651
spec 7208 112 7209
* 3179 17
= 112 7211
+ 3149 1
= 7213 3030
imp 7214 89
all 7215
imp 7216 89
imp 7217 191
= 5153 3032
imp 7219 89
all 7220
imp 7221 89
= 5158 3042
= 1089 5265
imp 7224 89
all 7225
imp 7226 89
+ 5270 240
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 7235 89
imp 5262 7236
imp 7237 89
imp 7238 89
imp 372 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 5210
imp 7248 89
imp 7249 89
imp 7223 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7222 7264
imp 7265 89
imp 7218 7266
imp 7267 89
imp 7268 89
all 7269
+ 5118 1
= 7271 17
imp 7272 89
all 7273
imp 7274 89
imp 7275 191
= 25 3190
imp 7277 89
all 7278
imp 7279 89
= 1220 3071
= 1089 5447
imp 7282 89
all 7283
imp 7284 89
+ 5452 240
= 17 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 89
imp 5444 7294
imp 7295 89
imp 7296 89
imp 372 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 1318
imp 7306 89
imp 7307 89
imp 7281 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7280 7322
imp 7323 89
imp 7276 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
spec 2229 3179 3651
spec 7329 3016 7330
* 3030 112
= 127 7332
= 240 1
* 241 17
* 7335 1
* 505 112
* 7337 5
= 7338 1
* 1 241
* 17 7340
* 5 505
* 112 7342
= 7343 1
* 5 3030
* 17 7345
* 3032 127
= 1 7347
* 3032 1
* 17 3032
* 112 7350
= 7349 7351
= 1 127
imp 1070 1349
imp 1118 2603
imp 7355 89
imp 7356 89
imp 1080 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 1077 7371
imp 7372 89
imp 7354 7373
imp 7374 89
imp 6925 4721
imp 7376 89
imp 7377 89
imp 1608 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
= 4781 978
imp 7387 89
all 7388
imp 7389 89
imp 7390 191
= 4272 1079
imp 7392 89
all 7393
imp 7394 89
= 4322 1090
imp 4359 1315
imp 7397 89
imp 7398 89
imp 6975 7399
imp 7400 89
imp 7401 89
imp 7396 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7395 7416
imp 7417 89
imp 7391 7418
imp 7419 89
= 377 59
imp 7421 89
imp 7420 7422
imp 7423 89
imp 7424 89
imp 2539 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
= 3300 1232
imp 7434 89
all 7435
imp 7436 89
+ 1237 377
= 17 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7437 7443
imp 7444 89
imp 7445 89
imp 1229 7446
imp 7447 89
imp 7448 89
imp 372 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
= 127 648
imp 6855 7458
imp 7457 7459
imp 7433 7460
+ 1557 1
= 7462 1079
imp 7463 89
all 7464
imp 7465 89
imp 7466 191
= 4423 1222
imp 7468 89
all 7469
imp 7470 89
= 4428 1119
v n19
= 169 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 459
all 7478
all 7479
* 4654 5
s 7481
= 1089 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 240
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7495 89
imp 7480 7496
imp 7497 89
imp 7498 89
imp 372 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 4465 1315
imp 7508 89
imp 7509 89
imp 7507 7510
imp 7511 89
imp 7512 89
imp 7472 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7471 7527
imp 7528 89
imp 7467 7529
imp 7530 89
= 541 59
imp 7532 89
imp 7531 7533
imp 7534 89
imp 7535 89
imp 1155 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 6925 4720
imp 1608 7545
imp 7544 7546
all 7547
+ 1128 1
= 7549 1222
imp 7550 89
all 7551
imp 7552 89
imp 7553 191
+ 1222 1
= 7555 1127
imp 7556 89
all 7557
imp 7558 89
+ 1119 112
= 7560 1081
v n20
= 169 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 459
all 7567
all 7568
* 4788 5
s 7570
= 1089 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 240
= 17 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 7584 89
imp 7569 7585
imp 7586 89
imp 7587 89
imp 372 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
= 239 7482
imp 7597 89
all 7598
imp 7599 89
+ 7487 127
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7600 7606
imp 7607 89
imp 7608 89
imp 7480 7609
imp 7610 89
imp 7611 89
imp 372 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 1315
imp 7621 89
imp 7622 89
imp 7596 7623
imp 7624 89
imp 7625 89
imp 7561 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7559 7640
imp 7641 89
imp 7554 7642
imp 7643 89
imp 7644 1503
imp 7645 89
imp 7646 89
imp 2447 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7420 1633
imp 2539 7656
imp 7655 7657
all 7658
all 7659
+ 1091 1
= 7661 377
imp 7662 89
all 7663
imp 7664 89
imp 7665 191
= 1073 1090
imp 7667 89
all 7668
imp 7669 89
= 1078 3812
v n21
= 169 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 459
all 7677
all 7678
s 7473
* 7680 5
s 7681
= 1089 7682
imp 7683 89
all 7684
imp 7685 89
* 1 7682
+ 7687 240
= 17 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7686 7693
imp 7694 89
imp 7695 89
imp 7679 7696
imp 7697 89
imp 7698 89
imp 372 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 1480
imp 7708 89
imp 7709 89
imp 7671 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7670 7724
imp 7725 89
imp 7666 7726
imp 7727 89
imp 7728 1503
imp 7729 89
imp 7730 89
imp 1292 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 7462 127
imp 7740 89
all 7741
imp 7742 89
imp 7743 191
= 128 1222
imp 7745 89
all 7746
imp 7747 89
= 1548 1119
imp 7507 1611
imp 7750 89
imp 7751 89
imp 7749 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7748 7766
imp 7767 89
imp 7744 7768
imp 7769 89
imp 7770 1633
imp 1538 7771
imp 7739 7772
all 7773
all 7774
all 7775
spec 1640 377 3651
spec 7776 240 7777
spec 7660 112 7778
spec 7548 17 7779
spec 7461 5 7780
mp 7386 7781 3651
mp 1827 7782 3651
mp 7375 7783 3651
refl 112
law 7785
subst 7353 112 69 7784 7786
* 3032 704
= 7788 1
* 5 4081
+ 5013 7790
= 1 7351
= 7351 1
+ 5 378
* 17 7794
* 17 541
+ 17 7796
* 112 7797
= 7798 1
* 17 378
+ 69 7800
* 112 7796
+ 704 7802
= 7803 1
+ 5013 7800
* 17 112
+ 7806 7802
+ 7806 1
= 7807 7808
= 7802 1
* 5013 377
* 7806 1
* 17 648
= 7812 7813
* 148 1
* 112 59
= 7815 7816
all 7817
spec 86 5 3651
spec 7818 17 7819
spec 7814 377 7820
* 69 377
* 704 541
* 1 541
= 7823 7824
= 648 2914
spec 66 17 3651
spec 7826 5 7827
refl 7822
law 7829
subst 7825 69 5013 7828 7830
= 1 7823
* 704 1
* 112 70
= 7833 7834
* 127 5
* 7836 1
* 127 59
= 7837 7838
all 7839
spec 86 17 3651
spec 7840 5 7841
spec 7835 377 7842
subst 7832 7822 7800 7843 7830
subst 7810 7822 7811 7831 7844
subst 7810 7811 7790 7821 7845
refl 7805
law 7847
subst 7809 7800 7790 7846 7848
+ 1 7802
= 7803 7850
refl 7801
law 7852
subst 7851 69 5013 7828 7853
subst 7804 7805 7791 7849 7854
* 112 25
+ 704 648
= 7856 7857
* 127 8
* 127 1
+ 7836 7860
= 7859 7861
all 7862
spec 74 17 3651
spec 7863 5 7864
spec 7858 378 7865
subst 7799 7801 7791 7855 7866
= 7351 648
= 7350 1
+ 51 377
* 5 7870
+ 51 541
* 17 7872
= 7873 1
* 5 51
+ 7875 378
* 17 51
+ 7877 7796
+ 1 7796
= 7878 7879
spec 53 5 3651
refl 7876
law 7882
subst 7880 7875 5 7881 7883
* 17 476
+ 7877 70
= 7885 7886
* 112 8
+ 148 648
= 7888 7889
all 7890
spec 74 5 3651
spec 7891 51 7892
spec 7887 377 7893
subst 7874 7876 7794 7884 7894
= 7350 70
+ 1 541
= 2417 7897
spec 15 377 3651
spec 7898 51 7899
refl 7345
law 7901
subst 7896 3030 7870 7900 7902
subst 7869 7871 7794 7895 7903
refl 7346
law 7905
subst 7868 7345 7794 7904 7906
subst 7793 7795 7791 7867 7907
subst 7792 7346 7791 7908 7906
* 7870 5013
* 7872 7806
= 7911 1
* 51 5013
* 377 5013
+ 7913 7914
* 51 7806
* 541 7806
+ 7916 7917
= 7918 1
+ 5013 7914
+ 7806 7917
= 7921 7808
= 7917 1
* 5 3928
* 17 3938
= 7925 70
* 541 1
= 7927 7824
spec 66 377 3651
spec 7928 17 7929
refl 7924
law 7931
subst 7926 3928 4081 7930 7932
* 378 17
* 7796 1
* 17 7927
= 7935 7936
spec 7818 377 7819
spec 7937 17 7938
* 377 5
* 7940 17
* 541 17
* 7942 112
= 7943 2914
spec 7928 5 7929
refl 7941
law 7946
subst 7944 7940 378 7945 7947
= 1 7943
* 7942 1
* 541 70
= 7950 7951
* 945 5
* 7953 1
* 945 59
= 7954 7955
all 7956
spec 86 377 3651
spec 7957 5 7958
spec 7952 17 7959
subst 7949 7941 7914 7960 7947
subst 7923 7941 7934 7948 7961
subst 7923 7934 7924 7939 7962
subst 7923 7924 7790 7933 7963
refl 7920
law 7965
subst 7922 7914 7790 7964 7966
+ 1 7917
= 7918 7968
spec 56 5013 3651
refl 7915
law 7971
subst 7969 7913 5013 7970 7972
subst 7919 7920 7791 7967 7973
* 7872 1
+ 55 7927
= 7975 7976
spec 5024 377 5025
spec 7977 5013 7978
subst 7912 7915 7791 7974 7979
* 7870 69
* 7872 704
= 7982 7975
refl 7981
law 7984
subst 7983 69 5013 7828 7985
* 1 704
= 7788 7987
* 3030 69
refl 7989
law 7990
subst 7988 3030 7870 7900 7991
subst 7789 7981 7910 7986 7992
subst 7789 7910 7791 7980 7993
subst 7789 7791 7346 7909 7994
subst 7352 69 112 7787 7995
refl 7332
law 7997
subst 7348 7332 7346 7996 7998
= 7343 648
= 7342 1
* 1 3179
= 7345 1
* 3030 5
* 3032 17
= 8005 1
= 1 7350
subst 8007 7345 7794 7904 7902
* 7870 5
* 7872 17
= 8010 1
+ 358 7940
+ 5012 7942
= 8013 1
+ 5 7940
+ 17 7942
= 8016 25
refl 8015
law 8018
subst 8017 7940 378 7945 8019
+ 1 7942
= 8013 8021
refl 8012
law 8023
subst 8022 358 5 5017 8024
subst 8014 8015 7794 8020 8025
spec 7977 5 7978
subst 8011 8012 7794 8026 8027
= 8005 4990
refl 8004
law 8030
subst 8029 3030 7870 7900 8031
subst 8006 8009 7794 8028 8032
subst 8006 7794 7345 8008 8033
= 1 8005
imp 6804 2316
imp 2447 2324
imp 8037 89
imp 8038 89
imp 6834 8039
imp 8040 89
imp 8041 89
imp 6810 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 6809 8056
imp 8057 89
imp 8036 8058
imp 8059 89
= 7271 3032
imp 8061 89
all 8062
imp 8063 89
imp 8064 191
= 5248 3190
imp 8066 89
all 8067
imp 8068 89
= 5253 3071
imp 7305 5293
imp 8071 89
imp 8072 89
imp 8070 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8069 8087
imp 8088 89
imp 8065 8089
imp 8090 89
* 1 3030
= 8005 8092
imp 8091 8093
imp 8060 8094
imp 6874 1349
imp 6904 3849
imp 8097 89
imp 8098 89
imp 6880 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 6879 8113
imp 8114 89
imp 8096 8115
imp 8116 89
+ 3080 1
= 8118 3190
imp 8119 89
all 8120
imp 8121 89
imp 8122 191
= 5406 3079
imp 8124 89
all 8125
imp 8126 89
= 5411 3034
+ 4324 51
= 169 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 459
all 8134
all 8135
s 5255
* 8137 5
s 8138
= 1089 8139
imp 8140 89
all 8141
imp 8142 89
* 1 8139
+ 8144 240
= 17 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
imp 8152 89
imp 8136 8153
imp 8154 89
imp 8155 89
imp 372 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 5475
imp 8165 89
imp 8166 89
imp 8128 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8127 8181
imp 8182 89
imp 8123 8183
imp 8184 89
* 3190 5
* 1 3032
= 8186 8187
imp 8185 8188
imp 8117 8189
all 8190
= 4781 112
imp 8192 89
all 8193
imp 8194 89
imp 8195 1349
= 113 1079
imp 8197 89
all 8198
imp 8199 89
= 1355 1090
imp 6975 1424
imp 8202 89
imp 8203 89
imp 8201 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8200 8218
imp 8219 89
imp 8196 8220
imp 8221 89
+ 3043 1
= 8223 3019
imp 8224 89
all 8225
imp 8226 89
imp 8227 191
= 3025 3042
imp 8229 89
all 8230
imp 8231 89
= 3031 3229
+ 4430 51
= 169 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 459
all 8239
all 8240
s 5437
* 8242 5
s 8243
= 1089 8244
imp 8245 89
all 8246
imp 8247 89
* 1 8244
+ 8249 240
= 17 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8248 8255
imp 8256 89
imp 8257 89
imp 8241 8258
imp 8259 89
imp 8260 89
imp 372 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 3110
imp 8270 89
imp 8271 89
imp 8233 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8232 8286
imp 8287 89
imp 8228 8288
imp 8289 89
* 3079 5
= 8291 3134
imp 8290 8292
imp 8222 8293
all 8294
all 8295
spec 3140 377 3651
spec 8296 240 8297
spec 8191 5 8298
spec 8095 1 8299
mp 7375 8300 3651
mp 7268 8301 3651
subst 8035 8004 8002 8302 8031
subst 8003 8004 7345 8034 8303
* 1 240
+ 1 8305
= 1 7345
+ 51 240
* 1 8308
= 7871 1
+ 52 8305
+ 1 378
= 7876 8312
spec 53 1 3651
refl 8311
law 8315
subst 8313 52 1 8314 8316
* 5 476
+ 7875 59
= 8318 8319
spec 74 1 3651
spec 73 51 8321
spec 8320 240 8322
subst 8310 8311 8306 8317 8323
= 7345 59
+ 1 377
= 1073 8326
spec 15 240 3651
spec 8327 51 8328
refl 8002
law 8330
subst 8325 3179 8308 8329 8331
subst 8003 8309 8306 8324 8332
subst 8307 8002 8306 8333 8331
= 7342 59
= 505 1
= 1 3030
= 3030 1
s 2695
s 3613
= 8340 193
add0 240
law 8342
refl 8339
law 8344
subst 8341 2695 240 8343 8345
addS 240 0
law 8347
subst 8338 8339 241 8346 8348
refl 3179
law 8350
subst 8337 3179 241 8349 8351
subst 8336 3179 8308 8329 8352
refl 7340
law 8354
subst 8335 241 8308 8353 8355
subst 8001 8309 8306 8324 8356
subst 8001 8306 8002 8334 8357
subst 8001 8002 7345 8304 8358
refl 7341
law 8360
subst 8000 7340 7345 8359 8361
subst 7344 7346 7332 7999 8362
* 17 240
* 1 8364
+ 4990 8365
= 1 7343
* 17 8306
* 112 7794
= 8369 1
* 17 8305
+ 70 8371
* 112 378
+ 148 8373
= 8374 1
+ 4990 8371
+ 2977 8373
+ 2977 1
= 8377 8378
= 8373 1
* 4990 240
* 2977 1
* 5 648
= 8382 8383
spec 86 1 3651
spec 85 17 8385
spec 8384 240 8386
* 70 240
* 148 377
= 8389 3968
spec 7826 1 7827
refl 8388
law 8392
subst 8390 70 4990 8391 8393
= 1 8389
spec 7840 1 7841
spec 7817 240 8396
subst 8395 8388 8371 8397 8393
subst 8380 8388 8381 8394 8398
subst 8380 8381 8365 8387 8399
refl 8376
law 8401
subst 8379 8371 8365 8400 8402
+ 1 8373
= 8374 8404
refl 8372
law 8406
subst 8405 70 4990 8391 8407
subst 8375 8376 8366 8403 8408
spec 7863 1 7864
spec 7890 8305 8410
subst 8370 8372 8366 8409 8411
subst 8000 7340 8306 8357 8361
subst 7344 8368 8366 8412 8413
subst 8367 7341 8366 8414 8361
+ 17 8364
* 8416 1
* 112 377
+ 112 8418
* 8419 5
= 8420 1
* 8364 1
+ 70 8422
* 8418 5
+ 148 8424
= 8425 1
+ 4990 8422
+ 2977 8424
= 8428 8378
= 8424 1
* 240 1
* 17 8431
* 112 7940
= 8433 648
spec 3969 1 3970
refl 8432
law 8436
subst 8434 8431 8305 8435 8437
* 8418 1
* 112 3967
= 8439 8440
spec 7840 240 7841
spec 8441 1 8442
subst 8430 8432 8371 8438 8443
subst 8430 8371 8365 8400 8444
refl 8427
law 8446
subst 8429 8422 8365 8445 8447
+ 1 8424
= 8425 8449
refl 8423
law 8451
subst 8450 70 4990 8391 8452
subst 8426 8427 8366 8448 8453
* 8419 1
+ 648 8439
= 8455 8456
+ 127 5
* 8458 1
+ 7860 59
= 8459 8460
all 8461
spec 80 17 3651
spec 8462 8364 8463
spec 8457 1 8464
subst 8421 8423 8366 8454 8465
= 7338 64
= 7337 1
* 8308 17
* 7870 112
= 8470 1
* 240 17
+ 5012 8472
* 51 112
* 377 112
+ 8474 8475
= 8476 1
+ 17 8472
+ 112 8475
= 8479 113
spec 3969 17 3970
refl 8478
law 8482
subst 8480 8472 8364 8481 8483
+ 1 8475
= 8476 8485
spec 56 17 3651
refl 8473
law 8488
subst 8486 5012 17 8487 8489
subst 8477 8478 8416 8484 8490
* 7870 1
+ 55 3967
= 8492 8493
spec 5024 240 5025
spec 8494 17 8495
subst 8471 8473 8416 8491 8496
= 7337 2914
refl 7335
law 8499
subst 8498 241 8308 8353 8500
subst 8468 8469 8416 8497 8501
refl 7336
law 8503
subst 8467 7335 8416 8502 8504
subst 7339 8417 8366 8466 8505
subst 7339 8366 7341 8415 8506
subst 7339 7341 7332 8363 8507
* 1265 240
s 8509
+ 8510 1
= 8511 5120
imp 8512 89
all 8513
imp 8514 89
+ 5125 8509
= 17 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8515 8521
imp 8522 89
imp 8523 89
imp 5117 8524
imp 8525 89
imp 8526 89
imp 372 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8185 7422
imp 8536 89
imp 8537 89
imp 5398 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
= 8223 3079
imp 8547 89
all 8548
imp 8549 89
imp 8550 191
+ 3079 1
= 8552 3042
imp 8553 89
all 8554
imp 8555 89
+ 3034 112
= 8557 3229
= 239 8139
imp 8559 89
all 8560
imp 8561 89
+ 8144 127
= 17 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
imp 8570 89
imp 8136 8571
imp 8572 89
imp 8573 89
imp 372 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 1315
imp 8583 89
imp 8584 89
imp 8269 8585
imp 8586 89
imp 8587 89
imp 8558 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8556 8602
imp 8603 89
imp 8551 8604
imp 8605 89
imp 8606 7533
imp 8607 89
imp 8608 89
imp 3264 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
* 1230 377
s 8618
+ 8619 1
= 8620 3082
imp 8621 89
all 8622
imp 8623 89
+ 3087 8618
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 89
imp 3078 8633
imp 8634 89
imp 8635 89
imp 372 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
* 7337 1
= 240 8645
imp 8091 8646
imp 8644 8647
imp 8617 8648
+ 3237 1
= 8650 3042
imp 8651 89
all 8652
imp 8653 89
imp 8654 191
+ 3042 1
= 8656 3071
imp 8657 89
all 8658
imp 8659 89
+ 3229 112
= 8661 3193
+ 7473 51
= 169 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 459
all 8668
all 8669
s 8129
* 8671 5
s 8672
= 1089 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 240
= 17 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
imp 8686 89
imp 8670 8687
imp 8688 89
imp 8689 89
imp 372 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
= 239 8244
imp 8699 89
all 8700
imp 8701 89
+ 8249 127
= 17 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 89
imp 8241 8711
imp 8712 89
imp 8713 89
imp 372 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 1315
imp 8723 89
imp 8724 89
imp 8698 8725
imp 8726 89
imp 8727 89
imp 8662 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8660 8742
imp 8743 89
imp 8655 8744
imp 8745 89
= 945 59
imp 8747 89
imp 8746 8748
imp 8749 89
imp 8750 89
imp 5207 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8185 7421
imp 5398 8760
imp 8759 8761
all 8762
+ 3201 1
= 8764 3071
imp 8765 89
all 8766
imp 8767 89
imp 8768 191
+ 3071 1
= 8770 3034
imp 8771 89
all 8772
imp 8773 89
+ 3193 112
= 8775 5255
+ 7562 51
= 169 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 459
all 8782
all 8783
s 8234
* 8785 5
s 8786
= 1089 8787
imp 8788 89
all 8789
imp 8790 89
* 1 8787
+ 8792 240
= 17 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8791 8798
imp 8799 89
imp 8800 89
imp 8784 8801
imp 8802 89
imp 8803 89
imp 372 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
= 239 8673
imp 8813 89
all 8814
imp 8815 89
+ 8678 127
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 8670 8825
imp 8826 89
imp 8827 89
imp 372 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 1315
imp 8837 89
imp 8838 89
imp 8812 8839
imp 8840 89
imp 8841 89
imp 8776 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8774 8856
imp 8857 89
imp 8769 8858
imp 8859 89
imp 8860 1503
imp 8861 89
imp 8862 89
imp 5290 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8606 1633
imp 3264 8872
imp 8871 8873
all 8874
all 8875
+ 5263 1
= 8877 377
imp 8878 89
all 8879
imp 8880 89
imp 8881 191
= 1073 3229
imp 8883 89
all 8884
imp 8885 89
= 1078 5437
+ 7672 51
= 169 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 459
all 8893
all 8894
s 8663
* 8896 5
s 8897
= 1089 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 240
= 17 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
imp 8911 89
imp 8895 8912
imp 8913 89
imp 8914 89
imp 372 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 1480
imp 8924 89
imp 8925 89
imp 8887 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8886 8940
imp 8941 89
imp 8882 8942
imp 8943 89
imp 8944 1503
imp 8945 89
imp 8946 89
imp 1292 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
= 8650 127
imp 8956 89
all 8957
imp 8958 89
imp 8959 191
= 128 3071
imp 8961 89
all 8962
imp 8963 89
= 1548 3193
imp 8698 1611
imp 8966 89
imp 8967 89
imp 8965 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8964 8982
imp 8983 89
imp 8960 8984
imp 8985 89
imp 8986 1633
imp 1538 8987
imp 8955 8988
all 8989
all 8990
all 8991
spec 1640 3030 3651
spec 8992 3179 8993
spec 8876 127 8994
spec 8763 7335 8995
spec 8649 1 8996
mp 8546 8997 3651
imp 843 459
all 8999
all 9000
s 3007
= 8620 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 8618
= 17 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
imp 9015 89
imp 9001 9016
imp 9017 89
imp 9018 89
imp 372 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
subst 8337 3179 8308 8329 8351
subst 8336 8308 3179 9028 8353
= 401 1232
imp 9030 89
all 9031
imp 9032 89
+ 1237 112
= 17 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
imp 9041 89
imp 1229 9042
imp 9043 89
imp 9044 89
imp 372 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
* 1230 112
s 9054
+ 9055 1
= 9056 2111
imp 9057 89
all 9058
imp 9059 89
+ 2116 9054
= 17 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9060 9066
imp 9067 89
imp 9068 89
imp 2108 9069
imp 9070 89
imp 9071 89
imp 372 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9053 9080
spec 1056 240 3651
spec 9081 17 9082
mp 1827 9083 3651
subst 9027 241 3179 9029 9084
mp 8535 8998 9085
mp 7268 9086 3651
subst 7334 7336 7332 8508 9087
mp 7333 3651 9088
intro 9089
gen 9090
mp 7270 7331 9091
intro 9092
dne 9093
mp 7212 3651 9094
intro 9095
gen 9096
mp 7174 7210 9097
intro 9098
dne 9099
mp 7172 3651 9100
intro 9101
gen 9102
mp 7169 7170 9103
intro 9104
dne 9105
intro 9106
intro 9107
gen 9108
gen 9109
gen 9110
gen 9111
mp 3374 7167 9112
intro 9113
* 3016 17
= 9115 1
* 238 17
= 9117 1
* 5 261
= 9119 1
+ 1 4990
* 5 3019
= 1 9122
= 9122 1
* 1 6694
* 5 5689
= 9126 1
+ 52 4990
+ 7875 2977
+ 1 2977
= 9129 9130
refl 9128
law 9132
subst 9131 52 1 8314 9133
spec 8320 17 8322
subst 9127 9128 9121 9134 9135
= 9122 59
refl 3134
law 9138
subst 9137 3133 6694 6718 9139
subst 9124 9125 9121 9136 9140
subst 9123 3134 9121 9141 9139
= 9119 59
refl 3008
law 9144
subst 9143 168 6694 6735 9145
subst 9120 9125 9121 9136 9146
subst 9120 9121 3134 9142 9147
imp 1542 2316
imp 1584 2327
imp 9150 89
imp 9151 89
imp 1549 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 1547 9166
imp 9167 89
imp 9149 9168
imp 9169 89
imp 1987 191
imp 2024 1960
imp 9172 89
imp 9173 89
imp 1989 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 245 9188
imp 9189 89
imp 9171 9190
imp 9191 89
* 1 261
= 9117 9193
imp 9192 9194
imp 9170 9195
imp 3304 1349
imp 3334 2542
imp 9198 89
imp 9199 89
imp 3310 9200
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
imp 3309 9214
imp 9215 89
imp 9197 9216
imp 9217 89
s 505
+ 9219 1
= 9220 241
imp 9221 89
all 9222
imp 9223 89
imp 9224 191
= 1089 505
imp 9226 89
all 9227
imp 9228 89
= 6290 1230
= 1089 3468
imp 9231 89
all 9232
imp 9233 89
+ 3473 240
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
imp 9242 89
imp 3465 9243
imp 9244 89
imp 9245 89
imp 372 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 6330
imp 9255 89
imp 9256 89
imp 9230 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9229 9271
imp 9272 89
imp 9225 9273
imp 9274 89
* 1 238
= 549 9276
imp 9275 9277
imp 9218 9278
all 9279
imp 5892 1349
= 113 541
imp 9282 89
all 9283
imp 9284 89
= 1355 1079
imp 1118 1424
imp 9287 89
imp 9288 89
imp 9286 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9285 9303
imp 9304 89
imp 9281 9305
imp 9306 89
+ 3402 1
= 9308 261
imp 9309 89
all 9310
imp 9311 89
imp 9312 191
= 2100 1364
= 1089 5793
imp 9315 89
all 9316
imp 9317 89
+ 5798 240
= 17 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9318 9324
imp 9325 89
imp 9326 89
imp 5790 9327
imp 9328 89
imp 9329 89
imp 372 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 2139
imp 9339 89
imp 9340 89
imp 9314 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 5887 9355
imp 9356 89
imp 9313 9357
imp 9358 89
= 1163 3008
imp 9359 9360
imp 9307 9361
all 9362
all 9363
spec 3014 112 3651
spec 9364 17 9365
spec 9280 5 9366
spec 9196 1 9367
mp 1445 9368 3651
= 1983 5
imp 9370 89
all 9371
imp 9372 89
imp 9373 1349
= 8 241
imp 9375 89
all 9376
imp 9377 89
= 1802 1265
imp 1851 1421
imp 9380 89
imp 9381 89
imp 2024 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9378 9399
imp 9400 89
imp 9374 9401
imp 9402 89
= 1 261
refl 168
law 9405
subst 9404 168 6694 6735 9406
subst 6720 6694 168 9407 6718
= 7 3016
imp 9409 89
all 9410
imp 9411 89
imp 9412 1349
+ 3016 1
= 9414 5
imp 9415 89
all 9416
imp 9417 89
+ 3032 112
= 9419 127
imp 5398 1421
imp 9421 89
imp 9422 89
imp 1695 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9418 9440
imp 9441 89
imp 9413 9442
imp 9443 89
= 1 238
refl 261
law 9446
subst 9445 261 5689 5712 9447
subst 5698 5689 261 9448 5694
subst 9444 3019 261 9449 3651
subst 9403 3133 168 9408 9450
mp 3006 9369 9451
subst 9118 3008 3134 9148 9452
+ 5 2977
= 1 9117
* 5689 5
* 6073 17
= 9457 1
+ 358 148
+ 5012 146
= 9460 1
+ 5 148
+ 17 146
= 9463 25
* 1 127
= 7860 9465
spec 66 112 3651
spec 9466 5 9467
refl 9462
law 9469
subst 9464 148 2977 9468 9470
+ 1 146
= 9460 9472
refl 9459
law 9474
subst 9473 358 5 5017 9475
subst 9461 9462 9454 9471 9476
* 6073 1
+ 55 7860
= 9478 9479
spec 5024 112 5025
spec 9480 5 9481
subst 9458 9459 9454 9477 9482
= 9117 4990
refl 3007
law 9485
subst 9484 261 5689 5712 9486
subst 9118 9456 9454 9483 9487
subst 9455 3007 9454 9488 9486
= 9115 4990
refl 3132
law 9491
subst 9490 3019 5689 5694 9492
subst 9116 9456 9454 9483 9493
subst 9116 9454 3007 9489 9494
subst 9116 3007 3134 9453 9495
intro 9496
intro 9497
gen 9498
gen 9499
gen 9500
gen 9501
mp 3141 9114 9502
intro 9503
imp 1348 89
imp 7055 89
imp 9506 7060
spec 618 112 3651
spec 9507 17 9508
mp 9505 9509 3651
= 9117 9119
= 401 1267
imp 9512 89
all 9513
imp 9514 89
+ 1272 112
= 17 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 9523 89
imp 1264 9524
imp 9525 89
imp 9526 89
imp 372 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
spec 1060 127 3651
* 241 112
* 17 238
= 9539 9540
* 505 127
* 112 241
= 9542 9543
* 1065 240
* 127 505
= 9545 9546
= 69 193
imp 9548 89
all 9549
= 59 0
imp 9551 89
spec 198 59 3651
= 0 59
= 0 1
imp 9555 89
imp 639 9556
spec 189 0 3651
spec 9557 59 9558
= 476 148
imp 9560 89
all 9561
imp 9562 89
imp 639 9563
imp 825 9564
spec 646 5 3651
spec 9565 1 9566
= 401 1366
imp 9568 89
all 9569
imp 9570 89
+ 1371 112
= 17 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
imp 1363 9580
imp 9581 89
imp 9582 89
imp 372 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 639
spec 1063 377 3651
spec 9592 5 9593
mp 1415 9594 3651
mp 635 9567 9595
= 401 1670
imp 9597 89
all 9598
imp 9599 89
+ 1675 112
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 89
imp 1668 9609
imp 9610 89
imp 9611 89
imp 372 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 639
spec 1063 112 3651
spec 9621 1 9622
mp 1189 9623 3651
mp 639 9596 9624
mp 643 9559 9625
= 1 69
refl 59
law 9628
subst 9627 59 0 3651 9629
mp 9554 9626 9630
intro 9631
mp 9552 9553 9632
* 1265 377
* 240 1065
= 9634 9635
* 9634 193
* 9635 193
= 9637 9638
* 1230 541
* 9640 193
* 377 1265
* 9642 193
= 9641 9643
= 9640 9642
imp 9644 9645
* 1364 945
* 9647 193
= 9648 221
= 9647 5
imp 9649 9650
all 9651
spec 229 9634 3651
spec 9652 9635 9653
spec 9646 1 9654
* 9640 1
* 9642 1
= 9656 9657
* 9640 704
= 9659 1
* 1265 7822
* 9635 69
* 1230 7823
= 9663 1
* 1265 112
* 1230 127
= 9666 1
* 1065 17
* 9668 5
* 9669 240
* 9665 17
* 9671 377
= 9672 1
* 5 8364
* 240 541
* 17 9675
* 5 9676
+ 9674 9677
* 9642 704
= 1 9679
= 9679 1
+ 240 9675
* 9682 5013
* 377 945
+ 377 9684
* 9685 7806
= 9686 1
* 240 5013
* 9675 5013
+ 9688 9689
* 377 7806
* 9684 7806
+ 9691 9692
= 9693 1
+ 9674 9689
* 17 8418
+ 9696 9692
+ 9696 1
= 9697 9698
= 9692 1
* 5 7796
* 240 9701
* 112 945
* 17 9703
* 377 9704
= 9705 1
* 240 7796
* 5 9707
* 377 9703
* 17 9709
= 9710 70
= 9709 1
* 8364 541
spec 8441 541 8442
* 8472 541
* 8475 945
* 1 945
= 9716 9717
refl 9715
law 9719
subst 9718 8472 8364 8481 9720
= 1 9716
* 8475 1
* 377 648
= 9723 9724
* 541 5
* 9726 1
* 541 59
= 9727 9728
all 9729
spec 86 240 3651
spec 9730 17 9731
spec 9725 541 9732
subst 9722 9715 9707 9733 9720
subst 9712 9715 9713 9721 9734
subst 9712 9713 9676 9714 9735
refl 9708
law 9737
subst 9711 9707 9676 9736 9738
* 2757 7796
* 4081 1
* 17 3967
= 9741 9742
spec 7818 240 7819
spec 9743 7796 9744
* 3957 7796
* 3928 9703
* 1 9703
= 9747 9748
refl 9746
law 9750
subst 9749 3957 2757 3971 9751
= 1 9747
* 3928 1
* 377 70
= 9754 9755
spec 9730 5 9731
spec 9756 7796 9757
subst 9753 9746 9702 9758 9751
subst 9706 9746 9740 9752 9759
subst 9706 9740 9708 9745 9760
subst 9706 9708 9677 9739 9761
* 541 5013
* 240 9763
* 945 7806
* 377 9765
= 9766 3967
= 9765 1
* 5 7942
* 945 112
* 17 9770
= 9771 70
* 945 1
= 9773 9717
spec 66 541 3651
spec 9774 17 9775
refl 9769
law 9777
subst 9772 7942 7796 9776 9778
* 2788 17
* 17 945
* 9781 1
* 17 9773
= 9782 9783
spec 7818 541 7819
spec 9784 17 9785
* 9726 17
* 4262 112
= 9788 2914
spec 9774 5 9775
refl 9787
law 9791
subst 9789 9726 2788 9790 9792
= 1 9788
* 4262 1
* 945 70
= 9795 9796
* 978 5
* 9798 1
* 978 59
= 9799 9800
all 9801
spec 86 541 3651
spec 9802 5 9803
spec 9797 17 9804
subst 9794 9787 9763 9805 9792
subst 9768 9787 9780 9793 9806
subst 9768 9780 9769 9786 9807
subst 9768 9769 9701 9779 9808
refl 9764
law 9810
subst 9767 9763 9701 9809 9811
* 9684 1
* 377 9773
= 9813 9814
spec 9730 541 9731
spec 9815 5013 9816
subst 9700 9764 9702 9812 9817
subst 9700 9702 9677 9762 9818
refl 9695
law 9820
subst 9699 9689 9677 9819 9821
+ 1 9692
= 9693 9823
= 9691 1
* 5 8472
* 17 8475
= 9827 70
refl 9826
law 9829
subst 9828 8472 8364 8481 9830
* 2757 17
spec 9743 17 9744
* 3957 17
* 3928 112
= 9835 2914
refl 9834
law 9837
subst 9836 3957 2757 3971 9838
= 1 9835
spec 9756 17 9757
subst 9840 9834 9688 9841 9838
subst 9825 9834 9832 9839 9842
subst 9825 9832 9826 9833 9843
subst 9825 9826 9674 9831 9844
refl 9690
law 9846
subst 9824 9688 9674 9845 9847
subst 9694 9695 9678 9822 9848
* 9685 1
+ 3967 9813
= 9850 9851
+ 541 5
* 9853 1
+ 7927 59
= 9854 9855
all 9856
spec 80 240 3651
spec 9857 9675 9858
spec 9852 5013 9859
subst 9687 9690 9678 9849 9860
* 9682 69
* 9685 704
= 9863 9850
refl 9862
law 9865
subst 9864 69 5013 7828 9866
= 9679 7987
= 9642 1
* 240 7872
+ 51 945
* 377 9871
= 9872 1
* 240 51
+ 9874 9675
* 377 51
+ 9876 9684
+ 1 9684
= 9877 9878
spec 53 240 3651
refl 9875
law 9881
subst 9879 9874 240 9880 9882
* 377 476
+ 9876 3967
= 9884 9885
* 541 8
+ 9726 7927
= 9887 9888
all 9889
spec 74 240 3651
spec 9890 51 9891
spec 9886 541 9892
subst 9873 9875 9682 9883 9893
= 9642 3967
= 1265 1
+ 1 945
= 3805 9897
spec 15 541 3651
spec 9898 51 9899
= 1 3190
= 3190 1
s 3655
+ 945 0
s 9904
= 9905 193
add0 541
law 9907
refl 9903
law 9909
subst 9906 3655 541 9908 9910
addS 541 0
law 9912
subst 9902 9903 1065 9911 9913
refl 3032
law 9915
subst 9901 3032 1065 9914 9916
subst 9896 3032 7872 9900 9917
refl 9635
law 9919
subst 9895 1065 7872 9918 9920
subst 9869 9870 9682 9894 9921
refl 9662
law 9923
subst 9868 9635 9682 9922 9924
subst 9681 9862 9683 9867 9925
subst 9681 9683 9678 9861 9926
subst 9680 9662 9678 9927 9924
+ 5013 9701
* 9929 240
+ 7806 9704
* 9931 377
= 9932 1
* 5013 240
* 9701 240
+ 9934 9935
* 7806 377
* 9704 377
+ 9937 9938
= 9939 1
+ 9674 9935
+ 9696 9938
= 9942 9698
= 9938 1
* 7796 240
* 5 9945
* 9703 377
* 17 9947
= 9948 70
= 9947 1
* 541 240
* 17 9951
* 945 377
* 112 9953
= 9954 648
spec 9774 240 9775
refl 9952
law 9957
subst 9955 9951 9675 9956 9958
* 9703 1
* 112 9773
= 9960 9961
spec 7840 541 7841
spec 9962 240 9963
subst 9950 9952 9676 9959 9964
refl 9946
law 9966
subst 9949 9945 9676 9965 9967
* 9704 1
* 17 9960
= 9969 9970
spec 7818 7796 7819
spec 9971 240 9972
subst 9944 9946 9677 9968 9973
refl 9941
law 9975
subst 9943 9935 9677 9974 9976
+ 1 9938
= 9939 9978
spec 7814 240 7820
refl 9936
law 9981
subst 9979 9934 9674 9980 9982
subst 9940 9941 9678 9977 9983
* 9931 1
+ 7812 9969
= 9985 9986
* 112 127
+ 9988 5
* 9989 1
* 9988 1
+ 9991 59
= 9990 9992
all 9993
spec 80 5013 3651
spec 9994 9701 9995
spec 9987 240 9996
subst 9933 9936 9678 9984 9997
= 9672 3968
= 9671 1
* 7797 5
+ 112 9703
* 10002 17
= 10003 1
* 7796 5
+ 69 10005
* 9703 17
+ 704 10007
= 10008 1
+ 5013 10005
+ 7806 10007
= 10011 7808
= 10007 1
* 17 2788
* 112 9781
= 10015 1
* 5013 541
spec 7814 541 7820
* 69 541
* 704 945
= 10020 9717
refl 10019
law 10022
subst 10021 69 5013 7828 10023
= 1 10020
spec 7835 541 7842
subst 10025 10019 10014 10026 10023
subst 10016 10019 10017 10024 10027
subst 10016 10017 9701 10018 10028
* 17 9726
* 112 4262
= 10031 648
refl 10030
law 10033
subst 10032 9726 2788 9790 10034
spec 9962 5 9963
subst 10013 10030 10014 10035 10036
subst 10013 10014 9701 10029 10037
refl 10010
law 10039
subst 10012 10005 9701 10038 10040
+ 1 10007
= 10008 10042
refl 10006
law 10044
subst 10043 69 5013 7828 10045
subst 10009 10010 9929 10041 10046
* 10002 1
+ 648 9960
= 10048 10049
spec 8462 7796 8463
spec 10050 5 10051
subst 10004 10006 9929 10047 10052
= 9671 4990
= 9665 1
* 9871 112
= 10056 1
+ 8474 9770
= 10058 1
+ 112 9770
= 10060 113
refl 8016
law 10062
subst 10061 7942 7796 9776 10063
+ 1 9770
= 10058 10065
refl 8013
law 10067
subst 10066 5012 17 8487 10068
subst 10059 8016 7797 10064 10069
* 9871 1
+ 55 9773
= 10071 10072
spec 5024 541 5025
spec 10073 17 10074
subst 10057 8013 7797 10070 10075
= 9665 2914
refl 9668
law 10078
subst 10077 1065 7872 9918 10079
subst 10055 8010 7797 10076 10080
refl 9669
law 10082
subst 10054 9668 7797 10081 10083
subst 10000 10001 9929 10053 10084
refl 9670
law 10086
subst 9999 9669 9929 10085 10087
subst 9673 9930 9678 9998 10088
subst 9673 9678 9662 9928 10089
= 1 9672
* 1364 240
s 10092
+ 10093 1
= 10094 1932
imp 10095 89
all 10096
imp 10097 89
+ 1937 10092
= 17 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
imp 10106 89
imp 1929 10107
imp 10108 89
imp 10109 89
imp 372 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
* 1557 377
s 10119
+ 10120 1
= 10121 1999
imp 10122 89
all 10123
imp 10124 89
+ 2004 10119
= 17 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
imp 10133 89
imp 1996 10134
imp 10135 89
imp 10136 89
imp 372 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
+ 1065 127
= 10146 1265
+ 2109 1
= 10148 1265
imp 10149 89
all 10150
imp 10151 89
= 240 0
imp 10152 10153
= 4544 1230
imp 10155 89
all 10156
imp 10157 89
= 4549 1128
= 1089 4664
imp 10160 89
all 10161
imp 10162 89
+ 4669 240
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
imp 4661 10172
imp 10173 89
imp 10174 89
imp 372 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
* 59 978
= 10184 17
imp 10185 89
imp 1189 10186
imp 10187 89
imp 10188 89
imp 4585 10189
imp 10190 89
imp 10191 89
imp 10183 10192
imp 10193 89
imp 10194 89
imp 10159 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10158 10209
imp 10210 89
imp 10154 10211
imp 10212 89
+ 1930 1
= 10214 1230
imp 10215 89
all 10216
imp 10217 89
= 377 0
imp 10218 10219
= 4647 1364
imp 10221 89
all 10222
imp 10223 89
= 4652 1091
= 1089 4798
imp 10226 89
all 10227
imp 10228 89
+ 4803 240
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10229 10235
imp 10236 89
imp 10237 89
imp 4795 10238
imp 10239 89
imp 10240 89
imp 372 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
* 59 1079
= 10250 17
imp 10251 89
imp 1189 10252
imp 10253 89
imp 10254 89
imp 4689 10255
imp 10256 89
imp 10257 89
imp 10249 10258
imp 10259 89
imp 10260 89
imp 10225 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10224 10275
imp 10276 89
imp 10220 10277
imp 10278 89
+ 1265 240
= 10280 1230
* 1128 541
s 10282
+ 10283 1
= 10284 3468
imp 10285 89
all 10286
imp 10287 89
+ 3473 10282
= 17 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10288 10294
imp 10295 89
imp 10296 89
imp 3465 10297
imp 10298 89
imp 10299 89
imp 372 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
* 9665 1
* 10309 377
= 10310 9666
imp 9535 10311
imp 10145 10312
imp 10308 10313
imp 10281 10314
imp 10279 10315
+ 1997 1
= 10317 1364
imp 10318 89
all 10319
imp 10320 89
= 541 0
imp 10321 10322
= 4781 1557
imp 10324 89
all 10325
imp 10326 89
= 4786 3458
= 169 7680
imp 10329 89
all 10330
imp 10331 89
imp 10332 459
all 10333
all 10334
s 4654
* 10336 5
s 10337
= 1089 10338
imp 10339 89
all 10340
imp 10341 89
* 1 10338
+ 10343 240
= 17 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10342 10349
imp 10350 89
imp 10351 89
imp 10335 10352
imp 10353 89
imp 10354 89
imp 372 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
* 59 1222
= 10364 17
imp 10365 89
imp 1189 10366
imp 10367 89
imp 10368 89
imp 4823 10369
imp 10370 89
imp 10371 89
imp 10363 10372
imp 10373 89
imp 10374 89
imp 10328 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10327 10389
imp 10390 89
imp 10323 10391
imp 10392 89
+ 1230 377
= 10394 1364
* 1091 945
s 10396
+ 10397 1
= 10398 5793
imp 10399 89
all 10400
imp 10401 89
+ 5798 10396
= 17 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
imp 10410 89
imp 5790 10411
imp 10412 89
imp 10413 89
imp 372 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
* 59 541
= 10423 10092
imp 9053 10424
imp 3493 10425
imp 10422 10426
imp 10395 10427
imp 10393 10428
all 10429
+ 3466 1
= 10431 1557
imp 10432 89
all 10433
imp 10434 89
= 945 0
imp 10435 10436
= 7462 1128
imp 10438 89
all 10439
imp 10440 89
+ 3458 112
= 10442 4332
s 7562
= 169 10444
imp 10445 89
all 10446
imp 10447 89
imp 10448 459
all 10449
all 10450
s 4788
* 10452 5
s 10453
= 1089 10454
imp 10455 89
all 10456
imp 10457 89
* 1 10454
+ 10459 240
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10458 10465
imp 10466 89
imp 10467 89
imp 10451 10468
imp 10469 89
imp 10470 89
imp 372 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
= 239 10338
imp 10480 89
all 10481
imp 10482 89
+ 10343 127
= 17 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
imp 10491 89
imp 10335 10492
imp 10493 89
imp 10494 89
imp 372 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
* 59 1127
= 10504 17
imp 10505 89
imp 1189 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 89
imp 10479 10512
imp 10513 89
imp 10514 89
imp 10443 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10441 10529
imp 10530 89
imp 10437 10531
imp 10532 89
+ 1364 541
= 10534 1557
= 1089 4560
imp 10536 89
all 10537
imp 10538 89
+ 4565 240
= 17 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10539 10545
imp 10546 89
imp 10547 89
imp 4557 10548
imp 10549 89
imp 10550 89
imp 372 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 9591 1191
imp 5818 10560
imp 10559 10561
imp 10535 10562
imp 10533 10563
all 10564
all 10565
+ 5791 1
= 10567 1128
imp 10568 89
all 10569
imp 10570 89
= 978 0
imp 10571 10572
= 7549 1091
imp 10574 89
all 10575
imp 10576 89
+ 4332 112
= 10578 4438
s 7672
= 169 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 459
all 10585
all 10586
s 7680
* 10588 5
s 10589
= 1089 10590
imp 10591 89
all 10592
imp 10593 89
* 1 10590
+ 10595 240
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10594 10601
imp 10602 89
imp 10603 89
imp 10587 10604
imp 10605 89
imp 10606 89
imp 372 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
= 239 10454
imp 10616 89
all 10617
imp 10618 89
+ 10459 127
= 17 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
imp 10627 89
imp 10451 10628
imp 10629 89
imp 10630 89
imp 372 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
* 59 1090
= 10640 17
imp 10641 89
imp 1189 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 10615 10648
imp 10649 89
imp 10650 89
imp 10579 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10577 10665
imp 10666 89
imp 10573 10667
imp 10668 89
imp 1189 10185
imp 4585 10670
imp 10183 10671
imp 10159 10672
imp 10669 10673
all 10674
all 10675
all 10676
+ 4558 1
= 10678 1091
imp 10679 89
all 10680
imp 10681 89
imp 10682 1071
= 7661 3458
imp 10684 89
all 10685
imp 10686 89
+ 4438 112
= 10688 4654
v n22
s 10690
= 169 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 459
all 10696
all 10697
s 10444
* 10699 5
s 10700
= 1089 10701
imp 10702 89
all 10703
imp 10704 89
* 1 10701
+ 10706 240
= 17 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10705 10712
imp 10713 89
imp 10714 89
imp 10698 10715
imp 10716 89
imp 10717 89
imp 372 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
= 239 10590
imp 10727 89
all 10728
imp 10729 89
+ 10595 127
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10730 10736
imp 10737 89
imp 10738 89
imp 10587 10739
imp 10740 89
imp 10741 89
imp 372 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 1195
imp 10751 89
imp 10752 89
imp 10726 10753
imp 10754 89
imp 10755 89
imp 10689 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10687 10770
imp 10771 89
imp 10683 10772
imp 10773 89
imp 4689 1295
imp 10249 10775
imp 10225 10776
imp 10774 10777
all 10778
all 10779
all 10780
all 10781
+ 4662 1
= 10783 377
imp 10784 89
all 10785
imp 10786 89
imp 10787 1071
= 1073 4332
imp 10789 89
all 10790
imp 10791 89
= 1078 4788
v n23
s 10794
= 169 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 459
all 10800
all 10801
s 10580
* 10803 5
s 10804
= 1089 10805
imp 10806 89
all 10807
imp 10808 89
* 1 10805
+ 10810 240
= 17 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10809 10816
imp 10817 89
imp 10818 89
imp 10802 10819
imp 10820 89
imp 10821 89
imp 372 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 1198
imp 10831 89
imp 10832 89
imp 10793 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10792 10847
imp 10848 89
imp 10788 10849
imp 10850 89
= 1220 3458
imp 10363 1296
imp 10852 10853
imp 10851 10854
all 10855
all 10856
all 10857
all 10858
all 10859
spec 1305 1265 3651
spec 10860 1065 10861
spec 10782 240 10862
spec 10677 127 10863
spec 10566 9665 10864
spec 10430 9668 10865
spec 10316 5 10866
mp 10213 10867 3651
= 10280 1
+ 541 127
s 10870
+ 945 240
s 10872
= 10873 193
refl 10871
law 10875
subst 10874 10870 945 3651 10876
+ 127 541
+ 51 10878
= 1 10873
= 10873 1
+ 10878 51
+ 240 945
+ 10883 51
= 10884 1
+ 127 7872
spec 6086 541 6092
+ 127 3032
+ 240 3190
= 10889 2509
refl 10888
law 10891
subst 10890 3032 7872 9900 10892
+ 10883 1
+ 240 3805
= 10894 10895
+ 377 5
+ 10897 1
= 10898 6087
all 10899
spec 23 127 3651
spec 10900 541 10901
spec 10896 51 10902
subst 10885 10888 10886 10893 10903
subst 10885 10886 10879 10887 10904
s 10878
= 1 10884
+ 10878 0
s 10908
+ 10883 0
s 10910
= 10911 193
add0 10878
law 10913
refl 10909
law 10915
subst 10912 10908 10878 10914 10916
addS 10878 0
law 10918
subst 10885 10909 10906 10917 10919
refl 10882
law 10921
subst 10907 10882 10906 10920 10922
spec 9898 127 9899
subst 10874 10870 10878 10924 10876
subst 10881 10906 10882 10923 10925
subst 10881 10882 10879 10905 10926
subst 10880 10871 10879 10927 10876
+ 7872 127
+ 9871 240
= 10930 1
+ 51 10870
+ 51 10872
= 10933 476
refl 10932
law 10935
subst 10934 10870 10878 10924 10936
+ 9871 1
+ 51 3805
= 10938 10939
+ 5004 1
+ 51 8
= 10941 10942
all 10943
spec 23 51 3651
spec 10944 541 10945
spec 10940 127 10946
subst 10931 10932 10879 10937 10947
= 10280 6077
refl 10146
law 10950
subst 10949 1065 7872 9918 10951
subst 10869 10929 10879 10948 10952
subst 10869 10879 10871 10928 10953
subst 10869 10871 1265 10877 10954
mp 10147 10868 10955
= 3300 1559
imp 10957 89
all 10958
imp 10959 89
+ 1564 377
= 17 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10960 10966
imp 10967 89
imp 10968 89
imp 1556 10969
imp 10970 89
imp 10971 89
imp 372 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
= 401 1130
imp 10981 89
all 10982
imp 10983 89
+ 1135 112
= 17 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10984 10990
imp 10991 89
imp 10992 89
imp 1126 10993
imp 10994 89
imp 10995 89
imp 372 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
* 1128 112
s 11005
+ 11006 1
= 11007 3468
imp 11008 89
all 11009
imp 11010 89
+ 3473 11005
= 17 11012
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 11011 11017
imp 11018 89
imp 11019 89
imp 3465 11020
imp 11021 89
imp 11022 89
imp 372 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11004 11031
spec 1056 945 3651
spec 11032 112 11033
mp 10980 11034 3651
mp 10145 10956 11035
= 401 1559
imp 11037 89
all 11038
imp 11039 89
+ 1564 112
= 17 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11040 11046
imp 11047 89
imp 11048 89
imp 1556 11049
imp 11050 89
imp 11051 89
imp 372 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
* 1557 112
s 11061
+ 11062 1
= 11063 1999
imp 11064 89
all 11065
imp 11066 89
+ 2004 11061
= 17 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 89
imp 1996 11076
imp 11077 89
imp 11078 89
imp 372 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11060 11087
spec 1056 541 3651
spec 11088 17 11089
mp 1391 11090 3651
mp 10118 11036 11091
mp 1851 11092 3651
subst 10091 9670 9665 11093 10087
subst 9667 9670 9662 10090 11094
* 1230 1
= 9663 11096
= 10870 945
imp 6874 10219
imp 3846 10255
imp 11100 89
imp 11101 89
imp 6904 11102
imp 11103 89
imp 11104 89
imp 6880 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 6879 11119
imp 11120 89
imp 11099 11121
imp 11122 89
imp 7390 10322
imp 4359 10369
imp 11125 89
imp 11126 89
imp 6975 11127
imp 11128 89
imp 11129 89
imp 7396 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 7395 11144
imp 11145 89
imp 11124 11146
imp 11147 89
= 10872 978
= 1066 1130
imp 11150 89
all 11151
imp 11152 89
+ 1135 541
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11153 11159
imp 11160 89
imp 11161 89
imp 1126 11162
imp 11163 89
imp 11164 89
imp 372 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
* 648 541
= 11174 127
imp 9535 11175
imp 10980 11176
imp 11173 11177
imp 11149 11178
imp 11148 11179
imp 7466 10436
imp 4465 10509
imp 11182 89
imp 11183 89
imp 7507 11184
imp 11185 89
imp 11186 89
imp 7472 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 7471 11201
imp 11202 89
imp 11181 11203
imp 11204 89
+ 978 377
= 11206 1079
= 4544 1093
imp 11208 89
all 11209
imp 11210 89
+ 1098 945
= 17 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11211 11217
imp 11218 89
imp 11219 89
imp 1088 11220
imp 11221 89
imp 11222 89
imp 372 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
= 1190 240
imp 9053 11232
imp 1155 11233
imp 11231 11234
imp 11207 11235
imp 11205 11236
all 11237
imp 7553 10572
imp 7620 10645
imp 11240 89
imp 11241 89
imp 7596 11242
imp 11243 89
imp 11244 89
imp 7561 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 7559 11259
imp 11260 89
imp 11239 11261
imp 11262 89
+ 1079 541
= 11264 1222
imp 9591 10185
imp 2447 11266
imp 6834 11267
imp 11265 11268
imp 11263 11269
all 11270
all 11271
= 7661 1127
imp 11273 89
all 11274
imp 11275 89
= 1079 0
imp 11276 11277
+ 1127 1
= 11279 1090
imp 11280 89
all 11281
imp 11282 89
+ 1081 112
= 11284 3812
= 239 7571
imp 11286 89
all 11287
imp 11288 89
+ 7576 127
= 17 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
imp 11297 89
imp 7569 11298
imp 11299 89
imp 11300 89
imp 372 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
* 59 1119
= 11310 17
imp 11311 89
imp 1189 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
imp 11317 89
imp 7707 11318
imp 11319 89
imp 11320 89
imp 11285 11321
imp 11322 89
imp 11323 89
all 11324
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
imp 11283 11335
imp 11336 89
imp 11278 11337
imp 11338 89
imp 1189 10251
imp 3846 11340
imp 6904 11341
imp 6880 11342
imp 11339 11343
all 11344
all 11345
all 11346
+ 3458 1
= 11348 1090
imp 11349 89
all 11350
imp 11351 89
imp 11352 1071
+ 1090 1
= 11354 1119
imp 11355 89
all 11356
imp 11357 89
+ 3812 112
= 11359 4324
= 169 10690
imp 11361 89
all 11362
imp 11363 89
imp 11364 459
all 11365
all 11366
* 10444 5
s 11368
= 1089 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 240
= 17 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
imp 11382 89
imp 11367 11383
imp 11384 89
imp 11385 89
imp 372 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
= 239 7682
imp 11395 89
all 11396
imp 11397 89
+ 7687 127
= 17 11399
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 11398 11404
imp 11405 89
imp 11406 89
imp 7679 11407
imp 11408 89
imp 11409 89
imp 372 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 1195
imp 11419 89
imp 11420 89
imp 11394 11421
imp 11422 89
imp 11423 89
imp 11360 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11358 11438
imp 11439 89
imp 11353 11440
imp 11441 89
imp 4359 1295
imp 6975 11443
imp 7396 11444
imp 11442 11445
all 11446
all 11447
all 11448
all 11449
+ 4332 1
= 11451 377
imp 11452 89
all 11453
imp 11454 89
imp 11455 1071
= 1073 1081
imp 11457 89
all 11458
imp 11459 89
= 1078 4430
= 169 10794
imp 11462 89
all 11463
imp 11464 89
imp 11465 459
all 11466
all 11467
* 10580 5
s 11469
= 1089 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 240
= 17 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
imp 11483 89
imp 11468 11484
imp 11485 89
imp 11486 89
imp 372 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 1198
imp 11496 89
imp 11497 89
imp 11461 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11460 11512
imp 11513 89
imp 11456 11514
imp 11515 89
= 1220 1119
imp 7507 1296
imp 11517 11518
imp 11516 11519
all 11520
all 11521
all 11522
all 11523
all 11524
spec 1305 945 3651
spec 11525 541 11526
spec 11450 377 11527
spec 11347 127 11528
spec 11272 112 11529
spec 11238 17 11530
spec 11180 5 11531
mp 11123 11532 3651
mp 11098 11533 3651
mp 10980 11534 3651
mp 1391 11535 3651
mp 1851 11536 3651
refl 9661
law 11538
subst 11097 7822 112 11537 11539
subst 9664 9665 9662 11095 11540
* 17 9684
* 5 11542
+ 7790 11543
= 1 9663
* 9871 7790
+ 51 978
* 112 541
* 17 11548
* 11547 11549
= 11550 1
* 51 7790
* 945 7790
+ 11552 11553
* 51 11549
* 978 11549
+ 11555 11556
= 11557 1
+ 7790 11553
+ 11549 11556
+ 11549 1
= 11560 11561
= 11556 1
* 945 4081
* 5 11564
* 978 11548
* 17 11566
= 11567 70
= 11566 1
* 17 9953
* 978 541
* 112 11571
= 11572 648
* 978 1
* 1 978
= 11574 11575
spec 66 945 3651
spec 11576 377 11577
refl 11570
law 11579
subst 11573 9953 9684 11578 11580
* 9781 377
* 112 978
* 11583 1
* 112 11574
= 11584 11585
spec 7840 945 7841
spec 11586 377 11587
* 4262 377
* 978 112
* 11590 541
= 11591 7824
spec 11576 17 11577
refl 11589
law 11594
subst 11592 4262 9781 11593 11595
= 1 11591
* 11590 1
* 978 648
= 11598 11599
* 1079 5
* 11601 1
* 1079 59
= 11602 11603
all 11604
spec 86 945 3651
spec 11605 17 11606
spec 11600 377 11607
subst 11597 11589 11564 11608 11595
subst 11569 11589 11582 11596 11609
subst 11569 11582 11570 11588 11610
subst 11569 11570 11542 11581 11611
refl 11565
law 11613
subst 11568 11564 11542 11612 11614
* 2884 4081
* 17 978
* 11617 1
* 17 11574
= 11618 11619
spec 7818 945 7819
spec 11620 4081 11621
* 7953 4081
* 4277 11548
* 1 11548
= 11624 11625
spec 11576 5 11577
refl 11623
law 11628
subst 11626 7953 2884 11627 11629
= 1 11624
* 4277 1
* 978 70
= 11632 11633
spec 11605 5 11606
spec 11634 4081 11635
subst 11631 11623 11553 11636 11629
subst 11563 11623 11616 11630 11637
subst 11563 11616 11565 11622 11638
subst 11563 11565 11543 11615 11639
refl 11559
law 11641
subst 11562 11553 11543 11640 11642
+ 1 11556
= 11557 11644
spec 56 7790 3651
refl 11554
law 11647
subst 11645 11552 7790 11646 11648
subst 11558 11559 11544 11643 11649
* 11547 1
+ 55 11574
= 11651 11652
spec 5024 945 5025
spec 11653 7790 11654
subst 11551 11554 11544 11650 11655
* 9871 7822
* 11547 7823
= 11658 11651
= 7823 1
subst 11660 7811 7790 7821 7831
refl 11657
law 11662
subst 11659 7822 7790 11661 11663
* 1 7823
= 9663 11665
= 1230 1
+ 1 978
= 4272 11668
spec 15 945 3651
spec 11669 51 11670
= 1 3079
= 3079 1
+ 978 0
s 11674
= 11675 193
add0 945
law 11677
refl 9905
law 11679
subst 11676 9904 945 11678 11680
addS 945 0
law 11682
subst 11673 9905 1265 11681 11683
refl 3190
law 11685
subst 11672 3190 1265 11684 11686
subst 11667 3190 9871 11671 11687
subst 11666 1265 9871 11688 11539
subst 9664 11657 11546 11664 11689
subst 9664 11546 11544 11656 11690
subst 11545 9661 11544 11691 11539
* 9685 5013
* 541 978
+ 541 11694
* 11695 7806
= 11696 1
* 9684 5013
+ 7914 11698
* 11694 7806
+ 7917 11700
= 11701 1
+ 7790 11698
+ 11549 11700
= 11704 11561
= 11700 1
* 5 9781
* 377 11707
* 17 11583
* 541 11709
= 11710 1
* 377 9781
* 5 11712
* 541 11583
* 17 11714
= 11715 70
= 11714 1
* 4081 945
* 11548 1
* 112 7927
= 11719 11720
spec 7840 377 7841
spec 11721 945 11722
* 3928 945
* 3938 978
= 11725 11575
refl 11724
law 11727
subst 11726 3928 4081 7930 11728
= 1 11725
* 3938 1
* 541 648
= 11731 11732
spec 7957 17 7958
spec 11733 945 11734
subst 11730 11724 11712 11735 11728
subst 11717 11724 11718 11729 11736
subst 11717 11718 11542 11723 11737
refl 11713
law 11739
subst 11716 11712 11542 11738 11740
* 378 9781
spec 7937 9781 7938
* 7940 9781
* 7942 11583
* 1 11583
= 11745 11746
refl 11744
law 11748
subst 11747 7940 378 7945 11749
= 1 11745
spec 7952 9781 7959
subst 11751 11744 11708 11752 11749
subst 11711 11744 11742 11750 11753
subst 11711 11742 11713 11743 11754
subst 11711 11713 11543 11741 11755
* 945 5013
* 377 11757
* 978 7806
* 541 11759
= 11760 7927
= 11759 1
* 5 4262
* 17 11590
= 11764 70
refl 11763
law 11766
subst 11765 4262 9781 11593 11767
* 2884 17
spec 11620 17 11621
* 7953 17
* 4277 112
= 11772 2914
refl 11771
law 11774
subst 11773 7953 2884 11627 11775
= 1 11772
spec 11634 17 11635
subst 11777 11771 11757 11778 11775
subst 11762 11771 11769 11776 11779
subst 11762 11769 11763 11770 11780
subst 11762 11763 11707 11768 11781
refl 11758
law 11783
subst 11761 11757 11707 11782 11784
* 11694 1
* 541 11574
= 11786 11787
spec 7957 945 7958
spec 11788 5013 11789
subst 11706 11758 11708 11785 11790
subst 11706 11708 11543 11756 11791
refl 11703
law 11793
subst 11705 11698 11543 11792 11794
+ 1 11700
= 11701 11796
refl 11699
law 11798
subst 11797 7914 7790 7964 11799
subst 11702 11703 11544 11795 11800
* 11695 1
+ 7927 11786
= 11802 11803
+ 945 5
* 11805 1
+ 9773 59
= 11806 11807
all 11808
spec 80 377 3651
spec 11809 9684 11810
spec 11804 5013 11811
subst 11697 11699 11544 11801 11812
* 9685 69
* 11695 704
= 11815 11802
refl 11814
law 11817
subst 11816 69 5013 7828 11818
= 9659 7987
= 9640 1
* 9871 377
* 11547 541
= 11823 1
* 51 377
+ 11825 9953
* 51 541
+ 11827 11571
= 11828 1
+ 377 9953
+ 541 11571
= 11831 2417
refl 11830
law 11833
subst 11832 9953 9684 11578 11834
+ 1 11571
= 11828 11836
spec 56 377 3651
refl 11826
law 11839
subst 11837 11825 377 11838 11840
subst 11829 11830 9685 11835 11841
spec 11653 377 11654
subst 11824 11826 9685 11842 11843
= 9640 7824
refl 9634
law 11846
subst 11845 1265 9871 11688 11847
subst 11821 11822 9685 11844 11848
* 9634 69
refl 11850
law 11851
subst 11820 9634 9685 11849 11852
subst 9660 11814 11693 11819 11853
subst 9660 11693 11544 11813 11854
subst 9660 11544 9661 11692 11855
subst 9660 9661 9662 11541 11856
subst 9658 69 193 3651 11857
mp 9639 9655 11858
mp 9636 3651 11859
intro 11860
gen 11861
mp 9550 9633 11862
intro 11863
dne 11864
mp 9547 3651 11865
intro 11866
gen 11867
mp 7169 7170 11868
intro 11869
dne 11870
mp 9544 3651 11871
intro 11872
gen 11873
mp 9537 9538 11874
intro 11875
dne 11876
mp 9541 3651 11877
intro 11878
gen 11879
mp 9537 9538 11880
intro 11881
dne 11882
mp 9511 3651 11883
intro 11884
gen 11885
mp 1353 9510 11886
intro 11887
dne 11888
mp 3009 3651 11889
intro 11890
= 249 9119
= 1 17
imp 1632 191
imp 1542 11894
= 3300 17
imp 11896 89
all 11897
imp 11898 89
imp 11899 191
= 25 377
imp 11901 89
all 11902
imp 11903 89
= 1220 978
imp 3334 1318
imp 11906 89
imp 11907 89
imp 11905 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11904 11922
imp 11923 89
imp 11900 11924
imp 11925 89
imp 11926 191
imp 11899 11927
all 11928
spec 1343 112 3651
spec 11929 17 11930
spec 11895 5 11931
mp 1348 11932 3651
mp 1445 11933 3651
refl 5
law 11935
subst 11893 5 0 11934 11936
* 238 0
= 11938 9193
imp 9192 191
imp 1987 11940
= 9220 17
imp 11942 89
all 11943
imp 11944 89
imp 11945 191
= 25 505
imp 11947 89
all 11948
imp 11949 89
= 1220 1230
imp 9254 1318
imp 11952 89
imp 11953 89
imp 11951 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11950 11968
imp 11969 89
imp 11946 11970
imp 11971 89
imp 11972 191
imp 11945 11973
all 11974
spec 1343 261 3651
spec 11975 168 11976
spec 11941 1 11977
= 1983 6
imp 11979 89
all 11980
imp 11981 89
imp 7055 11982
spec 175 261 3651
spec 11983 17 11984
mp 1348 11985 3651
mp 2165 11978 11986
mp 3006 11987 3651
subst 3654 1 0 11988 3691
= 11938 1
* 0 168
* 0 261
= 1 11992
= 11992 1
* 0 6694
spec 49 6694 3651
= 11992 48
refl 11991
law 11998
subst 11997 168 6694 6735 11999
subst 11994 11995 0 11996 12000
subst 11993 11991 0 12001 11999
* 5689 0
mul0 5689
law 12004
= 11938 6762
* 261 0
refl 12007
law 12008
subst 12006 261 5689 5712 12009
subst 11990 12003 0 12005 12010
subst 11990 0 11991 12002 12011
subst 11939 0 1 11989 12012
subst 11892 0 5 11937 12013
mp 3009 3651 12014
intro 12015
mp 9505 11891 12016
intro 12017
dne 12018
intro 12019
intro 12020
gen 12021
gen 12022
gen 12023
gen 12024
mp 3015 9504 12025
intro 12026
* 127 377
s 12028
+ 12029 1
= 12030 2951
imp 12031 89
all 12032
imp 12033 89
+ 2956 12028
= 17 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
imp 12042 89
imp 2949 12043
imp 12044 89
imp 12045 89
imp 372 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
= 169 1265
imp 12055 89
all 12056
imp 12057 89
imp 12058 3733
all 12059
all 12060
* 9219 5
s 12062
= 239 12063
imp 12064 89
all 12065
imp 12066 89
* 1 12063
+ 12068 127
= 17 12069
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12067 12074
imp 12075 89
imp 12076 89
imp 12061 12077
imp 12078 89
imp 12079 89
imp 372 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
= 401 12063
imp 12089 89
all 12090
imp 12091 89
+ 12068 112
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 12061 12101
imp 12102 89
imp 12103 89
imp 372 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 104
imp 12088 12113
imp 3977 3418
imp 12115 89
imp 12116 89
imp 372 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
= 401 3404
imp 12126 89
all 12127
imp 12128 89
+ 3409 112
= 17 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 89
imp 3977 12138
imp 12139 89
imp 12140 89
imp 372 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 104
imp 12125 12150
all 12151
imp 545 4031
all 12153
all 12154
imp 12155 599
imp 12156 89
imp 12157 89
imp 372 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12155 564
imp 12167 89
imp 12168 89
imp 372 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 104
imp 12166 12178
all 12179
all 12180
spec 2941 112 3651
spec 12181 168 12182
spec 12152 1 12183
spec 12114 2977 12184
mp 2976 12185 3651
s 11548
+ 12187 1
= 12188 12063
imp 12189 89
all 12190
imp 12191 89
+ 12068 11548
= 17 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12192 12198
imp 12199 89
imp 12200 89
imp 12061 12201
imp 12202 89
imp 12203 89
imp 372 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 3747 12212
imp 509 3765
all 12214
all 12215
s 9703
+ 12217 1
= 12218 515
imp 12219 89
all 12220
imp 12221 89
+ 520 9703
= 17 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12222 12228
imp 12229 89
imp 12230 89
imp 12216 12231
imp 12232 89
imp 12233 89
imp 372 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 3779 12242
all 12243
spec 2850 112 3651
spec 12244 17 12245
spec 12213 5 12246
mp 2936 12247 3651
mp 12054 12186 12248
intro 12249
intro 12250
gen 12251
gen 12252
gen 12253
gen 12254
mp 2984 12027 12255
intro 12256
imp 2976 104
imp 3581 12258
all 12259
all 12260
imp 2940 12261
all 12262
imp 3601 414
imp 12264 89
imp 12265 89
imp 372 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 104
imp 3612 12275
all 12276
all 12277
ind 2940
spec 3707 1 3708
mp 12274 12280 3651
subst 3654 1 51 12281 3691
subst 3649 51 1 12282 3710
intro 12283
intro 12284
gen 12285
gen 12286
mp 12278 12279 12287
= 17 9465
imp 12289 89
imp 3747 12290
imp 12291 89
imp 12292 89
all 12293
imp 4004 9609
imp 12295 89
imp 12296 89
imp 372 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
= 5 8305
imp 12306 89
imp 12305 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12112 12312
imp 12216 529
imp 12314 89
imp 12315 89
imp 372 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
= 5 3968
imp 12325 89
imp 12177 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12324 12331
all 12332
spec 2924 112 3651
spec 12333 17 12334
spec 12313 5 12335
mp 3581 12336 3651
= 17 8305
imp 12338 89
imp 12305 12339
imp 12340 89
imp 12341 89
all 12342
imp 4034 9524
imp 12344 89
imp 12345 89
imp 372 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 12326
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12149 12359
imp 509 4031
all 12361
all 12362
imp 12363 529
imp 12364 89
imp 12365 89
imp 372 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 545 4100
all 12375
all 12376
imp 12377 564
imp 12378 89
imp 12379 89
imp 372 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
= 5 7824
imp 12389 89
imp 12388 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12374 12395
all 12396
spec 2924 127 3651
spec 12397 112 12398
spec 12360 5 12399
mp 12088 12400 3651
= 112 17
= 4081 1
mp 12338 3651 3651
intro 12404
intro 12405
mp 12340 3651 12406
intro 12407
dne 12408
subst 4521 17 8305 12409 4950
= 4081 3968
imp 12354 3649
imp 4045 12412
imp 4103 9042
imp 12414 89
imp 12415 89
imp 372 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 104
imp 4114 12425
all 12426
spec 12427 5 3651
spec 12413 1 12428
= 112 2757
imp 12430 89
imp 4015 12431
mp 4015 3651 3651
intro 12433
intro 12434
mp 12432 3651 12435
intro 12436
dne 12437
mp 4015 12429 12438
mp 12305 3651 3651
intro 12440
intro 12441
mp 12340 3651 12442
intro 12443
dne 12444
mp 12305 12439 12445
refl 2757
law 12447
subst 12411 5 1 12446 12448
subst 12403 8305 17 12410 12449
mp 12430 3651 3651
intro 12451
intro 12452
mp 12432 3651 12453
intro 12454
dne 12455
subst 3962 2757 17 12450 12456
mp 12402 3651 12457
intro 12458
gen 12459
mp 12343 12401 12460
intro 12461
dne 12462
mp 37 3651 12463
intro 12464
gen 12465
mp 12294 12337 12466
intro 12467
dne 12468
intro 12469
intro 12470
gen 12471
gen 12472
intro 12473
gen 12474
mp 12263 12288 12475
gen 12476
mp 2942 12257 12477
intro 12478
imp 12294 89
= 112 8305
imp 12481 89
imp 12305 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
s 7335
= 7 12488
imp 12489 89
all 12490
imp 12491 89
* 1 12488
+ 12493 5
= 112 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12492 12499
imp 12500 89
imp 12501 89
all 12502
= 240 300
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 298 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
all 12513
spec 503 5 3651
spec 12514 1 12515
spec 501 112 12516
= 127 3968
imp 12518 89
imp 12354 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
spec 12522 1 3651
= 127 365
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 363 12530
imp 12531 89
= 377 300
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 298 12537
imp 12538 89
= 377 3725
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 3724 12544
imp 12545 89
imp 12539 12546
imp 1159 12547
all 12548
all 12549
= 169 1164
imp 12551 89
all 12552
imp 12553 89
+ 1169 17
= 127 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12554 12560
imp 12561 89
imp 12562 89
imp 12550 12563
imp 12564 89
imp 12565 89
imp 12532 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
spec 12303 17 3651
s 5012
= 357 12573
imp 12574 89
all 12575
imp 12576 89
* 1 12573
+ 12578 51
= 112 12579
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 12577 12584
imp 12585 89
* 381 127
s 12587
= 2886 12588
imp 12589 89
all 12590
imp 12591 89
* 1 12588
+ 12593 2884
= 240 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12592 12599
imp 12600 89
imp 1002 12601
imp 545 12602
all 12603
all 12604
imp 12605 12502
imp 12606 89
imp 12607 89
imp 12586 12608
imp 12609 89
spec 12569 5 3651
mp 12586 3651 3651
= 7 731
imp 12613 89
all 12614
imp 12615 89
* 1 731
+ 12617 5
= 377 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12616 12623
imp 12624 89
s 261
* 12626 240
s 12627
= 3720 12628
imp 12629 89
all 12630
imp 12631 89
* 1 12628
+ 12633 3718
= 377 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12632 12639
imp 12640 89
imp 12625 12641
imp 5945 12642
* 381 377
s 12644
= 3752 12645
imp 12646 89
all 12647
imp 12648 89
* 1 12645
+ 12650 3750
= 541 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12649 12656
imp 12657 89
imp 858 12658
imp 3398 12659
all 12660
spec 12661 5 3651
spec 12643 1 12662
= 2417 1065
imp 12664 89
all 12665
imp 12666 89
= 401 5
imp 12668 89
all 12669
imp 12670 89
imp 3809 12671
imp 6187 12672
= 239 17
imp 12674 89
all 12675
imp 12676 89
= 239 5
imp 12678 89
all 12679
imp 12680 89
imp 108 12681
imp 12677 12682
all 12683
spec 125 6 3651
spec 12684 377 12685
spec 12673 505 12686
mp 545 12687 3651
spec 102 377 3651
mp 12667 12688 12689
mp 2946 12663 12690
mp 1002 12691 3651
intro 12692
intro 12693
gen 12694
gen 12695
mp 12605 3651 12696
mp 12501 12697 3651
intro 12698
mp 12607 12612 12699
intro 12700
mp 12610 12611 12701
intro 12702
mp 12571 12572 12703
intro 12704
mp 12305 3651 12705
* 1982 17
s 12707
= 380 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 378
= 112 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
= 239 12708
imp 12722 89
all 12723
imp 12724 89
+ 12713 127
= 112 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 12725 12731
imp 12732 89
* 9219 112
s 12734
= 1089 12735
imp 12736 89
all 12737
imp 12738 89
* 1 12735
+ 12740 240
= 127 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12739 12746
imp 12747 89
= 7 12735
imp 12749 89
all 12750
imp 12751 89
+ 12740 5
= 127 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12752 12758
imp 12759 89
imp 12760 3962
imp 12748 12761
* 3402 127
s 12763
= 169 12764
imp 12765 89
all 12766
imp 12767 89
* 1 12764
+ 12769 17
= 240 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 12768 12775
imp 12776 89
= 7 12764
imp 12778 89
all 12779
imp 12780 89
+ 12769 5
= 240 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12781 12787
imp 12788 89
imp 12789 104
imp 12777 12790
all 12791
= 169 731
imp 12793 89
all 12794
imp 12795 89
+ 12617 17
= 377 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 12796 12802
imp 12803 89
imp 12625 104
imp 12804 12805
all 12806
all 12807
= 541 329
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 327 12813
imp 12814 89
= 541 341
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 340 12820
imp 12821 89
imp 12822 104
imp 12815 12823
all 12824
all 12825
all 12826
spec 354 17 3651
spec 12827 5 12828
spec 12808 238 12829
spec 12792 112 12830
spec 12762 8305 12831
mp 12733 12832 3651
= 1089 241
imp 12834 89
all 12835
imp 12836 89
= 3300 505
imp 12838 89
all 12839
imp 12840 89
s 7337
= 7 12842
imp 12843 89
all 12844
imp 12845 89
* 1 12842
+ 12847 5
= 127 12848
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
imp 12846 12853
imp 12854 89
= 2790 12735
imp 12856 89
all 12857
imp 12858 89
+ 12740 2788
= 127 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12859 12865
imp 12866 89
imp 12855 12867
imp 12841 12868
imp 2946 12602
all 12870
spec 12871 127 3651
spec 12869 1 12872
spec 92 238 3651
mp 12837 12873 12874
mp 12501 12875 3651
mp 12721 12833 12876
mp 12481 12706 12877
intro 12878
mp 12484 12525 12879
intro 12880
mp 12524 3651 12881
intro 12882
gen 12883
mp 12503 12517 12884
intro 12885
dne 12886
intro 12887
mp 528 3651 3651
intro 12889
intro 12890
mp 2873 3651 12891
intro 12892
dne 12893
mp 528 12888 12894
intro 12895
mp 2820 3651 3651
intro 12897
intro 12898
mp 2873 3651 12899
intro 12900
dne 12901
mp 2820 12896 12902
intro 12903
mp 2874 3651 3651
intro 12905
intro 12906
mp 2876 3651 12907
intro 12908
dne 12909
mp 2874 12904 12910
intro 12911
mp 372 3651 3651
intro 12913
intro 12914
mp 2876 3651 12915
intro 12916
dne 12917
mp 372 12912 12918
intro 12919
mp 2877 12920 3651
mp 12487 3651 12921
intro 12922
gen 12923
mp 2879 3651 12924
intro 12925
dne 12926
mp 12480 3651 12927
intro 12928
gen 12929
mp 2882 3651 12930
intro 12931
dne 12932
intro 12933
gen 12934
gen 12935
gen 12936
mp 2925 12479 12937
intro 12938
spec 1060 1 3651
imp 3545 89
all 12941
imp 12942 89
imp 2388 89
all 12944
= 476 1355
imp 12946 89
all 12947
imp 12948 89
+ 240 17
= 476 12950
imp 12949 12951
+ 1355 1
= 12953 51
imp 12954 89
all 12955
imp 12956 89
imp 12957 191
imp 12958 89
imp 12952 12959
imp 12960 89
imp 12961 2270
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
spec 2279 17 3651
spec 12969 5 12970
imp 2477 1785
imp 12972 89
imp 12973 89
imp 1292 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
= 704 59
imp 12986 89
imp 2630 12987
imp 12988 89
imp 12989 89
imp 1851 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
spec 12983 59 3651
= 1089 1164
imp 13000 89
all 13001
imp 13002 89
+ 1169 240
= 17 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 89
imp 1162 13012
imp 13013 89
imp 13014 89
imp 372 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
= 69 70
imp 13024 89
imp 2569 13025
imp 13026 89
imp 13027 89
imp 13023 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
spec 12996 5 3651
= 59 59
imp 13035 89
imp 2388 13036
imp 13037 89
imp 13038 89
imp 610 13039
imp 13040 89
spec 13031 1 3651
mp 610 3651 3651
mp 2388 3651 3651
mp 13035 13044 9629
intro 13045
mp 13038 13043 13046
intro 13047
mp 13041 13042 13048
intro 13049
mp 13033 13034 13050
intro 13051
mp 12998 12999 13052
intro 13053
mp 12985 3651 13054
intro 13055
gen 13056
mp 12945 12971 13057
intro 13058
dne 13059
mp 12943 3651 13060
intro 13061
gen 13062
mp 1059 12940 13063
intro 13064
dne 13065
gen 13066
gen 13067
mp 2872 12939 13068
intro 13069
imp 2883 89
all 13071
imp 13072 89
imp 2854 13073
all 13074
imp 425 89
all 13076
imp 13077 89
ind 2854
spec 13076 51 3651
spec 2786 1 3651
mp 2786 13080 13081
intro 13082
mp 13078 13079 13083
imp 2976 89
all 13085
imp 13086 89
spec 13085 4990 3651
s 8418
+ 13089 1
= 13090 2951
imp 13091 89
all 13092
imp 13093 89
+ 2956 8418
= 17 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13094 13100
imp 13101 89
imp 13102 89
imp 2949 13103
imp 13104 89
imp 13105 89
imp 372 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 2913 13114
imp 938 3733
all 13116
all 13117
imp 13118 1016
imp 13119 89
imp 13120 89
imp 372 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 509 3733
all 13130
all 13131
= 12188 515
imp 13133 89
all 13134
imp 13135 89
+ 520 11548
= 17 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
imp 13144 89
imp 13132 13145
imp 13146 89
imp 13147 89
imp 372 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13129 13156
all 13157
spec 2850 17 3651
spec 13158 5 13159
spec 13115 1 13160
mp 2817 13161 3651
mp 2847 13088 13162
intro 13163
mp 13087 3651 13164
intro 13165
gen 13166
mp 2853 3651 13167
intro 13168
dne 13169
intro 13170
gen 13171
mp 13075 13084 13172
gen 13173
mp 2856 13070 13174
intro 13175
s 9675
+ 13177 1
= 13178 12063
imp 13179 89
all 13180
imp 13181 89
+ 12068 9675
= 17 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13182 13188
imp 13189 89
imp 13190 89
imp 12061 13191
imp 13192 89
imp 13193 89
imp 372 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
= 7 728
imp 13203 89
all 13204
imp 13205 89
* 1 728
+ 13207 5
= 377 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
imp 13215 307
imp 12058 13216
all 13217
all 13218
imp 13219 89
imp 13190 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 858 307
imp 3398 13228
all 13229
all 13230
imp 13231 89
imp 12137 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
* 17 127
= 978 947
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 944 13246
imp 13247 89
imp 13248 307
imp 938 13249
all 13250
all 13251
imp 13252 89
imp 934 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
all 13261
all 13262
spec 970 5 3651
spec 13263 1 13264
spec 968 261 13265
spec 13240 13241 13266
s 9684
+ 13268 1
= 13269 3404
imp 13270 89
all 13271
imp 13272 89
+ 3409 9684
= 17 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13273 13279
imp 13280 89
imp 13281 89
imp 3977 13282
imp 13283 89
imp 13284 89
imp 372 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
s 11694
+ 13294 1
= 13295 4055
imp 13296 89
all 13297
imp 13298 89
+ 4060 11694
= 17 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13299 13305
imp 13306 89
imp 13307 89
imp 4052 13308
imp 13309 89
imp 13310 89
imp 372 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
= 112 365
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 363 13324
imp 13325 89
= 240 3757
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 3756 13331
imp 13332 89
imp 12510 13333
imp 3398 13334
all 13335
all 13336
= 112 13274
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13273 13342
imp 13343 89
imp 13344 89
imp 13337 13345
imp 13346 89
imp 13347 89
imp 13326 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
spec 13317 5 3651
spec 13351 1 3651
s 8474
= 357 13356
imp 13357 89
all 13358
imp 13359 89
* 1 13356
+ 13361 51
= 127 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13360 13367
imp 13368 89
= 476 505
imp 13370 89
all 13371
imp 13372 89
= 476 1065
imp 13374 89
all 13375
imp 13376 89
* 51 127
s 13378
= 7 13379
imp 13380 89
all 13381
imp 13382 89
* 1 13379
+ 13384 5
= 240 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13383 13390
imp 13391 89
= 7 12573
imp 13393 89
all 13394
imp 13395 89
+ 12578 5
= 112 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13396 13402
imp 13403 89
imp 13392 13404
imp 13377 13405
spec 13218 0 3651
spec 13406 51 13407
spec 480 240 3651
mp 13373 13408 13409
mp 13369 13410 3651
mp 372 3651 13411
= 5 541
imp 13413 89
* 381 240
s 13415
= 3720 13416
imp 13417 89
all 13418
imp 13419 89
* 1 13416
+ 13421 3718
= 377 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13420 13427
imp 13428 89
+ 381 1
= 13430 1265
imp 13431 89
all 13432
imp 13433 89
+ 12626 1
= 13435 1230
imp 13436 89
all 13437
imp 13438 89
* 12626 377
s 13440
= 7 13441
imp 13442 89
all 13443
imp 13444 89
* 1 13441
+ 13446 5
= 541 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 13445 13452
imp 13453 89
* 12626 127
s 13455
= 7 13456
imp 13457 89
all 13458
imp 13459 89
* 1 13456
+ 13461 5
= 240 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13460 13467
imp 13468 89
imp 13454 13469
imp 13439 13470
imp 954 13215
imp 4049 13472
all 13473
spec 13474 6 3651
spec 13471 9717 13475
= 13435 6
imp 13477 89
all 13478
imp 13479 89
imp 12671 13480
spec 175 6 3651
spec 13481 541 13482
mp 1159 13483 3651
mp 13434 13476 13484
= 401 978
imp 13486 89
all 13487
imp 13488 89
* 261 377
s 13490
= 7 13491
imp 13492 89
all 13493
imp 13494 89
* 1 13491
+ 13496 5
= 541 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
imp 13495 13502
imp 13503 89
= 3752 13441
imp 13505 89
all 13506
imp 13507 89
+ 13446 3750
= 541 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13504 13516
imp 13489 13517
* 381 541
s 13519
= 4018 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 4016
= 945 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
imp 954 13533
imp 1261 13534
all 13535
spec 13536 5 3651
spec 13518 1 13537
mp 1159 13538 3651
all 13474
imp 2105 988
all 13541
all 13542
= 401 1230
imp 13544 89
all 13545
imp 13546 89
imp 348 13504
imp 13547 13548
imp 13543 13549
* 168 978
s 13551
= 7 13552
imp 13553 89
all 13554
imp 13555 89
* 1 13552
+ 13557 5
= 1079 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13556 13563
imp 13564 89
imp 13565 954
imp 1926 13566
all 13567
all 13568
imp 13215 954
imp 4049 13570
imp 13569 13571
all 13572
* 168 1079
s 13574
= 7 13575
imp 13576 89
all 13577
imp 13578 89
* 1 13575
+ 13580 5
= 1222 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13579 13586
imp 13587 89
imp 13588 987
imp 843 13589
all 13590
all 13591
imp 858 987
imp 995 13593
imp 13592 13594
all 13595
all 13596
* 168 1222
s 13598
= 7 13599
imp 13600 89
all 13601
imp 13602 89
* 1 13599
+ 13604 5
= 1127 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13603 13610
imp 13611 89
= 1079 851
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 849 13617
imp 13618 89
imp 13612 13619
imp 843 13620
all 13621
all 13622
= 945 899
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 897 13628
imp 13629 89
imp 13630 13565
imp 995 13631
imp 13623 13632
all 13633
all 13634
all 13635
* 168 1127
s 13637
= 7 13638
imp 13639 89
all 13640
imp 13641 89
* 1 13638
+ 13643 5
= 1090 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
imp 13651 858
imp 843 13652
all 13653
all 13654
imp 1002 13588
imp 995 13656
imp 13655 13657
all 13658
all 13659
all 13660
all 13661
= 1119 980
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 977 13667
imp 13668 89
imp 13669 858
imp 843 13670
all 13671
all 13672
= 1127 851
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 849 13678
imp 13679 89
imp 1002 13680
imp 995 13681
imp 13673 13682
all 13683
all 13684
all 13685
all 13686
all 13687
spec 1011 240 3651
spec 13688 127 13689
spec 13662 112 13690
spec 13636 17 13691
spec 13597 1065 13692
spec 13573 5 13693
spec 13550 1 13694
mp 13540 13695 3651
mp 12058 13696 3651
mp 307 13697 3651
mp 13215 13539 13698
mp 13429 13485 13699
intro 13700
= 25 945
imp 13702 89
all 13703
imp 13704 89
imp 3649 89
imp 13706 12671
imp 121 13707
spec 210 5 3651
spec 13708 541 13709
= 401 6
imp 13711 89
all 13712
imp 13713 89
imp 13714 121
spec 662 5 3651
spec 13715 541 13716
mp 12058 13717 3651
mp 13705 13710 13718
mp 13414 13719 3651
mp 1159 13701 13720
mp 3732 3651 13721
intro 13722
* 17 1079
s 13724
+ 13725 1
s 6
* 13727 127
s 13728
= 13726 13729
imp 13730 89
all 13731
imp 13732 89
* 1 13729
+ 13734 13724
= 240 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13733 13740
imp 13741 89
subst 11893 5 541 3651 11936
* 2109 127
s 13744
= 3752 13745
imp 13746 89
all 13747
imp 13748 89
* 1 13745
+ 13750 3750
= 240 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13749 13756
imp 13757 89
s 9665
= 7 13759
imp 13760 89
all 13761
imp 13762 89
* 1 13759
+ 13764 5
= 127 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13763 13770
imp 13771 89
= 1066 13759
imp 13773 89
all 13774
imp 13775 89
+ 13764 541
= 127 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13776 13782
imp 13783 89
s 9666
= 4544 13785
imp 13786 89
all 13787
imp 13788 89
* 1 13785
+ 13790 945
= 240 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13789 13796
imp 13797 89
= 7 13785
imp 13799 89
all 13800
imp 13801 89
+ 13790 5
= 240 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
= 541 1
imp 13810 13811
imp 13798 13812
= 169 10093
imp 13814 89
all 13815
imp 13816 89
* 1 10093
+ 13818 17
= 377 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13817 13824
imp 13825 89
= 7 10093
imp 13827 89
all 13828
imp 13829 89
+ 13818 5
= 377 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13830 13836
imp 13837 89
imp 13838 104
imp 13826 13839
all 13840
= 169 13491
imp 13842 89
all 13843
imp 13844 89
+ 13496 17
= 541 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13845 13851
imp 13852 89
imp 13504 104
imp 13853 13854
all 13855
all 13856
= 945 329
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 327 13862
imp 13863 89
= 945 341
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 340 13869
imp 13870 89
imp 13871 104
imp 13864 13872
all 13873
all 13874
all 13875
spec 354 112 3651
spec 13876 17 13877
spec 13857 541 13878
spec 13841 377 13879
spec 13813 1 13880
= 1066 8510
imp 13882 89
all 13883
imp 13884 89
* 1 8510
+ 13886 541
= 377 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13885 13892
imp 13893 89
= 4544 1265
imp 13895 89
all 13896
imp 13897 89
= 4647 1230
imp 13899 89
all 13900
imp 13901 89
= 7 8619
imp 13903 89
all 13904
imp 13905 89
* 1 8619
+ 13907 5
= 541 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
imp 13915 13810
imp 13902 13916
spec 13474 541 3651
spec 13917 377 13918
spec 92 1065 3651
mp 13898 13919 13920
mp 13894 13921 3651
mp 13784 13881 13922
= 169 772
imp 13924 89
all 13925
imp 13926 89
* 1 772
+ 13928 17
= 240 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13927 13934
imp 13935 89
subst 13936 5 541 3651 3651
mp 13772 13923 13937
subst 13758 377 1 13938 3651
subst 13742 541 5 13743 13939
mp 3732 3651 13940
intro 13941
mp 13414 13723 13942
intro 13943
dne 13944
intro 13945
intro 13946
gen 13947
gen 13948
mp 12061 3651 13949
mp 13190 13950 3651
intro 13951
mp 13193 13412 13952
intro 13953
mp 13196 13355 13954
intro 13955
mp 13353 13354 13956
intro 13957
intro 13958
mp 13219 3651 3651
intro 13960
intro 13961
mp 13221 3651 13962
intro 13963
dne 13964
mp 13219 13959 13965
intro 13966
mp 13190 3651 3651
intro 13968
intro 13969
mp 13221 3651 13970
intro 13971
dne 13972
mp 13190 13967 13973
intro 13974
mp 13222 13975 3651
mp 13319 3651 13976
intro 13977
gen 13978
mp 13224 3651 13979
intro 13980
dne 13981
mp 13293 3651 13982
intro 13983
gen 13984
mp 13227 13267 13985
intro 13986
dne 13987
intro 13988
mp 934 3651 3651
intro 13990
intro 13991
mp 2807 3651 13992
intro 13993
dne 13994
mp 934 13989 13995
intro 13996
mp 2806 3651 3651
intro 13998
intro 13999
mp 2807 3651 14000
intro 14001
dne 14002
mp 2806 13997 14003
intro 14004
mp 2808 3651 3651
intro 14006
intro 14007
mp 2810 3651 14008
intro 14009
dne 14010
mp 2808 14005 14011
intro 14012
mp 2810 3651 12915
intro 14014
dne 14015
mp 372 14013 14016
intro 14017
mp 2811 14018 3651
mp 13202 3651 14019
intro 14020
gen 14021
mp 2813 3651 14022
intro 14023
dne 14024
mp 12054 3651 14025
intro 14026
gen 14027
mp 2816 3651 14028
intro 14029
dne 14030
intro 14031
gen 14032
gen 14033
gen 14034
mp 2851 13176 14035
intro 14036
= 51 365
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 363 14042
imp 14043 89
= 51 300
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 298 14049
imp 14050 89
* 5 127
s 14052
+ 14053 1
= 14054 383
imp 14055 89
all 14056
imp 14057 89
+ 388 14052
= 51 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14051 14066
imp 376 14067
all 14068
all 14069
imp 14044 89
imp 14070 14071
imp 14072 89
imp 14073 89
imp 14044 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
spec 2784 51 3651
* 51 51
s 14081
= 357 14082
imp 14083 89
all 14084
imp 14085 89
* 1 14082
+ 14087 51
= 51 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14086 14093
imp 14094 89
* 168 51
s 14096
= 7 14097
imp 14098 89
all 14099
imp 14100 89
* 1 14097
+ 14102 5
= 51 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14101 14108
imp 14109 89
s 2977
+ 14111 1
* 381 51
s 14113
= 14112 14114
imp 14115 89
all 14116
imp 14117 89
* 1 14114
+ 14119 2977
= 51 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 14118 14125
imp 14126 89
imp 14110 14127
imp 376 14128
all 14129
all 14130
imp 14095 89
imp 14131 14132
imp 14133 89
imp 14134 89
imp 14095 14135
imp 14136 89
spec 14077 51 3651
+ 356 0
= 14139 14082
spec 14084 0 3651
= 14139 1
+ 51 51
= 1 14082
= 14082 1
= 1 14143
= 14143 1
+ 51 0
s 14148
= 14149 193
add0 51
law 14151
refl 14149
law 14153
subst 14150 14148 51 14152 14154
addS 51 0
law 14156
subst 14147 14149 356 14155 14157
refl 14143
law 14159
subst 14146 14143 356 14158 14160
= 14082 193
spec 56 51 3651
refl 14082
law 14164
subst 14162 14081 51 14163 14165
subst 14145 356 14143 14161 14166
subst 14144 14082 14143 14167 14165
+ 14143 0
add0 14143
law 14170
= 14139 5042
refl 14139
law 14173
subst 14172 356 14143 14161 14174
subst 14142 14169 14143 14171 14175
subst 14142 14143 14082 14168 14176
mp 14140 14141 14177
intro 14178
mp 14086 3651 14179
* 0 14082
+ 14181 51
= 51 14182
spec 14090 0 3651
= 1 14182
= 14182 1
+ 0 51
spec 3 51 3651
= 14182 4986
= 14181 1
* 0 14143
spec 49 14143 3651
= 14181 48
refl 14181
law 14194
subst 14193 14082 14143 14167 14195
subst 14190 14191 0 14192 14196
refl 14182
law 14198
subst 14189 14181 0 14197 14199
subst 14186 14187 51 14188 14200
subst 14185 14182 51 14201 14199
mp 14183 14184 14202
intro 14203
mp 14092 14180 14204
intro 14205
mp 14095 3651 14206
= 169 17
imp 14208 89
all 14209
imp 14210 89
spec 181 5 3651
= 2 17
imp 14213 89
all 14214
imp 14215 89
= 401 0
imp 14217 89
all 14218
imp 14219 89
imp 97 12671
imp 14220 14221
spec 12684 0 12685
spec 14222 5 14223
mp 376 14224 3651
spec 97 5 3651
mp 14216 14225 14226
mp 14211 14212 14227
intro 14228
dne 14229
intro 14230
intro 14231
gen 14232
gen 14233
mp 14131 3651 14234
mp 14095 14235 14206
intro 14236
mp 14134 14207 14237
intro 14238
mp 14137 14138 14239
intro 14240
mp 14079 14080 14241
intro 14242
gen 14243
mp 2787 14037 14244
intro 14245
imp 825 632
= 113 51
imp 14248 89
all 14249
imp 14250 89
imp 14251 191
imp 14252 89
imp 14247 14253
imp 14254 89
imp 14255 89
all 14256
= 25 127
imp 14258 89
all 14259
imp 14260 89
imp 14261 671
= 128 17
imp 14263 89
all 14264
imp 14265 89
imp 14266 191
imp 14267 89
imp 14262 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
spec 442 5 3651
spec 14273 51 14274
= 5 51
imp 14220 191
= 2 112
imp 14278 89
all 14279
imp 14280 89
= 1660 377
imp 1257 1763
imp 14283 89
imp 14284 89
imp 14282 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14281 14299
imp 14300 89
imp 14277 14301
imp 14302 89
imp 14303 2632
imp 14304 89
imp 14305 89
imp 1719 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
spec 1798 1 3651
spec 1797 5 14315
= 476 5699
imp 14317 89
all 14318
imp 14319 89
= 476 6721
imp 14320 14321
+ 5699 1
= 14323 51
imp 14324 89
all 14325
imp 14326 89
imp 14327 191
imp 14328 89
imp 14322 14329
imp 14330 89
imp 3632 2632
imp 14332 89
imp 14333 89
imp 1719 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 3674 1503
imp 14343 89
imp 14344 89
imp 1719 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 2701 89
all 14354
imp 14355 89
imp 14356 14317
+ 2700 1
= 14358 51
imp 14359 89
all 14360
imp 14361 89
imp 14362 191
imp 14363 89
imp 14357 14364
imp 14365 89
imp 14303 1503
imp 14367 89
imp 14368 89
imp 1719 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14366 14377
imp 14353 14378
= 476 9904
imp 14380 89
all 14381
imp 14382 89
imp 14383 3656
+ 9904 1
= 14385 51
imp 14386 89
all 14387
imp 14388 89
imp 14389 191
imp 14390 89
imp 14384 14391
imp 14392 89
imp 14393 2737
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 2632
imp 14399 89
imp 14400 89
imp 1719 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 2711 14314
imp 14409 14410
all 14411
= 476 11206
imp 14413 89
all 14414
imp 14415 89
= 476 10872
imp 14416 14417
+ 11206 1
= 14419 51
imp 14420 89
all 14421
imp 14422 89
imp 14423 191
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 2625
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 2632
imp 14433 89
imp 14434 89
imp 1851 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 12961 2688
imp 14443 14444
all 14445
all 14446
spec 2693 17 3651
spec 14447 0 14448
spec 14412 5 14449
spec 14379 1 14450
mp 14342 14451 3651
imp 639 6253
= 8 51
imp 14454 89
all 14455
imp 14456 89
imp 14457 1349
imp 14458 89
imp 14453 14459
imp 14460 89
= 1 5699
refl 6721
law 14463
subst 14462 6721 17 6725 14464
subst 14461 17 6721 14465 3651
mp 14331 14452 14466
mp 14314 14316 14467
mp 14276 3651 14468
intro 14469
gen 14470
mp 14257 14275 14471
intro 14472
dne 14473
intro 14474
gen 14475
gen 14476
mp 2756 14246 14477
intro 14478
= 239 377
imp 14480 89
all 14481
imp 14482 89
imp 14483 191
= 1073 127
imp 14485 89
all 14486
imp 14487 89
= 1078 541
imp 1391 1480
imp 14490 89
imp 14491 89
imp 14489 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14488 14506
imp 14507 89
imp 14484 14508
imp 14509 89
imp 14510 1503
imp 14511 89
imp 14512 89
imp 1292 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 2630 89
all 14522
imp 6036 2270
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
spec 2279 127 3651
spec 14531 112 14532
= 1089 541
imp 14534 89
all 14535
imp 14536 89
imp 14537 191
= 2417 240
imp 14539 89
all 14540
imp 14541 89
= 2422 945
imp 1584 5338
imp 14544 89
imp 14545 89
imp 14543 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14542 14560
imp 14561 89
imp 14538 14562
imp 14563 89
imp 14564 4721
imp 14565 89
imp 14566 89
imp 1415 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
= 127 70
imp 14576 89
imp 14510 14577
imp 14578 89
imp 14579 89
imp 1827 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
spec 14573 5 3651
spec 14583 1 3651
mp 1851 3651 3651
= 6694 2025
imp 2493 14589
imp 2499 2316
imp 14591 89
imp 14590 14592
imp 14593 89
imp 2415 2316
imp 1695 8039
imp 14596 89
imp 14597 89
imp 2423 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 2421 14612
imp 14613 89
imp 14595 14614
imp 14615 89
imp 14616 89
imp 2411 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 2590 2624
imp 14622 14623
imp 3803 2316
imp 3846 2324
imp 14626 89
imp 14627 89
imp 1695 14628
imp 14629 89
imp 14630 89
imp 3811 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 3809 14645
imp 14646 89
imp 14625 14647
imp 14648 89
imp 14649 89
imp 3799 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 2411 2471
imp 14655 14656
all 14657
+ 1079 127
= 476 14659
imp 14660 89
all 14661
imp 14662 89
= 476 1078
imp 14663 14664
+ 14659 1
= 14666 51
imp 14667 89
all 14668
imp 14669 89
imp 14670 191
imp 14671 89
imp 14665 14672
imp 14673 89
imp 14674 2349
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14664 89
all 14680
imp 14681 89
= 476 4936
imp 14682 14683
+ 1078 1
= 14685 51
imp 14686 89
all 14687
imp 14688 89
imp 14689 191
imp 14690 89
imp 14684 14691
imp 14692 89
imp 14693 2269
imp 14679 14694
all 14695
all 14696
spec 2359 240 3651
spec 14697 127 14698
spec 14658 1 14699
spec 14624 17 14700
mp 2630 14701 3651
mp 14594 14702 3651
mp 2677 3651 14703
imp 3876 4721
imp 14705 89
imp 14706 89
imp 1415 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 4389 7422
imp 14716 89
imp 14717 89
imp 1608 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 2477 14576
imp 1827 14727
imp 14726 14728
imp 4495 7533
imp 14730 89
imp 14731 89
imp 2539 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 3876 4720
imp 1415 14741
imp 14740 14742
all 14743
= 476 6299
imp 14745 89
all 14746
imp 14747 89
imp 14748 4404
+ 6299 1
= 14750 51
imp 14751 89
all 14752
imp 14753 89
imp 14754 191
imp 14755 89
imp 14749 14756
imp 14757 89
= 7 1222
imp 14759 89
all 14760
imp 14761 89
imp 14762 1349
= 7555 5
imp 14764 89
all 14765
imp 14766 89
= 7560 127
imp 7620 1421
imp 14769 89
imp 14770 89
imp 1695 14771
imp 14772 89
imp 14773 89
imp 14768 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14767 14788
imp 14789 89
imp 14763 14790
imp 14791 89
imp 14792 89
imp 14758 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 1503
imp 14799 89
imp 14800 89
imp 1155 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 4389 1633
imp 1608 14810
imp 14809 14811
all 14812
all 14813
+ 1090 541
= 476 14815
imp 14816 89
all 14817
imp 14818 89
imp 14819 4904
+ 14815 1
= 14821 51
imp 14822 89
all 14823
imp 14824 89
imp 14825 191
imp 14826 89
imp 14820 14827
imp 14828 89
imp 14829 2472
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 1503
imp 14835 89
imp 14836 89
imp 1292 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 4909 89
all 14846
imp 14847 89
imp 14848 14660
+ 4908 1
= 14850 51
imp 14851 89
all 14852
imp 14853 89
imp 14854 191
imp 14855 89
imp 14849 14856
imp 14857 89
imp 14858 2564
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 1633
imp 1538 14864
imp 14845 14865
all 14866
all 14867
all 14868
spec 2576 240 3651
spec 14869 127 14870
spec 14814 112 14871
spec 14744 5 14872
spec 14729 1 14873
mp 14715 14874 3651
mp 1851 14875 3651
mp 2630 14876 3651
mp 2631 14704 14877
intro 14878
mp 2679 14588 14879
intro 14880
mp 2682 14587 14881
intro 14882
mp 14585 14586 14883
intro 14884
mp 14575 3651 14885
intro 14886
gen 14887
mp 14523 14533 14888
intro 14889
dne 14890
mp 14521 3651 14891
intro 14892
gen 14893
mp 7169 7170 14894
intro 14895
dne 14896
intro 14897
intro 14898
gen 14899
gen 14900
gen 14901
gen 14902
mp 2694 14479 14903
intro 14904
= 112 69
= 127 704
* 127 112
= 64 14908
= 3300 1267
imp 14910 89
all 14911
imp 14912 89
+ 1272 377
= 17 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14913 14919
imp 14920 89
imp 14921 89
imp 1264 14922
imp 14923 89
imp 14924 89
imp 372 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 9053 3649
imp 1257 14934
imp 9591 104
imp 1608 14936
all 14937
spec 614 240 3651
spec 14938 5 14939
spec 14935 112 14940
mp 1292 14941 3651
mp 14933 14942 3651
subst 11893 5 112 14943 11936
= 7860 14908
= 112 0
imp 2415 14946
= 10423 17
imp 14948 89
imp 1189 14949
imp 14950 89
imp 14951 89
imp 2447 14952
imp 14953 89
imp 14954 89
imp 1695 14955
imp 14956 89
imp 14957 89
imp 2423 14958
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
imp 14969 89
all 14970
imp 14971 89
imp 2421 14972
imp 14973 89
imp 14947 14974
imp 14975 89
imp 14976 89
imp 2411 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 3876 104
imp 14655 14983
imp 4316 2316
imp 4359 2324
imp 14986 89
imp 14987 89
imp 1695 14988
imp 14989 89
imp 14990 89
imp 4323 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 4321 15005
imp 15006 89
imp 14985 15007
imp 15008 89
imp 15009 89
imp 4312 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 4389 104
imp 15015 15016
all 15017
+ 1222 127
= 476 15019
imp 15020 89
all 15021
imp 15022 89
= 476 2422
imp 15023 15024
+ 15019 1
= 15026 51
imp 15027 89
all 15028
imp 15029 89
imp 15030 191
imp 15031 89
imp 15025 15032
imp 15033 89
imp 15034 2349
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15034 2383
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 15044 104
imp 15039 15045
all 15046
all 15047
spec 2393 377 3651
spec 15048 240 15049
spec 15018 1 15050
spec 14984 17 15051
mp 2477 15052 3651
mp 14982 15053 3651
subst 3654 1 17 15054 3691
refl 704
law 15056
subst 14945 17 1 15055 15057
subst 14909 112 5 14944 15058
subst 7334 59 704 15059 3651
intro 15060
mp 1502 3651 3651
intro 15062
intro 15063
mp 2478 3651 15064
intro 15065
dne 15066
mp 1502 15061 15067
intro 15068
mp 2477 3651 3651
intro 15070
intro 15071
mp 2478 3651 15072
intro 15073
dne 15074
mp 2477 15069 15075
intro 15076
mp 2479 3651 3651
intro 15078
intro 15079
mp 2481 3651 15080
intro 15081
dne 15082
mp 2479 15077 15083
intro 15084
mp 1292 3651 3651
intro 15086
intro 15087
mp 2481 3651 15088
intro 15089
dne 15090
mp 1292 15085 15091
intro 15092
mp 2482 15093 3651
mp 14907 3651 15094
intro 15095
gen 15096
mp 2484 3651 15097
intro 15098
dne 15099
mp 14906 3651 15100
intro 15101
gen 15102
mp 2487 3651 15103
intro 15104
dne 15105
intro 15106
intro 15107
intro 15108
gen 15109
gen 15110
gen 15111
gen 15112
gen 15113
mp 2577 14905 15114
intro 15115
imp 843 14946
= 2514 240
imp 2539 14952
imp 15119 89
imp 15120 89
imp 1827 15121
imp 15122 89
imp 15123 89
imp 15118 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 7112 15138
imp 15139 89
imp 15117 15140
imp 15141 89
imp 843 191
imp 1827 2656
imp 15144 89
imp 15145 89
imp 15118 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 7112 15160
imp 15161 89
imp 15143 15162
imp 15163 89
imp 15164 4985
imp 15142 15165
imp 5072 1349
imp 1257 2603
imp 15168 89
imp 15169 89
imp 5078 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 5077 15184
imp 15185 89
imp 15167 15186
imp 15187 89
imp 5099 104
imp 15188 15189
all 15190
spec 1475 1 3651
spec 1474 112 15192
spec 15191 17 15193
spec 15166 5 15194
mp 2348 15195 3651
imp 2507 2316
imp 2539 2324
imp 15198 89
imp 15199 89
imp 1695 15200
imp 15201 89
imp 15202 89
imp 2515 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 2513 15217
imp 15218 89
imp 15197 15219
imp 15220 89
imp 15221 89
imp 2503 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 2594 14946
imp 1155 14952
imp 15229 89
imp 15230 89
imp 1695 15231
imp 15232 89
imp 15233 89
imp 2600 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 2599 15248
imp 15249 89
imp 15228 15250
imp 15251 89
imp 15252 89
imp 2590 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 2503 15221
imp 15258 15259
all 14624
imp 3896 89
all 15262
imp 15263 89
imp 15264 6021
+ 3895 1
= 15266 51
imp 15267 89
all 15268
imp 15269 89
imp 15270 191
imp 15271 89
imp 15265 15272
imp 15273 89
imp 15274 2349
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 6036 2269
imp 15279 15280
all 15281
all 15282
spec 2359 127 3651
spec 15283 112 15284
spec 15261 5 15285
spec 15260 1 15286
mp 15227 15287 3651
mp 2311 15288 3651
mp 2382 15196 15289
intro 15290
mp 2348 3651 3651
intro 15292
intro 15293
mp 2350 3651 15294
intro 15295
dne 15296
mp 2348 15291 15297
intro 15298
mp 2311 3651 3651
intro 15300
intro 15301
mp 2350 3651 15302
intro 15303
dne 15304
mp 2311 15299 15305
intro 15306
mp 2351 15307 3651
mp 37 3651 15308
intro 15309
gen 15310
mp 2353 3651 15311
intro 15312
dne 15313
intro 15314
intro 15315
gen 15316
gen 15317
gen 15318
gen 15319
mp 2394 15116 15320
intro 15321
= 169 127
imp 15323 89
all 15324
imp 15325 89
imp 15326 2316
= 1548 240
imp 1827 2327
imp 15329 89
imp 15330 89
imp 15328 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 14266 15345
imp 15346 89
imp 15327 15347
imp 15348 89
imp 2507 14946
imp 1695 15121
imp 15351 89
imp 15352 89
imp 2515 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 2513 15367
imp 15368 89
imp 15350 15369
imp 15370 89
= 5004 1802
imp 2301 15372
imp 2307 1349
imp 15374 89
imp 15373 15375
imp 15376 89
= 5004 2025
imp 2493 15378
imp 2499 1349
imp 15380 89
imp 15379 15381
imp 15382 89
imp 2503 104
imp 15383 15384
= 5004 2489
imp 2580 15386
imp 2586 1349
imp 15388 89
imp 15387 15389
imp 15390 89
imp 2590 104
imp 15391 15392
all 15393
= 18 2400
imp 5617 15395
= 2403 112
imp 15397 89
all 15398
imp 15399 89
imp 15400 1349
imp 15401 89
imp 15396 15402
imp 15403 89
imp 5617 6235
imp 15400 191
imp 15406 89
imp 15405 15407
imp 15408 89
imp 15409 104
imp 15404 15410
all 15411
all 15412
spec 2296 1802 3651
spec 15413 51 15414
spec 15394 1 15415
spec 15385 5 15416
mp 2311 15417 3651
mp 15377 15418 3651
subst 15371 1 5 15419 3651
intro 15420
mp 2348 15421 15297
intro 15422
mp 2311 15423 15305
intro 15424
mp 2351 15425 3651
mp 15349 3651 15426
intro 15427
gen 15428
mp 2353 3651 15429
intro 15430
dne 15431
intro 15432
intro 15433
gen 15434
gen 15435
gen 15436
gen 15437
mp 2360 15322 15438
intro 15439
imp 132 89
= 18 25
= 6715 13
= 112 5
imp 15443 15444
all 15445
spec 46 5 3651
spec 15446 1 15447
spec 44 17 15448
= 2235 1
= 1 135
imp 2513 89
imp 15452 7060
spec 206 112 3651
spec 15453 17 15454
mp 15441 15455 3651
mp 1354 7148 15456
refl 25
law 15458
subst 15451 25 112 15457 15459
mp 2282 3651 3651
intro 15461
intro 15462
mp 2285 3651 15463
intro 15464
dne 15465
mp 1354 15466 15456
subst 15450 112 25 15460 15467
mp 15442 15449 15468
mp 104 3651 15469
intro 15470
mp 2288 3651 3651
intro 15472
intro 15473
mp 2290 3651 15474
intro 15475
dne 15476
mp 132 15477 3651
subst 3654 1 0 15478 3691
mp 2283 3651 3651
intro 15480
intro 15481
mp 2285 3651 15482
intro 15483
dne 15484
mp 132 15485 3651
subst 3649 0 1 15479 15486
mp 104 3651 15487
intro 15488
mp 15441 15471 15489
intro 15490
dne 15491
intro 15492
intro 15493
gen 15494
gen 15495
gen 15496
gen 15497
mp 2297 15440 15498
intro 15499
imp 2236 89
all 15501
imp 15502 89
= 476 18
imp 15503 15504
+ 2235 1
= 15506 51
imp 15507 89
all 15508
imp 15509 89
imp 15510 191
imp 15511 89
imp 15505 15512
imp 15513 89
imp 15514 89
all 15515
= 25 1802
imp 15517 89
all 15518
imp 15519 89
= 8 2235
imp 15520 15521
= 2238 17
imp 15523 89
all 15524
imp 15525 89
imp 15526 191
imp 15527 89
imp 15522 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
spec 442 8 3651
spec 15533 51 15534
imp 12945 89
imp 995 191
= 1355 240
imp 1827 1449
imp 15539 89
imp 15540 89
imp 15538 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 117 15555
imp 15556 89
imp 15537 15557
imp 15558 89
imp 15559 89
all 15560
spec 2229 1 3651
spec 2228 5 15562
imp 2569 89
all 15564
imp 15565 89
spec 15564 1 3651
= 5004 2235
imp 2234 15568
imp 2242 1349
imp 15570 89
imp 15569 15571
imp 15572 89
imp 15573 15560
imp 15574 89
spec 2386 5 3651
mp 15573 3651 3651
mp 15559 15577 3651
intro 15578
mp 15575 15576 15579
intro 15580
mp 2388 15567 15581
intro 15582
mp 15566 3651 15583
intro 15584
gen 15585
mp 15561 15563 15586
intro 15587
dne 15588
mp 15536 3651 15589
intro 15590
gen 15591
mp 15516 15535 15592
intro 15593
dne 15594
gen 15595
gen 15596
mp 2280 15500 15597
intro 15598
= 13435 17
imp 15600 89
all 15601
imp 15602 89
imp 15603 191
= 25 261
imp 15605 89
all 15606
imp 15607 89
= 1220 505
= 1089 2111
imp 15610 89
all 15611
imp 15612 89
+ 2116 240
= 17 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 15613 15619
imp 15620 89
imp 15621 89
imp 2108 15622
imp 15623 89
imp 15624 89
imp 372 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 1318
imp 15634 89
imp 15635 89
imp 15609 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15608 15650
imp 15651 89
imp 15604 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
all 15657
imp 2229 15658
all 15659
imp 635 191
= 25 0
imp 15662 89
all 15663
imp 15664 89
= 1220 0
= 1089 359
imp 15667 89
all 15668
imp 15669 89
+ 364 240
= 17 15671
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15670 15676
imp 15677 89
imp 15678 89
imp 462 15679
imp 15680 89
imp 15681 89
imp 372 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 1318
imp 15691 89
imp 15692 89
imp 15666 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15665 15707
imp 15708 89
imp 15661 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
all 15714
ind 2229
imp 639 1800
imp 216 89
all 15718
imp 15719 89
imp 15690 1860
imp 15721 89
imp 15722 89
imp 5728 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15720 15737
imp 15738 89
imp 15717 15739
imp 15740 89
spec 15712 0 3651
imp 639 15741
spec 1883 0 3651
spec 15743 1 15744
imp 9556 639
imp 97 15746
spec 210 0 3651
spec 15747 1 15748
spec 97 1 3651
mp 97 15749 15750
refl 0
law 15752
subst 191 0 1 3651 15753
mp 191 3651 15754
intro 15755
mp 9556 15751 15756
mp 639 15745 15757
mp 15741 15742 15758
intro 15759
mp 15714 3651 15760
intro 15761
imp 639 1658
imp 15690 2068
imp 15764 89
imp 15765 89
imp 5728 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15720 15780
imp 15781 89
imp 15763 15782
imp 15783 89
spec 15712 51 3651
subst 3654 1 0 3651 3691
spec 1749 0 3651
subst 15784 0 1 15786 15787
mp 15784 15785 15788
intro 15789
mp 15714 3651 15790
intro 15791
mp 192 15762 15792
intro 15793
dne 15794
gen 15795
mp 15715 15716 15796
spec 198 1 3651
mp 192 15798 3651
= 2161 112
imp 15800 89
all 15801
imp 15802 89
imp 15803 191
= 113 238
imp 15805 89
all 15806
imp 15807 89
= 1355 1065
imp 2195 1449
imp 15810 89
imp 15811 89
imp 15809 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15808 15826
imp 15827 89
imp 15804 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 12677 191
= 1220 541
imp 1391 1318
imp 15836 89
imp 15837 89
imp 15835 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 14261 15852
imp 15853 89
imp 15834 15854
imp 15855 89
imp 15856 89
all 15857
= 1089 17
imp 15859 89
all 15860
imp 15861 89
imp 15862 191
= 1220 945
imp 1584 1318
imp 15865 89
imp 15866 89
imp 15864 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 7107 15881
imp 15882 89
imp 15863 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
spec 15888 1 3651
= 1983 127
imp 15890 89
all 15891
imp 15892 89
imp 15893 191
= 128 241
imp 15895 89
all 15896
imp 15897 89
= 1548 1265
imp 2024 1611
imp 15900 89
imp 15901 89
imp 15899 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15898 15916
imp 15917 89
imp 15894 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
= 1089 261
imp 15924 89
all 15925
imp 15926 89
imp 15927 191
= 2100 945
imp 1584 2139
imp 15930 89
imp 15931 89
imp 15929 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 2647 15946
imp 15947 89
imp 15928 15948
imp 15949 89
imp 15950 89
all 15951
imp 11926 89
all 15953
imp 15954 89
spec 15955 6 3651
= 9220 240
imp 15957 89
all 15958
imp 15959 89
imp 15960 191
= 2509 505
imp 15962 89
all 15963
imp 15964 89
= 2514 1230
imp 9254 2656
imp 15967 89
imp 15968 89
imp 15966 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15965 15983
imp 15984 89
imp 15961 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15893 216
imp 1608 2031
imp 15992 89
imp 15993 89
imp 2024 15994
imp 15995 89
imp 15996 89
imp 15899 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 15898 16011
imp 16012 89
imp 15991 16013
imp 16014 89
spec 15988 8 3651
= 9220 5
imp 16017 89
all 16018
imp 16019 89
= 18 0
imp 16020 16021
= 8 505
imp 16023 89
all 16024
imp 16025 89
= 1802 1230
* 59 2489
= 16028 17
imp 16029 89
imp 1189 16030
imp 16031 89
imp 16032 89
imp 1851 16033
imp 16034 89
imp 16035 89
imp 9254 16036
imp 16037 89
imp 16038 89
imp 16027 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16026 16053
imp 16054 89
imp 16022 16055
imp 16056 89
subst 7353 112 168 3651 7786
= 1089 112
imp 16059 89
all 16060
imp 16061 89
imp 16062 1349
= 113 240
imp 16064 89
all 16065
imp 16066 89
= 1355 945
imp 1584 1424
imp 16069 89
imp 16070 89
imp 16068 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16067 16085
imp 16086 89
imp 16063 16087
imp 16088 89
= 3300 127
imp 16090 89
all 16091
imp 16092 89
imp 16093 2316
= 128 377
imp 16095 89
all 16096
imp 16097 89
= 1548 978
imp 3334 2327
imp 16100 89
imp 16101 89
imp 16099 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16098 16116
imp 16117 89
imp 16094 16118
imp 16119 89
= 3300 238
imp 16121 89
all 16122
imp 16123 89
imp 16124 191
= 1921 978
imp 3334 1960
imp 16127 89
imp 16128 89
imp 16126 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 14483 16143
imp 16144 89
imp 16125 16145
imp 16146 89
= 9220 238
imp 16148 89
all 16149
imp 16150 89
imp 16151 15662
= 239 505
imp 16153 89
all 16154
imp 16155 89
= 1921 1230
+ 377 127
* 59 16158
= 16159 17
imp 16160 89
imp 1189 16161
imp 16162 89
imp 16163 89
imp 1957 16164
imp 16165 89
imp 16166 89
imp 9254 16167
imp 16168 89
imp 16169 89
imp 16157 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16156 16184
imp 16185 89
imp 16152 16186
imp 16187 89
imp 16147 16188
imp 16120 16189
= 1066 240
imp 16191 89
all 16192
imp 16193 89
imp 16194 1349
= 2509 541
imp 16196 89
all 16197
imp 16198 89
= 2514 1079
imp 1118 2542
imp 16201 89
imp 16202 89
imp 16200 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16199 16217
imp 16218 89
imp 16195 16219
imp 16220 89
= 1066 241
imp 16222 89
all 16223
imp 16224 89
imp 16225 191
= 6290 1079
imp 1118 6330
imp 16228 89
imp 16229 89
imp 16227 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 14537 16244
imp 16245 89
imp 16226 16246
imp 16247 89
= 9308 241
imp 16249 89
all 16250
imp 16251 89
imp 16252 216
= 1089 1065
imp 16254 89
all 16255
imp 16256 89
= 6290 1364
imp 4760 2031
imp 16259 89
imp 16260 89
imp 9338 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16257 16278
imp 16279 89
imp 16253 16280
imp 16281 89
imp 16248 16282
imp 16221 16283
all 16284
imp 5950 1349
= 113 945
imp 16287 89
all 16288
imp 16289 89
= 1355 1222
imp 6834 1424
imp 16292 89
imp 16293 89
imp 16291 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16290 16308
imp 16309 89
imp 16286 16310
imp 16311 89
= 4544 261
imp 16313 89
all 16314
imp 16315 89
imp 16316 191
= 2100 1222
imp 6834 2139
imp 16319 89
imp 16320 89
imp 16318 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 6187 16335
imp 16336 89
imp 16317 16337
imp 16338 89
+ 4053 1
= 16340 261
imp 16341 89
all 16342
imp 16343 89
imp 16344 216
= 2100 1557
imp 10559 2198
imp 16347 89
imp 16348 89
imp 16346 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 5945 16363
imp 16364 89
imp 16345 16365
imp 16366 89
imp 16339 16367
imp 16312 16368
all 16369
all 16370
spec 2224 127 3651
spec 16371 17 16372
spec 16285 5 16373
spec 16190 1 16374
mp 16089 16375 3651
mp 15950 16376 3651
subst 16057 168 112 16058 16377
mp 16015 16016 16378
intro 16379
mp 15990 3651 16380
intro 16381
gen 16382
mp 15952 15956 16383
intro 16384
dne 16385
mp 15923 3651 16386
intro 16387
gen 16388
mp 15858 15889 16389
intro 16390
dne 16391
mp 15833 3651 16392
intro 16393
gen 16394
mp 196 15799 16395
intro 16396
dne 16397
mp 15657 3651 16398
intro 16399
= 13430 5
imp 16401 89
all 16402
imp 16403 89
imp 16404 1658
= 8 168
imp 16406 89
all 16407
imp 16408 89
= 1802 241
= 1089 4055
imp 16411 89
all 16412
imp 16413 89
+ 4060 240
= 17 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16414 16420
imp 16421 89
imp 16422 89
imp 5735 16423
imp 16424 89
imp 16425 89
imp 372 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 2068
imp 16435 89
imp 16436 89
imp 16410 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16409 16451
imp 16452 89
imp 16405 16453
imp 16454 89
spec 15655 51 3651
= 13435 5
imp 16457 89
all 16458
imp 16459 89
imp 16460 1658
= 8 261
imp 16462 89
all 16463
imp 16464 89
= 1802 505
imp 15633 2068
imp 16467 89
imp 16468 89
imp 16466 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16465 16483
imp 16484 89
imp 16461 16485
imp 16486 89
spec 1749 6 3651
subst 16487 0 1 15786 16488
mp 16455 16456 16489
intro 16490
mp 15657 3651 16491
intro 16492
mp 192 16400 16493
intro 16494
dne 16495
gen 16496
intro 16497
gen 16498
mp 15660 15797 16499
mp 2230 15599 16500
intro 16501
imp 12402 89
= 17 112
imp 16504 89
imp 4985 89
imp 16506 12681
imp 891 16507
spec 210 17 3651
spec 16508 112 16509
mp 1354 16510 9510
subst 4521 17 112 3651 4950
mp 12402 3651 16512
intro 16513
mp 16505 16511 16514
imp 1987 16021
imp 1957 16033
imp 16517 89
imp 16518 89
imp 2024 16519
imp 16520 89
imp 16521 89
imp 1989 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 245 16536
imp 16537 89
imp 16516 16538
imp 16539 89
imp 1915 1349
imp 1957 1421
imp 16542 89
imp 16543 89
imp 1584 16544
imp 16545 89
imp 16546 89
imp 1922 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 1920 16561
imp 16562 89
imp 16541 16563
imp 16564 89
+ 238 5
= 16566 240
imp 3304 14946
imp 3334 15121
imp 16569 89
imp 16570 89
imp 3310 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 3309 16585
imp 16586 89
imp 16568 16587
imp 16588 89
= 3300 241
imp 16590 89
all 16591
imp 16592 89
imp 16593 191
= 1089 377
imp 16595 89
all 16596
imp 16597 89
= 6290 978
imp 3334 6330
imp 16600 89
imp 16601 89
imp 16599 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16598 16616
imp 16617 89
imp 16594 16618
imp 16619 89
= 113 0
imp 9224 16621
* 59 10870
= 16623 17
imp 16624 89
imp 1189 16625
imp 16626 89
imp 16627 89
imp 4760 16628
imp 16629 89
imp 16630 89
imp 9254 16631
imp 16632 89
imp 16633 89
imp 9230 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 9229 16648
imp 16649 89
imp 16622 16650
imp 16651 89
imp 16620 16652
imp 16589 16653
imp 16567 16654
+ 241 17
= 16656 377
= 1066 505
imp 16658 89
all 16659
imp 16660 89
imp 16661 191
= 3300 541
imp 16663 89
all 16664
imp 16665 89
= 3456 1079
imp 1118 6426
imp 16668 89
imp 16669 89
imp 16667 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16666 16684
imp 16685 89
imp 16662 16686
imp 16687 89
= 9308 505
imp 16689 89
all 16690
imp 16691 89
imp 16692 216
= 3300 1065
imp 16694 89
all 16695
imp 16696 89
= 3456 1364
imp 3493 2031
imp 16699 89
imp 16700 89
imp 9338 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16697 16718
imp 16719 89
imp 16693 16720
imp 16721 89
imp 16688 16722
imp 7375 16723
imp 16657 16724
all 16725
+ 505 17
= 16727 541
imp 6804 1349
imp 6834 2450
imp 16730 89
imp 16731 89
imp 6810 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 6809 16746
imp 16747 89
imp 16729 16748
imp 16749 89
= 4544 1065
imp 16751 89
all 16752
imp 16753 89
imp 16754 191
= 1066 945
imp 16756 89
all 16757
imp 16758 89
= 5782 1222
imp 6834 5896
imp 16761 89
imp 16762 89
imp 16760 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16759 16777
imp 16778 89
imp 16755 16779
imp 16780 89
= 16340 1065
imp 16782 89
all 16783
imp 16784 89
imp 16785 216
= 1066 1265
imp 16787 89
all 16788
imp 16789 89
= 5782 1557
imp 5818 2031
imp 16792 89
imp 16793 89
imp 10559 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16790 16811
imp 16812 89
imp 16786 16813
imp 16814 89
imp 16781 16815
imp 16750 16816
imp 16728 16817
all 16818
all 16819
= 1885 945
= 4647 127
imp 16822 89
all 16823
imp 16824 89
imp 16825 1349
= 128 978
imp 16827 89
all 16828
imp 16829 89
= 1548 1127
imp 6904 1890
imp 16832 89
imp 16833 89
imp 16831 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16830 16848
imp 16849 89
imp 16826 16850
imp 16851 89
= 4647 238
imp 16853 89
all 16854
imp 16855 89
imp 16856 191
= 239 978
imp 16858 89
all 16859
imp 16860 89
= 1921 1127
imp 6904 1960
imp 16863 89
imp 16864 89
imp 16862 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16861 16879
imp 16880 89
imp 16857 16881
imp 16882 89
= 10148 238
imp 16884 89
all 16885
imp 16886 89
imp 16887 216
= 239 1230
imp 16889 89
all 16890
imp 16891 89
= 1921 1128
imp 10183 2034
imp 16894 89
imp 16895 89
imp 16893 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16892 16910
imp 16911 89
imp 16888 16912
imp 16913 89
imp 16883 16914
imp 16852 16915
imp 16821 16916
all 16917
all 16918
all 16919
spec 2062 127 3651
spec 16920 112 16921
spec 16820 1 16922
spec 16726 17 16923
spec 16655 5 16924
mp 2096 16925 3651
mp 9170 16926 3651
mp 16565 16927 3651
mp 16540 3651 16928
intro 16929
gen 16930
mp 2098 16515 16931
intro 16932
dne 16933
mp 2219 3651 16934
intro 16935
= 1 18
= 13 51
= 401 112
imp 16939 89
all 16940
imp 16941 89
imp 16942 1658
= 113 112
imp 16944 89
all 16945
imp 16946 89
= 1355 377
imp 1415 1725
imp 16949 89
imp 16950 89
imp 1257 16951
imp 16952 89
imp 16953 89
imp 16948 16954
imp 16955 89
imp 16956 89
all 16957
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
imp 16947 16968
imp 16969 89
imp 16943 16970
imp 16971 89
imp 16942 1349
imp 1257 1424
imp 16974 89
imp 16975 89
imp 16948 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16947 16990
imp 16991 89
imp 16973 16992
imp 16993 89
= 239 127
imp 16995 89
all 16996
imp 16997 89
imp 16998 2316
= 128 127
imp 17000 89
all 17001
imp 17002 89
= 1548 541
imp 1391 2327
imp 17005 89
imp 17006 89
imp 17004 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17003 17021
imp 17022 89
imp 16999 17023
imp 17024 89
imp 16998 191
imp 1391 1611
imp 17027 89
imp 17028 89
imp 17004 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17003 17043
imp 17044 89
imp 17026 17045
imp 17046 89
imp 17047 3649
imp 17025 17048
= 1089 240
imp 17050 89
all 17051
imp 17052 89
imp 17053 1349
= 2509 240
imp 17055 89
all 17056
imp 17057 89
= 2514 945
imp 1584 2542
imp 17060 89
imp 17061 89
imp 17059 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17058 17076
imp 17077 89
imp 17054 17078
imp 17079 89
imp 17053 191
imp 1584 2656
imp 17082 89
imp 17083 89
imp 17059 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17058 17098
imp 17099 89
imp 17081 17100
imp 17101 89
imp 17102 104
imp 17080 17103
all 17104
imp 6550 1349
= 113 377
imp 17107 89
all 17108
imp 17109 89
= 1355 978
imp 3334 1424
imp 17112 89
imp 17113 89
imp 17111 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17110 17128
imp 17129 89
imp 17106 17130
imp 17131 89
imp 6550 191
imp 3334 1449
imp 17134 89
imp 17135 89
imp 17111 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17110 17150
imp 17151 89
imp 17133 17152
imp 17153 89
imp 17154 104
imp 17132 17155
all 17156
all 17157
spec 1475 17 3651
spec 17158 17 17159
spec 17105 5 17160
spec 17049 51 17161
subst 2348 112 17 3651 3651
mp 16994 17162 17163
spec 2089 17 3651
mp 16972 17164 17165
subst 11893 5 51 17166 11936
= 476 51
imp 1981 191
imp 1915 17169
spec 11929 168 11930
spec 17170 1 17171
subst 7353 112 17 3651 7786
spec 92 168 3651
subst 6516 17 112 17173 17174
mp 2094 17172 17175
mp 2160 17176 3651
subst 3654 1 0 17177 3691
subst 17168 0 1 17178 14152
subst 16938 51 5 17167 17179
refl 8
law 17181
subst 16937 8 51 17180 17182
imp 6516 1658
= 1921 127
imp 1957 1725
imp 17186 89
imp 17187 89
imp 1695 17188
imp 17189 89
imp 17190 89
imp 17185 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 12681 17205
imp 17206 89
imp 17184 17207
imp 17208 89
= 261 193
subst 17210 17 112 17173 9406
spec 2089 168 3651
subst 17209 168 261 17211 17212
subst 9192 51 8 17183 17213
mp 2219 3651 17214
intro 17215
mp 16503 16936 17216
intro 17217
dne 17218
mp 2219 3651 17219
intro 17220
= 13 0
= 2 0
= 113 261
imp 17224 89
all 17225
imp 17226 89
imp 891 7055
imp 1542 17228
imp 108 3455
imp 11899 17230
all 17231
spec 125 261 3651
spec 17232 17 17233
spec 17229 168 17234
mp 1348 17235 3651
spec 102 17 3651
mp 17227 17236 17237
mp 2094 17172 17238
mp 2160 17239 3651
subst 3654 1 0 17240 3691
add0 0
law 17242
subst 17223 0 1 17241 17243
subst 17222 0 5 11937 17244
subst 16937 8 0 17245 17182
imp 9373 1800
imp 2024 1860
imp 17248 89
imp 17249 89
imp 9379 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 9378 17264
imp 17265 89
imp 17247 17266
imp 17267 89
imp 9373 17268
spec 1883 261 3651
spec 17269 168 17270
mp 2165 17271 11986
subst 9192 0 8 17246 17272
mp 2219 3651 17273
intro 17274
mp 9505 17221 17275
intro 17276
dne 17277
intro 17278
intro 17279
gen 17280
gen 17281
gen 17282
gen 17283
mp 2225 16502 17284
intro 17285
imp 14211 1658
= 25 17
imp 17288 89
all 17289
imp 17290 89
= 1220 240
imp 1292 1725
imp 17293 89
imp 17294 89
imp 1827 17295
imp 17296 89
imp 17297 89
imp 17292 17298
imp 17299 89
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17291 17312
imp 17313 89
imp 17287 17314
imp 17315 89
* 52 51
= 17317 1
= 5044 5
= 6721 17
= 1720 5
imp 17321 16972
imp 473 17322
imp 610 17323
imp 610 17324
imp 17320 17325
= 5699 112
imp 16998 1658
imp 1608 1725
imp 17329 89
imp 17330 89
imp 1391 17331
imp 17332 89
imp 17333 89
imp 17004 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17003 17348
imp 17349 89
imp 17328 17350
imp 17351 89
imp 1721 17352
imp 473 17353
imp 1538 17354
imp 13023 17355
imp 17327 17356
all 17357
= 2700 127
imp 17053 1658
imp 2539 1725
imp 17361 89
imp 17362 89
imp 1584 17363
imp 17364 89
imp 17365 89
imp 17059 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17058 17380
imp 17381 89
imp 17360 17382
imp 17383 89
imp 1721 17384
imp 473 17385
imp 1851 17386
imp 1695 17387
imp 17359 17388
all 17389
all 17390
= 3300 377
imp 17392 89
all 17393
imp 17394 89
imp 17395 1658
= 1073 377
imp 17397 89
all 17398
imp 17399 89
= 1078 978
imp 1155 1725
imp 17402 89
imp 17403 89
imp 3334 17404
imp 17405 89
imp 17406 89
imp 17401 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17400 17421
imp 17422 89
imp 17396 17423
imp 17424 89
imp 1721 17425
imp 1189 17426
imp 1292 17427
imp 1827 17428
imp 17292 17429
all 17430
all 17431
all 17432
= 1066 541
imp 17434 89
all 17435
imp 17436 89
imp 17437 1071
= 2417 541
imp 17439 89
all 17440
imp 17441 89
= 2422 1079
imp 2447 1195
imp 17444 89
imp 17445 89
imp 1118 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17442 17463
imp 17464 89
imp 17438 17465
imp 17466 89
imp 1294 17467
imp 1189 17468
imp 1415 17469
imp 1257 17470
imp 16948 17471
all 17472
all 17473
all 17474
all 17475
= 4544 377
imp 17477 89
all 17478
imp 17479 89
imp 17480 1071
= 1073 945
imp 17482 89
all 17483
imp 17484 89
= 1078 1222
imp 6834 1198
imp 17487 89
imp 17488 89
imp 17486 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17485 17503
imp 17504 89
imp 17481 17505
imp 17506 89
imp 1294 17507
imp 1189 17508
imp 1292 17509
imp 1391 17510
imp 15835 17511
all 17512
all 17513
all 17514
all 17515
all 17516
spec 1652 5 3651
spec 17517 5 17518
spec 17476 51 17519
spec 17433 0 17520
spec 17391 1 17521
spec 17358 1 17522
spec 17326 51 17523
add0 5
law 17525
mp 17319 17524 17526
mp 1027 17527 3651
mp 1027 17528 3651
mp 631 17529 3651
* 7875 51
= 17531 1
= 17531 52
refl 17317
law 17534
subst 17533 52 1 8314 17535
subst 17532 52 1 8314 17536
mp 17318 17530 17537
mp 17316 3651 17538
intro 17539
gen 17540
mp 1059 12940 17541
intro 17542
dne 17543
gen 17544
mp 2090 17286 17545
intro 17546
imp 9224 16021
imp 4760 16033
imp 17549 89
imp 17550 89
imp 9254 17551
imp 17552 89
imp 17553 89
imp 9230 17554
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
imp 9229 17568
imp 17569 89
imp 17548 17570
imp 17571 89
imp 16692 4976
* 59 2400
= 17574 17
imp 17575 89
imp 1189 17576
imp 17577 89
imp 17578 89
imp 3493 17579
imp 17580 89
imp 17581 89
imp 9338 17582
imp 17583 89
imp 17584 89
imp 16698 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 16697 17599
imp 17600 89
imp 17573 17601
imp 17602 89
imp 16785 5728
* 59 2395
= 17605 17
imp 17606 89
imp 1189 17607
imp 17608 89
imp 17609 89
imp 5818 17610
imp 17611 89
imp 17612 89
imp 10559 17613
imp 17614 89
imp 17615 89
imp 16791 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 16790 17630
imp 17631 89
imp 17604 17632
imp 17633 89
* 241 1
* 1163 17635
* 17636 1802
= 17637 9668
+ 13759 1
= 17639 4055
imp 17640 89
all 17641
imp 17642 89
+ 4060 9665
= 17 17644
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 17643 17649
imp 17650 89
imp 17651 89
imp 5735 17652
imp 17653 89
imp 17654 89
imp 372 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
+ 13785 1
= 17664 2111
imp 17665 89
all 17666
imp 17667 89
+ 2116 9666
= 17 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17668 17674
imp 17675 89
imp 17676 89
imp 2108 17677
imp 17678 89
imp 17679 89
imp 372 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
+ 505 241
= 17689 1065
+ 1065 505
= 17691 1265
imp 2108 4130
imp 17693 89
imp 17694 89
imp 372 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
* 9668 1
* 17704 2025
= 17705 9665
= 2025 0
imp 10152 17707
* 59 3785
= 17709 17
imp 17710 89
imp 1189 17711
imp 17712 89
imp 17713 89
imp 4585 17714
imp 17715 89
imp 17716 89
imp 10183 17717
imp 17718 89
imp 17719 89
imp 10159 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 10158 17734
imp 17735 89
imp 17708 17736
imp 17737 89
imp 17706 17738
imp 17703 17739
imp 10118 17740
imp 10145 17741
imp 17692 17742
+ 1265 1065
= 17744 1230
= 401 1932
imp 17746 89
all 17747
imp 17748 89
+ 1937 112
= 17 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17749 17755
imp 17756 89
imp 17757 89
imp 1929 17758
imp 17759 89
imp 17760 89
imp 372 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
= 16028 9666
= 2489 0
imp 10218 17771
* 59 4298
= 17773 17
imp 17774 89
imp 1189 17775
imp 17776 89
imp 17777 89
imp 4689 17778
imp 17779 89
imp 17780 89
imp 10249 17781
imp 17782 89
imp 17783 89
imp 10225 17784
imp 17785 89
imp 17786 89
all 17787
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
imp 10224 17798
imp 17799 89
imp 17772 17800
imp 17801 89
imp 17770 17802
imp 17769 17803
imp 4760 17804
imp 10308 17805
imp 17745 17806
all 17807
+ 1230 1265
= 17809 1364
= 401 1999
imp 17811 89
all 17812
imp 17813 89
+ 2004 112
= 17 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 17814 17820
imp 17821 89
imp 17822 89
imp 1996 17823
imp 17824 89
imp 17825 89
imp 372 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
= 2400 0
imp 10321 17835
* 59 4403
= 17837 17
imp 17838 89
imp 1189 17839
imp 17840 89
imp 17841 89
imp 4823 17842
imp 17843 89
imp 17844 89
imp 10363 17845
imp 17846 89
imp 17847 89
imp 10328 17848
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
imp 17859 89
all 17860
imp 17861 89
imp 10327 17862
imp 17863 89
imp 17836 17864
imp 17865 89
imp 17575 17866
imp 17834 17867
imp 3493 17868
imp 9338 17869
imp 17810 17870
all 17871
all 17872
= 2395 0
imp 10435 17874
* 59 6299
= 17876 17
imp 17877 89
imp 1189 17878
imp 17879 89
imp 17880 89
imp 10503 17881
imp 17882 89
imp 17883 89
imp 10479 17884
imp 17885 89
imp 17886 89
imp 10443 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 10441 17901
imp 17902 89
imp 17875 17903
imp 17904 89
imp 17606 17905
imp 1189 17906
imp 5818 17907
imp 10559 17908
imp 16791 17909
all 17910
all 17911
all 17912
imp 10571 1071
imp 10639 1195
imp 17915 89
imp 17916 89
imp 10615 17917
imp 17918 89
imp 17919 89
imp 10579 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 10577 17934
imp 17935 89
imp 17914 17936
imp 17937 89
imp 1294 17938
imp 1189 17939
imp 4585 17940
imp 10183 17941
imp 10159 17942
all 17943
all 17944
all 17945
all 17946
= 1220 1091
= 10678 377
imp 17949 89
all 17950
imp 17951 89
imp 17952 1071
= 1073 3458
imp 17954 89
all 17955
imp 17956 89
= 1078 4654
imp 10726 1198
imp 17959 89
imp 17960 89
imp 17958 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17957 17975
imp 17976 89
imp 17953 17977
imp 17978 89
imp 1294 17979
imp 1189 17980
imp 1292 17981
imp 10249 17982
imp 17948 17983
all 17984
all 17985
all 17986
all 17987
all 17988
spec 1652 1065 3651
spec 17989 505 17990
spec 17947 1802 17991
spec 17913 241 17992
spec 17873 9668 17993
spec 17808 1163 17994
spec 17743 17635 17995
= 17691 1
+ 505 240
s 17998
+ 1065 377
s 18000
= 18001 193
refl 17999
law 18003
subst 18002 17998 541 3651 18004
+ 240 377
+ 51 18006
+ 51 18007
= 1 18001
= 18001 1
+ 18007 51
+ 377 541
+ 51 18012
+ 18013 51
= 18014 1
+ 18006 51
+ 51 18016
+ 18012 51
+ 51 18018
= 18019 476
= 18018 1
+ 240 7870
+ 377 476
+ 51 1073
= 18023 18024
+ 541 8
+ 5 2417
= 18026 18027
all 18028
spec 34 240 3651
spec 18029 51 18030
spec 18025 377 18031
+ 240 3030
+ 377 3032
= 18034 1073
refl 18033
law 18036
subst 18035 3030 7870 7900 18037
+ 18012 1
+ 377 2417
= 18039 18040
+ 9853 1
= 18042 18026
all 18043
spec 23 240 3651
spec 18044 377 18045
spec 18041 51 18046
subst 18021 18033 18022 18038 18047
subst 18021 18022 18007 18032 18048
refl 18017
law 18050
subst 18020 18016 18007 18049 18051
+ 18013 1
+ 51 18039
= 18053 18054
spec 10944 18006 10945
spec 18055 51 18056
subst 18015 18017 18008 18052 18057
s 18007
= 1 18014
+ 18007 0
s 18061
+ 18013 0
s 18063
= 18064 193
add0 18007
law 18066
refl 18062
law 18068
subst 18065 18061 18007 18067 18069
addS 18007 0
law 18071
subst 18015 18062 18059 18070 18072
refl 18011
law 18074
subst 18060 18011 18059 18073 18075
= 18000 1
+ 7870 240
+ 7872 377
= 18079 1
+ 51 2489
+ 51 2400
= 18082 476
spec 7898 240 7899
refl 18081
law 18085
subst 18083 2489 18006 18084 18086
+ 7872 1
+ 51 2417
= 18088 18089
spec 10944 377 10945
spec 18090 240 18091
subst 18080 18081 18007 18087 18092
= 18000 8326
= 1065 1
= 1 3032
= 3032 1
= 9903 193
add0 377
law 18099
refl 8340
law 18101
subst 18098 3613 377 18100 18102
addS 377 0
law 18104
subst 18097 8340 505 18103 18105
refl 3030
law 18107
subst 18096 3030 505 18106 18108
subst 18095 3030 7870 7900 18109
refl 17998
law 18111
subst 18094 505 7870 18110 18112
subst 18077 18078 18007 18093 18113
subst 18002 17998 18007 18114 18004
subst 18010 18059 18011 18076 18115
subst 18010 18011 18008 18058 18116
subst 18009 17999 18008 18117 18004
+ 7870 8308
+ 7872 7870
= 18120 1
+ 377 8308
+ 51 18122
+ 541 7870
+ 51 18124
= 18125 476
= 18124 1
+ 541 476
= 18128 18089
+ 945 8
+ 5 3805
= 18130 18131
all 18132
spec 34 377 3651
spec 18133 51 18134
spec 18129 240 18135
subst 18127 18081 18007 18087 18136
refl 18123
law 18138
subst 18126 18122 18007 18137 18139
spec 18090 8308 18091
subst 18121 18123 18008 18140 18141
+ 7870 241
+ 7872 505
= 18144 18088
refl 18143
law 18146
subst 18145 241 8308 8353 18147
+ 1 505
= 17691 18149
refl 17689
law 18151
subst 18150 505 7870 18110 18152
subst 17997 18143 18119 18148 18153
subst 17997 18119 18008 18142 18154
subst 17997 18008 17999 18118 18155
subst 17997 17999 1065 18005 18156
mp 17690 17996 18157
mp 10118 18158 11091
* 1364 112
s 18160
+ 18161 1
= 18162 1932
imp 18163 89
all 18164
imp 18165 89
+ 1937 18160
= 17 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18166 18172
imp 18173 89
imp 18174 89
imp 1929 18175
imp 18176 89
imp 18177 89
imp 372 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 9591 18186
spec 1056 377 3651
spec 18187 5 18188
mp 1415 18189 3651
mp 17688 18159 18190
spec 9081 1 9082
mp 9535 18192 3651
mp 17663 18191 18193
* 9668 1163
* 18195 2025
= 18196 1
* 5 17635
* 18198 127
* 505 18199
* 1163 1
* 18201 112
* 241 18202
+ 18200 18203
* 17 1163
* 18205 240
* 1065 18206
* 9669 127
* 505 18208
+ 18207 18209
= 18210 1
* 505 17
+ 18212 7335
* 1065 112
+ 18214 7337
* 193 112
= 18215 18216
= 1 945
= 1 18000
subst 18219 17998 541 3651 18112
refl 541
law 18221
subst 18218 541 17998 18220 18222
= 18215 1
+ 8364 4081
+ 17 18225
+ 17 18226
* 17999 17
* 18001 112
= 1 18229
= 18229 1
* 18008 17
+ 51 18013
* 18233 112
= 18234 1
* 18007 17
+ 5012 18236
* 18013 112
+ 8474 18238
= 18239 1
+ 17 18236
+ 112 18238
= 18242 113
= 18238 1
* 18006 17
+ 5012 18245
* 18012 112
+ 8474 18247
= 18248 1
+ 17 18245
+ 112 18247
= 18251 113
= 18247 1
+ 8472 3928
+ 8475 3938
= 18255 1
+ 8364 3928
+ 8418 3938
+ 8418 1
= 18258 18259
refl 18257
law 18261
subst 18260 3928 4081 7930 18262
+ 1 3938
= 18255 18264
refl 18254
law 18266
subst 18265 8472 8364 8481 18267
subst 18256 18257 18225 18263 18268
* 18012 1
+ 3967 7927
= 18270 18271
spec 9857 377 9858
spec 18272 17 18273
subst 18253 18254 18225 18269 18274
refl 18250
law 18276
subst 18252 18245 18225 18275 18277
+ 1 18247
= 18248 18279
refl 18246
law 18281
subst 18280 5012 17 8487 18282
subst 18249 18250 18226 18278 18283
* 18013 1
+ 55 18270
= 18285 18286
spec 5024 18006 5025
spec 18287 17 18288
subst 18244 18246 18226 18284 18289
refl 18241
law 18291
subst 18243 18236 18226 18290 18292
+ 1 18238
= 18239 18294
refl 18237
law 18296
subst 18295 5012 17 8487 18297
subst 18240 18241 18227 18293 18298
* 18233 1
+ 55 18285
= 18300 18301
spec 5024 18007 5025
spec 18302 17 18303
subst 18235 18237 18227 18299 18304
= 18229 2914
refl 18228
law 18307
subst 18306 17999 18008 18117 18308
subst 18231 18232 18227 18305 18309
subst 18230 18228 18227 18310 18308
+ 17 4081
+ 18312 8416
+ 112 11548
+ 18314 8419
= 18315 1
+ 4081 8416
+ 17 18317
+ 11548 8419
+ 112 18319
= 18320 113
= 18319 1
+ 4081 8364
+ 17 18323
+ 11548 8418
+ 112 18325
= 18326 113
+ 11548 1
+ 1 11548
= 18328 18329
spec 15 4081 3651
spec 18330 8364 18331
refl 18324
law 18333
subst 18327 18323 18225 18332 18334
+ 11548 113
+ 112 18328
= 18336 18337
* 127 945
+ 18339 8
+ 18339 1
+ 5 18341
= 18340 18342
all 18343
spec 34 4081 3651
spec 18344 17 18345
spec 18338 8364 18346
subst 18322 18324 18226 18335 18347
refl 18318
law 18349
subst 18321 18317 18226 18348 18350
+ 18314 1
= 18352 18337
+ 8458 1
+ 127 8
= 18354 18355
all 18356
spec 23 17 3651
spec 18357 4081 18358
spec 18353 8416 18359
subst 18316 18318 18227 18351 18360
+ 18312 7335
+ 18314 7337
= 18363 18352
refl 18362
law 18365
subst 18364 7335 8416 8502 18366
+ 1 7337
= 18215 18368
= 18214 1
* 7870 17
* 7872 112
= 18372 1
+ 5012 3928
+ 8474 3938
= 18375 1
+ 17 3928
+ 112 3938
= 18378 113
refl 18377
law 18380
subst 18379 3928 4081 7930 18381
= 18375 18264
refl 18374
law 18384
subst 18383 5012 17 8487 18385
subst 18376 18377 18312 18382 18386
spec 7977 17 7978
subst 18373 18374 18312 18387 18388
= 18214 2914
refl 18212
law 18391
subst 18390 505 7870 18110 18392
subst 18370 18371 18312 18389 18393
refl 18213
law 18395
subst 18369 18212 18312 18394 18396
subst 18224 18362 18313 18367 18397
subst 18224 18313 18227 18361 18398
subst 18224 18227 18228 18311 18399
subst 18217 17998 541 18223 18400
* 1065 1
+ 18402 18209
= 18403 18215
= 1 18206
= 3435 541
imp 6804 1071
imp 6834 17446
imp 18408 89
imp 18409 89
imp 6810 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 6809 18424
imp 18425 89
imp 18407 18426
imp 18427 89
imp 6874 10153
imp 3846 10189
imp 18430 89
imp 18431 89
imp 6904 18432
imp 18433 89
imp 18434 89
imp 6880 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 6879 18449
imp 18450 89
imp 18429 18451
imp 18452 89
= 3430 945
= 8388 112
imp 17703 18455
imp 1391 18456
imp 10980 18457
imp 18454 18458
imp 18453 18459
imp 7390 10219
imp 4359 10255
imp 18462 89
imp 18463 89
imp 6975 18464
imp 18465 89
imp 18466 89
imp 7396 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 7395 18481
imp 18482 89
imp 18461 18483
imp 18484 89
= 4527 978
= 2319 127
imp 17769 18487
imp 2539 18488
imp 11173 18489
imp 18486 18490
imp 18485 18491
all 18492
imp 7466 10322
imp 4465 10369
imp 18495 89
imp 18496 89
imp 7507 18497
imp 18498 89
imp 18499 89
imp 7472 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 7471 18514
imp 18515 89
imp 18494 18516
imp 18517 89
= 4522 1079
imp 17834 14948
imp 1155 18520
imp 1118 18521
imp 18519 18522
imp 18518 18523
all 18524
all 18525
imp 7553 10436
imp 7620 10509
imp 18528 89
imp 18529 89
imp 7596 18530
imp 18531 89
imp 18532 89
imp 7561 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 7559 18547
imp 18548 89
imp 18527 18549
imp 18550 89
imp 1189 1191
imp 2447 18552
imp 6834 18553
imp 6810 18554
imp 18551 18555
all 18556
all 18557
all 18558
imp 11276 1071
imp 11309 1195
imp 18561 89
imp 18562 89
imp 7707 18563
imp 18564 89
imp 18565 89
imp 11285 18566
imp 18567 89
imp 18568 89
all 18569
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
imp 11283 18580
imp 18581 89
imp 18560 18582
imp 18583 89
imp 3846 1295
imp 6904 18585
imp 6880 18586
imp 18584 18587
all 18588
all 18589
all 18590
all 18591
= 11348 377
imp 18593 89
all 18594
imp 18595 89
imp 18596 1071
= 1073 1119
imp 18598 89
all 18599
imp 18600 89
= 1078 4324
imp 11394 1198
imp 18603 89
imp 18604 89
imp 18602 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18601 18619
imp 18620 89
imp 18597 18621
imp 18622 89
= 1220 1090
imp 6975 1296
imp 18624 18625
imp 18623 18626
all 18627
all 18628
all 18629
all 18630
all 18631
spec 1305 541 3651
spec 18632 377 18633
spec 18592 127 18634
spec 18559 241 18635
spec 18526 17 18636
spec 18493 5 18637
spec 18460 17635 18638
mp 18428 18639 3651
= 3430 1
subst 18219 17998 18007 18114 18112
= 3430 2417
refl 3435
law 18644
subst 18643 241 8308 8353 18645
subst 18641 18122 18007 18137 18646
subst 18641 18007 17998 18642 18647
subst 18641 17998 541 3651 18648
mp 18406 18640 18649
mp 1391 18650 3651
mp 1415 18651 3651
mp 17663 18652 18193
refl 18199
law 18654
subst 18405 18199 17 18653 18655
* 505 1
+ 18214 18657
= 18658 18215
= 1 18208
= 17998 541
imp 16754 14946
imp 5818 14952
imp 18663 89
imp 18664 89
imp 6834 18665
imp 18666 89
imp 18667 89
imp 16760 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 16759 18682
imp 18683 89
imp 18662 18684
imp 18685 89
= 4647 1265
imp 18687 89
all 18688
imp 18689 89
imp 18690 1071
= 4544 978
imp 18692 89
all 18693
imp 18694 89
= 4549 1127
imp 4585 1195
imp 18697 89
imp 18698 89
imp 6904 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18695 18716
imp 18717 89
imp 18691 18718
imp 18719 89
= 18000 945
* 17704 127
= 18722 112
imp 9053 18723
imp 10118 18724
imp 10980 18725
imp 18721 18726
imp 18720 18727
= 4781 1230
imp 18729 89
all 18730
imp 18731 89
imp 18732 10153
= 4647 1079
imp 18734 89
all 18735
imp 18736 89
= 4652 1090
imp 4689 10189
imp 18739 89
imp 18740 89
imp 6975 18741
imp 18742 89
imp 18743 89
imp 18738 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18737 18758
imp 18759 89
imp 18733 18760
imp 18761 89
+ 1265 541
= 18763 978
= 1416 127
imp 9591 18765
imp 4760 18766
imp 11173 18767
imp 18764 18768
imp 18762 18769
all 18770
= 7462 1364
imp 18772 89
all 18773
imp 18774 89
imp 18775 10219
= 4781 1222
imp 18777 89
all 18778
imp 18779 89
= 4786 1119
imp 4823 10255
imp 18782 89
imp 18783 89
imp 7507 18784
imp 18785 89
imp 18786 89
imp 18781 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18780 18801
imp 18802 89
imp 18776 18803
imp 18804 89
+ 1230 945
= 18806 1079
imp 11060 2320
imp 3493 18808
imp 1118 18809
imp 18807 18810
imp 18805 18811
all 18812
all 18813
= 7549 1557
imp 18815 89
all 18816
imp 18817 89
imp 18818 10322
= 7462 1127
imp 18820 89
all 18821
imp 18822 89
= 10442 1081
imp 10503 10369
imp 18825 89
imp 18826 89
imp 7596 18827
imp 18828 89
imp 18829 89
imp 18824 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18823 18844
imp 18845 89
imp 18819 18846
imp 18847 89
imp 1189 14948
imp 5818 18849
imp 6834 18850
imp 16760 18851
imp 18848 18852
all 18853
all 18854
all 18855
= 7661 1128
imp 18857 89
all 18858
imp 18859 89
imp 18860 1071
= 7549 1090
imp 18862 89
all 18863
imp 18864 89
= 10578 3812
imp 7707 17917
imp 18867 89
imp 18868 89
imp 18866 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18865 18883
imp 18884 89
imp 18861 18885
imp 18886 89
imp 4585 1295
imp 6904 18888
imp 18696 18889
imp 18887 18890
all 18891
all 18892
all 18893
all 18894
spec 18632 505 18633
spec 18895 112 18896
spec 18856 240 18897
spec 18814 17 18898
spec 18771 1163 18899
spec 18728 1 18900
mp 18686 18901 3651
mp 18661 18902 3651
mp 1391 18903 3651
mp 17688 18904 18190
mp 9535 18905 3651
refl 18202
law 18907
subst 18660 18202 17 18906 18908
subst 18659 17 18202 18909 18396
subst 18404 17 18199 18656 18910
subst 18211 18213 9668 18401 18911
* 1 2977
* 5 2821
* 1 18914
* 240 377
* 112 18916
* 5 18917
* 1 18918
* 5 8418
* 1 18920
* 1 14052
* 127 240
* 5 18923
* 1 18924
* 127 18916
* 5 18926
* 1 18927
* 5 12028
* 1 18929
+ 18928 18930
+ 18925 18931
+ 18922 18932
+ 18921 18933
+ 18919 18934
+ 18915 18935
+ 18913 18936
= 1 18210
+ 18919 18921
+ 18915 18939
+ 18913 18940
+ 18933 18941
* 17 18916
* 5 18943
* 377 541
* 240 18945
* 17 18946
* 5 18947
+ 18948 9677
+ 18944 18949
+ 9674 18950
* 5 13241
* 17 12028
* 5 18953
* 127 18945
* 17 18955
* 5 18956
* 127 541
* 17 18958
* 5 18959
+ 18957 18960
+ 18954 18961
+ 18952 18962
+ 18951 18963
= 18964 1
+ 18921 18932
+ 18919 18966
+ 18915 18967
+ 18913 18968
+ 18922 18969
+ 18960 18950
+ 18957 18971
+ 18954 18972
+ 18952 18973
+ 9674 18974
= 18975 1
+ 18922 18968
+ 18913 18977
+ 9674 18973
+ 18952 18979
+ 18952 1
= 18980 18981
= 18979 1
+ 18922 18967
+ 18915 18984
+ 9674 18972
+ 18954 18986
+ 18954 1
= 18987 18988
= 18986 1
+ 18922 18966
+ 18919 18991
+ 9674 18971
+ 18957 18993
+ 18957 1
= 18994 18995
+ 18960 1
+ 9674 18997
+ 9674 1
+ 18960 18999
= 18998 19000
+ 9696 8
+ 5 9698
= 19002 19003
all 19004
spec 34 18922 3651
spec 19005 18921 19006
spec 19001 18932 19007
refl 18992
law 19009
subst 18996 18991 18934 19008 19010
+ 9674 18995
+ 18957 18999
= 19012 19013
spec 19005 18919 19006
spec 19014 18966 19015
subst 18990 18992 18935 19011 19016
refl 18985
law 19018
subst 18989 18984 18935 19017 19019
+ 9674 18988
+ 18954 18999
= 19021 19022
spec 19005 18915 19006
spec 19023 18967 19024
subst 18983 18985 18936 19020 19025
refl 18978
law 19027
subst 18982 18977 18936 19026 19028
+ 9674 18981
+ 18952 18999
= 19030 19031
spec 19005 18913 19006
spec 19032 18968 19033
subst 18976 18978 18937 19029 19034
+ 18932 18941
+ 18922 19036
+ 18950 18963
+ 9674 19038
= 19039 18999
= 19038 1
+ 18921 18931
+ 18919 19042
+ 18915 19043
+ 18913 19044
+ 18925 19045
+ 18960 18949
+ 18957 19047
+ 18954 19048
+ 18952 19049
+ 18944 19050
= 19051 1
+ 18925 19044
+ 18913 19053
+ 18944 19049
+ 18952 19055
= 19056 18981
= 19055 1
+ 18925 19043
+ 18915 19059
+ 18944 19048
+ 18954 19061
= 19062 18988
= 19061 1
+ 18925 19042
+ 18919 19065
+ 18944 19047
+ 18957 19067
= 19068 18995
+ 18944 18997
+ 18944 1
+ 18960 19071
= 19070 19072
* 112 18945
* 17 19074
+ 19075 8
+ 19075 1
+ 5 19077
= 19076 19078
all 19079
spec 34 18925 3651
spec 19080 18921 19081
spec 19073 18931 19082
refl 19066
law 19084
subst 19069 19065 18966 19083 19085
+ 18944 18995
+ 18957 19071
= 19087 19088
spec 19080 18919 19081
spec 19089 19042 19090
subst 19064 19066 18967 19086 19091
refl 19060
law 19093
subst 19063 19059 18967 19092 19094
+ 18944 18988
+ 18954 19071
= 19096 19097
spec 19080 18915 19081
spec 19098 19043 19099
subst 19058 19060 18968 19095 19100
refl 19054
law 19102
subst 19057 19053 18968 19101 19103
+ 18944 18981
+ 18952 19071
= 19105 19106
spec 19080 18913 19081
spec 19107 19044 19108
subst 19052 19054 18969 19104 19109
+ 18931 18941
+ 18925 19111
+ 18949 18963
+ 18944 19113
= 19114 19071
= 19113 1
+ 18921 18930
+ 18919 19117
+ 18915 19118
+ 18913 19119
+ 18928 19120
+ 18960 9677
+ 18957 19122
+ 18954 19123
+ 18952 19124
+ 18948 19125
= 19126 1
+ 18928 19119
+ 18913 19128
+ 18948 19124
+ 18952 19130
= 19131 18981
= 19130 1
+ 18928 19118
+ 18915 19134
+ 18948 19123
+ 18954 19136
= 19137 18988
= 19136 1
+ 18928 19117
+ 18919 19140
+ 18948 19122
+ 18957 19142
= 19143 18995
+ 18948 18997
+ 18948 1
+ 18960 19146
= 19145 19147
* 541 945
* 377 19149
* 112 19150
* 17 19151
+ 19152 8
+ 19152 1
+ 5 19154
= 19153 19155
all 19156
spec 34 18928 3651
spec 19157 18921 19158
spec 19148 18930 19159
refl 19141
law 19161
subst 19144 19140 19042 19160 19162
+ 18948 18995
+ 18957 19146
= 19164 19165
spec 19157 18919 19158
spec 19166 19117 19167
subst 19139 19141 19043 19163 19168
refl 19135
law 19170
subst 19138 19134 19043 19169 19171
+ 18948 18988
+ 18954 19146
= 19173 19174
spec 19157 18915 19158
spec 19175 19118 19176
subst 19133 19135 19044 19172 19177
refl 19129
law 19179
subst 19132 19128 19044 19178 19180
+ 18948 18981
+ 18952 19146
= 19182 19183
spec 19157 18913 19158
spec 19184 19119 19185
subst 19127 19129 19045 19181 19186
+ 18930 18941
+ 18928 19188
+ 9677 18963
+ 18948 19190
= 19191 19146
= 19190 1
+ 18930 18940
+ 18913 19194
+ 9677 18962
+ 18952 19196
= 19197 18981
= 19196 1
+ 18930 18939
+ 18915 19200
+ 9677 18961
+ 18954 19202
= 19203 18988
= 19202 1
+ 18930 18921
+ 18919 19206
+ 9677 18960
+ 18957 19208
= 19209 18995
+ 9677 1
+ 1 9677
= 19211 19212
spec 15 18930 3651
spec 19213 18921 19214
refl 19207
law 19216
subst 19210 19206 19117 19215 19217
+ 9677 18995
+ 18957 19211
= 19219 19220
* 112 9684
* 17 19222
+ 19223 8
+ 19223 1
+ 5 19225
= 19224 19226
all 19227
spec 34 18930 3651
spec 19228 18919 19229
spec 19221 18921 19230
subst 19205 19207 19118 19218 19231
refl 19201
law 19233
subst 19204 19200 19118 19232 19234
+ 9677 18988
+ 18954 19211
= 19236 19237
spec 19228 18915 19229
spec 19238 18939 19239
subst 19199 19201 19119 19235 19240
refl 19195
law 19242
subst 19198 19194 19119 19241 19243
+ 9677 18981
+ 18952 19211
= 19245 19246
spec 19228 18913 19229
spec 19247 18940 19248
subst 19193 19195 19120 19244 19249
refl 19189
law 19251
subst 19192 19188 19120 19250 19252
+ 18949 1
+ 18948 19211
= 19254 19255
+ 19152 5
+ 19257 1
= 19258 19153
all 19259
spec 23 18928 3651
spec 19260 18930 19261
spec 19256 18941 19262
subst 19116 19189 19121 19253 19263
subst 19116 19121 19045 19187 19264
refl 19112
law 19266
subst 19115 19111 19045 19265 19267
+ 18950 1
+ 18944 19254
= 19269 19270
+ 19075 5
+ 19272 1
= 19273 19076
all 19274
spec 23 18925 3651
spec 19275 18931 19276
spec 19271 18941 19277
subst 19041 19112 19046 19268 19278
subst 19041 19046 18969 19110 19279
refl 19037
law 19281
subst 19040 19036 18969 19280 19282
+ 18951 1
+ 9674 19269
= 19284 19285
+ 9696 5
+ 19287 1
= 19288 19002
all 19289
spec 23 18922 3651
spec 19290 18932 19291
spec 19286 18941 19292
subst 18965 19037 18970 19283 19293
subst 18965 18970 18937 19035 19294
+ 18933 18203
+ 18951 18209
= 19297 19284
= 18209 1
+ 18913 18921
* 8308 19300
+ 18952 18960
* 7870 19302
= 19303 1
+ 18915 18919
+ 19300 19305
+ 18954 18957
+ 19302 19307
= 19308 1
+ 18921 19305
+ 18913 19310
+ 18960 19307
+ 18952 19312
= 19313 18981
= 19312 1
+ 18921 18919
+ 18915 19316
+ 18960 18957
+ 18954 19318
= 19319 18988
+ 1 18960
= 18997 19321
spec 15 18921 3651
spec 19322 18919 19323
refl 19317
law 19325
subst 19320 19316 18939 19324 19326
+ 18960 18988
+ 18954 18997
= 19328 19329
* 240 945
* 112 19331
* 17 19332
+ 19333 8
+ 19333 1
+ 5 19335
= 19334 19336
all 19337
spec 34 18921 3651
spec 19338 18915 19339
spec 19330 18919 19340
subst 19315 19317 18940 19327 19341
refl 19311
law 19343
subst 19314 19310 18940 19342 19344
+ 19302 1
+ 18952 18997
= 19346 19347
* 17 2821
+ 19349 5
+ 19350 1
+ 19349 8
= 19351 19352
all 19353
spec 23 18913 3651
spec 19354 18921 19355
spec 19348 19305 19356
subst 19309 19311 18941 19345 19357
* 51 19300
* 240 19300
+ 19359 19360
* 51 19302
* 377 19302
+ 19362 19363
= 19364 1
+ 19300 19360
+ 19302 19363
= 19367 19346
= 19363 1
* 240 18913
* 240 18921
+ 19370 19371
* 377 18952
* 377 18960
+ 19373 19374
= 19375 1
+ 18915 19371
+ 18954 19374
= 19378 18988
= 19374 1
* 240 18920
* 1 19381
* 377 18959
* 5 19383
= 19384 59
= 19383 1
* 240 8418
* 5 19387
* 377 18958
* 17 19389
= 19390 70
= 19389 1
* 2821 377
* 12028 1
* 127 3967
= 19394 19395
* 3957 1
* 240 59
= 19397 19398
all 19399
spec 86 112 3651
spec 19400 240 19401
spec 19396 377 19402
* 240 112
* 19404 377
* 377 127
* 19406 541
= 19407 7824
spec 3969 112 3970
refl 19405
law 19410
subst 19408 19404 2821 19409 19411
= 1 19407
* 19406 1
* 377 7860
= 19414 19415
spec 9730 112 9731
spec 19416 377 19417
subst 19413 19405 19387 19418 19411
subst 19392 19405 19393 19412 19419
subst 19392 19393 18917 19403 19420
refl 19388
law 19422
subst 19391 19387 18917 19421 19423
* 2757 8418
spec 9743 8418 9744
* 3957 8418
* 3928 18958
* 1 18958
= 19428 19429
refl 19427
law 19431
subst 19430 3957 2757 3971 19432
= 1 19428
spec 9756 8418 9757
subst 19434 19427 19381 19435 19432
subst 19386 19427 19425 19433 19436
subst 19386 19425 19388 19426 19437
subst 19386 19388 18918 19424 19438
refl 19382
law 19440
subst 19385 19381 18918 19439 19441
* 8305 18920
* 378 1
* 5 3967
= 19444 19445
spec 85 240 8385
spec 19446 18920 19447
* 8431 18920
* 7940 18959
* 1 18959
= 19450 19451
refl 19449
law 19453
subst 19452 8431 8305 8435 19454
= 1 19450
* 7940 1
* 377 59
= 19457 19458
spec 9730 1 9731
spec 19459 18920 19460
subst 19456 19449 19371 19461 19454
subst 19380 19449 19443 19455 19462
subst 19380 19443 19382 19448 19463
subst 19380 19382 18919 19442 19464
refl 19377
law 19466
subst 19379 19371 18919 19465 19467
+ 1 19374
= 19375 19469
= 19373 1
* 240 2977
* 1 19472
* 377 13241
* 5 19474
= 19475 59
= 19474 1
* 5 19404
* 17 19406
= 19479 70
refl 19478
law 19481
subst 19480 19404 2821 19409 19482
* 2757 112
spec 9743 112 9744
* 3957 112
* 3928 127
= 19487 9465
refl 19486
law 19489
subst 19488 3957 2757 3971 19490
= 1 19487
spec 9756 112 9757
subst 19492 19486 19472 19493 19490
subst 19477 19486 19484 19491 19494
subst 19477 19484 19478 19485 19495
subst 19477 19478 18914 19483 19496
refl 19473
law 19498
subst 19476 19472 18914 19497 19499
* 8305 2977
spec 19446 2977 19447
* 8431 2977
* 7940 13241
* 1 13241
= 19504 19505
refl 19503
law 19507
subst 19506 8431 8305 8435 19508
= 1 19504
spec 19459 2977 19460
subst 19510 19503 19370 19511 19508
subst 19471 19503 19501 19509 19512
subst 19471 19501 19473 19502 19513
subst 19471 19473 18915 19500 19514
refl 19372
law 19516
subst 19470 19370 18915 19515 19517
subst 19376 19377 19305 19468 19518
* 377 18981
+ 19373 3967
= 19520 19521
spec 9890 18913 9891
spec 19522 18921 19523
subst 19369 19372 19305 19519 19524
refl 19366
law 19526
subst 19368 19360 19305 19525 19527
+ 1 19363
= 19364 19529
= 19362 1
* 51 18913
* 51 18921
+ 19532 19533
* 51 18952
* 51 18960
+ 19535 19536
= 19537 1
+ 18913 19533
+ 18952 19536
= 19540 18981
spec 56 18921 3651
refl 19539
law 19543
subst 19541 19533 18921 19542 19544
+ 1 19536
= 19537 19546
spec 56 18913 3651
refl 19534
law 19549
subst 19547 19532 18913 19548 19550
subst 19538 19539 19300 19545 19551
* 51 18981
+ 19535 55
= 19553 19554
* 51 8
+ 358 55
= 19556 19557
all 19558
spec 74 51 3651
spec 19559 18913 19560
spec 19555 18921 19561
subst 19531 19534 19300 19552 19562
refl 19361
law 19564
subst 19530 19359 19300 19563 19565
subst 19365 19366 19306 19528 19566
spec 8494 19300 8495
subst 19304 19361 19306 19567 19568
subst 19304 19306 18941 19358 19569
* 8308 18202
* 7870 18208
= 19572 8492
= 18208 1
* 1 378
+ 64 19575
* 19576 112
* 9929 127
= 19578 1
* 64 112
* 19575 112
+ 19580 19581
* 5013 127
* 9701 127
+ 19583 19584
= 19585 1
+ 18913 19581
+ 18952 19584
= 19588 18981
= 19584 1
* 378 112
* 1 19591
* 7796 127
* 5 19593
= 19594 59
= 19593 1
* 5 8475
* 541 127
* 17 19598
= 19599 70
spec 7928 112 7929
refl 19597
law 19602
subst 19600 8475 8418 19601 19603
spec 7937 112 7938
subst 19596 19597 18920 19604 19605
refl 19592
law 19607
subst 19595 19591 18920 19606 19608
* 9701 1
* 5 7935
= 19610 19611
spec 85 378 8385
spec 19612 112 19613
subst 19590 19592 18921 19609 19614
refl 19587
law 19616
subst 19589 19581 18921 19615 19617
+ 1 19584
= 19585 19619
* 5013 1
* 5 70
= 19621 19622
spec 85 5 8385
spec 19623 112 19624
refl 19582
law 19626
subst 19620 19580 18913 19625 19627
subst 19586 19587 19300 19618 19628
* 9929 1
+ 19621 19610
= 19630 19631
+ 7806 5
* 19633 1
+ 7812 59
= 19634 19635
all 19636
spec 80 64 3651
spec 19637 19575 19638
spec 19632 112 19639
subst 19579 19582 19300 19629 19640
= 18208 9465
= 9669 1
* 7794 1
= 10001 1
+ 59 19444
= 10006 1
+ 64 19444
+ 5013 1
= 10010 19649
= 10005 1
* 5 3968
= 10014 1
* 64 377
spec 19623 377 19624
= 10019 7824
= 70 4990
spec 66 5 3651
spec 19657 1 19658
refl 2319
law 19660
subst 19656 59 64 19659 19661
= 1 10019
spec 7818 1 7819
spec 84 377 19664
subst 19663 2319 19652 19665 19661
subst 19653 2319 19654 19662 19666
subst 19653 19654 19575 19655 19667
= 10030 70
spec 7928 1 7929
refl 19445
law 19671
subst 19669 3967 3968 19670 19672
spec 7937 1 7938
subst 19651 19445 19652 19673 19674
subst 19651 19652 19575 19668 19675
refl 19648
law 19677
subst 19650 19444 19575 19676 19678
+ 1 10005
= 10006 19680
refl 19646
law 19682
subst 19681 59 64 19659 19683
subst 19647 19648 19576 19679 19684
* 7797 1
+ 70 7935
= 19686 19687
* 135 1
+ 648 59
= 19689 19690
all 19691
spec 80 5 3651
spec 19692 378 19693
spec 19688 1 19694
subst 19645 19646 19576 19685 19695
= 9669 64
= 9668 1
= 9668 4990
refl 1163
law 19700
subst 19699 505 7870 18110 19701
subst 19698 8009 7794 8028 19702
refl 18201
law 19704
subst 19697 1163 7794 19703 19705
subst 19643 19644 19576 19696 19706
subst 19642 18201 19576 19707 18908
subst 19574 19577 19300 19641 19708
refl 19571
law 19710
subst 19573 18202 19300 19709 19711
* 1 18208
= 18209 19713
refl 18203
law 19715
subst 19714 241 8308 8353 19716
subst 19299 19571 19301 19712 19717
subst 19299 19301 18941 19570 19718
refl 19296
law 19720
subst 19298 18203 18941 19719 19721
+ 1 18209
= 18210 19723
= 18207 1
+ 18922 18925
* 7870 19726
+ 9674 18944
* 7872 19728
= 19729 1
+ 19726 18931
+ 19728 1
+ 9674 19071
= 19732 19733
spec 19290 18925 19291
spec 19734 18931 19735
* 51 19726
* 377 19726
+ 19737 19738
* 51 19728
* 541 19728
+ 19740 19741
= 19742 1
+ 19726 19738
+ 19728 19741
= 19745 19732
= 19741 1
+ 18930 18928
spec 19213 18928 19214
* 377 18922
* 377 18925
+ 19750 19751
* 541 9674
* 541 18944
+ 19753 19754
= 19755 1
+ 18930 19751
+ 9677 19754
= 19758 19211
= 19754 1
* 377 18924
* 1 19761
* 541 18943
* 5 19763
= 19764 59
= 19763 1
* 377 18923
* 5 19767
* 541 18916
* 17 19769
= 19770 70
= 19769 1
* 377 240
* 127 19773
* 541 377
* 240 19775
= 19776 8431
spec 7928 240 7929
refl 19774
law 19779
subst 19777 19773 18916 19778 19780
* 12028 240
* 9675 1
* 240 7927
= 19783 19784
all 19459
spec 86 127 3651
spec 19786 377 19787
spec 19785 240 19788
* 19406 240
* 9951 377
= 19791 3968
spec 7928 127 7929
refl 19790
law 19794
subst 19792 19406 12028 19793 19795
= 1 19791
* 9951 1
* 541 8431
= 19798 19799
spec 7957 127 7958
spec 19800 240 19801
subst 19797 19790 19767 19802 19795
subst 19772 19790 19782 19796 19803
subst 19772 19782 19774 19789 19804
subst 19772 19774 18926 19781 19805
refl 19768
law 19807
subst 19771 19767 18926 19806 19808
* 378 18923
spec 7937 18923 7938
* 7940 18923
* 7942 18916
* 1 18916
= 19813 19814
refl 19812
law 19816
subst 19815 7940 378 7945 19817
= 1 19813
spec 7952 18923 7959
subst 19819 19812 19761 19820 19817
subst 19766 19812 19810 19818 19821
subst 19766 19810 19768 19811 19822
subst 19766 19768 18927 19809 19823
refl 19762
law 19825
subst 19765 19761 18927 19824 19826
* 3968 18924
* 2788 1
* 5 7927
= 19829 19830
spec 85 377 8385
spec 19831 18924 19832
* 3967 18924
* 9726 18943
* 1 18943
= 19835 19836
refl 19834
law 19838
subst 19837 3967 3968 19670 19839
= 1 19835
spec 7957 1 7958
spec 9729 18924 19842
subst 19841 19834 19751 19843 19839
subst 19760 19834 19828 19840 19844
subst 19760 19828 19762 19833 19845
subst 19760 19762 18928 19827 19846
refl 19757
law 19848
subst 19759 19751 18928 19847 19849
+ 1 19754
= 19755 19851
= 19753 1
* 377 14052
* 1 19854
* 541 8364
* 5 19856
= 19857 59
= 19856 1
* 5 19406
= 9952 70
refl 19860
law 19862
subst 19861 19406 12028 19793 19863
* 378 127
spec 7937 127 7938
* 7940 127
* 7942 240
= 19868 8305
refl 19867
law 19870
subst 19869 7940 378 7945 19871
= 1 19868
spec 7952 127 7959
subst 19873 19867 19854 19874 19871
subst 19859 19867 19865 19872 19875
subst 19859 19865 19860 19866 19876
subst 19859 19860 18929 19864 19877
refl 19855
law 19879
subst 19858 19854 18929 19878 19880
* 3968 14052
spec 19831 14052 19832
* 3967 14052
* 9726 8364
= 19885 8365
refl 19884
law 19887
subst 19886 3967 3968 19670 19888
= 1 19885
spec 9729 14052 19842
subst 19890 19884 19750 19891 19888
subst 19853 19884 19882 19889 19892
subst 19853 19882 19855 19883 19893
subst 19853 19855 18930 19881 19894
refl 19752
law 19896
subst 19852 19750 18930 19895 19897
subst 19756 19757 19748 19850 19898
* 541 18999
+ 19753 7927
= 19900 19901
* 945 8
+ 7953 9773
= 19903 19904
all 19905
spec 74 377 3651
spec 19906 18922 19907
spec 19902 18925 19908
subst 19747 19752 19748 19899 19909
subst 19747 19748 18931 19749 19910
refl 19744
law 19912
subst 19746 19738 18931 19911 19913
+ 1 19741
= 19742 19915
= 19740 1
* 51 18922
* 51 18925
+ 19918 19919
* 51 9674
* 51 18944
+ 19921 19922
= 19923 1
+ 18922 19919
+ 9674 19922
= 19926 18999
spec 56 18925 3651
refl 19925
law 19929
subst 19927 19919 18925 19928 19930
+ 1 19922
= 19923 19932
spec 56 18922 3651
refl 19920
law 19935
subst 19933 19918 18922 19934 19936
subst 19924 19925 19726 19931 19937
* 51 18999
+ 19921 55
= 19939 19940
spec 19559 18922 19560
spec 19941 18925 19942
subst 19917 19920 19726 19938 19943
refl 19739
law 19945
subst 19916 19737 19726 19944 19946
subst 19743 19744 19731 19914 19947
spec 7977 19726 7978
subst 19730 19739 19731 19948 19949
subst 19730 19731 18933 19736 19950
* 7870 18199
* 7872 18206
= 19953 7975
= 18206 1
* 1 2757
+ 64 19956
* 19957 127
* 7791 240
= 19959 1
* 64 127
* 19956 127
+ 19961 19962
* 7790 240
+ 9934 19964
= 19965 1
+ 18922 19962
+ 9674 19964
= 19968 18999
= 19964 1
* 2757 127
* 1 19971
* 4081 240
* 5 19973
= 19974 59
= 19973 1
* 240 127
* 5 19977
* 17 19773
= 19979 70
spec 3969 127 3970
refl 19978
law 19982
subst 19980 19977 18923 19981 19983
spec 9743 127 9744
subst 19976 19978 18924 19984 19985
refl 19972
law 19987
subst 19975 19971 18924 19986 19988
* 7790 1
* 5 9741
= 19990 19991
spec 85 2757 8385
spec 19992 127 19993
subst 19970 19972 18925 19989 19994
refl 19967
law 19996
subst 19969 19962 18925 19995 19997
+ 1 19964
= 19965 19999
spec 19623 127 19624
refl 19963
law 20002
subst 20000 19961 18922 20001 20003
subst 19966 19967 19726 19998 20004
* 7791 1
+ 19621 19990
= 20006 20007
spec 19637 19956 19638
spec 20008 127 20009
subst 19960 19963 19726 20005 20010
= 18206 8305
= 18205 1
* 5 8306
= 7795 1
* 5 8305
+ 59 20016
= 7801 1
+ 64 20016
= 7805 19649
= 7800 1
* 64 240
spec 19623 240 19624
= 7822 3968
refl 1416
law 20025
subst 20024 59 64 19659 20026
= 1 7822
spec 84 240 19664
subst 20028 1416 20016 20029 20026
subst 20021 1416 20022 20027 20030
subst 20021 20022 19956 20023 20031
refl 20019
law 20033
subst 20020 20016 19956 20032 20034
+ 1 7800
= 7801 20036
refl 20017
law 20038
subst 20037 59 64 19659 20039
subst 20018 20019 19957 20035 20040
spec 7891 1 7892
spec 72 8305 20042
subst 20015 20017 19957 20041 20043
= 18205 70
= 1163 1
* 8308 1
= 8009 1
+ 55 8431
= 8012 1
+ 1 8431
= 8015 8
refl 20051
law 20053
subst 20052 8431 8305 8435 20054
+ 1 7940
= 8012 20056
spec 56 1 3651
refl 20049
law 20059
subst 20057 55 1 20058 20060
subst 20050 20051 8306 20055 20061
spec 8494 1 8495
subst 20048 20049 8306 20062 20063
= 1163 64
refl 17635
law 20066
subst 20065 241 8308 8353 20067
subst 20046 20047 8306 20064 20068
refl 18198
law 20070
subst 20045 17635 8306 20069 20071
subst 20013 20014 19957 20044 20072
subst 20012 18198 19957 20073 18655
subst 19955 19958 19726 20011 20074
refl 19952
law 20076
subst 19954 18199 19726 20075 20077
* 1 18206
= 18207 20079
refl 18200
law 20081
subst 20080 505 7870 18110 20082
subst 19725 19952 19727 20078 20083
subst 19725 19727 18933 19951 20084
refl 18204
law 20086
subst 19724 18200 18933 20085 20087
subst 18211 19296 18942 19722 20088
subst 18211 18942 18937 19295 20089
subst 18938 18204 18937 20090 20087
* 5 18916
* 1 20092
+ 20093 19575
+ 19956 20094
+ 64 20095
* 20096 6068
* 17 18945
* 5 20098
+ 20099 9701
+ 7790 20100
+ 5013 20101
+ 127 240
* 20102 20103
= 20104 1
+ 18913 18922
+ 20106 18968
+ 18952 9674
+ 20108 18973
= 20109 1
+ 20108 1
= 20111 19031
spec 19354 18922 19355
spec 20112 18968 20113
subst 20110 18978 18937 19029 20114
* 64 6068
* 20095 6068
+ 20116 20117
* 5013 20103
* 20101 20103
+ 20119 20120
= 20121 1
+ 20106 20117
+ 20108 20120
= 20124 20111
= 20120 1
+ 18915 18925
+ 20127 19043
+ 18954 18944
+ 20129 19048
= 20130 1
+ 20129 1
= 20132 19097
* 112 9675
* 17 20134
+ 20135 5
+ 20136 1
+ 20135 8
= 20137 20138
all 20139
spec 23 18915 3651
spec 20140 18925 20141
spec 20133 19043 20142
subst 20131 19060 18968 19095 20143
* 19956 6068
* 20094 6068
+ 20145 20146
* 7790 20103
* 20100 20103
+ 20148 20149
= 20150 1
+ 20127 20146
+ 20129 20149
= 20153 20132
= 20149 1
+ 18919 18928
+ 20156 19117
+ 18957 18948
+ 20158 19122
= 20159 1
+ 20158 1
= 20161 19165
* 240 19149
* 112 20163
* 17 20164
+ 20165 5
+ 20166 1
+ 20165 8
= 20167 20168
all 20169
spec 23 18919 3651
spec 20170 18928 20171
spec 20162 19117 20172
subst 20160 19141 19043 19163 20173
* 20093 6068
* 19575 6068
+ 20175 20176
* 20099 20103
* 9701 20103
+ 20178 20179
= 20180 1
+ 20156 20176
+ 20158 20179
= 20183 20161
= 20179 1
* 19575 127
+ 19581 20186
+ 19584 9935
= 20188 1
+ 18921 20186
+ 18960 9935
= 20191 18997
= 9935 1
* 1 19865
= 9946 59
= 9945 1
subst 20196 19860 18929 19864 19866
refl 20194
law 20198
subst 20195 19865 18929 20197 20199
spec 19612 127 19613
subst 20193 20194 18930 20200 20201
refl 20190
law 20203
subst 20192 20186 18930 20202 20204
+ 1 9935
= 20188 20206
refl 20187
law 20208
subst 20207 19581 18921 19615 20209
subst 20189 20190 19117 20205 20210
* 9701 128
+ 19584 19610
= 20212 20213
* 9704 8
* 9704 5
+ 20216 9969
= 20215 20217
all 20218
spec 74 19575 3651
spec 20219 112 20220
spec 20214 127 20221
subst 20185 20187 19117 20211 20222
refl 20182
law 20224
subst 20184 20176 19117 20223 20225
+ 1 20179
= 20180 20227
= 20178 1
* 20093 112
* 20093 127
+ 20230 20231
* 20099 127
* 20099 240
+ 20233 20234
= 20235 1
+ 18919 20231
+ 18957 20234
= 20238 18995
= 20234 1
* 20092 127
* 1 20241
* 20098 240
* 5 20243
= 20244 59
= 20243 1
* 18916 127
* 5 20247
* 18945 240
* 17 20249
= 20250 70
= 20249 1
* 240 12028
* 377 9675
= 20254 1
* 18923 377
* 18916 1
* 240 3967
= 20257 20258
spec 19786 240 19787
spec 20259 377 20260
* 19977 377
* 19773 541
= 20263 7824
refl 20262
law 20265
subst 20264 19977 18923 19981 20266
= 1 20263
* 19773 1
* 377 8431
= 20269 20270
spec 9730 127 9731
spec 20271 377 20272
subst 20268 20262 20253 20273 20266
subst 20255 20262 20256 20267 20274
subst 20255 20256 18926 20261 20275
* 240 19406
* 377 9951
= 20278 3967
refl 20277
law 20280
subst 20279 19406 12028 19793 20281
* 18945 1
* 377 7927
= 20283 20284
spec 9730 377 9731
spec 20285 127 20286
subst 20252 20277 20253 20282 20287
subst 20252 20253 18926 20276 20288
refl 20248
law 20290
subst 20251 20247 18926 20289 20291
* 20098 1
* 17 20283
= 20293 20294
spec 7818 18916 7819
spec 20295 127 20296
subst 20246 20248 18927 20292 20297
refl 20242
law 20299
subst 20245 20241 18927 20298 20300
* 20099 1
* 5 20293
= 20302 20303
spec 85 20092 8385
spec 20304 127 20305
subst 20240 20242 18928 20301 20306
refl 20237
law 20308
subst 20239 20231 18928 20307 20309
+ 1 20234
= 20235 20311
= 20233 1
* 20092 112
* 1 20314
* 20098 127
* 5 20316
= 20317 59
= 20316 1
* 18916 112
* 5 20320
* 18945 127
* 17 20322
= 20323 70
= 20322 1
* 240 8475
* 377 19598
= 20327 3967
refl 20326
law 20329
subst 20328 8475 8418 19601 20330
spec 20285 112 20286
subst 20325 20326 19387 20331 20332
subst 20325 19387 18917 19421 20333
refl 20321
law 20335
subst 20324 20320 18917 20334 20336
spec 20295 112 20296
subst 20319 20321 18918 20337 20338
refl 20315
law 20340
subst 20318 20314 18918 20339 20341
spec 20304 112 20305
subst 20313 20315 18919 20342 20343
refl 20232
law 20345
subst 20312 20230 18919 20344 20346
subst 20236 20237 20156 20310 20347
* 20099 128
+ 20233 20302
= 20349 20350
* 112 19149
* 17 20352
* 20353 8
* 20353 5
* 20353 1
+ 20355 20356
= 20354 20357
all 20358
spec 74 20093 3651
spec 20359 112 20360
spec 20351 127 20361
subst 20229 20232 20156 20348 20362
refl 20177
law 20364
subst 20228 20175 20156 20363 20365
subst 20181 20182 20157 20226 20366
* 20100 1
+ 20302 19610
= 20368 20369
+ 20353 5
* 20371 1
+ 20356 59
= 20372 20373
all 20374
spec 80 20093 3651
spec 20375 19575 20376
spec 20370 6068 20377
subst 20155 20177 20157 20367 20378
subst 20155 20157 19043 20174 20379
refl 20152
law 20381
subst 20154 20146 19043 20380 20382
+ 1 20149
= 20150 20384
= 20148 1
* 19956 112
+ 20387 19962
* 7790 127
+ 20389 19964
= 20390 1
+ 18915 19962
+ 18954 19964
= 20393 18988
refl 20392
law 20395
subst 20394 19962 18925 19995 20396
= 20390 19999
= 20389 1
* 1 19484
* 4081 127
* 5 20401
= 20402 59
= 20401 1
subst 20404 19478 18914 19483 19485
refl 20400
law 20406
subst 20403 19484 18914 20405 20407
spec 19992 112 19993
subst 20399 20400 18915 20408 20409
refl 20388
law 20411
subst 20398 20387 18915 20410 20412
subst 20391 20392 20127 20397 20413
* 7790 128
+ 20389 19990
= 20415 20416
* 11549 8
* 11549 5
* 11549 1
+ 20419 20420
= 20418 20421
all 20422
spec 74 19956 3651
spec 20423 112 20424
spec 20417 127 20425
subst 20386 20388 20127 20414 20426
refl 20147
law 20428
subst 20385 20145 20127 20427 20429
subst 20151 20152 20128 20383 20430
* 20101 1
+ 19990 20368
= 20432 20433
+ 11549 5
* 20435 1
+ 20420 59
= 20436 20437
all 20438
spec 80 19956 3651
spec 20439 20094 20440
spec 20434 6068 20441
subst 20126 20147 20128 20431 20442
subst 20126 20128 18968 20144 20443
refl 20123
law 20445
subst 20125 20117 18968 20444 20446
+ 1 20120
= 20121 20448
= 20119 1
+ 19580 19961
+ 19583 9934
= 20452 1
+ 18913 19961
+ 18952 9934
= 20455 18981
refl 20454
law 20457
subst 20456 19961 18922 20001 20458
+ 1 9934
= 20452 20460
refl 20451
law 20462
subst 20461 19580 18913 19625 20463
subst 20453 20454 20106 20459 20464
* 5013 128
+ 19583 19621
= 20466 20467
* 7806 8
* 7806 5
+ 20470 7812
= 20469 20471
all 20472
spec 74 64 3651
spec 20473 112 20474
spec 20468 127 20475
subst 20450 20451 20106 20465 20476
refl 20118
law 20478
subst 20449 20116 20106 20477 20479
subst 20122 20123 20107 20447 20480
* 20102 1
+ 19621 20432
= 20482 20483
spec 19637 20095 19638
spec 20484 6068 20485
subst 20105 20118 20107 20481 20486
subst 20105 20107 18937 20115 20487
* 20096 1802
* 20102 2025
= 20490 20482
refl 20489
law 20492
subst 20491 1802 6068 6080 20493
* 1 2025
= 18196 20495
= 18195 1
* 7794 8306
* 7797 7794
= 20499 1
+ 19957 20094
+ 7791 1
+ 7790 1
+ 5013 20503
= 20502 20504
+ 19633 1
+ 7806 8
= 20506 20507
all 20508
spec 23 64 3651
spec 20509 19956 20510
spec 20505 20094 20511
* 378 8306
+ 20014 20513
* 7796 7794
+ 7795 20515
= 20516 1
+ 19957 20513
+ 7791 20515
= 20519 20502
= 20515 1
+ 19575 20093
+ 9701 1
+ 1 9701
= 20523 20524
spec 15 19575 3651
spec 20525 20093 20526
* 378 8305
+ 19444 20528
* 7796 378
+ 10005 20530
= 20531 1
+ 19575 20528
+ 9701 20530
= 20534 20523
= 20530 1
* 5 19814
* 5 18945
* 17 20538
= 20539 1
* 64 18916
spec 19623 18916 19624
* 59 18916
* 69 18945
* 1 18945
= 20544 20545
refl 20543
law 20547
subst 20546 59 64 19659 20548
= 1 20544
spec 84 18916 19664
subst 20550 20543 20537 20551 20548
subst 20540 20543 20541 20549 20552
subst 20540 20541 20093 20542 20553
* 377 8305
* 5 20555
* 541 378
* 17 20557
= 20558 70
= 20557 1
* 1 19773
* 5 19775
= 20562 59
refl 20561
law 20564
subst 20563 19773 18916 19778 20565
* 3968 240
spec 19831 240 19832
* 3967 240
* 9726 377
= 20570 3968
refl 20569
law 20572
subst 20571 3967 3968 19670 20573
= 1 20570
spec 9729 240 19842
subst 20575 20569 20555 20576 20573
subst 20560 20569 20567 20574 20577
subst 20560 20567 20561 20568 20578
subst 20560 20561 19814 20566 20579
refl 20556
law 20581
subst 20559 20555 19814 20580 20582
spec 7937 8305 7938
subst 20536 20556 20537 20583 20584
subst 20536 20537 20093 20554 20585
refl 20533
law 20587
subst 20535 20528 20093 20586 20588
+ 1 20530
= 20531 20590
refl 20529
law 20592
subst 20591 19444 19575 19676 20593
subst 20532 20533 20522 20589 20594
* 7796 8
+ 10005 7935
= 20596 20597
* 9703 8
* 9703 5
+ 20600 9960
= 20599 20601
all 20602
spec 74 378 3651
spec 20603 1 20604
spec 20598 8305 20605
subst 20521 20529 20522 20595 20606
subst 20521 20522 20094 20527 20607
refl 20518
law 20609
subst 20520 20513 20094 20608 20610
+ 1 20515
= 20516 20612
refl 20514
law 20614
subst 20613 20014 19957 20044 20615
subst 20517 20518 20501 20611 20616
spec 19688 8306 19694
subst 20500 20514 20501 20617 20618
subst 20500 20501 20096 20512 20619
* 7794 17635
* 7797 1163
= 20622 19686
refl 20621
law 20624
subst 20623 17635 8306 20069 20625
* 1 1163
= 18195 20627
refl 17636
law 20629
subst 20628 1163 7794 19703 20630
subst 20497 20621 20498 20626 20631
subst 20497 20498 20096 20620 20632
refl 17637
law 20634
subst 20496 17636 20096 20633 20635
subst 18197 20489 20097 20494 20636
subst 18197 20097 18937 20488 20637
subst 18197 18937 18204 20091 20638
subst 18197 18204 9668 18912 20639
mp 17638 18194 20640
mp 17634 3651 20641
intro 20642
gen 20643
mp 9537 9538 20644
intro 20645
dne 20646
mp 17603 3651 20647
intro 20648
gen 20649
mp 9537 9538 20650
intro 20651
dne 20652
mp 17572 3651 20653
intro 20654
gen 20655
mp 9537 9538 20656
intro 20657
dne 20658
intro 20659
intro 20660
intro 20661
gen 20662
gen 20663
gen 20664
gen 20665
gen 20666
mp 2063 17547 20667
intro 20668
intro 15753
mp 1801 3651 20670
imp 108 12671
imp 1310 20672
spec 12684 1 12685
spec 20673 5 20674
mp 186 20675 3651
mp 204 20676 3651
mp 14211 14212 20677
intro 20678
dne 20679
intro 20680
mp 1878 20671 20681
intro 20682
intro 20683
gen 20684
gen 20685
mp 1884 20669 20686
intro 20687
imp 376 1658
= 1660 240
imp 1827 1728
imp 20691 89
imp 20692 89
imp 20690 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 14216 20707
imp 20708 89
imp 20689 20709
imp 20710 89
= 1089 0
imp 20712 89
all 20713
imp 20714 89
imp 20715 191
= 2 240
imp 20717 89
all 20718
imp 20719 89
= 1660 945
imp 1584 1763
imp 20722 89
imp 20723 89
imp 20721 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20720 20738
imp 20739 89
imp 20716 20740
imp 20741 89
imp 20742 2632
imp 20743 89
imp 20744 89
imp 1719 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
= 5 55
imp 14303 20754
imp 631 20755
imp 20753 20756
= 3300 0
imp 20758 89
all 20759
imp 20760 89
imp 20761 191
= 2 377
imp 20763 89
all 20764
imp 20765 89
= 1660 978
imp 3334 1763
imp 20768 89
imp 20769 89
imp 20767 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
imp 20766 20784
imp 20785 89
imp 20762 20786
imp 20787 89
imp 20788 1503
imp 20789 89
imp 20790 89
imp 1719 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 1784 1633
imp 1719 20800
imp 20799 20801
all 20802
= 1066 0
imp 20804 89
all 20805
imp 20806 89
imp 20807 191
= 2 541
imp 20809 89
all 20810
imp 20811 89
= 1660 1079
imp 1118 1763
imp 20814 89
imp 20815 89
imp 20813 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20812 20830
imp 20831 89
imp 20808 20832
imp 20833 89
imp 20834 1503
imp 20835 89
imp 20836 89
imp 1719 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20742 1633
imp 1719 20846
imp 20845 20847
all 20848
all 20849
imp 17480 191
imp 6834 1480
imp 20852 89
imp 20853 89
imp 17486 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 17485 20868
imp 20869 89
imp 20851 20870
imp 20871 89
imp 20872 1503
imp 20873 89
imp 20874 89
imp 1292 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 16093 191
imp 3334 1611
imp 20885 89
imp 20886 89
imp 16099 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
imp 16098 20901
imp 20902 89
imp 20884 20903
imp 20904 89
imp 20905 1633
imp 1538 20906
imp 20883 20907
all 20908
all 20909
all 20910
spec 1640 5 3651
spec 20911 0 20912
spec 20850 1 20913
spec 20803 51 20914
spec 20757 51 20915
mp 1796 20916 3651
mp 631 20917 3651
spec 1749 5 3651
mp 20711 20918 20919
subst 104 14081 51 14163 20920
intro 20921
gen 20922
gen 20923
mp 1799 20688 20924
intro 20925
* 55 51
= 20927 1
+ 0 5
= 20929 5
+ 0 17
= 20931 17
= 20927 5
imp 14220 1658
imp 1257 1728
imp 20935 89
imp 20936 89
imp 14282 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 14281 20951
imp 20952 89
imp 20934 20953
imp 20954 89
imp 20933 20955
imp 575 20956
imp 631 20957
imp 610 20958
imp 20932 20959
= 1660 112
imp 1754 1658
imp 1391 1728
imp 20963 89
imp 20964 89
imp 1760 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 1759 20979
imp 20980 89
imp 20962 20981
imp 20982 89
imp 1721 20983
imp 1189 20984
imp 1719 20985
imp 13023 20986
imp 20961 20987
all 20988
+ 0 127
= 20990 127
imp 20715 1658
imp 1584 1728
imp 20993 89
imp 20994 89
imp 20721 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 20720 21009
imp 21010 89
imp 20992 21011
imp 21012 89
imp 1721 21013
imp 9620 21014
imp 1719 21015
imp 1695 21016
imp 20991 21017
all 21018
all 21019
imp 20761 1658
imp 3334 1728
imp 21022 89
imp 21023 89
imp 20767 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 20766 21038
imp 21039 89
imp 21021 21040
imp 21041 89
imp 1721 21042
imp 1189 21043
imp 1719 21044
imp 1827 21045
imp 20690 21046
all 21047
all 21048
all 21049
imp 20807 1071
imp 1719 1195
imp 21052 89
imp 21053 89
imp 1118 21054
imp 21055 89
imp 21056 89
imp 20813 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
imp 20812 21071
imp 21072 89
imp 21051 21073
imp 21074 89
imp 1294 21075
imp 1189 21076
imp 1719 21077
imp 1257 21078
imp 14282 21079
all 21080
all 21081
all 21082
all 21083
spec 17517 0 17518
spec 21084 51 21085
spec 21050 5 21086
spec 21020 1 21087
spec 20989 51 21088
spec 20960 1 21089
spec 3 5 3651
mp 20930 21090 21091
mp 1027 21092 3651
mp 631 21093 3651
mp 1027 21094 3651
* 358 51
= 21096 1
= 21096 52
refl 20927
law 21099
subst 21098 55 1 20058 21100
subst 21097 52 1 8314 21101
mp 20928 21095 21102
mp 20711 3651 21103
intro 21104
gen 21105
mp 1059 12940 21106
intro 21107
dne 21108
gen 21109
mp 1750 20926 21110
intro 21111
spec 181 377 3651
imp 2421 4548
imp 6804 21114
= 4647 17
imp 21116 89
all 21117
imp 21118 89
imp 108 4651
imp 21119 21120
all 21121
spec 125 505 3651
spec 21122 240 21123
spec 21115 377 21124
mp 1070 21125 3651
spec 1075 112 3651
mp 1221 21127 3651
intro 21128
mp 1077 21126 21129
mp 17437 21113 21130
intro 21131
dne 21132
intro 21133
mp 1072 3651 21134
+ 945 377
= 21136 978
imp 9053 14949
imp 21138 89
imp 21139 89
imp 2539 21140
imp 21141 89
imp 21142 89
imp 3334 21143
imp 21144 89
imp 21145 89
imp 21137 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
spec 1213 112 3651
+ 541 240
= 21159 945
= 1066 1559
imp 21161 89
all 21162
imp 21163 89
+ 1564 541
= 17 21165
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 21164 21170
imp 21171 89
imp 21172 89
imp 1556 21173
imp 21174 89
imp 21175 89
imp 372 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 18487 89
imp 9535 21185
imp 21186 89
imp 21187 89
imp 1608 21188
imp 21189 89
imp 21190 89
imp 21184 21191
imp 21192 89
imp 21193 89
imp 21160 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
spec 21155 17 3651
= 16158 541
= 3300 1366
imp 21205 89
all 21206
imp 21207 89
+ 1371 377
= 17 21209
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
imp 21208 21214
imp 21215 89
imp 21216 89
imp 1363 21217
imp 21218 89
imp 21219 89
imp 372 21220
imp 21221 89
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 18455 89
imp 9620 21229
imp 21230 89
imp 21231 89
imp 1257 21232
imp 21233 89
imp 21234 89
imp 21228 21235
imp 21236 89
imp 21237 89
imp 21204 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
spec 21200 5 3651
spec 21241 1 3651
mp 1221 3651 3651
mp 1257 3651 3651
mp 1189 3651 3651
mp 1294 21248 3651
intro 21249
mp 1314 15086 21250
intro 21251
mp 1317 21247 21252
intro 21253
mp 1320 21246 21254
intro 21255
mp 1323 21245 21256
intro 21257
mp 21243 21244 21258
intro 21259
mp 21202 21203 21260
intro 21261
mp 21157 21158 21262
intro 21263
intro 21264
mp 1216 21135 21265
intro 21266
intro 21267
intro 21268
intro 21269
intro 21270
intro 21271
gen 21272
gen 21273
gen 21274
gen 21275
gen 21276
gen 21277
gen 21278
mp 1653 21112 21279
intro 21280
imp 1070 2316
imp 1155 2324
imp 21283 89
imp 21284 89
imp 1118 21285
imp 21286 89
imp 21287 89
imp 1080 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 1077 21302
imp 21303 89
imp 21282 21304
imp 21305 89
imp 6855 104
imp 16750 21307
imp 6925 104
imp 8117 21309
all 21310
imp 8195 191
imp 6975 1449
imp 21313 89
imp 21314 89
imp 8201 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 8200 21329
imp 21330 89
imp 21312 21331
imp 21332 89
imp 21333 104
imp 8222 21334
all 21335
all 21336
spec 1475 377 3651
spec 21337 240 21338
spec 21311 1 21339
spec 21308 17 21340
mp 1501 21341 3651
mp 21306 21342 3651
subst 3654 1 17 21343 3691
subst 14945 17 1 21344 15057
subst 14909 112 5 14944 21345
subst 7334 59 704 21346 3651
intro 21347
mp 1504 3651 15064
intro 21349
dne 21350
mp 1502 21348 21351
intro 21352
mp 1501 3651 3651
intro 21354
intro 21355
mp 1504 3651 21356
intro 21357
dne 21358
mp 1501 21353 21359
intro 21360
mp 1505 3651 3651
intro 21362
intro 21363
mp 1507 3651 21364
intro 21365
dne 21366
mp 1505 21361 21367
intro 21368
mp 1507 3651 15088
intro 21370
dne 21371
mp 1292 21369 21372
intro 21373
mp 1508 21374 3651
mp 14907 3651 21375
intro 21376
gen 21377
mp 1510 3651 21378
intro 21379
dne 21380
mp 14906 3651 21381
intro 21382
gen 21383
mp 1513 3651 21384
intro 21385
dne 21386
intro 21387
intro 21388
intro 21389
gen 21390
gen 21391
gen 21392
gen 21393
gen 21394
mp 1641 21281 21395
intro 21396
= 127 112
= 240 127
= 377 240
* 377 193
* 240 193
= 21401 21402
* 541 193
= 21404 21401
= 541 377
imp 21405 21406
* 945 193
= 21408 221
= 945 5
imp 21409 21410
all 21411
spec 229 377 3651
spec 21412 240 21413
spec 21407 1 21414
= 7927 3967
* 541 704
= 21417 1
* 240 69
* 69 240
* 704 377
= 21421 1
* 377 704
= 1 21423
= 21423 1
= 21423 3967
refl 21419
law 21427
subst 21426 69 5013 7828 21428
subst 21425 9688 9674 9845 21429
subst 21424 21419 9674 21430 21428
= 21421 3968
refl 21420
law 21433
subst 21432 69 5013 7828 21434
subst 21422 9934 9674 9980 21435
subst 21422 9674 21419 21431 21436
= 1 21421
* 648 377
= 21439 127
imp 9535 21440
imp 10980 21441
imp 11173 21442
imp 11149 21443
imp 18485 21444
= 10423 240
imp 9053 21446
imp 1155 21447
imp 11231 21448
imp 11207 21449
imp 18518 21450
all 21451
imp 2447 10560
imp 6834 21453
imp 11265 21454
imp 18551 21455
all 21456
all 21457
imp 11276 10572
imp 11309 10645
imp 21460 89
imp 21461 89
imp 7707 21462
imp 21463 89
imp 21464 89
imp 11285 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 11283 21479
imp 21480 89
imp 21459 21481
imp 21482 89
imp 3846 10670
imp 6904 21484
imp 6880 21485
imp 21483 21486
all 21487
all 21488
all 21489
spec 11450 240 11527
spec 21490 127 21491
spec 21458 112 21492
spec 21452 17 21493
spec 21445 5 21494
mp 18453 21495 3651
mp 11098 21496 3651
mp 10980 21497 3651
mp 1391 21498 3651
mp 1851 21499 3651
subst 21438 21420 112 21500 21434
subst 3962 21420 21419 21437 21501
subst 11660 112 21419 21502 11537
subst 7832 7822 7790 11661 7830
= 21417 7927
* 377 69
refl 21506
law 21507
subst 21505 69 5013 7828 21508
subst 21418 7914 7790 7964 21509
subst 21418 7790 7822 21504 21510
subst 21418 7822 21419 21503 21511
subst 21416 69 193 3651 21512
mp 21403 21415 21513
mp 21400 3651 21514
intro 21515
gen 21516
mp 9550 9633 21517
intro 21518
dne 21519
mp 21399 3651 21520
intro 21521
gen 21522
mp 7169 7170 21523
intro 21524
dne 21525
mp 21398 3651 21526
intro 21527
gen 21528
mp 9537 9538 21529
intro 21530
dne 21531
mp 12402 3651 21532
intro 21533
gen 21534
mp 9537 9538 21535
intro 21536
dne 21537
mp 37 3651 21538
intro 21539
gen 21540
mp 1353 9510 21541
intro 21542
dne 21543
mp 104 3651 21544
intro 21545
spec 11895 1 11931
mp 1348 21547 3651
mp 1470 21548 3651
subst 3654 1 0 21549 3691
subst 3649 0 1 21550 11934
mp 104 3651 21551
intro 21552
mp 9505 21546 21553
intro 21554
dne 21555
intro 21556
intro 21557
gen 21558
gen 21559
gen 21560
gen 21561
mp 1476 21397 21562
intro 21563
mp 1311 3651 3651
intro 21565
intro 21566
mp 1338 3651 21567
intro 21568
dne 21569
mp 1310 21570 3651
intro 21571
intro 21572
gen 21573
gen 21574
gen 21575
mp 1344 21564 21576
intro 21577
mp 1216 3651 3651
intro 21579
intro 21580
mp 1218 3651 21581
intro 21582
dne 21583
mp 1077 21584 21129
= 21420 112
= 21421 127
* 14908 541
= 21588 240
* 19977 945
= 21590 377
* 19773 978
= 21592 1
= 1 541
= 4647 1093
imp 21595 89
all 21596
imp 21597 89
+ 1098 978
= 17 21599
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 21598 21604
imp 21605 89
imp 21606 89
imp 1088 21607
imp 21608 89
imp 21609 89
imp 372 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
= 4781 3821
imp 21619 89
all 21620
imp 21621 89
+ 3826 1079
= 17 21623
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
imp 21622 21628
imp 21629 89
imp 21630 89
imp 3819 21631
imp 21632 89
imp 21633 89
imp 372 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
= 401 3821
imp 21643 89
all 21644
imp 21645 89
+ 3826 112
= 17 21647
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 21646 21652
imp 21653 89
imp 21654 89
imp 3819 21655
imp 21656 89
imp 21657 89
imp 372 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 13811
imp 21642 21667
= 401 4334
imp 21669 89
all 21670
imp 21671 89
+ 4339 112
= 17 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 21672 21678
imp 21679 89
imp 21680 89
imp 4331 21681
imp 21682 89
imp 21683 89
imp 372 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 104
imp 4359 21693
all 21694
spec 614 1079 3651
spec 21695 377 21696
spec 21668 17 21697
mp 21618 21698 3651
mp 1118 21699 3651
refl 377
law 21701
subst 21594 377 17 21700 21702
* 8305 978
= 21704 112
= 1 377
= 4544 1130
imp 21707 89
all 21708
imp 21709 89
+ 1135 945
= 17 21711
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21710 21716
imp 21717 89
imp 21718 89
imp 1126 21719
imp 21720 89
imp 21721 89
imp 372 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
= 401 1093
imp 21731 89
all 21732
imp 21733 89
+ 1098 112
= 17 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 21734 21740
imp 21741 89
imp 21742 89
imp 1088 21743
imp 21744 89
imp 21745 89
imp 372 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
= 377 1
imp 21754 21755
imp 21618 21756
imp 21666 104
imp 3846 21758
all 21759
spec 614 978 3651
spec 21760 240 21761
spec 21757 5 21762
mp 21730 21763 3651
mp 1155 21764 3651
refl 240
law 21766
subst 21706 240 5 21765 21767
* 70 978
= 21769 112
= 1 240
= 1066 1366
imp 21772 89
all 21773
imp 21774 89
+ 1371 541
= 17 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21775 21781
imp 21782 89
imp 21783 89
imp 1363 21784
imp 21785 89
imp 21786 89
imp 372 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
= 4544 1559
imp 21796 89
all 21797
imp 21798 89
+ 1564 945
= 17 21800
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 21799 21805
imp 21806 89
imp 21807 89
imp 1556 21808
imp 21809 89
imp 21810 89
imp 372 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 11060 7334
imp 21819 21820
imp 11004 104
imp 1155 21822
all 21823
spec 614 541 3651
spec 21824 127 21825
spec 21821 1 21826
mp 21795 21827 3651
= 239 9002
imp 21829 89
all 21830
imp 21831 89
+ 9007 127
= 17 21833
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21832 21838
imp 21839 89
imp 21840 89
imp 9001 21841
imp 21842 89
imp 21843 89
imp 372 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
+ 978 541
= 1078 21853
= 5691 9897
= 127 945
imp 21855 21856
= 6077 13
= 240 5
imp 21858 21859
all 21860
spec 46 112 3651
spec 21861 541 21862
spec 21857 978 21863
= 14659 1
+ 1079 945
= 1 21866
refl 21853
law 21868
subst 21867 21853 1079 3651 21869
subst 21865 1079 21853 21870 3651
mp 21854 21864 21871
subst 21852 112 541 21872 3651
mp 9591 21828 21873
refl 127
law 21875
subst 21771 127 1 21874 21876
subst 21770 1 127 21877 3651
subst 21705 5 240 21768 21878
subst 21593 17 377 21703 21879
intro 21880
mp 1191 3651 3651
intro 21882
intro 21883
mp 1193 3651 21884
intro 21885
dne 21886
mp 1191 21881 21887
intro 21888
intro 21248
intro 21890
mp 1193 3651 21891
intro 21892
dne 21893
mp 1189 21889 21894
intro 21895
mp 1194 3651 3651
intro 21897
intro 21898
mp 1196 3651 21899
intro 21900
dne 21901
mp 1194 21896 21902
intro 21903
mp 1155 3651 3651
intro 21905
intro 21906
mp 1196 3651 21907
intro 21908
dne 21909
mp 1155 21904 21910
intro 21911
mp 1197 3651 3651
intro 21913
intro 21914
mp 1199 3651 21915
intro 21916
dne 21917
mp 1197 21912 21918
intro 21919
mp 1118 3651 3651
intro 21921
intro 21922
mp 1199 3651 21923
intro 21924
dne 21925
mp 1118 21920 21926
intro 21927
mp 1200 3651 3651
intro 21929
intro 21930
mp 1202 3651 21931
intro 21932
dne 21933
mp 1200 21928 21934
intro 21935
mp 1080 3651 3651
intro 21937
intro 21938
mp 1202 3651 21939
intro 21940
dne 21941
mp 1080 21936 21942
intro 21943
mp 1203 21944 3651
mp 21591 3651 21945
intro 21946
gen 21947
mp 1205 3651 21948
intro 21949
dne 21950
mp 21589 3651 21951
intro 21952
gen 21953
mp 1208 3651 21954
intro 21955
dne 21956
mp 21587 3651 21957
intro 21958
gen 21959
mp 1211 3651 21960
intro 21961
dne 21962
mp 21586 3651 21963
intro 21964
gen 21965
mp 1214 21585 21966
intro 21967
dne 21968
intro 21969
intro 21970
intro 21971
intro 21972
intro 21973
gen 21974
gen 21975
gen 21976
gen 21977
gen 21978
gen 21979
gen 21980
mp 1306 21578 21981
intro 21982
imp 540 639
all 21984
imp 1063 21985
all 21986
imp 473 639
all 21988
ind 1063
spec 474 1 3651
mp 473 21991 3651
subst 3654 1 51 21992 3691
spec 480 0 3651
subst 639 51 1 21993 21994
intro 21995
gen 21996
mp 21989 21990 21997
imp 2946 459
all 21999
all 22000
imp 22001 2965
imp 22002 89
imp 22003 89
imp 372 22004
imp 22005 89
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
= 5 266
imp 22013 89
imp 1189 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 22012 22019
spec 585 5 3651
spec 22020 1 22021
mp 540 22022 3651
subst 11893 5 576 3651 11936
= 476 261
imp 22025 89
all 22026
imp 22027 89
= 476 238
imp 22029 89
all 22030
imp 22031 89
= 476 246
imp 22033 89
all 22034
imp 22035 89
imp 639 22036
imp 22032 22037
spec 646 168 3651
spec 22038 1 22039
mp 22028 22040 6517
imp 1189 639
spec 22042 1 3651
mp 575 22043 3651
mp 639 22041 22044
subst 639 576 5 22024 22045
intro 22046
mp 577 3651 3651
intro 22048
intro 22049
mp 579 3651 22050
intro 22051
dne 22052
mp 577 22047 22053
intro 22054
mp 575 3651 3651
intro 22056
intro 22057
mp 579 3651 22058
intro 22059
dne 22060
mp 575 22055 22061
intro 22062
mp 580 22063 3651
mp 635 3651 22064
intro 22065
gen 22066
mp 582 22023 22067
intro 22068
dne 22069
intro 22070
gen 22071
intro 22072
gen 22073
mp 21987 21998 22074
mp 1064 21983 22075
intro 22076
imp 540 89
all 22078
imp 22079 89
imp 1060 22080
all 22081
imp 473 89
all 22083
imp 22084 89
ind 1060
spec 22083 51 3651
mp 631 22087 3651
intro 22088
mp 22085 22086 22089
imp 22012 89
all 22091
imp 22092 89
spec 22091 58 3651
s 9539
+ 22095 1
= 22096 2951
imp 22097 89
all 22098
imp 22099 89
+ 2956 9539
= 17 22101
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
imp 22100 22106
imp 22107 89
imp 22108 89
imp 22001 22109
imp 22110 89
imp 22111 89
imp 372 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 575 22120
spec 1056 5 3651
spec 22121 1 22122
mp 1027 22123 3651
mp 1054 22094 22124
intro 22125
mp 22093 3651 22126
intro 22127
gen 22128
mp 1059 3651 22129
intro 22130
dne 22131
intro 22132
gen 22133
mp 22082 22090 22134
mp 1061 22077 22135
intro 22136
* 241 127
s 22138
+ 22139 1
= 22140 2951
imp 22141 89
all 22142
imp 22143 89
+ 2956 22138
= 17 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22144 22150
imp 22151 89
imp 22152 89
imp 22001 22153
imp 22154 89
imp 22155 89
imp 372 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
imp 12058 459
all 22165
all 22166
* 505 240
s 22168
+ 22169 1
= 22170 12063
imp 22171 89
all 22172
imp 22173 89
+ 12068 22168
= 17 22175
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 22174 22180
imp 22181 89
imp 22182 89
imp 22167 22183
imp 22184 89
imp 22185 89
imp 372 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
imp 22182 13220
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
all 22200
* 261 17
spec 13240 22202 13266
* 1065 377
s 22204
+ 22205 1
= 22206 3404
imp 22207 89
all 22208
imp 22209 89
+ 3409 22204
= 17 22211
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 22210 22216
imp 22217 89
imp 22218 89
imp 3401 22219
imp 22220 89
imp 22221 89
imp 372 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
* 1265 541
s 22231
+ 22232 1
= 22233 4055
imp 22234 89
all 22235
imp 22236 89
+ 4060 22231
= 17 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22237 22243
imp 22244 89
imp 22245 89
imp 5735 22246
imp 22247 89
imp 22248 89
imp 372 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
= 240 451
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
imp 450 22262
imp 22263 89
imp 12510 22264
imp 3398 22265
all 22266
all 22267
= 112 22211
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 22210 22273
imp 22274 89
imp 22275 89
imp 22268 22276
imp 22277 89
imp 22278 89
imp 13326 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
spec 22255 5 3651
spec 22282 1 3651
= 446 13416
imp 22287 89
all 22288
imp 22289 89
+ 13421 444
= 377 22291
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 22290 22296
imp 22297 89
spec 13471 58 13475
mp 13434 22299 13484
+ 9002 1
= 22301 13441
imp 22302 89
all 22303
imp 22304 89
+ 13446 3007
= 541 22306
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
imp 22305 22311
imp 22312 89
imp 13504 22313
imp 13489 22314
= 446 13520
imp 22316 89
all 22317
imp 22318 89
+ 13525 444
= 945 22320
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
imp 22319 22325
imp 22326 89
imp 954 22327
imp 1261 22328
all 22329
spec 22330 5 3651
spec 22315 1 22331
mp 1159 22332 3651
mp 13215 22333 13698
mp 22298 22300 22334
intro 22335
mp 1159 22336 13720
mp 458 3651 22337
intro 22338
s 4998
+ 22340 1
= 22341 13729
imp 22342 89
all 22343
imp 22344 89
+ 13734 4998
= 240 22346
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
imp 22345 22351
imp 22352 89
+ 1232 1
= 22354 13745
imp 22355 89
all 22356
imp 22357 89
+ 13750 1231
= 240 22359
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
imp 22358 22364
imp 22365 89
subst 22366 377 1 13938 3651
subst 22353 541 5 13743 22367
mp 458 3651 22368
intro 22369
mp 13414 22339 22370
intro 22371
dne 22372
intro 22373
intro 22374
gen 22375
gen 22376
mp 22167 3651 22377
mp 22182 22378 3651
intro 22379
mp 22185 13412 22380
intro 22381
mp 22188 22286 22382
intro 22383
mp 22284 22285 22384
intro 22385
intro 22386
mp 22195 3651 13962
intro 22388
dne 22389
mp 13219 22387 22390
intro 22391
mp 22182 3651 3651
intro 22393
intro 22394
mp 22195 3651 22395
intro 22396
dne 22397
mp 22182 22392 22398
intro 22399
mp 22196 22400 3651
mp 22257 3651 22401
intro 22402
gen 22403
mp 22198 3651 22404
intro 22405
dne 22406
mp 22230 3651 22407
intro 22408
gen 22409
mp 22201 22203 22410
intro 22411
dne 22412
intro 22413
mp 1017 3651 13992
intro 22415
dne 22416
mp 934 22414 22417
intro 22418
mp 1015 3651 3651
intro 22420
intro 22421
mp 1017 3651 22422
intro 22423
dne 22424
mp 1015 22419 22425
intro 22426
mp 1018 3651 3651
intro 22428
intro 22429
mp 1020 3651 22430
intro 22431
dne 22432
mp 1018 22427 22433
intro 22434
mp 1020 3651 12915
intro 22436
dne 22437
mp 372 22435 22438
intro 22439
mp 1021 22440 3651
mp 22194 3651 22441
intro 22442
gen 22443
mp 1023 3651 22444
intro 22445
dne 22446
mp 22164 3651 22447
intro 22448
gen 22449
mp 1026 3651 22450
intro 22451
dne 22452
intro 22453
gen 22454
gen 22455
mp 1057 22137 22456
intro 22457
* 261 541
s 22459
= 7 22460
imp 22461 89
all 22462
imp 22463 89
* 1 22460
+ 22465 5
= 945 22466
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 22464 22471
imp 22472 89
imp 22473 89
all 22474
imp 987 89
all 22476
imp 22477 89
= 1079 300
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 298 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
all 22488
spec 503 377 3651
spec 22489 240 22490
spec 22478 5 22491
= 169 22460
imp 22493 89
all 22494
imp 22495 89
+ 22465 17
= 945 22497
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
imp 22496 22502
imp 22503 89
* 238 945
s 22505
= 7 22506
imp 22507 89
all 22508
imp 22509 89
* 1 22506
+ 22511 5
= 978 22512
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
imp 22510 22517
imp 22518 89
* 238 377
s 22520
= 169 22521
imp 22522 89
all 22523
imp 22524 89
* 1 22521
+ 22526 17
= 541 22527
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
imp 22525 22532
imp 22533 89
= 7 22521
imp 22535 89
all 22536
imp 22537 89
+ 22526 5
= 541 22539
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
imp 22538 22544
imp 22545 89
imp 22546 104
imp 22534 22547
* 241 541
s 22549
= 169 22550
imp 22551 89
all 22552
imp 22553 89
* 1 22550
+ 22555 17
= 945 22556
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
imp 22554 22561
imp 22562 89
= 7 22550
imp 22564 89
all 22565
imp 22566 89
+ 22555 5
= 945 22568
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 22567 22573
imp 22574 89
imp 22575 104
imp 22563 22576
all 22577
* 261 945
s 22579
= 169 22580
imp 22581 89
all 22582
imp 22583 89
* 1 22580
+ 22585 17
= 978 22586
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
imp 22584 22591
imp 22592 89
= 7 22580
imp 22594 89
all 22595
imp 22596 89
+ 22585 5
= 978 22598
imp 22599 89
all 22600
imp 22601 89
imp 22602 89
imp 22597 22603
imp 22604 89
imp 22605 104
imp 22593 22606
all 22607
all 22608
= 1079 329
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 327 22614
imp 22615 89
= 1079 341
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
imp 340 22621
imp 22622 89
imp 22623 104
imp 22616 22624
all 22625
all 22626
all 22627
spec 354 240 3651
spec 22628 127 22629
spec 22609 17 22630
spec 22578 1 22631
spec 22548 5 22632
imp 22519 22546
imp 1920 22634
imp 938 13566
all 22636
spec 22637 17 3651
spec 22635 1 22638
mp 2099 22639 3651
mp 22473 22640 3651
mp 12625 22633 22641
mp 12804 22642 3651
subst 22519 1 5 22643 3651
mp 22504 3651 22644
intro 22645
gen 22646
mp 22475 22492 22647
intro 22648
dne 22649
intro 22650
intro 22651
intro 22652
gen 22653
gen 22654
gen 22655
gen 22656
gen 22657
gen 22658
gen 22659
mp 1012 22458 22660
intro 22661
imp 719 678
imp 639 22663
all 22664
+ 12950 1
= 22666 5
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 22665 22671
imp 22672 89
imp 22673 89
imp 639 22674
imp 22675 89
imp 22676 89
all 22677
= 12953 5
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 681 22683
imp 22684 89
imp 22685 89
imp 639 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
spec 691 113 3651
spec 22691 5 22692
imp 987 307
imp 545 22694
all 22695
all 22696
imp 22697 89
imp 598 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 954 906
imp 938 22707
all 22708
all 22709
imp 22710 89
all 22711
imp 7060 678
imp 639 22713
all 22714
imp 987 906
imp 545 22716
all 22717
all 22718
imp 22719 89
all 22720
imp 22721 89
imp 2599 22722
imp 22715 22723
imp 639 22724
imp 13565 906
imp 843 22726
all 22727
all 22728
imp 22729 89
all 22730
imp 22731 89
imp 2421 22732
imp 681 22733
imp 639 22734
all 22735
= 1222 851
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 849 22741
imp 22742 89
imp 22743 906
imp 843 22744
all 22745
all 22746
imp 22747 89
all 22748
imp 22749 89
imp 3809 22750
imp 681 22751
imp 639 22752
all 22753
all 22754
spec 919 127 3651
spec 22755 112 22756
spec 22736 17 22757
spec 22725 1 22758
mp 639 22759 3651
mp 22665 22760 3651
= 2509 12950
imp 22762 89
all 22763
imp 22764 89
= 1073 1355
imp 22766 89
all 22767
imp 22768 89
imp 22682 2599
imp 22769 22770
= 2417 17
imp 22772 89
all 22773
imp 22774 89
imp 108 2421
imp 22775 22776
all 22777
spec 125 127 3651
spec 22778 8458 22779
spec 22771 1 22780
= 8458 8458
spec 22763 5 3651
refl 8458
law 22784
mp 22782 22783 22785
intro 22786
mp 22765 22781 22787
mp 22670 22788 3651
mp 2513 22761 22789
imp 13565 307
imp 1159 22791
all 22792
all 22793
imp 22794 89
imp 13011 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
= 239 22095
imp 22804 89
all 22805
imp 22806 89
* 1 22095
+ 22808 127
= 5 22809
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
imp 22807 22814
imp 22815 89
= 127 13208
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 13206 22821
imp 22822 89
= 112 13208
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
imp 13206 22828
imp 22829 89
imp 22823 22830
imp 545 22831
all 22832
all 22833
imp 22834 89
imp 22816 22835
imp 22836 89
imp 22837 89
all 22838
imp 7060 763
imp 639 22840
all 22841
= 8 377
imp 22843 89
all 22844
imp 22845 89
imp 22846 829
imp 639 22847
all 22848
s 9542
= 169 22850
imp 22851 89
all 22852
imp 22853 89
* 1 22850
+ 22855 17
= 5 22856
imp 22857 89
all 22858
imp 22859 89
imp 22860 89
imp 22854 22861
imp 22862 89
= 240 851
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
imp 849 22868
imp 22869 89
imp 22870 865
imp 1159 22871
all 22872
all 22873
imp 22874 89
imp 22863 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 674 22880
imp 22849 22881
imp 825 22882
imp 674 723
imp 639 22884
all 22885
= 5 12797
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 12796 22891
imp 22892 89
= 377 947
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 944 22898
imp 22899 89
= 112 947
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 944 22905
imp 22906 89
imp 22900 22907
imp 843 22908
all 22909
all 22910
imp 22911 89
imp 22893 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 719 22917
imp 22886 22918
imp 715 22919
all 22920
spec 881 1 3651
spec 880 5 22922
spec 22921 112 22923
spec 22883 17 22924
mp 635 22925 3651
mp 22842 22926 3651
= 12953 17
imp 22928 89
all 22929
imp 22930 89
= 113 1355
imp 22932 89
all 22933
imp 22934 89
= 128 10870
imp 22936 89
all 22937
imp 22938 89
+ 10870 1
= 22940 5
imp 22941 89
all 22942
imp 22943 89
imp 22944 891
imp 22939 22945
imp 108 2513
imp 7112 22947
all 22948
spec 125 17 3651
spec 22949 12950 22950
spec 22946 5 22951
+ 17 240
= 22953 12950
spec 22933 240 3651
spec 6716 240 6717
mp 22954 22955 22956
intro 22957
mp 22935 22952 22958
mp 22931 22959 3651
mp 117 22927 22960
= 3300 1670
imp 22962 89
all 22963
imp 22964 89
+ 1675 377
= 17 22966
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 22965 22971
imp 22972 89
imp 13588 307
imp 1665 22974
all 22975
all 22976
imp 22977 89
imp 22973 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 22983 89
all 22984
imp 22985 89
spec 22984 1 3651
imp 987 22830
imp 545 22988
all 22989
all 22990
imp 22991 89
imp 22816 22992
imp 22993 89
spec 22798 17 3651
mp 22816 3651 3651
= 240 13497
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
imp 13495 23001
imp 23002 89
= 127 13497
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
imp 13495 23008
imp 23009 89
imp 23003 23010
imp 6187 23011
= 240 947
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 944 23017
imp 23018 89
imp 22900 23019
imp 1665 23020
all 23021
spec 23022 5 3651
spec 23012 1 23023
mp 545 23024 3651
* 261 978
s 23026
= 7 23027
imp 23028 89
all 23029
imp 23030 89
* 1 23027
+ 23032 5
= 1079 23033
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
imp 23031 23038
imp 23039 89
imp 23040 23003
imp 6187 23041
imp 13588 22900
imp 1665 23043
all 23044
spec 23045 5 3651
spec 23042 1 23046
mp 545 23047 3651
mp 987 23048 3651
mp 22823 23025 23049
intro 23050
intro 23051
gen 23052
gen 23053
mp 22991 22996 23054
intro 23055
mp 22994 22995 23056
intro 23057
mp 22800 22987 23058
intro 23059
intro 23060
mp 22834 3651 3651
intro 23062
intro 23063
mp 22836 3651 23064
intro 23065
dne 23066
mp 22834 23061 23067
intro 23068
intro 22996
intro 23070
mp 22836 3651 23071
intro 23072
dne 23073
mp 22816 23069 23074
intro 23075
mp 22837 23076 3651
mp 22986 3651 23077
intro 23078
gen 23079
mp 22839 22961 23080
intro 23081
dne 23082
mp 22803 3651 23083
intro 23084
gen 23085
mp 22712 22790 23086
intro 23087
dne 23088
intro 23089
mp 22670 3651 3651
intro 23091
intro 23092
mp 22672 3651 23093
intro 23094
dne 23095
mp 22670 23090 23096
intro 23097
mp 22665 3651 3651
intro 23099
intro 23100
mp 22672 3651 23101
intro 23102
dne 23103
mp 22665 23098 23104
intro 23105
mp 22673 3651 3651
intro 23107
intro 23108
mp 22675 3651 23109
intro 23110
dne 23111
mp 22673 23106 23112
intro 23113
mp 639 3651 3651
intro 23115
intro 23116
mp 22675 3651 23117
intro 23118
dne 23119
mp 639 23114 23120
intro 23121
mp 22676 23122 3651
mp 22706 3651 23123
intro 23124
gen 23125
mp 22678 22693 23126
intro 23127
dne 23128
gen 23129
gen 23130
gen 23131
gen 23132
mp 971 22662 23133
intro 23134
imp 954 22830
imp 15326 23136
all 23137
all 23138
imp 23139 89
all 23140
imp 23141 89
imp 674 23142
all 23143
spec 23143 5 3651
spec 92 5 3651
mp 17291 23145 23146
intro 23147
= 169 238
imp 23149 89
all 23150
imp 23151 89
imp 23152 23136
all 23153
all 23154
imp 23155 89
all 23156
imp 23157 89
imp 770 23158
imp 23143 23159
all 23160
imp 376 907
all 23162
all 23163
imp 23164 89
all 23165
imp 23166 89
imp 14216 23167
ind 23143
= 0 300
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 298 23174
imp 23175 89
imp 13215 23176
imp 376 23177
all 23178
all 23179
spec 23165 0 3651
mp 23180 23181 14234
intro 23182
intro 23183
mp 23168 23169 23184
mp 674 3651 3651
= 169 241
imp 23187 89
all 23188
imp 23189 89
imp 987 865
imp 23190 23191
all 23192
all 23193
imp 23194 89
all 23195
imp 23196 89
imp 13504 89
all 23198
imp 954 89
all 23200
imp 23201 89
= 978 300
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 298 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
all 23212
spec 503 240 3651
spec 23213 127 23214
spec 23202 5 23215
imp 13565 22907
imp 509 23217
all 23218
all 23219
imp 23220 89
all 23221
imp 23222 89
* 238 240
s 23224
= 169 23225
imp 23226 89
all 23227
imp 23228 89
* 1 23225
+ 23230 17
= 5 23231
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
imp 23229 23236
imp 23237 89
imp 23019 22907
imp 938 23239
all 23240
all 23241
imp 23242 89
imp 23238 23243
imp 23244 89
imp 23245 89
all 23246
= 476 240
imp 23248 89
all 23249
imp 23250 89
= 59 377
imp 23252 89
all 23253
imp 23254 89
imp 7060 23255
imp 639 23256
all 23257
* 241 377
s 23259
= 169 23260
imp 23261 89
all 23262
imp 23263 89
* 1 23260
+ 23265 17
= 5 23266
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
imp 23264 23271
imp 23272 89
= 377 980
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 977 23278
imp 23279 89
= 112 980
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
imp 977 23285
imp 23286 89
imp 23280 23287
imp 545 23288
all 23289
all 23290
imp 23291 89
imp 23273 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 7060 23297
imp 23258 23298
imp 23251 23299
= 476 377
imp 23301 89
all 23302
imp 23303 89
= 59 541
imp 23305 89
all 23306
imp 23307 89
imp 674 23308
imp 639 23309
all 23310
= 5 22497
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
imp 22496 23316
imp 23317 89
= 541 13558
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 13556 23323
imp 23324 89
= 112 13558
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
imp 13556 23330
imp 23331 89
imp 23325 23332
imp 843 23333
all 23334
all 23335
imp 23336 89
imp 23318 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 22846 23342
imp 23311 23343
imp 23304 23344
all 23345
= 945 851
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
imp 849 23351
imp 23352 89
imp 23353 865
imp 843 23354
all 23355
all 23356
imp 23357 89
imp 839 23358
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
imp 674 23363
imp 832 23364
imp 825 23365
all 23366
all 23367
spec 881 5 3651
spec 23368 112 23369
spec 23346 17 23370
spec 23300 1 23371
mp 715 23372 3651
= 8 541
imp 23374 89
all 23375
imp 23376 89
imp 23377 23255
imp 639 23378
spec 23379 1 3651
mp 639 23380 3651
imp 2513 108
imp 7107 23382
spec 125 1 3651
spec 124 112 23384
spec 23383 240 23385
mp 719 23386 3651
mp 16098 23387 3651
mp 22846 23381 23388
intro 23389
intro 23390
gen 23391
mp 726 23373 23392
imp 3809 108
imp 13705 23394
spec 124 377 23384
spec 23395 112 23396
* 238 541
s 23398
= 7 23399
imp 23400 89
all 23401
imp 23402 89
* 1 23399
+ 23404 5
= 945 23405
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
imp 23403 23410
imp 23411 89
= 8 945
imp 23413 89
all 23414
imp 23415 89
imp 23412 23416
= 8 978
imp 23418 89
all 23419
imp 23420 89
imp 987 23421
all 23422
= 8 1079
imp 23424 89
all 23425
imp 23426 89
imp 22485 23427
all 23428
all 23429
spec 886 377 3651
spec 23430 240 23431
spec 23423 17 23432
spec 23417 1 23433
mp 13504 23434 3651
mp 23377 23397 23435
mp 5334 23436 3651
mp 719 23393 23437
imp 13588 23287
imp 2946 23439
all 23440
all 23441
imp 23442 89
all 23443
imp 23444 89
spec 23443 1 3651
= 5 240
imp 23447 89
= 377 22598
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 22597 23453
imp 23454 89
= 127 22598
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
imp 22597 23460
imp 23461 89
imp 23455 23462
imp 6132 23463
= 240 13558
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
imp 13556 23469
imp 23470 89
imp 23325 23471
imp 1159 23472
all 23473
spec 23474 5 3651
spec 23464 1 23475
mp 938 23476 3651
* 261 1079
s 23478
= 7 23479
imp 23480 89
all 23481
imp 23482 89
* 1 23479
+ 23484 5
= 1222 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 23483 23490
imp 23491 89
imp 23492 23455
imp 6132 23493
imp 13612 23325
imp 1159 23495
all 23496
spec 23497 5 3651
spec 23494 1 23498
mp 938 23499 3651
mp 13565 23500 3651
mp 23019 23477 23501
intro 23502
spec 13708 240 13709
spec 13715 240 13716
mp 509 23505 3651
mp 11904 23504 23506
mp 23448 23507 3651
mp 938 23503 23508
mp 22907 3651 23509
intro 23510
* 6 945
s 23512
= 169 23513
imp 23514 89
all 23515
imp 23516 89
* 1 23513
+ 23518 17
= 127 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 23517 23524
imp 23525 89
subst 11893 5 240 3651 11936
* 505 978
s 23528
= 7 23529
imp 23530 89
all 23531
imp 23532 89
* 1 23529
+ 23534 5
= 1079 23535
imp 23536 89
all 23537
imp 23538 89
imp 23539 89
imp 23533 23540
imp 23541 89
* 1065 945
s 23543
= 7 23544
imp 23545 89
all 23546
imp 23547 89
* 1 23544
+ 23549 5
= 127 23550
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
imp 23548 23555
imp 23556 89
= 239 23529
imp 23558 89
all 23559
imp 23560 89
+ 23534 127
= 1079 23562
imp 23563 89
all 23564
imp 23565 89
imp 23566 89
imp 23561 23567
imp 23568 89
* 1065 1079
s 23570
= 1089 23571
imp 23572 89
all 23573
imp 23574 89
* 1 23571
+ 23576 240
= 1222 23577
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
imp 23575 23582
imp 23583 89
= 7 23571
imp 23585 89
all 23586
imp 23587 89
+ 23576 5
= 1222 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23588 23594
imp 23595 89
imp 23596 3962
imp 23584 23597
* 1265 1222
s 23599
= 169 23600
imp 23601 89
all 23602
imp 23603 89
* 1 23600
+ 23605 17
= 1127 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23604 23611
imp 23612 89
= 7 23600
imp 23614 89
all 23615
imp 23616 89
+ 23605 5
= 1127 23618
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
imp 23617 23623
imp 23624 89
imp 23625 104
imp 23613 23626
all 23627
* 261 1127
s 23629
= 169 23630
imp 23631 89
all 23632
imp 23633 89
* 1 23630
+ 23635 17
= 1090 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23634 23641
imp 23642 89
= 7 23630
imp 23644 89
all 23645
imp 23646 89
+ 23635 5
= 1090 23648
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 23647 23653
imp 23654 89
imp 23655 104
imp 23643 23656
all 23657
all 23658
= 1119 329
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 327 23664
imp 23665 89
= 1119 341
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 340 23671
imp 23672 89
imp 23673 104
imp 23666 23674
all 23675
all 23676
all 23677
spec 354 978 3651
spec 23678 945 23679
spec 23659 240 23680
spec 23628 112 23681
spec 23598 1 23682
mp 23569 23683 3651
mp 23542 23684 3651
subst 23557 112 1 23685 3651
intro 23686
* 6 1079
s 23688
= 169 23689
imp 23690 89
all 23691
imp 23692 89
* 1 23689
+ 23694 17
= 1222 23695
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 23693 23700
imp 23701 89
subst 21706 240 5 23527 21767
subst 23702 5 240 23703 3651
mp 23542 23687 23704
subst 23526 240 5 23527 23705
mp 22907 3651 23706
intro 23707
mp 23448 23511 23708
intro 23709
dne 23710
intro 23711
intro 23712
gen 23713
gen 23714
mp 23220 23446 23715
intro 23716
intro 23717
mp 23242 3651 3651
intro 23719
intro 23720
mp 23244 3651 23721
intro 23722
dne 23723
mp 23242 23718 23724
intro 23725
mp 23238 3651 3651
intro 23727
intro 23728
mp 23244 3651 23729
intro 23730
dne 23731
mp 23238 23726 23732
intro 23733
mp 23245 23734 3651
mp 23445 3651 23735
intro 23736
gen 23737
mp 23247 23438 23738
intro 23739
dne 23740
mp 23223 3651 23741
intro 23742
gen 23743
mp 23199 23216 23744
intro 23745
dne 23746
mp 23197 3651 23747
intro 23748
gen 23749
mp 23141 23186 23750
intro 23751
dne 23752
intro 23753
= 25 168
imp 23755 89
all 23756
imp 23757 89
imp 186 108
imp 23758 23759
spec 124 193 23384
spec 23760 17 23761
spec 102 1 3651
mp 102 23762 23763
mp 770 23764 3651
mp 674 23754 23765
intro 23766
intro 23767
gen 23768
mp 23161 23185 23769
mp 23144 23148 23770
intro 23771
intro 23772
intro 23773
gen 23774
gen 23775
gen 23776
gen 23777
mp 920 23135 23778
intro 23779
mp 304 3651 3651
intro 23781
intro 23782
mp 306 3651 23783
intro 23784
dne 23785
+ 5 299
= 23787 127
spec 7105 299 3651
* 5 323
+ 17 23790
= 23791 1
subst 21771 127 300 3651 21876
spec 5008 299 5009
subst 23792 300 127 23793 23794
mp 23788 23789 23795
intro 23796
mp 7107 3651 23797
intro 23798
gen 23799
mp 303 23786 23800
intro 23801
dne 23802
intro 23803
gen 23804
gen 23805
gen 23806
gen 23807
mp 887 23780 23808
intro 23809
* 6 240
s 23811
* 23812 1
* 23225 17
s 23814
= 23813 23815
imp 23816 89
all 23817
imp 23818 89
imp 2315 23819
all 23820
imp 23821 89
all 23822
imp 204 723
imp 639 23824
all 23825
* 6 377
s 23827
* 23828 1
* 13491 17
s 23830
= 23829 23831
imp 23832 89
all 23833
imp 23834 89
imp 770 23835
all 23836
imp 23837 89
all 23838
imp 23839 89
imp 23826 23840
imp 715 23841
spec 787 17 3651
spec 23842 5 23843
mp 825 23844 3651
mp 832 23845 3651
= 401 23225
imp 23847 89
all 23848
imp 23849 89
+ 23230 112
= 5 23851
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
imp 23850 23856
imp 23857 89
imp 954 22907
imp 938 23859
all 23860
all 23861
imp 23862 89
imp 23858 23863
imp 23864 89
imp 23865 89
all 23866
imp 23867 89
* 323 5
s 23869
* 322 240
+ 23871 17
* 23870 23872
+ 240 23873
= 23874 329
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 327 23879
imp 23880 89
* 23260 112
s 23882
* 23259 541
+ 23884 127
* 23883 23885
+ 541 23886
= 23887 851
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 849 23892
imp 23893 89
imp 858 23894
imp 843 23895
all 23896
all 23897
imp 23898 89
imp 23881 23899
imp 23900 89
s 308
* 293 127
+ 23903 5
* 23902 23904
+ 127 23905
spec 23866 23906 3651
= 25 322
imp 23908 89
all 23909
imp 23910 89
imp 121 13714
spec 175 5 3651
spec 23912 293 23913
= 128 322
imp 23915 89
all 23916
imp 23917 89
imp 2513 121
imp 16067 23919
imp 108 891
imp 14266 23921
all 23922
spec 125 5 3651
spec 23923 112 23924
spec 23920 293 23925
mp 14261 23926 3651
+ 13378 1
= 23928 322
imp 23929 89
all 23930
imp 23931 89
= 128 13378
imp 23933 89
all 23934
imp 23935 89
* 51 240
= 2509 23937
imp 23938 89
all 23939
imp 23940 89
+ 23937 1
= 23942 5
imp 23943 89
all 23944
imp 23945 89
imp 23946 2513
imp 23941 23947
spec 3956 8474 3958
spec 23948 293 23949
= 112 8474
spec 3963 8474 3964
= 1 13378
spec 56 112 3651
refl 8474
law 23955
subst 23953 8474 112 23954 23956
mp 23951 23952 23957
mp 23936 23950 23958
= 23942 246
imp 23960 89
all 23961
imp 23962 89
imp 2513 23963
imp 22032 23964
= 476 241
imp 23966 89
all 23967
imp 23968 89
+ 5012 1
= 23970 549
imp 23971 89
all 23972
imp 23973 89
imp 108 23974
imp 23969 23975
all 23976
= 23970 148
imp 23978 89
all 23979
imp 23980 89
imp 108 23981
imp 825 23982
all 23983
all 23984
spec 157 51 3651
spec 23985 168 23986
spec 23977 112 23987
spec 23965 112 23988
mp 22028 23989 6517
spec 92 112 3651
mp 17003 23990 23991
mp 23932 23959 23992
mp 23918 23927 23993
mp 23911 23914 23994
mp 327 3651 23995
* 1 23904
+ 23997 127
* 23998 294
+ 23999 5
= 23906 24000
spec 23876 23998 3651
s 802
* 24003 23872
+ 240 24004
* 1 23872
+ 24006 240
* 24007 323
+ 24008 17
= 24005 24009
* 23225 1
s 24011
* 23224 377
+ 24013 5
* 24012 24014
+ 377 24015
* 1 24014
+ 24017 377
* 24018 23225
+ 24019 5
= 24016 24020
all 24021
* 23260 1
s 24023
* 23259 17
+ 24025 5
* 24024 24026
+ 17 24027
* 1 24026
+ 24029 17
* 24030 23260
+ 24031 5
= 24028 24032
all 24033
all 24034
spec 800 293 3651
spec 24035 127 24036
spec 24022 5 24037
spec 24010 1 24038
mp 24001 24002 24039
intro 24040
mp 23878 23996 24041
intro 24042
mp 23881 3651 24043
* 845 1
= 24045 23886
imp 24046 89
all 24047
imp 24048 89
* 22460 1
= 24050 5
imp 24051 89
all 24052
imp 24053 89
= 11805 22497
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
imp 22496 24059
imp 24060 89
imp 24054 24061
imp 22504 24062
+ 24013 112
* 23815 24064
= 169 22506
imp 24066 89
all 24067
imp 24068 89
+ 22511 17
= 978 24070
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
imp 24069 24075
imp 24076 89
* 22506 1
= 24078 5
imp 24079 89
all 24080
imp 24081 89
+ 978 5
= 24083 24070
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24069 24088
imp 24089 89
imp 24082 24090
imp 24077 24091
all 24092
= 169 23027
imp 24094 89
all 24095
imp 24096 89
+ 23032 17
= 1079 24098
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
imp 24097 24103
imp 24104 89
* 23027 1
= 24106 5
imp 24107 89
all 24108
imp 24109 89
+ 1079 5
= 24111 24098
imp 24112 89
all 24113
imp 24114 89
imp 24115 89
imp 24097 24116
imp 24117 89
imp 24110 24118
imp 24105 24119
all 24120
all 24121
= 1222 329
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
imp 327 24127
imp 24128 89
+ 1222 5
= 24130 329
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 327 24135
imp 24136 89
imp 806 24137
imp 24129 24138
all 24139
all 24140
all 24141
spec 820 377 3651
spec 24142 240 24143
spec 24122 5 24144
spec 24093 1 24145
spec 24063 24065 24146
mp 858 24147 3651
= 24045 23883
imp 24149 89
all 24150
imp 24151 89
* 505 541
s 24153
* 24154 127
s 24155
= 24050 24156
imp 24157 89
all 24158
imp 24159 89
* 24156 5
= 24050 24161
imp 24162 89
all 24163
imp 24164 89
imp 24160 24165
= 24078 17
imp 24167 89
all 24168
imp 24169 89
= 24078 69
imp 24171 89
all 24172
imp 24173 89
imp 24170 24174
all 24175
spec 659 23812 3651
spec 24176 23815 24177
spec 24166 24064 24178
* 6 541
s 24180
* 24181 1
= 24182 24156
imp 24183 89
all 24184
imp 24185 89
imp 2594 24186
spec 24187 5 3651
mp 843 24188 3651
mp 24152 24179 24189
mp 24049 24148 24190
intro 24191
intro 24192
gen 24193
gen 24194
mp 23898 24044 24195
intro 24196
mp 23901 23907 24197
intro 24198
mp 23868 3651 24199
intro 24200
gen 24201
mp 23823 23846 24202
intro 24203
dne 24204
intro 24205
intro 24206
intro 24207
gen 24208
gen 24209
gen 24210
gen 24211
mp 882 23810 24212
intro 24213
mp 327 3651 3651
intro 24215
intro 24216
mp 335 3651 24217
intro 24218
dne 24219
mp 327 3651 24220
mp 333 3651 3651
intro 24222
intro 24223
mp 335 3651 24224
intro 24225
dne 24226
= 6648 23851
imp 24228 89
all 24229
imp 24230 89
= 24011 17
imp 24232 89
all 24233
+ 23265 127
= 1548 24235
imp 24236 89
all 24237
imp 24238 89
* 8 23225
+ 24240 112
= 6648 24241
spec 24237 8 3651
* 18 23260
+ 24244 127
= 6715 24245
* 5 23225
+ 24247 112
subst 21594 377 24248 3651 21702
* 17 23260
+ 24250 127
+ 24251 1
= 24252 24245
* 23260 5
= 1 24254
refl 24011
law 24256
subst 24255 24011 17 3651 24257
subst 4521 17 24011 24258 4950
+ 24251 24254
= 24260 1
* 1 18923
+ 2757 112
+ 18924 24263
+ 5 24264
+ 8305 24265
+ 24262 24266
+ 1 24267
= 1 24245
= 24245 1
+ 18924 2757
+ 5 24271
+ 8305 24272
+ 24262 24273
+ 1 24274
+ 24275 112
+ 18943 4081
+ 17 24277
+ 378 24278
+ 20092 24279
+ 5 24280
+ 24281 127
= 24282 1
+ 24274 112
+ 1 24284
+ 24280 127
+ 5 24286
= 24287 8
= 24286 1
+ 24273 112
+ 24262 24290
+ 24279 127
+ 20092 24292
+ 20092 1
= 24293 24294
= 24292 1
+ 24272 112
+ 8305 24297
+ 24278 127
+ 378 24299
+ 378 1
= 24300 24301
= 24299 1
+ 24271 112
+ 5 24304
+ 24277 127
+ 17 24306
= 24307 25
+ 24277 1
+ 4081 1
+ 18943 24310
= 24309 24311
+ 19074 5
+ 24313 1
+ 19074 8
= 24314 24315
all 24316
spec 23 18924 3651
spec 24317 2757 24318
spec 24312 112 24319
refl 24305
law 24321
subst 24308 24304 24264 24320 24322
+ 24278 1
+ 17 24309
= 24324 24325
+ 112 8
= 159 24327
all 24328
spec 23 5 3651
spec 24329 24271 24330
spec 24326 112 24331
subst 24303 24305 24265 24323 24332
refl 24298
law 24334
subst 24302 24297 24265 24333 24335
+ 24279 1
+ 378 24324
= 24337 24338
+ 7796 5
+ 24340 1
+ 7796 8
= 24341 24342
all 24343
spec 23 8305 3651
spec 24344 24272 24345
spec 24339 112 24346
subst 24296 24298 24266 24336 24347
refl 24291
law 24349
subst 24295 24290 24266 24348 24350
+ 24280 1
+ 20092 24337
= 24352 24353
+ 20098 5
+ 24355 1
+ 20098 8
= 24356 24357
all 24358
spec 23 24262 3651
spec 24359 24273 24360
spec 24354 112 24361
subst 24289 24291 24267 24351 24362
refl 24285
law 24364
subst 24288 24284 24267 24363 24365
+ 24281 1
+ 5 24352
= 24367 24368
spec 23 1 3651
spec 22 24274 24370
spec 24369 112 24371
subst 24283 24285 24268 24366 24372
= 24245 5691
= 24244 1
+ 18923 240
+ 51 24376
* 13 24377
+ 5 17
+ 18916 377
+ 51 24380
* 24379 24381
= 24382 1
+ 24262 8305
+ 1 24384
+ 24385 24272
+ 20092 378
+ 5 24387
+ 24388 24278
= 24389 1
+ 24384 24272
+ 1 24391
+ 24387 24278
+ 5 24393
= 24394 8
+ 24387 1
+ 20092 24301
= 24396 24397
spec 24359 8305 24360
spec 24398 24272 24399
refl 24392
law 24401
subst 24395 24391 24274 24400 24402
+ 24388 1
+ 5 24396
= 24404 24405
spec 22 24384 24370
spec 24406 24272 24407
subst 24390 24392 24275 24403 24408
* 1 24377
* 5 24377
+ 24410 24411
* 5 24381
* 17 24381
+ 24413 24414
= 24415 1
+ 24385 24411
+ 24388 24414
= 24418 24404
= 24414 1
* 5 24376
+ 7875 24421
* 17 24380
+ 7877 24423
= 24424 1
+ 5 24421
+ 17 24423
= 24427 25
+ 18916 1
* 17 24429
+ 18943 70
= 24430 24431
spec 7891 18923 7892
spec 24432 240 24433
refl 24426
law 24435
subst 24428 24421 24271 24434 24436
+ 1 24423
= 24424 24438
refl 24422
law 24440
subst 24439 7875 5 7881 24441
subst 24425 24426 24272 24437 24442
spec 7887 24376 7893
subst 24420 24422 24272 24443 24444
refl 24417
law 24446
subst 24419 24411 24272 24445 24447
+ 1 24414
= 24415 24449
= 24413 1
* 1 24376
+ 52 24452
* 5 24380
+ 7875 24454
= 24455 1
+ 1 24452
+ 5 24454
= 24458 8
* 5 24429
+ 20092 59
= 24460 24461
spec 73 18923 8321
spec 24462 240 24463
refl 24457
law 24465
subst 24459 24452 24384 24464 24466
+ 1 24454
= 24455 24468
refl 24453
law 24470
subst 24469 52 1 8314 24471
subst 24456 24457 24385 24467 24472
spec 8320 24376 8322
subst 24451 24453 24385 24473 24474
refl 24412
law 24476
subst 24450 24410 24385 24475 24477
subst 24416 24417 24386 24448 24478
* 24379 1
+ 59 70
= 24480 24481
spec 80 1 3651
spec 79 5 24483
spec 24482 24377 24484
subst 24383 24412 24386 24479 24485
subst 24383 24386 24275 24409 24486
* 13 23225
* 24379 23260
= 24489 24480
= 23260 1
+ 24376 51
+ 24380 51
= 24493 1
+ 18923 8308
+ 18916 476
+ 51 24429
= 24496 24497
+ 18945 8
+ 18945 1
+ 5 24500
= 24499 24501
all 24502
spec 34 18923 3651
spec 24503 51 24504
spec 24498 240 24505
+ 18923 3179
+ 18916 3030
= 24508 24429
refl 24507
law 24510
subst 24509 3179 8308 8329 24511
+ 24380 1
+ 18916 1073
= 24513 24514
+ 18945 5
+ 24516 1
= 24517 24499
all 24518
spec 23 18923 3651
spec 24519 240 24520
spec 24515 51 24521
subst 24494 24507 24495 24512 24522
subst 24494 24495 24377 24506 24523
s 24376
= 1 24493
+ 24376 0
s 24527
+ 24380 0
s 24529
= 24530 193
add0 24376
law 24532
refl 24528
law 24534
subst 24531 24527 24376 24533 24535
addS 24376 0
law 24537
subst 24494 24528 24525 24536 24538
refl 24492
law 24540
subst 24526 24492 24525 24539 24541
= 23260 193
= 23259 1
* 6073 240
* 8308 377
= 24546 1
+ 240 18923
spec 8327 18923 8328
+ 23937 18923
+ 11825 18916
+ 1 18916
= 24551 24552
spec 56 240 3651
refl 24550
law 24555
subst 24553 23937 240 24554 24556
= 20047 20049
spec 5024 127 5025
spec 24558 240 24559
subst 24547 24550 24548 24557 24560
subst 24547 24548 24376 24549 24561
= 23259 3968
= 241 1
spec 6078 51 6079
= 1 3179
= 3179 1
= 8339 193
add0 127
law 24569
refl 5701
law 24571
subst 24568 2700 127 24570 24572
addS 127 0
law 24574
subst 24567 5701 238 24573 24575
refl 3016
law 24577
subst 24566 3016 238 24576 24578
subst 24564 3016 6073 24565 24579
refl 23224
law 24581
subst 24563 238 6073 24580 24582
subst 24544 24545 24376 24562 24583
refl 23225
law 24585
subst 24543 23224 24376 24584 24586
subst 24491 24525 24492 24542 24587
subst 24491 24492 24377 24524 24588
refl 24488
law 24590
subst 24490 23225 24377 24589 24591
= 24244 23265
spec 5008 1 5009
refl 24240
law 24595
subst 24593 8 13 24594 24596
subst 24375 24488 24378 24592 24597
subst 24375 24378 24275 24487 24598
refl 24241
law 24600
subst 24374 24240 24275 24599 24601
subst 24270 24276 24268 24373 24602
subst 24269 24241 24268 24603 24601
+ 24265 24385
+ 4081 127
+ 18943 24606
+ 17 24607
+ 24608 24388
= 24609 1
+ 8305 24264
+ 24262 24611
+ 1 24612
+ 5 24613
+ 378 24607
+ 20092 24615
+ 5 24616
+ 17 24617
= 24618 1
+ 5 24612
+ 1 24620
+ 17 24616
+ 5 24622
= 24623 8
= 24622 1
+ 5 24611
+ 24262 24626
+ 17 24615
+ 20092 24628
= 24629 24294
+ 17 24301
+ 378 25
= 24631 24632
+ 5 113
= 24327 24634
all 24635
spec 34 5 3651
spec 24636 8305 24637
spec 24633 24264 24638
refl 24627
law 24640
subst 24630 24626 24266 24639 24641
+ 17 24294
+ 20092 25
= 24643 24644
spec 24636 24262 24637
spec 24645 24611 24646
subst 24625 24627 24267 24642 24647
refl 24621
law 24649
subst 24624 24620 24267 24648 24650
spec 24636 1 24637
spec 32 24612 24652
subst 24619 24621 24268 24651 24653
+ 24264 24385
+ 5 24655
+ 24607 24388
+ 17 24657
= 24658 25
= 24657 1
+ 8305 24263
+ 24262 24661
+ 1 24662
+ 18924 24663
+ 378 24606
+ 20092 24665
+ 5 24666
+ 18943 24667
= 24668 1
+ 18924 24662
+ 1 24670
+ 18943 24666
+ 5 24672
= 24673 8
= 24672 1
+ 18924 24661
+ 24262 24676
+ 18943 24665
+ 20092 24678
= 24679 24294
+ 18943 24301
+ 18943 1
+ 378 24682
= 24681 24683
+ 19074 1
+ 5 24685
= 24315 24686
all 24687
spec 34 18924 3651
spec 24688 8305 24689
spec 24684 24263 24690
refl 24677
law 24692
subst 24680 24676 24611 24691 24693
+ 18943 24294
+ 20092 24682
= 24695 24696
spec 24688 24262 24689
spec 24697 24661 24698
subst 24675 24677 24612 24694 24699
refl 24671
law 24701
subst 24674 24670 24612 24700 24702
+ 18943 8
+ 5 24682
= 24704 24705
spec 24688 1 24689
spec 24706 24662 24707
subst 24669 24671 24613 24703 24708
+ 24263 24385
+ 18924 24710
+ 24606 24388
+ 18943 24712
= 24713 24682
= 24712 1
+ 8305 112
+ 24262 24716
+ 1 24717
+ 2757 24718
+ 378 127
+ 20092 24720
+ 5 24721
+ 4081 24722
= 24723 1
+ 2757 24717
+ 1 24725
+ 4081 24721
+ 5 24727
= 24728 8
= 24727 1
+ 2757 24716
+ 24262 24731
+ 4081 24720
+ 20092 24733
= 24734 24294
+ 4081 24301
+ 378 24310
= 24736 24737
+ 11548 8
+ 5 18328
= 24739 24740
all 24741
spec 34 2757 3651
spec 24742 8305 24743
spec 24738 112 24744
refl 24732
law 24746
subst 24735 24731 24661 24745 24747
+ 4081 24294
+ 20092 24310
= 24749 24750
spec 24742 24262 24743
spec 24751 24716 24752
subst 24730 24732 24662 24748 24753
refl 24726
law 24755
subst 24729 24725 24662 24754 24756
+ 4081 8
+ 5 24310
= 24758 24759
spec 24742 1 24743
spec 24760 24717 24761
subst 24724 24726 24663 24757 24762
+ 112 24385
+ 2757 24764
+ 127 24388
+ 4081 24766
= 24767 24310
= 24766 1
+ 112 24384
+ 1 24770
+ 127 24387
+ 5 24772
= 24773 8
= 24772 1
+ 112 8305
+ 24262 24776
+ 127 378
+ 20092 24778
= 24779 24294
spec 5692 8305 5693
refl 24777
law 24782
subst 24780 24776 24716 24781 24783
+ 127 24294
+ 20092 128
= 24785 24786
spec 6708 24262 6709
spec 24787 8305 24788
subst 24775 24777 24717 24784 24789
refl 24771
law 24791
subst 24774 24770 24717 24790 24792
+ 5 128
= 18355 24794
spec 6708 1 6709
spec 24795 24384 24796
subst 24769 24771 24718 24793 24797
refl 24765
law 24799
subst 24768 24764 24718 24798 24800
+ 24606 1
+ 4081 128
= 24802 24803
+ 11548 5
+ 24805 1
= 24806 24739
all 24807
spec 23 2757 3651
spec 24808 112 24809
spec 24804 24385 24810
subst 24715 24765 24719 24801 24811
subst 24715 24719 24663 24763 24812
refl 24711
law 24814
subst 24714 24710 24663 24813 24815
+ 24607 1
+ 18943 24802
= 24817 24818
spec 24317 24263 24318
spec 24819 24385 24820
subst 24660 24711 24664 24816 24821
subst 24660 24664 24613 24709 24822
refl 24656
law 24824
subst 24659 24655 24613 24823 24825
+ 24608 1
+ 17 24817
= 24827 24828
spec 24329 24264 24330
spec 24829 24385 24830
subst 24610 24656 24614 24826 24831
subst 24610 24614 24268 24654 24832
+ 24265 24011
+ 24608 24254
= 24835 24827
= 24254 1
* 24377 1
* 24381 5
= 24839 1
* 24376 1
+ 55 24841
* 24380 5
+ 358 24843
= 24844 1
+ 1 24841
+ 5 24843
= 24847 8
= 24843 1
* 18923 1
+ 24850 8431
* 18916 5
+ 24852 7940
= 24853 1
+ 24262 8431
+ 20092 7940
= 24856 24294
refl 24855
law 24858
subst 24857 8431 8305 8435 24859
= 24853 20056
= 24852 1
* 127 8305
* 240 378
= 24864 1
* 9465 240
* 2757 1
* 5 8431
= 24867 24868
spec 85 127 8385
spec 24869 240 24870
* 7860 240
* 3957 377
= 24873 3968
= 8431 8305
spec 66 127 3651
spec 24875 1 24876
refl 24872
law 24878
subst 24874 7860 9465 24877 24879
= 1 24873
spec 19786 1 19787
spec 19399 240 24882
subst 24881 24872 24863 24883 24879
subst 24865 24872 24866 24880 24884
subst 24865 24866 24262 24871 24885
* 127 8431
* 240 7940
= 24888 8431
refl 24887
law 24890
subst 24889 8431 8305 8435 24891
spec 20259 1 20260
subst 24862 24887 24863 24892 24893
subst 24862 24863 24262 24886 24894
refl 24851
law 24896
subst 24861 24850 24262 24895 24897
subst 24854 24855 24384 24860 24898
* 24380 1
+ 20257 3967
= 24900 24901
* 24516 1
+ 20283 59
= 24903 24904
all 24905
spec 80 18923 3651
spec 24906 240 24907
spec 24902 1 24908
subst 24849 24851 24384 24899 24909
refl 24846
law 24911
subst 24848 24841 24384 24910 24912
+ 1 24843
= 24844 24914
refl 24842
law 24916
subst 24915 55 1 20058 24917
subst 24845 24846 24385 24913 24918
* 24381 1
+ 55 24900
= 24920 24921
spec 5024 24376 5025
spec 24922 1 24923
subst 24840 24842 24385 24919 24924
= 24254 64
subst 24926 23225 24377 24589 24257
subst 24837 24838 24385 24925 24927
refl 24834
law 24929
subst 24836 24011 24385 24928 24930
+ 1 24254
= 24260 24932
= 24251 1
= 24251 5691
= 24250 1
= 24250 70
refl 24247
law 24938
subst 24937 23225 24377 24589 24939
subst 24936 24411 24272 24445 24940
refl 24248
law 24942
subst 24935 24247 24272 24941 24943
subst 24934 24297 24265 24333 24944
+ 24248 24011
refl 24946
law 24947
subst 24933 24248 24265 24945 24948
subst 24261 24834 24605 24931 24949
subst 24261 24605 24268 24833 24950
subst 24261 24268 24241 24604 24951
subst 24253 24011 17 24259 24952
subst 24246 24248 377 24249 24953
mp 24242 24243 24954
intro 24955
mp 24239 3651 24956
intro 24957
gen 24958
mp 24234 3651 24959
intro 24960
dne 24961
mp 24231 3651 24962
intro 24963
gen 24964
mp 332 24227 24965
intro 24966
dne 24967
mp 811 24221 24968
intro 24969
intro 24970
intro 24971
gen 24972
gen 24973
gen 24974
gen 24975
gen 24976
mp 821 24214 24977
intro 24978
+ 14908 17
* 921 24980
+ 112 24981
= 24982 1
* 1 7806
* 112 112
* 17 24985
* 1 24986
+ 17 7806
+ 5 24988
+ 24987 24989
+ 24984 24990
+ 18913 24991
+ 64 24992
* 5 24980
+ 24994 112
* 24995 238
+ 24996 17
= 1 24997
= 24997 1
+ 24987 24988
+ 24984 25000
+ 18913 25001
+ 64 25002
+ 25003 5
* 5 9988
* 127 127
* 112 25006
* 5 25007
+ 112 9988
+ 25008 25009
+ 25005 25010
+ 18952 25011
+ 5013 25012
+ 25013 17
= 25014 1
+ 25002 5
+ 64 25016
+ 25012 17
+ 5013 25018
= 25019 19649
= 25018 1
+ 25001 5
+ 18913 25022
+ 25011 17
+ 18952 25024
= 25025 18981
= 25024 1
+ 25000 5
+ 24984 25028
+ 25010 17
+ 25005 25030
+ 25005 1
= 25031 25032
= 25030 1
+ 24988 5
+ 24987 25035
+ 25009 17
+ 25008 25037
+ 25008 1
= 25038 25039
= 25037 1
+ 5 7806
+ 17 25042
+ 112 25
+ 17 113
= 25044 25045
all 24795
spec 34 17 3651
spec 25047 5 25048
spec 25046 7806 25049
+ 17 19633
+ 9988 17
+ 112 25052
= 25053 113
+ 9988 1
+ 1 9988
= 25055 25056
spec 15 7806 3651
spec 25057 5 25058
refl 25051
law 25060
subst 25054 19633 25042 25059 25061
+ 25009 1
+ 112 25055
= 25063 25064
spec 18357 7806 18358
spec 25065 5 25066
subst 25041 25051 25043 25062 25067
subst 25041 25043 24989 25050 25068
refl 25036
law 25070
subst 25040 25035 24989 25069 25071
+ 25010 1
+ 25008 25063
= 25073 25074
* 240 240
* 127 25076
* 17 25077
+ 25078 5
+ 25079 1
+ 25078 8
= 25080 25081
all 25082
spec 23 24987 3651
spec 25083 24988 25084
spec 25075 5 25085
subst 25034 25036 24990 25072 25086
refl 25029
law 25088
subst 25033 25028 24990 25087 25089
+ 25011 1
+ 25005 25073
= 25091 25092
* 17 18923
+ 25094 5
+ 25095 1
+ 25094 8
= 25096 25097
all 25098
spec 23 24984 3651
spec 25099 25000 25100
spec 25093 5 25101
subst 25027 25029 24991 25090 25102
refl 25023
law 25104
subst 25026 25022 24991 25103 25105
+ 25012 1
+ 18952 25091
= 25107 25108
spec 19354 25001 19355
spec 25109 5 25110
subst 25021 25023 24992 25106 25111
refl 25017
law 25113
subst 25020 25016 24992 25112 25114
+ 25013 1
+ 5013 25107
= 25116 25117
spec 20509 25002 20510
spec 25118 5 25119
subst 25015 25017 24993 25115 25120
= 24997 42
= 24996 1
+ 24984 17
+ 64 25124
* 25125 5689
+ 25005 112
+ 5013 25127
* 25128 6073
= 25129 1
+ 64 18913
+ 25131 25001
+ 5013 18952
+ 25133 1
+ 5013 18981
= 25134 25135
spec 20509 18913 20510
spec 25136 25001 25137
* 64 5689
* 25124 5689
+ 25139 25140
* 5013 6073
* 25127 6073
+ 25142 25143
= 25144 1
+ 25131 25140
+ 25133 25143
= 25147 25134
= 25143 1
+ 24984 24987
+ 25150 24988
+ 25005 25008
+ 25152 1
+ 25005 25039
= 25153 25154
spec 25099 24987 25100
spec 25155 24988 25156
* 24984 5689
* 17 5689
+ 25158 25159
* 25005 6073
* 112 6073
+ 25161 25162
= 25163 1
+ 25150 25159
+ 25152 25162
= 25166 25153
= 25162 1
+ 7877 7806
* 112 51
+ 25170 9988
= 25171 25056
spec 53 17 3651
refl 25169
law 25174
subst 25172 7877 17 25173 25175
* 112 476
+ 25170 648
= 25177 25178
spec 7863 51 7864
spec 25179 112 25180
subst 25168 25169 24988 25176 25181
refl 25165
law 25183
subst 25167 25159 24988 25182 25184
+ 1 25162
= 25163 25186
= 25161 1
* 24984 51
* 24984 112
+ 25189 25190
* 25005 51
* 25005 127
+ 25192 25193
= 25194 1
+ 24984 25190
+ 25005 25193
= 25197 25032
= 25193 1
* 7806 112
* 1 25200
* 9988 127
* 5 25202
= 25203 59
* 112 7860
= 9991 25205
spec 7840 112 7841
spec 25206 112 25207
refl 25201
law 25209
subst 25204 25200 24986 25208 25210
* 25005 1
* 5 9991
= 25212 25213
spec 85 7806 8385
spec 25214 112 25215
subst 25199 25201 24987 25211 25216
refl 25196
law 25218
subst 25198 25190 24987 25217 25219
+ 1 25193
= 25194 25221
spec 53 24984 3651
refl 25191
law 25224
subst 25222 25189 24984 25223 25225
subst 25195 25196 25150 25220 25226
* 25005 476
+ 25192 25212
= 25228 25229
* 25094 8
* 25094 5
* 25094 1
+ 25232 25233
= 25231 25234
all 25235
spec 74 24984 3651
spec 25236 51 25237
spec 25230 112 25238
subst 25188 25191 25150 25227 25239
refl 25160
law 25241
subst 25187 25158 25150 25240 25242
subst 25164 25165 25151 25185 25243
* 25127 1
+ 25212 648
= 25245 25246
* 25095 1
+ 25233 59
= 25248 25249
all 25250
spec 80 24984 3651
spec 25251 17 25252
spec 25247 5689 25253
subst 25149 25160 25151 25244 25254
subst 25149 25151 25001 25157 25255
refl 25146
law 25257
subst 25148 25140 25001 25256 25258
+ 1 25143
= 25144 25260
= 25142 1
* 64 51
+ 25263 19580
* 5013 51
+ 25265 19583
= 25266 1
+ 64 19580
+ 5013 19583
= 25269 19649
refl 25268
law 25271
subst 25270 19580 18913 19625 25272
+ 1 19583
= 25266 25274
spec 53 64 3651
refl 25264
law 25277
subst 25275 25263 64 25276 25278
subst 25267 25268 25131 25273 25279
* 5013 476
+ 25265 19621
= 25281 25282
spec 20473 51 20474
spec 25283 112 25284
subst 25262 25264 25131 25280 25285
refl 25141
law 25287
subst 25261 25139 25131 25286 25288
subst 25145 25146 25132 25259 25289
* 25128 1
+ 19621 25245
= 25291 25292
spec 19637 25124 19638
spec 25293 5689 25294
subst 25130 25141 25132 25290 25295
subst 25130 25132 25003 25138 25296
* 25125 261
* 25128 238
= 25299 25291
refl 25298
law 25301
subst 25300 261 5689 5712 25302
= 24996 9276
= 24995 1
+ 64 24984
+ 25306 17
+ 5013 25005
+ 25308 1
+ 5013 25032
= 25309 25310
spec 20509 24984 20510
spec 25311 17 25312
= 24995 6715
= 24994 1
* 1 25042
* 5 25
+ 5013 59
= 25317 25318
spec 73 5 8321
spec 25319 7806 25320
= 24994 59
= 24980 1
= 24980 42
spec 9466 17 9467
refl 790
law 25326
subst 25324 704 7806 25325 25327
subst 25323 19633 25042 25059 25328
refl 793
law 25330
subst 25322 790 25042 25329 25331
subst 25315 25316 25306 25321 25332
refl 794
law 25334
subst 25314 793 25306 25333 25335
subst 25305 25307 25125 25313 25336
refl 795
law 25338
subst 25304 794 25125 25337 25339
subst 25123 25298 25126 25303 25340
subst 25123 25126 25003 25297 25341
refl 796
law 25343
subst 25122 795 25003 25342 25344
subst 24999 25004 24993 25121 25345
subst 24998 796 24993 25346 25344
+ 24987 25042
+ 24984 25348
+ 18913 25349
+ 64 25350
+ 17 25351
+ 17 9988
+ 25008 25353
+ 25005 25354
+ 18952 25355
+ 5013 25356
+ 112 25357
= 25358 1
+ 17 25350
+ 64 25360
+ 112 25356
+ 5013 25362
= 25363 19649
= 25362 1
+ 17 25349
+ 18913 25366
+ 112 25355
+ 18952 25368
= 25369 18981
= 25368 1
+ 17 25348
+ 24984 25372
+ 112 25354
+ 25005 25374
= 25375 25032
= 25374 1
+ 24987 25043
+ 112 25353
+ 25008 25379
= 25380 25039
refl 25378
law 25382
subst 25381 25043 24989 25050 25383
+ 112 25039
+ 25008 113
= 25385 25386
spec 25047 24987 25048
spec 25387 25042 25388
subst 25377 25378 24990 25384 25389
refl 25373
law 25391
subst 25376 25372 24990 25390 25392
+ 112 25032
+ 25005 113
= 25394 25395
spec 25047 24984 25048
spec 25396 25348 25397
subst 25371 25373 24991 25393 25398
refl 25367
law 25400
subst 25370 25366 24991 25399 25401
+ 112 18981
+ 18952 113
= 25403 25404
spec 25047 18913 25048
spec 25405 25349 25406
subst 25365 25367 24992 25402 25407
refl 25361
law 25409
subst 25364 25360 24992 25408 25410
+ 112 19649
+ 5013 113
= 25412 25413
spec 25047 64 25048
spec 25414 25350 25415
subst 25359 25361 24993 25411 25416
= 24982 113
= 24981 1
+ 1 2914
+ 51 25420
* 25421 25042
+ 5 14052
+ 51 25423
* 25424 25353
= 25425 1
+ 18913 25150
+ 64 25427
+ 25042 25428
+ 18952 25152
+ 5013 25430
+ 25353 25431
= 25432 1
+ 24987 7806
+ 24984 25434
+ 18913 25435
+ 64 25436
+ 5 25437
+ 25008 9988
+ 25005 25439
+ 18952 25440
+ 5013 25441
+ 17 25442
= 25443 1
+ 5 25436
+ 64 25445
+ 17 25441
+ 5013 25447
= 25448 19649
= 25447 1
+ 5 25435
+ 18913 25451
+ 17 25440
+ 18952 25453
= 25454 18981
= 25453 1
+ 5 25434
+ 24984 25457
+ 17 25439
+ 25005 25459
= 25460 25032
+ 17 25039
+ 25008 25
= 25462 25463
spec 24636 24987 24637
spec 25464 7806 25465
refl 25458
law 25467
subst 25461 25457 25348 25466 25468
+ 17 25032
+ 25005 25
= 25470 25471
spec 24636 24984 24637
spec 25472 25434 25473
subst 25456 25458 25349 25469 25474
refl 25452
law 25476
subst 25455 25451 25349 25475 25477
+ 17 18981
+ 18952 25
= 25479 25480
spec 24636 18913 24637
spec 25481 25435 25482
subst 25450 25452 25350 25478 25483
refl 25446
law 25485
subst 25449 25445 25350 25484 25486
+ 17 19649
+ 5013 25
= 25488 25489
spec 24636 64 24637
spec 25490 25436 25491
subst 25444 25446 25351 25487 25492
+ 7806 25428
+ 5 25494
+ 9988 25431
+ 17 25496
= 25497 25
= 25496 1
+ 7806 25427
+ 64 25500
+ 9988 25430
+ 5013 25502
= 25503 19649
= 25502 1
+ 7806 25150
+ 18913 25506
+ 9988 25152
+ 18952 25508
= 25509 18981
= 25508 1
+ 7806 24987
+ 24984 25512
+ 9988 25008
+ 25005 25514
= 25515 25032
spec 25057 24987 25058
refl 25513
law 25518
subst 25516 25512 25434 25517 25519
+ 9988 25032
+ 25005 25055
= 25521 25522
+ 18923 8
+ 18923 1
+ 5 25525
= 25524 25526
all 25527
spec 34 7806 3651
spec 25528 24984 25529
spec 25523 24987 25530
subst 25511 25513 25435 25520 25531
refl 25507
law 25533
subst 25510 25506 25435 25532 25534
+ 9988 18981
+ 18952 25055
= 25536 25537
spec 25528 18913 25529
spec 25538 25150 25539
subst 25505 25507 25436 25535 25540
refl 25501
law 25542
subst 25504 25500 25436 25541 25543
+ 9988 19649
+ 5013 25055
= 25545 25546
spec 25528 64 25529
spec 25547 25427 25548
subst 25499 25501 25437 25544 25549
refl 25495
law 25551
subst 25498 25494 25437 25550 25552
+ 25353 1
+ 17 25055
= 25554 25555
spec 24329 7806 24330
spec 25556 25428 25557
subst 25433 25495 25438 25553 25558
subst 25433 25438 25351 25493 25559
* 51 25042
* 25420 25042
+ 25561 25562
* 51 25353
* 25423 25353
+ 25564 25565
= 25566 1
+ 25042 25562
+ 25353 25565
= 25569 25554
= 25565 1
+ 18913 24987
+ 25306 25572
+ 18952 25008
+ 25308 25574
= 25575 1
+ 24984 25572
+ 64 25577
+ 25005 25574
+ 5013 25579
= 25580 19649
+ 25005 18981
+ 18952 25032
= 25582 25583
+ 25094 1
+ 5 25585
= 25097 25586
all 25587
spec 34 24984 3651
spec 25588 18913 25589
spec 25584 24987 25590
refl 25578
law 25592
subst 25581 25577 25427 25591 25593
spec 25311 25572 25312
subst 25576 25578 25428 25594 25595
* 2914 25042
+ 25316 25597
* 5 25353
* 14052 25353
+ 25599 25600
= 25601 1
+ 25306 25597
+ 25308 25600
= 25604 25309
= 25600 1
* 2914 5
* 2914 7806
+ 25607 25608
* 14052 17
* 14052 9988
+ 25610 25611
= 25612 1
+ 18913 25608
+ 18952 25611
= 25615 18981
= 25611 1
* 112 7806
* 1 25618
* 127 9988
* 5 25620
= 25621 59
= 25620 1
* 704 112
* 14908 127
= 25625 9465
refl 25624
law 25627
subst 25626 704 7806 25325 25628
= 1 25625
* 14908 1
* 127 648
= 25631 25632
spec 19400 17 19401
spec 25633 112 25634
subst 25630 25624 25618 25635 25628
subst 25623 25624 25200 25629 25636
subst 25623 25200 24986 25208 25637
refl 25619
law 25639
subst 25622 25618 24986 25638 25640
* 14052 1
* 5 7860
= 25642 25643
spec 85 112 8385
spec 25644 7806 25645
subst 25617 25619 24987 25641 25646
refl 25614
law 25648
subst 25616 25608 24987 25647 25649
+ 1 25611
= 25612 25651
= 25610 1
* 1 148
* 5 146
= 25655 59
refl 25654
law 25657
subst 25656 148 2977 9468 25658
spec 25644 5 25645
subst 25653 25654 18913 25659 25660
refl 25609
law 25662
subst 25652 25607 18913 25661 25663
subst 25613 25614 25572 25650 25664
* 14052 25
+ 25610 25642
= 25666 25667
* 8364 8
* 8364 5
+ 25670 8422
= 25669 25671
all 25672
spec 74 2914 3651
spec 25673 5 25674
spec 25668 7806 25675
subst 25606 25609 25572 25665 25676
refl 25603
law 25678
subst 25605 25597 25572 25677 25679
+ 1 25600
= 25601 25681
refl 25598
law 25683
subst 25682 25316 25306 25321 25684
subst 25602 25603 25573 25680 25685
* 25423 1
+ 59 25642
= 25687 25688
spec 79 2914 24483
spec 25689 25042 25690
subst 25571 25598 25573 25686 25691
subst 25571 25573 25428 25596 25692
refl 25568
law 25694
subst 25570 25562 25428 25693 25695
+ 1 25565
= 25566 25697
= 25564 1
+ 358 7916
* 51 9988
+ 5012 25701
= 25702 1
+ 5 7916
+ 17 25701
= 25705 25
spec 56 7806 3651
refl 25704
law 25708
subst 25706 7916 7806 25707 25709
+ 1 25701
= 25702 25711
refl 25700
law 25713
subst 25712 358 5 5017 25714
subst 25703 25704 25042 25710 25715
* 51 25
+ 5012 55
= 25717 25718
spec 19559 5 19560
spec 25719 7806 25720
subst 25699 25700 25042 25716 25721
refl 25563
law 25723
subst 25698 25561 25042 25722 25724
subst 25567 25568 25429 25696 25725
* 25424 1
+ 55 25687
= 25727 25728
spec 5024 25420 5025
spec 25729 25042 25730
subst 25426 25563 25429 25726 25731
subst 25426 25429 25351 25560 25732
* 25421 790
* 25424 24980
= 25735 25727
refl 25734
law 25737
subst 25736 790 25042 25329 25738
* 1 24980
= 24981 25740
= 921 1
+ 25420 51
+ 25423 51
= 25744 1
+ 51 2914
+ 1 25746
+ 5 476
= 25748 10942
spec 34 1 3651
spec 33 51 25750
spec 25749 2914 25751
+ 2914 51
+ 1 25753
+ 14052 51
+ 5 25755
= 25756 8
+ 14052 1
+ 1 14052
= 25758 25759
spec 15 2914 3651
spec 25760 51 25761
refl 25754
law 25763
subst 25757 25753 25746 25762 25764
+ 25423 1
+ 5 25758
= 25766 25767
spec 22 2914 24370
spec 25768 51 25769
subst 25745 25754 25747 25765 25770
subst 25745 25747 25421 25752 25771
s 25420
= 1 25744
+ 25420 0
s 25775
+ 25423 0
s 25777
= 25778 193
add0 25420
law 25780
refl 25776
law 25782
subst 25779 25775 25420 25781 25783
addS 25420 0
law 25785
subst 25745 25776 25773 25784 25786
refl 25743
law 25788
subst 25774 25743 25773 25787 25789
= 921 193
= 246 1
* 5689 1
* 6073 5
= 25794 1
+ 55 648
+ 358 7836
= 25797 1
+ 1 648
+ 5 7836
= 25800 8
spec 9466 1 9467
refl 25799
law 25803
subst 25801 648 2914 25802 25804
+ 1 7836
= 25797 25806
refl 25796
law 25808
subst 25807 55 1 20058 25809
subst 25798 25799 25420 25805 25810
spec 9480 1 9481
subst 25795 25796 25420 25811 25812
= 246 64
refl 266
law 25815
subst 25814 261 5689 5712 25816
subst 25792 25793 25420 25813 25817
refl 789
law 25819
subst 25791 266 25420 25818 25820
subst 25742 25773 25743 25790 25821
subst 25742 25743 25421 25772 25822
refl 791
law 25824
subst 25741 789 25421 25823 25825
subst 25419 25734 25422 25739 25826
subst 25419 25422 25351 25733 25827
refl 792
law 25829
subst 25418 791 25351 25828 25830
subst 24983 25352 24993 25417 25831
subst 24983 24993 796 25347 25832
gen 25833
gen 25834
gen 25835
gen 25836
mp 801 24979 25837
intro 25838
imp 770 23819
all 25840
imp 25841 89
all 25842
imp 25843 89
imp 204 25844
all 25845
spec 25845 1 3651
spec 92 1 3651
mp 92 25847 25848
intro 25849
imp 278 23819
all 25851
imp 25852 89
all 25853
imp 25854 89
imp 234 25855
imp 25845 25856
all 25857
imp 1657 779
all 25859
imp 25860 89
all 25861
imp 25862 89
imp 97 25863
ind 25845
* 6 112
s 25866
* 25867 1
* 294 0
s 25869
= 25868 25870
imp 25871 89
all 25872
imp 25873 89
imp 1657 25874
all 25875
spec 25861 0 3651
spec 181 1 3651
imp 97 186
imp 376 25879
all 20673
spec 125 193 3651
spec 25881 0 25882
spec 25880 1 25883
mp 1657 25884 3651
mp 97 25885 15750
mp 180 25878 25886
intro 25887
dne 25888
intro 25889
gen 25890
mp 25876 25877 25891
intro 25892
intro 25893
mp 25864 25865 25894
spec 23760 5 23761
mp 102 25896 23763
mp 234 25897 3651
mp 204 3651 25898
* 23260 17
s 25900
= 23829 25901
imp 25902 89
all 25903
imp 25904 89
imp 6516 25905
all 25906
imp 25907 89
all 25908
imp 25909 89
* 731 5
= 25911 24012
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
all 25916
* 845 5
= 25918 24024
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
all 25923
imp 25924 89
imp 2315 25925
imp 17003 25926
imp 23258 25927
imp 23251 25928
imp 22846 23308
imp 639 25930
all 25931
* 940 5
s 24050
= 25933 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 234 25941
imp 7107 25942
imp 25932 25943
imp 23304 25944
all 25945
= 476 541
imp 25947 89
all 25948
imp 25949 89
= 59 945
imp 25951 89
all 25952
imp 25953 89
imp 719 25954
imp 639 25955
all 25956
* 973 5
* 22580 1
s 25959
= 25958 25960
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
all 25965
imp 25966 89
imp 234 25967
imp 433 25968
imp 25957 25969
imp 25950 25970
all 25971
all 25972
spec 747 112 3651
spec 25973 17 25974
spec 25946 17 25975
spec 25929 5 25976
mp 715 25977 3651
mp 726 25978 3651
spec 92 17 3651
mp 16947 25979 25980
mp 995 25981 3651
= 7 241
imp 25983 89
all 25984
imp 25985 89
* 24154 17
s 25987
= 24182 25988
imp 25989 89
all 25990
imp 25991 89
imp 25986 25992
all 25993
imp 25994 89
all 25995
imp 25996 89
* 23513 1
* 23544 17
s 25999
= 25998 26000
imp 26001 89
all 26002
imp 26003 89
imp 3450 26004
all 26005
imp 26006 89
all 26007
imp 26008 89
* 127 25988
+ 26010 17
* 24154 26011
s 26012
= 24182 26013
imp 26014 89
all 26015
imp 26016 89
imp 25986 26017
all 26018
* 17 24012
+ 26020 1
spec 26007 26021 3651
* 973 1
= 26023 5
imp 26024 89
all 26025
imp 26026 89
s 24254
* 23883 26028
* 112 26028
+ 26030 5
* 23260 26031
s 26032
= 1 26013
* 24154 1
s 26035
* 127 26036
+ 26037 1
* 24154 26038
s 26039
* 24156 26036
= 26040 26041
* 23544 1
s 26043
* 5 26044
+ 26045 1
* 23544 26046
s 26047
* 23544 5
s 26049
* 26050 26044
= 26048 26051
all 26052
spec 758 23260 3651
spec 26053 112 26054
spec 26042 5 26055
refl 26033
law 26057
subst 26034 26033 26029 26056 26058
imp 7353 89
* 24156 25988
= 24182 26061
imp 26062 89
all 26063
imp 26064 89
* 23544 240
s 26066
= 26023 26067
imp 26068 89
all 26069
imp 26070 89
* 26067 5
= 26023 26072
imp 26073 89
all 26074
imp 26075 89
imp 26071 26076
= 24106 17
imp 26078 89
all 26079
imp 26080 89
= 24106 69
imp 26082 89
all 26083
imp 26084 89
imp 26081 26085
all 26086
* 193 377
s 26088
spec 659 26089 3651
spec 26087 23883 26090
spec 26077 26028 26091
= 25998 26067
imp 26093 89
all 26094
imp 26095 89
imp 2594 26096
spec 26097 1 3651
spec 210 1 3651
spec 209 127 26099
spec 662 1 3651
spec 661 127 26101
mp 25986 26102 3651
mp 7060 26100 26103
mp 26060 26104 3651
mp 2507 26098 26105
mp 24186 26092 26106
mp 26065 3651 26107
intro 26108
* 23544 112
s 26110
* 26067 26111
= 25998 26112
imp 26113 89
all 26114
imp 26115 89
subst 3654 1 127 3651 3691
* 505 945
s 26118
* 26119 1
= 26120 5
imp 26121 89
all 26122
imp 26123 89
* 26028 23883
= 1 26061
* 24156 1
* 1 24156
= 26127 26128
spec 66 23883 3651
spec 26129 26028 26130
refl 26029
law 26132
subst 26126 26029 26125 26131 26133
* 22550 1
= 26135 25988
imp 26136 89
all 26137
imp 26138 89
= 26120 26111
imp 26140 89
all 26141
imp 26142 89
* 26111 5
= 26120 26144
imp 26145 89
all 26146
imp 26147 89
imp 26143 26148
* 1065 978
s 26150
* 26151 1
= 26152 17
imp 26153 89
all 26154
imp 26155 89
= 26152 69
imp 26157 89
all 26158
imp 26159 89
imp 26156 26160
all 26161
spec 659 22521 3651
spec 26162 26028 26163
spec 26149 23883 26164
* 22521 17
= 26166 26028
spec 26137 17 3651
mp 26167 26168 3651
intro 26169
mp 26139 26165 26170
subst 26124 26125 26029 26134 26171
subst 26116 127 1 26117 26172
mp 26065 3651 26173
intro 26174
mp 26060 26109 26175
intro 26176
dne 26177
subst 26027 26029 26033 26059 26178
intro 26179
gen 26180
mp 26019 26022 26181
intro 26182
mp 26009 3651 26183
intro 26184
gen 26185
mp 25914 3651 26186
intro 26187
dne 26188
mp 25997 3651 26189
intro 26190
gen 26191
mp 25917 25982 26192
intro 26193
dne 26194
mp 25910 3651 26195
intro 26196
gen 26197
mp 25843 25899 26198
intro 26199
dne 26200
intro 26201
intro 26202
gen 26203
mp 25858 25895 26204
mp 25846 25850 26205
intro 26206
intro 26207
gen 26208
gen 26209
mp 788 25839 26210
intro 26211
s 148
* 17 26213
+ 26214 5
* 112 26215
s 26216
= 26217 1
* 17 17
* 5 26219
* 1 26220
+ 4990 5013
+ 26221 26222
+ 51 26223
s 704
* 26225 26213
= 1 26226
= 26226 1
+ 51 5013
+ 51 4990
* 26229 26230
+ 51 7806
+ 51 2977
* 26232 26233
= 26234 1
+ 26221 5013
+ 26230 26236
* 5 24986
+ 26238 7806
+ 26233 26239
= 26240 1
+ 4990 26236
+ 51 26242
+ 2977 26239
+ 51 26244
= 26245 476
+ 26238 1
+ 2977 26247
+ 26238 8378
= 26248 26249
+ 13241 8
+ 13241 1
+ 5 26252
= 26251 26253
all 26254
spec 34 4990 3651
spec 26255 26221 26256
spec 26250 5013 26257
refl 26243
law 26259
subst 26246 26242 26223 26258 26260
+ 26233 1
+ 51 8378
= 26262 26263
spec 10944 4990 10945
spec 26264 26236 26265
subst 26241 26243 26224 26261 26266
* 51 26230
* 5013 26230
+ 26268 26269
* 51 26233
* 7806 26233
+ 26271 26272
= 26273 1
+ 26230 26269
+ 26233 26272
= 26276 26262
= 26272 1
+ 5013 26221
+ 1 7806
= 7808 26280
spec 15 5013 3651
spec 26281 26221 26282
* 5013 4990
+ 25265 26284
* 7806 51
* 7806 2977
+ 26286 26287
= 26288 1
+ 5013 26284
+ 7806 26287
= 26291 7808
= 26287 1
* 1 26219
* 5 26294
* 5 24985
* 17 26296
= 26297 1
* 64 26219
spec 19623 26219 19624
* 59 26219
* 69 24985
* 1 24985
= 26302 26303
refl 26301
law 26305
subst 26304 59 64 19659 26306
= 1 26302
spec 84 26219 19664
subst 26308 26301 26295 26309 26306
subst 26298 26301 26299 26307 26310
subst 26298 26299 26221 26300 26311
* 17 4990
* 5 26313
* 112 2977
* 17 26315
= 26316 70
= 26315 1
* 4990 17
spec 8384 17 8386
* 70 17
* 148 112
= 26322 2914
refl 26321
law 26324
subst 26323 70 4990 8391 26325
= 1 26322
spec 7817 17 8396
subst 26327 26321 26313 26328 26325
subst 26318 26321 26319 26326 26329
subst 26318 26319 26294 26320 26330
refl 26314
law 26332
subst 26317 26313 26294 26331 26333
spec 7814 4990 7820
subst 26293 26314 26295 26334 26335
subst 26293 26295 26221 26312 26336
refl 26290
law 26338
subst 26292 26284 26221 26337 26339
+ 1 26287
= 26288 26341
spec 53 5013 3651
refl 26285
law 26344
subst 26342 25265 5013 26343 26345
subst 26289 26290 26279 26340 26346
* 7806 476
+ 26286 7812
= 26348 26349
* 9988 8
* 9988 5
+ 26352 9991
= 26351 26353
all 26354
spec 74 5013 3651
spec 26355 51 26356
spec 26350 4990 26357
subst 26278 26285 26279 26347 26358
subst 26278 26279 26236 26283 26359
refl 26275
law 26361
subst 26277 26269 26236 26360 26362
+ 1 26272
= 26273 26364
= 26271 1
* 51 4990
+ 14081 26367
* 51 2977
+ 14081 26369
= 26370 1
+ 51 26367
+ 51 26369
= 26373 476
spec 56 4990 3651
refl 26372
law 26376
subst 26374 26367 4990 26375 26377
+ 1 26369
= 26370 26379
refl 26368
law 26381
subst 26380 14081 51 14163 26382
subst 26371 26372 26230 26378 26383
* 51 476
+ 14081 55
= 26385 26386
spec 19559 51 19560
spec 26387 4990 26388
subst 26366 26368 26230 26384 26389
refl 26270
law 26391
subst 26365 26268 26230 26390 26392
subst 26274 26275 26237 26363 26393
* 26232 1
+ 55 7812
= 26395 26396
spec 5024 5013 5025
spec 26397 26230 26398
subst 26235 26270 26237 26394 26399
subst 26235 26237 26224 26267 26400
* 26229 749
* 26232 26213
= 26403 26395
= 26213 1
+ 4990 51
= 8378 9130
spec 15 4990 3651
spec 26407 51 26408
s 4990
+ 2977 51
= 1 26411
= 26411 1
+ 4990 0
s 26414
+ 2977 0
s 26416
= 26417 193
add0 4990
law 26419
refl 26415
law 26421
subst 26418 26414 4990 26420 26422
addS 4990 0
law 26424
subst 26413 26415 26410 26423 26425
refl 26406
law 26427
subst 26412 26406 26410 26426 26428
= 26213 193
refl 749
law 26431
subst 26430 70 4990 8391 26432
subst 26405 26410 26406 26429 26433
subst 26405 26406 26230 26409 26434
refl 26402
law 26436
subst 26404 749 26230 26435 26437
* 1 26213
= 26226 26439
= 26225 1
+ 5013 51
spec 26281 51 26282
s 5013
+ 7806 51
= 1 26445
= 26445 1
+ 5013 0
s 26448
+ 7806 0
s 26450
= 26451 193
add0 5013
law 26453
refl 26449
law 26455
subst 26452 26448 5013 26454 26456
addS 5013 0
law 26458
subst 26447 26449 26444 26457 26459
refl 26442
law 26461
subst 26446 26442 26444 26460 26462
= 26225 193
refl 754
law 26465
subst 26464 69 5013 7828 26466
subst 26441 26444 26442 26463 26467
subst 26441 26442 26229 26443 26468
refl 755
law 26470
subst 26440 754 26229 26469 26471
subst 26228 26402 26231 26438 26472
subst 26228 26231 26224 26401 26473
subst 26227 755 26224 26474 26471
+ 26223 51
+ 2977 7806
+ 26238 26477
+ 26478 51
= 26479 1
+ 51 26222
+ 26221 26481
+ 26238 476
+ 51 26247
= 26483 26484
* 17 25007
+ 26486 8
+ 26486 1
+ 5 26488
= 26487 26489
all 26490
spec 34 26221 3651
spec 26491 51 26492
spec 26485 26222 26493
+ 26222 51
+ 26221 26495
+ 26477 51
+ 26238 26497
= 26498 26247
= 26497 1
+ 4990 26229
+ 2977 476
= 26502 26263
spec 26255 51 26256
spec 26503 5013 26504
+ 4990 26442
+ 2977 26445
= 26507 8378
refl 26506
law 26509
subst 26508 26442 26229 26443 26510
+ 26477 1
+ 2977 7808
= 26512 26513
+ 13241 5
+ 26515 1
= 26516 26251
all 26517
spec 23 4990 3651
spec 26518 5013 26519
spec 26514 51 26520
subst 26500 26506 26501 26511 26521
subst 26500 26501 26481 26505 26522
refl 26496
law 26524
subst 26499 26495 26481 26523 26525
+ 26478 1
+ 26238 26512
= 26527 26528
+ 26486 5
+ 26530 1
= 26531 26487
all 26532
spec 23 26221 3651
spec 26533 26222 26534
spec 26529 51 26535
subst 26480 26496 26482 26526 26536
subst 26480 26482 26224 26494 26537
s 26223
= 1 26479
+ 26223 0
s 26541
+ 26478 0
s 26543
= 26544 193
add0 26223
law 26546
refl 26542
law 26548
subst 26545 26541 26223 26547 26549
addS 26223 0
law 26551
subst 26480 26542 26539 26550 26552
refl 26476
law 26554
subst 26540 26476 26539 26553 26555
= 26217 193
= 26216 1
* 1 5013
+ 26559 5
+ 1 26560
* 17 26561
* 5 7806
+ 26563 17
+ 5 26564
* 112 26565
= 26566 1
* 17 26560
+ 70 26568
* 112 26564
+ 148 26570
= 26571 1
+ 4990 26568
+ 2977 26570
= 26574 8378
= 26570 1
* 17 26559
+ 26577 69
* 112 26563
+ 26579 704
= 26580 1
+ 26221 69
+ 26238 704
= 26583 26247
refl 26582
law 26585
subst 26584 69 5013 7828 26586
+ 1 704
= 26580 26588
= 26579 1
* 17 5013
* 1 26591
* 5 25618
= 26593 59
= 25618 1
* 5013 17
spec 7814 17 7820
* 69 17
= 25624 2914
refl 26598
law 26600
subst 26599 69 5013 7828 26601
= 1 25624
spec 7835 17 7842
subst 26603 26598 26591 26604 26601
subst 26595 26598 26596 26602 26605
subst 26595 26596 26220 26597 26606
refl 26592
law 26608
subst 26594 26591 26220 26607 26609
* 4990 5013
spec 8384 5013 8386
* 70 5013
* 148 7806
= 26614 24984
refl 26613
law 26616
subst 26615 70 4990 8391 26617
= 1 26614
spec 7817 5013 8396
subst 26619 26613 26577 26620 26617
subst 26590 26613 26611 26618 26621
subst 26590 26611 26592 26612 26622
subst 26590 26592 26221 26610 26623
refl 26578
law 26625
subst 26589 26577 26221 26624 26626
subst 26581 26582 26236 26587 26627
+ 26563 1
* 112 26629
+ 26579 648
= 26630 26631
spec 7863 26559 7864
spec 26632 5 26633
subst 26576 26578 26236 26628 26634
refl 26573
law 26636
subst 26575 26568 26236 26635 26637
+ 1 26570
= 26571 26639
refl 26569
law 26641
subst 26640 70 4990 8391 26642
subst 26572 26573 26242 26638 26643
spec 7890 26560 8410
subst 26567 26569 26242 26644 26645
subst 26567 26242 26223 26258 26646
= 26216 648
= 26215 1
+ 26560 1
+ 26564 5
= 26651 1
+ 26559 13
+ 26563 8
+ 5 26629
= 26654 26655
* 17 9988
+ 26657 8
+ 26657 1
+ 5 26659
= 26658 26660
all 26661
spec 34 26559 3651
spec 26662 1 26663
spec 26656 5 26664
+ 26559 8
+ 26563 18
= 26667 26629
refl 26666
law 26669
subst 26668 8 13 24594 26670
+ 26564 1
+ 26563 25
= 26672 26673
+ 26657 5
+ 26675 1
= 26676 26658
all 26677
spec 23 26559 3651
spec 26678 5 26679
spec 26674 1 26680
subst 26652 26666 26653 26671 26681
subst 26652 26653 26561 26665 26682
= 26215 13
= 26214 1
* 5 26230
* 17 26233
= 26687 1
+ 5 26559
spec 5008 26559 5009
* 5 4990
+ 7875 26691
* 17 2977
+ 7877 26693
= 26694 1
+ 5 26691
+ 17 26693
= 26697 25
= 26693 1
* 64 17
spec 19623 17 19624
* 59 17
* 69 112
= 26703 2914
refl 26702
law 26705
subst 26704 59 64 19659 26706
= 1 26703
spec 84 17 19664
subst 26708 26702 26691 26709 26706
subst 26699 26702 26700 26707 26710
subst 26699 26700 26559 26701 26711
refl 26696
law 26713
subst 26698 26691 26559 26712 26714
+ 1 26693
= 26694 26716
refl 26692
law 26718
subst 26717 7875 5 7881 26719
subst 26695 26696 26689 26715 26720
spec 7887 4990 7893
subst 26688 26692 26689 26721 26722
subst 26688 26689 26560 26690 26723
= 26214 70
refl 750
law 26726
subst 26725 749 26230 26435 26727
subst 26685 26686 26560 26724 26728
refl 751
law 26730
subst 26684 750 26560 26729 26731
subst 26649 26650 26561 26683 26732
refl 752
law 26734
subst 26648 751 26561 26733 26735
subst 26558 26562 26223 26647 26736
refl 753
law 26738
subst 26557 752 26223 26737 26739
subst 26218 26539 26476 26556 26740
subst 26218 26476 26224 26538 26741
subst 26218 26224 755 26475 26742
gen 26743
gen 26744
gen 26745
mp 759 26212 26746
intro 26747
* 13491 5
* 22521 1
s 26750
= 26749 26751
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
= 58 240
imp 26759 89
all 26760
spec 23257 193 3651
spec 480 1 3651
mp 480 26762 26763
imp 891 186
imp 15326 26765
spec 25881 17 25882
spec 26766 112 26767
+ 193 5
= 26769 17
spec 768 5 3651
+ 6 17
= 26772 1
+ 51 13
+ 168 5
= 1 26775
= 26775 1
+ 6694 5
= 26778 1
+ 51 18
= 26780 476
refl 10942
law 26782
subst 26781 8 13 24594 26783
+ 6694 1
+ 51 25
= 26785 26786
spec 10944 5 10945
spec 26787 1 26788
subst 26779 10942 26774 26784 26789
= 26775 13
= 168 1
spec 5008 51 5009
= 1 3133
= 3133 1
= 6722 193
refl 5045
law 26797
subst 26796 5044 5 17526 26798
addS 5 0
law 26800
subst 26795 5045 6 26799 26801
refl 4991
law 26803
subst 26794 4991 6 26802 26804
subst 26792 4991 5004 26793 26805
refl 7
law 26807
subst 26791 6 5004 26806 26808
subst 26777 10941 26774 26790 26809
subst 26776 7 26774 26810 26808
+ 476 5
spec 10944 1 10945
spec 10943 5 26813
= 26772 42
refl 26769
law 26816
subst 26815 193 476 5058 26817
subst 26773 26812 26774 26814 26818
subst 26773 26774 7 26811 26819
subst 26773 7 17 3651 26820
mp 26770 26771 26821
intro 26822
mp 770 26768 26823
mp 1354 26824 3651
mp 2315 26764 26825
* 23399 5
s 26135
= 26827 26828
imp 26829 89
all 26830
imp 26831 89
imp 26832 89
all 26833
imp 26834 89
* 13491 1
* 13490 13490
* 13490 26837
s 26838
= 26836 26839
imp 26840 89
all 26841
= 476 13490
imp 26843 89
all 26844
imp 26845 89
spec 702 727 3651
spec 22038 240 22039
mp 22028 26848 6517
mp 23304 26849 3651
mp 26846 26847 26850
* 241 945
s 26852
* 26853 5
s 26120
= 26854 26855
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
all 26860
imp 26861 89
* 238 23398
* 9117 26863
+ 26864 5
* 23399 26865
= 26866 26828
imp 26867 89
all 26868
imp 26869 89
* 261 13490
* 3007 26871
+ 26872 1
spec 26860 26873 3651
* 13491 26873
* 22521 26872
s 26876
= 26875 26877
spec 26868 26872 3651
= 26866 1
* 13491 26872
+ 26881 26836
* 23399 26864
+ 26883 26827
= 26884 1
+ 26881 26839
* 23398 23398
* 23398 26887
s 26888
+ 26883 26889
= 26890 1
* 844 26872
s 26892
+ 26881 26893
* 22459 26864
s 26895
+ 26883 26896
= 26897 1
+ 13491 844
* 26899 26872
s 26900
+ 23399 22459
* 26902 26864
s 26903
* 1 26864
s 26905
= 26904 26906
= 1 22550
= 22550 1
+ 261 168
* 26910 377
s 26911
+ 238 261
* 26913 541
s 26914
= 26915 1
+ 13490 844
s 26917
= 1 26902
+ 23399 1
+ 23398 1
s 26921
= 26920 26922
spec 11 13490 3651
spec 26923 844 26924
refl 26899
law 26926
subst 26919 26899 26918 26925 26927
= 26915 193
* 26913 1
+ 249 266
= 26930 26931
+ 241 5
* 26933 1
+ 17635 59
= 26934 26935
all 26936
spec 80 261 3651
spec 26937 168 26938
spec 26932 377 26939
refl 26912
law 26941
subst 26929 26911 26917 26940 26942
subst 26916 26918 26899 26928 26943
s 7824
= 22550 26945
s 1885
= 1 26913
addS 261 17
law 26949
refl 26910
law 26951
subst 26948 26910 26947 26950 26952
= 241 193
+ 238 112
= 1 26955
refl 1885
law 26957
subst 26956 1885 127 3651 26958
refl 238
law 26960
subst 26954 127 1885 26959 26961
subst 24564 26947 26910 26953 26962
refl 22521
law 26964
subst 26946 238 26910 26963 26965
subst 26909 26912 26899 26944 26966
subst 26908 22521 26899 26967 26965
refl 26901
law 26969
subst 26907 26899 22521 26968 26970
+ 26881 26892
s 26972
+ 26883 26895
s 26974
= 26975 193
= 1 26903
* 26902 1
* 23399 1
* 22459 1
+ 26979 26980
= 26978 26981
+ 26853 5
* 26983 1
* 26853 1
+ 26985 59
= 26984 26986
all 26987
spec 80 13491 3651
spec 26988 844 26989
spec 26982 26872 26990
refl 26900
law 26992
subst 26977 26900 26972 26991 26993
refl 26973
law 26995
subst 26976 26972 26900 26994 26996
addS 26881 26892
law 26998
subst 26898 26973 26901 26997 26999
subst 26898 26901 26877 26971 27000
+ 26883 193
= 26890 27002
= 1 26895
= 26895 1
* 168 3007
* 377 26871
* 27006 27007
* 541 26863
* 1 27009
= 27010 26888
* 261 9117
= 1 27012
= 27012 1
* 261 444
* 238 22202
= 27016 249
refl 27015
law 27018
subst 27017 444 377 3651 27019
+ 26563 2977
+ 5013 27021
+ 5 27022
= 1 27016
= 27016 1
+ 5 5013
* 5689 27026
* 6073 24988
= 27028 1
+ 27026 27021
+ 24988 1
+ 17 7808
= 27031 27032
spec 24329 5013 24330
spec 27033 27021 27034
* 51 27026
* 112 27026
+ 27036 27037
* 51 24988
* 127 24988
+ 27039 27040
= 27041 1
+ 27026 27037
+ 24988 27040
= 27044 27031
= 27040 1
+ 2977 26563
+ 1 13241
= 26252 27048
spec 15 2977 3651
spec 27049 26563 27050
* 112 5013
+ 148 27052
* 127 7806
+ 146 27054
= 27055 1
+ 2977 27052
+ 13241 27054
= 27058 26252
= 27054 1
* 5 704
* 17 14908
= 27062 70
refl 27061
law 27064
subst 27063 704 7806 25325 27065
* 2977 17
* 13241 1
* 17 7860
= 27068 27069
spec 7818 112 7819
spec 27070 17 27071
* 148 17
* 146 112
= 27074 2914
refl 27073
law 27076
subst 27075 148 2977 9468 27077
= 1 27074
* 146 1
* 127 70
= 27080 27081
spec 19400 5 19401
spec 27082 17 27083
subst 27079 27073 27052 27084 27077
subst 27060 27073 27067 27078 27085
subst 27060 27067 27061 27072 27086
subst 27060 27061 26563 27066 27087
refl 27057
law 27089
subst 27059 27052 26563 27088 27090
+ 1 27054
= 27055 27092
refl 27053
law 27094
subst 27093 148 2977 9468 27095
subst 27056 27057 27047 27091 27096
* 127 25
+ 146 7860
= 27098 27099
* 240 8
+ 3957 8431
= 27101 27102
all 27103
spec 74 112 3651
spec 27104 5 27105
spec 27100 5013 27106
subst 27046 27053 27047 27097 27107
subst 27046 27047 27021 27051 27108
refl 27043
law 27110
subst 27045 27037 27021 27109 27111
+ 1 27040
= 27041 27113
= 27039 1
+ 358 7913
+ 5012 7916
= 27117 1
+ 5 7913
+ 17 7916
= 27120 25
refl 27119
law 27122
subst 27121 7913 5013 7970 27123
+ 1 7916
= 27117 27125
refl 27116
law 27127
subst 27126 358 5 5017 27128
subst 27118 27119 27026 27124 27129
spec 25719 5013 25720
subst 27115 27116 27026 27130 27131
refl 27038
law 27133
subst 27114 27036 27026 27132 27134
subst 27042 27043 27030 27112 27135
spec 9480 27026 9481
subst 27029 27038 27030 27136 27137
subst 27029 27030 27023 27035 27138
* 5689 444
* 6073 22202
= 27141 9478
= 22202 1
* 6694 5
* 5689 17
= 27145 1
+ 358 69
+ 5012 704
= 27148 1
+ 5 69
+ 17 704
= 27151 25
refl 27150
law 27153
subst 27152 69 5013 7828 27154
= 27148 26588
refl 27147
law 27157
subst 27156 358 5 5017 27158
subst 27149 27150 27026 27155 27159
= 25793 25796
spec 5024 17 5025
spec 27161 5 27162
subst 27146 27147 27026 27160 27163
= 22202 4990
refl 444
law 27166
subst 27165 168 6694 6735 27167
subst 27143 27144 27026 27164 27168
refl 27140
law 27170
subst 27142 444 27026 27169 27171
* 1 22202
= 27016 27173
subst 27174 261 5689 5712 27019
subst 27025 27140 27027 27172 27175
subst 27025 27027 27023 27139 27176
subst 27024 27015 27023 27177 27019
* 6694 9454
+ 17 13241
* 5689 27180
= 27181 1
+ 5013 26563
+ 9454 27183
+ 7806 26657
+ 27180 27185
= 27186 1
+ 2977 27183
+ 5 27188
+ 13241 27185
+ 17 27190
= 27191 25
= 27190 1
+ 5013 27047
+ 13241 26657
+ 7806 27195
= 27196 7808
refl 27194
law 27198
subst 27197 27047 27021 27051 27199
+ 13241 7808
+ 7806 26252
= 27201 27202
+ 2821 8
+ 2821 1
+ 5 27205
= 27204 27206
all 27207
spec 34 2977 3651
spec 27208 5013 27209
spec 27203 26563 27210
subst 27193 27194 27022 27200 27211
refl 27189
law 27213
subst 27192 27188 27022 27212 27214
+ 27180 1
+ 17 26252
= 27216 27217
spec 24329 2977 24330
spec 27218 27183 27219
subst 27187 27189 27023 27215 27220
* 51 9454
* 17 9454
+ 27222 27223
* 51 27180
* 112 27180
+ 27225 27226
= 27227 1
+ 9454 27223
+ 27180 27226
= 27230 27216
= 27226 1
+ 69 26693
* 112 13241
+ 704 27234
= 27235 1
+ 5013 26693
+ 7806 27234
= 27238 7808
= 27234 1
* 5013 112
spec 7814 112 7820
* 704 127
= 27243 9465
refl 26703
law 27245
subst 27244 69 5013 7828 27246
= 1 27243
spec 7835 112 7842
subst 27248 26703 26693 27249 27246
subst 27240 26703 27241 27247 27250
subst 27240 27241 26563 27242 27251
refl 27237
law 27253
subst 27239 26693 26563 27252 27254
+ 1 27234
= 27235 27256
refl 27233
law 27258
subst 27257 69 5013 7828 27259
subst 27236 27237 27183 27255 27260
spec 7858 2977 7865
subst 27232 27233 27183 27261 27262
refl 27229
law 27264
subst 27231 27223 27183 27263 27265
+ 1 27226
= 27227 27267
= 27225 1
+ 358 26369
* 51 13241
+ 5012 27271
= 27272 1
+ 5 26369
+ 17 27271
= 27275 25
spec 56 2977 3651
refl 27274
law 27278
subst 27276 26369 2977 27277 27279
+ 1 27271
= 27272 27281
refl 27270
law 27283
subst 27282 358 5 5017 27284
subst 27273 27274 9454 27280 27285
spec 25719 2977 25720
subst 27269 27270 9454 27286 27287
refl 27224
law 27289
subst 27268 27222 9454 27288 27290
subst 27228 27229 27184 27266 27291
spec 27161 9454 27162
subst 27182 27224 27184 27292 27293
subst 27182 27184 27023 27221 27294
* 6694 3007
* 5689 9117
= 27297 25793
refl 27296
law 27299
subst 27298 3007 9454 9488 27300
* 1 9117
= 27012 27302
refl 27006
law 27304
subst 27303 168 6694 6735 27305
subst 27014 27296 27179 27301 27306
subst 27014 27179 27023 27295 27307
subst 27014 27023 27015 27178 27308
subst 27014 27015 13490 27020 27309
subst 27013 27006 13490 27310 27305
* 23398 1
= 27312 26888
= 1 27009
= 27009 1
* 377 261
* 27316 13490
* 541 238
* 27318 23398
* 1 23398
= 27319 27320
spec 7928 261 7929
refl 27317
law 27323
subst 27321 27316 13490 27322 27324
= 1 27319
* 27318 1
* 541 249
= 27327 27328
spec 7957 261 7958
spec 27329 13490 27330
subst 27326 27317 27007 27331 27324
subst 27315 27317 26837 27325 27332
refl 27007
law 27334
subst 27314 27007 26837 27333 27335
refl 26838
law 27337
subst 27313 26837 27007 27336 27338
subst 27011 13490 27006 27311 27339
* 9117 1
* 22459 27341
* 27012 7927
= 27342 27343
* 22505 59
* 246 9773
= 27345 27346
all 27347
* 7335 59
* 549 70
= 27349 27350
all 27351
all 27352
spec 710 168 3651
spec 27353 377 27354
spec 27348 3007 27355
spec 27344 26871 27356
subst 27005 27008 26838 27340 27357
refl 26892
law 27359
subst 27004 26892 26838 27358 27360
refl 26886
law 27362
subst 27003 26838 26892 27361 27363
subst 26891 26894 26877 27001 27364
+ 26883 1
= 26884 27366
refl 26882
law 27368
subst 27367 26836 26839 3651 27369
subst 26885 26886 26877 27365 27370
+ 26864 1
* 23399 27372
+ 26883 26979
= 27373 27374
* 26853 8
+ 26854 26985
= 27376 27377
all 27378
spec 74 13491 3651
spec 27379 26872 27380
spec 27375 1 27381
subst 26880 26882 26877 27371 27382
mp 26878 26879 27383
intro 27384
mp 26870 26874 27385
intro 27386
mp 26862 3651 27387
intro 27388
gen 27389
mp 26842 26851 27390
intro 27391
dne 27392
mp 26835 3651 27393
intro 27394
gen 27395
mp 26761 26826 27396
intro 27397
dne 27398
mp 26758 3651 27399
intro 27400
gen 27401
mp 233 3651 27402
intro 27403
dne 27404
intro 27405
intro 27406
intro 27407
intro 27408
gen 27409
gen 27410
gen 27411
gen 27412
mp 748 26748 27413
intro 27414
* 14908 69
= 27416 1
* 112 83
* 112 69
* 127 27419
= 27420 1
* 112 19622
* 146 148
= 1 27423
spec 27082 70 27083
refl 706
law 27426
subst 27424 706 27422 27425 27427
= 27420 7860
= 27419 1
* 17 148
= 1 27431
= 27431 1
= 27431 70
refl 19622
law 27435
subst 27434 70 4990 8391 27436
subst 27433 26691 26559 26712 27437
subst 27432 19622 26559 27438 27436
* 17 64
= 27052 1
* 1 69
= 27061 59
refl 27442
law 27444
subst 27443 69 5013 7828 27445
* 4990 5
spec 8384 5 8386
* 70 5
= 27073 4990
refl 27449
law 27451
subst 27450 70 4990 8391 27452
= 1 27073
spec 7817 5 8396
subst 27454 27449 27440 27455 27452
subst 27441 27449 27447 27453 27456
subst 27441 27447 27442 27448 27457
subst 27441 27442 26559 27446 27458
= 27419 648
refl 83
law 27461
subst 27460 59 64 19659 27462
subst 27430 27440 26559 27459 27463
subst 27430 26559 19622 27439 27464
refl 27418
law 27466
subst 27429 83 19622 27465 27467
subst 27421 27422 706 27428 27468
spec 25633 59 25634
subst 27417 27418 706 27469 27470
gen 27471
gen 27472
gen 27473
gen 27474
mp 711 27415 27475
intro 27476
spec 693 1 3651
mp 639 27478 3651
* 17 26219
s 27480
= 576 27481
imp 27482 89
all 27483
imp 27484 89
s 59
* 6 27486
= 27487 697
spec 27483 27486 3651
s 64
* 193 27490
* 1 1
* 1 27492
s 27493
= 27491 27494
subst 11893 5 193 3651 11936
* 6 5
s 27497
* 13727 27498
= 27499 1
+ 27492 27493
+ 27492 27501
+ 27492 27502
+ 1 27503
+ 1 27504
+ 1 27505
+ 51 27506
+ 51 27507
* 193 193
* 193 27509
s 27510
* 6 6
* 6 27512
s 27513
= 1 27514
= 27514 1
+ 27507 51
+ 695 696
+ 695 27518
+ 695 27519
+ 5 27520
+ 5 27521
+ 5 27522
+ 51 27523
+ 27524 51
= 27525 1
+ 27506 51
+ 51 27527
+ 27523 51
+ 51 27529
= 27530 476
= 27529 1
+ 51 27505
+ 1 27533
spec 25749 27505 25751
+ 27505 51
+ 1 27536
+ 27522 51
+ 5 27538
= 27539 8
= 27538 1
+ 51 27504
+ 1 27542
spec 25749 27504 25751
+ 27504 51
+ 1 27545
+ 27521 51
+ 5 27547
= 27548 8
= 27547 1
+ 51 27503
+ 1 27551
spec 25749 27503 25751
+ 27503 51
+ 1 27554
+ 27520 51
+ 5 27556
= 27557 8
= 27556 1
+ 51 27502
+ 27492 27560
+ 695 476
+ 695 1
+ 51 27563
= 27562 27564
+ 26219 8
+ 26219 1
+ 5 27567
= 27566 27568
all 27569
spec 34 27492 3651
spec 27570 51 27571
spec 27565 27502 27572
+ 27502 51
+ 27492 27574
+ 27519 51
+ 695 27576
= 27577 27563
= 27576 1
+ 51 27501
+ 27492 27580
spec 27565 27501 27572
+ 27501 51
+ 27492 27583
+ 27518 51
+ 695 27585
= 27586 27563
= 27585 1
+ 51 27493
+ 27492 27589
spec 27565 27493 27572
+ 27493 51
+ 27492 27592
+ 696 51
+ 695 27594
= 27595 27563
+ 696 1
+ 1 696
= 27597 27598
spec 15 27493 3651
spec 27599 51 27600
refl 27593
law 27602
subst 27596 27592 27589 27601 27603
+ 27518 1
+ 695 27597
= 27605 27606
+ 26219 5
+ 27608 1
= 27609 27566
all 27610
spec 23 27492 3651
spec 27611 27493 27612
spec 27607 51 27613
subst 27588 27593 27590 27604 27614
subst 27588 27590 27580 27591 27615
refl 27584
law 27617
subst 27587 27583 27580 27616 27618
+ 27519 1
+ 695 27605
= 27620 27621
spec 27611 27501 27612
spec 27622 51 27623
subst 27579 27584 27581 27619 27624
subst 27579 27581 27560 27582 27625
refl 27575
law 27627
subst 27578 27574 27560 27626 27628
+ 27520 1
+ 695 27620
= 27630 27631
spec 27611 27502 27612
spec 27632 51 27633
subst 27559 27575 27561 27629 27634
subst 27559 27561 27551 27573 27635
refl 27555
law 27637
subst 27558 27554 27551 27636 27638
+ 27521 1
+ 5 27630
= 27640 27641
spec 22 27503 24370
spec 27642 51 27643
subst 27550 27555 27552 27639 27644
subst 27550 27552 27542 27553 27645
refl 27546
law 27647
subst 27549 27545 27542 27646 27648
+ 27522 1
+ 5 27640
= 27650 27651
spec 22 27504 24370
spec 27652 51 27653
subst 27541 27546 27543 27649 27654
subst 27541 27543 27533 27544 27655
refl 27537
law 27657
subst 27540 27536 27533 27656 27658
+ 27523 1
+ 5 27650
= 27660 27661
spec 22 27505 24370
spec 27662 51 27663
subst 27532 27537 27534 27659 27664
subst 27532 27534 27507 27535 27665
refl 27528
law 27667
subst 27531 27527 27507 27666 27668
+ 27524 1
+ 51 27660
= 27670 27671
spec 10944 27506 10945
spec 27672 51 27673
subst 27526 27528 27508 27669 27674
s 27507
= 1 27525
+ 27507 0
s 27678
+ 27524 0
s 27680
= 27681 193
add0 27507
law 27683
refl 27679
law 27685
subst 27682 27678 27507 27684 27686
addS 27507 0
law 27688
subst 27526 27679 27676 27687 27689
refl 27517
law 27691
subst 27677 27517 27676 27690 27692
= 27514 193
= 27513 1
+ 1 27492
+ 1 27696
+ 51 27697
* 476 27698
+ 5 695
+ 5 27700
+ 51 27701
* 5004 27702
= 27703 1
+ 1 27502
+ 27698 27705
+ 5 27519
+ 27702 27707
= 27708 1
+ 27697 27705
+ 51 27710
+ 27701 27707
+ 51 27712
= 27713 476
= 27712 1
+ 27696 27705
+ 1 27716
+ 27700 27707
+ 5 27718
= 27719 8
= 27718 1
+ 27492 27705
+ 1 27722
+ 695 27707
+ 5 27724
= 27725 8
+ 695 8
+ 5 27563
= 27727 27728
spec 27570 1 27571
spec 27729 27502 27730
refl 27723
law 27732
subst 27726 27722 27504 27731 27733
+ 27700 1
= 27735 27728
spec 22 27492 24370
spec 27736 27705 27737
subst 27721 27723 27505 27734 27738
refl 27717
law 27740
subst 27720 27716 27505 27739 27741
+ 27701 1
+ 5 27735
= 27743 27744
spec 22 27696 24370
spec 27745 27705 27746
subst 27715 27717 27506 27742 27747
refl 27711
law 27749
subst 27714 27710 27506 27748 27750
+ 27702 1
+ 51 27743
= 27752 27753
spec 10944 27697 10945
spec 27754 27705 27755
subst 27709 27711 27507 27751 27756
* 51 27698
* 1 27698
+ 27758 27759
* 51 27702
* 5 27702
+ 27761 27762
= 27763 1
+ 27698 27759
+ 27702 27762
= 27766 27752
= 27762 1
* 1 27697
+ 52 27769
* 5 27701
+ 7875 27771
= 27772 1
+ 1 27769
+ 5 27771
= 27775 8
= 27771 1
* 1 27696
+ 27492 27778
* 5 27700
+ 695 27780
= 27781 27563
* 5 8
+ 695 59
= 27783 27784
spec 73 1 8321
spec 27785 27492 27786
refl 27779
law 27788
subst 27782 27778 27501 27787 27789
spec 27785 27696 27786
subst 27777 27779 27502 27790 27791
refl 27774
law 27793
subst 27776 27769 27502 27792 27794
+ 1 27771
= 27772 27796
refl 27770
law 27798
subst 27797 52 1 8314 27799
subst 27773 27774 27705 27795 27800
spec 8320 27697 8322
subst 27768 27770 27705 27801 27802
refl 27765
law 27804
subst 27767 27759 27705 27803 27805
+ 1 27762
= 27763 27807
= 27761 1
* 51 27697
+ 14081 27810
* 51 27701
+ 14081 27812
= 27813 1
+ 51 27810
+ 51 27812
= 27816 476
= 27812 1
* 51 27696
+ 55 27819
* 51 27700
+ 358 27821
= 27822 1
+ 1 27819
+ 5 27821
= 27825 8
= 27821 1
* 51 27492
+ 55 27828
* 51 695
+ 358 27830
= 27831 1
+ 1 27828
+ 5 27830
= 27834 8
spec 56 27492 3651
refl 27833
law 27837
subst 27835 27828 27492 27836 27838
+ 1 27830
= 27831 27840
refl 27829
law 27842
subst 27841 55 1 20058 27843
subst 27832 27833 27696 27839 27844
spec 19559 1 19560
spec 19558 27492 27846
subst 27827 27829 27696 27845 27847
refl 27824
law 27849
subst 27826 27819 27696 27848 27850
+ 1 27821
= 27822 27852
refl 27820
law 27854
subst 27853 55 1 20058 27855
subst 27823 27824 27697 27851 27856
spec 19558 27696 27846
subst 27818 27820 27697 27857 27858
refl 27815
law 27860
subst 27817 27810 27697 27859 27861
+ 1 27812
= 27813 27863
refl 27811
law 27865
subst 27864 14081 51 14163 27866
subst 27814 27815 27698 27862 27867
spec 26387 27697 26388
subst 27809 27811 27698 27868 27869
refl 27760
law 27871
subst 27808 27758 27698 27870 27872
subst 27764 27765 27706 27806 27873
spec 5023 27698 5026
subst 27704 27760 27706 27874 27875
subst 27704 27706 27507 27757 27876
* 476 27509
* 5004 27512
= 27879 5021
= 27512 1
* 476 476
* 5004 5004
= 27883 1
+ 476 27696
spec 10943 27696 26813
* 1 476
+ 26385 27887
* 51 5004
* 5 5004
+ 27889 27890
= 27891 1
+ 476 27887
+ 5004 27890
= 27894 10941
= 27890 1
+ 52 27492
+ 7875 695
+ 1 695
= 27898 27899
refl 27897
law 27901
subst 27900 52 1 8314 27902
spec 8320 1 8322
subst 27896 27897 27696 27903 27904
refl 27893
law 27906
subst 27895 27887 27696 27905 27907
+ 1 27890
= 27891 27909
= 27889 1
+ 14081 358
= 27912 1
+ 51 55
+ 51 358
= 27915 476
refl 27914
law 27917
subst 27916 55 1 20058 27918
+ 1 358
= 27912 27920
refl 26386
law 27922
subst 27921 14081 51 14163 27923
subst 27913 27914 476 27919 27924
spec 26387 1 26388
subst 27911 26386 476 27925 27926
refl 27888
law 27928
subst 27910 26385 476 27927 27929
subst 27892 27893 27885 27908 27930
spec 5023 476 5026
subst 27884 27888 27885 27931 27932
subst 27884 27885 27698 27886 27933
* 476 193
* 5004 6
= 27936 5021
refl 27935
law 27938
subst 27937 193 476 5058 27939
* 1 6
= 27512 27941
refl 27509
law 27943
subst 27942 193 476 5058 27944
subst 27881 27935 27882 27940 27945
subst 27881 27882 27698 27934 27946
refl 27878
law 27948
subst 27880 27509 27698 27947 27949
* 1 27512
= 27513 27951
refl 27510
law 27953
subst 27952 193 476 5058 27954
subst 27695 27878 27699 27950 27955
subst 27695 27699 27507 27877 27956
refl 27511
law 27958
subst 27694 27510 27507 27957 27959
subst 27516 27676 27517 27693 27960
subst 27516 27517 27508 27675 27961
subst 27515 27511 27508 27962 27959
+ 51 476
+ 51 27696
* 27964 27965
+ 51 5004
+ 51 27700
* 27967 27968
= 27969 1
+ 1 27705
+ 51 27971
+ 27965 27972
+ 5 27707
+ 51 27974
+ 27968 27975
= 27976 1
+ 27696 27972
+ 51 27978
+ 27700 27975
+ 51 27980
= 27981 476
= 27980 1
+ 27492 27972
+ 1 27984
+ 695 27975
+ 5 27986
= 27987 8
= 27986 1
+ 27492 27971
+ 51 27990
+ 695 27974
+ 51 27992
= 27993 476
= 27992 1
spec 27729 27705 27730
subst 27995 27723 27505 27734 27996
refl 27991
law 27998
subst 27994 27990 27505 27997 27999
spec 27565 27971 27572
subst 27989 27991 27533 28000 28001
refl 27985
law 28003
subst 27988 27984 27533 28002 28004
spec 27736 27972 27737
subst 27983 27985 27534 28005 28006
subst 27983 27534 27507 27535 28007
refl 27979
law 28009
subst 27982 27978 27507 28008 28010
+ 27968 1
+ 51 27735
= 28012 28013
spec 10944 27696 10945
spec 28014 27972 28015
subst 27977 27979 27508 28011 28016
* 51 27965
* 476 27965
+ 28018 28019
* 51 27968
* 5004 27968
+ 28021 28022
= 28023 1
+ 27965 28019
+ 27968 28022
= 28026 28012
= 28022 1
+ 1 27501
+ 27965 28029
+ 5 27518
+ 27968 28031
= 28032 1
+ 27696 28029
+ 51 28034
+ 27700 28031
+ 51 28036
= 28037 476
= 28036 1
+ 27492 28029
+ 1 28040
+ 695 28031
+ 5 28042
= 28043 8
spec 27729 27501 27730
refl 28041
law 28046
subst 28044 28040 27705 28045 28047
spec 27736 28029 27737
subst 28039 28041 27971 28048 28049
refl 28035
law 28051
subst 28038 28034 27971 28050 28052
spec 28014 28029 28015
subst 28033 28035 27972 28053 28054
* 1 27965
+ 28018 28056
* 5 27968
+ 28021 28058
= 28059 1
+ 27965 28056
+ 27968 28058
= 28062 28012
= 28058 1
+ 52 27778
+ 7875 27780
= 28066 1
+ 1 27778
+ 5 27780
= 28069 8
refl 28068
law 28071
subst 28070 27778 27501 27787 28072
+ 1 27780
= 28066 28074
refl 28065
law 28076
subst 28075 52 1 8314 28077
subst 28067 28068 28029 28073 28078
spec 8320 27696 8322
subst 28064 28065 28029 28079 28080
refl 28061
law 28082
subst 28063 28056 28029 28081 28083
+ 1 28058
= 28059 28085
= 28021 1
+ 14081 27819
+ 14081 27821
= 28089 1
+ 51 27819
+ 51 27821
= 28092 476
refl 28091
law 28094
subst 28093 27819 27696 27848 28095
= 28089 27852
refl 28088
law 28098
subst 28097 14081 51 14163 28099
subst 28090 28091 27965 28096 28100
spec 26387 27696 26388
subst 28087 28088 27965 28101 28102
refl 28057
law 28104
subst 28086 28018 27965 28103 28105
subst 28060 28061 28030 28084 28106
spec 5023 27965 5026
subst 28028 28057 28030 28107 28108
subst 28028 28030 27972 28055 28109
refl 28025
law 28111
subst 28027 28019 27972 28110 28112
+ 1 28022
= 28023 28114
refl 28020
law 28116
subst 28115 28018 27965 28103 28117
subst 28024 28025 27973 28113 28118
* 27967 1
+ 55 5021
= 28120 28121
spec 5024 476 5025
spec 28122 27965 28123
subst 27970 28020 27973 28119 28124
subst 27970 27973 27508 28017 28125
* 193 1
s 28127
* 27964 28128
* 27967 27498
= 28130 28120
= 27498 1
+ 27696 51
+ 27700 51
= 28134 1
+ 51 27492
+ 1 28136
spec 25749 27492 25751
+ 27492 51
+ 1 28139
+ 695 51
+ 5 28141
= 28142 8
= 27563 27899
spec 15 27492 3651
spec 28144 51 28145
refl 28140
law 28147
subst 28143 28139 28136 28146 28148
spec 27736 51 27737
subst 28135 28140 28137 28149 28150
subst 28135 28137 27965 28138 28151
s 27696
= 1 28134
+ 27696 0
s 28155
+ 27700 0
s 28157
= 28158 193
add0 27696
law 28160
refl 28156
law 28162
subst 28159 28155 27696 28161 28163
addS 27696 0
law 28165
subst 28135 28156 28153 28164 28166
refl 28133
law 28168
subst 28154 28133 28153 28167 28169
= 27498 193
= 27497 1
* 476 1
* 5004 5
= 28174 1
+ 55 27492
+ 358 695
= 28177 27899
refl 28176
law 28179
subst 28178 55 1 20058 28180
spec 5023 1 5026
subst 28175 28176 27696 28181 28182
= 27497 64
refl 28127
law 28185
subst 28184 193 476 5058 28186
subst 28172 28173 27696 28183 28187
refl 28128
law 28189
subst 28171 28127 27696 28188 28190
subst 28132 28153 28133 28170 28191
subst 28132 28133 27965 28152 28192
refl 28129
law 28194
subst 28131 28128 27965 28193 28195
* 1 27498
= 27499 28197
s 193
= 13727 1
+ 476 51
+ 5004 51
= 28202 1
+ 51 4986
+ 51 4991
= 28205 476
refl 28204
law 28207
subst 28206 4986 476 5032 28208
spec 10943 51 26813
subst 28203 28204 27964 28209 28210
s 476
= 1 28202
+ 476 0
s 28214
+ 5004 0
s 28216
= 28217 193
add0 476
law 28219
refl 28215
law 28221
subst 28218 28214 476 28220 28222
addS 476 0
law 28224
subst 28203 28215 28212 28223 28225
refl 28201
law 28227
subst 28213 28201 28212 28226 28228
= 13727 193
refl 28199
law 28231
subst 28230 193 476 5058 28232
subst 28200 28212 28201 28229 28233
subst 28200 28201 27964 28211 28234
* 28199 28128
refl 28236
law 28237
subst 28198 28199 27964 28235 28238
subst 27500 28129 27966 28196 28239
subst 27500 27966 27508 28126 28240
subst 27500 27508 27511 27963 28241
subst 27495 193 5 27496 28242
mp 27488 27489 28243
intro 28244
mp 27485 3651 28245
intro 28246
gen 28247
mp 196 27479 28248
intro 28249
dne 28250
intro 28251
gen 28252
mp 703 27477 28253
intro 28254
spec 9557 1 9558
mp 639 28256 3651
mp 9555 28257 15786
intro 28258
mp 192 15798 28259
intro 28260
gen 28261
mp 694 28255 28262
intro 28263
imp 16465 678
imp 639 28265
all 28266
imp 28267 682
imp 28268 89
imp 28269 89
imp 639 28270
imp 28271 89
imp 28272 89
all 28273
imp 28274 89
imp 690 28275
all 28276
imp 15720 678
imp 639 28278
all 28279
imp 28280 200
imp 28281 89
imp 28282 89
imp 639 28283
imp 28284 89
imp 28285 89
all 28286
imp 28287 89
ind 690
= 59 168
imp 28290 89
all 28291
imp 28292 89
imp 15720 28293
imp 639 28294
all 28295
imp 102 89
imp 28296 28297
imp 28298 89
imp 28299 89
imp 480 28300
imp 28301 89
spec 28286 193 3651
mp 480 3651 26763
= 476 0
imp 28305 89
all 28306
imp 28307 89
spec 181 0 3651
imp 108 639
imp 635 28310
all 28311
spec 125 51 3651
spec 28312 1 28313
spec 28311 0 28314
mp 639 28315 3651
mp 15720 28316 3651
mp 28308 28309 28317
intro 28318
dne 28319
intro 28320
intro 28321
gen 28322
mp 28296 3651 28323
mp 102 28324 23763
intro 28325
mp 28299 28304 28326
intro 28327
mp 28302 28303 28328
intro 28329
mp 28288 28289 28330
= 8 238
imp 28332 89
all 28333
imp 28334 89
imp 28335 678
imp 639 28336
all 28337
imp 891 89
imp 28338 28339
imp 28340 89
imp 28341 89
imp 639 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
* 5 168
= 476 28348
imp 28349 89
all 28350
imp 28351 89
* 17 261
= 59 28353
imp 28354 89
all 28355
imp 28356 89
imp 16465 28357
imp 639 28358
all 28359
= 113 28348
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
imp 28360 28365
imp 28366 89
imp 28367 89
imp 28352 28368
imp 28369 89
spec 28345 27941 3651
= 476 168
imp 28372 89
all 28373
imp 28374 89
spec 646 1 3651
spec 645 6 28376
mp 639 28377 3651
spec 480 5 3651
mp 28375 28378 28379
mp 28352 3651 28380
= 1 168
imp 28382 89
= 70 112
imp 28384 89
all 28385
imp 28386 89
= 70 148
imp 28388 89
all 28389
imp 28390 89
imp 28387 28391
spec 659 1 3651
spec 658 5 28393
spec 28392 168 28394
imp 719 763
imp 639 28396
spec 28397 1 3651
mp 639 28398 3651
spec 661 17 26101
spec 209 168 26099
mp 16465 28401 3651
mp 28383 28402 3651
mp 278 28400 28403
mp 674 28399 28404
mp 678 28395 28405
mp 28357 3651 28406
intro 28407
= 64 28348
spec 28355 5 3651
= 4990 28353
subst 3654 1 168 3651 3691
= 266 9193
spec 66 168 3651
spec 28413 5 28414
subst 28411 168 1 28412 28415
mp 28409 28410 28416
intro 28417
mp 28357 3651 28418
intro 28419
mp 28383 28408 28420
intro 28421
dne 28422
intro 28423
intro 28424
gen 28425
mp 28360 3651 28426
= 8 28348
imp 28428 89
all 28429
imp 28430 89
spec 22949 1 22950
spec 23922 27941 28432
mp 121 28433 3651
spec 669 1 3651
spec 668 6 28435
mp 28375 28436 28379
mp 28431 28434 28437
mp 28364 28427 28438
intro 28439
mp 28367 28381 28440
intro 28441
mp 28370 28371 28442
intro 28443
intro 28444
mp 121 3651 3651
intro 28446
intro 28447
mp 683 3651 28448
intro 28449
dne 28450
mp 121 28445 28451
intro 28452
mp 681 3651 3651
intro 28454
intro 28455
mp 683 3651 28456
intro 28457
dne 28458
mp 681 28453 28459
intro 28460
mp 684 3651 3651
intro 28462
intro 28463
mp 686 3651 28464
intro 28465
dne 28466
mp 684 28461 28467
intro 28468
mp 686 3651 23117
intro 28470
dne 28471
mp 639 28469 28472
intro 28473
mp 687 28474 3651
mp 28347 3651 28475
intro 28476
gen 28477
mp 689 3651 28478
intro 28479
dne 28480
intro 28481
gen 28482
mp 28277 28331 28483
gen 28484
mp 692 28264 28485
intro 28486
+ 7877 1
= 28488 69
imp 28489 89
all 28490
imp 28491 89
= 25 7877
imp 28493 89
all 28494
imp 28495 89
= 113 25170
imp 28497 89
all 28498
imp 28499 89
+ 25170 1
= 28501 5
imp 28502 89
all 28503
imp 28504 89
imp 28505 121
imp 28500 28506
spec 23923 7875 23924
spec 28507 59 28508
= 5 7875
spec 3650 7875 3652
= 1 7877
refl 7875
law 28513
subst 28512 7875 5 7881 28514
mp 28510 28511 28515
mp 28496 28509 28516
= 28501 148
imp 28518 89
all 28519
imp 28520 89
imp 639 28521
imp 16947 28522
= 147 7836
imp 28524 89
all 28525
imp 28526 89
imp 108 28527
imp 17003 28528
all 28529
+ 8472 1
= 28531 148
imp 28532 89
all 28533
imp 28534 89
imp 108 28535
imp 2652 28536
all 28537
all 28538
spec 157 5 3651
spec 28539 5 28540
spec 28530 51 28541
spec 28523 1 28542
mp 17291 28543 23146
mp 639 28544 3651
mp 28492 28517 28545
intro 28546
gen 28547
gen 28548
mp 670 28487 28549
intro 28550
+ 3133 1
= 28552 4991
imp 28553 89
all 28554
imp 28555 89
= 18354 18
imp 28557 89
all 28558
imp 28559 89
imp 28560 14266
all 28561
spec 166 5 3651
spec 28562 1 28563
spec 164 51 28564
= 169 4991
imp 28566 89
all 28567
imp 28568 89
= 28552 168
imp 28570 89
all 28571
imp 28572 89
= 3025 261
imp 28574 89
all 28575
imp 28576 89
= 3025 5
imp 28578 89
all 28579
imp 28580 89
imp 12671 28581
imp 28577 28582
= 9414 17
imp 28584 89
all 28585
imp 28586 89
imp 108 9418
imp 28587 28588
all 28589
spec 125 4991 3651
spec 28590 6 28591
spec 28583 4986 28592
= 4991 6
imp 26795 28581
spec 110 4991 3651
spec 28595 6 28596
refl 6
law 28598
subst 28382 6 5004 26806 28599
subst 26795 5004 6 28600 26793
mp 28594 28597 28601
mp 28573 28593 28602
= 7 4991
imp 28604 89
all 28605
imp 28606 89
= 401 168
imp 28608 89
all 28609
imp 28610 89
imp 186 12671
imp 28611 28612
spec 12684 193 12685
spec 28613 4986 28614
mp 173 28615 3651
= 193 4986
imp 5039 186
spec 110 193 3651
spec 28618 4986 28619
mp 28617 28620 5605
mp 28607 28616 28621
mp 28569 28603 28622
mp 28556 28565 28623
intro 28624
gen 28625
gen 28626
mp 663 28551 28627
intro 28628
= 7860 704
imp 28630 89
all 28631
imp 28632 89
* 112 64
= 28634 69
spec 28631 64 3651
* 127 5013
= 28637 1
* 648 5
* 7836 17
= 28640 4990
refl 28639
law 28642
subst 28641 648 17 3651 28643
= 1 28640
spec 19400 1 19401
spec 7839 5 28646
subst 28645 28639 28634 28647 28643
subst 28638 28639 69 28644 28648
mp 28635 28636 28649
intro 28650
mp 28633 3651 28651
intro 28652
gen 28653
mp 651 3651 28654
intro 28655
dne 28656
intro 28657
gen 28658
gen 28659
gen 28660
mp 660 28629 28661
intro 28662
+ 14081 1
= 28664 69
imp 28665 89
all 28666
imp 28667 89
= 476 14081
imp 28669 89
all 28670
imp 28671 89
= 28664 5
imp 28673 89
all 28674
imp 28675 89
imp 28676 639
imp 28672 28677
spec 28312 14081 28313
spec 28678 59 28679
= 51 14081
= 51 1
imp 28682 639
spec 110 51 3651
spec 28683 14081 28684
= 1 14081
refl 14081
law 28687
subst 28686 14081 51 14163 28688
mp 28681 28685 28689
mp 28672 28680 28690
= 28664 148
imp 28692 89
all 28693
imp 28694 89
imp 639 28695
imp 825 28696
= 23970 7836
imp 28698 89
all 28699
imp 28700 89
imp 108 28701
imp 715 28702
all 28703
spec 23985 5 23986
spec 28704 51 28705
spec 28697 1 28706
mp 635 28707 3651
mp 639 28708 3651
mp 28668 28691 28709
intro 28710
intro 28711
gen 28712
gen 28713
mp 647 28663 28714
intro 28715
= 51 451
imp 28717 89
all 28718
imp 28719 89
imp 28720 89
imp 450 28721
imp 28722 89
imp 14051 28723
imp 376 28724
all 28725
all 28726
imp 28727 14071
imp 28728 89
imp 28729 89
imp 14044 28730
imp 28731 89
imp 28732 89
all 28733
imp 28734 89
spec 629 51 3651
= 446 14114
imp 28737 89
all 28738
imp 28739 89
+ 14119 444
= 51 28741
imp 28742 89
all 28743
imp 28744 89
imp 28745 89
imp 28740 28746
imp 28747 89
imp 14110 28748
imp 376 28749
all 28750
all 28751
imp 28752 14132
imp 28753 89
imp 28754 89
imp 14095 28755
imp 28756 89
spec 28733 51 3651
mp 28752 3651 14234
mp 14095 28759 14206
intro 28760
mp 28754 14207 28761
intro 28762
mp 28757 28758 28763
intro 28764
mp 28735 28736 28765
intro 28766
mp 631 28716 28767
intro 28768
imp 204 89
spec 236 1 3651
spec 235 5 28771
mp 28770 28772 3651
mp 186 3651 28773
intro 28774
dne 28775
intro 28776
gen 28777
gen 28778
mp 619 28769 28779
intro 28780
imp 22001 3570
imp 28782 89
imp 28783 89
imp 372 28784
imp 28785 89
imp 28786 89
all 28787
imp 28788 89
imp 28789 89
all 28790
imp 28791 89
imp 22012 104
imp 28792 28793
all 28794
all 28795
imp 614 28796
all 28797
imp 473 104
imp 1719 28799
all 28800
all 28801
ind 614
spec 474 5 3651
mp 1719 28804 3651
subst 3649 51 1 21993 28805
intro 28806
intro 28807
gen 28808
gen 28809
mp 28802 28803 28810
= 17 266
imp 28812 89
imp 1189 28813
imp 28814 89
imp 28815 89
all 28816
imp 22167 12101
imp 28818 89
imp 28819 89
imp 372 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
= 5 249
imp 28829 89
imp 9620 28830
imp 28831 89
imp 28832 89
all 28833
imp 28834 89
imp 28828 28835
spec 585 17 3651
spec 28836 5 28837
mp 28792 28838 3651
= 17 249
imp 28840 89
imp 9620 28841
imp 28842 89
imp 28843 89
all 28844
imp 22167 12077
imp 28846 89
imp 28847 89
imp 372 28848
imp 28849 89
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
all 28854
imp 28855 89
imp 3401 12138
imp 28857 89
imp 28858 89
imp 372 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
= 5 17635
imp 28868 89
imp 9535 28869
imp 28870 89
imp 28871 89
all 28872
imp 28873 89
imp 28867 28874
spec 585 112 3651
spec 28875 5 28876
mp 28856 28877 3651
= 7335 1
mp 28840 3651 3651
intro 28880
intro 28881
mp 28842 3651 28882
intro 28883
dne 28884
subst 4521 17 249 28885 4950
= 7335 17635
imp 9535 3649
imp 1827 28888
imp 9053 104
imp 1415 28890
all 28891
spec 28892 5 3651
spec 28889 1 28893
= 112 246
imp 28895 89
imp 1851 28896
intro 14588
intro 28898
mp 28897 3651 28899
intro 28900
dne 28901
mp 1851 28894 28902
mp 9620 3651 3651
intro 28904
intro 28905
mp 28842 3651 28906
intro 28907
dne 28908
mp 9620 28903 28909
refl 246
law 28911
subst 28887 5 1 28910 28912
subst 28879 249 17 28886 28913
mp 28895 3651 3651
intro 28915
intro 28916
mp 28897 3651 28917
intro 28918
dne 28919
subst 3962 246 17 28914 28920
mp 12402 3651 28921
intro 28922
gen 28923
mp 28845 28878 28924
intro 28925
dne 28926
mp 37 3651 28927
intro 28928
gen 28929
mp 28817 28839 28930
intro 28931
dne 28932
intro 28933
intro 28934
gen 28935
gen 28936
intro 28937
gen 28938
mp 28798 28811 28939
mp 615 28781 28940
intro 28941
imp 28817 89
= 112 249
imp 28944 89
imp 9620 28945
imp 28946 89
imp 28947 89
all 28948
imp 28949 89
= 127 17635
imp 28951 89
imp 9535 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
spec 28955 1 3651
= 377 451
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
imp 450 28963
imp 28964 89
imp 12539 28965
imp 1159 28966
all 28967
all 28968
imp 28969 12563
imp 28970 89
imp 28971 89
imp 12532 28972
imp 28973 89
imp 28974 89
all 28975
imp 28976 89
spec 9618 17 3651
= 446 12588
imp 28979 89
all 28980
imp 28981 89
+ 12593 444
= 240 28983
imp 28984 89
all 28985
imp 28986 89
imp 28987 89
imp 28982 28988
imp 28989 89
imp 1002 28990
imp 545 28991
all 28992
all 28993
imp 28994 12502
imp 28995 89
imp 28996 89
imp 12586 28997
imp 28998 89
spec 28975 5 3651
= 22301 12628
imp 29001 89
all 29002
imp 29003 89
+ 12633 3007
= 377 29005
imp 29006 89
all 29007
imp 29008 89
imp 29009 89
imp 29004 29010
imp 29011 89
imp 12625 29012
imp 5945 29013
= 446 12645
imp 29015 89
all 29016
imp 29017 89
+ 12650 444
= 541 29019
imp 29020 89
all 29021
imp 29022 89
imp 29023 89
imp 29018 29024
imp 29025 89
imp 858 29026
imp 3398 29027
all 29028
spec 29029 5 3651
spec 29014 1 29030
mp 2946 29031 12690
mp 1002 29032 3651
intro 29033
intro 29034
gen 29035
gen 29036
mp 28994 3651 29037
mp 12501 29038 3651
intro 29039
mp 28996 12612 29040
intro 29041
mp 28999 29000 29042
intro 29043
mp 28977 28978 29044
intro 29045
mp 9620 3651 29046
+ 550 1
= 29048 12708
imp 29049 89
all 29050
imp 29051 89
+ 12713 549
= 112 29053
imp 29054 89
all 29055
imp 29056 89
imp 29057 89
imp 29052 29058
imp 29059 89
spec 12762 249 12831
mp 12733 29061 3651
+ 1164 1
= 29063 12735
imp 29064 89
all 29065
imp 29066 89
+ 12740 1163
= 127 29068
imp 29069 89
all 29070
imp 29071 89
imp 29072 89
imp 29067 29073
imp 29074 89
imp 12855 29075
imp 12841 29076
imp 2946 28991
all 29078
spec 29079 127 3651
spec 29077 1 29080
mp 12837 29081 12874
mp 12501 29082 3651
mp 29060 29062 29083
mp 28944 29047 29084
intro 29085
mp 28947 28958 29086
intro 29087
mp 28957 3651 29088
intro 29089
gen 29090
mp 12503 12517 29091
intro 29092
dne 29093
intro 29094
mp 530 3651 12891
intro 29096
dne 29097
mp 528 29095 29098
intro 29099
mp 512 3651 3651
intro 29101
intro 29102
mp 530 3651 29103
intro 29104
dne 29105
mp 512 29100 29106
intro 29107
mp 531 3651 3651
intro 29109
intro 29110
mp 533 3651 29111
intro 29112
dne 29113
mp 531 29108 29114
intro 29115
mp 533 3651 12915
intro 29117
dne 29118
mp 372 29116 29119
intro 29120
mp 534 29121 3651
mp 28950 3651 29122
intro 29123
gen 29124
mp 536 3651 29125
intro 29126
dne 29127
mp 28943 3651 29128
intro 29129
gen 29130
mp 539 3651 29131
intro 29132
dne 29133
intro 29134
gen 29135
gen 29136
mp 586 28942 29137
intro 29138
imp 316 89
all 29140
+ 802 5
= 29142 17
imp 29143 89
all 29144
imp 29145 89
imp 29146 89
imp 340 29147
imp 29148 89
imp 29149 89
all 29150
imp 29151 89
spec 492 5059 3651
spec 29152 17 29153
imp 348 89
all 29155
imp 29156 89
spec 29155 1 3651
= 29142 240
imp 29159 89
all 29160
imp 29161 89
imp 29162 89
imp 340 29163
imp 29164 89
imp 29165 348
* 728 1
+ 29167 5
= 29168 377
imp 29169 89
all 29170
imp 29171 89
imp 29172 89
imp 13206 29173
imp 29174 89
imp 29175 13215
all 29176
= 309 541
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
imp 298 29182
imp 29183 89
= 541 300
imp 29185 89
all 29186
imp 29187 89
imp 29188 89
imp 298 29189
imp 29190 89
imp 29184 29191
all 29192
all 29193
spec 497 112 3651
spec 29194 17 29195
spec 29177 5 29196
spec 29166 1 29197
mp 316 29198 3651
mp 307 29158 29199
intro 29200
mp 29157 3651 29201
intro 29202
gen 29203
mp 29141 29154 29204
intro 29205
dne 29206
gen 29207
gen 29208
gen 29209
mp 504 29139 29210
intro 29211
mp 298 3651 3651
intro 29213
intro 29214
mp 315 3651 29215
intro 29216
dne 29217
mp 298 3651 29218
mp 313 3651 3651
intro 29220
intro 29221
mp 315 3651 29222
intro 29223
dne 29224
spec 331 1 3651
+ 23869 17
= 29227 42
= 802 328
spec 66 294 3651
spec 29229 1 29230
refl 309
law 29232
subst 29228 308 299 29231 29233
= 1 29227
subst 29235 309 127 3651 29233
subst 7334 309 300 29234 29236
mp 301 29226 29237
intro 29238
mp 333 3651 29239
intro 29240
gen 29241
mp 312 29225 29242
intro 29243
dne 29244
mp 304 29219 29245
intro 29246
intro 29247
gen 29248
gen 29249
gen 29250
gen 29251
mp 498 29212 29252
intro 29253
= 279 168
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
imp 278 29259
imp 29260 89
imp 29261 89
all 29262
imp 29263 89
imp 491 29264
all 29265
= 7 168
imp 29267 89
all 29268
imp 29269 89
+ 576 5
= 29271 0
imp 29272 89
all 29273
imp 29274 89
imp 29275 89
imp 29270 29276
imp 29277 89
imp 29278 89
all 29279
imp 29280 89
ind 491
+ 58 0
= 29283 0
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
imp 480 29288
imp 29289 89
spec 29279 0 3651
* 193 0
+ 29292 0
= 29293 0
spec 29285 0 3651
* 6 0
+ 29296 0
= 29297 1
mul0 193
law 29299
add0 29292
law 29301
subst 29298 29292 0 29300 29302
mp 29294 29295 29303
intro 29304
mp 29287 28304 29305
intro 29306
mp 29290 29291 29307
intro 29308
mp 29281 29282 29309
+ 249 5
= 29311 261
imp 29312 89
all 29313
imp 29314 89
imp 29315 89
imp 6516 29316
imp 29317 89
imp 29318 89
all 29319
imp 29320 89
mp 485 3651 3651
intro 29322
intro 29323
mp 487 3651 29324
intro 29325
dne 29326
+ 17635 5
= 29328 238
imp 29329 89
all 29330
imp 29331 89
imp 29332 89
imp 25986 29333
imp 29334 89
imp 29335 89
all 29336
imp 29337 89
= 6 261
imp 29339 89
= 13430 238
imp 29341 89
all 29342
imp 29343 89
+ 249 168
= 29345 261
imp 29346 89
all 29347
imp 29348 89
imp 29349 89
imp 29344 29350
imp 29351 89
spec 29336 6 3651
imp 26792 89
imp 29354 16460
imp 12671 29355
spec 210 6 3651
spec 29356 261 29357
mp 23152 29358 3651
mp 29340 29359 3651
mp 29344 3651 29360
+ 266 6
= 29362 168
spec 29347 1 3651
+ 246 168
= 29365 1
s 279
+ 246 17
s 29368
= 29369 193
refl 29367
law 29371
subst 29370 279 17 3651 29372
addS 266 5
law 29374
subst 29366 29367 168 29373 29375
mp 29363 29364 29376
intro 29377
mp 29349 29361 29378
intro 29379
mp 29352 29353 29380
intro 29381
mp 29338 3651 29382
intro 29383
+ 249 0
= 29385 261
imp 29386 89
all 29387
imp 29388 89
imp 29389 89
imp 22032 29390
imp 29391 89
spec 29336 0 3651
spec 480 112 3651
mp 22032 3651 29394
* 261 193
+ 29396 0
= 29397 168
spec 29387 193 3651
* 238 6
+ 29400 0
= 29401 1
+ 266 261
+ 246 238
= 29404 1
+ 64 1
+ 64 168
= 29406 29407
subst 28382 6 261 3651 28599
subst 9445 261 6 29409 9447
+ 58 6
refl 29411
law 29412
subst 29408 6 261 29410 29413
subst 29405 29362 168 29376 29414
mulS 261 1
law 29416
add0 29396
law 29418
subst 29402 29396 29403 29417 29419
subst 29402 29403 168 29415 29420
mp 29398 29399 29421
intro 29422
mp 29389 29395 29423
intro 29424
mp 29392 29393 29425
intro 29426
mp 29338 3651 29427
intro 29428
mp 29340 29384 29429
intro 29430
dne 29431
mp 29338 3651 29432
intro 29433
gen 29434
mp 484 29327 29435
intro 29436
dne 29437
intro 29438
mp 278 3651 3651
intro 29440
intro 29441
mp 487 3651 29442
intro 29443
dne 29444
mp 278 29439 29445
mp 29321 3651 29446
intro 29447
gen 29448
mp 490 3651 29449
intro 29450
dne 29451
intro 29452
gen 29453
mp 29266 29310 29454
gen 29455
mp 493 29254 29456
intro 29457
imp 97 480
spec 175 0 3651
spec 29459 1 29460
mp 97 29461 15750
gen 29462
mp 481 29458 29463
intro 29464
= 17 51
= 239 12573
imp 29467 89
all 29468
imp 29469 89
+ 12578 127
= 112 29471
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
imp 29470 29476
imp 29477 89
imp 13404 4985
imp 29478 29479
= 169 13356
imp 29481 89
all 29482
imp 29483 89
+ 13361 17
= 127 29485
imp 29486 89
all 29487
imp 29488 89
imp 29489 89
imp 29484 29490
imp 29491 89
= 7 13356
imp 29493 89
all 29494
imp 29495 89
+ 13361 5
= 127 29497
imp 29498 89
all 29499
imp 29500 89
imp 29501 89
imp 29496 29502
imp 29503 89
imp 29504 104
imp 29492 29505
all 29506
= 377 329
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
imp 327 29512
imp 29513 89
= 377 341
imp 29515 89
all 29516
imp 29517 89
imp 29518 89
imp 340 29519
imp 29520 89
imp 29521 104
imp 29514 29522
all 29523
all 29524
all 29525
spec 354 5 3651
spec 29526 1 29527
spec 352 0 29528
spec 29507 17 29529
spec 29480 51 29530
mp 413 29531 3651
mp 372 29532 3651
intro 29533
mp 413 3651 3651
intro 29535
intro 29536
mp 463 3651 29537
intro 29538
dne 29539
mp 413 29534 29540
intro 29541
mp 462 3651 3651
intro 29543
intro 29544
mp 463 3651 29545
intro 29546
dne 29547
mp 462 29542 29548
intro 29549
mp 464 3651 3651
intro 29551
intro 29552
mp 466 3651 29553
intro 29554
dne 29555
mp 464 29550 29556
intro 29557
mp 466 3651 12915
intro 29559
dne 29560
mp 372 29558 29561
intro 29562
mp 467 29563 3651
mp 29466 3651 29564
intro 29565
gen 29566
mp 469 3651 29567
intro 29568
dne 29569
mp 14276 3651 29570
intro 29571
gen 29572
mp 472 3651 29573
intro 29574
dne 29575
intro 29576
gen 29577
mp 475 29465 29578
intro 29579
imp 682 674
spec 206 5 3651
spec 29581 1 29582
mp 200 29583 3651
imp 7103 89
spec 7102 1 3651
intro 3651
mp 434 3651 29587
mp 117 3651 3651
intro 29589
dne 29590
intro 29591
mp 435 29588 29592
intro 29593
mp 438 29586 29594
intro 29595
mp 29585 3651 29596
intro 29597
gen 29598
mp 203 29584 29599
intro 29600
dne 29601
mp 441 3651 29602
intro 29603
= 5042 5
imp 204 29605
imp 108 1800
imp 29607 89
imp 29606 29608
imp 29609 89
spec 439 0 3651
= 5044 1
spec 214 1 3651
spec 213 5 29613
mp 204 29614 3651
mp 108 29615 3651
subst 29612 1 5 29616 5048
intro 29617
mp 29606 3651 29618
mp 29607 29619 20670
intro 29620
mp 29610 29611 29621
intro 29622
mp 441 3651 29623
intro 29624
mp 200 29604 29625
intro 29626
dne 29627
gen 29628
gen 29629
mp 443 29580 29630
intro 29631
mp 415 3651 29537
intro 29633
dne 29634
mp 413 29534 29635
intro 29636
mp 400 3651 3651
intro 29638
intro 29639
mp 415 3651 29640
intro 29641
dne 29642
mp 400 29637 29643
intro 29644
mp 416 3651 3651
intro 29646
intro 29647
mp 418 3651 29648
intro 29649
dne 29650
mp 416 29645 29651
intro 29652
mp 418 3651 12915
intro 29654
dne 29655
mp 372 29653 29656
intro 29657
mp 419 29658 3651
mp 29466 3651 29659
intro 29660
gen 29661
mp 421 3651 29662
intro 29663
dne 29664
mp 14276 3651 29665
intro 29666
gen 29667
mp 424 3651 29668
intro 29669
dne 29670
intro 29671
gen 29672
gen 29673
mp 429 29632 29674
intro 29675
+ 802 17
= 29677 240
imp 29678 89
all 29679
imp 29680 89
imp 29681 89
imp 327 29682
imp 29683 89
+ 24011 112
= 29685 377
imp 29686 89
all 29687
imp 29688 89
imp 29689 89
imp 23850 29690
imp 29691 89
= 7 23225
imp 29693 89
all 29694
imp 29695 89
+ 24011 5
= 29697 377
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
imp 29696 29702
imp 29703 89
imp 29704 3649
imp 29692 29705
+ 24023 17
= 29707 541
imp 29708 89
all 29709
imp 29710 89
imp 29711 89
imp 23264 29712
imp 29713 89
= 7 23260
imp 29715 89
all 29716
imp 29717 89
+ 24023 5
= 29719 541
imp 29720 89
all 29721
imp 29722 89
imp 29723 89
imp 29718 29724
imp 29725 89
imp 29726 104
imp 29714 29727
all 29728
= 267 945
imp 29730 89
all 29731
imp 29732 89
imp 29733 89
imp 265 29734
imp 29735 89
= 279 945
imp 29737 89
all 29738
imp 29739 89
imp 29740 89
imp 278 29741
imp 29742 89
imp 29743 104
imp 29736 29744
all 29745
all 29746
spec 291 127 3651
spec 29747 293 29748
spec 29729 5 29749
spec 29706 1 29750
+ 23230 5
= 377 29752
imp 29753 89
all 29754
imp 29755 89
imp 29756 89
imp 29696 29757
imp 29758 89
imp 29759 29704
+ 24045 5
= 29761 541
imp 29762 89
all 29763
imp 29764 89
imp 29765 89
imp 849 29766
imp 29767 89
imp 858 29768
all 29769
= 945 300
imp 29771 89
all 29772
imp 29773 89
imp 29774 89
imp 298 29775
imp 29776 89
= 309 945
imp 29778 89
all 29779
imp 29780 89
imp 29781 89
imp 298 29782
imp 29783 89
imp 29777 29784
all 29785
all 29786
spec 320 127 3651
spec 29787 112 29788
spec 29770 17 29789
spec 29760 5 29790
mp 336 29791 3651
mp 29684 29751 29792
spec 29760 1 29790
mp 348 29794 3651
mp 29165 29793 29795
intro 29796
intro 29797
gen 29798
gen 29799
gen 29800
gen 29801
gen 29802
mp 355 29676 29803
intro 29804
mp 306 3651 29215
intro 29806
dne 29807
mp 298 3651 29808
spec 29679 1 3651
= 29227 1
subst 29811 300 127 23793 29234
mp 310 29810 29812
intro 29813
mp 29681 3651 29814
intro 29815
gen 29816
mp 303 23786 29817
intro 29818
dne 29819
mp 313 29809 29820
intro 29821
intro 29822
gen 29823
gen 29824
gen 29825
gen 29826
mp 321 29805 29827
intro 29828
imp 251 89
all 29830
= 247 29368
= 5691 6715
imp 29833 21398
spec 21861 17 21862
spec 29834 246 29835
+ 7335 127
= 29837 1
+ 17635 112
+ 7335 112
= 29839 29840
imp 674 3649
imp 121 29842
spec 214 5 3651
spec 29843 1 29844
= 401 241
imp 29846 89
all 29847
imp 29848 89
+ 549 112
= 29850 377
+ 17635 127
= 29852 377
imp 29853 204
imp 29851 29854
imp 16156 29855
+ 1163 127
= 29857 541
+ 18657 240
= 29859 541
imp 29860 204
imp 29858 29861
imp 16257 29862
all 29863
= 3300 1265
imp 29865 89
all 29866
imp 29867 89
+ 1669 240
= 29869 945
+ 18402 17
= 29871 945
imp 29872 204
imp 29870 29873
imp 29868 29874
all 29875
all 29876
+ 1266 112
= 29878 978
* 1265 1
+ 29880 17
= 29881 978
imp 29882 204
imp 29879 29883
imp 16892 29884
all 29885
all 29886
all 29887
= 247 1079
= 250 1079
imp 29890 204
imp 29889 29891
imp 245 29892
all 29893
all 29894
all 29895
all 29896
spec 259 240 3651
spec 29897 127 29898
spec 29888 17 29899
spec 29877 112 29900
spec 29864 1 29901
spec 29856 5 29902
mp 29849 29903 3651
mp 251 29904 3651
mp 248 29905 3651
mp 108 29845 29906
= 29837 377
= 29839 377
imp 29909 674
imp 29908 29910
imp 9229 29911
+ 1163 240
= 29913 541
+ 18657 127
= 29915 541
imp 29916 204
imp 29914 29917
imp 16697 29918
all 29919
+ 1669 377
= 29921 945
imp 29922 29873
imp 16790 29923
all 29924
all 29925
spec 29888 112 29899
spec 29926 17 29927
spec 29920 5 29928
spec 29912 1 29929
mp 245 29930 3651
mp 248 29931 3651
mp 251 29932 3651
mp 204 29907 29933
subst 11893 5 1 29934 11936
subst 3654 1 5 29935 3691
refl 29368
law 29937
subst 29841 5 1 29936 29938
= 1 29850
refl 250
law 29941
subst 29940 250 240 3651 29942
subst 21755 250 29368 29939 29943
subst 29838 240 29368 29944 3651
mp 29832 29836 29945
mp 12402 3651 29946
intro 29947
gen 29948
mp 29831 3651 29949
intro 29950
dne 29951
mp 37 3651 29952
intro 29953
gen 29954
mp 270 3651 29955
intro 29956
dne 29957
intro 29958
mp 283 3651 3651
intro 29960
intro 29961
mp 285 3651 29962
intro 29963
dne 29964
mp 283 29959 29965
intro 29966
mp 285 3651 29442
intro 29968
dne 29969
mp 278 29967 29970
intro 29971
mp 286 29972 3651
intro 29973
mp 271 3651 3651
intro 29975
intro 29976
mp 273 3651 29977
intro 29978
dne 29979
mp 271 29974 29980
intro 29981
mp 265 3651 3651
intro 29983
intro 29984
mp 273 3651 29985
intro 29986
dne 29987
mp 265 29982 29988
intro 29989
mp 274 29990 3651
intro 29991
intro 29992
gen 29993
gen 29994
gen 29995
gen 29996
mp 292 29829 29997
intro 29998
s 29837
+ 30000 1
= 30001 29837
imp 30002 89
all 30003
imp 30004 89
spec 181 247 3651
+ 29850 1
= 30007 29837
imp 30008 89
all 30009
imp 30010 89
= 30001 29850
imp 30012 89
all 30013
imp 30014 89
+ 7337 240
s 30016
+ 30017 1
+ 18212 127
= 30018 30019
imp 30020 89
all 30021
imp 30022 89
+ 30019 1
= 30024 5
imp 30025 89
all 30026
imp 30027 89
= 30018 5
imp 30029 89
all 30030
imp 30031 89
imp 30028 30032
imp 30023 30033
* 1065 127
+ 30035 377
s 30036
+ 30037 1
= 30038 17
imp 30039 89
all 30040
imp 30041 89
= 30038 5
imp 30043 89
all 30044
imp 30045 89
imp 108 30046
imp 30042 30047
all 30048
s 247
spec 125 30050 3651
spec 30049 250 30051
spec 30034 247 30052
+ 7335 241
+ 30054 1
= 30055 29850
imp 30056 89
all 30057
imp 30058 89
= 30001 30054
imp 30060 89
all 30061
imp 30062 89
+ 7337 505
= 30018 30064
imp 30065 89
all 30066
imp 30067 89
+ 30064 1
= 30069 5
imp 30070 89
all 30071
imp 30072 89
imp 30073 30032
imp 30068 30074
spec 30049 29404 30051
spec 30075 250 30076
+ 7335 238
+ 30078 1
= 30079 30054
imp 30080 89
all 30081
imp 30082 89
= 30001 30078
imp 30084 89
all 30085
imp 30086 89
+ 7337 241
= 30018 30088
imp 30089 89
all 30090
imp 30091 89
+ 30088 1
= 30093 5
imp 30094 89
all 30095
imp 30096 89
imp 30097 30032
imp 30092 30098
+ 246 261
spec 30049 30100 30051
spec 30099 29404 30101
= 30050 30100
= 30000 1
imp 30104 30032
spec 110 30050 3651
spec 30105 30100 30106
= 1 30078
addS 246 112
law 30109
refl 30100
law 30111
subst 30108 30100 30050 30110 30112
mp 30103 30107 30113
mp 30087 30102 30114
+ 7335 1
= 30116 7335
imp 30117 89
all 30118
imp 30119 89
+ 7337 1
= 30121 7337
imp 30122 89
all 30123
imp 30124 89
+ 7337 5
= 30093 30126
imp 30127 89
all 30128
imp 30129 89
imp 7055 30130
imp 30125 30131
+ 30035 1
= 30133 30035
imp 30134 89
all 30135
imp 30136 89
+ 30035 17
+ 30138 1
+ 30035 5
= 30139 30140
imp 30141 89
all 30142
imp 30143 89
imp 108 30144
imp 30137 30145
all 30146
+ 8509 1
= 30148 112
imp 30149 89
all 30150
imp 30151 89
+ 8509 17
+ 30153 1
= 30154 135
imp 30155 89
all 30156
imp 30157 89
imp 108 30158
imp 30152 30159
all 30160
all 30161
spec 144 246 3651
spec 30162 246 30163
spec 30147 261 30164
spec 30132 238 30165
spec 92 246 3651
mp 30120 30166 30167
mp 245 30168 3651
mp 30083 30115 30169
mp 30063 30077 30170
+ 549 1
= 30172 29850
imp 30173 89
all 30174
imp 30175 89
= 30055 549
imp 30177 89
all 30178
imp 30179 89
= 30069 18212
imp 30181 89
all 30182
imp 30183 89
+ 18212 1
= 30185 5
imp 30186 89
all 30187
imp 30188 89
imp 30189 30073
imp 30184 30190
+ 30035 1065
+ 30192 1
= 30193 17
imp 30194 89
all 30195
imp 30196 89
= 30193 5
imp 30198 89
all 30199
imp 30200 89
imp 108 30201
imp 30197 30202
all 30203
spec 125 29404 3651
spec 30204 249 30205
spec 30191 250 30206
* 241 168
+ 30208 1
= 30209 549
imp 30210 89
all 30211
imp 30212 89
= 30055 30208
imp 30214 89
all 30215
imp 30216 89
* 505 261
= 30069 30218
imp 30219 89
all 30220
imp 30221 89
+ 30218 1
= 30223 5
imp 30224 89
all 30225
imp 30226 89
imp 30227 30073
imp 30222 30228
spec 30204 29400 30205
spec 30229 249 30230
= 29404 29400
= 30054 1
imp 30233 30073
spec 110 29404 3651
spec 30234 29400 30235
= 1 30208
mulS 238 5
law 30238
refl 29400
law 30240
subst 30237 29400 29404 30239 30241
mp 30232 30236 30242
mp 30217 30231 30243
= 30223 1163
imp 30245 89
all 30246
imp 30247 89
imp 12671 30248
imp 12841 30249
= 1066 1065
imp 30251 89
all 30252
imp 30253 89
+ 9668 1
= 30255 1669
imp 30256 89
all 30257
imp 30258 89
imp 108 30259
imp 30254 30260
all 30261
* 1265 17
+ 30263 1
= 30264 148
imp 30265 89
all 30266
imp 30267 89
imp 108 30268
imp 5950 30269
all 30270
all 30271
spec 157 238 3651
spec 30272 238 30273
spec 30262 6 30274
spec 30250 1 30275
mp 12837 30276 12874
mp 186 30277 3651
mp 30213 30244 30278
mp 30180 30207 30279
= 250 250
spec 30174 17 3651
mp 30281 30282 29942
intro 30283
mp 30176 30280 30284
mp 30059 30171 30285
mp 30015 30053 30286
= 250 247
= 29850 1
imp 30289 30028
spec 110 250 3651
spec 30290 247 30291
= 1 29837
refl 247
law 30294
subst 30293 247 240 3651 30295
subst 30289 240 247 30296 3651
mp 30288 30292 30297
mp 30011 30287 30298
mp 30005 30006 30299
intro 30300
mp 186 30301 28773
intro 30302
dne 30303
intro 30304
intro 30305
intro 30306
gen 30307
gen 30308
gen 30309
gen 30310
gen 30311
gen 30312
mp 260 29999 30313
intro 30314
imp 3654 89
spec 209 5 26099
mp 204 30317 29584
subst 3654 1 5 3651 3691
mp 104 3653 30319
mp 108 3651 30320
intro 30321
mp 30316 30318 30322
intro 30323
gen 30324
gen 30325
mp 237 30315 30326
intro 30327
imp 117 89
= 221 220
* 112 193
= 220 30331
imp 30332 16504
imp 1354 30333
= 30331 221
imp 30335 15444
imp 14266 30336
all 30337
spec 226 5 3651
spec 30338 17 30339
spec 30334 1 30340
imp 28339 719
spec 206 17 3651
spec 30342 5 30343
mp 30329 30344 3651
mp 433 30341 30345
* 112 6
= 1 30347
refl 220
law 30349
subst 30348 220 221 3651 30350
mp 30330 30346 30351
subst 11893 5 17 30352 11936
mp 37 3651 30353
intro 30354
= 30331 220
imp 30356 12402
imp 132 30357
* 127 193
= 30359 221
= 127 5
imp 30360 30361
imp 7112 30362
all 30363
spec 226 17 3651
spec 30364 5 30365
spec 30358 1 30366
mp 117 30367 3651
mp 222 30368 3651
mp 37 3651 30369
intro 30370
mp 30329 30355 30371
intro 30372
dne 30373
intro 30374
gen 30375
gen 30376
gen 30377
mp 230 30328 30378
intro 30379
= 27941 0
= 127 128
= 1 2700
refl 5699
law 30384
subst 30383 5699 112 5704 30385
subst 30382 0 1 15786 30386
subst 3962 113 17 3651 30387
intro 30388
= 29406 0
= 19649 0
imp 30391 191
spec 218 64 3651
spec 30392 1 30393
+ 5013 5
= 30395 1
= 1 28348
mulS 1 5
law 30398
refl 27941
law 30400
subst 30397 27941 29406 30399 30401
subst 30396 27941 0 3651 30402
mp 30390 30394 30403
mp 191 30389 30404
intro 30405
+ 30347 27941
+ 30347 0
= 30407 30408
+ 1 28348
= 30410 5042
= 28348 0
imp 30411 30412
+ 1 28353
= 30414 13
= 28353 5
imp 30415 30416
all 30417
spec 46 27941 3651
spec 30418 0 30419
spec 30413 30347 30420
* 127 168
+ 30422 28348
= 30423 1
* 113 6
* 8458 168
= 30426 1
* 17 6
* 112 168
= 30429 1
+ 30422 0
= 1 30431
add0 30347
law 30433
refl 30408
law 30435
subst 30432 30408 30347 30434 30436
= 1 30422
refl 30347
law 30439
subst 30438 30347 30428 3651 30440
subst 30430 30347 30408 30437 30441
= 30426 3008
refl 30425
law 30444
subst 30443 113 17 3651 30445
subst 30427 30428 30408 30442 30446
+ 2977 112
+ 64 30448
+ 1 30449
= 1 30426
* 6715 5004
+ 5 127
* 30453 6694
= 30454 1
+ 1 64
+ 30456 30448
+ 27026 1
+ 5 19649
= 30458 30459
spec 22 64 24370
spec 30460 30448 30461
* 1 5004
* 112 5004
+ 30463 30464
* 5 6694
* 127 6694
+ 30466 30467
= 30468 1
+ 30456 30464
+ 27026 30467
= 30471 30458
= 30467 1
+ 112 2977
spec 5692 2977 5693
+ 25170 148
* 127 51
+ 30477 146
= 30478 1
+ 112 148
+ 127 146
= 30481 128
refl 30480
law 30483
subst 30482 148 2977 9468 30484
= 30478 9472
spec 53 112 3651
refl 30476
law 30488
subst 30486 25170 112 30487 30489
subst 30479 30480 30474 30485 30490
* 127 476
+ 30477 7860
= 30492 30493
spec 27104 51 27105
spec 30494 5 30495
subst 30473 30476 30474 30491 30496
subst 30473 30474 30448 30475 30497
refl 30470
law 30499
subst 30472 30464 30448 30498 30500
+ 1 30467
= 30468 30502
= 30466 1
+ 52 64
+ 7875 5013
= 30506 5015
refl 30505
law 30508
subst 30507 52 1 8314 30509
spec 8320 5 8322
subst 30504 30505 30456 30510 30511
refl 30465
law 30513
subst 30503 30463 30456 30512 30514
subst 30469 30470 30457 30501 30515
* 30453 1
+ 59 7860
= 30517 30518
spec 79 112 24483
spec 30519 5004 30520
subst 30455 30465 30457 30516 30521
subst 30455 30457 30450 30462 30522
* 6715 6
* 30453 168
= 30525 30517
refl 30524
law 30527
subst 30526 6 5004 26806 30528
spec 5692 1 5693
subst 30443 113 6715 30530 30445
subst 30427 30524 30452 30529 30531
subst 30427 30452 30450 30523 30532
subst 30451 30425 30450 30533 30445
+ 30448 30456
+ 13241 127
+ 30536 27026
= 30537 1
+ 64 112
+ 1 30539
+ 2977 30540
+ 5013 127
+ 5 30542
+ 13241 30543
= 30544 1
+ 2977 30539
+ 1 30546
+ 13241 30542
+ 5 30548
= 30549 8
+ 13241 19649
+ 5013 26252
= 30551 30552
spec 27208 64 27209
spec 30553 112 30554
refl 30547
law 30556
subst 30550 30546 30449 30555 30557
spec 27208 1 27209
spec 26254 30539 30559
subst 30545 30547 30450 30558 30560
+ 112 30456
+ 2977 30562
+ 127 27026
+ 13241 30564
= 30565 26252
= 30564 1
+ 112 64
+ 1 30568
+ 127 5013
+ 5 30570
= 30571 8
spec 5692 64 5693
refl 30569
law 30574
subst 30572 30568 30539 30573 30575
spec 24795 64 24796
subst 30567 30569 30540 30576 30577
refl 30563
law 30579
subst 30566 30562 30540 30578 30580
+ 30536 1
+ 13241 128
= 30582 30583
+ 2821 5
+ 30585 1
= 30586 27204
all 30587
spec 23 2977 3651
spec 30588 112 30589
spec 30584 30456 30590
subst 30538 30563 30541 30581 30591
subst 30538 30541 30450 30561 30592
+ 30448 27941
+ 30536 28348
= 30595 30582
= 28348 1
= 28348 59
subst 30598 6 5004 26806 30401
subst 30597 30463 30456 30512 30599
refl 30594
law 30601
subst 30596 27941 30456 30600 30602
= 30423 30410
= 30422 1
= 30422 7860
subst 30606 6 5004 26806 30440
subst 30605 30464 30448 30498 30607
refl 30407
law 30609
subst 30604 30347 30448 30608 30610
subst 30424 30594 30535 30603 30611
subst 30424 30535 30450 30593 30612
subst 30424 30450 30425 30534 30613
subst 30424 30425 30408 30447 30614
mp 30409 30421 30615
mp 30381 30406 30616
mp 12402 3651 30617
intro 30618
gen 30619
mp 116 3651 30620
intro 30621
dne 30622
intro 30623
intro 30624
gen 30625
gen 30626
gen 30627
mp 227 30380 30628
intro 30629
+ 5 193
= 30631 0
= 193 0
imp 30632 30633
imp 217 30634
all 30635
= 5042 0
imp 30637 1800
ind 217
mp 30638 30639 20670
= 9 0
nz 8
law 30642
s 18
= 30644 1
+ 17 6
= 1 30646
addS 5 1
law 30648
refl 30631
law 30650
subst 30647 30631 9 30649 30651
subst 30645 30631 0 3651 30652
mp 30641 30643 30653
intro 30654
dne 30655
intro 30656
intro 30657
gen 30658
mp 30636 30640 30659
gen 30660
mp 219 30630 30661
intro 30662
spec 13708 1 13709
mp 108 30664 3651
mp 187 30665 3651
mp 186 20675 30666
mp 204 30667 3651
mp 14211 14212 30668
intro 30669
dne 30670
intro 30671
intro 30672
gen 30673
gen 30674
mp 215 30663 30675
intro 30676
spec 1346 1 3651
= 16566 1
= 1 133
refl 135
law 30681
subst 30680 135 17 3651 30682
subst 4521 17 135 30683 4950
= 16566 128
+ 51 6715
+ 112 193
+ 127 6
= 1 30688
= 30688 1
+ 112 476
+ 127 5004
= 30692 1
+ 51 113
+ 51 8458
= 30695 476
refl 30694
law 30697
subst 30696 113 6715 30530 30698
spec 6704 1 6710
subst 30693 30694 30686 30699 30700
= 30688 128
refl 30687
law 30703
subst 30702 193 476 5058 30704
subst 30690 30691 30686 30701 30705
subst 30689 30687 30686 30706 30704
+ 5689 1
+ 6073 5
= 30709 1
+ 6073 1
= 30711 6703
spec 10944 112 10945
spec 30712 1 30713
subst 30710 30694 30686 30699 30714
= 16566 13
refl 401
law 30717
subst 30716 261 5689 5712 30718
subst 30679 30708 30686 30715 30719
subst 30679 30686 30687 30707 30720
subst 30685 193 5 27496 30721
subst 30679 135 17 30684 30722
mp 1307 30678 30723
intro 30724
mp 1348 3651 30725
intro 30726
gen 30727
mp 196 15799 30728
intro 30729
dne 30730
mp 1310 3651 30731
intro 30732
= 112 113
subst 30734 0 1 15786 14465
subst 4985 25 5 3651 30735
mp 37 3651 30736
intro 30737
dne 30738
mp 1310 3651 30739
intro 30740
mp 192 30733 30741
intro 30742
dne 30743
mp 1310 3651 30744
intro 30745
gen 30746
mp 107 3651 30747
intro 30748
dne 30749
intro 30750
intro 30751
gen 30752
gen 30753
mp 211 30677 30754
intro 30755
imp 616 16409
all 30757
imp 206 30758
all 30759
imp 97 89
imp 30761 15720
all 30762
ind 206
mp 97 3651 15750
intro 30765
dne 30766
intro 30767
gen 30768
mp 30763 30764 30769
spec 175 1 3651
spec 174 17 30771
spec 30342 1 3651
= 239 6
imp 30774 89
all 30775
imp 30776 89
imp 891 30777
spec 175 17 3651
spec 30778 1 30779
mp 121 30780 3651
subst 12681 193 5 27496 30781
mp 1310 3651 30782
intro 30783
mp 682 30773 30784
mp 674 30772 30785
subst 28335 193 5 27496 30786
mp 15608 3651 30787
intro 30788
gen 30789
mp 196 15799 30790
intro 30791
dne 30792
mp 16409 3651 30793
intro 30794
spec 97 6 3651
subst 16465 0 1 15786 30796
mp 16409 3651 30797
intro 30798
mp 192 30795 30799
intro 30800
dne 30801
intro 30802
gen 30803
intro 30804
gen 30805
mp 30760 30770 30806
mp 207 30756 30807
intro 30808
imp 30633 89
= 6 193
imp 30811 89
all 30812
imp 30813 89
imp 30810 30814
imp 198 30815
all 30816
imp 1800 89
= 0 193
imp 30819 89
all 30820
imp 30821 89
imp 30818 30822
ind 198
mp 1800 3651 15753
intro 30825
dne 30826
intro 30827
mp 30823 30824 30828
= 193 193
spec 30812 1 3651
refl 193
law 30832
mp 30830 30831 30833
intro 30834
intro 30835
intro 30836
gen 30837
mp 30817 30829 30838
mp 199 30809 30839
intro 30840
spec 110 1 3651
spec 109 5 30842
subst 11893 5 1 3651 11936
mp 3654 30843 30844
mp 204 20676 30845
mp 14211 14212 30846
intro 30847
intro 30848
gen 30849
gen 30850
mp 190 30841 30851
intro 30852
nz 1
law 30854
= 30631 5044
+ 1 6
= 30857 5042
= 6 0
imp 30858 30859
+ 1 168
= 30861 13
= 168 5
imp 30862 30863
all 30864
spec 46 193 3651
spec 30865 0 30866
spec 30860 5 30867
= 30646 1
= 1 6721
refl 5044
law 30871
subst 30870 5044 5 17526 30872
subst 26777 5 5044 30873 3651
+ 17 5004
= 30875 1
+ 17 476
= 30877 26786
spec 24636 51 24637
spec 30878 1 30879
subst 30876 10942 26774 26784 30880
= 30646 25
subst 30882 193 476 5058 30651
subst 30869 25748 26774 30881 30883
subst 30869 26774 7 26811 30884
subst 30869 7 5044 30874 30885
mp 30856 30868 30886
mp 30633 30855 30887
mp 89 3651 30888
intro 30889
gen 30890
mp 179 3651 30891
intro 30892
dne 30893
intro 30894
gen 30895
mp 182 30853 30896
intro 30897
spec 28609 1 3651
+ 261 5
= 30900 193
subst 15451 25 5 3651 15459
subst 11893 5 25 30902 11936
= 30900 1
+ 51 42
s 25
s 135
= 1 30907
= 30907 1
+ 42 51
+ 5 112
+ 30911 51
= 30912 1
+ 1 6694
spec 25749 17 25751
+ 1 3133
+ 5 3019
= 30917 8
refl 30916
law 30919
subst 30918 3133 6694 6718 30920
+ 30911 1
= 30922 24634
spec 22 17 24370
spec 30923 51 30924
subst 30913 30916 30914 30921 30925
subst 30913 30914 30905 30915 30926
s 42
= 1 30912
+ 42 0
s 30930
+ 30911 0
s 30932
= 30933 193
add0 42
law 30935
refl 30931
law 30937
subst 30934 30930 42 30936 30938
addS 42 0
law 30940
subst 30913 30931 30928 30939 30941
refl 30910
law 30943
subst 30929 30910 30928 30942 30944
= 30907 193
spec 6716 1 6717
refl 30906
law 30948
subst 30946 25 42 30947 30949
subst 30909 30928 30910 30945 30950
subst 30909 30910 30905 30927 30951
subst 30908 30906 30905 30952 30949
+ 5689 5
= 30954 1
+ 51 135
= 30956 476
refl 26786
law 30958
subst 30957 25 42 30947 30959
= 30708 30694
spec 10944 17 10945
spec 30961 1 30962
subst 30955 26786 30905 30960 30963
= 30900 13
refl 169
law 30966
subst 30965 168 6694 6735 30967
subst 30904 26785 30905 30964 30968
subst 30904 30905 30906 30953 30969
subst 30901 25 5 30903 30970
mp 170 30899 30971
intro 30972
mp 28611 3651 30973
intro 30974
gen 30975
mp 107 3651 30976
intro 30977
dne 30978
intro 30979
gen 30980
gen 30981
mp 176 30898 30982
intro 30983
spec 130 1 3651
+ 113 5
= 30986 18
= 18354 113
= 8458 112
imp 30988 30989
= 22666 8
= 12950 5
imp 30991 30992
all 30993
spec 40 113 3651
spec 30994 17 30995
spec 30990 5 30996
+ 8458 17
= 30998 1
+ 1 30911
+ 133 5
= 1 31001
= 31001 1
+ 17 127
+ 31004 5
= 31005 1
+ 5 6715
spec 32 112 24652
+ 17 8458
= 31009 25
refl 24634
law 31011
subst 31010 113 6715 30530 31012
+ 31004 1
+ 17 128
= 31014 31015
spec 24329 112 24330
spec 31016 1 31017
subst 31006 24634 31007 31013 31018
subst 31006 31007 31000 31008 31019
= 31001 13
spec 5692 5 5693
refl 159
law 31023
subst 31021 135 30911 31022 31024
subst 31003 30922 31000 31020 31025
subst 31002 159 31000 31026 31024
+ 6715 5
+ 30453 17
= 31029 1
+ 1 135
+ 5 133
= 31032 8
refl 31031
law 31034
subst 31033 135 30911 31022 31035
+ 30453 1
= 31037 24794
spec 22 112 24370
spec 31038 5 31039
subst 31030 31031 31000 31036 31040
= 30998 42
refl 30986
law 31043
subst 31042 113 6715 30530 31044
subst 30999 31028 31000 31041 31045
subst 30999 31000 159 31027 31046
subst 30999 159 18 3651 31047
mp 30987 30997 31048
mp 114 30985 31049
intro 31050
mp 132 3651 31051
intro 31052
gen 31053
mp 162 3651 31054
intro 31055
dne 31056
intro 31057
gen 31058
gen 31059
gen 31060
mp 167 30984 31061
intro 31062
+ 19404 1
= 31064 146
imp 31065 89
all 31066
imp 31067 89
+ 19406 1
= 31069 19404
imp 31070 89
all 31071
imp 31072 89
+ 2977 7860
+ 19404 31074
= 31075 146
spec 31071 31074 3651
+ 13241 64
+ 19406 31078
= 31079 2914
= 1 6648
refl 807
law 31082
subst 31081 807 127 3651 31083
subst 21771 127 807 31084 21876
* 6648 5
+ 13241 31086
+ 19406 31087
* 6648 1
= 31088 31089
= 1 8458
refl 113
law 31092
subst 31091 113 17 3651 31093
subst 4521 17 113 31094 4950
= 31088 1
+ 2977 2821
+ 8305 31097
+ 64 31098
* 807 113
* 6648 8458
= 1 31101
= 31101 1
+ 5 240
* 31104 6715
+ 17 377
* 31106 30453
= 31107 1
+ 64 2977
+ 8305 2821
+ 31109 31110
+ 5013 13241
+ 378 12028
+ 31112 31113
= 31114 1
+ 2977 31110
+ 64 31116
+ 13241 31113
+ 5013 31118
= 31119 19649
+ 13241 24301
+ 378 26252
= 31121 31122
spec 27208 8305 27209
spec 31123 2821 31124
refl 31117
law 31126
subst 31120 31116 31098 31125 31127
+ 31112 1
= 31129 30552
spec 20509 2977 20510
spec 31130 31110 31131
subst 31115 31117 31099 31128 31132
* 5 6715
* 240 6715
+ 31134 31135
* 17 30453
* 377 30453
+ 31137 31138
= 31139 1
+ 31109 31135
+ 31112 31138
= 31142 31129
= 31138 1
+ 8431 19404
+ 7940 19406
= 31146 1
+ 8305 19404
+ 378 19406
= 31149 24301
refl 31148
law 31151
subst 31150 19404 2821 19409 31152
+ 1 19406
= 31146 31154
refl 31145
law 31156
subst 31155 8431 8305 8435 31157
subst 31147 31148 31110 31153 31158
* 377 8
+ 7940 3967
= 31160 31161
spec 9890 1 9891
spec 31162 112 31163
subst 31144 31145 31110 31159 31164
refl 31141
law 31166
subst 31143 31135 31110 31165 31167
+ 1 31138
= 31139 31169
= 31137 1
+ 59 2977
+ 69 13241
= 31173 27048
refl 31172
law 31175
subst 31174 59 64 19659 31176
spec 72 112 20042
subst 31171 31172 31109 31177 31178
refl 31136
law 31180
subst 31170 31134 31109 31179 31181
subst 31140 31141 31111 31168 31182
* 31106 1
+ 70 3967
= 31184 31185
spec 19692 240 19693
spec 31186 6715 31187
subst 31108 31136 31111 31183 31188
subst 31108 31111 31099 31133 31189
* 31104 113
* 31106 8458
= 31192 31184
refl 31191
law 31194
subst 31193 113 6715 30530 31195
* 1 8458
= 31101 31197
spec 8327 5 8328
refl 31100
law 31200
subst 31198 807 31104 31199 31201
subst 31103 31191 31105 31196 31202
subst 31103 31105 31099 31190 31203
subst 31102 31100 31099 31204 31201
+ 8305 2977
+ 64 31206
+ 2821 31207
+ 378 13241
+ 5013 31209
+ 12028 31210
= 31211 1
+ 2821 31206
+ 64 31213
+ 12028 31209
+ 5013 31215
= 31216 19649
= 31215 1
+ 2821 2977
+ 8305 31219
+ 12028 13241
+ 378 31221
= 31222 24301
+ 12028 1
+ 1 12028
= 31224 31225
spec 15 2821 3651
spec 31226 2977 31227
refl 31220
law 31229
subst 31223 31219 31097 31228 31230
+ 12028 24301
+ 378 31224
= 31232 31233
+ 9675 8
+ 9675 1
+ 5 31236
= 31235 31237
all 31238
spec 34 2821 3651
spec 31239 8305 31240
spec 31234 2977 31241
subst 31218 31220 31098 31231 31242
refl 31214
law 31244
subst 31217 31213 31098 31243 31245
+ 12028 19649
+ 5013 31224
= 31247 31248
spec 31239 64 31240
spec 31249 31206 31250
subst 31212 31214 31099 31246 31251
* 807 1
+ 2977 31253
+ 2821 31254
+ 12028 31087
= 31256 31224
= 31087 1
+ 64 8305
+ 2977 31259
+ 5013 378
+ 13241 31261
= 31262 1
+ 2977 8305
+ 64 31264
+ 13241 378
+ 5013 31266
= 31267 19649
spec 27049 8305 27050
refl 31265
law 31270
subst 31268 31264 31206 31269 31271
spec 30553 8305 30554
subst 31263 31265 31207 31272 31273
= 31087 26252
= 31086 1
* 31104 1
* 31106 5
= 31278 1
+ 59 8431
+ 69 7940
= 31281 1
+ 64 8431
+ 5013 7940
= 31284 19649
refl 31283
law 31286
subst 31285 8431 8305 8435 31287
= 31281 20056
refl 31280
law 31290
subst 31289 59 64 19659 31291
subst 31282 31283 31259 31288 31292
spec 31186 1 31187
subst 31279 31280 31259 31293 31294
= 31086 64
refl 31253
law 31297
subst 31296 807 31104 31199 31298
subst 31276 31277 31259 31295 31299
refl 31254
law 31301
subst 31275 31253 31259 31300 31302
subst 31258 31260 31207 31274 31303
refl 31255
law 31305
subst 31257 31254 31207 31304 31306
+ 1 31087
= 31088 31308
+ 19404 31254
refl 31310
law 31311
subst 31309 19404 2821 19409 31312
subst 31096 31255 31208 31307 31313
subst 31096 31208 31099 31252 31314
subst 31096 31099 31100 31205 31315
subst 31090 113 17 31095 31316
subst 31080 807 127 31085 31317
mp 31076 31077 31318
intro 31319
mp 31073 3651 31320
intro 31321
gen 31322
mp 116 3651 31323
intro 31324
dne 31325
mp 31068 3651 31326
intro 31327
gen 31328
mp 131 3651 31329
intro 31330
dne 31331
intro 31332
intro 31333
gen 31334
gen 31335
gen 31336
gen 31337
mp 158 31063 31338
intro 31339
+ 1220 1
= 31341 133
imp 31342 89
all 31343
imp 31344 89
+ 16158 1
= 31346 1220
imp 31347 89
all 31348
imp 31349 89
+ 1220 8
= 31351 133
spec 31348 8 3651
+ 16158 18
= 31354 6715
+ 6648 1
= 31354 31356
= 31354 1
+ 112 240
+ 5 31359
+ 1 31360
+ 807 113
+ 6648 8458
= 1 31363
= 31363 1
+ 31104 6715
+ 31106 30453
= 31367 1
+ 1 31359
+ 5 31369
spec 32 31359 24652
+ 240 6715
+ 5 31372
+ 377 30453
+ 17 31374
= 31375 25
= 31374 1
+ 1 1220
+ 5 16158
= 31379 8
spec 8327 112 8328
refl 31378
law 31382
subst 31380 1220 31359 31381 31383
spec 18029 1 18030
spec 6089 112 31385
subst 31377 31378 31369 31384 31386
refl 31373
law 31388
subst 31376 31372 31369 31387 31389
+ 31106 1
+ 17 1073
= 31391 31392
spec 24329 240 24330
spec 31393 6715 31394
subst 31368 31373 31370 31390 31395
subst 31368 31370 31361 31371 31396
+ 31104 113
+ 31106 8458
= 31399 31391
refl 31398
law 31401
subst 31400 113 6715 30530 31402
+ 1 8458
= 31363 31404
refl 31362
law 31406
subst 31405 807 31104 31199 31407
subst 31365 31398 31366 31403 31408
subst 31365 31366 31361 31397 31409
subst 31364 31362 31361 31410 31407
+ 31359 13
+ 127 377
+ 31413 24379
= 31414 1
+ 1 31104
+ 112 31416
+ 5 31106
+ 127 31418
= 31419 1
+ 112 31104
+ 1 31421
+ 127 31106
+ 5 31423
= 31424 8
+ 127 25
= 31426 31015
spec 6708 5 6709
spec 31427 240 31428
refl 31422
law 31430
subst 31425 31421 31360 31429 31431
spec 24795 31104 24796
subst 31420 31422 31361 31432 31433
+ 240 13
+ 112 31435
+ 377 24379
+ 127 31437
= 31438 128
= 31437 1
+ 1 807
+ 5 6648
= 31442 8
refl 31441
law 31444
subst 31443 807 31104 31199 31445
spec 6089 5 31385
subst 31440 31441 31416 31446 31447
refl 31436
law 31449
subst 31439 31435 31416 31448 31450
+ 31413 1
+ 127 1073
= 31452 31453
+ 807 1
= 31455 6705
all 31456
spec 23 112 3651
spec 31457 240 31458
spec 31454 13 31459
subst 31415 31436 31417 31451 31460
subst 31415 31417 31361 31434 31461
+ 31359 8
+ 31413 18
= 31464 31452
refl 31463
law 31466
subst 31465 8 13 24594 31467
+ 1 18
= 31354 31469
refl 31351
law 31471
subst 31470 1220 31359 31381 31472
subst 31358 31463 31412 31468 31473
subst 31358 31412 31361 31462 31474
subst 31358 31361 31362 31411 31475
subst 31357 113 17 31095 31476
subst 31355 807 127 31085 31477
mp 31352 31353 31478
intro 31479
mp 31350 3651 31480
intro 31481
gen 31482
mp 116 3651 31483
intro 31484
dne 31485
mp 31345 3651 31486
intro 31487
gen 31488
mp 131 3651 31489
intro 31490
dne 31491
intro 31492
intro 31493
gen 31494
gen 31495
gen 31496
gen 31497
mp 145 31340 31498
intro 31499
= 18355 17
spec 2650 8 3651
+ 240 18
= 31503 1
= 31503 13
= 1 12950
subst 31506 8458 112 3651 22785
subst 7353 112 8458 31507 7786
+ 1 30453
+ 12950 5
= 1 31510
= 31510 1
+ 22953 5
= 31513 1
+ 5 5691
spec 32 127 24652
+ 17 807
= 31517 25
spec 6078 1 6079
refl 24794
law 31520
subst 31518 128 5691 31519 31521
+ 22953 1
+ 17 2509
= 31523 31524
spec 24329 127 24330
spec 31525 1 31526
subst 31514 24794 31515 31522 31527
subst 31514 31515 31509 31516 31528
= 31510 13
spec 6078 5 6079
refl 18354
law 31532
subst 31530 8458 30453 31531 31533
subst 31512 31037 31509 31529 31534
subst 31511 18354 31509 31535 31533
+ 127 13
+ 240 24379
= 31538 1
+ 5 12950
= 31540 8
refl 31404
law 31542
subst 31541 8458 30453 31531 31543
spec 6090 1 6091
spec 6707 5 31545
subst 31539 31404 31509 31544 31546
= 31503 2509
refl 18355
law 31549
subst 31548 8 13 24594 31550
subst 31504 31537 31509 31547 31551
subst 31504 31509 18354 31536 31552
subst 31505 8458 112 31508 31553
subst 31504 113 17 31095 31554
mp 31501 31502 31555
intro 31556
mp 2652 3651 31557
intro 31558
gen 31559
mp 116 3651 31560
intro 31561
dne 31562
mp 14266 3651 31563
intro 31564
gen 31565
mp 116 3651 31566
intro 31567
dne 31568
intro 31569
intro 31570
gen 31571
gen 31572
gen 31573
mp 126 31500 31574
intro 31575
spec 106 0 3651
= 6721 1
subst 31578 5 1 3651 17526
mp 29612 31577 31579
intro 31580
intro 31581
gen 31582
gen 31583
mp 111 31576 31584
intro 31585
= 4986 193
spec 100 51 3651
= 1 6
subst 31589 193 476 5058 30833
subst 5041 476 193 31590 5032
mp 31587 31588 31591
intro 31592
gen 31593
mp 103 31586 31594
intro 31595
spec 95 1 3651
spec 3 1 3651
mp 3 31597 31598
intro 31599
gen 31600
mp 98 31596 31601
intro 31602
= 5042 1
spec 90 0 3651
mp 31604 31605 5048
intro 31606
gen 31607
mp 93 31603 31608
intro 31609
* 69 193
* 17 221
= 31611 31612
imp 84 31613
all 31614
* 5 6762
= 1852 31616
ind 84
* 69 0
= 31619 1
* 5 0
* 17 0
= 31622 70
= 1 31621
refl 6762
law 31625
subst 31624 6762 0 6764 31626
refl 31621
law 31628
subst 31623 0 6762 31627 31629
= 1 31622
mul0 5
law 31632
subst 31631 31621 0 31633 31629
subst 9555 31621 31616 31630 31634
mul0 59
law 31636
subst 31620 0 31616 31635 31637
mp 31617 31618 31638
* 704 6
= 31640 1
+ 82 69
* 704 5
+ 31643 704
= 31644 1
+ 83 69
+ 27419 704
= 31647 1
+ 59 5
* 17 31649
+ 69 17
* 112 31651
= 31652 648
= 1 30428
mulS 5 1
law 31655
refl 221
law 31657
subst 31654 221 31649 31656 31658
refl 31650
law 31660
subst 31653 31649 221 31659 31661
= 1 31652
+ 69 1
* 112 31664
+ 27419 648
= 31665 31666
spec 7863 59 7864
spec 31667 5 31668
subst 31663 31650 31646 31669 31661
subst 31648 31650 31612 31662 31670
= 31644 26588
refl 31642
law 31673
subst 31672 82 83 3651 31674
subst 31645 31646 31612 31671 31675
mulS 69 1
law 31677
subst 31641 31642 31612 31676 31678
intro 31679
gen 31680
mp 31615 31639 31681
gen 31682
gen 31683
mp 87 31610 31684
intro 31685
* 2235 5
= 31687 1
* 1 18
* 5 2235
= 31690 1
+ 4990 64
+ 2977 5013
= 31693 1
+ 70 64
+ 148 5013
+ 148 1
= 31696 31697
spec 66 1 3651
spec 65 5 31699
refl 31695
law 31701
subst 31698 64 59 31700 31702
= 31693 5015
spec 65 17 31699
refl 31692
law 31706
subst 31704 4990 70 31705 31707
subst 31694 31695 77 31703 31708
* 5 113
+ 2977 59
= 31710 31711
spec 73 17 8321
spec 31712 5 31713
subst 31691 31692 77 31709 31714
* 1 2235
= 3546 31716
spec 66 18 3651
spec 31717 1 31718
subst 31688 31689 77 31715 31719
gen 31720
gen 31721
gen 31722
mp 81 31686 31723
intro 31724
* 17 30631
+ 69 220
= 31726 31727
imp 72 31728
all 31729
* 5 5042
+ 59 31621
= 31731 31732
ind 72
* 17 5044
= 31735 1
= 69 1
+ 59 0
+ 69 0
= 31739 31664
refl 31738
law 31741
subst 31740 0 31621 31634 31742
= 1 31739
add0 59
law 31745
subst 31744 31738 59 31746 31742
subst 31737 31738 31732 31743 31747
= 31735 70
refl 31731
law 31750
subst 31749 5042 1 5048 31751
subst 31736 59 31732 31748 31752
mp 31733 31734 31753
* 112 30646
= 31755 1
* 17 9
* 112 30644
= 31758 1
+ 68 17
* 112 18
+ 31761 112
= 31762 1
+ 71 17
+ 704 148
+ 31765 112
= 31766 1
+ 70 17
+ 69 31768
+ 148 112
+ 704 31770
+ 704 1
= 31771 31772
mulS 17 1
law 31774
subst 30348 220 31768 31775 30350
refl 31769
law 31777
subst 31773 31768 220 31776 31778
+ 31765 1
+ 704 31697
= 31780 31781
+ 14908 5
+ 31783 1
+ 14908 8
= 31784 31785
all 31786
spec 23 69 3651
spec 31787 70 31788
spec 31782 17 31789
subst 31767 31769 31727 31779 31790
= 31762 6715
refl 31760
law 31793
subst 31792 68 71 3651 31794
subst 31763 31764 31727 31791 31795
mulS 17 8
law 31797
subst 31759 31760 31727 31796 31798
= 31755 648
refl 31726
law 31801
subst 31800 30631 9 30649 31802
subst 31756 31757 31727 31799 31803
intro 31804
gen 31805
mp 31730 31754 31806
gen 31807
gen 31808
mp 75 31725 31809
intro 31810
= 221 5059
imp 65 31812
all 31813
= 6762 48
ind 65
= 31621 1
* 0 5
= 1 31818
refl 48
law 31820
subst 31819 48 0 6274 31821
subst 31817 0 48 31822 6764
mp 31815 31816 31823
= 30428 1
= 31651 1
= 1 4998
spec 62 1 3651
spec 61 5 31828
subst 31827 5059 5000 31829 5061
= 31651 42
refl 31649
law 31832
subst 31831 59 64 3651 31833
subst 31826 5000 5059 31830 31834
subst 31825 31649 5059 31835 31656
intro 31836
gen 31837
mp 31814 31824 31838
gen 31839
mp 67 31811 31840
intro 31841
* 6 193
+ 221 193
= 31843 31844
imp 61 31845
all 31846
+ 6762 0
= 29292 31848
ind 61
= 29296 1
+ 31621 0
= 1 31852
add0 6762
law 31854
refl 31848
law 31856
subst 31853 31848 6762 31855 31857
subst 9555 6762 31848 31858 31627
subst 31851 0 31848 31859 29300
mp 31849 31850 31860
* 168 6
= 31862 1
+ 444 168
= 31864 1
+ 60 6
+ 69 5
+ 31867 168
= 31868 1
+ 60 5
s 31870
+ 31867 17
s 31872
= 31873 1
+ 31649 1
s 31875
+ 31651 5
s 31877
= 31878 1
+ 31649 193
+ 31651 6
= 31881 30857
refl 31880
law 31883
subst 31882 31649 221 31659 31884
= 1 31881
addS 31649 1
law 31887
subst 31886 31880 31876 31888 31884
subst 31879 31880 31844 31885 31889
= 31873 193
+ 31867 1
+ 31664 5
= 31892 31893
+ 790 1
+ 31772 5
= 31895 31896
all 31897
spec 29 59 3651
spec 31898 1 31899
spec 31894 5 31900
refl 31871
law 31902
subst 31891 31870 31875 31901 31903
subst 31874 31876 31844 31890 31904
addS 60 5
law 31906
subst 31869 31871 31844 31905 31907
= 31864 30861
subst 31909 58 60 3651 29413
subst 31865 31866 31844 31908 31910
mulS 6 1
law 31912
subst 31863 29411 31844 31911 31913
intro 31914
gen 31915
mp 31847 31861 31916
gen 31917
mp 63 31842 31918
intro 31919
* 51 193
= 31921 193
imp 56 31922
all 31923
* 51 0
= 31925 0
ind 56
mul0 51
law 31928
mp 31926 31927 31929
* 51 6
= 31931 1
+ 55 51
+ 358 51
= 31934 1
+ 55 0
s 31936
+ 358 0
s 31938
= 31939 1
s 55
= 359 193
refl 31941
law 31943
subst 31942 55 1 3651 31944
= 31939 193
add0 55
law 31947
refl 31937
law 31949
subst 31946 31936 55 31948 31950
subst 31940 31941 193 31945 31951
addS 55 0
law 31953
subst 31935 31937 193 31952 31954
mulS 51 1
law 31956
subst 31932 31933 193 31955 31957
intro 31958
gen 31959
mp 31924 31930 31960
mp 57 31920 31961
intro 31962
= 7875 1
+ 6762 1
+ 31621 5
= 31966 1
= 31966 13
refl 31965
law 31969
subst 31968 6762 0 6764 31970
subst 31967 2 1 31598 31971
mulS 1 0
law 31973
subst 31964 31965 1 31972 31974
gen 31975
mp 54 31963 31976
intro 31977
* 0 193
= 31979 0
imp 49 31980
all 31981
* 0 0
= 31983 0
ind 49
mul0 0
law 31986
mp 31984 31985 31987
* 0 6
= 31989 1
+ 48 0
+ 31818 0
= 31992 1
add0 48
law 31994
subst 31993 48 0 3651 31995
mulS 0 1
law 31997
subst 31990 31991 0 31996 31998
intro 31999
gen 32000
mp 31982 31988 32001
mp 50 31978 32002
intro 32003
= 113 25
imp 32005 12402
= 128 8
imp 32007 30361
all 32008
spec 40 17 3651
spec 32009 5 32010
spec 32006 1 32011
= 30911 1
spec 14 5 5031
subst 32013 13 8 32014 3651
subst 7138 42 8 32015 30947
mp 36 32012 32016
intro 32017
gen 32018
gen 32019
gen 32020
mp 47 32004 32021
intro 32022
+ 17 193
= 32024 30631
imp 32025 37
imp 38 32026
all 32027
= 5044 5042
imp 32029 104
ind 38
subst 31578 5042 1 5048 3651
subst 3649 5044 1 32032 30873
intro 32033
mp 32030 32031 32034
= 30906 9
inj 25 8
law 32037
+ 112 6
= 32039 1
subst 32040 30631 9 30649 3651
= 1 32039
addS 17 1
law 32043
refl 32024
law 32045
subst 32042 32024 30906 32044 32046
subst 30909 32024 9 32041 32047
mp 32036 32038 32048
mp 36 3651 32049
intro 32050
intro 32051
gen 32052
mp 32028 32035 32053
gen 32054
gen 32055
mp 41 32023 32056
intro 32057
+ 112 18
= 32059 1
+ 2235 5
= 32061 1
+ 24379 1
+ 6690 1
= 32064 25045
spec 24329 17 24330
spec 32065 1 32066
= 32061 13
spec 6716 5 6717
refl 19
law 32070
subst 32068 18 24379 32069 32071
subst 32062 32063 31 32067 32072
= 1 32061
= 15506 25044
spec 18357 5 18358
spec 32075 1 32076
subst 32074 19 20 32077 32071
subst 32060 19 31 32073 32078
gen 32079
gen 32080
gen 32081
mp 35 32058 32082
intro 32083
+ 17 13
+ 135 17
= 1 32086
spec 18357 1 18358
spec 24328 5 32088
refl 26
law 32090
subst 32087 26 32085 32089 32091
= 32059 113
refl 20
law 32094
subst 32093 8 13 24594 32095
subst 32060 32085 26 32092 32096
subst 32062 20 26 32097 32077
gen 32098
gen 32099
gen 32100
mp 30 32084 32101
intro 32102
+ 18 193
+ 17 30631
= 32104 32105
imp 21 32106
all 32107
+ 8 0
+ 5 5042
= 32109 32110
ind 21
+ 18 0
= 32113 1
= 1 5044
refl 5042
law 32116
subst 32115 5042 1 5048 32117
subst 15442 1 5042 32118 17182
add0 8
law 32120
subst 32114 8 32110 32119 32121
mp 32111 32112 32122
+ 2235 6
= 32124 1
s 19
s 32061
= 32127 1
s 20
s 32059
= 32130 1
+ 17 9
+ 112 30644
= 32133 113
refl 32132
law 32135
subst 32134 9 30631 30652 32136
= 1 32133
addS 17 8
law 32139
subst 32138 32132 32129 32140 32136
subst 32131 32132 32105 32137 32141
= 32127 193
refl 32126
law 32144
subst 32143 19 20 3651 32145
subst 32128 32129 32105 32142 32146
addS 18 1
law 32148
subst 32125 32126 32105 32147 32149
intro 32150
gen 32151
mp 32108 32123 32152
gen 32153
gen 32154
mp 24 32103 32155
intro 32156
= 30631 26769
imp 14 32158
all 32159
= 5042 2
ind 14
= 1 20929
refl 2
law 32164
subst 32163 2 1 31598 32165
subst 29612 1 2 32166 5048
mp 32161 32162 32167
s 13
= 1 26772
spec 11 1 3651
spec 10 5 32171
subst 32170 26769 32169 32172 26817
= 30644 193
refl 9
law 32175
subst 32174 8 13 3651 32176
subst 30645 32169 26769 32173 32177
subst 30869 9 26769 32178 30649
intro 32179
gen 32180
mp 32160 32168 32181
gen 32182
mp 16 32157 32183
intro 32184
+ 6 193
s 30631
= 32186 32187
imp 10 32188
all 32189
+ 193 0
= 32191 5043
ind 10
+ 6 0
= 32194 1
subst 30811 1 5042 32118 30833
add0 193
law 32197
subst 32195 193 5043 32196 32198
mp 32192 32193 32199
+ 168 6
= 32201 1
s 7
s 26775
= 32204 1
s 9
s 30644
= 32207 193
refl 32206
law 32209
subst 32208 9 30631 30652 32210
= 32204 193
refl 32203
law 32213
subst 32212 7 9 3651 32214
subst 32205 32206 32187 32211 32215
addS 6 1
law 32217
subst 32202 32203 32187 32216 32218
intro 32219
gen 32220
mp 32190 32200 32221
gen 32222
mp 12 32185 32223
intro 32224
+ 0 193
= 32226 193
imp 3 32227
all 32228
+ 0 0
= 32230 0
ind 3
mp 32231 32232 17243
+ 0 6
= 32234 1
s 2
s 20929
= 32237 193
refl 32236
law 32239
subst 32238 2 1 3651 32240
addS 0 1
law 32242
subst 32235 32236 193 32241 32243
intro 32244
gen 32245
mp 32229 32233 32246
mp 4 32225 32247"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
