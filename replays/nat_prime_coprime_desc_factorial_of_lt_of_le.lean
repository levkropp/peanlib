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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
s 27
+ 28 3
= 29 5
imp 30 7
all 31
imp 32 7
+ 11 3
= 34 27
imp 35 7
all 36
imp 37 7
* 1 11
s 39
= 4 40
imp 41 7
all 42
imp 43 7
* 3 40
+ 45 1
= 27 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 44 51
imp 52 7
v n8
= 29 54
imp 55 7
all 56
imp 57 7
s 11
+ 59 3
* 28 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 11
= 13 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
* 28 11
s 76
+ 77 3
s 28
* 79 5
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 13 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 75 94
imp 58 95
all 96
all 97
s 13
+ 99 3
v n6
s 101
* 102 11
s 103
= 100 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 13
= 27 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 117 7
imp 98 118
imp 119 7
imp 120 7
imp 53 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
all 127
imp 128 7
v n5
s 130
+ 131 3
= 132 13
imp 133 7
all 134
imp 135 7
= 3 0
imp 136 137
+ 13 3
= 139 130
imp 140 7
all 141
imp 142 7
v n7
+ 144 5
= 145 54
v n13
= 29 147
imp 148 7
all 149
imp 150 7
imp 151 95
all 152
all 153
v n11
s 155
* 156 11
s 157
= 132 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 130
= 27 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 171 7
imp 154 172
imp 173 7
imp 174 7
imp 53 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 180 7
all 181
imp 182 7
v n12
= 29 184
imp 185 7
all 186
imp 187 7
imp 188 95
all 189
all 190
v n10
s 192
* 193 11
s 194
= 100 195
imp 196 7
all 197
imp 198 7
* 3 195
+ 200 13
= 27 201
imp 202 7
all 203
imp 204 7
imp 205 7
imp 199 206
imp 207 7
imp 208 7
imp 191 209
imp 210 7
imp 211 7
imp 53 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
s 5
+ 221 3
= 222 104
imp 223 7
all 224
imp 225 7
+ 109 5
= 27 227
imp 228 7
all 229
imp 230 7
imp 231 7
imp 226 232
imp 233 7
imp 234 7
imp 98 235
imp 236 7
imp 237 7
imp 53 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
all 244
imp 245 7
* 12 13
= 247 27
imp 248 7
imp 246 249
imp 250 7
imp 251 7
imp 220 252
imp 253 7
imp 254 7
imp 183 255
imp 256 7
imp 257 7
imp 146 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 7
all 270
imp 271 7
imp 143 272
imp 273 7
imp 138 274
imp 275 7
= 27 12
imp 277 7
imp 276 278
imp 279 7
imp 280 7
imp 129 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 12 130
imp 290 7
all 291
imp 292 7
= 12 27
imp 294 7
all 295
imp 296 7
imp 297 18
imp 293 298
all 299
imp 289 300
all 301
imp 38 302
imp 33 303
imp 26 304
all 305
all 306
all 307"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
* 183 5
s 282
+ 283 1
s 183
* 285 127
s 286
= 284 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 282
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
imp 281 300
imp 266 301
all 302
all 303
imp 262 89
imp 304 305
imp 306 89
imp 307 89
imp 262 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
+ 51 1
= 317 6
imp 318 89
all 319
imp 320 89
all 321
= 317 17
imp 323 89
all 324
imp 325 89
= 317 5
imp 327 89
all 328
imp 329 89
= 317 69
imp 331 89
all 332
imp 333 89
imp 330 334
imp 326 335
all 336
all 337
* 127 1
= 339 17
imp 340 89
all 341
imp 342 89
= 339 69
imp 344 89
all 345
imp 346 89
imp 343 347
all 348
all 349
all 350
imp 188 123
all 352
all 353
= 25 69
imp 355 89
all 356
imp 357 89
imp 330 358
all 359
all 360
= 8 127
imp 362 89
all 363
imp 364 89
= 59 17
imp 366 89
all 367
imp 368 89
imp 365 369
imp 330 370
all 371
imp 136 89
imp 372 373
imp 374 89
imp 375 89
imp 330 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
s 127
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 17
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
* 268 1
+ 403 5
= 404 142
imp 405 89
all 406
imp 407 89
imp 408 89
imp 272 409
imp 410 89
imp 411 281
all 412
all 413
all 414
all 415
imp 281 89
all 417
imp 418 89
all 419
all 420
all 421
imp 330 212
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 330 431
all 432
* 127 17
* 434 59
* 163 70
= 435 436
all 437
all 438
all 439
all 440
= 317 142
imp 442 89
all 443
imp 444 89
= 8 142
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 330 455
all 456
= 25 127
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 183 450
s 466
* 467 5
* 384 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 127
imp 499 89
all 500
imp 501 89
imp 219 502
imp 330 503
all 504
= 7 127
imp 506 89
all 507
imp 508 89
* 6 142
s 510
* 511 1
* 384 142
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 326 526
all 527
all 528
s 389
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 384
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 184 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 317 127
imp 576 89
all 577
imp 578 89
= 59 142
imp 580 89
all 581
imp 582 89
imp 365 583
imp 330 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 184 450
imp 594 89
all 595
imp 596 89
v n6
* 183 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 127 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 365 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 281 449
all 639
all 640
all 641
all 642
imp 215 465
all 644
all 645
s 142
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 384
imp 669 89
all 670
imp 671 89
+ 389 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 390 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 388 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 281 411
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 372 744
imp 330 745
all 746
all 747
all 748
all 749
+ 384 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 598
imp 766 89
all 767
imp 768 89
* 183 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 281
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 301
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 262 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 301
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 262 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
= 0 0
imp 201 905
+ 142 127
= 907 450
v n10
= 184 909
imp 910 89
all 911
imp 912 89
imp 913 301
all 914
all 915
+ 649 1
s 776
* 918 5
s 919
= 917 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 450
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 933 89
imp 916 934
imp 935 89
imp 936 89
imp 262 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
= 184 809
imp 946 89
all 947
imp 948 89
imp 949 301
all 950
all 951
s 605
* 953 5
s 954
= 648 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 142
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 89
imp 952 969
imp 970 89
imp 971 89
imp 262 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
= 184 776
imp 981 89
all 982
imp 983 89
imp 984 301
all 985
all 986
* 859 5
s 988
= 751 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 127
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 262 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 59 0
= 1015 17
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
imp 980 1020
imp 1021 89
imp 1022 89
imp 945 1023
imp 1024 89
imp 1025 89
imp 908 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 219 1040
imp 1041 89
imp 906 1042
imp 1043 89
imp 201 1044
all 1045
all 1046
+ 450 127
= 1048 598
v n11
= 184 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 301
all 1055
all 1056
s 809
* 1058 5
s 1059
= 917 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 450
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1057 1074
imp 1075 89
imp 1076 89
imp 262 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
= 648 920
imp 1086 89
all 1087
imp 1088 89
+ 925 142
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 916 1098
imp 1099 89
imp 1100 89
imp 262 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 142
= 1110 17
+ 953 1
= 1112 598
imp 1113 89
all 1114
imp 1115 89
= 142 0
imp 1116 1117
+ 598 1
= 1119 605
imp 1120 89
all 1121
imp 1122 89
+ 809 127
= 1124 909
v n15
= 184 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 301
all 1131
all 1132
v n13
s 1134
* 1135 5
s 1136
= 917 1137
imp 1138 89
all 1139
imp 1140 89
* 1 1137
+ 1142 450
= 17 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1150 89
imp 1133 1151
imp 1152 89
imp 1153 89
imp 262 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
v n14
= 184 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 301
all 1168
all 1169
v n12
s 1171
* 1172 5
s 1173
= 648 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 142
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 262 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
* 59 776
= 1200 17
imp 1201 89
imp 1014 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
imp 1207 89
imp 1162 1208
imp 1209 89
imp 1210 89
imp 1125 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1123 1225
imp 1226 89
imp 1118 1227
imp 1228 89
imp 1111 1229
imp 1014 1230
imp 1109 1231
imp 1085 1232
imp 1049 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 7 0
imp 1242 89
all 1243
imp 1244 89
= 51 0
imp 1245 1246
+ 0 127
= 1248 142
= 917 955
imp 1250 89
all 1251
imp 1252 89
+ 960 450
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
imp 1261 89
imp 952 1262
imp 1263 89
imp 1264 89
imp 262 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
= 648 249
imp 1274 89
all 1275
imp 1276 89
+ 254 142
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 1285 89
imp 304 1286
imp 1287 89
imp 1288 89
imp 262 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
* 59 51
= 1298 17
imp 1299 89
imp 1014 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 1305 89
imp 1273 1306
imp 1307 89
imp 1308 89
imp 1249 1309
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
imp 1320 89
all 1321
imp 1322 89
imp 112 1323
imp 1324 89
imp 1247 1325
imp 1326 89
all 1327
imp 201 89
imp 1329 219
all 1330
all 1331
= 751 249
imp 1333 89
all 1334
imp 1335 89
+ 254 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 304 1345
imp 1346 89
imp 1347 89
imp 262 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1 51
imp 1356 1357
all 1358
= 751 872
imp 1360 89
all 1361
imp 1362 89
+ 877 127
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 866 1372
imp 1373 89
imp 1374 89
imp 262 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 184 605
imp 1384 89
all 1385
imp 1386 89
imp 1387 301
all 1388
all 1389
* 649 5
s 1391
= 751 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1390 1406
imp 1407 89
imp 1408 89
imp 262 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 183 1
= 5 1418
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1383 1425
all 1426
all 1427
= 648 1392
imp 1429 89
all 1430
imp 1431 89
+ 1397 142
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1390 1441
imp 1442 89
imp 1443 89
imp 262 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1417 119
imp 1452 1453
all 1454
all 1455
all 1456
imp 1014 1111
imp 1109 1458
imp 1085 1459
imp 1049 1460
imp 1229 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
+ 384 17
= 1470 142
= 917 142
imp 1472 89
all 1473
imp 1474 89
= 5 0
imp 1475 1476
= 143 450
imp 1478 89
all 1479
imp 1480 89
+ 605 127
= 1482 776
= 184 1134
imp 1484 89
all 1485
imp 1486 89
imp 1487 301
all 1488
all 1489
s 1050
* 1491 5
s 1492
= 917 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 450
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1490 1507
imp 1508 89
imp 1509 89
imp 262 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
= 184 1171
imp 1519 89
all 1520
imp 1521 89
imp 1522 301
all 1523
all 1524
s 909
* 1526 5
s 1527
= 648 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 142
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1525 1542
imp 1543 89
imp 1544 89
imp 262 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
* 59 450
= 1554 17
imp 1555 89
imp 1014 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 1561 89
imp 1518 1562
imp 1563 89
imp 1564 89
imp 1483 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1481 1579
imp 1580 89
imp 1477 1581
imp 1582 89
= 917 647
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
= 648 450
imp 1589 89
all 1590
imp 1591 89
+ 953 127
= 1593 776
= 184 1172
imp 1595 89
all 1596
imp 1597 89
imp 1598 301
all 1599
all 1600
s 1526
* 1602 5
s 1603
= 648 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 142
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
imp 1617 89
imp 1601 1618
imp 1619 89
imp 1620 89
imp 262 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1111 89
imp 1014 1630
imp 1631 89
imp 1632 89
imp 1629 1633
imp 1634 89
imp 1635 89
imp 1518 1636
imp 1637 89
imp 1638 89
imp 1594 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1592 1653
imp 1654 89
imp 1588 1655
imp 1656 89
s 649
+ 1658 1
= 1659 647
imp 1660 89
all 1661
imp 1662 89
imp 1663 231
= 1593 918
= 184 1135
imp 1666 89
all 1667
imp 1668 89
imp 1669 301
all 1670
all 1671
s 1491
* 1673 5
s 1674
= 917 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 450
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 1691 89
imp 262 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
+ 450 142
* 59 1701
= 1702 17
imp 1703 89
imp 1014 1704
imp 1705 89
imp 1706 89
imp 1629 1707
imp 1708 89
imp 1709 89
imp 1700 1710
imp 1711 89
imp 1712 89
imp 1665 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 653 1727
imp 1728 89
imp 1664 1729
imp 1730 89
imp 1657 1731
imp 1583 1732
imp 1471 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 858 330
all 1740
all 1741
= 751 17
imp 1743 89
all 1744
imp 1745 89
imp 1746 206
imp 1109 1633
imp 1748 89
imp 1749 89
imp 1085 1750
imp 1751 89
imp 1752 89
imp 1049 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 461 1767
imp 1768 89
imp 1747 1769
imp 1770 89
imp 1771 206
imp 1746 1772
all 1773
all 1774
all 1775
= 648 127
imp 1777 89
all 1778
imp 1779 89
imp 1780 1476
= 128 142
imp 1782 89
all 1783
imp 1784 89
+ 598 127
= 1786 605
= 917 1528
imp 1788 89
all 1789
imp 1790 89
+ 1533 450
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1525 1800
imp 1801 89
imp 1802 89
imp 262 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 648 1060
imp 1812 89
all 1813
imp 1814 89
+ 1065 142
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1057 1824
imp 1825 89
imp 1826 89
imp 262 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 1559
imp 1836 89
imp 1837 89
imp 1811 1838
imp 1839 89
imp 1840 89
imp 1787 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1785 1855
imp 1856 89
imp 1781 1857
imp 1858 89
imp 1780 206
imp 1835 1633
imp 1861 89
imp 1862 89
imp 1811 1863
imp 1864 89
imp 1865 89
imp 1787 1866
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
imp 1877 89
all 1878
imp 1879 89
imp 1785 1880
imp 1881 89
imp 1860 1882
imp 1883 89
imp 1884 119
imp 1859 1885
all 1886
all 1887
all 1888
all 1889
imp 195 1246
= 907 142
imp 980 1303
imp 1893 89
imp 1894 89
imp 1273 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 107 1912
imp 1913 89
imp 1891 1914
imp 1915 89
all 1916
= 648 384
imp 1918 89
all 1919
imp 1920 89
imp 1921 206
= 751 142
imp 1923 89
all 1924
imp 1925 89
+ 859 127
= 1927 605
= 184 1491
imp 1929 89
all 1930
imp 1931 89
imp 1932 301
all 1933
all 1934
s 1058
* 1936 5
s 1937
= 648 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 142
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1935 1952
imp 1953 89
imp 1954 89
imp 262 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1633
imp 1964 89
imp 1965 89
imp 1811 1966
imp 1967 89
imp 1968 89
imp 1928 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1926 1983
imp 1984 89
imp 1922 1985
imp 1986 89
+ 870 1
= 1988 384
imp 1989 89
all 1990
imp 1991 89
imp 1992 231
= 751 647
imp 1994 89
all 1995
imp 1996 89
= 1927 953
= 917 1604
imp 1999 89
all 2000
imp 2001 89
+ 1609 450
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1601 2011
imp 2012 89
imp 2013 89
imp 262 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1963 1707
imp 2023 89
imp 2024 89
imp 2022 2025
imp 2026 89
imp 2027 89
imp 1998 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1997 2042
imp 2043 89
imp 1993 2044
imp 2045 89
imp 1987 2046
imp 1859 2047
all 2048
all 2049
all 2050
all 2051
imp 1771 89
all 2053
imp 2054 89
all 2055
all 2056
imp 1116 206
imp 1199 1633
imp 2059 89
imp 2060 89
imp 1162 2061
imp 2062 89
imp 2063 89
imp 1125 2064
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
imp 1123 2078
imp 2079 89
imp 2058 2080
imp 2081 89
= 142 59
imp 2083 89
imp 2082 2084
imp 2085 89
imp 2086 89
imp 1109 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
= 648 989
imp 2096 89
all 2097
imp 2098 89
+ 994 142
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 987 2108
imp 2109 89
imp 2110 89
imp 262 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 1475 206
imp 1553 1633
imp 2121 89
imp 2122 89
imp 1518 2123
imp 2124 89
imp 2125 89
imp 1483 2126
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
imp 2137 89
all 2138
imp 2139 89
imp 1481 2140
imp 2141 89
imp 2120 2142
imp 2143 89
= 17 59
imp 2144 2145
imp 2119 2146
imp 2095 2147
all 2148
all 2149
all 2150
all 2151
all 2152
imp 369 1357
imp 502 2154
all 2155
imp 502 1357
imp 369 2157
all 2158
imp 2156 2159
all 2160
all 2161
= 70 5
imp 2163 89
all 2164
imp 2165 89
= 339 5
imp 2167 89
all 2168
imp 2169 89
imp 2166 2170
imp 343 2171
all 2172
all 2173
all 2174
imp 583 2154
all 2176
imp 2156 2177
imp 343 2178
all 2179
all 2180
all 2181
imp 231 89
all 2183
imp 2184 89
imp 2185 206
all 2186
imp 369 369
imp 102 2188
all 2189
imp 2190 89
imp 92 2191
imp 2192 89
imp 2193 89
imp 102 2194
imp 2195 89
all 2196
+ 69 1
= 2198 127
imp 2199 89
imp 509 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 330 2208
all 2209
all 2210
= 17 0
= 1 127
imp 2212 2213
+ 339 5
= 2215 142
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 509 2220
imp 2221 89
imp 579 2222
imp 2223 89
imp 2214 2224
imp 2225 89
imp 2202 2226
all 2227
all 2228
all 2229
all 2230
= 1 17
imp 1476 2232
+ 70 5
= 2234 127
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 465 2239
imp 2240 89
imp 326 2241
imp 2242 89
imp 2233 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
all 2248
all 2249
imp 502 369
imp 583 2251
all 2252
imp 2253 89
imp 369 2254
imp 2255 89
imp 2256 89
imp 502 2257
imp 2258 89
imp 583 369
imp 502 2260
all 2261
imp 2262 89
imp 502 2263
imp 2264 89
imp 2265 89
imp 369 2266
imp 2267 89
imp 2259 2268
all 2269
all 2270
all 2271
= 339 18
imp 2273 89
all 2274
imp 2275 89
imp 2276 2170
imp 343 2277
all 2278
all 2279
all 2280
imp 2276 343
imp 2170 2282
all 2283
all 2284
all 2285
+ 17 163
+ 0 339
= 2287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 2166
all 2296
all 2297
* 450 5
+ 142 2299
* 450 1
+ 127 2301
= 2300 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
+ 127 2299
+ 17 2301
= 2310 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
= 2300 2311
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2318 2325
imp 2309 2326
all 2327
all 2328
all 2329
all 2330
* 142 5
+ 127 2332
* 142 1
+ 17 2334
= 2333 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
+ 17 2332
+ 127 2334
= 2343 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2342 2351
all 2352
all 2353
all 2354
= 2334 127
imp 2356 89
all 2357
imp 2358 89
imp 2342 2318
imp 2359 2360
all 2361
all 2362
all 2363
all 2364
imp 2166 2295
all 2366
all 2367
imp 454 369
imp 583 2369
all 2370
imp 2371 89
imp 583 2372
imp 2373 89
imp 2374 89
imp 502 2375
imp 2376 89
imp 502 2369
all 2378
imp 2379 89
imp 583 2380
imp 2381 89
imp 2382 89
imp 369 2383
imp 2384 89
imp 2377 2385
imp 2309 2386
all 2387
all 2388
all 2389
all 2390
imp 2212 1476
= 7 142
imp 2393 89
all 2394
imp 2395 89
+ 434 1
= 2397 142
imp 2398 89
imp 2396 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 579 2404
imp 2405 89
imp 2392 2406
imp 2407 89
imp 2202 2408
all 2409
all 2410
all 2411
all 2412
imp 1476 206
imp 326 2205
imp 2415 89
imp 2414 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
all 2421
all 2422
= 751 450
imp 2424 89
all 2425
imp 2426 89
* 142 127
+ 2428 17
= 2429 450
imp 2430 89
imp 2427 2431
imp 2432 89
= 7 450
imp 2434 89
all 2435
imp 2436 89
+ 2332 1
= 2438 450
imp 2439 89
imp 2437 2440
imp 2441 89
= 127 5
= 17 1
imp 2444 89
imp 2443 2445
imp 2446 89
imp 2442 2447
imp 2433 2448
all 2449
all 2450
all 2451
all 2452
all 2453
all 2454
imp 2226 2202
imp 2408 2456
imp 579 2457
all 2458
all 2459
all 2460
all 2461
imp 2226 2199
imp 2408 2463
all 2464
all 2465
all 2466
all 2467
+ 142 339
= 2287 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2245 2476
all 2477
all 2478
all 2479
= 127 0
= 5 17
imp 2481 2482
= 184 142
imp 2484 89
all 2485
imp 2486 89
+ 2334 17
= 2488 127
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 445 2495
imp 2496 89
imp 2483 2497
imp 2498 89
imp 454 2260
all 2500
imp 2501 89
imp 502 2502
imp 2503 89
imp 2504 89
imp 583 2505
imp 2506 89
imp 2385 2507
imp 2499 2508
all 2509
all 2510
all 2511
all 2512
imp 2259 89
all 2514
imp 2515 89
imp 461 2516
all 2517
all 2518
all 2519
all 2516
all 2521
* 434 1
= 2523 163
imp 2524 89
all 2525
imp 2526 89
imp 2166 2527
all 2528
all 2529
all 2530
imp 2212 89
imp 2527 2166
imp 2532 2533
all 2534
all 2535
all 2536
= 339 450
imp 2538 89
all 2539
imp 2540 89
= 339 142
imp 2542 89
all 2543
imp 2544 89
= 59 598
imp 2546 89
all 2547
imp 2548 89
imp 454 583
imp 2549 2550
all 2551
imp 2552 89
imp 2545 2553
imp 2554 89
imp 2555 89
imp 2541 2556
imp 2557 89
* 17 450
= 59 2559
imp 2560 89
all 2561
imp 2562 89
* 17 142
= 59 2564
imp 2565 89
all 2566
imp 2567 89
* 17 127
= 59 2569
imp 2570 89
all 2571
imp 2572 89
imp 2568 2573
imp 2563 2574
imp 2558 2575
all 2576
all 2577
all 2578
all 2579
all 2580
imp 119 2166
all 2582
all 2583
= 55 17
imp 2585 89
all 2586
imp 2587 89
= 59 51
imp 2589 89
all 2590
imp 2591 89
imp 369 2592
imp 502 2593
all 2594
imp 2595 89
imp 97 2596
imp 2597 89
imp 2598 89
imp 2588 2599
imp 2600 89
imp 2156 2601
all 2602
all 2603
= 59 434
imp 2605 89
all 2606
imp 2607 89
imp 2608 502
imp 502 2608
imp 2610 89
imp 2609 2611
imp 2612 89
imp 2159 2613
all 2614
all 2615
all 2616
imp 583 1357
imp 369 2618
all 2619
imp 2608 369
imp 369 2608
imp 2622 89
imp 2621 2623
imp 2624 89
imp 2620 2625
all 2626
all 2627
all 2628
= 59 2428
imp 2630 89
all 2631
imp 2632 89
imp 2633 2154
all 2634
imp 2156 89
imp 2177 2636
imp 2637 89
imp 2635 2638
imp 2638 2635
imp 2640 89
imp 2639 2641
imp 2642 89
all 2643
all 2644
all 2645
imp 207 123
imp 2166 2647
all 2648
all 2649
= 48 5
imp 2651 89
all 2652
imp 2653 89
imp 2654 206
all 2655
imp 369 119
imp 2166 2657
all 2658
all 2659
imp 2592 1357
all 2661
= 247 5
imp 2663 89
all 2664
imp 2665 89
imp 1357 89
= 1 5
imp 2667 2668
imp 369 2669
all 2670
imp 2671 89
imp 2666 2672
imp 2673 89
imp 2592 89
imp 2674 2675
all 2676
imp 2170 132
imp 858 2678
all 2679
all 2680
imp 2674 2681
all 2682
= 247 17
imp 2684 89
all 2685
imp 2686 89
imp 2667 2232
imp 502 2688
all 2689
imp 2690 89
imp 2687 2691
imp 2692 89
imp 858 2177
all 2694
imp 465 2695
imp 2693 2696
all 2697
all 2698
imp 461 216
imp 132 206
imp 2701 89
imp 2700 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
all 2707
all 2708
= 247 127
imp 2710 89
all 2711
imp 2712 89
imp 2667 2213
imp 583 2714
all 2715
imp 2716 89
imp 2713 2717
imp 2718 89
imp 826 206
= 1786 450
imp 945 1863
imp 2722 89
imp 2723 89
imp 2721 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 132 2738
imp 2739 89
imp 2720 2740
imp 2741 89
imp 454 2154
all 2743
imp 2742 2744
all 2745
imp 123 2746
imp 509 2747
imp 2719 2748
all 2749
all 2750
all 2751
imp 1417 89
all 2753
hyp
spec 903 5 2755
imp 2549 2157
all 2757
imp 2144 89
all 2759
+ 859 1
= 2761 17
imp 2762 89
all 2763
imp 2764 89
imp 2765 206
= 25 598
imp 2767 89
all 2768
imp 2769 89
= 1048 809
= 917 1174
imp 2772 89
all 2773
imp 2774 89
+ 1179 450
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 2783 89
imp 1170 2784
imp 2785 89
imp 2786 89
imp 262 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 1750
imp 2796 89
imp 2797 89
imp 2771 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2770 2812
imp 2813 89
imp 2766 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
spec 2056 127 2755
spec 2819 17 2820
= 59 605
imp 2822 89
all 2823
imp 2824 89
imp 2825 2618
all 2826
= 59 776
imp 2828 89
all 2829
imp 2830 89
imp 2831 2154
all 2832
+ 918 1
= 2834 605
imp 2835 89
all 2836
imp 2837 89
imp 2838 206
+ 605 1
= 2840 776
imp 2841 89
all 2842
imp 2843 89
+ 909 127
= 2845 1050
v n16
= 184 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 301
all 2852
all 2853
s 1163
* 2855 5
s 2856
= 917 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 450
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
imp 2854 2871
imp 2872 89
imp 2873 89
imp 262 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
= 648 1137
imp 2883 89
all 2884
imp 2885 89
+ 1142 142
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 2894 89
imp 1133 2895
imp 2896 89
imp 2897 89
imp 262 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 1633
imp 2907 89
imp 2908 89
imp 2882 2909
imp 2910 89
imp 2911 89
imp 2846 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2844 2926
imp 2927 89
imp 2839 2928
imp 2929 89
= 450 59
imp 2931 89
imp 2930 2932
imp 2933 89
imp 2934 89
imp 1835 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
= 2761 450
imp 2944 89
all 2945
imp 2946 89
imp 2947 206
+ 450 1
= 2949 598
imp 2950 89
all 2951
imp 2952 89
+ 776 127
= 2954 809
= 648 1493
imp 2956 89
all 2957
imp 2958 89
+ 1498 142
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
imp 2967 89
imp 1490 2968
imp 2969 89
imp 2970 89
imp 262 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 1633
imp 2980 89
imp 2981 89
imp 2795 2982
imp 2983 89
imp 2984 89
imp 2955 2985
imp 2986 89
imp 2987 89
all 2988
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
imp 2953 2999
imp 3000 89
imp 2948 3001
imp 3002 89
= 127 70
imp 3003 3004
imp 1273 3005
imp 2943 3006
+ 1058 1
= 3008 776
imp 3009 89
all 3010
imp 3011 89
imp 3012 206
+ 776 1
= 3014 809
imp 3015 89
all 3016
imp 3017 89
+ 1050 127
= 3019 1171
v n17
= 184 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 301
all 3026
all 3027
s 1126
* 3029 5
s 3030
= 917 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 450
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 262 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 648 2857
imp 3057 89
all 3058
imp 3059 89
+ 2862 142
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 2854 3069
imp 3070 89
imp 3071 89
imp 262 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 1633
imp 3081 89
imp 3082 89
imp 3056 3083
imp 3084 89
imp 3085 89
imp 3020 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3018 3100
imp 3101 89
imp 3013 3102
imp 3103 89
= 598 59
imp 3105 89
imp 3104 3106
imp 3107 89
imp 3108 89
imp 1553 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 2082 2083
imp 1109 3118
imp 3117 3119
all 3120
+ 1526 1
= 3122 809
imp 3123 89
all 3124
imp 3125 89
imp 3126 206
+ 809 1
= 3128 909
imp 3129 89
all 3130
imp 3131 89
+ 1171 127
= 3133 1134
v n18
= 184 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 301
all 3140
all 3141
s 2847
* 3143 5
s 3144
= 917 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 450
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3142 3159
imp 3160 89
imp 3161 89
imp 262 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 648 3031
imp 3171 89
all 3172
imp 3173 89
+ 3036 142
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3028 3183
imp 3184 89
imp 3185 89
imp 262 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 1633
imp 3195 89
imp 3196 89
imp 3170 3197
imp 3198 89
imp 3199 89
imp 3134 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3132 3214
imp 3215 89
imp 3127 3216
imp 3217 89
imp 3218 2084
imp 3219 89
imp 3220 89
imp 2979 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 2930 2145
imp 1835 3230
imp 3229 3231
all 3232
all 3233
+ 1491 1
= 3235 598
imp 3236 89
all 3237
imp 3238 89
imp 3239 206
= 1119 1050
imp 3241 89
all 3242
imp 3243 89
= 1124 1163
v n19
= 184 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 301
all 3251
all 3252
s 3021
* 3254 5
s 3255
= 917 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 450
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 89
imp 3253 3270
imp 3271 89
imp 3272 89
imp 262 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 2061
imp 3282 89
imp 3283 89
imp 3245 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3244 3298
imp 3299 89
imp 3240 3300
imp 3301 89
imp 3302 2084
imp 3303 89
imp 3304 89
imp 1109 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 3008 142
imp 3314 89
all 3315
imp 3316 89
imp 3317 206
= 143 809
imp 3319 89
all 3320
imp 3321 89
= 1482 1171
imp 3056 2123
imp 3324 89
imp 3325 89
imp 3323 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3322 3340
imp 3341 89
imp 3318 3342
imp 3343 89
imp 3344 2145
imp 2119 3345
imp 3313 3346
all 3347
all 3348
all 3349
spec 2152 142 2755
spec 3350 127 3351
spec 3234 17 3352
spec 3121 5 3353
spec 3007 1 3354
mp 2095 3355 2755
mp 2119 3356 2755
mp 2144 3357 2755
refl 17
law 3359
subst 2213 17 59 3358 3360
imp 2825 1357
imp 2608 3362
all 3363
imp 2633 1357
imp 369 3365
all 3366
imp 2635 3367
spec 2161 59 2755
spec 3368 450 3369
imp 502 3362
all 3371
imp 369 3362
all 3373
imp 3374 89
imp 3372 3375
imp 3376 89
imp 3364 3377
imp 3377 3364
imp 3379 89
imp 3378 3380
* 450 127
= 59 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 2154
all 3387
imp 2744 2636
imp 3389 89
imp 3388 3390
imp 3390 3388
imp 3392 89
imp 3391 3393
imp 3394 89
all 3395
spec 2645 5 2755
spec 3396 1 3397
spec 2643 450 3398
mp 3379 2755 2755
intro 3400
intro 3401
mp 3381 3399 3402
intro 3403
dne 3404
imp 2825 2157
all 3406
imp 2831 1357
imp 369 3408
all 3409
imp 2833 3410
spec 2161 450 2755
spec 3411 5 3412
= 751 955
imp 3414 89
all 3415
imp 3416 89
+ 960 127
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 89
imp 952 3426
imp 3427 89
imp 3428 89
imp 262 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 2833
= 648 598
imp 3439 89
all 3440
imp 3441 89
= 247 598
imp 3443 89
all 3444
imp 3445 89
= 1 598
imp 2667 3447
imp 2825 3448
all 3449
imp 3450 89
imp 3446 3451
imp 3452 89
= 247 605
imp 3454 89
all 3455
imp 3456 89
= 1 605
imp 2667 3458
imp 2831 3459
all 3460
imp 3461 89
imp 3457 3462
imp 3463 89
= 7 605
imp 3465 89
all 3466
imp 3467 89
= 59 809
imp 3469 89
all 3470
imp 3471 89
imp 3472 2154
all 3473
imp 858 3474
all 3475
imp 3468 3476
imp 3464 3477
spec 2698 450 2755
spec 3478 127 3479
mp 3453 3480 2755
= 917 598
imp 3482 89
all 3483
imp 3484 89
= 917 859
imp 3486 89
all 3487
imp 3488 89
= 2761 5
imp 3490 89
all 3491
imp 3492 89
= 917 5
imp 3494 89
all 3495
imp 3496 89
imp 3493 3497
imp 3489 3498
imp 123 3493
imp 2765 3500
all 3501
spec 140 384 2755
spec 3502 647 3503
spec 3499 450 3504
= 2949 5
imp 3506 89
all 3507
imp 3508 89
= 917 6
imp 3510 89
all 3511
imp 3512 89
imp 3509 3513
spec 190 127 2755
spec 3514 142 3515
mp 1481 3516 2755
mp 653 3505 3517
mp 3485 3518 2755
mp 3442 3481 3519
spec 3438 5 3520
mp 2119 3521 2755
mp 3407 3413 3522
mp 3372 2755 3523
imp 2825 2154
all 3525
spec 3411 1 3412
imp 3003 2833
imp 769 206
= 1119 17
imp 3530 89
all 3531
imp 3532 89
= 1124 450
imp 945 2061
imp 3535 89
imp 3536 89
imp 3534 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3533 3551
imp 3552 89
imp 3529 3553
imp 3554 89
imp 3555 3474
all 3556
imp 3509 3557
imp 3468 3558
imp 3464 3559
= 247 776
imp 3561 89
all 3562
imp 3563 89
= 1 776
imp 2667 3565
imp 3472 3566
all 3567
imp 3568 89
imp 3564 3569
imp 3570 89
= 7 776
imp 3572 89
all 3573
imp 3574 89
= 59 909
imp 3576 89
all 3577
imp 3578 89
imp 3579 2154
all 3580
imp 2742 3581
all 3582
imp 123 3583
imp 3575 3584
imp 3571 3585
all 3586
spec 2751 450 2755
spec 3587 127 3588
spec 3560 142 3589
mp 3453 3590 2755
mp 3485 3591 2755
mp 1481 3592 2755
spec 3528 1 3593
mp 2144 3594 2755
mp 3526 3527 3595
mp 3374 3524 3596
intro 3597
mp 3377 3405 3598
mp 3364 3370 3599
subst 2833 59 17 3361 3600
mp 2827 2755 3601
intro 3602
gen 3603
mp 2760 2821 3604
intro 3605
dne 3606
mp 2758 2755 3607
intro 3608
gen 3609
mp 2754 2756 3610
intro 3611
dne 3612
intro 3613
gen 3614
intro 3615
intro 3616
intro 3617
gen 3618
gen 3619
gen 3620
intro 3621
imp 147 129
imp 1785 206
imp 3624 89
imp 3623 3625
imp 3626 89
imp 3627 89
all 3628
= 25 142
imp 3630 89
all 3631
imp 3632 89
imp 3633 362
= 143 17
imp 3635 89
all 3636
imp 3637 89
imp 3638 206
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
spec 2708 5 2755
spec 3645 17 3646
imp 1014 89
all 3648
spec 903 17 2755
= 751 920
imp 3651 89
all 3652
imp 3653 89
+ 925 127
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 916 3663
imp 3664 89
imp 3665 89
imp 262 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
spec 903 142 2755
imp 454 1357
imp 2831 3678
all 3679
imp 2549 1357
imp 3472 3681
all 3682
* 809 1
= 3684 598
imp 3685 89
all 3686
imp 3687 89
= 1112 605
imp 3689 89
all 3690
imp 3691 89
spec 196 598 2755
= 3128 605
imp 3694 89
all 3695
imp 3696 89
= 1112 809
imp 3698 89
all 3699
imp 3700 89
= 2834 909
imp 3702 89
all 3703
imp 3704 89
+ 909 1
= 3706 5
imp 3707 89
all 3708
imp 3709 89
= 2834 5
imp 3711 89
all 3712
imp 3713 89
imp 3710 3714
imp 3705 3715
= 3008 17
imp 3717 89
all 3718
imp 3719 89
= 3008 5
imp 3721 89
all 3722
imp 3723 89
imp 123 3724
imp 3720 3725
all 3726
spec 140 859 2755
spec 3727 776 3728
spec 3716 598 3729
mp 3701 3730 2755
= 3684 142
imp 3732 89
all 3733
imp 3734 89
= 2761 1060
imp 3736 89
all 3737
imp 3738 89
+ 1065 598
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 89
imp 1057 3748
imp 3749 89
imp 3750 89
imp 262 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
= 751 1528
imp 3760 89
all 3761
imp 3762 89
+ 1533 127
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 1525 3772
imp 3773 89
imp 3774 89
imp 262 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
* 909 1
= 3784 5
imp 3785 89
all 3786
imp 3787 89
= 3706 776
imp 3789 89
all 3790
imp 3791 89
imp 3788 3792
imp 3783 3793
* 1050 1
= 3795 5
imp 3796 89
all 3797
imp 3798 89
+ 1050 1
= 3800 17
imp 3801 89
all 3802
imp 3803 89
imp 3799 3804
imp 858 3805
all 3806
= 247 809
imp 3808 89
all 3809
imp 3810 89
= 1 809
imp 2667 3812
imp 3579 3813
all 3814
imp 3815 89
imp 3811 3816
imp 3817 89
spec 2682 776 2755
mp 3818 3819 2755
spec 3807 598 3820
spec 3794 127 3821
mp 3759 3822 2755
* 598 1
= 3824 142
imp 3825 89
all 3826
imp 3827 89
= 3784 605
imp 3829 89
all 3830
imp 3831 89
* 605 1
= 3833 5
imp 3834 89
all 3835
imp 3836 89
imp 3837 3788
imp 3832 3838
= 3795 17
imp 3840 89
all 3841
imp 3842 89
imp 2166 3799
imp 3843 3844
all 3845
spec 2174 776 2755
spec 3846 450 3847
spec 3839 127 3848
mp 3688 3849 2755
* 450 69
= 3851 127
spec 3826 69 2755
* 598 434
= 3854 1
* 69 450
+ 605 142
= 3857 598
= 1112 776
imp 3859 89
all 3860
imp 3861 89
= 450 0
imp 3862 3863
= 3014 605
imp 3865 89
all 3866
imp 3867 89
= 3019 909
* 59 809
= 3870 17
imp 3871 89
imp 1014 3872
imp 3873 89
imp 3874 89
imp 3080 3875
imp 3876 89
imp 3877 89
imp 1162 3878
imp 3879 89
imp 3880 89
imp 3869 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3868 3895
imp 3896 89
imp 3864 3897
imp 3898 89
= 2834 809
imp 3900 89
all 3901
imp 3902 89
= 598 0
imp 3903 3904
= 3128 776
imp 3906 89
all 3907
imp 3908 89
= 3133 1050
* 59 909
= 3911 17
imp 3912 89
imp 1014 3913
imp 3914 89
imp 3915 89
imp 3194 3916
imp 3917 89
imp 3918 89
imp 2882 3919
imp 3920 89
imp 3921 89
imp 3910 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3909 3936
imp 3937 89
imp 3905 3938
imp 3939 89
+ 776 450
= 3941 605
= 1112 1528
imp 3943 89
all 3944
imp 3945 89
+ 1533 605
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3946 3952
imp 3953 89
imp 3954 89
imp 1525 3955
imp 3956 89
imp 3957 89
imp 262 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
= 2761 1493
imp 3967 89
all 3968
imp 3969 89
+ 1498 598
= 17 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 3978 89
imp 1490 3979
imp 3980 89
imp 3981 89
imp 262 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
* 339 598
= 3991 142
imp 3674 3992
imp 3990 3993
imp 3966 3994
imp 3942 3995
imp 3940 3996
= 3008 909
imp 3998 89
all 3999
imp 4000 89
= 605 0
imp 4001 4002
= 3706 809
imp 4004 89
all 4005
imp 4006 89
+ 1134 127
= 4008 1171
= 648 3145
imp 4010 89
all 4011
imp 4012 89
+ 3150 142
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 3142 4022
imp 4023 89
imp 4024 89
imp 262 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
* 59 1050
= 4034 17
imp 4035 89
imp 1014 4036
imp 4037 89
imp 4038 89
imp 4033 4039
imp 4040 89
imp 4041 89
imp 3056 4042
imp 4043 89
imp 4044 89
imp 4009 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4007 4059
imp 4060 89
imp 4003 4061
imp 4062 89
+ 809 598
= 4064 776
= 2834 1493
imp 4066 89
all 4067
imp 4068 89
+ 1498 776
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
imp 4077 89
imp 1490 4078
imp 4079 89
imp 4080 89
imp 262 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 751 1060
imp 4090 89
all 4091
imp 4092 89
+ 1065 127
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 1057 4102
imp 4103 89
imp 4104 89
imp 262 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
* 59 605
= 4114 450
imp 4113 4115
imp 1199 4116
imp 4089 4117
imp 4065 4118
imp 4063 4119
all 4120
= 3122 1050
imp 4122 89
all 4123
imp 4124 89
= 776 0
imp 4125 4126
= 3800 909
imp 4128 89
all 4129
imp 4130 89
+ 1163 127
= 4132 1134
= 648 3256
imp 4134 89
all 4135
imp 4136 89
+ 3261 142
= 17 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 3253 4146
imp 4147 89
imp 4148 89
imp 262 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
* 59 1171
= 4158 17
imp 4159 89
imp 1014 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
imp 3170 4166
imp 4167 89
imp 4168 89
imp 4133 4169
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
imp 4131 4183
imp 4184 89
imp 4127 4185
imp 4186 89
+ 909 605
= 4188 809
imp 3783 1201
imp 2906 4190
imp 2795 4191
imp 4189 4192
imp 4187 4193
all 4194
all 4195
= 3235 1171
imp 4197 89
all 4198
imp 4199 89
= 809 0
imp 4200 4201
+ 1171 1
= 4203 1050
imp 4204 89
all 4205
imp 4206 89
+ 1126 127
= 4208 1163
v n20
= 184 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 301
all 4215
all 4216
s 3135
* 4218 5
s 4219
= 648 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 142
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 89
imp 4217 4234
imp 4235 89
imp 4236 89
imp 262 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
* 59 1134
= 4246 17
imp 4247 89
imp 1014 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 3281 4254
imp 4255 89
imp 4256 89
imp 4209 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4207 4271
imp 4272 89
imp 4202 4273
imp 4274 89
imp 1014 3871
imp 3080 4276
imp 1162 4277
imp 3869 4278
imp 4275 4279
all 4280
all 4281
all 4282
+ 1172 1
= 4284 1134
imp 4285 89
all 4286
imp 4287 89
imp 4288 1117
+ 1134 1
= 4290 1171
imp 4291 89
all 4292
imp 4293 89
+ 2847 127
= 4295 1126
= 917 4220
imp 4297 89
all 4298
imp 4299 89
+ 4225 450
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 4308 89
imp 4217 4309
imp 4310 89
imp 4311 89
imp 262 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
v n21
= 184 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 301
all 4326
all 4327
s 3246
* 4329 5
s 4330
= 648 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 142
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
imp 4344 89
imp 4328 4345
imp 4346 89
imp 4347 89
imp 262 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 1205
imp 4357 89
imp 4358 89
imp 4320 4359
imp 4360 89
imp 4361 89
imp 4296 4362
imp 4363 89
imp 4364 89
all 4365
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
imp 4294 4376
imp 4377 89
imp 4289 4378
imp 4379 89
imp 3194 1458
imp 2882 4381
imp 3910 4382
imp 4380 4383
all 4384
all 4385
all 4386
all 4387
+ 1135 1
= 4389 598
imp 4390 89
all 4391
imp 4392 89
imp 4393 1117
= 1119 1134
imp 4395 89
all 4396
imp 4397 89
= 1124 2847
= 917 4331
imp 4400 89
all 4401
imp 4402 89
+ 4336 450
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4328 4412
imp 4413 89
imp 4414 89
imp 262 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 1208
imp 4424 89
imp 4425 89
imp 4399 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4398 4440
imp 4441 89
imp 4394 4442
imp 4443 89
= 1048 1171
imp 3056 1459
imp 4445 4446
imp 4444 4447
all 4448
all 4449
all 4450
all 4451
all 4452
spec 1468 598 2755
spec 4453 605 4454
spec 4388 450 4455
spec 4283 142 4456
spec 4196 127 4457
spec 4121 17 4458
spec 3997 5 4459
mp 3899 4460 2755
imp 3868 3858
imp 2844 1117
imp 4463 89
imp 4462 4464
mp 4462 2755 2755
intro 4466
intro 4467
mp 4465 2755 4468
intro 4469
dne 4470
mp 3868 4471 2755
mp 3858 4461 4472
mp 3759 4473 2755
mp 1811 4474 2755
mp 980 4475 2755
* 5 2559
* 434 598
= 1 4478
= 4478 1
* 5 17
* 4481 450
* 2569 1
* 17 339
= 4483 4484
* 163 1
* 127 59
= 4486 4487
all 4488
spec 86 5 2755
spec 4489 17 4490
spec 4485 450 4491
* 1 598
= 4478 4493
* 1 127
= 339 4495
spec 66 17 2755
spec 4496 5 4497
refl 3856
law 4499
subst 4494 69 4481 4498 4500
subst 4480 4482 4477 4492 4501
subst 4479 3856 4477 4502 4500
* 450 4481
* 598 2569
= 4505 1
* 450 17
* 5 4507
* 598 127
* 17 4509
= 4510 70
= 3824 4493
spec 66 450 2755
spec 4512 17 4513
refl 4508
law 4515
subst 4511 4507 2559 4514 4516
* 5 450
* 4518 17
* 17 598
* 4520 1
* 17 3824
= 4521 4522
spec 4489 450 4490
spec 4523 17 4524
* 2299 17
* 598 17
* 4527 127
= 4528 4495
spec 4512 5 4513
refl 4526
law 4531
subst 4529 2299 4518 4530 4532
= 1 4528
* 4527 1
* 598 70
= 4535 4536
* 605 5
* 4538 1
* 605 59
= 4539 4540
all 4541
spec 86 450 2755
spec 4542 5 4543
spec 4537 17 4544
subst 4534 4526 4504 4545 4532
subst 4506 4526 4519 4533 4546
subst 4506 4519 4508 4525 4547
subst 4506 4508 4477 4517 4548
= 3854 3824
refl 3851
law 4551
subst 4550 69 4481 4498 4552
subst 3855 4504 4477 4549 4553
subst 3855 4477 3856 4503 4554
subst 3855 3856 127 4476 4555
mp 3852 3853 4556
intro 4557
mp 3828 3850 4558
mp 3735 3823 4559
mp 3697 3731 4560
mp 3692 3693 4561
intro 4562
mp 3815 2755 2755
intro 4564
intro 4565
mp 3817 2755 4566
intro 4567
dne 4568
spec 3814 1 4569
mp 3472 4570 2755
mp 2667 4571 2755
subst 2825 1 776 4572 2755
mp 3688 4563 4573
intro 4574
dne 4575
intro 4576
intro 4577
gen 4578
mp 3683 2755 4579
intro 4580
gen 4581
mp 3649 3650 4582
intro 4583
dne 4584
mp 3680 2755 4585
intro 4586
gen 4587
mp 3676 3677 4588
intro 4589
dne 4590
mp 2827 2755 4591
intro 4592
gen 4593
mp 3649 3650 4594
intro 4595
dne 4596
mp 2758 2755 4597
intro 4598
gen 4599
mp 3629 3647 4600
intro 4601
dne 4602
intro 4603
gen 4604
intro 4605
intro 4606
intro 4607
gen 4608
gen 4609
gen 4610
mp 2752 3622 4611
intro 4612
imp 373 365
spec 221 5 2755
spec 4614 1 4615
mp 215 4616 2755
imp 1785 458
imp 147 206
imp 4619 89
imp 4618 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
spec 4623 1 2755
intro 2755
mp 2700 2755 4627
mp 132 2755 2755
intro 4629
dne 4630
intro 4631
mp 2701 4628 4632
intro 4633
mp 2704 4626 4634
intro 4635
mp 4625 2755 4636
intro 4637
gen 4638
mp 218 4617 4639
intro 4640
dne 4641
mp 2707 2755 4642
intro 4643
+ 1 0
= 4645 5
imp 219 4646
imp 123 905
imp 4648 89
imp 4647 4649
imp 4650 89
spec 2705 0 2755
+ 5 0
= 4653 1
spec 229 1 2755
spec 228 5 4655
mp 219 4656 2755
mp 123 4657 2755
add0 1
law 4659
subst 4654 1 5 4658 4660
intro 4661
mp 4647 2755 4662
refl 0
law 4664
intro 4665
mp 4648 4663 4666
intro 4667
mp 4651 4652 4668
intro 4669
mp 2707 2755 4670
intro 4671
mp 215 4644 4672
intro 4673
dne 4674
gen 4675
gen 4676
mp 2709 4613 4677
intro 4678
= 2334 17
imp 4680 89
all 4681
imp 4682 89
= 751 127
imp 4684 89
all 4685
imp 4686 89
spec 196 17 2755
= 648 5
imp 4689 89
all 4690
imp 4691 89
imp 3509 4692
imp 1592 4693
= 917 17
imp 4695 89
all 4696
imp 4697 89
imp 123 3497
imp 4698 4699
all 4700
spec 140 183 2755
spec 4701 127 4702
spec 4694 17 4703
mp 1926 4704 2755
= 2301 5
imp 4706 89
all 4707
imp 4708 89
= 2949 142
imp 4710 89
all 4711
imp 4712 89
imp 4709 4713
imp 1014 4714
= 3824 5
imp 4716 89
all 4717
imp 4718 89
imp 4719 3533
imp 858 4720
all 4721
= 247 142
imp 4723 89
all 4724
imp 4725 89
= 1 142
imp 2667 4727
imp 454 4728
all 4729
imp 4730 89
imp 4726 4731
imp 4732 89
spec 2682 127 2755
mp 4733 4734 2755
spec 4722 17 4735
spec 4715 5 4736
mp 1452 4737 2755
mp 4683 4738 2755
mp 147 4705 4739
mp 4687 4688 4740
intro 4741
mp 4730 2755 2755
intro 4743
intro 4744
mp 4732 2755 4745
intro 4746
dne 4747
spec 4729 1 4748
mp 583 4749 2755
mp 2667 4750 2755
subst 502 1 127 4751 2755
mp 4683 4742 4752
intro 4753
dne 4754
intro 4755
intro 4756
gen 4757
intro 4758
gen 4759
intro 4760
intro 4761
gen 4762
gen 4763
mp 2699 4679 4764
intro 4765
= 128 183
imp 4767 89
all 4768
imp 4769 89
imp 2170 4770
imp 1383 4771
all 4772
imp 2680 4773
all 4774
= 25 0
imp 4776 89
all 4777
imp 4778 89
imp 2166 4779
imp 1356 4780
all 4781
ind 2680
= 70 51
imp 4784 89
all 4785
imp 4786 89
spec 2676 5 2755
mp 2693 4788 2755
spec 1358 1 2755
mp 1356 4790 2755
subst 2170 1 51 4791 2755
mp 4787 4789 4792
intro 4793
dne 4794
intro 4795
intro 4796
gen 4797
mp 4782 4783 4798
= 184 953
imp 4800 89
all 4801
imp 4802 89
imp 4803 301
all 4804
all 4805
* 1658 5
s 4807
= 751 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 127
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
imp 4821 89
imp 4806 4822
imp 4823 89
imp 4824 89
imp 262 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
= 5 389
imp 4834 89
imp 1014 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4833 4840
spec 1427 5 2755
spec 4841 1 4842
mp 1383 4843 2755
= 143 384
imp 4845 89
all 4846
imp 4847 89
= 2334 384
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
= 128 384
imp 4854 89
all 4855
imp 4856 89
imp 721 3509
imp 4713 4858
= 1119 5
imp 4860 89
all 4861
imp 4862 89
imp 123 4863
imp 3533 4864
all 4865
spec 140 127 2755
spec 4866 17 4867
spec 4859 183 4868
= 2334 5
imp 4870 89
all 4871
imp 4872 89
spec 4715 1 2755
mp 1417 4874 2755
* 384 5
= 2334 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 4873
imp 4873 4880
imp 4882 89
imp 4881 4883
= 59 647
imp 4885 89
all 4886
imp 4887 89
imp 4888 1357
imp 454 4889
all 4890
= 59 649
imp 4892 89
all 4893
imp 4894 89
imp 4895 1357
imp 369 4896
all 4897
* 647 17
= 59 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 369
imp 369 4903
imp 4905 89
imp 4904 4906
imp 4907 89
imp 4898 4908
= 59 859
imp 4910 89
all 4911
imp 4912 89
imp 4913 1357
imp 369 4914
all 4915
* 649 17
= 59 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 369
imp 369 4921
imp 4923 89
imp 4922 4924
imp 4925 89
imp 4916 4926
all 4927
spec 2628 183 2755
spec 4928 1 4929
spec 4909 127 4930
= 2301 647
imp 4932 89
all 4933
imp 4934 89
= 1 450
imp 2667 4936
imp 2549 4937
= 247 450
imp 4939 89
all 4940
imp 4941 89
all 4938
imp 4943 89
imp 4942 4944
mp 4943 2755 2755
intro 4946
intro 4947
mp 4945 2755 4948
intro 4949
dne 4950
spec 4938 1 4951
mp 454 4952 2755
mp 2667 4953 2755
subst 4895 1 142 4954 2755
mp 4935 2755 4955
intro 4956
dne 4957
intro 4958
intro 4959
gen 4960
mp 4891 4931 4961
mp 4881 2755 2755
intro 4963
intro 4964
mp 4884 4962 4965
intro 4966
dne 4967
subst 4709 5 1418 2755 2755
mp 4880 4968 4969
mp 4873 4875 4970
mp 147 4869 4971
spec 117 17 2755
mp 4857 4972 4973
mp 4848 2755 4974
intro 4975
= 183 0
imp 4977 89
imp 207 3509
imp 4709 4979
spec 2649 127 2755
spec 4980 183 4981
mp 4852 4982 2755
nz 17
law 4984
mp 4978 4983 4985
mp 4848 2755 4986
intro 4987
mp 4853 4976 4988
intro 4989
dne 4990
intro 4991
mp 1419 2755 2755
intro 4993
intro 4994
mp 1421 2755 4995
intro 4996
dne 4997
mp 1419 4992 4998
intro 4999
mp 1417 2755 2755
intro 5001
intro 5002
mp 1421 2755 5003
intro 5004
dne 5005
mp 1417 5000 5006
intro 5007
mp 1422 5008 2755
mp 4848 2755 5009
intro 5010
gen 5011
mp 1424 4844 5012
intro 5013
dne 5014
intro 5015
intro 5016
gen 5017
intro 5018
gen 5019
mp 4775 4799 5020
intro 5021
gen 5022
mp 2683 4766 5023
intro 5024
= 51 1
imp 5026 89
imp 2666 5027
spec 204 51 2755
spec 5028 1 5029
mp 2666 2755 2755
intro 5031
intro 5032
mp 2673 2755 5033
intro 5034
dne 5035
mp 2666 5030 5036
refl 1
law 5038
subst 2668 1 51 2755 5039
mp 5026 5037 5040
intro 5041
spec 2661 1 2755
mp 2592 5043 2755
mp 1357 5042 5044
intro 5045
intro 5046
gen 5047
mp 2677 5025 5048
intro 5049
spec 2659 1 2755
spec 2658 51 5051
mp 2592 5052 2755
spec 97 1 2755
mp 97 5053 5054
intro 5055
gen 5056
mp 2662 5050 5057
intro 5058
imp 1476 89
imp 365 2444
imp 136 5061
spec 229 5 2755
spec 5062 1 5063
imp 207 136
imp 2170 5065
spec 2649 5 2755
spec 5066 1 5067
mp 2166 5068 2755
mp 207 5069 2755
mp 123 5064 5070
spec 2649 1 2755
spec 2648 5 5072
mp 369 5073 2755
mp 5060 5074 2755
mp 219 5071 5075
mp 119 2755 5076
intro 5077
refl 5
law 5079
subst 2232 5 0 2755 5080
subst 119 0 5 5081 2755
intro 5082
= 48 17
imp 5084 89
all 5085
imp 5086 89
spec 2655 5 2755
subst 502 1 0 2755 2755
mp 5087 5088 5089
mp 1476 5083 5090
subst 2668 1 5 5091 5039
mp 119 2755 5092
intro 5093
mp 207 5078 5094
intro 5095
dne 5096
mp 119 2755 5097
intro 5098
subst 2668 1 0 2755 5039
subst 2444 0 1 5100 2755
intro 5101
spec 2655 1 2755
subst 369 5 0 2755 2755
mp 2654 5103 5104
mp 206 5102 5105
mp 119 2755 5106
intro 5107
mp 5060 5099 5108
intro 5109
dne 5110
intro 5111
intro 5112
gen 5113
gen 5114
mp 2660 5059 5115
intro 5116
spec 49 1 2755
* 0 5
= 1 5119
refl 48
law 5121
subst 5120 48 5 2755 5122
subst 2444 48 0 5118 5123
mp 1476 2755 5124
intro 5125
gen 5126
mp 2653 2755 5127
intro 5128
dne 5129
intro 5130
gen 5131
mp 2656 5117 5132
intro 5133
+ 163 1
= 5135 17
imp 5136 89
all 5137
imp 5138 89
= 128 163
imp 5140 89
all 5141
imp 5142 89
= 143 161
imp 5144 89
all 5145
imp 5146 89
= 162 5
imp 5148 89
all 5149
imp 5150 89
imp 5151 721
imp 5147 5152
= 2949 17
imp 5154 89
all 5155
imp 5156 89
imp 123 3509
imp 5157 5158
all 5159
spec 140 17 2755
spec 5160 70 5161
spec 5153 5 5162
= 143 2332
imp 5164 89
all 5165
imp 5166 89
imp 330 5167
spec 360 17 2755
spec 5168 1 5169
= 0 1
imp 5171 89
imp 5172 330
imp 112 5173
spec 225 0 2755
spec 5174 1 5175
spec 112 1 2755
mp 112 5176 5177
subst 206 0 1 2755 4665
mp 206 2755 5179
intro 5180
mp 5172 5178 5181
mp 330 5170 5182
mp 5143 5163 5183
= 163 1
imp 5185 5151
spec 125 70 2755
spec 5186 5 5187
mp 2163 5188 2755
mp 5139 5184 5189
intro 5190
* 17 0
mul0 17
law 5193
= 163 339
refl 70
law 5196
subst 5195 1 0 2755 5197
subst 5185 5192 0 5194 5198
= 1 163
subst 5200 70 5 2755 5197
subst 2444 70 0 5199 5201
mp 1476 2755 5202
intro 5203
mp 207 5191 5204
mp 132 2755 5205
intro 5206
gen 5207
mp 2165 2755 5208
intro 5209
dne 5210
intro 5211
intro 5212
gen 5213
gen 5214
mp 2650 5134 5215
intro 5216
= 339 434
imp 5218 89
all 5219
imp 5220 89
= 2334 2428
imp 5222 89
all 5223
imp 5224 89
* 450 142
= 59 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 2154
all 5231
imp 5232 2744
imp 5225 5233
= 2301 17
imp 5235 89
all 5236
imp 5237 89
imp 2549 2154
all 5239
imp 2156 5240
imp 5238 5241
all 5242
spec 2181 17 2755
spec 5243 69 5244
spec 5234 1 5245
= 69 69
spec 5219 5 2755
refl 69
law 5249
mp 5247 5248 5250
intro 5251
mp 5221 5246 5252
mp 2635 5253 2755
mp 2177 2755 5254
= 70 434
imp 5256 89
all 5257
imp 5258 89
= 339 2428
imp 5260 89
all 5261
imp 5262 89
imp 5232 2177
imp 5263 5264
imp 2156 2744
imp 4683 5266
all 5267
spec 2181 5 2755
spec 5268 69 5269
spec 5265 1 5270
= 4481 69
spec 5257 17 2755
= 1 434
subst 5274 69 4481 4498 5250
mp 5272 5273 5275
intro 5276
mp 5259 5271 5277
mp 2635 5278 2755
mp 2156 5255 5279
intro 5280
intro 5281
mp 2639 2755 5282
imp 583 2157
spec 5284 1 2755
imp 2633 502
imp 502 2633
imp 5287 89
imp 5286 5288
imp 369 3678
all 5290
imp 369 3681
all 5292
imp 5230 583
imp 583 5230
imp 5295 89
imp 5294 5296
imp 5297 89
imp 5293 5298
= 59 4527
imp 5300 89
all 5301
imp 5302 89
imp 5303 369
imp 369 5303
imp 5305 89
imp 5304 5306
imp 5307 89
imp 3374 5308
all 5309
spec 2628 127 2755
spec 5310 17 5311
spec 5299 1 5312
imp 502 3678
all 5314
= 70 127
imp 5316 89
all 5317
imp 5318 89
imp 2177 2156
imp 5319 5320
spec 2181 1 2755
spec 2180 5 5322
spec 5321 127 5323
mp 369 5324 2755
imp 454 2157
all 5326
imp 5240 5293
spec 2161 127 2755
spec 5328 5 5329
mp 5327 5330 2755
mp 5315 5325 5331
mp 5291 5313 5332
mp 5286 2755 2755
intro 5334
intro 5335
mp 5289 5333 5336
intro 5337
dne 5338
mp 2633 5339 2755
mp 502 5285 5340
mp 369 5341 2755
intro 5342
intro 5343
gen 5344
intro 5345
mp 2156 2755 2755
intro 5347
intro 5348
mp 2637 2755 5349
intro 5350
dne 5351
mp 2156 5346 5352
intro 5353
mp 2177 2755 2755
intro 5355
intro 5356
mp 2637 2755 5357
intro 5358
dne 5359
mp 2177 5354 5360
intro 5361
mp 2638 5362 2755
intro 5363
mp 2640 5283 5364
intro 5365
gen 5366
gen 5367
gen 5368
mp 2646 5217 5369
intro 5370
imp 2573 369
imp 369 2573
imp 5373 89
imp 5372 5374
* 127 142
= 59 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 502
imp 502 5380
imp 5382 89
imp 5381 5383
imp 5384 89
imp 5291 5385
= 59 161
imp 5387 89
all 5388
imp 5389 89
imp 5390 583
imp 583 5390
imp 5392 89
imp 5391 5393
imp 5394 89
imp 2159 5395
all 5396
spec 2616 5 2755
spec 5397 17 5398
spec 5386 1 5399
mp 2620 5400 2755
mp 5372 2755 2755
intro 5402
intro 5403
mp 5375 5401 5404
intro 5405
dne 5406
subst 2166 69 4481 4498 2755
mp 2573 5407 5408
intro 5409
mp 2621 2755 5410
= 70 163
imp 5412 89
all 5413
imp 5414 89
imp 5319 5415
spec 350 1 2755
spec 349 5 5417
spec 5416 17 5418
mp 369 5419 2755
subst 2166 4481 69 5275 5420
intro 5421
mp 2622 5411 5422
intro 5423
intro 5424
gen 5425
gen 5426
gen 5427
mp 2629 5371 5428
intro 5429
* 17 51
spec 53 17 2755
= 59 163
imp 5433 89
all 5434
imp 5435 89
imp 502 2592
imp 369 5437
all 5438
imp 5439 89
imp 2588 5440
imp 5441 89
imp 5442 89
imp 97 5443
imp 5444 89
= 55 127
imp 5446 89
all 5447
imp 5448 89
imp 583 2592
imp 502 5450
all 5451
imp 5452 89
imp 5449 5453
imp 5454 89
imp 5455 89
imp 2588 5456
imp 5457 89
* 142 51
= 59 5459
imp 5460 89
all 5461
imp 5462 89
imp 2633 5463
imp 5390 5464
imp 5458 5465
= 55 142
imp 5467 89
all 5468
imp 5469 89
imp 454 2592
imp 583 5471
all 5472
imp 5473 89
imp 5470 5474
imp 5475 89
imp 5476 89
imp 5449 5477
imp 5478 89
= 59 5431
imp 5480 89
all 5481
imp 5482 89
imp 2568 5483
imp 2573 5484
imp 5479 5485
all 5486
imp 2549 583
imp 454 5488
all 5489
imp 5490 89
imp 2541 5491
imp 5492 89
imp 5493 89
imp 2545 5494
imp 5495 89
imp 2563 2573
imp 2568 5497
imp 5496 5498
all 5499
all 5500
spec 2580 1 2755
spec 2579 5 5502
spec 5501 51 5503
spec 5487 17 5504
spec 5466 1 5505
spec 2603 1 2755
spec 2602 5 5507
mp 2159 5508 2755
mp 5445 5506 5509
* 1 17
= 5511 70
spec 5434 17 2755
spec 4496 1 4497
subst 5200 70 5511 5514 5197
mp 5512 5513 5515
intro 5516
mp 5436 5510 5517
mp 2608 5518 2755
subst 2166 5431 17 5432 5519
intro 5520
mp 2609 2755 5521
= 70 142
imp 5523 89
all 5524
imp 5525 89
= 70 2332
imp 5527 89
all 5528
imp 5529 89
imp 5526 5530
spec 349 17 5417
spec 5531 5 5532
mp 502 5533 2755
intro 5534
mp 2610 5522 5535
intro 5536
intro 5537
gen 5538
gen 5539
gen 5540
mp 2617 5430 5541
intro 5542
spec 97 5 2755
mp 2588 2755 5544
mp 97 2755 5054
spec 2583 1 2755
spec 2582 51 5547
mp 502 5285 2755
mp 369 5549 2755
mp 1357 5548 5550
intro 5551
intro 5552
gen 5553
mp 2595 5546 5554
intro 5555
mp 2598 5545 5556
intro 5557
intro 5558
gen 5559
gen 5560
mp 2604 5543 5561
intro 5562
spec 92 5 2755
subst 2170 5 1 2755 5564
intro 5565
gen 5566
gen 5567
mp 2584 5563 5568
intro 5569
* 127 598
= 59 5571
imp 5572 89
all 5573
imp 5574 89
* 127 450
= 59 5576
imp 5577 89
all 5578
imp 5579 89
* 142 605
= 59 5581
imp 5582 89
all 5583
imp 5584 89
* 142 598
= 59 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 369
imp 5585 5591
all 5592
imp 5593 89
imp 5580 5594
imp 5595 89
imp 5596 89
imp 5575 5597
imp 5598 89
imp 5599 89
all 5600
* 450 776
= 59 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 2251
all 5607
imp 5608 89
imp 369 5609
imp 5610 89
imp 5611 89
imp 5585 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
* 5 127
* 5 142
spec 2521 5619 2755
spec 5617 5618 5620
= 70 5376
imp 5622 89
all 5623
imp 5624 89
= 339 5576
imp 5626 89
all 5627
imp 5628 89
= 339 5571
imp 5630 89
all 5631
imp 5632 89
mp 5596 2755 2755
intro 5634
intro 5635
mp 5598 2755 5636
intro 5637
dne 5638
mp 5593 2755 2755
intro 5640
intro 5641
mp 5595 5639 5642
intro 5643
dne 5644
spec 5592 17 5645
= 2559 2559
spec 5631 450 2755
refl 2559
law 5649
mp 5647 5648 5650
intro 5651
mp 5633 5646 5652
= 2564 2564
spec 5627 142 2755
refl 2564
law 5656
mp 5654 5655 5657
intro 5658
mp 5629 5653 5659
* 142 450
= 339 5661
imp 5662 89
all 5663
imp 5664 89
= 70 5661
imp 5666 89
all 5667
imp 5668 89
imp 2170 4873
imp 2359 5670
imp 2166 4709
imp 5238 5672
all 5673
spec 2174 17 2755
spec 5674 5 5675
spec 5671 5376 5676
= 339 5586
imp 5678 89
all 5679
imp 5680 89
= 339 5581
imp 5682 89
all 5683
imp 5684 89
* 450 605
= 59 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 502
imp 5606 5691
= 70 5586
imp 5693 89
all 5694
imp 5695 89
all 5692
imp 5697 89
imp 5696 5698
= 70 5581
imp 5700 89
all 5701
imp 5702 89
imp 5699 89
imp 5704 89
imp 5703 5705
mp 5704 2755 2755
intro 5707
intro 5708
mp 5706 2755 5709
intro 5710
dne 5711
mp 5697 2755 2755
intro 5713
intro 5714
mp 5699 5712 5715
intro 5716
dne 5717
spec 5692 17 5718
mp 5685 5719 2755
mp 5681 5720 2755
mp 343 5677 5721
* 450 598
= 59 5723
imp 5724 89
all 5725
imp 5726 89
* 4507 1
= 5728 2299
imp 5729 89
all 5730
imp 5731 89
imp 2166 5732
* 598 5
= 4535 5734
imp 5735 89
all 5736
imp 5737 89
imp 2166 5738
all 5739
spec 2530 127 2755
spec 5740 1 5741
spec 5733 142 5742
imp 2825 2549
imp 2831 5744
= 2301 598
imp 5746 89
all 5747
imp 5748 89
all 5745
imp 5750 89
imp 5749 5751
= 2301 605
imp 5753 89
all 5754
imp 5755 89
imp 5752 89
imp 5757 89
imp 5756 5758
mp 5757 2755 2755
intro 5760
intro 5761
mp 5759 2755 5762
intro 5763
dne 5764
mp 5750 2755 2755
intro 5766
intro 5767
mp 5752 5765 5768
intro 5769
dne 5770
spec 5745 1 5771
* 2332 1
= 5773 5581
imp 5774 89
all 5775
imp 5776 89
imp 2481 89
imp 1117 89
imp 5732 2166
imp 5779 5780
imp 3863 89
imp 5738 2166
imp 5782 5783
all 5784
spec 2536 127 2755
spec 5785 1 5786
spec 5781 598 5787
mp 5778 5788 2755
= 1 2332
refl 339
law 5791
subst 5790 339 5 2755 5792
mp 5703 2755 2755
intro 5794
intro 5795
mp 5706 2755 5796
intro 5797
dne 5798
subst 5606 5 339 5793 5799
mp 5777 5789 5800
mp 2825 5772 5801
= 5773 5586
imp 5803 89
all 5804
imp 5805 89
spec 5781 450 5787
mp 5778 5807 2755
mp 5696 2755 2755
intro 5809
intro 5810
mp 5699 5712 5811
intro 5812
dne 5813
subst 5690 5 339 5793 5814
mp 5806 5808 5815
mp 2549 5802 5816
mp 454 5743 5817
subst 5727 339 5 2755 5818
mp 5669 5722 5819
mp 5665 2755 5820
intro 5821
gen 5822
mp 2169 5660 5823
intro 5824
dne 5825
mp 5625 2755 5826
intro 5827
gen 5828
mp 5601 5621 5829
intro 5830
dne 5831
mp 2573 2755 5832
intro 5833
= 1 2569
= 4495 0
spec 49 17 2755
subst 5836 0 5 5081 5837
refl 4481
law 5839
subst 5835 4481 0 5838 5840
spec 102 1 2755
subst 2166 0 4481 5841 5842
mp 2573 2755 5843
intro 5844
mp 5060 5834 5845
intro 5846
dne 5847
intro 5848
intro 5849
intro 5850
gen 5851
gen 5852
gen 5853
gen 5854
gen 5855
mp 2581 5570 5856
intro 5857
spec 341 1 2755
= 142 208
imp 5860 89
all 5861
spec 213 127 2755
mp 5778 5863 2755
= 163 17
* 163 208
= 5866 235
* 161 208
* 127 208
= 5868 5869
= 161 127
imp 5870 5871
* 3382 208
= 5873 236
= 3382 5
imp 5874 5875
all 5876
spec 244 163 2755
spec 5877 17 5878
spec 5872 1 5879
* 161 1
= 5881 339
* 161 450
= 5883 1
* 2428 5
* 5226 17
= 5886 1
* 1 450
= 2301 5888
spec 66 142 2755
spec 5889 17 5890
subst 5887 161 2564 5891 2755
* 5 5376
= 1 5886
* 5376 5
* 5661 17
= 5896 1
* 127 5619
* 142 2559
= 5899 1
* 5618 142
* 2564 1
* 17 2334
= 5902 5903
spec 4489 127 4490
spec 5904 142 5905
* 163 142
= 5883 5888
* 1 142
= 2334 5909
spec 66 127 2755
spec 5910 5 5911
refl 5907
law 5913
subst 5908 163 5618 5912 5914
= 1 5883
* 142 70
= 5881 5917
* 2299 1
* 450 59
= 5919 5920
all 5921
spec 86 127 2755
spec 5922 5 5923
spec 5918 142 5924
subst 5916 5907 5898 5925 5914
subst 5900 5907 5901 5915 5926
subst 5900 5901 5893 5906 5927
* 127 2332
* 142 4507
= 5930 2334
spec 5889 5 5890
refl 5929
law 5933
subst 5931 2332 5619 5932 5934
* 5661 1
* 142 2301
= 5936 5937
spec 5922 142 5923
spec 5938 5 5939
subst 5897 5929 5898 5935 5940
subst 5897 5898 5893 5928 5941
= 5886 5511
spec 5889 127 5890
refl 5885
law 5945
subst 5943 2428 5376 5944 5946
subst 5887 5895 5893 5942 5947
subst 5894 5885 5893 5948 5946
subst 5884 5901 5893 5906 5915
subst 5884 5893 5885 5949 5950
subst 5884 5885 2564 5892 5951
subst 5882 142 208 2755 5952
mp 5867 5880 5953
mp 5865 2755 5954
intro 5955
gen 5956
mp 5862 5864 5957
intro 5958
dne 5959
mp 2163 5859 5960
intro 5961
mp 343 2755 5962
intro 5963
gen 5964
mp 2526 2755 5965
intro 5966
dne 5967
intro 5968
intro 5969
gen 5970
gen 5971
gen 5972
mp 2537 5858 5973
intro 5974
* 2428 1
= 5976 161
imp 5977 89
all 5978
imp 5979 89
spec 5978 1 2755
= 5885 1
* 127 70
* 142 163
= 5984 2334
refl 5983
law 5986
subst 5985 70 5 2755 5987
* 1 2569
= 1 5984
= 5984 1
* 127 5511
* 142 5618
= 5993 1
* 1 434
* 5 2428
= 5996 59
spec 5910 17 5911
refl 5995
law 5999
subst 5997 434 2569 5998 6000
* 4495 17
* 5619 1
* 5 2334
= 6003 6004
spec 86 1 2755
spec 85 127 6006
spec 6005 17 6007
* 339 17
* 2332 127
= 6010 4495
spec 5910 1 5911
refl 6009
law 6013
subst 6011 339 4495 6012 6014
= 1 6010
* 142 59
= 5773 6017
spec 5922 1 5923
spec 6018 17 6019
subst 6016 6009 5992 6020 6014
subst 5994 6009 6002 6015 6021
subst 5994 6002 5995 6008 6022
subst 5994 5995 5989 6001 6023
subst 5985 70 5511 5514 5987
subst 5991 5992 5989 6024 6025
subst 5990 5983 5989 6026 5987
= 5895 1
* 17 4495
= 5898 1
* 5511 127
* 5618 1
* 5 339
= 6032 6033
spec 85 17 6006
spec 6034 127 6035
* 70 127
= 5907 5909
refl 6037
law 6039
subst 6038 70 5511 5514 6040
= 1 5907
all 6018
spec 86 17 2755
spec 6043 1 6044
spec 4488 127 6045
subst 6042 6037 6029 6046 6040
subst 6030 6037 6031 6041 6047
subst 6030 6031 5989 6036 6048
= 5929 339
refl 4484
law 6051
subst 6050 339 4495 6012 6052
* 5376 1
* 127 2334
= 6054 6055
spec 6043 127 6044
spec 6056 1 6057
subst 6028 4484 6029 6053 6058
subst 6028 6029 5989 6049 6059
= 5885 64
refl 2523
law 6062
subst 6061 434 2569 5998 6063
subst 5982 4483 5989 6060 6064
subst 5982 5989 5983 6027 6065
subst 5982 5983 163 5988 6066
mp 2524 5981 6067
intro 6068
mp 5980 2755 6069
intro 6070
gen 6071
mp 2165 2755 6072
intro 6073
dne 6074
intro 6075
gen 6076
gen 6077
gen 6078
mp 2531 5975 6079
intro 6080
= 25 17
imp 6082 89
all 6083
imp 6084 89
= 128 127
imp 6086 89
all 6087
imp 6088 89
imp 454 2251
all 6090
imp 6091 89
imp 369 6092
imp 6093 89
imp 6094 89
imp 583 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6089 6100
imp 3633 2516
all 6102
spec 2519 5 2755
spec 6103 5 6104
spec 6101 1 6105
spec 107 5 2755
mp 6085 6106 6107
gen 6108
gen 6109
mp 2522 6081 6110
intro 6111
= 25 384
imp 6113 89
all 6114
imp 6115 89
imp 6116 2516
all 6117
all 6118
imp 2519 6119
all 6120
imp 4779 2516
all 6122
all 6123
ind 2519
imp 502 2188
all 6126
imp 6127 89
imp 92 6128
imp 6129 89
imp 6130 89
imp 369 6131
imp 6132 89
spec 2514 1 2755
= 70 17
imp 6135 89
all 6136
imp 6137 89
imp 502 502
imp 369 6139
all 6140
imp 6141 89
imp 6138 6142
imp 6143 89
imp 6144 89
imp 2166 6145
imp 6146 89
spec 2186 5 2755
mp 4779 6148 2755
subst 2232 5 0 6149 5080
spec 2196 1 2755
subst 6147 0 5 6150 6151
mp 6133 6134 6152
intro 6153
intro 6154
gen 6155
gen 6156
mp 6124 6125 6157
imp 2212 2668
= 2215 17
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 509 6164
imp 6165 89
imp 579 6166
imp 6167 89
imp 6159 6168
imp 6169 89
imp 6170 89
all 6171
spec 2249 1 2755
spec 2248 5 6173
imp 2507 89
all 6175
imp 6176 89
imp 2385 89
all 6178
= 25 450
imp 6180 89
all 6181
imp 6182 89
imp 6183 2516
imp 2770 2516
all 6185
spec 6186 1 2755
spec 6184 17 6187
= 7 647
imp 6189 89
all 6190
imp 6191 89
spec 353 1 2755
spec 352 127 6193
= 128 647
imp 6195 89
all 6196
imp 6197 89
imp 721 201
imp 2487 6199
= 751 5
imp 6201 89
all 6202
imp 6203 89
imp 123 6204
imp 1746 6205
all 6206
spec 140 208 2755
spec 6207 17 6208
spec 6200 384 6209
mp 6167 2755 2755
intro 6211
intro 6212
mp 6169 2755 6213
intro 6214
dne 6215
= 0 17
imp 6217 89
= 2 127
imp 6219 89
all 6220
imp 6221 89
spec 5174 17 5175
spec 112 17 2755
mp 6222 6223 6224
subst 206 0 17 2755 4665
mp 2212 2755 6226
intro 6227
mp 6218 6225 6228
mp 579 6216 6229
mp 509 2755 2755
intro 6231
intro 6232
mp 6165 6230 6233
intro 6234
dne 6235
mp 509 6210 6236
mp 6198 6237 2755
mp 6192 6194 6238
mp 449 6188 6239
imp 2549 2369
all 6241
imp 6242 89
imp 583 6243
imp 6244 89
imp 6245 89
imp 454 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
spec 6249 1 2755
= 17 127
imp 1117 6253
= 317 450
imp 6255 89
all 6256
imp 6257 89
+ 2301 127
= 6259 142
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 2427 6264
imp 6265 89
imp 6258 6266
imp 6267 89
imp 6254 6268
imp 6269 89
imp 2549 369
imp 583 6271
all 6272
imp 6273 89
imp 454 6274
imp 6275 89
imp 6276 89
imp 502 6277
imp 6278 89
imp 6279 6248
imp 6270 6280
= 5 142
imp 3863 6282
= 317 598
imp 6284 89
all 6285
imp 6286 89
+ 3824 17
= 6288 450
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 769 6293
imp 6294 89
imp 6287 6295
imp 6296 89
imp 6283 6297
imp 6298 89
imp 2825 369
imp 502 6300
all 6301
imp 6302 89
imp 2549 6303
imp 6304 89
imp 6305 89
imp 369 6306
imp 6307 89
imp 2825 6271
all 6309
imp 6310 89
imp 454 6311
imp 6312 89
imp 6313 89
imp 2549 6314
imp 6315 89
imp 6308 6316
imp 6299 6317
all 6318
imp 3904 2482
= 317 605
imp 6321 89
all 6322
imp 6323 89
+ 3833 17
= 6325 127
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 1387 6330
imp 6331 89
imp 6324 6332
imp 6333 89
imp 6320 6334
imp 6335 89
imp 2831 369
imp 502 6337
all 6338
imp 6339 89
imp 2825 6340
imp 6341 89
imp 6342 89
imp 369 6343
imp 6344 89
imp 2831 2260
all 6346
imp 6347 89
imp 502 6348
imp 6349 89
imp 6350 89
imp 2825 6351
imp 6352 89
imp 6345 6353
imp 6336 6354
all 6355
all 6356
spec 2512 127 2755
spec 6357 17 6358
spec 6319 5 6359
spec 6281 1 6360
mp 2499 6361 2755
mp 2385 6362 2755
mp 2507 6252 6363
intro 6364
mp 6251 2755 6365
intro 6366
gen 6367
mp 6179 6240 6368
intro 6369
dne 6370
mp 6177 2755 6371
intro 6372
gen 6373
mp 6172 6174 6374
intro 6375
dne 6376
mp 2516 2755 6377
intro 6378
subst 6147 0 5 5081 6151
mp 6133 6134 6380
intro 6381
mp 2516 2755 6382
intro 6383
mp 5060 6379 6384
intro 6385
dne 6386
intro 6387
gen 6388
gen 6389
intro 6390
gen 6391
mp 6121 6158 6392
mp 2520 6112 6393
intro 6394
imp 454 6271
all 6396
imp 6397 89
imp 454 6398
imp 6399 89
imp 6400 89
imp 583 6401
imp 6402 89
imp 6403 6248
imp 2549 2251
all 6405
imp 6406 89
imp 369 6407
imp 6408 89
imp 6409 89
imp 454 6410
imp 6411 89
imp 502 6271
all 6413
imp 6414 89
imp 454 6415
imp 6416 89
imp 6417 89
imp 369 6418
imp 6419 89
imp 6412 6420
all 6421
spec 2271 17 2755
spec 6422 127 6423
spec 6404 1 6424
+ 142 2301
= 2310 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
+ 142 5734
+ 450 3824
= 6434 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6279 6403
imp 6442 6443
+ 450 4538
+ 127 3833
= 6445 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 454 6300
all 6454
imp 6455 89
imp 2549 6456
imp 6457 89
imp 6458 89
imp 583 6459
imp 6460 89
imp 6461 6308
imp 6453 6462
all 6463
* 776 5
+ 142 6465
* 776 1
+ 127 6467
= 6466 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 583 6337
all 6476
imp 6477 89
imp 2825 6478
imp 6479 89
imp 6480 89
imp 502 6481
imp 6482 89
imp 6483 6345
imp 6475 6484
all 6485
all 6486
spec 2390 127 2755
spec 6487 5 6488
spec 6464 17 6489
spec 6444 1 6490
imp 1117 2213
+ 2301 5
= 6493 142
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 2437 6498
imp 6499 89
imp 6258 6500
imp 6501 89
imp 6492 6502
imp 6503 89
+ 17 5734
= 6505 6435
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6504 6512
imp 1476 4727
= 2234 450
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 465 6519
imp 6520 89
imp 326 6521
imp 6522 89
imp 6514 6523
imp 6524 89
+ 598 339
= 2287 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6525 6533
all 6534
spec 2479 17 2755
spec 6535 127 6536
spec 6513 5 6537
mp 2499 6538 2755
mp 6433 6491 6539
mp 2385 6540 2755
mp 2377 6425 6541
intro 6542
intro 6543
gen 6544
gen 6545
gen 6546
gen 6547
mp 2513 6395 6548
intro 6549
imp 2212 206
= 5135 142
imp 6552 89
imp 2396 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 579 6558
imp 6559 89
imp 6551 6560
imp 6561 89
imp 6562 89
all 6563
= 2198 450
imp 6565 89
imp 509 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 326 6571
imp 6572 89
imp 2414 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
spec 2422 17 2755
spec 6578 5 6579
+ 450 2334
= 2333 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
spec 6586 1 2755
+ 5 70
+ 127 5192
= 6590 6591
spec 2471 0 2755
= 2287 1
+ 163 17
= 6595 1
* 127 0
+ 142 6597
= 1 6598
= 6598 1
+ 127 0
add0 127
law 6602
= 6598 143
refl 6591
law 6605
subst 6604 5192 0 5194 6606
subst 6600 6601 127 6603 6607
subst 6599 6591 127 6608 6606
= 5 127
imp 2212 6610
+ 339 17
= 6612 142
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 826 6617
imp 6618 89
imp 579 6619
imp 6620 89
imp 6611 6621
imp 6622 89
imp 2481 1476
= 162 450
imp 6625 89
imp 2437 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 445 6631
imp 6632 89
imp 6624 6633
imp 6634 89
imp 2481 4727
+ 2334 5
= 6637 450
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 2396 6642
imp 6643 89
imp 445 6644
imp 6645 89
imp 6636 6646
imp 6647 89
imp 6648 6552
imp 6635 6649
imp 1117 1476
= 7 598
imp 6652 89
all 6653
imp 6654 89
+ 4507 1
= 6656 598
imp 6657 89
imp 6655 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6258 6663
imp 6664 89
imp 6651 6665
imp 6666 89
imp 1117 4936
= 6493 598
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 2437 6673
imp 6674 89
imp 6258 6675
imp 6676 89
imp 6668 6677
imp 6678 89
imp 6679 2439
imp 6667 6680
all 6681
= 2397 605
imp 6683 89
imp 2396 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 579 6689
imp 6690 89
imp 2392 6691
imp 6692 89
imp 2212 3447
= 2215 605
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 509 6699
imp 6700 89
imp 579 6701
imp 6702 89
imp 6694 6703
imp 6704 89
= 2198 598
imp 6705 6706
imp 6693 6707
all 6708
all 6709
spec 2467 127 2755
spec 6710 17 6711
spec 6682 1 6712
spec 6650 5 6713
mp 6562 6714 2755
mp 6623 6715 2755
subst 6596 127 6591 6609 6716
+ 5511 5
= 1 6595
= 6595 42
refl 2234
law 6721
subst 6720 70 5511 5514 6722
subst 6719 2234 6718 6723 6722
+ 5 5511
= 25 42
spec 15 5 2755
spec 6726 5511 6727
= 2287 25
refl 6590
law 6730
subst 6729 70 5511 5514 6731
subst 6594 6725 6718 6728 6732
subst 6594 6718 2234 6724 6733
subst 6594 2234 6591 6717 6734
mp 6592 6593 6735
intro 6736
mp 2473 6589 6737
intro 6738
mp 6588 2755 6739
intro 6740
gen 6741
mp 6564 6580 6742
intro 6743
dne 6744
intro 6745
gen 6746
gen 6747
gen 6748
mp 2480 6550 6749
intro 6750
imp 2481 2212
+ 2428 1
= 6753 450
imp 6754 89
imp 2437 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 445 6760
imp 6761 89
imp 6752 6762
imp 6763 89
imp 6648 2401
imp 6764 6765
imp 445 6766
imp 6679 2442
imp 6667 6768
imp 6258 6769
all 6770
imp 6706 89
imp 509 6772
imp 6773 89
imp 6705 6774
imp 6693 6775
imp 579 6776
all 6777
all 6778
spec 2461 127 2755
spec 6779 17 6780
spec 6771 5 6781
spec 6767 1 6782
mp 579 6783 6229
mp 2408 6784 2755
mp 2226 6785 2755
mp 2199 2755 2755
intro 6787
intro 6788
mp 2201 6786 6789
intro 6790
dne 6791
mp 2199 2755 6792
intro 6793
= 531 1
mp 2214 2755 2755
intro 6796
intro 6797
mp 2225 2755 6798
intro 6799
dne 6800
mp 2212 6801 2755
spec 3 1 2755
= 531 13
= 434 1
spec 49 5 2755
= 434 5511
subst 6807 17 0 2755 5250
subst 6805 5119 0 6806 6808
refl 2198
law 6810
subst 6804 69 0 6809 6811
subst 6795 2 1 6803 6812
subst 6795 1 127 6802 6813
mp 2199 2755 6814
intro 6815
mp 2532 6794 6816
intro 6817
dne 6818
intro 6819
intro 6820
gen 6821
gen 6822
gen 6823
gen 6824
mp 2468 6751 6825
intro 6826
mp 2405 2755 2755
intro 6828
intro 6829
mp 2407 2755 6830
intro 6831
dne 6832
mp 579 6833 2755
= 531 142
imp 6835 89
imp 2487 6836
imp 6837 89
= 2488 450
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 2487 6843
imp 6844 89
imp 2427 6840
imp 6846 89
+ 5226 1
= 6848 598
imp 6849 89
imp 6655 6850
imp 6851 89
= 127 1
imp 2482 89
imp 6853 6854
+ 2428 5
= 6856 450
imp 6857 89
imp 597 6858
imp 6859 89
= 751 598
imp 6861 89
all 6862
imp 6863 89
+ 5226 17
= 6865 598
imp 6866 89
imp 6864 6867
imp 6868 89
+ 2299 1
= 6870 598
imp 6871 89
imp 6655 6872
imp 6873 89
= 142 5
imp 6875 2445
imp 6876 89
imp 6874 6877
imp 6869 6878
= 648 605
imp 6880 89
all 6881
imp 6882 89
* 598 450
+ 6884 127
= 6885 605
imp 6886 89
imp 6883 6887
imp 6888 89
+ 5734 1
= 6890 605
imp 6891 89
imp 3468 6892
imp 6893 89
= 450 5
imp 6853 89
imp 6895 6896
imp 6897 89
imp 6894 6898
imp 6889 6899
all 6900
= 751 776
imp 6902 89
all 6903
imp 6904 89
* 605 598
+ 6906 17
= 6907 776
imp 6908 89
imp 6905 6909
imp 6910 89
+ 4538 1
= 6912 776
imp 6913 89
imp 3575 6914
imp 6915 89
= 598 5
imp 6917 2445
imp 6918 89
imp 6916 6919
imp 6911 6920
all 6921
all 6922
= 751 809
imp 6924 89
all 6925
imp 6926 89
* 776 127
+ 6928 17
= 6929 809
imp 6930 89
imp 6927 6931
imp 6932 89
= 7 809
imp 6934 89
all 6935
imp 6936 89
+ 6465 1
= 6938 809
imp 6939 89
imp 6937 6940
imp 6941 89
imp 6942 2447
imp 6933 6943
all 6944
all 6945
all 6946
= 2429 909
imp 6948 89
imp 2427 6949
imp 6950 89
= 2438 909
imp 6952 89
imp 2437 6953
imp 6954 89
imp 6955 2447
imp 6951 6956
all 6957
all 6958
all 6959
all 6960
spec 2454 450 2755
spec 6961 142 6962
spec 6947 127 6963
spec 6923 5 6964
spec 6901 1 6965
spec 6879 17 6966
mp 6860 6967 2755
mp 6847 6968 2755
mp 2482 2755 2755
intro 6970
intro 6971
mp 6855 6969 6972
intro 6973
dne 6974
subst 6852 5 17 6975 2755
intro 6976
mp 2427 2755 2755
mp 6839 6978 2755
intro 6979
mp 6847 6977 6980
mp 2433 2755 6981
intro 6982
gen 6983
mp 6841 2755 6984
intro 6985
dne 6986
intro 6987
mp 6842 2755 2755
intro 6989
intro 6990
mp 6844 2755 6991
intro 6992
dne 6993
mp 6842 6988 6994
intro 6995
mp 2487 2755 2755
intro 6997
intro 6998
mp 6844 2755 6999
intro 7000
dne 7001
mp 2487 6996 7002
intro 7003
imp 2481 6282
imp 445 6845
imp 7006 89
imp 7005 7007
mp 7006 2755 2755
intro 7009
intro 7010
mp 7008 2755 7011
intro 7012
dne 7013
mp 445 7014 2755
mp 6845 7004 7015
intro 7016
mp 2398 2755 2755
intro 7018
intro 7019
mp 2400 2755 7020
intro 7021
dne 7022
mp 2398 7017 7023
intro 7024
mp 2396 2755 2755
intro 7026
intro 7027
mp 2400 2755 7028
intro 7029
dne 7030
mp 2396 7025 7031
intro 7032
mp 2401 7033 2755
mp 6838 2755 7034
intro 7035
gen 7036
mp 2403 6834 7037
intro 7038
dne 7039
intro 7040
intro 7041
intro 7042
gen 7043
gen 7044
gen 7045
gen 7046
mp 2462 6827 7047
intro 7048
= 450 208
imp 7050 89
all 7051
spec 423 142 2755
= 317 384
imp 7054 89
all 7055
imp 7056 89
= 317 647
imp 7058 89
all 7059
imp 7060 89
imp 4692 330
imp 7061 7062
imp 123 330
imp 326 7064
all 7065
spec 140 51 2755
spec 7066 183 7067
spec 7063 142 7068
imp 112 321
spec 190 0 2755
spec 7070 17 7071
mp 6222 7072 6224
mp 7057 7069 7073
intro 6978
intro 7075
mp 2432 2755 7076
intro 7077
dne 7078
mp 2427 7074 7079
mp 6258 7053 7080
= 142 17
imp 2443 89
imp 7082 7083
imp 7084 89
= 648 6
imp 7086 89
all 7087
imp 7088 89
* 208 142
+ 7090 127
= 7091 598
imp 7092 89
imp 7089 7093
imp 7094 89
* 208 17
+ 7096 5
= 7097 598
imp 7098 89
imp 188 7099
imp 7100 89
= 128 450
imp 7102 89
all 7103
imp 7104 89
= 2949 127
imp 7106 89
all 7107
imp 7108 89
= 8 598
imp 7110 89
all 7111
imp 7112 89
= 450 1
imp 7113 7114
imp 4863 7115
spec 229 142 2755
spec 7116 17 7117
= 751 183
imp 7119 89
all 7120
imp 7121 89
* 6 127
+ 7123 17
= 7124 605
+ 58 142
= 7126 605
imp 7127 449
imp 7125 7128
imp 7122 7129
+ 282 127
= 7131 776
+ 1418 450
= 7133 776
imp 7134 219
imp 7132 7135
imp 1921 7136
all 7137
+ 4876 142
= 7139 809
= 673 809
imp 7141 219
imp 7140 7142
imp 1587 7143
all 7144
all 7145
= 655 909
= 658 909
imp 7148 219
imp 7147 7149
imp 653 7150
all 7151
all 7152
all 7153
= 655 1050
= 658 1050
imp 7156 219
imp 7155 7157
imp 653 7158
all 7159
all 7160
all 7161
all 7162
spec 667 598 2755
spec 7163 1 7164
spec 7154 5 7165
spec 7146 127 7166
spec 7138 17 7167
spec 7130 142 7168
mp 188 7169 2755
mp 7098 7170 2755
mp 7092 7171 2755
mp 7109 7118 7172
= 917 183
imp 7174 89
all 7175
imp 7176 89
* 6 450
+ 7178 142
= 7179 605
+ 58 17
= 7181 605
imp 7182 7113
imp 7180 7183
imp 7177 7184
= 2761 384
imp 7186 89
all 7187
imp 7188 89
+ 282 450
= 7190 776
+ 1418 127
= 7192 776
imp 7193 219
imp 7191 7194
imp 7189 7195
all 7196
= 1112 647
imp 7198 89
all 7199
imp 7200 89
+ 4876 598
= 7202 809
imp 7203 7142
imp 7201 7204
all 7205
all 7206
spec 7154 127 7165
spec 7207 5 7208
spec 7197 142 7209
spec 7185 17 7210
mp 7089 7211 2755
mp 7092 7212 2755
mp 7098 7213 2755
mp 7105 7173 7214
mp 7082 2755 7215
+ 7090 5
= 7091 7217
+ 1 142
= 7219 42
imp 7220 7082
+ 1 450
= 7222 13
imp 7223 6895
all 7224
spec 46 127 2755
spec 7225 5 7226
spec 7221 7090 7227
= 7179 1
= 605 1
= 7124 7181
refl 142
law 7232
subst 4936 142 17 7215 7233
refl 7097
law 7235
subst 7231 17 142 7234 7236
= 1 7124
subst 7238 7097 598 2755 7236
subst 7230 7097 7217 7237 7239
subst 7229 598 7217 7240 2755
mp 7218 7228 7241
mp 2443 7216 7242
intro 7243
intro 7244
mp 7098 2755 2755
intro 7246
intro 7247
mp 7100 2755 7248
intro 7249
dne 7250
mp 7098 7245 7251
intro 7252
mp 188 2755 2755
intro 7254
intro 7255
mp 7100 2755 7256
intro 7257
dne 7258
mp 188 7253 7259
intro 7260
+ 4495 17
= 7262 605
imp 7263 89
imp 6204 7264
imp 7265 89
subst 7266 450 208 2755 2755
mp 7101 7261 7267
intro 7268
mp 7092 2755 2755
intro 7270
intro 7271
mp 7094 2755 7272
intro 7273
dne 7274
mp 7092 7269 7275
intro 7276
mp 7089 2755 2755
intro 7278
intro 7279
mp 7094 2755 7280
intro 7281
dne 7282
mp 7089 7277 7283
intro 7284
+ 5888 142
= 7286 605
imp 7287 89
imp 3497 7288
imp 7289 89
subst 7290 450 208 2755 2755
mp 7095 7285 7291
mp 7085 2755 7292
intro 7293
gen 7294
mp 7052 7081 7295
intro 7296
dne 7297
intro 7298
intro 7299
gen 7300
gen 7301
gen 7302
gen 7303
gen 7304
gen 7305
mp 2455 7049 7306
intro 7307
= 2198 142
imp 7309 89
imp 509 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 330 7318
spec 2210 5 2755
spec 7319 1 7320
mp 330 7321 5182
imp 6564 89
imp 2481 206
imp 2442 89
all 7325
imp 7326 89
imp 445 7327
imp 7328 89
imp 7324 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
spec 7332 5 2755
imp 2401 6764
imp 2442 6667
all 7337
imp 6774 6693
all 7339
all 7340
spec 2412 127 2755
spec 7341 17 7342
spec 7338 5 7343
spec 7336 1 7344
mp 2202 7345 2755
mp 2408 7335 7346
intro 7347
mp 7334 2755 7348
intro 7349
gen 7350
mp 2204 2755 7351
intro 7352
dne 7353
mp 7323 2755 7354
intro 7355
gen 7356
mp 2207 7322 7357
intro 7358
dne 7359
mp 2421 2755 7360
intro 7361
imp 206 905
* 5 0
+ 7364 1
= 7365 17
imp 7366 89
imp 465 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 330 7372
imp 7373 89
imp 7363 7374
imp 7375 89
spec 2419 0 2755
mp 7363 2755 4666
imp 330 5172
spec 204 0 2755
spec 7379 1 7380
mp 330 7381 2755
mp 5171 7382 5100
intro 7383
dne 7384
intro 7385
mp 7373 7378 7386
intro 7387
mp 7376 7377 7388
intro 7389
mp 2421 2755 7390
intro 7391
mp 207 7362 7392
intro 7393
dne 7394
gen 7395
gen 7396
mp 2423 7308 7397
intro 7398
spec 7379 17 7380
= 317 183
imp 7401 89
all 7402
imp 7403 89
imp 201 330
imp 7404 7405
spec 7066 208 7067
spec 7406 17 7407
spec 7070 1 7071
mp 112 7409 5177
mp 321 7408 7410
mp 2201 2755 6233
intro 7412
dne 7413
mp 509 7411 7414
mp 579 7400 7415
subst 2213 17 0 2755 3360
mp 6217 7416 7417
intro 7418
dne 7419
intro 7420
mp 2392 2755 7421
spec 2402 1 2755
mp 2202 7423 2755
intro 7424
intro 7425
mp 2405 7422 7426
intro 7427
intro 7428
gen 7429
gen 7430
gen 7431
gen 7432
mp 2413 7399 7433
intro 7434
+ 127 69
+ 0 70
= 7436 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
spec 2297 1 2755
spec 2296 5 7445
+ 142 69
= 7447 7437
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
+ 142 70
= 7436 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
+ 142 163
+ 450 339
= 7463 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
+ 450 163
+ 17 339
= 7472 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
= 7463 7473
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7480 7487
imp 7471 7488
+ 450 2332
= 7490 2344
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
= 7490 2335
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 2342 7504
imp 7497 7505
all 7506
spec 2330 1 2755
spec 2329 5 7508
spec 7507 17 7509
spec 7489 0 7510
+ 127 70
= 7447 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
= 2287 7464
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7480 7526
spec 2354 1 2755
spec 2353 17 7528
spec 7527 5 7529
= 70 450
imp 7531 89
all 7532
imp 7533 89
+ 450 5734
+ 17 3824
= 7535 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 7480
imp 7534 7544
= 339 598
imp 7546 89
all 7547
imp 7548 89
+ 127 4538
+ 17 3833
= 7550 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 2342
imp 7549 7559
all 7560
spec 2364 1 2755
spec 2363 127 7562
spec 7561 17 7563
spec 7545 5 7564
mp 2374 2755 2755
intro 7566
intro 7567
mp 2376 2755 7568
intro 7569
dne 7570
mp 583 2755 2755
intro 7572
intro 7573
mp 2373 7571 7574
intro 7575
dne 7576
mp 583 7565 7577
mp 2309 7578 2755
mp 7519 7530 7579
mp 7462 7511 7580
spec 2367 1 2755
spec 2366 17 7582
mp 502 2755 2755
intro 7584
intro 7585
mp 2376 2755 7586
intro 7587
dne 7588
mp 502 7583 7589
mp 7454 7581 7590
mp 7444 7446 7591
mp 369 2755 7592
mp 583 2755 7577
imp 2549 502
imp 454 7595
all 7596
imp 7597 89
imp 7534 7598
imp 7599 89
imp 7600 89
imp 5526 7601
mp 7600 2755 2755
intro 7603
intro 7604
mp 7602 2755 7605
intro 7606
dne 7607
mp 7597 2755 2755
intro 7609
intro 7610
mp 7599 7608 7611
intro 7612
dne 7613
spec 7596 1 7614
+ 450 69
= 7616 7437
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
spec 2296 127 7445
= 7616 7455
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
+ 598 163
= 7632 7464
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
= 7632 7473
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7480 7646
imp 7639 7647
+ 605 2332
= 7649 2344
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
= 7649 2335
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 2342 7663
imp 7656 7664
all 7665
spec 2329 127 7508
spec 7666 17 7667
spec 7648 0 7668
+ 450 70
= 7447 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
spec 7527 127 7529
= 70 598
imp 7679 89
all 7680
imp 7681 89
= 6445 7551
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 7480
imp 7682 7690
= 339 605
imp 7692 89
all 7693
imp 7694 89
+ 127 6465
+ 17 6467
= 7696 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 2342
imp 7695 7705
all 7706
spec 2363 142 7562
spec 7707 17 7708
spec 7691 127 7709
mp 454 7710 2755
+ 142 3824
= 7535 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
+ 598 4538
= 7720 7551
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
+ 17 4538
+ 598 3833
= 7728 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7727 7736
+ 17 6465
= 7738 6468
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7704 7745
all 7746
spec 2354 142 2755
spec 7747 127 7748
spec 7737 17 7749
mp 7719 7750 2755
mp 6442 7711 7751
mp 7677 7678 7752
mp 7631 7669 7753
mp 502 7583 2755
mp 7454 7754 7755
mp 7623 7624 7756
mp 583 7615 7757
mp 454 7758 2755
intro 7759
intro 7760
gen 7761
mp 2379 7594 7762
intro 7763
mp 2382 7593 7764
intro 7765
intro 7766
intro 7767
gen 7768
gen 7769
gen 7770
gen 7771
mp 2391 7435 7772
intro 7773
+ 0 2334
= 2333 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
+ 17 6597
= 7783 2288
imp 7784 89
all 7785
imp 7786 89
spec 7780 0 2755
+ 5 5192
= 7789 7437
spec 7785 1 2755
= 7783 1
+ 0 163
= 1 7793
= 7793 1
+ 0 5511
spec 3 5511 2755
= 7793 2
refl 7437
law 7799
subst 7798 70 5511 5514 7800
subst 7795 7796 5511 7797 7801
subst 7794 7437 5511 7802 7800
subst 5185 5511 7437 7803 5514
subst 2444 70 7437 7804 5201
add0 5
law 7806
= 7783 25
refl 7789
law 7809
subst 7808 5192 0 5194 7810
subst 7792 4653 5 7807 7811
subst 7792 5 7437 7805 7812
mp 7790 7791 7813
intro 7814
mp 7787 7788 7815
intro 7816
mp 7782 2755 7817
intro 7818
gen 7819
mp 2165 2755 7820
intro 7821
dne 7822
intro 7823
gen 7824
gen 7825
mp 2368 7774 7826
intro 7827
+ 127 3824
= 6434 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
+ 142 3833
= 6445 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
+ 598 6465
+ 450 6467
= 7845 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
* 605 434
+ 450 7854
= 7855 7837
imp 7856 89
all 7857
imp 7858 89
spec 7851 69 2755
* 598 69
+ 142 7861
+ 127 4536
= 7862 7863
spec 7857 70 2755
= 7855 1
* 4527 5
+ 142 7867
* 605 127
* 7869 17
+ 450 7870
= 7871 1
+ 450 4527
= 7873 1
= 6434 1
+ 127 4535
* 7869 5
+ 142 7877
= 7878 1
* 1 4520
+ 7880 127
* 605 163
+ 142 7882
= 1 7883
= 7883 1
+ 127 7880
= 143 7219
spec 15 127 2755
spec 7887 7880 7888
= 7883 143
= 7882 1
* 598 5511
* 605 5618
= 7893 1
* 1 4527
* 5 7869
= 7896 59
* 1 605
= 3833 7898
spec 66 598 2755
spec 7899 17 7900
refl 7895
law 7902
subst 7897 4527 4520 7901 7903
* 4493 17
* 5 605
* 7906 1
* 5 3833
= 7907 7908
spec 85 598 6006
spec 7909 17 7910
* 3824 17
* 4538 127
= 7913 4495
spec 7899 1 7900
refl 7912
law 7916
subst 7914 3824 4493 7915 7917
= 1 7913
* 6465 1
* 776 59
= 7920 7921
all 7922
spec 86 598 2755
spec 7923 1 7924
spec 4541 17 7925
subst 7919 7912 7892 7926 7917
subst 7894 7912 7905 7918 7927
subst 7894 7905 7895 7911 7928
subst 7894 7895 7880 7904 7929
= 7882 3833
refl 4536
law 7932
subst 7931 70 5511 5514 7933
subst 7891 7892 7880 7930 7934
refl 7863
law 7936
subst 7890 4536 7880 7935 7937
subst 7885 7886 7881 7889 7938
subst 7884 7863 7881 7939 7937
= 7878 143
= 7877 1
* 127 605
* 7943 5
= 7944 1
* 17 4493
* 127 7906
= 7947 1
* 5511 598
spec 6034 598 6035
* 70 598
* 163 605
= 7952 7898
refl 7951
law 7954
subst 7953 70 5511 5514 7955
= 1 7952
spec 4488 598 6045
subst 7957 7951 7946 7958 7955
subst 7948 7951 7949 7956 7959
subst 7948 7949 7880 7950 7960
* 127 4538
= 7962 339
refl 4522
law 7964
subst 7963 3824 4493 7915 7965
* 7943 1
* 127 3833
= 7967 7968
spec 6043 598 6044
spec 7969 1 7970
subst 7945 4522 7946 7966 7971
subst 7945 7946 7880 7961 7972
= 7877 64
refl 4535
law 7975
subst 7974 4527 4520 7901 7976
subst 7942 4521 7880 7973 7977
refl 7876
law 7979
subst 7941 4535 7880 7978 7980
subst 7879 7886 7881 7889 7981
subst 7879 7881 7863 7940 7982
+ 142 64
= 6434 7984
= 1 7869
refl 4527
law 7987
subst 7986 4527 450 2755 7988
refl 2302
law 7990
subst 7985 450 4527 7989 7991
subst 7875 7876 7863 7983 7992
subst 7874 2302 7863 7993 2755
+ 450 5511
= 7871 7995
refl 7868
law 7997
subst 7996 4527 450 2755 7998
subst 7872 2300 7863 7994 7999
* 5 4520
+ 8001 142
= 1 7871
+ 142 8001
= 2949 7222
spec 15 142 2755
spec 8005 8001 8006
= 7871 2949
= 7870 1
* 4520 5
* 7943 17
= 8011 1
* 5 598
* 17 8013
* 17 605
* 127 8015
= 8016 1
* 4481 598
spec 4485 598 4491
* 69 598
* 434 605
= 8021 7898
refl 8020
law 8023
subst 8022 69 4481 4498 8024
= 1 8021
= 2523 5983
spec 6043 5 6044
spec 8027 598 8028
subst 8026 8020 8014 8029 8024
subst 8017 8020 8018 8025 8030
subst 8017 8018 8001 8019 8031
* 17 5734
* 605 17
* 127 8034
= 8035 339
spec 7899 5 7900
refl 8033
law 8038
subst 8036 5734 8013 8037 8039
spec 7969 5 7970
subst 8012 8033 8014 8040 8041
subst 8012 8014 8001 8032 8042
= 7870 5511
refl 7867
law 8045
subst 8044 4527 4520 7901 8046
subst 8009 8010 8001 8043 8047
subst 8008 7867 8001 8048 7998
subst 7872 8004 8002 8007 8049
subst 8003 7868 8002 8050 7998
= 7855 2949
= 7854 1
* 598 4481
* 605 2569
= 8055 1
* 5 4527
* 17 7869
= 8058 70
refl 8057
law 8060
subst 8059 4527 4520 7901 8061
* 8013 17
* 8015 1
* 17 3833
= 8064 8065
spec 4489 598 4490
spec 8066 17 8067
* 5734 17
* 8034 127
= 8070 4495
refl 8069
law 8072
subst 8071 5734 8013 8037 8073
= 1 8070
* 8034 1
* 605 70
= 8076 8077
spec 7923 5 7924
spec 8078 17 8079
subst 8075 8069 8054 8080 8073
subst 8056 8069 8063 8074 8081
subst 8056 8063 8057 8068 8082
subst 8056 8057 8001 8062 8083
= 7854 3833
refl 7861
law 8086
subst 8085 69 4481 4498 8087
subst 8053 8054 8001 8084 8088
refl 7862
law 8090
subst 8052 7861 8001 8089 8091
subst 7866 8004 8002 8007 8092
subst 7866 8002 7868 8051 8093
subst 7866 7868 7863 8000 8094
mp 7864 7865 8095
intro 8096
mp 7859 7860 8097
intro 8098
mp 7853 2755 8099
intro 8100
gen 8101
mp 2305 2755 8102
intro 8103
dne 8104
mp 7844 2755 8105
intro 8106
gen 8107
mp 2308 2755 8108
intro 8109
dne 8110
mp 7836 2755 8111
intro 8112
gen 8113
mp 2358 2755 8114
intro 8115
dne 8116
intro 8117
intro 8118
gen 8119
gen 8120
gen 8121
gen 8122
mp 2365 7828 8123
intro 8124
spec 6440 1 2755
= 2335 2333
spec 6428 5 2755
+ 142 4507
= 1 8129
refl 2333
law 8131
subst 8130 2333 2335 2755 8132
mp 8127 8128 8133
intro 8134
mp 6430 8126 8135
intro 8136
mp 6442 2755 8137
intro 8138
gen 8139
mp 2338 2755 8140
intro 8141
dne 8142
mp 6433 2755 8143
intro 8144
gen 8145
mp 2341 2755 8146
intro 8147
dne 8148
intro 8149
gen 8150
gen 8151
gen 8152
mp 2355 8125 8153
intro 8154
= 7535 7829
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
= 7720 7837
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
+ 605 6465
= 8170 7846
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
* 809 5
+ 776 8178
+ 598 3684
= 8179 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
* 776 148
+ 605 8188
= 8189 7846
imp 8190 89
all 8191
imp 8192 89
spec 8185 150 2755
* 605 150
+ 598 8195
* 605 25
+ 142 8197
= 8196 8198
spec 8191 25 2755
= 8189 1
+ 598 7869
+ 8202 4538
* 776 142
+ 605 8204
* 776 17
+ 8205 8206
= 8207 1
+ 450 8034
+ 8209 4538
+ 598 6928
+ 8211 8206
= 8212 1
+ 6445 8034
+ 598 8206
+ 8215 6928
= 8216 1
+ 7837 8034
+ 450 6465
+ 8219 6928
= 8220 1
+ 8015 142
+ 7898 8222
* 776 150
+ 450 8224
= 1 8225
= 8225 1
+ 7898 8015
+ 142 8228
* 5 776
* 127 776
+ 8230 8231
+ 450 8232
= 8233 1
+ 142 8015
+ 7898 8235
+ 450 8231
+ 8230 8237
+ 8230 1
= 8238 8239
spec 8005 8015 8006
refl 8236
law 8242
subst 8240 8235 8222 8241 8243
+ 450 8239
+ 8230 2949
= 8245 8246
+ 598 8
+ 5 1119
= 8248 8249
all 8250
spec 34 142 2755
spec 8251 7898 8252
spec 8247 8015 8253
subst 8234 8236 8223 8244 8254
= 8225 2949
= 8224 1
* 605 42
+ 5 127
* 776 8259
= 8260 1
+ 3833 8034
+ 6465 6928
= 8263 1
+ 7898 8034
+ 8230 6928
= 8266 8239
* 1 776
= 6467 8268
spec 66 605 2755
spec 8269 17 8270
refl 8265
law 8272
subst 8267 8034 8015 8271 8273
+ 1 6928
= 8263 8275
spec 8269 1 8270
refl 8262
law 8278
subst 8276 3833 7898 8277 8279
subst 8264 8265 8228 8274 8280
* 776 8
+ 6465 6467
= 8282 8283
* 809 8
+ 8178 3684
= 8285 8286
all 8287
spec 74 605 2755
spec 8288 1 8289
spec 8284 17 8290
subst 8261 8262 8228 8281 8291
= 8224 6467
+ 1 127
= 128 8294
spec 15 17 2755
spec 8295 1 8296
refl 8197
law 8298
subst 8293 25 42 8297 8299
subst 8257 8258 8228 8292 8300
refl 8198
law 8302
subst 8256 8197 8228 8301 8303
subst 8227 8229 8223 8255 8304
subst 8226 8198 8223 8305 8303
+ 7898 142
+ 8307 8015
+ 8230 450
+ 8309 8231
= 8310 1
+ 8309 1
= 8312 8246
* 17 809
+ 8314 5
+ 8315 1
+ 8314 8
= 8316 8317
all 8318
spec 23 7898 2755
spec 8319 142 8320
spec 8313 8015 8321
subst 8311 8236 8223 8244 8322
+ 8307 8034
+ 8309 6928
= 8325 8312
refl 8324
law 8327
subst 8326 8034 8015 8271 8328
= 8220 8275
= 8219 1
+ 142 7898
spec 8005 7898 8006
= 8219 2949
refl 7837
law 8335
subst 8334 3833 7898 8277 8336
subst 8331 8332 8307 8333 8337
refl 8218
law 8339
subst 8330 7837 8307 8338 8340
subst 8221 8324 8308 8329 8341
subst 8221 8308 8223 8323 8342
subst 8221 8223 8198 8306 8343
= 8216 8275
refl 8214
law 8346
subst 8345 6445 7837 2755 8347
subst 8217 8218 8198 8344 8348
+ 8015 450
+ 7906 8350
= 1 8216
+ 7906 450
+ 8353 8015
* 17 776
+ 8355 598
+ 8356 8231
= 8357 1
+ 450 8015
+ 7906 8359
+ 598 8231
+ 8355 8361
+ 8355 1
= 8362 8363
+ 1 598
= 1119 8365
spec 15 450 2755
spec 8366 8015 8367
refl 8360
law 8369
subst 8364 8359 8350 8368 8370
+ 8356 1
+ 8355 1119
= 8372 8373
* 127 809
+ 8375 5
+ 8376 1
+ 8375 8
= 8377 8378
all 8379
spec 23 7906 2755
spec 8380 450 8381
spec 8374 8015 8382
subst 8358 8360 8351 8371 8383
+ 8353 8034
+ 8356 6928
= 8386 8372
refl 8385
law 8388
subst 8387 8034 8015 8271 8389
= 8215 1
+ 450 7906
spec 8366 7906 8367
= 8215 1119
spec 8269 5 8270
refl 6445
law 8396
subst 8394 4538 7906 8395 8397
subst 8391 8392 8353 8393 8398
subst 8345 6445 8353 8399 8347
subst 8217 8385 8354 8390 8400
subst 8217 8354 8351 8384 8401
subst 8352 8214 8351 8402 8347
+ 8350 7906
+ 8231 598
+ 8405 8355
= 8406 1
+ 8015 8353
+ 8231 8363
+ 8231 1
+ 8355 8410
= 8409 8411
* 142 809
+ 8413 8
+ 8413 1
+ 5 8415
= 8414 8416
all 8417
spec 34 8015 2755
spec 8418 7906 8419
spec 8412 450 8420
+ 8015 8392
+ 598 8355
+ 8231 8423
= 8424 8410
refl 8422
law 8426
subst 8425 8392 8353 8393 8427
+ 8405 1
+ 8231 1119
= 8429 8430
+ 8413 5
+ 8432 1
= 8433 8414
all 8434
spec 23 8015 2755
spec 8435 450 8436
spec 8431 7906 8437
subst 8407 8422 8408 8428 8438
subst 8407 8408 8351 8421 8439
+ 8350 4538
+ 8405 8206
= 8442 8429
refl 8441
law 8444
subst 8443 4538 7906 8395 8445
+ 1 8206
= 8212 8447
= 8211 1
= 8211 1119
refl 8209
law 8451
subst 8450 8034 8015 8271 8452
subst 8449 8359 8350 8368 8453
refl 8210
law 8455
subst 8448 8209 8350 8454 8456
subst 8213 8441 8404 8446 8457
subst 8213 8404 8351 8440 8458
subst 8213 8351 8214 8403 8459
subst 8213 8214 8198 8349 8460
= 8207 8447
refl 8203
law 8463
subst 8462 8202 8209 2755 8464
subst 8208 8210 8198 8461 8465
+ 7943 598
+ 7906 8467
= 1 8207
+ 8467 7906
* 142 776
+ 8471 605
+ 8472 8355
= 8473 1
+ 7906 598
+ 7943 8475
+ 8471 8363
+ 8471 1
+ 8355 8478
= 8477 8479
* 450 809
+ 8481 8
+ 8481 1
+ 5 8483
= 8482 8484
all 8485
spec 34 7943 2755
spec 8486 7906 8487
spec 8480 598 8488
+ 598 7906
+ 7943 8490
+ 605 8355
+ 8471 8492
= 8493 8478
+ 1 605
= 2840 8495
spec 15 598 2755
spec 8496 7906 8497
refl 8491
law 8499
subst 8494 8490 8475 8498 8500
+ 8472 1
+ 8471 2840
= 8502 8503
+ 8481 5
+ 8505 1
= 8506 8482
all 8507
spec 23 7943 2755
spec 8508 598 8509
spec 8504 7906 8510
subst 8474 8491 8476 8501 8511
subst 8474 8476 8468 8489 8512
+ 8467 4538
+ 8472 8206
= 8515 8502
refl 8514
law 8517
subst 8516 4538 7906 8395 8518
= 8205 1
+ 598 7943
spec 8496 7943 8497
= 8205 2840
spec 8269 127 8270
refl 8202
law 8525
subst 8523 7869 7943 8524 8526
subst 8520 8521 8467 8522 8527
subst 8462 8202 8467 8528 8464
subst 8208 8514 8470 8519 8529
subst 8208 8470 8468 8513 8530
subst 8469 8203 8468 8531 8464
+ 7906 7943
+ 598 8533
+ 8355 8471
+ 605 8535
= 8536 1
+ 7906 8521
+ 605 8471
+ 8355 8539
= 8540 8363
refl 8538
law 8542
subst 8541 8521 8467 8522 8543
+ 605 8363
+ 8355 2840
= 8545 8546
+ 776 8
+ 5 3014
= 8548 8549
all 8550
spec 34 598 2755
spec 8551 7906 8552
spec 8547 7943 8553
subst 8537 8538 8468 8544 8554
= 8189 2840
= 8188 1
* 605 8259
+ 17 142
* 776 8559
= 8560 1
+ 4538 7869
+ 8206 8204
= 8563 1
+ 7906 7869
+ 8355 8204
= 8566 8363
refl 8565
law 8568
subst 8567 7869 7943 8524 8569
+ 1 8204
= 8563 8571
refl 8562
law 8573
subst 8572 4538 7906 8395 8574
subst 8564 8565 8533 8570 8575
* 776 25
+ 8206 6467
= 8577 8578
spec 8288 5 8289
spec 8579 127 8580
subst 8561 8562 8533 8576 8581
= 8188 6467
spec 7887 5 7888
refl 8195
law 8585
subst 8583 150 8259 8584 8586
subst 8557 8558 8533 8582 8587
refl 8196
law 8589
subst 8556 8195 8533 8588 8590
subst 8201 8534 8468 8555 8591
subst 8201 8468 8203 8532 8592
subst 8201 8203 8198 8466 8593
mp 8199 8200 8594
intro 8595
mp 8193 8194 8596
intro 8597
mp 8187 2755 8598
intro 8599
gen 8600
mp 7840 2755 8601
intro 8602
dne 8603
mp 8177 2755 8604
intro 8605
gen 8606
mp 7843 2755 8607
intro 8608
dne 8609
mp 8169 2755 8610
intro 8611
gen 8612
mp 2305 2755 8613
intro 8614
dne 8615
mp 8162 2755 8616
intro 8617
gen 8618
mp 2308 2755 8619
intro 8620
dne 8621
intro 8622
intro 8623
gen 8624
gen 8625
gen 8626
gen 8627
mp 2331 8155 8628
intro 8629
+ 127 161
= 2334 8631
imp 8632 89
all 8633
imp 8634 89
= 2334 161
imp 8636 89
all 8637
imp 8638 89
+ 142 5
= 2301 8640
imp 8641 89
all 8642
imp 8643 89
= 2301 142
imp 8645 89
all 8646
imp 8647 89
imp 8644 8648
imp 4709 8649
= 3824 18
imp 8651 89
all 8652
imp 8653 89
= 3824 17
imp 8655 89
all 8656
imp 8657 89
imp 8654 8658
imp 4719 8659
all 8660
spec 2285 127 2755
spec 8661 17 8662
spec 8650 163 8663
= 163 163
spec 8637 5 2755
refl 163
law 8667
mp 8665 8666 8668
intro 8669
mp 8639 8664 8670
= 339 2287
spec 8633 1 2755
= 2332 1
= 1 8631
refl 2287
law 8676
subst 8675 2287 2288 2755 8677
+ 0 2332
= 1 8679
= 8679 1
+ 0 4495
spec 3 4495 2755
= 8679 2
refl 2288
law 8685
subst 8684 339 4495 6012 8686
subst 8681 8682 4495 8683 8687
subst 8680 2288 4495 8688 8686
subst 8674 4495 2288 8689 6012
subst 8674 2288 2287 8678 8690
mp 8672 8673 8691
intro 8692
mp 8635 8671 8693
mp 2359 2755 8694
intro 8695
gen 8696
mp 2291 2755 8697
intro 8698
dne 8699
mp 343 2755 8700
intro 8701
gen 8702
mp 2294 2755 8703
intro 8704
dne 8705
intro 8706
gen 8707
gen 8708
mp 2298 8630 8709
intro 8710
+ 5 17
= 339 8712
imp 8713 89
all 8714
imp 8715 89
= 2334 18
imp 8717 89
all 8718
imp 8719 89
imp 8720 4873
imp 4683 8721
= 2301 18
imp 8723 89
all 8724
imp 8725 89
imp 8726 4709
imp 5238 8727
all 8728
spec 2280 17 2755
spec 8729 1 8730
spec 8722 5 8731
mp 2170 8732 2755
spec 6726 1 6727
subst 4873 8 13 8734 2755
mp 8716 8733 8735
intro 8736
intro 8737
gen 8738
gen 8739
gen 8740
mp 2286 8711 8741
intro 8742
+ 127 17
= 2334 8744
imp 8745 89
all 8746
= 2301 127
imp 8748 89
all 8749
imp 8750 89
+ 907 1
= 8752 142
imp 8753 89
all 8754
imp 8755 89
spec 102 142 2755
subst 4719 0 17 7417 8757
intro 8758
= 128 0
imp 8760 89
all 8761
imp 8762 89
spec 2186 17 2755
+ 127 142
+ 8765 1
+ 0 142
= 8766 8767
imp 8768 89
all 8769
imp 8770 89
+ 8640 1
+ 0 5
= 8772 8773
imp 8774 89
all 8775
imp 8776 89
= 143 0
imp 8778 89
all 8779
imp 8780 89
imp 8777 8781
+ 561 1
= 8783 18
imp 8784 89
all 8785
imp 8786 89
imp 8787 5157
all 8788
spec 181 17 2755
spec 8789 0 8790
spec 8782 127 8791
= 8752 8767
imp 8793 89
all 8794
imp 8795 89
= 8766 907
imp 8797 89
all 8798
imp 8799 89
+ 142 450
+ 8801 1
= 8802 1701
imp 8803 89
all 8804
imp 8805 89
+ 1701 1
= 8807 5
imp 8808 89
all 8809
imp 8810 89
= 8802 5
imp 8812 89
all 8813
imp 8814 89
imp 8811 8815
imp 8806 8816
+ 450 598
+ 8818 1
= 8819 17
imp 8820 89
all 8821
imp 8822 89
= 8819 5
imp 8824 89
all 8825
imp 8826 89
imp 123 8827
imp 8823 8828
all 8829
+ 17 127
spec 140 8831 2755
spec 8830 8744 8832
spec 8817 1248 8833
= 8831 8744
= 8765 1
imp 8836 8815
spec 125 8831 2755
spec 8837 8744 8838
= 1 907
spec 7887 17 7888
refl 8744
law 8842
subst 8840 8744 8831 8841 8843
mp 8835 8839 8844
mp 8800 8834 8845
= 143 8767
imp 8847 89
all 8848
imp 8849 89
= 8807 450
imp 8851 89
all 8852
imp 8853 89
imp 3509 8811
imp 8854 8855
+ 598 450
+ 8857 1
= 8858 17
imp 8859 89
all 8860
imp 8861 89
= 8858 5
imp 8863 89
all 8864
imp 8865 89
imp 123 8866
imp 8862 8867
all 8868
spec 140 8744 2755
spec 8869 127 8870
spec 8856 1248 8871
mp 8756 8872 2755
= 127 1248
= 142 1
imp 8875 3509
spec 125 127 2755
spec 8876 1248 8877
= 1 8767
spec 3 127 2755
refl 1248
law 8881
subst 8879 1248 127 8880 8882
mp 8874 8878 8883
mp 8850 8873 8884
mp 8796 8846 8885
mp 8771 8792 8886
mp 8763 8764 8887
mp 2212 8759 8888
intro 8889
= 6870 142
imp 8891 89
all 8892
imp 8893 89
= 8752 2299
imp 8895 89
all 8896
imp 8897 89
= 8807 4527
imp 8899 89
all 8900
imp 8901 89
+ 4527 1
= 8903 5
imp 8904 89
all 8905
imp 8906 89
imp 8907 8811
imp 8902 8908
spec 8869 2334 8870
spec 8909 127 8910
= 8744 2334
= 907 1
imp 8913 8811
spec 125 8744 2755
spec 8914 2334 8915
= 1 2299
refl 2334
law 8918
subst 8917 2334 8744 2755 8919
mp 8912 8916 8920
mp 8898 8911 8921
= 6656 142
imp 8923 89
all 8924
imp 8925 89
= 6870 4507
imp 8927 89
all 8928
imp 8929 89
= 8903 4509
imp 8931 89
all 8932
imp 8933 89
+ 4509 1
= 8935 5
imp 8936 89
all 8937
imp 8938 89
imp 8939 8907
imp 8934 8940
+ 7869 1
= 8942 17
imp 8943 89
all 8944
imp 8945 89
= 8942 5
imp 8947 89
all 8948
imp 8949 89
imp 123 8950
imp 8946 8951
all 8952
spec 140 2334 2755
spec 8953 2332 8954
spec 8941 127 8955
= 2949 450
imp 8957 89
all 8958
imp 8959 89
= 1119 598
imp 8961 89
all 8962
imp 8963 89
= 8903 5734
imp 8965 89
all 8966
imp 8967 89
imp 123 8968
imp 8964 8969
= 2840 605
imp 8971 89
all 8972
imp 8973 89
+ 8034 1
= 8975 4538
imp 8976 89
all 8977
imp 8978 89
imp 123 8979
imp 8974 8980
all 8981
= 3014 127
imp 8983 89
all 8984
imp 8985 89
+ 8206 1
= 8987 163
imp 8988 89
all 8989
imp 8990 89
imp 123 8991
imp 8986 8992
all 8993
all 8994
spec 172 142 2755
spec 8995 142 8996
spec 8982 1 8997
spec 8970 5 8998
spec 107 142 2755
mp 8960 8999 9000
mp 219 9001 4617
mp 8930 8956 9002
= 2332 127
= 4507 1
imp 9005 8939
spec 125 2332 2755
spec 9006 127 9007
mp 9004 9008 2755
mp 8926 9003 9009
mp 8894 8922 9010
mp 8756 8890 9011
mp 8751 2755 9012
intro 9013
spec 3826 1 2755
= 6426 907
+ 1 5734
= 9017 7219
= 5734 142
imp 9018 9019
+ 1 8034
= 9021 13
= 8034 5
imp 9022 9023
all 9024
spec 46 2301 2755
spec 9025 127 9026
spec 9020 142 9027
= 7535 1
+ 4507 2301
+ 4509 5734
= 9031 1
* 450 25
* 598 150
= 9034 1
= 9034 3824
refl 9033
law 9037
subst 9036 25 5 2755 9038
subst 9035 2299 907 2755 9039
= 1 9034
* 598 128
+ 4509 3824
= 9042 9043
* 605 8
+ 4538 3833
= 9045 9046
all 9047
spec 74 450 2755
spec 9048 17 9049
spec 9044 1 9050
subst 9041 9033 9030 9051 9038
subst 9032 9033 907 9040 9052
= 7535 9017
= 1 4509
refl 4507
law 9056
subst 9055 4507 142 2755 9057
refl 6426
law 9059
subst 9054 142 4507 9058 9060
subst 9029 9030 907 9053 9061
mp 9016 9028 9062
mp 8748 9015 9063
intro 9064
mp 3828 2755 9065
intro 9066
gen 9067
mp 122 2755 9068
intro 9069
dne 9070
mp 8751 2755 9071
intro 9072
mp 215 9014 9073
intro 9074
dne 9075
mp 8751 2755 9076
intro 9077
gen 9078
mp 8747 2755 9079
intro 9080
dne 9081
mp 4683 2755 9082
intro 9083
gen 9084
mp 342 2755 9085
intro 9086
dne 9087
intro 9088
intro 9089
gen 9090
gen 9091
gen 9092
mp 2281 8743 9093
intro 9094
mp 2256 2755 2755
intro 9096
intro 9097
mp 2258 2755 9098
intro 9099
dne 9100
mp 369 2755 2755
intro 9102
intro 9103
mp 2255 9101 9104
intro 9105
dne 9106
mp 369 2755 9107
mp 2258 2755 7586
intro 9109
dne 9110
mp 502 2755 9111
imp 583 502
imp 454 9113
all 9114
imp 9115 89
imp 5319 9116
imp 9117 89
imp 9118 89
imp 5526 9119
mp 9118 2755 2755
intro 9121
intro 9122
mp 9120 2755 9123
intro 9124
dne 9125
mp 9115 2755 2755
intro 9127
intro 9128
mp 9117 9126 9129
intro 9130
dne 9131
spec 9114 1 9132
mp 583 9133 2755
mp 502 9134 2755
intro 9135
intro 9136
gen 9137
mp 2262 9112 9138
intro 9139
mp 2265 9108 9140
intro 9141
intro 9142
gen 9143
gen 9144
gen 9145
mp 2272 9095 9146
intro 9147
imp 2226 89
all 9149
imp 9150 89
imp 6648 89
all 9152
imp 9153 89
spec 9152 1 2755
imp 2401 6648
imp 2442 6679
all 9157
imp 6774 6705
all 9159
all 9160
spec 2230 127 2755
spec 9161 17 9162
spec 9158 5 9163
spec 9156 1 9164
mp 2202 9165 2755
mp 2226 9155 9166
intro 9167
mp 9154 2755 9168
intro 9169
gen 9170
mp 2204 2755 9171
intro 9172
dne 9173
mp 9151 2755 9174
intro 9175
gen 9176
mp 2207 7322 9177
intro 9178
dne 9179
mp 2248 2755 9180
intro 9181
= 5 5
imp 206 9183
+ 59 17
= 9185 17
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 201 9190
imp 9191 89
imp 330 9192
imp 9193 89
imp 9184 9194
imp 9195 89
spec 2246 5 2755
intro 5080
mp 9184 2755 9198
mp 9193 9199 7386
intro 9200
mp 9196 9197 9201
intro 9202
mp 2248 2755 9203
intro 9204
mp 207 9182 9205
intro 9206
dne 9207
gen 9208
gen 9209
mp 2250 9148 9210
intro 9211
mp 2214 2755 7421
mp 509 2755 7414
spec 2217 5 2755
mp 2201 2755 6789
intro 9216
dne 9217
mp 2199 9215 9218
intro 9219
mp 2219 9214 9220
intro 9221
intro 9222
mp 2223 9213 9223
intro 9224
intro 9225
gen 9226
gen 9227
gen 9228
gen 9229
mp 2231 9212 9230
intro 9231
spec 423 1 2755
mp 330 9233 2755
imp 6558 89
all 9235
imp 9236 89
imp 6571 89
all 9238
imp 9239 89
subst 2232 5 208 2755 5080
= 7 183
imp 9242 89
all 9243
imp 9244 89
+ 1418 5
= 9246 142
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9245 9251
imp 9252 89
imp 9253 89
all 9254
spec 401 1 2755
spec 400 17 9256
+ 4876 1
= 9258 450
imp 9259 89
imp 6192 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
= 7 649
imp 9269 89
all 9270
imp 9271 89
+ 654 1
= 9273 598
imp 9274 89
imp 9272 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
spec 9281 1 2755
imp 672 9248
imp 9285 89
spec 9263 5 2755
mp 672 2755 2755
mp 9247 9288 2755
intro 9289
mp 9286 9287 9290
intro 9291
mp 9265 9284 9292
intro 9293
mp 9283 2755 9294
intro 9295
gen 9296
mp 9249 2755 9297
intro 9298
dne 9299
intro 9300
mp 9250 2755 2755
intro 9302
intro 9303
mp 9252 2755 9304
intro 9305
dne 9306
mp 9250 9301 9307
intro 9308
mp 9245 2755 2755
intro 9310
intro 9311
mp 9252 2755 9312
intro 9313
dne 9314
mp 9245 9309 9315
intro 9316
mp 9253 9317 2755
mp 9268 2755 9318
intro 9319
gen 9320
mp 9255 9257 9321
intro 9322
dne 9323
subst 9240 208 5 9241 9324
mp 9237 2755 9325
intro 9326
gen 9327
mp 211 9234 9328
intro 9329
dne 9330
intro 9331
gen 9332
gen 9333
mp 2211 9232 9334
intro 9335
mp 102 2755 5842
spec 92 1 2755
mp 92 2755 9338
intro 4627
gen 9340
mp 2190 9339 9341
intro 9342
mp 2193 9337 9343
intro 9344
gen 9345
mp 2197 9336 9346
intro 9347
spec 228 0 4655
mp 2185 9349 2755
mp 112 9350 5177
intro 9351
gen 9352
mp 2187 9348 9353
intro 9354
imp 4709 2166
imp 7534 9356
spec 2174 1 2755
spec 2173 127 9358
spec 9357 17 9359
mp 583 9360 2755
mp 2359 9361 2755
mp 502 5285 9362
mp 369 9363 2755
intro 9364
intro 9365
gen 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
mp 2182 9355 9372
intro 9373
= 6017 17
spec 8749 59 2755
= 3851 1
* 4507 5
= 9378 1
= 9378 64
refl 5773
law 9381
subst 9380 2332 127 2755 9382
subst 9379 339 17 2755 9383
= 1 9378
* 450 70
= 5728 9386
* 5734 1
* 598 59
= 9388 9389
all 9390
spec 86 142 2755
spec 9391 5 9392
spec 9387 1 9393
subst 9385 5773 6017 9394 9382
subst 9377 5773 17 9384 9395
mp 9375 9376 9396
intro 9397
mp 8751 2755 9398
intro 9399
gen 9400
mp 342 2755 9401
intro 9402
dne 9403
mp 4683 2755 9404
intro 9405
gen 9406
mp 342 2755 9407
intro 9408
dne 9409
intro 9410
intro 9411
gen 9412
gen 9413
gen 9414
mp 2175 9374 9415
intro 9416
intro 5550
intro 9418
gen 9419
intro 9420
gen 9421
gen 9422
mp 2162 9417 9423
intro 9424
= 127 69
= 142 434
= 64 2428
= 2761 920
imp 9429 89
all 9430
imp 9431 89
+ 925 598
= 17 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
imp 9440 89
imp 916 9441
imp 9442 89
imp 9443 89
imp 262 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 4113 2444
imp 1085 9453
imp 3783 119
imp 1553 9455
all 9456
spec 1456 450 2755
spec 9457 5 9458
spec 9454 127 9459
mp 1109 9460 2755
mp 9452 9461 2755
subst 2232 5 127 9462 5080
imp 1116 2212
* 59 598
= 9465 17
imp 9466 89
imp 1014 9467
imp 9468 89
imp 9469 89
imp 1199 9470
imp 9471 89
imp 9472 89
imp 1162 9473
imp 9474 89
imp 9475 89
imp 1125 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 1123 9490
imp 9491 89
imp 9464 9492
imp 9493 89
imp 2838 1476
imp 2906 1559
imp 9496 89
imp 9497 89
imp 2882 9498
imp 9499 89
imp 9500 89
imp 2846 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 2844 9515
imp 9516 89
imp 9495 9517
imp 9518 89
imp 2930 119
imp 9519 9520
imp 3012 1476
imp 3080 1559
imp 9523 89
imp 9524 89
imp 3056 9525
imp 9526 89
imp 9527 89
imp 3020 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 3018 9542
imp 9543 89
imp 9522 9544
imp 9545 89
imp 3104 119
imp 9546 9547
all 9548
= 3122 127
imp 9550 89
all 9551
imp 9552 89
imp 9553 1476
= 128 909
imp 9555 89
all 9556
imp 9557 89
= 1786 1134
imp 3170 1838
imp 9560 89
imp 9561 89
imp 9559 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9558 9576
imp 9577 89
imp 9554 9578
imp 9579 89
imp 9553 206
imp 3170 1863
imp 9582 89
imp 9583 89
imp 9559 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9558 9598
imp 9599 89
imp 9581 9600
imp 9601 89
imp 9602 119
imp 9580 9603
all 9604
all 9605
spec 1889 598 2755
spec 9606 450 9607
spec 9549 1 9608
spec 9521 17 9609
mp 2082 9610 2755
mp 9494 9611 2755
subst 2668 1 17 9612 5039
refl 434
law 9614
subst 5222 17 1 9613 9615
subst 9428 127 5 9463 9616
subst 7114 59 434 9617 2755
intro 9618
mp 2083 2755 2755
intro 9620
intro 9621
mp 2085 2755 9622
intro 9623
dne 9624
mp 2083 9619 9625
intro 9626
mp 2082 2755 2755
intro 9628
intro 9629
mp 2085 2755 9630
intro 9631
dne 9632
mp 2082 9627 9633
intro 9634
mp 2086 2755 2755
intro 9636
intro 9637
mp 2088 2755 9638
intro 9639
dne 9640
mp 2086 9635 9641
intro 9642
mp 1109 2755 2755
intro 9644
intro 9645
mp 2088 2755 9646
intro 9647
dne 9648
mp 1109 9643 9649
intro 9650
mp 2089 9651 2755
mp 9427 2755 9652
intro 9653
gen 9654
mp 2091 2755 9655
intro 9656
dne 9657
mp 9426 2755 9658
intro 9659
gen 9660
mp 2094 2755 9661
intro 9662
dne 9663
intro 9664
intro 9665
intro 9666
gen 9667
gen 9668
gen 9669
gen 9670
gen 9671
mp 2153 9425 9672
intro 9673
s 384
+ 9675 1
= 9676 17
imp 9677 89
all 9678
imp 9679 89
imp 9680 206
= 1048 859
= 917 1938
imp 9683 89
all 9684
imp 9685 89
+ 1943 450
= 17 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9686 9692
imp 9693 89
imp 9694 89
imp 1935 9695
imp 9696 89
imp 9697 89
imp 262 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 1750
imp 9707 89
imp 9708 89
imp 9682 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 6116 9723
imp 9724 89
imp 9681 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
all 9730
imp 2056 9731
all 9732
imp 326 206
= 1048 0
= 917 249
imp 9736 89
all 9737
imp 9738 89
+ 254 450
= 17 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
imp 304 9748
imp 9749 89
imp 9750 89
imp 262 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 1750
imp 9760 89
imp 9761 89
imp 9735 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 4779 9776
imp 9777 89
imp 9734 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
all 9783
ind 2056
imp 330 905
= 907 0
imp 9759 1023
imp 9788 89
imp 9789 89
imp 9787 9790
imp 9791 89
imp 9792 89
all 9793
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
imp 2185 9804
imp 9805 89
imp 9786 9806
imp 9807 89
spec 9781 0 2755
imp 330 9808
spec 1046 0 2755
spec 9810 1 9811
mp 330 9812 5182
mp 9808 9809 9813
intro 9814
mp 9783 2755 9815
intro 9816
imp 330 1246
imp 9759 1895
imp 9819 89
imp 9820 89
imp 9787 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 2185 9835
imp 9836 89
imp 9818 9837
imp 9838 89
spec 9781 51 2755
spec 1327 0 2755
subst 9839 0 1 5100 9841
mp 9839 9840 9842
intro 9843
mp 9783 2755 9844
intro 9845
mp 207 9817 9846
intro 9847
dne 9848
gen 9849
mp 9784 9785 9850
spec 213 1 2755
mp 207 9852 2755
= 1988 127
imp 9854 89
all 9855
imp 9856 89
imp 9857 206
= 1786 953
imp 2022 1863
imp 9860 89
imp 9861 89
imp 9859 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 6198 9876
imp 9877 89
imp 9858 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 648 17
imp 9884 89
all 9885
imp 9886 89
imp 9887 206
= 1048 605
imp 1811 1750
imp 9890 89
imp 9891 89
imp 9889 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 3633 9906
imp 9907 89
imp 9888 9908
imp 9909 89
imp 9910 89
all 9911
imp 4698 206
= 1048 776
imp 1518 1750
imp 9915 89
imp 9916 89
imp 9914 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 6183 9931
imp 9932 89
imp 9913 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
spec 9938 1 2755
= 1659 142
imp 9940 89
all 9941
imp 9942 89
imp 9943 206
= 143 649
imp 9945 89
all 9946
imp 9947 89
= 1482 918
imp 1700 2123
imp 9950 89
imp 9951 89
imp 9949 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9948 9966
imp 9967 89
imp 9944 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
= 917 384
imp 9974 89
all 9975
imp 9976 89
imp 9977 206
= 1927 776
imp 1518 1966
imp 9980 89
imp 9981 89
imp 9979 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 2427 9996
imp 9997 89
imp 9978 9998
imp 9999 89
imp 10000 89
all 10001
spec 2819 6 2755
s 859
+ 10004 1
= 10005 450
imp 10006 89
all 10007
imp 10008 89
imp 10009 206
= 2949 859
imp 10011 89
all 10012
imp 10013 89
= 2954 1058
= 184 2855
imp 10016 89
all 10017
imp 10018 89
imp 10019 301
all 10020
all 10021
s 1172
* 10023 5
s 10024
= 917 10025
imp 10026 89
all 10027
imp 10028 89
* 1 10025
+ 10030 450
= 17 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10029 10036
imp 10037 89
imp 10038 89
imp 10022 10039
imp 10040 89
imp 10041 89
imp 262 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 2982
imp 10051 89
imp 10052 89
imp 10015 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10014 10067
imp 10068 89
imp 10010 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 9943 231
imp 1553 1707
imp 10076 89
imp 10077 89
imp 1700 10078
imp 10079 89
imp 10080 89
imp 9949 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 9948 10095
imp 10096 89
imp 10075 10097
imp 10098 89
spec 10072 8 2755
= 10005 5
imp 10101 89
all 10102
imp 10103 89
= 18 0
imp 10104 10105
= 8 859
imp 10107 89
all 10108
imp 10109 89
= 907 1058
* 59 8857
= 10112 17
imp 10113 89
imp 1014 10114
imp 10115 89
imp 10116 89
imp 980 10117
imp 10118 89
imp 10119 89
imp 10050 10120
imp 10121 89
imp 10122 89
imp 10111 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10110 10137
imp 10138 89
imp 10106 10139
imp 10140 89
refl 127
law 10142
subst 4727 127 183 2755 10143
= 917 127
imp 10145 89
all 10146
imp 10147 89
imp 10148 1476
= 1786 776
imp 1518 1838
imp 10151 89
imp 10152 89
imp 10150 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 7105 10167
imp 10168 89
imp 10149 10169
imp 10170 89
= 2761 142
imp 10172 89
all 10173
imp 10174 89
imp 10175 2212
= 143 598
imp 10177 89
all 10178
imp 10179 89
= 1482 809
imp 1553 9470
imp 10182 89
imp 10183 89
imp 2795 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10180 10201
imp 10202 89
imp 10176 10203
imp 10204 89
= 2761 647
imp 10206 89
all 10207
imp 10208 89
imp 10209 206
= 1593 809
imp 2795 1636
imp 10212 89
imp 10213 89
imp 10211 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 3442 10228
imp 10229 89
imp 10210 10230
imp 10231 89
= 10005 647
imp 10233 89
all 10234
imp 10235 89
imp 10236 4776
= 648 859
imp 10238 89
all 10239
imp 10240 89
= 1593 1058
+ 598 142
* 59 10243
= 10244 17
imp 10245 89
imp 1014 10246
imp 10247 89
imp 10248 89
imp 1629 10249
imp 10250 89
imp 10251 89
imp 10050 10252
imp 10253 89
imp 10254 89
imp 10242 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10241 10269
imp 10270 89
imp 10237 10271
imp 10272 89
imp 10232 10273
imp 10205 10274
= 1112 450
imp 10276 89
all 10277
imp 10278 89
imp 10279 1476
= 2949 605
imp 10281 89
all 10282
imp 10283 89
= 2954 909
imp 2979 1559
imp 10286 89
imp 10287 89
imp 1162 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10284 10305
imp 10306 89
imp 10280 10307
imp 10308 89
= 1112 649
imp 10310 89
all 10311
imp 10312 89
imp 10313 206
= 917 605
imp 10315 89
all 10316
imp 10317 89
+ 918 127
= 10319 909
= 648 1675
imp 10321 89
all 10322
imp 10323 89
+ 1680 142
= 17 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10324 10330
imp 10331 89
imp 10332 89
imp 1672 10333
imp 10334 89
imp 10335 89
imp 262 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 1633
imp 10345 89
imp 10346 89
imp 1162 10347
imp 10348 89
imp 10349 89
imp 10320 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10318 10364
imp 10365 89
imp 10314 10366
imp 10367 89
s 953
+ 10369 1
= 10370 649
imp 10371 89
all 10372
imp 10373 89
imp 10374 231
= 917 953
imp 10376 89
all 10377
imp 10378 89
= 10319 1526
= 184 3029
imp 10381 89
all 10382
imp 10383 89
imp 10384 301
all 10385
all 10386
s 1135
* 10388 5
s 10389
= 917 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 450
= 17 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
imp 10403 89
imp 10387 10404
imp 10405 89
imp 10406 89
imp 262 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10344 1707
imp 10416 89
imp 10417 89
imp 10415 10418
imp 10419 89
imp 10420 89
imp 10380 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10379 10435
imp 10436 89
imp 10375 10437
imp 10438 89
imp 10368 10439
imp 10309 10440
all 10441
= 2834 127
imp 10443 89
all 10444
imp 10445 89
imp 10446 1476
= 128 776
imp 10448 89
all 10449
imp 10450 89
= 1786 1050
imp 2882 1838
imp 10453 89
imp 10454 89
imp 10452 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10451 10469
imp 10470 89
imp 10447 10471
imp 10472 89
= 2834 384
imp 10474 89
all 10475
imp 10476 89
imp 10477 206
= 1927 1050
imp 2882 1966
imp 10480 89
imp 10481 89
imp 10479 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 6905 10496
imp 10497 89
imp 10478 10498
imp 10499 89
s 918
+ 10501 1
= 10502 384
imp 10503 89
all 10504
imp 10505 89
imp 10506 231
= 751 918
imp 10508 89
all 10509
imp 10510 89
= 1927 1491
= 184 3143
imp 10513 89
all 10514
imp 10515 89
imp 10516 301
all 10517
all 10518
s 2855
* 10520 5
s 10521
= 917 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 450
= 17 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
imp 10535 89
imp 10519 10536
imp 10537 89
imp 10538 89
imp 262 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 2025
imp 10548 89
imp 10549 89
imp 10512 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10511 10564
imp 10565 89
imp 10507 10566
imp 10567 89
imp 10500 10568
imp 10473 10569
all 10570
all 10571
spec 2051 142 2755
spec 10572 17 10573
spec 10442 5 10574
spec 10275 1 10575
mp 10171 10576 2755
mp 10000 10577 2755
subst 10141 183 127 10144 10578
mp 10099 10100 10579
intro 10580
mp 10074 2755 10581
intro 10582
gen 10583
mp 10002 10003 10584
intro 10585
dne 10586
mp 9973 2755 10587
intro 10588
gen 10589
mp 9912 9939 10590
intro 10591
dne 10592
mp 9883 2755 10593
intro 10594
gen 10595
mp 211 9853 10596
intro 10597
dne 10598
mp 9730 2755 10599
intro 10600
+ 285 1
= 10602 5
imp 10603 89
all 10604
imp 10605 89
imp 10606 1246
= 8 183
imp 10608 89
all 10609
imp 10610 89
= 907 649
= 184 1526
imp 10613 89
all 10614
imp 10615 89
imp 10616 301
all 10617
all 10618
* 10501 5
s 10620
= 917 10621
imp 10622 89
all 10623
imp 10624 89
* 1 10621
+ 10626 450
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10625 10632
imp 10633 89
imp 10634 89
imp 10619 10635
imp 10636 89
imp 10637 89
imp 262 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 1895
imp 10647 89
imp 10648 89
imp 10612 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10611 10663
imp 10664 89
imp 10607 10665
imp 10666 89
spec 9728 51 2755
= 9676 5
imp 10669 89
all 10670
imp 10671 89
imp 10672 1246
= 8 384
imp 10674 89
all 10675
imp 10676 89
= 907 859
imp 9706 1895
imp 10679 89
imp 10680 89
imp 10678 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10677 10695
imp 10696 89
imp 10673 10697
imp 10698 89
spec 1327 6 2755
subst 10699 0 1 5100 10700
mp 10667 10668 10701
intro 10702
mp 9730 2755 10703
intro 10704
mp 207 10601 10705
intro 10706
dne 10707
gen 10708
intro 10709
gen 10710
mp 9733 9851 10711
mp 2057 9674 10712
intro 10713
imp 1780 89
= 127 17
imp 10716 89
imp 6253 89
imp 6896 4692
imp 721 10719
spec 225 17 2755
spec 10720 127 10721
imp 3497 89
= 8 450
imp 10724 89
all 10725
imp 10726 89
imp 10723 10727
spec 1331 127 2755
spec 10728 17 10729
mp 10715 10730 2755
mp 1785 10722 10731
subst 2213 17 127 2755 3360
mp 10716 2755 10733
intro 10734
mp 10718 10732 10735
imp 1663 10105
imp 1629 10117
imp 10738 89
imp 10739 89
imp 1700 10740
imp 10741 89
imp 10742 89
imp 1665 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 653 10757
imp 10758 89
imp 10737 10759
imp 10760 89
imp 1587 1476
imp 1629 1559
imp 10763 89
imp 10764 89
imp 1518 10765
imp 10766 89
imp 10767 89
imp 1594 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 1592 10782
imp 10783 89
imp 10762 10784
imp 10785 89
imp 1475 2212
imp 1518 10184
imp 10788 89
imp 10789 89
imp 1483 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 1481 10804
imp 10805 89
imp 10787 10806
imp 10807 89
+ 647 5
= 10809 450
imp 2947 2481
= 4114 17
imp 10812 89
imp 1014 10813
imp 10814 89
imp 10815 89
imp 2979 10816
imp 10817 89
imp 10818 89
imp 2795 10819
imp 10820 89
imp 10821 89
imp 2955 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 2953 10836
imp 10837 89
imp 10811 10838
imp 10839 89
= 2761 649
imp 10841 89
all 10842
imp 10843 89
imp 10844 206
= 10319 809
imp 2795 10347
imp 10847 89
imp 10848 89
imp 10846 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 3485 10863
imp 10864 89
imp 10845 10865
imp 10866 89
= 10005 649
imp 10868 89
all 10869
imp 10870 89
imp 10871 8760
= 10319 1058
* 59 3857
= 10874 17
imp 10875 89
imp 1014 10876
imp 10877 89
imp 10878 89
imp 10344 10879
imp 10880 89
imp 10881 89
imp 10050 10882
imp 10883 89
imp 10884 89
imp 10873 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 3489 10899
imp 10900 89
imp 10872 10901
imp 10902 89
imp 10867 10903
imp 10840 10904
imp 10810 10905
+ 649 17
= 10907 598
imp 1116 1476
imp 1199 1559
imp 10910 89
imp 10911 89
imp 1162 10912
imp 10913 89
imp 10914 89
imp 1125 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 1123 10929
imp 10930 89
imp 10909 10931
imp 10932 89
= 1112 859
imp 10934 89
all 10935
imp 10936 89
imp 10937 206
= 2761 605
imp 10939 89
all 10940
imp 10941 89
+ 1058 127
= 10943 909
= 648 10025
imp 10945 89
all 10946
imp 10947 89
+ 10030 142
= 17 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10948 10954
imp 10955 89
imp 10956 89
imp 10022 10957
imp 10958 89
imp 10959 89
imp 262 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 1633
imp 10969 89
imp 10970 89
imp 1162 10971
imp 10972 89
imp 10973 89
imp 10944 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10942 10988
imp 10989 89
imp 10938 10990
imp 10991 89
= 10370 859
imp 10993 89
all 10994
imp 10995 89
imp 10996 231
= 2761 953
imp 10998 89
all 10999
imp 11000 89
= 10943 1526
imp 10968 1707
imp 11003 89
imp 11004 89
imp 10415 11005
imp 11006 89
imp 11007 89
imp 11002 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11001 11022
imp 11023 89
imp 10997 11024
imp 11025 89
imp 10992 11026
imp 10933 11027
imp 10908 11028
all 11029
+ 859 17
= 11031 605
= 2834 953
imp 11033 89
all 11034
imp 11035 89
imp 11036 206
+ 1526 127
= 11038 1050
= 648 10390
imp 11040 89
all 11041
imp 11042 89
+ 10395 142
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11043 11049
imp 11050 89
imp 11051 89
imp 10387 11052
imp 11053 89
imp 11054 89
imp 262 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 1633
imp 11064 89
imp 11065 89
imp 2882 11066
imp 11067 89
imp 11068 89
imp 11039 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 3862 11083
imp 11084 89
imp 11037 11085
imp 11086 89
= 10502 953
imp 11088 89
all 11089
imp 11090 89
imp 11091 231
= 1112 918
imp 11093 89
all 11094
imp 11095 89
= 11038 1491
imp 11063 1707
imp 11098 89
imp 11099 89
imp 10547 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11096 11117
imp 11118 89
imp 11092 11119
imp 11120 89
imp 11087 11121
imp 9519 11122
imp 11032 11123
all 11124
all 11125
= 1470 776
imp 3317 1476
imp 3056 1562
imp 11129 89
imp 11130 89
imp 3323 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 3322 11145
imp 11146 89
imp 11128 11147
imp 11148 89
= 3008 647
imp 11150 89
all 11151
imp 11152 89
imp 11153 206
= 648 809
imp 11155 89
all 11156
imp 11157 89
= 1593 1171
imp 3056 1636
imp 11160 89
imp 11161 89
imp 11159 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11158 11176
imp 11177 89
imp 11154 11178
imp 11179 89
+ 1936 1
= 11181 647
imp 11182 89
all 11183
imp 11184 89
imp 11185 231
= 648 1058
imp 11187 89
all 11188
imp 11189 89
= 1593 1172
= 184 3254
imp 11192 89
all 11193
imp 11194 89
imp 11195 301
all 11196
all 11197
s 3029
* 11199 5
s 11200
= 917 11201
imp 11202 89
all 11203
imp 11204 89
* 1 11201
+ 11206 450
= 17 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11205 11212
imp 11213 89
imp 11214 89
imp 11198 11215
imp 11216 89
imp 11217 89
imp 262 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 1710
imp 11227 89
imp 11228 89
imp 11191 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11190 11243
imp 11244 89
imp 11186 11245
imp 11246 89
imp 11180 11247
imp 11149 11248
imp 11127 11249
all 11250
all 11251
all 11252
spec 1738 142 2755
spec 11253 127 11254
spec 11126 1 11255
spec 11030 17 11256
spec 10906 5 11257
mp 1923 11258 2755
mp 10808 11259 2755
mp 10786 11260 2755
mp 10761 2755 11261
intro 11262
gen 11263
mp 1925 10736 11264
intro 11265
dne 11266
mp 2046 2755 11267
intro 11268
imp 1663 206
imp 1700 1636
imp 11271 89
imp 11272 89
imp 1665 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 653 11287
imp 11288 89
imp 11270 11289
imp 11290 89
= 1 18
= 13 51
imp 4687 1246
= 1786 598
imp 1835 1303
imp 11296 89
imp 11297 89
imp 1085 11298
imp 11299 89
imp 11300 89
imp 11295 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 6089 11315
imp 11316 89
imp 11294 11317
imp 11318 89
imp 4687 1476
imp 1085 1838
imp 11321 89
imp 11322 89
imp 11295 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 6089 11337
imp 11338 89
imp 11320 11339
imp 11340 89
= 648 142
imp 11342 89
all 11343
imp 11344 89
imp 11345 2212
= 143 142
imp 11347 89
all 11348
imp 11349 89
= 1482 605
imp 1811 10184
imp 11352 89
imp 11353 89
imp 11351 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11350 11368
imp 11369 89
imp 11346 11370
imp 11371 89
imp 11345 206
imp 1811 2123
imp 11374 89
imp 11375 89
imp 11351 11376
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
imp 11350 11390
imp 11391 89
imp 11373 11392
imp 11393 89
imp 11394 2444
imp 11372 11395
= 917 450
imp 11397 89
all 11398
imp 11399 89
imp 11400 1476
= 2954 776
imp 1518 10288
imp 11403 89
imp 11404 89
imp 11402 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 8960 11419
imp 11420 89
imp 11401 11421
imp 11422 89
imp 11400 206
imp 1518 2982
imp 11425 89
imp 11426 89
imp 11402 11427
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
imp 11438 89
all 11439
imp 11440 89
imp 8960 11441
imp 11442 89
imp 11424 11443
imp 11444 89
imp 11445 119
imp 11423 11446
all 11447
= 2761 127
imp 11449 89
all 11450
imp 11451 89
imp 11452 1476
= 128 598
imp 11454 89
all 11455
imp 11456 89
= 1786 809
imp 2795 1838
imp 11459 89
imp 11460 89
imp 11458 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11457 11475
imp 11476 89
imp 11453 11477
imp 11478 89
imp 11452 206
imp 2795 1863
imp 11481 89
imp 11482 89
imp 11458 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11457 11497
imp 11498 89
imp 11480 11499
imp 11500 89
imp 11501 119
imp 11479 11502
all 11503
all 11504
spec 1889 17 2755
spec 11505 17 11506
spec 11448 5 11507
spec 11396 51 11508
imp 2396 2212
= 1482 142
imp 1273 10184
imp 11512 89
imp 11513 89
imp 11511 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 721 11528
imp 11529 89
imp 11510 11530
imp 11531 89
subst 11532 127 17 2755 2755
mp 11341 11509 11533
spec 1916 17 2755
mp 11319 11534 11535
subst 2232 5 51 11536 5080
= 317 51
imp 1657 206
imp 1587 11539
imp 2816 206
imp 2765 11541
all 11542
spec 1775 127 2755
spec 11543 183 11544
spec 11540 1 11545
subst 4727 127 17 2755 10143
spec 107 183 2755
subst 6192 17 127 11547 11548
mp 1921 11546 11549
mp 1987 11550 2755
subst 2668 1 0 11551 5039
add0 51
law 11553
subst 11538 0 1 11552 11554
subst 11293 51 5 11537 11555
refl 8
law 11557
subst 11292 8 51 11556 11558
imp 6192 1246
= 1593 142
imp 1629 1303
imp 11562 89
imp 11563 89
imp 1273 11564
imp 11565 89
imp 11566 89
imp 11561 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 4692 11581
imp 11582 89
imp 11560 11583
imp 11584 89
= 384 208
refl 183
law 11587
subst 11586 17 127 11547 11588
spec 1916 183 2755
subst 11585 183 384 11589 11590
subst 11291 51 8 11559 11591
mp 2046 2755 11592
intro 11593
mp 10717 11269 11594
intro 11595
dne 11596
mp 2046 2755 11597
intro 11598
= 13 0
imp 2144 206
imp 1475 11601
spec 11543 17 11544
spec 11602 5 11603
mp 1780 11604 2755
mp 1859 11605 2755
subst 2232 5 0 11606 5080
= 2 0
imp 721 3497
imp 1475 11609
spec 3502 17 3503
spec 11610 183 11611
mp 1780 11612 2755
mp 4857 11613 4973
mp 1921 11546 11614
mp 1987 11615 2755
subst 2668 1 0 11616 5039
add0 0
law 11618
subst 11608 0 1 11617 11619
subst 11600 0 5 11607 11620
subst 11292 8 0 11621 11558
= 1659 5
imp 11623 89
all 11624
imp 11625 89
imp 11626 905
= 8 649
imp 11628 89
all 11629
imp 11630 89
= 907 918
imp 1700 1023
imp 11633 89
imp 11634 89
imp 11632 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11631 11649
imp 11650 89
imp 11627 11651
imp 11652 89
imp 11626 11653
spec 1046 384 2755
spec 11654 183 11655
= 1659 6
imp 11657 89
all 11658
imp 11659 89
imp 3497 11660
spec 190 384 2755
spec 11661 17 11662
mp 1780 11663 2755
mp 1992 11656 11664
subst 11291 0 8 11622 11665
mp 2046 2755 11666
intro 11667
mp 10715 11599 11668
intro 11669
dne 11670
intro 11671
intro 11672
gen 11673
gen 11674
gen 11675
gen 11676
mp 2052 10714 11677
intro 11678
spec 903 1 2755
= 184 17
imp 11681 89
all 11682
imp 11683 89
imp 11684 1246
= 1048 450
imp 1109 1303
imp 11687 89
imp 11688 89
imp 945 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 6085 11706
imp 11707 89
imp 11685 11708
imp 11709 89
* 52 51
= 11711 1
= 4653 5
+ 17 0
= 11714 17
= 1298 5
imp 11716 11319
imp 1356 11717
imp 1452 11718
imp 1452 11719
imp 11715 11720
= 6601 127
= 917 989
imp 11723 89
all 11724
imp 11725 89
+ 994 450
= 17 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
imp 11734 89
imp 987 11735
imp 11736 89
imp 11737 89
imp 262 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11345 1246
imp 1553 1303
imp 11748 89
imp 11749 89
imp 1811 11750
imp 11751 89
imp 11752 89
imp 11351 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11350 11767
imp 11768 89
imp 11747 11769
imp 11770 89
imp 1299 11771
imp 1356 11772
imp 2119 11773
imp 11746 11774
imp 11722 11775
all 11776
+ 142 0
= 11778 142
imp 11400 1246
imp 2979 1303
imp 11781 89
imp 11782 89
imp 1518 11783
imp 11784 89
imp 11785 89
imp 11402 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 8960 11800
imp 11801 89
imp 11780 11802
imp 11803 89
imp 1299 11804
imp 1356 11805
imp 980 11806
imp 1273 11807
imp 11779 11808
all 11809
all 11810
= 2761 598
imp 11812 89
all 11813
imp 11814 89
imp 11815 1246
= 1124 809
imp 1199 1303
imp 11818 89
imp 11819 89
imp 2795 11820
imp 11821 89
imp 11822 89
imp 11817 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 8964 11837
imp 11838 89
imp 11816 11839
imp 11840 89
imp 1299 11841
imp 1014 11842
imp 1109 11843
imp 945 11844
imp 11686 11845
all 11846
all 11847
all 11848
imp 3692 1117
= 2845 909
imp 2906 1205
imp 11852 89
imp 11853 89
imp 1162 11854
imp 11855 89
imp 11856 89
imp 11851 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 8974 11871
imp 11872 89
imp 11850 11873
imp 11874 89
imp 1111 11875
imp 1014 11876
imp 1835 11877
imp 1085 11878
imp 11295 11879
all 11880
all 11881
all 11882
all 11883
= 2834 598
imp 11885 89
all 11886
imp 11887 89
imp 11888 1117
= 1119 776
imp 11890 89
all 11891
imp 11892 89
= 1124 1050
imp 2882 1208
imp 11895 89
imp 11896 89
imp 11894 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11893 11911
imp 11912 89
imp 11889 11913
imp 11914 89
imp 1111 11915
imp 1014 11916
imp 1109 11917
imp 1811 11918
imp 9889 11919
all 11920
all 11921
all 11922
all 11923
all 11924
spec 1240 5 2755
spec 11925 5 11926
spec 11884 51 11927
spec 11849 0 11928
spec 11811 1 11929
spec 11777 1 11930
spec 11721 51 11931
mp 11713 11932 7807
mp 858 11933 2755
mp 858 11934 2755
mp 316 11935 2755
* 5 51
* 11937 51
= 11938 1
spec 53 1 2755
= 11938 52
refl 11711
law 11942
subst 11941 52 1 11940 11943
subst 11939 52 1 11940 11944
mp 11712 11936 11945
mp 11710 2755 11946
intro 11947
gen 11948
mp 902 11680 11949
intro 11950
dne 11951
gen 11952
mp 1917 11679 11953
intro 11954
= 142 127
= 450 142
= 69 208
imp 11958 89
all 11959
spec 213 59 2755
= 0 59
spec 7379 59 7380
= 317 163
imp 11964 89
all 11965
imp 11966 89
imp 330 11967
imp 579 11968
spec 337 5 2755
spec 11969 1 11970
imp 3783 330
spec 1741 598 2755
spec 11972 5 11973
mp 1835 11974 2755
mp 326 11971 11975
imp 3437 330
spec 1741 127 2755
spec 11977 1 11978
mp 1014 11979 2755
mp 330 11976 11980
mp 334 11963 11981
= 1 69
refl 59
law 11984
subst 11983 59 0 2755 11985
mp 11962 11982 11986
intro 11987
mp 100 11961 11988
= 598 450
* 598 208
* 450 208
= 11991 11992
* 605 208
= 11994 11991
= 605 598
imp 11995 11996
* 776 208
= 11998 236
= 776 5
imp 11999 12000
all 12001
spec 244 598 2755
spec 12002 450 12003
spec 11997 1 12004
= 3833 3824
= 8021 1
= 1 3854
subst 12008 3851 4477 4554 4552
subst 4480 4477 3851 12009 4502
= 3857 776
imp 3012 3863
imp 3056 3878
imp 12013 89
imp 12014 89
imp 3020 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 3018 12029
imp 12030 89
imp 12012 12031
imp 12032 89
imp 3126 3904
imp 3170 3919
imp 12035 89
imp 12036 89
imp 3134 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 3132 12051
imp 12052 89
imp 12034 12053
imp 12054 89
= 3941 809
= 1112 1174
imp 12057 89
all 12058
imp 12059 89
+ 1179 605
= 17 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12060 12066
imp 12067 89
imp 12068 89
imp 1170 12069
imp 12070 89
imp 12071 89
imp 262 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 3994
imp 12056 12081
imp 12055 12082
= 3235 909
imp 12084 89
all 12085
imp 12086 89
imp 12087 4002
= 3706 1050
imp 12089 89
all 12090
imp 12091 89
= 4008 1163
imp 3281 4042
imp 12094 89
imp 12095 89
imp 12093 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12092 12110
imp 12111 89
imp 12088 12112
imp 12113 89
= 4064 909
= 2834 1137
imp 12116 89
all 12117
imp 12118 89
+ 1142 776
= 17 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12119 12125
imp 12126 89
imp 12127 89
imp 1133 12128
imp 12129 89
imp 12130 89
imp 262 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 4117
imp 12115 12140
imp 12114 12141
all 12142
= 4284 1050
imp 12144 89
all 12145
imp 12146 89
imp 12147 4126
= 3800 1171
imp 12149 89
all 12150
imp 12151 89
= 4132 1126
imp 4320 4166
imp 12154 89
imp 12155 89
imp 12153 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12152 12170
imp 12171 89
imp 12148 12172
imp 12173 89
= 4188 1050
imp 2882 4191
imp 12175 12176
imp 12174 12177
all 12178
all 12179
= 4389 1171
imp 12181 89
all 12182
imp 12183 89
imp 12184 4201
= 4203 1134
imp 12186 89
all 12187
imp 12188 89
= 4208 2847
imp 4423 4254
imp 12191 89
imp 12192 89
imp 12190 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12189 12207
imp 12208 89
imp 12185 12209
imp 12210 89
imp 3056 4277
imp 3020 12212
imp 12211 12213
all 12214
all 12215
all 12216
+ 2855 1
= 12218 1134
imp 12219 89
all 12220
imp 12221 89
imp 12222 1117
= 4290 1163
imp 12224 89
all 12225
imp 12226 89
= 4295 3021
v n22
= 184 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 301
all 12234
all 12235
s 4210
* 12237 5
s 12238
= 917 12239
imp 12240 89
all 12241
imp 12242 89
* 1 12239
+ 12244 450
= 17 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12243 12250
imp 12251 89
imp 12252 89
imp 12236 12253
imp 12254 89
imp 12255 89
imp 262 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 4359
imp 12265 89
imp 12266 89
imp 12228 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12227 12281
imp 12282 89
imp 12223 12283
imp 12284 89
imp 3170 4381
imp 3134 12286
imp 12285 12287
all 12288
all 12289
all 12290
all 12291
+ 3029 1
= 12293 598
imp 12294 89
all 12295
imp 12296 89
imp 12297 1117
= 1119 1126
imp 12299 89
all 12300
imp 12301 89
= 1124 3135
v n23
= 184 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 301
all 12309
all 12310
s 4321
* 12312 5
s 12313
= 917 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 450
= 17 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
imp 12327 89
imp 12311 12328
imp 12329 89
imp 12330 89
imp 262 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 1208
imp 12340 89
imp 12341 89
imp 12303 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12302 12356
imp 12357 89
imp 12298 12358
imp 12359 89
= 1048 1163
imp 3281 1459
imp 12361 12362
imp 12360 12363
all 12364
all 12365
all 12366
all 12367
all 12368
spec 1468 776 2755
spec 12369 605 12370
spec 12292 450 12371
spec 12217 142 12372
spec 12180 127 12373
spec 12143 17 12374
spec 12083 5 12375
mp 12033 12376 2755
mp 12011 12377 2755
mp 3990 12378 2755
mp 1811 12379 2755
mp 980 12380 2755
subst 4479 3856 127 12381 4500
subst 8875 3856 3851 12010 12382
imp 3012 3904
imp 3080 3916
imp 12385 89
imp 12386 89
imp 3056 12387
imp 12388 89
imp 12389 89
imp 3020 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 3018 12404
imp 12405 89
imp 12384 12406
imp 12407 89
imp 3126 4002
imp 3194 4039
imp 12410 89
imp 12411 89
imp 3170 12412
imp 12413 89
imp 12414 89
imp 3134 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 3132 12429
imp 12430 89
imp 12409 12431
imp 12432 89
* 339 605
= 12434 142
imp 3674 12435
imp 3990 12436
imp 12080 12437
imp 12056 12438
imp 12433 12439
imp 12087 4126
imp 4033 4163
imp 12442 89
imp 12443 89
imp 3281 12444
imp 12445 89
imp 12446 89
imp 12093 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12092 12461
imp 12462 89
imp 12441 12463
imp 12464 89
= 1200 450
imp 4113 12466
imp 1199 12467
imp 12139 12468
imp 12115 12469
imp 12465 12470
all 12471
imp 12147 4201
imp 4157 4251
imp 12474 89
imp 12475 89
imp 4320 12476
imp 12477 89
imp 12478 89
imp 12153 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12152 12493
imp 12494 89
imp 12473 12495
imp 12496 89
imp 3783 3871
imp 2906 12498
imp 2882 12499
imp 12175 12500
imp 12497 12501
all 12502
all 12503
= 909 0
imp 12184 12505
* 59 1163
= 12507 17
imp 12508 89
imp 1014 12509
imp 12510 89
imp 12511 89
imp 4245 12512
imp 12513 89
imp 12514 89
imp 4423 12515
imp 12516 89
imp 12517 89
imp 12190 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12189 12532
imp 12533 89
imp 12506 12534
imp 12535 89
imp 1014 3912
imp 3080 12537
imp 3056 12538
imp 3020 12539
imp 12536 12540
all 12541
all 12542
all 12543
spec 12292 598 12371
spec 12544 142 12545
spec 12504 127 12546
spec 12472 17 12547
spec 12440 5 12548
mp 12408 12549 2755
mp 12011 12550 2755
mp 3990 12551 2755
mp 1811 12552 2755
mp 980 12553 2755
subst 12007 127 3851 12383 12554
subst 12007 8018 8001 8019 8025
subst 8026 8020 8001 12556 8024
subst 8053 8001 8020 12557 8089
subst 8053 8020 3851 12555 12558
subst 12006 69 208 2755 12559
mp 11993 12005 12560
mp 11990 2755 12561
intro 12562
gen 12563
mp 11960 11989 12564
intro 12565
dne 12566
mp 11957 2755 12567
intro 12568
gen 12569
mp 3649 3650 12570
intro 12571
dne 12572
mp 11956 2755 12573
intro 12574
gen 12575
mp 3676 3677 12576
intro 12577
dne 12578
mp 10716 2755 12579
intro 12580
gen 12581
mp 3676 3677 12582
intro 12583
dne 12584
mp 37 2755 12585
intro 12586
gen 12587
mp 1784 10731 12588
intro 12589
dne 12590
mp 119 2755 12591
intro 12592
spec 11602 1 11603
mp 1780 12594 2755
mp 1884 12595 2755
subst 2668 1 0 12596 5039
subst 2444 0 1 12597 11606
mp 119 2755 12598
intro 12599
mp 10715 12593 12600
intro 12601
dne 12602
intro 12603
intro 12604
gen 12605
gen 12606
gen 12607
gen 12608
mp 1890 11955 12609
intro 12610
mp 1747 2755 2755
intro 12612
intro 12613
mp 1770 2755 12614
intro 12615
dne 12616
mp 1746 12617 2755
intro 12618
intro 12619
gen 12620
gen 12621
gen 12622
mp 1776 12611 12623
intro 12624
imp 1383 330
all 12626
imp 1741 12627
all 12628
imp 1356 330
all 12630
ind 1741
subst 2668 1 51 4791 5039
spec 321 0 2755
subst 330 51 1 12633 12634
intro 12635
gen 12636
mp 12631 12632 12637
subst 2232 5 1418 2755 5080
= 317 654
imp 12640 89
all 12641
imp 12642 89
imp 330 12643
imp 7061 12644
spec 337 183 2755
spec 12645 1 12646
spec 321 17 2755
mp 7057 12647 12648
imp 1014 330
spec 12650 1 2755
mp 1417 12651 2755
mp 330 12649 12652
subst 330 1418 5 12639 12653
intro 12654
mp 1419 12655 4998
intro 12656
mp 1417 12657 5006
intro 12658
mp 1422 12659 2755
mp 326 2755 12660
intro 12661
gen 12662
mp 1424 4844 12663
intro 12664
dne 12665
intro 12666
gen 12667
intro 12668
gen 12669
mp 12629 12638 12670
mp 1742 12625 12671
intro 12672
imp 10871 10105
imp 10344 10117
imp 12675 89
imp 12676 89
imp 10050 12677
imp 12678 89
imp 12679 89
imp 10873 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 3489 12694
imp 12695 89
imp 12674 12696
imp 12697 89
= 8744 0
imp 10996 12699
+ 605 598
* 59 12701
= 12702 17
imp 12703 89
imp 1014 12704
imp 12705 89
imp 12706 89
imp 10968 12707
imp 12708 89
imp 12709 89
imp 10415 12710
imp 12711 89
imp 12712 89
imp 11002 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 11001 12727
imp 12728 89
imp 12700 12729
imp 12730 89
imp 11091 9787
+ 776 605
* 59 12733
= 12734 17
imp 12735 89
imp 1014 12736
imp 12737 89
imp 12738 89
imp 11063 12739
imp 12740 89
imp 12741 89
imp 10547 12742
imp 12743 89
imp 12744 89
imp 11097 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 11096 12759
imp 12760 89
imp 12732 12761
imp 12762 89
* 649 1
* 988 12764
* 12765 907
* 953 17
= 12766 12767
* 918 127
s 12769
+ 12770 1
= 12771 10621
imp 12772 89
all 12773
imp 12774 89
+ 10626 12769
= 17 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
imp 10619 12784
imp 12785 89
imp 12786 89
imp 262 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
* 1058 142
s 12796
+ 12797 1
= 12798 1938
imp 12799 89
all 12800
imp 12801 89
+ 1943 12796
= 17 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12802 12808
imp 12809 89
imp 12810 89
imp 1935 12811
imp 12812 89
imp 12813 89
imp 262 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
* 1526 450
s 12823
+ 12824 1
= 12825 1604
imp 12826 89
all 12827
imp 12828 89
+ 1609 12823
= 17 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12829 12835
imp 12836 89
imp 12837 89
imp 1601 12838
imp 12839 89
imp 12840 89
imp 262 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
+ 859 649
= 12850 953
+ 953 859
= 12852 918
* 1491 598
s 12854
+ 12855 1
= 12856 1675
imp 12857 89
all 12858
imp 12859 89
+ 1680 12854
= 17 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12860 12866
imp 12867 89
imp 12868 89
imp 1672 12869
imp 12870 89
imp 12871 89
imp 262 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
= 751 1938
imp 12881 89
all 12882
imp 12883 89
+ 1943 127
= 17 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12884 12890
imp 12891 89
imp 12892 89
imp 1935 12893
imp 12894 89
imp 12895 89
imp 262 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
* 12767 1
* 12905 1701
= 12906 12769
= 11181 918
imp 12908 89
all 12909
imp 12910 89
= 1701 0
imp 12911 12912
= 2834 1058
imp 12914 89
all 12915
imp 12916 89
+ 1491 127
= 12918 1172
= 648 10522
imp 12920 89
all 12921
imp 12922 89
+ 10527 142
= 17 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
imp 10519 12932
imp 12933 89
imp 12934 89
imp 262 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
+ 809 776
* 59 12944
= 12945 17
imp 12946 89
imp 1014 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
imp 12952 89
imp 11226 12953
imp 12954 89
imp 12955 89
imp 12919 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12917 12970
imp 12971 89
imp 12913 12972
imp 12973 89
imp 12907 12974
imp 12904 12975
imp 12849 12976
imp 12880 12977
imp 12853 12978
+ 918 953
= 12980 1058
* 1172 605
s 12982
+ 12983 1
= 12984 10025
imp 12985 89
all 12986
imp 12987 89
+ 10030 12982
= 17 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12988 12994
imp 12995 89
imp 12996 89
imp 10022 12997
imp 12998 89
imp 12999 89
imp 262 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
= 751 1604
imp 13009 89
all 13010
imp 13011 89
+ 1609 127
= 17 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13012 13018
imp 13019 89
imp 13020 89
imp 1601 13021
imp 13022 89
imp 13023 89
imp 262 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
= 10112 12796
+ 1602 1
= 13034 1058
imp 13035 89
all 13036
imp 13037 89
= 8857 0
imp 13038 13039
= 3008 1526
imp 13041 89
all 13042
imp 13043 89
+ 1172 127
= 13045 1135
= 184 4218
imp 13047 89
all 13048
imp 13049 89
imp 13050 301
all 13051
all 13052
s 3143
* 13054 5
s 13055
= 917 13056
imp 13057 89
all 13058
imp 13059 89
* 1 13056
+ 13061 450
= 17 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13060 13067
imp 13068 89
imp 13069 89
imp 13053 13070
imp 13071 89
imp 13072 89
imp 262 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
= 648 11201
imp 13082 89
all 13083
imp 13084 89
+ 11206 142
= 17 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13085 13091
imp 13092 89
imp 13093 89
imp 11198 13094
imp 13095 89
imp 13096 89
imp 262 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
+ 909 809
* 59 13106
= 13107 17
imp 13108 89
imp 1014 13109
imp 13110 89
imp 13111 89
imp 13105 13112
imp 13113 89
imp 13114 89
imp 13081 13115
imp 13116 89
imp 13117 89
imp 13046 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13044 13132
imp 13133 89
imp 13040 13134
imp 13135 89
imp 13033 13136
imp 13032 13137
imp 10344 13138
imp 13008 13139
imp 12981 13140
all 13141
+ 1058 918
= 13143 1526
= 751 1675
imp 13145 89
all 13146
imp 13147 89
+ 1680 127
= 17 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
imp 13156 89
imp 1672 13157
imp 13158 89
imp 13159 89
imp 262 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
+ 1673 1
= 13169 1526
imp 13170 89
all 13171
imp 13172 89
= 12701 0
imp 13173 13174
= 3122 1491
imp 13176 89
all 13177
imp 13178 89
+ 1135 127
= 13180 2855
= 184 4329
imp 13182 89
all 13183
imp 13184 89
imp 13185 301
all 13186
all 13187
s 3254
* 13189 5
s 13190
= 917 13191
imp 13192 89
all 13193
imp 13194 89
* 1 13191
+ 13196 450
= 17 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13195 13202
imp 13203 89
imp 13204 89
imp 13188 13205
imp 13206 89
imp 13207 89
imp 262 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
= 648 13056
imp 13217 89
all 13218
imp 13219 89
+ 13061 142
= 17 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13220 13226
imp 13227 89
imp 13228 89
imp 13053 13229
imp 13230 89
imp 13231 89
imp 262 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
+ 1050 909
* 59 13241
= 13242 17
imp 13243 89
imp 1014 13244
imp 13245 89
imp 13246 89
imp 13240 13247
imp 13248 89
imp 13249 89
imp 13216 13250
imp 13251 89
imp 13252 89
imp 13181 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13179 13267
imp 13268 89
imp 13175 13269
imp 13270 89
imp 12703 13271
imp 13168 13272
imp 10968 13273
imp 10415 13274
imp 13144 13275
all 13276
all 13277
+ 10023 1
= 13279 1491
imp 13280 89
all 13281
imp 13282 89
= 12733 0
imp 13283 13284
= 3235 1172
imp 13286 89
all 13287
imp 13288 89
+ 2855 127
= 13290 3029
= 184 12237
imp 13292 89
all 13293
imp 13294 89
imp 13295 301
all 13296
all 13297
s 4218
* 13299 5
s 13300
= 917 13301
imp 13302 89
all 13303
imp 13304 89
* 1 13301
+ 13306 450
= 17 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13305 13312
imp 13313 89
imp 13314 89
imp 13298 13315
imp 13316 89
imp 13317 89
imp 262 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
= 648 13191
imp 13327 89
all 13328
imp 13329 89
+ 13196 142
= 17 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
imp 13338 89
imp 13188 13339
imp 13340 89
imp 13341 89
imp 262 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
+ 1171 1050
* 59 13351
= 13352 17
imp 13353 89
imp 1014 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
imp 13359 89
imp 13326 13360
imp 13361 89
imp 13362 89
imp 13291 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13289 13377
imp 13378 89
imp 13285 13379
imp 13380 89
imp 12735 13381
imp 1014 13382
imp 11063 13383
imp 10547 13384
imp 11097 13385
all 13386
all 13387
all 13388
+ 10388 1
= 13390 1172
imp 13391 89
all 13392
imp 13393 89
imp 13394 1117
= 4284 1135
imp 13396 89
all 13397
imp 13398 89
+ 3029 127
= 13400 3143
= 184 12312
imp 13402 89
all 13403
imp 13404 89
imp 13405 301
all 13406
all 13407
s 4329
* 13409 5
s 13410
= 917 13411
imp 13412 89
all 13413
imp 13414 89
* 1 13411
+ 13416 450
= 17 13417
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13415 13422
imp 13423 89
imp 13424 89
imp 13408 13425
imp 13426 89
imp 13427 89
imp 262 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
= 648 13301
imp 13437 89
all 13438
imp 13439 89
+ 13306 142
= 17 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13440 13446
imp 13447 89
imp 13448 89
imp 13298 13449
imp 13450 89
imp 13451 89
imp 262 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 1205
imp 13461 89
imp 13462 89
imp 13436 13463
imp 13464 89
imp 13465 89
imp 13401 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13399 13480
imp 13481 89
imp 13395 13482
imp 13483 89
imp 1111 13484
imp 1014 13485
imp 12943 13486
imp 11226 13487
imp 12919 13488
all 13489
all 13490
all 13491
all 13492
= 1048 1135
+ 10520 1
= 13495 598
imp 13496 89
all 13497
imp 13498 89
imp 13499 1117
= 1119 2855
imp 13501 89
all 13502
imp 13503 89
= 1124 3254
s 12229
= 184 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 301
all 13511
all 13512
s 12237
* 13514 5
s 13515
= 917 13516
imp 13517 89
all 13518
imp 13519 89
* 1 13516
+ 13521 450
= 17 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13520 13527
imp 13528 89
imp 13529 89
imp 13513 13530
imp 13531 89
imp 13532 89
imp 262 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 1208
imp 13542 89
imp 13543 89
imp 13505 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13504 13558
imp 13559 89
imp 13500 13560
imp 13561 89
imp 1111 13562
imp 1014 13563
imp 1109 13564
imp 13081 13565
imp 13494 13566
all 13567
all 13568
all 13569
all 13570
all 13571
spec 1240 953 2755
spec 13572 859 13573
spec 13493 907 13574
spec 13389 649 13575
spec 13278 12767 13576
spec 13142 988 13577
spec 12979 12764 13578
= 12852 1
+ 859 450
s 13581
+ 953 598
s 13583
= 13584 208
refl 13582
law 13586
subst 13585 13581 605 2755 13587
+ 51 8818
+ 51 13589
= 1 13584
= 13584 1
+ 13589 51
+ 598 605
+ 51 13594
+ 13595 51
= 13596 1
+ 8818 51
+ 51 13598
+ 13594 51
+ 51 13600
= 13601 317
= 13600 1
+ 51 598
+ 450 13604
+ 598 317
+ 51 1119
= 13606 13607
+ 605 8
+ 5 2840
= 13609 13610
all 13611
spec 34 450 2755
spec 13612 51 13613
spec 13608 598 13614
+ 598 51
+ 450 13616
+ 605 51
+ 598 13618
= 13619 1119
spec 8496 51 8497
refl 13617
law 13622
subst 13620 13616 13604 13621 13623
+ 13594 1
+ 598 2840
= 13625 13626
+ 605 5
+ 13628 1
= 13629 13609
all 13630
spec 23 450 2755
spec 13631 598 13632
spec 13627 51 13633
subst 13603 13617 13605 13624 13634
subst 13603 13605 13589 13615 13635
refl 13599
law 13637
subst 13602 13598 13589 13636 13638
+ 13595 1
+ 51 13625
= 13640 13641
+ 51 5
+ 13643 1
+ 51 8
= 13644 13645
all 13646
spec 23 51 2755
spec 13647 8818 13648
spec 13642 51 13649
subst 13597 13599 13590 13639 13650
s 13589
= 1 13596
+ 13589 0
s 13654
+ 13595 0
s 13656
= 13657 208
add0 13589
law 13659
refl 13655
law 13661
subst 13658 13654 13589 13660 13662
addS 13589 0
law 13664
subst 13597 13655 13652 13663 13665
refl 13593
law 13667
subst 13653 13593 13652 13666 13668
= 13583 1
+ 13604 450
+ 51 605
+ 13672 598
= 13673 1
+ 51 8857
+ 51 12701
= 13676 317
spec 8496 450 8497
refl 13675
law 13679
subst 13677 8857 8818 13678 13680
+ 13672 1
+ 51 2840
= 13682 13683
spec 13647 598 13648
spec 13684 450 13685
subst 13674 13675 13589 13681 13686
= 13583 8365
= 953 1
= 1 13618
= 13618 1
+ 598 0
s 13692
+ 605 0
s 13694
= 13695 208
add0 598
law 13697
refl 13693
law 13699
subst 13696 13692 598 13698 13700
addS 598 0
law 13702
subst 13691 13693 859 13701 13703
refl 13616
law 13705
subst 13690 13616 859 13704 13706
subst 13689 13616 13604 13621 13707
refl 13581
law 13709
subst 13688 859 13604 13708 13710
subst 13670 13671 13589 13687 13711
subst 13585 13581 13589 13712 13587
subst 13592 13652 13593 13669 13713
subst 13592 13593 13590 13651 13714
subst 13591 13582 13590 13715 13587
+ 51 450
+ 13604 13717
+ 13672 13604
= 13719 1
+ 598 13717
+ 51 13721
+ 605 13604
+ 51 13723
= 13724 317
= 13723 1
+ 605 317
= 13727 13683
spec 8551 51 8552
spec 13728 450 13729
subst 13726 13675 13589 13681 13730
refl 13722
law 13732
subst 13725 13721 13589 13731 13733
spec 13684 13717 13685
subst 13720 13722 13590 13734 13735
+ 13604 649
+ 13672 859
= 13738 13682
= 859 1
+ 450 51
spec 8366 51 8367
= 1 13616
= 13616 1
+ 450 0
s 13745
= 13693 208
add0 450
law 13748
refl 13746
law 13750
subst 13747 13745 450 13749 13751
addS 450 0
law 13753
subst 13744 13746 649 13752 13754
refl 13741
law 13756
subst 13743 13741 649 13755 13757
subst 13740 13741 13717 13742 13758
refl 13737
law 13760
subst 13739 649 13717 13759 13761
+ 1 859
= 12852 13763
refl 12850
law 13765
subst 13764 859 13604 13708 13766
subst 13580 13737 13718 13762 13767
subst 13580 13718 13590 13736 13768
subst 13580 13590 13582 13716 13769
subst 13580 13582 953 13588 13770
mp 12851 13579 13771
= 751 1493
imp 13773 89
all 13774
imp 13775 89
+ 1498 127
= 17 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13776 13782
imp 13783 89
imp 13784 89
imp 1490 13785
imp 13786 89
imp 13787 89
imp 262 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
* 1491 127
s 13797
+ 13798 1
= 13799 1675
imp 13800 89
all 13801
imp 13802 89
+ 1680 13797
= 17 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13803 13809
imp 13810 89
imp 13811 89
imp 1672 13812
imp 13813 89
imp 13814 89
imp 262 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13796 13823
spec 899 605 2755
spec 13824 17 13825
mp 1811 13826 2755
mp 12849 13772 13827
* 1526 127
s 13829
+ 13830 1
= 13831 1604
imp 13832 89
all 13833
imp 13834 89
+ 1609 13829
= 17 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
imp 13843 89
imp 1601 13844
imp 13845 89
imp 13846 89
imp 262 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 3783 13855
spec 899 598 2755
spec 13856 5 13857
mp 1835 13858 2755
mp 12822 13828 13859
* 1058 127
s 13861
+ 13862 1
= 13863 1938
imp 13864 89
all 13865
imp 13866 89
+ 1943 13861
= 17 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13867 13873
imp 13874 89
imp 13875 89
imp 1935 13876
imp 13877 89
imp 13878 89
imp 262 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 4113 13887
spec 899 450 2755
spec 13888 1 13889
mp 3674 13890 2755
mp 12795 13860 13891
* 12767 988
* 13893 1701
= 13894 1
* 5 12764
* 13896 142
* 859 13897
* 988 1
* 13899 127
* 649 13900
+ 13898 13901
* 17 988
* 13903 450
* 953 13904
* 12767 5
* 13906 142
* 859 13907
+ 13905 13908
= 13909 1
* 859 17
+ 13911 4917
* 953 127
* 859 127
+ 13913 13914
* 208 127
= 13915 13916
= 1 13583
subst 13918 13581 605 2755 13710
refl 605
law 13920
subst 3565 605 13581 13919 13921
= 13915 1
+ 2559 4520
+ 17 13924
+ 17 13925
* 13582 17
* 13584 127
= 1 13928
= 13928 1
* 13590 17
+ 51 13595
* 13932 127
= 13933 1
* 51 17
* 13589 17
+ 13935 13936
* 51 127
* 13595 127
+ 13938 13939
= 13940 1
+ 17 13936
+ 127 13939
= 13943 128
= 13939 1
* 8818 17
+ 13935 13946
* 13594 127
+ 13938 13948
= 13949 1
+ 17 13946
+ 127 13948
= 13952 128
= 13948 1
+ 4507 4527
+ 4509 7869
= 13956 1
+ 2559 4527
+ 5571 7869
+ 5571 1
= 13959 13960
refl 13958
law 13962
subst 13961 4527 4520 7901 13963
+ 1 7869
= 13956 13965
refl 13955
law 13967
subst 13966 4507 2559 4514 13968
subst 13957 13958 13924 13964 13969
* 13594 1
+ 3824 3833
= 13971 13972
* 13628 1
+ 3833 59
= 13974 13975
all 13976
spec 80 450 2755
spec 13977 598 13978
spec 13973 17 13979
subst 13954 13955 13924 13970 13980
refl 13951
law 13982
subst 13953 13946 13924 13981 13983
+ 1 13948
= 13949 13985
spec 56 17 2755
refl 13947
law 13988
subst 13986 13935 17 13987 13989
subst 13950 13951 13925 13984 13990
* 13595 1
+ 55 13971
= 13992 13993
* 13643 1
+ 55 59
= 13995 13996
all 13997
spec 80 51 2755
spec 13998 8818 13999
spec 13994 17 14000
subst 13945 13947 13925 13991 14001
refl 13942
law 14003
subst 13944 13936 13925 14002 14004
+ 1 13939
= 13940 14006
refl 13937
law 14008
subst 14007 13935 17 13987 14009
subst 13941 13942 13926 14005 14010
* 13932 1
+ 55 13992
= 14012 14013
spec 13998 13589 13999
spec 14014 17 14015
subst 13934 13937 13926 14011 14016
= 13928 4495
refl 13927
law 14019
subst 14018 13582 13590 13715 14020
subst 13930 13931 13926 14017 14021
subst 13929 13927 13926 14022 14020
+ 17 4520
+ 17 2559
+ 14024 14025
+ 127 7943
+ 127 5571
+ 14027 14028
= 14029 1
+ 4520 14025
+ 17 14031
+ 7943 14028
+ 127 14033
= 14034 128
= 14033 1
+ 4520 2559
+ 17 14037
+ 7943 5571
+ 127 14039
= 14040 128
+ 7943 1
+ 1 7943
= 14042 14043
spec 15 4520 2755
spec 14044 2559 14045
refl 14038
law 14047
subst 14041 14037 13924 14046 14048
+ 7943 128
+ 127 14042
= 14050 14051
+ 8471 8
+ 5 8478
= 14053 14054
all 14055
spec 34 4520 2755
spec 14056 17 14057
spec 14052 2559 14058
subst 14036 14038 13925 14049 14059
refl 14032
law 14061
subst 14035 14031 13925 14060 14062
+ 14027 1
= 14064 14051
+ 142 8
= 8772 14066
all 14067
spec 23 17 2755
spec 14068 4520 14069
spec 14065 14025 14070
subst 14030 14032 13926 14063 14071
+ 14024 4917
+ 14027 13914
= 14074 14064
= 13914 1
* 13717 17
* 13604 127
= 14078 1
+ 13935 4507
+ 13938 4509
= 14081 1
+ 17 4507
+ 127 4509
= 14084 128
refl 14083
law 14086
subst 14085 4507 2559 4514 14087
+ 1 4509
= 14081 14089
refl 14080
law 14091
subst 14090 13935 17 13987 14092
subst 14082 14083 14025 14088 14093
* 13604 1
+ 55 3824
= 14095 14096
spec 13998 450 13999
spec 14097 17 14098
subst 14079 14080 14025 14094 14099
= 13914 4495
refl 4917
law 14102
subst 14101 649 13717 13759 14103
subst 14076 14077 14025 14100 14104
refl 14073
law 14106
subst 14075 4917 14025 14105 14107
+ 1 13914
= 13915 14109
= 13913 1
* 13604 17
* 13672 127
= 14113 1
+ 13935 4527
+ 13938 7869
= 14116 1
+ 17 4527
+ 127 7869
= 14119 128
refl 14118
law 14121
subst 14120 4527 4520 7901 14122
= 14116 13965
refl 14115
law 14125
subst 14124 13935 17 13987 14126
subst 14117 14118 14024 14123 14127
* 13672 1
+ 55 3833
= 14129 14130
spec 13998 598 13999
spec 14131 17 14132
subst 14114 14115 14024 14128 14133
= 13913 4495
refl 13911
law 14136
subst 14135 859 13604 13708 14137
subst 14111 14112 14024 14134 14138
refl 13912
law 14140
subst 14110 13911 14024 14139 14141
subst 13923 14073 14026 14108 14142
subst 13923 14026 13926 14072 14143
subst 13923 13926 13927 14023 14144
subst 13917 13581 605 13922 14145
* 953 1
+ 14147 13908
= 14148 13915
= 1 13904
+ 598 649
= 14151 605
imp 2838 1117
imp 2882 11854
imp 14154 89
imp 14155 89
imp 2846 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 2844 14170
imp 14171 89
imp 14153 14172
imp 14173 89
+ 605 859
= 14175 776
* 70 450
= 14177 127
imp 12904 14178
imp 1811 14179
imp 3990 14180
imp 14176 14181
imp 12033 14182
+ 776 953
= 14184 809
= 9465 142
imp 13032 14186
imp 2979 14187
imp 12080 14188
imp 14185 14189
imp 12055 14190
all 14191
+ 809 918
= 14193 909
imp 13168 10812
imp 1199 14195
imp 1162 14196
imp 14194 14197
imp 12114 14198
all 14199
all 14200
imp 1014 1201
imp 2906 14202
imp 2882 14203
imp 2846 14204
imp 12174 14205
all 14206
all 14207
all 14208
imp 12184 1117
imp 4245 1205
imp 14211 89
imp 14212 89
imp 4423 14213
imp 14214 89
imp 14215 89
imp 12190 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 12189 14230
imp 14231 89
imp 14210 14232
imp 14233 89
imp 3080 1458
imp 3056 14235
imp 3020 14236
imp 14234 14237
all 14238
all 14239
all 14240
all 14241
= 12218 598
imp 14243 89
all 14244
imp 14245 89
imp 14246 1117
= 1119 1163
imp 14248 89
all 14249
imp 14250 89
= 1124 3021
imp 12264 1208
imp 14253 89
imp 14254 89
imp 14252 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14251 14269
imp 14270 89
imp 14247 14271
imp 14272 89
= 1048 1134
imp 3170 1459
imp 14274 14275
imp 14273 14276
all 14277
all 14278
all 14279
all 14280
all 14281
spec 1468 605 2755
spec 14282 598 14283
spec 14242 142 14284
spec 14209 649 14285
spec 14201 17 14286
spec 14192 5 14287
spec 14183 12764 14288
mp 14174 14289 2755
= 14175 1
subst 13918 13581 13589 13712 13710
= 14175 2840
refl 14151
law 14294
subst 14293 649 13717 13759 14295
subst 14291 13721 13589 13731 14296
subst 14291 13589 13581 14292 14297
subst 14291 13581 605 2755 14298
mp 14152 14290 14299
mp 1811 14300 2755
mp 1835 14301 2755
mp 12795 14302 13891
refl 13897
law 14304
subst 14150 13897 17 14303 14305
* 859 1
+ 13913 14307
= 14308 13915
= 1 13907
= 13581 605
imp 11036 2481
imp 11063 10816
imp 14313 89
imp 14314 89
imp 2882 14315
imp 14316 89
imp 14317 89
imp 11039 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 3862 14332
imp 14333 89
imp 14312 14334
imp 14335 89
= 3008 918
imp 14337 89
all 14338
imp 14339 89
imp 14340 1117
= 12918 1171
imp 12943 1205
imp 14343 89
imp 14344 89
imp 3056 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 89
all 14351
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
imp 3903 14362
imp 14363 89
imp 14341 14364
imp 14365 89
= 13583 776
* 12905 142
= 14368 127
imp 4113 14369
imp 12849 14370
imp 3990 14371
imp 14367 14372
imp 14366 14373
= 3122 1058
imp 14375 89
all 14376
imp 14377 89
imp 14378 3863
= 13045 1134
imp 13105 3875
imp 14381 89
imp 14382 89
imp 3170 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 4001 14400
imp 14401 89
imp 14379 14402
imp 14403 89
+ 918 605
= 14405 809
= 1554 142
imp 3783 14407
imp 10344 14408
imp 12080 14409
imp 14406 14410
imp 14404 14411
all 14412
= 3235 1526
imp 14414 89
all 14415
imp 14416 89
imp 14417 3904
= 13180 1163
imp 13240 3916
imp 14420 89
imp 14421 89
imp 3281 14422
imp 14423 89
imp 14424 89
imp 14419 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 4125 14439
imp 14440 89
imp 14418 14441
imp 14442 89
+ 1058 776
= 14444 909
imp 13796 9466
imp 10968 14446
imp 1162 14447
imp 14445 14448
imp 14443 14449
all 14450
all 14451
= 4284 1491
imp 14453 89
all 14454
imp 14455 89
imp 14456 4002
= 13290 1126
imp 13350 4039
imp 14459 89
imp 14460 89
imp 4320 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 4200 14478
imp 14479 89
imp 14457 14480
imp 14481 89
imp 1014 10812
imp 11063 14483
imp 2882 14484
imp 11039 14485
imp 14482 14486
all 14487
all 14488
all 14489
= 4389 1172
imp 14491 89
all 14492
imp 14493 89
imp 14494 1117
= 13400 2847
imp 4423 13463
imp 14497 89
imp 14498 89
imp 14496 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 4288 14513
imp 14514 89
imp 14495 14515
imp 14516 89
imp 12943 1458
imp 3056 14518
imp 14342 14519
imp 14517 14520
all 14521
all 14522
all 14523
all 14524
spec 14282 859 14283
spec 14525 127 14526
spec 14490 450 14527
spec 14452 17 14528
spec 14413 988 14529
spec 14374 1 14530
mp 14336 14531 2755
mp 14311 14532 2755
mp 1811 14533 2755
mp 12822 14534 13859
mp 3674 14535 2755
refl 13900
law 14537
subst 14310 13900 17 14536 14538
subst 14309 17 13900 14539 14141
subst 14149 17 13897 14306 14540
subst 13910 13912 12767 14146 14541
* 1 5618
* 5 5576
* 1 14544
* 127 5723
* 5 14546
* 1 14547
* 5 5571
* 1 14549
* 1 5619
* 5 5661
* 1 14552
* 142 5723
* 5 14554
* 1 14555
* 5 5586
* 1 14557
+ 14556 14558
+ 14553 14559
+ 14551 14560
+ 14550 14561
+ 14548 14562
+ 14545 14563
+ 14543 14564
= 1 13909
+ 14548 14550
+ 14545 14567
+ 14543 14568
+ 14561 14569
* 17 5723
* 5 14571
* 598 605
* 450 14573
* 17 14574
* 5 14575
* 17 5686
* 5 14577
+ 14576 14578
+ 14572 14579
+ 4477 14580
* 5 2564
* 17 5586
* 5 14583
* 142 14573
* 17 14585
* 5 14586
* 17 5581
* 5 14588
+ 14587 14589
+ 14584 14590
+ 14582 14591
+ 14581 14592
= 14593 1
+ 14550 14560
+ 14548 14595
+ 14545 14596
+ 14543 14597
+ 14551 14598
+ 14589 14580
+ 14587 14600
+ 14584 14601
+ 14582 14602
+ 4477 14603
= 14604 1
+ 14551 14597
+ 14543 14606
+ 4477 14602
+ 14582 14608
+ 14582 1
= 14609 14610
= 14608 1
+ 14551 14596
+ 14545 14613
+ 4477 14601
+ 14584 14615
+ 14584 1
= 14616 14617
= 14615 1
+ 14551 14595
+ 14548 14620
+ 4477 14600
+ 14587 14622
+ 14587 1
= 14623 14624
+ 14589 1
+ 4477 14626
+ 4477 1
+ 14589 14628
= 14627 14629
* 17 5571
+ 14631 8
+ 14631 1
+ 5 14633
= 14632 14634
all 14635
spec 34 14551 2755
spec 14636 14550 14637
spec 14630 14560 14638
refl 14621
law 14640
subst 14625 14620 14562 14639 14641
+ 4477 14624
+ 14587 14628
= 14643 14644
spec 14636 14548 14637
spec 14645 14595 14646
subst 14619 14621 14563 14642 14647
refl 14614
law 14649
subst 14618 14613 14563 14648 14650
+ 4477 14617
+ 14584 14628
= 14652 14653
spec 14636 14545 14637
spec 14654 14596 14655
subst 14612 14614 14564 14651 14656
refl 14607
law 14658
subst 14611 14606 14564 14657 14659
+ 4477 14610
+ 14582 14628
= 14661 14662
spec 14636 14543 14637
spec 14663 14597 14664
subst 14605 14607 14565 14660 14665
+ 14560 14569
+ 14551 14667
+ 14580 14592
+ 4477 14669
= 14670 14628
= 14669 1
+ 14550 14559
+ 14548 14673
+ 14545 14674
+ 14543 14675
+ 14553 14676
+ 14589 14579
+ 14587 14678
+ 14584 14679
+ 14582 14680
+ 14572 14681
= 14682 1
+ 14553 14675
+ 14543 14684
+ 14572 14680
+ 14582 14686
= 14687 14610
= 14686 1
+ 14553 14674
+ 14545 14690
+ 14572 14679
+ 14584 14692
= 14693 14617
= 14692 1
+ 14553 14673
+ 14548 14696
+ 14572 14678
+ 14587 14698
= 14699 14624
+ 14572 14626
+ 14572 1
+ 14589 14702
= 14701 14703
* 127 14573
* 17 14705
+ 14706 8
+ 14706 1
+ 5 14708
= 14707 14709
all 14710
spec 34 14553 2755
spec 14711 14550 14712
spec 14704 14559 14713
refl 14697
law 14715
subst 14700 14696 14595 14714 14716
+ 14572 14624
+ 14587 14702
= 14718 14719
spec 14711 14548 14712
spec 14720 14673 14721
subst 14695 14697 14596 14717 14722
refl 14691
law 14724
subst 14694 14690 14596 14723 14725
+ 14572 14617
+ 14584 14702
= 14727 14728
spec 14711 14545 14712
spec 14729 14674 14730
subst 14689 14691 14597 14726 14731
refl 14685
law 14733
subst 14688 14684 14597 14732 14734
+ 14572 14610
+ 14582 14702
= 14736 14737
spec 14711 14543 14712
spec 14738 14675 14739
subst 14683 14685 14598 14735 14740
+ 14559 14569
+ 14553 14742
+ 14579 14592
+ 14572 14744
= 14745 14702
= 14744 1
+ 14550 14558
+ 14548 14748
+ 14545 14749
+ 14543 14750
+ 14556 14751
+ 14589 14578
+ 14587 14753
+ 14584 14754
+ 14582 14755
+ 14576 14756
= 14757 1
+ 14556 14750
+ 14543 14759
+ 14576 14755
+ 14582 14761
= 14762 14610
= 14761 1
+ 14556 14749
+ 14545 14765
+ 14576 14754
+ 14584 14767
= 14768 14617
= 14767 1
+ 14556 14748
+ 14548 14771
+ 14576 14753
+ 14587 14773
= 14774 14624
+ 14576 14626
+ 14576 1
+ 14589 14777
= 14776 14778
* 605 776
* 598 14780
* 127 14781
* 17 14782
+ 14783 8
+ 14783 1
+ 5 14785
= 14784 14786
all 14787
spec 34 14556 2755
spec 14788 14550 14789
spec 14779 14558 14790
refl 14772
law 14792
subst 14775 14771 14673 14791 14793
+ 14576 14624
+ 14587 14777
= 14795 14796
spec 14788 14548 14789
spec 14797 14748 14798
subst 14770 14772 14674 14794 14799
refl 14766
law 14801
subst 14769 14765 14674 14800 14802
+ 14576 14617
+ 14584 14777
= 14804 14805
spec 14788 14545 14789
spec 14806 14749 14807
subst 14764 14766 14675 14803 14808
refl 14760
law 14810
subst 14763 14759 14675 14809 14811
+ 14576 14610
+ 14582 14777
= 14813 14814
spec 14788 14543 14789
spec 14815 14750 14816
subst 14758 14760 14676 14812 14817
+ 14558 14569
+ 14556 14819
+ 14578 14592
+ 14576 14821
= 14822 14777
= 14821 1
+ 14558 14568
+ 14543 14825
+ 14578 14591
+ 14582 14827
= 14828 14610
= 14827 1
+ 14558 14567
+ 14545 14831
+ 14578 14590
+ 14584 14833
= 14834 14617
= 14833 1
+ 14558 14550
+ 14548 14837
+ 14578 14589
+ 14587 14839
= 14840 14624
+ 14578 1
+ 1 14578
= 14842 14843
spec 15 14558 2755
spec 14844 14550 14845
refl 14838
law 14847
subst 14841 14837 14748 14846 14848
+ 14578 14624
+ 14587 14842
= 14850 14851
* 598 776
* 127 14853
* 17 14854
+ 14855 8
+ 14855 1
+ 5 14857
= 14856 14858
all 14859
spec 34 14558 2755
spec 14860 14548 14861
spec 14852 14550 14862
subst 14836 14838 14749 14849 14863
refl 14832
law 14865
subst 14835 14831 14749 14864 14866
+ 14578 14617
+ 14584 14842
= 14868 14869
spec 14860 14545 14861
spec 14870 14567 14871
subst 14830 14832 14750 14867 14872
refl 14826
law 14874
subst 14829 14825 14750 14873 14875
+ 14578 14610
+ 14582 14842
= 14877 14878
spec 14860 14543 14861
spec 14879 14568 14880
subst 14824 14826 14751 14876 14881
refl 14820
law 14883
subst 14823 14819 14751 14882 14884
+ 14579 1
+ 14576 14842
= 14886 14887
+ 14783 5
+ 14889 1
= 14890 14784
all 14891
spec 23 14556 2755
spec 14892 14558 14893
spec 14888 14569 14894
subst 14747 14820 14752 14885 14895
subst 14747 14752 14676 14818 14896
refl 14743
law 14898
subst 14746 14742 14676 14897 14899
+ 14580 1
+ 14572 14886
= 14901 14902
+ 14706 5
+ 14904 1
= 14905 14707
all 14906
spec 23 14553 2755
spec 14907 14559 14908
spec 14903 14569 14909
subst 14672 14743 14677 14900 14910
subst 14672 14677 14598 14741 14911
refl 14668
law 14913
subst 14671 14667 14598 14912 14914
+ 14581 1
+ 4477 14901
= 14916 14917
+ 14631 5
+ 14919 1
= 14920 14632
all 14921
spec 23 14551 2755
spec 14922 14560 14923
spec 14918 14569 14924
subst 14594 14668 14599 14915 14925
subst 14594 14599 14565 14666 14926
+ 14561 13901
+ 14581 13908
= 14929 14916
= 13908 1
+ 14543 14550
* 13717 14932
+ 14582 14589
* 13604 14934
= 14935 1
+ 14545 14548
+ 14932 14937
+ 14584 14587
+ 14934 14939
= 14940 1
+ 14550 14937
+ 14543 14942
+ 14589 14939
+ 14582 14944
= 14945 14610
= 14944 1
+ 14550 14548
+ 14545 14948
+ 14589 14587
+ 14584 14950
= 14951 14617
+ 1 14589
= 14626 14953
spec 15 14550 2755
spec 14954 14548 14955
refl 14949
law 14957
subst 14952 14948 14567 14956 14958
+ 14589 14617
+ 14584 14626
= 14960 14961
* 127 5602
* 17 14963
+ 14964 8
+ 14964 1
+ 5 14966
= 14965 14967
all 14968
spec 34 14550 2755
spec 14969 14545 14970
spec 14962 14548 14971
subst 14947 14949 14568 14959 14972
refl 14943
law 14974
subst 14946 14942 14568 14973 14975
+ 14934 1
+ 14582 14626
= 14977 14978
* 17 5576
+ 14980 5
+ 14981 1
+ 14980 8
= 14982 14983
all 14984
spec 23 14543 2755
spec 14985 14550 14986
spec 14979 14937 14987
subst 14941 14943 14569 14976 14988
* 51 14932
* 450 14932
+ 14990 14991
* 51 14934
* 598 14934
+ 14993 14994
= 14995 1
+ 14932 14991
+ 14934 14994
= 14998 14977
= 14994 1
* 450 14543
* 450 14550
+ 15001 15002
* 598 14582
* 598 14589
+ 15004 15005
= 15006 1
+ 14545 15002
+ 14584 15005
= 15009 14617
= 15005 1
* 450 14549
* 1 15012
* 598 14588
* 5 15014
= 15015 59
= 15014 1
* 450 5571
* 5 15018
* 598 5581
* 17 15020
= 15021 70
= 15020 1
* 5576 598
* 5586 1
* 142 3824
= 15025 15026
spec 5922 450 5923
spec 15027 598 15028
* 3382 598
* 598 142
* 15031 605
= 15032 7898
spec 4512 127 4513
refl 15030
law 15035
subst 15033 3382 5576 15034 15036
= 1 15032
* 15031 1
* 598 2334
= 15039 15040
spec 4542 127 4543
spec 15041 598 15042
subst 15038 15030 15018 15043 15036
subst 15023 15030 15024 15037 15044
subst 15023 15024 14546 15029 15045
refl 15019
law 15047
subst 15022 15018 14546 15046 15048
* 4518 5571
spec 4523 5571 4524
* 2299 5571
* 4527 5581
* 1 5581
= 15053 15054
refl 15052
law 15056
subst 15055 2299 4518 4530 15057
= 1 15053
spec 4537 5571 4544
subst 15059 15052 15012 15060 15057
subst 15017 15052 15050 15058 15061
subst 15017 15050 15019 15051 15062
subst 15017 15019 14547 15049 15063
refl 15013
law 15065
subst 15016 15012 14547 15064 15066
* 5888 14549
* 8013 1
* 5 3824
= 15069 15070
spec 85 450 6006
spec 15071 14549 15072
* 2301 14549
* 5734 14588
* 1 14588
= 15075 15076
spec 4512 1 4513
refl 15074
law 15079
subst 15077 2301 5888 15078 15080
= 1 15075
spec 4542 1 4543
spec 9390 14549 15083
subst 15082 15074 15002 15084 15080
subst 15011 15074 15068 15081 15085
subst 15011 15068 15013 15073 15086
subst 15011 15013 14548 15067 15087
refl 15008
law 15089
subst 15010 15002 14548 15088 15090
+ 1 15005
= 15006 15092
= 15004 1
* 450 5618
* 1 15095
* 598 2564
* 5 15097
= 15098 59
= 15097 1
* 5 3382
* 17 15031
= 15102 70
refl 15101
law 15104
subst 15103 3382 5576 15034 15105
* 4518 127
spec 4523 127 4524
* 2299 127
* 4527 142
= 15110 5909
refl 15109
law 15112
subst 15111 2299 4518 4530 15113
= 1 15110
spec 4537 127 4544
subst 15115 15109 15095 15116 15113
subst 15100 15109 15107 15114 15117
subst 15100 15107 15101 15108 15118
subst 15100 15101 14544 15106 15119
refl 15096
law 15121
subst 15099 15095 14544 15120 15122
* 5888 5618
spec 15071 5618 15072
* 2301 5618
* 5734 2564
* 1 2564
= 15127 15128
refl 15126
law 15130
subst 15129 2301 5888 15078 15131
= 1 15127
spec 9390 5618 15083
subst 15133 15126 15001 15134 15131
subst 15094 15126 15124 15132 15135
subst 15094 15124 15096 15125 15136
subst 15094 15096 14545 15123 15137
refl 15003
law 15139
subst 15093 15001 14545 15138 15140
subst 15007 15008 14937 15091 15141
* 598 14610
+ 15004 3824
= 15143 15144
spec 9048 14543 9049
spec 15145 14550 15146
subst 15000 15003 14937 15142 15147
refl 14997
law 15149
subst 14999 14991 14937 15148 15150
+ 1 14994
= 14995 15152
= 14993 1
* 51 14543
* 51 14550
+ 15155 15156
* 51 14582
* 51 14589
+ 15158 15159
= 15160 1
+ 14543 15156
+ 14582 15159
= 15163 14610
spec 56 14550 2755
refl 15162
law 15166
subst 15164 15156 14550 15165 15167
+ 1 15159
= 15160 15169
spec 56 14543 2755
refl 15157
law 15172
subst 15170 15155 14543 15171 15173
subst 15161 15162 14932 15168 15174
* 51 14610
+ 15158 55
= 15176 15177
* 51 8
+ 248 55
= 15179 15180
all 15181
spec 74 51 2755
spec 15182 14543 15183
spec 15178 14550 15184
subst 15154 15157 14932 15175 15185
refl 14992
law 15187
subst 15153 14990 14932 15186 15188
subst 14996 14997 14938 15151 15189
spec 14097 14932 14098
subst 14936 14992 14938 15190 15191
subst 14936 14938 14569 14989 15192
* 13717 13900
* 13604 13907
= 15195 14095
= 13907 1
* 1 8013
+ 64 15198
* 15199 127
* 5 8015
+ 4481 15201
* 15202 142
= 15203 1
* 64 127
* 15198 127
+ 15205 15206
* 4481 142
* 15201 142
+ 15208 15209
= 15210 1
+ 14543 15206
+ 14582 15209
= 15213 14610
= 15209 1
* 8013 127
* 1 15216
* 8015 142
* 5 15218
= 15219 59
= 15218 1
* 5 4509
* 605 142
* 17 15223
= 15224 70
spec 7899 127 7900
refl 15222
law 15227
subst 15225 4509 5571 15226 15228
spec 8066 127 8067
subst 15221 15222 14549 15229 15230
refl 15217
law 15232
subst 15220 15216 14549 15231 15233
* 15201 1
* 5 8064
= 15235 15236
spec 85 8013 6006
spec 15237 127 15238
subst 15215 15217 14550 15234 15239
refl 15212
law 15241
subst 15214 15206 14550 15240 15242
+ 1 15209
= 15210 15244
* 4481 1
* 5 70
= 15246 15247
spec 85 5 6006
spec 15248 127 15249
refl 15207
law 15251
subst 15245 15205 14543 15250 15252
subst 15211 15212 14932 15243 15253
* 15202 1
+ 15246 15235
= 15255 15256
+ 2569 5
* 15258 1
+ 4483 59
= 15259 15260
all 15261
spec 80 64 2755
spec 15262 15198 15263
spec 15257 127 15264
subst 15204 15207 14932 15254 15265
= 13907 5909
= 13906 1
+ 5 8013
* 15269 1
+ 17 8015
* 15271 5
= 15272 1
+ 59 15069
* 8015 5
+ 69 15275
= 15276 1
+ 64 15069
+ 4481 15275
+ 4481 1
= 15279 15280
= 15275 1
* 5 4493
* 17 7906
= 15284 1
* 64 598
spec 15248 598 15249
* 69 605
= 15288 7898
= 70 5511
spec 66 5 2755
spec 15290 1 15291
refl 9465
law 15293
subst 15289 59 64 15292 15294
= 1 15288
spec 4489 1 4490
spec 84 598 15297
subst 15296 9465 15283 15298 15294
subst 15285 9465 15286 15295 15299
subst 15285 15286 15198 15287 15300
* 17 4538
= 15302 70
refl 15070
law 15304
subst 15303 3824 4493 7915 15305
spec 8066 1 8067
subst 15282 15070 15283 15306 15307
subst 15282 15283 15198 15301 15308
refl 15278
law 15310
subst 15281 15069 15198 15309 15311
+ 1 15275
= 15276 15313
refl 15274
law 15315
subst 15314 59 64 15292 15316
subst 15277 15278 15199 15312 15317
* 15271 1
+ 70 8064
= 15319 15320
* 150 1
+ 339 59
= 15322 15323
all 15324
spec 80 5 2755
spec 15325 8013 15326
spec 15321 1 15327
subst 15273 15274 15199 15318 15328
= 13906 64
= 12767 1
* 13604 5
* 13672 17
= 15333 1
+ 248 5734
+ 13935 8034
= 15336 1
+ 5 5734
+ 17 8034
= 15339 25
refl 15338
law 15341
subst 15340 5734 8013 8037 15342
= 15336 9021
spec 56 5 2755
refl 15335
law 15346
subst 15344 248 5 15345 15347
subst 15337 15338 15269 15343 15348
spec 14131 5 14132
subst 15334 15335 15269 15349 15350
= 12767 5511
refl 988
law 15353
subst 15352 859 13604 13708 15354
subst 15331 15332 15269 15351 15355
refl 13899
law 15357
subst 15330 988 15269 15356 15358
subst 15268 15270 15199 15329 15359
subst 15267 13899 15199 15360 14538
subst 15197 15200 14932 15266 15361
refl 15194
law 15363
subst 15196 13900 14932 15362 15364
* 1 13907
= 13908 15366
refl 13901
law 15368
subst 15367 649 13717 13759 15369
subst 14931 15194 14933 15365 15370
subst 14931 14933 14569 15193 15371
refl 14928
law 15373
subst 14930 13901 14569 15372 15374
+ 1 13908
= 13909 15376
= 13905 1
+ 14551 14553
* 13604 15379
+ 4477 14572
* 13672 15381
= 15382 1
+ 15379 14559
+ 15381 1
+ 4477 14702
= 15385 15386
spec 14922 14553 14923
spec 15387 14559 15388
* 51 15379
* 598 15379
+ 15390 15391
* 51 15381
* 605 15381
+ 15393 15394
= 15395 1
+ 15379 15391
+ 15381 15394
= 15398 15385
= 15394 1
+ 14558 14556
spec 14844 14556 14845
* 598 14551
* 598 14553
+ 15403 15404
* 605 4477
* 605 14572
+ 15406 15407
= 15408 1
+ 14558 15404
+ 14578 15407
= 15411 14842
= 15407 1
* 598 14552
* 1 15414
* 605 14571
* 5 15416
= 15417 59
= 15416 1
* 598 5661
* 5 15420
* 605 5723
* 17 15422
= 15423 70
= 15422 1
* 142 6884
* 450 6906
= 15427 2301
spec 7899 450 7900
refl 15426
law 15430
subst 15428 6884 5723 15429 15431
* 5586 450
* 5686 1
* 450 3833
= 15434 15435
spec 9391 598 9392
spec 15436 450 15437
* 15031 450
* 605 450
* 15440 598
= 15441 4493
spec 7899 142 7900
refl 15439
law 15444
subst 15442 15031 5586 15443 15445
= 1 15441
* 15440 1
* 605 2301
= 15448 15449
spec 7923 142 7924
spec 15450 450 15451
subst 15447 15439 15420 15452 15445
subst 15425 15439 15433 15446 15453
subst 15425 15433 15426 15438 15454
subst 15425 15426 14554 15432 15455
refl 15421
law 15457
subst 15424 15420 14554 15456 15458
* 8013 5661
spec 8066 5661 8067
* 5734 5661
* 8034 5723
* 1 5723
= 15463 15464
refl 15462
law 15466
subst 15465 5734 8013 8037 15467
= 1 15463
spec 8078 5661 8079
subst 15469 15462 15414 15470 15467
subst 15419 15462 15460 15468 15471
subst 15419 15460 15421 15461 15472
subst 15419 15421 14555 15459 15473
refl 15415
law 15475
subst 15418 15414 14555 15474 15476
* 4493 14552
spec 7909 14552 7910
* 3824 14552
* 4538 14571
* 1 14571
= 15481 15482
refl 15480
law 15484
subst 15483 3824 4493 7915 15485
= 1 15481
spec 4541 14552 7925
subst 15487 15480 15404 15488 15485
subst 15413 15480 15478 15486 15489
subst 15413 15478 15415 15479 15490
subst 15413 15415 14556 15477 15491
refl 15410
law 15493
subst 15412 15404 14556 15492 15494
+ 1 15407
= 15408 15496
= 15406 1
* 598 5619
* 1 15499
* 605 2559
* 5 15501
= 15502 59
= 15501 1
* 5 15031
* 17 15440
= 15506 70
refl 15505
law 15508
subst 15507 15031 5586 15443 15509
* 8013 142
spec 8066 142 8067
* 5734 142
* 8034 450
= 15514 5888
refl 15513
law 15516
subst 15515 5734 8013 8037 15517
= 1 15514
spec 8078 142 8079
subst 15519 15513 15499 15520 15517
subst 15504 15513 15511 15518 15521
subst 15504 15511 15505 15512 15522
subst 15504 15505 14557 15510 15523
refl 15500
law 15525
subst 15503 15499 14557 15524 15526
* 4493 5619
spec 7909 5619 7910
* 3824 5619
* 4538 2559
* 1 2559
= 15531 15532
refl 15530
law 15534
subst 15533 3824 4493 7915 15535
= 1 15531
spec 4541 5619 7925
subst 15537 15530 15403 15538 15535
subst 15498 15530 15528 15536 15539
subst 15498 15528 15500 15529 15540
subst 15498 15500 14558 15527 15541
refl 15405
law 15543
subst 15497 15403 14558 15542 15544
subst 15409 15410 15401 15495 15545
* 605 14628
+ 15406 3833
= 15547 15548
all 8284
spec 74 598 2755
spec 15550 14551 15551
spec 15549 14553 15552
subst 15400 15405 15401 15546 15553
subst 15400 15401 14559 15402 15554
refl 15397
law 15556
subst 15399 15391 14559 15555 15557
+ 1 15394
= 15395 15559
= 15393 1
* 51 14551
* 51 14553
+ 15562 15563
* 51 4477
* 51 14572
+ 15565 15566
= 15567 1
+ 14551 15563
+ 4477 15566
= 15570 14628
spec 56 14553 2755
refl 15569
law 15573
subst 15571 15563 14553 15572 15574
+ 1 15566
= 15567 15576
spec 56 14551 2755
refl 15564
law 15579
subst 15577 15562 14551 15578 15580
subst 15568 15569 15379 15575 15581
* 51 14628
+ 15565 55
= 15583 15584
spec 15182 14551 15183
spec 15585 14553 15586
subst 15561 15564 15379 15582 15587
refl 15392
law 15589
subst 15560 15390 15379 15588 15590
subst 15396 15397 15384 15558 15591
spec 14131 15379 14132
subst 15383 15392 15384 15592 15593
subst 15383 15384 14561 15389 15594
* 13604 13897
* 13672 13904
= 15597 14129
= 13904 1
* 1 4518
+ 64 15600
* 15601 142
+ 4481 8001
* 15603 450
= 15604 1
* 64 142
* 15600 142
+ 15606 15607
* 8001 450
+ 4482 15609
= 15610 1
+ 14551 15607
+ 4477 15609
= 15613 14628
= 15609 1
* 4518 142
* 1 15616
* 4520 450
* 5 15618
= 15619 59
= 15618 1
* 5 5226
* 17 6884
= 15623 70
spec 4512 142 4513
refl 15622
law 15626
subst 15624 5226 5661 15625 15627
spec 4523 142 4524
subst 15621 15622 14552 15628 15629
refl 15617
law 15631
subst 15620 15616 14552 15630 15632
* 8001 1
* 5 4521
= 15634 15635
spec 85 4518 6006
spec 15636 142 15637
subst 15615 15617 14553 15633 15638
refl 15612
law 15640
subst 15614 15607 14553 15639 15641
+ 1 15609
= 15610 15643
spec 15248 142 15249
refl 15608
law 15646
subst 15644 15606 14551 15645 15647
subst 15611 15612 15379 15642 15648
* 15603 1
+ 15246 15634
= 15650 15651
spec 15262 15600 15263
spec 15652 142 15653
subst 15605 15608 15379 15649 15654
= 13904 5888
= 13903 1
+ 1 5888
* 5 15658
* 17 15269
= 15660 1
* 5 5888
+ 59 15662
+ 69 8014
= 15664 1
+ 64 15662
+ 4481 8014
= 15667 15280
= 8014 1
* 64 450
spec 15248 450 15249
= 8020 4493
refl 1554
law 15673
subst 15672 59 64 15292 15674
= 1 8020
spec 84 450 15297
subst 15676 1554 15662 15677 15674
subst 15669 1554 15670 15675 15678
subst 15669 15670 15600 15671 15679
refl 15666
law 15681
subst 15668 15662 15600 15680 15682
+ 1 8014
= 15664 15684
refl 15663
law 15686
subst 15685 59 64 15292 15687
subst 15665 15666 15601 15683 15688
* 127 8
+ 163 339
= 15690 15691
all 15692
spec 74 5 2755
spec 15693 1 15694
spec 72 5888 15695
subst 15661 15663 15601 15689 15696
= 13903 70
= 988 1
* 13717 1
= 15332 1
+ 55 2301
= 15335 1
+ 1 2301
= 15338 8
refl 15704
law 15706
subst 15705 2301 5888 15078 15707
= 15335 9017
spec 56 1 2755
refl 15702
law 15711
subst 15709 55 1 15710 15712
subst 15703 15704 15658 15708 15713
spec 14097 1 14098
subst 15701 15702 15658 15714 15715
= 988 64
refl 12764
law 15718
subst 15717 649 13717 13759 15719
subst 15699 15700 15658 15716 15720
refl 13896
law 15722
subst 15698 12764 15658 15721 15723
subst 15657 15659 15601 15697 15724
subst 15656 13896 15601 15725 14305
subst 15599 15602 15379 15655 15726
refl 15596
law 15728
subst 15598 13897 15379 15727 15729
* 1 13904
= 13905 15731
refl 13898
law 15733
subst 15732 859 13604 13708 15734
subst 15378 15596 15380 15730 15735
subst 15378 15380 14561 15595 15736
refl 13902
law 15738
subst 15377 13898 14561 15737 15739
subst 13910 14928 14570 15375 15740
subst 13910 14570 14565 14927 15741
subst 14566 13902 14565 15742 15739
* 5 5723
* 1 15744
+ 15745 15198
+ 15600 15746
+ 64 15747
* 15748 8765
* 17 14573
* 5 15750
+ 15751 15201
+ 8001 15752
+ 4481 15753
* 15754 8801
= 15755 1
+ 14543 14551
+ 15757 14597
+ 14582 4477
+ 15759 14602
= 15760 1
+ 15759 1
= 15762 14662
spec 14985 14551 14986
spec 15763 14597 15764
subst 15761 14607 14565 14660 15765
* 64 8765
* 15747 8765
+ 15767 15768
* 4481 8801
* 15753 8801
+ 15770 15771
= 15772 1
+ 15757 15768
+ 15759 15771
= 15775 15762
= 15771 1
+ 14545 14553
+ 15778 14674
+ 14584 14572
+ 15780 14679
= 15781 1
+ 15780 1
= 15783 14728
* 127 5686
* 17 15785
+ 15786 5
+ 15787 1
+ 15786 8
= 15788 15789
all 15790
spec 23 14545 2755
spec 15791 14553 15792
spec 15784 14674 15793
subst 15782 14691 14597 14726 15794
* 15600 8765
* 15746 8765
+ 15796 15797
* 8001 8801
* 15752 8801
+ 15799 15800
= 15801 1
+ 15778 15797
+ 15780 15800
= 15804 15783
= 15800 1
+ 14548 14556
+ 15807 14748
+ 14587 14576
+ 15809 14753
= 15810 1
+ 15809 1
= 15812 14796
* 450 14780
* 127 15814
* 17 15815
+ 15816 5
+ 15817 1
+ 15816 8
= 15818 15819
all 15820
spec 23 14548 2755
spec 15821 14556 15822
spec 15813 14748 15823
subst 15811 14772 14674 14794 15824
* 15745 8765
* 15198 8765
+ 15826 15827
* 15751 8801
* 15201 8801
+ 15829 15830
= 15831 1
+ 15807 15827
+ 15809 15830
= 15834 15812
= 15830 1
* 15198 142
+ 15206 15837
* 15201 450
+ 15209 15839
= 15840 1
+ 14550 15837
+ 14589 15839
= 15843 14626
= 15839 1
* 1 15511
* 8015 450
* 5 15847
= 15848 59
= 15847 1
subst 15850 15505 14557 15510 15512
refl 15846
law 15852
subst 15849 15511 14557 15851 15853
spec 15237 142 15238
subst 15845 15846 14558 15854 15855
refl 15842
law 15857
subst 15844 15837 14558 15856 15858
+ 1 15839
= 15840 15860
refl 15838
law 15862
subst 15861 15206 14550 15240 15863
subst 15841 15842 14748 15859 15864
* 15201 143
+ 15209 15235
= 15866 15867
* 17 8231
* 15869 8
* 15869 5
* 15869 1
+ 15871 15872
= 15870 15873
all 15874
spec 74 15198 2755
spec 15875 127 15876
spec 15868 142 15877
subst 15836 15838 14748 15865 15878
refl 15833
law 15880
subst 15835 15827 14748 15879 15881
+ 1 15830
= 15831 15883
= 15829 1
* 15745 127
* 15745 142
+ 15886 15887
* 15751 142
* 15751 450
+ 15889 15890
= 15891 1
+ 14548 15887
+ 14587 15890
= 15894 14624
= 15890 1
* 15744 142
* 1 15897
* 15750 450
* 5 15899
= 15900 59
= 15899 1
* 5723 142
* 5 15903
* 14573 450
* 17 15905
= 15906 70
= 15905 1
* 450 5586
* 598 5686
= 15910 1
* 5661 598
* 5723 1
* 450 3824
= 15913 15914
spec 9391 450 9392
spec 15915 598 15916
* 5226 598
* 6884 605
= 15919 7898
refl 15918
law 15921
subst 15920 5226 5661 15625 15922
= 1 15919
* 6884 1
* 598 2301
= 15925 15926
spec 4542 142 4543
spec 15927 598 15928
subst 15924 15918 15909 15929 15922
subst 15911 15918 15912 15923 15930
subst 15911 15912 14554 15917 15931
* 450 15031
* 598 15440
= 15934 3824
refl 15933
law 15936
subst 15935 15031 5586 15443 15937
* 14573 1
* 598 3833
= 15939 15940
spec 4542 598 4543
spec 15941 142 15942
subst 15908 15933 15909 15938 15943
subst 15908 15909 14554 15932 15944
refl 15904
law 15946
subst 15907 15903 14554 15945 15947
* 15750 1
* 17 15939
= 15949 15950
spec 4489 5723 4490
spec 15951 142 15952
subst 15902 15904 14555 15948 15953
refl 15898
law 15955
subst 15901 15897 14555 15954 15956
* 15751 1
* 5 15949
= 15958 15959
spec 85 15744 6006
spec 15960 142 15961
subst 15896 15898 14556 15957 15962
refl 15893
law 15964
subst 15895 15887 14556 15963 15965
+ 1 15890
= 15891 15967
= 15889 1
* 15744 127
* 1 15970
* 15750 142
* 5 15972
= 15973 59
= 15972 1
* 5723 127
* 5 15976
* 14573 142
* 17 15978
= 15979 70
= 15978 1
* 450 4509
* 598 15223
= 15983 3824
refl 15982
law 15985
subst 15984 4509 5571 15226 15986
spec 15941 127 15942
subst 15981 15982 15018 15987 15988
subst 15981 15018 14546 15046 15989
refl 15977
law 15991
subst 15980 15976 14546 15990 15992
spec 15951 127 15952
subst 15975 15977 14547 15993 15994
refl 15971
law 15996
subst 15974 15970 14547 15995 15997
spec 15960 127 15961
subst 15969 15971 14548 15998 15999
refl 15888
law 16001
subst 15968 15886 14548 16000 16002
subst 15892 15893 15807 15966 16003
* 15751 143
+ 15889 15958
= 16005 16006
* 127 14780
* 17 16008
* 16009 8
* 16009 5
* 16009 1
+ 16011 16012
= 16010 16013
all 16014
spec 74 15745 2755
spec 16015 127 16016
spec 16007 142 16017
subst 15885 15888 15807 16004 16018
refl 15828
law 16020
subst 15884 15826 15807 16019 16021
subst 15832 15833 15808 15882 16022
* 15752 1
+ 15958 15235
= 16024 16025
+ 16009 5
* 16027 1
+ 16012 59
= 16028 16029
all 16030
spec 80 15745 2755
spec 16031 15198 16032
spec 16026 8765 16033
subst 15806 15828 15808 16023 16034
subst 15806 15808 14674 15825 16035
refl 15803
law 16037
subst 15805 15797 14674 16036 16038
+ 1 15800
= 15801 16040
= 15799 1
* 15600 127
+ 16043 15607
* 8001 142
+ 16045 15609
= 16046 1
+ 14545 15607
+ 14584 15609
= 16049 14617
refl 16048
law 16051
subst 16050 15607 14553 15639 16052
= 16046 15643
= 16045 1
* 1 15107
* 4520 142
* 5 16057
= 16058 59
= 16057 1
subst 16060 15101 14544 15106 15108
refl 16056
law 16062
subst 16059 15107 14544 16061 16063
spec 15636 127 15637
subst 16055 16056 14545 16064 16065
refl 16044
law 16067
subst 16054 16043 14545 16066 16068
subst 16047 16048 15778 16053 16069
* 8001 143
+ 16045 15634
= 16071 16072
* 17 7943
* 16074 8
* 16074 5
* 16074 1
+ 16076 16077
= 16075 16078
all 16079
spec 74 15600 2755
spec 16080 127 16081
spec 16073 142 16082
subst 16042 16044 15778 16070 16083
refl 15798
law 16085
subst 16041 15796 15778 16084 16086
subst 15802 15803 15779 16039 16087
* 15753 1
+ 15634 16024
= 16089 16090
+ 16074 5
* 16092 1
+ 16077 59
= 16093 16094
all 16095
spec 80 15600 2755
spec 16096 15746 16097
spec 16091 8765 16098
subst 15777 15798 15779 16088 16099
subst 15777 15779 14597 15795 16100
refl 15774
law 16102
subst 15776 15768 14597 16101 16103
+ 1 15771
= 15772 16105
= 15770 1
+ 15205 15606
+ 15208 4482
= 16109 1
+ 14543 15606
+ 14582 4482
= 16112 14610
refl 16111
law 16114
subst 16113 15606 14551 15645 16115
+ 1 4482
= 16109 16117
refl 16108
law 16119
subst 16118 15205 14543 15250 16120
subst 16110 16111 15757 16116 16121
* 4481 143
+ 15208 15246
= 16123 16124
* 2569 8
* 2569 5
+ 16127 4483
= 16126 16128
all 16129
spec 74 64 2755
spec 16130 127 16131
spec 16125 142 16132
subst 16107 16108 15757 16122 16133
refl 15769
law 16135
subst 16106 15767 15757 16134 16136
subst 15773 15774 15758 16104 16137
* 15754 1
+ 15246 16089
= 16139 16140
spec 15262 15747 15263
spec 16141 8765 16142
subst 15756 15769 15758 16138 16143
subst 15756 15758 14565 15766 16144
* 15748 907
* 15754 1701
= 16147 16139
spec 8005 127 8006
refl 16146
law 16150
subst 16148 907 8765 16149 16151
* 1 1701
= 13894 16153
= 13893 1
* 15269 15658
* 15271 15269
= 16157 1
+ 15601 15746
+ 15603 1
+ 8001 1
+ 4481 16161
= 16160 16162
+ 15258 1
+ 2569 8
= 16164 16165
all 16166
spec 23 64 2755
spec 16167 15600 16168
spec 16163 15746 16169
* 8013 15658
+ 15659 16171
* 8015 15269
+ 15660 16173
= 16174 1
+ 15601 16171
+ 15603 16173
= 16177 16160
= 16173 1
+ 15198 15745
+ 15201 1
+ 1 15201
= 16181 16182
spec 15 15198 2755
spec 16183 15745 16184
* 8013 5888
+ 15069 16186
* 8015 8013
+ 15275 16188
= 16189 1
+ 15198 16186
+ 15201 16188
= 16192 16181
= 16188 1
* 5 15464
* 5 14573
* 17 16196
= 16197 1
* 64 5723
spec 15248 5723 15249
* 59 5723
* 69 14573
* 1 14573
= 16202 16203
refl 16201
law 16205
subst 16204 59 64 15292 16206
= 1 16202
spec 84 5723 15297
subst 16208 16201 16195 16209 16206
subst 16198 16201 16199 16207 16210
subst 16198 16199 15745 16200 16211
* 598 5888
* 5 16213
* 605 8013
* 17 16215
= 16216 70
= 16215 1
* 1 6884
* 5 6906
= 16220 59
refl 16219
law 16222
subst 16221 6884 5723 15429 16223
* 4493 450
spec 7909 450 7910
* 3824 450
* 4538 598
= 16228 4493
refl 16227
law 16230
subst 16229 3824 4493 7915 16231
= 1 16228
spec 4541 450 7925
subst 16233 16227 16213 16234 16231
subst 16218 16227 16225 16232 16235
subst 16218 16225 16219 16226 16236
subst 16218 16219 15464 16224 16237
refl 16214
law 16239
subst 16217 16213 15464 16238 16240
spec 8066 5888 8067
subst 16194 16214 16195 16241 16242
subst 16194 16195 15745 16212 16243
refl 16191
law 16245
subst 16193 16186 15745 16244 16246
+ 1 16188
= 16189 16248
refl 16187
law 16250
subst 16249 15069 15198 15309 16251
subst 16190 16191 16180 16247 16252
* 8015 8
+ 15275 8064
= 16254 16255
* 8231 8
* 8231 5
* 8231 1
+ 16258 16259
= 16257 16260
all 16261
spec 74 8013 2755
spec 16262 1 16263
spec 16256 5888 16264
subst 16179 16187 16180 16253 16265
subst 16179 16180 15746 16185 16266
refl 16176
law 16268
subst 16178 16171 15746 16267 16269
+ 1 16173
= 16174 16271
refl 16172
law 16273
subst 16272 15659 15601 15697 16274
subst 16175 16176 16159 16270 16275
spec 15321 15658 15327
subst 16158 16172 16159 16276 16277
subst 16158 16159 15748 16170 16278
* 15269 12764
* 15271 988
= 16281 15319
refl 16280
law 16283
subst 16282 12764 15658 15721 16284
* 1 988
= 13893 16286
refl 12765
law 16288
subst 16287 988 15269 15356 16289
subst 16155 16280 16156 16285 16290
subst 16155 16156 15748 16279 16291
refl 12766
law 16293
subst 16154 12765 15748 16292 16294
subst 13895 16146 15749 16152 16295
subst 13895 15749 14565 16145 16296
subst 13895 14565 13902 15743 16297
subst 13895 13902 12767 14542 16298
mp 12768 13892 16299
mp 12763 2755 16300
intro 16301
gen 16302
mp 3676 3677 16303
intro 16304
dne 16305
mp 12731 2755 16306
intro 16307
gen 16308
mp 3676 3677 16309
intro 16310
dne 16311
mp 12698 2755 16312
intro 16313
gen 16314
mp 3676 3677 16315
intro 16316
dne 16317
intro 16318
intro 16319
intro 16320
gen 16321
gen 16322
gen 16323
gen 16324
gen 16325
mp 1739 12673 16326
intro 16327
mp 1226 2755 2755
intro 16329
intro 16330
mp 1228 2755 16331
intro 16332
dne 16333
spec 1121 127 2755
mp 1049 16335 2755
intro 16336
mp 1123 16334 16337
= 3856 127
= 4478 142
* 2428 605
= 16341 450
* 5226 776
= 16343 598
* 6884 809
= 16345 1
= 3008 1137
imp 16347 89
all 16348
imp 16349 89
+ 1142 809
= 17 16351
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 16350 16356
imp 16357 89
imp 16358 89
imp 1133 16359
imp 16360 89
imp 16361 89
imp 262 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
= 3122 2857
imp 16371 89
all 16372
imp 16373 89
+ 2862 909
= 17 16375
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 16374 16380
imp 16381 89
imp 16382 89
imp 2854 16383
imp 16384 89
imp 16385 89
imp 262 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
= 751 2857
imp 16395 89
all 16396
imp 16397 89
+ 2862 127
= 17 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 16398 16404
imp 16405 89
imp 16406 89
imp 2854 16407
imp 16408 89
imp 16409 89
imp 262 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
imp 16418 7230
imp 16394 16419
= 751 3031
imp 16421 89
all 16422
imp 16423 89
+ 3036 127
= 17 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16424 16430
imp 16431 89
imp 16432 89
imp 3028 16433
imp 16434 89
imp 16435 89
imp 262 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 119
imp 3194 16445
all 16446
spec 1456 909 2755
spec 16447 598 16448
spec 16420 17 16449
mp 16370 16450 2755
mp 1162 16451 2755
refl 598
law 16453
subst 3458 598 17 16452 16454
* 5888 809
= 16456 127
= 2834 1174
imp 16458 89
all 16459
imp 16460 89
+ 1179 776
= 17 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
imp 16469 89
imp 1170 16470
imp 16471 89
imp 16472 89
imp 262 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
= 751 1137
imp 16482 89
all 16483
imp 16484 89
+ 1142 127
= 17 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 16485 16491
imp 16492 89
imp 16493 89
imp 1133 16494
imp 16495 89
imp 16496 89
imp 262 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
= 598 1
imp 16505 16506
imp 16370 16507
imp 16418 119
imp 3080 16509
all 16510
spec 1456 809 2755
spec 16511 450 16512
spec 16508 5 16513
mp 16481 16514 2755
mp 1199 16515 2755
refl 450
law 16517
subst 3447 450 5 16516 16518
* 70 809
= 16520 127
imp 13796 7114
imp 4089 16522
= 751 1174
imp 16524 89
all 16525
imp 16526 89
+ 1179 127
= 17 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 16535 89
imp 1170 16536
imp 16537 89
imp 16538 89
imp 262 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16547 119
imp 1199 16548
all 16549
spec 1456 605 2755
spec 16550 142 16551
spec 16523 1 16552
mp 3966 16553 2755
imp 597 301
all 16555
all 16556
s 4876
= 648 16558
imp 16559 89
all 16560
imp 16561 89
* 1 16558
+ 16563 142
= 17 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16562 16569
imp 16570 89
imp 16571 89
imp 16557 16572
imp 16573 89
imp 16574 89
imp 262 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
+ 809 605
= 1124 16584
+ 1 776
= 7219 16586
= 142 776
imp 16587 16588
spec 7225 605 7226
spec 16589 809 16590
+ 909 142
= 16592 1
+ 909 776
= 1 16594
refl 16584
law 16596
subst 16595 16584 909 2755 16597
subst 16593 909 16584 16598 2755
mp 16585 16591 16599
subst 16583 127 605 16600 2755
mp 3783 16554 16601
subst 4936 142 1 16602 7233
subst 16521 1 142 16603 2755
subst 16457 5 450 16519 16604
subst 16346 17 598 16455 16605
intro 16606
mp 1201 2755 2755
intro 16608
intro 16609
mp 1203 2755 16610
intro 16611
dne 16612
mp 1201 16607 16613
intro 16614
mp 1014 2755 2755
intro 16616
intro 16617
mp 1203 2755 16618
intro 16619
dne 16620
mp 1014 16615 16621
intro 16622
mp 1204 2755 2755
intro 16624
intro 16625
mp 1206 2755 16626
intro 16627
dne 16628
mp 1204 16623 16629
intro 16630
mp 1199 2755 2755
intro 16632
intro 16633
mp 1206 2755 16634
intro 16635
dne 16636
mp 1199 16631 16637
intro 16638
mp 1207 2755 2755
intro 16640
intro 16641
mp 1209 2755 16642
intro 16643
dne 16644
mp 1207 16639 16645
intro 16646
mp 1162 2755 2755
intro 16648
intro 16649
mp 1209 2755 16650
intro 16651
dne 16652
mp 1162 16647 16653
intro 16654
mp 1210 2755 2755
intro 16656
intro 16657
mp 1212 2755 16658
intro 16659
dne 16660
mp 1210 16655 16661
intro 16662
mp 1125 2755 2755
intro 16664
intro 16665
mp 1212 2755 16666
intro 16667
dne 16668
mp 1125 16663 16669
intro 16670
mp 1213 16671 2755
mp 16344 2755 16672
intro 16673
gen 16674
mp 1215 2755 16675
intro 16676
dne 16677
mp 16342 2755 16678
intro 16679
gen 16680
mp 1218 2755 16681
intro 16682
dne 16683
mp 16340 2755 16684
intro 16685
gen 16686
mp 1221 2755 16687
intro 16688
dne 16689
mp 16339 2755 16690
intro 16691
gen 16692
mp 1224 16338 16693
intro 16694
dne 16695
intro 16696
intro 16697
intro 16698
intro 16699
intro 16700
gen 16701
gen 16702
gen 16703
gen 16704
gen 16705
gen 16706
gen 16707
mp 1469 16328 16708
intro 16709
= 648 4808
imp 16711 89
all 16712
imp 16713 89
+ 4813 142
= 17 16715
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16714 16720
imp 16721 89
imp 16722 89
imp 4806 16723
imp 16724 89
imp 16725 89
imp 262 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 4833 119
imp 16734 16735
all 16736
all 16737
imp 1456 16738
all 16739
imp 1356 119
imp 1297 16741
all 16742
all 16743
ind 1456
spec 1358 5 2755
mp 1297 16746 2755
subst 2444 51 1 12633 16747
intro 16748
intro 16749
gen 16750
gen 16751
mp 16744 16745 16752
= 17 389
imp 16754 89
imp 1014 16755
imp 16756 89
imp 16757 89
all 16758
= 184 918
imp 16760 89
all 16761
imp 16762 89
imp 16763 301
all 16764
all 16765
* 10004 5
s 16767
= 751 16768
imp 16769 89
all 16770
imp 16771 89
* 1 16768
+ 16773 127
= 17 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16772 16779
imp 16780 89
imp 16781 89
imp 16766 16782
imp 16783 89
imp 16784 89
imp 262 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
= 5 657
imp 16794 89
imp 3437 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16793 16800
spec 1427 17 2755
spec 16801 5 16802
mp 16734 16803 2755
= 17 657
imp 16805 89
imp 3437 16806
imp 16807 89
imp 16808 89
all 16809
= 648 16768
imp 16811 89
all 16812
imp 16813 89
+ 16773 142
= 17 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16814 16820
imp 16821 89
imp 16822 89
imp 16766 16823
imp 16824 89
imp 16825 89
imp 262 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
= 184 1058
imp 16835 89
all 16836
imp 16837 89
imp 16838 301
all 16839
all 16840
* 10369 5
s 16842
= 751 16843
imp 16844 89
all 16845
imp 16846 89
* 1 16843
+ 16848 127
= 17 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 16847 16854
imp 16855 89
imp 16856 89
imp 16841 16857
imp 16858 89
imp 16859 89
imp 262 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
= 5 12764
imp 16869 89
imp 3674 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16868 16875
spec 1427 127 2755
spec 16876 5 16877
mp 16834 16878 2755
= 4917 1
mp 16805 2755 2755
intro 16881
intro 16882
mp 16807 2755 16883
intro 16884
dne 16885
subst 2213 17 657 16886 3360
= 4917 12764
imp 3674 2444
imp 945 16889
imp 4113 119
imp 1835 16891
all 16892
spec 16893 5 2755
spec 16890 1 16894
= 127 654
imp 16896 89
imp 980 16897
mp 980 2755 2755
intro 16899
intro 16900
mp 16898 2755 16901
intro 16902
dne 16903
mp 980 16895 16904
mp 3437 2755 2755
intro 16906
intro 16907
mp 16807 2755 16908
intro 16909
dne 16910
mp 3437 16905 16911
refl 654
law 16913
subst 16888 5 1 16912 16914
subst 16880 657 17 16887 16915
mp 16896 2755 2755
intro 16917
intro 16918
mp 16898 2755 16919
intro 16920
dne 16921
subst 8875 654 17 16916 16922
mp 10716 2755 16923
intro 16924
gen 16925
mp 16810 16879 16926
intro 16927
dne 16928
mp 37 2755 16929
intro 16930
gen 16931
mp 16759 16804 16932
intro 16933
dne 16934
intro 16935
intro 16936
gen 16937
gen 16938
intro 16939
gen 16940
mp 16740 16753 16941
mp 1457 16710 16942
intro 16943
imp 16759 89
= 127 657
imp 16946 89
imp 3437 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
s 4917
= 7 16953
imp 16954 89
all 16955
imp 16956 89
* 1 16953
+ 16958 5
= 127 16959
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 16957 16964
imp 16965 89
imp 16966 89
all 16967
= 450 274
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 272 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
all 16978
spec 421 5 2755
spec 16979 1 16980
spec 419 127 16981
= 142 12764
imp 16983 89
imp 3674 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
spec 16987 1 2755
= 142 255
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 253 16995
imp 16996 89
= 598 274
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 272 17002
imp 17003 89
= 598 293
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 291 17009
imp 17010 89
imp 17004 17011
imp 984 17012
all 17013
all 17014
= 184 989
imp 17016 89
all 17017
imp 17018 89
+ 994 17
= 142 17020
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 17019 17025
imp 17026 89
imp 17027 89
imp 17015 17028
imp 17029 89
imp 17030 89
imp 16997 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 3435 17 2755
s 13935
= 247 17038
imp 17039 89
all 17040
imp 17041 89
* 1 17038
+ 17043 51
= 127 17044
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 17042 17049
imp 17050 89
* 285 142
s 17052
= 284 17053
imp 17054 89
all 17055
imp 17056 89
* 1 17053
+ 17058 282
= 450 17059
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17057 17064
imp 17065 89
imp 833 17066
imp 1387 17067
all 17068
all 17069
imp 17070 16967
imp 17071 89
imp 17072 89
imp 17051 17073
imp 17074 89
spec 17034 5 2755
mp 17051 2755 2755
= 7 470
imp 17078 89
all 17079
imp 17080 89
* 1 470
+ 17082 5
= 598 17083
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 17081 17088
imp 17089 89
+ 16558 1
* 9675 450
s 17092
= 17091 17093
imp 17094 89
all 17095
imp 17096 89
* 1 17093
+ 17098 4876
= 598 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17097 17104
imp 17105 89
imp 17090 17106
imp 10511 17107
* 285 598
s 17109
= 284 17110
imp 17111 89
all 17112
imp 17113 89
* 1 17110
+ 17115 282
= 605 17116
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 17114 17121
imp 17122 89
imp 614 17123
imp 16838 17124
all 17125
spec 17126 5 2755
spec 17108 1 17127
= 2840 953
imp 17129 89
all 17130
imp 17131 89
= 3014 5
imp 17133 89
all 17134
imp 17135 89
imp 17136 6204
imp 6905 17137
imp 123 4692
imp 9887 17139
all 17140
spec 140 6 2755
spec 17141 598 17142
spec 17138 859 17143
mp 1387 17144 2755
spec 117 598 2755
mp 17132 17145 17146
mp 4803 17128 17147
mp 833 17148 2755
intro 17149
intro 17150
gen 17151
gen 17152
mp 17070 2755 17153
mp 16966 17154 2755
intro 17155
mp 17072 17077 17156
intro 17157
mp 17075 17076 17158
intro 17159
mp 17036 17037 17160
intro 17161
mp 3437 2755 17162
+ 1392 1
* 1658 17
s 17165
= 17164 17166
imp 17167 89
all 17168
imp 17169 89
* 1 17166
+ 17171 1391
= 127 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 17170 17177
imp 17178 89
= 648 17166
imp 17180 89
all 17181
imp 17182 89
+ 17171 142
= 127 17184
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
imp 17183 17189
imp 17190 89
* 10004 127
s 17192
= 917 17193
imp 17194 89
all 17195
imp 17196 89
* 1 17193
+ 17198 450
= 142 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 17197 17204
imp 17205 89
= 7 17193
imp 17207 89
all 17208
imp 17209 89
+ 17198 5
= 142 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17210 17216
imp 17217 89
imp 17218 8875
imp 17206 17219
* 10369 142
s 17221
= 184 17222
imp 17223 89
all 17224
imp 17225 89
* 1 17222
+ 17227 17
= 450 17228
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 17226 17233
imp 17234 89
= 7 17222
imp 17236 89
all 17237
imp 17238 89
+ 17227 5
= 450 17240
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 17239 17245
imp 17246 89
imp 17247 119
imp 17235 17248
all 17249
= 184 470
imp 17251 89
all 17252
imp 17253 89
+ 17082 17
= 598 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 17090 119
imp 17262 17263
all 17264
all 17265
= 605 548
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 546 17271
imp 17272 89
= 605 703
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 702 17278
imp 17279 89
imp 17280 119
imp 17273 17281
all 17282
all 17283
all 17284
spec 716 17 2755
spec 17285 5 17286
spec 17266 647 17287
spec 17250 127 17288
spec 17220 657 17289
mp 17191 17290 2755
= 917 649
imp 17292 89
all 17293
imp 17294 89
= 2761 859
imp 17296 89
all 17297
imp 17298 89
s 13914
= 7 17300
imp 17301 89
all 17302
imp 17303 89
* 1 17300
+ 17305 5
= 142 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 17304 17311
imp 17312 89
+ 989 1
= 17314 17193
imp 17315 89
all 17316
imp 17317 89
+ 17198 988
= 142 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 17318 17324
imp 17325 89
imp 17313 17326
imp 17299 17327
imp 4803 17067
all 17329
spec 17330 142 2755
spec 17328 1 17331
spec 107 647 2755
mp 17295 17332 17333
mp 16966 17334 2755
mp 17179 17291 17335
mp 16946 17163 17336
intro 17337
mp 16949 16990 17338
intro 17339
mp 16989 2755 17340
intro 17341
gen 17342
mp 16968 16982 17343
intro 17344
dne 17345
intro 17346
mp 1371 2755 2755
intro 17348
intro 17349
mp 1373 2755 17350
intro 17351
dne 17352
mp 1371 17347 17353
intro 17354
mp 866 2755 2755
intro 17356
intro 17357
mp 1373 2755 17358
intro 17359
dne 17360
mp 866 17355 17361
intro 17362
mp 1374 2755 2755
intro 17364
intro 17365
mp 1376 2755 17366
intro 17367
dne 17368
mp 1374 17363 17369
intro 17370
mp 262 2755 2755
intro 17372
intro 17373
mp 1376 2755 17374
intro 17375
dne 17376
mp 262 17371 17377
intro 17378
mp 1377 17379 2755
mp 16952 2755 17380
intro 17381
gen 17382
mp 1379 2755 17383
intro 17384
dne 17385
mp 16945 2755 17386
intro 17387
gen 17388
mp 1382 2755 17389
intro 17390
dne 17391
intro 17392
gen 17393
gen 17394
mp 1428 16944 17395
intro 17396
= 5 51
= 17 51
= 648 17038
imp 17400 89
all 17401
imp 17402 89
+ 17043 142
= 127 17404
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
imp 17403 17409
imp 17410 89
= 7 17038
imp 17412 89
all 17413
imp 17414 89
+ 17043 5
= 127 17416
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 17415 17421
imp 17422 89
imp 17423 6853
imp 17411 17424
s 13938
= 184 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 17
= 142 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
= 7 17426
imp 17440 89
all 17441
imp 17442 89
+ 17431 5
= 142 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
imp 17451 119
imp 17439 17452
all 17453
= 598 548
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 546 17459
imp 17460 89
= 598 703
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 702 17466
imp 17467 89
imp 17468 119
imp 17461 17469
all 17470
all 17471
all 17472
spec 716 5 2755
spec 17473 1 17474
spec 714 0 17475
spec 17454 17 17476
spec 17425 51 17477
mp 1344 17478 2755
mp 262 17479 2755
intro 17480
mp 1344 2755 2755
intro 17482
intro 17483
mp 1346 2755 17484
intro 17485
dne 17486
mp 1344 17481 17487
intro 17488
mp 304 2755 2755
intro 17490
intro 17491
mp 1346 2755 17492
intro 17493
dne 17494
mp 304 17489 17495
intro 17496
mp 1347 2755 2755
intro 17498
intro 17499
mp 1349 2755 17500
intro 17501
dne 17502
mp 1347 17497 17503
intro 17504
mp 1349 2755 17374
intro 17506
dne 17507
mp 262 17505 17508
intro 17509
mp 1350 17510 2755
mp 17399 2755 17511
intro 17512
gen 17513
mp 1352 2755 17514
intro 17515
dne 17516
mp 17398 2755 17517
intro 17518
gen 17519
mp 1355 2755 17520
intro 17521
dne 17522
intro 17523
gen 17524
mp 1359 17397 17525
intro 17526
imp 219 89
spec 645 1 2755
spec 644 5 17529
mp 17528 17530 2755
mp 201 2755 17531
intro 17532
dne 17533
intro 17534
gen 17535
gen 17536
mp 1332 17527 17537
intro 17538
imp 266 1246
= 2 17
imp 17541 89
all 17542
imp 17543 89
= 1248 450
imp 945 1306
imp 17546 89
imp 17547 89
imp 17545 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17544 17562
imp 17563 89
imp 17540 17564
imp 17565 89
* 55 51
= 17567 1
= 8773 5
+ 0 17
= 17570 17
= 17567 5
= 751 0
imp 17573 89
all 17574
imp 17575 89
imp 17576 1246
= 1248 598
imp 1085 1306
imp 17579 89
imp 17580 89
imp 17578 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 6222 17595
imp 17596 89
imp 17577 17597
imp 17598 89
imp 17572 17599
imp 1417 17600
imp 316 17601
imp 1452 17602
imp 17571 17603
= 1248 127
= 648 0
imp 17606 89
all 17607
imp 17608 89
imp 17609 1246
= 2 142
imp 17611 89
all 17612
imp 17613 89
= 1248 605
imp 1811 1306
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
imp 1299 17636
imp 1014 17637
imp 1297 17638
imp 11746 17639
imp 17605 17640
all 17641
= 8767 142
= 917 0
imp 17644 89
all 17645
imp 17646 89
imp 17647 1246
= 2 450
imp 17649 89
all 17650
imp 17651 89
= 1248 776
imp 1518 1306
imp 17654 89
imp 17655 89
imp 17653 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17652 17670
imp 17671 89
imp 17648 17672
imp 17673 89
imp 1299 17674
imp 3437 17675
imp 1297 17676
imp 1273 17677
imp 17643 17678
all 17679
all 17680
= 2761 0
imp 17682 89
all 17683
imp 17684 89
imp 17685 1246
= 2 598
imp 17687 89
all 17688
imp 17689 89
= 1248 809
imp 2795 1306
imp 17692 89
imp 17693 89
imp 17691 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17690 17708
imp 17709 89
imp 17686 17710
imp 17711 89
imp 1299 17712
imp 1014 17713
imp 1297 17714
imp 945 17715
imp 17545 17716
all 17717
all 17718
all 17719
= 1112 0
imp 17721 89
all 17722
imp 17723 89
imp 17724 1117
= 2 605
imp 17726 89
all 17727
imp 17728 89
= 1248 909
imp 1297 1205
imp 17731 89
imp 17732 89
imp 1162 17733
imp 17734 89
imp 17735 89
imp 17730 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17729 17750
imp 17751 89
imp 17725 17752
imp 17753 89
imp 1111 17754
imp 1014 17755
imp 1297 17756
imp 1085 17757
imp 17578 17758
all 17759
all 17760
all 17761
all 17762
spec 11925 0 11926
spec 17763 51 17764
spec 17720 5 17765
spec 17681 1 17766
spec 17642 51 17767
spec 17604 1 17768
spec 3 5 2755
mp 17569 17769 17770
mp 858 17771 2755
mp 316 17772 2755
mp 858 17773 2755
* 248 51
= 17775 1
= 17775 52
refl 17567
law 17778
subst 17777 55 1 15710 17779
subst 17776 52 1 11940 17780
mp 17568 17774 17781
mp 17566 2755 17782
intro 17783
gen 17784
mp 902 11680 17785
intro 17786
dne 17787
gen 17788
mp 1328 17539 17789
intro 17790
= 2840 5
imp 17792 89
all 17793
imp 17794 89
imp 17795 3714
imp 2838 17796
spec 3727 450 3728
spec 17797 598 17798
mp 1116 17799 2755
mp 1123 17800 16337
mp 3692 3693 17801
intro 17802
dne 17803
intro 17804
mp 1118 2755 17805
+ 776 598
= 17807 809
imp 4113 10813
imp 17809 89
imp 17810 89
imp 2979 17811
imp 17812 89
imp 17813 89
imp 2795 17814
imp 17815 89
imp 17816 89
imp 17808 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
spec 1223 127 2755
+ 605 450
= 17830 776
= 1112 1493
imp 17832 89
all 17833
imp 17834 89
+ 1498 605
= 17 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17835 17841
imp 17842 89
imp 17843 89
imp 1490 17844
imp 17845 89
imp 17846 89
imp 262 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 14186 89
imp 3674 17856
imp 17857 89
imp 17858 89
imp 1553 17859
imp 17860 89
imp 17861 89
imp 17855 17862
imp 17863 89
imp 17864 89
imp 17831 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
spec 17826 17 2755
= 10243 605
= 2761 1528
imp 17876 89
all 17877
imp 17878 89
+ 1533 598
= 17 17880
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 17879 17885
imp 17886 89
imp 17887 89
imp 1525 17888
imp 17889 89
imp 17890 89
imp 262 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 14178 89
imp 3437 17900
imp 17901 89
imp 17902 89
imp 1085 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
imp 17908 89
imp 17875 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
spec 17871 5 2755
spec 17912 1 2755
mp 1049 2755 2755
mp 1085 2755 2755
mp 1111 16616 2755
intro 17919
mp 1632 9644 17920
intro 17921
mp 1749 17918 17922
intro 17923
mp 1752 17917 17924
intro 17925
mp 1755 17916 17926
intro 17927
mp 17914 17915 17928
intro 17929
mp 17873 17874 17930
intro 17931
mp 17828 17829 17932
intro 17933
intro 17934
mp 1226 17806 17935
intro 17936
intro 17937
intro 17938
intro 17939
intro 17940
intro 17941
gen 17942
gen 17943
gen 17944
gen 17945
gen 17946
gen 17947
gen 17948
mp 1241 17791 17949
intro 17950
mp 906 2755 4666
spec 196 5 2755
spec 17141 1 17142
spec 6206 5 17954
mp 201 17955 2755
mp 219 17956 2755
mp 11684 17953 17957
intro 17958
dne 17959
intro 17960
mp 1041 17952 17961
intro 17962
intro 17963
gen 17964
gen 17965
mp 1047 17951 17966
intro 17967
imp 1383 89
all 17969
imp 17970 89
imp 903 17971
all 17972
imp 1356 89
all 17974
imp 17975 89
ind 903
spec 17974 51 2755
mp 316 17978 2755
intro 17979
mp 17976 17977 17980
imp 4833 89
all 17982
imp 17983 89
spec 17982 58 2755
* 649 127
s 17986
+ 17987 1
= 17988 4808
imp 17989 89
all 17990
imp 17991 89
+ 4813 17986
= 17 17993
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17992 17998
imp 17999 89
imp 18000 89
imp 4806 18001
imp 18002 89
imp 18003 89
imp 262 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 1417 18012
spec 899 5 2755
spec 18013 1 18014
mp 858 18015 2755
mp 897 17985 18016
intro 18017
mp 17984 2755 18018
intro 18019
gen 18020
mp 902 2755 18021
intro 18022
dne 18023
intro 18024
gen 18025
mp 17973 17981 18026
mp 904 17968 18027
intro 18028
* 649 142
s 18030
+ 18031 1
= 18032 4808
imp 18033 89
all 18034
imp 18035 89
+ 4813 18030
= 17 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18036 18042
imp 18043 89
imp 18044 89
imp 4806 18045
imp 18046 89
imp 18047 89
imp 262 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
* 859 450
s 18057
+ 18058 1
= 18059 16768
imp 18060 89
all 18061
imp 18062 89
+ 16773 18057
= 17 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
imp 18071 89
imp 16766 18072
imp 18073 89
imp 18074 89
imp 262 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
= 7 467
imp 18084 89
all 18085
imp 18086 89
* 1 467
+ 18088 5
= 598 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18087 18094
imp 18095 89
imp 18096 281
imp 16763 18097
all 18098
all 18099
imp 18100 89
imp 18071 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
all 18107
imp 614 281
imp 16838 18109
all 18110
all 18111
imp 18112 89
imp 16856 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
* 384 17
= 809 778
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 775 18127
imp 18128 89
imp 18129 281
imp 769 18130
all 18131
all 18132
imp 18133 89
imp 765 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
all 18142
all 18143
spec 801 5 2755
spec 18144 1 18145
spec 799 384 18146
spec 18121 18122 18147
* 953 598
s 18149
+ 18150 1
= 18151 16843
imp 18152 89
all 18153
imp 18154 89
+ 16848 18149
= 17 18156
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
imp 18155 18161
imp 18162 89
imp 18163 89
imp 16841 18164
imp 18165 89
imp 18166 89
imp 262 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
* 918 605
s 18176
+ 18177 1
= 18178 10621
imp 18179 89
all 18180
imp 18181 89
+ 10626 18176
= 17 18183
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18182 18188
imp 18189 89
imp 18190 89
imp 10619 18191
imp 18192 89
imp 18193 89
imp 262 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
= 127 255
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
imp 253 18207
imp 18208 89
= 450 293
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 291 18214
imp 18215 89
imp 16975 18216
imp 16838 18217
all 18218
all 18219
= 127 18156
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
imp 18155 18225
imp 18226 89
imp 18227 89
imp 18220 18228
imp 18229 89
imp 18230 89
imp 18209 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
spec 18200 5 2755
spec 18234 1 2755
= 247 17426
imp 18239 89
all 18240
imp 18241 89
+ 17431 51
= 142 18243
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 18242 18248
imp 18249 89
= 317 859
imp 18251 89
all 18252
imp 18253 89
= 317 953
imp 18255 89
all 18256
imp 18257 89
* 51 142
s 18259
= 7 18260
imp 18261 89
all 18262
imp 18263 89
* 1 18260
+ 18265 5
= 450 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 18264 18271
imp 18272 89
imp 18273 17423
imp 18258 18274
spec 18099 0 2755
spec 18275 51 18276
spec 321 450 2755
mp 18254 18277 18278
mp 18250 18279 2755
mp 262 2755 18280
= 5 605
imp 18282 89
* 285 450
s 18284
= 284 18285
imp 18286 89
all 18287
imp 18288 89
* 1 18285
+ 18290 282
= 598 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18289 18296
imp 18297 89
= 10602 918
imp 18299 89
all 18300
imp 18301 89
= 9676 1058
imp 18303 89
all 18304
imp 18305 89
* 9675 598
s 18307
= 7 18308
imp 18309 89
all 18310
imp 18311 89
* 1 18308
+ 18313 5
= 605 18314
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
imp 18312 18319
imp 18320 89
* 9675 142
s 18322
= 7 18323
imp 18324 89
all 18325
imp 18326 89
* 1 18323
+ 18328 5
= 450 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 18327 18334
imp 18335 89
imp 18321 18336
imp 18306 18337
imp 785 18096
imp 10616 18339
all 18340
spec 18341 6 2755
spec 18338 58 18342
= 9676 6
imp 18344 89
all 18345
imp 18346 89
imp 6204 18347
spec 190 6 2755
spec 18348 605 18349
mp 984 18350 2755
mp 18302 18343 18351
* 384 598
s 18353
= 7 18354
imp 18355 89
all 18356
imp 18357 89
* 1 18354
+ 18359 5
= 605 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18358 18365
imp 18366 89
= 17091 18308
imp 18368 89
all 18369
imp 18370 89
+ 18313 4876
= 605 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18371 18377
imp 18378 89
imp 18367 18379
imp 6927 18380
* 285 605
s 18382
= 284 18383
imp 18384 89
all 18385
imp 18386 89
* 1 18383
+ 18388 282
= 776 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
imp 18387 18394
imp 18395 89
imp 785 18396
imp 913 18397
all 18398
spec 18399 5 2755
spec 18381 1 18400
mp 984 18401 2755
all 18341
imp 1932 819
all 18404
all 18405
= 751 1058
imp 18407 89
all 18408
imp 18409 89
imp 710 18367
imp 18410 18411
imp 18406 18412
* 183 809
s 18414
= 7 18415
imp 18416 89
all 18417
imp 18418 89
* 1 18415
+ 18420 5
= 909 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
imp 18428 785
imp 1598 18429
all 18430
all 18431
imp 18096 785
imp 10616 18433
imp 18432 18434
all 18435
* 183 909
s 18437
= 7 18438
imp 18439 89
all 18440
imp 18441 89
* 1 18438
+ 18443 5
= 1050 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 18442 18449
imp 18450 89
imp 18451 818
imp 597 18452
all 18453
all 18454
imp 614 818
imp 826 18456
imp 18455 18457
all 18458
all 18459
* 183 1050
s 18461
= 7 18462
imp 18463 89
all 18464
imp 18465 89
* 1 18462
+ 18467 5
= 1171 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18466 18473
imp 18474 89
= 909 607
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
imp 604 18480
imp 18481 89
imp 18475 18482
imp 597 18483
all 18484
all 18485
= 776 729
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
imp 727 18491
imp 18492 89
imp 18493 18428
imp 826 18494
imp 18486 18495
all 18496
all 18497
all 18498
* 183 1171
s 18500
= 7 18501
imp 18502 89
all 18503
imp 18504 89
* 1 18501
+ 18506 5
= 1134 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18505 18512
imp 18513 89
imp 18514 614
imp 597 18515
all 18516
all 18517
imp 833 18451
imp 826 18519
imp 18518 18520
all 18521
all 18522
all 18523
all 18524
= 1163 811
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 808 18530
imp 18531 89
imp 18532 614
imp 597 18533
all 18534
all 18535
= 1171 607
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 604 18541
imp 18542 89
imp 833 18543
imp 826 18544
imp 18536 18545
all 18546
all 18547
all 18548
all 18549
all 18550
spec 842 450 2755
spec 18551 142 18552
spec 18525 127 18553
spec 18499 17 18554
spec 18460 953 18555
spec 18436 5 18556
spec 18413 1 18557
mp 18403 18558 2755
mp 16763 18559 2755
mp 281 18560 2755
mp 18096 18402 18561
mp 18298 18352 18562
intro 18563
= 25 776
imp 18565 89
all 18566
imp 18567 89
imp 2445 6204
imp 136 18569
spec 225 5 2755
spec 18570 605 18571
= 751 6
imp 18573 89
all 18574
imp 18575 89
imp 18576 136
spec 353 5 2755
spec 18577 605 18578
mp 16763 18579 2755
mp 18568 18572 18580
mp 18283 18581 2755
mp 984 18564 18582
mp 300 2755 18583
intro 18584
* 6 17
s 18586
+ 18587 1
s 6
* 18589 142
s 18590
= 18588 18591
imp 18592 89
all 18593
imp 18594 89
* 1 18591
+ 18596 18586
= 450 18597
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
imp 18595 18602
imp 18603 89
subst 2232 5 605 2755 5080
+ 1060 1
* 1936 142
s 18607
= 18606 18608
imp 18609 89
all 18610
imp 18611 89
* 1 18608
+ 18613 1059
= 450 18614
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 18612 18619
imp 18620 89
= 7 12770
imp 18622 89
all 18623
imp 18624 89
* 1 12770
+ 18626 5
= 142 18627
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18625 18632
imp 18633 89
= 1112 12770
imp 18635 89
all 18636
imp 18637 89
+ 18626 605
= 142 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18638 18644
imp 18645 89
= 2834 12797
imp 18647 89
all 18648
imp 18649 89
* 1 12797
+ 18651 776
= 450 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18650 18657
imp 18658 89
= 7 12797
imp 18660 89
all 18661
imp 18662 89
+ 18651 5
= 450 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18663 18669
imp 18670 89
imp 18671 7230
imp 18659 18672
= 184 12824
imp 18674 89
all 18675
imp 18676 89
* 1 12824
+ 18678 17
= 598 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18677 18684
imp 18685 89
= 7 12824
imp 18687 89
all 18688
imp 18689 89
+ 18678 5
= 598 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18690 18696
imp 18697 89
imp 18698 119
imp 18686 18699
all 18700
= 184 18354
imp 18702 89
all 18703
imp 18704 89
+ 18359 17
= 605 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 18705 18711
imp 18712 89
imp 18367 119
imp 18713 18714
all 18715
all 18716
= 776 548
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 546 18722
imp 18723 89
= 776 703
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 702 18729
imp 18730 89
imp 18731 119
imp 18724 18732
all 18733
all 18734
all 18735
spec 716 127 2755
spec 18736 17 18737
spec 18717 605 18738
spec 18701 598 18739
spec 18673 1 18740
* 918 450
s 18742
= 1112 18743
imp 18744 89
all 18745
imp 18746 89
* 1 18743
+ 18748 605
= 598 18749
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 18747 18754
imp 18755 89
= 2834 918
imp 18757 89
all 18758
imp 18759 89
= 3008 1058
imp 18761 89
all 18762
imp 18763 89
* 1058 598
s 18765
= 7 18766
imp 18767 89
all 18768
imp 18769 89
* 1 18766
+ 18771 5
= 605 18772
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
imp 18770 18777
imp 18778 89
imp 18779 18671
imp 18764 18780
spec 18341 605 2755
spec 18781 598 18782
spec 107 953 2755
mp 18760 18783 18784
mp 18756 18785 2755
mp 18646 18741 18786
= 184 511
imp 18788 89
all 18789
imp 18790 89
* 1 511
+ 18792 17
= 450 18793
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 18791 18798
imp 18799 89
subst 18800 5 605 2755 2755
mp 18634 18787 18801
subst 18621 598 1 18802 2755
subst 18604 605 5 18605 18803
mp 300 2755 18804
intro 18805
mp 18283 18585 18806
intro 18807
dne 18808
intro 18809
intro 18810
gen 18811
gen 18812
mp 16766 2755 18813
mp 18071 18814 2755
intro 18815
mp 18074 18281 18816
intro 18817
mp 18077 18238 18818
intro 18819
mp 18236 18237 18820
intro 18821
intro 18822
mp 18100 2755 2755
intro 18824
intro 18825
mp 18102 2755 18826
intro 18827
dne 18828
mp 18100 18823 18829
intro 18830
mp 18071 2755 2755
intro 18832
intro 18833
mp 18102 2755 18834
intro 18835
dne 18836
mp 18071 18831 18837
intro 18838
mp 18103 18839 2755
mp 18202 2755 18840
intro 18841
gen 18842
mp 18105 2755 18843
intro 18844
dne 18845
mp 18175 2755 18846
intro 18847
gen 18848
mp 18108 18148 18849
intro 18850
dne 18851
intro 18852
mp 765 2755 2755
intro 18854
intro 18855
mp 848 2755 18856
intro 18857
dne 18858
mp 765 18853 18859
intro 18860
mp 846 2755 2755
intro 18862
intro 18863
mp 848 2755 18864
intro 18865
dne 18866
mp 846 18861 18867
intro 18868
mp 849 2755 2755
intro 18870
intro 18871
mp 851 2755 18872
intro 18873
dne 18874
mp 849 18869 18875
intro 18876
mp 851 2755 17374
intro 18878
dne 18879
mp 262 18877 18880
intro 18881
mp 852 18882 2755
mp 18083 2755 18883
intro 18884
gen 18885
mp 854 2755 18886
intro 18887
dne 18888
mp 18056 2755 18889
intro 18890
gen 18891
mp 857 2755 18892
intro 18893
dne 18894
intro 18895
gen 18896
gen 18897
mp 900 18029 18898
intro 18899
* 384 605
s 18901
= 7 18902
imp 18903 89
all 18904
imp 18905 89
* 1 18902
+ 18907 5
= 776 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18906 18913
imp 18914 89
imp 18915 89
all 18916
imp 818 89
all 18918
imp 18919 89
= 909 274
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
imp 272 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
all 18930
spec 421 598 2755
spec 18931 450 18932
spec 18920 5 18933
= 184 18902
imp 18935 89
all 18936
imp 18937 89
+ 18907 17
= 776 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
* 647 776
s 18947
= 7 18948
imp 18949 89
all 18950
imp 18951 89
* 1 18948
+ 18953 5
= 809 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18952 18959
imp 18960 89
* 647 598
s 18962
= 184 18963
imp 18964 89
all 18965
imp 18966 89
* 1 18963
+ 18968 17
= 605 18969
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
imp 18967 18974
imp 18975 89
= 7 18963
imp 18977 89
all 18978
imp 18979 89
+ 18968 5
= 605 18981
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
imp 18980 18986
imp 18987 89
imp 18988 119
imp 18976 18989
* 649 605
s 18991
= 184 18992
imp 18993 89
all 18994
imp 18995 89
* 1 18992
+ 18997 17
= 776 18998
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18996 19003
imp 19004 89
= 7 18992
imp 19006 89
all 19007
imp 19008 89
+ 18997 5
= 776 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
imp 19009 19015
imp 19016 89
imp 19017 119
imp 19005 19018
all 19019
* 384 776
s 19021
= 184 19022
imp 19023 89
all 19024
imp 19025 89
* 1 19022
+ 19027 17
= 809 19028
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
imp 19026 19033
imp 19034 89
= 7 19022
imp 19036 89
all 19037
imp 19038 89
+ 19027 5
= 809 19040
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 19039 19045
imp 19046 89
imp 19047 119
imp 19035 19048
all 19049
all 19050
= 909 548
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 546 19056
imp 19057 89
= 909 703
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 702 19063
imp 19064 89
imp 19065 119
imp 19058 19066
all 19067
all 19068
all 19069
spec 716 450 2755
spec 19070 142 19071
spec 19051 17 19072
spec 19020 1 19073
spec 18990 5 19074
imp 18961 18988
imp 1592 19076
imp 769 18429
all 19078
spec 19079 17 2755
spec 19077 1 19080
mp 1926 19081 2755
mp 18915 19082 2755
mp 17090 19075 19083
mp 17262 19084 2755
subst 18961 1 5 19085 2755
mp 18946 2755 19086
intro 19087
gen 19088
mp 18917 18934 19089
intro 19090
dne 19091
intro 19092
intro 19093
intro 19094
gen 19095
gen 19096
gen 19097
gen 19098
gen 19099
gen 19100
gen 19101
mp 843 18900 19102
intro 19103
imp 449 369
imp 330 19105
all 19106
+ 450 17
+ 19108 1
= 19109 5
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19107 19114
imp 19115 89
imp 19116 89
imp 330 19117
imp 19118 89
imp 19119 89
all 19120
+ 1786 1
= 19122 5
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 372 19127
imp 19128 89
imp 19129 89
imp 330 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
spec 382 128 2755
spec 19135 5 19136
imp 818 281
imp 1387 19138
all 19139
all 19140
imp 19141 89
imp 1440 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 785 736
imp 769 19151
all 19152
all 19153
imp 19154 89
all 19155
imp 10727 369
imp 330 19157
all 19158
imp 818 736
imp 1387 19160
all 19161
all 19162
imp 19163 89
all 19164
imp 19165 89
imp 4863 19166
imp 19159 19167
imp 330 19168
imp 18428 736
imp 597 19170
all 19171
all 19172
imp 19173 89
all 19174
imp 19175 89
imp 17795 19176
imp 372 19177
imp 330 19178
all 19179
= 1050 607
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 604 19185
imp 19186 89
imp 19187 736
imp 597 19188
all 19189
all 19190
imp 19191 89
all 19192
imp 19193 89
imp 17136 19194
imp 372 19195
imp 330 19196
all 19197
all 19198
spec 749 142 2755
spec 19199 127 19200
spec 19180 17 19201
spec 19169 1 19202
mp 330 19203 2755
mp 19107 19204 2755
= 2949 19108
imp 19206 89
all 19207
imp 19208 89
= 1119 1786
imp 19210 89
all 19211
imp 19212 89
imp 19126 4863
imp 19213 19214
= 2840 17
imp 19216 89
all 19217
imp 19218 89
imp 123 17795
imp 19219 19220
all 19221
spec 140 142 2755
spec 19222 8640 19223
spec 19215 1 19224
= 8640 8640
spec 19207 5 2755
refl 8640
law 19228
mp 19226 19227 19229
intro 19230
mp 19209 19225 19231
mp 19113 19232 2755
mp 3509 19205 19233
imp 18428 281
imp 984 19235
all 19236
all 19237
imp 19238 89
imp 11734 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
= 648 17987
imp 19248 89
all 19249
imp 19250 89
* 1 17987
+ 19252 142
= 5 19253
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
imp 19251 19258
imp 19259 89
= 142 18089
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 18087 19265
imp 19266 89
= 127 18089
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 18087 19272
imp 19273 89
imp 19267 19274
imp 1387 19275
all 19276
all 19277
imp 19278 89
imp 19260 19279
imp 19280 89
imp 19281 89
all 19282
imp 10727 502
imp 330 19284
all 19285
imp 7113 583
imp 330 19287
all 19288
* 859 142
s 19290
= 184 19291
imp 19292 89
all 19293
imp 19294 89
* 1 19291
+ 19296 17
= 5 19297
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19295 19302
imp 19303 89
= 450 607
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
imp 604 19309
imp 19310 89
imp 19311 621
imp 984 19312
all 19313
all 19314
imp 19315 89
imp 19304 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 365 19321
imp 19289 19322
imp 579 19323
imp 365 454
imp 330 19325
all 19326
= 5 17255
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 17254 19332
imp 19333 89
= 598 778
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 775 19339
imp 19340 89
= 127 778
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 775 19346
imp 19347 89
imp 19341 19348
imp 597 19349
all 19350
all 19351
imp 19352 89
imp 19334 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 449 19358
imp 19327 19359
imp 445 19360
all 19361
spec 637 1 2755
spec 636 5 19363
spec 19362 127 19364
spec 19324 17 19365
mp 326 19366 2755
mp 19286 19367 2755
= 19122 17
imp 19369 89
all 19370
imp 19371 89
= 128 1786
imp 19373 89
all 19374
imp 19375 89
= 143 3857
imp 19377 89
all 19378
imp 19379 89
+ 3857 1
= 19381 5
imp 19382 89
all 19383
imp 19384 89
imp 19385 721
imp 19380 19386
spec 5160 19108 5161
spec 19387 5 19388
+ 17 450
= 19390 19108
spec 19374 450 2755
spec 8295 450 8296
mp 19391 19392 19393
intro 19394
mp 19376 19389 19395
mp 19372 19396 2755
mp 132 19368 19397
= 2761 955
imp 19399 89
all 19400
imp 19401 89
+ 960 598
= 17 19403
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 19402 19408
imp 19409 89
imp 18451 281
imp 949 19411
all 19412
all 19413
imp 19414 89
imp 19410 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
spec 19421 1 2755
imp 818 19274
imp 1387 19425
all 19426
all 19427
imp 19428 89
imp 19260 19429
imp 19430 89
spec 19242 17 2755
mp 19260 2755 2755
= 450 18360
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 18358 19438
imp 19439 89
= 142 18360
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 18358 19445
imp 19446 89
imp 19440 19447
imp 6905 19448
= 450 778
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 775 19454
imp 19455 89
imp 19341 19456
imp 949 19457
all 19458
spec 19459 5 2755
spec 19449 1 19460
mp 1387 19461 2755
* 384 809
s 19463
= 7 19464
imp 19465 89
all 19466
imp 19467 89
* 1 19464
+ 19469 5
= 909 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19468 19475
imp 19476 89
imp 19477 19440
imp 6905 19478
imp 18451 19341
imp 949 19480
all 19481
spec 19482 5 2755
spec 19479 1 19483
mp 1387 19484 2755
mp 818 19485 2755
mp 19267 19462 19486
intro 19487
intro 19488
gen 19489
gen 19490
mp 19428 19433 19491
intro 19492
mp 19431 19432 19493
intro 19494
mp 19244 19424 19495
intro 19496
intro 19497
mp 19278 2755 2755
intro 19499
intro 19500
mp 19280 2755 19501
intro 19502
dne 19503
mp 19278 19498 19504
intro 19505
intro 19433
intro 19507
mp 19280 2755 19508
intro 19509
dne 19510
mp 19260 19506 19511
intro 19512
mp 19281 19513 2755
mp 19423 2755 19514
intro 19515
gen 19516
mp 19283 19398 19517
intro 19518
dne 19519
mp 19247 2755 19520
intro 19521
gen 19522
mp 19156 19234 19523
intro 19524
dne 19525
intro 19526
mp 19113 2755 2755
intro 19528
intro 19529
mp 19115 2755 19530
intro 19531
dne 19532
mp 19113 19527 19533
intro 19534
mp 19107 2755 2755
intro 19536
intro 19537
mp 19115 2755 19538
intro 19539
dne 19540
mp 19107 19535 19541
intro 19542
mp 19116 2755 2755
intro 19544
intro 19545
mp 19118 2755 19546
intro 19547
dne 19548
mp 19116 19543 19549
intro 19550
mp 330 2755 2755
intro 19552
intro 19553
mp 19118 2755 19554
intro 19555
dne 19556
mp 330 19551 19557
intro 19558
mp 19119 19559 2755
mp 19150 2755 19560
intro 19561
gen 19562
mp 19121 19137 19563
intro 19564
dne 19565
gen 19566
gen 19567
gen 19568
gen 19569
mp 802 19104 19570
intro 19571
imp 785 19274
imp 2487 19573
all 19574
all 19575
imp 19576 89
all 19577
imp 19578 89
imp 365 19579
all 19580
spec 19580 5 2755
mp 6085 19582 6107
intro 19583
= 184 647
imp 19585 89
all 19586
imp 19587 89
imp 19588 19573
all 19589
all 19590
imp 19591 89
all 19592
imp 19593 89
imp 509 19594
imp 19580 19595
all 19596
imp 266 737
all 19598
all 19599
imp 19600 89
all 19601
imp 19602 89
imp 17544 19603
ind 19580
= 0 274
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
imp 272 19610
imp 19611 89
imp 18096 19612
imp 266 19613
all 19614
all 19615
spec 19601 0 2755
imp 112 6204
imp 17576 19618
spec 17141 0 17142
spec 19619 5 19620
mp 266 19621 2755
spec 112 5 2755
mp 17544 19622 19623
mp 11684 17953 19624
intro 19625
dne 19626
intro 19627
intro 19628
gen 19629
gen 19630
mp 19616 19617 19631
intro 19632
intro 19633
mp 19604 19605 19634
mp 365 2755 2755
= 184 649
imp 19637 89
all 19638
imp 19639 89
imp 818 621
imp 19640 19641
all 19642
all 19643
imp 19644 89
all 19645
imp 19646 89
imp 18367 89
all 19648
imp 785 89
all 19650
imp 19651 89
= 809 274
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 272 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
all 19662
spec 421 450 2755
spec 19663 142 19664
spec 19652 5 19665
imp 18428 19348
imp 863 19667
all 19668
all 19669
imp 19670 89
all 19671
imp 19672 89
* 647 450
s 19674
= 184 19675
imp 19676 89
all 19677
imp 19678 89
* 1 19675
+ 19680 17
= 5 19681
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
imp 19679 19686
imp 19687 89
imp 19456 19348
imp 769 19689
all 19690
all 19691
imp 19692 89
imp 19688 19693
imp 19694 89
imp 19695 89
all 19696
imp 10727 2549
imp 330 19698
all 19699
* 649 598
s 19701
= 184 19702
imp 19703 89
all 19704
imp 19705 89
* 1 19702
+ 19707 17
= 5 19708
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
imp 19706 19713
imp 19714 89
= 598 811
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 808 19720
imp 19721 89
= 127 811
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
imp 808 19727
imp 19728 89
imp 19722 19729
imp 1387 19730
all 19731
all 19732
imp 19733 89
imp 19715 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 10727 19739
imp 19700 19740
imp 6258 19741
imp 365 2825
imp 330 19743
all 19744
= 5 18939
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
imp 18938 19750
imp 19751 89
= 605 18421
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 18419 19757
imp 19758 89
= 127 18421
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 18419 19764
imp 19765 89
imp 19759 19766
imp 597 19767
all 19768
all 19769
imp 19770 89
imp 19752 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 7113 19776
imp 19745 19777
imp 6287 19778
all 19779
= 776 607
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 604 19785
imp 19786 89
imp 19787 621
imp 597 19788
all 19789
all 19790
imp 19791 89
imp 593 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 365 19797
imp 586 19798
imp 579 19799
all 19800
all 19801
spec 637 5 2755
spec 19802 127 19803
spec 19780 17 19804
spec 19742 1 19805
mp 445 19806 2755
= 8 605
imp 19808 89
all 19809
imp 19810 89
imp 19811 2549
imp 330 19812
spec 19813 1 2755
mp 330 19814 2755
imp 3509 123
imp 6183 19816
spec 140 1 2755
spec 139 127 19818
spec 19817 450 19819
mp 449 19820 2755
mp 10180 19821 2755
mp 7113 19815 19822
intro 19823
intro 19824
gen 19825
mp 457 19807 19826
= 2840 142
imp 19828 89
all 19829
imp 19830 89
imp 17136 123
imp 18568 19832
spec 139 598 19818
spec 19833 127 19834
* 647 605
s 19836
= 7 19837
imp 19838 89
all 19839
imp 19840 89
* 1 19837
+ 19842 5
= 776 19843
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 19841 19848
imp 19849 89
= 8 776
imp 19851 89
all 19852
imp 19853 89
imp 19850 19854
= 8 809
imp 19856 89
all 19857
imp 19858 89
imp 818 19859
all 19860
= 8 909
imp 19862 89
all 19863
imp 19864 89
imp 18927 19865
all 19866
all 19867
spec 642 598 2755
spec 19868 450 19869
spec 19861 17 19870
spec 19855 1 19871
mp 18367 19872 2755
mp 19811 19835 19873
mp 19831 19874 2755
mp 449 19827 19875
imp 18451 19729
imp 4803 19877
all 19878
all 19879
imp 19880 89
all 19881
imp 19882 89
spec 19881 1 2755
= 5 450
imp 19885 89
= 751 605
imp 19887 89
all 19888
imp 19889 89
= 598 19040
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 19039 19895
imp 19896 89
= 142 19040
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19039 19902
imp 19903 89
imp 19897 19904
imp 19890 19905
= 450 18421
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 18419 19911
imp 19912 89
imp 19759 19913
imp 984 19914
all 19915
spec 19916 5 2755
spec 19906 1 19917
mp 769 19918 2755
* 384 909
s 19920
= 7 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 5
= 1050 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
imp 19934 19897
imp 19890 19935
imp 18475 19759
imp 984 19937
all 19938
spec 19939 5 2755
spec 19936 1 19940
mp 769 19941 2755
mp 18428 19942 2755
mp 19456 19919 19943
intro 19944
spec 18570 450 18571
spec 18577 450 18578
mp 863 19947 2755
mp 2770 19946 19948
mp 19886 19949 2755
mp 769 19945 19950
mp 19348 2755 19951
intro 19952
* 6 776
s 19954
= 184 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 17
= 142 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
subst 2232 5 450 2755 5080
* 859 809
s 19970
= 7 19971
imp 19972 89
all 19973
imp 19974 89
* 1 19971
+ 19976 5
= 909 19977
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
imp 19975 19982
imp 19983 89
* 953 776
s 19985
= 7 19986
imp 19987 89
all 19988
imp 19989 89
* 1 19986
+ 19991 5
= 142 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 19990 19997
imp 19998 89
= 648 19971
imp 20000 89
all 20001
imp 20002 89
+ 19976 142
= 909 20004
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 20003 20009
imp 20010 89
* 953 909
s 20012
= 917 20013
imp 20014 89
all 20015
imp 20016 89
* 1 20013
+ 20018 450
= 1050 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20017 20024
imp 20025 89
= 7 20013
imp 20027 89
all 20028
imp 20029 89
+ 20018 5
= 1050 20031
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
imp 20030 20036
imp 20037 89
imp 20038 8875
imp 20026 20039
* 918 1050
s 20041
= 184 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 17
= 1171 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
= 7 20042
imp 20056 89
all 20057
imp 20058 89
+ 20047 5
= 1171 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 119
imp 20055 20068
all 20069
* 384 1171
s 20071
= 184 20072
imp 20073 89
all 20074
imp 20075 89
* 1 20072
+ 20077 17
= 1134 20078
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 20076 20083
imp 20084 89
= 7 20072
imp 20086 89
all 20087
imp 20088 89
+ 20077 5
= 1134 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20089 20095
imp 20096 89
imp 20097 119
imp 20085 20098
all 20099
all 20100
= 1163 548
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 546 20106
imp 20107 89
= 1163 703
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 702 20113
imp 20114 89
imp 20115 119
imp 20108 20116
all 20117
all 20118
all 20119
spec 716 809 2755
spec 20120 776 20121
spec 20101 450 20122
spec 20070 127 20123
spec 20040 1 20124
mp 20011 20125 2755
mp 19984 20126 2755
subst 19999 127 1 20127 2755
intro 20128
* 6 909
s 20130
= 184 20131
imp 20132 89
all 20133
imp 20134 89
* 1 20131
+ 20136 17
= 1050 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20135 20142
imp 20143 89
subst 3447 450 5 19969 16518
subst 20144 5 450 20145 2755
mp 19984 20129 20146
subst 19968 450 5 19969 20147
mp 19348 2755 20148
intro 20149
mp 19886 19953 20150
intro 20151
dne 20152
intro 20153
intro 20154
gen 20155
gen 20156
mp 19670 19884 20157
intro 20158
intro 20159
mp 19692 2755 2755
intro 20161
intro 20162
mp 19694 2755 20163
intro 20164
dne 20165
mp 19692 20160 20166
intro 20167
mp 19688 2755 2755
intro 20169
intro 20170
mp 19694 2755 20171
intro 20172
dne 20173
mp 19688 20168 20174
intro 20175
mp 19695 20176 2755
mp 19883 2755 20177
intro 20178
gen 20179
mp 19697 19876 20180
intro 20181
dne 20182
mp 19673 2755 20183
intro 20184
gen 20185
mp 19649 19666 20186
intro 20187
dne 20188
mp 19647 2755 20189
intro 20190
gen 20191
mp 19578 19636 20192
intro 20193
dne 20194
intro 20195
= 25 183
imp 20197 89
all 20198
imp 20199 89
imp 201 123
imp 20200 20201
spec 139 208 19818
spec 20202 17 20203
spec 117 1 2755
mp 117 20204 20205
mp 509 20206 2755
mp 365 20196 20207
intro 20208
intro 20209
gen 20210
mp 19597 19635 20211
mp 19581 19584 20212
intro 20213
intro 20214
intro 20215
gen 20216
gen 20217
gen 20218
gen 20219
mp 750 19572 20220
intro 20221
+ 556 5
= 20223 450
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 702 20228
imp 20229 89
+ 556 17
= 20231 450
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
imp 546 20236
imp 20237 89
= 751 19675
imp 20239 89
all 20240
imp 20241 89
* 19675 1
+ 20243 127
= 20244 598
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 20242 20249
imp 20250 89
= 7 19675
imp 20252 89
all 20253
imp 20254 89
+ 20243 5
= 20256 598
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 20255 20261
imp 20262 89
imp 20263 2444
imp 20251 20264
* 19702 1
+ 20266 17
= 20267 605
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 19706 20272
imp 20273 89
= 7 19702
imp 20275 89
all 20276
imp 20277 89
+ 20266 5
= 20279 605
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 20278 20284
imp 20285 89
imp 20286 119
imp 20274 20287
all 20288
= 673 776
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 672 20294
imp 20295 89
= 390 776
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 388 20301
imp 20302 89
imp 20303 119
imp 20296 20304
all 20305
all 20306
spec 692 142 2755
spec 20307 267 20308
spec 20289 5 20309
spec 20265 1 20310
+ 19680 5
= 598 20312
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20255 20317
imp 20318 89
imp 20319 20263
* 600 1
+ 20321 5
= 20322 605
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
imp 604 20327
imp 20328 89
imp 614 20329
all 20330
= 776 274
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
imp 272 20336
imp 20337 89
= 404 776
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 272 20343
imp 20344 89
imp 20338 20345
all 20346
all 20347
spec 697 142 2755
spec 20348 127 20349
spec 20331 17 20350
spec 20320 5 20351
mp 555 20352 2755
mp 20238 20311 20353
spec 20320 1 20351
mp 710 20355 2755
mp 20230 20354 20356
intro 20357
intro 20358
gen 20359
gen 20360
gen 20361
gen 20362
gen 20363
mp 717 20222 20364
intro 20365
mp 272 2755 2755
intro 20367
intro 20368
mp 280 2755 20369
intro 20370
dne 20371
mp 272 2755 20372
mp 278 2755 2755
intro 20374
intro 20375
mp 280 2755 20376
intro 20377
dne 20378
spec 20233 1 2755
* 514 5
+ 20381 17
= 20382 1
subst 4936 142 274 2755 7233
= 20382 42
= 556 547
spec 66 268 2755
spec 20386 1 20387
refl 404
law 20389
subst 20385 403 273 20388 20390
subst 20383 274 142 20384 20391
mp 405 20380 20392
intro 20393
mp 20235 2755 20394
intro 20395
gen 20396
mp 277 20379 20397
intro 20398
dne 20399
mp 408 20373 20400
intro 20401
intro 20402
gen 20403
gen 20404
gen 20405
gen 20406
mp 698 20366 20407
intro 20408
imp 659 89
all 20410
+ 654 17
= 655 20412
= 7219 8294
imp 20414 11956
spec 7225 17 7226
spec 20415 654 20416
+ 4917 142
= 20418 1
+ 12764 127
+ 4917 127
= 20420 20421
= 751 649
imp 20423 89
all 20424
imp 20425 89
+ 1391 127
= 20427 598
+ 12764 142
= 20429 598
imp 20430 219
imp 20428 20431
imp 10241 20432
+ 988 142
= 20434 605
+ 14307 450
= 20436 605
imp 20437 219
imp 20435 20438
imp 10379 20439
all 20440
= 2761 918
imp 20442 89
all 20443
imp 20444 89
+ 954 450
= 20446 776
+ 14147 17
= 20448 776
imp 20449 219
imp 20447 20450
imp 20445 20451
all 20452
all 20453
+ 919 127
= 20455 809
* 918 1
+ 20457 17
= 20458 809
imp 20459 219
imp 20456 20460
imp 11190 20461
all 20462
all 20463
all 20464
all 7154
spec 667 450 2755
spec 20466 142 20467
spec 20465 17 20468
spec 20454 127 20469
spec 20441 1 20470
spec 20433 5 20471
mp 20426 20472 2755
mp 659 20473 2755
mp 656 20474 2755
mp 123 5064 20475
= 20418 598
= 20420 598
imp 20478 365
imp 20477 20479
imp 3489 20480
+ 988 450
= 20482 605
+ 14307 142
= 20484 605
imp 20485 219
imp 20483 20486
imp 11001 20487
all 20488
+ 954 598
= 20490 776
imp 20491 20450
imp 11096 20492
all 20493
all 20494
spec 20465 127 20468
spec 20495 17 20496
spec 20489 5 20497
spec 20481 1 20498
mp 653 20499 2755
mp 656 20500 2755
mp 659 20501 2755
mp 219 20476 20502
subst 2232 5 1 20503 5080
subst 2668 1 5 20504 5039
refl 20412
law 20506
subst 20422 5 1 20505 20507
= 1 20427
refl 658
law 20510
subst 20509 658 450 2755 20511
subst 16506 658 20412 20508 20512
subst 20419 450 20412 20513 2755
mp 20413 20417 20514
mp 10716 2755 20515
intro 20516
gen 20517
mp 20411 2755 20518
intro 20519
dne 20520
mp 37 2755 20521
intro 20522
gen 20523
mp 676 2755 20524
intro 20525
dne 20526
intro 20527
mp 684 2755 2755
intro 20529
intro 20530
mp 686 2755 20531
intro 20532
dne 20533
mp 684 20528 20534
intro 20535
mp 388 2755 2755
intro 20537
intro 20538
mp 686 2755 20539
intro 20540
dne 20541
mp 388 20536 20542
intro 20543
mp 687 20544 2755
intro 20545
mp 677 2755 2755
intro 20547
intro 20548
mp 679 2755 20549
intro 20550
dne 20551
mp 677 20546 20552
intro 20553
intro 9288
intro 20555
mp 679 2755 20556
intro 20557
dne 20558
mp 672 20554 20559
intro 20560
mp 680 20561 2755
intro 20562
intro 20563
gen 20564
gen 20565
gen 20566
gen 20567
mp 693 20409 20568
intro 20569
s 20418
+ 20571 1
= 20572 20418
imp 20573 89
all 20574
imp 20575 89
spec 196 655 2755
+ 20427 1
= 20578 20418
imp 20579 89
all 20580
imp 20581 89
= 20572 20427
imp 20583 89
all 20584
imp 20585 89
+ 13914 450
s 20587
+ 20588 1
+ 13911 142
= 20589 20590
imp 20591 89
all 20592
imp 20593 89
+ 20590 1
= 20595 5
imp 20596 89
all 20597
imp 20598 89
= 20589 5
imp 20600 89
all 20601
imp 20602 89
imp 20599 20603
imp 20594 20604
* 953 142
+ 20606 598
s 20607
+ 20608 1
= 20609 17
imp 20610 89
all 20611
imp 20612 89
= 20609 5
imp 20614 89
all 20615
imp 20616 89
imp 123 20617
imp 20613 20618
all 20619
s 655
spec 140 20621 2755
spec 20620 658 20622
spec 20605 655 20623
+ 4917 649
+ 20625 1
= 20626 20427
imp 20627 89
all 20628
imp 20629 89
= 20572 20625
imp 20631 89
all 20632
imp 20633 89
+ 13914 859
= 20589 20635
imp 20636 89
all 20637
imp 20638 89
+ 20635 1
= 20640 5
imp 20641 89
all 20642
imp 20643 89
imp 20644 20603
imp 20639 20645
+ 654 647
spec 20620 20647 20622
spec 20646 658 20648
+ 4917 647
+ 20650 1
= 20651 20625
imp 20652 89
all 20653
imp 20654 89
= 20572 20650
imp 20656 89
all 20657
imp 20658 89
+ 13914 649
= 20589 20660
imp 20661 89
all 20662
imp 20663 89
+ 20660 1
= 20665 5
imp 20666 89
all 20667
imp 20668 89
imp 20669 20603
imp 20664 20670
+ 654 384
spec 20620 20672 20622
spec 20671 20647 20673
= 20621 20672
= 20571 1
imp 20676 20603
spec 125 20621 2755
spec 20677 20672 20678
= 1 20650
addS 654 127
law 20681
refl 20672
law 20683
subst 20680 20672 20621 20682 20684
mp 20675 20679 20685
mp 20659 20674 20686
+ 4917 1
= 20688 4917
imp 20689 89
all 20690
imp 20691 89
+ 13914 1
= 20693 13914
imp 20694 89
all 20695
imp 20696 89
+ 13914 5
= 20665 20698
imp 20699 89
all 20700
imp 20701 89
imp 3497 20702
imp 20697 20703
+ 20606 1
= 20705 20606
imp 20706 89
all 20707
imp 20708 89
+ 20606 17
+ 20710 1
+ 20606 5
= 20711 20712
imp 20713 89
all 20714
imp 20715 89
imp 123 20716
imp 20709 20717
all 20718
+ 18742 1
= 20720 127
imp 20721 89
all 20722
imp 20723 89
+ 18742 17
+ 20725 1
= 20726 150
imp 20727 89
all 20728
imp 20729 89
imp 123 20730
imp 20724 20731
all 20732
all 20733
spec 159 654 2755
spec 20734 654 20735
spec 20719 384 20736
spec 20704 647 20737
spec 107 654 2755
mp 20692 20738 20739
mp 653 20740 2755
mp 20655 20687 20741
mp 20634 20649 20742
+ 1391 1
= 20744 20427
imp 20745 89
all 20746
imp 20747 89
= 20626 1391
imp 20749 89
all 20750
imp 20751 89
= 20640 13911
imp 20753 89
all 20754
imp 20755 89
+ 13911 1
= 20757 5
imp 20758 89
all 20759
imp 20760 89
imp 20761 20644
imp 20756 20762
+ 20606 953
+ 20764 1
= 20765 17
imp 20766 89
all 20767
imp 20768 89
= 20765 5
imp 20770 89
all 20771
imp 20772 89
imp 123 20773
imp 20769 20774
all 20775
spec 140 20647 2755
spec 20776 657 20777
spec 20763 658 20778
* 649 183
+ 20780 1
= 20781 1391
imp 20782 89
all 20783
imp 20784 89
= 20626 20780
imp 20786 89
all 20787
imp 20788 89
* 859 384
= 20640 20790
imp 20791 89
all 20792
imp 20793 89
+ 20790 1
= 20795 5
imp 20796 89
all 20797
imp 20798 89
imp 20799 20644
imp 20794 20800
* 647 6
spec 20776 20802 20777
spec 20801 657 20803
= 20647 20802
= 20625 1
imp 20806 20644
spec 125 20647 2755
spec 20807 20802 20808
= 1 20780
mulS 647 5
law 20811
refl 20802
law 20813
subst 20810 20802 20647 20812 20814
mp 20805 20809 20815
mp 20789 20804 20816
= 20795 988
imp 20818 89
all 20819
imp 20820 89
imp 6204 20821
imp 17299 20822
= 1112 953
imp 20824 89
all 20825
imp 20826 89
+ 12767 1
= 20828 954
imp 20829 89
all 20830
imp 20831 89
imp 123 20832
imp 20827 20833
all 20834
* 918 17
+ 20836 1
= 20837 163
imp 20838 89
all 20839
imp 20840 89
imp 123 20841
imp 10446 20842
all 20843
all 20844
spec 172 647 2755
spec 20845 647 20846
spec 20835 6 20847
spec 20823 1 20848
mp 17295 20849 17333
mp 201 20850 2755
mp 20785 20817 20851
mp 20752 20779 20852
= 658 658
spec 20746 17 2755
mp 20854 20855 20511
intro 20856
mp 20748 20853 20857
mp 20630 20743 20858
mp 20586 20624 20859
= 658 655
= 20427 1
imp 20862 20599
spec 125 658 2755
spec 20863 655 20864
= 1 20418
refl 655
law 20867
subst 20866 655 450 2755 20868
subst 20862 450 655 20869 2755
mp 20861 20865 20870
mp 20582 20860 20871
mp 20576 20577 20872
intro 20873
mp 201 20874 17531
intro 20875
dne 20876
intro 20877
intro 20878
intro 20879
gen 20880
gen 20881
gen 20882
gen 20883
gen 20884
gen 20885
mp 668 20570 20886
intro 20887
imp 2668 89
spec 225 1 2755
spec 224 5 20890
mp 219 20891 4617
imp 2444 136
spec 125 5 2755
spec 20893 1 20894
subst 2668 1 5 2755 5039
mp 119 20895 20896
mp 123 2755 20897
intro 20898
mp 20889 20892 20899
intro 20900
gen 20901
gen 20902
mp 646 20888 20903
intro 20904
+ 5 273
= 20906 142
spec 6181 273 2755
* 5 514
+ 17 20909
= 20910 1
spec 6726 273 6727
subst 20911 274 142 20384 20912
mp 20907 20908 20913
intro 20914
mp 6183 2755 20915
intro 20916
gen 20917
mp 277 20379 20918
intro 20919
dne 20920
intro 20921
gen 20922
gen 20923
gen 20924
gen 20925
mp 643 20905 20926
intro 20927
s 7178
* 20929 1
* 19675 17
s 20931
= 20930 20932
imp 20933 89
all 20934
imp 20935 89
imp 2396 20936
all 20937
imp 20938 89
all 20939
imp 219 454
imp 330 20941
all 20942
* 6 598
s 20944
* 20945 1
* 18354 17
s 20947
= 20946 20948
imp 20949 89
all 20950
imp 20951 89
imp 509 20952
all 20953
imp 20954 89
all 20955
imp 20956 89
imp 20943 20957
imp 445 20958
spec 528 17 2755
spec 20959 5 20960
mp 579 20961 2755
mp 586 20962 2755
+ 19680 127
= 5 20964
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 20242 20969
imp 20970 89
imp 785 19348
imp 769 20972
all 20973
all 20974
imp 20975 89
imp 20971 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
s 20381
* 513 450
+ 20983 17
* 20982 20984
+ 450 20985
= 20986 548
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 546 20991
imp 20992 89
* 19702 127
s 20994
* 19701 605
+ 20996 142
* 20995 20997
+ 605 20998
= 20999 607
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
imp 604 21004
imp 21005 89
imp 614 21006
imp 597 21007
all 21008
all 21009
imp 21010 89
imp 20993 21011
imp 21012 89
s 403
* 267 142
+ 21015 5
* 21014 21016
+ 142 21017
spec 20979 21018 2755
= 25 513
imp 21020 89
all 21021
imp 21022 89
imp 136 18576
spec 190 5 2755
spec 21024 267 21025
= 143 513
imp 21027 89
all 21028
imp 21029 89
imp 3509 136
imp 7105 21031
imp 123 721
imp 3638 21033
all 21034
spec 140 5 2755
spec 21035 127 21036
spec 21032 267 21037
mp 3633 21038 2755
+ 18259 1
= 21040 513
imp 21041 89
all 21042
imp 21043 89
= 143 18259
imp 21045 89
all 21046
imp 21047 89
* 51 450
= 2949 21049
imp 21050 89
all 21051
imp 21052 89
+ 21049 1
= 21054 5
imp 21055 89
all 21056
imp 21057 89
imp 21058 3509
imp 21053 21059
spec 4866 13938 4867
spec 21060 267 21061
= 127 13938
spec 8876 13938 8877
= 1 18259
spec 56 127 2755
refl 13938
law 21067
subst 21065 13938 127 21066 21068
mp 21063 21064 21069
mp 21048 21062 21070
= 21054 654
imp 21072 89
all 21073
imp 21074 89
imp 3509 21075
imp 7061 21076
= 317 649
imp 21078 89
all 21079
imp 21080 89
+ 13935 1
= 21082 1391
imp 21083 89
all 21084
imp 21085 89
imp 123 21086
imp 21081 21087
all 21088
= 21082 163
imp 21090 89
all 21091
imp 21092 89
imp 123 21093
imp 579 21094
all 21095
all 21096
spec 172 51 2755
spec 21097 183 21098
spec 21089 127 21099
spec 21077 127 21100
mp 7057 21101 12648
spec 107 127 2755
mp 11350 21102 21103
mp 21044 21071 21104
mp 21030 21039 21105
mp 21023 21026 21106
mp 546 2755 21107
* 1 21016
+ 21109 142
* 21110 268
+ 21111 5
= 21018 21112
spec 20988 21110 2755
s 556
* 21115 20984
+ 450 21116
* 1 20984
+ 21118 450
* 21119 514
+ 21120 17
= 21117 21121
s 20243
* 19674 598
+ 21124 5
* 21123 21125
+ 598 21126
* 1 21125
+ 21128 598
* 21129 19675
+ 21130 5
= 21127 21131
all 21132
s 20266
* 19701 17
+ 21135 5
* 21134 21136
+ 17 21137
* 1 21136
+ 21139 17
* 21140 19702
+ 21141 5
= 21138 21142
all 21143
all 21144
spec 541 267 2755
spec 21145 142 21146
spec 21133 5 21147
spec 21122 1 21148
mp 21113 21114 21149
intro 21150
mp 20990 21108 21151
intro 21152
mp 20993 2755 21153
= 20321 20998
imp 21155 89
all 21156
imp 21157 89
* 18902 1
= 21159 5
imp 21160 89
all 21161
imp 21162 89
+ 776 5
= 21164 18939
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 18938 21169
imp 21170 89
imp 21163 21171
imp 18946 21172
+ 21124 127
* 20932 21174
= 184 18948
imp 21176 89
all 21177
imp 21178 89
+ 18953 17
= 809 21180
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 21179 21185
imp 21186 89
* 18948 1
= 21188 5
imp 21189 89
all 21190
imp 21191 89
+ 809 5
= 21193 21180
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
imp 21179 21198
imp 21199 89
imp 21192 21200
imp 21187 21201
all 21202
= 184 19464
imp 21204 89
all 21205
imp 21206 89
+ 19469 17
= 909 21208
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
imp 21207 21213
imp 21214 89
* 19464 1
= 21216 5
imp 21217 89
all 21218
imp 21219 89
+ 909 5
= 21221 21208
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 21207 21226
imp 21227 89
imp 21220 21228
imp 21215 21229
all 21230
all 21231
= 1050 548
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
imp 546 21237
imp 21238 89
+ 1050 5
= 21240 548
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
imp 546 21245
imp 21246 89
imp 560 21247
imp 21239 21248
all 21249
all 21250
all 21251
spec 574 598 2755
spec 21252 450 21253
spec 21232 5 21254
spec 21203 1 21255
spec 21173 21175 21256
mp 614 21257 2755
= 20321 20995
imp 21259 89
all 21260
imp 21261 89
* 859 605
s 21263
* 21264 142
s 21265
= 21159 21266
imp 21267 89
all 21268
imp 21269 89
* 21266 5
= 21159 21271
imp 21272 89
all 21273
imp 21274 89
imp 21270 21275
= 21188 17
imp 21277 89
all 21278
imp 21279 89
= 21188 69
imp 21281 89
all 21282
imp 21283 89
imp 21280 21284
all 21285
spec 350 20929 2755
spec 21286 20932 21287
spec 21276 21174 21288
* 6 605
s 21290
* 21291 1
= 21292 21266
imp 21293 89
all 21294
imp 21295 89
imp 6655 21296
spec 21297 5 2755
mp 597 21298 2755
mp 21262 21289 21299
mp 21158 21258 21300
intro 21301
intro 21302
gen 21303
gen 21304
mp 21010 21154 21305
intro 21306
mp 21013 21019 21307
intro 21308
mp 20981 2755 21309
intro 21310
gen 21311
mp 20940 20963 21312
intro 21313
dne 21314
intro 21315
intro 21316
intro 21317
gen 21318
gen 21319
gen 21320
gen 21321
mp 638 20928 21322
intro 21323
mp 546 2755 2755
intro 21325
intro 21326
mp 554 2755 21327
intro 21328
dne 21329
mp 546 2755 21330
mp 552 2755 2755
intro 21332
intro 21333
mp 554 2755 21334
intro 21335
dne 21336
+ 598 17
= 21338 20964
imp 21339 89
all 21340
imp 21341 89
= 20243 17
imp 21343 89
all 21344
+ 19707 142
= 1482 21346
imp 21347 89
all 21348
imp 21349 89
* 8 19675
+ 21351 127
= 21338 21352
spec 21348 8 2755
* 18 19702
+ 21355 142
= 8294 21356
* 5 19675
+ 21358 127
subst 3458 598 21359 2755 16454
* 17 19702
+ 21361 142
+ 21362 1
= 21363 21356
* 19702 5
= 1 21365
refl 20243
law 21367
subst 21366 20243 17 2755 21368
subst 2213 17 20243 21369 3360
+ 21362 21365
= 21371 1
* 1 5661
+ 4518 127
+ 14552 21374
+ 5 21375
+ 5888 21376
+ 21373 21377
+ 1 21378
= 1 21356
= 21356 1
+ 14552 4518
+ 5 21382
+ 5888 21383
+ 21373 21384
+ 1 21385
+ 21386 127
+ 14571 4520
+ 17 21388
+ 8013 21389
+ 15744 21390
+ 5 21391
+ 21392 142
= 21393 1
+ 21385 127
+ 1 21395
+ 21391 142
+ 5 21397
= 21398 8
= 21397 1
+ 21384 127
+ 21373 21401
+ 21390 142
+ 15744 21403
+ 15744 1
= 21404 21405
= 21403 1
+ 21383 127
+ 5888 21408
+ 21389 142
+ 8013 21410
+ 8013 1
= 21411 21412
= 21410 1
+ 21382 127
+ 5 21415
+ 21388 142
+ 17 21417
= 21418 25
+ 21388 1
+ 4520 1
+ 14571 21421
= 21420 21422
+ 14705 5
+ 21424 1
+ 14705 8
= 21425 21426
all 21427
spec 23 14552 2755
spec 21428 4518 21429
spec 21423 127 21430
refl 21416
law 21432
subst 21419 21415 21375 21431 21433
+ 21389 1
+ 17 21420
= 21435 21436
+ 127 8
= 174 21438
all 21439
spec 23 5 2755
spec 21440 21382 21441
spec 21437 127 21442
subst 21414 21416 21376 21434 21443
refl 21409
law 21445
subst 21413 21408 21376 21444 21446
+ 21390 1
+ 8013 21435
= 21448 21449
+ 8015 5
+ 21451 1
+ 8015 8
= 21452 21453
all 21454
spec 23 5888 2755
spec 21455 21383 21456
spec 21450 127 21457
subst 21407 21409 21377 21447 21458
refl 21402
law 21460
subst 21406 21401 21377 21459 21461
+ 21391 1
+ 15744 21448
= 21463 21464
+ 15750 5
+ 21466 1
+ 15750 8
= 21467 21468
all 21469
spec 23 21373 2755
spec 21470 21384 21471
spec 21465 127 21472
subst 21400 21402 21378 21462 21473
refl 21396
law 21475
subst 21399 21395 21378 21474 21476
+ 21392 1
+ 5 21463
= 21478 21479
spec 23 1 2755
spec 22 21385 21481
spec 21480 127 21482
subst 21394 21396 21379 21477 21483
= 21356 7219
= 21355 1
+ 5661 450
+ 51 21487
* 13 21488
+ 5723 598
+ 51 21490
* 8712 21491
= 21492 1
+ 21373 5888
+ 1 21494
+ 21495 21383
+ 15744 8013
+ 5 21497
+ 21498 21389
= 21499 1
+ 21494 21383
+ 1 21501
+ 21497 21389
+ 5 21503
= 21504 8
+ 21497 1
+ 15744 21412
= 21506 21507
spec 21470 5888 21471
spec 21508 21383 21509
refl 21502
law 21511
subst 21505 21501 21385 21510 21512
+ 21498 1
+ 5 21506
= 21514 21515
spec 22 21494 21481
spec 21516 21383 21517
subst 21500 21502 21386 21513 21518
* 1 21488
* 5 21488
+ 21520 21521
* 5 21491
* 17 21491
+ 21523 21524
= 21525 1
+ 21495 21521
+ 21498 21524
= 21528 21514
= 21524 1
* 5 21487
+ 11937 21531
* 17 21490
+ 5431 21533
= 21534 1
+ 5 21531
+ 17 21533
= 21537 25
+ 5723 1
* 17 21539
+ 14571 70
= 21540 21541
spec 15693 5661 15694
spec 21542 450 21543
refl 21536
law 21545
subst 21538 21531 21382 21544 21546
+ 1 21533
= 21534 21548
spec 53 5 2755
refl 21532
law 21551
subst 21549 11937 5 21550 21552
subst 21535 21536 21383 21547 21553
* 17 317
+ 5431 70
= 21555 21556
spec 15693 51 15694
spec 21557 21487 21558
subst 21530 21532 21383 21554 21559
refl 21527
law 21561
subst 21529 21521 21383 21560 21562
+ 1 21524
= 21525 21564
= 21523 1
* 1 21487
+ 52 21567
* 5 21490
+ 11937 21569
= 21570 1
+ 1 21567
+ 5 21569
= 21573 8
* 5 21539
+ 15744 59
= 21575 21576
spec 74 1 2755
spec 73 5661 21578
spec 21577 450 21579
refl 21572
law 21581
subst 21574 21567 21494 21580 21582
+ 1 21569
= 21570 21584
refl 21568
law 21586
subst 21585 52 1 11940 21587
subst 21571 21572 21495 21583 21588
* 5 317
+ 11937 59
= 21590 21591
spec 73 51 21578
spec 21592 21487 21593
subst 21566 21568 21495 21589 21594
refl 21522
law 21596
subst 21565 21520 21495 21595 21597
subst 21526 21527 21496 21563 21598
* 8712 1
+ 59 70
= 21600 21601
spec 80 1 2755
spec 79 5 21603
spec 21602 21488 21604
subst 21493 21522 21496 21599 21605
subst 21493 21496 21386 21519 21606
* 13 19675
* 8712 19702
= 21609 21600
= 19702 1
+ 21487 51
+ 21490 51
= 21613 1
+ 5661 13717
+ 5723 317
+ 51 21539
= 21616 21617
+ 14573 8
+ 14573 1
+ 5 21620
= 21619 21621
all 21622
spec 34 5661 2755
spec 21623 51 21624
spec 21618 450 21625
+ 5661 13741
+ 5723 13616
= 21628 21539
refl 21627
law 21630
subst 21629 13741 13717 13742 21631
+ 21490 1
+ 5723 1119
= 21633 21634
+ 14573 5
+ 21636 1
= 21637 21619
all 21638
spec 23 5661 2755
spec 21639 450 21640
spec 21635 51 21641
subst 21614 21627 21615 21632 21642
subst 21614 21615 21488 21626 21643
s 21487
= 1 21613
+ 21487 0
s 21647
+ 21490 0
s 21649
= 21650 208
add0 21487
law 21652
refl 21648
law 21654
subst 21651 21647 21487 21653 21655
addS 21487 0
law 21657
subst 21614 21648 21645 21656 21658
refl 21612
law 21660
subst 21646 21612 21645 21659 21661
= 19702 208
= 19701 1
+ 51 142
* 21665 450
* 13717 598
= 21667 1
+ 450 5661
spec 8366 5661 8367
+ 21049 5661
* 51 598
+ 21672 5723
+ 1 5723
= 21673 21674
spec 56 450 2755
refl 21671
law 21677
subst 21675 21049 450 21676 21678
= 15700 15702
spec 13998 142 13999
spec 21680 450 21681
subst 21668 21671 21669 21679 21682
subst 21668 21669 21487 21670 21683
= 19701 4493
= 649 1
+ 142 51
spec 8005 51 8006
= 1 13741
= 13741 1
s 11778
= 13746 208
add0 142
law 21693
refl 21691
law 21695
subst 21692 11778 142 21694 21696
addS 142 0
law 21698
subst 21690 21691 647 21697 21699
refl 21687
law 21701
subst 21689 21687 647 21700 21702
subst 21686 21687 21665 21688 21703
refl 19674
law 21705
subst 21685 647 21665 21704 21706
subst 21664 21666 21487 21684 21707
refl 19675
law 21709
subst 21663 19674 21487 21708 21710
subst 21611 21645 21612 21662 21711
subst 21611 21612 21488 21644 21712
refl 21608
law 21714
subst 21610 19675 21488 21713 21715
= 21355 19707
refl 21351
law 21718
subst 21717 8 13 8734 21719
subst 21486 21608 21489 21716 21720
subst 21486 21489 21386 21607 21721
refl 21352
law 21723
subst 21485 21351 21386 21722 21724
subst 21381 21387 21379 21484 21725
subst 21380 21352 21379 21726 21724
+ 21376 21495
+ 4520 142
+ 14571 21729
+ 17 21730
+ 21731 21498
= 21732 1
+ 5888 21375
+ 21373 21734
+ 1 21735
+ 5 21736
+ 8013 21730
+ 15744 21738
+ 5 21739
+ 17 21740
= 21741 1
+ 5 21735
+ 1 21743
+ 17 21739
+ 5 21745
= 21746 8
= 21745 1
+ 5 21734
+ 21373 21749
+ 17 21738
+ 15744 21751
= 21752 21405
+ 17 21412
+ 8013 25
= 21754 21755
+ 5 128
= 21438 21757
all 21758
spec 34 5 2755
spec 21759 5888 21760
spec 21756 21375 21761
refl 21750
law 21763
subst 21753 21749 21377 21762 21764
+ 17 21405
+ 15744 25
= 21766 21767
spec 21759 21373 21760
spec 21768 21734 21769
subst 21748 21750 21378 21765 21770
refl 21744
law 21772
subst 21747 21743 21378 21771 21773
spec 21759 1 21760
spec 32 21735 21775
subst 21742 21744 21379 21774 21776
+ 21375 21495
+ 5 21778
+ 21730 21498
+ 17 21780
= 21781 25
= 21780 1
+ 5888 21374
+ 21373 21784
+ 1 21785
+ 14552 21786
+ 8013 21729
+ 15744 21788
+ 5 21789
+ 14571 21790
= 21791 1
+ 14552 21785
+ 1 21793
+ 14571 21789
+ 5 21795
= 21796 8
= 21795 1
+ 14552 21784
+ 21373 21799
+ 14571 21788
+ 15744 21801
= 21802 21405
+ 14571 21412
+ 14571 1
+ 8013 21805
= 21804 21806
+ 14705 1
+ 5 21808
= 21426 21809
all 21810
spec 34 14552 2755
spec 21811 5888 21812
spec 21807 21374 21813
refl 21800
law 21815
subst 21803 21799 21734 21814 21816
+ 14571 21405
+ 15744 21805
= 21818 21819
spec 21811 21373 21812
spec 21820 21784 21821
subst 21798 21800 21735 21817 21822
refl 21794
law 21824
subst 21797 21793 21735 21823 21825
+ 14571 8
+ 5 21805
= 21827 21828
spec 21811 1 21812
spec 21829 21785 21830
subst 21792 21794 21736 21826 21831
+ 21374 21495
+ 14552 21833
+ 21729 21498
+ 14571 21835
= 21836 21805
= 21835 1
+ 5888 127
+ 21373 21839
+ 1 21840
+ 4518 21841
+ 8013 142
+ 15744 21843
+ 5 21844
+ 4520 21845
= 21846 1
+ 4518 21840
+ 1 21848
+ 4520 21844
+ 5 21850
= 21851 8
= 21850 1
+ 4518 21839
+ 21373 21854
+ 4520 21843
+ 15744 21856
= 21857 21405
+ 4520 21412
+ 8013 21421
= 21859 21860
+ 7943 8
+ 5 14042
= 21862 21863
all 21864
spec 34 4518 2755
spec 21865 5888 21866
spec 21861 127 21867
refl 21855
law 21869
subst 21858 21854 21784 21868 21870
+ 4520 21405
+ 15744 21421
= 21872 21873
spec 21865 21373 21866
spec 21874 21839 21875
subst 21853 21855 21785 21871 21876
refl 21849
law 21878
subst 21852 21848 21785 21877 21879
+ 4520 8
+ 5 21421
= 21881 21882
spec 21865 1 21866
spec 21883 21840 21884
subst 21847 21849 21786 21880 21885
+ 127 21495
+ 4518 21887
+ 142 21498
+ 4520 21889
= 21890 21421
= 21889 1
+ 127 21494
+ 1 21893
+ 142 21497
+ 5 21895
= 21896 8
= 21895 1
+ 127 5888
+ 21373 21899
+ 142 8013
+ 15744 21901
= 21902 21405
spec 7887 5888 7888
refl 21900
law 21905
subst 21903 21899 21839 21904 21906
+ 142 21405
+ 15744 143
= 21908 21909
+ 450 8
+ 5 2949
= 21911 21912
all 21913
spec 34 127 2755
spec 21914 21373 21915
spec 21910 5888 21916
subst 21898 21900 21840 21907 21917
refl 21894
law 21919
subst 21897 21893 21840 21918 21920
+ 5 143
= 14066 21922
spec 21914 1 21915
spec 21923 21494 21924
subst 21892 21894 21841 21921 21925
refl 21888
law 21927
subst 21891 21887 21841 21926 21928
+ 21729 1
+ 4520 143
= 21930 21931
+ 7943 5
+ 21933 1
= 21934 21862
all 21935
spec 23 4518 2755
spec 21936 127 21937
spec 21932 21495 21938
subst 21838 21888 21842 21929 21939
subst 21838 21842 21786 21886 21940
refl 21834
law 21942
subst 21837 21833 21786 21941 21943
+ 21730 1
+ 14571 21930
= 21945 21946
spec 21428 21374 21429
spec 21947 21495 21948
subst 21783 21834 21787 21944 21949
subst 21783 21787 21736 21832 21950
refl 21779
law 21952
subst 21782 21778 21736 21951 21953
+ 21731 1
+ 17 21945
= 21955 21956
spec 21440 21375 21441
spec 21957 21495 21958
subst 21733 21779 21737 21954 21959
subst 21733 21737 21379 21777 21960
+ 21376 20243
+ 21731 21365
= 21963 21955
= 21365 1
* 21488 1
* 21491 5
= 21967 1
* 21487 1
+ 55 21969
* 21490 5
+ 248 21971
= 21972 1
+ 1 21969
+ 5 21971
= 21975 8
= 21971 1
+ 5936 2301
* 5723 5
+ 21979 5734
= 21980 1
+ 21373 2301
+ 15744 5734
= 21983 21405
refl 21982
law 21985
subst 21984 2301 5888 15078 21986
= 21980 9017
= 21979 1
* 142 5888
* 450 8013
= 21991 1
* 5909 450
* 4518 1
* 5 2301
= 21994 21995
spec 85 142 6006
spec 21996 450 21997
* 2334 450
* 2299 598
= 22000 4493
spec 5889 1 5890
refl 21999
law 22003
subst 22001 2334 5909 22002 22004
= 1 22000
spec 9391 1 9392
spec 5921 450 22007
subst 22006 21999 21990 22008 22004
subst 21992 21999 21993 22005 22009
subst 21992 21993 21373 21998 22010
* 450 5734
= 22012 2301
refl 5937
law 22014
subst 22013 2301 5888 15078 22015
spec 15915 1 15916
subst 21989 5937 21990 22016 22017
subst 21989 21990 21373 22011 22018
refl 21978
law 22020
subst 21988 5936 21373 22019 22021
subst 21981 21982 21494 21987 22022
* 21490 1
+ 15913 3824
= 22024 22025
* 21636 1
+ 15939 59
= 22027 22028
all 22029
spec 80 5661 2755
spec 22030 450 22031
spec 22026 1 22032
subst 21977 21978 21494 22023 22033
refl 21974
law 22035
subst 21976 21969 21494 22034 22036
+ 1 21971
= 21972 22038
refl 21970
law 22040
subst 22039 55 1 15710 22041
subst 21973 21974 21495 22037 22042
* 21491 1
+ 55 22024
= 22044 22045
spec 13998 21487 13999
spec 22046 1 22047
subst 21968 21970 21495 22043 22048
= 21365 64
subst 22050 19675 21488 21713 21368
subst 21965 21966 21495 22049 22051
refl 21962
law 22053
subst 21964 20243 21495 22052 22054
+ 1 21365
= 21371 22056
= 21362 1
= 21362 7219
= 21361 1
= 21361 70
refl 21358
law 22062
subst 22061 19675 21488 21713 22063
subst 22060 21521 21383 21560 22064
refl 21359
law 22066
subst 22059 21358 21383 22065 22067
subst 22058 21408 21376 21444 22068
+ 21359 20243
refl 22070
law 22071
subst 22057 21359 21376 22069 22072
subst 21372 21962 21728 22055 22073
subst 21372 21728 21379 21961 22074
subst 21372 21379 21352 21727 22075
subst 21364 20243 17 21370 22076
subst 21357 21359 598 21360 22077
mp 21353 21354 22078
intro 22079
mp 21350 2755 22080
intro 22081
gen 22082
mp 21345 2755 22083
intro 22084
dne 22085
mp 21342 2755 22086
intro 22087
gen 22088
mp 551 21337 22089
intro 22090
dne 22091
mp 565 21331 22092
intro 22093
intro 22094
intro 22095
gen 22096
gen 22097
gen 22098
gen 22099
gen 22100
mp 575 21324 22101
intro 22102
* 752 2429
+ 127 22104
= 22105 1
* 127 127
* 17 22107
* 1 22108
+ 17 2569
+ 5 22110
+ 22109 22111
+ 5989 22112
+ 14543 22113
+ 64 22114
* 5 2429
+ 22116 127
* 22117 647
+ 22118 17
= 1 22119
= 22119 1
+ 22109 22110
+ 5989 22122
+ 14543 22123
+ 64 22124
+ 22125 5
* 142 142
* 127 22127
* 5 22128
+ 127 5376
+ 22129 22130
+ 5893 22131
+ 14582 22132
+ 4481 22133
+ 22134 17
= 22135 1
+ 22124 5
+ 64 22137
+ 22133 17
+ 4481 22139
= 22140 15280
= 22139 1
+ 22123 5
+ 14543 22143
+ 22132 17
+ 14582 22145
= 22146 14610
= 22145 1
+ 22122 5
+ 5989 22149
+ 22131 17
+ 5893 22151
+ 5893 1
= 22152 22153
= 22151 1
+ 22110 5
+ 22109 22156
+ 22130 17
+ 22129 22158
+ 22129 1
= 22159 22160
= 22158 1
+ 5 2569
+ 17 22163
+ 127 25
+ 17 128
= 22165 22166
all 21923
spec 34 17 2755
spec 22168 5 22169
spec 22167 2569 22170
+ 17 15258
+ 5376 17
+ 127 22173
= 22174 128
+ 5376 1
+ 1 5376
= 22176 22177
spec 15 2569 2755
spec 22178 5 22179
refl 22172
law 22181
subst 22175 15258 22163 22180 22182
+ 22130 1
+ 127 22176
= 22184 22185
spec 14068 2569 14069
spec 22186 5 22187
subst 22162 22172 22164 22183 22188
subst 22162 22164 22111 22171 22189
refl 22157
law 22191
subst 22161 22156 22111 22190 22192
+ 22131 1
+ 22129 22184
= 22194 22195
* 450 450
* 142 22197
* 17 22198
+ 22199 5
+ 22200 1
+ 22199 8
= 22201 22202
all 22203
spec 23 22109 2755
spec 22204 22110 22205
spec 22196 5 22206
subst 22155 22157 22112 22193 22207
refl 22150
law 22209
subst 22154 22149 22112 22208 22210
+ 22132 1
+ 5893 22194
= 22212 22213
* 17 5661
+ 22215 5
+ 22216 1
+ 22215 8
= 22217 22218
all 22219
spec 23 5989 2755
spec 22220 22122 22221
spec 22214 5 22222
subst 22148 22150 22113 22211 22223
refl 22144
law 22225
subst 22147 22143 22113 22224 22226
+ 22133 1
+ 14582 22212
= 22228 22229
spec 14985 22123 14986
spec 22230 5 22231
subst 22142 22144 22114 22227 22232
refl 22138
law 22234
subst 22141 22137 22114 22233 22235
+ 22134 1
+ 4481 22228
= 22237 22238
spec 16167 22124 16168
spec 22239 5 22240
subst 22136 22138 22115 22236 22241
= 22119 42
= 22118 1
+ 5989 17
+ 64 22245
+ 51 127
* 22246 22247
+ 5893 127
+ 4481 22249
* 22250 21665
= 22251 1
+ 64 14543
+ 22253 22123
+ 4481 14582
+ 22255 1
+ 4481 14610
= 22256 22257
spec 16167 14543 16168
spec 22258 22123 22259
* 64 22247
* 22245 22247
+ 22261 22262
* 4481 21665
* 22249 21665
+ 22264 22265
= 22266 1
+ 22253 22262
+ 22255 22265
= 22269 22256
= 22265 1
+ 5989 22109
+ 22272 22110
+ 5893 22129
+ 22274 1
+ 5893 22160
= 22275 22276
spec 22220 22109 22221
spec 22277 22110 22278
* 5989 22247
* 17 22247
+ 22280 22281
* 5893 21665
* 127 21665
+ 22283 22284
= 22285 1
+ 22272 22281
+ 22274 22284
= 22288 22275
= 22284 1
+ 5431 2569
* 127 51
+ 22292 5376
= 22293 22177
refl 22291
law 22295
subst 22294 5431 17 5432 22296
* 127 317
+ 22292 339
= 22298 22299
* 142 8
+ 2332 2334
= 22301 22302
all 22303
spec 74 17 2755
spec 22304 51 22305
spec 22300 127 22306
subst 22290 22291 22110 22297 22307
refl 22287
law 22309
subst 22289 22281 22110 22308 22310
+ 1 22284
= 22285 22312
= 22283 1
* 5989 51
* 5989 127
+ 22315 22316
* 5893 51
* 5893 142
+ 22318 22319
= 22320 1
+ 5989 22316
+ 5893 22319
= 22323 22153
= 22319 1
* 2569 127
* 1 22326
* 5376 142
* 5 22328
= 22329 59
spec 6056 127 6057
refl 22327
law 22332
subst 22330 22326 22108 22331 22333
* 5893 1
* 5 6054
= 22335 22336
spec 85 2569 6006
spec 22337 127 22338
subst 22325 22327 22109 22334 22339
refl 22322
law 22341
subst 22324 22316 22109 22340 22342
+ 1 22319
= 22320 22344
spec 53 5989 2755
refl 22317
law 22347
subst 22345 22315 5989 22346 22348
subst 22321 22322 22272 22343 22349
* 5893 317
+ 22318 22335
= 22351 22352
* 22215 8
* 22215 5
* 22215 1
+ 22355 22356
= 22354 22357
all 22358
spec 74 5989 2755
spec 22359 51 22360
spec 22353 127 22361
subst 22314 22317 22272 22350 22362
refl 22282
law 22364
subst 22313 22280 22272 22363 22365
subst 22286 22287 22273 22311 22366
* 22249 1
+ 22335 339
= 22368 22369
* 22216 1
+ 22356 59
= 22371 22372
all 22373
spec 80 5989 2755
spec 22374 17 22375
spec 22370 22247 22376
subst 22271 22282 22273 22367 22377
subst 22271 22273 22123 22279 22378
refl 22268
law 22380
subst 22270 22262 22123 22379 22381
+ 1 22265
= 22266 22383
= 22264 1
* 64 51
+ 22386 15205
* 4481 51
+ 22388 15208
= 22389 1
+ 64 15205
+ 4481 15208
= 22392 15280
refl 22391
law 22394
subst 22393 15205 14543 15250 22395
+ 1 15208
= 22389 22397
spec 53 64 2755
refl 22387
law 22400
subst 22398 22386 64 22399 22401
subst 22390 22391 22253 22396 22402
* 4481 317
+ 22388 15246
= 22404 22405
spec 16130 51 16131
spec 22406 127 22407
subst 22385 22387 22253 22403 22408
refl 22263
law 22410
subst 22384 22261 22253 22409 22411
subst 22267 22268 22254 22382 22412
* 22250 1
+ 15246 22368
= 22414 22415
spec 15262 22245 15263
spec 22416 22247 22417
subst 22252 22263 22254 22413 22418
subst 22252 22254 22125 22260 22419
* 22246 384
* 22250 647
= 22422 22414
= 647 1
+ 127 51
spec 7887 51 7888
= 1 21687
= 21687 1
s 6601
= 21691 208
refl 22429
law 22431
subst 22430 6601 127 6603 22432
addS 127 0
law 22434
subst 22428 22429 384 22433 22435
refl 22425
law 22437
subst 22427 22425 384 22436 22438
subst 22424 22425 22247 22426 22439
refl 22421
law 22441
subst 22423 384 22247 22440 22442
* 1 647
= 22118 22444
= 22117 1
+ 64 5989
+ 22447 17
+ 4481 5893
+ 22449 1
+ 4481 22153
= 22450 22451
spec 16167 5989 16168
spec 22452 17 22453
= 22117 8294
= 22116 1
* 1 22163
* 5 25
+ 4481 59
= 22458 22459
spec 73 5 21578
spec 22460 2569 22461
= 22116 59
= 2429 1
= 2429 42
refl 531
law 22466
subst 22465 434 2569 5998 22467
subst 22464 15258 22163 22180 22468
refl 534
law 22470
subst 22463 531 22163 22469 22471
subst 22456 22457 22447 22462 22472
refl 535
law 22474
subst 22455 534 22447 22473 22475
subst 22446 22448 22246 22454 22476
refl 536
law 22478
subst 22445 535 22246 22477 22479
subst 22244 22421 22248 22443 22480
subst 22244 22248 22125 22420 22481
refl 537
law 22483
subst 22243 536 22125 22482 22484
subst 22121 22126 22115 22242 22485
subst 22120 537 22115 22486 22484
+ 22109 22163
+ 5989 22488
+ 14543 22489
+ 64 22490
+ 17 22491
+ 17 5376
+ 22129 22493
+ 5893 22494
+ 14582 22495
+ 4481 22496
+ 127 22497
= 22498 1
+ 17 22490
+ 64 22500
+ 127 22496
+ 4481 22502
= 22503 15280
= 22502 1
+ 17 22489
+ 14543 22506
+ 127 22495
+ 14582 22508
= 22509 14610
= 22508 1
+ 17 22488
+ 5989 22512
+ 127 22494
+ 5893 22514
= 22515 22153
= 22514 1
+ 22109 22164
+ 127 22493
+ 22129 22519
= 22520 22160
refl 22518
law 22522
subst 22521 22164 22111 22171 22523
+ 127 22160
+ 22129 128
= 22525 22526
spec 22168 22109 22169
spec 22527 22163 22528
subst 22517 22518 22112 22524 22529
refl 22513
law 22531
subst 22516 22512 22112 22530 22532
+ 127 22153
+ 5893 128
= 22534 22535
spec 22168 5989 22169
spec 22536 22488 22537
subst 22511 22513 22113 22533 22538
refl 22507
law 22540
subst 22510 22506 22113 22539 22541
+ 127 14610
+ 14582 128
= 22543 22544
spec 22168 14543 22169
spec 22545 22489 22546
subst 22505 22507 22114 22542 22547
refl 22501
law 22549
subst 22504 22500 22114 22548 22550
+ 127 15280
+ 4481 128
= 22552 22553
spec 22168 64 22169
spec 22554 22490 22555
subst 22499 22501 22115 22551 22556
= 22105 128
= 22104 1
+ 1 4495
+ 51 22560
* 22561 22163
+ 5 5619
+ 51 22563
* 22564 22493
= 22565 1
+ 14543 22272
+ 64 22567
+ 22163 22568
+ 14582 22274
+ 4481 22570
+ 22493 22571
= 22572 1
+ 22109 2569
+ 5989 22574
+ 14543 22575
+ 64 22576
+ 5 22577
+ 22129 5376
+ 5893 22579
+ 14582 22580
+ 4481 22581
+ 17 22582
= 22583 1
+ 5 22576
+ 64 22585
+ 17 22581
+ 4481 22587
= 22588 15280
= 22587 1
+ 5 22575
+ 14543 22591
+ 17 22580
+ 14582 22593
= 22594 14610
= 22593 1
+ 5 22574
+ 5989 22597
+ 17 22579
+ 5893 22599
= 22600 22153
+ 17 22160
+ 22129 25
= 22602 22603
spec 21759 22109 21760
spec 22604 2569 22605
refl 22598
law 22607
subst 22601 22597 22488 22606 22608
+ 17 22153
+ 5893 25
= 22610 22611
spec 21759 5989 21760
spec 22612 22574 22613
subst 22596 22598 22489 22609 22614
refl 22592
law 22616
subst 22595 22591 22489 22615 22617
+ 17 14610
+ 14582 25
= 22619 22620
spec 21759 14543 21760
spec 22621 22575 22622
subst 22590 22592 22490 22618 22623
refl 22586
law 22625
subst 22589 22585 22490 22624 22626
+ 17 15280
+ 4481 25
= 22628 22629
spec 21759 64 21760
spec 22630 22576 22631
subst 22584 22586 22491 22627 22632
+ 2569 22568
+ 5 22634
+ 5376 22571
+ 17 22636
= 22637 25
= 22636 1
+ 2569 22567
+ 64 22640
+ 5376 22570
+ 4481 22642
= 22643 15280
= 22642 1
+ 2569 22272
+ 14543 22646
+ 5376 22274
+ 14582 22648
= 22649 14610
= 22648 1
+ 2569 22109
+ 5989 22652
+ 5376 22129
+ 5893 22654
= 22655 22153
spec 22178 22109 22179
refl 22653
law 22658
subst 22656 22652 22574 22657 22659
+ 5376 22153
+ 5893 22176
= 22661 22662
+ 5661 8
+ 5661 1
+ 5 22665
= 22664 22666
all 22667
spec 34 2569 2755
spec 22668 5989 22669
spec 22663 22109 22670
subst 22651 22653 22575 22660 22671
refl 22647
law 22673
subst 22650 22646 22575 22672 22674
+ 5376 14610
+ 14582 22176
= 22676 22677
spec 22668 14543 22669
spec 22678 22272 22679
subst 22645 22647 22576 22675 22680
refl 22641
law 22682
subst 22644 22640 22576 22681 22683
+ 5376 15280
+ 4481 22176
= 22685 22686
spec 22668 64 22669
spec 22687 22567 22688
subst 22639 22641 22577 22684 22689
refl 22635
law 22691
subst 22638 22634 22577 22690 22692
+ 22493 1
+ 17 22176
= 22694 22695
spec 21440 2569 21441
spec 22696 22568 22697
subst 22573 22635 22578 22693 22698
subst 22573 22578 22491 22633 22699
* 51 22163
* 22560 22163
+ 22701 22702
* 51 22493
* 22563 22493
+ 22704 22705
= 22706 1
+ 22163 22702
+ 22493 22705
= 22709 22694
= 22705 1
+ 14543 22109
+ 22447 22712
+ 14582 22129
+ 22449 22714
= 22715 1
+ 5989 22712
+ 64 22717
+ 5893 22714
+ 4481 22719
= 22720 15280
+ 5893 14610
+ 14582 22153
= 22722 22723
+ 22215 1
+ 5 22725
= 22218 22726
all 22727
spec 34 5989 2755
spec 22728 14543 22729
spec 22724 22109 22730
refl 22718
law 22732
subst 22721 22717 22567 22731 22733
spec 22452 22712 22453
subst 22716 22718 22568 22734 22735
* 4495 22163
+ 22457 22737
* 5 22493
* 5619 22493
+ 22739 22740
= 22741 1
+ 22447 22737
+ 22449 22740
= 22744 22450
= 22740 1
* 4495 5
* 4495 2569
+ 22747 22748
* 5619 17
* 5619 5376
+ 22750 22751
= 22752 1
+ 14543 22748
+ 14582 22751
= 22755 14610
= 22751 1
* 127 2569
* 1 22758
* 142 5376
* 5 22760
= 22761 59
= 22760 1
* 434 127
* 2428 142
= 22765 5909
refl 22764
law 22767
subst 22766 434 2569 5998 22768
= 1 22765
* 142 339
= 5976 22771
spec 5922 17 5923
spec 22772 127 22773
subst 22770 22764 22758 22774 22768
subst 22763 22764 22326 22769 22775
subst 22763 22326 22108 22331 22776
refl 22759
law 22778
subst 22762 22758 22108 22777 22779
spec 6005 2569 6007
subst 22757 22759 22109 22780 22781
refl 22754
law 22783
subst 22756 22748 22109 22782 22784
+ 1 22751
= 22752 22786
= 22750 1
* 1 163
* 5 161
= 22790 59
refl 22789
law 22792
subst 22791 163 5618 5912 22793
spec 6005 5 6007
subst 22788 22789 14543 22794 22795
refl 22749
law 22797
subst 22787 22747 14543 22796 22798
subst 22753 22754 22712 22785 22799
* 5619 25
+ 22750 6003
= 22801 22802
* 2559 8
* 2559 5
* 2559 1
+ 22805 22806
= 22804 22807
all 22808
spec 74 4495 2755
spec 22809 5 22810
spec 22803 2569 22811
subst 22746 22749 22712 22800 22812
refl 22743
law 22814
subst 22745 22737 22712 22813 22815
+ 1 22740
= 22741 22817
refl 22738
law 22819
subst 22818 22457 22447 22462 22820
subst 22742 22743 22713 22816 22821
* 22563 1
+ 59 6003
= 22823 22824
spec 79 4495 21603
spec 22825 22163 22826
subst 22711 22738 22713 22822 22827
subst 22711 22713 22568 22736 22828
refl 22708
law 22830
subst 22710 22702 22568 22829 22831
+ 1 22705
= 22706 22833
= 22704 1
* 51 2569
+ 248 22836
* 51 5376
+ 13935 22838
= 22839 1
+ 5 22836
+ 17 22838
= 22842 25
spec 56 2569 2755
refl 22841
law 22845
subst 22843 22836 2569 22844 22846
+ 1 22838
= 22839 22848
refl 22837
law 22850
subst 22849 248 5 15345 22851
subst 22840 22841 22163 22847 22852
* 51 25
+ 13935 55
= 22854 22855
spec 15182 5 15183
spec 22856 2569 22857
subst 22835 22837 22163 22853 22858
refl 22703
law 22860
subst 22834 22701 22163 22859 22861
subst 22707 22708 22569 22832 22862
* 22564 1
+ 55 22823
= 22864 22865
spec 13998 22560 13999
spec 22866 22163 22867
subst 22566 22703 22569 22863 22868
subst 22566 22569 22491 22700 22869
* 22561 531
* 22564 2429
= 22872 22864
refl 22871
law 22874
subst 22873 531 22163 22469 22875
* 1 2429
= 22104 22877
= 752 1
+ 22560 51
+ 22563 51
= 22881 1
+ 51 4495
+ 1 22883
+ 5 317
= 22885 13645
spec 34 1 2755
spec 33 51 22887
spec 22886 4495 22888
+ 4495 51
+ 1 22890
+ 5619 51
+ 5 22892
= 22893 8
+ 5619 1
+ 1 5619
= 22895 22896
spec 15 4495 2755
spec 22897 51 22898
refl 22891
law 22900
subst 22894 22890 22883 22899 22901
+ 22563 1
+ 5 22895
= 22903 22904
spec 22 4495 21481
spec 22905 51 22906
subst 22882 22891 22884 22902 22907
subst 22882 22884 22561 22889 22908
s 22560
= 1 22881
+ 22560 0
s 22912
+ 22563 0
s 22914
= 22915 208
add0 22560
law 22917
refl 22913
law 22919
subst 22916 22912 22560 22918 22920
addS 22560 0
law 22922
subst 22882 22913 22910 22921 22923
refl 22880
law 22925
subst 22911 22880 22910 22924 22926
= 752 208
= 654 1
* 22247 1
* 21665 5
= 22931 1
+ 55 339
+ 248 2332
= 22934 1
+ 1 339
+ 5 2332
= 22937 8
refl 22936
law 22939
subst 22938 339 4495 6012 22940
+ 1 2332
= 22934 22942
refl 22933
law 22944
subst 22943 55 1 15710 22945
subst 22935 22936 22560 22941 22946
* 21665 1
+ 55 2334
= 22948 22949
spec 13998 127 13999
spec 22950 1 22951
subst 22932 22933 22560 22947 22952
= 654 64
refl 389
law 22955
subst 22954 384 22247 22440 22956
subst 22929 22930 22560 22953 22957
refl 530
law 22959
subst 22928 389 22560 22958 22960
subst 22879 22910 22880 22927 22961
subst 22879 22880 22561 22909 22962
refl 532
law 22964
subst 22878 530 22561 22963 22965
subst 22559 22871 22562 22876 22966
subst 22559 22562 22491 22870 22967
refl 533
law 22969
subst 22558 532 22491 22968 22970
subst 22106 22492 22115 22557 22971
subst 22106 22115 537 22487 22972
gen 22973
gen 22974
gen 22975
gen 22976
mp 542 22103 22977
intro 22978
imp 509 20936
all 22980
imp 22981 89
all 22982
imp 22983 89
imp 219 22984
all 22985
spec 22985 1 2755
spec 107 1 2755
mp 107 22987 22988
intro 22989
imp 388 20936
all 22991
imp 22992 89
all 22993
imp 22994 89
imp 465 22995
imp 22985 22996
all 22997
imp 1245 520
all 22999
imp 23000 89
all 23001
imp 23002 89
imp 112 23003
ind 22985
s 7123
* 23006 1
* 268 0
s 23008
= 23007 23009
imp 23010 89
all 23011
imp 23012 89
imp 1245 23013
all 23014
spec 23001 0 2755
spec 196 1 2755
imp 112 201
imp 266 23018
spec 6207 0 6208
spec 23019 1 23020
mp 1245 23021 2755
mp 112 23022 5177
mp 195 23017 23023
intro 23024
dne 23025
intro 23026
gen 23027
mp 23015 23016 23028
intro 23029
intro 23030
mp 23004 23005 23031
spec 20202 5 20203
mp 117 23033 20205
mp 465 23034 2755
mp 219 2755 23035
* 19702 17
s 23037
= 20946 23038
imp 23039 89
all 23040
imp 23041 89
imp 6192 23042
all 23043
imp 23044 89
all 23045
imp 23046 89
* 470 5
= 23048 21123
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
all 23053
* 600 5
= 23055 21134
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 2396 23062
imp 11350 23063
imp 19700 23064
imp 6258 23065
imp 7113 2825
imp 330 23067
all 23068
* 771 5
s 21159
= 23070 23071
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 465 23078
imp 6183 23079
imp 23069 23080
imp 6287 23081
all 23082
imp 449 2831
imp 330 23084
all 23085
* 804 5
* 19022 1
s 23088
= 23087 23089
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
imp 465 23096
imp 461 23097
imp 23086 23098
imp 6324 23099
all 23100
all 23101
spec 486 127 2755
spec 23102 17 23103
spec 23083 17 23104
spec 23066 5 23105
mp 445 23106 2755
mp 457 23107 2755
spec 107 17 2755
mp 6089 23108 23109
mp 826 23110 2755
* 21264 17
s 23112
= 21292 23113
imp 23114 89
all 23115
imp 23116 89
imp 9272 23117
all 23118
imp 23119 89
all 23120
imp 23121 89
= 7 859
imp 23123 89
all 23124
imp 23125 89
* 19955 1
* 19986 17
s 23128
= 23127 23129
imp 23130 89
all 23131
imp 23132 89
imp 23126 23133
all 23134
imp 23135 89
all 23136
imp 23137 89
* 142 23113
+ 23139 17
* 21264 23140
s 23141
= 21292 23142
imp 23143 89
all 23144
imp 23145 89
imp 9272 23146
all 23147
* 17 21123
+ 23149 1
spec 23136 23150 2755
* 804 1
= 23152 5
imp 23153 89
all 23154
imp 23155 89
s 21365
* 20995 23157
* 127 23157
+ 23159 5
* 19702 23160
s 23161
= 1 23142
* 21264 1
s 23164
* 142 23165
+ 23166 1
* 21264 23167
s 23168
* 21266 23165
= 23169 23170
* 19986 1
s 23172
* 5 23173
+ 23174 1
* 19986 23175
s 23176
* 19986 5
s 23178
* 23179 23173
= 23177 23180
all 23181
spec 497 19702 2755
spec 23182 127 23183
spec 23171 5 23184
refl 23162
law 23186
subst 23163 23162 23158 23185 23187
imp 4727 89
* 21266 23113
= 21292 23190
imp 23191 89
all 23192
imp 23193 89
* 19986 450
s 23195
= 23152 23196
imp 23197 89
all 23198
imp 23199 89
* 23196 5
= 23152 23201
imp 23202 89
all 23203
imp 23204 89
imp 23200 23205
= 21216 17
imp 23207 89
all 23208
imp 23209 89
= 21216 69
imp 23211 89
all 23212
imp 23213 89
imp 23210 23214
all 23215
* 208 598
s 23217
spec 350 23218 2755
spec 23216 20995 23219
spec 23206 23157 23220
= 23127 23196
imp 23222 89
all 23223
imp 23224 89
imp 6655 23225
spec 23226 1 2755
spec 224 142 20890
spec 352 142 6193
mp 9272 23229 2755
mp 10727 23228 23230
mp 23189 23231 2755
mp 2437 23227 23232
mp 21296 23221 23233
mp 23194 2755 23234
intro 23235
* 19986 127
s 23237
* 23196 23238
= 23127 23239
imp 23240 89
all 23241
imp 23242 89
subst 2668 1 142 2755 5039
* 859 776
s 23245
* 23246 1
= 23247 5
imp 23248 89
all 23249
imp 23250 89
* 23157 20995
= 1 23190
* 21266 1
* 1 21266
= 23254 23255
spec 66 20995 2755
spec 23256 23157 23257
refl 23158
law 23259
subst 23253 23158 23252 23258 23260
* 18992 1
= 23262 23113
imp 23263 89
all 23264
imp 23265 89
= 23247 23238
imp 23267 89
all 23268
imp 23269 89
* 23238 5
= 23247 23271
imp 23272 89
all 23273
imp 23274 89
imp 23270 23275
* 953 809
s 23277
* 23278 1
= 23279 17
imp 23280 89
all 23281
imp 23282 89
= 23279 69
imp 23284 89
all 23285
imp 23286 89
imp 23283 23287
all 23288
spec 350 18963 2755
spec 23289 23157 23290
spec 23276 20995 23291
* 18963 17
= 23293 23157
spec 23264 17 2755
mp 23294 23295 2755
intro 23296
mp 23266 23292 23297
subst 23251 23252 23158 23261 23298
subst 23243 142 1 23244 23299
mp 23194 2755 23300
intro 23301
mp 23189 23236 23302
intro 23303
dne 23304
subst 23156 23158 23162 23188 23305
intro 23306
gen 23307
mp 23148 23151 23308
intro 23309
mp 23138 2755 23310
intro 23311
gen 23312
mp 23051 2755 23313
intro 23314
dne 23315
mp 23122 2755 23316
intro 23317
gen 23318
mp 23054 23111 23319
intro 23320
dne 23321
mp 23047 2755 23322
intro 23323
gen 23324
mp 22983 23036 23325
intro 23326
dne 23327
intro 23328
intro 23329
gen 23330
mp 22998 23032 23331
mp 22986 22990 23332
intro 23333
intro 23334
gen 23335
gen 23336
mp 529 22979 23337
intro 23338
s 163
* 17 23340
+ 23341 5
* 127 23342
s 23343
= 23344 1
* 17 17
* 5 23346
* 1 23347
+ 5511 4481
+ 23348 23349
+ 51 23350
s 434
* 23352 23340
= 1 23353
= 23353 1
+ 51 4481
+ 51 5511
* 23356 23357
+ 51 2569
+ 51 5618
* 23359 23360
= 23361 1
+ 23348 4481
+ 23357 23363
* 5 22108
+ 23365 2569
+ 23360 23366
= 23367 1
+ 5511 23363
+ 51 23369
+ 5618 23366
+ 51 23371
= 23372 317
+ 23365 1
+ 5618 23374
+ 5618 1
+ 23365 23376
= 23375 23377
+ 2564 8
+ 2564 1
+ 5 23380
= 23379 23381
all 23382
spec 34 5511 2755
spec 23383 23348 23384
spec 23378 4481 23385
refl 23370
law 23387
subst 23373 23369 23350 23386 23388
+ 23360 1
+ 51 23376
= 23390 23391
spec 13647 5511 13648
spec 23392 23363 23393
subst 23368 23370 23351 23389 23394
* 51 23357
* 4481 23357
+ 23396 23397
* 51 23360
* 2569 23360
+ 23399 23400
= 23401 1
+ 23357 23397
+ 23360 23400
= 23404 23390
= 23400 1
+ 4481 23348
+ 2569 1
+ 1 2569
= 23408 23409
spec 15 4481 2755
spec 23410 23348 23411
* 4481 5511
+ 22388 23413
* 2569 51
* 2569 5618
+ 23415 23416
= 23417 1
+ 4481 23413
+ 2569 23416
= 23420 23408
= 23416 1
* 1 23346
* 5 23423
* 5 22107
* 17 23425
= 23426 1
* 64 23346
spec 15248 23346 15249
* 59 23346
* 69 22107
* 1 22107
= 23431 23432
refl 23430
law 23434
subst 23433 59 64 15292 23435
= 1 23431
spec 84 23346 15297
subst 23437 23430 23424 23438 23435
subst 23427 23430 23428 23436 23439
subst 23427 23428 23348 23429 23440
* 17 5511
* 5 23442
* 127 5618
* 17 23444
= 23445 70
= 23444 1
* 5511 17
spec 6034 17 6035
* 70 17
* 163 127
= 23451 4495
refl 23450
law 23453
subst 23452 70 5511 5514 23454
= 1 23451
spec 4488 17 6045
subst 23456 23450 23442 23457 23454
subst 23447 23450 23448 23455 23458
subst 23447 23448 23423 23449 23459
refl 23443
law 23461
subst 23446 23442 23423 23460 23462
spec 4485 5511 4491
subst 23422 23443 23424 23463 23464
subst 23422 23424 23348 23441 23465
refl 23419
law 23467
subst 23421 23413 23348 23466 23468
+ 1 23416
= 23417 23470
spec 53 4481 2755
refl 23414
law 23473
subst 23471 22388 4481 23472 23474
subst 23418 23419 23407 23469 23475
* 2569 317
+ 23415 4483
= 23477 23478
* 5376 8
+ 5895 6054
= 23480 23481
all 23482
spec 74 4481 2755
spec 23483 51 23484
spec 23479 5511 23485
subst 23406 23414 23407 23476 23486
subst 23406 23407 23363 23412 23487
refl 23403
law 23489
subst 23405 23397 23363 23488 23490
+ 1 23400
= 23401 23492
= 23399 1
* 51 51
* 51 5511
+ 23495 23496
* 51 5618
+ 23495 23498
= 23499 1
+ 51 23496
+ 51 23498
= 23502 317
spec 56 5511 2755
refl 23501
law 23505
subst 23503 23496 5511 23504 23506
+ 1 23498
= 23499 23508
spec 56 51 2755
refl 23497
law 23511
subst 23509 23495 51 23510 23512
subst 23500 23501 23357 23507 23513
* 51 317
+ 23495 55
= 23515 23516
spec 15182 51 15183
spec 23517 5511 23518
subst 23494 23497 23357 23514 23519
refl 23398
law 23521
subst 23493 23396 23357 23520 23522
subst 23402 23403 23364 23491 23523
* 23359 1
+ 55 4483
= 23525 23526
spec 13998 4481 13999
spec 23527 23357 23528
subst 23362 23398 23364 23524 23529
subst 23362 23364 23351 23395 23530
* 23356 488
* 23359 23340
= 23533 23525
= 23340 1
+ 5511 51
+ 1 5618
= 23376 23537
spec 15 5511 2755
spec 23538 51 23539
s 5511
+ 5618 51
= 1 23542
= 23542 1
+ 5511 0
s 23545
+ 5618 0
s 23547
= 23548 208
add0 5511
law 23550
refl 23546
law 23552
subst 23549 23545 5511 23551 23553
addS 5511 0
law 23555
subst 23544 23546 23541 23554 23556
refl 23536
law 23558
subst 23543 23536 23541 23557 23559
= 23340 208
refl 488
law 23562
subst 23561 70 5511 5514 23563
subst 23535 23541 23536 23560 23564
subst 23535 23536 23357 23540 23565
refl 23532
law 23567
subst 23534 488 23357 23566 23568
* 1 23340
= 23353 23570
= 23352 1
+ 4481 51
spec 23410 51 23411
s 4481
+ 2569 51
= 1 23576
= 23576 1
+ 4481 0
s 23579
+ 2569 0
s 23581
= 23582 208
add0 4481
law 23584
refl 23580
law 23586
subst 23583 23579 4481 23585 23587
addS 4481 0
law 23589
subst 23578 23580 23575 23588 23590
refl 23573
law 23592
subst 23577 23573 23575 23591 23593
= 23352 208
refl 493
law 23596
subst 23595 69 4481 4498 23597
subst 23572 23575 23573 23594 23598
subst 23572 23573 23356 23574 23599
refl 494
law 23601
subst 23571 493 23356 23600 23602
subst 23355 23532 23358 23569 23603
subst 23355 23358 23351 23531 23604
subst 23354 494 23351 23605 23602
+ 23350 51
+ 5618 2569
+ 23365 23608
+ 23609 51
= 23610 1
+ 51 23349
+ 23348 23612
+ 23365 317
+ 51 23374
= 23614 23615
* 17 22128
+ 23617 8
+ 23617 1
+ 5 23619
= 23618 23620
all 23621
spec 34 23348 2755
spec 23622 51 23623
spec 23616 23349 23624
+ 23349 51
+ 23348 23626
+ 23608 51
+ 23365 23628
= 23629 23374
= 23628 1
+ 5511 23356
+ 5618 317
= 23633 23391
spec 23383 51 23384
spec 23634 4481 23635
+ 5511 23573
+ 5618 23576
= 23638 23376
refl 23637
law 23640
subst 23639 23573 23356 23574 23641
+ 23608 1
+ 5618 23408
= 23643 23644
+ 2564 5
+ 23646 1
= 23647 23379
all 23648
spec 23 5511 2755
spec 23649 4481 23650
spec 23645 51 23651
subst 23631 23637 23632 23642 23652
subst 23631 23632 23612 23636 23653
refl 23627
law 23655
subst 23630 23626 23612 23654 23656
+ 23609 1
+ 23365 23643
= 23658 23659
+ 23617 5
+ 23661 1
= 23662 23618
all 23663
spec 23 23348 2755
spec 23664 23349 23665
spec 23660 51 23666
subst 23611 23627 23613 23657 23667
subst 23611 23613 23351 23625 23668
s 23350
= 1 23610
+ 23350 0
s 23672
+ 23609 0
s 23674
= 23675 208
add0 23350
law 23677
refl 23673
law 23679
subst 23676 23672 23350 23678 23680
addS 23350 0
law 23682
subst 23611 23673 23670 23681 23683
refl 23607
law 23685
subst 23671 23607 23670 23684 23686
= 23344 208
= 23343 1
* 1 4481
+ 23690 5
+ 1 23691
* 17 23692
* 5 2569
+ 23694 17
+ 5 23695
* 127 23696
= 23697 1
* 17 23691
+ 70 23699
* 127 23695
+ 163 23701
= 23702 1
+ 5511 23699
+ 5618 23701
= 23705 23376
= 23701 1
* 17 23690
+ 23708 69
* 127 23694
+ 23710 434
= 23711 1
+ 23348 69
+ 23365 434
= 23714 23374
refl 23713
law 23716
subst 23715 69 4481 4498 23717
+ 1 434
= 23711 23719
= 23710 1
* 17 4481
* 1 23722
* 5 22758
= 23724 59
= 22758 1
* 4481 17
spec 4485 17 4491
* 69 17
= 22764 4495
refl 23729
law 23731
subst 23730 69 4481 4498 23732
= 1 22764
spec 8027 17 8028
subst 23734 23729 23722 23735 23732
subst 23726 23729 23727 23733 23736
subst 23726 23727 23347 23728 23737
refl 23723
law 23739
subst 23725 23722 23347 23738 23740
* 5511 4481
spec 6034 4481 6035
* 70 4481
* 163 2569
= 23745 5989
refl 23744
law 23747
subst 23746 70 5511 5514 23748
= 1 23745
spec 4488 4481 6045
subst 23750 23744 23708 23751 23748
subst 23721 23744 23742 23749 23752
subst 23721 23742 23723 23743 23753
subst 23721 23723 23348 23741 23754
refl 23709
law 23756
subst 23720 23708 23348 23755 23757
subst 23712 23713 23363 23718 23758
+ 23694 1
* 127 23760
+ 23710 339
= 23761 23762
spec 22304 23690 22305
spec 23763 5 23764
subst 23707 23709 23363 23759 23765
refl 23704
law 23767
subst 23706 23699 23363 23766 23768
+ 1 23701
= 23702 23770
refl 23700
law 23772
subst 23771 70 5511 5514 23773
subst 23703 23704 23369 23769 23774
spec 22304 1 22305
spec 15692 23691 23776
subst 23698 23700 23369 23775 23777
subst 23698 23369 23350 23386 23778
= 23343 339
= 23342 1
+ 23691 1
+ 23695 5
= 23783 1
+ 23690 13
+ 23694 8
+ 5 23760
= 23786 23787
* 17 5376
+ 23789 8
+ 23789 1
+ 5 23791
= 23790 23792
all 23793
spec 34 23690 2755
spec 23794 1 23795
spec 23788 5 23796
+ 23690 8
+ 23694 18
= 23799 23760
refl 23798
law 23801
subst 23800 8 13 8734 23802
+ 23695 1
+ 23694 25
= 23804 23805
+ 23789 5
+ 23807 1
= 23808 23790
all 23809
spec 23 23690 2755
spec 23810 5 23811
spec 23806 1 23812
subst 23784 23798 23785 23803 23813
subst 23784 23785 23692 23797 23814
= 23342 13
= 23341 1
* 5 23357
* 17 23360
= 23819 1
+ 5 23690
spec 6726 23690 6727
* 5 5511
+ 11937 23823
* 17 5618
+ 5431 23825
= 23826 1
+ 5 23823
+ 17 23825
= 23829 25
= 23825 1
* 64 17
spec 15248 17 15249
* 59 17
* 69 127
= 23835 4495
refl 23834
law 23837
subst 23836 59 64 15292 23838
= 1 23835
spec 84 17 15297
subst 23840 23834 23823 23841 23838
subst 23831 23834 23832 23839 23842
subst 23831 23832 23690 23833 23843
refl 23828
law 23845
subst 23830 23823 23690 23844 23846
+ 1 23825
= 23826 23848
refl 23824
law 23850
subst 23849 11937 5 21550 23851
subst 23827 23828 23821 23847 23852
spec 21557 5511 21558
subst 23820 23824 23821 23853 23854
subst 23820 23821 23691 23822 23855
= 23341 70
refl 489
law 23858
subst 23857 488 23357 23566 23859
subst 23817 23818 23691 23856 23860
refl 490
law 23862
subst 23816 489 23691 23861 23863
subst 23781 23782 23692 23815 23864
refl 491
law 23866
subst 23780 490 23692 23865 23867
subst 23689 23693 23350 23779 23868
refl 492
law 23870
subst 23688 491 23350 23869 23871
subst 23345 23670 23607 23687 23872
subst 23345 23607 23351 23669 23873
subst 23345 23351 494 23606 23874
gen 23875
gen 23876
gen 23877
mp 498 23339 23878
intro 23879
* 18354 5
* 18963 1
s 23882
= 23881 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
= 58 450
imp 23891 89
all 23892
spec 19699 208 2755
spec 321 1 2755
mp 321 23894 23895
spec 6200 127 6209
+ 208 5
= 23898 17
spec 507 5 2755
+ 6 17
= 23901 1
+ 51 13
+ 183 5
= 1 23904
= 23904 1
+ 51 17
+ 23907 5
= 23908 1
+ 51 18
= 23910 317
refl 13645
law 23912
subst 23911 8 13 8734 23913
+ 23907 1
+ 51 25
= 23915 23916
spec 13647 5 13648
spec 23917 1 23918
subst 23909 13645 23903 23914 23919
= 23904 13
= 183 1
+ 5 51
spec 6726 51 6727
+ 17 51
= 1 23925
= 23925 1
s 4653
s 11714
= 23929 208
refl 23928
law 23931
subst 23930 4653 5 7807 23932
addS 5 0
law 23934
subst 23927 23928 6 23933 23935
refl 23923
law 23937
subst 23926 23923 6 23936 23938
subst 23922 23923 13643 23924 23939
refl 7
law 23941
subst 23921 6 13643 23940 23942
subst 23906 13644 23903 23920 23943
subst 23905 7 23903 23944 23942
+ 317 5
spec 13647 1 13648
spec 13646 5 23947
= 23901 42
= 6 1
+ 1 51
spec 15 1 2755
spec 14 51 23952
= 1 23923
= 23923 1
s 4645
= 23928 208
refl 23956
law 23958
subst 23957 4645 1 4660 23959
addS 1 0
law 23961
subst 23955 23956 208 23960 23962
refl 23951
law 23964
subst 23954 23951 208 23963 23965
subst 23950 23951 317 23953 23966
refl 23898
law 23968
subst 23949 208 317 23967 23969
subst 23902 23946 23903 23948 23970
subst 23902 23903 7 23945 23971
subst 23902 7 17 2755 23972
mp 23899 23900 23973
intro 23974
mp 509 23897 23975
mp 1785 23976 2755
mp 2396 23896 23977
* 19837 5
s 23262
= 23979 23980
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
* 18354 1
* 18353 18353
* 18353 23989
s 23990
= 23988 23991
imp 23992 89
all 23993
= 317 18353
imp 23995 89
all 23996
imp 23997 89
spec 432 466 2755
spec 12645 450 12646
mp 7057 24000 12648
mp 6287 24001 2755
mp 23998 23999 24002
* 649 776
s 24004
* 24005 5
s 23247
= 24006 24007
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
* 647 19836
* 4899 24015
+ 24016 5
* 19837 24017
= 24018 23980
imp 24019 89
all 24020
imp 24021 89
* 384 18353
* 4876 24023
+ 24024 1
spec 24012 24025 2755
* 18354 24025
* 18963 24024
s 24028
= 24027 24029
spec 24020 24024 2755
= 24018 1
* 18354 24024
+ 24033 23988
* 19837 24016
+ 24035 23979
= 24036 1
+ 24033 23991
* 19836 19836
* 19836 24039
s 24040
+ 24035 24041
= 24042 1
* 599 24024
s 24044
+ 24033 24045
* 18901 24016
s 24047
+ 24035 24048
= 24049 1
+ 18354 599
* 24051 24024
s 24052
+ 19837 18901
* 24054 24016
s 24055
* 1 24016
s 24057
= 24056 24058
= 1 18992
= 18992 1
+ 384 183
* 24062 598
s 24063
+ 647 384
* 24065 605
s 24066
= 24067 1
+ 18353 599
s 24069
= 1 24054
+ 19837 1
+ 19836 1
s 24073
= 24072 24074
spec 11 18353 2755
spec 24075 599 24076
refl 24051
law 24078
subst 24071 24051 24070 24077 24079
= 24067 208
* 24065 1
+ 657 389
= 24082 24083
+ 649 5
* 24085 1
+ 12764 59
= 24086 24087
all 24088
spec 80 384 2755
spec 24089 183 24090
spec 24084 598 24091
refl 24064
law 24093
subst 24081 24063 24069 24092 24094
subst 24068 24070 24051 24080 24095
s 7898
= 18992 24097
s 1470
= 1 24065
addS 384 17
law 24101
refl 24062
law 24103
subst 24100 24062 24099 24102 24104
= 649 208
+ 647 127
= 1 24107
refl 1470
law 24109
subst 24108 1470 142 2755 24110
refl 647
law 24112
subst 24106 142 1470 24111 24113
subst 21686 24099 24062 24105 24114
refl 18963
law 24116
subst 24098 647 24062 24115 24117
subst 24061 24064 24051 24096 24118
subst 24060 18963 24051 24119 24117
refl 24053
law 24121
subst 24059 24051 18963 24120 24122
+ 24033 24044
s 24124
+ 24035 24047
s 24126
= 24127 208
= 1 24055
* 24054 1
* 19837 1
* 18901 1
+ 24131 24132
= 24130 24133
+ 24005 5
* 24135 1
* 24005 1
+ 24137 59
= 24136 24138
all 24139
spec 80 18354 2755
spec 24140 599 24141
spec 24134 24024 24142
refl 24052
law 24144
subst 24129 24052 24124 24143 24145
refl 24125
law 24147
subst 24128 24124 24052 24146 24148
addS 24033 24044
law 24150
subst 24050 24125 24053 24149 24151
subst 24050 24053 24029 24123 24152
+ 24035 208
= 24042 24154
= 1 24047
= 24047 1
* 183 4876
* 598 24023
* 24158 24159
* 605 24015
* 1 24161
= 24162 24040
* 384 4899
= 1 24164
= 24164 1
* 384 282
* 647 18122
= 24168 657
refl 24167
law 24170
subst 24169 282 598 2755 24171
+ 23694 5618
+ 4481 24173
+ 5 24174
= 1 24168
= 24168 1
+ 5 4481
* 22247 24178
* 21665 22110
= 24180 1
+ 24178 24173
+ 22110 1
+ 17 23408
= 24183 24184
spec 21440 4481 21441
spec 24185 24173 24186
* 51 24178
* 127 24178
+ 24188 24189
* 51 22110
* 142 22110
+ 24191 24192
= 24193 1
+ 24178 24189
+ 22110 24192
= 24196 24183
= 24192 1
+ 5618 23694
+ 1 2564
= 23380 24200
spec 15 5618 2755
spec 24201 23694 24202
* 127 4481
+ 163 24204
* 142 2569
+ 161 24206
= 24207 1
+ 5618 24204
+ 2564 24206
= 24210 23380
= 24206 1
* 5 434
* 17 2428
= 24214 70
refl 24213
law 24216
subst 24215 434 2569 5998 24217
* 5618 17
spec 5904 17 5905
* 163 17
* 161 127
= 24222 4495
refl 24221
law 24224
subst 24223 163 5618 5912 24225
= 1 24222
spec 5918 17 5924
subst 24227 24221 24204 24228 24225
subst 24212 24221 24219 24226 24229
subst 24212 24219 24213 24220 24230
subst 24212 24213 23694 24218 24231
refl 24209
law 24233
subst 24211 24204 23694 24232 24234
+ 1 24206
= 24207 24236
refl 24205
law 24238
subst 24237 163 5618 5912 24239
subst 24208 24209 24199 24235 24240
* 142 25
+ 161 2334
= 24242 24243
* 450 8
+ 2299 2301
= 24245 24246
all 24247
spec 74 127 2755
spec 24248 5 24249
spec 24244 4481 24250
subst 24198 24205 24199 24241 24251
subst 24198 24199 24173 24203 24252
refl 24195
law 24254
subst 24197 24189 24173 24253 24255
+ 1 24192
= 24193 24257
= 24191 1
* 51 4481
+ 248 24260
+ 13935 22836
= 24262 1
+ 5 24260
+ 17 22836
= 24265 25
spec 56 4481 2755
refl 24264
law 24268
subst 24266 24260 4481 24267 24269
+ 1 22836
= 24262 24271
refl 24261
law 24273
subst 24272 248 5 15345 24274
subst 24263 24264 24178 24270 24275
spec 22856 4481 22857
subst 24259 24261 24178 24276 24277
refl 24190
law 24279
subst 24258 24188 24178 24278 24280
subst 24194 24195 24182 24256 24281
spec 22950 24178 22951
subst 24181 24190 24182 24282 24283
subst 24181 24182 24175 24187 24284
* 22247 282
* 21665 18122
= 24287 22948
= 18122 1
* 23907 5
* 22247 17
= 24291 1
+ 248 69
+ 13935 434
= 24294 1
+ 5 69
+ 17 434
= 24297 25
refl 24296
law 24299
subst 24298 69 4481 4498 24300
= 24294 23719
refl 24293
law 24303
subst 24302 248 5 15345 24304
subst 24295 24296 24178 24301 24305
= 22930 22933
spec 13998 17 13999
spec 24307 5 24308
subst 24292 24293 24178 24306 24309
= 18122 5511
= 384 1
spec 8295 51 8296
= 1 22425
= 22425 1
= 22429 208
add0 17
law 24317
refl 23929
law 24319
subst 24316 11714 17 24318 24320
addS 17 0
law 24322
subst 24315 23929 183 24321 24323
refl 23925
law 24325
subst 24314 23925 183 24324 24326
subst 24312 23925 23907 24313 24327
refl 282
law 24329
subst 24311 183 23907 24328 24330
subst 24289 24290 24178 24310 24331
refl 24286
law 24333
subst 24288 282 24178 24332 24334
* 1 18122
= 24168 24336
subst 24337 384 22247 22440 24171
subst 24177 24286 24179 24335 24338
subst 24177 24179 24175 24285 24339
subst 24176 24167 24175 24340 24171
+ 5 5618
* 23907 24342
+ 17 2564
* 22247 24344
= 24345 1
+ 4481 23694
+ 24342 24347
+ 2569 23789
+ 24344 24349
= 24350 1
+ 5618 24347
+ 5 24352
+ 2564 24349
+ 17 24354
= 24355 25
= 24354 1
+ 4481 24199
+ 2564 23789
+ 2569 24359
= 24360 23408
refl 24358
law 24362
subst 24361 24199 24173 24203 24363
+ 2564 23408
+ 2569 23380
= 24365 24366
+ 5576 8
+ 5576 1
+ 5 24369
= 24368 24370
all 24371
spec 34 5618 2755
spec 24372 4481 24373
spec 24367 23694 24374
subst 24357 24358 24174 24364 24375
refl 24353
law 24377
subst 24356 24352 24174 24376 24378
+ 24344 1
+ 17 23380
= 24380 24381
spec 21440 5618 21441
spec 24382 24347 24383
subst 24351 24353 24175 24379 24384
* 51 24342
* 17 24342
+ 24386 24387
* 51 24344
* 127 24344
+ 24389 24390
= 24391 1
+ 24342 24387
+ 24344 24390
= 24394 24380
= 24390 1
+ 69 23825
* 127 2564
+ 434 24398
= 24399 1
+ 4481 23825
+ 2569 24398
= 24402 23408
= 24398 1
* 4481 127
spec 4485 127 4491
* 434 142
= 24407 5909
refl 23835
law 24409
subst 24408 69 4481 4498 24410
= 1 24407
spec 8027 127 8028
subst 24412 23835 23825 24413 24410
subst 24404 23835 24405 24411 24414
subst 24404 24405 23694 24406 24415
refl 24401
law 24417
subst 24403 23825 23694 24416 24418
+ 1 24398
= 24399 24420
refl 24397
law 24422
subst 24421 69 4481 4498 24423
subst 24400 24401 24347 24419 24424
* 127 25
+ 434 339
= 24426 24427
spec 22304 5 22305
spec 24428 5618 24429
subst 24396 24397 24347 24425 24430
refl 24393
law 24432
subst 24395 24387 24347 24431 24433
+ 1 24390
= 24391 24435
= 24389 1
+ 248 23498
* 51 2564
+ 13935 24439
= 24440 1
+ 5 23498
+ 17 24439
= 24443 25
spec 56 5618 2755
refl 24442
law 24446
subst 24444 23498 5618 24445 24447
+ 1 24439
= 24440 24449
refl 24438
law 24451
subst 24450 248 5 15345 24452
subst 24441 24442 24342 24448 24453
spec 22856 5618 22857
subst 24437 24438 24342 24454 24455
refl 24388
law 24457
subst 24436 24386 24342 24456 24458
subst 24392 24393 24348 24434 24459
spec 24307 24342 24308
subst 24346 24388 24348 24460 24461
subst 24346 24348 24175 24385 24462
* 23907 4876
* 22247 4899
= 24465 22930
= 4899 1
* 22247 5
* 21665 17
= 24469 1
+ 248 163
+ 13935 161
= 24472 1
+ 5 163
+ 17 161
= 24475 25
refl 24474
law 24477
subst 24476 163 5618 5912 24478
+ 1 161
= 24472 24480
refl 24471
law 24482
subst 24481 248 5 15345 24483
subst 24473 24474 24342 24479 24484
spec 22950 5 22951
subst 24470 24471 24342 24485 24486
= 4899 5511
refl 4876
law 24489
subst 24488 384 22247 22440 24490
subst 24467 24468 24342 24487 24491
refl 24464
law 24493
subst 24466 4876 24342 24492 24494
* 1 4899
= 24164 24496
refl 24158
law 24498
subst 24497 183 23907 24328 24499
subst 24166 24464 24343 24495 24500
subst 24166 24343 24175 24463 24501
subst 24166 24175 24167 24341 24502
subst 24166 24167 18353 24172 24503
subst 24165 24158 18353 24504 24499
* 19836 1
= 24506 24040
= 1 24161
= 24161 1
* 598 384
* 24510 18353
* 605 647
* 24512 19836
* 1 19836
= 24513 24514
spec 7899 384 7900
refl 24511
law 24517
subst 24515 24510 18353 24516 24518
= 1 24513
* 24512 1
* 605 657
= 24521 24522
spec 7923 384 7924
spec 24523 18353 24524
subst 24520 24511 24159 24525 24518
subst 24509 24511 23989 24519 24526
refl 24159
law 24528
subst 24508 24159 23989 24527 24529
refl 23990
law 24531
subst 24507 23989 24159 24530 24532
subst 24163 18353 24158 24505 24533
* 4899 1
* 18901 24535
* 24164 3833
= 24536 24537
* 18947 59
* 654 6467
= 24539 24540
all 24541
* 4917 59
* 1391 70
= 24543 24544
all 24545
all 24546
spec 440 183 2755
spec 24547 598 24548
spec 24542 4876 24549
spec 24538 24023 24550
subst 24157 24160 23990 24534 24551
refl 24044
law 24553
subst 24156 24044 23990 24552 24554
refl 24038
law 24556
subst 24155 23990 24044 24555 24557
subst 24043 24046 24029 24153 24558
+ 24035 1
= 24036 24560
refl 24034
law 24562
subst 24561 23988 23991 2755 24563
subst 24037 24038 24029 24559 24564
+ 24016 1
* 19837 24566
+ 24035 24131
= 24567 24568
* 24005 8
+ 24006 24137
= 24570 24571
all 24572
spec 74 18354 2755
spec 24573 24024 24574
spec 24569 1 24575
subst 24032 24034 24029 24565 24576
mp 24030 24031 24577
intro 24578
mp 24022 24026 24579
intro 24580
mp 24014 2755 24581
intro 24582
gen 24583
mp 23994 24003 24584
intro 24585
dne 24586
mp 23987 2755 24587
intro 24588
gen 24589
mp 23893 23978 24590
intro 24591
dne 24592
mp 23890 2755 24593
intro 24594
gen 24595
mp 464 2755 24596
intro 24597
dne 24598
intro 24599
intro 24600
intro 24601
intro 24602
gen 24603
gen 24604
gen 24605
gen 24606
mp 487 23880 24607
intro 24608
* 2428 69
= 24610 1
* 127 83
* 127 69
* 142 24613
= 24614 1
* 127 15247
* 161 163
= 1 24617
spec 5918 70 5924
refl 436
law 24620
subst 24618 436 24616 24619 24621
= 24614 2334
= 24613 1
* 17 163
= 1 24625
= 24625 1
= 24625 70
refl 15247
law 24629
subst 24628 70 5511 5514 24630
subst 24627 23823 23690 23844 24631
subst 24626 15247 23690 24632 24630
* 17 64
= 24204 1
* 1 69
= 24213 59
refl 24636
law 24638
subst 24637 69 4481 4498 24639
* 5511 5
spec 6034 5 6035
* 70 5
= 24221 5511
refl 24643
law 24645
subst 24644 70 5511 5514 24646
= 1 24221
spec 4488 5 6045
subst 24648 24643 24634 24649 24646
subst 24635 24643 24641 24647 24650
subst 24635 24641 24636 24642 24651
subst 24635 24636 23690 24640 24652
= 24613 339
refl 83
law 24655
subst 24654 59 64 15292 24656
subst 24624 24634 23690 24653 24657
subst 24624 23690 15247 24633 24658
refl 24612
law 24660
subst 24623 83 15247 24659 24661
subst 24615 24616 436 24622 24662
spec 22772 59 22773
subst 24611 24612 436 24663 24664
gen 24665
gen 24666
gen 24667
gen 24668
mp 441 24609 24669
intro 24670
* 17 23346
s 24672
= 1418 24673
imp 24674 89
all 24675
imp 24676 89
s 59
* 6 24678
= 24679 427
spec 24675 24678 2755
s 64
* 208 24682
* 1 1
* 1 24684
s 24685
= 24683 24686
* 6 5
s 24688
* 18589 24689
= 24690 1
+ 24684 24685
+ 24684 24692
+ 24684 24693
+ 1 24694
+ 1 24695
+ 1 24696
+ 51 24697
+ 51 24698
* 208 208
* 208 24700
s 24701
* 6 6
* 6 24703
s 24704
= 1 24705
= 24705 1
+ 24698 51
+ 425 426
+ 425 24709
+ 425 24710
+ 5 24711
+ 5 24712
+ 5 24713
+ 51 24714
+ 24715 51
= 24716 1
+ 24697 51
+ 51 24718
+ 24714 51
+ 51 24720
= 24721 317
= 24720 1
+ 51 24696
+ 1 24724
spec 22886 24696 22888
+ 24696 51
+ 1 24727
+ 24713 51
+ 5 24729
= 24730 8
= 24729 1
+ 51 24695
+ 1 24733
spec 22886 24695 22888
+ 24695 51
+ 1 24736
+ 24712 51
+ 5 24738
= 24739 8
= 24738 1
+ 51 24694
+ 1 24742
spec 22886 24694 22888
+ 24694 51
+ 1 24745
+ 24711 51
+ 5 24747
= 24748 8
= 24747 1
+ 51 24693
+ 24684 24751
+ 425 317
+ 425 1
+ 51 24754
= 24753 24755
+ 23346 8
+ 23346 1
+ 5 24758
= 24757 24759
all 24760
spec 34 24684 2755
spec 24761 51 24762
spec 24756 24693 24763
+ 24693 51
+ 24684 24765
+ 24710 51
+ 425 24767
= 24768 24754
= 24767 1
+ 51 24692
+ 24684 24771
spec 24756 24692 24763
+ 24692 51
+ 24684 24774
+ 24709 51
+ 425 24776
= 24777 24754
= 24776 1
+ 51 24685
+ 24684 24780
spec 24756 24685 24763
+ 24685 51
+ 24684 24783
+ 426 51
+ 425 24785
= 24786 24754
+ 426 1
+ 1 426
= 24788 24789
spec 15 24685 2755
spec 24790 51 24791
refl 24784
law 24793
subst 24787 24783 24780 24792 24794
+ 24709 1
+ 425 24788
= 24796 24797
+ 23346 5
+ 24799 1
= 24800 24757
all 24801
spec 23 24684 2755
spec 24802 24685 24803
spec 24798 51 24804
subst 24779 24784 24781 24795 24805
subst 24779 24781 24771 24782 24806
refl 24775
law 24808
subst 24778 24774 24771 24807 24809
+ 24710 1
+ 425 24796
= 24811 24812
spec 24802 24692 24803
spec 24813 51 24814
subst 24770 24775 24772 24810 24815
subst 24770 24772 24751 24773 24816
refl 24766
law 24818
subst 24769 24765 24751 24817 24819
+ 24711 1
+ 425 24811
= 24821 24822
spec 24802 24693 24803
spec 24823 51 24824
subst 24750 24766 24752 24820 24825
subst 24750 24752 24742 24764 24826
refl 24746
law 24828
subst 24749 24745 24742 24827 24829
+ 24712 1
+ 5 24821
= 24831 24832
spec 22 24694 21481
spec 24833 51 24834
subst 24741 24746 24743 24830 24835
subst 24741 24743 24733 24744 24836
refl 24737
law 24838
subst 24740 24736 24733 24837 24839
+ 24713 1
+ 5 24831
= 24841 24842
spec 22 24695 21481
spec 24843 51 24844
subst 24732 24737 24734 24840 24845
subst 24732 24734 24724 24735 24846
refl 24728
law 24848
subst 24731 24727 24724 24847 24849
+ 24714 1
+ 5 24841
= 24851 24852
spec 22 24696 21481
spec 24853 51 24854
subst 24723 24728 24725 24850 24855
subst 24723 24725 24698 24726 24856
refl 24719
law 24858
subst 24722 24718 24698 24857 24859
+ 24715 1
+ 51 24851
= 24861 24862
spec 13647 24697 13648
spec 24863 51 24864
subst 24717 24719 24699 24860 24865
s 24698
= 1 24716
+ 24698 0
s 24869
+ 24715 0
s 24871
= 24872 208
add0 24698
law 24874
refl 24870
law 24876
subst 24873 24869 24698 24875 24877
addS 24698 0
law 24879
subst 24717 24870 24867 24878 24880
refl 24708
law 24882
subst 24868 24708 24867 24881 24883
= 24705 208
= 24704 1
+ 1 24684
+ 1 24887
+ 51 24888
* 317 24889
+ 5 425
+ 5 24891
+ 51 24892
* 13643 24893
= 24894 1
+ 1 24693
+ 24889 24896
+ 5 24710
+ 24893 24898
= 24899 1
+ 24888 24896
+ 51 24901
+ 24892 24898
+ 51 24903
= 24904 317
= 24903 1
+ 24887 24896
+ 1 24907
+ 24891 24898
+ 5 24909
= 24910 8
= 24909 1
+ 24684 24896
+ 1 24913
+ 425 24898
+ 5 24915
= 24916 8
+ 425 8
+ 5 24754
= 24918 24919
spec 24761 1 24762
spec 24920 24693 24921
refl 24914
law 24923
subst 24917 24913 24695 24922 24924
+ 24891 1
= 24926 24919
spec 22 24684 21481
spec 24927 24896 24928
subst 24912 24914 24696 24925 24929
refl 24908
law 24931
subst 24911 24907 24696 24930 24932
+ 24892 1
+ 5 24926
= 24934 24935
spec 22 24887 21481
spec 24936 24896 24937
subst 24906 24908 24697 24933 24938
refl 24902
law 24940
subst 24905 24901 24697 24939 24941
+ 24893 1
+ 51 24934
= 24943 24944
spec 13647 24888 13648
spec 24945 24896 24946
subst 24900 24902 24698 24942 24947
* 51 24889
* 1 24889
+ 24949 24950
* 51 24893
* 5 24893
+ 24952 24953
= 24954 1
+ 24889 24950
+ 24893 24953
= 24957 24943
= 24953 1
* 1 24888
+ 52 24960
* 5 24892
+ 11937 24962
= 24963 1
+ 1 24960
+ 5 24962
= 24966 8
= 24962 1
* 1 24887
+ 24684 24969
* 5 24891
+ 425 24971
= 24972 24754
* 5 8
+ 425 59
= 24974 24975
spec 73 1 21578
spec 24976 24684 24977
refl 24970
law 24979
subst 24973 24969 24692 24978 24980
spec 24976 24887 24977
subst 24968 24970 24693 24981 24982
refl 24965
law 24984
subst 24967 24960 24693 24983 24985
+ 1 24962
= 24963 24987
refl 24961
law 24989
subst 24988 52 1 11940 24990
subst 24964 24965 24896 24986 24991
spec 21592 24888 21593
subst 24959 24961 24896 24992 24993
refl 24956
law 24995
subst 24958 24950 24896 24994 24996
+ 1 24953
= 24954 24998
= 24952 1
* 51 24888
+ 23495 25001
* 51 24892
+ 23495 25003
= 25004 1
+ 51 25001
+ 51 25003
= 25007 317
= 25003 1
* 51 24887
+ 55 25010
* 51 24891
+ 248 25012
= 25013 1
+ 1 25010
+ 5 25012
= 25016 8
= 25012 1
* 51 24684
+ 55 25019
* 51 425
+ 248 25021
= 25022 1
+ 1 25019
+ 5 25021
= 25025 8
spec 56 24684 2755
refl 25024
law 25028
subst 25026 25019 24684 25027 25029
+ 1 25021
= 25022 25031
refl 25020
law 25033
subst 25032 55 1 15710 25034
subst 25023 25024 24887 25030 25035
spec 15182 1 15183
spec 15181 24684 25037
subst 25018 25020 24887 25036 25038
refl 25015
law 25040
subst 25017 25010 24887 25039 25041
+ 1 25012
= 25013 25043
refl 25011
law 25045
subst 25044 55 1 15710 25046
subst 25014 25015 24888 25042 25047
spec 15181 24887 25037
subst 25009 25011 24888 25048 25049
refl 25006
law 25051
subst 25008 25001 24888 25050 25052
+ 1 25003
= 25004 25054
refl 25002
law 25056
subst 25055 23495 51 23510 25057
subst 25005 25006 24889 25053 25058
spec 23517 24888 23518
subst 25000 25002 24889 25059 25060
refl 24951
law 25062
subst 24999 24949 24889 25061 25063
subst 24955 24956 24897 24997 25064
spec 13998 1 13999
spec 13997 24889 25066
subst 24895 24951 24897 25065 25067
subst 24895 24897 24698 24948 25068
* 317 24700
* 13643 24703
= 25071 13995
= 24703 1
* 317 317
* 13643 13643
= 25075 1
+ 317 24887
spec 13646 24887 23947
* 1 317
+ 23515 25079
* 51 13643
* 5 13643
+ 25081 25082
= 25083 1
+ 317 25079
+ 13643 25082
= 25086 13644
= 25082 1
+ 52 24684
+ 11937 425
+ 1 425
= 25090 25091
refl 25089
law 25093
subst 25092 52 1 11940 25094
spec 21592 1 21593
subst 25088 25089 24887 25095 25096
refl 25085
law 25098
subst 25087 25079 24887 25097 25099
+ 1 25082
= 25083 25101
= 25081 1
+ 23495 248
= 25104 1
+ 51 55
+ 51 248
= 25107 317
refl 25106
law 25109
subst 25108 55 1 15710 25110
+ 1 248
= 25104 25112
refl 23516
law 25114
subst 25113 23495 51 23510 25115
subst 25105 25106 317 25111 25116
spec 23517 1 23518
subst 25103 23516 317 25117 25118
refl 25080
law 25120
subst 25102 23515 317 25119 25121
subst 25084 25085 25077 25100 25122
spec 13997 317 25066
subst 25076 25080 25077 25123 25124
subst 25076 25077 24889 25078 25125
* 317 208
* 13643 6
= 25128 13995
refl 25127
law 25130
subst 25129 208 317 23967 25131
* 1 6
= 24703 25133
refl 24700
law 25135
subst 25134 208 317 23967 25136
subst 25073 25127 25074 25132 25137
subst 25073 25074 24889 25126 25138
refl 25070
law 25140
subst 25072 24700 24889 25139 25141
* 1 24703
= 24704 25143
refl 24701
law 25145
subst 25144 208 317 23967 25146
subst 24886 25070 24890 25142 25147
subst 24886 24890 24698 25069 25148
refl 24702
law 25150
subst 24885 24701 24698 25149 25151
subst 24707 24867 24708 24884 25152
subst 24707 24708 24699 24866 25153
subst 24706 24702 24699 25154 25151
+ 51 317
+ 51 24887
* 25156 25157
+ 51 13643
+ 51 24891
* 25159 25160
= 25161 1
+ 1 24896
+ 51 25163
+ 25157 25164
+ 5 24898
+ 51 25166
+ 25160 25167
= 25168 1
+ 24887 25164
+ 51 25170
+ 24891 25167
+ 51 25172
= 25173 317
= 25172 1
+ 24684 25164
+ 1 25176
+ 425 25167
+ 5 25178
= 25179 8
= 25178 1
+ 24684 25163
+ 51 25182
+ 425 25166
+ 51 25184
= 25185 317
= 25184 1
spec 24920 24896 24921
subst 25187 24914 24696 24925 25188
refl 25183
law 25190
subst 25186 25182 24696 25189 25191
spec 24756 25163 24763
subst 25181 25183 24724 25192 25193
refl 25177
law 25195
subst 25180 25176 24724 25194 25196
spec 24927 25164 24928
subst 25175 25177 24725 25197 25198
subst 25175 24725 24698 24726 25199
refl 25171
law 25201
subst 25174 25170 24698 25200 25202
+ 25160 1
+ 51 24926
= 25204 25205
spec 13647 24887 13648
spec 25206 25164 25207
subst 25169 25171 24699 25203 25208
* 51 25157
* 317 25157
+ 25210 25211
* 51 25160
* 13643 25160
+ 25213 25214
= 25215 1
+ 25157 25211
+ 25160 25214
= 25218 25204
= 25214 1
+ 1 24692
+ 25157 25221
+ 5 24709
+ 25160 25223
= 25224 1
+ 24887 25221
+ 51 25226
+ 24891 25223
+ 51 25228
= 25229 317
= 25228 1
+ 24684 25221
+ 1 25232
+ 425 25223
+ 5 25234
= 25235 8
spec 24920 24692 24921
refl 25233
law 25238
subst 25236 25232 24896 25237 25239
spec 24927 25221 24928
subst 25231 25233 25163 25240 25241
refl 25227
law 25243
subst 25230 25226 25163 25242 25244
spec 25206 25221 25207
subst 25225 25227 25164 25245 25246
* 1 25157
+ 25210 25248
* 5 25160
+ 25213 25250
= 25251 1
+ 25157 25248
+ 25160 25250
= 25254 25204
= 25250 1
+ 52 24969
+ 11937 24971
= 25258 1
+ 1 24969
+ 5 24971
= 25261 8
refl 25260
law 25263
subst 25262 24969 24692 24978 25264
+ 1 24971
= 25258 25266
refl 25257
law 25268
subst 25267 52 1 11940 25269
subst 25259 25260 25221 25265 25270
spec 21592 24887 21593
subst 25256 25257 25221 25271 25272
refl 25253
law 25274
subst 25255 25248 25221 25273 25275
+ 1 25250
= 25251 25277
= 25213 1
+ 23495 25010
+ 23495 25012
= 25281 1
+ 51 25010
+ 51 25012
= 25284 317
refl 25283
law 25286
subst 25285 25010 24887 25039 25287
= 25281 25043
refl 25280
law 25290
subst 25289 23495 51 23510 25291
subst 25282 25283 25157 25288 25292
spec 23517 24887 23518
subst 25279 25280 25157 25293 25294
refl 25249
law 25296
subst 25278 25210 25157 25295 25297
subst 25252 25253 25222 25276 25298
spec 13997 25157 25066
subst 25220 25249 25222 25299 25300
subst 25220 25222 25164 25247 25301
refl 25217
law 25303
subst 25219 25211 25164 25302 25304
+ 1 25214
= 25215 25306
refl 25212
law 25308
subst 25307 25210 25157 25295 25309
subst 25216 25217 25165 25305 25310
* 25159 1
+ 55 13995
= 25312 25313
spec 13998 317 13999
spec 25314 25157 25315
subst 25162 25212 25165 25311 25316
subst 25162 25165 24699 25209 25317
* 208 1
s 25319
* 25156 25320
* 25159 24689
= 25322 25312
= 24689 1
+ 24887 51
+ 24891 51
= 25326 1
+ 51 24684
+ 1 25328
spec 22886 24684 22888
+ 24684 51
+ 1 25331
+ 425 51
+ 5 25333
= 25334 8
= 24754 25091
spec 15 24684 2755
spec 25336 51 25337
refl 25332
law 25339
subst 25335 25331 25328 25338 25340
spec 24927 51 24928
subst 25327 25332 25329 25341 25342
subst 25327 25329 25157 25330 25343
s 24887
= 1 25326
+ 24887 0
s 25347
+ 24891 0
s 25349
= 25350 208
add0 24887
law 25352
refl 25348
law 25354
subst 25351 25347 24887 25353 25355
addS 24887 0
law 25357
subst 25327 25348 25345 25356 25358
refl 25325
law 25360
subst 25346 25325 25345 25359 25361
= 24689 208
= 24688 1
* 317 1
* 13643 5
= 25366 1
+ 55 24684
+ 248 425
= 25369 25091
refl 25368
law 25371
subst 25370 55 1 15710 25372
spec 13997 1 25066
subst 25367 25368 24887 25373 25374
= 24688 64
refl 25319
law 25377
subst 25376 208 317 23967 25378
subst 25364 25365 24887 25375 25379
refl 25320
law 25381
subst 25363 25319 24887 25380 25382
subst 25324 25345 25325 25362 25383
subst 25324 25325 25157 25344 25384
refl 25321
law 25386
subst 25323 25320 25157 25385 25387
* 1 24689
= 24690 25389
s 208
= 18589 1
+ 317 51
+ 13643 51
= 25394 1
+ 51 23951
+ 51 23923
= 25397 317
refl 25396
law 25399
subst 25398 23951 317 23953 25400
spec 13646 51 23947
subst 25395 25396 25156 25401 25402
s 317
= 1 25394
+ 317 0
s 25406
+ 13643 0
s 25408
= 25409 208
add0 317
law 25411
refl 25407
law 25413
subst 25410 25406 317 25412 25414
addS 317 0
law 25416
subst 25395 25407 25404 25415 25417
refl 25393
law 25419
subst 25405 25393 25404 25418 25420
= 18589 208
refl 25391
law 25423
subst 25422 208 317 23967 25424
subst 25392 25404 25393 25421 25425
subst 25392 25393 25156 25403 25426
* 25391 25320
refl 25428
law 25429
subst 25390 25391 25156 25427 25430
subst 24691 25321 25158 25388 25431
subst 24691 25158 24699 25318 25432
subst 24691 24699 24702 25155 25433
subst 24687 208 5 9241 25434
mp 24680 24681 25435
intro 25436
mp 24677 2755 25437
intro 25438
gen 25439
mp 211 9234 25440
intro 25441
dne 25442
intro 25443
gen 25444
mp 433 24671 25445
intro 25446
mp 207 9852 7384
intro 25448
gen 25449
mp 424 25447 25450
intro 25451
imp 411 89
all 25453
= 20223 17
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
imp 702 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
* 208 5
spec 401 25465 2755
spec 25464 17 25466
imp 710 89
all 25468
imp 25469 89
spec 25468 1 2755
imp 20230 710
* 467 1
+ 25473 5
= 25474 598
imp 25475 89
all 25476
imp 25477 89
imp 25478 89
imp 18087 25479
imp 25480 89
imp 25481 18096
all 25482
= 404 605
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
imp 272 25488
imp 25489 89
= 605 274
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 272 25495
imp 25496 89
imp 25490 25497
all 25498
all 25499
spec 415 127 2755
spec 25500 17 25501
spec 25483 5 25502
spec 25472 1 25503
mp 411 25504 2755
mp 281 25471 25505
intro 25506
mp 25470 2755 25507
intro 25508
gen 25509
mp 25454 25467 25510
intro 25511
dne 25512
gen 25513
gen 25514
gen 25515
mp 422 25452 25516
intro 25517
mp 410 2755 20369
intro 25519
dne 25520
mp 272 2755 25521
mp 408 2755 2755
intro 25523
intro 25524
mp 410 2755 25525
intro 25526
dne 25527
spec 550 1 2755
= 1 20382
subst 25530 404 142 2755 20390
subst 7114 404 274 20391 25531
mp 275 25529 25532
intro 25533
mp 552 2755 25534
intro 25535
gen 25536
mp 407 25528 25537
intro 25538
dne 25539
mp 278 25522 25540
intro 25541
intro 25542
gen 25543
gen 25544
gen 25545
gen 25546
mp 416 25518 25547
intro 25548
= 390 183
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
imp 388 25554
imp 25555 89
imp 25556 89
all 25557
imp 25558 89
imp 400 25559
all 25560
= 9246 0
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
imp 9245 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
ind 400
+ 58 0
= 25573 0
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 321 25578
imp 25579 89
spec 25569 0 2755
mp 321 2755 23895
* 208 0
+ 25583 0
= 25584 0
spec 25575 0 2755
* 6 0
+ 25587 0
= 25588 1
mul0 208
law 25590
add0 25583
law 25592
subst 25589 25583 0 25591 25593
mp 25585 25586 25594
intro 25595
mp 25577 25582 25596
intro 25597
mp 25580 25581 25598
intro 25599
mp 25571 25572 25600
+ 657 5
= 25602 384
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 6192 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
mp 394 2755 2755
intro 25613
intro 25614
mp 396 2755 25615
intro 25616
dne 25617
+ 12764 5
= 25619 647
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 9272 25624
imp 25625 89
imp 25626 89
all 25627
imp 25628 89
= 6 384
imp 25630 89
= 10602 647
imp 25632 89
all 25633
imp 25634 89
+ 657 183
= 25636 384
imp 25637 89
all 25638
imp 25639 89
imp 25640 89
imp 25635 25641
imp 25642 89
spec 25627 6 2755
imp 23922 89
imp 25645 10672
imp 6204 25646
spec 225 6 2755
spec 25647 384 25648
mp 19588 25649 2755
mp 25631 25650 2755
mp 25635 2755 25651
+ 389 6
= 25653 183
spec 25638 1 2755
+ 654 183
= 25656 1
s 390
s 20412
= 25659 208
refl 25658
law 25661
subst 25660 390 17 2755 25662
addS 389 5
law 25664
subst 25657 25658 183 25663 25665
mp 25654 25655 25666
intro 25667
mp 25640 25652 25668
intro 25669
mp 25643 25644 25670
intro 25671
mp 25629 2755 25672
intro 25673
+ 657 0
= 25675 384
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
imp 7061 25680
imp 25681 89
spec 25627 0 2755
spec 321 127 2755
mp 7061 2755 25684
* 384 208
+ 25686 0
= 25687 183
spec 25677 208 2755
+ 20802 0
= 25690 1
+ 389 384
= 20647 1
+ 64 1
+ 64 183
= 25694 25695
= 1 647
= 1 183
refl 6
law 25699
subst 25698 6 384 2755 25700
refl 384
law 25702
subst 25697 384 6 25701 25703
+ 58 6
refl 25705
law 25706
subst 25696 6 384 25704 25707
subst 25693 25653 183 25666 25708
mulS 384 1
law 25710
add0 25686
law 25712
subst 25691 25686 25692 25711 25713
subst 25691 25692 183 25709 25714
mp 25688 25689 25715
intro 25716
mp 25679 25685 25717
intro 25718
mp 25682 25683 25719
intro 25720
mp 25629 2755 25721
intro 25722
mp 25631 25674 25723
intro 25724
dne 25725
mp 25629 2755 25726
intro 25727
gen 25728
mp 393 25618 25729
intro 25730
dne 25731
intro 25732
mp 396 2755 20539
intro 25734
dne 25735
mp 388 25733 25736
mp 25612 2755 25737
intro 25738
gen 25739
mp 399 2755 25740
intro 25741
dne 25742
intro 25743
gen 25744
mp 25561 25601 25745
gen 25746
mp 402 25549 25747
intro 25748
imp 10677 369
imp 330 25750
all 25751
imp 25752 373
imp 25753 89
imp 25754 89
imp 330 25755
imp 25756 89
imp 25757 89
all 25758
imp 25759 89
imp 381 25760
all 25761
imp 2185 369
imp 330 25763
all 25764
imp 25765 215
imp 25766 89
imp 25767 89
imp 330 25768
imp 25769 89
imp 25770 89
all 25771
imp 25772 89
ind 381
= 59 183
imp 25775 89
all 25776
imp 25777 89
imp 2185 25778
imp 330 25779
all 25780
imp 117 89
imp 25781 25782
imp 25783 89
imp 25784 89
imp 321 25785
imp 25786 89
spec 25771 208 2755
= 317 0
imp 25789 89
all 25790
imp 25791 89
spec 196 0 2755
spec 7066 1 7067
spec 7065 0 25794
mp 330 25795 2755
mp 2185 25796 2755
mp 25792 25793 25797
intro 25798
dne 25799
intro 25800
intro 25801
gen 25802
mp 25781 2755 25803
mp 117 25804 20205
intro 25805
mp 25784 25582 25806
intro 25807
mp 25787 25788 25808
intro 25809
mp 25773 25774 25810
= 8 647
imp 25812 89
all 25813
imp 25814 89
imp 25815 369
imp 330 25816
all 25817
imp 721 89
imp 25818 25819
imp 25820 89
imp 25821 89
imp 330 25822
imp 25823 89
imp 25824 89
all 25825
imp 25826 89
* 5 183
= 317 25828
imp 25829 89
all 25830
imp 25831 89
* 17 384
= 59 25833
imp 25834 89
all 25835
imp 25836 89
imp 10677 25837
imp 330 25838
all 25839
= 128 25828
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 25840 25845
imp 25846 89
imp 25847 89
imp 25832 25848
imp 25849 89
spec 25825 25133 2755
spec 337 1 2755
spec 336 6 25852
mp 330 25853 2755
spec 321 5 2755
mp 7404 25854 25855
mp 25832 2755 25856
imp 25698 89
spec 5416 183 5418
imp 449 502
imp 330 25860
spec 25861 1 2755
mp 330 25862 2755
spec 352 17 6193
spec 224 183 20890
mp 10677 25865 2755
mp 25858 25866 2755
mp 388 25864 25867
mp 365 25863 25868
mp 369 25859 25869
mp 25837 2755 25870
intro 25871
= 64 25828
spec 25835 5 2755
= 5511 25833
subst 2668 1 183 2755 5039
* 1 384
= 389 25877
spec 66 183 2755
spec 25878 5 25879
subst 25875 183 1 25876 25880
mp 25873 25874 25881
intro 25882
mp 25837 2755 25883
intro 25884
mp 25858 25872 25885
intro 25886
dne 25887
intro 25888
intro 25889
gen 25890
mp 25840 2755 25891
= 8 25828
imp 25893 89
all 25894
imp 25895 89
spec 5160 1 5161
spec 21034 25133 25897
mp 136 25898 2755
spec 360 1 2755
spec 359 6 25900
mp 7404 25901 25855
mp 25896 25899 25902
mp 25844 25892 25903
intro 25904
mp 25847 25857 25905
intro 25906
mp 25850 25851 25907
intro 25908
intro 25909
mp 136 2755 2755
intro 25911
intro 25912
mp 374 2755 25913
intro 25914
dne 25915
mp 136 25910 25916
intro 25917
mp 372 2755 2755
intro 25919
intro 25920
mp 374 2755 25921
intro 25922
dne 25923
mp 372 25918 25924
intro 25925
mp 375 2755 2755
intro 25927
intro 25928
mp 377 2755 25929
intro 25930
dne 25931
mp 375 25926 25932
intro 25933
mp 377 2755 19554
intro 25935
dne 25936
mp 330 25934 25937
intro 25938
mp 378 25939 2755
mp 25827 2755 25940
intro 25941
gen 25942
mp 380 2755 25943
intro 25944
dne 25945
intro 25946
gen 25947
mp 25762 25811 25948
gen 25949
mp 383 25749 25950
intro 25951
+ 5431 1
= 25953 69
imp 25954 89
all 25955
imp 25956 89
= 25 5431
imp 25958 89
all 25959
imp 25960 89
= 128 22292
imp 25962 89
all 25963
imp 25964 89
+ 22292 1
= 25966 5
imp 25967 89
all 25968
imp 25969 89
imp 25970 136
imp 25965 25971
spec 21035 11937 21036
spec 25972 59 25973
= 5 11937
spec 20893 11937 20894
= 1 5431
refl 11937
law 25978
subst 25977 11937 5 21550 25979
mp 25975 25976 25980
mp 25961 25974 25981
= 25966 163
imp 25983 89
all 25984
imp 25985 89
imp 330 25986
imp 6089 25987
= 162 2332
imp 25989 89
all 25990
imp 25991 89
imp 123 25992
imp 11350 25993
all 25994
= 6656 163
imp 25996 89
all 25997
imp 25998 89
imp 123 25999
imp 7109 26000
all 26001
all 26002
spec 172 5 2755
spec 26003 5 26004
spec 25995 51 26005
spec 25988 1 26006
mp 6085 26007 6107
mp 330 26008 2755
mp 25957 25982 26009
intro 26010
gen 26011
gen 26012
mp 361 25952 26013
intro 26014
+ 23925 1
= 26016 23923
imp 26017 89
all 26018
imp 26019 89
= 8772 18
imp 26021 89
all 26022
imp 26023 89
imp 26024 3638
all 26025
spec 181 5 2755
spec 26026 1 26027
spec 179 51 26028
= 184 23923
imp 26030 89
all 26031
imp 26032 89
= 26016 183
imp 26034 89
all 26035
imp 26036 89
+ 22425 1
= 26038 384
imp 26039 89
all 26040
imp 26041 89
= 26038 5
imp 26043 89
all 26044
imp 26045 89
imp 6204 26046
imp 26042 26047
+ 21687 1
= 26049 17
imp 26050 89
all 26051
imp 26052 89
= 26049 5
imp 26054 89
all 26055
imp 26056 89
imp 123 26057
imp 26053 26058
all 26059
spec 140 23923 2755
spec 26060 6 26061
spec 26048 23951 26062
= 23923 6
imp 23927 26046
spec 125 23923 2755
spec 26065 6 26066
subst 25698 6 13643 23940 25700
subst 23927 13643 6 26068 23924
mp 26064 26067 26069
mp 26037 26063 26070
= 7 23923
imp 26072 89
all 26073
imp 26074 89
imp 201 6204
imp 7122 26076
spec 17141 208 17142
spec 26077 23951 26078
mp 188 26079 2755
= 208 23951
imp 23950 201
spec 125 208 2755
spec 26082 23951 26083
subst 23954 23951 317 23953 23965
subst 23950 317 23951 26085 23967
mp 26081 26084 26086
mp 26075 26080 26087
mp 26033 26071 26088
mp 26020 26029 26089
intro 26090
gen 26091
gen 26092
mp 354 26015 26093
intro 26094
= 2334 434
imp 26096 89
all 26097
imp 26098 89
* 127 64
= 26100 69
spec 26097 64 2755
* 142 4481
= 26103 1
* 339 5
* 2332 17
= 26106 5511
refl 26105
law 26108
subst 26107 339 17 2755 26109
= 1 26106
spec 6018 5 6019
subst 26111 26105 26100 26112 26109
subst 26104 26105 69 26110 26113
mp 26101 26102 26114
intro 26115
mp 26099 2755 26116
intro 26117
gen 26118
mp 342 2755 26119
intro 26120
dne 26121
intro 26122
gen 26123
gen 26124
gen 26125
mp 351 26095 26126
intro 26127
+ 23495 1
= 26129 69
imp 26130 89
all 26131
imp 26132 89
= 317 23495
imp 26134 89
all 26135
imp 26136 89
= 26129 5
imp 26138 89
all 26139
imp 26140 89
imp 26141 330
imp 26137 26142
spec 7066 23495 7067
spec 26143 59 26144
= 51 23495
imp 5026 330
spec 125 51 2755
spec 26147 23495 26148
= 1 23495
refl 23495
law 26151
subst 26150 23495 51 23510 26152
mp 26146 26149 26153
mp 26137 26145 26154
= 26129 163
imp 26156 89
all 26157
imp 26158 89
imp 330 26159
imp 579 26160
= 21082 2332
imp 26162 89
all 26163
imp 26164 89
imp 123 26165
imp 445 26166
all 26167
spec 21097 5 21098
spec 26168 51 26169
spec 26161 1 26170
mp 326 26171 2755
mp 330 26172 2755
mp 26133 26155 26173
intro 26174
intro 26175
gen 26176
gen 26177
mp 338 26128 26178
intro 26179
gen 7410
mp 322 26180 26181
intro 26182
= 51 255
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
imp 253 26188
imp 26189 89
= 51 274
imp 26191 89
all 26192
imp 26193 89
imp 26194 89
imp 272 26195
imp 26196 89
= 51 293
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
imp 291 26202
imp 26203 89
imp 26197 26204
imp 266 26205
all 26206
all 26207
imp 26190 89
imp 26208 26209
imp 26210 89
imp 26211 89
imp 26190 26212
imp 26213 89
imp 26214 89
all 26215
imp 26216 89
spec 314 51 2755
s 23495
= 247 26219
imp 26220 89
all 26221
imp 26222 89
* 1 26219
+ 26224 51
= 51 26225
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 26223 26230
imp 26231 89
* 183 51
s 26233
= 7 26234
imp 26235 89
all 26236
imp 26237 89
* 1 26234
+ 26239 5
= 51 26240
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
imp 26238 26245
imp 26246 89
* 285 51
s 26248
= 284 26249
imp 26250 89
all 26251
imp 26252 89
* 1 26249
+ 26254 282
= 51 26255
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
imp 26253 26260
imp 26261 89
imp 26247 26262
imp 266 26263
all 26264
all 26265
imp 26232 89
imp 26266 26267
imp 26268 89
imp 26269 89
imp 26232 26270
imp 26271 89
spec 26215 51 2755
+ 246 0
= 26274 26219
spec 26221 0 2755
= 26274 1
+ 51 51
= 1 26219
= 26219 1
= 1 26278
= 26278 1
+ 51 0
s 26283
= 26284 208
refl 26284
law 26286
subst 26285 26283 51 11554 26287
addS 51 0
law 26289
subst 26282 26284 246 26288 26290
refl 26278
law 26292
subst 26281 26278 246 26291 26293
= 26219 208
refl 26219
law 26296
subst 26295 23495 51 23510 26297
subst 26280 246 26278 26294 26298
subst 26279 26219 26278 26299 26297
+ 26278 0
add0 26278
law 26302
= 26274 4645
refl 26274
law 26305
subst 26304 246 26278 26294 26306
subst 26277 26301 26278 26303 26307
subst 26277 26278 26219 26300 26308
mp 26275 26276 26309
intro 26310
mp 26223 2755 26311
* 0 26219
+ 26313 51
= 51 26314
spec 26227 0 2755
= 1 26314
= 26314 1
+ 0 51
spec 3 51 2755
= 26314 23951
= 26313 1
* 0 26278
spec 49 26278 2755
= 26313 48
refl 26313
law 26326
subst 26325 26219 26278 26299 26327
subst 26322 26323 0 26324 26328
refl 26314
law 26330
subst 26321 26313 0 26329 26331
subst 26318 26319 51 26320 26332
subst 26317 26314 51 26333 26331
mp 26315 26316 26334
intro 26335
mp 26229 26312 26336
intro 26337
mp 26232 2755 26338
mp 26266 2755 19631
mp 26232 26340 26338
intro 26341
mp 26269 26339 26342
intro 26343
mp 26272 26273 26344
intro 26345
mp 26217 26218 26346
intro 26347
mp 316 26183 26348
intro 26349
imp 132 89
= 236 235
= 235 5869
imp 26353 6253
imp 1785 26354
= 5869 236
imp 26356 2443
imp 3638 26357
all 26358
spec 241 5 2755
spec 26359 17 26360
spec 26355 1 26361
imp 25819 449
spec 221 17 2755
spec 26363 5 26364
mp 26351 26365 2755
mp 461 26362 26366
* 127 6
= 1 26368
refl 235
law 26370
subst 26369 235 236 2755 26371
mp 26352 26367 26372
subst 2232 5 17 26373 5080
mp 37 2755 26374
intro 26375
= 5869 235
imp 26377 10716
imp 147 26378
* 142 208
= 26380 236
imp 26381 6875
imp 5157 26382
all 26383
spec 241 17 2755
spec 26384 5 26385
spec 26379 1 26386
mp 132 26387 2755
mp 237 26388 2755
mp 37 2755 26389
intro 26390
mp 26351 26376 26391
intro 26392
dne 26393
intro 26394
gen 26395
gen 26396
gen 26397
mp 245 26350 26398
intro 26399
= 25133 0
= 142 143
= 1 11778
refl 6601
law 26404
subst 26403 6601 127 6603 26405
subst 26402 0 1 5100 26406
subst 8875 128 17 2755 26407
intro 26408
= 25694 0
= 15280 0
imp 26411 206
spec 233 64 2755
spec 26412 1 26413
+ 4481 5
= 26415 1
= 1 25828
mulS 1 5
law 26418
refl 25133
law 26420
subst 26417 25133 25694 26419 26421
subst 26416 25133 0 2755 26422
mp 26410 26414 26423
mp 206 26409 26424
intro 26425
+ 26368 25133
+ 26368 0
= 26427 26428
+ 1 25828
= 26430 4645
= 25828 0
imp 26431 26432
+ 1 25833
= 26434 13
= 25833 5
imp 26435 26436
all 26437
spec 46 25133 2755
spec 26438 0 26439
spec 26433 26368 26440
* 142 183
+ 26442 25828
= 26443 1
* 128 6
* 8640 183
= 26446 1
* 17 6
* 127 183
= 26449 1
+ 26442 0
= 1 26451
add0 26368
law 26453
refl 26428
law 26455
subst 26452 26428 26368 26454 26456
= 1 26442
refl 26368
law 26459
subst 26458 26368 26448 2755 26460
subst 26450 26368 26428 26457 26461
* 1 183
= 26446 26463
refl 26445
law 26465
subst 26464 128 17 2755 26466
subst 26447 26448 26428 26462 26467
+ 5618 127
+ 64 26469
+ 1 26470
= 1 26446
* 8294 13643
+ 5 142
* 26474 23907
= 26475 1
+ 1 64
+ 26477 26469
+ 24178 1
+ 5 15280
= 26479 26480
spec 22 64 21481
spec 26481 26469 26482
* 1 13643
* 127 13643
+ 26484 26485
* 5 23907
* 142 23907
+ 26487 26488
= 26489 1
+ 26477 26485
+ 24178 26488
= 26492 26479
= 26488 1
+ 127 5618
spec 7887 5618 7888
+ 22292 163
+ 5459 161
= 26498 1
+ 127 163
+ 142 161
= 26501 143
refl 26500
law 26503
subst 26502 163 5618 5912 26504
= 26498 24480
spec 53 127 2755
refl 26497
law 26508
subst 26506 22292 127 26507 26509
subst 26499 26500 26495 26505 26510
* 142 317
+ 5459 2334
= 26512 26513
spec 24248 51 24249
spec 26514 5 26515
subst 26494 26497 26495 26511 26516
subst 26494 26495 26469 26496 26517
refl 26491
law 26519
subst 26493 26485 26469 26518 26520
+ 1 26488
= 26489 26522
= 26487 1
+ 52 64
+ 11937 4481
+ 1 4481
= 26526 26527
refl 26525
law 26529
subst 26528 52 1 11940 26530
spec 21592 5 21593
subst 26524 26525 26477 26531 26532
refl 26486
law 26534
subst 26523 26484 26477 26533 26535
subst 26490 26491 26478 26521 26536
* 26474 1
+ 59 2334
= 26538 26539
spec 79 127 21603
spec 26540 13643 26541
subst 26476 26486 26478 26537 26542
subst 26476 26478 26471 26483 26543
* 8294 6
* 26474 183
= 26546 26538
refl 26545
law 26548
subst 26547 6 13643 23940 26549
spec 7887 1 7888
subst 26464 128 8294 26551 26466
subst 26447 26545 26473 26550 26552
subst 26447 26473 26471 26544 26553
subst 26472 26445 26471 26554 26466
+ 26469 26477
+ 2564 142
+ 26557 24178
= 26558 1
+ 64 127
+ 1 26560
+ 5618 26561
+ 4481 142
+ 5 26563
+ 2564 26564
= 26565 1
+ 5618 26560
+ 1 26567
+ 2564 26563
+ 5 26569
= 26570 8
+ 2564 15280
+ 4481 23380
= 26572 26573
spec 24372 64 24373
spec 26574 127 26575
refl 26568
law 26577
subst 26571 26567 26470 26576 26578
spec 24372 1 24373
spec 23382 26560 26580
subst 26566 26568 26471 26579 26581
+ 127 26477
+ 5618 26583
+ 142 24178
+ 2564 26585
= 26586 23380
= 26585 1
+ 127 64
+ 1 26589
+ 142 4481
+ 5 26591
= 26592 8
spec 7887 64 7888
refl 26590
law 26595
subst 26593 26589 26560 26594 26596
spec 21923 64 21924
subst 26588 26590 26561 26597 26598
refl 26584
law 26600
subst 26587 26583 26561 26599 26601
+ 26557 1
+ 2564 143
= 26603 26604
+ 5576 5
+ 26606 1
= 26607 24368
all 26608
spec 23 5618 2755
spec 26609 127 26610
spec 26605 26477 26611
subst 26559 26584 26562 26602 26612
subst 26559 26562 26471 26582 26613
+ 26469 25133
+ 26557 25828
= 26616 26603
= 25828 1
= 25828 59
subst 26619 6 13643 23940 26421
subst 26618 26484 26477 26533 26620
refl 26615
law 26622
subst 26617 25133 26477 26621 26623
= 26443 26430
= 26442 1
= 26442 2334
subst 26627 6 13643 23940 26460
subst 26626 26485 26469 26518 26628
refl 26427
law 26630
subst 26625 26368 26469 26629 26631
subst 26444 26615 26556 26624 26632
subst 26444 26556 26471 26614 26633
subst 26444 26471 26445 26555 26634
subst 26444 26445 26428 26468 26635
mp 26429 26441 26636
mp 26401 26426 26637
mp 10716 2755 26638
intro 26639
gen 26640
mp 131 2755 26641
intro 26642
dne 26643
intro 26644
intro 26645
gen 26646
gen 26647
gen 26648
mp 242 26400 26649
intro 26650
+ 5 208
= 26652 0
= 208 0
imp 26653 26654
imp 232 26655
all 26656
= 4645 0
imp 26658 905
ind 232
mp 26659 26660 4666
= 9 0
nz 8
law 26663
s 18
= 26665 1
+ 17 6
= 1 26667
addS 5 1
law 26669
refl 26652
law 26671
subst 26668 26652 9 26670 26672
subst 26666 26652 0 2755 26673
mp 26662 26664 26674
intro 26675
dne 26676
intro 26677
intro 26678
gen 26679
mp 26657 26661 26680
gen 26681
mp 234 26651 26682
intro 26683
spec 18570 1 18571
mp 123 26685 2755
mp 202 26686 2755
mp 201 17955 26687
mp 219 26688 2755
mp 11684 17953 26689
intro 26690
dne 26691
intro 26692
intro 26693
gen 26694
gen 26695
mp 230 26684 26696
intro 26697
spec 1778 1 2755
= 10809 1
= 1 148
refl 150
law 26702
subst 26701 150 17 2755 26703
subst 2213 17 150 26704 3360
= 10809 143
+ 51 8294
+ 127 208
+ 142 6
= 1 26709
= 26709 1
+ 127 317
+ 142 13643
= 26713 1
+ 51 128
+ 51 8640
= 26716 317
refl 26715
law 26718
subst 26717 128 8294 26551 26719
+ 142 317
+ 51 143
= 26721 26722
spec 21914 51 21915
spec 26723 1 26724
subst 26714 26715 26707 26720 26725
= 26709 143
refl 26708
law 26728
subst 26727 208 317 23967 26729
subst 26711 26712 26707 26726 26730
subst 26710 26708 26707 26731 26729
+ 22247 1
+ 21665 5
= 26734 1
+ 21665 1
= 26736 26722
spec 13647 127 13648
spec 26737 1 26738
subst 26735 26715 26707 26720 26739
= 10809 13
refl 751
law 26742
subst 26741 384 22247 22440 26743
subst 26700 26733 26707 26740 26744
subst 26700 26707 26708 26732 26745
subst 26706 208 5 9241 26746
subst 26700 150 17 26705 26747
mp 1743 26699 26748
intro 26749
mp 1780 2755 26750
intro 26751
gen 26752
mp 211 9853 26753
intro 26754
dne 26755
mp 1746 2755 26756
intro 26757
= 127 128
= 1 6601
refl 11714
law 26761
subst 26760 11714 17 24318 26762
subst 26759 0 1 5100 26763
subst 6853 25 5 2755 26764
mp 37 2755 26765
intro 26766
dne 26767
mp 1746 2755 26768
intro 26769
mp 207 26758 26770
intro 26771
dne 26772
mp 1746 2755 26773
intro 26774
gen 26775
mp 122 2755 26776
intro 26777
dne 26778
intro 26779
intro 26780
gen 26781
gen 26782
mp 226 26698 26783
intro 26784
imp 1329 10611
all 26786
imp 221 26787
all 26788
imp 112 89
imp 26790 2185
all 26791
ind 221
mp 112 2755 5177
intro 26794
dne 26795
intro 26796
gen 26797
mp 26792 26793 26798
spec 190 1 2755
spec 189 17 26800
spec 26363 1 2755
imp 721 7089
spec 190 17 2755
spec 26803 1 26804
mp 136 26805 2755
subst 4692 208 5 9241 26806
mp 1746 2755 26807
intro 26808
mp 373 26802 26809
mp 365 26801 26810
subst 25815 208 5 9241 26811
mp 6116 2755 26812
intro 26813
gen 26814
mp 211 9853 26815
intro 26816
dne 26817
mp 10611 2755 26818
intro 26819
spec 112 6 2755
subst 10677 0 1 5100 26821
mp 10611 2755 26822
intro 26823
mp 207 26820 26824
intro 26825
dne 26826
intro 26827
gen 26828
intro 26829
gen 26830
mp 26789 26799 26831
mp 222 26785 26832
intro 26833
imp 26654 89
= 6 208
imp 26836 89
all 26837
imp 26838 89
imp 26835 26839
imp 213 26840
all 26841
imp 905 89
= 0 208
imp 26844 89
all 26845
imp 26846 89
imp 26843 26847
ind 213
mp 905 2755 4665
intro 26850
dne 26851
intro 26852
mp 26848 26849 26853
= 208 208
spec 26837 1 2755
refl 208
law 26857
mp 26855 26856 26858
intro 26859
intro 26860
intro 26861
gen 26862
mp 26842 26854 26863
mp 214 26834 26864
intro 26865
spec 125 1 2755
spec 124 5 26867
subst 2232 5 1 2755 5080
mp 2668 26868 26869
mp 219 17956 26870
mp 11684 17953 26871
intro 26872
intro 26873
gen 26874
gen 26875
mp 205 26866 26876
intro 26877
nz 1
law 26879
= 26652 4653
+ 1 6
= 26882 4645
= 6 0
imp 26883 26884
+ 1 183
= 26886 13
= 183 5
imp 26887 26888
all 26889
spec 46 208 2755
spec 26890 0 26891
spec 26885 5 26892
= 26667 1
= 1 11714
refl 4653
law 26896
subst 26895 4653 5 7807 26897
subst 23906 5 4653 26898 2755
+ 17 13643
= 26900 1
+ 17 317
= 26902 23916
spec 21759 51 21760
spec 26903 1 26904
subst 26901 13645 23903 23914 26905
= 26667 25
subst 26907 208 317 23967 26672
subst 26894 22885 23903 26906 26908
subst 26894 23903 7 23945 26909
subst 26894 7 4653 26899 26910
mp 26881 26893 26911
mp 26654 26880 26912
mp 89 2755 26913
intro 26914
gen 26915
mp 194 2755 26916
intro 26917
dne 26918
intro 26919
gen 26920
mp 197 26878 26921
intro 26922
spec 7120 1 2755
+ 384 5
= 26925 208
= 1 150
refl 25
law 26928
subst 26927 25 5 2755 26929
subst 2232 5 25 26930 5080
= 26925 1
+ 51 42
s 25
s 150
= 1 26935
= 26935 1
+ 42 51
+ 8259 51
= 26939 1
+ 1 23907
spec 22886 17 22888
+ 1 23925
+ 5 22425
= 26944 8
refl 26943
law 26946
subst 26945 23925 23907 24313 26947
+ 8259 1
= 26949 21757
spec 22 17 21481
spec 26950 51 26951
subst 26940 26943 26941 26948 26952
subst 26940 26941 26933 26942 26953
s 42
= 1 26939
+ 42 0
s 26957
+ 8259 0
s 26959
= 26960 208
add0 42
law 26962
refl 26958
law 26964
subst 26961 26957 42 26963 26965
addS 42 0
law 26967
subst 26940 26958 26955 26966 26968
refl 26938
law 26970
subst 26956 26938 26955 26969 26971
= 26935 208
refl 26934
law 26974
subst 26973 25 42 8297 26975
subst 26937 26955 26938 26972 26976
subst 26937 26938 26933 26954 26977
subst 26936 26934 26933 26978 26975
+ 22247 5
= 26980 1
+ 51 150
= 26982 317
refl 23916
law 26984
subst 26983 25 42 8297 26985
= 26733 26715
spec 13647 17 13648
spec 26987 1 26988
subst 26981 23916 26933 26986 26989
= 26925 13
refl 184
law 26992
subst 26991 183 23907 24328 26993
subst 26932 23915 26933 26990 26994
subst 26932 26933 26934 26979 26995
subst 26926 25 5 26931 26996
mp 185 26924 26997
intro 26998
mp 7122 2755 26999
intro 27000
gen 27001
mp 122 2755 27002
intro 27003
dne 27004
intro 27005
gen 27006
gen 27007
mp 191 26923 27008
intro 27009
spec 145 1 2755
+ 128 5
= 27012 18
= 8772 128
= 8640 127
imp 27014 27015
= 19109 8
= 19108 5
imp 27017 27018
all 27019
spec 40 128 2755
spec 27020 17 27021
spec 27016 5 27022
+ 8640 17
= 27024 1
+ 1 8259
+ 148 5
= 1 27027
= 27027 1
+ 8559 5
= 27030 1
+ 5 8294
spec 32 127 21775
+ 17 8640
= 27034 25
refl 21757
law 27036
subst 27035 128 8294 26551 27037
+ 8559 1
+ 17 143
= 27039 27040
spec 21440 127 21441
spec 27041 1 27042
subst 27031 21757 27032 27038 27043
subst 27031 27032 27026 27033 27044
= 27027 13
refl 174
law 27047
subst 27046 150 8259 8584 27048
subst 27029 26949 27026 27045 27049
subst 27028 174 27026 27050 27048
+ 8294 5
+ 26474 17
= 27053 1
+ 1 150
+ 5 148
= 27056 8
refl 27055
law 27058
subst 27057 150 8259 8584 27059
+ 26474 1
= 27061 21922
spec 22 127 21481
spec 27062 5 27063
subst 27054 27055 27026 27060 27064
= 27024 42
refl 27012
law 27067
subst 27066 128 8294 26551 27068
subst 27025 27052 27026 27065 27069
subst 27025 27026 174 27051 27070
subst 27025 174 18 2755 27071
mp 27013 27023 27072
mp 129 27011 27073
intro 27074
mp 147 2755 27075
intro 27076
gen 27077
mp 177 2755 27078
intro 27079
dne 27080
intro 27081
gen 27082
gen 27083
gen 27084
mp 182 27010 27085
intro 27086
+ 3382 1
= 27088 161
imp 27089 89
all 27090
imp 27091 89
+ 15031 1
= 27093 3382
imp 27094 89
all 27095
imp 27096 89
+ 5618 2334
+ 3382 27098
= 27099 161
spec 27095 27098 2755
+ 2564 64
+ 15031 27102
= 27103 4495
= 1 21338
refl 561
law 27106
subst 27105 561 142 2755 27107
subst 4936 142 561 27108 7233
* 21338 5
+ 2564 27110
+ 15031 27111
* 21338 1
= 27112 27113
= 1 8640
refl 128
law 27116
subst 27115 128 17 2755 27117
subst 2213 17 128 27118 3360
= 27112 1
+ 5618 5576
+ 5888 27121
+ 64 27122
* 561 128
* 21338 8640
= 1 27125
= 27125 1
+ 5 450
* 27128 8294
+ 17 598
* 27130 26474
= 27131 1
+ 64 5618
+ 5888 5576
+ 27133 27134
+ 4481 2564
+ 8013 5586
+ 27136 27137
= 27138 1
+ 5618 27134
+ 64 27140
+ 2564 27137
+ 4481 27142
= 27143 15280
+ 2564 21412
+ 8013 23380
= 27145 27146
spec 24372 5888 24373
spec 27147 5576 27148
refl 27141
law 27150
subst 27144 27140 27122 27149 27151
+ 27136 1
= 27153 26573
spec 16167 5618 16168
spec 27154 27134 27155
subst 27139 27141 27123 27152 27156
* 5 8294
* 450 8294
+ 27158 27159
* 17 26474
* 598 26474
+ 27161 27162
= 27163 1
+ 27133 27159
+ 27136 27162
= 27166 27153
= 27162 1
+ 2301 3382
+ 5734 15031
= 27170 1
+ 5888 3382
+ 8013 15031
= 27173 21412
refl 27172
law 27175
subst 27174 3382 5576 15034 27176
+ 1 15031
= 27170 27178
refl 27169
law 27180
subst 27179 2301 5888 15078 27181
subst 27171 27172 27134 27177 27182
* 598 8
+ 5734 3824
= 27184 27185
spec 9048 1 9049
spec 27186 127 27187
subst 27168 27169 27134 27183 27188
refl 27165
law 27190
subst 27167 27159 27134 27189 27191
+ 1 27162
= 27163 27193
= 27161 1
+ 59 5618
+ 69 2564
= 27197 24200
refl 27196
law 27199
subst 27198 59 64 15292 27200
spec 72 127 15695
subst 27195 27196 27133 27201 27202
refl 27160
law 27204
subst 27194 27158 27133 27203 27205
subst 27164 27165 27135 27192 27206
* 27130 1
+ 70 3824
= 27208 27209
spec 15325 450 15326
spec 27210 8294 27211
subst 27132 27160 27135 27207 27212
subst 27132 27135 27123 27157 27213
* 27128 128
* 27130 8640
= 27216 27208
refl 27215
law 27218
subst 27217 128 8294 26551 27219
* 1 8640
= 27125 27221
spec 8366 5 8367
refl 27124
law 27224
subst 27222 561 27128 27223 27225
subst 27127 27215 27129 27220 27226
subst 27127 27129 27123 27214 27227
subst 27126 27124 27123 27228 27225
+ 5888 5618
+ 64 27230
+ 5576 27231
+ 8013 2564
+ 4481 27233
+ 5586 27234
= 27235 1
+ 5576 27230
+ 64 27237
+ 5586 27233
+ 4481 27239
= 27240 15280
= 27239 1
+ 5576 5618
+ 5888 27243
+ 5586 2564
+ 8013 27245
= 27246 21412
+ 5586 1
+ 1 5586
= 27248 27249
spec 15 5576 2755
spec 27250 5618 27251
refl 27244
law 27253
subst 27247 27243 27121 27252 27254
+ 5586 21412
+ 8013 27248
= 27256 27257
+ 5686 8
+ 5686 1
+ 5 27260
= 27259 27261
all 27262
spec 34 5576 2755
spec 27263 5888 27264
spec 27258 5618 27265
subst 27242 27244 27122 27255 27266
refl 27238
law 27268
subst 27241 27237 27122 27267 27269
+ 5586 15280
+ 4481 27248
= 27271 27272
spec 27263 64 27264
spec 27273 27230 27274
subst 27236 27238 27123 27270 27275
* 561 1
+ 5618 27277
+ 5576 27278
+ 5586 27111
= 27280 27248
= 27111 1
+ 64 5888
+ 5618 27283
+ 4481 8013
+ 2564 27285
= 27286 1
+ 5618 5888
+ 64 27288
+ 2564 8013
+ 4481 27290
= 27291 15280
spec 24201 5888 24202
refl 27289
law 27294
subst 27292 27288 27230 27293 27295
spec 26574 5888 26575
subst 27287 27289 27231 27296 27297
= 27111 23380
= 27110 1
* 27128 1
* 27130 5
= 27302 1
+ 59 2301
+ 69 5734
= 27305 1
+ 64 2301
+ 4481 5734
= 27308 15280
refl 27307
law 27310
subst 27309 2301 5888 15078 27311
= 27305 9017
refl 27304
law 27314
subst 27313 59 64 15292 27315
subst 27306 27307 27283 27312 27316
spec 27210 1 27211
subst 27303 27304 27283 27317 27318
= 27110 64
refl 27277
law 27321
subst 27320 561 27128 27223 27322
subst 27300 27301 27283 27319 27323
refl 27278
law 27325
subst 27299 27277 27283 27324 27326
subst 27282 27284 27231 27298 27327
refl 27279
law 27329
subst 27281 27278 27231 27328 27330
+ 1 27111
= 27112 27332
+ 3382 27278
refl 27334
law 27335
subst 27333 3382 5576 15034 27336
subst 27120 27279 27232 27331 27337
subst 27120 27232 27123 27276 27338
subst 27120 27123 27124 27229 27339
subst 27114 128 17 27119 27340
subst 27104 561 142 27109 27341
mp 27100 27101 27342
intro 27343
mp 27097 2755 27344
intro 27345
gen 27346
mp 131 2755 27347
intro 27348
dne 27349
mp 27092 2755 27350
intro 27351
gen 27352
mp 146 2755 27353
intro 27354
dne 27355
intro 27356
intro 27357
gen 27358
gen 27359
gen 27360
gen 27361
mp 173 27087 27362
intro 27363
+ 1048 1
= 27365 148
imp 27366 89
all 27367
imp 27368 89
+ 10243 1
= 27370 1048
imp 27371 89
all 27372
imp 27373 89
+ 1048 8
= 27375 148
spec 27372 8 2755
+ 10243 18
= 27378 8294
+ 21338 1
= 27378 27380
= 27378 1
+ 127 450
+ 5 27383
+ 1 27384
+ 561 128
+ 21338 8640
= 1 27387
= 27387 1
+ 27128 8294
+ 27130 26474
= 27391 1
+ 1 27383
+ 5 27393
spec 32 27383 21775
+ 450 8294
+ 5 27396
+ 598 26474
+ 17 27398
= 27399 25
= 27398 1
+ 1 1048
+ 5 10243
= 27403 8
spec 8366 127 8367
refl 27402
law 27406
subst 27404 1048 27383 27405 27407
spec 13612 1 13613
spec 8250 127 27409
subst 27401 27402 27393 27408 27410
refl 27397
law 27412
subst 27400 27396 27393 27411 27413
+ 27130 1
+ 17 1119
= 27415 27416
spec 21440 450 21441
spec 27417 8294 27418
subst 27392 27397 27394 27414 27419
subst 27392 27394 27385 27395 27420
+ 27128 128
+ 27130 8640
= 27423 27415
refl 27422
law 27425
subst 27424 128 8294 26551 27426
+ 1 8640
= 27387 27428
refl 27386
law 27430
subst 27429 561 27128 27223 27431
subst 27389 27422 27390 27427 27432
subst 27389 27390 27385 27421 27433
subst 27388 27386 27385 27434 27431
+ 27383 13
+ 142 598
+ 27437 8712
= 27438 1
+ 1 27128
+ 127 27440
+ 5 27130
+ 142 27442
= 27443 1
+ 127 27128
+ 1 27445
+ 142 27130
+ 5 27447
= 27448 8
+ 142 25
= 27450 27040
spec 21914 5 21915
spec 27451 450 27452
refl 27446
law 27454
subst 27449 27445 27384 27453 27455
spec 21923 27128 21924
subst 27444 27446 27385 27456 27457
+ 450 13
+ 127 27459
+ 598 8712
+ 142 27461
= 27462 143
= 27461 1
+ 1 561
+ 5 21338
= 27466 8
refl 27465
law 27468
subst 27467 561 27128 27223 27469
spec 8250 5 27409
subst 27464 27465 27440 27470 27471
refl 27460
law 27473
subst 27463 27459 27440 27472 27474
+ 27437 1
+ 142 1119
= 27476 27477
= 8783 21911
all 27479
spec 23 127 2755
spec 27480 450 27481
spec 27478 13 27482
subst 27439 27460 27441 27475 27483
subst 27439 27441 27385 27458 27484
+ 27383 8
+ 27437 18
= 27487 27476
refl 27486
law 27489
subst 27488 8 13 8734 27490
+ 1 18
= 27378 27492
refl 27375
law 27494
subst 27493 1048 27383 27405 27495
subst 27382 27486 27436 27491 27496
subst 27382 27436 27385 27485 27497
subst 27382 27385 27386 27435 27498
subst 27381 128 17 27119 27499
subst 27379 561 142 27109 27500
mp 27376 27377 27501
intro 27502
mp 27374 2755 27503
intro 27504
gen 27505
mp 131 2755 27506
intro 27507
dne 27508
mp 27369 2755 27509
intro 27510
gen 27511
mp 146 2755 27512
intro 27513
dne 27514
intro 27515
intro 27516
gen 27517
gen 27518
gen 27519
gen 27520
mp 160 27364 27521
intro 27522
= 14066 17
spec 7107 8 2755
+ 450 18
= 27526 1
= 27526 13
= 1 19108
subst 27529 8640 127 2755 19229
subst 4727 127 8640 27530 10143
+ 1 26474
+ 19108 5
= 1 27533
= 27533 1
+ 19390 5
= 27536 1
+ 5 7219
spec 32 142 21775
+ 17 561
= 27540 25
spec 8005 1 8006
refl 21922
law 27543
subst 27541 143 7219 27542 27544
+ 19390 1
+ 17 2949
= 27546 27547
spec 21440 142 21441
spec 27548 1 27549
subst 27537 21922 27538 27545 27550
subst 27537 27538 27532 27539 27551
= 27533 13
spec 8005 5 8006
refl 8772
law 27555
subst 27553 8640 26474 27554 27556
subst 27535 27061 27532 27552 27557
subst 27534 8772 27532 27558 27556
+ 142 13
+ 450 8712
= 27561 1
+ 5 19108
= 27563 8
refl 27428
law 27565
subst 27564 8640 26474 27554 27566
spec 8251 1 8252
spec 21913 5 27568
subst 27562 27428 27532 27567 27569
= 27526 2949
refl 14066
law 27572
subst 27571 8 13 8734 27573
subst 27527 27560 27532 27570 27574
subst 27527 27532 8772 27559 27575
subst 27528 8640 127 27531 27576
subst 27527 128 17 27119 27577
mp 27524 27525 27578
intro 27579
mp 7109 2755 27580
intro 27581
gen 27582
mp 131 2755 27583
intro 27584
dne 27585
mp 3638 2755 27586
intro 27587
gen 27588
mp 131 2755 27589
intro 27590
dne 27591
intro 27592
intro 27593
gen 27594
gen 27595
gen 27596
mp 141 27523 27597
intro 27598
spec 121 0 2755
= 11714 1
subst 27601 5 1 2755 7807
mp 4654 27600 27602
intro 27603
intro 27604
gen 27605
gen 27606
mp 126 27599 27607
intro 27608
= 23951 208
spec 115 51 2755
= 1 6
subst 27612 208 317 23967 26858
subst 23955 317 208 27613 23953
mp 27610 27611 27614
intro 27615
gen 27616
mp 118 27609 27617
intro 27618
spec 110 1 2755
mp 3 27620 6803
intro 27621
gen 27622
mp 113 27619 27623
intro 27624
= 4645 1
spec 105 0 2755
mp 27626 27627 4660
intro 27628
gen 27629
mp 108 27625 27630
intro 27631
* 1 0
= 27633 0
spec 100 0 2755
mul0 1
law 27636
mp 27634 27635 27637
intro 27638
gen 27639
mp 103 27632 27640
intro 27641
spec 95 1 2755
mp 56 27643 15710
intro 27644
gen 27645
mp 98 27642 27646
intro 27647
spec 90 51 2755
mp 53 27649 11940
intro 27650
gen 27651
mp 93 27648 27652
intro 27653
* 69 208
* 17 236
= 27655 27656
imp 84 27657
all 27658
* 5 27633
= 1015 27660
ind 84
* 69 0
= 27663 1
= 5192 70
= 1 7364
refl 27633
law 27667
subst 27666 27633 0 27637 27668
refl 7364
law 27670
subst 27665 0 27633 27669 27671
= 1 5192
mul0 5
law 27674
subst 27673 7364 0 27675 27671
subst 5171 7364 27660 27672 27676
mul0 59
law 27678
subst 27664 0 27660 27677 27679
mp 27661 27662 27680
* 434 6
= 27682 1
+ 82 69
* 434 5
+ 27685 434
= 27686 1
+ 83 69
+ 24613 434
= 27689 1
+ 59 5
* 17 27691
+ 69 17
* 127 27693
= 27694 339
= 1 26448
mulS 5 1
law 27697
refl 236
law 27699
subst 27696 236 27691 27698 27700
refl 27692
law 27702
subst 27695 27691 236 27701 27703
= 1 27694
* 127 2198
+ 24613 339
= 27706 27707
spec 22304 59 22305
spec 27708 5 27709
subst 27705 27692 27688 27710 27703
subst 27690 27692 27656 27704 27711
= 27686 23719
refl 27684
law 27714
subst 27713 82 83 2755 27715
subst 27687 27688 27656 27712 27716
mulS 69 1
law 27718
subst 27683 27684 27656 27717 27719
intro 27720
gen 27721
mp 27659 27681 27722
gen 27723
gen 27724
mp 87 27654 27725
intro 27726
* 8744 5
= 27728 1
* 1 18
* 5 8744
= 27731 1
+ 5511 64
+ 5618 4481
= 27734 1
+ 70 64
+ 163 4481
= 27737 5135
spec 66 1 2755
spec 65 5 27739
refl 27736
law 27741
subst 27738 64 59 27740 27742
= 27734 26527
spec 65 17 27739
refl 27733
law 27746
subst 27744 5511 70 27745 27747
subst 27735 27736 77 27743 27748
* 5 128
+ 5618 59
= 27750 27751
spec 73 17 21578
spec 27752 5 27753
subst 27732 27733 77 27749 27754
* 8744 1
* 1 8744
= 27756 27757
spec 66 18 2755
spec 27758 1 27759
subst 27729 27730 77 27755 27760
gen 27761
gen 27762
gen 27763
mp 81 27727 27764
intro 27765
* 17 26652
+ 69 235
= 27767 27768
imp 72 27769
all 27770
* 5 4645
+ 59 7364
= 27772 27773
ind 72
* 17 4653
= 27776 1
= 69 1
+ 59 0
+ 69 0
= 27780 2198
refl 27779
law 27782
subst 27781 0 7364 27676 27783
= 1 27780
add0 59
law 27786
subst 27785 27779 59 27787 27783
subst 27778 27779 27773 27784 27788
= 27776 70
refl 27772
law 27791
subst 27790 4645 1 4660 27792
subst 27777 59 27773 27789 27793
mp 27774 27775 27794
* 127 26667
= 27796 1
* 17 9
* 127 26665
= 27799 1
+ 68 17
* 127 18
+ 27802 127
= 27803 1
+ 71 17
+ 434 163
+ 27806 127
= 27807 1
+ 70 17
+ 69 27809
+ 163 127
+ 434 27811
= 27812 2397
mulS 17 1
law 27814
subst 26369 235 27809 27815 26371
refl 27810
law 27817
subst 27813 27809 235 27816 27818
+ 27806 1
+ 434 5135
= 27820 27821
+ 6856 1
+ 2428 8
= 27823 27824
all 27825
spec 23 69 2755
spec 27826 70 27827
spec 27822 17 27828
subst 27808 27810 27768 27819 27829
= 27803 8294
refl 27801
law 27832
subst 27831 68 71 2755 27833
subst 27804 27805 27768 27830 27834
mulS 17 8
law 27836
subst 27800 27801 27768 27835 27837
= 27796 339
refl 27767
law 27840
subst 27839 26652 9 26670 27841
subst 27797 27798 27768 27838 27842
intro 27843
gen 27844
mp 27771 27795 27845
gen 27846
gen 27847
mp 75 27766 27848
intro 27849
= 236 25465
imp 65 27851
all 27852
= 27633 48
ind 65
= 7364 1
subst 5120 48 0 5118 5122
subst 27856 0 48 27857 27637
mp 27854 27855 27858
= 26448 1
= 27693 1
+ 64 5
= 1 18586
spec 62 1 2755
spec 61 5 27864
refl 25465
law 27866
subst 27863 25465 27862 27865 27867
= 27693 42
refl 27691
law 27870
subst 27869 59 64 2755 27871
subst 27861 27862 25465 27868 27872
subst 27860 27691 25465 27873 27698
intro 27874
gen 27875
mp 27853 27859 27876
gen 27877
mp 67 27850 27878
intro 27879
* 6 208
+ 236 208
= 27881 27882
imp 61 27883
all 27884
+ 27633 0
= 25583 27886
ind 61
= 25587 1
+ 7364 0
= 1 27890
add0 27633
law 27892
refl 27886
law 27894
subst 27891 27886 27633 27893 27895
subst 5171 27633 27886 27896 27669
subst 27889 0 27886 27897 25591
mp 27887 27888 27898
* 183 6
= 27900 1
+ 282 183
= 27902 1
+ 60 6
+ 69 5
+ 27905 183
= 27906 1
+ 60 5
s 27908
+ 27905 17
s 27910
= 27911 1
+ 27691 1
s 27913
+ 27693 5
s 27915
= 27916 1
+ 27691 208
+ 27693 6
= 27919 26882
refl 27918
law 27921
subst 27920 27691 236 27701 27922
= 1 27919
addS 27691 1
law 27925
subst 27924 27918 27914 27926 27922
subst 27917 27918 27882 27923 27927
= 27911 208
+ 27905 1
+ 2198 5
= 27930 27931
+ 531 1
+ 2397 5
= 27933 27934
all 27935
spec 29 59 2755
spec 27936 1 27937
spec 27932 5 27938
refl 27909
law 27940
subst 27929 27908 27913 27939 27941
subst 27912 27914 27882 27928 27942
addS 60 5
law 27944
subst 27907 27909 27882 27943 27945
= 27902 26886
subst 27947 58 60 2755 25707
subst 27903 27904 27882 27946 27948
mulS 6 1
law 27950
subst 27901 25705 27882 27949 27951
intro 27952
gen 27953
mp 27885 27899 27954
gen 27955
mp 63 27880 27956
intro 27957
* 51 208
= 27959 208
imp 56 27960
all 27961
* 51 0
= 27963 0
ind 56
mul0 51
law 27966
mp 27964 27965 27967
* 51 6
= 27969 1
+ 55 51
+ 248 51
= 27972 1
+ 55 0
s 27974
+ 248 0
s 27976
= 27977 1
s 55
= 249 208
refl 27979
law 27981
subst 27980 55 1 2755 27982
= 27977 208
add0 55
law 27985
refl 27975
law 27987
subst 27984 27974 55 27986 27988
subst 27978 27979 208 27983 27989
addS 55 0
law 27991
subst 27973 27975 208 27990 27992
mulS 51 1
law 27994
subst 27970 27971 208 27993 27995
intro 27996
gen 27997
mp 27962 27968 27998
mp 57 27958 27999
intro 28000
= 11937 1
+ 27633 1
+ 7364 5
= 28004 1
= 28004 13
refl 28003
law 28007
subst 28006 27633 0 27637 28008
subst 28005 2 1 6803 28009
mulS 1 0
law 28011
subst 28002 28003 1 28010 28012
gen 28013
mp 54 28001 28014
intro 28015
* 0 208
= 28017 0
imp 49 28018
all 28019
* 0 0
= 28021 0
ind 49
mul0 0
law 28024
mp 28022 28023 28025
* 0 6
= 28027 1
+ 48 0
+ 5119 0
= 28030 1
add0 48
law 28032
subst 28031 48 0 2755 28033
mulS 0 1
law 28035
subst 28028 28029 0 28034 28036
intro 28037
gen 28038
mp 28020 28026 28039
mp 50 28016 28040
intro 28041
= 128 25
imp 28043 10716
= 143 8
imp 28045 6875
all 28046
spec 40 17 2755
spec 28047 5 28048
spec 28044 1 28049
= 150 1
= 8259 1
spec 14 5 23952
subst 28052 13 8 28053 2755
subst 28051 42 8 28054 8297
mp 36 28050 28055
intro 28056
gen 28057
gen 28058
gen 28059
mp 47 28042 28060
intro 28061
+ 17 208
= 28063 26652
imp 28064 37
imp 38 28065
all 28066
= 4653 4645
imp 28068 119
ind 38
subst 27601 4645 1 4660 2755
subst 2444 4653 1 28071 26898
intro 28072
mp 28069 28070 28073
= 26934 9
inj 25 8
law 28076
+ 127 6
= 28078 1
subst 28079 26652 9 26670 2755
= 1 28078
addS 17 1
law 28082
refl 28063
law 28084
subst 28081 28063 26934 28083 28085
subst 26937 28063 9 28080 28086
mp 28075 28077 28087
mp 36 2755 28088
intro 28089
intro 28090
gen 28091
mp 28067 28074 28092
gen 28093
gen 28094
mp 41 28062 28095
intro 28096
+ 127 18
= 28098 1
+ 8744 5
= 28100 1
+ 8712 1
+ 8831 1
= 28103 22166
spec 21440 17 21441
spec 28104 1 28105
= 28100 13
spec 8295 5 8296
refl 19
law 28109
subst 28107 18 8712 28108 28110
subst 28101 28102 31 28106 28111
= 1 28100
+ 8744 1
= 28114 22165
spec 14068 5 14069
spec 28115 1 28116
subst 28113 19 20 28117 28110
subst 28099 19 31 28112 28118
gen 28119
gen 28120
gen 28121
mp 35 28097 28122
intro 28123
+ 17 13
+ 150 17
= 1 28126
spec 14068 1 14069
spec 21439 5 28128
refl 26
law 28130
subst 28127 26 28125 28129 28131
= 28098 128
refl 20
law 28134
subst 28133 8 13 8734 28135
subst 28099 28125 26 28132 28136
subst 28101 20 26 28137 28117
gen 28138
gen 28139
gen 28140
mp 30 28124 28141
intro 28142
+ 18 208
+ 17 26652
= 28144 28145
imp 21 28146
all 28147
+ 8 0
+ 5 4645
= 28149 28150
ind 21
+ 18 0
= 28153 1
= 18 25
= 1 4653
refl 4645
law 28157
subst 28156 4645 1 4660 28158
subst 28155 1 4645 28159 11558
add0 8
law 28161
subst 28154 8 28150 28160 28162
mp 28151 28152 28163
+ 8744 6
= 28165 1
s 19
s 28100
= 28168 1
s 20
s 28098
= 28171 1
+ 17 9
+ 127 26665
= 28174 128
refl 28173
law 28176
subst 28175 9 26652 26673 28177
= 1 28174
addS 17 8
law 28180
subst 28179 28173 28170 28181 28177
subst 28172 28173 28145 28178 28182
= 28168 208
refl 28167
law 28185
subst 28184 19 20 2755 28186
subst 28169 28170 28145 28183 28187
addS 18 1
law 28189
subst 28166 28167 28145 28188 28190
intro 28191
gen 28192
mp 28148 28164 28193
gen 28194
gen 28195
mp 24 28143 28196
intro 28197
= 26652 23898
imp 14 28199
all 28200
= 4645 2
ind 14
= 1 8773
refl 2
law 28205
subst 28204 2 1 6803 28206
subst 4654 1 2 28207 4660
mp 28202 28203 28208
s 13
= 1 23901
spec 11 1 2755
spec 10 5 28212
subst 28211 23898 28210 28213 23969
= 26665 208
refl 9
law 28216
subst 28215 8 13 2755 28217
subst 26666 28210 23898 28214 28218
subst 26894 9 23898 28219 26670
intro 28220
gen 28221
mp 28201 28209 28222
gen 28223
mp 16 28198 28224
intro 28225
+ 6 208
s 26652
= 28227 28228
imp 10 28229
all 28230
+ 208 0
= 28232 23956
ind 10
+ 6 0
= 28235 1
subst 26836 1 4645 28159 26858
add0 208
law 28238
subst 28236 208 23956 28237 28239
mp 28233 28234 28240
+ 183 6
= 28242 1
s 7
s 23904
= 28245 1
s 9
s 26665
= 28248 208
refl 28247
law 28250
subst 28249 9 26652 26673 28251
= 28245 208
refl 28244
law 28254
subst 28253 7 9 2755 28255
subst 28246 28247 28228 28252 28256
addS 6 1
law 28258
subst 28243 28244 28228 28257 28259
intro 28260
gen 28261
mp 28231 28241 28262
gen 28263
mp 12 28226 28264
intro 28265
+ 0 208
= 28267 208
imp 3 28268
all 28269
+ 0 0
= 28271 0
ind 3
mp 28272 28273 11619
+ 0 6
= 28275 1
s 2
s 8773
= 28278 208
refl 28277
law 28280
subst 28279 2 1 2755 28281
addS 0 1
law 28283
subst 28276 28277 208 28282 28284
intro 28285
gen 28286
mp 28270 28274 28287
mp 4 28266 28288"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 12
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 11 result15
    (link Peanis.Theory.pa target part15.rest 12 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 + n6) = n1) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) = n1) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))))))))) :=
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
