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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
s 5
+ 26 3
= 27 12
imp 28 7
all 29
imp 30 7
imp 16 17
imp 31 32
all 33
imp 34 7
imp 10 35
imp 36 7
imp 25 37
imp 37 25
imp 39 7
imp 38 40
imp 41 7
all 42"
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
s 51
+ 175 1
= 176 5
imp 177 89
all 178
imp 179 89
= 59 17
imp 181 89
all 182
imp 183 89
= 1 51
imp 185 89
= 1 5
imp 186 187
imp 184 188
all 189
imp 190 89
imp 180 191
imp 192 89
imp 193 89
imp 187 89
imp 195 89
imp 186 196
imp 197 89
imp 198 89
imp 184 199
imp 200 89
imp 201 89
all 202
imp 203 89
imp 194 204
imp 180 205
all 206
= 48 5
imp 208 89
all 209
imp 210 89
imp 211 162
all 212
= 70 5
imp 214 89
all 215
imp 216 89
= 5 0
imp 218 89
imp 163 219
imp 217 220
all 221
all 222
+ 51 1
= 224 5
imp 225 89
all 226
imp 227 89
= 25 69
imp 229 89
all 230
imp 231 89
imp 228 232
all 233
all 234
imp 163 108
imp 217 236
all 237
all 238
= 7 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 180 244
imp 245 89
imp 246 89
imp 184 247
imp 248 89
imp 249 89
all 250
imp 251 89
imp 194 252
imp 180 253
all 254
imp 184 185
imp 243 256
all 257
imp 258 89
imp 180 259
imp 260 89
imp 261 193
imp 193 261
hyp
mp 180 264 264
intro 265
intro 266
mp 192 264 267
intro 268
dne 269
mp 180 264 270
spec 160 1 264
spec 159 5 272
mp 243 273 264
= 59 112
imp 275 89
all 276
imp 277 89
= 1 17
imp 186 279
imp 278 280
= 176 17
imp 282 89
all 283
imp 284 89
all 281
imp 286 89
imp 285 287
mp 286 264 264
intro 289
intro 290
mp 288 264 291
intro 292
dne 293
spec 281 1 294
mp 184 295 264
mp 186 296 264
mp 187 274 297
intro 298
dne 299
intro 300
intro 301
gen 302
mp 258 271 303
intro 304
intro 305
mp 263 264 306
spec 254 1 264
mp 180 308 264
mp 194 309 264
= 51 1
imp 311 89
imp 180 312
spec 160 51 264
spec 313 1 314
mp 180 315 264
refl 1
law 317
subst 187 1 51 264 318
mp 311 316 319
intro 320
= 7 112
imp 322 89
all 323
imp 324 89
imp 278 185
imp 325 326
spec 327 1 264
mp 243 328 264
mp 184 329 264
mp 185 321 330
intro 331
mp 243 264 264
intro 333
intro 334
mp 245 264 335
intro 336
dne 337
mp 243 332 338
intro 339
mp 245 264 267
intro 341
dne 342
mp 180 340 343
intro 344
mp 246 264 264
intro 346
intro 347
mp 248 264 348
intro 349
dne 350
mp 246 345 351
intro 352
mp 184 264 264
intro 354
intro 355
mp 248 264 356
intro 357
dne 358
mp 184 353 359
intro 360
mp 249 361 264
mp 89 264 362
intro 363
gen 364
mp 251 310 365
intro 366
dne 367
intro 368
dne 369
intro 370
mp 258 264 264
intro 372
intro 373
mp 260 264 374
intro 375
dne 376
mp 258 371 377
intro 378
mp 260 264 267
intro 380
dne 381
mp 180 379 382
intro 383
mp 261 384 264
intro 385
mp 262 307 386
intro 387
gen 388
intro 389
spec 206 1 264
mp 180 391 264
mp 194 392 264
imp 325 89
imp 180 394
imp 395 89
imp 396 89
imp 278 397
imp 398 89
imp 399 89
all 400
imp 401 89
spec 400 1 264
imp 312 180
imp 228 404
spec 173 51 264
spec 405 1 406
= 0 1
imp 408 89
imp 409 228
imp 97 410
spec 173 0 264
spec 411 1 412
spec 97 1 264
mp 97 413 414
spec 222 1 264
spec 221 5 416
mp 184 417 264
= 0 5
= 224 17
imp 420 89
all 421
imp 422 89
imp 228 409
spec 160 0 264
spec 424 5 425
= 224 175
imp 427 89
all 428
imp 429 89
imp 180 228
imp 430 431
imp 108 228
imp 423 433
all 434
spec 125 51 264
spec 435 175 436
spec 432 5 437
spec 102 51 264
mp 430 438 439
mp 285 440 264
mp 423 426 441
refl 5
law 443
subst 279 5 0 264 444
mp 419 442 445
intro 446
mp 219 418 447
refl 0
law 449
subst 162 0 1 264 450
mp 162 448 451
intro 452
mp 409 415 453
mp 228 407 454
refl 51
law 456
subst 185 51 1 264 457
mp 185 264 458
intro 459
mp 312 455 460
mp 180 264 461
= 8 17
imp 463 89
all 464
imp 465 89
spec 173 1 264
spec 172 5 467
spec 238 1 264
spec 237 5 469
mp 184 470 264
mp 219 471 447
mp 466 468 472
mp 195 473 264
mp 243 462 474
intro 475
mp 246 354 476
intro 477
mp 249 403 478
intro 479
intro 480
mp 195 264 264
intro 482
intro 483
mp 197 264 484
intro 485
dne 486
mp 195 481 487
intro 488
mp 186 264 264
intro 490
intro 491
mp 197 264 492
intro 493
dne 494
mp 186 489 495
intro 496
mp 198 264 264
intro 498
intro 499
mp 200 264 500
intro 501
dne 502
mp 198 497 503
intro 504
mp 200 264 356
intro 506
dne 507
mp 184 505 508
intro 509
mp 201 510 264
mp 402 264 511
intro 512
gen 513
mp 203 393 514
intro 515
dne 516
intro 517
intro 518
gen 519
mp 255 390 520
intro 521
+ 135 1
= 523 17
imp 524 89
all 525
imp 526 89
= 113 135
imp 528 89
all 529
imp 530 89
= 128 133
imp 532 89
all 533
imp 534 89
= 134 5
imp 536 89
all 537
imp 538 89
= 128 5
imp 540 89
all 541
imp 542 89
imp 539 543
imp 535 544
v n5
+ 546 1
= 547 17
imp 548 89
all 549
imp 550 89
= 547 5
imp 552 89
all 553
imp 554 89
imp 108 555
imp 551 556
all 557
spec 125 17 264
spec 558 70 559
spec 545 5 560
* 127 5
= 128 562
imp 563 89
all 564
imp 565 89
imp 228 566
spec 234 17 264
spec 567 1 568
mp 162 264 451
intro 570
mp 409 415 571
mp 228 569 572
mp 531 561 573
= 135 1
imp 575 539
spec 110 70 264
spec 576 5 577
mp 214 578 264
mp 527 574 579
intro 580
= 17 1
* 17 0
mul0 17
law 584
* 112 1
= 135 586
refl 70
law 588
subst 587 1 0 264 589
subst 575 583 0 585 590
= 1 135
subst 592 70 5 264 589
subst 582 70 0 591 593
mp 218 264 594
intro 595
mp 163 581 596
mp 117 264 597
intro 598
gen 599
mp 216 264 600
intro 601
dne 602
intro 603
intro 604
gen 605
gen 606
mp 239 522 607
intro 608
* 17 51
+ 610 1
= 611 69
imp 612 89
all 613
imp 614 89
= 25 610
imp 616 89
all 617
imp 618 89
* 112 51
= 113 620
imp 621 89
all 622
imp 623 89
+ 620 1
= 625 5
imp 626 89
all 627
imp 628 89
imp 629 121
imp 624 630
= 128 17
imp 632 89
all 633
imp 634 89
imp 108 543
imp 635 636
all 637
* 5 51
spec 125 5 264
spec 638 639 640
spec 631 59 641
= 5 639
imp 582 121
spec 110 5 264
spec 644 639 645
= 1 610
spec 53 5 264
refl 639
law 649
subst 647 639 5 648 650
mp 643 646 651
mp 619 642 652
= 25 17
imp 654 89
all 655
imp 656 89
= 113 112
imp 658 89
all 659
imp 660 89
= 625 135
imp 662 89
all 663
imp 664 89
imp 228 665
imp 661 666
= 128 127
imp 668 89
all 669
imp 670 89
= 134 562
imp 672 89
all 673
imp 674 89
imp 108 675
imp 671 676
all 677
= 547 112
imp 679 89
all 680
imp 681 89
* 546 17
+ 683 1
= 684 135
imp 685 89
all 686
imp 687 89
imp 108 688
imp 682 689
all 690
all 691
spec 144 5 264
spec 692 5 693
spec 678 51 694
spec 667 1 695
spec 92 5 264
mp 657 696 697
mp 228 698 264
mp 615 653 699
intro 700
gen 701
gen 702
mp 235 609 703
intro 704
spec 212 1 264
subst 184 5 0 264 264
mp 211 706 707
mp 162 264 708
intro 709
intro 710
intro 711
gen 712
gen 713
mp 223 705 714
intro 715
spec 49 1 264
* 0 5
= 1 718
refl 48
law 720
subst 719 48 5 264 721
subst 582 48 0 717 722
mp 218 264 723
intro 724
gen 725
mp 210 264 726
intro 727
dne 728
intro 729
gen 730
mp 213 716 731
intro 732
imp 279 89
imp 734 89
imp 186 735
imp 736 89
imp 737 89
imp 278 738
imp 739 89
imp 740 89
all 741
imp 742 89
spec 741 1 264
mp 195 490 264
intro 745
mp 198 354 746
intro 747
mp 201 744 748
intro 749
mp 743 264 750
intro 751
dne 752
intro 753
intro 754
gen 755
mp 190 265 756
intro 757
mp 193 264 758
intro 759
dne 760
intro 761
intro 762
gen 763
mp 207 733 764
intro 765
s 112
+ 767 1
= 768 17
imp 769 89
all 770
imp 771 89
spec 169 1 264
mp 163 773 264
s 127
+ 775 1
= 776 112
imp 777 89
all 778
imp 779 89
spec 778 1 264
+ 775 5
= 782 1
+ 112 5
= 1 112
+ 127 17
= 1 786
refl 784
law 788
subst 787 784 17 264 789
refl 17
law 791
subst 785 17 784 790 792
= 782 128
subst 279 5 164 264 444
+ 1 112
+ 51 796
+ 112 164
+ 127 6
= 1 799
= 799 1
+ 112 224
+ 51 5
+ 127 803
= 804 1
+ 51 113
+ 127 5
+ 51 807
= 808 224
+ 1 127
= 128 810
spec 15 112 264
spec 811 1 812
refl 806
law 814
subst 809 113 796 813 815
+ 127 224
+ 51 128
= 817 818
+ 546 8
+ 5 547
= 820 821
all 822
spec 34 112 264
spec 823 51 824
spec 819 1 825
subst 805 806 797 816 826
= 799 128
= 6 1
+ 1 51
spec 15 1 264
spec 14 51 831
+ 5 51
= 1 833
= 833 1
+ 1 0
s 836
+ 5 0
s 838
= 839 164
add0 1
law 841
refl 837
law 843
subst 840 836 1 842 844
addS 1 0
law 846
subst 835 837 164 845 847
refl 830
law 849
subst 834 830 164 848 850
subst 829 830 224 832 851
refl 798
law 853
subst 828 164 224 852 854
subst 801 802 797 827 855
subst 800 798 797 856 854
+ 51 112
+ 858 1
+ 51 127
+ 860 5
= 861 1
+ 860 1
= 863 818
+ 803 1
+ 51 8
= 865 866
all 867
spec 23 51 264
spec 868 112 869
spec 864 1 870
subst 862 806 797 816 871
= 782 13
= 775 1
+ 112 51
spec 811 51 812
+ 127 51
= 1 877
= 877 1
+ 112 0
s 880
+ 127 0
s 882
= 883 164
add0 112
law 885
refl 881
law 887
subst 884 880 112 886 888
addS 112 0
law 890
subst 879 881 767 889 891
refl 875
law 893
subst 878 875 767 892 894
subst 874 875 858 876 895
refl 768
law 897
subst 873 767 858 896 898
subst 783 859 797 872 899
subst 783 797 798 857 900
subst 794 164 5 795 901
subst 783 784 17 793 902
mp 769 781 903
intro 904
mp 780 264 905
intro 906
gen 907
mp 167 774 908
intro 909
dne 910
mp 772 264 911
intro 912
= 112 1
= 112 113
subst 187 1 0 264 318
= 1 880
+ 17 0
add0 17
law 919
refl 918
law 921
subst 917 918 17 920 922
subst 915 0 1 916 923
subst 914 25 5 264 924
mp 37 264 925
intro 926
dne 927
mp 772 264 928
intro 929
mp 163 913 930
intro 931
dne 932
mp 772 264 933
intro 934
gen 935
mp 107 264 936
intro 937
dne 938
intro 939
intro 940
gen 941
gen 942
mp 174 766 943
intro 944
= 164 0
imp 946 89
= 6 164
imp 948 89
all 949
imp 950 89
imp 947 951
imp 169 952
all 953
= 0 0
imp 955 89
= 0 164
imp 957 89
all 958
imp 959 89
imp 956 960
ind 169
mp 955 264 450
intro 963
dne 964
intro 965
mp 961 962 966
= 164 164
spec 949 1 264
refl 164
law 970
mp 968 969 971
intro 972
intro 973
intro 974
gen 975
mp 954 967 976
mp 170 945 977
intro 978
= 153 17
imp 980 89
all 981
imp 982 89
spec 150 5 264
= 768 5
imp 985 89
all 986
imp 987 89
imp 108 988
imp 772 989
= 776 17
imp 991 89
all 992
imp 993 89
= 776 5
imp 995 89
all 996
imp 997 89
imp 108 998
imp 994 999
all 1000
spec 125 6 264
spec 1001 1 1002
spec 990 5 1003
mp 157 1004 264
spec 110 1 264
spec 109 5 1006
subst 279 5 1 264 444
mp 187 1007 1008
mp 466 1005 1009
mp 983 984 1010
intro 1011
intro 1012
gen 1013
gen 1014
mp 161 979 1015
intro 1016
nz 1
law 1018
+ 5 164
= 1020 838
+ 1 6
= 1022 836
= 6 0
imp 1023 1024
+ 1 152
= 1026 13
= 152 5
imp 1027 1028
all 1029
spec 46 164 264
spec 1030 0 1031
spec 1025 5 1032
+ 17 6
= 1034 1
+ 152 5
= 1036 1
= 1 918
add0 5
law 1039
refl 838
law 1041
subst 1038 838 5 1040 1042
subst 1037 5 838 1043 264
+ 51 13
= 1 1036
+ 51 17
+ 1047 5
= 1048 1
+ 51 18
= 1050 224
= 25 42
spec 15 5 264
spec 1052 1 1053
refl 866
law 1055
subst 1051 8 13 1054 1056
+ 1047 1
+ 51 25
= 1058 1059
spec 868 5 869
spec 1060 1 1061
subst 1049 866 1045 1057 1062
= 1036 13
= 152 1
spec 1052 51 1053
+ 17 51
= 1 1067
= 1067 1
s 918
= 1070 164
refl 839
law 1072
subst 1071 838 5 1040 1073
addS 5 0
law 1075
subst 1069 839 6 1074 1076
refl 833
law 1078
subst 1068 833 6 1077 1079
subst 1065 833 803 1066 1080
refl 7
law 1082
subst 1064 6 803 1081 1083
subst 1037 865 1045 1063 1084
subst 1046 7 1045 1085 1083
+ 5 224
+ 17 803
= 1088 1
+ 17 224
= 1090 1059
+ 112 8
+ 5 113
= 1092 1093
all 1094
spec 34 5 264
spec 1095 51 1096
spec 1091 1 1097
subst 1089 866 1045 1057 1098
= 1034 25
refl 1020
law 1101
subst 1100 164 224 852 1102
subst 1035 1087 1045 1099 1103
subst 1035 1045 7 1086 1104
subst 1035 7 838 1044 1105
mp 1021 1033 1106
mp 946 1019 1107
mp 89 264 1108
intro 1109
gen 1110
mp 148 264 1111
intro 1112
dne 1113
intro 1114
gen 1115
mp 151 1017 1116
intro 1117
* 546 112
+ 1119 1
= 1120 133
imp 1121 89
all 1122
imp 1123 89
v n6
* 1125 127
+ 1126 1
= 1127 1119
imp 1128 89
all 1129
imp 1130 89
* 5 112
* 127 1
+ 1132 1133
+ 1119 1134
= 1135 133
spec 1129 1134 264
* 17 127
+ 1138 64
+ 1126 1139
* 1 112
= 1140 1141
+ 546 5
= 1 546
+ 1125 17
= 1 1145
refl 1143
law 1147
subst 1146 1143 127 264 1148
refl 127
law 1150
subst 1144 127 1143 1149 1151
* 1145 5
+ 1138 1153
+ 1126 1154
* 1145 1
= 1155 1156
= 1 807
refl 113
law 1159
subst 1158 113 17 264 1160
subst 785 17 113 1161 792
= 1155 1
* 1 546
* 112 546
+ 1132 1165
+ 1164 1166
+ 64 1167
* 1143 113
* 1145 807
= 1 1170
= 1170 1
+ 5 546
* 1173 796
+ 17 1125
+ 5 127
* 1175 1176
= 1177 1
+ 64 1132
+ 1164 1165
+ 1179 1180
* 5 17
+ 1182 1138
* 5 1125
* 127 1125
+ 1184 1185
+ 1183 1186
= 1187 1
+ 1132 1180
+ 64 1189
+ 1138 1186
+ 1182 1191
+ 1182 1
= 1192 1193
+ 1184 1
+ 1138 1195
+ 1138 1
+ 1184 1197
= 1196 1198
+ 1165 8
+ 1165 1
+ 5 1201
= 1200 1202
all 1203
spec 34 1132 264
spec 1204 1164 1205
spec 1199 1165 1206
refl 1190
law 1208
subst 1194 1189 1167 1207 1209
+ 1183 1
+ 1182 1197
= 1211 1212
* 17 112
+ 1214 5
+ 1215 1
+ 1214 8
= 1216 1217
all 1218
spec 23 64 264
spec 1219 1132 1220
spec 1213 1180 1221
subst 1188 1190 1168 1210 1222
* 5 796
* 546 796
+ 1224 1225
* 17 1176
* 1125 1176
+ 1227 1228
= 1229 1
+ 1179 1225
+ 1183 1228
= 1232 1211
= 1228 1
* 546 1
+ 1235 1119
* 1125 5
+ 1237 1126
= 1238 1
+ 1164 1119
+ 1184 1126
= 1241 1195
* 1125 1
* 1 1125
= 1243 1244
spec 66 546 264
spec 1245 112 1246
refl 1240
law 1248
subst 1242 1119 1165 1247 1249
+ 1 1126
= 1238 1251
spec 1245 1 1246
refl 1236
law 1254
subst 1252 1235 1164 1253 1255
subst 1239 1240 1180 1250 1256
* 1125 8
+ 1237 1243
= 1258 1259
v n7
* 1261 8
* 1261 5
* 1261 1
+ 1263 1264
= 1262 1265
all 1266
spec 74 546 264
spec 1267 1 1268
spec 1260 112 1269
subst 1234 1236 1180 1257 1270
refl 1231
law 1272
subst 1233 1225 1180 1271 1273
+ 1 1228
= 1229 1275
= 1227 1
+ 59 1132
+ 69 1138
+ 1 1138
= 1279 1280
* 1 17
= 70 1282
spec 66 5 264
spec 1283 1 1284
refl 1278
law 1286
subst 1281 59 64 1285 1287
* 112 8
+ 135 586
= 1289 1290
all 1291
spec 74 5 264
spec 1292 1 1293
spec 72 112 1294
subst 1277 1278 1179 1288 1295
refl 1226
law 1297
subst 1276 1224 1179 1296 1298
subst 1230 1231 1181 1274 1299
* 1175 1
+ 70 1243
= 1301 1302
* 784 1
+ 586 59
= 1304 1305
all 1306
spec 80 5 264
spec 1307 546 1308
spec 1303 796 1309
subst 1178 1226 1181 1300 1310
subst 1178 1181 1168 1223 1311
* 1173 113
* 1175 807
= 1314 1301
refl 1313
law 1316
subst 1315 113 796 813 1317
* 1 807
= 1170 1319
+ 1125 1
+ 1 1125
= 1321 1322
spec 15 546 264
spec 1323 5 1324
refl 1169
law 1326
subst 1320 1143 1173 1325 1327
subst 1172 1313 1174 1318 1328
subst 1172 1174 1168 1312 1329
subst 1171 1169 1168 1330 1327
+ 1164 1132
+ 64 1332
+ 1165 1333
+ 1184 1138
+ 1182 1335
+ 1185 1336
= 1337 1
+ 1165 1332
+ 64 1339
+ 1185 1335
+ 1182 1341
= 1342 1193
= 1341 1
+ 1165 1132
+ 1164 1345
+ 1185 1138
+ 1184 1347
= 1348 1195
+ 1185 1
+ 1 1185
= 1350 1351
spec 15 1165 264
spec 1352 1132 1353
refl 1346
law 1355
subst 1349 1345 1166 1354 1356
+ 1185 1195
+ 1184 1350
= 1358 1359
* 546 1261
+ 1361 8
+ 1361 1
+ 5 1363
= 1362 1364
all 1365
spec 34 1165 264
spec 1366 1164 1367
spec 1360 1132 1368
subst 1344 1346 1167 1357 1369
refl 1340
law 1371
subst 1343 1339 1167 1370 1372
+ 1185 1193
+ 1182 1350
= 1374 1375
spec 1366 64 1367
spec 1376 1332 1377
subst 1338 1340 1168 1373 1378
* 1143 1
+ 1132 1380
+ 1165 1381
+ 1185 1154
= 1383 1350
= 1154 1
+ 64 1164
+ 1132 1386
+ 1182 1184
+ 1138 1388
= 1389 1
+ 1132 1164
+ 64 1391
+ 1138 1184
+ 1182 1393
= 1394 1193
= 1197 1280
spec 15 1132 264
spec 1396 1164 1397
refl 1392
law 1399
subst 1395 1391 1332 1398 1400
+ 1138 1193
= 1402 1212
spec 1204 64 1205
spec 1403 1164 1404
subst 1390 1392 1333 1401 1405
= 1154 1197
= 1153 1
* 1173 1
* 1175 5
= 1410 1
+ 59 1235
+ 69 1237
= 1413 1
+ 64 1235
+ 1182 1237
= 1416 1193
refl 1415
law 1418
subst 1417 1235 1164 1253 1419
+ 1 1237
= 1413 1421
refl 1412
law 1423
subst 1422 59 64 1285 1424
subst 1414 1415 1386 1420 1425
spec 1303 1 1309
subst 1411 1412 1386 1426 1427
= 1153 64
refl 1380
law 1430
subst 1429 1143 1173 1325 1431
subst 1408 1409 1386 1428 1432
refl 1381
law 1434
subst 1407 1380 1386 1433 1435
subst 1385 1387 1333 1406 1436
refl 1382
law 1438
subst 1384 1381 1333 1437 1439
+ 1 1154
= 1155 1441
+ 1119 1381
refl 1443
law 1444
subst 1442 1119 1165 1247 1445
subst 1163 1382 1334 1440 1446
subst 1163 1334 1168 1379 1447
subst 1163 1168 1169 1331 1448
subst 1157 113 17 1162 1449
subst 1142 1143 127 1152 1450
mp 1136 1137 1451
intro 1452
mp 1131 264 1453
intro 1454
gen 1455
mp 116 264 1456
intro 1457
dne 1458
mp 1124 264 1459
intro 1460
gen 1461
mp 131 264 1462
intro 1463
dne 1464
intro 1465
intro 1466
gen 1467
gen 1468
gen 1469
gen 1470
mp 145 1118 1471
intro 1472
+ 127 8
= 1474 17
spec 680 8 264
+ 546 18
= 1477 1
= 1477 13
= 1 127
+ 546 17
= 1 1481
refl 807
law 1483
subst 1482 807 112 264 1484
refl 112
law 1486
subst 1480 112 807 1485 1487
+ 1 1176
+ 807 1
+ 1481 5
= 1 1491
= 1491 1
+ 1176 1
+ 17 546
+ 1495 5
= 1496 1
+ 5 810
spec 1095 1 1096
spec 32 127 1499
+ 5 128
+ 17 1143
= 1502 25
+ 1 546
= 547 1504
spec 15 127 264
spec 1505 1 1506
refl 1501
law 1508
subst 1503 128 810 1507 1509
+ 1495 1
+ 17 547
= 1511 1512
+ 784 1
= 1514 1092
all 1515
spec 23 5 264
spec 1516 127 1517
spec 1513 1 1518
subst 1497 1501 1498 1510 1519
subst 1497 1498 1489 1500 1520
= 1491 13
spec 1505 5 1506
refl 1490
law 1524
subst 1522 807 1176 1523 1525
subst 1493 1494 1489 1521 1526
subst 1492 1490 1489 1527 1525
+ 127 13
+ 5 17
+ 546 1530
= 1531 1
+ 1 807
+ 5 1481
= 1534 8
refl 1533
law 1536
subst 1535 807 1176 1523 1537
+ 1125 8
+ 5 1321
= 1539 1540
all 1541
spec 34 127 264
spec 1542 1 1543
spec 822 5 1544
subst 1532 1533 1489 1538 1545
= 1477 547
refl 1474
law 1548
subst 1547 8 13 1054 1549
subst 1478 1529 1489 1546 1550
subst 1478 1489 1490 1528 1551
subst 1479 807 112 1488 1552
subst 1478 113 17 1162 1553
mp 1475 1476 1554
intro 1555
mp 682 264 1556
intro 1557
gen 1558
mp 116 264 1559
intro 1560
dne 1561
mp 635 264 1562
intro 1563
gen 1564
mp 116 264 1565
intro 1566
dne 1567
intro 1568
intro 1569
gen 1570
gen 1571
gen 1572
mp 126 1473 1573
intro 1574
= 838 1
spec 106 0 264
= 918 1
subst 1578 5 1 264 1040
mp 1576 1577 1579
intro 1580
intro 1581
gen 1582
gen 1583
mp 111 1575 1584
intro 1585
= 830 164
spec 100 51 264
= 1 6
subst 1589 164 224 852 971
subst 835 224 164 1590 832
mp 1587 1588 1591
intro 1592
gen 1593
mp 103 1586 1594
intro 1595
spec 95 1 264
spec 3 1 264
mp 3 1597 1598
intro 1599
gen 1600
mp 98 1596 1601
intro 1602
= 836 1
spec 90 0 264
mp 1604 1605 842
intro 1606
gen 1607
mp 93 1603 1608
intro 1609
* 69 164
* 5 164
* 17 1612
= 1611 1613
imp 84 1614
all 1615
* 59 0
* 1 0
* 5 1618
= 1617 1619
ind 84
* 69 0
= 1622 1
* 5 0
= 583 70
= 1 1624
mul0 1
law 1627
refl 1618
law 1629
subst 1626 1618 0 1628 1630
refl 1624
law 1632
subst 1625 0 1618 1631 1633
= 1 583
mul0 5
law 1636
subst 1635 1624 0 1637 1633
subst 408 1624 1619 1634 1638
mul0 59
law 1640
subst 1623 0 1619 1639 1641
mp 1620 1621 1642
* 112 17
* 1644 6
= 1645 1
+ 82 69
* 1644 5
+ 1648 1644
= 1649 1
+ 83 69
* 112 69
+ 1652 1644
= 1653 1
+ 59 5
* 17 1655
+ 69 17
* 112 1657
= 1658 586
* 17 6
= 1 1660
mulS 5 1
law 1662
refl 1612
law 1664
subst 1661 1612 1655 1663 1665
refl 1656
law 1667
subst 1659 1655 1612 1666 1668
= 1 1658
+ 69 1
* 112 1671
+ 1652 586
= 1672 1673
* 127 8
+ 562 1133
= 1675 1676
all 1677
spec 74 17 264
spec 1678 59 1679
spec 1674 5 1680
subst 1670 1656 1651 1681 1668
subst 1654 1656 1613 1669 1682
+ 1 1644
= 1649 1684
refl 1647
law 1686
subst 1685 82 83 264 1687
subst 1650 1651 1613 1683 1688
mulS 69 1
law 1690
subst 1646 1647 1613 1689 1691
intro 1692
gen 1693
mp 1616 1643 1694
gen 1695
gen 1696
mp 87 1610 1697
intro 1698
+ 112 17
* 1700 5
= 1701 1
* 1 18
* 5 1700
= 1704 1
+ 1282 64
+ 1132 1182
= 1707 1
+ 70 64
+ 135 1182
= 1710 523
spec 66 1 264
spec 65 5 1712
refl 1709
law 1714
subst 1711 64 59 1713 1715
+ 1 1182
= 1707 1717
spec 65 17 1712
refl 1706
law 1720
subst 1718 1282 70 1719 1721
subst 1708 1709 77 1716 1722
* 5 113
+ 1132 59
= 1724 1725
spec 74 1 264
spec 73 17 1727
spec 1726 5 1728
subst 1705 1706 77 1723 1729
* 1700 1
* 1 1700
= 1731 1732
spec 66 18 264
spec 1733 1 1734
subst 1702 1703 77 1730 1735
gen 1736
gen 1737
gen 1738
mp 81 1699 1739
intro 1740
* 17 1020
* 17 164
+ 69 1743
= 1742 1744
imp 72 1745
all 1746
* 5 836
+ 59 1624
= 1748 1749
ind 72
* 17 838
= 1752 1
= 69 1
+ 59 0
+ 69 0
= 1756 1671
refl 1755
law 1758
subst 1757 0 1624 1638 1759
= 1 1756
add0 59
law 1762
subst 1761 1755 59 1763 1759
subst 1754 1755 1749 1760 1764
= 1752 70
refl 1748
law 1767
subst 1766 836 1 842 1768
subst 1753 59 1749 1765 1769
mp 1750 1751 1770
* 112 1034
= 1772 1
* 17 9
s 18
* 112 1775
= 1776 1
+ 68 17
* 112 18
+ 1779 112
= 1780 1
+ 71 17
+ 1644 135
+ 1783 112
= 1784 1
+ 70 17
+ 69 1786
+ 135 112
+ 1644 1788
+ 1644 1
= 1789 1790
* 112 6
= 1 1792
mulS 17 1
law 1794
refl 1743
law 1796
subst 1793 1743 1786 1795 1797
refl 1787
law 1799
subst 1791 1786 1743 1798 1800
+ 1783 1
+ 1644 523
= 1802 1803
* 127 112
+ 1805 5
+ 1806 1
+ 1805 8
= 1807 1808
all 1809
spec 23 69 264
spec 1810 70 1811
spec 1804 17 1812
subst 1785 1787 1744 1801 1813
= 1780 796
refl 1778
law 1816
subst 1815 68 71 264 1817
subst 1781 1782 1744 1814 1818
mulS 17 8
law 1820
subst 1777 1778 1744 1819 1821
= 1772 586
addS 5 1
law 1824
refl 1742
law 1826
subst 1823 1020 9 1825 1827
subst 1773 1774 1744 1822 1828
intro 1829
gen 1830
mp 1747 1771 1831
gen 1832
gen 1833
mp 75 1741 1834
intro 1835
* 164 5
= 1612 1837
imp 65 1838
all 1839
= 1618 48
ind 65
= 1624 1
subst 719 48 0 717 721
subst 1843 0 48 1844 1628
mp 1841 1842 1845
= 1660 1
= 1657 1
+ 64 5
* 6 17
= 1 1850
spec 62 1 264
spec 61 5 1852
refl 1837
law 1854
subst 1851 1837 1849 1853 1855
= 1657 42
refl 1655
law 1858
subst 1857 59 64 264 1859
subst 1848 1849 1837 1856 1860
subst 1847 1655 1837 1861 1663
intro 1862
gen 1863
mp 1840 1846 1864
gen 1865
mp 67 1836 1866
intro 1867
* 6 164
+ 1612 164
= 1869 1870
imp 61 1871
all 1872
* 164 0
+ 1618 0
= 1874 1875
ind 61
* 6 0
= 1878 1
+ 1624 0
= 1 1880
add0 1618
law 1882
refl 1875
law 1884
subst 1881 1875 1618 1883 1885
subst 408 1618 1875 1886 1631
mul0 164
law 1888
subst 1879 0 1875 1887 1889
mp 1876 1877 1890
* 152 6
= 1892 1
+ 58 6
* 152 5
+ 1895 152
= 1896 1
+ 60 6
+ 69 5
+ 1899 152
= 1900 1
+ 60 5
s 1902
+ 1899 17
s 1904
= 1905 1
+ 1655 1
s 1907
+ 1657 5
s 1909
= 1910 1
+ 1655 164
+ 1657 6
= 1913 1022
refl 1912
law 1915
subst 1914 1655 1612 1666 1916
= 1 1913
addS 1655 1
law 1919
subst 1918 1912 1908 1920 1916
subst 1911 1912 1870 1917 1921
= 1905 164
+ 1899 1
+ 1671 5
= 1924 1925
+ 1644 5
+ 1927 1
+ 1790 5
= 1928 1929
all 1930
spec 29 59 264
spec 1931 1 1932
spec 1926 5 1933
refl 1903
law 1935
subst 1923 1902 1907 1934 1936
subst 1906 1908 1870 1922 1937
addS 60 5
law 1939
subst 1901 1903 1870 1938 1940
= 1896 1026
refl 1894
law 1943
subst 1942 58 60 264 1944
subst 1897 1898 1870 1941 1945
mulS 6 1
law 1947
subst 1893 1894 1870 1946 1948
intro 1949
gen 1950
mp 1873 1891 1951
gen 1952
mp 63 1868 1953
intro 1954
* 51 164
= 1956 164
imp 56 1957
all 1958
* 51 0
= 1960 0
ind 56
mul0 51
law 1963
mp 1961 1962 1964
* 51 6
= 1966 1
+ 55 51
* 51 5
+ 1969 51
= 1970 1
+ 55 0
s 1972
+ 1969 0
s 1974
= 1975 1
s 55
s 1969
= 1978 164
refl 1977
law 1980
subst 1979 55 1 264 1981
= 1975 164
add0 55
law 1984
refl 1973
law 1986
subst 1983 1972 55 1985 1987
subst 1976 1977 164 1982 1988
addS 55 0
law 1990
subst 1971 1973 164 1989 1991
mulS 51 1
law 1993
subst 1967 1968 164 1992 1994
intro 1995
gen 1996
mp 1959 1965 1997
mp 57 1955 1998
intro 1999
= 639 1
+ 1618 1
+ 1624 5
= 2003 1
= 2003 13
refl 2002
law 2006
subst 2005 1618 0 1628 2007
subst 2004 2 1 1598 2008
mulS 1 0
law 2010
subst 2001 2002 1 2009 2011
gen 2012
mp 54 2000 2013
intro 2014
* 0 164
= 2016 0
imp 49 2017
all 2018
* 0 0
= 2020 0
ind 49
mul0 0
law 2023
mp 2021 2022 2024
* 0 6
= 2026 1
+ 48 0
+ 718 0
= 2029 1
add0 48
law 2031
subst 2030 48 0 264 2032
mulS 0 1
law 2034
subst 2027 2028 0 2033 2035
intro 2036
gen 2037
mp 2019 2025 2038
mp 50 2015 2039
intro 2040
= 113 25
= 112 17
imp 2042 2043
= 128 8
= 127 5
imp 2045 2046
all 2047
spec 40 17 264
spec 2048 5 2049
spec 2044 1 2050
= 784 1
+ 5 112
= 2053 1
spec 14 5 831
subst 2054 13 8 2055 264
= 113 796
spec 15 17 264
spec 2057 1 2058
subst 2052 42 8 2056 2059
mp 36 2051 2060
intro 2061
gen 2062
gen 2063
gen 2064
mp 47 2041 2065
intro 2066
+ 17 164
= 2068 1020
imp 2069 37
imp 38 2070
all 2071
= 838 836
imp 2073 104
ind 38
subst 1578 836 1 842 264
subst 582 838 1 2076 1043
intro 2077
mp 2074 2075 2078
s 25
= 2080 9
inj 25 8
law 2082
s 784
= 2084 1
+ 112 6
= 2086 1
subst 2087 1020 9 1825 264
= 1 2086
addS 17 1
law 2090
refl 2068
law 2092
subst 2089 2068 2080 2091 2093
subst 2085 2068 9 2088 2094
mp 2081 2083 2095
mp 36 264 2096
intro 2097
intro 2098
gen 2099
mp 2072 2079 2100
gen 2101
gen 2102
mp 41 2067 2103
intro 2104
+ 112 18
= 2106 1
+ 1700 5
= 2108 1
+ 1530 1
+ 17 112
+ 2111 1
+ 17 113
= 2112 2113
spec 1516 17 1517
spec 2114 1 2115
= 2108 13
spec 2057 5 2058
refl 19
law 2119
subst 2117 18 1530 2118 2120
subst 2109 2110 31 2116 2121
= 1 2108
+ 1700 1
+ 112 25
= 2124 2125
= 1490 1474
all 2127
spec 23 17 264
spec 2128 5 2129
spec 2126 1 2130
subst 2123 19 20 2131 2120
subst 2107 19 31 2122 2132
gen 2133
gen 2134
gen 2135
mp 35 2105 2136
intro 2137
+ 17 13
+ 784 17
= 1 2140
spec 2128 1 2129
spec 1515 5 2142
refl 26
law 2144
subst 2141 26 2139 2143 2145
= 2106 113
refl 20
law 2148
subst 2147 8 13 1054 2149
subst 2107 2139 26 2146 2150
subst 2109 20 26 2151 2131
gen 2152
gen 2153
gen 2154
mp 30 2138 2155
intro 2156
+ 18 164
+ 17 1020
= 2158 2159
imp 21 2160
all 2161
+ 8 0
+ 5 836
= 2163 2164
ind 21
+ 18 0
= 2167 1
= 18 25
= 1 838
refl 836
law 2171
subst 2170 836 1 842 2172
refl 8
law 2174
subst 2169 1 836 2173 2175
add0 8
law 2177
subst 2168 8 2164 2176 2178
mp 2165 2166 2179
+ 1700 6
= 2181 1
s 19
s 2108
= 2184 1
s 20
s 2106
= 2187 1
+ 17 9
+ 112 1775
= 2190 113
= 1 1034
subst 2192 1020 9 1825 1102
refl 2189
law 2194
subst 2191 9 1020 2193 2195
= 1 2190
addS 17 8
law 2198
subst 2197 2189 2186 2199 2195
subst 2188 2189 2159 2196 2200
= 2184 164
refl 2183
law 2203
subst 2202 19 20 264 2204
subst 2185 2186 2159 2201 2205
addS 18 1
law 2207
subst 2182 2183 2159 2206 2208
intro 2209
gen 2210
mp 2162 2180 2211
gen 2212
gen 2213
mp 24 2157 2214
intro 2215
+ 164 5
= 1020 2217
imp 14 2218
all 2219
= 836 2
ind 14
+ 0 5
= 1 2223
refl 2
law 2225
subst 2224 2 1 1598 2226
subst 1576 1 2 2227 842
mp 2221 2222 2228
= 1775 1
s 13
+ 6 17
= 1 2232
spec 11 1 264
spec 10 5 2234
refl 2217
law 2236
subst 2233 2217 2231 2235 2237
= 1775 164
refl 9
law 2240
subst 2239 8 13 264 2241
subst 2230 2231 2217 2238 2242
subst 1035 9 2217 2243 1825
intro 2244
gen 2245
mp 2220 2229 2246
gen 2247
mp 16 2216 2248
intro 2249
+ 6 164
s 1020
= 2251 2252
imp 10 2253
all 2254
+ 164 0
= 2256 837
ind 10
+ 6 0
= 2259 1
subst 948 1 836 2173 971
add0 164
law 2262
subst 2260 164 837 2261 2263
mp 2257 2258 2264
+ 152 6
= 2266 1
s 7
s 1036
= 2269 1
s 9
s 1775
= 2272 164
refl 2271
law 2274
subst 2273 9 1020 2193 2275
= 2269 164
refl 2268
law 2278
subst 2277 7 9 264 2279
subst 2270 2271 2252 2276 2280
addS 6 1
law 2282
subst 2267 2268 2252 2281 2283
intro 2284
gen 2285
mp 2255 2265 2286
gen 2287
mp 12 2250 2288
intro 2289
+ 0 164
= 2291 164
imp 3 2292
all 2293
+ 0 0
= 2295 0
ind 3
add0 0
law 2298
mp 2296 2297 2299
+ 0 6
= 2301 1
s 2
s 2223
= 2304 164
refl 2303
law 2306
subst 2305 2 1 264 2307
addS 0 1
law 2309
subst 2302 2303 164 2308 2310
intro 2311
gen 2312
mp 2294 2300 2313
mp 4 2290 2314"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0)))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
