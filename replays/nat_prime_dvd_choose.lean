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
+ 5 3
= 34 27
imp 35 7
all 36
imp 37 7
+ 27 3
= 39 11
imp 38 40
= 39 5
imp 42 7
all 43
imp 44 7
= 3 0
imp 45 46
imp 47 7
imp 41 48
imp 49 7
s 11
+ 51 3
= 52 13
imp 53 7
all 54
imp 55 7
imp 50 56
all 57
= 34 11
imp 59 7
all 60
imp 61 7
imp 33 46
v n6
+ 64 5
v n5
= 65 66
* 1 11
s 68
= 4 69
imp 70 7
all 71
imp 72 7
* 3 69
+ 74 1
= 27 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
v n10
= 29 83
imp 84 7
all 85
imp 86 7
* 28 5
s 88
= 52 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 11
= 13 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
* 28 11
s 103
+ 104 3
s 28
* 106 5
s 107
= 105 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 103
= 13 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 102 121
imp 87 122
all 123
all 124
s 66
+ 126 3
v n8
s 128
* 129 11
s 130
= 127 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 66
= 27 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 125 145
imp 146 7
imp 147 7
imp 82 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
v n11
= 29 157
imp 158 7
all 159
imp 160 7
imp 161 122
all 162
all 163
s 13
+ 165 3
v n9
s 167
* 168 11
s 169
= 166 170
imp 171 7
all 172
imp 173 7
* 3 170
+ 175 13
= 27 176
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
imp 164 184
imp 185 7
imp 186 7
imp 82 187
imp 188 7
imp 189 7
all 190
imp 191 7
imp 192 7
all 193
imp 194 7
= 29 128
imp 196 7
all 197
imp 198 7
imp 199 122
all 200
all 201
s 5
+ 203 3
s 64
* 205 11
s 206
= 204 207
imp 208 7
all 209
imp 210 7
* 3 207
+ 212 5
= 27 213
imp 214 7
all 215
imp 216 7
imp 217 7
imp 211 218
imp 219 7
imp 220 7
imp 202 221
imp 222 7
imp 223 7
imp 82 224
imp 225 7
imp 226 7
all 227
imp 228 7
imp 229 7
all 230
imp 231 7
* 12 13
= 233 27
imp 234 7
imp 232 235
imp 236 7
imp 237 7
imp 195 238
imp 239 7
imp 240 7
imp 156 241
imp 242 7
imp 243 7
imp 67 244
imp 245 7
imp 246 7
all 247
imp 248 7
imp 249 7
all 250
imp 251 7
imp 252 7
all 253
imp 254 7
imp 255 7
all 256
imp 257 7
imp 38 258
imp 259 7
imp 63 260
imp 261 7
* 13 3
= 263 11
imp 264 7
all 265
imp 266 7
imp 262 267
all 268
imp 62 269
imp 58 270
imp 33 271
imp 26 272
all 273
all 274
all 275"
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
= 25 127
imp 246 89
all 247
imp 248 89
imp 249 216
imp 132 206
imp 251 89
imp 250 252
imp 253 89
imp 254 89
all 255
imp 256 89
all 257
all 258
s 51
+ 260 1
* 51 5
s 262
= 261 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 51
= 17 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
= 184 0
imp 277 89
all 278
imp 279 89
* 183 127
s 281
= 7 282
imp 283 89
all 284
imp 285 89
* 1 282
+ 287 5
= 142 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
* 183 5
s 296
+ 297 1
s 183
* 299 127
s 300
= 298 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 296
= 142 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 295 314
imp 280 315
all 316
all 317
imp 276 89
imp 318 319
imp 320 89
imp 321 89
imp 276 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
+ 51 1
= 331 6
imp 332 89
all 333
imp 334 89
all 335
= 331 17
imp 337 89
all 338
imp 339 89
= 331 5
imp 341 89
all 342
imp 343 89
= 331 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 282 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 286 423
imp 424 89
imp 425 295
all 426
all 427
all 428
all 429
imp 295 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 331 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 7 17
imp 472 89
all 473
imp 474 89
* 183 464
s 476
* 477 5
* 398 464
s 479
* 480 1
s 481
= 478 482
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 475 489
imp 249 490
imp 471 491
imp 459 492
all 493
all 494
all 495
all 496
s 70
* 5 498
+ 499 1
* 17 500
s 501
s 69
* 503 498
= 502 504
all 505
all 506
all 507
= 59 127
imp 509 89
all 510
imp 511 89
imp 219 512
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 331 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
v n6
* 183 608
s 609
= 7 610
imp 611 89
all 612
imp 613 89
v n7
* 1 610
+ 616 5
= 615 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 614 622
imp 623 89
= 127 617
imp 625 89
all 626
imp 627 89
imp 628 89
imp 614 629
imp 630 89
imp 624 631
imp 607 632
all 633
all 634
imp 635 89
imp 603 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 379 641
imp 596 642
imp 589 643
all 644
all 645
all 646
all 647
imp 295 463
all 649
all 650
all 651
all 652
imp 215 475
all 654
all 655
s 142
+ 657 1
s 464
= 658 659
imp 660 89
all 661
imp 662 89
* 657 5
+ 664 127
= 665 464
* 657 1
+ 667 17
= 668 464
imp 669 219
imp 666 670
imp 663 671
all 672
all 673
all 674
all 675
all 676
all 677
= 184 398
imp 679 89
all 680
imp 681 89
+ 403 17
= 683 142
imp 684 89
all 685
imp 686 89
imp 687 89
imp 682 688
imp 689 89
= 404 142
imp 691 89
all 692
imp 693 89
imp 694 89
imp 402 695
imp 696 89
imp 697 119
imp 690 698
all 699
all 700
all 701
all 702
imp 295 425
all 704
all 705
all 706
all 707
= 7 524
imp 709 89
all 710
imp 711 89
+ 557 5
= 464 713
imp 714 89
all 715
imp 716 89
imp 717 89
imp 712 718
imp 719 89
imp 720 119
imp 565 721
all 722
all 723
all 724
all 725
all 726
= 143 5
imp 728 89
all 729
imp 730 89
* 183 142
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 127 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 624 746
imp 607 747
all 748
all 749
imp 750 89
all 751
imp 752 89
imp 731 753
imp 386 754
imp 344 755
all 756
all 757
all 758
all 759
+ 398 1
s 664
= 761 762
imp 763 89
all 764
imp 765 89
* 1 762
+ 767 127
= 17 768
imp 769 89
all 770
imp 771 89
imp 772 89
imp 766 773
imp 774 89
= 184 608
imp 776 89
all 777
imp 778 89
* 183 615
s 780
= 7 781
imp 782 89
all 783
imp 784 89
v n8
* 1 781
+ 787 5
= 786 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 785 793
imp 794 89
imp 795 295
imp 779 796
all 797
all 798
imp 799 89
imp 775 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
all 808
all 809
all 810
all 811
* 183 786
s 813
= 7 814
imp 815 89
all 816
imp 817 89
v n9
* 1 814
+ 820 5
= 819 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 818 826
imp 827 89
imp 828 624
imp 607 829
all 830
all 831
= 184 127
imp 833 89
all 834
imp 835 89
= 464 739
imp 837 89
all 838
imp 839 89
imp 840 89
imp 737 841
imp 842 89
imp 843 624
imp 836 844
imp 832 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
imp 779 315
all 854
all 855
imp 775 89
imp 856 857
imp 858 89
imp 859 89
imp 276 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
s 608
= 184 869
imp 870 89
all 871
imp 872 89
imp 873 315
all 874
all 875
* 657 127
s 877
+ 878 1
s 657
* 880 5
s 881
= 879 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 877
= 17 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
imp 895 89
imp 876 896
imp 897 89
imp 898 89
imp 276 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 868 907
all 908
all 909
imp 868 89
all 911
imp 912 89
all 913
imp 231 89
all 915
imp 916 89
imp 917 206
all 918
imp 383 383
imp 102 920
all 921
imp 922 89
imp 92 923
imp 924 89
imp 925 89
imp 102 926
imp 927 89
all 928
+ 69 1
= 930 127
imp 931 89
imp 519 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 344 940
all 941
all 942
= 17 0
= 1 127
imp 944 945
+ 353 5
= 947 142
imp 948 89
all 949
imp 950 89
imp 951 89
imp 519 952
imp 953 89
imp 589 954
imp 955 89
imp 946 956
imp 957 89
imp 934 958
all 959
all 960
all 961
all 962
= 5 0
= 1 17
imp 964 965
+ 70 5
= 967 127
imp 968 89
all 969
imp 970 89
imp 971 89
imp 475 972
imp 973 89
imp 340 974
imp 975 89
imp 966 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
imp 512 383
imp 593 984
all 985
imp 986 89
imp 383 987
imp 988 89
imp 989 89
imp 512 990
imp 991 89
imp 593 383
imp 512 993
all 994
imp 995 89
imp 512 996
imp 997 89
imp 998 89
imp 383 999
imp 1000 89
imp 992 1001
all 1002
all 1003
all 1004
= 353 18
imp 1006 89
all 1007
imp 1008 89
= 353 5
imp 1010 89
all 1011
imp 1012 89
imp 1009 1013
imp 357 1014
all 1015
all 1016
all 1017
imp 1009 357
imp 1013 1019
all 1020
all 1021
all 1022
+ 17 163
+ 0 353
= 1024 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 70 5
imp 1033 89
all 1034
imp 1035 89
imp 1032 1036
all 1037
all 1038
* 464 5
+ 142 1040
* 464 1
+ 127 1042
= 1041 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
+ 127 1040
+ 17 1042
= 1051 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
= 1041 1052
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1059 1066
imp 1050 1067
all 1068
all 1069
all 1070
all 1071
* 142 5
+ 127 1073
* 142 1
+ 17 1075
= 1074 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
+ 17 1073
+ 127 1075
= 1084 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1083 1092
all 1093
all 1094
all 1095
= 1075 127
imp 1097 89
all 1098
imp 1099 89
imp 1083 1059
imp 1100 1101
all 1102
all 1103
all 1104
all 1105
imp 1036 1032
all 1107
all 1108
imp 468 383
imp 593 1110
all 1111
imp 1112 89
imp 593 1113
imp 1114 89
imp 1115 89
imp 512 1116
imp 1117 89
imp 512 1110
all 1119
imp 1120 89
imp 593 1121
imp 1122 89
imp 1123 89
imp 383 1124
imp 1125 89
imp 1118 1126
imp 1050 1127
all 1128
all 1129
all 1130
all 1131
imp 944 964
= 7 142
imp 1134 89
all 1135
imp 1136 89
+ 448 1
= 1138 142
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 589 1145
imp 1146 89
imp 1133 1147
imp 1148 89
imp 934 1149
all 1150
all 1151
all 1152
all 1153
imp 964 206
imp 340 937
imp 1156 89
imp 1155 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
all 1162
all 1163
= 761 464
imp 1165 89
all 1166
imp 1167 89
* 142 127
+ 1169 17
= 1170 464
imp 1171 89
imp 1168 1172
imp 1173 89
= 7 464
imp 1175 89
all 1176
imp 1177 89
+ 1073 1
= 1179 464
imp 1180 89
imp 1178 1181
imp 1182 89
= 127 5
= 17 1
imp 1185 89
imp 1184 1186
imp 1187 89
imp 1183 1188
imp 1174 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
imp 958 934
imp 1149 1197
imp 589 1198
all 1199
all 1200
all 1201
all 1202
imp 958 931
imp 1149 1204
all 1205
all 1206
all 1207
all 1208
+ 142 353
= 1024 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 978 1217
all 1218
all 1219
all 1220
= 127 0
= 5 17
imp 1222 1223
= 184 142
imp 1225 89
all 1226
imp 1227 89
+ 1075 17
= 1229 127
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 459 1236
imp 1237 89
imp 1224 1238
imp 1239 89
imp 468 993
all 1241
imp 1242 89
imp 512 1243
imp 1244 89
imp 1245 89
imp 593 1246
imp 1247 89
imp 1126 1248
imp 1240 1249
all 1250
all 1251
all 1252
all 1253
imp 992 89
all 1255
imp 1256 89
imp 249 1257
all 1258
all 1259
all 1260
all 1257
all 1262
imp 1036 1013
imp 357 1264
all 1265
all 1266
all 1267
* 448 1
= 1269 163
imp 1270 89
all 1271
imp 1272 89
imp 1036 1273
all 1274
all 1275
all 1276
imp 944 89
imp 1273 1036
imp 1278 1279
all 1280
all 1281
all 1282
= 353 464
imp 1284 89
all 1285
imp 1286 89
= 353 142
imp 1288 89
all 1289
imp 1290 89
= 59 608
imp 1292 89
all 1293
imp 1294 89
imp 468 593
imp 1295 1296
all 1297
imp 1298 89
imp 1291 1299
imp 1300 89
imp 1301 89
imp 1287 1302
imp 1303 89
* 17 464
= 59 1305
imp 1306 89
all 1307
imp 1308 89
* 17 142
= 59 1310
imp 1311 89
all 1312
imp 1313 89
* 17 127
= 59 1315
imp 1316 89
all 1317
imp 1318 89
imp 1314 1319
imp 1309 1320
imp 1304 1321
all 1322
all 1323
all 1324
all 1325
all 1326
imp 119 1036
all 1328
all 1329
= 1 51
imp 383 1331
imp 512 1332
all 1333
= 55 17
imp 1335 89
all 1336
imp 1337 89
= 59 51
imp 1339 89
all 1340
imp 1341 89
imp 383 1342
imp 512 1343
all 1344
imp 1345 89
imp 97 1346
imp 1347 89
imp 1348 89
imp 1338 1349
imp 1350 89
imp 1334 1351
all 1352
all 1353
imp 512 1331
imp 383 1355
all 1356
= 59 448
imp 1358 89
all 1359
imp 1360 89
imp 1361 512
imp 512 1361
imp 1363 89
imp 1362 1364
imp 1365 89
imp 1357 1366
all 1367
all 1368
all 1369
imp 207 123
imp 1036 1371
all 1372
all 1373
= 48 5
imp 1375 89
all 1376
imp 1377 89
imp 1378 206
all 1379
imp 383 119
imp 1036 1381
all 1382
all 1383
imp 1342 1331
all 1385
= 261 5
imp 1387 89
all 1388
imp 1389 89
imp 1331 89
= 1 5
imp 1391 1392
imp 383 1393
all 1394
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1342 89
imp 1398 1399
all 1400
= 761 263
imp 1402 89
all 1403
imp 1404 89
+ 268 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 318 1414
imp 1415 89
imp 1416 89
imp 276 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 1331
all 1426
= 761 882
imp 1428 89
all 1429
imp 1430 89
+ 887 127
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 876 1440
imp 1441 89
imp 1442 89
imp 276 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 184 615
imp 1452 89
all 1453
imp 1454 89
imp 1455 315
all 1456
all 1457
* 659 5
s 1459
= 761 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1458 1474
imp 1475 89
imp 1476 89
imp 276 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
* 183 1
= 5 1486
imp 1487 89
imp 1485 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1451 1493
all 1494
all 1495
imp 593 1331
imp 383 1497
all 1498
imp 1361 383
imp 383 1361
imp 1501 89
imp 1500 1502
imp 1503 89
imp 1499 1504
all 1505
all 1506
all 1507
imp 1013 132
imp 868 1509
all 1510
all 1511
imp 1398 1512
all 1513
= 658 1460
imp 1515 89
all 1516
imp 1517 89
+ 1465 142
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1458 1527
imp 1528 89
imp 1529 89
imp 276 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1485 119
imp 1538 1539
all 1540
all 1541
all 1542
s 615
+ 1544 1
= 1545 608
imp 1546 89
all 1547
imp 1548 89
= 142 0
imp 1549 1550
+ 608 1
= 1552 615
imp 1553 89
all 1554
imp 1555 89
+ 819 127
v n10
= 1557 1558
v n15
= 184 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 315
all 1565
all 1566
+ 659 1
v n13
s 1569
* 1570 5
s 1571
= 1568 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 464
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1567 1586
imp 1587 89
imp 1588 89
imp 276 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
v n14
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 315
all 1603
all 1604
v n12
s 1606
* 1607 5
s 1608
= 658 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 142
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1605 1623
imp 1624 89
imp 1625 89
imp 276 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
= 184 786
imp 1635 89
all 1636
imp 1637 89
imp 1638 315
all 1639
all 1640
* 869 5
s 1642
= 761 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 127
= 17 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
imp 1656 89
imp 1641 1657
imp 1658 89
imp 1659 89
imp 276 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
* 59 786
= 1669 17
imp 1670 89
imp 1668 1671
imp 1672 89
imp 1673 89
imp 1634 1674
imp 1675 89
imp 1676 89
imp 1597 1677
imp 1678 89
imp 1679 89
imp 1559 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1556 1694
imp 1695 89
imp 1551 1696
imp 1697 89
+ 464 127
= 1699 608
v n11
= 184 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 315
all 1706
all 1707
s 819
* 1709 5
s 1710
= 1568 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 464
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1708 1725
imp 1726 89
imp 1727 89
imp 276 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 184 1558
imp 1737 89
all 1738
imp 1739 89
imp 1740 315
all 1741
all 1742
s 786
* 1744 5
s 1745
= 658 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 142
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1762 89
imp 276 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 59 142
= 1772 17
imp 1668 1773
imp 1771 1774
imp 1736 1775
imp 1700 1776
imp 1698 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
imp 868 1036
imp 340 1786
all 1787
all 1788
+ 786 608
= 184 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 315
all 1795
all 1796
+ 608 142
s 1798
* 1799 5
s 1800
= 761 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 127
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1797 1815
imp 1816 89
imp 1817 89
imp 276 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 1013
all 1827
all 1828
imp 868 1829
all 1830
all 1831
= 658 1643
imp 1833 89
all 1834
imp 1835 89
+ 1648 142
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 1844 89
imp 1641 1845
imp 1846 89
imp 1847 89
imp 276 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1485 1036
imp 1856 1857
all 1858
all 1859
imp 123 1860
all 1861
all 1862
imp 868 1013
all 1864
imp 123 1865
imp 340 1866
all 1867
all 1868
= 261 464
imp 1870 89
all 1871
imp 1872 89
= 1 464
imp 1391 1874
imp 1295 1875
all 1876
imp 1877 89
imp 1873 1878
imp 1879 89
= 658 464
imp 1881 89
all 1882
imp 1883 89
+ 464 1
= 1885 17
imp 1886 89
all 1887
imp 1888 89
+ 127 17
= 1890 5
imp 1228 206
= 143 17
imp 1893 89
all 1894
imp 1895 89
+ 615 127
= 1897 464
= 1568 1746
imp 1899 89
all 1900
imp 1901 89
+ 1751 464
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 1910 89
imp 1743 1911
imp 1912 89
imp 1913 89
imp 276 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 184 1606
imp 1923 89
all 1924
imp 1925 89
imp 1926 315
all 1927
all 1928
s 1558
* 1930 5
s 1931
= 658 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 142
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
imp 276 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1773 89
imp 1668 1958
imp 1959 89
imp 1960 89
imp 1957 1961
imp 1962 89
imp 1963 89
imp 1922 1964
imp 1965 89
imp 1966 89
imp 1898 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1896 1981
imp 1982 89
imp 1892 1983
imp 1984 89
= 1042 5
imp 1986 89
all 1987
imp 1988 89
imp 1985 1989
imp 1891 1990
imp 1889 1991
imp 1168 1992
imp 1884 1993
imp 1880 1994
all 1995
all 1996
all 1997
all 1998
all 1999
imp 147 129
= 128 142
imp 2002 89
all 2003
imp 2004 89
imp 2005 206
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
all 2010
= 25 142
imp 2012 89
all 2013
imp 2014 89
imp 2015 376
imp 1896 206
imp 2017 89
imp 2016 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
hyp
spec 258 5 2024
spec 2023 17 2025
= 1042 17
imp 2027 89
all 2028
imp 2029 89
= 761 142
imp 2031 89
all 2032
imp 2033 89
imp 2034 964
= 1897 608
* 59 464
= 2037 17
imp 2038 89
imp 1668 2039
imp 2040 89
imp 2041 89
imp 1957 2042
imp 2043 89
imp 2044 89
imp 1736 2045
imp 2046 89
imp 2047 89
imp 2036 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 147 2062
imp 2063 89
imp 2035 2064
imp 2065 89
= 1885 127
imp 2067 89
all 2068
imp 2069 89
= 261 608
imp 2071 89
all 2072
imp 2073 89
= 59 615
imp 2075 89
all 2076
imp 2077 89
= 1 608
imp 1391 2079
imp 2078 2080
all 2081
imp 2082 89
imp 2074 2083
imp 2084 89
= 1568 608
imp 2086 89
all 2087
imp 2088 89
= 1552 142
imp 2090 89
all 2091
imp 2092 89
+ 142 5
= 2094 127
imp 1884 206
= 1885 142
imp 2097 89
all 2098
imp 2099 89
+ 786 127
= 2101 615
= 1568 1932
imp 2103 89
all 2104
imp 2105 89
+ 1937 464
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 1929 2115
imp 2116 89
imp 2117 89
imp 276 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
= 184 1569
imp 2127 89
all 2128
imp 2129 89
imp 2130 315
all 2131
all 2132
s 1701
* 2134 5
s 2135
= 658 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 142
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
imp 2149 89
imp 2133 2150
imp 2151 89
imp 2152 89
imp 276 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 1961
imp 2162 89
imp 2163 89
imp 2126 2164
imp 2165 89
imp 2166 89
imp 2102 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2100 2181
imp 2182 89
imp 2096 2183
imp 2184 89
* 608 1
= 2186 5
imp 2187 89
all 2188
imp 2189 89
imp 2185 2190
imp 2095 2191
imp 2093 2192
imp 779 2193
imp 2089 2194
imp 2085 2195
= 261 615
imp 2197 89
all 2198
imp 2199 89
= 59 786
imp 2201 89
all 2202
imp 2203 89
= 1 615
imp 1391 2205
imp 2204 2206
all 2207
imp 2208 89
imp 2200 2209
imp 2210 89
+ 869 1
= 2212 615
imp 2213 89
all 2214
imp 2215 89
= 761 615
imp 2217 89
all 2218
imp 2219 89
+ 615 1
= 2221 17
imp 2222 89
all 2223
imp 2224 89
+ 464 17
= 2226 5
imp 779 206
= 1552 17
imp 2229 89
all 2230
imp 2231 89
= 1557 464
imp 1634 1961
imp 2234 89
imp 2235 89
imp 1922 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2232 2253
imp 2254 89
imp 2228 2255
imp 2256 89
* 615 1
= 2258 5
imp 2259 89
all 2260
imp 2261 89
imp 2257 2262
imp 2227 2263
imp 2225 2264
imp 2220 2265
imp 2216 2266
imp 2211 2267
all 2268
= 261 786
imp 2270 89
all 2271
imp 2272 89
= 59 819
imp 2274 89
all 2275
imp 2276 89
= 1 786
imp 1391 2278
imp 2277 2279
all 2280
imp 2281 89
imp 2273 2282
imp 2283 89
= 1545 786
imp 2285 89
all 2286
imp 2287 89
= 761 786
imp 2289 89
all 2290
imp 2291 89
+ 786 1
= 2293 17
imp 2294 89
all 2295
imp 2296 89
+ 608 17
= 2298 5
imp 1455 206
+ 1558 127
= 2301 464
= 658 1572
imp 2303 89
all 2304
imp 2305 89
+ 1577 142
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 1567 2315
imp 2316 89
imp 2317 89
imp 276 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 1961
imp 2327 89
imp 2328 89
imp 1922 2329
imp 2330 89
imp 2331 89
imp 2302 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2225 2346
imp 2347 89
imp 2300 2348
imp 2349 89
* 786 1
= 2351 5
imp 2352 89
all 2353
imp 2354 89
imp 2350 2355
imp 2299 2356
imp 2297 2357
imp 2292 2358
imp 2288 2359
imp 2284 2360
all 2361
all 2362
= 261 819
imp 2364 89
all 2365
imp 2366 89
= 59 1558
imp 2368 89
all 2369
imp 2370 89
= 1 819
imp 1391 2372
imp 2371 2373
all 2374
imp 2375 89
imp 2367 2376
imp 2377 89
= 658 819
imp 2379 89
all 2380
imp 2381 89
= 761 819
imp 2383 89
all 2384
imp 2385 89
+ 819 1
= 2387 17
imp 2388 89
all 2389
imp 2390 89
* 819 1
= 2392 5
imp 2393 89
all 2394
imp 2395 89
imp 1985 2396
imp 1891 2397
imp 2391 2398
imp 2386 2399
imp 2382 2400
imp 2378 2401
all 2402
all 2403
all 2404
spec 1999 142 2024
spec 2405 127 2406
spec 2363 1 2407
spec 2269 17 2408
spec 2196 5 2409
mp 1880 2410 2024
mp 1884 2411 2024
imp 2100 144
= 143 464
imp 2414 89
all 2415
imp 2416 89
imp 2417 206
imp 2418 89
imp 2413 2419
imp 2420 89
= 7 608
imp 2422 89
all 2423
imp 2424 89
imp 2421 2425
spec 2426 1 2024
mp 2009 2427 2024
mp 1178 2412 2428
mp 2070 2429 2024
mp 2001 2024 2024
intro 2431
intro 2432
mp 2008 2024 2433
intro 2434
dne 2435
= 658 127
imp 2437 89
all 2438
imp 2439 89
= 143 657
imp 2441 89
all 2442
imp 2443 89
= 1885 659
imp 2445 89
all 2446
imp 2447 89
= 1568 5
imp 2449 89
all 2450
imp 2451 89
= 1885 5
imp 2453 89
all 2454
imp 2455 89
imp 2452 2456
imp 2448 2457
= 1552 5
imp 2459 89
all 2460
imp 2461 89
imp 123 2462
imp 2232 2463
all 2464
spec 140 127 2024
spec 2465 398 2466
spec 2458 17 2467
spec 117 127 2024
mp 2444 2468 2469
imp 2462 2452
imp 2089 2471
= 2212 17
imp 2473 89
all 2474
imp 2475 89
= 2212 5
imp 2477 89
all 2478
imp 2479 89
imp 123 2480
imp 2476 2481
all 2482
spec 140 398 2024
spec 2483 142 2484
spec 2472 17 2485
mp 1884 2486 2024
mp 2070 2487 2024
mp 2440 2470 2488
mp 147 2436 2489
mp 129 2430 2490
mp 2066 2491 2024
mp 2030 2024 2492
intro 2493
gen 2494
mp 2011 2026 2495
intro 2496
dne 2497
intro 2498
gen 2499
intro 2500
intro 2501
intro 2502
intro 2503
gen 2504
gen 2505
gen 2506
intro 2507
imp 1485 89
all 2509
spec 913 5 2024
= 2186 17
imp 2512 89
all 2513
imp 2514 89
= 761 1746
imp 2516 89
all 2517
imp 2518 89
+ 1751 127
= 17 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
imp 2527 89
imp 1743 2528
imp 2529 89
imp 2530 89
imp 276 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
spec 913 142 2024
= 2258 127
imp 2543 89
all 2544
imp 2545 89
= 2351 142
imp 2547 89
all 2548
imp 2549 89
= 2351 1073
imp 2551 89
all 2552
imp 2553 89
imp 2554 2550
imp 2550 2554
imp 2556 89
imp 2555 2557
imp 2277 1332
all 2559
* 464 17
= 59 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 468
imp 468 2565
imp 2567 89
imp 2566 2568
imp 2569 89
imp 1357 2570
* 608 17
= 59 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 1295
imp 1295 2576
imp 2578 89
imp 2577 2579
imp 2580 89
imp 1357 2581
all 2582
spec 1369 127 2024
spec 2583 1 2584
spec 2571 615 2585
= 2392 17
imp 2587 89
all 2588
imp 2589 89
= 1545 615
imp 2591 89
all 2592
imp 2593 89
spec 196 608 2024
= 2387 615
imp 2596 89
all 2597
imp 2598 89
= 1545 819
imp 2600 89
all 2601
imp 2602 89
+ 1744 1
= 2604 1558
imp 2605 89
all 2606
imp 2607 89
+ 1558 1
= 2609 5
imp 2610 89
all 2611
imp 2612 89
= 2604 5
imp 2614 89
all 2615
imp 2616 89
imp 2613 2617
imp 2608 2618
+ 1709 1
= 2620 17
imp 2621 89
all 2622
imp 2623 89
= 2620 5
imp 2625 89
all 2626
imp 2627 89
imp 123 2628
imp 2624 2629
all 2630
spec 140 869 2024
spec 2631 786 2632
spec 2619 608 2633
mp 2603 2634 2024
= 658 1711
imp 2636 89
all 2637
imp 2638 89
+ 1716 142
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1708 2648
imp 2649 89
imp 2650 89
imp 276 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 761 1932
imp 2660 89
all 2661
imp 2662 89
+ 1937 127
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 1929 2672
imp 2673 89
imp 2674 89
imp 276 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
* 1558 1
= 2684 5
imp 2685 89
all 2686
imp 2687 89
= 2609 786
imp 2689 89
all 2690
imp 2691 89
imp 2688 2692
imp 2683 2693
* 1701 1
= 2695 5
imp 2696 89
all 2697
imp 2698 89
+ 1701 1
= 2700 17
imp 2701 89
all 2702
imp 2703 89
imp 2699 2704
imp 868 2705
all 2706
spec 1513 786 2024
mp 2378 2708 2024
spec 2707 608 2709
spec 2694 5 2710
mp 2659 2711 2024
mp 2590 2712 2024
mp 2599 2635 2713
mp 2594 2595 2714
intro 2715
mp 2375 2024 2024
intro 2717
intro 2718
mp 2377 2024 2719
intro 2720
dne 2721
spec 2374 1 2722
mp 2277 2723 2024
mp 1391 2724 2024
subst 512 1 786 2725 2024
mp 2590 2716 2726
intro 2727
dne 2728
intro 2729
intro 2730
gen 2731
mp 2560 2586 2732
mp 2555 2024 2024
intro 2734
intro 2735
mp 2558 2733 2736
intro 2737
dne 2738
* 1073 17
= 2351 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 2554
imp 2554 2744
imp 2746 89
imp 2745 2747
imp 2277 1355
all 2749
* 2561 127
= 59 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 2565
imp 2565 2755
imp 2757 89
imp 2756 2758
imp 2759 89
imp 1499 2760
* 608 127
* 2762 17
= 59 2763
imp 2764 89
all 2765
imp 2766 89
= 59 2762
imp 2768 89
all 2769
imp 2770 89
imp 2767 2771
imp 2771 2767
imp 2773 89
imp 2772 2774
imp 2775 89
imp 1357 2776
all 2777
spec 1369 353 2024
spec 2778 5 2779
spec 2761 615 2780
= 2392 127
imp 2782 89
all 2783
imp 2784 89
= 2604 786
imp 2786 89
all 2787
imp 2788 89
spec 196 615 2024
= 2387 786
imp 2791 89
all 2792
imp 2793 89
= 2604 819
imp 2795 89
all 2796
imp 2797 89
= 2620 1558
imp 2799 89
all 2800
imp 2801 89
imp 2613 2628
imp 2802 2803
+ 1930 1
= 2805 17
imp 2806 89
all 2807
imp 2808 89
= 2805 5
imp 2810 89
all 2811
imp 2812 89
imp 123 2813
imp 2809 2814
all 2815
spec 140 1544 2024
spec 2816 786 2817
spec 2804 615 2818
mp 2798 2819 2024
= 761 2136
imp 2821 89
all 2822
imp 2823 89
+ 2141 127
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2133 2833
imp 2834 89
imp 2835 89
imp 276 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
= 2609 819
imp 2845 89
all 2846
imp 2847 89
imp 2688 2848
imp 2844 2849
spec 2707 615 2709
spec 2850 17 2851
mp 2126 2852 2024
mp 2785 2853 2024
mp 2794 2820 2854
mp 2789 2790 2855
intro 2856
subst 593 1 786 2725 2024
mp 2785 2857 2858
intro 2859
dne 2860
intro 2861
intro 2862
gen 2863
mp 2750 2781 2864
mp 2745 2024 2024
intro 2866
intro 2867
mp 2748 2865 2868
intro 2869
dne 2870
* 59 127
* 353 5
* 69 142
= 2874 1
* 5 127
* 1 2876
= 1 2740
= 2740 1
* 1 127
* 2880 5
* 5 142
* 2882 17
= 2883 1
* 1 163
* 5 161
= 2886 59
* 1 142
= 1075 2888
spec 66 127 2024
spec 2889 5 2890
refl 2885
law 2892
subst 2887 163 2876 2891 2893
* 2882 1
* 5 1075
= 2895 2896
spec 86 1 2024
spec 85 127 2898
spec 2897 5 2899
subst 2884 2885 2877 2894 2900
* 1 17
= 2740 2902
spec 2889 1 2890
refl 2873
law 2905
subst 2903 353 2880 2904 2906
subst 2879 2881 2877 2901 2907
subst 2878 2873 2877 2908 2906
* 64 127
* 5 17
* 2911 1
* 5 70
= 2912 2913
spec 85 5 2898
spec 2914 127 2915
= 2874 2888
= 70 2902
spec 66 5 2024
spec 2918 1 2919
refl 2872
law 2921
subst 2917 59 64 2920 2922
subst 2875 2910 2877 2916 2923
subst 2875 2877 2873 2909 2924
= 1 2874
= 184 819
imp 2927 89
all 2928
imp 2929 89
imp 2930 315
all 2931
all 2932
* 1544 5
s 2934
= 1568 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 464
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 89
imp 2933 2949
imp 2950 89
imp 2951 89
imp 276 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
+ 608 464
= 2961 142
= 1568 615
imp 2963 89
all 2964
imp 2965 89
imp 2966 1222
= 2221 464
imp 2968 89
all 2969
imp 2970 89
= 2301 786
= 1568 2136
imp 2973 89
all 2974
imp 2975 89
+ 2141 464
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 2133 2985
imp 2986 89
imp 2987 89
imp 276 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
* 59 615
= 2997 17
imp 2998 89
imp 1668 2999
imp 3000 89
imp 3001 89
imp 2326 3002
imp 3003 89
imp 3004 89
imp 2996 3005
imp 3006 89
imp 3007 89
imp 2972 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2971 3022
imp 3023 89
imp 2967 3024
imp 3025 89
= 2212 786
imp 3027 89
all 3028
imp 3029 89
imp 3030 1550
= 2293 608
imp 3032 89
all 3033
imp 3034 89
+ 1701 127
= 3036 819
= 1568 1609
imp 3038 89
all 3039
imp 3040 89
+ 1614 464
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
imp 3049 89
imp 1605 3050
imp 3051 89
imp 3052 89
imp 276 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
v n16
= 184 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 315
all 3067
all 3068
s 1598
* 3070 5
s 3071
= 658 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 142
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 89
imp 3069 3086
imp 3087 89
imp 3088 89
imp 276 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 1674
imp 3098 89
imp 3099 89
imp 3061 3100
imp 3101 89
imp 3102 89
imp 3037 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3035 3117
imp 3118 89
imp 3031 3119
imp 3120 89
+ 615 608
= 3122 464
= 2212 1746
imp 3124 89
all 3125
imp 3126 89
+ 1751 608
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3127 3133
imp 3134 89
imp 3135 89
imp 1743 3136
imp 3137 89
imp 3138 89
imp 276 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
= 761 1711
imp 3148 89
all 3149
imp 3150 89
+ 1716 127
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 1708 3160
imp 3161 89
imp 3162 89
imp 276 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
* 70 142
= 3172 127
imp 3171 3173
imp 2126 3174
imp 3147 3175
imp 3123 3176
imp 3121 3177
= 464 0
imp 2603 3179
+ 1606 127
= 3181 1558
v n17
= 184 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 315
all 3188
all 3189
s 1560
* 3191 5
s 3192
= 658 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 142
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3190 3207
imp 3208 89
imp 3209 89
imp 276 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
* 59 819
= 3219 17
imp 3220 89
imp 1668 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
imp 1597 3227
imp 3228 89
imp 3229 89
imp 3182 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 2599 3244
imp 3245 89
imp 3180 3246
imp 3247 89
+ 786 615
= 3249 608
= 1545 1711
imp 3251 89
all 3252
imp 3253 89
+ 1716 615
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 1708 3263
imp 3264 89
imp 3265 89
imp 276 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 2037 142
imp 2683 3275
imp 2161 3276
imp 3274 3277
imp 3250 3278
imp 3248 3279
all 3280
= 608 0
imp 2608 3282
+ 1569 127
= 3284 1701
= 1568 3072
imp 3286 89
all 3287
imp 3288 89
+ 3077 464
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 3069 3298
imp 3299 89
imp 3300 89
imp 276 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
v n18
= 184 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 315
all 3315
all 3316
s 3062
* 3318 5
s 3319
= 658 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 142
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3317 3334
imp 3335 89
imp 3336 89
imp 276 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
* 59 1558
= 3346 17
imp 3347 89
imp 1668 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 3309 3354
imp 3355 89
imp 3356 89
imp 3285 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 2692 3371
imp 3372 89
imp 3283 3373
imp 3374 89
+ 819 786
= 3376 615
* 59 608
= 3378 17
imp 2844 3379
imp 1634 3380
imp 2126 3381
imp 3377 3382
imp 3375 3383
all 3384
all 3385
= 2620 1701
imp 3387 89
all 3388
imp 3389 89
= 615 0
imp 3390 3391
= 2700 819
imp 3393 89
all 3394
imp 3395 89
+ 1598 127
= 3397 1606
= 1568 3193
imp 3399 89
all 3400
imp 3401 89
+ 3198 464
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 3190 3411
imp 3412 89
imp 3413 89
imp 276 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
v n19
= 184 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 315
all 3428
all 3429
s 3183
* 3431 5
s 3432
= 658 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 142
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 89
imp 3430 3447
imp 3448 89
imp 3449 89
imp 276 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
* 59 1701
= 3459 17
imp 3460 89
imp 1668 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 3422 3467
imp 3468 89
imp 3469 89
imp 3398 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3396 3484
imp 3485 89
imp 3392 3486
imp 3487 89
imp 1668 2998
imp 2326 3489
imp 2996 3490
imp 2972 3491
imp 3488 3492
all 3493
all 3494
all 3495
= 2805 1606
imp 3497 89
all 3498
imp 3499 89
imp 3500 1550
+ 1606 1
= 3502 1558
imp 3503 89
all 3504
imp 3505 89
+ 1560 127
= 3507 1569
= 1568 3320
imp 3509 89
all 3510
imp 3511 89
+ 3325 464
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3317 3521
imp 3522 89
imp 3523 89
imp 276 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
v n20
= 184 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 315
all 3538
all 3539
s 3310
* 3541 5
s 3542
= 658 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 142
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
imp 3556 89
imp 3540 3557
imp 3558 89
imp 3559 89
imp 276 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 1674
imp 3569 89
imp 3570 89
imp 3532 3571
imp 3572 89
imp 3573 89
imp 3508 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3506 3588
imp 3589 89
imp 3501 3590
imp 3591 89
imp 3097 1774
imp 3061 3593
imp 3037 3594
imp 3592 3595
all 3596
all 3597
all 3598
all 3599
+ 2134 1
= 3601 608
imp 3602 89
all 3603
imp 3604 89
imp 3605 1550
= 1552 1701
imp 3607 89
all 3608
imp 3609 89
= 1557 1598
= 1568 3433
imp 3612 89
all 3613
imp 3614 89
+ 3438 464
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3430 3624
imp 3625 89
imp 3626 89
imp 276 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 1677
imp 3636 89
imp 3637 89
imp 3611 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3610 3652
imp 3653 89
imp 3606 3654
imp 3655 89
= 1699 1558
imp 1597 1775
imp 3657 3658
imp 3656 3659
all 3660
all 3661
all 3662
all 3663
all 3664
spec 1784 142 2024
spec 3665 608 3666
spec 3600 127 3667
spec 3496 464 3668
spec 3386 17 3669
spec 3281 5 3670
spec 3178 1 3671
mp 3026 3672 2024
mp 2962 3673 2024
mp 2960 3674 2024
mp 2659 3675 2024
mp 2539 3676 2024
subst 2926 2872 17 3677 2922
imp 2539 2396
= 2293 464
imp 3680 89
all 3681
imp 3682 89
= 331 786
imp 3684 89
all 3685
imp 3686 89
= 331 819
imp 3688 89
all 3689
imp 3690 89
= 2387 5
imp 3692 89
all 3693
imp 3694 89
imp 868 2688
all 3696
imp 3695 3697
imp 3691 3698
spec 1868 615 2024
spec 3699 142 3700
= 331 260
imp 3702 89
all 3703
imp 3704 89
imp 1390 344
imp 3705 3706
imp 123 344
imp 340 3708
all 3709
spec 140 51 2024
spec 3710 260 3711
spec 3707 615 3712
spec 117 51 2024
mp 3705 3713 3714
mp 2273 2024 2024
intro 3716
intro 3717
mp 2283 2024 3718
intro 3719
dne 3720
mp 2273 3715 3721
mp 3687 3701 3722
mp 3683 3723 2024
spec 3679 17 3724
mp 2960 3725 2024
subst 2396 17 2872 3678 3726
subst 2396 2872 2873 2925 3727
mp 2744 2871 3728
mp 2554 2739 3729
mp 2550 2024 3730
intro 3731
gen 3732
mp 2541 2542 3733
intro 3734
dne 3735
mp 2546 2024 3736
intro 3737
gen 3738
mp 2541 2542 3739
intro 3740
dne 3741
mp 2515 2024 3742
intro 3743
gen 3744
mp 2510 2511 3745
intro 3746
dne 3747
intro 3748
intro 3749
intro 3750
intro 3751
intro 3752
intro 3753
gen 3754
gen 3755
gen 3756
gen 3757
gen 3758
mp 2000 2508 3759
intro 3760
imp 1668 89
all 3762
spec 913 17 2024
= 1075 17
imp 3765 89
all 3766
imp 3767 89
= 1075 5
imp 3769 89
all 3770
imp 3771 89
imp 1036 1989
imp 2030 3773
imp 1036 2190
imp 2515 3775
all 3776
spec 1267 127 2024
spec 3777 1 3778
spec 3774 5 3779
= 331 464
imp 3781 89
all 3782
imp 3783 89
= 761 2935
imp 3785 89
all 3786
imp 3787 89
+ 2940 127
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 2933 3797
imp 3798 89
imp 3799 89
imp 276 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 1989
imp 3784 3809
spec 1788 127 2024
spec 3810 1 3811
mp 459 3812 2024
mp 1668 3813 2024
mp 3772 3780 3814
= 658 2935
imp 3816 89
all 3817
imp 3818 89
+ 2940 142
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 2933 3828
imp 3829 89
imp 3830 89
imp 276 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 1668 1036
imp 3839 3840
imp 3808 1036
imp 1771 3842
all 3843
imp 2659 1857
all 3845
all 3846
imp 2456 3847
spec 1862 127 2024
spec 3848 17 3849
mp 147 3850 2024
spec 3844 1 3851
spec 3841 5 3852
mp 1668 3853 2024
mp 1538 3854 2024
mp 383 3815 3855
mp 3768 2024 3856
intro 3857
gen 3858
mp 3763 3764 3859
intro 3860
dne 3861
intro 3862
gen 3863
intro 3864
intro 3865
gen 3866
gen 3867
mp 1869 3761 3868
intro 3869
+ 819 464
= 184 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 315
all 3876
all 3877
s 1897
* 3879 5
s 3880
= 658 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 142
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3894 89
imp 3878 3895
imp 3896 89
imp 3897 89
imp 276 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
+ 1558 608
= 184 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 315
all 3912
all 3913
+ 786 142
s 3915
* 3916 5
s 3917
= 761 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 127
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 89
imp 3914 3932
imp 3933 89
imp 3934 89
imp 276 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 3772
+ 1701 608
= 184 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 315
all 3950
all 3951
+ 819 142
s 3953
* 3954 5
s 3955
= 761 3956
imp 3957 89
all 3958
imp 3959 89
* 1 3956
+ 3961 127
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3960 3967
imp 3968 89
imp 3969 89
imp 3952 3970
imp 3971 89
imp 3972 89
imp 276 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 1989
all 3982
+ 1606 608
= 184 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 315
all 3989
all 3990
+ 1558 142
s 3992
* 3993 5
s 3994
= 761 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 127
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 89
imp 3991 4009
imp 4010 89
imp 4011 89
imp 276 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 1013
all 4021
all 4022
imp 2539 4023
spec 1831 142 2024
spec 4024 17 4025
mp 2960 4026 2024
spec 3983 1 4027
spec 3944 5 4028
imp 607 315
all 4030
all 4031
* 398 5
s 4033
= 1568 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 464
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 89
imp 4032 4048
imp 4049 89
imp 4050 89
imp 276 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
= 1 571
refl 143
law 4061
subst 4060 143 127 2024 4062
subst 4059 127 143 4063 2024
mp 3906 4029 4064
mp 357 2024 4065
intro 4066
gen 4067
mp 146 2024 4068
intro 4069
dne 4070
intro 4071
intro 4072
gen 4073
gen 4074
intro 4075
gen 4076
gen 4077
mp 1863 3870 4078
intro 4079
+ 786 869
= 184 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 315
all 4086
all 4087
+ 608 657
s 4089
* 4090 5
s 4091
= 761 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 127
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 89
imp 4088 4106
imp 4107 89
imp 4108 89
imp 276 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 1013
all 4118
imp 1828 4119
all 4120
+ 615 0
= 184 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 315
all 4127
all 4128
+ 464 0
s 4130
* 4131 5
s 4132
= 761 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 127
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
imp 4146 89
imp 4129 4147
imp 4148 89
imp 4149 89
imp 276 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 1036
all 4159
ind 1828
imp 1185 1013
spec 1329 5 2024
spec 4162 1 4163
= 1568 1643
imp 4165 89
all 4166
imp 4167 89
+ 1648 464
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 1641 4177
imp 4178 89
imp 4179 89
imp 276 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 1668 1185
imp 4188 4189
imp 3808 119
imp 3839 4191
all 4192
spec 1542 17 2024
spec 4193 5 4194
spec 4190 1 4195
mp 1538 4196 2024
= 658 4034
imp 4198 89
all 4199
imp 4200 89
+ 4039 142
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 4209 89
imp 4032 4210
imp 4211 89
imp 4212 89
imp 276 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
+ 17 0
add0 17
law 4223
subst 4221 4222 17 4224 2024
mp 1485 4197 4225
mp 119 4164 4226
intro 4227
gen 4228
mp 4160 4161 4229
+ 819 615
= 184 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 315
all 4236
all 4237
+ 615 464
s 4239
* 4240 5
s 4241
= 761 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 127
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
imp 4255 89
imp 4238 4256
imp 4257 89
imp 4258 89
imp 276 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
s 148
* 4268 1
= 5 4269
imp 4270 89
imp 4267 4271
imp 4272 89
imp 4273 89
all 4274
s 1790
= 184 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 315
all 4281
all 4282
s 1799
* 4284 5
s 4285
= 761 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 127
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4283 4300
imp 4301 89
imp 4302 89
imp 276 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
s 4231
= 184 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 315
all 4317
all 4318
s 4240
* 4320 5
s 4321
= 761 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 127
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
imp 4319 4336
imp 4337 89
imp 4338 89
imp 276 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
+ 1558 786
= 184 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 315
all 4353
all 4354
* 4276 5
s 4356
= 761 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4355 4371
imp 4372 89
imp 4373 89
imp 276 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
s 1699
* 4383 1
= 5 4384
imp 4385 89
imp 4382 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4347 4391
spec 1495 150 2024
spec 4392 1 4393
+ 127 6
s 150
+ 142 183
= 4397 1
+ 5 127
+ 51 4399
= 1 4268
= 4268 1
+ 4399 51
+ 17 142
+ 4404 51
= 4405 1
+ 51 127
+ 5 4407
+ 17 331
+ 51 25
= 4409 4410
+ 127 8
+ 5 128
= 4412 4413
all 4414
spec 34 5 2024
spec 4415 51 4416
spec 4411 127 4417
+ 127 51
+ 5 4419
+ 142 51
+ 17 4421
= 4422 25
+ 1 142
= 143 4424
spec 15 127 2024
spec 4425 51 4426
refl 4420
law 4428
subst 4423 4419 4407 4427 4429
+ 4404 1
+ 17 143
= 4431 4432
= 174 4412
all 4434
spec 23 5 2024
spec 4435 127 4436
spec 4433 51 4437
subst 4406 4420 4408 4430 4438
subst 4406 4408 4400 4418 4439
s 4399
= 1 4405
+ 4399 0
s 4443
+ 4404 0
s 4445
= 4446 208
add0 4399
law 4448
refl 4444
law 4450
subst 4447 4443 4399 4449 4451
addS 4399 0
law 4453
subst 4406 4444 4441 4452 4454
refl 4403
law 4456
subst 4442 4403 4441 4455 4457
= 4268 208
spec 4425 5 4426
refl 4396
law 4461
subst 4459 150 4399 4460 4462
subst 4402 4441 4403 4458 4463
subst 4402 4403 4400 4440 4464
subst 4401 4396 4400 4465 4462
+ 51 5
+ 127 4467
+ 51 17
+ 142 4469
= 4470 1
+ 51 150
+ 51 148
= 4473 331
refl 4472
law 4475
subst 4474 150 4399 4460 4476
+ 142 331
+ 51 143
= 4478 4479
+ 464 8
+ 5 1885
= 4481 4482
all 4483
spec 34 127 2024
spec 4484 51 4485
spec 4480 5 4486
subst 4471 4472 4400 4477 4487
= 4397 143
= 183 1
+ 5 51
= 25 42
spec 15 5 2024
spec 4492 51 4493
+ 17 51
= 1 4495
= 4495 1
+ 5 0
s 4498
s 4222
= 4500 208
add0 5
law 4502
refl 4499
law 4504
subst 4501 4498 5 4503 4505
addS 5 0
law 4507
subst 4497 4499 6 4506 4508
refl 4491
law 4510
subst 4496 4491 6 4509 4511
subst 4490 4491 4467 4494 4512
refl 4395
law 4514
subst 4489 6 4467 4513 4515
subst 4398 4468 4400 4488 4516
subst 4398 4400 4396 4466 4517
subst 4221 4395 4396 4518 2024
mp 4311 4394 4519
refl 5
law 4521
subst 965 5 4269 2024 4522
* 1 4268
* 5 4383
= 4525 1
+ 2902 2888
+ 1 4527
* 4383 5
= 1 4529
= 4529 1
+ 51 4404
* 4532 1
+ 127 464
+ 51 4534
* 4535 5
= 4536 1
* 4404 1
+ 55 4538
* 4534 5
+ 262 4540
= 4541 1
+ 1 4538
+ 5 4540
= 4544 8
= 4540 1
+ 70 1075
+ 163 1040
= 4548 1
+ 2902 1075
+ 2876 1040
+ 2876 1
= 4551 4552
* 1 464
= 1042 4554
spec 66 142 2024
spec 4555 1 4556
refl 4550
law 4558
subst 4553 1075 2888 4557 4559
+ 1 1040
= 4548 4561
= 353 2880
spec 66 17 2024
spec 4563 1 4564
refl 4547
law 4566
subst 4562 70 2902 4565 4567
subst 4549 4550 4527 4560 4568
* 4534 1
+ 353 1042
= 4570 4571
* 2094 1
+ 1075 59
= 4573 4574
all 4575
spec 80 17 2024
spec 4576 142 4577
spec 4572 1 4578
subst 4546 4547 4527 4569 4579
refl 4543
law 4581
subst 4545 4538 4527 4580 4582
+ 1 4540
= 4541 4584
spec 56 1 2024
refl 4539
law 4587
subst 4585 55 1 4586 4588
subst 4542 4543 4528 4583 4589
* 4535 1
+ 55 4570
= 4591 4592
* 4467 1
+ 55 59
= 4594 4595
all 4596
spec 80 51 2024
spec 4597 4404 4598
spec 4593 1 4599
subst 4537 4539 4528 4590 4600
= 4529 64
= 4383 1
+ 4534 51
= 4604 1
+ 51 142
+ 17 4606
+ 127 331
+ 51 128
= 4608 4609
+ 142 8
+ 5 143
= 4611 4612
all 4613
spec 34 17 2024
spec 4614 51 4615
spec 4610 142 4616
+ 464 51
+ 127 4618
= 4619 128
+ 1 464
= 1885 4621
spec 15 142 2024
spec 4622 51 4623
refl 4422
law 4625
subst 4620 4421 4606 4624 4626
+ 4534 1
+ 127 1885
= 4628 4629
+ 2094 1
= 4631 4611
all 4632
spec 23 17 2024
spec 4633 142 4634
spec 4630 51 4635
subst 4605 4422 4607 4627 4636
subst 4605 4607 4532 4617 4637
s 4404
= 1 4604
+ 4534 0
s 4641
= 4642 208
add0 4404
law 4644
refl 4446
law 4646
subst 4643 4445 4404 4645 4647
addS 4404 0
law 4649
subst 4605 4446 4639 4648 4650
refl 4405
law 4652
subst 4640 4405 4639 4651 4653
= 4383 208
spec 4622 17 4623
refl 4268
law 4657
subst 4655 148 4404 4656 4658
subst 4603 4639 4405 4654 4659
subst 4603 4405 4532 4638 4660
refl 4269
law 4662
subst 4602 4268 4532 4661 4663
subst 4531 4533 4528 4601 4664
subst 4530 4269 4528 4665 4663
* 1 4532
* 5 4535
= 4668 1
* 1 4404
+ 52 4670
* 5 51
* 5 4534
+ 4672 4673
= 4674 1
+ 1 4670
+ 5 4673
= 4677 8
* 5 128
+ 2876 59
= 4679 4680
spec 74 1 2024
spec 73 17 4682
spec 4681 142 4683
refl 4676
law 4685
subst 4678 4670 4527 4684 4686
+ 1 4673
= 4674 4688
spec 53 1 2024
refl 4671
law 4691
subst 4689 52 1 4690 4692
subst 4675 4676 4528 4687 4693
* 5 331
+ 4672 59
= 4695 4696
spec 73 51 4682
spec 4697 4404 4698
subst 4669 4671 4528 4694 4699
= 4525 59
refl 4524
law 4702
subst 4701 4268 4532 4661 4703
subst 4526 4667 4528 4700 4704
subst 4526 4528 4269 4666 4705
= 1042 69
imp 4707 89
all 4708
imp 4709 89
imp 2030 4710
= 2186 69
imp 4712 89
all 4713
imp 4714 89
imp 2515 4715
all 4716
spec 364 127 2024
spec 4717 1 4718
spec 4711 4268 4719
imp 4382 1989
spec 4721 1 2024
mp 4267 4722 2024
mp 3772 4720 4723
subst 1989 4524 4269 4706 4724
subst 1989 4269 5 4523 4725
intro 4726
mp 4270 2024 2024
intro 4728
intro 4729
mp 4272 2024 4730
intro 4731
dne 4732
mp 4270 4727 4733
intro 4734
mp 4267 2024 2024
intro 4736
intro 4737
mp 4272 2024 4738
intro 4739
dne 4740
mp 4267 4735 4741
intro 4742
mp 4273 4743 2024
mp 3768 2024 4744
intro 4745
gen 4746
mp 4275 4520 4747
intro 4748
dne 4749
intro 4750
gen 4751
intro 4752
gen 4753
mp 4121 4230 4754
intro 4755
gen 4756
gen 4757
mp 1832 4080 4758
intro 4759
= 17 208
imp 4761 89
all 4762
spec 437 5 2024
mp 340 4764 2024
= 17 58
imp 4766 89
imp 868 4767
imp 4768 89
imp 4769 89
all 4770
= 184 659
imp 4772 89
all 4773
imp 4774 89
imp 4775 315
all 4776
all 4777
s 398
* 4779 5
s 4780
= 658 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 142
= 17 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
imp 4794 89
imp 4778 4795
imp 4796 89
imp 4797 89
imp 276 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
spec 1495 1 2024
spec 1494 5 4807
subst 4059 17 208 2024 2024
mp 4806 4808 4809
spec 1098 1 2024
= 1073 1
refl 17
law 4813
subst 945 17 58 2024 4814
= 1073 64
refl 353
law 4817
subst 4816 127 6 2024 4818
subst 4812 58 17 4815 4819
mp 354 4811 4820
intro 4821
intro 4822
mp 4766 2024 2024
intro 4824
intro 4825
mp 4768 2024 4826
intro 4827
dne 4828
mp 4766 4823 4829
intro 4830
mp 868 2024 2024
intro 4832
intro 4833
mp 4768 2024 4834
intro 4835
dne 4836
mp 868 4831 4837
intro 4838
mp 4769 4839 2024
mp 1100 2024 4840
intro 4841
gen 4842
mp 4771 4810 4843
intro 4844
dne 4845
mp 357 2024 4846
intro 4847
gen 4848
mp 4763 4765 4849
intro 4850
dne 4851
intro 4852
intro 4853
gen 4854
gen 4855
mp 1789 4760 4856
intro 4857
mp 1695 2024 2024
intro 4859
intro 4860
mp 1697 2024 4861
intro 4862
dne 4863
spec 1554 127 2024
mp 1700 4865 2024
intro 4866
mp 1556 4864 4867
* 69 464
= 4869 127
* 448 608
= 4871 142
* 1169 615
= 4873 464
* 464 142
* 4875 786
= 4876 608
* 608 464
* 4878 819
= 4879 1
= 2620 1572
imp 4881 89
all 4882
imp 4883 89
+ 1577 819
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 1567 4893
imp 4894 89
imp 4895 89
imp 276 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 2805 3072
imp 4905 89
all 4906
imp 4907 89
+ 3077 1558
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
imp 4916 89
imp 3069 4917
imp 4918 89
imp 4919 89
imp 276 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 761 3072
imp 4929 89
all 4930
imp 4931 89
+ 3077 127
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
imp 3069 4941
imp 4942 89
imp 4943 89
imp 276 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
= 615 1
imp 4952 4953
imp 4928 4954
= 761 3193
imp 4956 89
all 4957
imp 4958 89
+ 3198 127
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 3190 4968
imp 4969 89
imp 4970 89
imp 276 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 119
imp 3218 4980
all 4981
spec 1542 1558 2024
spec 4982 608 4983
spec 4955 17 4984
mp 4904 4985 2024
mp 1597 4986 2024
refl 608
law 4988
subst 2205 608 17 4987 4989
* 4554 819
= 4991 127
= 2604 1609
imp 4993 89
all 4994
imp 4995 89
+ 1614 786
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 1605 5005
imp 5006 89
imp 5007 89
imp 276 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
= 761 1572
imp 5017 89
all 5018
imp 5019 89
+ 1577 127
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 89
imp 1567 5029
imp 5030 89
imp 5031 89
imp 276 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
= 608 1
imp 5040 5041
imp 4904 5042
imp 4952 119
imp 3097 5044
all 5045
spec 1542 819 2024
spec 5046 464 5047
spec 5043 5 5048
mp 5016 5049 2024
mp 1634 5050 2024
refl 464
law 5052
subst 2079 464 5 5051 5053
* 70 819
= 5055 127
= 1545 1932
imp 5057 89
all 5058
imp 5059 89
+ 1937 615
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 1929 5069
imp 5070 89
imp 5071 89
imp 276 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 2604 2136
imp 5081 89
all 5082
imp 5083 89
+ 2141 786
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 2133 5093
imp 5094 89
imp 5095 89
imp 276 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
= 464 1
imp 2844 5105
imp 5104 5106
= 761 1609
imp 5108 89
all 5109
imp 5110 89
+ 1614 127
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 89
imp 1605 5120
imp 5121 89
imp 5122 89
imp 276 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 119
imp 1634 5132
all 5133
spec 1542 615 2024
spec 5134 142 5135
spec 5107 1 5136
mp 5080 5137 2024
= 1557 4231
+ 1 786
= 4424 5140
= 142 786
imp 5141 5142
= 4621 13
= 464 5
imp 5144 5145
all 5146
spec 46 127 2024
spec 5147 615 5148
spec 5143 819 5149
= 3992 1
= 1 4348
refl 4231
law 5153
subst 5152 4231 1558 2024 5154
subst 5151 1558 4231 5155 2024
mp 5139 5150 5156
subst 4221 127 615 5157 2024
mp 2683 5138 5158
refl 142
law 5160
subst 1874 142 1 5159 5161
subst 5056 1 142 5162 2024
subst 4992 5 464 5054 5163
subst 4880 17 608 4990 5164
intro 5165
mp 1670 2024 2024
intro 5167
intro 5168
mp 1672 2024 5169
intro 5170
dne 5171
mp 1670 5166 5172
intro 5173
mp 1668 2024 2024
intro 5175
intro 5176
mp 1672 2024 5177
intro 5178
dne 5179
mp 1668 5174 5180
intro 5181
mp 1673 2024 2024
intro 5183
intro 5184
mp 1675 2024 5185
intro 5186
dne 5187
mp 1673 5182 5188
intro 5189
mp 1634 2024 2024
intro 5191
intro 5192
mp 1675 2024 5193
intro 5194
dne 5195
mp 1634 5190 5196
intro 5197
mp 1676 2024 2024
intro 5199
intro 5200
mp 1678 2024 5201
intro 5202
dne 5203
mp 1676 5198 5204
intro 5205
mp 1597 2024 2024
intro 5207
intro 5208
mp 1678 2024 5209
intro 5210
dne 5211
mp 1597 5206 5212
intro 5213
mp 1679 2024 2024
intro 5215
intro 5216
mp 1681 2024 5217
intro 5218
dne 5219
mp 1679 5214 5220
intro 5221
mp 1559 2024 2024
intro 5223
intro 5224
mp 1681 2024 5225
intro 5226
dne 5227
mp 1559 5222 5228
intro 5229
mp 1682 5230 2024
mp 4877 2024 5231
intro 5232
gen 5233
mp 1684 2024 5234
intro 5235
dne 5236
mp 4874 2024 5237
intro 5238
gen 5239
mp 1687 2024 5240
intro 5241
dne 5242
mp 4872 2024 5243
intro 5244
gen 5245
mp 1690 2024 5246
intro 5247
dne 5248
mp 4870 2024 5249
intro 5250
gen 5251
mp 1693 4868 5252
intro 5253
dne 5254
intro 5255
intro 5256
intro 5257
intro 5258
intro 5259
gen 5260
gen 5261
gen 5262
gen 5263
gen 5264
gen 5265
gen 5266
mp 1785 4858 5267
intro 5268
= 184 1544
imp 5270 89
all 5271
imp 5272 89
imp 5273 315
all 5274
all 5275
s 659
* 5277 5
s 5278
= 658 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 142
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 89
imp 5276 5293
imp 5294 89
imp 5295 89
imp 276 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
= 761 5279
imp 5305 89
all 5306
imp 5307 89
+ 5284 127
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 5276 5317
imp 5318 89
imp 5319 89
imp 276 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 119
imp 5304 5329
all 5330
all 5331
imp 1542 5332
all 5333
= 658 263
imp 5335 89
all 5336
imp 5337 89
+ 268 142
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5346 89
imp 318 5347
imp 5348 89
imp 5349 89
imp 276 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 1425 119
imp 5358 5359
all 5360
all 5361
ind 1542
spec 1426 1 2024
mp 1425 5364 2024
refl 1
law 5366
subst 1392 1 51 5365 5367
spec 1426 5 2024
mp 5358 5369 2024
subst 1185 51 1 5368 5370
intro 5371
intro 5372
gen 5373
gen 5374
mp 5362 5363 5375
= 17 403
imp 5377 89
imp 1668 5378
imp 5379 89
imp 5380 89
all 5381
= 184 1744
imp 5383 89
all 5384
imp 5385 89
imp 5386 315
all 5387
all 5388
s 869
* 5390 5
s 5391
= 761 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 127
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5405 89
imp 5389 5406
imp 5407 89
imp 5408 89
imp 276 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
= 5 667
imp 5418 89
imp 3808 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5417 5424
spec 1495 17 2024
spec 5425 5 5426
mp 5304 5427 2024
= 17 667
imp 5429 89
imp 3808 5430
imp 5431 89
imp 5432 89
all 5433
= 658 5392
imp 5435 89
all 5436
imp 5437 89
+ 5397 142
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 5389 5447
imp 5448 89
imp 5449 89
imp 276 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 184 1709
imp 5459 89
all 5460
imp 5461 89
imp 5462 315
all 5463
all 5464
s 1544
* 5466 5
s 5467
= 761 5468
imp 5469 89
all 5470
imp 5471 89
* 1 5468
+ 5473 127
= 17 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5472 5479
imp 5480 89
imp 5481 89
imp 5465 5482
imp 5483 89
imp 5484 89
imp 276 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
* 659 1
= 5 5494
imp 5495 89
imp 2539 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5493 5501
spec 1495 127 2024
spec 5502 5 5503
mp 5458 5504 2024
= 127 17
= 142 1
* 659 17
= 5508 1
mp 5429 2024 2024
intro 5510
intro 5511
mp 5431 2024 5512
intro 5513
dne 5514
subst 945 17 667 5515 4814
= 5508 5494
imp 2539 1185
imp 1922 5518
imp 3171 119
imp 2659 5520
all 5521
spec 5522 5 2024
spec 5519 1 5523
= 127 664
imp 5525 89
imp 3839 5526
mp 3839 2024 2024
intro 5528
intro 5529
mp 5527 2024 5530
intro 5531
dne 5532
mp 3839 5524 5533
mp 3808 2024 2024
intro 5535
intro 5536
mp 5431 2024 5537
intro 5538
dne 5539
mp 3808 5534 5540
refl 664
law 5542
subst 5517 5 1 5541 5543
subst 5509 667 17 5516 5544
mp 5525 2024 2024
intro 5546
intro 5547
mp 5527 2024 5548
intro 5549
dne 5550
subst 5507 664 17 5545 5551
mp 5506 2024 5552
intro 5553
gen 5554
mp 5434 5505 5555
intro 5556
dne 5557
mp 37 2024 5558
intro 5559
gen 5560
mp 5382 5428 5561
intro 5562
dne 5563
intro 5564
intro 5565
gen 5566
gen 5567
intro 5568
gen 5569
mp 5334 5376 5570
mp 1543 5269 5571
intro 5572
= 128 183
imp 5574 89
all 5575
imp 5576 89
imp 1013 5577
imp 1451 5578
all 5579
imp 1511 5580
all 5581
= 25 0
imp 5583 89
all 5584
imp 5585 89
imp 1036 5586
imp 1425 5587
all 5588
ind 1511
= 70 51
imp 5591 89
all 5592
imp 5593 89
= 261 17
imp 5595 89
all 5596
imp 5597 89
imp 1391 965
imp 512 5599
all 5600
imp 5601 89
imp 5598 5602
imp 5603 89
spec 1400 5 2024
mp 5604 5605 2024
subst 1013 1 51 5365 2024
mp 5594 5606 5607
intro 5608
dne 5609
intro 5610
intro 5611
gen 5612
mp 5589 5590 5613
= 5 403
imp 5615 89
imp 1668 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5328 5621
spec 1495 5 2024
spec 5622 1 5623
mp 1451 5624 2024
= 143 398
imp 5626 89
all 5627
imp 5628 89
= 1075 398
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
= 128 398
imp 5635 89
all 5636
imp 5637 89
imp 731 2456
imp 2100 5639
spec 2465 17 2466
spec 5640 183 5641
imp 1989 2100
imp 1668 5643
spec 5644 1 2024
mp 1485 5645 2024
= 1075 4033
imp 5647 89
all 5648
imp 5649 89
imp 5650 3772
imp 3772 5650
imp 5652 89
imp 5651 5653
= 59 657
imp 5655 89
all 5656
imp 5657 89
imp 5658 1331
imp 468 5659
all 5660
= 59 659
imp 5662 89
all 5663
imp 5664 89
imp 5665 1331
imp 383 5666
all 5667
* 657 17
= 59 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 383
imp 383 5673
imp 5675 89
imp 5674 5676
imp 5677 89
imp 5668 5678
= 59 869
imp 5680 89
all 5681
imp 5682 89
imp 5683 1331
imp 383 5684
all 5685
= 59 5508
imp 5687 89
all 5688
imp 5689 89
imp 5690 383
imp 383 5690
imp 5692 89
imp 5691 5693
imp 5694 89
imp 5686 5695
all 5696
spec 1507 183 2024
spec 5697 1 5698
spec 5679 127 5699
= 1042 657
imp 5701 89
all 5702
imp 5703 89
mp 1877 2024 2024
intro 5705
intro 5706
mp 1879 2024 5707
intro 5708
dne 5709
spec 1876 1 5710
mp 468 5711 2024
mp 1391 5712 2024
subst 5665 1 142 5713 2024
mp 5704 2024 5714
intro 5715
dne 5716
intro 5717
intro 5718
gen 5719
mp 5661 5700 5720
mp 5651 2024 2024
intro 5722
intro 5723
mp 5654 5721 5724
intro 5725
dne 5726
subst 1989 5 1486 2024 2024
mp 5650 5727 5728
mp 3772 5646 5729
mp 147 5642 5730
spec 117 17 2024
mp 5638 5731 5732
mp 5629 2024 5733
intro 5734
= 183 0
imp 5736 89
imp 207 2456
imp 1989 5738
spec 1373 127 2024
spec 5739 183 5740
mp 5633 5741 2024
nz 17
law 5743
mp 5737 5742 5744
mp 5629 2024 5745
intro 5746
mp 5634 5735 5747
intro 5748
dne 5749
intro 5750
mp 1487 2024 2024
intro 5752
intro 5753
mp 1489 2024 5754
intro 5755
dne 5756
mp 1487 5751 5757
intro 5758
mp 1485 2024 2024
intro 5760
intro 5761
mp 1489 2024 5762
intro 5763
dne 5764
mp 1485 5759 5765
intro 5766
mp 1490 5767 2024
mp 5629 2024 5768
intro 5769
gen 5770
mp 1492 5625 5771
intro 5772
dne 5773
intro 5774
intro 5775
gen 5776
intro 5777
gen 5778
mp 5582 5614 5779
intro 5780
gen 5781
mp 1514 5573 5782
intro 5783
imp 1319 383
imp 383 1319
imp 5786 89
imp 5785 5787
imp 468 1331
imp 383 5789
all 5790
* 127 142
= 59 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 512
imp 512 5796
imp 5798 89
imp 5797 5799
imp 5800 89
imp 5791 5801
= 59 161
imp 5803 89
all 5804
imp 5805 89
imp 5806 593
imp 593 5806
imp 5808 89
imp 5807 5809
imp 5810 89
imp 1357 5811
all 5812
spec 1369 5 2024
spec 5813 17 5814
spec 5802 1 5815
mp 1499 5816 2024
mp 5785 2024 2024
intro 5818
intro 5819
mp 5788 5817 5820
intro 5821
dne 5822
spec 4563 5 4564
subst 1036 69 2911 5824 2024
mp 1319 5823 5825
intro 5826
mp 1500 2024 5827
= 1 448
refl 69
law 5830
subst 5829 69 2911 5824 5831
= 70 127
imp 5833 89
all 5834
imp 5835 89
= 70 163
imp 5837 89
all 5838
imp 5839 89
imp 5836 5840
spec 364 1 2024
spec 363 5 5842
spec 5841 17 5843
mp 383 5844 2024
subst 1036 2911 69 5832 5845
intro 5846
mp 1501 5828 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
mp 1508 5784 5853
intro 5854
imp 5382 89
= 127 667
imp 5857 89
imp 3808 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
s 5508
= 7 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 5
= 127 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 89
all 5878
= 464 288
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 286 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
all 5889
spec 435 5 2024
spec 5890 1 5891
spec 433 127 5892
= 142 5494
imp 5894 89
imp 2539 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
spec 5898 1 2024
= 142 269
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 267 5906
imp 5907 89
= 608 288
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 286 5913
imp 5914 89
= 608 307
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 305 5920
imp 5921 89
imp 5915 5922
imp 1638 5923
all 5924
all 5925
= 184 1643
imp 5927 89
all 5928
imp 5929 89
+ 1648 17
= 142 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
imp 5938 89
imp 5926 5939
imp 5940 89
imp 5941 89
imp 5908 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
spec 3806 17 2024
* 51 17
s 5949
= 261 5950
imp 5951 89
all 5952
imp 5953 89
* 1 5950
+ 5955 51
= 127 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5954 5961
imp 5962 89
* 299 142
s 5964
= 298 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 296
= 464 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
imp 843 5978
imp 1455 5979
all 5980
all 5981
imp 5982 5878
imp 5983 89
imp 5984 89
imp 5963 5985
imp 5986 89
spec 5945 5 2024
mp 5963 2024 2024
= 761 1744
imp 5990 89
all 5991
imp 5992 89
= 7 480
imp 5994 89
all 5995
imp 5996 89
* 1 480
+ 5998 5
= 608 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
+ 4034 1
* 4779 464
s 6008
= 6007 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 4033
= 608 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
imp 6006 6022
imp 5993 6023
* 299 608
s 6025
= 298 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 296
= 615 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
imp 624 6039
imp 5462 6040
all 6041
spec 6042 5 2024
spec 6024 1 6043
= 2221 1544
imp 6045 89
all 6046
imp 6047 89
= 2293 5
imp 6049 89
all 6050
imp 6051 89
= 761 5
imp 6053 89
all 6054
imp 6055 89
imp 6052 6056
imp 2292 6057
= 658 17
imp 6059 89
all 6060
imp 6061 89
= 658 5
imp 6063 89
all 6064
imp 6065 89
imp 123 6066
imp 6062 6067
all 6068
spec 140 6 2024
spec 6069 608 6070
spec 6058 869 6071
mp 1455 6072 2024
spec 117 608 2024
mp 6048 6073 6074
mp 5273 6044 6075
mp 843 6076 2024
intro 6077
intro 6078
gen 6079
gen 6080
mp 5982 2024 6081
mp 5877 6082 2024
intro 6083
mp 5984 5989 6084
intro 6085
mp 5987 5988 6086
intro 6087
mp 5947 5948 6088
intro 6089
mp 3808 2024 6090
+ 1460 1
* 5277 17
s 6093
= 6092 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 1459
= 127 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
= 658 6094
imp 6108 89
all 6109
imp 6110 89
+ 6099 142
= 127 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6111 6117
imp 6118 89
* 5390 127
s 6120
= 1568 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 464
= 142 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
= 7 6121
imp 6135 89
all 6136
imp 6137 89
+ 6126 5
= 142 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 6146 5507
imp 6134 6147
* 5466 142
s 6149
= 184 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 17
= 464 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
= 7 6150
imp 6164 89
all 6165
imp 6166 89
+ 6155 5
= 464 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
imp 6175 119
imp 6163 6176
all 6177
= 184 480
imp 6179 89
all 6180
imp 6181 89
+ 5998 17
= 608 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6006 119
imp 6190 6191
all 6192
all 6193
= 615 558
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 556 6199
imp 6200 89
= 615 713
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 712 6206
imp 6207 89
imp 6208 119
imp 6201 6209
all 6210
all 6211
all 6212
spec 726 17 2024
spec 6213 5 6214
spec 6194 657 6215
spec 6178 127 6216
spec 6148 667 6217
mp 6119 6218 2024
= 1568 659
imp 6220 89
all 6221
imp 6222 89
= 2212 869
imp 6224 89
all 6225
imp 6226 89
* 869 127
s 6228
= 7 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 5
= 142 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
+ 1643 1
= 6243 6121
imp 6244 89
all 6245
imp 6246 89
+ 6126 1642
= 142 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6242 6255
imp 6227 6256
imp 5273 5979
all 6258
spec 6259 142 2024
spec 6257 1 6260
spec 107 657 2024
mp 6223 6261 6262
mp 5877 6263 2024
mp 6107 6219 6264
mp 5857 6091 6265
intro 6266
mp 5860 5901 6267
intro 6268
mp 5900 2024 6269
intro 6270
gen 6271
mp 5879 5893 6272
intro 6273
dne 6274
intro 6275
mp 1439 2024 2024
intro 6277
intro 6278
mp 1441 2024 6279
intro 6280
dne 6281
mp 1439 6276 6282
intro 6283
mp 876 2024 2024
intro 6285
intro 6286
mp 1441 2024 6287
intro 6288
dne 6289
mp 876 6284 6290
intro 6291
mp 1442 2024 2024
intro 6293
intro 6294
mp 1444 2024 6295
intro 6296
dne 6297
mp 1442 6292 6298
intro 6299
mp 276 2024 2024
intro 6301
intro 6302
mp 1444 2024 6303
intro 6304
dne 6305
mp 276 6300 6306
intro 6307
mp 1445 6308 2024
mp 5863 2024 6309
intro 6310
gen 6311
mp 1447 2024 6312
intro 6313
dne 6314
mp 5856 2024 6315
intro 6316
gen 6317
mp 1450 2024 6318
intro 6319
dne 6320
intro 6321
gen 6322
gen 6323
mp 1496 5855 6324
intro 6325
= 5 51
= 17 51
= 658 5950
imp 6329 89
all 6330
imp 6331 89
+ 5955 142
= 127 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
= 7 5950
imp 6341 89
all 6342
imp 6343 89
+ 5955 5
= 127 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6344 6350
imp 6351 89
= 127 1
imp 6352 6353
imp 6340 6354
* 51 127
s 6356
= 184 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 17
= 142 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
= 7 6357
imp 6371 89
all 6372
imp 6373 89
+ 6362 5
= 142 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6374 6380
imp 6381 89
imp 6382 119
imp 6370 6383
all 6384
= 608 558
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 556 6390
imp 6391 89
= 608 713
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 712 6397
imp 6398 89
imp 6399 119
imp 6392 6400
all 6401
all 6402
all 6403
spec 726 5 2024
spec 6404 1 6405
spec 724 0 6406
spec 6385 17 6407
spec 6355 51 6408
mp 1413 6409 2024
mp 276 6410 2024
intro 6411
mp 1413 2024 2024
intro 6413
intro 6414
mp 1415 2024 6415
intro 6416
dne 6417
mp 1413 6412 6418
intro 6419
mp 318 2024 2024
intro 6421
intro 6422
mp 1415 2024 6423
intro 6424
dne 6425
mp 318 6420 6426
intro 6427
mp 1416 2024 2024
intro 6429
intro 6430
mp 1418 2024 6431
intro 6432
dne 6433
mp 1416 6428 6434
intro 6435
mp 1418 2024 6303
intro 6437
dne 6438
mp 276 6436 6439
intro 6440
mp 1419 6441 2024
mp 6328 2024 6442
intro 6443
gen 6444
mp 1421 2024 6445
intro 6446
dne 6447
mp 6327 2024 6448
intro 6449
gen 6450
mp 1424 2024 6451
intro 6452
dne 6453
intro 6454
gen 6455
mp 1427 6326 6456
intro 6457
= 51 1
imp 6459 89
imp 1390 6460
spec 204 51 2024
spec 6461 1 6462
mp 1390 2024 2024
intro 6464
intro 6465
mp 1397 2024 6466
intro 6467
dne 6468
mp 1390 6463 6469
subst 1392 1 51 2024 5367
mp 6459 6470 6471
intro 6472
spec 1385 1 2024
mp 1342 6474 2024
mp 1331 6473 6475
intro 6476
intro 6477
gen 6478
mp 1401 6458 6479
intro 6480
spec 1383 1 2024
spec 1382 51 6482
mp 1342 6483 2024
spec 97 1 2024
mp 97 6484 6485
intro 6486
gen 6487
mp 1386 6481 6488
intro 6489
imp 964 89
imp 379 1185
imp 136 6492
spec 229 5 2024
spec 6493 1 6494
imp 207 136
imp 1013 6496
spec 1373 5 2024
spec 6497 1 6498
mp 1036 6499 2024
mp 207 6500 2024
mp 123 6495 6501
spec 1373 1 2024
spec 1372 5 6503
mp 383 6504 2024
mp 6491 6505 2024
mp 219 6502 6506
mp 119 2024 6507
intro 6508
subst 965 5 0 2024 4522
subst 119 0 5 6510 2024
intro 6511
= 48 17
imp 6513 89
all 6514
imp 6515 89
spec 1379 5 2024
subst 512 1 0 2024 2024
mp 6516 6517 6518
mp 964 6512 6519
subst 1392 1 5 6520 5367
mp 119 2024 6521
intro 6522
mp 207 6509 6523
intro 6524
dne 6525
mp 119 2024 6526
intro 6527
subst 1392 1 0 2024 5367
subst 1185 0 1 6529 2024
intro 6530
spec 1379 1 2024
subst 383 5 0 2024 2024
mp 1378 6532 6533
mp 206 6531 6534
mp 119 2024 6535
intro 6536
mp 6491 6528 6537
intro 6538
dne 6539
intro 6540
intro 6541
gen 6542
gen 6543
mp 1384 6490 6544
intro 6545
spec 49 1 2024
* 0 5
= 1 6548
refl 48
law 6550
subst 6549 48 5 2024 6551
subst 1185 48 0 6547 6552
mp 964 2024 6553
intro 6554
gen 6555
mp 1377 2024 6556
intro 6557
dne 6558
intro 6559
gen 6560
mp 1380 6546 6561
intro 6562
+ 163 1
= 6564 17
imp 6565 89
all 6566
imp 6567 89
= 128 163
imp 6569 89
all 6570
imp 6571 89
= 143 161
imp 6573 89
all 6574
imp 6575 89
= 162 5
imp 6577 89
all 6578
imp 6579 89
imp 6580 731
imp 6576 6581
imp 123 2456
imp 1889 6583
all 6584
spec 140 17 2024
spec 6585 70 6586
spec 6582 5 6587
= 143 1073
imp 6589 89
all 6590
imp 6591 89
imp 344 6592
spec 374 17 2024
spec 6593 1 6594
= 0 1
imp 6596 89
imp 6597 344
imp 112 6598
spec 225 0 2024
spec 6599 1 6600
spec 112 1 2024
mp 112 6601 6602
refl 0
law 6604
subst 206 0 1 2024 6605
mp 206 2024 6606
intro 6607
mp 6597 6603 6608
mp 344 6595 6609
mp 6572 6588 6610
= 163 1
imp 6612 6580
spec 125 70 2024
spec 6613 5 6614
mp 1033 6615 2024
mp 6568 6611 6616
intro 6617
* 17 0
mul0 17
law 6620
= 163 353
refl 70
law 6623
subst 6622 1 0 2024 6624
subst 6612 6619 0 6621 6625
= 1 163
subst 6627 70 5 2024 6624
subst 1185 70 0 6626 6628
mp 964 2024 6629
intro 6630
mp 207 6618 6631
mp 132 2024 6632
intro 6633
gen 6634
mp 1035 2024 6635
intro 6636
dne 6637
intro 6638
intro 6639
gen 6640
gen 6641
mp 1374 6563 6642
intro 6643
* 17 51
spec 53 17 2024
= 59 163
imp 6647 89
all 6648
imp 6649 89
imp 512 1342
imp 383 6651
all 6652
imp 6653 89
imp 1338 6654
imp 6655 89
imp 6656 89
imp 97 6657
imp 6658 89
= 55 127
imp 6660 89
all 6661
imp 6662 89
imp 593 1342
imp 512 6664
all 6665
imp 6666 89
imp 6663 6667
imp 6668 89
imp 6669 89
imp 1338 6670
imp 6671 89
= 59 1169
imp 6673 89
all 6674
imp 6675 89
* 142 51
= 59 6677
imp 6678 89
all 6679
imp 6680 89
imp 6676 6681
imp 5806 6682
imp 6672 6683
= 55 142
imp 6685 89
all 6686
imp 6687 89
imp 468 1342
imp 593 6689
all 6690
imp 6691 89
imp 6688 6692
imp 6693 89
imp 6694 89
imp 6663 6695
imp 6696 89
= 59 6645
imp 6698 89
all 6699
imp 6700 89
imp 1314 6701
imp 1319 6702
imp 6697 6703
all 6704
imp 1295 593
imp 468 6706
all 6707
imp 6708 89
imp 1287 6709
imp 6710 89
imp 6711 89
imp 1291 6712
imp 6713 89
imp 1309 1319
imp 1314 6715
imp 6714 6716
all 6717
all 6718
spec 1326 1 2024
spec 1325 5 6720
spec 6719 51 6721
spec 6705 17 6722
spec 6684 1 6723
spec 1353 1 2024
spec 1352 5 6725
mp 1357 6726 2024
mp 6659 6724 6727
= 2902 70
spec 6648 17 2024
subst 6627 70 2902 4565 6624
mp 6729 6730 6731
intro 6732
mp 6650 6728 6733
mp 1361 6734 2024
subst 1036 6645 17 6646 6735
intro 6736
mp 1362 2024 6737
= 70 142
imp 6739 89
all 6740
imp 6741 89
= 70 1073
imp 6743 89
all 6744
imp 6745 89
imp 6742 6746
spec 363 17 5842
spec 6747 5 6748
mp 512 6749 2024
intro 6750
mp 1363 6738 6751
intro 6752
intro 6753
gen 6754
gen 6755
gen 6756
mp 1370 6644 6757
intro 6758
spec 97 5 2024
mp 1338 2024 6760
mp 97 2024 6485
spec 1329 1 2024
spec 1328 51 6763
imp 593 1355
spec 6765 1 2024
mp 512 6766 2024
mp 383 6767 2024
mp 1331 6764 6768
intro 6769
intro 6770
gen 6771
mp 1345 6762 6772
intro 6773
mp 1348 6761 6774
intro 6775
intro 6776
gen 6777
gen 6778
mp 1354 6759 6779
intro 6780
spec 92 5 2024
subst 1013 5 1 2024 6782
intro 6783
gen 6784
gen 6785
mp 1330 6781 6786
intro 6787
* 127 608
= 59 6789
imp 6790 89
all 6791
imp 6792 89
* 127 464
= 59 6794
imp 6795 89
all 6796
imp 6797 89
* 142 615
= 59 6799
imp 6800 89
all 6801
imp 6802 89
* 142 608
= 59 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 383
imp 6803 6809
all 6810
imp 6811 89
imp 6798 6812
imp 6813 89
imp 6814 89
imp 6793 6815
imp 6816 89
imp 6817 89
all 6818
* 464 786
= 59 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 984
all 6825
imp 6826 89
imp 383 6827
imp 6828 89
imp 6829 89
imp 6803 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
spec 1262 2882 2024
spec 6835 2876 6836
= 70 5792
imp 6838 89
all 6839
imp 6840 89
= 353 6794
imp 6842 89
all 6843
imp 6844 89
= 353 6789
imp 6846 89
all 6847
imp 6848 89
mp 6814 2024 2024
intro 6850
intro 6851
mp 6816 2024 6852
intro 6853
dne 6854
mp 6811 2024 2024
intro 6856
intro 6857
mp 6813 6855 6858
intro 6859
dne 6860
spec 6810 17 6861
= 1305 1305
spec 6847 464 2024
refl 1305
law 6865
mp 6863 6864 6866
intro 6867
mp 6849 6862 6868
= 1310 1310
spec 6843 142 2024
refl 1310
law 6872
mp 6870 6871 6873
intro 6874
mp 6845 6869 6875
* 142 464
= 353 6877
imp 6878 89
all 6879
imp 6880 89
= 70 6877
imp 6882 89
all 6883
imp 6884 89
imp 1013 3772
imp 1100 6886
all 3774
spec 1267 17 2024
spec 6888 5 6889
spec 6887 5792 6890
= 353 6804
imp 6892 89
all 6893
imp 6894 89
= 353 6799
imp 6896 89
all 6897
imp 6898 89
* 464 615
= 59 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 512
imp 6824 6905
= 70 6804
imp 6907 89
all 6908
imp 6909 89
all 6906
imp 6911 89
imp 6910 6912
= 70 6799
imp 6914 89
all 6915
imp 6916 89
imp 6913 89
imp 6918 89
imp 6917 6919
mp 6918 2024 2024
intro 6921
intro 6922
mp 6920 2024 6923
intro 6924
dne 6925
mp 6911 2024 2024
intro 6927
intro 6928
mp 6913 6926 6929
intro 6930
dne 6931
spec 6906 17 6932
mp 6899 6933 2024
mp 6895 6934 2024
mp 357 6891 6935
* 464 608
= 59 6937
imp 6938 89
all 6939
imp 6940 89
* 2561 1
= 6942 1040
imp 6943 89
all 6944
imp 6945 89
imp 1036 6946
* 2572 1
* 608 5
= 6948 6949
imp 6950 89
all 6951
imp 6952 89
imp 1036 6953
all 6954
spec 1276 127 2024
spec 6955 1 6956
spec 6947 142 6957
imp 2078 1295
imp 2204 6959
= 1042 608
imp 6961 89
all 6962
imp 6963 89
all 6960
imp 6965 89
imp 6964 6966
= 1042 615
imp 6968 89
all 6969
imp 6970 89
imp 6967 89
imp 6972 89
imp 6971 6973
mp 6972 2024 2024
intro 6975
intro 6976
mp 6974 2024 6977
intro 6978
dne 6979
mp 6965 2024 2024
intro 6981
intro 6982
mp 6967 6980 6983
intro 6984
dne 6985
spec 6960 1 6986
* 1073 1
= 6988 6799
imp 6989 89
all 6990
imp 6991 89
imp 1222 89
imp 1550 89
imp 6946 1036
imp 6994 6995
imp 3179 89
imp 6953 1036
imp 6997 6998
all 6999
spec 1282 127 2024
spec 7000 1 7001
spec 6996 608 7002
mp 6993 7003 2024
= 1 1073
subst 7005 353 5 2024 4818
mp 6917 2024 2024
intro 7007
intro 7008
mp 6920 2024 7009
intro 7010
dne 7011
subst 6824 5 353 7006 7012
mp 6992 7004 7013
mp 2078 6987 7014
= 6988 6804
imp 7016 89
all 7017
imp 7018 89
spec 6996 464 7002
mp 6993 7020 2024
mp 6910 2024 2024
intro 7022
intro 7023
mp 6913 6926 7024
intro 7025
dne 7026
subst 6904 5 353 7006 7027
mp 7019 7021 7028
mp 1295 7015 7029
mp 468 6958 7030
subst 6941 353 5 2024 7031
mp 6885 6936 7032
mp 6881 2024 7033
intro 7034
gen 7035
mp 1012 6876 7036
intro 7037
dne 7038
mp 6841 2024 7039
intro 7040
gen 7041
mp 6819 6837 7042
intro 7043
dne 7044
mp 1319 2024 7045
intro 7046
= 1 1315
= 2880 0
spec 49 17 2024
subst 7049 0 5 6510 7050
refl 2911
law 7052
subst 7048 2911 0 7051 7053
spec 102 1 2024
subst 1036 0 2911 7054 7055
mp 1319 2024 7056
intro 7057
mp 6491 7047 7058
intro 7059
dne 7060
intro 7061
intro 7062
intro 7063
gen 7064
gen 7065
gen 7066
gen 7067
gen 7068
mp 1327 6788 7069
intro 7070
spec 355 1 2024
= 142 208
imp 7073 89
all 7074
spec 213 127 2024
mp 6993 7076 2024
= 163 17
* 163 208
= 7079 235
* 161 208
* 127 208
= 7081 7082
= 161 127
imp 7083 7084
* 464 127
* 7086 208
= 7087 236
= 7086 5
imp 7088 7089
all 7090
spec 244 163 2024
spec 7091 17 7092
spec 7085 1 7093
* 161 1
= 7095 353
* 161 464
= 7097 1
* 1169 5
* 4875 17
= 7100 1
spec 4555 17 4556
subst 7101 161 1310 7102 2024
* 5 5792
= 1 7100
* 5792 5
* 6877 17
= 7107 1
* 127 2882
* 142 1305
= 7110 1
* 2876 142
* 1310 1
* 17 1075
= 7113 7114
* 163 1
* 127 59
= 7116 7117
all 7118
spec 86 5 2024
spec 7119 127 7120
spec 7115 142 7121
* 163 142
= 7097 4554
refl 7123
law 7125
subst 7124 163 2876 2891 7126
= 1 7097
* 142 70
= 7095 7129
* 1040 1
* 464 59
= 7131 7132
all 7133
spec 86 127 2024
spec 7134 5 7135
spec 7130 142 7136
subst 7128 7123 7109 7137 7126
subst 7111 7123 7112 7127 7138
subst 7111 7112 7104 7122 7139
* 127 1073
* 142 2561
= 7142 1075
spec 4555 5 4556
refl 7141
law 7145
subst 7143 1073 2882 7144 7146
* 6877 1
* 142 1042
= 7148 7149
spec 7134 142 7135
spec 7150 5 7151
subst 7108 7141 7109 7147 7152
subst 7108 7109 7104 7140 7153
= 7100 2902
spec 4555 127 4556
refl 7099
law 7157
subst 7155 1169 5792 7156 7158
subst 7101 7106 7104 7154 7159
subst 7105 7099 7104 7160 7158
subst 7098 7112 7104 7122 7127
subst 7098 7104 7099 7161 7162
subst 7098 7099 1310 7103 7163
subst 7096 142 208 2024 7164
mp 7080 7094 7165
mp 7078 2024 7166
intro 7167
gen 7168
mp 7075 7077 7169
intro 7170
dne 7171
mp 1033 7072 7172
intro 7173
mp 357 2024 7174
intro 7175
gen 7176
mp 1272 2024 7177
intro 7178
dne 7179
intro 7180
intro 7181
gen 7182
gen 7183
gen 7184
mp 1283 7071 7185
intro 7186
* 1169 1
= 7188 161
imp 7189 89
all 7190
imp 7191 89
spec 7190 1 2024
= 7099 1
* 127 70
* 142 163
= 7196 1075
refl 7195
law 7198
subst 7197 70 5 2024 7199
* 1 1315
= 1 7196
= 7196 1
* 127 2902
* 142 2876
= 7205 1
* 1 448
* 5 1169
= 7208 59
spec 2889 17 2890
refl 7207
law 7211
subst 7209 448 1315 7210 7212
* 2880 17
spec 2897 17 2899
* 353 17
* 1073 127
= 7217 2880
refl 7216
law 7219
subst 7218 353 2880 2904 7220
= 1 7217
* 142 59
= 6988 7223
spec 7134 1 7135
spec 7224 17 7225
subst 7222 7216 7204 7226 7220
subst 7206 7216 7214 7221 7227
subst 7206 7214 7207 7215 7228
subst 7206 7207 7201 7213 7229
subst 7197 70 2902 4565 7199
subst 7203 7204 7201 7230 7231
subst 7202 7195 7201 7232 7199
* 1315 1
= 7106 1
* 17 2880
= 7109 1
* 2902 127
* 2876 1
* 5 353
= 7239 7240
spec 85 17 2898
spec 7241 127 7242
* 70 127
= 7123 2888
refl 7244
law 7246
subst 7245 70 2902 4565 7247
= 1 7123
all 7224
spec 86 17 2024
spec 7250 1 7251
spec 7118 127 7252
subst 7249 7244 7236 7253 7247
subst 7237 7244 7238 7248 7254
subst 7237 7238 7201 7243 7255
* 17 353
= 7141 353
refl 7257
law 7259
subst 7258 353 2880 2904 7260
* 5792 1
* 127 1075
= 7262 7263
spec 7250 127 7251
spec 7264 1 7265
subst 7235 7257 7236 7261 7266
subst 7235 7236 7201 7256 7267
= 7099 64
refl 1269
law 7270
subst 7269 448 1315 7210 7271
subst 7194 7234 7201 7268 7272
subst 7194 7201 7195 7233 7273
subst 7194 7195 163 7200 7274
mp 1270 7193 7275
intro 7276
mp 7192 2024 7277
intro 7278
gen 7279
mp 1035 2024 7280
intro 7281
dne 7282
intro 7283
gen 7284
gen 7285
gen 7286
mp 1277 7187 7287
intro 7288
= 1042 127
imp 7290 89
all 7291
imp 7292 89
= 7223 17
spec 7291 59 2024
* 464 69
= 7296 1
* 2561 5
= 7298 1
= 7298 64
refl 6988
law 7301
subst 7300 1073 127 2024 7302
subst 7299 353 17 2024 7303
= 1 7298
* 464 70
= 6942 7306
* 6949 1
* 608 59
= 7308 7309
all 7310
spec 86 142 2024
spec 7311 5 7312
spec 7307 1 7313
subst 7305 6988 7223 7314 7302
subst 7297 6988 17 7304 7315
mp 7294 7295 7316
intro 7317
mp 7293 2024 7318
intro 7319
gen 7320
mp 356 2024 7321
intro 7322
dne 7323
mp 3768 2024 7324
intro 7325
gen 7326
mp 356 2024 7327
intro 7328
dne 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
mp 1268 7289 7335
intro 7336
= 25 17
imp 7338 89
all 7339
imp 7340 89
= 128 127
imp 7342 89
all 7343
imp 7344 89
imp 468 984
all 7346
imp 7347 89
imp 383 7348
imp 7349 89
imp 7350 89
imp 593 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7345 7356
imp 2015 1257
all 7358
spec 1260 5 2024
spec 7359 5 7360
spec 7357 1 7361
spec 107 5 2024
mp 7341 7362 7363
gen 7364
gen 7365
mp 1263 7337 7366
intro 7367
= 25 398
imp 7369 89
all 7370
imp 7371 89
imp 7372 1257
all 7373
all 7374
imp 1260 7375
all 7376
imp 5586 1257
all 7378
all 7379
ind 1260
imp 512 920
all 7382
imp 7383 89
imp 92 7384
imp 7385 89
imp 7386 89
imp 383 7387
imp 7388 89
spec 1255 1 2024
= 70 17
imp 7391 89
all 7392
imp 7393 89
imp 512 512
imp 383 7395
all 7396
imp 7397 89
imp 7394 7398
imp 7399 89
imp 7400 89
imp 1036 7401
imp 7402 89
spec 918 5 2024
mp 5586 7404 2024
subst 965 5 0 7405 4522
spec 928 1 2024
subst 7403 0 5 7406 7407
mp 7389 7390 7408
intro 7409
intro 7410
gen 7411
gen 7412
mp 7380 7381 7413
imp 944 1392
= 947 17
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 519 7420
imp 7421 89
imp 589 7422
imp 7423 89
imp 7415 7424
imp 7425 89
imp 7426 89
all 7427
spec 982 1 2024
spec 981 5 7429
imp 1248 89
all 7431
imp 7432 89
imp 1126 89
all 7434
= 25 464
imp 7436 89
all 7437
imp 7438 89
imp 7439 1257
= 25 608
imp 7441 89
all 7442
imp 7443 89
imp 7444 1257
all 7445
spec 7446 1 2024
spec 7440 17 7447
= 7 657
imp 7449 89
all 7450
imp 7451 89
spec 367 1 2024
spec 366 127 7453
= 128 657
imp 7455 89
all 7456
imp 7457 89
imp 731 201
imp 1228 7459
= 761 17
imp 7461 89
all 7462
imp 7463 89
imp 123 6056
imp 7464 7465
all 7466
spec 140 208 2024
spec 7467 17 7468
spec 7460 398 7469
mp 7423 2024 2024
intro 7471
intro 7472
mp 7425 2024 7473
intro 7474
dne 7475
= 0 17
imp 7477 89
= 2 127
imp 7479 89
all 7480
imp 7481 89
spec 6599 17 6600
spec 112 17 2024
mp 7482 7483 7484
subst 206 0 17 2024 6605
mp 944 2024 7486
intro 7487
mp 7478 7485 7488
mp 589 7476 7489
mp 519 2024 2024
intro 7491
intro 7492
mp 7421 7490 7493
intro 7494
dne 7495
mp 519 7470 7496
mp 7458 7497 2024
mp 7452 7454 7498
mp 463 7448 7499
imp 1295 1110
all 7501
imp 7502 89
imp 593 7503
imp 7504 89
imp 7505 89
imp 468 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
spec 7509 1 2024
= 17 127
imp 1550 7513
+ 1042 127
= 7515 142
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 1168 7520
imp 7521 89
imp 3784 7522
imp 7523 89
imp 7514 7524
imp 7525 89
imp 1295 383
imp 593 7527
all 7528
imp 7529 89
imp 468 7530
imp 7531 89
imp 7532 89
imp 512 7533
imp 7534 89
imp 7535 7508
imp 7526 7536
= 5 142
imp 3179 7538
= 331 608
imp 7540 89
all 7541
imp 7542 89
+ 2186 17
= 7544 464
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 779 7549
imp 7550 89
imp 7543 7551
imp 7552 89
imp 7539 7553
imp 7554 89
imp 2078 383
imp 512 7556
all 7557
imp 7558 89
imp 1295 7559
imp 7560 89
imp 7561 89
imp 383 7562
imp 7563 89
imp 2078 7527
all 7565
imp 7566 89
imp 468 7567
imp 7568 89
imp 7569 89
imp 1295 7570
imp 7571 89
imp 7564 7572
imp 7555 7573
all 7574
imp 3282 1223
= 331 615
imp 7577 89
all 7578
imp 7579 89
+ 2258 17
= 7581 127
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 1455 7586
imp 7587 89
imp 7580 7588
imp 7589 89
imp 7576 7590
imp 7591 89
imp 2204 383
imp 512 7593
all 7594
imp 7595 89
imp 2078 7596
imp 7597 89
imp 7598 89
imp 383 7599
imp 7600 89
imp 2204 993
all 7602
imp 7603 89
imp 512 7604
imp 7605 89
imp 7606 89
imp 2078 7607
imp 7608 89
imp 7601 7609
imp 7592 7610
all 7611
all 7612
spec 1253 127 2024
spec 7613 17 7614
spec 7575 5 7615
spec 7537 1 7616
mp 1240 7617 2024
mp 1126 7618 2024
mp 1248 7512 7619
intro 7620
mp 7511 2024 7621
intro 7622
gen 7623
mp 7435 7500 7624
intro 7625
dne 7626
mp 7433 2024 7627
intro 7628
gen 7629
mp 7428 7430 7630
intro 7631
dne 7632
mp 1257 2024 7633
intro 7634
subst 7403 0 5 6510 7407
mp 7389 7390 7636
intro 7637
mp 1257 2024 7638
intro 7639
mp 6491 7635 7640
intro 7641
dne 7642
intro 7643
gen 7644
gen 7645
intro 7646
gen 7647
mp 7377 7414 7648
mp 1261 7368 7649
intro 7650
imp 468 7527
all 7652
imp 7653 89
imp 468 7654
imp 7655 89
imp 7656 89
imp 593 7657
imp 7658 89
imp 7659 7508
imp 1295 984
all 7661
imp 7662 89
imp 383 7663
imp 7664 89
imp 7665 89
imp 468 7666
imp 7667 89
imp 512 7527
all 7669
imp 7670 89
imp 468 7671
imp 7672 89
imp 7673 89
imp 383 7674
imp 7675 89
imp 7668 7676
all 7677
spec 1004 17 2024
spec 7678 127 7679
spec 7660 1 7680
+ 142 1042
= 1051 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
+ 142 6949
+ 464 2186
= 7690 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7535 7659
imp 7698 7699
* 615 5
+ 464 7701
+ 127 2258
= 7702 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 468 7556
all 7711
imp 7712 89
imp 1295 7713
imp 7714 89
imp 7715 89
imp 593 7716
imp 7717 89
imp 7718 7564
imp 7710 7719
all 7720
* 786 5
+ 142 7722
+ 127 2351
= 7723 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 593 7593
all 7732
imp 7733 89
imp 2078 7734
imp 7735 89
imp 7736 89
imp 512 7737
imp 7738 89
imp 7739 7601
imp 7731 7740
all 7741
all 7742
spec 1131 127 2024
spec 7743 5 7744
spec 7721 17 7745
spec 7700 1 7746
imp 1550 945
+ 1042 5
= 7749 142
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 1178 7754
imp 7755 89
imp 3784 7756
imp 7757 89
imp 7748 7758
imp 7759 89
+ 17 6949
= 7761 7691
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7760 7768
= 1 142
imp 964 7770
= 967 464
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 475 7776
imp 7777 89
imp 340 7778
imp 7779 89
imp 7771 7780
imp 7781 89
+ 608 353
= 1024 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7782 7790
all 7791
spec 1220 17 2024
spec 7792 127 7793
spec 7769 5 7794
mp 1240 7795 2024
mp 7689 7747 7796
mp 1126 7797 2024
mp 1118 7681 7798
intro 7799
intro 7800
gen 7801
gen 7802
gen 7803
gen 7804
mp 1254 7651 7805
intro 7806
imp 944 206
= 6564 142
imp 7809 89
imp 1137 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 589 7815
imp 7816 89
imp 7808 7817
imp 7818 89
imp 7819 89
all 7820
= 930 464
imp 7822 89
imp 519 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 340 7828
imp 7829 89
imp 1155 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
spec 1163 17 2024
spec 7835 5 7836
+ 464 1075
= 1074 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
spec 7843 1 2024
+ 5 70
+ 127 6619
= 7847 7848
spec 1212 0 2024
= 1024 1
+ 163 17
= 7852 1
* 127 0
+ 142 7854
= 1 7855
= 7855 1
+ 127 0
add0 127
law 7859
= 7855 143
refl 7848
law 7862
subst 7861 6619 0 6621 7863
subst 7857 7858 127 7860 7864
subst 7856 7848 127 7865 7863
= 5 127
imp 944 7867
+ 353 17
= 7869 142
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 836 7874
imp 7875 89
imp 589 7876
imp 7877 89
imp 7868 7878
imp 7879 89
imp 1222 964
= 162 464
imp 7882 89
imp 1178 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 459 7888
imp 7889 89
imp 7881 7890
imp 7891 89
imp 1222 7770
+ 1075 5
= 7894 464
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 1137 7899
imp 7900 89
imp 459 7901
imp 7902 89
imp 7893 7903
imp 7904 89
imp 7905 7809
imp 7892 7906
imp 1550 964
+ 2561 1
= 7909 608
imp 7910 89
imp 2425 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 3784 7916
imp 7917 89
imp 7908 7918
imp 7919 89
imp 1550 1874
= 7749 608
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 1178 7926
imp 7927 89
imp 3784 7928
imp 7929 89
imp 7921 7930
imp 7931 89
imp 7932 1180
imp 7920 7933
all 7934
= 1138 615
imp 7936 89
imp 1137 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 589 7942
imp 7943 89
imp 1133 7944
imp 7945 89
imp 944 2079
= 947 615
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 519 7952
imp 7953 89
imp 589 7954
imp 7955 89
imp 7947 7956
imp 7957 89
= 930 608
imp 7958 7959
imp 7946 7960
all 7961
all 7962
spec 1208 127 2024
spec 7963 17 7964
spec 7935 1 7965
spec 7907 5 7966
mp 7819 7967 2024
mp 7880 7968 2024
subst 7853 127 7848 7866 7969
+ 2902 5
= 1 7852
= 7852 42
refl 967
law 7974
subst 7973 70 2902 4565 7975
subst 7972 967 7971 7976 7975
+ 5 2902
spec 4492 2902 4493
= 1024 25
refl 7847
law 7981
subst 7980 70 2902 4565 7982
subst 7851 7978 7971 7979 7983
subst 7851 7971 967 7977 7984
subst 7851 967 7848 7970 7985
mp 7849 7850 7986
intro 7987
mp 1214 7846 7988
intro 7989
mp 7845 2024 7990
intro 7991
gen 7992
mp 7821 7837 7993
intro 7994
dne 7995
intro 7996
gen 7997
gen 7998
gen 7999
mp 1221 7807 8000
intro 8001
imp 1222 944
+ 1169 1
= 8004 464
imp 8005 89
imp 1178 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 459 8011
imp 8012 89
imp 8003 8013
imp 8014 89
imp 7905 1142
imp 8015 8016
imp 459 8017
imp 7932 1183
imp 7920 8019
imp 3784 8020
all 8021
imp 7959 89
imp 519 8023
imp 8024 89
imp 7958 8025
imp 7946 8026
imp 589 8027
all 8028
all 8029
spec 1202 127 2024
spec 8030 17 8031
spec 8022 5 8032
spec 8018 1 8033
mp 589 8034 7489
mp 1149 8035 2024
mp 958 8036 2024
mp 931 2024 2024
intro 8038
intro 8039
mp 933 8037 8040
intro 8041
dne 8042
mp 931 2024 8043
intro 8044
= 541 1
mp 946 2024 2024
intro 8047
intro 8048
mp 957 2024 8049
intro 8050
dne 8051
mp 944 8052 2024
spec 3 1 2024
= 541 13
= 448 1
spec 49 5 2024
= 448 2902
subst 8058 17 0 2024 5831
subst 8056 6548 0 8057 8059
refl 930
law 8061
subst 8055 69 0 8060 8062
subst 8046 2 1 8054 8063
subst 8046 1 127 8053 8064
mp 931 2024 8065
intro 8066
mp 1278 8045 8067
intro 8068
dne 8069
intro 8070
intro 8071
gen 8072
gen 8073
gen 8074
gen 8075
mp 1209 8002 8076
intro 8077
mp 1146 2024 2024
intro 8079
intro 8080
mp 1148 2024 8081
intro 8082
dne 8083
mp 589 8084 2024
= 541 142
imp 8086 89
imp 1228 8087
imp 8088 89
= 1229 464
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 1228 8094
imp 8095 89
imp 1168 8091
imp 8097 89
+ 4875 1
= 8099 608
imp 8100 89
imp 2425 8101
imp 8102 89
imp 1223 89
imp 6353 8104
+ 1169 5
= 8106 464
imp 8107 89
imp 607 8108
imp 8109 89
= 761 608
imp 8111 89
all 8112
imp 8113 89
+ 4875 17
= 8115 608
imp 8116 89
imp 8114 8117
imp 8118 89
+ 1040 1
= 8120 608
imp 8121 89
imp 2425 8122
imp 8123 89
= 142 5
imp 8125 1186
imp 8126 89
imp 8124 8127
imp 8119 8128
= 658 615
imp 8130 89
all 8131
imp 8132 89
+ 4878 127
= 8134 615
imp 8135 89
imp 8133 8136
imp 8137 89
= 7 615
imp 8139 89
all 8140
imp 8141 89
+ 6949 1
= 8143 615
imp 8144 89
imp 8142 8145
imp 8146 89
imp 6353 89
imp 5145 8148
imp 8149 89
imp 8147 8150
imp 8138 8151
all 8152
* 615 608
+ 8154 17
= 8155 786
imp 8156 89
imp 2292 8157
imp 8158 89
= 7 786
imp 8160 89
all 8161
imp 8162 89
+ 7701 1
= 8164 786
imp 8165 89
imp 8163 8166
imp 8167 89
= 608 5
imp 8169 1186
imp 8170 89
imp 8168 8171
imp 8159 8172
all 8173
all 8174
* 786 127
+ 8176 17
= 8177 819
imp 8178 89
imp 2386 8179
imp 8180 89
= 7 819
imp 8182 89
all 8183
imp 8184 89
+ 7722 1
= 8186 819
imp 8187 89
imp 8185 8188
imp 8189 89
imp 8190 1188
imp 8181 8191
all 8192
all 8193
all 8194
= 1170 1558
imp 8196 89
imp 1168 8197
imp 8198 89
= 1179 1558
imp 8200 89
imp 1178 8201
imp 8202 89
imp 8203 1188
imp 8199 8204
all 8205
all 8206
all 8207
all 8208
spec 1195 464 2024
spec 8209 142 8210
spec 8195 127 8211
spec 8175 5 8212
spec 8153 1 8213
spec 8129 17 8214
mp 8110 8215 2024
mp 8098 8216 2024
mp 1223 2024 2024
intro 8218
intro 8219
mp 8105 8217 8220
intro 8221
dne 8222
subst 8103 5 17 8223 2024
intro 8224
mp 1168 2024 2024
mp 8090 8226 2024
intro 8227
mp 8098 8225 8228
mp 1174 2024 8229
intro 8230
gen 8231
mp 8092 2024 8232
intro 8233
dne 8234
intro 8235
mp 8093 2024 2024
intro 8237
intro 8238
mp 8095 2024 8239
intro 8240
dne 8241
mp 8093 8236 8242
intro 8243
mp 1228 2024 2024
intro 8245
intro 8246
mp 8095 2024 8247
intro 8248
dne 8249
mp 1228 8244 8250
intro 8251
imp 1222 7538
imp 459 8096
imp 8254 89
imp 8253 8255
mp 8254 2024 2024
intro 8257
intro 8258
mp 8256 2024 8259
intro 8260
dne 8261
mp 459 8262 2024
mp 8096 8252 8263
intro 8264
mp 1139 2024 2024
intro 8266
intro 8267
mp 1141 2024 8268
intro 8269
dne 8270
mp 1139 8265 8271
intro 8272
mp 1137 2024 2024
intro 8274
intro 8275
mp 1141 2024 8276
intro 8277
dne 8278
mp 1137 8273 8279
intro 8280
mp 1142 8281 2024
mp 8089 2024 8282
intro 8283
gen 8284
mp 1144 8085 8285
intro 8286
dne 8287
intro 8288
intro 8289
intro 8290
gen 8291
gen 8292
gen 8293
gen 8294
mp 1203 8078 8295
intro 8296
= 464 208
imp 8298 89
all 8299
spec 437 142 2024
= 331 398
imp 8302 89
all 8303
imp 8304 89
= 331 657
imp 8306 89
all 8307
imp 8308 89
imp 6066 344
imp 8309 8310
spec 3710 183 3711
spec 8311 142 8312
imp 112 335
spec 190 0 2024
spec 8314 17 8315
mp 7482 8316 7484
mp 8305 8313 8317
intro 8226
intro 8319
mp 1173 2024 8320
intro 8321
dne 8322
mp 1168 8318 8323
mp 3784 8301 8324
= 142 17
imp 1184 89
imp 8326 8327
imp 8328 89
= 658 6
imp 8330 89
all 8331
imp 8332 89
* 208 142
+ 8334 127
= 8335 608
imp 8336 89
imp 8333 8337
imp 8338 89
* 208 17
+ 8340 5
= 8341 608
imp 8342 89
imp 188 8343
imp 8344 89
= 128 464
imp 8346 89
all 8347
imp 8348 89
= 8 608
imp 8350 89
all 8351
imp 8352 89
imp 8353 5105
imp 2462 8354
spec 229 142 2024
spec 8355 17 8356
= 761 183
imp 8358 89
all 8359
imp 8360 89
* 6 127
+ 8362 17
= 8363 615
+ 58 142
= 8365 615
imp 8366 463
imp 8364 8367
imp 8361 8368
= 658 398
imp 8370 89
all 8371
imp 8372 89
+ 296 127
= 8374 786
+ 1486 464
= 8376 786
imp 8377 219
imp 8375 8378
imp 8373 8379
all 8380
= 1568 657
imp 8382 89
all 8383
imp 8384 89
+ 4033 142
= 8386 819
= 683 819
imp 8388 219
imp 8387 8389
imp 8385 8390
all 8391
all 8392
= 665 1558
= 668 1558
imp 8395 219
imp 8394 8396
imp 663 8397
all 8398
all 8399
all 8400
= 665 1701
= 668 1701
imp 8403 219
imp 8402 8404
imp 663 8405
all 8406
all 8407
all 8408
all 8409
spec 677 608 2024
spec 8410 1 8411
spec 8401 5 8412
spec 8393 127 8413
spec 8381 17 8414
spec 8369 142 8415
mp 188 8416 2024
mp 8342 8417 2024
mp 8336 8418 2024
mp 2070 8357 8419
= 1568 183
imp 8421 89
all 8422
imp 8423 89
* 6 464
+ 8425 142
= 8426 615
+ 58 17
= 8428 615
imp 8429 8353
imp 8427 8430
imp 8424 8431
= 2212 398
imp 8433 89
all 8434
imp 8435 89
+ 296 464
= 8437 786
+ 1486 127
= 8439 786
imp 8440 219
imp 8438 8441
imp 8436 8442
all 8443
= 1545 657
imp 8445 89
all 8446
imp 8447 89
+ 4033 608
= 8449 819
imp 8450 8389
imp 8448 8451
all 8452
all 8453
spec 8401 127 8412
spec 8454 5 8455
spec 8444 142 8456
spec 8432 17 8457
mp 8333 8458 2024
mp 8336 8459 2024
mp 8342 8460 2024
mp 8349 8420 8461
mp 8326 2024 8462
+ 8334 5
= 8335 8464
= 4424 42
imp 8466 8326
spec 5147 5 5148
spec 8467 8334 8468
= 8426 1
= 8363 8428
subst 1874 142 17 8462 5161
refl 8341
law 8473
subst 8471 17 142 8472 8474
= 1 8363
subst 8476 8341 608 2024 8474
subst 4953 8341 8464 8475 8477
subst 8470 608 8464 8478 2024
mp 8465 8469 8479
mp 1184 8463 8480
intro 8481
intro 8482
mp 8342 2024 2024
intro 8484
intro 8485
mp 8344 2024 8486
intro 8487
dne 8488
mp 8342 8483 8489
intro 8490
mp 188 2024 2024
intro 8492
intro 8493
mp 8344 2024 8494
intro 8495
dne 8496
mp 188 8491 8497
intro 8498
+ 2880 17
= 8500 615
imp 8501 89
imp 6056 8502
imp 8503 89
subst 8504 464 208 2024 2024
mp 8345 8499 8505
intro 8506
mp 8336 2024 2024
intro 8508
intro 8509
mp 8338 2024 8510
intro 8511
dne 8512
mp 8336 8507 8513
intro 8514
mp 8333 2024 2024
intro 8516
intro 8517
mp 8338 2024 8518
intro 8519
dne 8520
mp 8333 8515 8521
intro 8522
+ 4554 142
= 8524 615
imp 8525 89
imp 2452 8526
imp 8527 89
subst 8528 464 208 2024 2024
mp 8339 8523 8529
mp 8329 2024 8530
intro 8531
gen 8532
mp 8300 8325 8533
intro 8534
dne 8535
intro 8536
intro 8537
gen 8538
gen 8539
gen 8540
gen 8541
gen 8542
gen 8543
mp 1196 8297 8544
intro 8545
= 930 142
imp 8547 89
imp 519 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 344 8556
spec 942 5 2024
spec 8557 1 8558
mp 344 8559 6609
imp 7821 89
imp 1222 206
imp 1183 89
all 8563
imp 8564 89
imp 459 8565
imp 8566 89
imp 8562 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
spec 8570 5 2024
imp 1142 8015
imp 1183 7920
all 8575
imp 8025 7946
all 8577
all 8578
spec 1153 127 2024
spec 8579 17 8580
spec 8576 5 8581
spec 8574 1 8582
mp 934 8583 2024
mp 1149 8573 8584
intro 8585
mp 8572 2024 8586
intro 8587
gen 8588
mp 936 2024 8589
intro 8590
dne 8591
mp 8561 2024 8592
intro 8593
gen 8594
mp 939 8560 8595
intro 8596
dne 8597
mp 1162 2024 8598
intro 8599
= 0 0
imp 206 8601
* 5 0
+ 8603 1
= 8604 17
imp 8605 89
imp 475 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 344 8611
imp 8612 89
imp 8602 8613
imp 8614 89
spec 1160 0 2024
intro 6605
mp 8602 2024 8617
imp 344 6597
spec 204 0 2024
spec 8619 1 8620
mp 344 8621 2024
mp 6596 8622 6529
intro 8623
dne 8624
intro 8625
mp 8612 8618 8626
intro 8627
mp 8615 8616 8628
intro 8629
mp 1162 2024 8630
intro 8631
mp 207 8600 8632
intro 8633
dne 8634
gen 8635
gen 8636
mp 1164 8546 8637
intro 8638
spec 8619 17 8620
= 331 183
imp 8641 89
all 8642
imp 8643 89
imp 201 344
imp 8644 8645
spec 3710 208 3711
spec 8646 17 8647
spec 8314 1 8315
mp 112 8649 6602
mp 335 8648 8650
mp 933 2024 7493
intro 8652
dne 8653
mp 519 8651 8654
mp 589 8640 8655
subst 945 17 0 2024 4814
mp 7477 8656 8657
intro 8658
dne 8659
intro 8660
mp 1133 2024 8661
spec 1143 1 2024
mp 934 8663 2024
intro 8664
intro 8665
mp 1146 8662 8666
intro 8667
intro 8668
gen 8669
gen 8670
gen 8671
gen 8672
mp 1154 8639 8673
intro 8674
+ 127 69
+ 0 70
= 8676 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
spec 1038 1 2024
spec 1037 5 8685
+ 142 69
= 8687 8677
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
+ 142 70
= 8676 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
+ 142 163
+ 464 353
= 8703 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
+ 464 163
+ 17 353
= 8712 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
= 8703 8713
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8720 8727
imp 8711 8728
+ 464 1073
= 8730 1085
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
= 8730 1076
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 1083 8744
imp 8737 8745
all 8746
spec 1071 1 2024
spec 1070 5 8748
spec 8747 17 8749
spec 8729 0 8750
+ 127 70
= 8687 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
= 1024 8704
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8720 8766
spec 1095 1 2024
spec 1094 17 8768
spec 8767 5 8769
= 70 464
imp 8771 89
all 8772
imp 8773 89
+ 464 6949
+ 17 2186
= 8775 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 8720
imp 8774 8784
= 353 608
imp 8786 89
all 8787
imp 8788 89
+ 127 7701
+ 17 2258
= 8790 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 1083
imp 8789 8799
all 8800
spec 1105 1 2024
spec 1104 127 8802
spec 8801 17 8803
spec 8785 5 8804
mp 1115 2024 2024
intro 8806
intro 8807
mp 1117 2024 8808
intro 8809
dne 8810
mp 593 2024 2024
intro 8812
intro 8813
mp 1114 8811 8814
intro 8815
dne 8816
mp 593 8805 8817
mp 1050 8818 2024
mp 8759 8770 8819
mp 8702 8751 8820
spec 1108 1 2024
spec 1107 17 8822
mp 512 2024 2024
intro 8824
intro 8825
mp 1117 2024 8826
intro 8827
dne 8828
mp 512 8823 8829
mp 8694 8821 8830
mp 8684 8686 8831
mp 383 2024 8832
mp 593 2024 8817
imp 1295 512
imp 468 8835
all 8836
imp 8837 89
imp 8774 8838
imp 8839 89
imp 8840 89
imp 6742 8841
mp 8840 2024 2024
intro 8843
intro 8844
mp 8842 2024 8845
intro 8846
dne 8847
mp 8837 2024 2024
intro 8849
intro 8850
mp 8839 8848 8851
intro 8852
dne 8853
spec 8836 1 8854
+ 464 69
= 8856 8677
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
spec 1037 127 8685
= 8856 8695
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
+ 608 163
= 8872 8704
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
= 8872 8713
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8720 8886
imp 8879 8887
+ 615 1073
= 8889 1085
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 8889 1076
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 1083 8903
imp 8896 8904
all 8905
spec 1070 127 8748
spec 8906 17 8907
spec 8888 0 8908
+ 464 70
= 8687 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
spec 8767 127 8769
= 70 608
imp 8919 89
all 8920
imp 8921 89
= 7702 8791
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 8720
imp 8922 8930
= 353 615
imp 8932 89
all 8933
imp 8934 89
+ 127 7722
+ 17 2351
= 8936 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 1083
imp 8935 8945
all 8946
spec 1104 142 8802
spec 8947 17 8948
spec 8931 127 8949
mp 468 8950 2024
+ 142 2186
= 8775 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
+ 608 7701
= 8960 8791
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
+ 17 7701
+ 608 2258
= 8968 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8967 8976
+ 17 7722
= 8978 7724
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8944 8985
all 8986
spec 1095 142 2024
spec 8987 127 8988
spec 8977 17 8989
mp 8959 8990 2024
mp 7698 8951 8991
mp 8917 8918 8992
mp 8871 8909 8993
mp 512 8823 2024
mp 8694 8994 8995
mp 8863 8864 8996
mp 593 8855 8997
mp 468 8998 2024
intro 8999
intro 9000
gen 9001
mp 1120 8834 9002
intro 9003
mp 1123 8833 9004
intro 9005
intro 9006
intro 9007
gen 9008
gen 9009
gen 9010
gen 9011
mp 1132 8675 9012
intro 9013
+ 0 1075
= 1074 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
+ 17 7854
= 9023 1025
imp 9024 89
all 9025
imp 9026 89
spec 9020 0 2024
+ 5 6619
= 9029 8677
spec 9025 1 2024
= 9023 1
+ 0 163
= 1 9033
= 9033 1
+ 0 2902
spec 3 2902 2024
= 9033 2
refl 8677
law 9039
subst 9038 70 2902 4565 9040
subst 9035 9036 2902 9037 9041
subst 9034 8677 2902 9042 9040
subst 6612 2902 8677 9043 4565
subst 1185 70 8677 9044 6628
= 9023 25
refl 9029
law 9047
subst 9046 6619 0 6621 9048
subst 9032 4498 5 4503 9049
subst 9032 5 8677 9045 9050
mp 9030 9031 9051
intro 9052
mp 9027 9028 9053
intro 9054
mp 9022 2024 9055
intro 9056
gen 9057
mp 1035 2024 9058
intro 9059
dne 9060
intro 9061
gen 9062
gen 9063
mp 1109 9014 9064
intro 9065
+ 127 2186
= 7690 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
+ 142 2258
= 7702 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
+ 608 7722
+ 464 2351
= 9083 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
* 615 448
+ 464 9092
= 9093 9075
imp 9094 89
all 9095
imp 9096 89
spec 9089 69 2024
* 608 69
+ 142 9099
* 608 70
+ 127 9101
= 9100 9102
spec 9095 70 2024
= 9093 1
* 2572 5
+ 142 9106
* 615 127
* 9108 17
+ 464 9109
= 9110 1
+ 464 2572
= 9112 1
= 7690 1
+ 127 6948
* 9108 5
+ 142 9116
= 9117 1
* 17 608
* 1 9119
+ 9120 127
* 615 163
+ 142 9122
= 1 9123
= 9123 1
+ 127 9120
spec 4425 9120 4426
= 9123 143
= 9122 1
* 608 2902
* 615 2876
= 9131 1
* 1 2572
* 5 9108
= 9134 59
* 1 615
= 2258 9136
spec 66 608 2024
spec 9137 17 9138
refl 9133
law 9140
subst 9135 2572 9119 9139 9141
* 1 608
* 9143 17
* 5 615
* 9145 1
* 5 2258
= 9146 9147
spec 85 608 2898
spec 9148 17 9149
* 2186 17
* 7701 127
= 9152 2880
spec 9137 1 9138
refl 9151
law 9155
subst 9153 2186 9143 9154 9156
= 1 9152
* 7701 1
* 615 59
= 9159 9160
* 7722 1
* 786 59
= 9162 9163
all 9164
spec 86 608 2024
spec 9165 1 9166
spec 9161 17 9167
subst 9158 9151 9130 9168 9156
subst 9132 9151 9144 9157 9169
subst 9132 9144 9133 9150 9170
subst 9132 9133 9120 9142 9171
= 9122 2258
refl 9101
law 9174
subst 9173 70 2902 4565 9175
subst 9129 9130 9120 9172 9176
refl 9102
law 9178
subst 9128 9101 9120 9177 9179
subst 9125 9126 9121 9127 9180
subst 9124 9102 9121 9181 9179
= 9117 143
= 9116 1
* 9119 1
* 127 615
* 9186 5
= 9187 1
* 17 9143
* 127 9145
= 9190 1
* 2902 608
spec 7241 608 7242
* 70 608
* 163 615
= 9195 9136
refl 9194
law 9197
subst 9196 70 2902 4565 9198
= 1 9195
spec 7118 608 7252
subst 9200 9194 9189 9201 9198
subst 9191 9194 9192 9199 9202
subst 9191 9192 9120 9193 9203
* 17 2186
* 127 7701
= 9206 353
refl 9205
law 9208
subst 9207 2186 9143 9154 9209
* 9186 1
* 127 2258
= 9211 9212
spec 7250 608 7251
spec 9213 1 9214
subst 9188 9205 9189 9210 9215
subst 9188 9189 9120 9204 9216
= 9116 64
refl 6948
law 9219
subst 9218 2572 9119 9139 9220
subst 9184 9185 9120 9217 9221
refl 9115
law 9223
subst 9183 6948 9120 9222 9224
subst 9118 9126 9121 9127 9225
subst 9118 9121 9102 9182 9226
+ 142 64
= 7690 9228
= 1 9108
refl 2572
law 9231
subst 9230 2572 464 2024 9232
refl 1043
law 9234
subst 9229 464 2572 9233 9235
subst 9114 9115 9102 9227 9236
subst 9113 1043 9102 9237 2024
+ 464 2902
= 9110 9239
refl 9107
law 9241
subst 9240 2572 464 2024 9242
subst 9111 1041 9102 9238 9243
* 5 9119
+ 9245 142
= 1 9110
+ 142 9245
spec 4622 9245 4623
= 9110 1885
= 9109 1
* 9119 5
* 9186 17
= 9253 1
* 5 608
* 17 9255
* 17 615
* 127 9257
= 9258 1
* 2911 608
= 7234 7257
spec 7119 17 7120
spec 9261 608 9262
* 69 608
* 448 615
= 9265 9136
refl 9264
law 9267
subst 9266 69 2911 5824 9268
= 1 9265
= 1269 7195
spec 7250 5 7251
spec 9271 608 9272
subst 9270 9264 9256 9273 9268
subst 9259 9264 9260 9269 9274
subst 9259 9260 9245 9263 9275
* 17 6949
* 615 17
* 127 9278
= 9279 353
spec 9137 5 9138
refl 9277
law 9282
subst 9280 6949 9255 9281 9283
spec 9213 5 9214
subst 9254 9277 9256 9284 9285
subst 9254 9256 9245 9276 9286
= 9109 2902
refl 9106
law 9289
subst 9288 2572 9119 9139 9290
subst 9251 9252 9245 9287 9291
subst 9250 9106 9245 9292 9242
subst 9111 9248 9246 9249 9293
subst 9247 9107 9246 9294 9242
= 9093 1885
= 9092 1
* 608 2911
* 615 1315
= 9299 1
* 5 2572
* 17 9108
= 9302 70
refl 9301
law 9304
subst 9303 2572 9119 9139 9305
* 9255 17
* 9257 1
* 17 2258
= 9308 9309
spec 7119 608 7120
spec 9310 17 9311
* 6949 17
* 9278 127
= 9314 2880
refl 9313
law 9316
subst 9315 6949 9255 9281 9317
= 1 9314
* 9278 1
* 615 70
= 9320 9321
spec 9165 5 9166
spec 9322 17 9323
subst 9319 9313 9298 9324 9317
subst 9300 9313 9307 9318 9325
subst 9300 9307 9301 9312 9326
subst 9300 9301 9245 9306 9327
= 9092 2258
refl 9099
law 9330
subst 9329 69 2911 5824 9331
subst 9297 9298 9245 9328 9332
refl 9100
law 9334
subst 9296 9099 9245 9333 9335
subst 9105 9248 9246 9249 9336
subst 9105 9246 9107 9295 9337
subst 9105 9107 9102 9244 9338
mp 9103 9104 9339
intro 9340
mp 9097 9098 9341
intro 9342
mp 9091 2024 9343
intro 9344
gen 9345
mp 1046 2024 9346
intro 9347
dne 9348
mp 9082 2024 9349
intro 9350
gen 9351
mp 1049 2024 9352
intro 9353
dne 9354
mp 9074 2024 9355
intro 9356
gen 9357
mp 1099 2024 9358
intro 9359
dne 9360
intro 9361
intro 9362
gen 9363
gen 9364
gen 9365
gen 9366
mp 1106 9066 9367
intro 9368
spec 7696 1 2024
= 1076 1074
spec 7684 5 2024
+ 142 2561
= 1 9373
refl 1074
law 9375
subst 9374 1074 1076 2024 9376
mp 9371 9372 9377
intro 9378
mp 7686 9370 9379
intro 9380
mp 7698 2024 9381
intro 9382
gen 9383
mp 1079 2024 9384
intro 9385
dne 9386
mp 7689 2024 9387
intro 9388
gen 9389
mp 1082 2024 9390
intro 9391
dne 9392
intro 9393
gen 9394
gen 9395
gen 9396
mp 1096 9369 9397
intro 9398
= 8775 9067
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
= 8960 9075
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
+ 615 7722
= 9414 9084
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
* 819 5
+ 786 9422
+ 608 2392
= 9423 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
* 786 148
+ 615 9432
= 9433 9084
imp 9434 89
all 9435
imp 9436 89
spec 9429 150 2024
* 615 150
+ 608 9439
* 615 25
+ 142 9441
= 9440 9442
spec 9435 25 2024
= 9433 1
+ 608 9108
+ 9446 7701
* 786 142
+ 615 9448
* 786 17
+ 9449 9450
= 9451 1
+ 464 9278
+ 9453 7701
+ 608 8176
+ 9455 9450
= 9456 1
+ 7702 9278
+ 608 9450
+ 9459 8176
= 9460 1
+ 9075 9278
+ 464 7722
+ 9463 8176
= 9464 1
+ 9257 142
+ 9136 9466
* 786 150
+ 464 9468
= 1 9469
= 9469 1
+ 9136 9257
+ 142 9472
* 5 786
* 127 786
+ 9474 9475
+ 464 9476
= 9477 1
+ 142 9257
+ 9136 9479
+ 464 9475
+ 9474 9481
+ 9474 1
= 9482 9483
spec 4622 9257 4623
refl 9480
law 9486
subst 9484 9479 9466 9485 9487
+ 464 9483
+ 9474 1885
= 9489 9490
+ 608 8
+ 5 1552
= 9492 9493
all 9494
spec 34 142 2024
spec 9495 9136 9496
spec 9491 9257 9497
subst 9478 9480 9467 9488 9498
= 9469 1885
= 9468 1
* 615 42
* 786 4399
= 9503 1
+ 2258 9278
+ 7722 8176
= 9506 1
+ 9136 9278
+ 9474 8176
= 9509 9483
* 1 786
= 2351 9511
spec 66 615 2024
spec 9512 17 9513
refl 9508
law 9515
subst 9510 9278 9257 9514 9516
+ 1 8176
= 9506 9518
spec 9512 1 9513
refl 9505
law 9521
subst 9519 2258 9136 9520 9522
subst 9507 9508 9472 9517 9523
* 786 8
+ 7722 2351
= 9525 9526
* 819 8
+ 9422 2392
= 9528 9529
all 9530
spec 74 615 2024
spec 9531 1 9532
spec 9527 17 9533
subst 9504 9505 9472 9524 9534
= 9468 2351
+ 1 127
= 128 9537
spec 15 17 2024
spec 9538 1 9539
refl 9441
law 9541
subst 9536 25 42 9540 9542
subst 9501 9502 9472 9535 9543
refl 9442
law 9545
subst 9500 9441 9472 9544 9546
subst 9471 9473 9467 9499 9547
subst 9470 9442 9467 9548 9546
+ 9136 142
+ 9550 9257
+ 9474 464
+ 9552 9475
= 9553 1
+ 9552 1
= 9555 9490
* 17 819
+ 9557 5
+ 9558 1
+ 9557 8
= 9559 9560
all 9561
spec 23 9136 2024
spec 9562 142 9563
spec 9556 9257 9564
subst 9554 9480 9467 9488 9565
+ 9550 9278
+ 9552 8176
= 9568 9555
refl 9567
law 9570
subst 9569 9278 9257 9514 9571
= 9464 9518
= 9463 1
+ 142 9136
spec 4622 9136 4623
= 9463 1885
refl 9075
law 9578
subst 9577 2258 9136 9520 9579
subst 9574 9575 9550 9576 9580
refl 9462
law 9582
subst 9573 9075 9550 9581 9583
subst 9465 9567 9551 9572 9584
subst 9465 9551 9467 9566 9585
subst 9465 9467 9442 9549 9586
= 9460 9518
refl 9458
law 9589
subst 9588 7702 9075 2024 9590
subst 9461 9462 9442 9587 9591
+ 9257 464
+ 9145 9593
= 1 9460
+ 9145 464
+ 9596 9257
* 17 786
+ 9598 608
+ 9599 9475
= 9600 1
+ 464 9257
+ 9145 9602
+ 608 9475
+ 9598 9604
+ 9598 1
= 9605 9606
+ 1 608
= 1552 9608
spec 15 464 2024
spec 9609 9257 9610
refl 9603
law 9612
subst 9607 9602 9593 9611 9613
+ 9599 1
+ 9598 1552
= 9615 9616
* 127 819
+ 9618 5
+ 9619 1
+ 9618 8
= 9620 9621
all 9622
spec 23 9145 2024
spec 9623 464 9624
spec 9617 9257 9625
subst 9601 9603 9594 9614 9626
+ 9596 9278
+ 9599 8176
= 9629 9615
refl 9628
law 9631
subst 9630 9278 9257 9514 9632
= 9459 1
+ 464 9145
spec 9609 9145 9610
= 9459 1552
spec 9512 5 9513
refl 7702
law 9639
subst 9637 7701 9145 9638 9640
subst 9634 9635 9596 9636 9641
subst 9588 7702 9596 9642 9590
subst 9461 9628 9597 9633 9643
subst 9461 9597 9594 9627 9644
subst 9595 9458 9594 9645 9590
+ 9593 9145
+ 9475 608
+ 9648 9598
= 9649 1
+ 9257 9596
+ 9475 9606
+ 9475 1
+ 9598 9653
= 9652 9654
* 142 819
+ 9656 8
+ 9656 1
+ 5 9658
= 9657 9659
all 9660
spec 34 9257 2024
spec 9661 9145 9662
spec 9655 464 9663
+ 9257 9635
+ 608 9598
+ 9475 9666
= 9667 9653
refl 9665
law 9669
subst 9668 9635 9596 9636 9670
+ 9648 1
+ 9475 1552
= 9672 9673
+ 9656 5
+ 9675 1
= 9676 9657
all 9677
spec 23 9257 2024
spec 9678 464 9679
spec 9674 9145 9680
subst 9650 9665 9651 9671 9681
subst 9650 9651 9594 9664 9682
+ 9593 7701
+ 9648 9450
= 9685 9672
refl 9684
law 9687
subst 9686 7701 9145 9638 9688
+ 1 9450
= 9456 9690
= 9455 1
= 9455 1552
refl 9453
law 9694
subst 9693 9278 9257 9514 9695
subst 9692 9602 9593 9611 9696
refl 9454
law 9698
subst 9691 9453 9593 9697 9699
subst 9457 9684 9647 9689 9700
subst 9457 9647 9594 9683 9701
subst 9457 9594 9458 9646 9702
subst 9457 9458 9442 9592 9703
= 9451 9690
refl 9447
law 9706
subst 9705 9446 9453 2024 9707
subst 9452 9454 9442 9704 9708
+ 9186 608
+ 9145 9710
= 1 9451
+ 9710 9145
* 142 786
+ 9714 615
+ 9715 9598
= 9716 1
+ 9145 608
+ 9186 9718
+ 9714 9606
+ 9714 1
+ 9598 9721
= 9720 9722
* 464 819
+ 9724 8
+ 9724 1
+ 5 9726
= 9725 9727
all 9728
spec 34 9186 2024
spec 9729 9145 9730
spec 9723 608 9731
+ 608 9145
+ 9186 9733
+ 615 9598
+ 9714 9735
= 9736 9721
+ 1 615
= 2221 9738
spec 15 608 2024
spec 9739 9145 9740
refl 9734
law 9742
subst 9737 9733 9718 9741 9743
+ 9715 1
+ 9714 2221
= 9745 9746
+ 9724 5
+ 9748 1
= 9749 9725
all 9750
spec 23 9186 2024
spec 9751 608 9752
spec 9747 9145 9753
subst 9717 9734 9719 9744 9754
subst 9717 9719 9711 9732 9755
+ 9710 7701
+ 9715 9450
= 9758 9745
refl 9757
law 9760
subst 9759 7701 9145 9638 9761
= 9449 1
+ 608 9186
spec 9739 9186 9740
= 9449 2221
spec 9512 127 9513
refl 9446
law 9768
subst 9766 9108 9186 9767 9769
subst 9763 9764 9710 9765 9770
subst 9705 9446 9710 9771 9707
subst 9452 9757 9713 9762 9772
subst 9452 9713 9711 9756 9773
subst 9712 9447 9711 9774 9707
+ 9145 9186
+ 608 9776
+ 9598 9714
+ 615 9778
= 9779 1
+ 9145 9764
+ 615 9714
+ 9598 9782
= 9783 9606
refl 9781
law 9785
subst 9784 9764 9710 9765 9786
+ 615 9606
+ 9598 2221
= 9788 9789
+ 786 8
+ 5 2293
= 9791 9792
all 9793
spec 34 608 2024
spec 9794 9145 9795
spec 9790 9186 9796
subst 9780 9781 9711 9787 9797
= 9433 2221
= 9432 1
* 615 4399
* 786 4404
= 9802 1
+ 7701 9108
+ 9450 9448
= 9805 1
+ 9145 9108
+ 9598 9448
= 9808 9606
refl 9807
law 9810
subst 9809 9108 9186 9767 9811
+ 1 9448
= 9805 9813
refl 9804
law 9815
subst 9814 7701 9145 9638 9816
subst 9806 9807 9776 9812 9817
* 786 25
+ 9450 2351
= 9819 9820
spec 9531 5 9532
spec 9821 127 9822
subst 9803 9804 9776 9818 9823
= 9432 2351
refl 9439
law 9826
subst 9825 150 4399 4460 9827
subst 9800 9801 9776 9824 9828
refl 9440
law 9830
subst 9799 9439 9776 9829 9831
subst 9445 9777 9711 9798 9832
subst 9445 9711 9447 9775 9833
subst 9445 9447 9442 9709 9834
mp 9443 9444 9835
intro 9836
mp 9437 9438 9837
intro 9838
mp 9431 2024 9839
intro 9840
gen 9841
mp 9078 2024 9842
intro 9843
dne 9844
mp 9421 2024 9845
intro 9846
gen 9847
mp 9081 2024 9848
intro 9849
dne 9850
mp 9413 2024 9851
intro 9852
gen 9853
mp 1046 2024 9854
intro 9855
dne 9856
mp 9406 2024 9857
intro 9858
gen 9859
mp 1049 2024 9860
intro 9861
dne 9862
intro 9863
intro 9864
gen 9865
gen 9866
gen 9867
gen 9868
mp 1072 9399 9869
intro 9870
+ 127 161
= 1075 9872
imp 9873 89
all 9874
imp 9875 89
= 1075 161
imp 9877 89
all 9878
imp 9879 89
= 1042 2094
imp 9881 89
all 9882
imp 9883 89
= 1042 142
imp 9885 89
all 9886
imp 9887 89
imp 9884 9888
imp 1989 9889
= 2186 18
imp 9891 89
all 9892
imp 9893 89
imp 9894 2515
imp 2190 9895
all 9896
spec 1022 127 2024
spec 9897 17 9898
spec 9890 163 9899
= 163 163
spec 9878 5 2024
refl 163
law 9903
mp 9901 9902 9904
intro 9905
mp 9880 9900 9906
= 353 1024
spec 9874 1 2024
= 1 9872
refl 1024
law 9911
subst 9910 1024 1025 2024 9912
+ 0 1073
= 1 9914
= 9914 1
+ 0 2880
spec 3 2880 2024
= 9914 2
refl 1025
law 9920
subst 9919 353 2880 2904 9921
subst 9916 9917 2880 9918 9922
subst 9915 1025 2880 9923 9921
subst 4812 2880 1025 9924 2904
subst 4812 1025 1024 9913 9925
mp 9908 9909 9926
intro 9927
mp 9876 9907 9928
mp 1100 2024 9929
intro 9930
gen 9931
mp 1028 2024 9932
intro 9933
dne 9934
mp 357 2024 9935
intro 9936
gen 9937
mp 1031 2024 9938
intro 9939
dne 9940
intro 9941
gen 9942
gen 9943
mp 1039 9871 9944
intro 9945
+ 5 17
= 353 9947
imp 9948 89
all 9949
imp 9950 89
= 1075 18
imp 9952 89
all 9953
imp 9954 89
imp 9955 3772
imp 3768 9956
= 1042 18
imp 9958 89
all 9959
imp 9960 89
imp 9961 1989
imp 2030 9962
all 9963
spec 1017 17 2024
spec 9964 1 9965
spec 9957 5 9966
mp 1013 9967 2024
spec 4492 1 4493
subst 3772 8 13 9969 2024
mp 9951 9968 9970
intro 9971
intro 9972
gen 9973
gen 9974
gen 9975
mp 1023 9946 9976
intro 9977
= 1075 1890
imp 9979 89
all 9980
+ 142 127
+ 9982 1
= 9983 142
imp 9984 89
all 9985
imp 9986 89
spec 102 142 2024
subst 2190 0 17 8657 9988
intro 9989
= 128 0
imp 9991 89
all 9992
imp 9993 89
spec 918 17 2024
+ 127 142
+ 9996 1
+ 0 142
= 9997 9998
imp 9999 89
all 10000
imp 10001 89
+ 0 5
= 4631 10003
imp 10004 89
all 10005
imp 10006 89
= 143 0
imp 10008 89
all 10009
imp 10010 89
imp 10007 10011
+ 571 1
= 10013 18
imp 10014 89
all 10015
imp 10016 89
imp 10017 1889
all 10018
spec 181 17 2024
spec 10019 0 10020
spec 10012 127 10021
= 9983 9998
imp 10023 89
all 10024
imp 10025 89
= 9997 9982
imp 10027 89
all 10028
imp 10029 89
+ 142 464
+ 10031 1
+ 464 142
= 10032 10033
imp 10034 89
all 10035
imp 10036 89
+ 10033 1
= 10038 5
imp 10039 89
all 10040
imp 10041 89
= 10032 5
imp 10043 89
all 10044
imp 10045 89
imp 10042 10046
imp 10037 10047
+ 0 127
+ 464 608
+ 10050 1
= 10051 17
imp 10052 89
all 10053
imp 10054 89
= 10051 5
imp 10056 89
all 10057
imp 10058 89
imp 123 10059
imp 10055 10060
all 10061
+ 17 127
spec 140 10063 2024
spec 10062 1890 10064
spec 10048 10049 10065
= 10063 1890
= 9996 1
imp 10068 10046
spec 125 10063 2024
spec 10069 1890 10070
= 1 9982
spec 4425 17 4426
refl 1890
law 10074
subst 10072 1890 10063 10073 10075
mp 10067 10071 10076
mp 10030 10066 10077
= 143 9998
imp 10079 89
all 10080
imp 10081 89
= 10038 464
imp 10083 89
all 10084
imp 10085 89
imp 2456 10042
imp 10086 10087
+ 2961 1
= 10089 17
imp 10090 89
all 10091
imp 10092 89
= 10089 5
imp 10094 89
all 10095
imp 10096 89
imp 123 10097
imp 10093 10098
all 10099
spec 140 1890 2024
spec 10100 127 10101
spec 10088 10049 10102
mp 9987 10103 2024
= 127 10049
imp 5507 2456
spec 125 127 2024
spec 10106 10049 10107
= 1 9998
spec 3 127 2024
refl 10049
law 10111
subst 10109 10049 127 10110 10112
mp 10105 10108 10113
mp 10082 10104 10114
mp 10026 10078 10115
mp 10002 10022 10116
mp 9994 9995 10117
mp 944 9990 10118
intro 10119
= 8120 142
imp 10121 89
all 10122
imp 10123 89
= 9983 1040
imp 10125 89
all 10126
imp 10127 89
= 10038 2572
imp 10129 89
all 10130
imp 10131 89
+ 2572 1
= 10133 5
imp 10134 89
all 10135
imp 10136 89
imp 10137 10042
imp 10132 10138
spec 10100 1075 10101
spec 10139 127 10140
= 1890 1075
= 9982 1
imp 10143 10042
spec 125 1890 2024
spec 10144 1075 10145
= 1 1040
refl 1075
law 10148
subst 10147 1075 1890 2024 10149
mp 10142 10146 10150
mp 10128 10141 10151
= 7909 142
imp 10153 89
all 10154
imp 10155 89
= 8120 2561
imp 10157 89
all 10158
imp 10159 89
= 10133 2762
imp 10161 89
all 10162
imp 10163 89
+ 2762 1
= 10165 5
imp 10166 89
all 10167
imp 10168 89
imp 10169 10137
imp 10164 10170
+ 9108 1
= 10172 17
imp 10173 89
all 10174
imp 10175 89
= 10172 5
imp 10177 89
all 10178
imp 10179 89
imp 123 10180
imp 10176 10181
all 10182
spec 140 1075 2024
spec 10183 1073 10184
spec 10171 127 10185
= 1885 464
imp 10187 89
all 10188
imp 10189 89
= 1552 608
imp 10191 89
all 10192
imp 10193 89
= 10133 6949
imp 10195 89
all 10196
imp 10197 89
imp 123 10198
imp 10194 10199
= 2221 615
imp 10201 89
all 10202
imp 10203 89
+ 9278 1
= 10205 7701
imp 10206 89
all 10207
imp 10208 89
imp 123 10209
imp 10204 10210
all 10211
= 2293 127
imp 10213 89
all 10214
imp 10215 89
+ 9450 1
= 10217 163
imp 10218 89
all 10219
imp 10220 89
imp 123 10221
imp 10216 10222
all 10223
all 10224
spec 172 142 2024
spec 10225 142 10226
spec 10212 1 10227
spec 10200 5 10228
spec 107 142 2024
mp 10190 10229 10230
imp 387 379
spec 221 5 2024
spec 10232 1 10233
mp 215 10234 2024
mp 219 10231 10235
mp 10160 10186 10236
= 1073 127
= 2561 1
imp 10239 10169
spec 125 1073 2024
spec 10240 127 10241
mp 10238 10242 2024
mp 10156 10237 10243
mp 10124 10152 10244
mp 9987 10120 10245
mp 7293 2024 10246
intro 10247
= 2186 142
imp 10249 89
all 10250
imp 10251 89
spec 10250 1 2024
= 7682 9982
+ 1 6949
= 10255 4424
= 6949 142
imp 10256 10257
+ 1 9278
= 10259 13
= 9278 5
imp 10260 10261
all 10262
spec 46 1042 2024
spec 10263 127 10264
spec 10258 142 10265
= 8775 1
+ 2561 1042
+ 2762 6949
= 10269 1
* 464 25
* 608 150
= 10272 1
= 10272 2186
refl 10271
law 10275
subst 10274 25 5 2024 10276
subst 10273 1040 9982 2024 10277
= 1 10272
* 608 128
+ 2762 2186
= 10280 10281
* 615 8
+ 7701 2258
= 10283 10284
all 10285
spec 74 464 2024
spec 10286 17 10287
spec 10282 1 10288
subst 10279 10271 10268 10289 10276
subst 10270 10271 9982 10278 10290
= 8775 10255
= 1 2762
refl 2561
law 10294
subst 10293 2561 142 2024 10295
refl 7682
law 10297
subst 10292 142 2561 10296 10298
subst 10267 10268 9982 10291 10299
mp 10254 10266 10300
mp 7290 10253 10301
intro 10302
mp 10252 2024 10303
intro 10304
gen 10305
mp 122 2024 10306
intro 10307
dne 10308
mp 7293 2024 10309
intro 10310
mp 215 10248 10311
intro 10312
dne 10313
mp 7293 2024 10314
intro 10315
gen 10316
mp 9981 2024 10317
intro 10318
dne 10319
mp 3768 2024 10320
intro 10321
gen 10322
mp 356 2024 10323
intro 10324
dne 10325
intro 10326
intro 10327
gen 10328
gen 10329
gen 10330
mp 1018 9978 10331
intro 10332
mp 989 2024 2024
intro 10334
intro 10335
mp 991 2024 10336
intro 10337
dne 10338
mp 383 2024 2024
intro 10340
intro 10341
mp 988 10339 10342
intro 10343
dne 10344
mp 383 2024 10345
mp 991 2024 8826
intro 10347
dne 10348
mp 512 2024 10349
imp 593 512
imp 468 10351
all 10352
imp 10353 89
imp 5836 10354
imp 10355 89
imp 10356 89
imp 6742 10357
mp 10356 2024 2024
intro 10359
intro 10360
mp 10358 2024 10361
intro 10362
dne 10363
mp 10353 2024 2024
intro 10365
intro 10366
mp 10355 10364 10367
intro 10368
dne 10369
spec 10352 1 10370
mp 593 10371 2024
mp 512 10372 2024
intro 10373
intro 10374
gen 10375
mp 995 10350 10376
intro 10377
mp 998 10346 10378
intro 10379
intro 10380
gen 10381
gen 10382
gen 10383
mp 1005 10333 10384
intro 10385
imp 958 89
all 10387
imp 10388 89
imp 7905 89
all 10390
imp 10391 89
spec 10390 1 2024
imp 1142 7905
imp 1183 7932
all 10395
imp 8025 7958
all 10397
all 10398
spec 962 127 2024
spec 10399 17 10400
spec 10396 5 10401
spec 10394 1 10402
mp 934 10403 2024
mp 958 10393 10404
intro 10405
mp 10392 2024 10406
intro 10407
gen 10408
mp 936 2024 10409
intro 10410
dne 10411
mp 10389 2024 10412
intro 10413
gen 10414
mp 939 8560 10415
intro 10416
dne 10417
mp 981 2024 10418
intro 10419
= 5 5
imp 206 10421
+ 59 17
= 10423 17
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 201 10428
imp 10429 89
imp 344 10430
imp 10431 89
imp 10422 10432
imp 10433 89
spec 979 5 2024
intro 4522
mp 10422 2024 10436
mp 10431 10437 8626
intro 10438
mp 10434 10435 10439
intro 10440
mp 981 2024 10441
intro 10442
mp 207 10420 10443
intro 10444
dne 10445
gen 10446
gen 10447
mp 983 10386 10448
intro 10449
mp 946 2024 8661
mp 519 2024 8654
spec 949 5 2024
mp 933 2024 8040
intro 10454
dne 10455
mp 931 10453 10456
intro 10457
mp 951 10452 10458
intro 10459
intro 10460
mp 955 10451 10461
intro 10462
intro 10463
gen 10464
gen 10465
gen 10466
gen 10467
mp 963 10450 10468
intro 10469
spec 437 1 2024
mp 344 10471 2024
imp 7815 89
all 10473
imp 10474 89
imp 7828 89
all 10476
imp 10477 89
subst 965 5 208 2024 4522
= 7 183
imp 10480 89
all 10481
imp 10482 89
+ 1486 5
= 10484 142
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
imp 10491 89
all 10492
spec 415 1 2024
spec 414 17 10494
+ 4033 1
= 10496 464
imp 10497 89
imp 7452 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
= 7 659
imp 10507 89
all 10508
imp 10509 89
+ 664 1
= 10511 608
imp 10512 89
imp 10510 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
spec 10519 1 2024
imp 682 10486
imp 10523 89
spec 10501 5 2024
mp 682 2024 2024
mp 10485 10526 2024
intro 10527
mp 10524 10525 10528
intro 10529
mp 10503 10522 10530
intro 10531
mp 10521 2024 10532
intro 10533
gen 10534
mp 10487 2024 10535
intro 10536
dne 10537
intro 10538
mp 10488 2024 2024
intro 10540
intro 10541
mp 10490 2024 10542
intro 10543
dne 10544
mp 10488 10539 10545
intro 10546
mp 10483 2024 2024
intro 10548
intro 10549
mp 10490 2024 10550
intro 10551
dne 10552
mp 10483 10547 10553
intro 10554
mp 10491 10555 2024
mp 10506 2024 10556
intro 10557
gen 10558
mp 10493 10495 10559
intro 10560
dne 10561
subst 10478 208 5 10479 10562
mp 10475 2024 10563
intro 10564
gen 10565
mp 211 10472 10566
intro 10567
dne 10568
intro 10569
gen 10570
gen 10571
mp 943 10470 10572
intro 10573
mp 102 2024 7055
spec 92 1 2024
mp 92 2024 10576
intro 2024
intro 10578
gen 10579
mp 922 10577 10580
intro 10581
mp 925 10575 10582
intro 10583
gen 10584
mp 929 10574 10585
intro 10586
spec 229 1 2024
spec 228 0 10588
mp 917 10589 2024
mp 112 10590 6602
intro 10591
gen 10592
mp 919 10587 10593
intro 10594
imp 1451 89
all 10596
imp 10597 89
imp 913 10598
all 10599
imp 1425 89
all 10601
imp 10602 89
ind 913
spec 10601 51 2024
mp 330 10605 2024
intro 10606
mp 10603 10604 10607
imp 5328 89
all 10609
imp 10610 89
spec 10609 58 2024
* 659 127
s 10613
+ 10614 1
= 10615 5279
imp 10616 89
all 10617
imp 10618 89
+ 5284 10613
= 17 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
imp 10627 89
imp 5276 10628
imp 10629 89
imp 10630 89
imp 276 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 1485 10639
spec 909 5 2024
spec 10640 1 10641
mp 868 10642 2024
mp 907 10612 10643
intro 10644
mp 10611 2024 10645
intro 10646
gen 10647
mp 912 2024 10648
intro 10649
dne 10650
intro 10651
gen 10652
mp 10600 10608 10653
mp 914 10595 10654
intro 10655
* 659 142
s 10657
+ 10658 1
= 10659 5279
imp 10660 89
all 10661
imp 10662 89
+ 5284 10657
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 89
imp 5276 10672
imp 10673 89
imp 10674 89
imp 276 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
* 869 464
s 10684
+ 10685 1
= 10686 5392
imp 10687 89
all 10688
imp 10689 89
+ 5397 10684
= 17 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10690 10696
imp 10697 89
imp 10698 89
imp 5389 10699
imp 10700 89
imp 10701 89
imp 276 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
= 7 477
imp 10711 89
all 10712
imp 10713 89
* 1 477
+ 10715 5
= 608 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10714 10721
imp 10722 89
imp 10723 295
imp 5386 10724
all 10725
all 10726
imp 10727 89
imp 10698 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 624 295
imp 5462 10736
all 10737
all 10738
imp 10739 89
imp 5481 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
* 398 17
= 819 788
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 785 10754
imp 10755 89
imp 10756 295
imp 779 10757
all 10758
all 10759
imp 10760 89
imp 775 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
all 10769
all 10770
spec 811 5 2024
spec 10771 1 10772
spec 809 398 10773
spec 10748 10749 10774
* 1544 608
s 10776
+ 10777 1
= 10778 5468
imp 10779 89
all 10780
imp 10781 89
+ 5473 10776
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10790 89
imp 5465 10791
imp 10792 89
imp 10793 89
imp 276 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
= 184 1930
imp 10803 89
all 10804
imp 10805 89
imp 10806 315
all 10807
all 10808
* 1744 615
s 10810
+ 10811 1
s 1744
* 10813 5
s 10814
= 10812 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 10810
= 17 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
imp 10828 89
imp 10809 10829
imp 10830 89
imp 10831 89
imp 276 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
= 127 269
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 267 10845
imp 10846 89
= 464 307
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 305 10852
imp 10853 89
imp 5886 10854
imp 5462 10855
all 10856
all 10857
= 127 10783
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10782 10863
imp 10864 89
imp 10865 89
imp 10858 10866
imp 10867 89
imp 10868 89
imp 10847 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
spec 10838 5 2024
spec 10872 1 2024
= 261 6357
imp 10877 89
all 10878
imp 10879 89
+ 6362 51
= 142 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10880 10886
imp 10887 89
= 331 869
imp 10889 89
all 10890
imp 10891 89
= 331 1544
imp 10893 89
all 10894
imp 10895 89
* 51 142
s 10897
= 7 10898
imp 10899 89
all 10900
imp 10901 89
* 1 10898
+ 10903 5
= 464 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10902 10909
imp 10910 89
imp 10911 6352
imp 10896 10912
spec 10726 0 2024
spec 10913 51 10914
spec 335 464 2024
mp 10892 10915 10916
mp 10888 10917 2024
mp 276 2024 10918
= 5 615
imp 10920 89
* 299 464
s 10922
= 298 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 296
= 608 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
+ 299 1
= 10937 1744
imp 10938 89
all 10939
imp 10940 89
+ 4779 1
= 10942 1709
imp 10943 89
all 10944
imp 10945 89
* 4779 608
s 10947
= 7 10948
imp 10949 89
all 10950
imp 10951 89
* 1 10948
+ 10953 5
= 615 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10952 10959
imp 10960 89
* 4779 142
s 10962
= 7 10963
imp 10964 89
all 10965
imp 10966 89
* 1 10963
+ 10968 5
= 464 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10967 10974
imp 10975 89
imp 10961 10976
imp 10946 10977
imp 795 10723
imp 10806 10979
all 10980
spec 10981 6 2024
spec 10978 58 10982
= 10942 6
imp 10984 89
all 10985
imp 10986 89
imp 6056 10987
spec 190 6 2024
spec 10988 615 10989
mp 1638 10990 2024
mp 10941 10983 10991
* 398 608
s 10993
= 7 10994
imp 10995 89
all 10996
imp 10997 89
* 1 10994
+ 10999 5
= 615 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 10998 11005
imp 11006 89
= 6007 10948
imp 11008 89
all 11009
imp 11010 89
+ 10953 4033
= 615 11012
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 11011 11017
imp 11018 89
imp 11007 11019
imp 2386 11020
* 299 615
s 11022
= 298 11023
imp 11024 89
all 11025
imp 11026 89
* 1 11023
+ 11028 296
= 786 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11027 11034
imp 11035 89
imp 795 11036
imp 1740 11037
all 11038
spec 11039 5 2024
spec 11021 1 11040
mp 1638 11041 2024
all 10981
= 184 2134
imp 11044 89
all 11045
imp 11046 89
imp 11047 829
all 11048
all 11049
= 761 1709
imp 11051 89
all 11052
imp 11053 89
imp 720 11007
imp 11054 11055
imp 11050 11056
= 184 1607
imp 11058 89
all 11059
imp 11060 89
* 183 819
s 11062
= 7 11063
imp 11064 89
all 11065
imp 11066 89
* 1 11063
+ 11068 5
= 1558 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11067 11074
imp 11075 89
imp 11076 795
imp 11061 11077
all 11078
all 11079
imp 10723 795
imp 10806 11081
imp 11080 11082
all 11083
* 183 1558
s 11085
= 7 11086
imp 11087 89
all 11088
imp 11089 89
* 1 11086
+ 11091 5
= 1701 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11090 11097
imp 11098 89
imp 11099 828
imp 607 11100
all 11101
all 11102
imp 624 828
imp 836 11104
imp 11103 11105
all 11106
all 11107
* 183 1701
s 11109
= 7 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 5
= 1606 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
= 1558 617
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 614 11128
imp 11129 89
imp 11123 11130
imp 607 11131
all 11132
all 11133
= 786 739
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 737 11139
imp 11140 89
imp 11141 11076
imp 836 11142
imp 11134 11143
all 11144
all 11145
all 11146
* 183 1606
s 11148
= 7 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 5
= 1569 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
imp 11162 624
imp 607 11163
all 11164
all 11165
imp 843 11099
imp 836 11167
imp 11166 11168
all 11169
all 11170
all 11171
all 11172
= 1598 821
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 818 11178
imp 11179 89
imp 11180 624
imp 607 11181
all 11182
all 11183
= 1606 617
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 614 11189
imp 11190 89
imp 843 11191
imp 836 11192
imp 11184 11193
all 11194
all 11195
all 11196
all 11197
all 11198
spec 852 464 2024
spec 11199 142 11200
spec 11173 127 11201
spec 11147 17 11202
spec 11108 1544 11203
spec 11084 5 11204
spec 11057 1 11205
mp 11043 11206 2024
mp 5386 11207 2024
mp 295 11208 2024
mp 10723 11042 11209
mp 10936 10992 11210
intro 11211
= 25 786
imp 11213 89
all 11214
imp 11215 89
imp 1186 6056
imp 136 11217
spec 225 5 2024
spec 11218 615 11219
= 761 6
imp 11221 89
all 11222
imp 11223 89
imp 11224 136
spec 367 5 2024
spec 11225 615 11226
mp 5386 11227 2024
mp 11216 11220 11228
mp 10921 11229 2024
mp 1638 11212 11230
mp 314 2024 11231
intro 11232
* 6 17
s 11234
+ 11235 1
s 6
* 11237 142
s 11238
= 11236 11239
imp 11240 89
all 11241
imp 11242 89
* 1 11239
+ 11244 11234
= 464 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 11243 11250
imp 11251 89
subst 965 5 615 2024 4522
+ 1711 1
s 1709
* 11255 142
s 11256
= 11254 11257
imp 11258 89
all 11259
imp 11260 89
* 1 11257
+ 11262 1710
= 464 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
* 1744 127
s 11271
= 7 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 5
= 142 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
= 1545 11272
imp 11286 89
all 11287
imp 11288 89
+ 11277 615
= 142 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
* 1709 142
s 11298
= 2604 11299
imp 11300 89
all 11301
imp 11302 89
* 1 11299
+ 11304 786
= 464 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11303 11310
imp 11311 89
= 7 11299
imp 11313 89
all 11314
imp 11315 89
+ 11304 5
= 464 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
imp 11324 4953
imp 11312 11325
* 1930 464
s 11327
= 184 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 17
= 608 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
= 7 11328
imp 11342 89
all 11343
imp 11344 89
+ 11333 5
= 608 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11345 11351
imp 11352 89
imp 11353 119
imp 11341 11354
all 11355
= 184 10994
imp 11357 89
all 11358
imp 11359 89
+ 10999 17
= 615 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11360 11366
imp 11367 89
imp 11007 119
imp 11368 11369
all 11370
all 11371
= 786 558
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 556 11377
imp 11378 89
= 786 713
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 712 11384
imp 11385 89
imp 11386 119
imp 11379 11387
all 11388
all 11389
all 11390
spec 726 127 2024
spec 11391 17 11392
spec 11372 615 11393
spec 11356 608 11394
spec 11326 1 11395
* 1744 464
s 11397
= 1545 11398
imp 11399 89
all 11400
imp 11401 89
* 1 11398
+ 11403 615
= 608 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11402 11409
imp 11410 89
= 2604 1744
imp 11412 89
all 11413
imp 11414 89
= 2620 1709
imp 11416 89
all 11417
imp 11418 89
* 1709 608
s 11420
= 7 11421
imp 11422 89
all 11423
imp 11424 89
* 1 11421
+ 11426 5
= 615 11427
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 11425 11432
imp 11433 89
imp 11434 11324
imp 11419 11435
spec 10981 615 2024
spec 11436 608 11437
spec 107 1544 2024
mp 11415 11438 11439
mp 11411 11440 2024
mp 11297 11396 11441
= 184 521
imp 11443 89
all 11444
imp 11445 89
* 1 521
+ 11447 17
= 464 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11446 11453
imp 11454 89
subst 11455 5 615 2024 2024
mp 11285 11442 11456
subst 11270 608 1 11457 2024
subst 11252 615 5 11253 11458
mp 314 2024 11459
intro 11460
mp 10921 11233 11461
intro 11462
dne 11463
intro 11464
intro 11465
gen 11466
gen 11467
mp 5389 2024 11468
mp 10698 11469 2024
intro 11470
mp 10701 10919 11471
intro 11472
mp 10704 10876 11473
intro 11474
mp 10874 10875 11475
intro 11476
intro 11477
mp 10727 2024 2024
intro 11479
intro 11480
mp 10729 2024 11481
intro 11482
dne 11483
mp 10727 11478 11484
intro 11485
mp 10698 2024 2024
intro 11487
intro 11488
mp 10729 2024 11489
intro 11490
dne 11491
mp 10698 11486 11492
intro 11493
mp 10730 11494 2024
mp 10840 2024 11495
intro 11496
gen 11497
mp 10732 2024 11498
intro 11499
dne 11500
mp 10802 2024 11501
intro 11502
gen 11503
mp 10735 10775 11504
intro 11505
dne 11506
intro 11507
mp 775 2024 2024
intro 11509
intro 11510
mp 858 2024 11511
intro 11512
dne 11513
mp 775 11508 11514
intro 11515
mp 856 2024 2024
intro 11517
intro 11518
mp 858 2024 11519
intro 11520
dne 11521
mp 856 11516 11522
intro 11523
mp 859 2024 2024
intro 11525
intro 11526
mp 861 2024 11527
intro 11528
dne 11529
mp 859 11524 11530
intro 11531
mp 861 2024 6303
intro 11533
dne 11534
mp 276 11532 11535
intro 11536
mp 862 11537 2024
mp 10710 2024 11538
intro 11539
gen 11540
mp 864 2024 11541
intro 11542
dne 11543
mp 10683 2024 11544
intro 11545
gen 11546
mp 867 2024 11547
intro 11548
dne 11549
intro 11550
gen 11551
gen 11552
mp 910 10656 11553
intro 11554
* 398 615
s 11556
= 7 11557
imp 11558 89
all 11559
imp 11560 89
* 1 11557
+ 11562 5
= 786 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11561 11568
imp 11569 89
imp 11570 89
all 11571
imp 828 89
all 11573
imp 11574 89
= 1558 288
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 286 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
all 11585
spec 435 608 2024
spec 11586 464 11587
spec 11575 5 11588
= 184 11557
imp 11590 89
all 11591
imp 11592 89
+ 11562 17
= 786 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 11593 11599
imp 11600 89
* 657 786
s 11602
= 7 11603
imp 11604 89
all 11605
imp 11606 89
* 1 11603
+ 11608 5
= 819 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11607 11614
imp 11615 89
* 657 608
s 11617
= 184 11618
imp 11619 89
all 11620
imp 11621 89
* 1 11618
+ 11623 17
= 615 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11622 11629
imp 11630 89
= 7 11618
imp 11632 89
all 11633
imp 11634 89
+ 11623 5
= 615 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 119
imp 11631 11644
* 659 615
s 11646
= 184 11647
imp 11648 89
all 11649
imp 11650 89
* 1 11647
+ 11652 17
= 786 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11651 11658
imp 11659 89
= 7 11647
imp 11661 89
all 11662
imp 11663 89
+ 11652 5
= 786 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11664 11670
imp 11671 89
imp 11672 119
imp 11660 11673
all 11674
* 398 786
s 11676
= 184 11677
imp 11678 89
all 11679
imp 11680 89
* 1 11677
+ 11682 17
= 819 11683
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 11681 11688
imp 11689 89
= 7 11677
imp 11691 89
all 11692
imp 11693 89
+ 11682 5
= 819 11695
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 11694 11700
imp 11701 89
imp 11702 119
imp 11690 11703
all 11704
all 11705
= 1558 558
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 556 11711
imp 11712 89
= 1558 713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 712 11718
imp 11719 89
imp 11720 119
imp 11713 11721
all 11722
all 11723
all 11724
spec 726 464 2024
spec 11725 142 11726
spec 11706 17 11727
spec 11675 1 11728
spec 11645 5 11729
imp 11616 11643
imp 1884 11731
imp 779 11077
all 11733
spec 11734 17 2024
spec 11732 1 11735
mp 2034 11736 2024
mp 11570 11737 2024
mp 6006 11730 11738
mp 6190 11739 2024
subst 11616 1 5 11740 2024
mp 11601 2024 11741
intro 11742
gen 11743
mp 11572 11589 11744
intro 11745
dne 11746
intro 11747
intro 11748
intro 11749
gen 11750
gen 11751
gen 11752
gen 11753
gen 11754
gen 11755
gen 11756
mp 853 11555 11757
intro 11758
imp 463 383
imp 344 11760
all 11761
+ 2226 1
= 11763 5
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11762 11768
imp 11769 89
imp 11770 89
imp 344 11771
imp 11772 89
imp 11773 89
all 11774
+ 608 127
+ 11776 1
= 11777 5
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 386 11782
imp 11783 89
imp 11784 89
imp 344 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
spec 396 128 2024
spec 11790 5 11791
imp 828 295
imp 1455 11793
all 11794
all 11795
imp 11796 89
imp 1526 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 795 746
imp 779 11806
all 11807
all 11808
imp 11809 89
all 11810
= 8 464
imp 11812 89
all 11813
imp 11814 89
imp 11815 383
imp 344 11816
all 11817
imp 828 746
imp 1455 11819
all 11820
all 11821
imp 11822 89
all 11823
imp 11824 89
imp 2462 11825
imp 11818 11826
imp 344 11827
= 2221 5
imp 11829 89
all 11830
imp 11831 89
imp 11076 746
imp 607 11833
all 11834
all 11835
imp 11836 89
all 11837
imp 11838 89
imp 11832 11839
imp 386 11840
imp 344 11841
all 11842
= 1701 617
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 614 11848
imp 11849 89
imp 11850 746
imp 607 11851
all 11852
all 11853
imp 11854 89
all 11855
imp 11856 89
imp 6052 11857
imp 386 11858
imp 344 11859
all 11860
all 11861
spec 759 142 2024
spec 11862 127 11863
spec 11843 17 11864
spec 11828 1 11865
mp 344 11866 2024
mp 11762 11867 2024
= 1885 2226
imp 11869 89
all 11870
imp 11871 89
= 1552 11776
imp 11873 89
all 11874
imp 11875 89
imp 11781 2462
imp 11876 11877
imp 123 11832
imp 2225 11879
all 11880
spec 140 142 2024
spec 11881 2094 11882
spec 11878 1 11883
= 2094 2094
spec 11870 5 2024
refl 2094
law 11887
mp 11885 11886 11888
intro 11889
mp 11872 11884 11890
mp 11767 11891 2024
mp 2456 11868 11892
imp 11076 295
imp 1638 11894
all 11895
all 11896
imp 11897 89
imp 4176 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
= 658 10614
imp 11907 89
all 11908
imp 11909 89
* 1 10614
+ 11911 142
= 5 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11910 11917
imp 11918 89
= 142 10716
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 10714 11924
imp 11925 89
= 127 10716
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 10714 11931
imp 11932 89
imp 11926 11933
imp 1455 11934
all 11935
all 11936
imp 11937 89
imp 11919 11938
imp 11939 89
imp 11940 89
all 11941
imp 11815 512
imp 344 11943
all 11944
imp 8353 593
imp 344 11946
all 11947
* 869 142
s 11949
= 184 11950
imp 11951 89
all 11952
imp 11953 89
* 1 11950
+ 11955 17
= 5 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11954 11961
imp 11962 89
= 464 617
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 614 11968
imp 11969 89
imp 11970 631
imp 1638 11971
all 11972
all 11973
imp 11974 89
imp 11963 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 379 11980
imp 11948 11981
imp 589 11982
imp 379 468
imp 344 11984
all 11985
= 5 6183
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 6182 11991
imp 11992 89
= 608 788
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 785 11998
imp 11999 89
= 127 788
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 785 12005
imp 12006 89
imp 12000 12007
imp 607 12008
all 12009
all 12010
imp 12011 89
imp 11993 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 463 12017
imp 11986 12018
imp 459 12019
all 12020
spec 647 1 2024
spec 646 5 12022
spec 12021 127 12023
spec 11983 17 12024
mp 340 12025 2024
mp 11945 12026 2024
= 11777 17
imp 12028 89
all 12029
imp 12030 89
= 128 11776
imp 12032 89
all 12033
imp 12034 89
+ 615 142
= 143 12036
imp 12037 89
all 12038
imp 12039 89
+ 12036 1
= 12041 5
imp 12042 89
all 12043
imp 12044 89
imp 12045 731
imp 12040 12046
spec 6585 2226 6586
spec 12047 5 12048
+ 17 464
= 12050 2226
spec 12033 464 2024
spec 9538 464 9539
mp 12051 12052 12053
intro 12054
mp 12035 12049 12055
mp 12031 12056 2024
mp 132 12027 12057
= 2212 2935
imp 12059 89
all 12060
imp 12061 89
+ 2940 608
= 17 12063
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 12062 12068
imp 12069 89
imp 11099 295
imp 2930 12071
all 12072
all 12073
imp 12074 89
imp 12070 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
spec 12081 1 2024
imp 828 11933
imp 1455 12085
all 12086
all 12087
imp 12088 89
imp 11919 12089
imp 12090 89
spec 11901 17 2024
mp 11919 2024 2024
= 464 11000
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 10998 12098
imp 12099 89
= 142 11000
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 10998 12105
imp 12106 89
imp 12100 12107
imp 2292 12108
= 464 788
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 785 12114
imp 12115 89
imp 12000 12116
imp 2930 12117
all 12118
spec 12119 5 2024
spec 12109 1 12120
mp 1455 12121 2024
* 398 819
s 12123
= 7 12124
imp 12125 89
all 12126
imp 12127 89
* 1 12124
+ 12129 5
= 1558 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12128 12135
imp 12136 89
imp 12137 12100
imp 2292 12138
imp 11099 12000
imp 2930 12140
all 12141
spec 12142 5 2024
spec 12139 1 12143
mp 1455 12144 2024
mp 828 12145 2024
mp 11926 12122 12146
intro 12147
intro 12148
gen 12149
gen 12150
mp 12088 12093 12151
intro 12152
mp 12091 12092 12153
intro 12154
mp 11903 12084 12155
intro 12156
intro 12157
mp 11937 2024 2024
intro 12159
intro 12160
mp 11939 2024 12161
intro 12162
dne 12163
mp 11937 12158 12164
intro 12165
intro 12093
intro 12167
mp 11939 2024 12168
intro 12169
dne 12170
mp 11919 12166 12171
intro 12172
mp 11940 12173 2024
mp 12083 2024 12174
intro 12175
gen 12176
mp 11942 12058 12177
intro 12178
dne 12179
mp 11906 2024 12180
intro 12181
gen 12182
mp 11811 11893 12183
intro 12184
dne 12185
intro 12186
mp 11767 2024 2024
intro 12188
intro 12189
mp 11769 2024 12190
intro 12191
dne 12192
mp 11767 12187 12193
intro 12194
mp 11762 2024 2024
intro 12196
intro 12197
mp 11769 2024 12198
intro 12199
dne 12200
mp 11762 12195 12201
intro 12202
mp 11770 2024 2024
intro 12204
intro 12205
mp 11772 2024 12206
intro 12207
dne 12208
mp 11770 12203 12209
intro 12210
mp 344 2024 2024
intro 12212
intro 12213
mp 11772 2024 12214
intro 12215
dne 12216
mp 344 12211 12217
intro 12218
mp 11773 12219 2024
mp 11805 2024 12220
intro 12221
gen 12222
mp 11775 11792 12223
intro 12224
dne 12225
gen 12226
gen 12227
gen 12228
gen 12229
mp 812 11759 12230
intro 12231
imp 795 11933
imp 1228 12233
all 12234
all 12235
imp 12236 89
all 12237
imp 12238 89
imp 379 12239
all 12240
spec 12240 5 2024
mp 7341 12242 7363
intro 12243
= 184 657
imp 12245 89
all 12246
imp 12247 89
imp 12248 12233
all 12249
all 12250
imp 12251 89
all 12252
imp 12253 89
imp 519 12254
imp 12240 12255
all 12256
= 2 17
imp 12258 89
all 12259
imp 12260 89
imp 280 747
all 12262
all 12263
imp 12264 89
all 12265
imp 12266 89
imp 12261 12267
ind 12240
= 0 288
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 286 12274
imp 12275 89
imp 10723 12276
imp 280 12277
all 12278
all 12279
spec 12265 0 2024
= 184 17
imp 12282 89
all 12283
imp 12284 89
spec 196 5 2024
= 761 0
imp 12287 89
all 12288
imp 12289 89
imp 112 6056
imp 12290 12291
spec 6069 0 6070
spec 12292 5 12293
mp 280 12294 2024
spec 112 5 2024
mp 12261 12295 12296
mp 12285 12286 12297
intro 12298
dne 12299
intro 12300
intro 12301
gen 12302
gen 12303
mp 12280 12281 12304
intro 12305
intro 12306
mp 12268 12269 12307
mp 379 2024 2024
imp 828 631
imp 4775 12310
all 12311
all 12312
imp 12313 89
all 12314
imp 12315 89
imp 11007 89
all 12317
imp 795 89
all 12319
imp 12320 89
= 819 288
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 286 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
all 12331
spec 435 464 2024
spec 12332 142 12333
spec 12321 5 12334
imp 11076 12007
imp 873 12336
all 12337
all 12338
imp 12339 89
all 12340
imp 12341 89
* 657 464
s 12343
= 184 12344
imp 12345 89
all 12346
imp 12347 89
* 1 12344
+ 12349 17
= 5 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 12348 12355
imp 12356 89
imp 12116 12007
imp 779 12358
all 12359
all 12360
imp 12361 89
imp 12357 12362
imp 12363 89
imp 12364 89
all 12365
imp 11815 1295
imp 344 12367
all 12368
* 659 608
s 12370
= 184 12371
imp 12372 89
all 12373
imp 12374 89
* 1 12371
+ 12376 17
= 5 12377
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12375 12382
imp 12383 89
= 608 821
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 818 12389
imp 12390 89
= 127 821
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 818 12396
imp 12397 89
imp 12391 12398
imp 1455 12399
all 12400
all 12401
imp 12402 89
imp 12384 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 11815 12408
imp 12369 12409
imp 3784 12410
imp 379 2078
imp 344 12412
all 12413
= 5 11594
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 11593 12419
imp 12420 89
= 615 11069
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 11067 12426
imp 12427 89
= 127 11069
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 11067 12433
imp 12434 89
imp 12428 12435
imp 607 12436
all 12437
all 12438
imp 12439 89
imp 12421 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 8353 12445
imp 12414 12446
imp 7543 12447
all 12448
= 786 617
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 614 12454
imp 12455 89
imp 12456 631
imp 607 12457
all 12458
all 12459
imp 12460 89
imp 603 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 379 12466
imp 596 12467
imp 589 12468
all 12469
all 12470
spec 647 5 2024
spec 12471 127 12472
spec 12449 17 12473
spec 12411 1 12474
mp 459 12475 2024
= 8 615
imp 12477 89
all 12478
imp 12479 89
imp 12480 1295
imp 344 12481
spec 12482 1 2024
mp 344 12483 2024
= 143 608
imp 12485 89
all 12486
imp 12487 89
imp 2456 123
imp 7439 12489
spec 140 1 2024
spec 139 127 12491
spec 12490 464 12492
mp 463 12493 2024
mp 12488 12494 2024
mp 8353 12484 12495
intro 12496
intro 12497
gen 12498
mp 471 12476 12499
= 2221 142
imp 12501 89
all 12502
imp 12503 89
imp 6052 123
imp 11216 12505
spec 139 608 12491
spec 12506 127 12507
* 657 615
s 12509
= 7 12510
imp 12511 89
all 12512
imp 12513 89
* 1 12510
+ 12515 5
= 786 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12514 12521
imp 12522 89
= 8 786
imp 12524 89
all 12525
imp 12526 89
imp 12523 12527
= 8 819
imp 12529 89
all 12530
imp 12531 89
imp 828 12532
all 12533
= 8 1558
imp 12535 89
all 12536
imp 12537 89
imp 11582 12538
all 12539
all 12540
spec 652 608 2024
spec 12541 464 12542
spec 12534 17 12543
spec 12528 1 12544
mp 11007 12545 2024
mp 12480 12508 12546
mp 12504 12547 2024
mp 463 12500 12548
imp 11099 12398
imp 5273 12550
all 12551
all 12552
imp 12553 89
all 12554
imp 12555 89
spec 12554 1 2024
= 5 464
imp 12558 89
= 608 11695
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 11694 12564
imp 12565 89
= 142 11695
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 11694 12571
imp 12572 89
imp 12566 12573
imp 2220 12574
= 464 11069
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 11067 12580
imp 12581 89
imp 12428 12582
imp 1638 12583
all 12584
spec 12585 5 2024
spec 12575 1 12586
mp 779 12587 2024
* 398 1558
s 12589
= 7 12590
imp 12591 89
all 12592
imp 12593 89
* 1 12590
+ 12595 5
= 1701 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12594 12601
imp 12602 89
imp 12603 12566
imp 2220 12604
imp 11123 12428
imp 1638 12606
all 12607
spec 12608 5 2024
spec 12605 1 12609
mp 779 12610 2024
mp 11076 12611 2024
mp 12116 12588 12612
intro 12613
spec 11218 464 11219
spec 11225 464 11226
mp 873 12616 2024
mp 7444 12615 12617
mp 12559 12618 2024
mp 779 12614 12619
mp 12007 2024 12620
intro 12621
* 6 786
s 12623
= 184 12624
imp 12625 89
all 12626
imp 12627 89
* 1 12624
+ 12629 17
= 142 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12628 12635
imp 12636 89
subst 965 5 464 2024 4522
* 869 819
s 12639
= 7 12640
imp 12641 89
all 12642
imp 12643 89
* 1 12640
+ 12645 5
= 1558 12646
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 12644 12651
imp 12652 89
* 1544 786
s 12654
= 7 12655
imp 12656 89
all 12657
imp 12658 89
* 1 12655
+ 12660 5
= 142 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12659 12666
imp 12667 89
= 658 12640
imp 12669 89
all 12670
imp 12671 89
+ 12645 142
= 1558 12673
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 12672 12678
imp 12679 89
* 1544 1558
s 12681
= 1568 12682
imp 12683 89
all 12684
imp 12685 89
* 1 12682
+ 12687 464
= 1701 12688
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 12686 12693
imp 12694 89
= 7 12682
imp 12696 89
all 12697
imp 12698 89
+ 12687 5
= 1701 12700
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12699 12705
imp 12706 89
imp 12707 5507
imp 12695 12708
* 1744 1701
s 12710
= 184 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 17
= 1606 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
= 7 12711
imp 12725 89
all 12726
imp 12727 89
+ 12716 5
= 1606 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 12728 12734
imp 12735 89
imp 12736 119
imp 12724 12737
all 12738
* 398 1606
s 12740
= 184 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 17
= 1569 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
= 7 12741
imp 12755 89
all 12756
imp 12757 89
+ 12746 5
= 1569 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12758 12764
imp 12765 89
imp 12766 119
imp 12754 12767
all 12768
all 12769
= 1598 558
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 556 12775
imp 12776 89
= 1598 713
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 712 12782
imp 12783 89
imp 12784 119
imp 12777 12785
all 12786
all 12787
all 12788
spec 726 819 2024
spec 12789 786 12790
spec 12770 464 12791
spec 12739 127 12792
spec 12709 1 12793
mp 12680 12794 2024
mp 12653 12795 2024
subst 12668 127 1 12796 2024
intro 12797
* 6 1558
s 12799
= 184 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 17
= 1701 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
subst 2079 464 5 12638 5053
subst 12813 5 464 12814 2024
mp 12653 12798 12815
subst 12637 464 5 12638 12816
mp 12007 2024 12817
intro 12818
mp 12559 12622 12819
intro 12820
dne 12821
intro 12822
intro 12823
gen 12824
gen 12825
mp 12339 12557 12826
intro 12827
intro 12828
mp 12361 2024 2024
intro 12830
intro 12831
mp 12363 2024 12832
intro 12833
dne 12834
mp 12361 12829 12835
intro 12836
mp 12357 2024 2024
intro 12838
intro 12839
mp 12363 2024 12840
intro 12841
dne 12842
mp 12357 12837 12843
intro 12844
mp 12364 12845 2024
mp 12556 2024 12846
intro 12847
gen 12848
mp 12366 12549 12849
intro 12850
dne 12851
mp 12342 2024 12852
intro 12853
gen 12854
mp 12318 12335 12855
intro 12856
dne 12857
mp 12316 2024 12858
intro 12859
gen 12860
mp 12238 12309 12861
intro 12862
dne 12863
intro 12864
= 25 183
imp 12866 89
all 12867
imp 12868 89
imp 201 123
imp 12869 12870
spec 139 208 12491
spec 12871 17 12872
spec 117 1 2024
mp 117 12873 12874
mp 519 12875 2024
mp 379 12865 12876
intro 12877
intro 12878
gen 12879
mp 12257 12308 12880
mp 12241 12244 12881
intro 12882
intro 12883
intro 12884
gen 12885
gen 12886
gen 12887
gen 12888
mp 760 12232 12889
intro 12890
+ 566 5
= 12892 464
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 712 12897
imp 12898 89
+ 566 17
= 12900 464
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 556 12905
imp 12906 89
= 761 12344
imp 12908 89
all 12909
imp 12910 89
* 12344 1
+ 12912 127
= 12913 608
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12911 12918
imp 12919 89
= 7 12344
imp 12921 89
all 12922
imp 12923 89
+ 12912 5
= 12925 608
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12924 12930
imp 12931 89
imp 12932 1185
imp 12920 12933
* 12371 1
+ 12935 17
= 12936 615
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12375 12941
imp 12942 89
= 7 12371
imp 12944 89
all 12945
imp 12946 89
+ 12935 5
= 12948 615
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12955 119
imp 12943 12956
all 12957
= 683 786
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 682 12963
imp 12964 89
= 404 786
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 402 12970
imp 12971 89
imp 12972 119
imp 12965 12973
all 12974
all 12975
spec 702 142 2024
spec 12976 281 12977
spec 12958 5 12978
spec 12934 1 12979
+ 12349 5
= 608 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12924 12986
imp 12987 89
imp 12988 12932
* 610 1
+ 12990 5
= 12991 615
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 614 12996
imp 12997 89
imp 624 12998
all 12999
= 786 288
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 286 13005
imp 13006 89
= 418 786
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 286 13012
imp 13013 89
imp 13007 13014
all 13015
all 13016
spec 707 142 2024
spec 13017 127 13018
spec 13000 17 13019
spec 12989 5 13020
mp 565 13021 2024
mp 12907 12980 13022
spec 12989 1 13020
mp 720 13024 2024
mp 12899 13023 13025
intro 13026
intro 13027
gen 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 727 12891 13033
intro 13034
mp 286 2024 2024
intro 13036
intro 13037
mp 294 2024 13038
intro 13039
dne 13040
mp 286 2024 13041
mp 292 2024 2024
intro 13043
intro 13044
mp 294 2024 13045
intro 13046
dne 13047
spec 12902 1 2024
* 524 5
+ 13050 17
= 13051 1
subst 1874 142 288 2024 5161
= 13051 42
= 566 557
spec 66 282 2024
spec 13055 1 13056
refl 418
law 13058
subst 13054 417 287 13057 13059
subst 13052 288 142 13053 13060
mp 419 13049 13061
intro 13062
mp 12904 2024 13063
intro 13064
gen 13065
mp 291 13048 13066
intro 13067
dne 13068
mp 422 13042 13069
intro 13070
intro 13071
gen 13072
gen 13073
gen 13074
gen 13075
mp 708 13035 13076
intro 13077
imp 669 89
all 13079
+ 664 17
= 665 13081
= 4424 9537
= 142 127
imp 13083 13084
spec 5147 17 5148
spec 13085 664 13086
+ 5508 142
= 13088 1
+ 5494 127
+ 5508 127
= 13090 13091
= 761 659
imp 13093 89
all 13094
imp 13095 89
= 658 869
imp 13097 89
all 13098
imp 13099 89
+ 1459 127
= 13101 608
+ 5494 142
= 13103 608
imp 13104 219
imp 13102 13105
imp 13100 13106
= 1568 1544
imp 13108 89
all 13109
imp 13110 89
+ 1642 142
= 13112 615
* 869 1
+ 13114 464
= 13115 615
imp 13116 219
imp 13113 13117
imp 13111 13118
all 13119
= 2212 1744
imp 13121 89
all 13122
imp 13123 89
+ 2934 464
= 13125 786
* 1544 1
+ 13127 17
= 13128 786
imp 13129 219
imp 13126 13130
imp 13124 13131
all 13132
all 13133
= 658 1709
imp 13135 89
all 13136
imp 13137 89
+ 1745 127
= 13139 819
* 1744 1
+ 13141 17
= 13142 819
imp 13143 219
imp 13140 13144
imp 13138 13145
all 13146
all 13147
all 13148
all 8401
spec 677 464 2024
spec 13150 142 13151
spec 13149 17 13152
spec 13134 127 13153
spec 13120 1 13154
spec 13107 5 13155
mp 13096 13156 2024
mp 669 13157 2024
mp 666 13158 2024
mp 123 6495 13159
= 1568 869
imp 13161 89
all 13162
imp 13163 89
= 13088 608
= 13090 608
imp 13166 379
imp 13165 13167
imp 13164 13168
= 2212 1544
imp 13170 89
all 13171
imp 13172 89
+ 1642 464
= 13174 615
+ 13114 142
= 13176 615
imp 13177 219
imp 13175 13178
imp 13173 13179
all 13180
= 1545 1744
imp 13182 89
all 13183
imp 13184 89
+ 2934 608
= 13186 786
imp 13187 13130
imp 13185 13188
all 13189
all 13190
spec 13149 127 13152
spec 13191 17 13192
spec 13181 5 13193
spec 13169 1 13194
mp 663 13195 2024
mp 666 13196 2024
mp 669 13197 2024
mp 219 13160 13198
subst 965 5 1 13199 4522
subst 1392 1 5 13200 5367
refl 13081
law 13202
subst 13092 5 1 13201 13203
= 1 13101
refl 668
law 13206
subst 13205 668 464 2024 13207
subst 5041 668 13081 13204 13208
subst 13089 464 13081 13209 2024
mp 13082 13087 13210
mp 5506 2024 13211
intro 13212
gen 13213
mp 13080 2024 13214
intro 13215
dne 13216
mp 37 2024 13217
intro 13218
gen 13219
mp 686 2024 13220
intro 13221
dne 13222
intro 13223
mp 694 2024 2024
intro 13225
intro 13226
mp 696 2024 13227
intro 13228
dne 13229
mp 694 13224 13230
intro 13231
mp 402 2024 2024
intro 13233
intro 13234
mp 696 2024 13235
intro 13236
dne 13237
mp 402 13232 13238
intro 13239
mp 697 13240 2024
intro 13241
mp 687 2024 2024
intro 13243
intro 13244
mp 689 2024 13245
intro 13246
dne 13247
mp 687 13242 13248
intro 13249
intro 10526
intro 13251
mp 689 2024 13252
intro 13253
dne 13254
mp 682 13250 13255
intro 13256
mp 690 13257 2024
intro 13258
intro 13259
gen 13260
gen 13261
gen 13262
gen 13263
mp 703 13078 13264
intro 13265
s 13088
+ 13267 1
= 13268 13088
imp 13269 89
all 13270
imp 13271 89
spec 196 665 2024
+ 13101 1
= 13274 13088
imp 13275 89
all 13276
imp 13277 89
= 13268 13101
imp 13279 89
all 13280
imp 13281 89
+ 6228 464
s 13283
+ 13284 1
* 869 17
+ 13286 142
= 13285 13287
imp 13288 89
all 13289
imp 13290 89
+ 13287 1
= 13292 5
imp 13293 89
all 13294
imp 13295 89
= 13285 5
imp 13297 89
all 13298
imp 13299 89
imp 13296 13300
imp 13291 13301
* 1544 142
+ 13303 608
s 13304
+ 13305 1
= 13306 17
imp 13307 89
all 13308
imp 13309 89
= 13306 5
imp 13311 89
all 13312
imp 13313 89
imp 123 13314
imp 13310 13315
all 13316
s 665
spec 140 13318 2024
spec 13317 668 13319
spec 13302 665 13320
+ 5508 659
+ 13322 1
= 13323 13101
imp 13324 89
all 13325
imp 13326 89
= 13268 13322
imp 13328 89
all 13329
imp 13330 89
+ 6228 869
= 13285 13332
imp 13333 89
all 13334
imp 13335 89
+ 13332 1
= 13337 5
imp 13338 89
all 13339
imp 13340 89
imp 13341 13300
imp 13336 13342
+ 664 657
spec 13317 13344 13319
spec 13343 668 13345
+ 5508 657
+ 13347 1
= 13348 13322
imp 13349 89
all 13350
imp 13351 89
= 13268 13347
imp 13353 89
all 13354
imp 13355 89
+ 6228 659
= 13285 13357
imp 13358 89
all 13359
imp 13360 89
+ 13357 1
= 13362 5
imp 13363 89
all 13364
imp 13365 89
imp 13366 13300
imp 13361 13367
+ 664 398
spec 13317 13369 13319
spec 13368 13344 13370
= 13318 13369
= 13267 1
imp 13373 13300
spec 125 13318 2024
spec 13374 13369 13375
= 1 13347
addS 664 127
law 13378
refl 13369
law 13380
subst 13377 13369 13318 13379 13381
mp 13372 13376 13382
mp 13356 13371 13383
+ 5508 1
= 13385 5508
imp 13386 89
all 13387
imp 13388 89
+ 6228 1
= 13390 6228
imp 13391 89
all 13392
imp 13393 89
+ 6228 5
= 13362 13395
imp 13396 89
all 13397
imp 13398 89
imp 2452 13399
imp 13394 13400
+ 13303 1
= 13402 13303
imp 13403 89
all 13404
imp 13405 89
+ 13303 17
+ 13407 1
+ 13303 5
= 13408 13409
imp 13410 89
all 13411
imp 13412 89
imp 123 13413
imp 13406 13414
all 13415
+ 11397 1
= 13417 127
imp 13418 89
all 13419
imp 13420 89
+ 11397 17
+ 13422 1
= 13423 150
imp 13424 89
all 13425
imp 13426 89
imp 123 13427
imp 13421 13428
all 13429
all 13430
spec 159 664 2024
spec 13431 664 13432
spec 13416 398 13433
spec 13401 657 13434
spec 107 664 2024
mp 13389 13435 13436
mp 663 13437 2024
mp 13352 13384 13438
mp 13331 13346 13439
+ 1459 1
= 13441 13101
imp 13442 89
all 13443
imp 13444 89
= 13323 1459
imp 13446 89
all 13447
imp 13448 89
= 13337 13286
imp 13450 89
all 13451
imp 13452 89
+ 13286 1
= 13454 5
imp 13455 89
all 13456
imp 13457 89
imp 13458 13341
imp 13453 13459
+ 13303 1544
+ 13461 1
= 13462 17
imp 13463 89
all 13464
imp 13465 89
= 13462 5
imp 13467 89
all 13468
imp 13469 89
imp 123 13470
imp 13466 13471
all 13472
spec 140 13344 2024
spec 13473 667 13474
spec 13460 668 13475
* 659 183
+ 13477 1
= 13478 1459
imp 13479 89
all 13480
imp 13481 89
= 13323 13477
imp 13483 89
all 13484
imp 13485 89
* 869 398
= 13337 13487
imp 13488 89
all 13489
imp 13490 89
+ 13487 1
= 13492 5
imp 13493 89
all 13494
imp 13495 89
imp 13496 13341
imp 13491 13497
* 657 6
spec 13473 13499 13474
spec 13498 667 13500
= 13344 13499
= 13322 1
imp 13503 13341
spec 125 13344 2024
spec 13504 13499 13505
= 1 13477
mulS 657 5
law 13508
refl 13499
law 13510
subst 13507 13499 13344 13509 13511
mp 13502 13506 13512
mp 13486 13501 13513
= 13492 1642
imp 13515 89
all 13516
imp 13517 89
imp 6056 13518
imp 6227 13519
= 1545 1544
imp 13521 89
all 13522
imp 13523 89
* 1544 17
+ 13525 1
= 13526 2934
imp 13527 89
all 13528
imp 13529 89
imp 123 13530
imp 13524 13531
all 13532
= 2604 127
imp 13534 89
all 13535
imp 13536 89
* 1744 17
+ 13538 1
= 13539 163
imp 13540 89
all 13541
imp 13542 89
imp 123 13543
imp 13537 13544
all 13545
all 13546
spec 172 657 2024
spec 13547 657 13548
spec 13533 6 13549
spec 13520 1 13550
mp 6223 13551 6262
mp 201 13552 2024
mp 13482 13514 13553
mp 13449 13476 13554
= 668 668
spec 13443 17 2024
mp 13556 13557 13207
intro 13558
mp 13445 13555 13559
mp 13327 13440 13560
mp 13282 13321 13561
= 668 665
= 13101 1
imp 13564 13296
spec 125 668 2024
spec 13565 665 13566
= 1 13088
refl 665
law 13569
subst 13568 665 464 2024 13570
subst 13564 464 665 13571 2024
mp 13563 13567 13572
mp 13278 13562 13573
mp 13272 13273 13574
intro 13575
imp 219 89
spec 655 1 2024
spec 654 5 13578
mp 13577 13579 2024
mp 201 13576 13580
intro 13581
dne 13582
intro 13583
intro 13584
intro 13585
gen 13586
gen 13587
gen 13588
gen 13589
gen 13590
gen 13591
mp 678 13266 13592
intro 13593
imp 1392 89
spec 225 1 2024
spec 224 5 13596
mp 219 13597 10235
imp 1185 136
spec 125 5 2024
spec 13599 1 13600
subst 1392 1 5 2024 5367
mp 119 13601 13602
mp 123 2024 13603
intro 13604
mp 13595 13598 13605
intro 13606
gen 13607
gen 13608
mp 656 13594 13609
intro 13610
+ 5 287
= 13612 142
spec 7437 287 2024
* 5 524
+ 17 13615
= 13616 1
spec 4492 287 4493
subst 13617 288 142 13053 13618
mp 13613 13614 13619
intro 13620
mp 7439 2024 13621
intro 13622
gen 13623
mp 291 13048 13624
intro 13625
dne 13626
intro 13627
gen 13628
gen 13629
gen 13630
gen 13631
mp 653 13611 13632
intro 13633
s 8425
* 13635 1
* 12344 17
s 13637
= 13636 13638
imp 13639 89
all 13640
imp 13641 89
imp 1137 13642
all 13643
imp 13644 89
all 13645
imp 219 468
imp 344 13647
all 13648
* 6 608
s 13650
* 13651 1
* 10994 17
s 13653
= 13652 13654
imp 13655 89
all 13656
imp 13657 89
imp 519 13658
all 13659
imp 13660 89
all 13661
imp 13662 89
imp 13649 13663
imp 459 13664
spec 538 17 2024
spec 13665 5 13666
mp 589 13667 2024
mp 596 13668 2024
+ 12349 127
= 5 13670
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 12911 13675
imp 13676 89
imp 795 12007
imp 779 13678
all 13679
all 13680
imp 13681 89
imp 13677 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
s 13050
* 523 464
+ 13689 17
* 13688 13690
+ 464 13691
= 13692 558
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 556 13697
imp 13698 89
* 12371 127
s 13700
* 12370 615
+ 13702 142
* 13701 13703
+ 615 13704
= 13705 617
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 614 13710
imp 13711 89
imp 624 13712
imp 607 13713
all 13714
all 13715
imp 13716 89
imp 13699 13717
imp 13718 89
s 417
* 281 142
+ 13721 5
* 13720 13722
+ 142 13723
spec 13685 13724 2024
= 25 523
imp 13726 89
all 13727
imp 13728 89
imp 136 11224
spec 190 5 2024
spec 13730 281 13731
= 143 523
imp 13733 89
all 13734
imp 13735 89
imp 2456 136
imp 8349 13737
imp 123 731
imp 1896 13739
all 13740
spec 140 5 2024
spec 13741 127 13742
spec 13738 281 13743
mp 2015 13744 2024
+ 10897 1
= 13746 523
imp 13747 89
all 13748
imp 13749 89
= 143 10897
imp 13751 89
all 13752
imp 13753 89
* 51 464
= 1885 13755
imp 13756 89
all 13757
imp 13758 89
+ 13755 1
= 13760 5
imp 13761 89
all 13762
imp 13763 89
imp 13764 2456
imp 13759 13765
spec 2465 6356 2466
spec 13766 281 13767
= 127 6356
spec 10106 6356 10107
= 1 10897
spec 56 127 2024
refl 6356
law 13773
subst 13771 6356 127 13772 13774
mp 13769 13770 13775
mp 13754 13768 13776
= 143 142
imp 13778 89
all 13779
imp 13780 89
= 13760 664
imp 13782 89
all 13783
imp 13784 89
imp 2456 13785
imp 8309 13786
= 331 659
imp 13788 89
all 13789
imp 13790 89
+ 5949 1
= 13792 1459
imp 13793 89
all 13794
imp 13795 89
imp 123 13796
imp 13791 13797
all 13798
= 13792 163
imp 13800 89
all 13801
imp 13802 89
imp 123 13803
imp 589 13804
all 13805
all 13806
spec 172 51 2024
spec 13807 183 13808
spec 13799 127 13809
spec 13787 127 13810
spec 335 17 2024
mp 8305 13811 13812
spec 107 127 2024
mp 13781 13813 13814
mp 13750 13777 13815
mp 13736 13745 13816
mp 13729 13732 13817
mp 556 2024 13818
* 1 13722
+ 13820 142
* 13821 282
+ 13822 5
= 13724 13823
spec 13694 13821 2024
s 566
* 13826 13690
+ 464 13827
* 1 13690
+ 13829 464
* 13830 524
+ 13831 17
= 13828 13832
s 12912
* 12343 608
+ 13835 5
* 13834 13836
+ 608 13837
* 1 13836
+ 13839 608
* 13840 12344
+ 13841 5
= 13838 13842
all 13843
s 12935
* 12370 17
+ 13846 5
* 13845 13847
+ 17 13848
* 1 13847
+ 13850 17
* 13851 12371
+ 13852 5
= 13849 13853
all 13854
all 13855
spec 551 281 2024
spec 13856 142 13857
spec 13844 5 13858
spec 13833 1 13859
mp 13824 13825 13860
intro 13861
mp 13696 13819 13862
intro 13863
mp 13699 2024 13864
= 12990 13704
imp 13866 89
all 13867
imp 13868 89
* 11557 1
= 13870 5
imp 13871 89
all 13872
imp 13873 89
+ 786 5
= 13875 11594
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 11593 13880
imp 13881 89
imp 13874 13882
imp 11601 13883
+ 13835 127
* 13638 13885
= 184 11603
imp 13887 89
all 13888
imp 13889 89
+ 11608 17
= 819 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13890 13896
imp 13897 89
* 11603 1
= 13899 5
imp 13900 89
all 13901
imp 13902 89
+ 819 5
= 13904 13891
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13890 13909
imp 13910 89
imp 13903 13911
imp 13898 13912
all 13913
= 184 12124
imp 13915 89
all 13916
imp 13917 89
+ 12129 17
= 1558 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13918 13924
imp 13925 89
* 12124 1
= 13927 5
imp 13928 89
all 13929
imp 13930 89
+ 1558 5
= 13932 13919
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13918 13937
imp 13938 89
imp 13931 13939
imp 13926 13940
all 13941
all 13942
= 1701 558
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 556 13948
imp 13949 89
+ 1701 5
= 13951 558
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 556 13956
imp 13957 89
imp 570 13958
imp 13950 13959
all 13960
all 13961
all 13962
spec 584 608 2024
spec 13963 464 13964
spec 13943 5 13965
spec 13914 1 13966
spec 13884 13886 13967
mp 624 13968 2024
= 12990 13701
imp 13970 89
all 13971
imp 13972 89
* 869 615
s 13974
* 13975 142
s 13976
= 13870 13977
imp 13978 89
all 13979
imp 13980 89
* 13977 5
= 13870 13982
imp 13983 89
all 13984
imp 13985 89
imp 13981 13986
= 13899 17
imp 13988 89
all 13989
imp 13990 89
= 13899 69
imp 13992 89
all 13993
imp 13994 89
imp 13991 13995
all 13996
spec 364 13635 2024
spec 13997 13638 13998
spec 13987 13885 13999
* 6 615
s 14001
* 14002 1
= 14003 13977
imp 14004 89
all 14005
imp 14006 89
imp 2425 14007
spec 14008 5 2024
mp 607 14009 2024
mp 13973 14000 14010
mp 13869 13969 14011
intro 14012
intro 14013
gen 14014
gen 14015
mp 13716 13865 14016
intro 14017
mp 13719 13725 14018
intro 14019
mp 13687 2024 14020
intro 14021
gen 14022
mp 13646 13669 14023
intro 14024
dne 14025
intro 14026
intro 14027
intro 14028
gen 14029
gen 14030
gen 14031
gen 14032
mp 648 13634 14033
intro 14034
mp 556 2024 2024
intro 14036
intro 14037
mp 564 2024 14038
intro 14039
dne 14040
mp 556 2024 14041
mp 562 2024 2024
intro 14043
intro 14044
mp 564 2024 14045
intro 14046
dne 14047
= 2298 13670
imp 14049 89
all 14050
imp 14051 89
= 12912 17
imp 14053 89
all 14054
+ 12376 142
= 1897 14056
imp 14057 89
all 14058
imp 14059 89
* 8 12344
+ 14061 127
= 2298 14062
spec 14058 8 2024
* 18 12371
+ 14065 142
= 9537 14066
* 5 12344
+ 14068 127
subst 2205 608 14069 2024 4989
* 17 12371
+ 14071 142
+ 14072 1
= 14073 14066
* 12371 5
= 1 14075
refl 12912
law 14077
subst 14076 12912 17 2024 14078
subst 945 17 12912 14079 4814
+ 14072 14075
= 14081 1
* 1 6877
* 5 6877
* 5 464
+ 14085 127
+ 14084 14086
+ 5 14087
+ 4554 14088
+ 14083 14089
+ 1 14090
= 1 14066
= 14066 1
+ 14084 14085
+ 5 14094
+ 4554 14095
+ 14083 14096
+ 1 14097
+ 14098 127
* 5 6937
* 17 6937
+ 14101 9119
+ 17 14102
+ 9255 14103
+ 14100 14104
+ 5 14105
+ 14106 142
= 14107 1
+ 14097 127
+ 1 14109
+ 14105 142
+ 5 14111
= 14112 8
= 14111 1
+ 14096 127
+ 14083 14115
+ 14104 142
+ 14100 14117
+ 14100 1
= 14118 14119
= 14117 1
+ 14095 127
+ 4554 14122
+ 14103 142
+ 9255 14124
+ 9255 1
= 14125 14126
= 14124 1
+ 14094 127
+ 5 14129
+ 14102 142
+ 17 14131
= 14132 25
+ 14102 1
+ 9119 1
+ 14101 14135
= 14134 14136
* 608 615
* 127 14138
+ 14139 5
+ 14140 1
+ 14139 8
= 14141 14142
all 14143
spec 23 14084 2024
spec 14144 14085 14145
spec 14137 127 14146
refl 14130
law 14148
subst 14133 14129 14087 14147 14149
+ 14103 1
+ 17 14134
= 14151 14152
spec 4435 14094 4436
spec 14153 127 14154
subst 14128 14130 14088 14150 14155
refl 14123
law 14157
subst 14127 14122 14088 14156 14158
+ 14104 1
+ 9255 14151
= 14160 14161
+ 9257 5
+ 14163 1
+ 9257 8
= 14164 14165
all 14166
spec 23 4554 2024
spec 14167 14095 14168
spec 14162 127 14169
subst 14121 14123 14089 14159 14170
refl 14116
law 14172
subst 14120 14115 14089 14171 14173
+ 14105 1
+ 14100 14160
= 14175 14176
* 17 14138
+ 14178 5
+ 14179 1
+ 14178 8
= 14180 14181
all 14182
spec 23 14083 2024
spec 14183 14096 14184
spec 14177 127 14185
subst 14114 14116 14090 14174 14186
refl 14110
law 14188
subst 14113 14109 14090 14187 14189
+ 14106 1
+ 5 14175
= 14191 14192
spec 23 1 2024
spec 22 14097 14194
spec 14193 127 14195
subst 14108 14110 14091 14190 14196
= 14066 4424
= 14065 1
+ 6877 464
+ 51 14200
* 13 14201
+ 6937 608
+ 51 14203
* 9947 14204
= 14205 1
+ 14083 4554
+ 1 14207
+ 14208 14095
+ 14100 9255
+ 5 14210
+ 14211 14103
= 14212 1
+ 14207 14095
+ 1 14214
+ 14210 14103
+ 5 14216
= 14217 8
+ 14210 1
+ 14100 14126
= 14219 14220
spec 14183 4554 14184
spec 14221 14095 14222
refl 14215
law 14224
subst 14218 14214 14097 14223 14225
+ 14211 1
+ 5 14219
= 14227 14228
spec 22 14207 14194
spec 14229 14095 14230
subst 14213 14215 14098 14226 14231
* 1 14201
* 5 14201
+ 14233 14234
* 5 14204
* 17 14204
+ 14236 14237
= 14238 1
+ 14208 14234
+ 14211 14237
= 14241 14227
= 14237 1
* 5 14200
+ 4672 14244
* 17 14203
+ 6645 14246
= 14247 1
+ 5 14244
+ 17 14246
= 14250 25
+ 6937 1
* 17 14252
+ 14101 70
= 14253 14254
* 127 8
+ 163 353
= 14256 14257
all 14258
spec 74 5 2024
spec 14259 6877 14260
spec 14255 464 14261
refl 14249
law 14263
subst 14251 14244 14094 14262 14264
+ 1 14246
= 14247 14266
spec 53 5 2024
refl 14245
law 14269
subst 14267 4672 5 14268 14270
subst 14248 14249 14095 14265 14271
* 17 331
+ 6645 70
= 14273 14274
spec 14259 51 14260
spec 14275 14200 14276
subst 14243 14245 14095 14272 14277
refl 14240
law 14279
subst 14242 14234 14095 14278 14280
+ 1 14237
= 14238 14282
= 14236 1
* 1 14200
+ 52 14285
* 5 14203
+ 4672 14287
= 14288 1
+ 1 14285
+ 5 14287
= 14291 8
* 5 14252
+ 14100 59
= 14293 14294
spec 73 6877 4682
spec 14295 464 14296
refl 14290
law 14298
subst 14292 14285 14207 14297 14299
+ 1 14287
= 14288 14301
refl 14286
law 14303
subst 14302 52 1 4690 14304
subst 14289 14290 14208 14300 14305
spec 4697 14200 4698
subst 14284 14286 14208 14306 14307
refl 14235
law 14309
subst 14283 14233 14208 14308 14310
subst 14239 14240 14209 14281 14311
* 9947 1
+ 59 70
= 14313 14314
spec 80 1 2024
spec 79 5 14316
spec 14315 14201 14317
subst 14206 14235 14209 14312 14318
subst 14206 14209 14098 14232 14319
* 13 12344
* 9947 12371
= 14322 14313
= 12371 1
+ 14200 51
+ 14203 51
= 14326 1
+ 51 464
+ 6877 14328
+ 6937 331
+ 51 14252
= 14330 14331
+ 14138 8
+ 14138 1
+ 5 14334
= 14333 14335
all 14336
spec 34 6877 2024
spec 14337 51 14338
spec 14332 464 14339
+ 6877 4618
+ 608 51
+ 6937 14342
= 14343 14252
spec 9609 51 9610
refl 14341
law 14346
subst 14344 4618 14328 14345 14347
+ 14203 1
+ 6937 1552
= 14349 14350
+ 14138 5
+ 14352 1
= 14353 14333
all 14354
spec 23 6877 2024
spec 14355 464 14356
spec 14351 51 14357
subst 14327 14341 14329 14348 14358
subst 14327 14329 14201 14340 14359
s 14200
= 1 14326
+ 14200 0
s 14363
+ 14203 0
s 14365
= 14366 208
add0 14200
law 14368
refl 14364
law 14370
subst 14367 14363 14200 14369 14371
addS 14200 0
law 14373
subst 14327 14364 14361 14372 14374
refl 14325
law 14376
subst 14362 14325 14361 14375 14377
= 12371 208
= 12370 1
* 4606 464
* 14328 608
= 14382 1
+ 464 6877
spec 9609 6877 9610
+ 13755 6877
* 51 608
+ 14387 6937
+ 1 6937
= 14388 14389
spec 56 464 2024
refl 14386
law 14392
subst 14390 13755 464 14391 14393
* 14328 1
+ 55 1042
= 14395 14396
spec 4597 142 4598
spec 14397 464 14398
subst 14383 14386 14384 14394 14399
subst 14383 14384 14200 14385 14400
= 12370 9143
= 659 1
= 1 4618
= 4618 1
+ 142 0
s 14406
= 4131 208
add0 142
law 14409
refl 14407
law 14411
subst 14408 14406 142 14410 14412
addS 142 0
law 14414
subst 14405 14407 657 14413 14415
refl 4421
law 14417
subst 14404 4421 657 14416 14418
subst 14403 4421 4606 4624 14419
refl 12343
law 14421
subst 14402 657 4606 14420 14422
subst 14380 14381 14200 14401 14423
refl 12344
law 14425
subst 14379 12343 14200 14424 14426
subst 14324 14361 14325 14378 14427
subst 14324 14325 14201 14360 14428
refl 14321
law 14430
subst 14323 12344 14201 14429 14431
= 14065 12376
refl 14061
law 14434
subst 14433 8 13 9969 14435
subst 14199 14321 14202 14432 14436
subst 14199 14202 14098 14320 14437
refl 14062
law 14439
subst 14198 14061 14098 14438 14440
subst 14093 14099 14091 14197 14441
subst 14092 14062 14091 14442 14440
+ 14088 14208
+ 9119 142
+ 14101 14445
+ 17 14446
+ 14447 14211
= 14448 1
+ 4554 14087
+ 14083 14450
+ 1 14451
+ 5 14452
+ 9255 14446
+ 14100 14454
+ 5 14455
+ 17 14456
= 14457 1
+ 5 14451
+ 1 14459
+ 17 14455
+ 5 14461
= 14462 8
= 14461 1
+ 5 14450
+ 14083 14465
+ 17 14454
+ 14100 14467
= 14468 14119
+ 17 14126
+ 9255 25
= 14470 14471
spec 4415 4554 4416
spec 14472 14087 14473
refl 14466
law 14475
subst 14469 14465 14089 14474 14476
+ 17 14119
+ 14100 25
= 14478 14479
spec 4415 14083 4416
spec 14480 14450 14481
subst 14464 14466 14090 14477 14482
refl 14460
law 14484
subst 14463 14459 14090 14483 14485
spec 4415 1 4416
spec 32 14451 14487
subst 14458 14460 14091 14486 14488
+ 14087 14208
+ 5 14490
+ 14446 14211
+ 17 14492
= 14493 25
= 14492 1
+ 4554 14086
+ 14083 14496
+ 1 14497
+ 14084 14498
+ 9255 14445
+ 14100 14500
+ 5 14501
+ 14101 14502
= 14503 1
+ 14084 14497
+ 1 14505
+ 14101 14501
+ 5 14507
= 14508 8
= 14507 1
+ 14084 14496
+ 14083 14511
+ 14101 14500
+ 14100 14513
= 14514 14119
+ 14101 14126
+ 14101 1
+ 9255 14517
= 14516 14518
+ 14139 1
+ 5 14520
= 14142 14521
all 14522
spec 34 14084 2024
spec 14523 4554 14524
spec 14519 14086 14525
refl 14512
law 14527
subst 14515 14511 14450 14526 14528
+ 14101 14119
+ 14100 14517
= 14530 14531
spec 14523 14083 14524
spec 14532 14496 14533
subst 14510 14512 14451 14529 14534
refl 14506
law 14536
subst 14509 14505 14451 14535 14537
+ 14101 8
+ 5 14517
= 14539 14540
spec 14523 1 14524
spec 14541 14497 14542
subst 14504 14506 14452 14538 14543
+ 14086 14208
+ 14084 14545
+ 14445 14211
+ 14101 14547
= 14548 14517
= 14547 1
+ 4554 127
+ 14083 14551
+ 1 14552
+ 14085 14553
+ 9255 142
+ 14100 14555
+ 5 14556
+ 9119 14557
= 14558 1
+ 14085 14552
+ 1 14560
+ 9119 14556
+ 5 14562
= 14563 8
= 14562 1
+ 14085 14551
+ 14083 14566
+ 9119 14555
+ 14100 14568
= 14569 14119
+ 9119 14126
+ 9255 14135
= 14571 14572
+ 9186 8
+ 9186 1
+ 5 14575
= 14574 14576
all 14577
spec 34 14085 2024
spec 14578 4554 14579
spec 14573 127 14580
refl 14567
law 14582
subst 14570 14566 14496 14581 14583
+ 9119 14119
+ 14100 14135
= 14585 14586
spec 14578 14083 14579
spec 14587 14551 14588
subst 14565 14567 14497 14584 14589
refl 14561
law 14591
subst 14564 14560 14497 14590 14592
+ 9119 8
+ 5 14135
= 14594 14595
spec 14578 1 14579
spec 14596 14552 14597
subst 14559 14561 14498 14593 14598
+ 127 14208
+ 14085 14600
+ 142 14211
+ 9119 14602
= 14603 14135
= 14602 1
+ 127 14207
+ 1 14606
+ 142 14210
+ 5 14608
= 14609 8
= 14608 1
+ 127 4554
+ 14083 14612
+ 142 9255
+ 14100 14614
= 14615 14119
spec 4425 4554 4426
refl 14613
law 14618
subst 14616 14612 14551 14617 14619
+ 142 14119
+ 14100 143
= 14621 14622
spec 4484 14083 4485
spec 14623 4554 14624
subst 14611 14613 14552 14620 14625
refl 14607
law 14627
subst 14610 14606 14552 14626 14628
spec 4484 1 4485
spec 4613 14207 14630
subst 14605 14607 14553 14629 14631
refl 14601
law 14633
subst 14604 14600 14553 14632 14634
+ 14445 1
+ 9119 143
= 14636 14637
+ 9186 5
+ 14639 1
= 14640 14574
all 14641
spec 23 14085 2024
spec 14642 127 14643
spec 14638 14208 14644
subst 14550 14601 14554 14635 14645
subst 14550 14554 14498 14599 14646
refl 14546
law 14648
subst 14549 14545 14498 14647 14649
+ 14446 1
+ 14101 14636
= 14651 14652
spec 14144 14086 14145
spec 14653 14208 14654
subst 14495 14546 14499 14650 14655
subst 14495 14499 14452 14544 14656
refl 14491
law 14658
subst 14494 14490 14452 14657 14659
+ 14447 1
+ 17 14651
= 14661 14662
spec 4435 14087 4436
spec 14663 14208 14664
subst 14449 14491 14453 14660 14665
subst 14449 14453 14091 14489 14666
+ 14088 12912
+ 14447 14075
= 14669 14661
= 14075 1
* 14201 1
* 14204 5
= 14673 1
* 14200 1
+ 55 14675
* 14203 5
+ 262 14677
= 14678 1
+ 1 14675
+ 5 14677
= 14681 8
= 14677 1
+ 7148 1042
* 6937 5
+ 14685 6949
= 14686 1
+ 14083 1042
+ 14100 6949
= 14689 14119
= 2186 9143
spec 66 464 2024
spec 14691 1 14692
refl 14688
law 14694
subst 14690 1042 4554 14693 14695
= 14686 10255
= 14685 1
* 142 4554
* 464 9255
= 14700 1
* 2888 464
* 14085 1
* 5 1042
= 14703 14704
spec 85 142 2898
spec 14705 464 14706
* 1075 464
* 1040 608
= 14709 9143
refl 14708
law 14711
subst 14710 1075 2888 4557 14712
= 1 14709
spec 7311 1 7312
spec 7133 464 14715
subst 14714 14708 14699 14716 14712
subst 14701 14708 14702 14713 14717
subst 14701 14702 14083 14707 14718
* 464 6949
= 14720 1042
refl 7149
law 14722
subst 14721 1042 4554 14693 14723
* 6937 1
* 464 2186
= 14725 14726
spec 7311 464 7312
spec 14727 1 14728
subst 14698 7149 14699 14724 14729
subst 14698 14699 14083 14719 14730
refl 14684
law 14732
subst 14697 7148 14083 14731 14733
subst 14687 14688 14207 14696 14734
* 14203 1
+ 14725 2186
= 14736 14737
* 14352 1
* 14138 1
+ 14740 59
= 14739 14741
all 14742
spec 80 6877 2024
spec 14743 464 14744
spec 14738 1 14745
subst 14683 14684 14207 14735 14746
refl 14680
law 14748
subst 14682 14675 14207 14747 14749
+ 1 14677
= 14678 14751
refl 14676
law 14753
subst 14752 55 1 4586 14754
subst 14679 14680 14208 14750 14755
* 14204 1
+ 55 14736
= 14757 14758
spec 4597 14200 4598
spec 14759 1 14760
subst 14674 14676 14208 14756 14761
= 14075 64
subst 14763 12344 14201 14429 14078
subst 14671 14672 14208 14762 14764
refl 14668
law 14766
subst 14670 12912 14208 14765 14767
+ 1 14075
= 14081 14769
= 14072 1
= 14072 4424
= 14071 1
= 14071 70
refl 14068
law 14775
subst 14774 12344 14201 14429 14776
subst 14773 14234 14095 14278 14777
refl 14069
law 14779
subst 14772 14068 14095 14778 14780
subst 14771 14122 14088 14156 14781
+ 14069 12912
refl 14783
law 14784
subst 14770 14069 14088 14782 14785
subst 14082 14668 14444 14768 14786
subst 14082 14444 14091 14667 14787
subst 14082 14091 14062 14443 14788
subst 14074 12912 17 14080 14789
subst 14067 14069 608 14070 14790
mp 14063 14064 14791
intro 14792
mp 14060 2024 14793
intro 14794
gen 14795
mp 14055 2024 14796
intro 14797
dne 14798
mp 14052 2024 14799
intro 14800
gen 14801
mp 561 14048 14802
intro 14803
dne 14804
mp 575 14042 14805
intro 14806
intro 14807
intro 14808
gen 14809
gen 14810
gen 14811
gen 14812
gen 14813
mp 585 14035 14814
intro 14815
* 762 1170
+ 127 14817
= 14818 1
* 127 127
* 17 14820
* 1 14821
+ 17 1315
+ 5 14823
+ 14822 14824
+ 7201 14825
+ 2877 14826
+ 64 14827
* 5 1170
+ 14829 127
* 14830 657
+ 14831 17
= 1 14832
= 14832 1
+ 14822 14823
+ 7201 14835
+ 2877 14836
+ 64 14837
+ 14838 5
* 5 1310
* 142 142
* 127 14841
* 5 14842
+ 127 5792
+ 14843 14844
+ 7104 14845
+ 14840 14846
+ 2911 14847
+ 14848 17
= 14849 1
+ 14837 5
+ 64 14851
+ 14847 17
+ 2911 14853
+ 2911 1
= 14854 14855
= 14853 1
+ 14836 5
+ 2877 14858
+ 14846 17
+ 14840 14860
+ 14840 1
= 14861 14862
= 14860 1
+ 14835 5
+ 7201 14865
+ 14845 17
+ 7104 14867
+ 7104 1
= 14868 14869
= 14867 1
+ 14823 5
+ 14822 14872
+ 14844 17
+ 14843 14874
+ 14843 1
= 14875 14876
= 14874 1
+ 5 1315
+ 17 14879
+ 127 25
+ 17 128
= 14881 14882
spec 4614 5 4615
spec 14883 1315 14884
+ 1315 5
+ 17 14886
+ 5792 17
+ 127 14888
= 14889 128
+ 5792 1
+ 1 5792
= 14891 14892
spec 15 1315 2024
spec 14893 5 14894
refl 14887
law 14896
subst 14890 14886 14879 14895 14897
+ 14844 1
+ 127 14891
= 14899 14900
spec 4633 1315 4634
spec 14901 5 14902
subst 14878 14887 14880 14898 14903
subst 14878 14880 14824 14885 14904
refl 14873
law 14906
subst 14877 14872 14824 14905 14907
+ 14845 1
+ 14843 14899
= 14909 14910
* 464 464
* 142 14912
* 17 14913
+ 14914 5
+ 14915 1
+ 14914 8
= 14916 14917
all 14918
spec 23 14822 2024
spec 14919 14823 14920
spec 14911 5 14921
subst 14871 14873 14825 14908 14922
refl 14866
law 14924
subst 14870 14865 14825 14923 14925
+ 14846 1
+ 7104 14909
= 14927 14928
* 17 6877
+ 14930 5
+ 14931 1
+ 14930 8
= 14932 14933
all 14934
spec 23 7201 2024
spec 14935 14835 14936
spec 14929 5 14937
subst 14864 14866 14826 14926 14938
refl 14859
law 14940
subst 14863 14858 14826 14939 14941
+ 14847 1
+ 14840 14927
= 14943 14944
* 17 6794
+ 14946 5
+ 14947 1
+ 14946 8
= 14948 14949
all 14950
spec 23 2877 2024
spec 14951 14836 14952
spec 14945 5 14953
subst 14857 14859 14827 14942 14954
refl 14852
law 14956
subst 14856 14851 14827 14955 14957
+ 14848 1
+ 2911 14943
= 14959 14960
+ 14886 1
+ 1315 8
= 14962 14963
all 14964
spec 23 64 2024
spec 14965 14837 14966
spec 14961 5 14967
subst 14850 14852 14828 14958 14968
= 14832 42
= 14831 1
+ 7201 17
+ 64 14972
* 14973 4407
+ 7104 127
+ 2911 14975
* 14976 4606
= 14977 1
+ 64 2877
+ 14979 14836
+ 2911 14840
+ 14981 1
+ 2911 14862
= 14982 14983
spec 14965 2877 14966
spec 14984 14836 14985
* 64 4407
* 14972 4407
+ 14987 14988
* 2911 4606
* 14975 4606
+ 14990 14991
= 14992 1
+ 14979 14988
+ 14981 14991
= 14995 14982
= 14991 1
+ 7201 14822
+ 14998 14823
+ 7104 14843
+ 15000 1
+ 7104 14876
= 15001 15002
spec 14935 14822 14936
spec 15003 14823 15004
* 7201 4407
* 17 4407
+ 15006 15007
* 7104 4606
* 127 4606
+ 15009 15010
= 15011 1
+ 14998 15007
+ 15000 15010
= 15014 15001
= 15010 1
+ 6645 1315
* 127 51
+ 15018 5792
= 15019 14892
refl 15017
law 15021
subst 15020 6645 17 6646 15022
* 127 331
+ 15018 353
= 15024 15025
* 142 8
+ 1073 1075
= 15027 15028
all 15029
spec 74 17 2024
spec 15030 51 15031
spec 15026 127 15032
subst 15016 15017 14823 15023 15033
refl 15013
law 15035
subst 15015 15007 14823 15034 15036
+ 1 15010
= 15011 15038
= 15009 1
* 7201 51
* 7201 127
+ 15041 15042
* 7104 51
* 7104 142
+ 15044 15045
= 15046 1
+ 7201 15042
+ 7104 15045
= 15049 14869
= 15045 1
* 1315 127
* 1 15052
* 5792 142
* 5 15054
= 15055 59
spec 7264 127 7265
refl 15053
law 15058
subst 15056 15052 14821 15057 15059
* 7104 1
* 5 7262
= 15061 15062
spec 85 1315 2898
spec 15063 127 15064
subst 15051 15053 14822 15060 15065
refl 15048
law 15067
subst 15050 15042 14822 15066 15068
+ 1 15045
= 15046 15070
spec 53 7201 2024
refl 15043
law 15073
subst 15071 15041 7201 15072 15074
subst 15047 15048 14998 15069 15075
* 7104 331
+ 15044 15061
= 15077 15078
* 14930 8
* 14930 5
* 14930 1
+ 15081 15082
= 15080 15083
all 15084
spec 74 7201 2024
spec 15085 51 15086
spec 15079 127 15087
subst 15040 15043 14998 15076 15088
refl 15008
law 15090
subst 15039 15006 14998 15089 15091
subst 15012 15013 14999 15037 15092
* 14975 1
+ 15061 353
= 15094 15095
* 14931 1
+ 15082 59
= 15097 15098
all 15099
spec 80 7201 2024
spec 15100 17 15101
spec 15096 4407 15102
subst 14997 15008 14999 15093 15103
subst 14997 14999 14836 15005 15104
refl 14994
law 15106
subst 14996 14988 14836 15105 15107
+ 1 14991
= 14992 15109
= 14990 1
* 64 51
+ 15112 2910
* 2911 51
* 2911 142
+ 15114 15115
= 15116 1
+ 64 2910
+ 2911 15115
= 15119 14855
refl 15118
law 15121
subst 15120 2910 2877 2916 15122
+ 1 15115
= 15116 15124
spec 53 64 2024
refl 15113
law 15127
subst 15125 15112 64 15126 15128
subst 15117 15118 14979 15123 15129
* 2911 331
+ 15114 2912
= 15131 15132
* 1315 8
* 1315 5
+ 15135 7234
= 15134 15136
all 15137
spec 74 64 2024
spec 15138 51 15139
spec 15133 127 15140
subst 15111 15113 14979 15130 15141
refl 14989
law 15143
subst 15110 14987 14979 15142 15144
subst 14993 14994 14980 15108 15145
* 14976 1
+ 2912 15094
= 15147 15148
* 14886 1
+ 7234 59
= 15150 15151
all 15152
spec 80 64 2024
spec 15153 14972 15154
spec 15149 4407 15155
subst 14978 14989 14980 15146 15156
subst 14978 14980 14838 14986 15157
* 14973 398
* 14976 657
= 15160 15147
= 657 1
= 1 4421
= 4421 1
s 7858
= 14407 208
refl 15165
law 15167
subst 15166 7858 127 7860 15168
addS 127 0
law 15170
subst 15164 15165 398 15169 15171
refl 4419
law 15173
subst 15163 4419 398 15172 15174
subst 15162 4419 4407 4427 15175
refl 15159
law 15177
subst 15161 398 4407 15176 15178
* 1 657
= 14831 15180
= 14830 1
+ 64 7201
+ 15183 17
+ 2911 7104
+ 15185 1
+ 2911 14869
= 15186 15187
spec 14965 7201 14966
spec 15188 17 15189
= 14830 9537
= 14829 1
* 1 14879
* 5 25
+ 2911 59
= 15194 15195
spec 73 5 4682
spec 15196 1315 15197
= 14829 59
= 1170 1
= 1170 42
refl 541
law 15202
subst 15201 448 1315 7210 15203
subst 15200 14886 14879 14895 15204
refl 544
law 15206
subst 15199 541 14879 15205 15207
subst 15192 15193 15183 15198 15208
refl 545
law 15210
subst 15191 544 15183 15209 15211
subst 15182 15184 14973 15190 15212
refl 546
law 15214
subst 15181 545 14973 15213 15215
subst 14971 15159 14974 15179 15216
subst 14971 14974 14838 15158 15217
refl 547
law 15219
subst 14970 546 14838 15218 15220
subst 14834 14839 14828 14969 15221
subst 14833 547 14828 15222 15220
+ 14822 14879
+ 7201 15224
+ 2877 15225
+ 64 15226
+ 17 15227
+ 17 5792
+ 14843 15229
+ 7104 15230
+ 14840 15231
+ 2911 15232
+ 127 15233
= 15234 1
+ 17 15226
+ 64 15236
+ 127 15232
+ 2911 15238
= 15239 14855
= 15238 1
+ 17 15225
+ 2877 15242
+ 127 15231
+ 14840 15244
= 15245 14862
= 15244 1
+ 17 15224
+ 7201 15248
+ 127 15230
+ 7104 15250
= 15251 14869
= 15250 1
+ 14822 14880
+ 127 15229
+ 14843 15255
= 15256 14876
refl 15254
law 15258
subst 15257 14880 14824 14885 15259
+ 127 14876
+ 14843 128
= 15261 15262
spec 4614 14822 4615
spec 15263 14879 15264
subst 15253 15254 14825 15260 15265
refl 15249
law 15267
subst 15252 15248 14825 15266 15268
+ 127 14869
+ 7104 128
= 15270 15271
spec 4614 7201 4615
spec 15272 15224 15273
subst 15247 15249 14826 15269 15274
refl 15243
law 15276
subst 15246 15242 14826 15275 15277
+ 127 14862
+ 14840 128
= 15279 15280
spec 4614 2877 4615
spec 15281 15225 15282
subst 15241 15243 14827 15278 15283
refl 15237
law 15285
subst 15240 15236 14827 15284 15286
+ 127 14855
+ 2911 128
= 15288 15289
spec 4614 64 4615
spec 15290 15226 15291
subst 15235 15237 14828 15287 15292
= 14818 128
= 14817 1
+ 1 2880
+ 51 15296
* 15297 14879
+ 5 2882
+ 51 15299
* 15300 15229
= 15301 1
+ 2877 14998
+ 64 15303
+ 14879 15304
+ 14840 15000
+ 2911 15306
+ 15229 15307
= 15308 1
+ 14822 1315
+ 7201 15310
+ 2877 15311
+ 64 15312
+ 5 15313
+ 14843 5792
+ 7104 15315
+ 14840 15316
+ 2911 15317
+ 17 15318
= 15319 1
+ 5 15312
+ 64 15321
+ 17 15317
+ 2911 15323
= 15324 14855
= 15323 1
+ 5 15311
+ 2877 15327
+ 17 15316
+ 14840 15329
= 15330 14862
= 15329 1
+ 5 15310
+ 7201 15333
+ 17 15315
+ 7104 15335
= 15336 14869
+ 17 14876
+ 14843 25
= 15338 15339
spec 4415 14822 4416
spec 15340 1315 15341
refl 15334
law 15343
subst 15337 15333 15224 15342 15344
+ 17 14869
+ 7104 25
= 15346 15347
spec 4415 7201 4416
spec 15348 15310 15349
subst 15332 15334 15225 15345 15350
refl 15328
law 15352
subst 15331 15327 15225 15351 15353
+ 17 14862
+ 14840 25
= 15355 15356
spec 4415 2877 4416
spec 15357 15311 15358
subst 15326 15328 15226 15354 15359
refl 15322
law 15361
subst 15325 15321 15226 15360 15362
+ 17 14855
+ 2911 25
= 15364 15365
spec 4415 64 4416
spec 15366 15312 15367
subst 15320 15322 15227 15363 15368
+ 1315 15304
+ 5 15370
+ 5792 15307
+ 17 15372
= 15373 25
= 15372 1
+ 1315 15303
+ 64 15376
+ 5792 15306
+ 2911 15378
= 15379 14855
= 15378 1
+ 1315 14998
+ 2877 15382
+ 5792 15000
+ 14840 15384
= 15385 14862
= 15384 1
+ 1315 14822
+ 7201 15388
+ 5792 14843
+ 7104 15390
= 15391 14869
spec 14893 14822 14894
refl 15389
law 15394
subst 15392 15388 15310 15393 15395
+ 5792 14869
+ 7104 14891
= 15397 15398
+ 6877 8
+ 6877 1
+ 5 15401
= 15400 15402
all 15403
spec 34 1315 2024
spec 15404 7201 15405
spec 15399 14822 15406
subst 15387 15389 15311 15396 15407
refl 15383
law 15409
subst 15386 15382 15311 15408 15410
+ 5792 14862
+ 14840 14891
= 15412 15413
spec 15404 2877 15405
spec 15414 14998 15415
subst 15381 15383 15312 15411 15416
refl 15377
law 15418
subst 15380 15376 15312 15417 15419
+ 5792 14855
+ 2911 14891
= 15421 15422
spec 15404 64 15405
spec 15423 15303 15424
subst 15375 15377 15313 15420 15425
refl 15371
law 15427
subst 15374 15370 15313 15426 15428
+ 15229 1
+ 17 14891
= 15430 15431
spec 4435 1315 4436
spec 15432 15304 15433
subst 15309 15371 15314 15429 15434
subst 15309 15314 15227 15369 15435
* 51 14879
* 15296 14879
+ 15437 15438
* 51 15229
* 15299 15229
+ 15440 15441
= 15442 1
+ 14879 15438
+ 15229 15441
= 15445 15430
= 15441 1
+ 2877 14822
+ 15183 15448
+ 14840 14843
+ 15185 15450
= 15451 1
+ 7201 15448
+ 64 15453
+ 7104 15450
+ 2911 15455
= 15456 14855
+ 7104 14862
+ 14840 14869
= 15458 15459
+ 14930 1
+ 5 15461
= 14933 15462
all 15463
spec 34 7201 2024
spec 15464 2877 15465
spec 15460 14822 15466
refl 15454
law 15468
subst 15457 15453 15303 15467 15469
spec 15188 15448 15189
subst 15452 15454 15304 15470 15471
* 2880 14879
+ 15193 15473
* 5 15229
* 2882 15229
+ 15475 15476
= 15477 1
+ 15183 15473
+ 15185 15476
= 15480 15186
= 15476 1
* 2880 1315
+ 2881 15483
* 2882 5792
+ 2883 15485
= 15486 1
+ 2877 15483
+ 14840 15485
= 15489 14862
= 15485 1
* 127 1315
* 1 15492
* 142 5792
* 5 15494
= 15495 59
= 15494 1
* 448 127
* 1169 142
= 15499 2888
refl 15498
law 15501
subst 15500 448 1315 7210 15502
= 1 15499
* 142 353
= 7188 15505
spec 7134 17 7135
spec 15506 127 15507
subst 15504 15498 15492 15508 15502
subst 15497 15498 15052 15503 15509
subst 15497 15052 14821 15057 15510
refl 15493
law 15512
subst 15496 15492 14821 15511 15513
spec 2897 1315 2899
subst 15491 15493 14822 15514 15515
refl 15488
law 15517
subst 15490 15483 14822 15516 15518
+ 1 15485
= 15486 15520
refl 15484
law 15522
subst 15521 2881 2877 2901 15523
subst 15487 15488 15448 15519 15524
* 2882 25
+ 2883 2895
= 15526 15527
* 1305 8
* 1305 5
* 1305 1
+ 15530 15531
= 15529 15532
all 15533
spec 74 2880 2024
spec 15534 5 15535
spec 15528 1315 15536
subst 15482 15484 15448 15525 15537
refl 15479
law 15539
subst 15481 15473 15448 15538 15540
+ 1 15476
= 15477 15542
refl 15474
law 15544
subst 15543 15193 15183 15198 15545
subst 15478 15479 15449 15541 15546
* 15299 1
+ 59 2895
= 15548 15549
spec 79 2880 14316
spec 15550 14879 15551
subst 15447 15474 15449 15547 15552
subst 15447 15449 15304 15472 15553
refl 15444
law 15555
subst 15446 15438 15304 15554 15556
+ 1 15441
= 15442 15558
= 15440 1
* 51 1315
+ 262 15561
* 51 5792
+ 5949 15563
= 15564 1
+ 5 15561
+ 17 15563
= 15567 25
spec 56 1315 2024
refl 15566
law 15570
subst 15568 15561 1315 15569 15571
+ 1 15563
= 15564 15573
spec 56 5 2024
refl 15562
law 15576
subst 15574 262 5 15575 15577
subst 15565 15566 14879 15572 15578
* 51 25
+ 5949 55
= 15580 15581
* 51 8
+ 262 55
= 15583 15584
all 15585
spec 74 51 2024
spec 15586 5 15587
spec 15582 1315 15588
subst 15560 15562 14879 15579 15589
refl 15439
law 15591
subst 15559 15437 14879 15590 15592
subst 15443 15444 15305 15557 15593
* 15300 1
+ 55 15548
= 15595 15596
spec 4597 15296 4598
spec 15597 14879 15598
subst 15302 15439 15305 15594 15599
subst 15302 15305 15227 15436 15600
* 15297 541
* 15300 1170
= 15603 15595
refl 15602
law 15605
subst 15604 541 14879 15205 15606
* 1 1170
= 14817 15608
= 762 1
+ 15296 51
+ 15299 51
= 15612 1
+ 51 2880
+ 1 15614
+ 5 331
+ 51 8
= 15616 15617
spec 34 1 2024
spec 33 51 15619
spec 15618 2880 15620
+ 2880 51
+ 1 15622
+ 2882 51
+ 5 15624
= 15625 8
+ 2882 1
+ 1 2882
= 15627 15628
spec 15 2880 2024
spec 15629 51 15630
refl 15623
law 15632
subst 15626 15622 15614 15631 15633
+ 15299 1
+ 5 15627
= 15635 15636
spec 22 2880 14194
spec 15637 51 15638
subst 15613 15623 15615 15634 15639
subst 15613 15615 15297 15621 15640
s 15296
= 1 15612
+ 15296 0
s 15644
+ 15299 0
s 15646
= 15647 208
add0 15296
law 15649
refl 15645
law 15651
subst 15648 15644 15296 15650 15652
addS 15296 0
law 15654
subst 15613 15645 15642 15653 15655
refl 15611
law 15657
subst 15643 15611 15642 15656 15658
= 762 208
= 664 1
* 4407 1
* 4606 5
= 15663 1
+ 55 353
+ 262 1073
= 15666 1
+ 1 353
+ 5 1073
= 15669 8
refl 15668
law 15671
subst 15670 353 2880 2904 15672
+ 1 1073
= 15666 15674
refl 15665
law 15676
subst 15675 55 1 4586 15677
subst 15667 15668 15296 15673 15678
* 4606 1
+ 55 1075
= 15680 15681
spec 4597 127 4598
spec 15682 1 15683
subst 15664 15665 15296 15679 15684
= 664 64
refl 403
law 15687
subst 15686 398 4407 15176 15688
subst 15661 15662 15296 15685 15689
refl 540
law 15691
subst 15660 403 15296 15690 15692
subst 15610 15642 15611 15659 15693
subst 15610 15611 15297 15641 15694
refl 542
law 15696
subst 15609 540 15297 15695 15697
subst 15295 15602 15298 15607 15698
subst 15295 15298 15227 15601 15699
refl 543
law 15701
subst 15294 542 15227 15700 15702
subst 14819 15228 14828 15293 15703
subst 14819 14828 547 15223 15704
gen 15705
gen 15706
gen 15707
gen 15708
mp 552 14816 15709
intro 15710
imp 519 13642
all 15712
imp 15713 89
all 15714
imp 15715 89
imp 219 15716
all 15717
spec 15717 1 2024
spec 107 1 2024
mp 107 15719 15720
intro 15721
imp 402 13642
all 15723
imp 15724 89
all 15725
imp 15726 89
imp 475 15727
imp 15717 15728
all 15729
= 7 0
imp 15731 89
all 15732
imp 15733 89
imp 15734 530
all 15735
imp 15736 89
all 15737
imp 15738 89
imp 112 15739
ind 15717
s 8362
* 15742 1
* 282 0
s 15744
= 15743 15745
imp 15746 89
all 15747
imp 15748 89
imp 15734 15749
all 15750
spec 15737 0 2024
spec 196 1 2024
imp 112 201
imp 280 15754
spec 7467 0 7468
spec 15755 1 15756
mp 15734 15757 2024
mp 112 15758 6602
mp 195 15753 15759
intro 15760
dne 15761
intro 15762
gen 15763
mp 15751 15752 15764
intro 15765
intro 15766
mp 15740 15741 15767
spec 12871 5 12872
mp 117 15769 12874
mp 475 15770 2024
mp 219 2024 15771
* 12371 17
s 15773
= 13652 15774
imp 15775 89
all 15776
imp 15777 89
imp 7452 15778
all 15779
imp 15780 89
all 15781
imp 15782 89
* 480 5
= 15784 13834
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
* 610 5
= 15791 13845
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 1137 15798
imp 13781 15799
imp 12369 15800
imp 3784 15801
imp 8353 2078
imp 344 15803
all 15804
* 781 5
s 13870
= 15806 15807
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 475 15814
imp 7439 15815
imp 15805 15816
imp 7543 15817
all 15818
imp 463 2204
imp 344 15820
all 15821
* 814 5
* 11677 1
s 15824
= 15823 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 475 15832
imp 249 15833
imp 15822 15834
imp 7580 15835
all 15836
all 15837
spec 496 127 2024
spec 15838 17 15839
spec 15819 17 15840
spec 15802 5 15841
mp 459 15842 2024
mp 471 15843 2024
spec 107 17 2024
mp 7345 15844 15845
mp 836 15846 2024
* 13975 17
s 15848
= 14003 15849
imp 15850 89
all 15851
imp 15852 89
imp 10510 15853
all 15854
imp 15855 89
all 15856
imp 15857 89
= 7 869
imp 15859 89
all 15860
imp 15861 89
* 12624 1
* 12655 17
s 15864
= 15863 15865
imp 15866 89
all 15867
imp 15868 89
imp 15862 15869
all 15870
imp 15871 89
all 15872
imp 15873 89
* 142 15849
+ 15875 17
* 13975 15876
s 15877
= 14003 15878
imp 15879 89
all 15880
imp 15881 89
imp 10510 15882
all 15883
* 17 13834
+ 15885 1
spec 15872 15886 2024
* 814 1
= 15888 5
imp 15889 89
all 15890
imp 15891 89
s 14075
* 13701 15893
* 127 15893
+ 15895 5
* 12371 15896
s 15897
= 1 15878
* 13975 1
s 15900
* 142 15901
+ 15902 1
* 13975 15903
s 15904
* 13977 15901
= 15905 15906
* 12655 1
s 15908
* 5 15909
+ 15910 1
* 12655 15911
s 15912
* 12655 5
s 15914
* 15915 15909
= 15913 15916
all 15917
spec 507 12371 2024
spec 15918 127 15919
spec 15907 5 15920
refl 15898
law 15922
subst 15899 15898 15894 15921 15923
imp 7770 89
* 13977 15849
= 14003 15926
imp 15927 89
all 15928
imp 15929 89
* 12655 464
s 15931
= 15888 15932
imp 15933 89
all 15934
imp 15935 89
* 15932 5
= 15888 15937
imp 15938 89
all 15939
imp 15940 89
imp 15936 15941
= 13927 17
imp 15943 89
all 15944
imp 15945 89
= 13927 69
imp 15947 89
all 15948
imp 15949 89
imp 15946 15950
all 15951
* 208 608
s 15953
spec 364 15954 2024
spec 15952 13701 15955
spec 15942 15893 15956
= 15863 15932
imp 15958 89
all 15959
imp 15960 89
imp 2425 15961
spec 15962 1 2024
spec 224 142 13596
spec 366 142 7453
mp 10510 15965 2024
mp 11815 15964 15966
mp 15925 15967 2024
mp 1178 15963 15968
mp 14007 15957 15969
mp 15930 2024 15970
intro 15971
* 12655 127
s 15973
* 15932 15974
= 15863 15975
imp 15976 89
all 15977
imp 15978 89
subst 1392 1 142 2024 5367
* 869 786
s 15981
* 15982 1
= 15983 5
imp 15984 89
all 15985
imp 15986 89
* 15893 13701
= 1 15926
* 13977 1
* 1 13977
= 15990 15991
spec 66 13701 2024
spec 15992 15893 15993
refl 15894
law 15995
subst 15989 15894 15988 15994 15996
* 11647 1
= 15998 15849
imp 15999 89
all 16000
imp 16001 89
= 15983 15974
imp 16003 89
all 16004
imp 16005 89
* 15974 5
= 15983 16007
imp 16008 89
all 16009
imp 16010 89
imp 16006 16011
* 1544 819
s 16013
* 16014 1
= 16015 17
imp 16016 89
all 16017
imp 16018 89
= 16015 69
imp 16020 89
all 16021
imp 16022 89
imp 16019 16023
all 16024
spec 364 11618 2024
spec 16025 15893 16026
spec 16012 13701 16027
* 11618 17
= 16029 15893
spec 16000 17 2024
mp 16030 16031 2024
intro 16032
mp 16002 16028 16033
subst 15987 15988 15894 15997 16034
subst 15979 142 1 15980 16035
mp 15930 2024 16036
intro 16037
mp 15925 15972 16038
intro 16039
dne 16040
subst 15892 15894 15898 15924 16041
intro 16042
gen 16043
mp 15884 15887 16044
intro 16045
mp 15874 2024 16046
intro 16047
gen 16048
mp 15787 2024 16049
intro 16050
dne 16051
mp 15858 2024 16052
intro 16053
gen 16054
mp 15790 15847 16055
intro 16056
dne 16057
mp 15783 2024 16058
intro 16059
gen 16060
mp 15715 15772 16061
intro 16062
dne 16063
intro 16064
intro 16065
gen 16066
mp 15730 15768 16067
mp 15718 15722 16068
intro 16069
intro 16070
gen 16071
gen 16072
mp 539 15711 16073
intro 16074
s 163
* 17 16076
+ 16077 5
* 127 16078
s 16079
= 16080 1
* 17 17
* 5 16082
* 1 16083
+ 2902 2911
+ 16084 16085
+ 51 16086
s 448
* 16088 16076
= 1 16089
= 16089 1
+ 51 2911
+ 51 2902
* 16092 16093
+ 51 1315
+ 51 2876
* 16095 16096
= 16097 1
+ 16084 2911
+ 16093 16099
* 5 14821
+ 16101 1315
+ 16096 16102
= 16103 1
+ 2902 16099
+ 51 16105
+ 2876 16102
+ 51 16107
= 16108 331
+ 16101 1
+ 2876 16110
+ 16101 4552
= 16111 16112
+ 1310 8
+ 1310 1
+ 5 16115
= 16114 16116
all 16117
spec 34 2902 2024
spec 16118 16084 16119
spec 16113 2911 16120
refl 16106
law 16122
subst 16109 16105 16086 16121 16123
+ 16096 1
+ 51 4552
= 16125 16126
+ 4467 1
= 16128 15617
all 16129
spec 23 51 2024
spec 16130 2902 16131
spec 16127 16099 16132
subst 16104 16106 16087 16124 16133
* 51 16093
* 2911 16093
+ 16135 16136
* 51 16096
* 1315 16096
+ 16138 16139
= 16140 1
+ 16093 16136
+ 16096 16139
= 16143 16125
= 16139 1
+ 2911 16084
+ 1315 1
+ 1 1315
= 16147 16148
spec 15 2911 2024
spec 16149 16084 16150
* 2911 2902
+ 15114 16152
* 1315 51
* 1315 2876
+ 16154 16155
= 16156 1
+ 2911 16152
+ 1315 16155
= 16159 16147
= 16155 1
* 1 16082
* 5 16162
* 5 14820
* 17 16164
= 16165 1
* 64 16082
spec 2914 16082 2915
* 59 16082
* 69 14820
* 1 14820
= 16170 16171
refl 16169
law 16173
subst 16172 59 64 2920 16174
= 1 16170
spec 7119 1 7120
spec 84 16082 16177
subst 16176 16169 16163 16178 16174
subst 16166 16169 16167 16175 16179
subst 16166 16167 16084 16168 16180
* 17 2902
* 5 16182
* 127 2876
* 17 16184
= 16185 70
= 16184 1
* 2902 17
spec 7241 17 7242
* 70 17
* 163 127
= 16191 2880
refl 16190
law 16193
subst 16192 70 2902 4565 16194
= 1 16191
spec 7118 17 7252
subst 16196 16190 16182 16197 16194
subst 16187 16190 16188 16195 16198
subst 16187 16188 16162 16189 16199
refl 16183
law 16201
subst 16186 16182 16162 16200 16202
spec 9261 2902 9262
subst 16161 16183 16163 16203 16204
subst 16161 16163 16084 16181 16205
refl 16158
law 16207
subst 16160 16152 16084 16206 16208
+ 1 16155
= 16156 16210
spec 53 2911 2024
refl 16153
law 16213
subst 16211 15114 2911 16212 16214
subst 16157 16158 16146 16209 16215
* 1315 331
+ 16154 7234
= 16217 16218
* 5792 8
+ 7106 7262
= 16220 16221
all 16222
spec 74 2911 2024
spec 16223 51 16224
spec 16219 2902 16225
subst 16145 16153 16146 16216 16226
subst 16145 16146 16099 16151 16227
refl 16142
law 16229
subst 16144 16136 16099 16228 16230
+ 1 16139
= 16140 16232
= 16138 1
* 51 51
* 51 2902
+ 16235 16236
* 51 2876
+ 16235 16238
= 16239 1
+ 51 16236
+ 51 16238
= 16242 331
spec 56 2902 2024
refl 16241
law 16245
subst 16243 16236 2902 16244 16246
+ 1 16238
= 16239 16248
spec 56 51 2024
refl 16237
law 16251
subst 16249 16235 51 16250 16252
subst 16240 16241 16093 16247 16253
* 51 331
+ 16235 55
= 16255 16256
spec 15586 51 15587
spec 16257 2902 16258
subst 16234 16237 16093 16254 16259
refl 16137
law 16261
subst 16233 16135 16093 16260 16262
subst 16141 16142 16100 16231 16263
* 16095 1
+ 55 7234
= 16265 16266
spec 4597 2911 4598
spec 16267 16093 16268
subst 16098 16137 16100 16264 16269
subst 16098 16100 16087 16134 16270
* 16092 498
* 16095 16076
= 16273 16265
= 16076 1
+ 2902 51
+ 1 2876
= 4552 16277
spec 15 2902 2024
spec 16278 51 16279
s 2902
+ 2876 51
= 1 16282
= 16282 1
+ 2902 0
s 16285
+ 2876 0
s 16287
= 16288 208
add0 2902
law 16290
refl 16286
law 16292
subst 16289 16285 2902 16291 16293
addS 2902 0
law 16295
subst 16284 16286 16281 16294 16296
refl 16276
law 16298
subst 16283 16276 16281 16297 16299
= 16076 208
refl 498
law 16302
subst 16301 70 2902 4565 16303
subst 16275 16281 16276 16300 16304
subst 16275 16276 16093 16280 16305
refl 16272
law 16307
subst 16274 498 16093 16306 16308
* 1 16076
= 16089 16310
= 16088 1
+ 2911 51
spec 16149 51 16150
s 2911
+ 1315 51
= 1 16316
= 16316 1
+ 2911 0
s 16319
+ 1315 0
s 16321
= 16322 208
add0 2911
law 16324
refl 16320
law 16326
subst 16323 16319 2911 16325 16327
addS 2911 0
law 16329
subst 16318 16320 16315 16328 16330
refl 16313
law 16332
subst 16317 16313 16315 16331 16333
= 16088 208
refl 503
law 16336
subst 16335 69 2911 5824 16337
subst 16312 16315 16313 16334 16338
subst 16312 16313 16092 16314 16339
refl 504
law 16341
subst 16311 503 16092 16340 16342
subst 16091 16272 16094 16309 16343
subst 16091 16094 16087 16271 16344
subst 16090 504 16087 16345 16342
+ 16086 51
+ 2876 1315
+ 16101 16348
+ 16349 51
= 16350 1
+ 51 16085
+ 16084 16352
+ 16101 331
+ 51 16110
= 16354 16355
* 17 14842
+ 16357 8
+ 16357 1
+ 5 16359
= 16358 16360
all 16361
spec 34 16084 2024
spec 16362 51 16363
spec 16356 16085 16364
+ 16085 51
+ 16084 16366
+ 16348 51
+ 16101 16368
= 16369 16110
= 16368 1
+ 2902 16092
+ 2876 331
= 16373 16126
spec 16118 51 16119
spec 16374 2911 16375
+ 2902 16313
+ 2876 16316
= 16378 4552
refl 16377
law 16380
subst 16379 16313 16092 16314 16381
+ 16348 1
+ 2876 16147
= 16383 16384
+ 1310 5
+ 16386 1
= 16387 16114
all 16388
spec 23 2902 2024
spec 16389 2911 16390
spec 16385 51 16391
subst 16371 16377 16372 16382 16392
subst 16371 16372 16352 16376 16393
refl 16367
law 16395
subst 16370 16366 16352 16394 16396
+ 16349 1
+ 16101 16383
= 16398 16399
+ 16357 5
+ 16401 1
= 16402 16358
all 16403
spec 23 16084 2024
spec 16404 16085 16405
spec 16400 51 16406
subst 16351 16367 16353 16397 16407
subst 16351 16353 16087 16365 16408
s 16086
= 1 16350
+ 16086 0
s 16412
+ 16349 0
s 16414
= 16415 208
add0 16086
law 16417
refl 16413
law 16419
subst 16416 16412 16086 16418 16420
addS 16086 0
law 16422
subst 16351 16413 16410 16421 16423
refl 16347
law 16425
subst 16411 16347 16410 16424 16426
= 16080 208
= 16079 1
* 1 2911
+ 16430 5
+ 1 16431
* 17 16432
* 5 1315
+ 16434 17
+ 5 16435
* 127 16436
= 16437 1
* 17 16431
+ 70 16439
* 127 16435
+ 163 16441
= 16442 1
+ 2902 16439
+ 2876 16441
= 16445 4552
= 16441 1
* 17 16430
+ 16448 69
* 127 16434
+ 16450 448
= 16451 1
+ 16084 69
+ 16101 448
= 16454 16110
refl 16453
law 16456
subst 16455 69 2911 5824 16457
+ 1 448
= 16451 16459
= 16450 1
* 17 2911
* 1 16462
* 5 15492
= 16464 59
= 15492 1
* 2911 17
spec 9261 17 9262
* 69 17
= 15498 2880
refl 16469
law 16471
subst 16470 69 2911 5824 16472
= 1 15498
spec 9271 17 9272
subst 16474 16469 16462 16475 16472
subst 16466 16469 16467 16473 16476
subst 16466 16467 16083 16468 16477
refl 16463
law 16479
subst 16465 16462 16083 16478 16480
* 2902 2911
spec 7241 2911 7242
* 70 2911
* 163 1315
= 16485 7201
refl 16484
law 16487
subst 16486 70 2902 4565 16488
= 1 16485
spec 7118 2911 7252
subst 16490 16484 16448 16491 16488
subst 16461 16484 16482 16489 16492
subst 16461 16482 16463 16483 16493
subst 16461 16463 16084 16481 16494
refl 16449
law 16496
subst 16460 16448 16084 16495 16497
subst 16452 16453 16099 16458 16498
+ 16434 1
* 127 16500
+ 16450 353
= 16501 16502
spec 15030 16430 15031
spec 16503 5 16504
subst 16447 16449 16099 16499 16505
refl 16444
law 16507
subst 16446 16439 16099 16506 16508
+ 1 16441
= 16442 16510
refl 16440
law 16512
subst 16511 70 2902 4565 16513
subst 16443 16444 16105 16509 16514
spec 15030 1 15031
spec 14258 16431 16516
subst 16438 16440 16105 16515 16517
subst 16438 16105 16086 16121 16518
= 16079 353
= 16078 1
+ 16431 1
+ 16435 5
= 16523 1
+ 16430 13
+ 16434 8
+ 5 16500
= 16526 16527
* 17 5792
+ 16529 8
+ 16529 1
+ 5 16531
= 16530 16532
all 16533
spec 34 16430 2024
spec 16534 1 16535
spec 16528 5 16536
+ 16430 8
+ 16434 18
= 16539 16500
refl 16538
law 16541
subst 16540 8 13 9969 16542
+ 16435 1
+ 16434 25
= 16544 16545
+ 16529 5
+ 16547 1
= 16548 16530
all 16549
spec 23 16430 2024
spec 16550 5 16551
spec 16546 1 16552
subst 16524 16538 16525 16543 16553
subst 16524 16525 16432 16537 16554
= 16078 13
= 16077 1
* 5 16093
* 17 16096
= 16559 1
+ 5 16430
spec 4492 16430 4493
* 5 2902
+ 4672 16563
* 17 2876
+ 6645 16565
= 16566 1
+ 5 16563
+ 17 16565
= 16569 25
= 16565 1
* 64 17
spec 2914 17 2915
* 59 17
* 69 127
= 16575 2880
refl 16574
law 16577
subst 16576 59 64 2920 16578
= 1 16575
spec 84 17 16177
subst 16580 16574 16563 16581 16578
subst 16571 16574 16572 16579 16582
subst 16571 16572 16430 16573 16583
refl 16568
law 16585
subst 16570 16563 16430 16584 16586
+ 1 16565
= 16566 16588
refl 16564
law 16590
subst 16589 4672 5 14268 16591
subst 16567 16568 16561 16587 16592
spec 14275 2902 14276
subst 16560 16564 16561 16593 16594
subst 16560 16561 16431 16562 16595
= 16077 70
refl 499
law 16598
subst 16597 498 16093 16306 16599
subst 16557 16558 16431 16596 16600
refl 500
law 16602
subst 16556 499 16431 16601 16603
subst 16521 16522 16432 16555 16604
refl 501
law 16606
subst 16520 500 16432 16605 16607
subst 16429 16433 16086 16519 16608
refl 502
law 16610
subst 16428 501 16086 16609 16611
subst 16081 16410 16347 16427 16612
subst 16081 16347 16087 16409 16613
subst 16081 16087 504 16346 16614
gen 16615
gen 16616
gen 16617
mp 508 16075 16618
intro 16619
* 10994 5
* 11618 1
s 16622
= 16621 16623
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
= 58 464
imp 16631 89
all 16632
spec 12368 208 2024
spec 335 1 2024
mp 335 16634 16635
spec 7460 127 7469
+ 208 5
= 16638 17
spec 517 5 2024
+ 6 17
= 16641 1
+ 51 13
+ 183 5
= 1 16644
= 16644 1
+ 4469 5
= 16647 1
+ 51 18
= 16649 331
refl 15617
law 16651
subst 16650 8 13 9969 16652
+ 4469 1
= 16654 4410
spec 16130 5 16131
spec 16655 1 16656
subst 16648 15617 16643 16653 16657
= 16644 13
refl 7
law 16660
subst 16659 6 4467 4513 16661
subst 16646 16128 16643 16658 16662
subst 16645 7 16643 16663 16661
+ 331 5
spec 16130 1 16131
spec 16129 5 16666
= 16641 42
= 6 1
+ 1 51
spec 15 1 2024
spec 14 51 16671
= 1 4491
= 4491 1
+ 1 0
s 16675
= 4499 208
add0 1
law 16678
refl 16676
law 16680
subst 16677 16675 1 16679 16681
addS 1 0
law 16683
subst 16674 16676 208 16682 16684
refl 16670
law 16686
subst 16673 16670 208 16685 16687
subst 16669 16670 331 16672 16688
refl 16638
law 16690
subst 16668 208 331 16689 16691
subst 16642 16665 16643 16667 16692
subst 16642 16643 7 16664 16693
subst 16642 7 17 2024 16694
mp 16639 16640 16695
intro 16696
mp 519 16637 16697
mp 2005 16698 2024
mp 1137 16636 16699
* 12510 5
s 15998
= 16701 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
* 10994 1
* 10993 10993
* 10993 16711
s 16712
= 16710 16713
imp 16714 89
all 16715
= 331 10993
imp 16717 89
all 16718
imp 16719 89
spec 446 476 2024
= 331 664
imp 16722 89
all 16723
imp 16724 89
imp 344 16725
imp 8309 16726
spec 351 183 2024
spec 16727 464 16728
mp 8305 16729 13812
mp 7543 16730 2024
mp 16720 16721 16731
* 659 786
s 16733
* 16734 5
s 15983
= 16735 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
* 657 12509
* 5669 16744
+ 16745 5
* 12510 16746
= 16747 16702
imp 16748 89
all 16749
imp 16750 89
* 398 10993
* 4033 16752
+ 16753 1
spec 16741 16754 2024
* 10994 16754
* 11618 16753
s 16757
= 16756 16758
spec 16749 16753 2024
= 16747 1
* 10994 16753
+ 16762 16710
* 12510 16745
+ 16764 16701
= 16765 1
+ 16762 16713
* 12509 12509
* 12509 16768
s 16769
+ 16764 16770
= 16771 1
* 609 16753
s 16773
+ 16762 16774
* 11556 16745
s 16776
+ 16764 16777
= 16778 1
+ 10994 609
* 16780 16753
s 16781
+ 12510 11556
* 16783 16745
s 16784
* 1 16745
s 16786
= 16785 16787
= 1 11647
= 11647 1
+ 398 183
* 16791 608
s 16792
+ 657 398
* 16794 615
s 16795
= 16796 1
+ 10993 609
s 16798
= 1 16783
+ 12510 1
+ 12509 1
s 16802
= 16801 16803
spec 11 10993 2024
spec 16804 609 16805
refl 16780
law 16807
subst 16800 16780 16799 16806 16808
= 16796 208
* 16794 1
+ 667 403
= 16811 16812
+ 659 5
* 16814 1
+ 5494 59
= 16815 16816
all 16817
spec 80 398 2024
spec 16818 183 16819
spec 16813 608 16820
refl 16793
law 16822
subst 16810 16792 16798 16821 16823
subst 16797 16799 16780 16809 16824
s 9136
= 11647 16826
+ 398 17
s 16828
= 1 16794
addS 398 17
law 16831
refl 16791
law 16833
subst 16830 16791 16829 16832 16834
= 659 208
+ 657 127
= 1 16837
refl 16828
law 16839
subst 16838 16828 142 2024 16840
refl 657
law 16842
subst 16836 142 16828 16841 16843
subst 14403 16829 16791 16835 16844
refl 11618
law 16846
subst 16827 657 16791 16845 16847
subst 16790 16793 16780 16825 16848
subst 16789 11618 16780 16849 16847
refl 16782
law 16851
subst 16788 16780 11618 16850 16852
+ 16762 16773
s 16854
+ 16764 16776
s 16856
= 16857 208
= 1 16784
* 16783 1
* 12510 1
* 11556 1
+ 16861 16862
= 16860 16863
+ 16734 5
* 16865 1
* 16734 1
+ 16867 59
= 16866 16868
all 16869
spec 80 10994 2024
spec 16870 609 16871
spec 16864 16753 16872
refl 16781
law 16874
subst 16859 16781 16854 16873 16875
refl 16855
law 16877
subst 16858 16854 16781 16876 16878
addS 16762 16773
law 16880
subst 16779 16855 16782 16879 16881
subst 16779 16782 16758 16853 16882
+ 16764 208
= 16771 16884
= 1 16776
= 16776 1
* 183 4033
* 608 16752
* 16888 16889
* 615 16744
* 1 16891
= 16892 16769
* 398 5669
= 1 16894
= 16894 1
* 398 296
* 657 10749
= 16898 667
refl 16897
law 16900
subst 16899 296 608 2024 16901
+ 16434 2876
+ 2911 16903
+ 5 16904
= 1 16898
= 16898 1
+ 5 2911
* 4407 16908
* 4606 14823
= 16910 1
+ 16908 16903
+ 14823 1
+ 17 16147
= 16913 16914
spec 4435 2911 4436
spec 16915 16903 16916
* 51 16908
* 127 16908
+ 16918 16919
* 51 14823
* 142 14823
+ 16921 16922
= 16923 1
+ 16908 16919
+ 14823 16922
= 16926 16913
= 16922 1
+ 2876 16434
+ 1 1310
= 16115 16930
spec 15 2876 2024
spec 16931 16434 16932
* 127 2911
+ 163 16934
* 142 1315
+ 161 16936
= 16937 1
+ 2876 16934
+ 1310 16936
= 16940 16115
= 16936 1
* 5 448
* 17 1169
= 16944 70
refl 16943
law 16946
subst 16945 448 1315 7210 16947
* 2876 17
spec 7115 17 7121
* 163 17
* 161 127
= 16952 2880
refl 16951
law 16954
subst 16953 163 2876 2891 16955
= 1 16952
spec 7130 17 7136
subst 16957 16951 16934 16958 16955
subst 16942 16951 16949 16956 16959
subst 16942 16949 16943 16950 16960
subst 16942 16943 16434 16948 16961
refl 16939
law 16963
subst 16941 16934 16434 16962 16964
+ 1 16936
= 16937 16966
refl 16935
law 16968
subst 16967 163 2876 2891 16969
subst 16938 16939 16929 16965 16970
* 142 25
+ 161 1075
= 16972 16973
* 464 8
+ 1040 1042
= 16975 16976
all 16977
spec 74 127 2024
spec 16978 5 16979
spec 16974 2911 16980
subst 16928 16935 16929 16971 16981
subst 16928 16929 16903 16933 16982
refl 16925
law 16984
subst 16927 16919 16903 16983 16985
+ 1 16922
= 16923 16987
= 16921 1
* 51 2911
+ 262 16990
+ 5949 15561
= 16992 1
+ 5 16990
+ 17 15561
= 16995 25
spec 56 2911 2024
refl 16994
law 16998
subst 16996 16990 2911 16997 16999
+ 1 15561
= 16992 17001
refl 16991
law 17003
subst 17002 262 5 15575 17004
subst 16993 16994 16908 17000 17005
spec 15582 2911 15588
subst 16989 16991 16908 17006 17007
refl 16920
law 17009
subst 16988 16918 16908 17008 17010
subst 16924 16925 16912 16986 17011
spec 15682 16908 15683
subst 16911 16920 16912 17012 17013
subst 16911 16912 16905 16917 17014
* 4407 296
* 4606 10749
= 17017 15680
= 10749 1
* 4469 5
* 4407 17
= 17021 1
+ 262 69
+ 5949 448
= 17024 1
+ 5 69
+ 17 448
= 17027 25
refl 17026
law 17029
subst 17028 69 2911 5824 17030
= 17024 16459
refl 17023
law 17033
subst 17032 262 5 15575 17034
subst 17025 17026 16908 17031 17035
= 15662 15665
spec 4597 17 4598
spec 17037 5 17038
subst 17022 17023 16908 17036 17039
= 10749 2902
= 398 1
spec 9538 51 9539
= 1 4419
= 4419 1
= 15165 208
refl 4500
law 17047
subst 17046 4222 17 4224 17048
addS 17 0
law 17050
subst 17045 4500 183 17049 17051
refl 4495
law 17053
subst 17044 4495 183 17052 17054
subst 17042 4495 4469 17043 17055
refl 296
law 17057
subst 17041 183 4469 17056 17058
subst 17019 17020 16908 17040 17059
refl 17016
law 17061
subst 17018 296 16908 17060 17062
* 1 10749
= 16898 17064
subst 17065 398 4407 15176 16901
subst 16907 17016 16909 17063 17066
subst 16907 16909 16905 17015 17067
subst 16906 16897 16905 17068 16901
+ 5 2876
* 4469 17070
+ 17 1310
* 4407 17072
= 17073 1
+ 2911 16434
+ 17070 17075
+ 1315 16529
+ 17072 17077
= 17078 1
+ 2876 17075
+ 5 17080
+ 1310 17077
+ 17 17082
= 17083 25
= 17082 1
+ 2911 16929
+ 1310 16529
+ 1315 17087
= 17088 16147
refl 17086
law 17090
subst 17089 16929 16903 16933 17091
+ 1310 16147
+ 1315 16115
= 17093 17094
+ 6794 8
+ 6794 1
+ 5 17097
= 17096 17098
all 17099
spec 34 2876 2024
spec 17100 2911 17101
spec 17095 16434 17102
subst 17085 17086 16904 17092 17103
refl 17081
law 17105
subst 17084 17080 16904 17104 17106
+ 17072 1
+ 17 16115
= 17108 17109
spec 4435 2876 4436
spec 17110 17075 17111
subst 17079 17081 16905 17107 17112
* 51 17070
* 17 17070
+ 17114 17115
* 51 17072
* 127 17072
+ 17117 17118
= 17119 1
+ 17070 17115
+ 17072 17118
= 17122 17108
= 17118 1
+ 69 16565
* 127 1310
+ 448 17126
= 17127 1
+ 2911 16565
+ 1315 17126
= 17130 16147
= 17126 1
* 2911 127
spec 9261 127 9262
* 448 142
= 17135 2888
refl 16575
law 17137
subst 17136 69 2911 5824 17138
= 1 17135
spec 9271 127 9272
subst 17140 16575 16565 17141 17138
subst 17132 16575 17133 17139 17142
subst 17132 17133 16434 17134 17143
refl 17129
law 17145
subst 17131 16565 16434 17144 17146
+ 1 17126
= 17127 17148
refl 17125
law 17150
subst 17149 69 2911 5824 17151
subst 17128 17129 17075 17147 17152
* 127 25
+ 448 353
= 17154 17155
spec 15030 5 15031
spec 17156 2876 17157
subst 17124 17125 17075 17153 17158
refl 17121
law 17160
subst 17123 17115 17075 17159 17161
+ 1 17118
= 17119 17163
= 17117 1
+ 262 16238
* 51 1310
+ 5949 17167
= 17168 1
+ 5 16238
+ 17 17167
= 17171 25
spec 56 2876 2024
refl 17170
law 17174
subst 17172 16238 2876 17173 17175
+ 1 17167
= 17168 17177
refl 17166
law 17179
subst 17178 262 5 15575 17180
subst 17169 17170 17070 17176 17181
spec 15582 2876 15588
subst 17165 17166 17070 17182 17183
refl 17116
law 17185
subst 17164 17114 17070 17184 17186
subst 17120 17121 17076 17162 17187
spec 17037 17070 17038
subst 17074 17116 17076 17188 17189
subst 17074 17076 16905 17113 17190
* 4469 4033
* 4407 5669
= 17193 15662
= 5669 1
* 4407 5
* 4606 17
= 17197 1
+ 262 163
+ 5949 161
= 17200 1
+ 5 163
+ 17 161
= 17203 25
refl 17202
law 17205
subst 17204 163 2876 2891 17206
+ 1 161
= 17200 17208
refl 17199
law 17210
subst 17209 262 5 15575 17211
subst 17201 17202 17070 17207 17212
spec 15682 5 15683
subst 17198 17199 17070 17213 17214
= 5669 2902
refl 4033
law 17217
subst 17216 398 4407 15176 17218
subst 17195 17196 17070 17215 17219
refl 17192
law 17221
subst 17194 4033 17070 17220 17222
* 1 5669
= 16894 17224
refl 16888
law 17226
subst 17225 183 4469 17056 17227
subst 16896 17192 17071 17223 17228
subst 16896 17071 16905 17191 17229
subst 16896 16905 16897 17069 17230
subst 16896 16897 10993 16902 17231
subst 16895 16888 10993 17232 17227
* 12509 1
= 17234 16769
= 1 16891
= 16891 1
* 608 398
* 17238 10993
* 615 657
* 17240 12509
* 1 12509
= 17241 17242
spec 9137 398 9138
refl 17239
law 17245
subst 17243 17238 10993 17244 17246
= 1 17241
* 17240 1
* 615 667
= 17249 17250
spec 9165 398 9166
spec 17251 10993 17252
subst 17248 17239 16889 17253 17246
subst 17237 17239 16711 17247 17254
refl 16889
law 17256
subst 17236 16889 16711 17255 17257
refl 16712
law 17259
subst 17235 16711 16889 17258 17260
subst 16893 10993 16888 17233 17261
* 5669 1
* 11556 17263
* 16894 2258
= 17264 17265
* 11602 59
* 664 2351
= 17267 17268
all 17269
* 5508 59
* 1459 70
= 17271 17272
all 17273
all 17274
spec 454 183 2024
spec 17275 608 17276
spec 17270 4033 17277
spec 17266 16752 17278
subst 16887 16890 16712 17262 17279
refl 16773
law 17281
subst 16886 16773 16712 17280 17282
refl 16767
law 17284
subst 16885 16712 16773 17283 17285
subst 16772 16775 16758 16883 17286
+ 16764 1
= 16765 17288
refl 16763
law 17290
subst 17289 16710 16713 2024 17291
subst 16766 16767 16758 17287 17292
+ 16745 1
* 12510 17294
+ 16764 16861
= 17295 17296
* 16734 8
+ 16735 16867
= 17298 17299
all 17300
spec 74 10994 2024
spec 17301 16753 17302
spec 17297 1 17303
subst 16761 16763 16758 17293 17304
mp 16759 16760 17305
intro 17306
mp 16751 16755 17307
intro 17308
mp 16743 2024 17309
intro 17310
gen 17311
mp 16716 16732 17312
intro 17313
dne 17314
mp 16709 2024 17315
intro 17316
gen 17317
mp 16633 16700 17318
intro 17319
dne 17320
mp 16630 2024 17321
intro 17322
gen 17323
mp 474 2024 17324
intro 17325
dne 17326
intro 17327
intro 17328
intro 17329
intro 17330
gen 17331
gen 17332
gen 17333
gen 17334
mp 497 16620 17335
intro 17336
* 1169 69
= 17338 1
* 127 83
* 127 69
* 142 17341
= 17342 1
* 127 2913
* 161 163
= 1 17345
spec 7130 70 7136
refl 450
law 17348
subst 17346 450 17344 17347 17349
= 17342 1075
= 17341 1
* 17 163
= 1 17353
= 17353 1
= 17353 70
refl 2913
law 17357
subst 17356 70 2902 4565 17358
subst 17355 16563 16430 16584 17359
subst 17354 2913 16430 17360 17358
* 17 64
= 16934 1
* 1 69
= 16943 59
refl 17364
law 17366
subst 17365 69 2911 5824 17367
* 2902 5
spec 7241 5 7242
* 70 5
= 16951 2902
refl 17371
law 17373
subst 17372 70 2902 4565 17374
= 1 16951
spec 7118 5 7252
subst 17376 17371 17362 17377 17374
subst 17363 17371 17369 17375 17378
subst 17363 17369 17364 17370 17379
subst 17363 17364 16430 17368 17380
= 17341 353
refl 83
law 17383
subst 17382 59 64 2920 17384
subst 17352 17362 16430 17381 17385
subst 17352 16430 2913 17361 17386
refl 17340
law 17388
subst 17351 83 2913 17387 17389
subst 17343 17344 450 17350 17390
spec 15506 59 15507
subst 17339 17340 450 17391 17392
gen 17393
gen 17394
gen 17395
gen 17396
mp 455 17337 17397
intro 17398
* 17 16082
s 17400
= 1486 17401
imp 17402 89
all 17403
imp 17404 89
s 59
* 6 17406
= 17407 441
spec 17403 17406 2024
s 64
* 208 17410
* 1 1
* 1 17412
s 17413
= 17411 17414
* 6 5
s 17416
* 11237 17417
= 17418 1
+ 17412 17413
+ 17412 17420
+ 17412 17421
+ 1 17422
+ 1 17423
+ 1 17424
+ 51 17425
+ 51 17426
* 208 208
* 208 17428
s 17429
* 6 6
* 6 17431
s 17432
= 1 17433
= 17433 1
+ 17426 51
+ 439 440
+ 439 17437
+ 439 17438
+ 5 17439
+ 5 17440
+ 5 17441
+ 51 17442
+ 17443 51
= 17444 1
+ 17425 51
+ 51 17446
+ 17442 51
+ 51 17448
= 17449 331
= 17448 1
+ 51 17424
+ 1 17452
spec 15618 17424 15620
+ 17424 51
+ 1 17455
+ 17441 51
+ 5 17457
= 17458 8
= 17457 1
+ 51 17423
+ 1 17461
spec 15618 17423 15620
+ 17423 51
+ 1 17464
+ 17440 51
+ 5 17466
= 17467 8
= 17466 1
+ 51 17422
+ 1 17470
spec 15618 17422 15620
+ 17422 51
+ 1 17473
+ 17439 51
+ 5 17475
= 17476 8
= 17475 1
+ 51 17421
+ 17412 17479
+ 439 331
+ 439 1
+ 51 17482
= 17481 17483
+ 16082 8
+ 16082 1
+ 5 17486
= 17485 17487
all 17488
spec 34 17412 2024
spec 17489 51 17490
spec 17484 17421 17491
+ 17421 51
+ 17412 17493
+ 17438 51
+ 439 17495
= 17496 17482
= 17495 1
+ 51 17420
+ 17412 17499
spec 17484 17420 17491
+ 17420 51
+ 17412 17502
+ 17437 51
+ 439 17504
= 17505 17482
= 17504 1
+ 51 17413
+ 17412 17508
spec 17484 17413 17491
+ 17413 51
+ 17412 17511
+ 440 51
+ 439 17513
= 17514 17482
+ 440 1
+ 1 440
= 17516 17517
spec 15 17413 2024
spec 17518 51 17519
refl 17512
law 17521
subst 17515 17511 17508 17520 17522
+ 17437 1
+ 439 17516
= 17524 17525
+ 16082 5
+ 17527 1
= 17528 17485
all 17529
spec 23 17412 2024
spec 17530 17413 17531
spec 17526 51 17532
subst 17507 17512 17509 17523 17533
subst 17507 17509 17499 17510 17534
refl 17503
law 17536
subst 17506 17502 17499 17535 17537
+ 17438 1
+ 439 17524
= 17539 17540
spec 17530 17420 17531
spec 17541 51 17542
subst 17498 17503 17500 17538 17543
subst 17498 17500 17479 17501 17544
refl 17494
law 17546
subst 17497 17493 17479 17545 17547
+ 17439 1
+ 439 17539
= 17549 17550
spec 17530 17421 17531
spec 17551 51 17552
subst 17478 17494 17480 17548 17553
subst 17478 17480 17470 17492 17554
refl 17474
law 17556
subst 17477 17473 17470 17555 17557
+ 17440 1
+ 5 17549
= 17559 17560
spec 22 17422 14194
spec 17561 51 17562
subst 17469 17474 17471 17558 17563
subst 17469 17471 17461 17472 17564
refl 17465
law 17566
subst 17468 17464 17461 17565 17567
+ 17441 1
+ 5 17559
= 17569 17570
spec 22 17423 14194
spec 17571 51 17572
subst 17460 17465 17462 17568 17573
subst 17460 17462 17452 17463 17574
refl 17456
law 17576
subst 17459 17455 17452 17575 17577
+ 17442 1
+ 5 17569
= 17579 17580
spec 22 17424 14194
spec 17581 51 17582
subst 17451 17456 17453 17578 17583
subst 17451 17453 17426 17454 17584
refl 17447
law 17586
subst 17450 17446 17426 17585 17587
+ 17443 1
+ 51 17579
= 17589 17590
spec 16130 17425 16131
spec 17591 51 17592
subst 17445 17447 17427 17588 17593
s 17426
= 1 17444
+ 17426 0
s 17597
+ 17443 0
s 17599
= 17600 208
add0 17426
law 17602
refl 17598
law 17604
subst 17601 17597 17426 17603 17605
addS 17426 0
law 17607
subst 17445 17598 17595 17606 17608
refl 17436
law 17610
subst 17596 17436 17595 17609 17611
= 17433 208
= 17432 1
+ 1 17412
+ 1 17615
+ 51 17616
* 331 17617
+ 5 439
+ 5 17619
+ 51 17620
* 4467 17621
= 17622 1
+ 1 17421
+ 17617 17624
+ 5 17438
+ 17621 17626
= 17627 1
+ 17616 17624
+ 51 17629
+ 17620 17626
+ 51 17631
= 17632 331
= 17631 1
+ 17615 17624
+ 1 17635
+ 17619 17626
+ 5 17637
= 17638 8
= 17637 1
+ 17412 17624
+ 1 17641
+ 439 17626
+ 5 17643
= 17644 8
+ 439 8
+ 5 17482
= 17646 17647
spec 17489 1 17490
spec 17648 17421 17649
refl 17642
law 17651
subst 17645 17641 17423 17650 17652
+ 17619 1
= 17654 17647
spec 22 17412 14194
spec 17655 17624 17656
subst 17640 17642 17424 17653 17657
refl 17636
law 17659
subst 17639 17635 17424 17658 17660
+ 17620 1
+ 5 17654
= 17662 17663
spec 22 17615 14194
spec 17664 17624 17665
subst 17634 17636 17425 17661 17666
refl 17630
law 17668
subst 17633 17629 17425 17667 17669
+ 17621 1
+ 51 17662
= 17671 17672
spec 16130 17616 16131
spec 17673 17624 17674
subst 17628 17630 17426 17670 17675
* 51 17617
* 1 17617
+ 17677 17678
* 51 17621
* 5 17621
+ 17680 17681
= 17682 1
+ 17617 17678
+ 17621 17681
= 17685 17671
= 17681 1
* 1 17616
+ 52 17688
* 5 17620
+ 4672 17690
= 17691 1
+ 1 17688
+ 5 17690
= 17694 8
= 17690 1
* 1 17615
+ 17412 17697
* 5 17619
+ 439 17699
= 17700 17482
* 5 8
+ 439 59
= 17702 17703
spec 73 1 4682
spec 17704 17412 17705
refl 17698
law 17707
subst 17701 17697 17420 17706 17708
spec 17704 17615 17705
subst 17696 17698 17421 17709 17710
refl 17693
law 17712
subst 17695 17688 17421 17711 17713
+ 1 17690
= 17691 17715
refl 17689
law 17717
subst 17716 52 1 4690 17718
subst 17692 17693 17624 17714 17719
spec 4697 17616 4698
subst 17687 17689 17624 17720 17721
refl 17684
law 17723
subst 17686 17678 17624 17722 17724
+ 1 17681
= 17682 17726
= 17680 1
* 51 17616
+ 16235 17729
* 51 17620
+ 16235 17731
= 17732 1
+ 51 17729
+ 51 17731
= 17735 331
= 17731 1
* 51 17615
+ 55 17738
* 51 17619
+ 262 17740
= 17741 1
+ 1 17738
+ 5 17740
= 17744 8
= 17740 1
* 51 17412
+ 55 17747
* 51 439
+ 262 17749
= 17750 1
+ 1 17747
+ 5 17749
= 17753 8
spec 56 17412 2024
refl 17752
law 17756
subst 17754 17747 17412 17755 17757
+ 1 17749
= 17750 17759
refl 17748
law 17761
subst 17760 55 1 4586 17762
subst 17751 17752 17615 17758 17763
spec 15586 1 15587
spec 15585 17412 17765
subst 17746 17748 17615 17764 17766
refl 17743
law 17768
subst 17745 17738 17615 17767 17769
+ 1 17740
= 17741 17771
refl 17739
law 17773
subst 17772 55 1 4586 17774
subst 17742 17743 17616 17770 17775
spec 15585 17615 17765
subst 17737 17739 17616 17776 17777
refl 17734
law 17779
subst 17736 17729 17616 17778 17780
+ 1 17731
= 17732 17782
refl 17730
law 17784
subst 17783 16235 51 16250 17785
subst 17733 17734 17617 17781 17786
spec 16257 17616 16258
subst 17728 17730 17617 17787 17788
refl 17679
law 17790
subst 17727 17677 17617 17789 17791
subst 17683 17684 17625 17725 17792
spec 4597 1 4598
spec 4596 17617 17794
subst 17623 17679 17625 17793 17795
subst 17623 17625 17426 17676 17796
* 331 17428
* 4467 17431
= 17799 4594
= 17431 1
* 331 331
* 4467 4467
= 17803 1
+ 331 17615
spec 16129 17615 16666
* 1 331
+ 16255 17807
* 51 4467
* 5 4467
+ 17809 17810
= 17811 1
+ 331 17807
+ 4467 17810
= 17814 16128
= 17810 1
+ 52 17412
+ 4672 439
+ 1 439
= 17818 17819
refl 17817
law 17821
subst 17820 52 1 4690 17822
spec 4697 1 4698
subst 17816 17817 17615 17823 17824
refl 17813
law 17826
subst 17815 17807 17615 17825 17827
+ 1 17810
= 17811 17829
= 17809 1
+ 16235 262
= 17832 1
+ 51 55
+ 51 262
= 17835 331
refl 17834
law 17837
subst 17836 55 1 4586 17838
+ 1 262
= 17832 17840
refl 16256
law 17842
subst 17841 16235 51 16250 17843
subst 17833 17834 331 17839 17844
spec 16257 1 16258
subst 17831 16256 331 17845 17846
refl 17808
law 17848
subst 17830 16255 331 17847 17849
subst 17812 17813 17805 17828 17850
spec 4596 331 17794
subst 17804 17808 17805 17851 17852
subst 17804 17805 17617 17806 17853
* 331 208
* 4467 6
= 17856 4594
refl 17855
law 17858
subst 17857 208 331 16689 17859
* 1 6
= 17431 17861
refl 17428
law 17863
subst 17862 208 331 16689 17864
subst 17801 17855 17802 17860 17865
subst 17801 17802 17617 17854 17866
refl 17798
law 17868
subst 17800 17428 17617 17867 17869
* 1 17431
= 17432 17871
refl 17429
law 17873
subst 17872 208 331 16689 17874
subst 17614 17798 17618 17870 17875
subst 17614 17618 17426 17797 17876
refl 17430
law 17878
subst 17613 17429 17426 17877 17879
subst 17435 17595 17436 17612 17880
subst 17435 17436 17427 17594 17881
subst 17434 17430 17427 17882 17879
+ 51 331
+ 51 17615
* 17884 17885
+ 51 4467
+ 51 17619
* 17887 17888
= 17889 1
+ 1 17624
+ 51 17891
+ 17885 17892
+ 5 17626
+ 51 17894
+ 17888 17895
= 17896 1
+ 17615 17892
+ 51 17898
+ 17619 17895
+ 51 17900
= 17901 331
= 17900 1
+ 17412 17892
+ 1 17904
+ 439 17895
+ 5 17906
= 17907 8
= 17906 1
+ 17412 17891
+ 51 17910
+ 439 17894
+ 51 17912
= 17913 331
= 17912 1
spec 17648 17624 17649
subst 17915 17642 17424 17653 17916
refl 17911
law 17918
subst 17914 17910 17424 17917 17919
spec 17484 17891 17491
subst 17909 17911 17452 17920 17921
refl 17905
law 17923
subst 17908 17904 17452 17922 17924
spec 17655 17892 17656
subst 17903 17905 17453 17925 17926
subst 17903 17453 17426 17454 17927
refl 17899
law 17929
subst 17902 17898 17426 17928 17930
+ 17888 1
+ 51 17654
= 17932 17933
spec 16130 17615 16131
spec 17934 17892 17935
subst 17897 17899 17427 17931 17936
* 51 17885
* 331 17885
+ 17938 17939
* 51 17888
* 4467 17888
+ 17941 17942
= 17943 1
+ 17885 17939
+ 17888 17942
= 17946 17932
= 17942 1
+ 1 17420
+ 17885 17949
+ 5 17437
+ 17888 17951
= 17952 1
+ 17615 17949
+ 51 17954
+ 17619 17951
+ 51 17956
= 17957 331
= 17956 1
+ 17412 17949
+ 1 17960
+ 439 17951
+ 5 17962
= 17963 8
spec 17648 17420 17649
refl 17961
law 17966
subst 17964 17960 17624 17965 17967
spec 17655 17949 17656
subst 17959 17961 17891 17968 17969
refl 17955
law 17971
subst 17958 17954 17891 17970 17972
spec 17934 17949 17935
subst 17953 17955 17892 17973 17974
* 1 17885
+ 17938 17976
* 5 17888
+ 17941 17978
= 17979 1
+ 17885 17976
+ 17888 17978
= 17982 17932
= 17978 1
+ 52 17697
+ 4672 17699
= 17986 1
+ 1 17697
+ 5 17699
= 17989 8
refl 17988
law 17991
subst 17990 17697 17420 17706 17992
+ 1 17699
= 17986 17994
refl 17985
law 17996
subst 17995 52 1 4690 17997
subst 17987 17988 17949 17993 17998
spec 4697 17615 4698
subst 17984 17985 17949 17999 18000
refl 17981
law 18002
subst 17983 17976 17949 18001 18003
+ 1 17978
= 17979 18005
= 17941 1
+ 16235 17738
+ 16235 17740
= 18009 1
+ 51 17738
+ 51 17740
= 18012 331
refl 18011
law 18014
subst 18013 17738 17615 17767 18015
= 18009 17771
refl 18008
law 18018
subst 18017 16235 51 16250 18019
subst 18010 18011 17885 18016 18020
spec 16257 17615 16258
subst 18007 18008 17885 18021 18022
refl 17977
law 18024
subst 18006 17938 17885 18023 18025
subst 17980 17981 17950 18004 18026
spec 4596 17885 17794
subst 17948 17977 17950 18027 18028
subst 17948 17950 17892 17975 18029
refl 17945
law 18031
subst 17947 17939 17892 18030 18032
+ 1 17942
= 17943 18034
refl 17940
law 18036
subst 18035 17938 17885 18023 18037
subst 17944 17945 17893 18033 18038
* 17887 1
+ 55 4594
= 18040 18041
spec 4597 331 4598
spec 18042 17885 18043
subst 17890 17940 17893 18039 18044
subst 17890 17893 17427 17937 18045
* 208 1
s 18047
* 17884 18048
* 17887 17417
= 18050 18040
= 17417 1
+ 17615 51
+ 17619 51
= 18054 1
+ 51 17412
+ 1 18056
spec 15618 17412 15620
+ 17412 51
+ 1 18059
+ 439 51
+ 5 18061
= 18062 8
= 17482 17819
spec 15 17412 2024
spec 18064 51 18065
refl 18060
law 18067
subst 18063 18059 18056 18066 18068
spec 17655 51 17656
subst 18055 18060 18057 18069 18070
subst 18055 18057 17885 18058 18071
s 17615
= 1 18054
+ 17615 0
s 18075
+ 17619 0
s 18077
= 18078 208
add0 17615
law 18080
refl 18076
law 18082
subst 18079 18075 17615 18081 18083
addS 17615 0
law 18085
subst 18055 18076 18073 18084 18086
refl 18053
law 18088
subst 18074 18053 18073 18087 18089
= 17417 208
= 17416 1
* 331 1
* 4467 5
= 18094 1
+ 55 17412
+ 262 439
= 18097 17819
refl 18096
law 18099
subst 18098 55 1 4586 18100
spec 4596 1 17794
subst 18095 18096 17615 18101 18102
= 17416 64
refl 18047
law 18105
subst 18104 208 331 16689 18106
subst 18092 18093 17615 18103 18107
refl 18048
law 18109
subst 18091 18047 17615 18108 18110
subst 18052 18073 18053 18090 18111
subst 18052 18053 17885 18072 18112
refl 18049
law 18114
subst 18051 18048 17885 18113 18115
* 1 17417
= 17418 18117
s 208
= 11237 1
+ 331 51
+ 4467 51
= 18122 1
+ 51 16670
+ 51 4491
= 18125 331
refl 18124
law 18127
subst 18126 16670 331 16672 18128
spec 16129 51 16666
subst 18123 18124 17884 18129 18130
s 331
= 1 18122
+ 331 0
s 18134
+ 4467 0
s 18136
= 18137 208
add0 331
law 18139
refl 18135
law 18141
subst 18138 18134 331 18140 18142
addS 331 0
law 18144
subst 18123 18135 18132 18143 18145
refl 18121
law 18147
subst 18133 18121 18132 18146 18148
= 11237 208
refl 18119
law 18151
subst 18150 208 331 16689 18152
subst 18120 18132 18121 18149 18153
subst 18120 18121 17884 18131 18154
* 18119 18048
refl 18156
law 18157
subst 18118 18119 17884 18155 18158
subst 17419 18049 17886 18116 18159
subst 17419 17886 17427 18046 18160
subst 17419 17427 17430 17883 18161
subst 17415 208 5 10479 18162
mp 17408 17409 18163
intro 18164
mp 17405 2024 18165
intro 18166
gen 18167
mp 211 10472 18168
intro 18169
dne 18170
intro 18171
gen 18172
mp 447 17399 18173
intro 18174
spec 213 1 2024
mp 207 18176 8624
intro 18177
gen 18178
mp 438 18175 18179
intro 18180
imp 425 89
all 18182
= 12892 17
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 712 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
* 208 5
spec 415 18194 2024
spec 18193 17 18195
imp 720 89
all 18197
imp 18198 89
spec 18197 1 2024
imp 12899 720
* 477 1
+ 18202 5
= 18203 608
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 10714 18208
imp 18209 89
imp 18210 10723
all 18211
= 418 615
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 286 18217
imp 18218 89
= 615 288
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 286 18224
imp 18225 89
imp 18219 18226
all 18227
all 18228
spec 429 127 2024
spec 18229 17 18230
spec 18212 5 18231
spec 18201 1 18232
mp 425 18233 2024
mp 295 18200 18234
intro 18235
mp 18199 2024 18236
intro 18237
gen 18238
mp 18183 18196 18239
intro 18240
dne 18241
gen 18242
gen 18243
gen 18244
mp 436 18181 18245
intro 18246
mp 424 2024 13038
intro 18248
dne 18249
mp 286 2024 18250
mp 422 2024 2024
intro 18252
intro 18253
mp 424 2024 18254
intro 18255
dne 18256
spec 560 1 2024
= 1 13051
subst 18259 418 142 2024 13059
subst 5105 418 288 13060 18260
mp 289 18258 18261
intro 18262
mp 562 2024 18263
intro 18264
gen 18265
mp 421 18257 18266
intro 18267
dne 18268
mp 292 18251 18269
intro 18270
intro 18271
gen 18272
gen 18273
gen 18274
gen 18275
mp 430 18247 18276
intro 18277
= 404 183
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 402 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
imp 414 18288
all 18289
= 10484 0
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 10483 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
ind 414
+ 58 0
= 18302 0
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 335 18307
imp 18308 89
spec 18298 0 2024
mp 335 2024 16635
* 208 0
+ 18312 0
= 18313 0
spec 18304 0 2024
* 6 0
+ 18316 0
= 18317 1
mul0 208
law 18319
add0 18312
law 18321
subst 18318 18312 0 18320 18322
mp 18314 18315 18323
intro 18324
mp 18306 18311 18325
intro 18326
mp 18309 18310 18327
intro 18328
mp 18300 18301 18329
+ 667 5
= 18331 398
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 7452 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
mp 408 2024 2024
intro 18342
intro 18343
mp 410 2024 18344
intro 18345
dne 18346
+ 5494 5
= 18348 657
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 10510 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
= 6 398
imp 18359 89
= 10937 657
imp 18361 89
all 18362
imp 18363 89
+ 667 183
= 18365 398
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 18364 18370
imp 18371 89
spec 18356 6 2024
imp 4490 89
= 10942 5
imp 18375 89
all 18376
imp 18377 89
imp 18374 18378
imp 6056 18379
spec 225 6 2024
spec 18380 398 18381
mp 12248 18382 2024
mp 18360 18383 2024
mp 18364 2024 18384
+ 403 6
= 18386 183
spec 18367 1 2024
+ 664 183
= 18389 1
s 404
s 13081
= 18392 208
refl 18391
law 18394
subst 18393 404 17 2024 18395
addS 403 5
law 18397
subst 18390 18391 183 18396 18398
mp 18387 18388 18399
intro 18400
mp 18369 18385 18401
intro 18402
mp 18372 18373 18403
intro 18404
mp 18358 2024 18405
intro 18406
+ 667 0
= 18408 398
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
imp 8309 18413
imp 18414 89
spec 18356 0 2024
spec 335 127 2024
mp 8309 2024 18417
* 398 208
+ 18419 0
= 18420 183
spec 18410 208 2024
+ 13499 0
= 18423 1
+ 403 398
= 13344 1
+ 64 1
+ 64 183
= 18427 18428
= 1 657
= 1 183
refl 6
law 18432
subst 18431 6 398 2024 18433
refl 398
law 18435
subst 18430 398 6 18434 18436
+ 58 6
refl 18438
law 18439
subst 18429 6 398 18437 18440
subst 18426 18386 183 18399 18441
mulS 398 1
law 18443
add0 18419
law 18445
subst 18424 18419 18425 18444 18446
subst 18424 18425 183 18442 18447
mp 18421 18422 18448
intro 18449
mp 18412 18418 18450
intro 18451
mp 18415 18416 18452
intro 18453
mp 18358 2024 18454
intro 18455
mp 18360 18407 18456
intro 18457
dne 18458
mp 18358 2024 18459
intro 18460
gen 18461
mp 407 18347 18462
intro 18463
dne 18464
intro 18465
mp 410 2024 13235
intro 18467
dne 18468
mp 402 18466 18469
mp 18341 2024 18470
intro 18471
gen 18472
mp 413 2024 18473
intro 18474
dne 18475
intro 18476
gen 18477
mp 18290 18330 18478
gen 18479
mp 416 18278 18480
intro 18481
= 8 398
imp 18483 89
all 18484
imp 18485 89
imp 18486 383
imp 344 18487
all 18488
imp 18489 387
imp 18490 89
imp 18491 89
imp 344 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 395 18497
all 18498
imp 917 383
imp 344 18500
all 18501
imp 18502 215
imp 18503 89
imp 18504 89
imp 344 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
ind 395
= 59 183
imp 18512 89
all 18513
imp 18514 89
imp 917 18515
imp 344 18516
all 18517
imp 117 89
imp 18518 18519
imp 18520 89
imp 18521 89
imp 335 18522
imp 18523 89
spec 18508 208 2024
= 331 0
imp 18526 89
all 18527
imp 18528 89
spec 196 0 2024
spec 3710 1 3711
spec 3709 0 18531
mp 344 18532 2024
mp 917 18533 2024
mp 18529 18530 18534
intro 18535
dne 18536
intro 18537
intro 18538
gen 18539
mp 18518 2024 18540
mp 117 18541 12874
intro 18542
mp 18521 18311 18543
intro 18544
mp 18524 18525 18545
intro 18546
mp 18510 18511 18547
= 8 657
imp 18549 89
all 18550
imp 18551 89
imp 18552 383
imp 344 18553
all 18554
imp 731 89
imp 18555 18556
imp 18557 89
imp 18558 89
imp 344 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
* 5 183
= 331 18565
imp 18566 89
all 18567
imp 18568 89
* 17 398
= 59 18570
imp 18571 89
all 18572
imp 18573 89
imp 18486 18574
imp 344 18575
all 18576
= 128 18565
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18577 18582
imp 18583 89
imp 18584 89
imp 18569 18585
imp 18586 89
spec 18562 17861 2024
spec 351 1 2024
spec 350 6 18589
mp 344 18590 2024
spec 335 5 2024
mp 8644 18591 18592
mp 18569 2024 18593
imp 18431 89
spec 5841 183 5843
imp 463 512
imp 344 18597
spec 18598 1 2024
mp 344 18599 2024
spec 366 17 7453
spec 224 183 13596
mp 18486 18602 2024
mp 18595 18603 2024
mp 402 18601 18604
mp 379 18600 18605
mp 383 18596 18606
mp 18574 2024 18607
intro 18608
= 64 18565
spec 18572 5 2024
= 2902 18570
subst 1392 1 183 2024 5367
* 1 398
= 403 18614
spec 66 183 2024
spec 18615 5 18616
subst 18612 183 1 18613 18617
mp 18610 18611 18618
intro 18619
mp 18574 2024 18620
intro 18621
mp 18595 18609 18622
intro 18623
dne 18624
intro 18625
intro 18626
gen 18627
mp 18577 2024 18628
= 8 18565
imp 18630 89
all 18631
imp 18632 89
spec 6585 1 6586
spec 13740 17861 18634
mp 136 18635 2024
spec 374 1 2024
spec 373 6 18637
mp 8644 18638 18592
mp 18633 18636 18639
mp 18581 18629 18640
intro 18641
mp 18584 18594 18642
intro 18643
mp 18587 18588 18644
intro 18645
intro 18646
mp 136 2024 2024
intro 18648
intro 18649
mp 388 2024 18650
intro 18651
dne 18652
mp 136 18647 18653
intro 18654
mp 386 2024 2024
intro 18656
intro 18657
mp 388 2024 18658
intro 18659
dne 18660
mp 386 18655 18661
intro 18662
mp 389 2024 2024
intro 18664
intro 18665
mp 391 2024 18666
intro 18667
dne 18668
mp 389 18663 18669
intro 18670
mp 391 2024 12214
intro 18672
dne 18673
mp 344 18671 18674
intro 18675
mp 392 18676 2024
mp 18564 2024 18677
intro 18678
gen 18679
mp 394 2024 18680
intro 18681
dne 18682
intro 18683
gen 18684
mp 18499 18548 18685
gen 18686
mp 397 18482 18687
intro 18688
+ 6645 1
= 18690 69
imp 18691 89
all 18692
imp 18693 89
= 25 6645
imp 18695 89
all 18696
imp 18697 89
= 128 15018
imp 18699 89
all 18700
imp 18701 89
+ 15018 1
= 18703 5
imp 18704 89
all 18705
imp 18706 89
imp 18707 136
imp 18702 18708
spec 13741 4672 13742
spec 18709 59 18710
= 5 4672
spec 13599 4672 13600
= 1 6645
refl 4672
law 18715
subst 18714 4672 5 14268 18716
mp 18712 18713 18717
mp 18698 18711 18718
= 18703 163
imp 18720 89
all 18721
imp 18722 89
imp 344 18723
imp 7345 18724
= 162 1073
imp 18726 89
all 18727
imp 18728 89
imp 123 18729
imp 13781 18730
all 18731
= 7909 163
imp 18733 89
all 18734
imp 18735 89
imp 123 18736
imp 2070 18737
all 18738
all 18739
spec 172 5 2024
spec 18740 5 18741
spec 18732 51 18742
spec 18725 1 18743
mp 7341 18744 7363
mp 344 18745 2024
mp 18694 18719 18746
intro 18747
gen 18748
gen 18749
mp 375 18689 18750
intro 18751
+ 4495 1
= 18753 4491
imp 18754 89
all 18755
imp 18756 89
= 4631 18
imp 18758 89
all 18759
imp 18760 89
imp 18761 1896
all 18762
spec 181 5 2024
spec 18763 1 18764
spec 179 51 18765
= 184 4491
imp 18767 89
all 18768
imp 18769 89
= 18753 183
imp 18771 89
all 18772
imp 18773 89
+ 4419 1
= 18775 398
imp 18776 89
all 18777
imp 18778 89
= 18775 5
imp 18780 89
all 18781
imp 18782 89
imp 6056 18783
imp 18779 18784
+ 4421 1
= 18786 17
imp 18787 89
all 18788
imp 18789 89
= 18786 5
imp 18791 89
all 18792
imp 18793 89
imp 123 18794
imp 18790 18795
all 18796
spec 140 4491 2024
spec 18797 6 18798
spec 18785 16670 18799
= 4491 6
imp 4497 18783
spec 125 4491 2024
spec 18802 6 18803
subst 18431 6 4467 4513 18433
subst 4497 4467 6 18805 4494
mp 18801 18804 18806
mp 18774 18800 18807
= 7 4491
imp 18809 89
all 18810
imp 18811 89
imp 201 6056
imp 8361 18813
spec 6069 208 6070
spec 18814 16670 18815
mp 188 18816 2024
= 208 16670
imp 16669 201
spec 125 208 2024
spec 18819 16670 18820
subst 16673 16670 331 16672 16687
subst 16669 331 16670 18822 16689
mp 18818 18821 18823
mp 18812 18817 18824
mp 18770 18808 18825
mp 18757 18766 18826
intro 18827
gen 18828
gen 18829
mp 368 18752 18830
intro 18831
= 1075 448
imp 18833 89
all 18834
imp 18835 89
* 127 64
= 18837 69
spec 18834 64 2024
* 142 2911
= 18840 1
subst 2903 353 17 2024 2906
spec 7224 5 7225
subst 2878 2873 18837 18843 2906
subst 18841 2873 69 18842 18844
mp 18838 18839 18845
intro 18846
mp 18836 2024 18847
intro 18848
gen 18849
mp 356 2024 18850
intro 18851
dne 18852
intro 18853
gen 18854
gen 18855
gen 18856
mp 365 18832 18857
intro 18858
+ 16235 1
= 18860 69
imp 18861 89
all 18862
imp 18863 89
= 331 16235
imp 18865 89
all 18866
imp 18867 89
= 18860 5
imp 18869 89
all 18870
imp 18871 89
imp 18872 344
imp 18868 18873
spec 3710 16235 3711
spec 18874 59 18875
= 51 16235
imp 6459 344
spec 125 51 2024
spec 18878 16235 18879
= 1 16235
refl 16235
law 18882
subst 18881 16235 51 16250 18883
mp 18877 18880 18884
mp 18868 18876 18885
= 18860 163
imp 18887 89
all 18888
imp 18889 89
imp 344 18890
imp 589 18891
= 13792 1073
imp 18893 89
all 18894
imp 18895 89
imp 123 18896
imp 459 18897
all 18898
spec 13807 5 13808
spec 18899 51 18900
spec 18892 1 18901
mp 340 18902 2024
mp 344 18903 2024
mp 18864 18886 18904
intro 18905
intro 18906
gen 18907
gen 18908
mp 352 18859 18909
intro 18910
gen 8650
mp 336 18911 18912
intro 18913
= 51 269
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 267 18919
imp 18920 89
= 51 288
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 286 18926
imp 18927 89
= 51 307
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
imp 305 18933
imp 18934 89
imp 18928 18935
imp 280 18936
all 18937
all 18938
imp 18921 89
imp 18939 18940
imp 18941 89
imp 18942 89
imp 18921 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
spec 328 51 2024
s 16235
= 261 18950
imp 18951 89
all 18952
imp 18953 89
* 1 18950
+ 18955 51
= 51 18956
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
imp 18954 18961
imp 18962 89
* 183 51
s 18964
= 7 18965
imp 18966 89
all 18967
imp 18968 89
* 1 18965
+ 18970 5
= 51 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18969 18976
imp 18977 89
* 299 51
s 18979
= 298 18980
imp 18981 89
all 18982
imp 18983 89
* 1 18980
+ 18985 296
= 51 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
imp 18978 18993
imp 280 18994
all 18995
all 18996
imp 18963 89
imp 18997 18998
imp 18999 89
imp 19000 89
imp 18963 19001
imp 19002 89
spec 18946 51 2024
+ 260 0
= 19005 18950
spec 18952 0 2024
= 19005 1
+ 51 51
= 1 18950
= 18950 1
= 1 19009
= 19009 1
+ 51 0
s 19014
= 19015 208
add0 51
law 19017
refl 19015
law 19019
subst 19016 19014 51 19018 19020
addS 51 0
law 19022
subst 19013 19015 260 19021 19023
refl 19009
law 19025
subst 19012 19009 260 19024 19026
= 18950 208
refl 18950
law 19029
subst 19028 16235 51 16250 19030
subst 19011 260 19009 19027 19031
subst 19010 18950 19009 19032 19030
+ 19009 0
add0 19009
law 19035
= 19005 16675
refl 19005
law 19038
subst 19037 260 19009 19027 19039
subst 19008 19034 19009 19036 19040
subst 19008 19009 18950 19033 19041
mp 19006 19007 19042
intro 19043
mp 18954 2024 19044
* 0 18950
+ 19046 51
= 51 19047
spec 18958 0 2024
= 1 19047
= 19047 1
+ 0 51
spec 3 51 2024
= 19047 16670
= 19046 1
* 0 19009
spec 49 19009 2024
= 19046 48
refl 19046
law 19059
subst 19058 18950 19009 19032 19060
subst 19055 19056 0 19057 19061
refl 19047
law 19063
subst 19054 19046 0 19062 19064
subst 19051 19052 51 19053 19065
subst 19050 19047 51 19066 19064
mp 19048 19049 19067
intro 19068
mp 18960 19045 19069
intro 19070
mp 18963 2024 19071
mp 18997 2024 12304
mp 18963 19073 19071
intro 19074
mp 19000 19072 19075
intro 19076
mp 19003 19004 19077
intro 19078
mp 18948 18949 19079
intro 19080
mp 330 18914 19081
intro 19082
imp 2005 246
imp 147 206
imp 19085 89
imp 19084 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
spec 19089 1 2024
mp 250 2024 10578
mp 132 2024 2024
intro 19094
dne 19095
intro 19096
mp 251 19093 19097
intro 19098
mp 254 19092 19099
intro 19100
mp 19091 2024 19101
intro 19102
gen 19103
mp 218 10235 19104
intro 19105
dne 19106
mp 257 2024 19107
intro 19108
= 16675 5
imp 219 19110
imp 123 8601
imp 19112 89
imp 19111 19113
imp 19114 89
spec 255 0 2024
= 4498 1
spec 228 5 10588
mp 219 19118 2024
mp 123 19119 2024
subst 19117 1 5 19120 16679
intro 19121
mp 19111 2024 19122
mp 19112 19123 8617
intro 19124
mp 19115 19116 19125
intro 19126
mp 257 2024 19127
intro 19128
mp 215 19109 19129
intro 19130
dne 19131
gen 19132
gen 19133
mp 259 19083 19134
intro 19135
imp 132 89
= 236 235
= 235 7082
imp 19139 7513
imp 2005 19140
= 7082 236
imp 19142 1184
imp 1896 19143
all 19144
spec 241 5 2024
spec 19145 17 19146
spec 19141 1 19147
imp 18556 463
spec 221 17 2024
spec 19149 5 19150
mp 19137 19151 2024
mp 249 19148 19152
* 127 6
= 1 19154
refl 235
law 19156
subst 19155 235 236 2024 19157
mp 19138 19153 19158
subst 965 5 17 19159 4522
mp 37 2024 19160
intro 19161
= 7082 235
imp 19163 5506
imp 147 19164
* 142 208
= 19166 236
imp 19167 8125
imp 1889 19168
all 19169
spec 241 17 2024
spec 19170 5 19171
spec 19165 1 19172
mp 132 19173 2024
mp 237 19174 2024
mp 37 2024 19175
intro 19176
mp 19137 19162 19177
intro 19178
dne 19179
intro 19180
gen 19181
gen 19182
gen 19183
mp 245 19136 19184
intro 19185
= 17861 0
= 142 143
= 1 14406
refl 7858
law 19190
subst 19189 7858 127 7860 19191
subst 19188 0 1 6529 19192
subst 5507 128 17 2024 19193
intro 19194
= 18427 0
= 14855 0
imp 19197 206
spec 233 64 2024
spec 19198 1 19199
+ 2911 5
= 19201 1
= 1 18565
mulS 1 5
law 19204
refl 17861
law 19206
subst 19203 17861 18427 19205 19207
subst 19202 17861 0 2024 19208
mp 19196 19200 19209
mp 206 19195 19210
intro 19211
+ 19154 17861
+ 19154 0
= 19213 19214
+ 1 18565
= 19216 16675
= 18565 0
imp 19217 19218
+ 1 18570
= 19220 13
= 18570 5
imp 19221 19222
all 19223
spec 46 17861 2024
spec 19224 0 19225
spec 19219 19154 19226
* 142 183
+ 19228 18565
= 19229 1
* 128 6
* 2094 183
= 19232 1
* 17 6
* 127 183
= 19235 1
+ 19228 0
= 1 19237
add0 19154
law 19239
refl 19214
law 19241
subst 19238 19214 19154 19240 19242
= 1 19228
refl 19154
law 19245
subst 19244 19154 19234 2024 19246
subst 19236 19154 19214 19243 19247
* 1 183
= 19232 19249
refl 19231
law 19251
subst 19250 128 17 2024 19252
subst 19233 19234 19214 19248 19253
+ 2876 127
+ 64 19255
+ 1 19256
= 1 19232
* 9537 4467
+ 5 142
* 19260 4469
= 19261 1
+ 1 64
+ 19263 19255
+ 16908 1
+ 5 14855
= 19265 19266
spec 22 64 14194
spec 19267 19255 19268
* 1 4467
* 127 4467
+ 19270 19271
* 5 4469
* 142 4469
+ 19273 19274
= 19275 1
+ 19263 19271
+ 16908 19274
= 19278 19265
= 19274 1
+ 127 2876
spec 4425 2876 4426
+ 15018 163
+ 6677 161
= 19284 1
+ 127 163
+ 142 161
= 19287 143
refl 19286
law 19289
subst 19288 163 2876 2891 19290
= 19284 17208
spec 53 127 2024
refl 19283
law 19294
subst 19292 15018 127 19293 19295
subst 19285 19286 19281 19291 19296
* 142 331
+ 6677 1075
= 19298 19299
spec 16978 51 16979
spec 19300 5 19301
subst 19280 19283 19281 19297 19302
subst 19280 19281 19255 19282 19303
refl 19277
law 19305
subst 19279 19271 19255 19304 19306
+ 1 19274
= 19275 19308
= 19273 1
+ 52 64
+ 4672 2911
+ 1 2911
= 19312 19313
refl 19311
law 19315
subst 19314 52 1 4690 19316
spec 4697 5 4698
subst 19310 19311 19263 19317 19318
refl 19272
law 19320
subst 19309 19270 19263 19319 19321
subst 19276 19277 19264 19307 19322
* 19260 1
+ 59 1075
= 19324 19325
spec 79 127 14316
spec 19326 4467 19327
subst 19262 19272 19264 19323 19328
subst 19262 19264 19257 19269 19329
* 9537 6
* 19260 183
= 19332 19324
refl 19331
law 19334
subst 19333 6 4467 4513 19335
spec 4425 1 4426
subst 19250 128 9537 19337 19252
subst 19233 19331 19259 19336 19338
subst 19233 19259 19257 19330 19339
subst 19258 19231 19257 19340 19252
+ 19255 19263
+ 1310 142
+ 19343 16908
= 19344 1
+ 64 127
+ 1 19346
+ 2876 19347
+ 2911 142
+ 5 19349
+ 1310 19350
= 19351 1
+ 2876 19346
+ 1 19353
+ 1310 19349
+ 5 19355
= 19356 8
+ 1310 14855
+ 2911 16115
= 19358 19359
spec 17100 64 17101
spec 19360 127 19361
refl 19354
law 19363
subst 19357 19353 19256 19362 19364
spec 17100 1 17101
spec 16117 19346 19366
subst 19352 19354 19257 19365 19367
+ 127 19263
+ 2876 19369
+ 142 16908
+ 1310 19371
= 19372 16115
= 19371 1
+ 127 64
+ 1 19375
+ 142 2911
+ 5 19377
= 19378 8
spec 4425 64 4426
refl 19376
law 19381
subst 19379 19375 19346 19380 19382
spec 4613 64 14630
subst 19374 19376 19347 19383 19384
refl 19370
law 19386
subst 19373 19369 19347 19385 19387
+ 19343 1
+ 1310 143
= 19389 19390
+ 6794 5
+ 19392 1
= 19393 17096
all 19394
spec 23 2876 2024
spec 19395 127 19396
spec 19391 19263 19397
subst 19345 19370 19348 19388 19398
subst 19345 19348 19257 19368 19399
+ 19255 17861
+ 19343 18565
= 19402 19389
= 18565 1
= 18565 59
subst 19405 6 4467 4513 19207
subst 19404 19270 19263 19319 19406
refl 19401
law 19408
subst 19403 17861 19263 19407 19409
= 19229 19216
= 19228 1
= 19228 1075
subst 19413 6 4467 4513 19246
subst 19412 19271 19255 19304 19414
refl 19213
law 19416
subst 19411 19154 19255 19415 19417
subst 19230 19401 19342 19410 19418
subst 19230 19342 19257 19400 19419
subst 19230 19257 19231 19341 19420
subst 19230 19231 19214 19254 19421
mp 19215 19227 19422
mp 19187 19212 19423
mp 5506 2024 19424
intro 19425
gen 19426
mp 131 2024 19427
intro 19428
dne 19429
intro 19430
intro 19431
gen 19432
gen 19433
gen 19434
mp 242 19186 19435
intro 19436
+ 5 208
= 19438 0
= 208 0
imp 19439 19440
imp 232 19441
all 19442
= 16675 0
imp 19444 8601
ind 232
mp 19445 19446 8617
= 9 0
nz 8
law 19449
s 18
= 19451 1
+ 17 6
= 1 19453
addS 5 1
law 19455
refl 19438
law 19457
subst 19454 19438 9 19456 19458
subst 19452 19438 0 2024 19459
mp 19448 19450 19460
intro 19461
dne 19462
intro 19463
intro 19464
gen 19465
mp 19443 19447 19466
gen 19467
mp 234 19437 19468
intro 19469
spec 6069 1 6070
spec 7466 5 19471
spec 11218 1 11219
mp 123 19473 2024
mp 202 19474 2024
mp 201 19472 19475
mp 219 19476 2024
mp 12285 12286 19477
intro 19478
dne 19479
intro 19480
intro 19481
gen 19482
gen 19483
mp 230 19470 19484
intro 19485
mp 207 18176 2024
spec 2438 1 2024
+ 657 5
= 19489 1
= 1 148
refl 150
law 19492
subst 19491 150 17 2024 19493
subst 945 17 150 19494 4814
= 19489 143
+ 51 9537
+ 127 208
+ 142 6
= 1 19499
= 19499 1
+ 142 4467
= 19502 1
+ 51 2094
= 19504 331
refl 4609
law 19506
subst 19505 128 9537 19337 19507
spec 4480 1 4486
subst 19503 4609 19497 19508 19509
= 19499 143
refl 19498
law 19512
subst 19511 208 331 16689 19513
subst 19501 4608 19497 19510 19514
subst 19500 19498 19497 19515 19513
+ 4407 1
+ 4606 5
= 19518 1
+ 4606 1
= 19520 4479
spec 16130 127 16131
spec 19521 1 19522
subst 19519 4609 19497 19508 19523
= 19489 13
refl 761
law 19526
subst 19525 398 4407 15176 19527
subst 19490 19517 19497 19524 19528
subst 19490 19497 19498 19516 19529
subst 19496 208 5 10479 19530
subst 19490 150 17 19495 19531
mp 7461 19488 19532
intro 19533
mp 2440 2024 19534
intro 19535
gen 19536
mp 211 19487 19537
intro 19538
dne 19539
mp 7464 2024 19540
intro 19541
= 127 128
= 1 7858
refl 4222
law 19545
subst 19544 4222 17 4224 19546
subst 19543 0 1 6529 19547
subst 6353 25 5 2024 19548
mp 37 2024 19549
intro 19550
dne 19551
mp 7464 2024 19552
intro 19553
mp 207 19542 19554
intro 19555
dne 19556
mp 7464 2024 19557
intro 19558
gen 19559
mp 122 2024 19560
intro 19561
dne 19562
intro 19563
intro 19564
gen 19565
gen 19566
mp 226 19486 19567
intro 19568
imp 201 89
= 8 183
imp 19571 89
all 19572
imp 19573 89
imp 19570 19574
all 19575
imp 221 19576
all 19577
imp 112 89
imp 19579 917
all 19580
ind 221
mp 112 2024 6602
intro 19583
dne 19584
intro 19585
gen 19586
mp 19581 19582 19587
spec 190 1 2024
spec 189 17 19589
spec 19149 1 2024
imp 731 8333
spec 190 17 2024
spec 19592 1 19593
mp 136 19594 2024
subst 6066 208 5 10479 19595
mp 7464 2024 19596
intro 19597
mp 387 19591 19598
mp 379 19590 19599
subst 18552 208 5 10479 19600
mp 7372 2024 19601
intro 19602
gen 19603
mp 211 19487 19604
intro 19605
dne 19606
mp 19574 2024 19607
intro 19608
spec 112 6 2024
subst 18486 0 1 6529 19610
mp 19574 2024 19611
intro 19612
mp 207 19609 19613
intro 19614
dne 19615
intro 19616
gen 19617
intro 19618
gen 19619
mp 19578 19588 19620
mp 222 19569 19621
intro 19622
imp 19440 89
= 6 208
imp 19625 89
all 19626
imp 19627 89
imp 19624 19628
imp 213 19629
all 19630
imp 8601 89
= 0 208
imp 19633 89
all 19634
imp 19635 89
imp 19632 19636
ind 213
mp 8601 2024 6605
intro 19639
dne 19640
intro 19641
mp 19637 19638 19642
= 208 208
spec 19626 1 2024
refl 208
law 19646
mp 19644 19645 19647
intro 19648
intro 19649
intro 19650
gen 19651
mp 19631 19643 19652
mp 214 19623 19653
intro 19654
mp 201 19472 2024
spec 125 1 2024
spec 124 5 19657
subst 965 5 1 2024 4522
mp 1392 19658 19659
mp 219 19656 19660
mp 12285 12286 19661
intro 19662
intro 19663
gen 19664
gen 19665
mp 205 19655 19666
intro 19667
nz 1
law 19669
= 19438 4498
+ 1 6
= 19672 16675
= 6 0
imp 19673 19674
+ 1 183
= 19676 13
= 183 5
imp 19677 19678
all 19679
spec 46 208 2024
spec 19680 0 19681
spec 19675 5 19682
= 19453 1
= 1 4222
refl 4498
law 19686
subst 19685 4498 5 4503 19687
subst 16646 5 4498 19688 2024
+ 17 4467
= 19690 1
spec 4411 1 4417
subst 19691 15617 16643 16653 19692
= 19453 25
subst 19694 208 331 16689 19458
subst 19684 15616 16643 19693 19695
subst 19684 16643 7 16664 19696
subst 19684 7 4498 19689 19697
mp 19671 19683 19698
mp 19440 19670 19699
mp 89 2024 19700
intro 19701
gen 19702
mp 194 2024 19703
intro 19704
dne 19705
intro 19706
gen 19707
mp 197 19668 19708
intro 19709
spec 8359 1 2024
+ 398 5
= 19712 208
= 1 150
refl 25
law 19715
subst 19714 25 5 2024 19716
subst 965 5 25 19717 4522
= 19712 1
+ 51 42
s 25
= 1 4396
= 4396 1
+ 42 51
= 4403 1
+ 1 4469
spec 15618 17 15620
+ 1 4495
= 4420 8
refl 19728
law 19730
subst 19729 4495 4469 17043 19731
+ 4399 1
= 19733 4413
spec 22 17 14194
spec 19734 51 19735
subst 19725 19728 19726 19732 19736
subst 19725 19726 19720 19727 19737
s 42
= 1 4403
+ 42 0
s 19741
= 4444 208
add0 42
law 19744
refl 19742
law 19746
subst 19743 19741 42 19745 19747
addS 42 0
law 19749
subst 19725 19742 19739 19748 19750
refl 19724
law 19752
subst 19740 19724 19739 19751 19753
= 4396 208
refl 19721
law 19756
subst 19755 25 42 9540 19757
subst 19723 19739 19724 19754 19758
subst 19723 19724 19720 19738 19759
subst 19722 19721 19720 19760 19757
+ 4407 5
= 19762 1
= 4472 331
refl 4410
law 19765
subst 19764 25 42 9540 19766
= 19517 4609
spec 16130 17 16131
spec 19768 1 19769
subst 19763 4410 19720 19767 19770
= 19712 13
refl 184
law 19773
subst 19772 183 4469 17056 19774
subst 19719 16654 19720 19771 19775
subst 19719 19720 19721 19761 19776
subst 19713 25 5 19718 19777
mp 185 19711 19778
intro 19779
mp 8361 2024 19780
intro 19781
gen 19782
mp 122 2024 19783
intro 19784
dne 19785
intro 19786
gen 19787
gen 19788
mp 191 19710 19789
intro 19790
spec 145 1 2024
+ 128 5
= 19793 18
= 4631 128
imp 19795 2095
= 11763 8
imp 19797 2227
all 19798
spec 40 128 2024
spec 19799 17 19800
spec 19796 5 19801
+ 2094 17
= 19803 1
+ 1 4399
+ 148 5
= 1 19806
= 19806 1
+ 4404 5
= 19809 1
+ 5 9537
spec 32 127 14487
+ 17 2094
= 19813 25
refl 4413
law 19815
subst 19814 128 9537 19337 19816
spec 4433 1 4437
subst 19810 4413 19811 19817 19818
subst 19810 19811 19805 19812 19819
= 19806 13
refl 174
law 19822
subst 19821 150 4399 4460 19823
subst 19808 19733 19805 19820 19824
subst 19807 174 19805 19825 19823
+ 9537 5
+ 19260 17
= 19828 1
+ 1 150
+ 5 148
= 19831 8
refl 19830
law 19833
subst 19832 150 4399 4460 19834
+ 19260 1
= 19836 4612
spec 22 127 14194
spec 19837 5 19838
subst 19829 19830 19805 19835 19839
= 19803 42
refl 19793
law 19842
subst 19841 128 9537 19337 19843
subst 19804 19827 19805 19840 19844
subst 19804 19805 174 19826 19845
subst 19804 174 18 2024 19846
mp 19794 19802 19847
mp 129 19792 19848
intro 19849
mp 147 2024 19850
intro 19851
gen 19852
mp 177 2024 19853
intro 19854
dne 19855
intro 19856
gen 19857
gen 19858
gen 19859
mp 182 19791 19860
intro 19861
+ 7086 1
= 19863 161
imp 19864 89
all 19865
imp 19866 89
* 608 142
+ 19868 1
= 19869 7086
imp 19870 89
all 19871
imp 19872 89
+ 2876 1075
+ 7086 19874
= 19875 161
spec 19871 19874 2024
+ 1310 64
+ 19868 19878
= 19879 2880
= 1 2298
refl 571
law 19882
subst 19881 571 142 2024 19883
subst 1874 142 571 19884 5161
* 2298 5
+ 1310 19886
+ 19868 19887
* 2298 1
= 19888 19889
= 1 2094
refl 128
law 19892
subst 19891 128 17 2024 19893
subst 945 17 128 19894 4814
= 19888 1
+ 2876 6794
+ 4554 19897
+ 64 19898
* 571 128
* 2298 2094
= 1 19901
= 19901 1
+ 5 464
* 19904 9537
+ 17 608
* 19906 19260
= 19907 1
+ 64 2876
+ 4554 6794
+ 19909 19910
+ 2911 1310
+ 9255 6804
+ 19912 19913
= 19914 1
+ 2876 19910
+ 64 19916
+ 1310 19913
+ 2911 19918
= 19919 14855
+ 1310 14126
+ 9255 16115
= 19921 19922
spec 17100 4554 17101
spec 19923 6794 19924
refl 19917
law 19926
subst 19920 19916 19898 19925 19927
+ 19912 1
= 19929 19359
spec 14965 2876 14966
spec 19930 19910 19931
subst 19915 19917 19899 19928 19932
* 5 9537
* 464 9537
+ 19934 19935
* 17 19260
* 608 19260
+ 19937 19938
= 19939 1
+ 19909 19935
+ 19912 19938
= 19942 19929
= 19938 1
+ 1042 7086
+ 6949 19868
= 19946 1
+ 4554 7086
+ 9255 19868
= 19949 14126
spec 14691 127 14692
refl 19948
law 19952
subst 19950 7086 6794 19951 19953
+ 1 19868
= 19946 19955
refl 19945
law 19957
subst 19956 1042 4554 14693 19958
subst 19947 19948 19910 19954 19959
* 608 8
+ 6949 2186
= 19961 19962
spec 10286 1 10287
spec 19963 127 19964
subst 19944 19945 19910 19960 19965
refl 19941
law 19967
subst 19943 19935 19910 19966 19968
+ 1 19938
= 19939 19970
= 19937 1
+ 59 2876
+ 69 1310
= 19974 16930
refl 19973
law 19976
subst 19975 59 64 2920 19977
spec 14259 1 14260
spec 72 127 19979
subst 19972 19973 19909 19978 19980
refl 19936
law 19982
subst 19971 19934 19909 19981 19983
subst 19940 19941 19911 19969 19984
* 19906 1
+ 70 2186
= 19986 19987
* 150 1
+ 353 59
= 19989 19990
all 19991
spec 80 5 2024
spec 19992 464 19993
spec 19988 9537 19994
subst 19908 19936 19911 19985 19995
subst 19908 19911 19899 19933 19996
* 19904 128
* 19906 2094
= 19999 19986
refl 19998
law 20001
subst 20000 128 9537 19337 20002
* 1 2094
= 19901 20004
spec 9609 5 9610
refl 19900
law 20007
subst 20005 571 19904 20006 20008
subst 19903 19998 19905 20003 20009
subst 19903 19905 19899 19997 20010
subst 19902 19900 19899 20011 20008
+ 4554 2876
+ 64 20013
+ 6794 20014
+ 9255 1310
+ 2911 20016
+ 6804 20017
= 20018 1
+ 6794 20013
+ 64 20020
+ 6804 20016
+ 2911 20022
= 20023 14855
= 20022 1
+ 6794 2876
+ 4554 20026
+ 6804 1310
+ 9255 20028
= 20029 14126
+ 6804 1
+ 1 6804
= 20031 20032
spec 15 6794 2024
spec 20033 2876 20034
refl 20027
law 20036
subst 20030 20026 19897 20035 20037
+ 6804 14126
+ 9255 20031
= 20039 20040
+ 6900 8
+ 6900 1
+ 5 20043
= 20042 20044
all 20045
spec 34 6794 2024
spec 20046 4554 20047
spec 20041 2876 20048
subst 20025 20027 19898 20038 20049
refl 20021
law 20051
subst 20024 20020 19898 20050 20052
+ 6804 14855
+ 2911 20031
= 20054 20055
spec 20046 64 20047
spec 20056 20013 20057
subst 20019 20021 19899 20053 20058
* 571 1
+ 2876 20060
+ 6794 20061
+ 6804 19887
= 20063 20031
= 19887 1
+ 64 4554
+ 2876 20066
+ 2911 9255
+ 1310 20068
= 20069 1
+ 2876 4554
+ 64 20071
+ 1310 9255
+ 2911 20073
= 20074 14855
spec 16931 4554 16932
refl 20072
law 20077
subst 20075 20071 20013 20076 20078
spec 19360 4554 19361
subst 20070 20072 20014 20079 20080
= 19887 16115
= 19886 1
* 19904 1
* 19906 5
= 20085 1
+ 59 1042
+ 69 6949
= 20088 1
+ 64 1042
+ 2911 6949
= 20091 14855
refl 20090
law 20093
subst 20092 1042 4554 14693 20094
= 20088 10255
refl 20087
law 20097
subst 20096 59 64 2920 20098
subst 20089 20090 20066 20095 20099
spec 19988 1 19994
subst 20086 20087 20066 20100 20101
= 19886 64
refl 20060
law 20104
subst 20103 571 19904 20006 20105
subst 20083 20084 20066 20102 20106
refl 20061
law 20108
subst 20082 20060 20066 20107 20109
subst 20065 20067 20014 20081 20110
refl 20062
law 20112
subst 20064 20061 20014 20111 20113
+ 1 19887
= 19888 20115
+ 7086 20061
refl 20117
law 20118
subst 20116 7086 6794 19951 20119
subst 19896 20062 20015 20114 20120
subst 19896 20015 19899 20059 20121
subst 19896 19899 19900 20012 20122
subst 19890 128 17 19895 20123
subst 19880 571 142 19885 20124
mp 19876 19877 20125
intro 20126
mp 19873 2024 20127
intro 20128
gen 20129
mp 131 2024 20130
intro 20131
dne 20132
mp 19867 2024 20133
intro 20134
gen 20135
mp 146 2024 20136
intro 20137
dne 20138
intro 20139
intro 20140
gen 20141
gen 20142
gen 20143
gen 20144
mp 173 19862 20145
intro 20146
+ 1699 1
= 20148 148
imp 20149 89
all 20150
imp 20151 89
+ 1798 1
= 20153 1699
imp 20154 89
all 20155
imp 20156 89
+ 1699 8
= 20158 148
spec 20155 8 2024
+ 1798 18
= 20161 9537
+ 2298 1
= 20161 20163
= 20161 1
+ 5 4534
+ 1 20166
+ 571 128
+ 2298 2094
= 1 20169
= 20169 1
+ 19904 9537
+ 19906 19260
= 20173 1
+ 1 4534
+ 5 20175
spec 32 4534 14487
+ 464 9537
+ 5 20178
+ 608 19260
+ 17 20180
= 20181 25
= 20180 1
+ 1 1699
+ 5 1798
= 20185 8
spec 9609 127 9610
refl 20184
law 20188
subst 20186 1699 4534 20187 20189
+ 615 8
+ 5 2221
= 20191 20192
all 20193
spec 34 464 2024
spec 20194 1 20195
spec 9494 127 20196
subst 20183 20184 20175 20190 20197
refl 20179
law 20199
subst 20182 20178 20175 20198 20200
+ 19906 1
+ 17 1552
= 20202 20203
spec 4435 464 4436
spec 20204 9537 20205
subst 20174 20179 20176 20201 20206
subst 20174 20176 20167 20177 20207
+ 19904 128
+ 19906 2094
= 20210 20202
refl 20209
law 20212
subst 20211 128 9537 19337 20213
+ 1 2094
= 20169 20215
refl 20168
law 20217
subst 20216 571 19904 20006 20218
subst 20171 20209 20172 20214 20219
subst 20171 20172 20167 20208 20220
subst 20170 20168 20167 20221 20218
+ 4534 13
+ 142 608
+ 20224 9947
= 20225 1
+ 1 19904
+ 127 20227
+ 5 19906
+ 142 20229
= 20230 1
+ 127 19904
+ 1 20232
+ 142 19906
+ 5 20234
= 20235 8
+ 142 25
= 20237 4432
spec 4484 5 4485
spec 20238 464 20239
refl 20233
law 20241
subst 20236 20232 20166 20240 20242
spec 4613 19904 14630
subst 20231 20233 20167 20243 20244
+ 464 13
+ 127 20246
+ 608 9947
+ 142 20248
= 20249 143
= 20248 1
+ 1 571
+ 5 2298
= 20253 8
refl 20252
law 20255
subst 20254 571 19904 20006 20256
spec 9494 5 20196
subst 20251 20252 20227 20257 20258
refl 20247
law 20260
subst 20250 20246 20227 20259 20261
+ 20224 1
+ 142 1552
= 20263 20264
= 10013 4481
all 20266
spec 23 127 2024
spec 20267 464 20268
spec 20265 13 20269
subst 20226 20247 20228 20262 20270
subst 20226 20228 20167 20245 20271
+ 4534 8
+ 20224 18
= 20274 20263
refl 20273
law 20276
subst 20275 8 13 9969 20277
+ 1 18
= 20161 20279
refl 20158
law 20281
subst 20280 1699 4534 20187 20282
subst 20165 20273 20223 20278 20283
subst 20165 20223 20167 20272 20284
subst 20165 20167 20168 20222 20285
subst 20164 128 17 19895 20286
subst 20162 571 142 19885 20287
mp 20159 20160 20288
intro 20289
mp 20157 2024 20290
intro 20291
gen 20292
mp 131 2024 20293
intro 20294
dne 20295
mp 20152 2024 20296
intro 20297
gen 20298
mp 146 2024 20299
intro 20300
dne 20301
intro 20302
intro 20303
gen 20304
gen 20305
gen 20306
gen 20307
mp 160 20147 20308
intro 20309
= 4611 17
spec 2068 8 2024
+ 464 18
= 20313 1
= 20313 13
= 1 2226
subst 20316 2094 127 2024 11888
refl 127
law 20318
subst 7770 127 2094 20317 20319
+ 1 19260
+ 2226 5
= 1 20322
= 20322 1
+ 12050 5
= 20325 1
+ 5 4424
spec 32 142 14487
+ 17 571
= 20329 25
spec 4622 1 4623
refl 4612
law 20332
subst 20330 143 4424 20331 20333
+ 12050 1
+ 17 1885
= 20335 20336
spec 4435 142 4436
spec 20337 1 20338
subst 20326 4612 20327 20334 20339
subst 20326 20327 20321 20328 20340
= 20322 13
spec 4622 5 4623
refl 4631
law 20344
subst 20342 2094 19260 20343 20345
subst 20324 19836 20321 20341 20346
subst 20323 4631 20321 20347 20345
+ 142 13
+ 464 9947
= 20350 1
+ 5 2226
= 20352 8
refl 20215
law 20354
subst 20353 2094 19260 20343 20355
spec 9495 1 9496
spec 4483 5 20357
subst 20351 20215 20321 20356 20358
= 20313 1885
refl 4611
law 20361
subst 20360 8 13 9969 20362
subst 20314 20349 20321 20359 20363
subst 20314 20321 4631 20348 20364
subst 20315 2094 127 20320 20365
subst 20314 128 17 19895 20366
mp 20311 20312 20367
intro 20368
mp 2070 2024 20369
intro 20370
gen 20371
mp 131 2024 20372
intro 20373
dne 20374
mp 1896 2024 20375
intro 20376
gen 20377
mp 131 2024 20378
intro 20379
dne 20380
intro 20381
intro 20382
gen 20383
gen 20384
gen 20385
mp 141 20310 20386
intro 20387
spec 121 0 2024
= 4222 1
subst 20390 5 1 2024 4503
mp 19117 20389 20391
intro 20392
intro 20393
gen 20394
gen 20395
mp 126 20388 20396
intro 20397
= 16670 208
spec 115 51 2024
= 1 6
subst 20401 208 331 16689 19647
subst 16674 331 208 20402 16672
mp 20399 20400 20403
intro 20404
gen 20405
mp 118 20398 20406
intro 20407
spec 110 1 2024
mp 3 20409 8054
intro 20410
gen 20411
mp 113 20408 20412
intro 20413
= 16675 1
spec 105 0 2024
mp 20415 20416 16679
intro 20417
gen 20418
mp 108 20414 20419
intro 20420
* 1 0
= 20422 0
spec 100 0 2024
mul0 1
law 20425
mp 20423 20424 20426
intro 20427
gen 20428
mp 103 20421 20429
intro 20430
spec 95 1 2024
mp 56 20432 4586
intro 20433
gen 20434
mp 98 20431 20435
intro 20436
spec 90 51 2024
mp 53 20438 4690
intro 20439
gen 20440
mp 93 20437 20441
intro 20442
* 69 208
* 17 236
= 20444 20445
imp 84 20446
all 20447
* 59 0
* 5 20422
= 20449 20450
ind 84
* 69 0
= 20453 1
= 6619 70
= 1 8603
refl 20422
law 20457
subst 20456 20422 0 20426 20458
refl 8603
law 20460
subst 20455 0 20422 20459 20461
= 1 6619
mul0 5
law 20464
subst 20463 8603 0 20465 20461
subst 6596 8603 20450 20462 20466
mul0 59
law 20468
subst 20454 0 20450 20467 20469
mp 20451 20452 20470
* 448 6
= 20472 1
+ 82 69
* 448 5
+ 20475 448
= 20476 1
+ 83 69
+ 17341 448
= 20479 1
+ 59 5
* 17 20481
+ 69 17
* 127 20483
= 20484 353
= 1 19234
mulS 5 1
law 20487
refl 236
law 20489
subst 20486 236 20481 20488 20490
refl 20482
law 20492
subst 20485 20481 236 20491 20493
= 1 20484
* 127 930
+ 17341 353
= 20496 20497
spec 15030 59 15031
spec 20498 5 20499
subst 20495 20482 20478 20500 20493
subst 20480 20482 20445 20494 20501
= 20476 16459
refl 20474
law 20504
subst 20503 82 83 2024 20505
subst 20477 20478 20445 20502 20506
mulS 69 1
law 20508
subst 20473 20474 20445 20507 20509
intro 20510
gen 20511
mp 20448 20471 20512
gen 20513
gen 20514
mp 87 20443 20515
intro 20516
* 1890 5
= 20518 1
* 1 18
* 5 1890
= 20521 1
+ 2902 64
+ 2876 2911
= 20524 1
+ 70 64
+ 163 2911
= 20527 6564
spec 66 1 2024
spec 65 5 20529
refl 20526
law 20531
subst 20528 64 59 20530 20532
= 20524 19313
spec 65 17 20529
refl 20523
law 20536
subst 20534 2902 70 20535 20537
subst 20525 20526 77 20533 20538
spec 4681 5 4683
subst 20522 20523 77 20539 20540
* 1890 1
* 1 1890
= 20542 20543
spec 66 18 2024
spec 20544 1 20545
subst 20519 20520 77 20541 20546
gen 20547
gen 20548
gen 20549
mp 81 20517 20550
intro 20551
* 17 19438
+ 69 235
= 20553 20554
imp 72 20555
all 20556
* 5 16675
+ 59 8603
= 20558 20559
ind 72
* 17 4498
= 20562 1
= 69 1
+ 59 0
+ 69 0
= 20566 930
refl 20565
law 20568
subst 20567 0 8603 20466 20569
= 1 20566
add0 59
law 20572
subst 20571 20565 59 20573 20569
subst 20564 20565 20559 20570 20574
= 20562 70
refl 20558
law 20577
subst 20576 16675 1 16679 20578
subst 20563 59 20559 20575 20579
mp 20560 20561 20580
* 127 19453
= 20582 1
* 17 9
* 127 19451
= 20585 1
+ 68 17
* 127 18
+ 20588 127
= 20589 1
+ 71 17
+ 448 163
+ 20592 127
= 20593 1
+ 70 17
+ 69 20595
+ 163 127
+ 448 20597
= 20598 1138
mulS 17 1
law 20600
subst 19155 235 20595 20601 19157
refl 20596
law 20603
subst 20599 20595 235 20602 20604
+ 20592 1
+ 448 6564
= 20606 20607
+ 8106 1
+ 1169 8
= 20609 20610
all 20611
spec 23 69 2024
spec 20612 70 20613
spec 20608 17 20614
subst 20594 20596 20554 20605 20615
= 20589 9537
refl 20587
law 20618
subst 20617 68 71 2024 20619
subst 20590 20591 20554 20616 20620
mulS 17 8
law 20622
subst 20586 20587 20554 20621 20623
= 20582 353
refl 20553
law 20626
subst 20625 19438 9 19456 20627
subst 20583 20584 20554 20624 20628
intro 20629
gen 20630
mp 20557 20581 20631
gen 20632
gen 20633
mp 75 20552 20634
intro 20635
= 236 18194
imp 65 20637
all 20638
= 20422 48
ind 65
= 8603 1
subst 6549 48 0 6547 6551
subst 20642 0 48 20643 20426
mp 20640 20641 20644
= 19234 1
= 20483 1
+ 64 5
= 1 11234
spec 62 1 2024
spec 61 5 20650
refl 18194
law 20652
subst 20649 18194 20648 20651 20653
= 20483 42
refl 20481
law 20656
subst 20655 59 64 2024 20657
subst 20647 20648 18194 20654 20658
subst 20646 20481 18194 20659 20488
intro 20660
gen 20661
mp 20639 20645 20662
gen 20663
mp 67 20636 20664
intro 20665
* 6 208
+ 236 208
= 20667 20668
imp 61 20669
all 20670
+ 20422 0
= 18312 20672
ind 61
= 18316 1
+ 8603 0
= 1 20676
add0 20422
law 20678
refl 20672
law 20680
subst 20677 20672 20422 20679 20681
subst 6596 20422 20672 20682 20459
subst 20675 0 20672 20683 18320
mp 20673 20674 20684
* 183 6
= 20686 1
+ 296 183
= 20688 1
+ 60 6
+ 69 5
+ 20691 183
= 20692 1
+ 60 5
s 20694
+ 20691 17
s 20696
= 20697 1
+ 20481 1
s 20699
+ 20483 5
s 20701
= 20702 1
+ 20481 208
+ 20483 6
= 20705 19672
refl 20704
law 20707
subst 20706 20481 236 20491 20708
= 1 20705
addS 20481 1
law 20711
subst 20710 20704 20700 20712 20708
subst 20703 20704 20668 20709 20713
= 20697 208
+ 20691 1
+ 930 5
= 20716 20717
+ 541 1
+ 1138 5
= 20719 20720
all 20721
spec 29 59 2024
spec 20722 1 20723
spec 20718 5 20724
refl 20695
law 20726
subst 20715 20694 20699 20725 20727
subst 20698 20700 20668 20714 20728
addS 60 5
law 20730
subst 20693 20695 20668 20729 20731
= 20688 19676
subst 20733 58 60 2024 18440
subst 20689 20690 20668 20732 20734
mulS 6 1
law 20736
subst 20687 18438 20668 20735 20737
intro 20738
gen 20739
mp 20671 20685 20740
gen 20741
mp 63 20666 20742
intro 20743
* 51 208
= 20745 208
imp 56 20746
all 20747
* 51 0
= 20749 0
ind 56
mul0 51
law 20752
mp 20750 20751 20753
* 51 6
= 20755 1
+ 55 51
+ 262 51
= 20758 1
+ 55 0
s 20760
+ 262 0
s 20762
= 20763 1
s 55
= 263 208
refl 20765
law 20767
subst 20766 55 1 2024 20768
= 20763 208
add0 55
law 20771
refl 20761
law 20773
subst 20770 20760 55 20772 20774
subst 20764 20765 208 20769 20775
addS 55 0
law 20777
subst 20759 20761 208 20776 20778
mulS 51 1
law 20780
subst 20756 20757 208 20779 20781
intro 20782
gen 20783
mp 20748 20754 20784
mp 57 20744 20785
intro 20786
= 4672 1
+ 20422 1
+ 8603 5
= 20790 1
= 20790 13
refl 20789
law 20793
subst 20792 20422 0 20426 20794
subst 20791 2 1 8054 20795
mulS 1 0
law 20797
subst 20788 20789 1 20796 20798
gen 20799
mp 54 20787 20800
intro 20801
* 0 208
= 20803 0
imp 49 20804
all 20805
* 0 0
= 20807 0
ind 49
mul0 0
law 20810
mp 20808 20809 20811
* 0 6
= 20813 1
+ 48 0
+ 6548 0
= 20816 1
add0 48
law 20818
subst 20817 48 0 2024 20819
mulS 0 1
law 20821
subst 20814 20815 0 20820 20822
intro 20823
gen 20824
mp 20806 20812 20825
mp 50 20802 20826
intro 20827
= 128 25
imp 20829 5506
= 143 8
imp 20831 8125
all 20832
spec 40 17 2024
spec 20833 5 20834
spec 20830 1 20835
= 150 1
= 4399 1
spec 14 5 16671
subst 20838 13 8 20839 2024
subst 20837 42 8 20840 9540
mp 36 20836 20841
intro 20842
gen 20843
gen 20844
gen 20845
mp 47 20828 20846
intro 20847
+ 17 208
= 20849 19438
imp 20850 37
imp 38 20851
all 20852
= 4498 16675
imp 20854 119
ind 38
subst 20390 16675 1 16679 2024
subst 1185 4498 1 20857 19688
intro 20858
mp 20855 20856 20859
= 19721 9
inj 25 8
law 20862
= 4395 1
subst 20864 19438 9 19456 2024
= 1 4395
addS 17 1
law 20867
refl 20849
law 20869
subst 20866 20849 19721 20868 20870
subst 19723 20849 9 20865 20871
mp 20861 20863 20872
mp 36 2024 20873
intro 20874
intro 20875
gen 20876
mp 20853 20860 20877
gen 20878
gen 20879
mp 41 20848 20880
intro 20881
+ 127 18
= 20883 1
+ 1890 5
= 20885 1
+ 9947 1
+ 10063 1
= 20888 14882
spec 4435 17 4436
spec 20889 1 20890
= 20885 13
spec 9538 5 9539
refl 19
law 20894
subst 20892 18 9947 20893 20895
subst 20886 20887 31 20891 20896
= 1 20885
+ 1890 1
= 20899 14881
spec 4633 5 4634
spec 20900 1 20901
subst 20898 19 20 20902 20895
subst 20884 19 31 20897 20903
gen 20904
gen 20905
gen 20906
mp 35 20882 20907
intro 20908
+ 17 13
+ 150 17
= 1 20911
spec 4633 1 4634
spec 4434 5 20913
refl 26
law 20915
subst 20912 26 20910 20914 20916
= 20883 128
refl 20
law 20919
subst 20918 8 13 9969 20920
subst 20884 20910 26 20917 20921
subst 20886 20 26 20922 20902
gen 20923
gen 20924
gen 20925
mp 30 20909 20926
intro 20927
+ 18 208
+ 17 19438
= 20929 20930
imp 21 20931
all 20932
+ 8 0
+ 5 16675
= 20934 20935
ind 21
+ 18 0
= 20938 1
= 18 25
= 1 4498
refl 16675
law 20942
subst 20941 16675 1 16679 20943
refl 8
law 20945
subst 20940 1 16675 20944 20946
add0 8
law 20948
subst 20939 8 20935 20947 20949
mp 20936 20937 20950
+ 1890 6
= 20952 1
s 19
s 20885
= 20955 1
s 20
s 20883
= 20958 1
+ 17 9
+ 127 19451
= 20961 128
refl 20960
law 20963
subst 20962 9 19438 19459 20964
= 1 20961
addS 17 8
law 20967
subst 20966 20960 20957 20968 20964
subst 20959 20960 20930 20965 20969
= 20955 208
refl 20954
law 20972
subst 20971 19 20 2024 20973
subst 20956 20957 20930 20970 20974
addS 18 1
law 20976
subst 20953 20954 20930 20975 20977
intro 20978
gen 20979
mp 20933 20951 20980
gen 20981
gen 20982
mp 24 20928 20983
intro 20984
= 19438 16638
imp 14 20986
all 20987
= 16675 2
ind 14
= 1 10003
refl 2
law 20992
subst 20991 2 1 8054 20993
subst 19117 1 2 20994 16679
mp 20989 20990 20995
s 13
= 1 16641
spec 11 1 2024
spec 10 5 20999
subst 20998 16638 20997 21000 16691
= 19451 208
refl 9
law 21003
subst 21002 8 13 2024 21004
subst 19452 20997 16638 21001 21005
subst 19684 9 16638 21006 19456
intro 21007
gen 21008
mp 20988 20996 21009
gen 21010
mp 16 20985 21011
intro 21012
+ 6 208
s 19438
= 21014 21015
imp 10 21016
all 21017
+ 208 0
= 21019 16676
ind 10
+ 6 0
= 21022 1
subst 19625 1 16675 20944 19647
add0 208
law 21025
subst 21023 208 16676 21024 21026
mp 21020 21021 21027
+ 183 6
= 21029 1
s 7
s 16644
= 21032 1
s 9
s 19451
= 21035 208
refl 21034
law 21037
subst 21036 9 19438 19459 21038
= 21032 208
refl 21031
law 21041
subst 21040 7 9 2024 21042
subst 21033 21034 21015 21039 21043
addS 6 1
law 21045
subst 21030 21031 21015 21044 21046
intro 21047
gen 21048
mp 21018 21028 21049
gen 21050
mp 12 21013 21051
intro 21052
+ 0 208
= 21054 208
imp 3 21055
all 21056
+ 0 0
= 21058 0
ind 3
add0 0
law 21061
mp 21059 21060 21062
+ 0 6
= 21064 1
s 2
s 10003
= 21067 208
refl 21066
law 21069
subst 21068 2 1 2024 21070
addS 0 1
law 21072
subst 21065 21066 208 21071 21073
intro 21074
gen 21075
mp 21057 21063 21076
mp 4 21053 21077"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False))) → (((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n2) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))) → ((∃ n3 : Nat, ((n0 + n3) = n2)) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n2) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n0 * n4) = n3))))))))))) :=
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
