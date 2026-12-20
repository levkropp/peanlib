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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
= 12 5
imp 32 7
all 33
imp 34 7
imp 35 18
imp 17 36
all 37
imp 38 7
imp 31 39
imp 39 31
imp 41 7
imp 40 42
imp 43 7
imp 26 44
all 45
all 46"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 59 102
imp 133 89
all 134
imp 135 89
= 59 17
imp 137 89
all 138
imp 139 89
= 1 51
imp 140 141
imp 136 142
all 143
imp 144 89
= 70 5
imp 146 89
all 147
imp 148 89
imp 145 149
imp 149 145
hyp
= 5 51
= 51 5
s 51
+ 155 1
= 156 17
imp 157 89
all 158
imp 159 89
= 156 5
imp 161 89
all 162
imp 163 89
= 51 1
imp 165 89
imp 164 166
spec 131 51 152
spec 167 5 168
imp 141 89
= 1 17
imp 170 171
imp 136 172
all 173
imp 174 89
imp 160 175
mp 160 152 152
intro 177
intro 178
mp 176 152 179
intro 180
dne 181
mp 160 169 182
refl 5
law 184
subst 171 5 51 152 185
mp 154 183 186
intro 187
= 70 17
imp 189 89
all 190
imp 191 89
spec 143 5 152
spec 92 5 152
mp 192 193 194
mp 149 195 152
mp 153 188 196
intro 197
mp 149 198 152
intro 199
intro 200
mp 151 152 201
* 102 1
= 203 17
imp 204 89
all 205
imp 206 89
v n4
= 59 208
imp 209 89
all 210
imp 211 89
= 1 102
imp 170 213
imp 212 214
= 156 102
imp 216 89
all 217
imp 218 89
all 215
imp 220 89
imp 219 221
mp 220 152 152
intro 223
intro 224
mp 222 152 225
intro 226
dne 227
spec 215 1 228
mp 136 229 152
mp 170 230 152
subst 136 1 17 231 152
mp 207 152 232
intro 233
dne 234
intro 235
intro 236
gen 237
mp 144 152 238
intro 239
dne 240
intro 241
mp 150 202 242
intro 243
intro 244
gen 245
gen 246
intro 247
= 124 17
imp 249 89
all 250
imp 251 89
spec 121 5 152
= 8 17
imp 254 89
all 255
imp 256 89
s 102
+ 258 1
= 259 17
imp 260 89
all 261
imp 262 89
= 259 5
imp 264 89
all 265
imp 266 89
imp 98 267
imp 263 268
s 208
+ 270 1
= 271 17
imp 272 89
all 273
imp 274 89
= 271 5
imp 276 89
all 277
imp 278 89
imp 98 279
imp 275 280
all 281
spec 115 6 152
spec 282 1 283
spec 269 5 284
mp 128 285 152
= 1 5
spec 100 1 152
spec 99 5 288
subst 171 5 1 152 185
mp 287 289 290
mp 257 286 291
mp 252 253 292
intro 293
intro 294
gen 295
gen 296
mp 132 248 297
intro 298
s 1
= 300 0
nz 1
law 302
+ 5 300
+ 5 0
= 304 305
+ 1 6
+ 1 0
= 307 308
= 6 0
imp 309 310
+ 1 123
= 312 13
= 123 5
imp 313 314
all 315
spec 46 300 152
spec 316 0 317
spec 311 5 318
+ 17 6
= 320 1
+ 123 5
= 322 1
+ 17 0
= 1 324
add0 5
law 326
refl 305
law 328
subst 325 305 5 327 329
subst 323 5 305 330 152
+ 51 13
= 1 322
+ 51 5
+ 334 1
+ 51 17
+ 336 5
= 337 1
+ 51 8
+ 51 18
+ 51 1
= 340 341
= 25 42
spec 15 5 152
spec 343 1 344
refl 339
law 346
subst 342 8 13 345 347
+ 336 1
+ 51 25
= 349 350
= 335 339
all 352
spec 23 51 152
spec 353 5 354
spec 351 1 355
subst 338 339 332 348 356
= 322 13
= 123 1
+ 5 51
spec 343 51 344
+ 17 51
= 1 362
= 362 1
s 305
s 324
= 366 300
refl 365
law 368
subst 367 305 5 327 369
addS 5 0
law 371
subst 364 365 6 370 372
refl 360
law 374
subst 363 360 6 373 375
subst 359 360 334 361 376
refl 7
law 378
subst 358 6 334 377 379
subst 323 335 332 357 380
subst 333 7 332 381 379
+ 5 341
+ 17 334
= 384 1
+ 17 341
= 386 350
+ 102 8
+ 5 103
= 388 389
all 390
spec 34 5 152
spec 391 51 392
spec 387 1 393
subst 385 339 332 348 394
= 320 25
= 6 1
+ 1 51
spec 15 1 152
spec 14 51 399
= 1 360
= 360 1
s 308
= 365 300
add0 1
law 405
refl 403
law 407
subst 404 308 1 406 408
addS 1 0
law 410
subst 402 403 300 409 411
refl 398
law 413
subst 401 398 300 412 414
subst 397 398 341 400 415
refl 304
law 417
subst 396 300 341 416 418
subst 321 383 332 395 419
subst 321 332 7 382 420
subst 321 7 305 331 421
mp 306 319 422
mp 301 303 423
mp 89 152 424
intro 425
gen 426
mp 119 152 427
intro 428
dne 429
intro 430
gen 431
mp 122 299 432
intro 433
+ 208 1
= 435 17
imp 436 89
all 437
imp 438 89
v n5
+ 440 1
= 441 102
imp 442 89
all 443
imp 444 89
+ 208 8
= 446 17
spec 443 8 152
+ 440 18
= 449 1
+ 208 5
= 1 451
refl 103
law 453
subst 452 103 17 152 454
refl 17
law 456
subst 213 17 103 455 457
= 449 13
= 1 208
+ 440 17
= 1 461
refl 451
law 463
subst 462 451 102 152 464
refl 102
law 466
subst 460 102 451 465 467
+ 5 208
+ 1 469
+ 451 1
+ 461 5
= 1 472
= 472 1
+ 469 1
+ 17 440
+ 476 5
= 477 1
+ 1 208
+ 5 479
spec 391 1 392
spec 32 208 481
+ 5 435
+ 440 5
+ 17 484
= 485 25
+ 1 440
= 441 487
spec 15 208 152
spec 488 1 489
refl 483
law 491
subst 486 435 479 490 492
+ 476 1
+ 17 441
= 494 495
+ 102 5
+ 497 1
= 498 388
all 499
spec 23 5 152
spec 500 208 501
spec 496 1 502
subst 478 483 480 493 503
subst 478 480 470 482 504
= 472 13
spec 488 5 489
refl 471
law 508
subst 506 451 469 507 509
subst 474 475 470 505 510
subst 473 471 470 511 509
+ 208 13
+ 5 17
+ 440 514
= 515 1
+ 1 451
+ 5 461
= 518 8
refl 517
law 520
subst 519 451 469 507 521
+ 440 8
+ 5 441
= 523 524
v n6
+ 526 8
+ 526 1
+ 5 528
= 527 529
all 530
spec 34 208 152
spec 531 1 532
spec 525 5 533
subst 516 517 470 522 534
= 449 441
refl 446
law 537
subst 536 8 13 345 538
subst 450 513 470 535 539
subst 450 470 471 512 540
subst 459 451 102 468 541
subst 450 103 17 458 542
mp 447 448 543
intro 544
mp 445 152 545
intro 546
gen 547
mp 106 152 548
intro 549
dne 550
mp 439 152 551
intro 552
gen 553
mp 106 152 554
intro 555
dne 556
intro 557
intro 558
gen 559
gen 560
gen 561
mp 116 434 562
intro 563
= 305 1
spec 96 0 152
= 324 1
subst 567 5 1 152 327
mp 565 566 568
intro 569
intro 570
gen 571
gen 572
mp 101 564 573
intro 574
spec 90 51 152
spec 53 1 152
mp 53 576 577
intro 578
gen 579
mp 93 575 580
intro 581
* 69 300
* 5 300
* 17 584
= 583 585
imp 84 586
all 587
* 59 0
* 1 0
* 5 590
= 589 591
ind 84
* 69 0
= 594 1
= 0 1
* 5 0
* 17 0
= 598 70
= 1 597
mul0 1
law 601
refl 590
law 603
subst 600 590 0 602 604
refl 597
law 606
subst 599 0 590 605 607
= 1 598
mul0 5
law 610
subst 609 597 0 611 607
subst 596 597 591 608 612
mul0 59
law 614
subst 595 0 591 613 615
mp 592 593 616
* 102 17
* 618 6
= 619 1
+ 82 69
* 618 5
+ 622 618
= 623 1
+ 83 69
* 102 69
+ 626 618
= 627 1
+ 59 5
* 17 629
+ 69 17
* 102 631
= 632 203
* 17 6
= 1 634
mulS 5 1
law 636
refl 584
law 638
subst 635 584 629 637 639
refl 630
law 641
subst 633 629 584 640 642
= 1 632
+ 69 1
* 102 645
+ 626 203
= 646 647
* 208 8
* 208 5
* 208 1
+ 650 651
= 649 652
all 653
spec 74 17 152
spec 654 59 655
spec 648 5 656
subst 644 630 625 657 642
subst 628 630 585 643 658
+ 1 618
= 623 660
refl 621
law 662
subst 661 82 83 152 663
subst 624 625 585 659 664
mulS 69 1
law 666
subst 620 621 585 665 667
intro 668
gen 669
mp 588 617 670
gen 671
gen 672
mp 87 582 673
intro 674
+ 102 17
* 676 5
= 677 1
* 1 18
* 5 676
= 680 1
* 1 17
+ 682 64
* 5 102
* 5 17
+ 684 685
= 686 1
+ 70 64
* 102 5
+ 689 685
+ 689 1
= 690 691
spec 66 1 152
spec 65 5 693
refl 688
law 695
subst 692 64 59 694 696
+ 1 685
= 686 698
spec 65 17 693
refl 683
law 701
subst 699 682 70 700 702
subst 687 688 77 697 703
* 5 103
+ 684 59
= 705 706
spec 74 1 152
spec 73 17 708
spec 707 5 709
subst 681 683 77 704 710
* 676 1
* 1 676
= 712 713
spec 66 18 152
spec 714 1 715
subst 678 679 77 711 716
gen 717
gen 718
gen 719
mp 81 675 720
intro 721
* 17 304
* 17 300
+ 69 724
= 723 725
imp 72 726
all 727
* 5 308
+ 59 597
= 729 730
ind 72
* 17 305
= 733 1
= 69 1
+ 59 0
+ 69 0
= 737 645
refl 736
law 739
subst 738 0 597 612 740
= 1 737
add0 59
law 743
subst 742 736 59 744 740
subst 735 736 730 741 745
= 733 70
refl 729
law 748
subst 747 308 1 406 749
subst 734 59 730 746 750
mp 731 732 751
* 102 320
= 753 1
* 17 9
s 18
* 102 756
= 757 1
+ 68 17
* 102 18
+ 760 102
= 761 1
+ 71 17
+ 618 689
+ 764 102
= 765 1
+ 70 17
+ 69 767
+ 689 102
+ 618 769
+ 618 1
= 770 771
* 102 6
= 1 773
mulS 17 1
law 775
refl 724
law 777
subst 774 724 767 776 778
refl 768
law 780
subst 772 767 724 779 781
+ 764 1
+ 618 691
= 783 784
* 208 102
+ 786 5
+ 787 1
+ 786 8
= 788 789
all 790
spec 23 69 152
spec 791 70 792
spec 785 17 793
subst 766 768 725 782 794
+ 1 102
= 761 796
refl 759
law 798
subst 797 68 71 152 799
subst 762 763 725 795 800
mulS 17 8
law 802
subst 758 759 725 801 803
= 753 203
addS 5 1
law 806
refl 723
law 808
subst 805 304 9 807 809
subst 754 755 725 804 810
intro 811
gen 812
mp 728 752 813
gen 814
gen 815
mp 75 722 816
intro 817
* 300 5
= 584 819
imp 65 820
all 821
= 590 48
ind 65
= 597 1
* 0 5
= 1 826
spec 49 1 152
refl 48
law 829
subst 827 48 0 828 830
subst 825 0 48 831 602
mp 823 824 832
= 634 1
= 631 1
+ 64 5
* 6 17
= 1 837
spec 62 1 152
spec 61 5 839
refl 819
law 841
subst 838 819 836 840 842
= 631 42
refl 629
law 845
subst 844 59 64 152 846
subst 835 836 819 843 847
subst 834 629 819 848 637
intro 849
gen 850
mp 822 833 851
gen 852
mp 67 818 853
intro 854
* 6 300
+ 584 300
= 856 857
imp 61 858
all 859
* 300 0
+ 590 0
= 861 862
ind 61
* 6 0
= 865 1
+ 597 0
= 1 867
add0 590
law 869
refl 862
law 871
subst 868 862 590 870 872
subst 596 590 862 873 605
mul0 300
law 875
subst 866 0 862 874 876
mp 863 864 877
* 123 6
= 879 1
+ 58 6
* 123 5
+ 882 123
= 883 1
+ 60 6
+ 69 5
+ 886 123
= 887 1
+ 60 5
s 889
+ 886 17
s 891
= 892 1
+ 629 1
s 894
+ 631 5
s 896
= 897 1
+ 629 300
+ 631 6
= 900 307
refl 899
law 902
subst 901 629 584 640 903
= 1 900
addS 629 1
law 906
subst 905 899 895 907 903
subst 898 899 857 904 908
= 892 300
+ 886 1
+ 645 5
= 911 912
+ 618 5
+ 914 1
+ 771 5
= 915 916
all 917
spec 29 59 152
spec 918 1 919
spec 913 5 920
refl 890
law 922
subst 910 889 894 921 923
subst 893 895 857 909 924
addS 60 5
law 926
subst 888 890 857 925 927
= 883 312
refl 881
law 930
subst 929 58 60 152 931
subst 884 885 857 928 932
mulS 6 1
law 934
subst 880 881 857 933 935
intro 936
gen 937
mp 860 878 938
gen 939
mp 63 855 940
intro 941
* 51 300
= 943 300
imp 56 944
all 945
* 51 0
= 947 0
ind 56
mul0 51
law 950
mp 948 949 951
* 51 6
= 953 1
+ 55 51
* 51 5
+ 956 51
= 957 1
+ 55 0
s 959
+ 956 0
s 961
= 962 1
s 55
s 956
= 965 300
refl 964
law 967
subst 966 55 1 152 968
= 962 300
add0 55
law 971
refl 960
law 973
subst 970 959 55 972 974
subst 963 964 300 969 975
addS 55 0
law 977
subst 958 960 300 976 978
mulS 51 1
law 980
subst 954 955 300 979 981
intro 982
gen 983
mp 946 952 984
mp 57 942 985
intro 986
* 5 51
= 988 1
+ 590 1
+ 597 5
= 991 1
spec 3 1 152
= 991 13
refl 990
law 995
subst 994 590 0 602 996
subst 992 2 1 993 997
mulS 1 0
law 999
subst 989 990 1 998 1000
gen 1001
mp 54 987 1002
intro 1003
* 0 300
= 1005 0
imp 49 1006
all 1007
* 0 0
= 1009 0
ind 49
mul0 0
law 1012
mp 1010 1011 1013
* 0 6
= 1015 1
+ 48 0
+ 826 0
= 1018 1
add0 48
law 1020
subst 1019 48 0 152 1021
mulS 0 1
law 1023
subst 1016 1017 0 1022 1024
intro 1025
gen 1026
mp 1008 1014 1027
mp 50 1004 1028
intro 1029
= 103 25
= 102 17
imp 1031 1032
= 435 8
= 208 5
imp 1034 1035
all 1036
spec 40 17 152
spec 1037 5 1038
spec 1033 1 1039
= 497 1
+ 5 102
= 1042 1
spec 14 5 399
subst 1043 13 8 1044 152
= 103 796
spec 15 17 152
spec 1046 1 1047
subst 1041 42 8 1045 1048
mp 36 1040 1049
intro 1050
gen 1051
gen 1052
gen 1053
mp 47 1030 1054
intro 1055
+ 17 300
= 1057 304
imp 1058 37
imp 38 1059
all 1060
= 305 308
imp 1062 94
ind 38
= 17 1
subst 567 308 1 406 152
subst 1065 305 1 1066 330
intro 1067
mp 1063 1064 1068
s 25
= 1070 9
inj 25 8
law 1072
s 497
= 1074 1
+ 102 6
= 1076 1
subst 1077 304 9 807 152
= 1 1076
addS 17 1
law 1080
refl 1057
law 1082
subst 1079 1057 1070 1081 1083
subst 1075 1057 9 1078 1084
mp 1071 1073 1085
mp 36 152 1086
intro 1087
intro 1088
gen 1089
mp 1061 1069 1090
gen 1091
gen 1092
mp 41 1056 1093
intro 1094
+ 102 18
= 1096 1
+ 676 5
= 1098 1
+ 514 1
+ 17 102
+ 1101 1
+ 17 103
= 1102 1103
spec 500 17 501
spec 1104 1 1105
= 1098 13
spec 1046 5 1047
refl 19
law 1109
subst 1107 18 514 1108 1110
subst 1099 1100 31 1106 1111
= 1 1098
+ 676 1
+ 102 25
= 1114 1115
= 471 446
all 1117
spec 23 17 152
spec 1118 5 1119
spec 1116 1 1120
subst 1113 19 20 1121 1110
subst 1097 19 31 1112 1122
gen 1123
gen 1124
gen 1125
mp 35 1095 1126
intro 1127
+ 17 13
+ 497 17
= 1 1130
spec 1118 1 1119
spec 499 5 1132
refl 26
law 1134
subst 1131 26 1129 1133 1135
= 1096 103
refl 20
law 1138
subst 1137 8 13 345 1139
subst 1097 1129 26 1136 1140
subst 1099 20 26 1141 1121
gen 1142
gen 1143
gen 1144
mp 30 1128 1145
intro 1146
+ 18 300
+ 17 304
= 1148 1149
imp 21 1150
all 1151
+ 8 0
+ 5 308
= 1153 1154
ind 21
+ 18 0
= 1157 1
= 18 25
= 1 305
refl 308
law 1161
subst 1160 308 1 406 1162
refl 8
law 1164
subst 1159 1 308 1163 1165
add0 8
law 1167
subst 1158 8 1154 1166 1168
mp 1155 1156 1169
+ 676 6
= 1171 1
s 19
s 1098
= 1174 1
s 20
s 1096
= 1177 1
+ 17 9
+ 102 756
= 1180 103
= 1 320
subst 1182 304 9 807 418
refl 1179
law 1184
subst 1181 9 304 1183 1185
= 1 1180
addS 17 8
law 1188
subst 1187 1179 1176 1189 1185
subst 1178 1179 1149 1186 1190
= 1174 300
refl 1173
law 1193
subst 1192 19 20 152 1194
subst 1175 1176 1149 1191 1195
addS 18 1
law 1197
subst 1172 1173 1149 1196 1198
intro 1199
gen 1200
mp 1152 1170 1201
gen 1202
gen 1203
mp 24 1147 1204
intro 1205
+ 300 5
= 304 1207
imp 14 1208
all 1209
= 308 2
ind 14
+ 0 5
= 1 1213
refl 2
law 1215
subst 1214 2 1 993 1216
subst 565 1 2 1217 406
mp 1211 1212 1218
= 756 1
s 13
+ 6 17
= 1 1222
spec 11 1 152
spec 10 5 1224
refl 1207
law 1226
subst 1223 1207 1221 1225 1227
= 756 300
refl 9
law 1230
subst 1229 8 13 152 1231
subst 1220 1221 1207 1228 1232
subst 321 9 1207 1233 807
intro 1234
gen 1235
mp 1210 1219 1236
gen 1237
mp 16 1206 1238
intro 1239
+ 6 300
s 304
= 1241 1242
imp 10 1243
all 1244
+ 300 0
= 1246 403
ind 10
+ 6 0
= 1249 1
= 6 300
refl 300
law 1252
subst 1251 1 308 1163 1253
add0 300
law 1255
subst 1250 300 403 1254 1256
mp 1247 1248 1257
+ 123 6
= 1259 1
s 7
s 322
= 1262 1
s 9
s 756
= 1265 300
refl 1264
law 1267
subst 1266 9 304 1183 1268
= 1262 300
refl 1261
law 1271
subst 1270 7 9 152 1272
subst 1263 1264 1242 1269 1273
addS 6 1
law 1275
subst 1260 1261 1242 1274 1276
intro 1277
gen 1278
mp 1245 1258 1279
gen 1280
mp 12 1240 1281
intro 1282
+ 0 300
= 1284 300
imp 3 1285
all 1286
+ 0 0
= 1288 0
ind 3
add0 0
law 1291
mp 1289 1290 1292
+ 0 6
= 1294 1
s 2
s 1213
= 1297 300
refl 1296
law 1299
subst 1298 2 1 152 1300
addS 0 1
law 1302
subst 1295 1296 300 1301 1303
intro 1304
gen 1305
mp 1287 1293 1306
mp 4 1283 1307"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → False)) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → False) → (∃ n2 : Nat, ((n0 * n2) = n1))))))) :=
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
