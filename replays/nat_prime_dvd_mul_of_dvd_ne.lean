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
  peanis_table% "v n2
v n1
= 0 1
bot
imp 2 3
z
s 5
s 6
v n0
+ 7 8
v n3
= 9 10
imp 11 3
all 12
imp 13 3
* 1 8
v n4
= 15 16
imp 17 3
all 18
imp 19 3
= 8 6
imp 21 3
= 8 10
imp 22 23
imp 20 24
all 25
imp 26 3
imp 14 27
imp 28 3
= 9 0
imp 30 3
all 31
imp 32 3
= 15 10
imp 34 3
all 35
imp 36 3
= 8 0
imp 22 38
imp 37 39
all 40
imp 41 3
imp 33 42
imp 43 3
* 10 8
= 45 1
imp 46 3
all 47
imp 48 3
* 0 8
= 50 1
imp 51 3
all 52
imp 53 3
* 10 0
* 55 8
= 56 1
imp 57 3
all 58
imp 59 3
imp 54 60
imp 49 61
imp 44 62
imp 29 63
imp 4 64
all 65
all 66
all 67"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
imp 245 207
all 246
= 7 17
imp 248 89
all 249
imp 250 89
imp 210 251
all 252
all 253
s 137
+ 255 1
v n5
s 257
= 256 258
imp 259 89
all 260
imp 261 89
* 255 5
+ 263 122
= 264 257
* 255 1
+ 266 17
= 267 257
imp 268 214
imp 265 269
imp 262 270
all 271
all 272
all 273
all 274
all 275
all 276
s 122
+ 278 1
= 279 257
imp 280 89
all 281
imp 282 89
* 137 122
+ 284 17
= 285 257
imp 286 89
imp 283 287
imp 288 89
= 7 257
imp 290 89
all 291
imp 292 89
* 137 5
+ 294 1
= 295 257
imp 296 89
imp 293 297
imp 298 89
= 122 5
= 17 1
imp 301 89
imp 300 302
imp 303 89
imp 299 304
imp 289 305
all 306
all 307
all 308
all 309
all 310
all 311
= 17 0
= 5 0
imp 313 314
= 241 122
imp 316 89
all 317
imp 318 89
= 7 137
imp 320 89
all 321
imp 322 89
* 122 17
+ 324 1
= 325 137
imp 326 89
imp 323 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 319 332
imp 333 89
imp 315 334
imp 335 89
imp 313 201
+ 158 1
= 338 137
imp 339 89
imp 323 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 319 345
imp 346 89
imp 337 347
imp 348 89
imp 349 114
imp 336 350
all 351
all 352
all 353
all 354
= 7 122
imp 356 89
all 357
imp 358 89
+ 69 1
= 360 122
imp 361 89
imp 359 362
imp 363 89
imp 364 336
all 365
all 366
all 367
all 368
* 122 1
= 370 17
imp 371 89
all 372
imp 373 89
= 338 17
imp 375 89
imp 323 376
imp 377 89
imp 378 89
all 379
imp 380 89
imp 319 381
imp 382 89
imp 337 383
imp 384 89
= 70 5
imp 385 386
imp 374 387
all 388
all 389
all 390
= 370 69
imp 392 89
all 393
imp 394 89
imp 374 395
all 396
all 397
all 398
imp 226 89
all 400
imp 401 89
imp 402 201
all 403
= 59 17
imp 405 89
all 406
imp 407 89
imp 408 408
imp 102 409
all 410
imp 411 89
imp 92 412
imp 413 89
imp 414 89
imp 102 415
imp 416 89
all 417
= 241 6
imp 419 89
all 420
imp 421 89
all 422
= 7 278
imp 424 89
all 425
imp 426 89
* 278 1
+ 428 5
= 429 17
imp 430 89
all 431
imp 432 89
imp 433 89
imp 427 434
imp 435 89
imp 436 89
all 437
imp 438 89
all 439
all 440
imp 364 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 245 447
all 448
all 449
= 1 122
imp 313 451
+ 370 5
= 453 137
imp 454 89
all 455
imp 456 89
imp 457 89
imp 359 458
imp 459 89
imp 319 460
imp 461 89
imp 452 462
imp 463 89
imp 364 464
all 465
all 466
all 467
all 468
= 1 17
imp 314 470
= 241 17
imp 472 89
all 473
imp 474 89
+ 70 5
= 476 122
imp 477 89
all 478
imp 479 89
imp 480 89
imp 251 481
imp 482 89
imp 475 483
imp 484 89
imp 471 485
imp 486 89
imp 487 89
all 488
imp 489 89
all 490
all 491
imp 183 118
all 493
all 494
= 59 122
imp 496 89
all 497
imp 498 89
= 59 137
imp 500 89
all 501
imp 502 89
imp 499 408
imp 503 504
all 505
imp 506 89
imp 408 507
imp 508 89
imp 509 89
imp 499 510
imp 511 89
imp 503 408
imp 499 513
all 514
imp 515 89
imp 499 516
imp 517 89
imp 518 89
imp 408 519
imp 520 89
imp 512 521
all 522
all 523
all 524
= 370 18
imp 526 89
all 527
imp 528 89
= 370 5
imp 530 89
all 531
imp 532 89
imp 529 533
imp 374 534
all 535
all 536
all 537
imp 529 374
imp 533 539
all 540
all 541
all 542
+ 17 158
+ 0 370
= 544 545
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 386 89
all 553
imp 554 89
imp 552 555
all 556
all 557
* 257 5
+ 137 559
* 257 1
+ 122 561
= 560 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
+ 122 559
+ 17 561
= 570 571
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 560 571
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 578 585
imp 569 586
all 587
all 588
all 589
all 590
+ 122 294
* 137 1
+ 17 593
= 592 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
+ 17 294
+ 122 593
= 602 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 601 610
all 611
all 612
all 613
= 593 122
imp 615 89
all 616
imp 617 89
imp 601 578
imp 618 619
all 620
all 621
all 622
all 623
imp 555 552
all 625
all 626
= 59 257
imp 628 89
all 629
imp 630 89
imp 631 408
imp 503 632
all 633
imp 634 89
imp 503 635
imp 636 89
imp 637 89
imp 499 638
imp 639 89
imp 499 632
all 641
imp 642 89
imp 503 643
imp 644 89
imp 645 89
imp 408 646
imp 647 89
imp 640 648
imp 569 649
all 650
all 651
all 652
all 653
imp 314 201
imp 475 444
imp 656 89
imp 655 657
imp 658 89
imp 659 89
all 660
imp 661 89
all 662
all 663
imp 464 364
imp 336 665
imp 319 666
all 667
all 668
all 669
all 670
imp 464 361
imp 336 672
all 673
all 674
all 675
all 676
+ 137 370
= 544 678
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 487 685
all 686
all 687
all 688
= 122 0
= 5 17
imp 690 691
= 241 137
imp 693 89
all 694
imp 695 89
= 179 137
imp 697 89
all 698
imp 699 89
+ 593 17
= 701 122
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
imp 696 708
imp 709 89
imp 692 710
imp 711 89
imp 631 513
all 713
imp 714 89
imp 499 715
imp 716 89
imp 717 89
imp 503 718
imp 719 89
imp 648 720
imp 712 721
all 722
all 723
all 724
all 725
= 25 122
imp 727 89
all 728
imp 729 89
imp 512 89
all 731
imp 732 89
imp 730 733
all 734
all 735
all 736
all 733
all 738
imp 555 533
imp 374 740
all 741
all 742
all 743
* 324 1
= 745 158
imp 746 89
all 747
imp 748 89
imp 555 749
all 750
all 751
all 752
imp 313 89
imp 749 555
imp 754 755
all 756
all 757
all 758
= 370 257
imp 760 89
all 761
imp 762 89
= 370 137
imp 764 89
all 765
imp 766 89
v n6
= 59 768
imp 769 89
all 770
imp 771 89
imp 631 503
imp 772 773
all 774
imp 775 89
imp 767 776
imp 777 89
imp 778 89
imp 763 779
imp 780 89
* 17 257
= 59 782
imp 783 89
all 784
imp 785 89
* 17 137
= 59 787
imp 788 89
all 789
imp 790 89
* 17 122
= 59 792
imp 793 89
all 794
imp 795 89
imp 791 796
imp 786 797
imp 781 798
all 799
all 800
all 801
all 802
all 803
= 0 0
imp 805 201
= 241 0
imp 807 89
all 808
imp 809 89
= 7 0
imp 811 89
all 812
imp 813 89
* 0 5
+ 815 1
= 816 17
imp 817 89
imp 814 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 810 823
imp 824 89
imp 806 825
imp 826 89
imp 827 201
all 828
all 829
= 70 137
imp 831 89
all 832
imp 833 89
= 70 122
imp 835 89
all 836
imp 837 89
imp 503 499
imp 631 839
all 840
imp 841 89
imp 838 842
imp 843 89
imp 844 89
imp 834 845
imp 846 89
= 360 284
imp 848 89
imp 359 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 475 854
imp 855 89
imp 655 856
imp 857 89
= 593 5
imp 859 89
all 860
imp 861 89
= 561 5
imp 863 89
all 864
imp 865 89
imp 862 555
imp 866 867
all 868
imp 869 89
imp 533 870
imp 871 89
imp 872 89
imp 862 873
imp 874 89
imp 858 875
imp 847 876
all 877
all 878
all 879
all 880
imp 114 555
all 882
all 883
= 1 51
imp 408 885
imp 499 886
all 887
= 55 17
imp 889 89
all 890
imp 891 89
= 59 51
imp 893 89
all 894
imp 895 89
imp 408 896
imp 499 897
all 898
imp 899 89
imp 97 900
imp 901 89
imp 902 89
imp 892 903
imp 904 89
imp 888 905
all 906
all 907
= 70 69
imp 909 89
all 910
imp 911 89
= 59 69
imp 913 89
all 914
imp 915 89
= 745 5
imp 917 89
all 918
imp 919 89
imp 555 920
imp 533 921
all 922
imp 923 89
imp 916 924
imp 925 89
imp 926 89
imp 912 927
imp 928 89
imp 888 929
all 930
all 931
s 51
+ 933 1
= 934 17
imp 935 89
all 936
imp 937 89
imp 885 89
imp 939 470
imp 499 940
all 941
imp 942 89
imp 938 943
imp 944 89
= 934 5
imp 946 89
all 947
imp 948 89
= 1 5
imp 939 950
imp 408 951
all 952
imp 953 89
imp 949 954
imp 955 89
imp 888 197
imp 197 888
imp 958 89
imp 957 959
imp 960 89
imp 956 961
imp 945 962
all 963
all 964
* 284 1
= 966 5
imp 967 89
all 968
imp 969 89
imp 533 970
imp 862 971
= 70 324
imp 973 89
all 974
imp 975 89
all 972
imp 977 89
imp 976 978
= 370 324
imp 980 89
all 981
imp 982 89
imp 979 89
imp 984 89
imp 983 985
imp 499 885
imp 503 987
all 988
imp 631 886
all 990
= 593 294
imp 992 89
all 993
imp 994 89
= 59 294
imp 996 89
all 997
imp 998 89
* 257 17
* 1000 1
= 1001 5
imp 1002 89
all 1003
imp 1004 89
imp 555 1005
imp 866 1006
all 1007
imp 1008 89
imp 999 1009
imp 1010 89
imp 1011 89
imp 995 1012
imp 1013 89
imp 991 1014
hyp
spec 931 17 1016
spec 1015 5 1017
imp 37 89
imp 989 1019
imp 1019 989
imp 1021 89
imp 1020 1022
= 934 122
imp 1024 89
all 1025
imp 1026 89
imp 939 451
imp 503 1028
all 1029
imp 1030 89
imp 1027 1031
imp 1032 89
= 934 137
imp 1034 89
all 1035
imp 1036 89
= 1 137
imp 939 1038
imp 631 1039
all 1040
imp 1041 89
imp 1037 1042
imp 1043 89
= 122 1
imp 1045 89
imp 991 1046
imp 1046 991
imp 1048 89
imp 1047 1049
imp 1050 89
imp 956 1051
imp 1044 1052
spec 964 17 1016
spec 1053 5 1054
mp 1033 1055 1016
mp 945 1056 1016
mp 1021 1016 1016
intro 1058
intro 1059
mp 1023 1057 1060
intro 1061
dne 1062
mp 1019 1063 1016
mp 989 1018 1064
mp 984 1016 1016
intro 1066
intro 1067
mp 986 1065 1068
intro 1069
dne 1070
mp 977 1016 1016
intro 1072
intro 1073
mp 979 1071 1074
intro 1075
dne 1076
spec 972 1 1077
mp 533 1078 1016
mp 555 1079 1016
intro 1080
intro 1081
intro 1082
intro 1083
intro 1084
gen 1085
gen 1086
gen 1087
intro 1088
= 5 51
= 51 5
= 51 1
imp 1092 89
imp 949 1093
spec 199 51 1016
spec 1094 5 1095
mp 938 1016 1016
intro 1097
intro 1098
mp 944 1016 1099
intro 1100
dne 1101
mp 938 1096 1102
refl 5
law 1104
subst 470 5 51 1016 1105
mp 1091 1103 1106
intro 1107
= 70 17
imp 1109 89
all 1110
imp 1111 89
spec 887 5 1016
spec 92 5 1016
mp 1112 1113 1114
mp 555 1115 1016
mp 1090 1108 1116
intro 1117
subst 533 5 1 1016 1114
mp 555 1118 1119
intro 1120
intro 1121
mp 957 1016 1122
= 17 51
imp 1124 89
mp 942 1016 1016
intro 1126
intro 1127
mp 944 1016 1128
intro 1129
dne 1130
spec 941 17 1131
mp 374 1132 1016
= 51 17
spec 1094 17 1095
mp 1027 1016 1016
intro 1136
intro 1137
mp 1032 1016 1138
intro 1139
dne 1140
mp 1027 1135 1141
refl 17
law 1143
subst 451 17 51 1016 1144
mp 1134 1142 1145
intro 1146
mp 1125 1133 1147
mp 37 1016 1148
intro 1149
mp 1030 1016 1016
intro 1151
intro 1152
mp 1032 1016 1153
intro 1154
dne 1155
spec 1029 1 1156
mp 499 1157 1016
mp 939 1158 1016
subst 499 1 17 1159 1016
mp 374 1150 1160
intro 1161
dne 1162
intro 1163
intro 1164
gen 1165
intro 1166
mp 958 1123 1167
intro 1168
intro 1169
intro 1170
gen 1171
gen 1172
mp 965 1089 1173
intro 1174
= 51 0
imp 1176 99
= 241 51
imp 1178 89
all 1179
imp 1180 89
= 7 51
imp 1182 89
all 1183
imp 1184 89
* 51 69
+ 1186 1
= 1187 69
imp 1188 89
imp 1185 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1181 1194
imp 1195 89
imp 1177 1196
imp 1197 89
= 55 122
imp 1199 89
all 1200
imp 1201 89
imp 499 896
imp 503 1203
all 1204
imp 1205 89
imp 892 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1176 201
* 51 5
+ 1213 1
= 1214 324
imp 1215 89
imp 1185 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1181 1221
imp 1222 89
imp 1212 1223
imp 1224 89
imp 533 555
imp 862 1226
all 1227
imp 1228 89
imp 555 1229
imp 1230 89
imp 1231 89
imp 533 1232
imp 1233 89
imp 1225 1234
imp 1211 1235
= 70 257
imp 1237 89
all 1238
imp 1239 89
imp 772 839
all 1241
imp 1242 89
imp 838 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
* 257 122
= 360 1249
imp 1250 89
imp 359 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 475 1256
imp 1257 89
imp 655 1258
imp 1259 89
* 768 1
= 1261 5
imp 1262 89
all 1263
imp 1264 89
imp 1265 867
all 1266
imp 1267 89
imp 533 1268
imp 1269 89
imp 1270 89
imp 866 1271
imp 1272 89
imp 1260 1273
imp 1248 1274
all 1275
all 1276
spec 880 5 1016
spec 1277 1 1278
spec 878 51 1279
spec 1236 59 1280
imp 503 886
all 1282
imp 503 897
all 1284
imp 1285 89
imp 97 1286
imp 1287 89
imp 1288 89
imp 1202 1289
imp 1290 89
imp 1283 1291
spec 907 5 1016
spec 1292 1 1293
mp 888 1294 1016
mp 905 1281 1295
* 51 59
+ 1297 0
= 1298 59
imp 1299 89
imp 1181 1300
imp 1301 89
= 69 0
imp 1176 1303
* 51 324
+ 1305 1
= 1306 324
imp 1307 89
imp 1185 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1181 1313
imp 1314 89
imp 1304 1315
imp 1316 89
imp 1191 1317
imp 1176 314
* 51 17
+ 1320 1
= 1321 284
imp 1322 89
imp 1185 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1181 1328
imp 1329 89
imp 1319 1330
imp 1331 89
imp 1218 1332
all 1333
* 257 137
= 325 1335
imp 1336 89
imp 323 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 319 1342
imp 1343 89
imp 315 1344
imp 1345 89
imp 851 1346
all 1347
all 1348
spec 368 59 1016
spec 1349 51 1350
spec 1334 59 1351
spec 1318 0 1352
spec 422 0 1016
mp 1181 1016 1354
+ 1186 0
= 1356 1
= 1 69
* 1 17
= 70 1359
spec 66 5 1016
spec 1360 1 1361
refl 59
law 1363
subst 1358 59 64 1362 1364
+ 64 0
add0 64
law 1367
+ 1 0
= 1356 1369
= 1186 1
* 51 64
spec 56 64 1016
= 1186 55
refl 1297
law 1375
subst 1374 59 64 1362 1376
subst 1371 1372 64 1373 1377
refl 1298
law 1379
subst 1370 1297 64 1378 1380
subst 1357 1366 64 1368 1381
subst 1357 64 59 1365 1382
mp 1299 1355 1383
intro 1384
mp 1302 1353 1385
mp 1198 1296 1386
intro 1387
gen 1388
gen 1389
mp 932 1175 1390
intro 1391
spec 97 5 1016
mp 892 1016 1393
spec 97 1 1016
mp 97 1016 1395
spec 883 1 1016
spec 882 51 1397
spec 988 1 1016
mp 499 1399 1016
mp 408 1400 1016
mp 885 1398 1401
intro 1402
intro 1403
gen 1404
mp 899 1396 1405
intro 1406
mp 902 1394 1407
intro 1408
intro 1409
gen 1410
gen 1411
mp 908 1392 1412
intro 1413
intro 1119
gen 1415
gen 1416
mp 884 1414 1417
intro 1418
imp 314 89
mp 844 1016 1016
intro 1421
intro 1422
mp 846 1016 1423
intro 1424
dne 1425
mp 838 1016 1016
intro 1427
intro 1428
mp 843 1426 1429
intro 1430
dne 1431
= 561 17
imp 1433 89
all 1434
imp 1435 89
spec 1434 1 1016
= 122 203
imp 1438 89
all 1439
spec 208 17 1016
mp 754 1441 1016
= 559 17
* 559 203
= 1444 230
* 768 17
* 1446 203
* 122 203
= 1447 1448
= 1446 122
imp 1449 1450
v n7
* 1452 122
* 1453 203
= 1454 231
= 1453 5
imp 1455 1456
all 1457
spec 239 559 1016
spec 1458 17 1459
spec 1451 1 1460
* 1446 1
= 1462 370
* 1446 137
= 1464 1
* 257 158
* 768 156
= 1467 1
* 768 257
= 1469 1
* 1 137
= 593 1471
spec 66 122 1016
spec 1472 17 1473
= 1 284
imp 690 313
+ 284 1
= 1477 1469
imp 1478 89
imp 293 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 696 1484
imp 1485 89
imp 1476 1486
imp 1487 89
= 593 1469
imp 1489 89
all 1490
imp 1491 89
* 1452 768
= 561 1493
imp 1494 89
all 1495
imp 1496 89
= 137 0
imp 1498 201
= 241 257
imp 1500 89
all 1501
imp 1502 89
= 7 768
imp 1504 89
all 1505
imp 1506 89
+ 559 1
= 1508 1493
imp 1509 89
imp 1507 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1503 1515
imp 1516 89
imp 1499 1517
imp 1518 89
imp 1519 1489
imp 1497 1520
= 1261 17
imp 1522 89
all 1523
imp 1524 89
= 257 0
imp 1526 201
= 241 768
imp 1528 89
all 1529
imp 1530 89
= 7 1452
imp 1532 89
all 1533
imp 1534 89
* 768 5
+ 1536 1
= 1537 17
imp 1538 89
imp 1535 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1531 1544
imp 1545 89
imp 1527 1546
imp 1547 89
imp 1548 863
imp 1525 1549
all 1550
spec 390 122 1016
spec 1551 1335 1552
spec 1521 17 1553
= 593 768
imp 1555 89
all 1556
imp 1557 89
= 561 1452
imp 1559 89
all 1560
imp 1561 89
* 1452 5
= 561 1563
imp 1564 89
all 1565
imp 1566 89
imp 1562 1567
= 1261 69
imp 1569 89
all 1570
imp 1571 89
imp 1525 1572
all 1573
spec 398 122 1016
spec 1574 257 1575
spec 1568 137 1576
= 593 257
imp 1578 89
all 1579
imp 1580 89
= 59 1452
imp 1582 89
all 1583
imp 1584 89
imp 772 631
imp 1585 1586
all 1587
imp 1588 89
imp 1581 1589
imp 1590 89
imp 1591 89
imp 1558 1592
mp 1558 1016 1016
intro 1594
intro 1595
mp 1593 1016 1596
intro 1597
dne 1598
mp 1558 1577 1599
mp 1492 1554 1600
mp 1488 1601 1016
refl 324
law 1603
subst 1475 324 1335 1602 1604
subst 1470 324 792 1474 1605
= 1467 1261
refl 1466
law 1608
subst 1607 158 137 1016 1609
subst 1468 1335 792 1606 1610
* 122 257
* 5 1612
= 1 1467
* 5 122
* 257 1615
* 768 787
= 1617 1
* 5 1249
* 768 137
* 17 1620
= 1621 70
* 1 768
= 1261 1623
spec 66 257 1016
spec 1624 122 1625
refl 1619
law 1627
subst 1622 1249 1612 1626 1628
* 5 257
* 1630 122
* 17 768
* 1632 1
* 17 1261
= 1633 1634
* 158 1
* 122 59
= 1636 1637
all 1638
spec 86 5 1016
spec 1639 257 1640
spec 1635 122 1641
* 559 122
= 1464 1471
spec 1624 5 1625
refl 1643
law 1646
subst 1644 559 1630 1645 1647
= 1 1464
* 768 70
= 1462 1650
* 1563 1
* 1452 59
= 1652 1653
all 1654
spec 86 257 1016
spec 1655 5 1656
spec 1651 122 1657
subst 1649 1643 1616 1658 1647
subst 1618 1643 1631 1648 1659
subst 1618 1631 1619 1642 1660
subst 1618 1619 1613 1629 1661
spec 1472 5 1473
subst 1607 158 1615 1663 1609
subst 1468 1616 1613 1662 1664
subst 1614 1466 1613 1665 1609
* 1632 137
= 1667 1
subst 1668 1619 1613 1629 1642
subst 1465 1631 1613 1669 1648
subst 1465 1613 1466 1666 1670
subst 1465 1466 792 1611 1671
subst 1463 122 203 1016 1672
mp 1445 1461 1673
mp 1443 1016 1674
intro 1675
gen 1676
mp 1440 1442 1677
intro 1678
dne 1679
mp 859 1437 1680
intro 1681
mp 1436 1016 1682
intro 1683
gen 1684
mp 837 1432 1685
intro 1686
dne 1687
mp 862 1016 1688
mp 834 1016 1016
intro 1690
intro 1691
mp 846 1016 1692
intro 1693
dne 1694
= 593 17
imp 1696 89
all 1697
imp 1698 89
spec 1697 1 1016
= 294 17
* 294 203
= 1702 230
* 1000 203
= 1704 1448
= 1000 122
imp 1705 1706
* 768 122
* 1708 203
= 1709 231
= 1708 5
imp 1710 1711
all 1712
spec 239 294 1016
spec 1713 17 1714
spec 1707 1 1715
= 1001 370
* 1000 137
= 1718 1
* 158 137
* 156 257
= 1721 1
* 1 257
= 1721 1723
refl 1720
law 1725
subst 1724 158 257 1016 1726
subst 1722 1335 792 1606 1727
* 122 137
* 5 1729
= 1 1721
* 1615 137
* 787 1
* 17 593
= 1733 1734
spec 1639 122 1640
spec 1735 137 1736
subst 1724 158 1615 1663 1726
subst 1722 1732 1730 1737 1738
subst 1731 1720 1730 1739 1726
* 5 137
* 1741 122
* 782 137
= 1743 1
* 5 284
* 17 1335
= 1746 70
= 561 1723
spec 66 137 1016
spec 1748 122 1749
refl 1745
law 1751
subst 1747 284 1729 1750 1752
* 782 1
* 17 561
= 1754 1755
spec 1639 137 1640
spec 1756 122 1757
subst 1744 1745 1730 1753 1758
= 1718 1471
spec 1748 5 1749
* 294 122
refl 1762
law 1763
subst 1760 294 1741 1761 1764
subst 1719 1742 1730 1759 1765
subst 1719 1730 1720 1740 1766
subst 1719 1720 792 1728 1767
subst 1717 122 203 1016 1768
mp 1703 1716 1769
mp 1701 1016 1770
intro 1771
gen 1772
mp 1440 1442 1773
intro 1774
dne 1775
mp 530 1700 1776
intro 1777
mp 1699 1016 1778
intro 1779
gen 1780
mp 833 1695 1781
intro 1782
dne 1783
mp 533 1016 1784
= 561 1741
imp 1786 89
all 1787
= 561 1630
imp 1789 89
all 1790
imp 1791 89
* 5 768
= 561 1793
imp 1794 89
all 1795
imp 1796 89
imp 1593 89
= 561 768
imp 1799 89
all 1800
imp 1801 89
v n8
= 59 1803
imp 1804 89
all 1805
imp 1806 89
imp 1585 772
imp 1807 1808
all 1809
imp 1810 89
imp 1802 1811
imp 1812 89
imp 1813 89
imp 1562 1814
imp 1815 89
* 17 1452
= 59 1817
imp 1818 89
all 1819
imp 1820 89
= 59 1632
imp 1822 89
all 1823
imp 1824 89
imp 1825 786
imp 1821 1826
imp 1816 1827
= 1261 1803
imp 1829 89
all 1830
imp 1831 89
= 1261 1452
imp 1833 89
all 1834
imp 1835 89
v n9
= 59 1837
imp 1838 89
all 1839
imp 1840 89
imp 1807 1585
imp 1841 1842
all 1843
imp 1844 89
imp 1836 1845
imp 1846 89
imp 1847 89
imp 1832 1848
imp 1849 89
* 17 1803
= 59 1851
imp 1852 89
all 1853
imp 1854 89
imp 1821 1825
imp 1855 1856
imp 1850 1857
all 1858
= 370 1837
imp 1860 89
all 1861
imp 1862 89
= 370 1803
imp 1864 89
all 1865
imp 1866 89
v n10
= 59 1868
imp 1869 89
all 1870
imp 1871 89
imp 1841 503
imp 1872 1873
all 1874
imp 1875 89
imp 1867 1876
imp 1877 89
imp 1878 89
imp 1863 1879
imp 1880 89
* 17 1837
= 59 1882
imp 1883 89
all 1884
imp 1885 89
imp 1855 796
imp 1886 1887
imp 1881 1888
all 1889
all 1890
= 370 1868
imp 1892 89
all 1893
imp 1894 89
v n11
= 59 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 773
all 1901
imp 1902 89
imp 767 1903
imp 1904 89
imp 1905 89
imp 1895 1906
imp 1907 89
* 17 1868
= 59 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 797
imp 1908 1914
all 1915
all 1916
all 1917
spec 803 257 1016
spec 1918 137 1919
spec 1891 122 1920
spec 1859 1 1921
spec 1828 137 1922
mp 1798 1923 1016
spec 1624 1 1625
= 1 1536
refl 561
law 1927
subst 1926 561 5 1016 1928
subst 301 561 1723 1925 1929
subst 1265 5 1723 1930 1016
mp 1797 1924 1931
spec 1790 1 1016
spec 1748 1 1749
mp 1472 1933 1934
intro 1935
mp 1792 1932 1936
spec 616 1 1016
= 257 203
imp 1939 89
all 1940
imp 1498 89
spec 208 137 1016
mp 1942 1943 1016
= 294 122
= 1702 1448
* 137 203
= 1704 1947
= 1000 137
imp 1948 1949
spec 1713 122 1714
spec 1950 1 1951
= 1001 593
* 1000 768
= 1954 1
* 1335 5
* 1469 17
= 1957 1
* 1493 5
* 1803 1452
* 1960 17
= 1961 1
* 1452 1536
* 1452 17
* 1803 1964
= 1965 1
* 1452 782
* 122 768
* 1803 1968
= 1969 1
* 1964 257
* 1803 122
* 1972 768
= 1973 1623
refl 1971
law 1975
subst 1974 1964 122 1016 1976
* 257 1452
* 17 1978
= 1 1973
= 1973 1
* 1817 257
* 122 1803
* 1983 768
= 1984 1
* 1452 257
* 17 1986
* 1803 768
* 122 1988
= 1989 370
* 1803 1
* 1 1803
= 1991 1992
spec 66 1452 1016
spec 1993 257 1994
refl 1987
law 1996
subst 1990 1986 1978 1995 1997
* 1983 1
* 122 1991
= 1999 2000
* 294 1
* 137 59
= 2002 2003
all 2004
spec 86 17 1016
spec 2005 1452 2006
spec 2001 257 2007
subst 1985 1987 1979 1998 2008
spec 1993 17 1994
subst 1974 1964 1817 2010 1976
subst 1981 1982 1979 2009 2011
subst 1980 1971 1979 2012 1976
* 1972 1
* 1803 370
= 2014 2015
* 1837 5
* 2017 1
* 1837 59
= 2018 2019
all 2020
spec 86 1452 1016
spec 2021 17 2022
spec 2016 257 2023
subst 1980 1971 1967 2024 1976
subst 1970 1971 1982 2011 2025
subst 1970 1982 1987 2008 2026
subst 1970 1987 1979 1998 2027
subst 1970 1979 1971 2013 2028
subst 1970 1971 1612 1977 2029
= 1965 1991
refl 1963
law 2032
subst 2031 1536 782 1016 2033
subst 1966 1967 1612 2030 2034
* 768 1452
* 5 2036
= 1 1965
* 1452 1793
* 1803 1817
= 2040 1
* 5 1493
* 17 1960
= 2043 70
spec 1993 768 1994
refl 2042
law 2046
subst 2044 1493 2036 2045 2047
* 5 1452
* 2049 768
* 1851 1
* 17 1991
= 2051 2052
spec 1639 1452 1640
spec 2053 768 2054
* 1563 768
* 1803 17
* 2057 1452
* 1 1452
= 2058 2059
spec 1993 5 1994
refl 2056
law 2062
subst 2060 1563 2049 2061 2063
= 1 2058
* 2057 1
* 1803 70
= 2066 2067
spec 2021 5 2022
spec 2068 768 2069
subst 2065 2056 2039 2070 2063
subst 2041 2056 2050 2064 2071
subst 2041 2050 2042 2055 2072
subst 2041 2042 2037 2048 2073
* 1452 1
= 2075 2059
spec 66 768 1016
spec 2076 5 2077
subst 2031 1536 1793 2078 2033
subst 1966 2039 2037 2074 2079
subst 2038 1963 2037 2080 2033
* 2036 5
* 1452 1803
* 2083 17
= 2084 1
* 768 2049
* 1452 1851
= 2087 1
* 1793 1452
* 1817 1
* 17 2075
= 2090 2091
spec 1639 768 1640
spec 2092 1452 2093
* 1536 1452
* 1964 1803
= 2096 1992
refl 2095
law 2098
subst 2097 1536 1793 2078 2099
= 1 2096
* 1964 1
* 1452 70
= 2102 2103
* 1803 5
* 2105 1
* 1803 59
= 2106 2107
all 2108
spec 86 768 1016
spec 2109 5 2110
spec 2104 1452 2111
subst 2101 2095 2086 2112 2099
subst 2088 2095 2089 2100 2113
subst 2088 2089 2037 2094 2114
* 768 1563
* 1452 2057
= 2117 2075
refl 2116
law 2119
subst 2118 1563 2049 2061 2120
* 2083 1
* 1452 1991
= 2122 2123
spec 2109 1452 2110
spec 2124 5 2125
subst 2085 2116 2086 2121 2126
subst 2085 2086 2037 2115 2127
= 1961 1359
refl 1959
law 2130
subst 2129 1493 2036 2045 2131
subst 1962 2082 2037 2128 2132
subst 1962 2037 1963 2081 2133
subst 1962 1963 1612 2035 2134
= 1957 1359
imp 1526 1498
+ 1469 1
= 2138 1960
imp 2139 89
imp 1535 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1531 2145
imp 2146 89
imp 2137 2147
imp 2148 89
= 1261 1960
imp 2150 89
all 2151
imp 2152 89
* 1837 1803
= 2075 2154
imp 2155 89
all 2156
imp 2157 89
= 768 0
imp 2159 201
= 241 1452
imp 2161 89
all 2162
imp 2163 89
= 7 1803
imp 2165 89
all 2166
imp 2167 89
+ 1563 1
= 2169 2154
imp 2170 89
imp 2168 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2164 2176
imp 2177 89
imp 2160 2178
imp 2179 89
imp 2180 2150
imp 2158 2181
= 1991 17
imp 2183 89
all 2184
imp 2185 89
= 1452 0
imp 2187 201
= 241 1803
imp 2189 89
all 2190
imp 2191 89
= 7 1837
imp 2193 89
all 2194
imp 2195 89
+ 2105 1
= 2197 17
imp 2198 89
imp 2196 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2192 2204
imp 2205 89
imp 2188 2206
imp 2207 89
= 2075 5
imp 2208 2209
imp 2186 2210
all 2211
spec 390 257 1016
spec 2212 1493 2213
spec 2182 137 2214
= 2075 1837
imp 2216 89
all 2217
imp 2218 89
= 2075 2017
imp 2220 89
all 2221
imp 2222 89
imp 2219 2223
= 1991 69
imp 2225 89
all 2226
imp 2227 89
imp 2186 2228
all 2229
spec 398 257 1016
spec 2230 1452 2231
spec 2224 768 2232
mp 1832 1016 1016
intro 2234
intro 2235
mp 1849 1016 2236
intro 2237
dne 2238
mp 1832 2233 2239
mp 2153 2215 2240
mp 2149 2241 1016
refl 1956
law 2243
subst 2136 1335 1493 2242 2244
subst 1958 1959 1612 2135 2245
* 137 257
* 5 2247
= 1 1957
* 2247 5
* 257 768
* 2251 17
= 2252 1
* 137 1630
* 257 1632
= 2255 1
* 1741 257
spec 1756 257 1757
* 294 257
= 1954 1623
refl 2259
law 2261
subst 2260 294 1741 1761 2262
= 1 1954
* 257 70
= 1001 2265
* 1536 1
* 768 59
= 2267 2268
all 2269
spec 86 137 1016
spec 2270 5 2271
spec 2266 257 2272
subst 2264 2259 2254 2273 2262
subst 2256 2259 2257 2263 2274
subst 2256 2257 2248 2258 2275
* 137 559
* 257 1446
= 2278 561
refl 2277
law 2280
subst 2279 559 1630 1645 2281
* 2251 1
* 257 1261
= 2283 2284
spec 2270 257 2271
spec 2285 5 2286
subst 2253 2277 2254 2282 2287
subst 2253 2254 2248 2276 2288
spec 1624 137 1625
subst 2136 1335 2247 2290 2244
subst 1958 2250 2248 2289 2291
subst 2249 1956 2248 2292 2244
subst 1955 2257 2248 2258 2263
subst 1955 2248 1956 2293 2294
subst 1955 1956 1612 2246 2295
subst 1953 257 203 1016 2296
mp 1946 1952 2297
mp 1945 1016 2298
intro 2299
gen 2300
mp 1941 1944 2301
intro 2302
dne 2303
mp 371 1938 2304
intro 2305
mp 618 1016 2306
intro 2307
gen 2308
mp 1788 1937 2309
intro 2310
dne 2311
mp 374 1016 2312
intro 2313
gen 2314
mp 865 1016 2315
intro 2316
dne 2317
intro 2318
intro 2319
gen 2320
mp 869 1785 2321
intro 2322
mp 872 1689 2323
intro 2324
mp 875 1016 2325
intro 2326
imp 866 555
imp 1265 2328
all 2329
imp 2330 89
imp 862 2331
imp 2332 89
imp 2333 89
imp 866 2334
imp 2335 89
= 816 284
imp 2337 89
imp 814 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 810 2343
imp 2344 89
imp 806 2345
imp 2346 89
= 816 1335
imp 2348 89
imp 814 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 810 2354
imp 2355 89
imp 806 2356
imp 2357 89
imp 2358 201
spec 829 324 1016
spec 2359 1 2360
imp 201 314
* 5 17
+ 2363 1
= 2364 1335
imp 2365 89
imp 251 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 245 2371
imp 2372 89
imp 2362 2373
imp 2374 89
subst 2375 5 0 1016 1016
mp 2347 2361 2376
refl 1
law 2378
subst 950 1 0 2377 2379
= 370 0
imp 2381 89
all 2382
imp 2383 89
= 48 5
imp 2385 89
all 2386
imp 2387 89
imp 862 2388
imp 866 2389
all 2390
imp 2391 89
imp 2384 2392
imp 2393 89
= 593 0
imp 2395 89
all 2396
imp 2397 89
spec 102 122 1016
mp 2398 1016 2399
spec 102 17 1016
mp 2384 1016 2401
imp 1265 862
imp 1558 2403
imp 555 866
imp 1436 2405
all 2406
spec 743 17 1016
spec 2407 137 2408
spec 2404 1 2409
mp 763 1016 1016
intro 2411
intro 2412
mp 780 1016 2413
intro 2414
dne 2415
mp 763 2410 2416
mp 866 2417 1016
subst 408 17 0 1016 2418
intro 2419
intro 2420
gen 2421
mp 2391 2402 2422
intro 2423
mp 2394 2400 2424
intro 2425
subst 2336 0 1 2380 2426
mp 875 1016 2427
intro 2428
mp 1420 2327 2429
intro 2430
dne 2431
intro 2432
intro 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 881 1419 2438
intro 2439
mp 806 1016 1016
intro 2441
intro 2442
mp 826 1016 2443
intro 2444
dne 2445
refl 0
law 2447
mp 805 2446 2448
intro 2449
gen 2450
gen 2451
mp 830 2440 2452
intro 2453
= 59 1968
imp 2455 89
all 2456
imp 2457 89
= 59 1612
imp 2459 89
all 2460
imp 2461 89
* 137 1452
= 59 2463
imp 2464 89
all 2465
imp 2466 89
* 137 768
= 59 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 408
imp 2467 2473
all 2474
imp 2475 89
imp 2462 2476
imp 2477 89
imp 2478 89
imp 2458 2479
imp 2480 89
imp 2481 89
all 2482
* 257 1803
= 59 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 504
all 2489
imp 2490 89
imp 408 2491
imp 2492 89
imp 2493 89
imp 2467 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
spec 738 1741 1016
spec 2499 1615 2500
= 70 1729
imp 2502 89
all 2503
imp 2504 89
= 370 1612
imp 2506 89
all 2507
imp 2508 89
= 370 1968
imp 2510 89
all 2511
imp 2512 89
mp 2478 1016 1016
intro 2514
intro 2515
mp 2480 1016 2516
intro 2517
dne 2518
mp 2475 1016 1016
intro 2520
intro 2521
mp 2477 2519 2522
intro 2523
dne 2524
spec 2474 17 2525
= 782 782
spec 2511 257 1016
refl 782
law 2529
mp 2527 2528 2530
intro 2531
mp 2513 2526 2532
= 787 787
spec 2507 137 1016
refl 787
law 2536
mp 2534 2535 2537
intro 2538
mp 2509 2533 2539
= 370 2247
imp 2541 89
all 2542
imp 2543 89
= 70 2247
imp 2545 89
all 2546
imp 2547 89
imp 533 862
imp 618 2549
spec 2407 5 2408
spec 2550 1729 2551
= 370 2468
imp 2553 89
all 2554
imp 2555 89
= 370 2463
imp 2557 89
all 2558
imp 2559 89
= 59 1978
imp 2561 89
all 2562
imp 2563 89
imp 2564 499
imp 2488 2565
= 70 2468
imp 2567 89
all 2568
imp 2569 89
all 2566
imp 2571 89
imp 2570 2572
= 70 2463
imp 2574 89
all 2575
imp 2576 89
imp 2573 89
imp 2578 89
imp 2577 2579
mp 2578 1016 1016
intro 2581
intro 2582
mp 2580 1016 2583
intro 2584
dne 2585
mp 2571 1016 1016
intro 2587
intro 2588
mp 2573 2586 2589
intro 2590
dne 2591
spec 2566 17 2592
mp 2560 2593 1016
mp 2556 2594 1016
mp 374 2552 2595
= 59 2251
imp 2597 89
all 2598
imp 2599 89
= 1001 559
imp 2601 89
all 2602
imp 2603 89
imp 555 2604
= 1462 1536
imp 2606 89
all 2607
imp 2608 89
imp 555 2609
all 2610
spec 752 122 1016
spec 2611 1 2612
spec 2605 137 2613
mp 1813 1016 1016
intro 2615
intro 2616
mp 1815 1016 2617
intro 2618
dne 2619
mp 1810 1016 1016
intro 2621
intro 2622
mp 1812 2620 2623
intro 2624
dne 2625
spec 1809 1 2626
= 2002 2463
imp 2628 89
all 2629
imp 2630 89
imp 690 89
imp 2604 555
imp 1942 2633
imp 1526 89
imp 2609 555
imp 2635 2636
all 2637
spec 758 122 1016
spec 2638 1 2639
spec 2634 768 2640
mp 2632 2641 1016
= 1 294
refl 370
law 2644
subst 2643 370 5 1016 2645
mp 2577 1016 1016
intro 2647
intro 2648
mp 2580 1016 2649
intro 2650
dne 2651
subst 2488 5 370 2646 2652
mp 2631 2642 2653
mp 1585 2627 2654
= 2002 2468
imp 2656 89
all 2657
imp 2658 89
spec 2634 257 2640
mp 2632 2660 1016
mp 2570 1016 1016
intro 2662
intro 2663
mp 2573 2586 2664
intro 2665
dne 2666
subst 2564 5 370 2646 2667
mp 2659 2661 2668
mp 772 2655 2669
mp 631 2614 2670
subst 2600 370 5 1016 2671
mp 2548 2596 2672
mp 2544 1016 2673
intro 2674
gen 2675
mp 532 2540 2676
intro 2677
dne 2678
mp 2505 1016 2679
intro 2680
gen 2681
mp 2483 2501 2682
intro 2683
dne 2684
mp 796 1016 2685
intro 2686
= 1 792
* 1 122
= 2689 0
subst 470 5 0 1016 1105
spec 49 17 1016
subst 2690 0 5 2691 2692
refl 2363
law 2694
subst 2688 2363 0 2693 2695
spec 102 1 1016
subst 555 0 2363 2696 2697
mp 796 1016 2698
intro 2699
mp 1420 2687 2700
intro 2701
dne 2702
intro 2703
intro 2704
intro 2705
gen 2706
gen 2707
gen 2708
gen 2709
gen 2710
mp 804 2454 2711
intro 2712
spec 372 1 1016
= 137 203
imp 2715 89
all 2716
spec 208 122 1016
mp 2632 2718 1016
= 158 17
* 158 203
= 2721 230
* 156 203
= 2723 1448
= 156 122
imp 2724 2725
* 1249 203
= 2727 231
= 1249 5
imp 2728 2729
all 2730
spec 239 158 1016
spec 2731 17 2732
spec 2726 1 2733
* 156 1
= 2735 370
* 284 5
* 1335 17
= 2738 1
spec 1748 17 1749
subst 2739 156 787 2740 1016
= 1 2738
* 1729 5
* 2247 17
= 2744 1
* 122 1741
* 137 782
= 2747 1
* 137 70
= 2735 2749
* 559 1
* 257 59
= 2751 2752
all 2753
spec 86 122 1016
spec 2754 5 2755
spec 2750 137 2756
subst 1731 1720 2746 2757 1726
subst 2748 1720 1732 1738 2758
subst 2748 1732 1730 1737 2759
* 122 294
* 137 1000
= 2762 593
refl 2761
law 2764
subst 2763 294 1741 1761 2765
* 2247 1
* 137 561
= 2767 2768
spec 2754 137 2755
spec 2769 5 2770
subst 2745 2761 2746 2766 2771
subst 2745 2746 1730 2760 2772
= 2738 1359
refl 2737
law 2775
subst 2774 284 1729 1750 2776
subst 2739 2743 1730 2773 2777
subst 2742 2737 1730 2778 2776
subst 1722 1730 2737 2779 1739
subst 1722 2737 787 2741 2780
subst 2736 137 203 1016 2781
mp 2722 2734 2782
mp 2720 1016 2783
intro 2784
gen 2785
mp 2717 2719 2786
intro 2787
dne 2788
mp 386 2714 2789
intro 2790
mp 374 1016 2791
intro 2792
gen 2793
mp 748 1016 2794
intro 2795
dne 2796
intro 2797
intro 2798
gen 2799
gen 2800
gen 2801
mp 759 2713 2802
intro 2803
= 966 156
imp 2805 89
all 2806
imp 2807 89
spec 2806 1 1016
= 2737 1
* 122 70
* 137 158
= 2812 593
refl 2811
law 2814
subst 2813 70 5 1016 2815
* 1 792
= 1 2812
= 2812 1
* 122 1359
* 137 1615
= 2821 1
* 1 324
= 1745 59
refl 2823
law 2825
subst 2824 324 792 1474 2826
* 2689 17
* 1741 1
* 5 593
= 2829 2830
spec 86 1 1016
spec 85 122 2832
spec 2831 17 2833
* 370 17
= 1762 2689
spec 1472 1 1473
refl 2835
law 2838
subst 2836 370 2689 2837 2839
= 1 1762
spec 2754 1 2755
spec 2004 17 2842
subst 2841 2835 2820 2843 2839
subst 2822 2835 2828 2840 2844
subst 2822 2828 2823 2834 2845
subst 2822 2823 2817 2827 2846
= 370 2689
spec 66 17 1016
spec 2848 1 2849
subst 2813 70 1359 2850 2815
subst 2819 2820 2817 2847 2851
subst 2818 2811 2817 2852 2815
* 792 1
= 2743 1
* 17 2689
= 2746 1
* 1359 122
* 1615 1
* 5 370
= 2859 2860
spec 85 17 2832
spec 2861 122 2862
* 70 122
= 1720 1471
refl 2864
law 2866
subst 2865 70 1359 2850 2867
= 1 1720
spec 2005 1 2006
spec 1638 122 2870
subst 2869 2864 2856 2871 2867
subst 2857 2864 2858 2868 2872
subst 2857 2858 2817 2863 2873
* 17 370
= 2761 370
refl 2875
law 2877
subst 2876 370 2689 2837 2878
* 1729 1
* 122 593
= 2880 2881
spec 2005 122 2006
spec 2882 1 2883
subst 2855 2875 2856 2879 2884
subst 2855 2856 2817 2874 2885
= 2737 64
refl 745
law 2888
subst 2887 324 792 1474 2889
subst 2810 2854 2817 2886 2890
subst 2810 2817 2811 2853 2891
subst 2810 2811 158 2816 2892
mp 746 2809 2893
intro 2894
mp 2808 1016 2895
intro 2896
gen 2897
mp 554 1016 2898
intro 2899
dne 2900
intro 2901
gen 2902
gen 2903
gen 2904
mp 753 2804 2905
intro 2906
= 561 122
imp 2908 89
all 2909
imp 2910 89
= 2003 17
spec 2909 59 1016
* 257 69
= 2914 1
* 1000 5
= 2916 1
= 2916 64
refl 2002
law 2919
subst 2918 294 122 1016 2920
subst 2917 370 17 1016 2921
= 1 2916
spec 2266 1 2272
subst 2923 2002 2003 2924 2920
subst 2915 2002 17 2922 2925
mp 2912 2913 2926
intro 2927
mp 2911 1016 2928
intro 2929
gen 2930
mp 373 1016 2931
intro 2932
dne 2933
mp 1699 1016 2934
intro 2935
gen 2936
mp 373 1016 2937
intro 2938
dne 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
mp 744 2907 2945
intro 2946
= 25 17
imp 2948 89
all 2949
imp 2950 89
= 123 122
imp 2952 89
all 2953
imp 2954 89
imp 631 504
all 2956
imp 2957 89
imp 408 2958
imp 2959 89
imp 2960 89
imp 503 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2955 2966
= 25 137
imp 2968 89
all 2969
imp 2970 89
imp 2971 733
all 2972
spec 736 5 1016
spec 2973 5 2974
spec 2967 1 2975
spec 107 5 1016
mp 2951 2976 2977
gen 2978
gen 2979
mp 739 2947 2980
intro 2981
= 25 278
imp 2983 89
all 2984
imp 2985 89
imp 2986 733
all 2987
all 2988
imp 736 2989
all 2990
= 25 0
imp 2992 89
all 2993
imp 2994 89
imp 2995 733
all 2996
all 2997
ind 736
imp 499 409
all 3000
imp 3001 89
imp 92 3002
imp 3003 89
imp 3004 89
imp 408 3005
imp 3006 89
spec 731 1 1016
imp 499 499
imp 408 3009
all 3010
imp 3011 89
imp 1112 3012
imp 3013 89
imp 3014 89
imp 555 3015
imp 3016 89
spec 403 5 1016
mp 2995 3018 1016
subst 470 5 0 3019 1105
spec 417 1 1016
subst 3017 0 5 3020 3021
mp 3007 3008 3022
intro 3023
intro 3024
gen 3025
gen 3026
mp 2998 2999 3027
imp 313 950
= 453 17
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 359 3034
imp 3035 89
imp 319 3036
imp 3037 89
imp 3029 3038
imp 3039 89
imp 3040 89
all 3041
spec 491 1 1016
spec 490 5 3043
imp 720 89
all 3045
imp 3046 89
imp 648 89
all 3048
= 8 137
imp 3050 89
all 3051
imp 3052 89
= 25 257
imp 3054 89
all 3055
imp 3056 89
imp 3057 733
= 25 768
imp 3059 89
all 3060
imp 3061 89
imp 3062 733
all 3063
spec 3064 1 1016
spec 3058 17 3065
= 7 255
imp 3067 89
all 3068
imp 3069 89
spec 494 1 1016
spec 493 122 3071
= 123 255
imp 3073 89
all 3074
imp 3075 89
= 138 5
imp 3077 89
all 3078
imp 3079 89
imp 3080 196
imp 700 3081
= 279 17
imp 3083 89
all 3084
imp 3085 89
= 279 5
imp 3087 89
all 3088
imp 3089 89
imp 118 3090
imp 3086 3091
all 3092
spec 135 203 1016
spec 3093 17 3094
spec 3082 278 3095
mp 3037 1016 1016
intro 3097
intro 3098
mp 3039 1016 3099
intro 3100
dne 3101
= 0 17
imp 3103 89
= 2 122
imp 3105 89
all 3106
imp 3107 89
= 0 1
imp 3109 89
imp 3110 245
imp 112 3111
spec 220 0 1016
spec 3112 17 3113
spec 112 17 1016
mp 3108 3114 3115
subst 201 0 17 1016 2448
mp 313 1016 3117
intro 3118
mp 3104 3116 3119
mp 319 3102 3120
mp 359 1016 1016
intro 3122
intro 3123
mp 3035 3121 3124
intro 3125
dne 3126
mp 359 3096 3127
mp 3076 3128 1016
mp 3070 3072 3129
mp 3053 3066 3130
imp 772 632
all 3132
imp 3133 89
imp 503 3134
imp 3135 89
imp 3136 89
imp 631 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
spec 3140 1 1016
= 17 122
imp 1498 3144
+ 561 122
= 3146 137
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 283 3151
imp 3152 89
imp 1503 3153
imp 3154 89
imp 3145 3155
imp 3156 89
imp 772 408
imp 503 3158
all 3159
imp 3160 89
imp 631 3161
imp 3162 89
imp 3163 89
imp 499 3164
imp 3165 89
imp 3166 3139
imp 3157 3167
= 5 137
imp 1526 3169
= 179 768
imp 3171 89
all 3172
imp 3173 89
+ 1261 17
= 3175 257
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 1531 3182
imp 3183 89
imp 3170 3184
imp 3185 89
imp 1585 408
imp 499 3187
all 3188
imp 3189 89
imp 772 3190
imp 3191 89
imp 3192 89
imp 408 3193
imp 3194 89
imp 1585 3158
all 3196
imp 3197 89
imp 631 3198
imp 3199 89
imp 3200 89
imp 772 3201
imp 3202 89
imp 3195 3203
imp 3186 3204
all 3205
imp 2159 691
= 179 1452
imp 3208 89
all 3209
imp 3210 89
+ 2075 17
= 3212 122
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 2164 3219
imp 3220 89
imp 3207 3221
imp 3222 89
imp 1807 408
imp 499 3224
all 3225
imp 3226 89
imp 1585 3227
imp 3228 89
imp 3229 89
imp 408 3230
imp 3231 89
imp 1807 513
all 3233
imp 3234 89
imp 499 3235
imp 3236 89
imp 3237 89
imp 1585 3238
imp 3239 89
imp 3232 3240
imp 3223 3241
all 3242
all 3243
spec 725 122 1016
spec 3244 17 3245
spec 3206 5 3246
spec 3168 1 3247
mp 712 3248 1016
mp 648 3249 1016
mp 720 3143 3250
intro 3251
mp 3142 1016 3252
intro 3253
gen 3254
mp 3049 3131 3255
intro 3256
dne 3257
mp 3047 1016 3258
intro 3259
gen 3260
mp 3042 3044 3261
intro 3262
dne 3263
mp 733 1016 3264
intro 3265
subst 3017 0 5 2691 3021
mp 3007 3008 3267
intro 3268
mp 733 1016 3269
intro 3270
mp 1420 3266 3271
intro 3272
dne 3273
intro 3274
gen 3275
gen 3276
intro 3277
gen 3278
mp 2991 3028 3279
mp 737 2982 3280
intro 3281
imp 631 3158
all 3283
imp 3284 89
imp 631 3285
imp 3286 89
imp 3287 89
imp 503 3288
imp 3289 89
imp 3290 3139
imp 772 504
all 3292
imp 3293 89
imp 408 3294
imp 3295 89
imp 3296 89
imp 631 3297
imp 3298 89
imp 499 3158
all 3300
imp 3301 89
imp 631 3302
imp 3303 89
imp 3304 89
imp 408 3305
imp 3306 89
imp 3299 3307
all 3308
spec 524 17 1016
spec 3309 122 3310
spec 3291 1 3311
+ 137 561
= 570 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
+ 137 1536
+ 257 1261
= 3321 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3166 3290
imp 3329 3330
+ 257 1563
+ 122 2075
= 3332 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 631 3187
all 3341
imp 3342 89
imp 772 3343
imp 3344 89
imp 3345 89
imp 503 3346
imp 3347 89
imp 3348 3195
imp 3340 3349
all 3350
+ 137 2105
+ 122 1991
= 3352 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 503 3224
all 3361
imp 3362 89
imp 1585 3363
imp 3364 89
imp 3365 89
imp 499 3366
imp 3367 89
imp 3368 3232
imp 3360 3369
all 3370
all 3371
spec 653 122 1016
spec 3372 5 3373
spec 3351 17 3374
spec 3331 1 3375
imp 1498 451
+ 561 5
= 3378 137
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 293 3383
imp 3384 89
imp 1503 3385
imp 3386 89
imp 3377 3387
imp 3388 89
+ 17 1536
= 3390 3322
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3389 3397
imp 314 1038
= 476 257
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 251 3404
imp 3405 89
imp 475 3406
imp 3407 89
imp 3399 3408
imp 3409 89
+ 768 370
= 544 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3410 3418
all 3419
spec 688 17 1016
spec 3420 122 3421
spec 3398 5 3422
mp 712 3423 1016
mp 3320 3376 3424
mp 648 3425 1016
mp 640 3312 3426
intro 3427
intro 3428
gen 3429
gen 3430
gen 3431
gen 3432
mp 726 3282 3433
intro 3434
imp 349 89
all 3436
= 360 257
imp 3438 89
imp 359 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 475 3444
imp 3445 89
imp 655 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
spec 663 17 1016
spec 3451 5 3452
+ 257 593
= 592 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
spec 3459 1 1016
+ 5 70
* 17 0
+ 122 3464
= 3463 3465
spec 680 0 1016
= 544 1
+ 158 17
= 3469 1
* 122 0
+ 137 3471
= 1 3472
= 3472 1
+ 122 0
add0 122
law 3476
= 3472 138
mul0 17
law 3479
refl 3465
law 3481
subst 3478 3464 0 3480 3482
subst 3474 3475 122 3477 3483
subst 3473 3465 122 3484 3482
= 5 122
imp 313 3486
= 179 122
imp 3488 89
all 3489
imp 3490 89
+ 370 17
= 3492 137
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
imp 319 3499
imp 3500 89
imp 3487 3501
imp 3502 89
imp 690 314
= 157 257
imp 3505 89
imp 293 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 696 3511
imp 3512 89
imp 3504 3513
imp 3514 89
imp 690 1038
+ 593 5
= 3517 257
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 323 3522
imp 3523 89
imp 696 3524
imp 3525 89
imp 3516 3526
imp 3527 89
imp 3528 339
imp 3515 3529
imp 1498 314
+ 1000 1
= 3532 768
imp 3533 89
imp 1507 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 1503 3539
imp 3540 89
imp 3531 3541
imp 3542 89
= 1 257
imp 1498 3544
= 3378 768
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 293 3550
imp 3551 89
imp 1503 3552
imp 3553 89
imp 3545 3554
imp 3555 89
imp 3556 296
imp 3543 3557
all 3558
= 325 1452
imp 3560 89
imp 323 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 319 3566
imp 3567 89
imp 315 3568
imp 3569 89
= 1 768
imp 313 3571
= 453 1452
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 359 3577
imp 3578 89
imp 319 3579
imp 3580 89
imp 3572 3581
imp 3582 89
= 360 768
imp 3583 3584
imp 3570 3585
all 3586
all 3587
spec 676 122 1016
spec 3588 17 3589
spec 3559 1 3590
spec 3530 5 3591
mp 349 3592 1016
mp 3503 3593 1016
subst 3470 122 3465 3485 3594
+ 1359 5
= 1 3469
= 3469 42
refl 476
law 3599
subst 3598 70 1359 2850 3600
subst 3597 476 3596 3601 3600
+ 5 1359
= 25 42
spec 15 5 1016
spec 3604 1359 3605
= 544 25
refl 3463
law 3608
subst 3607 70 1359 2850 3609
subst 3468 3603 3596 3606 3610
subst 3468 3596 476 3602 3611
subst 3468 476 3465 3595 3612
mp 3466 3467 3613
intro 3614
mp 682 3462 3615
intro 3616
mp 3461 1016 3617
intro 3618
gen 3619
mp 3437 3453 3620
intro 3621
dne 3622
intro 3623
gen 3624
gen 3625
gen 3626
mp 689 3435 3627
intro 3628
= 1477 257
imp 3630 89
imp 293 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 696 3636
imp 3637 89
imp 1476 3638
imp 3639 89
imp 3528 329
imp 3640 3641
imp 696 3642
imp 3556 299
imp 3543 3644
imp 1503 3645
all 3646
imp 3584 89
imp 359 3648
imp 3649 89
imp 3583 3650
imp 3570 3651
imp 319 3652
all 3653
all 3654
spec 670 122 1016
spec 3655 17 3656
spec 3647 5 3657
spec 3643 1 3658
mp 319 3659 3120
mp 336 3660 1016
mp 464 3661 1016
mp 361 1016 1016
intro 3663
intro 3664
mp 363 3662 3665
intro 3666
dne 3667
mp 361 1016 3668
intro 3669
+ 324 5
= 3671 1
mp 452 1016 1016
intro 3673
intro 3674
mp 463 1016 3675
intro 3676
dne 3677
mp 313 3678 1016
spec 3 1 1016
= 3671 13
= 324 1
spec 49 5 1016
= 324 1359
refl 69
law 3685
subst 3684 17 0 1016 3686
subst 3682 815 0 3683 3687
refl 360
law 3689
subst 3681 69 0 3688 3690
subst 3672 2 1 3680 3691
subst 3672 1 122 3679 3692
mp 361 1016 3693
intro 3694
mp 754 3670 3695
intro 3696
dne 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 677 3629 3704
intro 3705
mp 333 1016 1016
intro 3707
intro 3708
mp 335 1016 3709
intro 3710
dne 3711
mp 319 3712 1016
= 3671 137
imp 3714 89
imp 700 3715
imp 3716 89
= 701 257
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 700 3722
imp 3723 89
imp 283 3719
imp 3725 89
+ 1335 1
= 3727 768
imp 3728 89
imp 1507 3729
imp 3730 89
imp 691 89
imp 1045 3732
= 179 257
imp 3734 89
all 3735
imp 3736 89
+ 284 5
= 3738 257
imp 3739 89
imp 3737 3740
imp 3741 89
= 279 768
imp 3743 89
all 3744
imp 3745 89
+ 1335 17
= 3747 768
imp 3748 89
imp 3746 3749
imp 3750 89
= 1508 768
imp 3752 89
imp 1507 3753
imp 3754 89
= 137 5
imp 3756 302
imp 3757 89
imp 3755 3758
imp 3751 3759
= 256 1452
imp 3761 89
all 3762
imp 3763 89
+ 1469 122
= 3765 1452
imp 3766 89
imp 3764 3767
imp 3768 89
= 1537 1452
imp 3770 89
imp 1535 3771
imp 3772 89
= 257 5
imp 3774 1046
imp 3775 89
imp 3773 3776
imp 3769 3777
all 3778
= 279 1803
imp 3780 89
all 3781
imp 3782 89
+ 1493 17
= 3784 1803
imp 3785 89
imp 3783 3786
imp 3787 89
= 2169 1803
imp 3789 89
imp 2168 3790
imp 3791 89
= 768 5
imp 3793 302
imp 3794 89
imp 3792 3795
imp 3788 3796
all 3797
all 3798
= 279 1837
imp 3800 89
all 3801
imp 3802 89
+ 1972 17
= 3804 1837
imp 3805 89
imp 3803 3806
imp 3807 89
= 2197 1837
imp 3809 89
imp 2196 3810
imp 3811 89
imp 3812 304
imp 3808 3813
all 3814
all 3815
all 3816
= 285 1868
imp 3818 89
imp 283 3819
imp 3820 89
= 295 1868
imp 3822 89
imp 293 3823
imp 3824 89
imp 3825 304
imp 3821 3826
all 3827
all 3828
all 3829
all 3830
spec 311 257 1016
spec 3831 137 3832
spec 3817 122 3833
spec 3799 5 3834
spec 3779 1 3835
spec 3760 17 3836
mp 3742 3837 1016
mp 3726 3838 1016
mp 691 1016 1016
intro 3840
intro 3841
mp 3733 3839 3842
intro 3843
dne 3844
subst 3731 5 17 3845 1016
intro 3846
mp 283 1016 1016
mp 3718 3848 1016
intro 3849
mp 3726 3847 3850
mp 289 1016 3851
intro 3852
gen 3853
mp 3720 1016 3854
intro 3855
dne 3856
intro 3857
mp 3721 1016 1016
intro 3859
intro 3860
mp 3723 1016 3861
intro 3862
dne 3863
mp 3721 3858 3864
intro 3865
mp 700 1016 1016
intro 3867
intro 3868
mp 3723 1016 3869
intro 3870
dne 3871
mp 700 3866 3872
intro 3873
imp 690 3169
imp 696 3724
imp 3876 89
imp 3875 3877
mp 3876 1016 1016
intro 3879
intro 3880
mp 3878 1016 3881
intro 3882
dne 3883
mp 696 3884 1016
mp 3724 3874 3885
intro 3886
mp 326 1016 1016
intro 3888
intro 3889
mp 328 1016 3890
intro 3891
dne 3892
mp 326 3887 3893
intro 3894
mp 323 1016 1016
intro 3896
intro 3897
mp 328 1016 3898
intro 3899
dne 3900
mp 323 3895 3901
intro 3902
mp 329 3903 1016
mp 3717 1016 3904
intro 3905
gen 3906
mp 331 3713 3907
intro 3908
dne 3909
intro 3910
intro 3911
intro 3912
gen 3913
gen 3914
gen 3915
gen 3916
mp 671 3706 3917
intro 3918
= 360 137
imp 3920 89
imp 359 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 245 3929
spec 449 5 1016
spec 3930 1 3931
spec 3112 1 3113
spec 112 1 1016
mp 112 3933 3934
subst 201 0 1 1016 2448
mp 201 1016 3936
intro 3937
mp 3110 3935 3938
mp 245 3932 3939
imp 3437 89
imp 690 201
imp 299 89
all 3943
imp 3944 89
imp 696 3945
imp 3946 89
imp 3942 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
spec 3950 5 1016
imp 329 3640
imp 299 3543
all 3955
imp 3650 3570
all 3957
all 3958
spec 368 122 1016
spec 3959 17 3960
spec 3956 5 3961
spec 3954 1 3962
mp 364 3963 1016
mp 336 3953 3964
intro 3965
mp 3952 1016 3966
intro 3967
gen 3968
mp 443 1016 3969
intro 3970
dne 3971
mp 3941 1016 3972
intro 3973
gen 3974
mp 446 3940 3975
intro 3976
dne 3977
mp 662 1016 3978
intro 3979
imp 201 805
* 5 0
+ 3982 1
= 3983 17
imp 3984 89
imp 251 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 245 3990
imp 3991 89
imp 3981 3992
imp 3993 89
spec 660 0 1016
intro 2448
mp 3981 1016 3996
imp 245 3110
spec 199 0 1016
spec 3998 1 3999
mp 245 4000 1016
subst 950 1 0 1016 2379
mp 3109 4001 4002
intro 4003
dne 4004
intro 4005
mp 3991 3997 4006
intro 4007
mp 3994 3995 4008
intro 4009
mp 662 1016 4010
intro 4011
mp 202 3980 4012
intro 4013
dne 4014
gen 4015
gen 4016
mp 664 3919 4017
intro 4018
+ 122 69
+ 0 70
= 4020 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
spec 557 1 1016
spec 556 5 4029
+ 137 69
= 4031 4021
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
+ 137 70
= 4020 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
+ 137 158
+ 257 370
= 4047 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
+ 257 158
+ 17 370
= 4056 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 4047 4057
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4064 4071
imp 4055 4072
+ 257 294
= 4074 603
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 4074 594
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 601 4088
imp 4081 4089
all 4090
spec 590 1 1016
spec 589 5 4092
spec 4091 17 4093
spec 4073 0 4094
+ 122 70
= 4031 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 544 4048
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4064 4110
spec 613 1 1016
spec 612 17 4112
spec 4111 5 4113
+ 257 1536
+ 17 1261
= 4115 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 4064
imp 1240 4124
= 370 768
imp 4126 89
all 4127
imp 4128 89
+ 122 1563
+ 17 2075
= 4130 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 601
imp 4129 4139
all 4140
spec 623 1 1016
spec 622 122 4142
spec 4141 17 4143
spec 4125 5 4144
mp 637 1016 1016
intro 4146
intro 4147
mp 639 1016 4148
intro 4149
dne 4150
mp 503 1016 1016
intro 4152
intro 4153
mp 636 4151 4154
intro 4155
dne 4156
mp 503 4145 4157
mp 569 4158 1016
mp 4103 4114 4159
mp 4046 4095 4160
spec 626 1 1016
spec 625 17 4162
mp 499 1016 1016
intro 4164
intro 4165
mp 639 1016 4166
intro 4167
dne 4168
mp 499 4163 4169
mp 4038 4161 4170
mp 4028 4030 4171
mp 408 1016 4172
mp 503 1016 4157
imp 772 499
imp 631 4175
all 4176
imp 4177 89
imp 1240 4178
imp 4179 89
imp 4180 89
imp 834 4181
mp 4180 1016 1016
intro 4183
intro 4184
mp 4182 1016 4185
intro 4186
dne 4187
mp 4177 1016 1016
intro 4189
intro 4190
mp 4179 4188 4191
intro 4192
dne 4193
spec 4176 1 4194
+ 257 69
= 4196 4021
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
spec 556 122 4029
= 4196 4039
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
+ 768 158
= 4212 4048
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
= 4212 4057
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4064 4226
imp 4219 4227
+ 1452 294
= 4229 603
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 4229 594
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 601 4243
imp 4236 4244
all 4245
spec 589 122 4092
spec 4246 17 4247
spec 4228 0 4248
+ 257 70
= 4031 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
spec 4111 122 4113
= 70 768
imp 4259 89
all 4260
imp 4261 89
= 3332 4131
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 4064
imp 4262 4270
= 370 1452
imp 4272 89
all 4273
imp 4274 89
+ 122 2105
+ 17 1991
= 4276 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 601
imp 4275 4285
all 4286
spec 622 137 4142
spec 4287 17 4288
spec 4271 122 4289
mp 631 4290 1016
+ 137 1261
= 4115 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
+ 768 1563
= 4300 4131
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
+ 17 1563
+ 768 2075
= 4308 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4307 4316
+ 17 2105
= 4318 3353
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4284 4325
all 4326
spec 613 137 1016
spec 4327 122 4328
spec 4317 17 4329
mp 4299 4330 1016
mp 3329 4291 4331
mp 4257 4258 4332
mp 4211 4249 4333
mp 499 4163 1016
mp 4038 4334 4335
mp 4203 4204 4336
mp 503 4195 4337
mp 631 4338 1016
intro 4339
intro 4340
gen 4341
mp 642 4174 4342
intro 4343
mp 645 4173 4344
intro 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 654 4019 4352
intro 4353
+ 0 593
= 592 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
+ 17 3471
= 4363 545
imp 4364 89
all 4365
imp 4366 89
spec 4360 0 1016
+ 5 3464
= 4369 4021
spec 4365 1 1016
= 4363 1
= 158 1
+ 0 158
= 1 4374
= 4374 1
+ 0 1359
spec 3 1359 1016
= 4374 2
refl 4021
law 4380
subst 4379 70 1359 2850 4381
subst 4376 4377 1359 4378 4382
subst 4375 4021 1359 4383 4381
subst 4373 1359 4021 4384 2850
= 1 158
refl 70
law 4387
subst 4386 70 5 1016 4388
subst 301 70 4021 4385 4389
+ 5 0
add0 5
law 4392
= 4363 25
refl 4369
law 4395
subst 4394 3464 0 3480 4396
subst 4372 4391 5 4393 4397
subst 4372 5 4021 4390 4398
mp 4370 4371 4399
intro 4400
mp 4367 4368 4401
intro 4402
mp 4362 1016 4403
intro 4404
gen 4405
mp 554 1016 4406
intro 4407
dne 4408
intro 4409
gen 4410
gen 4411
mp 627 4354 4412
intro 4413
+ 122 1261
= 3321 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
+ 137 2075
= 3332 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
+ 768 2105
+ 257 1991
= 4431 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
* 1452 324
+ 257 4440
= 4441 4423
imp 4442 89
all 4443
imp 4444 89
spec 4437 69 1016
* 768 69
+ 137 4447
+ 122 1650
= 4448 4449
spec 4443 70 1016
= 4441 1
* 1446 5
+ 137 4453
* 1453 17
+ 257 4455
= 4456 1
+ 257 1446
= 4458 1
= 3321 1
+ 122 1462
* 1453 5
+ 137 4462
= 4463 1
* 1 1632
+ 4465 122
* 1452 158
+ 137 4467
= 1 4468
= 4468 1
+ 122 4465
+ 1 137
= 138 4472
spec 15 122 1016
spec 4473 4465 4474
= 4468 138
= 4467 1
* 768 1359
* 1452 1615
= 4479 1
* 1 1446
* 5 1453
= 4482 59
spec 2076 17 2077
refl 4481
law 4485
subst 4483 1446 1632 4484 4486
* 1623 17
* 2049 1
* 5 2075
= 4489 4490
spec 85 768 2832
spec 4491 17 4492
* 1261 17
* 1563 122
= 4495 2689
spec 2076 1 2077
refl 4494
law 4498
subst 4496 1261 1623 4497 4499
= 1 4495
spec 2109 1 2110
spec 1654 17 4502
subst 4501 4494 4478 4503 4499
subst 4480 4494 4488 4500 4504
subst 4480 4488 4481 4493 4505
subst 4480 4481 4465 4487 4506
= 4467 2075
refl 1650
law 4509
subst 4508 70 1359 2850 4510
subst 4477 4478 4465 4507 4511
refl 4449
law 4513
subst 4476 1650 4465 4512 4514
subst 4470 4471 4466 4475 4515
subst 4469 4449 4466 4516 4514
= 4463 138
= 4462 1
* 122 1452
* 4520 5
= 4521 1
* 17 1623
* 122 2049
= 4524 1
* 1359 768
spec 2861 768 2862
* 70 768
* 158 1452
= 4529 2059
refl 4528
law 4531
subst 4530 70 1359 2850 4532
= 1 4529
spec 1638 768 2870
subst 4534 4528 4523 4535 4532
subst 4525 4528 4526 4533 4536
subst 4525 4526 4465 4527 4537
* 122 1563
= 4539 370
refl 1634
law 4541
subst 4540 1261 1623 4497 4542
* 4520 1
* 122 2075
= 4544 4545
spec 2005 768 2006
spec 4546 1 4547
subst 4522 1634 4523 4543 4548
subst 4522 4523 4465 4538 4549
= 4462 64
refl 1462
law 4552
subst 4551 1446 1632 4484 4553
subst 4519 1633 4465 4550 4554
refl 4461
law 4556
subst 4518 1462 4465 4555 4557
subst 4464 4471 4466 4475 4558
subst 4464 4466 4449 4517 4559
+ 137 64
= 3321 4561
= 1 1453
refl 1446
law 4564
subst 4563 1446 257 1016 4565
refl 562
law 4567
subst 4562 257 1446 4566 4568
subst 4460 4461 4449 4560 4569
subst 4459 562 4449 4570 1016
+ 257 1359
= 4456 4572
refl 4454
law 4574
subst 4573 1446 257 1016 4575
subst 4457 560 4449 4571 4576
* 5 1632
+ 4578 137
= 1 4456
+ 137 4578
+ 257 1
+ 1 257
= 4582 4583
spec 15 137 1016
spec 4584 4578 4585
= 4456 4582
= 4455 1
* 1632 5
* 4520 17
= 4590 1
* 17 1793
* 122 1817
= 4593 1
* 2363 768
= 2854 2875
spec 1639 17 1640
spec 4596 768 4597
* 69 768
* 324 1452
= 4600 2059
spec 2848 5 2849
refl 4599
law 4603
subst 4601 69 2363 4602 4604
= 1 4600
= 745 2811
spec 2005 5 2006
spec 4607 768 4608
subst 4606 4599 4592 4609 4604
subst 4594 4599 4595 4605 4610
subst 4594 4595 4578 4598 4611
* 17 1536
* 122 1964
= 4614 370
refl 4613
law 4616
subst 4615 1536 1793 2078 4617
spec 4546 5 4547
subst 4591 4613 4592 4618 4619
subst 4591 4592 4578 4612 4620
= 4455 1359
refl 4453
law 4623
subst 4622 1446 1632 4484 4624
subst 4588 4589 4578 4621 4625
subst 4587 4453 4578 4626 4575
subst 4457 4581 4579 4586 4627
subst 4580 4454 4579 4628 4575
= 4441 4582
= 4440 1
* 768 2363
* 1452 792
= 4633 1
* 5 1446
* 17 1453
= 4636 70
refl 4635
law 4638
subst 4637 1446 1632 4484 4639
* 1793 17
spec 2092 17 2093
* 1536 17
* 1964 122
= 4644 2689
refl 4643
law 4646
subst 4645 1536 1793 2078 4647
= 1 4644
spec 2104 17 2111
subst 4649 4643 4632 4650 4647
subst 4634 4643 4641 4648 4651
subst 4634 4641 4635 4642 4652
subst 4634 4635 4578 4640 4653
= 4440 2075
refl 4447
law 4656
subst 4655 69 2363 4602 4657
subst 4631 4632 4578 4654 4658
refl 4448
law 4660
subst 4630 4447 4578 4659 4661
subst 4452 4581 4579 4586 4662
subst 4452 4579 4454 4629 4663
subst 4452 4454 4449 4577 4664
mp 4450 4451 4665
intro 4666
mp 4445 4446 4667
intro 4668
mp 4439 1016 4669
intro 4670
gen 4671
mp 565 1016 4672
intro 4673
dne 4674
mp 4430 1016 4675
intro 4676
gen 4677
mp 568 1016 4678
intro 4679
dne 4680
mp 4422 1016 4681
intro 4682
gen 4683
mp 617 1016 4684
intro 4685
dne 4686
intro 4687
intro 4688
gen 4689
gen 4690
gen 4691
gen 4692
mp 624 4414 4693
intro 4694
spec 3327 1 1016
= 594 592
spec 3315 5 1016
+ 137 1000
= 1 4699
refl 592
law 4701
subst 4700 592 594 1016 4702
mp 4697 4698 4703
intro 4704
mp 3317 4696 4705
intro 4706
mp 3329 1016 4707
intro 4708
gen 4709
mp 597 1016 4710
intro 4711
dne 4712
mp 3320 1016 4713
intro 4714
gen 4715
mp 600 1016 4716
intro 4717
dne 4718
intro 4719
gen 4720
gen 4721
gen 4722
mp 614 4695 4723
intro 4724
= 4115 4415
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 4300 4423
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
+ 1452 2105
= 4740 4432
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
+ 1803 2017
* 1837 1
+ 768 4749
= 4748 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
* 1803 143
+ 1452 4758
= 4759 4432
imp 4760 89
all 4761
imp 4762 89
spec 4755 145 1016
* 1452 145
+ 768 4765
* 1452 25
+ 137 4767
= 4766 4768
spec 4761 25 1016
= 4759 1
+ 768 1453
+ 4772 1563
* 1803 137
+ 1452 4774
+ 4775 2057
= 4776 1
+ 257 1964
+ 4778 1563
+ 768 1972
+ 4780 2057
= 4781 1
+ 3332 1964
+ 768 2057
+ 4784 1972
= 4785 1
+ 4423 1964
+ 257 2105
+ 4788 1972
= 4789 1
+ 1817 137
+ 2059 4791
* 1803 145
+ 257 4793
= 1 4794
= 4794 1
+ 2059 1817
+ 137 4797
* 5 1803
+ 4799 1983
+ 257 4800
= 4801 1
+ 137 1817
+ 2059 4803
+ 257 1983
+ 4799 4805
+ 4799 1
= 4806 4807
spec 4584 1817 4585
refl 4804
law 4810
subst 4808 4803 4791 4809 4811
+ 257 4807
+ 4799 4582
= 4813 4814
+ 768 8
+ 768 1
+ 5 4817
= 4816 4818
all 4819
spec 34 137 1016
spec 4820 2059 4821
spec 4815 1817 4822
subst 4802 4804 4792 4812 4823
= 4794 4582
= 4793 1
* 1452 42
+ 5 122
* 1803 4828
= 4829 1
+ 2075 1964
+ 2105 1972
= 4832 1
+ 2059 1964
+ 4799 1972
= 4835 4807
refl 4834
law 4837
subst 4836 1964 1817 2010 4838
+ 1 1972
= 4832 4840
spec 1993 1 1994
refl 4831
law 4843
subst 4841 2075 2059 4842 4844
subst 4833 4834 4797 4839 4845
* 1803 8
+ 2105 1991
= 4847 4848
* 1837 8
+ 2017 4749
= 4850 4851
all 4852
spec 74 1452 1016
spec 4853 1 4854
spec 4849 17 4855
subst 4830 4831 4797 4846 4856
= 4793 1991
+ 1 122
= 123 4859
spec 15 17 1016
spec 4860 1 4861
refl 4767
law 4863
subst 4858 25 42 4862 4864
subst 4826 4827 4797 4857 4865
refl 4768
law 4867
subst 4825 4767 4797 4866 4868
subst 4796 4798 4792 4824 4869
subst 4795 4768 4792 4870 4868
+ 2059 137
+ 4872 1817
+ 4799 257
+ 4874 1983
= 4875 1
+ 4874 1
= 4877 4814
+ 1882 5
+ 4879 1
+ 1882 8
= 4880 4881
all 4882
spec 23 2059 1016
spec 4883 137 4884
spec 4878 1817 4885
subst 4876 4804 4792 4812 4886
+ 4872 1964
+ 4874 1972
= 4889 4877
refl 4888
law 4891
subst 4890 1964 1817 2010 4892
= 4789 4840
= 4788 1
+ 137 2059
spec 4584 2059 4585
= 4788 4582
refl 4423
law 4899
subst 4898 2075 2059 4842 4900
subst 4895 4896 4872 4897 4901
refl 4787
law 4903
subst 4894 4423 4872 4902 4904
subst 4790 4888 4873 4893 4905
subst 4790 4873 4792 4887 4906
subst 4790 4792 4768 4871 4907
= 4785 4840
refl 4783
law 4910
subst 4909 3332 4423 1016 4911
subst 4786 4787 4768 4908 4912
+ 1817 257
+ 2049 4914
= 1 4785
+ 2049 257
+ 4917 1817
+ 1851 768
+ 4919 1983
= 4920 1
+ 257 1817
+ 2049 4922
+ 768 1983
+ 1851 4924
+ 1851 1
= 4925 4926
+ 1 768
= 4817 4928
spec 15 257 1016
spec 4929 1817 4930
refl 4923
law 4932
subst 4927 4922 4914 4931 4933
+ 4919 1
+ 1851 4817
= 4935 4936
* 122 1837
+ 4938 5
+ 4939 1
+ 4938 8
= 4940 4941
all 4942
spec 23 2049 1016
spec 4943 257 4944
spec 4937 1817 4945
subst 4921 4923 4915 4934 4946
+ 4917 1964
+ 4919 1972
= 4949 4935
refl 4948
law 4951
subst 4950 1964 1817 2010 4952
= 4784 1
+ 257 2049
spec 4929 2049 4930
= 4784 4817
refl 3332
law 4958
subst 4957 1563 2049 2061 4959
subst 4954 4955 4917 4956 4960
subst 4909 3332 4917 4961 4911
subst 4786 4948 4918 4953 4962
subst 4786 4918 4915 4947 4963
subst 4916 4783 4915 4964 4911
+ 4914 2049
+ 1983 768
+ 4967 1851
= 4968 1
+ 1817 4917
+ 1983 4926
+ 1983 1
+ 1851 4972
= 4971 4973
* 137 1837
+ 4975 8
+ 4975 1
+ 5 4977
= 4976 4978
all 4979
spec 34 1817 1016
spec 4980 2049 4981
spec 4974 257 4982
+ 1817 4955
+ 768 1851
+ 1983 4985
= 4986 4972
refl 4984
law 4988
subst 4987 4955 4917 4956 4989
+ 4967 1
+ 1983 4817
= 4991 4992
+ 4975 5
+ 4994 1
= 4995 4976
all 4996
spec 23 1817 1016
spec 4997 257 4998
spec 4993 2049 4999
subst 4969 4984 4970 4990 5000
subst 4969 4970 4915 4983 5001
+ 4914 1563
+ 4967 2057
= 5004 4991
refl 5003
law 5006
subst 5005 1563 2049 2061 5007
+ 1 2057
= 4781 5009
= 4780 1
= 4780 4817
refl 4778
law 5013
subst 5012 1964 1817 2010 5014
subst 5011 4922 4914 4931 5015
refl 4779
law 5017
subst 5010 4778 4914 5016 5018
subst 4782 5003 4966 5008 5019
subst 4782 4966 4915 5002 5020
subst 4782 4915 4783 4965 5021
subst 4782 4783 4768 4913 5022
= 4776 5009
refl 4773
law 5025
subst 5024 4772 4778 1016 5026
subst 4777 4779 4768 5023 5027
+ 4520 768
+ 2049 5029
= 1 4776
+ 5029 2049
* 137 1803
+ 5033 1452
+ 5034 1851
= 5035 1
+ 2049 768
+ 4520 5037
+ 5033 4926
+ 5033 1
+ 1851 5040
= 5039 5041
* 257 1837
+ 5043 8
+ 5043 1
+ 5 5045
= 5044 5046
all 5047
spec 34 4520 1016
spec 5048 2049 5049
spec 5042 768 5050
+ 768 2049
+ 4520 5052
+ 1452 1851
+ 5033 5054
= 5055 5040
+ 1452 1
+ 1 1452
= 5057 5058
spec 15 768 1016
spec 5059 2049 5060
refl 5053
law 5062
subst 5056 5052 5037 5061 5063
+ 5034 1
+ 5033 5057
= 5065 5066
+ 5043 5
+ 5068 1
= 5069 5044
all 5070
spec 23 4520 1016
spec 5071 768 5072
spec 5067 2049 5073
subst 5036 5053 5038 5064 5074
subst 5036 5038 5030 5051 5075
+ 5029 1563
+ 5034 2057
= 5078 5065
refl 5077
law 5080
subst 5079 1563 2049 2061 5081
= 4775 1
+ 768 4520
spec 5059 4520 5060
= 4775 5057
spec 1993 122 1994
refl 4772
law 5088
subst 5086 1453 4520 5087 5089
subst 5083 5084 5029 5085 5090
subst 5024 4772 5029 5091 5026
subst 4777 5077 5032 5082 5092
subst 4777 5032 5030 5076 5093
subst 5031 4773 5030 5094 5026
+ 2049 4520
+ 768 5096
+ 1851 5033
+ 1452 5098
= 5099 1
+ 2049 5084
+ 1452 5033
+ 1851 5102
= 5103 4926
refl 5101
law 5105
subst 5104 5084 5029 5085 5106
+ 1452 4926
+ 1851 5057
= 5108 5109
+ 1803 8
+ 1803 1
+ 5 5112
= 5111 5113
all 5114
spec 34 768 1016
spec 5115 2049 5116
spec 5110 4520 5117
subst 5100 5101 5030 5107 5118
= 4759 5057
= 4758 1
* 1452 4828
+ 17 137
* 1803 5123
= 5124 1
+ 1563 1453
+ 2057 4774
= 5127 1
+ 2049 1453
+ 1851 4774
= 5130 4926
refl 5129
law 5132
subst 5131 1453 4520 5087 5133
+ 1 4774
= 5127 5135
refl 5126
law 5137
subst 5136 1563 2049 2061 5138
subst 5128 5129 5096 5134 5139
* 1803 25
+ 2057 1991
= 5141 5142
spec 4853 5 4854
spec 5143 122 5144
subst 5125 5126 5096 5140 5145
= 4758 1991
spec 4473 5 4474
refl 4765
law 5149
subst 5147 145 4828 5148 5150
subst 5121 5122 5096 5146 5151
refl 4766
law 5153
subst 5120 4765 5096 5152 5154
subst 4771 5097 5030 5119 5155
subst 4771 5030 4773 5095 5156
subst 4771 4773 4768 5028 5157
mp 4769 4770 5158
intro 5159
mp 4763 4764 5160
intro 5161
mp 4757 1016 5162
intro 5163
gen 5164
mp 4426 1016 5165
intro 5166
dne 5167
mp 4747 1016 5168
intro 5169
gen 5170
mp 4429 1016 5171
intro 5172
dne 5173
mp 4739 1016 5174
intro 5175
gen 5176
mp 565 1016 5177
intro 5178
dne 5179
mp 4732 1016 5180
intro 5181
gen 5182
mp 568 1016 5183
intro 5184
dne 5185
intro 5186
intro 5187
gen 5188
gen 5189
gen 5190
gen 5191
mp 591 4725 5192
intro 5193
+ 122 156
= 593 5195
imp 5196 89
all 5197
imp 5198 89
= 593 156
imp 5200 89
all 5201
imp 5202 89
+ 137 5
= 561 5204
imp 5205 89
all 5206
imp 5207 89
= 561 137
imp 5209 89
all 5210
imp 5211 89
imp 5208 5212
imp 866 5213
= 1261 18
imp 5215 89
all 5216
imp 5217 89
imp 5218 1525
imp 1265 5219
all 5220
spec 542 122 1016
spec 5221 17 5222
spec 5214 158 5223
= 158 158
spec 5201 5 1016
refl 158
law 5227
mp 5225 5226 5228
intro 5229
mp 5203 5224 5230
= 370 544
spec 5197 1 1016
= 294 1
= 1 5195
refl 544
law 5236
subst 5235 544 545 1016 5237
+ 0 294
= 1 5239
= 5239 1
+ 0 2689
spec 3 2689 1016
= 5239 2
refl 545
law 5245
subst 5244 370 2689 2837 5246
subst 5241 5242 2689 5243 5247
subst 5240 545 2689 5248 5246
subst 5234 2689 545 5249 2837
subst 5234 545 544 5238 5250
mp 5232 5233 5251
intro 5252
mp 5199 5231 5253
mp 618 1016 5254
intro 5255
gen 5256
mp 548 1016 5257
intro 5258
dne 5259
mp 374 1016 5260
intro 5261
gen 5262
mp 551 1016 5263
intro 5264
dne 5265
intro 5266
gen 5267
gen 5268
mp 558 5194 5269
intro 5270
+ 5 17
= 370 5272
imp 5273 89
all 5274
imp 5275 89
= 593 18
imp 5277 89
all 5278
imp 5279 89
imp 5280 862
imp 1699 5281
= 561 18
imp 5283 89
all 5284
imp 5285 89
imp 5286 866
imp 1436 5287
all 5288
spec 537 17 1016
spec 5289 1 5290
spec 5282 5 5291
mp 533 5292 1016
spec 3604 1 3605
subst 862 8 13 5294 1016
mp 5276 5293 5295
intro 5296
intro 5297
gen 5298
gen 5299
gen 5300
mp 543 5271 5301
intro 5302
+ 122 17
= 593 5304
imp 5305 89
all 5306
+ 137 122
+ 5308 1
= 5309 137
imp 5310 89
all 5311
imp 5312 89
subst 451 17 0 1016 1144
spec 102 137 1016
subst 1265 0 17 5314 5315
intro 5316
= 123 0
imp 5318 89
all 5319
imp 5320 89
spec 403 17 1016
+ 122 137
+ 5323 1
+ 0 137
= 5324 5325
imp 5326 89
all 5327
imp 5328 89
+ 5204 1
+ 0 5
= 5330 5331
imp 5332 89
all 5333
imp 5334 89
= 138 0
imp 5336 89
all 5337
imp 5338 89
imp 5335 5339
+ 257 5
+ 5341 1
= 5342 18
imp 5343 89
all 5344
imp 5345 89
= 4582 17
imp 5347 89
all 5348
imp 5349 89
imp 5346 5350
all 5351
spec 176 17 1016
spec 5352 0 5353
spec 5340 122 5354
= 5309 5325
imp 5356 89
all 5357
imp 5358 89
= 5324 5308
imp 5360 89
all 5361
imp 5362 89
+ 137 257
+ 5364 1
+ 257 137
= 5365 5366
imp 5367 89
all 5368
imp 5369 89
+ 5366 1
= 5371 5
imp 5372 89
all 5373
imp 5374 89
= 5365 5
imp 5376 89
all 5377
imp 5378 89
imp 5375 5379
imp 5370 5380
+ 0 122
+ 257 768
+ 5383 1
= 5384 17
imp 5385 89
all 5386
imp 5387 89
= 5384 5
imp 5389 89
all 5390
imp 5391 89
imp 118 5392
imp 5388 5393
all 5394
+ 17 122
spec 135 5396 1016
spec 5395 5304 5397
spec 5381 5382 5398
= 5396 5304
= 5323 1
imp 5401 5379
spec 120 5396 1016
spec 5402 5304 5403
= 1 5308
spec 4473 17 4474
refl 5304
law 5407
subst 5405 5304 5396 5406 5408
mp 5400 5404 5409
mp 5363 5399 5410
= 138 5325
imp 5412 89
all 5413
imp 5414 89
= 5371 257
imp 5416 89
all 5417
imp 5418 89
= 4582 5
imp 5420 89
all 5421
imp 5422 89
imp 5423 5375
imp 5419 5424
+ 768 257
+ 5426 1
= 5427 17
imp 5428 89
all 5429
imp 5430 89
= 5427 5
imp 5432 89
all 5433
imp 5434 89
imp 118 5435
imp 5431 5436
all 5437
spec 135 5304 1016
spec 5438 122 5439
spec 5425 5382 5440
mp 5313 5441 1016
= 122 5382
= 137 1
imp 5444 5423
spec 120 122 1016
spec 5445 5382 5446
= 1 5325
spec 3 122 1016
refl 5382
law 5450
subst 5448 5382 122 5449 5451
mp 5443 5447 5452
mp 5415 5442 5453
mp 5359 5411 5454
mp 5329 5355 5455
mp 5321 5322 5456
mp 313 5317 5457
intro 5458
= 1508 137
imp 5460 89
all 5461
imp 5462 89
= 5309 559
imp 5464 89
all 5465
imp 5466 89
= 5371 1446
imp 5468 89
all 5469
imp 5470 89
+ 1446 1
= 5472 5
imp 5473 89
all 5474
imp 5475 89
imp 5476 5375
imp 5471 5477
spec 5438 593 5439
spec 5478 122 5479
= 5304 593
= 5308 1
imp 5482 5375
spec 120 5304 1016
spec 5483 593 5484
= 1 559
refl 593
law 5487
subst 5486 593 5304 1016 5488
mp 5481 5485 5489
mp 5467 5480 5490
= 3532 137
imp 5492 89
all 5493
imp 5494 89
= 1508 1000
imp 5496 89
all 5497
imp 5498 89
= 5472 1708
imp 5500 89
all 5501
imp 5502 89
+ 1708 1
= 5504 5
imp 5505 89
all 5506
imp 5507 89
imp 5508 5476
imp 5503 5509
+ 1453 1
= 5511 17
imp 5512 89
all 5513
imp 5514 89
= 5511 5
imp 5516 89
all 5517
imp 5518 89
imp 118 5519
imp 5515 5520
all 5521
spec 135 593 1016
spec 5522 294 5523
spec 5510 122 5524
= 4582 257
imp 5526 89
all 5527
imp 5528 89
= 4817 768
imp 5530 89
all 5531
imp 5532 89
= 5472 1536
imp 5534 89
all 5535
imp 5536 89
imp 118 5537
imp 5533 5538
= 5057 1452
imp 5540 89
all 5541
imp 5542 89
+ 1964 1
= 5544 1563
imp 5545 89
all 5546
imp 5547 89
imp 118 5548
imp 5543 5549
all 5550
= 5112 122
imp 5552 89
all 5553
imp 5554 89
+ 2057 1
= 5556 158
imp 5557 89
all 5558
imp 5559 89
imp 118 5560
imp 5555 5561
all 5562
all 5563
spec 167 137 1016
spec 5564 137 5565
spec 5551 1 5566
spec 5539 5 5567
spec 107 137 1016
mp 5529 5568 5569
imp 131 89
= 8 122
imp 5572 89
all 5573
imp 5574 89
imp 5571 5575
spec 216 5 1016
spec 5576 1 5577
mp 210 5578 1016
mp 214 5570 5579
mp 5499 5525 5580
= 1000 1
imp 5582 5508
spec 120 294 1016
spec 5583 122 5584
mp 1945 5585 1016
mp 5495 5581 5586
mp 5463 5491 5587
mp 5313 5459 5588
mp 2911 1016 5589
intro 5590
= 1261 137
imp 5592 89
all 5593
imp 5594 89
spec 5593 1 1016
= 3313 5308
+ 1 1536
= 5598 4472
= 1536 137
imp 5599 5600
+ 1 1964
= 5602 13
= 1964 5
imp 5603 5604
all 5605
spec 46 561 1016
spec 5606 122 5607
spec 5601 137 5608
= 4115 1
+ 1000 561
+ 1708 1536
= 5612 1
* 257 25
* 768 145
= 5615 1
= 5615 1261
refl 5614
law 5618
subst 5617 25 5 1016 5619
subst 5616 559 5308 1016 5620
= 1 5615
* 768 123
+ 1708 1261
= 5623 5624
* 1452 8
+ 1563 2075
= 5626 5627
all 5628
spec 74 257 1016
spec 5629 17 5630
spec 5625 1 5631
subst 5622 5614 5611 5632 5619
subst 5613 5614 5308 5621 5633
= 4115 5598
= 1 1708
refl 1000
law 5637
subst 5636 1000 137 1016 5638
refl 3313
law 5640
subst 5635 137 1000 5639 5641
subst 5610 5611 5308 5634 5642
mp 5597 5609 5643
mp 2908 5596 5644
intro 5645
mp 5595 1016 5646
intro 5647
gen 5648
mp 117 1016 5649
intro 5650
dne 5651
mp 2911 1016 5652
intro 5653
mp 210 5591 5654
intro 5655
dne 5656
mp 2911 1016 5657
intro 5658
gen 5659
mp 5307 1016 5660
intro 5661
dne 5662
mp 1699 1016 5663
intro 5664
gen 5665
mp 373 1016 5666
intro 5667
dne 5668
intro 5669
intro 5670
gen 5671
gen 5672
gen 5673
mp 538 5303 5674
intro 5675
mp 509 1016 1016
intro 5677
intro 5678
mp 511 1016 5679
intro 5680
dne 5681
mp 408 1016 1016
intro 5683
intro 5684
mp 508 5682 5685
intro 5686
dne 5687
mp 408 1016 5688
mp 511 1016 4166
intro 5690
dne 5691
mp 499 1016 5692
mp 841 1016 1016
intro 5694
intro 5695
mp 843 1426 5696
intro 5697
dne 5698
spec 840 1 5699
mp 503 5700 1016
mp 499 5701 1016
intro 5702
intro 5703
gen 5704
mp 515 5693 5705
intro 5706
mp 518 5689 5707
intro 5708
intro 5709
gen 5710
gen 5711
gen 5712
mp 525 5676 5713
intro 5714
+ 17 51
+ 5716 1
+ 5 51
= 5717 5718
imp 5719 89
all 5720
imp 5721 89
= 5330 18
imp 5723 89
all 5724
imp 5725 89
= 138 17
imp 5727 89
all 5728
imp 5729 89
imp 5726 5730
all 5731
spec 176 5 1016
spec 5732 1 5733
spec 174 51 5734
= 179 5718
imp 5736 89
all 5737
imp 5738 89
= 5717 178
imp 5740 89
all 5741
imp 5742 89
+ 122 51
+ 5744 1
= 5745 278
imp 5746 89
all 5747
imp 5748 89
= 5745 5
imp 5750 89
all 5751
imp 5752 89
imp 3090 5753
imp 5749 5754
+ 1 51
+ 137 51
+ 5757 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 5758 5
imp 5763 89
all 5764
imp 5765 89
imp 118 5766
imp 5762 5767
all 5768
spec 135 5718 1016
spec 5769 6 5770
spec 5755 5756 5771
= 5718 6
= 5716 1
imp 5774 5753
spec 120 5718 1016
spec 5775 6 5776
+ 51 5
= 1 178
= 178 1
spec 3604 51 3605
= 1 5716
s 4391
+ 17 0
s 5784
= 5785 203
refl 5783
law 5787
subst 5786 4391 5 4393 5788
addS 5 0
law 5790
subst 5774 5783 6 5789 5791
refl 5718
law 5793
subst 5782 5718 6 5792 5794
subst 5780 5718 5778 5781 5795
refl 6
law 5797
subst 5779 6 5778 5796 5798
subst 5774 5778 6 5799 5781
mp 5773 5777 5800
mp 5743 5772 5801
= 7 5718
imp 5803 89
all 5804
imp 5805 89
= 279 178
imp 5807 89
all 5808
imp 5809 89
imp 196 3090
imp 5810 5811
= 256 17
imp 5813 89
all 5814
imp 5815 89
= 256 5
imp 5817 89
all 5818
imp 5819 89
imp 118 5820
imp 5816 5821
all 5822
spec 135 6 1016
spec 5823 203 5824
spec 5812 5756 5825
mp 183 5826 1016
= 203 5756
= 6 1
imp 5829 196
spec 120 203 1016
spec 5830 5756 5831
= 1 5718
spec 15 1 1016
spec 14 51 5834
refl 5756
law 5836
subst 5833 5756 241 5835 5837
= 5718 1
s 1369
= 5783 203
add0 1
law 5842
refl 5840
law 5844
subst 5841 1369 1 5843 5845
addS 1 0
law 5847
subst 5839 5840 203 5846 5848
subst 5833 5756 203 5849 5837
subst 5829 5756 241 5835 5850
subst 5829 241 5756 5838 5851
mp 5828 5832 5852
mp 5806 5827 5853
mp 5739 5802 5854
mp 5722 5735 5855
intro 5856
gen 5857
gen 5858
mp 495 5715 5859
intro 5860
imp 464 89
all 5862
imp 5863 89
imp 3528 89
all 5865
imp 5866 89
spec 5865 1 1016
imp 329 3528
imp 299 3556
all 5870
imp 3650 3583
all 5872
all 5873
spec 468 122 1016
spec 5874 17 5875
spec 5871 5 5876
spec 5869 1 5877
mp 364 5878 1016
mp 464 5868 5879
intro 5880
mp 5867 1016 5881
intro 5882
gen 5883
mp 443 1016 5884
intro 5885
dne 5886
mp 5864 1016 5887
intro 5888
gen 5889
mp 446 3940 5890
intro 5891
dne 5892
mp 490 1016 5893
intro 5894
= 5 5
imp 201 5896
+ 59 17
= 5898 17
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 196 5903
imp 5904 89
imp 245 5905
imp 5906 89
imp 5897 5907
imp 5908 89
spec 488 5 1016
intro 1105
mp 5897 1016 5911
mp 5906 5912 4006
intro 5913
mp 5909 5910 5914
intro 5915
mp 490 1016 5916
intro 5917
mp 202 5895 5918
intro 5919
dne 5920
gen 5921
gen 5922
mp 492 5861 5923
intro 5924
spec 3998 17 3999
= 241 178
imp 5927 89
all 5928
imp 5929 89
imp 196 245
imp 5930 5931
imp 118 245
imp 475 5933
all 5934
spec 135 51 1016
spec 5935 203 5936
spec 5932 17 5937
imp 112 422
spec 185 0 1016
spec 5939 1 5940
mp 112 5941 3934
mp 422 5938 5942
mp 363 1016 3124
intro 5944
dne 5945
mp 359 5943 5946
mp 319 5926 5947
mp 3103 5948 5314
intro 5949
dne 5950
intro 5951
mp 452 1016 5952
mp 359 1016 5946
spec 455 5 1016
mp 363 1016 3665
intro 5956
dne 5957
mp 361 5955 5958
intro 5959
mp 457 5954 5960
intro 5961
intro 5962
mp 461 5953 5963
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
mp 469 5925 5970
intro 5971
spec 246 1 1016
mp 245 5973 1016
imp 345 89
all 5975
imp 5976 89
imp 3444 89
all 5978
imp 5979 89
subst 470 5 203 1016 1105
= 7 178
imp 5982 89
all 5983
imp 5984 89
* 178 1
+ 5986 5
= 5987 137
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
imp 5994 89
all 5995
spec 440 1 1016
spec 439 17 5997
* 278 5
+ 5999 1
= 6000 257
imp 6001 89
imp 3070 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
= 7 258
imp 6011 89
all 6012
imp 6013 89
+ 263 1
= 6015 768
imp 6016 89
imp 6014 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
spec 6023 1 1016
= 179 278
imp 6027 89
all 6028
imp 6029 89
imp 6030 5989
imp 6031 89
spec 6005 5 1016
mp 6030 1016 1016
mp 5988 6034 1016
intro 6035
mp 6032 6033 6036
intro 6037
mp 6007 6026 6038
intro 6039
mp 6025 1016 6040
intro 6041
gen 6042
mp 5990 1016 6043
intro 6044
dne 6045
intro 6046
mp 5991 1016 1016
intro 6048
intro 6049
mp 5993 1016 6050
intro 6051
dne 6052
mp 5991 6047 6053
intro 6054
mp 5985 1016 1016
intro 6056
intro 6057
mp 5993 1016 6058
intro 6059
dne 6060
mp 5985 6055 6061
intro 6062
mp 5994 6063 1016
mp 6010 1016 6064
intro 6065
gen 6066
mp 5996 5998 6067
intro 6068
dne 6069
subst 5980 203 5 5981 6070
mp 5977 1016 6071
intro 6072
gen 6073
mp 206 5974 6074
intro 6075
dne 6076
intro 6077
gen 6078
gen 6079
mp 450 5972 6080
intro 6081
= 429 178
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 427 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 439 6092
all 6093
= 5987 0
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 5985 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
ind 439
+ 58 0
= 6106 0
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 422 6111
imp 6112 89
spec 6102 0 1016
spec 422 1 1016
mp 422 1016 6115
* 203 0
+ 6117 0
= 6118 0
spec 6108 0 1016
* 6 0
+ 6121 0
= 6122 1
mul0 203
law 6124
add0 6117
law 6126
subst 6123 6117 0 6125 6127
mp 6119 6120 6128
intro 6129
mp 6110 6116 6130
intro 6131
mp 6113 6114 6132
intro 6133
mp 6104 6105 6134
+ 266 5
= 6136 278
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 3070 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
mp 433 1016 1016
intro 6147
intro 6148
mp 435 1016 6149
intro 6150
dne 6151
* 258 1
+ 6153 5
= 6154 255
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6014 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
= 6 278
imp 6165 89
s 178
+ 6167 1
= 6168 255
imp 6169 89
all 6170
imp 6171 89
+ 266 178
= 6173 278
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
spec 6162 6 1016
= 179 255
imp 6182 89
all 6183
imp 6184 89
imp 5780 89
s 278
+ 6187 1
= 6188 5
imp 6189 89
all 6190
imp 6191 89
imp 6186 6192
imp 3090 6193
spec 220 6 1016
spec 6194 278 6195
mp 6185 6196 1016
mp 6166 6197 1016
mp 6172 1016 6198
+ 428 6
= 6200 178
spec 6175 1 1016
+ 263 178
= 6203 1
s 429
+ 263 17
s 6206
= 6207 203
refl 6205
law 6209
subst 6208 429 17 1016 6210
addS 428 5
law 6212
subst 6204 6205 178 6211 6213
mp 6201 6202 6214
intro 6215
mp 6177 6199 6216
intro 6217
mp 6180 6181 6218
intro 6219
mp 6164 1016 6220
intro 6221
= 241 255
imp 6223 89
all 6224
imp 6225 89
+ 266 0
= 6227 278
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
spec 6162 0 1016
spec 422 122 1016
mp 6226 1016 6236
* 278 203
+ 6238 0
= 6239 178
spec 6229 203 1016
* 255 6
+ 6242 0
= 6243 1
+ 428 278
+ 263 255
= 6246 1
+ 64 1
+ 64 178
= 6248 6249
= 1 255
subst 5779 6 278 1016 5798
refl 278
law 6253
subst 6251 278 6 6252 6254
+ 58 6
refl 6256
law 6257
subst 6250 6 278 6255 6258
subst 6247 6200 178 6214 6259
mulS 278 1
law 6261
add0 6238
law 6263
subst 6244 6238 6245 6262 6264
subst 6244 6245 178 6260 6265
mp 6240 6241 6266
intro 6267
mp 6231 6237 6268
intro 6269
mp 6234 6235 6270
intro 6271
mp 6164 1016 6272
intro 6273
mp 6166 6222 6274
intro 6275
dne 6276
mp 6164 1016 6277
intro 6278
gen 6279
mp 432 6152 6280
intro 6281
dne 6282
intro 6283
mp 427 1016 1016
intro 6285
intro 6286
mp 435 1016 6287
intro 6288
dne 6289
mp 427 6284 6290
mp 6146 1016 6291
intro 6292
gen 6293
mp 438 1016 6294
intro 6295
dne 6296
intro 6297
gen 6298
mp 6094 6135 6299
gen 6300
mp 441 6082 6301
intro 6302
gen 5942
mp 423 6303 6304
intro 6305
mp 102 1016 2697
spec 92 1 1016
mp 92 1016 6308
intro 1016
intro 6310
gen 6311
mp 411 6309 6312
intro 6313
mp 414 6307 6314
intro 6315
gen 6316
mp 418 6306 6317
intro 6318
spec 224 1 1016
spec 223 0 6320
mp 402 6321 1016
mp 112 6322 3934
intro 6323
gen 6324
mp 404 6319 6325
intro 6326
= 593 324
imp 6328 89
all 6329
imp 6330 89
* 122 64
= 6332 69
spec 6329 64 1016
* 137 2363
= 6335 1
* 370 5
* 294 17
= 6338 1359
refl 6337
law 6340
subst 6339 370 17 1016 6341
= 1 6338
spec 2004 5 2842
subst 6343 6337 6332 6344 6341
subst 6336 6337 69 6342 6345
mp 6333 6334 6346
intro 6347
mp 6331 1016 6348
intro 6349
gen 6350
mp 373 1016 6351
intro 6352
dne 6353
intro 6354
gen 6355
gen 6356
gen 6357
mp 399 6327 6358
intro 6359
= 156 1
= 156 593
= 295 122
imp 6363 89
imp 293 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 696 6369
imp 6370 89
imp 3942 6371
imp 6372 89
= 157 122
imp 6374 89
imp 293 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 696 6380
imp 6381 89
imp 3504 6382
imp 6383 89
imp 1498 313
+ 1249 1
= 6386 137
imp 6387 89
imp 1507 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 1503 6393
imp 6394 89
imp 6385 6395
imp 6396 89
imp 1507 5461
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 1503 6402
imp 6403 89
imp 1499 6404
imp 6405 89
imp 6406 301
imp 6397 6407
imp 1526 314
= 5472 257
imp 6410 89
imp 1535 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 1531 6416
imp 6417 89
imp 6409 6418
imp 6419 89
= 1537 257
imp 6421 89
imp 1535 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 1531 6427
imp 6428 89
imp 1527 6429
imp 6430 89
imp 6431 114
imp 6420 6432
all 6433
= 325 768
imp 6435 89
imp 323 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 319 6441
imp 6442 89
imp 315 6443
imp 6444 89
= 338 768
imp 6446 89
imp 323 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 319 6452
imp 6453 89
imp 337 6454
imp 6455 89
imp 6456 114
imp 6445 6457
all 6458
all 6459
spec 354 17 1016
spec 6460 122 6461
spec 6434 5 6462
spec 6408 1 6463
mp 6384 6464 1016
+ 370 0
= 6466 17
imp 6467 89
imp 696 6468
imp 6469 89
imp 1507 5493
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 1503 6475
imp 6476 89
imp 3531 6477
imp 6478 89
imp 6366 6479
imp 6399 6420
all 6481
imp 3441 6445
all 6483
all 6484
spec 368 17 1016
spec 6485 122 6486
spec 6482 1 6487
spec 6480 0 6488
= 0 122
imp 6490 89
= 2 137
imp 6492 89
all 6493
imp 6494 89
spec 3112 122 3113
spec 112 122 1016
mp 6495 6496 6497
subst 201 0 122 1016 2448
mp 690 1016 6499
intro 6500
mp 6491 6498 6501
mp 696 1016 6502
+ 294 0
= 6504 1
subst 2643 370 2689 2837 2645
+ 2689 0
add0 2689
law 6508
= 6504 1369
refl 6466
law 6511
subst 6510 370 2689 2837 6512
subst 6505 6507 2689 6509 6513
subst 6505 2689 370 6506 6514
subst 6505 370 17 1016 6515
mp 6467 6503 6516
intro 6517
mp 6470 6489 6518
mp 6373 6465 6519
subst 6362 5 1 6520 5228
subst 6361 370 17 1016 6521
mp 2720 1016 6522
intro 6523
* 0 17
= 6525 1
= 815 1
= 815 64
refl 122
law 6529
subst 1038 122 0 1016 6530
refl 48
law 6532
subst 6528 0 122 6531 6533
subst 6527 370 17 1016 6534
= 1 815
spec 49 1 1016
subst 6536 48 0 6537 6533
subst 6526 0 48 6538 3683
subst 6526 48 17 6535 6539
= 156 1359
subst 6541 122 0 1016 5228
subst 6361 815 17 6540 6542
mp 2720 1016 6543
intro 6544
mp 2632 6524 6545
intro 6546
dne 6547
mp 2720 1016 6548
intro 6549
gen 6550
mp 373 1016 6551
intro 6552
dne 6553
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
mp 391 6360 6559
intro 6560
mp 315 1016 5952
spec 330 1 1016
mp 364 6563 1016
intro 6564
intro 6565
mp 333 6562 6566
intro 6567
intro 6568
gen 6569
gen 6570
gen 6571
gen 6572
mp 369 6561 6573
intro 6574
mp 319 3712 3120
mp 3512 1016 1016
intro 6577
intro 6578
mp 3514 1016 6579
intro 6580
dne 6581
mp 696 6582 6502
= 122 17
imp 6584 197
= 6386 768
imp 6586 89
imp 1507 6587
imp 6588 89
= 137 122
imp 6590 302
imp 6591 89
imp 6589 6592
imp 3751 6593
spec 3779 17 3835
spec 6594 1 6595
mp 3742 6596 1016
mp 3508 6597 1016
mp 6584 1016 1016
intro 6599
intro 6600
mp 6585 6598 6601
intro 6602
dne 6603
intro 6604
mp 3505 1016 1016
intro 6606
intro 6607
mp 3507 1016 6608
intro 6609
dne 6610
mp 3505 6605 6611
intro 6612
mp 293 1016 1016
intro 6614
intro 6615
mp 3507 1016 6616
intro 6617
dne 6618
mp 293 6613 6619
intro 6620
mp 3508 6621 1016
mp 6584 1016 6622
intro 6623
gen 6624
mp 3510 6583 6625
intro 6626
dne 6627
intro 6628
mp 326 6629 3893
intro 6630
mp 323 6631 3901
intro 6632
mp 329 6633 1016
mp 37 1016 6634
intro 6635
gen 6636
mp 331 6576 6637
intro 6638
dne 6639
mp 114 1016 6640
intro 6641
mp 337 1016 1016
intro 6643
intro 6644
mp 348 1016 6645
intro 6646
dne 6647
mp 313 6648 1016
subst 950 1 0 6649 2379
mp 315 1016 1016
intro 6651
intro 6652
mp 335 1016 6653
intro 6654
dne 6655
mp 313 6656 1016
subst 301 0 1 6650 6657
mp 114 1016 6658
intro 6659
mp 754 6642 6660
intro 6661
dne 6662
intro 6663
intro 6664
gen 6665
gen 6666
gen 6667
gen 6668
mp 355 6575 6669
intro 6670
spec 246 137 1016
= 241 278
imp 6673 89
all 6674
imp 6675 89
imp 5820 245
imp 6226 6677
spec 5935 178 5936
spec 6678 137 6679
spec 5939 17 5940
mp 3108 6681 3115
mp 6676 6680 6682
intro 3848
intro 6684
mp 288 1016 6685
intro 6686
dne 6687
mp 283 6683 6688
mp 1503 6672 6689
= 137 17
imp 300 89
imp 6691 6692
imp 6693 89
= 256 6
imp 6695 89
all 6696
imp 6697 89
* 203 137
+ 6699 122
= 6700 768
imp 6701 89
imp 6698 6702
imp 6703 89
* 203 17
+ 6705 5
= 6706 768
imp 6707 89
imp 183 6708
imp 6709 89
= 123 257
imp 6711 89
all 6712
imp 6713 89
= 4582 122
imp 6715 89
all 6716
imp 6717 89
= 4817 5
imp 6719 89
all 6720
imp 6721 89
= 8 768
imp 6723 89
all 6724
imp 6725 89
= 257 1
imp 6726 6727
imp 6722 6728
spec 224 137 1016
spec 6729 17 6730
* 6 122
+ 6732 17
= 6733 1452
+ 58 137
= 6735 1452
imp 6736 3053
imp 6734 6737
imp 5810 6738
= 256 278
imp 6740 89
all 6741
imp 6742 89
* 178 5
+ 6744 122
= 6745 1803
+ 5986 257
= 6747 1803
imp 6748 214
imp 6746 6749
imp 6743 6750
all 6751
+ 258 1
= 6753 255
imp 6754 89
all 6755
imp 6756 89
+ 5999 137
= 6758 1837
+ 428 17
= 6760 1837
imp 6761 214
imp 6759 6762
imp 6757 6763
all 6764
all 6765
= 264 1868
= 267 1868
imp 6768 214
imp 6767 6769
imp 262 6770
all 6771
all 6772
all 6773
= 264 1896
= 267 1896
imp 6776 214
imp 6775 6777
imp 262 6778
all 6779
all 6780
all 6781
all 6782
spec 276 768 1016
spec 6783 1 6784
spec 6774 5 6785
spec 6766 122 6786
spec 6752 17 6787
spec 6739 137 6788
mp 183 6789 1016
mp 6707 6790 1016
mp 6701 6791 1016
mp 6718 6731 6792
= 6753 178
imp 6794 89
all 6795
imp 6796 89
* 6 257
+ 6798 137
= 6799 1452
+ 58 17
= 6801 1452
imp 6802 6726
imp 6800 6803
imp 6797 6804
s 768
+ 6806 1
= 6807 278
imp 6808 89
all 6809
imp 6810 89
+ 6744 257
= 6812 1803
+ 5986 122
= 6814 1803
imp 6815 214
imp 6813 6816
imp 6811 6817
all 6818
s 1452
+ 6820 1
= 6821 255
imp 6822 89
all 6823
imp 6824 89
+ 5999 768
= 6826 1837
imp 6827 6762
imp 6825 6828
all 6829
all 6830
spec 6774 122 6785
spec 6831 5 6832
spec 6819 137 6833
spec 6805 17 6834
mp 6698 6835 1016
mp 6701 6836 1016
mp 6707 6837 1016
mp 6714 6793 6838
mp 6691 1016 6839
+ 6699 5
= 6700 6841
= 4472 42
imp 6843 6691
= 4583 13
imp 6845 3774
all 6846
spec 46 122 1016
spec 6847 5 6848
spec 6844 6699 6849
= 6799 1
= 1452 1
= 6733 6801
refl 137
law 6854
subst 3544 137 17 6839 6855
refl 6706
law 6857
subst 6853 17 137 6856 6858
= 1 6733
subst 6860 6706 768 1016 6858
subst 6852 6706 6841 6859 6861
subst 6851 768 6841 6862 1016
mp 6842 6850 6863
mp 300 6840 6864
intro 6865
intro 6866
mp 6707 1016 1016
intro 6868
intro 6869
mp 6709 1016 6870
intro 6871
dne 6872
mp 6707 6867 6873
intro 6874
mp 183 1016 1016
intro 6876
intro 6877
mp 6709 1016 6878
intro 6879
dne 6880
mp 183 6875 6881
intro 6882
+ 2689 17
= 6884 1452
imp 6885 89
imp 3090 6886
imp 6887 89
subst 6888 257 203 1016 1016
mp 6710 6883 6889
intro 6890
mp 6701 1016 1016
intro 6892
intro 6893
mp 6703 1016 6894
intro 6895
dne 6896
mp 6701 6891 6897
intro 6898
mp 6698 1016 1016
intro 6900
intro 6901
mp 6703 1016 6902
intro 6903
dne 6904
mp 6698 6899 6905
intro 6906
= 6753 5
imp 6908 89
all 6909
imp 6910 89
+ 1723 137
= 6912 1452
imp 6913 89
imp 6911 6914
imp 6915 89
subst 6916 257 203 1016 1016
mp 6704 6907 6917
mp 6694 1016 6918
intro 6919
gen 6920
mp 1941 6690 6921
intro 6922
dne 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
gen 6929
gen 6930
gen 6931
mp 312 6671 6932
intro 6933
* 258 17
+ 6935 137
s 6936
+ 6937 1
= 6938 6936
imp 6939 89
all 6940
imp 6941 89
spec 191 264 1016
* 258 5
+ 6944 122
+ 6945 1
= 6946 6936
imp 6947 89
all 6948
imp 6949 89
= 6938 6945
imp 6951 89
all 6952
imp 6953 89
* 6806 122
+ 6955 257
s 6956
+ 6957 1
* 6806 17
+ 6959 137
= 6958 6960
imp 6961 89
all 6962
imp 6963 89
+ 6960 1
= 6965 5
imp 6966 89
all 6967
imp 6968 89
= 6958 5
imp 6970 89
all 6971
imp 6972 89
imp 6969 6973
imp 6964 6974
* 6820 137
+ 6976 768
s 6977
+ 6978 1
= 6979 17
imp 6980 89
all 6981
imp 6982 89
= 6979 5
imp 6984 89
all 6985
imp 6986 89
imp 118 6987
imp 6983 6988
all 6989
s 264
spec 135 6991 1016
spec 6990 267 6992
spec 6975 264 6993
+ 6935 258
+ 6995 1
= 6996 6945
imp 6997 89
all 6998
imp 6999 89
= 6938 6995
imp 7001 89
all 7002
imp 7003 89
+ 6955 6806
= 6958 7005
imp 7006 89
all 7007
imp 7008 89
+ 7005 1
= 7010 5
imp 7011 89
all 7012
imp 7013 89
imp 7014 6973
imp 7009 7015
spec 6990 6246 6992
spec 7016 267 7017
+ 6935 255
+ 7019 1
= 7020 6995
imp 7021 89
all 7022
imp 7023 89
= 6938 7019
imp 7025 89
all 7026
imp 7027 89
+ 6955 258
= 6958 7029
imp 7030 89
all 7031
imp 7032 89
+ 7029 1
= 7034 5
imp 7035 89
all 7036
imp 7037 89
imp 7038 6973
imp 7033 7039
+ 263 278
spec 6990 7041 6992
spec 7040 6246 7042
= 6991 7041
= 6937 1
imp 7045 6973
spec 120 6991 1016
spec 7046 7041 7047
= 1 7019
addS 263 122
law 7050
refl 7041
law 7052
subst 7049 7041 6991 7051 7053
mp 7044 7048 7054
mp 7028 7043 7055
+ 6935 1
= 7057 6935
imp 7058 89
all 7059
imp 7060 89
+ 6955 1
= 7062 6955
imp 7063 89
all 7064
imp 7065 89
+ 6955 5
= 7034 7067
imp 7068 89
all 7069
imp 7070 89
imp 6911 7071
imp 7066 7072
+ 6976 1
= 7074 6976
imp 7075 89
all 7076
imp 7077 89
+ 6976 17
+ 7079 1
+ 6976 5
= 7080 7081
imp 7082 89
all 7083
imp 7084 89
imp 118 7085
imp 7078 7086
all 7087
s 1803
* 7089 257
+ 7090 1
= 7091 122
imp 7092 89
all 7093
imp 7094 89
+ 7090 17
+ 7096 1
= 7097 145
imp 7098 89
all 7099
imp 7100 89
imp 118 7101
imp 7095 7102
all 7103
all 7104
spec 154 263 1016
spec 7105 263 7106
spec 7088 278 7107
spec 7073 255 7108
spec 107 263 1016
mp 7061 7109 7110
mp 262 7111 1016
mp 7024 7056 7112
mp 7004 7018 7113
+ 6944 1
= 7115 6945
imp 7116 89
all 7117
imp 7118 89
= 6996 6944
imp 7120 89
all 7121
imp 7122 89
= 7010 6959
imp 7124 89
all 7125
imp 7126 89
+ 6959 1
= 7128 5
imp 7129 89
all 7130
imp 7131 89
imp 7132 7014
imp 7127 7133
+ 6976 6820
+ 7135 1
= 7136 17
imp 7137 89
all 7138
imp 7139 89
= 7136 5
imp 7141 89
all 7142
imp 7143 89
imp 118 7144
imp 7140 7145
all 7146
spec 135 6246 1016
spec 7147 266 7148
spec 7134 267 7149
* 258 178
+ 7151 1
= 7152 6944
imp 7153 89
all 7154
imp 7155 89
= 6996 7151
imp 7157 89
all 7158
imp 7159 89
* 6806 278
= 7010 7161
imp 7162 89
all 7163
imp 7164 89
+ 7161 1
= 7166 5
imp 7167 89
all 7168
imp 7169 89
imp 7170 7014
imp 7165 7171
spec 7147 6242 7148
spec 7172 266 7173
= 6246 6242
= 6995 1
imp 7176 7014
spec 120 6246 1016
spec 7177 6242 7178
= 1 7151
mulS 255 5
law 7181
refl 6242
law 7183
subst 7180 6242 6246 7182 7184
mp 7175 7179 7185
mp 7160 7174 7186
= 6753 258
imp 7188 89
all 7189
imp 7190 89
= 6807 6806
imp 7192 89
all 7193
imp 7194 89
* 6806 5
= 7166 7196
imp 7197 89
all 7198
imp 7199 89
imp 3090 7200
imp 7195 7201
= 6821 6820
imp 7203 89
all 7204
imp 7205 89
* 6820 17
+ 7207 1
* 6820 5
= 7208 7209
imp 7210 89
all 7211
imp 7212 89
imp 118 7213
imp 7206 7214
all 7215
+ 7089 1
= 7217 122
imp 7218 89
all 7219
imp 7220 89
* 7089 17
+ 7222 1
= 7223 158
imp 7224 89
all 7225
imp 7226 89
imp 118 7227
imp 7221 7228
all 7229
all 7230
spec 167 255 1016
spec 7231 255 7232
spec 7216 6 7233
spec 7202 1 7234
spec 107 255 1016
mp 7191 7235 7236
mp 196 7237 1016
mp 7156 7187 7238
mp 7123 7150 7239
= 267 267
spec 7117 17 1016
refl 267
law 7243
mp 7241 7242 7244
intro 7245
mp 7119 7240 7246
mp 7000 7114 7247
mp 6954 6994 7248
= 267 264
= 6945 1
imp 7251 6969
spec 120 267 1016
spec 7252 264 7253
= 1 6936
refl 264
law 7256
subst 7255 264 257 1016 7257
subst 7251 257 264 7258 1016
mp 7250 7254 7259
mp 6950 7249 7260
mp 6942 6943 7261
intro 7262
imp 214 89
spec 253 1 1016
spec 252 5 7265
mp 7264 7266 1016
mp 196 7263 7267
intro 7268
dne 7269
intro 7270
intro 7271
intro 7272
gen 7273
gen 7274
gen 7275
gen 7276
gen 7277
gen 7278
mp 277 6934 7279
intro 7280
imp 950 89
spec 220 1 1016
spec 219 5 7283
mp 214 7284 5579
imp 301 131
spec 120 5 1016
spec 7286 1 7287
subst 950 1 5 1016 2379
mp 114 7288 7289
mp 118 1016 7290
intro 7291
mp 7282 7285 7292
intro 7293
gen 7294
gen 7295
mp 254 7281 7296
intro 7297
spec 208 1 1016
mp 202 7299 4004
intro 7300
gen 7301
mp 247 7298 7302
intro 7303
imp 127 89
= 231 230
= 123 137
imp 7307 89
all 7308
imp 7309 89
= 230 1448
imp 7311 3144
imp 7310 7312
= 1448 231
imp 7314 300
imp 5730 7315
all 7316
spec 236 5 1016
spec 7317 17 7318
spec 7313 1 7319
imp 3080 89
imp 7321 3053
spec 216 17 1016
spec 7322 5 7323
mp 7305 7324 1016
mp 730 7320 7325
* 122 6
= 1 7327
refl 230
law 7329
subst 7328 230 231 1016 7330
mp 7306 7326 7331
subst 470 5 17 7332 1105
mp 37 1016 7333
intro 7334
= 1448 230
imp 7336 6584
imp 142 7337
= 1947 231
imp 7339 3756
imp 5350 7340
all 7341
spec 236 17 1016
spec 7342 5 7343
spec 7338 1 7344
mp 127 7345 1016
mp 232 7346 1016
mp 37 1016 7347
intro 7348
mp 7305 7335 7349
intro 7350
dne 7351
intro 7352
gen 7353
gen 7354
gen 7355
mp 240 7304 7356
intro 7357
* 1 6
= 7359 0
= 137 138
+ 137 0
= 1 7362
refl 3475
law 7364
subst 7363 3475 122 3477 7365
subst 7361 0 1 4002 7366
subst 5444 123 17 1016 7367
intro 7368
= 6248 0
= 2364 0
imp 7371 201
spec 228 64 1016
spec 7372 1 7373
+ 2363 5
= 7375 1
* 5 178
= 1 7377
mulS 1 5
law 7379
refl 7359
law 7381
subst 7378 7359 6248 7380 7382
subst 7376 7359 0 1016 7383
mp 7370 7374 7384
mp 201 7369 7385
intro 7386
+ 7327 7359
+ 7327 0
= 7388 7389
+ 1 7377
= 7391 1369
= 7377 0
imp 7392 7393
* 17 278
+ 1 7395
= 7396 13
= 7395 5
imp 7397 7398
all 7399
spec 46 7359 1016
spec 7400 0 7401
spec 7394 7327 7402
* 137 178
+ 7404 7377
= 7405 1
* 123 6
* 5204 178
= 7408 1
* 17 6
* 122 178
= 7411 1
+ 7404 0
= 1 7413
add0 7327
law 7415
refl 7389
law 7417
subst 7414 7389 7327 7416 7418
= 1 7404
refl 7327
law 7421
subst 7420 7327 7410 1016 7422
subst 7412 7327 7389 7419 7423
* 1 178
= 7408 7425
refl 7407
law 7427
subst 7426 123 17 1016 7428
subst 7409 7410 7389 7424 7429
+ 1615 122
+ 64 7431
+ 1 7432
= 1 7408
* 4859 5778
+ 5 137
+ 51 17
* 7436 7437
= 7438 1
+ 1 64
+ 7440 7431
+ 5 2363
+ 7442 1
+ 5 2364
= 7443 7444
spec 23 1 1016
spec 22 64 7446
spec 7445 7431 7447
* 1 5778
* 122 5778
+ 7449 7450
* 5 7437
* 137 7437
+ 7452 7453
= 7454 1
+ 7440 7450
+ 7442 7453
= 7457 7443
= 7453 1
+ 122 1615
spec 4473 1615 4474
* 122 51
+ 7462 158
* 137 51
+ 7464 156
= 7465 1
+ 122 158
+ 137 156
= 7468 138
refl 7467
law 7470
subst 7469 158 1615 1663 7471
+ 1 156
= 7465 7473
spec 53 122 1016
refl 7463
law 7476
subst 7474 7462 122 7475 7477
subst 7466 7467 7460 7472 7478
* 137 241
+ 7464 593
= 7480 7481
* 257 8
+ 559 561
= 7483 7484
all 7485
spec 74 122 1016
spec 7486 51 7487
spec 7482 5 7488
subst 7459 7463 7460 7479 7489
subst 7459 7460 7431 7461 7490
refl 7456
law 7492
subst 7458 7450 7431 7491 7493
+ 1 7453
= 7454 7495
= 7452 1
+ 52 64
* 5 51
+ 7499 2363
+ 1 2363
= 7500 7501
spec 53 1 1016
refl 7498
law 7504
subst 7502 52 1 7503 7505
* 5 241
+ 7499 59
= 7507 7508
spec 74 1 1016
spec 73 51 7510
spec 7509 5 7511
subst 7497 7498 7440 7506 7512
refl 7451
law 7514
subst 7496 7449 7440 7513 7515
subst 7455 7456 7441 7494 7516
* 7436 1
+ 59 593
= 7518 7519
spec 80 1 1016
spec 79 122 7521
spec 7520 5778 7522
subst 7439 7451 7441 7517 7523
subst 7439 7441 7433 7448 7524
* 4859 6
* 7436 178
= 7527 7518
refl 7526
law 7529
subst 7528 6 5778 5796 7530
spec 4473 1 4474
subst 7426 123 4859 7532 7428
subst 7409 7526 7435 7531 7533
subst 7409 7435 7433 7525 7534
subst 7434 7407 7433 7535 7428
+ 7431 7440
+ 787 137
+ 7538 7442
= 7539 1
+ 64 122
+ 1 7541
+ 1615 7542
+ 2363 137
+ 5 7544
+ 787 7545
= 7546 1
+ 1615 7541
+ 1 7548
+ 787 7544
+ 5 7550
= 7551 8
+ 787 2364
+ 787 1
+ 2363 7554
= 7553 7555
+ 1612 8
+ 1612 1
+ 5 7558
= 7557 7559
all 7560
spec 34 1615 1016
spec 7561 64 7562
spec 7556 122 7563
refl 7549
law 7565
subst 7552 7548 7432 7564 7566
+ 787 8
+ 5 7554
= 7568 7569
spec 7561 1 7562
spec 7570 7541 7571
subst 7547 7549 7433 7567 7572
+ 122 7440
+ 1615 7574
+ 137 7442
+ 787 7576
= 7577 7554
= 7576 1
+ 122 64
+ 1 7580
+ 137 2363
+ 5 7582
= 7583 8
spec 4473 64 4474
refl 7581
law 7586
subst 7584 7580 7541 7585 7587
+ 137 8
+ 5 138
= 7589 7590
+ 257 8
+ 5 4582
= 7592 7593
all 7594
spec 34 122 1016
spec 7595 1 7596
spec 7591 64 7597
subst 7579 7581 7542 7588 7598
refl 7575
law 7600
subst 7578 7574 7542 7599 7601
+ 7538 1
+ 787 138
= 7603 7604
+ 1612 5
+ 7606 1
= 7607 7557
all 7608
spec 23 1615 1016
spec 7609 122 7610
spec 7605 7440 7611
subst 7540 7575 7543 7602 7612
subst 7540 7543 7433 7573 7613
+ 7431 7359
+ 7538 7377
= 7616 7603
= 7377 1
= 7377 59
subst 7619 6 5778 5796 7382
subst 7618 7449 7440 7513 7620
refl 7615
law 7622
subst 7617 7359 7440 7621 7623
= 7405 7391
= 7404 1
= 7404 593
subst 7627 6 5778 5796 7422
subst 7626 7450 7431 7491 7628
refl 7388
law 7630
subst 7625 7327 7431 7629 7631
subst 7406 7615 7537 7624 7632
subst 7406 7537 7433 7614 7633
subst 7406 7433 7407 7536 7634
subst 7406 7407 7389 7430 7635
mp 7390 7403 7636
mp 7360 7387 7637
mp 6584 1016 7638
intro 7639
gen 7640
mp 126 1016 7641
intro 7642
dne 7643
intro 7644
intro 7645
gen 7646
gen 7647
gen 7648
mp 237 7358 7649
intro 7650
+ 5 203
= 7652 0
= 203 0
imp 7653 7654
imp 227 7655
all 7656
= 1369 0
imp 7658 805
ind 227
mp 7659 7660 3996
= 9 0
nz 8
law 7663
s 18
= 7665 1
+ 17 6
= 1 7667
addS 5 1
law 7669
refl 7652
law 7671
subst 7668 7652 9 7670 7672
subst 7666 7652 0 1016 7673
mp 7662 7664 7674
intro 7675
dne 7676
intro 7677
intro 7678
gen 7679
mp 7657 7661 7680
gen 7681
mp 229 7651 7682
intro 7683
= 179 17
imp 7685 89
all 7686
imp 7687 89
spec 191 5 1016
spec 5823 1 5824
spec 3092 5 7690
imp 302 3090
imp 131 7692
spec 220 5 1016
spec 7693 1 7694
mp 118 7695 1016
mp 197 7696 1016
mp 196 7691 7697
mp 214 7698 1016
mp 7688 7689 7699
intro 7700
dne 7701
intro 7702
intro 7703
gen 7704
gen 7705
mp 225 7684 7706
intro 7707
mp 202 7299 1016
= 256 122
imp 7710 89
all 7711
imp 7712 89
spec 7711 1 1016
+ 255 5
= 7715 1
= 1 143
refl 145
law 7718
subst 7717 145 17 1016 7719
subst 451 17 145 7720 1144
= 7715 138
+ 51 4859
+ 122 203
+ 137 6
= 1 7725
= 7725 1
+ 122 241
+ 137 5778
= 7729 1
+ 51 123
+ 51 5204
= 7732 241
refl 7731
law 7734
subst 7733 123 4859 7532 7735
+ 137 241
+ 51 138
= 7737 7738
spec 7595 51 7596
spec 7739 1 7740
subst 7730 7731 7723 7736 7741
= 7725 138
refl 7724
law 7744
subst 7743 203 241 5851 7745
subst 7727 7728 7723 7742 7746
subst 7726 7724 7723 7747 7745
+ 51 122
+ 7749 1
+ 51 137
+ 7751 5
= 7752 1
+ 7751 1
= 7754 7738
+ 5778 1
+ 51 8
= 7756 7757
all 7758
spec 23 51 1016
spec 7759 122 7760
spec 7755 1 7761
subst 7753 7731 7723 7736 7762
= 7715 13
= 255 1
spec 4473 51 4474
= 1 5757
= 5757 1
s 3475
s 7362
= 7770 203
refl 7769
law 7772
subst 7771 3475 122 3477 7773
addS 122 0
law 7775
subst 7768 7769 278 7774 7776
refl 5744
law 7778
subst 7767 5744 278 7777 7779
subst 7765 5744 7749 7766 7780
refl 279
law 7782
subst 7764 278 7749 7781 7783
subst 7716 7750 7723 7763 7784
subst 7716 7723 7724 7748 7785
subst 7722 203 5 5981 7786
subst 7716 145 17 7721 7787
mp 3083 7714 7788
intro 7789
mp 7713 1016 7790
intro 7791
gen 7792
mp 206 7709 7793
intro 7794
dne 7795
mp 3086 1016 7796
intro 7797
= 122 123
= 1 3475
add0 17
law 7801
refl 5784
law 7803
subst 7800 5784 17 7802 7804
subst 7799 0 1 4002 7805
subst 1045 25 5 1016 7806
mp 37 1016 7807
intro 7808
dne 7809
mp 3086 1016 7810
intro 7811
mp 202 7798 7812
intro 7813
dne 7814
mp 3086 1016 7815
intro 7816
gen 7817
mp 117 1016 7818
intro 7819
dne 7820
intro 7821
intro 7822
gen 7823
gen 7824
mp 221 7708 7825
intro 7826
imp 196 89
= 8 178
imp 7829 89
all 7830
imp 7831 89
imp 7828 7832
all 7833
imp 216 7834
all 7835
imp 112 89
imp 7837 402
all 7838
ind 216
mp 112 1016 3934
intro 7841
dne 7842
intro 7843
gen 7844
mp 7839 7840 7845
= 8 255
imp 7847 89
all 7848
imp 7849 89
spec 185 1 1016
spec 184 17 7851
spec 7322 1 1016
imp 3080 6698
spec 185 17 1016
spec 7854 1 7855
mp 131 7856 1016
subst 5820 203 5 5981 7857
mp 3086 1016 7858
intro 7859
mp 5571 7853 7860
mp 5575 7852 7861
subst 7850 203 5 5981 7862
mp 2986 1016 7863
intro 7864
gen 7865
mp 206 7709 7866
intro 7867
dne 7868
mp 7832 1016 7869
intro 7870
= 8 278
imp 7872 89
all 7873
imp 7874 89
spec 112 6 1016
subst 7875 0 1 4002 7876
mp 7832 1016 7877
intro 7878
mp 202 7871 7879
intro 7880
dne 7881
intro 7882
gen 7883
intro 7884
gen 7885
mp 7836 7846 7886
mp 217 7827 7887
intro 7888
imp 7654 89
= 6 203
imp 7891 89
all 7892
imp 7893 89
imp 7890 7894
imp 208 7895
all 7896
imp 805 89
= 0 203
imp 7899 89
all 7900
imp 7901 89
imp 7898 7902
ind 208
mp 805 1016 2448
intro 7905
dne 7906
intro 7907
mp 7903 7904 7908
= 203 203
spec 7892 1 1016
refl 203
law 7912
mp 7910 7911 7913
intro 7914
intro 7915
intro 7916
gen 7917
mp 7897 7909 7918
mp 209 7889 7919
intro 7920
mp 196 7691 1016
spec 120 1 1016
spec 119 5 7923
subst 470 5 1 1016 1105
mp 950 7924 7925
mp 214 7922 7926
mp 7688 7689 7927
intro 7928
intro 7929
gen 7930
gen 7931
mp 200 7921 7932
intro 7933
nz 1
law 7935
= 7652 4391
+ 1 6
= 7938 1369
= 6 0
imp 7939 7940
+ 1 178
= 7942 13
= 178 5
imp 7943 7944
all 7945
spec 46 203 1016
spec 7946 0 7947
spec 7941 5 7948
= 7667 1
+ 178 5
= 7951 1
= 1 5784
refl 4391
law 7954
subst 7953 4391 5 4393 7955
subst 7952 5 4391 7956 1016
+ 51 13
= 1 7951
+ 7437 5
= 7960 1
+ 51 18
= 7962 241
refl 7757
law 7964
subst 7963 8 13 5294 7965
+ 7437 1
+ 51 25
= 7967 7968
spec 7759 5 7760
spec 7969 1 7970
subst 7961 7757 7958 7966 7971
= 7951 13
refl 7
law 7974
subst 7973 6 5778 5796 7975
subst 7952 7756 7958 7972 7976
subst 7959 7 7958 7977 7975
+ 5 241
+ 17 5778
= 7980 1
+ 17 241
= 7982 7968
+ 122 8
+ 5 123
= 7984 7985
all 7986
spec 34 5 1016
spec 7987 51 7988
spec 7983 1 7989
subst 7981 7757 7958 7966 7990
= 7667 25
subst 7992 203 241 5851 7672
subst 7950 7979 7958 7991 7993
subst 7950 7958 7 7978 7994
subst 7950 7 4391 7957 7995
mp 7937 7949 7996
mp 7654 7936 7997
mp 89 1016 7998
intro 7999
gen 8000
mp 189 1016 8001
intro 8002
dne 8003
intro 8004
gen 8005
mp 192 7934 8006
intro 8007
spec 5808 1 1016
+ 278 5
= 8010 203
= 1 145
refl 25
law 8013
subst 8012 25 5 1016 8014
subst 470 5 25 8015 1105
= 8010 1
+ 51 42
s 25
s 145
= 1 8020
= 8020 1
+ 42 51
+ 4828 51
= 8024 1
+ 1 7437
= 7979 7757
spec 34 1 1016
spec 33 51 8028
spec 8027 17 8029
+ 1 5716
+ 5 5744
= 8032 8
spec 4860 51 4861
refl 8031
law 8035
subst 8033 5716 7437 8034 8036
+ 4828 1
= 8038 7985
spec 22 17 7446
spec 8039 51 8040
subst 8025 8031 8026 8037 8041
subst 8025 8026 8018 8030 8042
s 42
= 1 8024
+ 42 0
s 8046
+ 4828 0
s 8048
= 8049 203
add0 42
law 8051
refl 8047
law 8053
subst 8050 8046 42 8052 8054
addS 42 0
law 8056
subst 8025 8047 8044 8055 8057
refl 8023
law 8059
subst 8045 8023 8044 8058 8060
= 8020 203
refl 8019
law 8063
subst 8062 25 42 4862 8064
subst 8022 8044 8023 8061 8065
subst 8022 8023 8018 8043 8066
subst 8021 8019 8018 8067 8064
+ 7749 5
= 8069 1
+ 51 145
= 8071 241
refl 7968
law 8073
subst 8072 25 42 4862 8074
= 7750 7731
spec 7759 17 7760
spec 8076 1 8077
subst 8070 7968 8018 8075 8078
= 8010 13
= 278 1
= 1 5744
= 5744 1
= 7769 203
refl 5785
law 8085
subst 8084 5784 17 7802 8086
addS 17 0
law 8088
subst 8083 5785 178 8087 8089
refl 5716
law 8091
subst 8082 5716 178 8090 8092
subst 8081 5716 7437 8034 8093
refl 179
law 8095
subst 8080 178 7437 8094 8096
subst 8017 7967 8018 8079 8097
subst 8017 8018 8019 8068 8098
subst 8011 25 5 8016 8099
mp 180 8009 8100
intro 8101
mp 5810 1016 8102
intro 8103
gen 8104
mp 117 1016 8105
intro 8106
dne 8107
intro 8108
gen 8109
gen 8110
mp 186 8008 8111
intro 8112
spec 140 1 1016
+ 123 5
= 8115 18
= 5330 123
= 5204 122
imp 8117 8118
+ 257 17
+ 8120 1
= 8121 8
= 8120 5
imp 8122 8123
all 8124
spec 40 123 1016
spec 8125 17 8126
spec 8119 5 8127
+ 5204 17
= 8129 1
+ 1 4828
+ 143 5
= 1 8132
= 8132 1
+ 5123 5
= 8135 1
+ 5 4859
spec 7987 1 7988
spec 32 122 8138
+ 17 5204
= 8140 25
refl 7985
law 8142
subst 8141 123 4859 7532 8143
+ 5123 1
+ 17 138
= 8145 8146
= 169 7984
all 8148
spec 23 5 1016
spec 8149 122 8150
spec 8147 1 8151
subst 8136 7985 8137 8144 8152
subst 8136 8137 8131 8139 8153
= 8132 13
refl 169
law 8156
subst 8155 145 4828 5148 8157
subst 8134 8038 8131 8154 8158
subst 8133 169 8131 8159 8157
+ 4859 5
+ 7436 17
= 8162 1
+ 1 145
+ 5 143
= 8165 8
refl 8164
law 8167
subst 8166 145 4828 5148 8168
+ 7436 1
= 8170 7590
spec 22 122 7446
spec 8171 5 8172
subst 8163 8164 8131 8169 8173
= 8129 42
refl 8115
law 8176
subst 8175 123 4859 7532 8177
subst 8130 8161 8131 8174 8178
subst 8130 8131 169 8160 8179
subst 8130 169 18 1016 8180
mp 8116 8128 8181
mp 124 8114 8182
intro 8183
mp 142 1016 8184
intro 8185
gen 8186
mp 172 1016 8187
intro 8188
dne 8189
intro 8190
gen 8191
gen 8192
gen 8193
mp 177 8113 8194
intro 8195
= 6386 156
imp 8197 89
all 8198
imp 8199 89
+ 1620 1
= 8201 1249
imp 8202 89
all 8203
imp 8204 89
+ 1615 593
+ 1249 8206
= 8207 156
spec 8203 8206 1016
+ 787 64
+ 1620 8210
= 8211 2689
+ 768 17
= 1 8213
refl 5341
law 8215
subst 8214 5341 137 1016 8216
subst 3544 137 5341 8217 6855
* 8213 5
+ 787 8219
+ 1620 8220
* 8213 1
= 8221 8222
= 1 5204
refl 123
law 8225
subst 8224 123 17 1016 8226
subst 451 17 123 8227 1144
= 8221 1
+ 1615 1612
+ 1723 8230
+ 64 8231
* 5341 123
* 8213 5204
= 1 8234
= 8234 1
+ 5 257
* 8237 4859
+ 17 768
* 8239 7436
= 8240 1
+ 64 1615
+ 1723 1612
+ 8242 8243
+ 2363 787
+ 1793 2468
+ 8245 8246
= 8247 1
+ 1615 8243
+ 64 8249
+ 787 8246
+ 2363 8251
= 8252 2364
+ 1793 1
+ 787 8254
+ 1793 7554
= 8255 8256
spec 7561 1723 7562
spec 8257 1612 8258
refl 8250
law 8260
subst 8253 8249 8231 8259 8261
+ 8245 1
= 8263 7555
+ 792 5
+ 8265 1
+ 792 8
= 8266 8267
all 8268
spec 23 64 1016
spec 8269 1615 8270
spec 8264 8243 8271
subst 8248 8250 8232 8262 8272
* 5 4859
* 257 4859
+ 8274 8275
* 17 7436
* 768 7436
+ 8277 8278
= 8279 1
+ 8242 8275
+ 8245 8278
= 8282 8263
= 8278 1
+ 561 1249
+ 1536 1620
= 8286 1
+ 1723 1249
+ 1793 1620
= 8289 8254
refl 8288
law 8291
subst 8290 1249 1612 1626 8292
+ 1 1620
= 8286 8294
refl 8285
law 8296
subst 8295 561 1723 1925 8297
subst 8287 8288 8243 8293 8298
* 768 8
+ 1536 1261
= 8300 8301
spec 5629 1 5630
spec 8302 122 8303
subst 8284 8285 8243 8299 8304
refl 8281
law 8306
subst 8283 8275 8243 8305 8307
+ 1 8278
= 8279 8309
= 8277 1
+ 59 1615
+ 69 787
+ 1 787
= 8313 8314
refl 8312
law 8316
subst 8315 59 64 1362 8317
* 122 8
+ 158 370
= 8319 8320
all 8321
spec 74 5 1016
spec 8322 1 8323
spec 72 122 8324
subst 8311 8312 8242 8318 8325
refl 8276
law 8327
subst 8310 8274 8242 8326 8328
subst 8280 8281 8244 8308 8329
* 8239 1
+ 70 1261
= 8331 8332
* 145 1
+ 370 59
= 8334 8335
all 8336
spec 80 5 1016
spec 8337 257 8338
spec 8333 4859 8339
subst 8241 8276 8244 8330 8340
subst 8241 8244 8232 8273 8341
* 8237 123
* 8239 5204
= 8344 8331
refl 8343
law 8346
subst 8345 123 4859 7532 8347
* 1 5204
= 8234 8349
spec 4929 5 4930
refl 8233
law 8352
subst 8350 5341 8237 8351 8353
subst 8236 8343 8238 8348 8354
subst 8236 8238 8232 8342 8355
subst 8235 8233 8232 8356 8353
+ 1723 1615
+ 64 8358
+ 1612 8359
+ 1793 787
+ 2363 8361
+ 2468 8362
= 8363 1
+ 1612 8358
+ 64 8365
+ 2468 8361
+ 2363 8367
= 8368 2364
= 8367 1
+ 1612 1615
+ 1723 8371
+ 2468 787
+ 1793 8373
= 8374 8254
+ 2468 1
+ 1 2468
= 8376 8377
spec 15 1612 1016
spec 8378 1615 8379
refl 8372
law 8381
subst 8375 8371 8230 8380 8382
+ 2468 8254
+ 1793 8376
= 8384 8385
+ 1978 8
+ 1978 1
+ 5 8388
= 8387 8389
all 8390
spec 34 1612 1016
spec 8391 1723 8392
spec 8386 1615 8393
subst 8370 8372 8231 8383 8394
refl 8366
law 8396
subst 8369 8365 8231 8395 8397
+ 2468 2364
+ 2363 8376
= 8399 8400
spec 8391 64 8392
spec 8401 8358 8402
subst 8364 8366 8232 8398 8403
* 5341 1
+ 1615 8405
+ 1612 8406
+ 2468 8220
= 8408 8376
= 8220 1
+ 64 1723
+ 1615 8411
+ 2363 1793
+ 787 8413
= 8414 1
+ 1615 1723
+ 64 8416
+ 787 1793
+ 2363 8418
= 8419 2364
= 7554 8314
spec 15 1615 1016
spec 8421 1723 8422
refl 8417
law 8424
subst 8420 8416 8358 8423 8425
spec 7556 1723 7563
subst 8415 8417 8359 8426 8427
= 8220 7554
= 8219 1
* 8237 1
* 8239 5
= 8432 1
+ 59 561
+ 69 1536
= 8435 1
+ 64 561
+ 2363 1536
= 8438 2364
refl 8437
law 8440
subst 8439 561 1723 1925 8441
= 8435 5598
refl 8434
law 8444
subst 8443 59 64 1362 8445
subst 8436 8437 8411 8442 8446
spec 8333 1 8339
subst 8433 8434 8411 8447 8448
= 8219 64
refl 8405
law 8451
subst 8450 5341 8237 8351 8452
subst 8430 8431 8411 8449 8453
refl 8406
law 8455
subst 8429 8405 8411 8454 8456
subst 8410 8412 8359 8428 8457
refl 8407
law 8459
subst 8409 8406 8359 8458 8460
+ 1 8220
= 8221 8462
+ 1249 8406
refl 8464
law 8465
subst 8463 1249 1612 1626 8466
subst 8229 8407 8360 8461 8467
subst 8229 8360 8232 8404 8468
subst 8229 8232 8233 8357 8469
subst 8223 123 17 8228 8470
subst 8212 5341 137 8218 8471
mp 8208 8209 8472
intro 8473
mp 8205 1016 8474
intro 8475
gen 8476
mp 126 1016 8477
intro 8478
dne 8479
mp 8200 1016 8480
intro 8481
gen 8482
mp 141 1016 8483
intro 8484
dne 8485
intro 8486
intro 8487
gen 8488
gen 8489
gen 8490
gen 8491
mp 168 8196 8492
intro 8493
+ 257 122
+ 8495 1
= 8496 143
imp 8497 89
all 8498
imp 8499 89
+ 768 137
+ 8501 1
= 8502 8495
imp 8503 89
all 8504
imp 8505 89
+ 8495 8
= 8507 143
spec 8504 8 1016
+ 8501 18
= 8510 4859
+ 8213 1
= 8510 8512
= 8510 1
+ 122 257
+ 5 8515
+ 1 8516
+ 5341 123
+ 8213 5204
= 1 8519
= 8519 1
+ 8237 4859
+ 8239 7436
= 8523 1
+ 1 8515
+ 5 8525
spec 32 8515 8138
+ 257 4859
+ 5 8528
+ 768 7436
+ 17 8530
= 8531 25
= 8530 1
+ 1 8495
+ 5 8501
= 8535 8
spec 4929 122 4930
refl 8534
law 8538
subst 8536 8495 8515 8537 8539
+ 1452 8
+ 5 5057
= 8541 8542
all 8543
spec 34 257 1016
spec 8544 1 8545
spec 4819 122 8546
subst 8533 8534 8525 8540 8547
refl 8529
law 8549
subst 8532 8528 8525 8548 8550
+ 8239 1
+ 17 4817
= 8552 8553
spec 8149 257 8150
spec 8554 4859 8555
subst 8524 8529 8526 8551 8556
subst 8524 8526 8517 8527 8557
+ 8237 123
+ 8239 5204
= 8560 8552
refl 8559
law 8562
subst 8561 123 4859 7532 8563
+ 1 5204
= 8519 8565
refl 8518
law 8567
subst 8566 5341 8237 8351 8568
subst 8521 8559 8522 8564 8569
subst 8521 8522 8517 8558 8570
subst 8520 8518 8517 8571 8568
+ 8515 13
+ 137 768
+ 8574 5272
= 8575 1
+ 1 8237
+ 122 8577
+ 5 8239
+ 137 8579
= 8580 1
+ 122 8237
+ 1 8582
+ 137 8239
+ 5 8584
= 8585 8
+ 137 25
= 8587 8146
spec 7595 5 7596
spec 8588 257 8589
refl 8583
law 8591
subst 8586 8582 8516 8590 8592
spec 7591 8237 7597
subst 8581 8583 8517 8593 8594
+ 257 13
+ 122 8596
+ 768 5272
+ 137 8598
= 8599 138
= 8598 1
+ 1 5341
+ 5 8213
= 8603 8
refl 8602
law 8605
subst 8604 5341 8237 8351 8606
spec 4819 5 8546
subst 8601 8602 8577 8607 8608
refl 8597
law 8610
subst 8600 8596 8577 8609 8611
+ 8574 1
+ 137 4817
= 8613 8614
= 5342 7592
all 8616
spec 23 122 1016
spec 8617 257 8618
spec 8615 13 8619
subst 8576 8597 8578 8612 8620
subst 8576 8578 8517 8595 8621
+ 8515 8
+ 8574 18
= 8624 8613
refl 8623
law 8626
subst 8625 8 13 5294 8627
+ 1 18
= 8510 8629
refl 8507
law 8631
subst 8630 8495 8515 8537 8632
subst 8514 8623 8573 8628 8633
subst 8514 8573 8517 8622 8634
subst 8514 8517 8518 8572 8635
subst 8513 123 17 8228 8636
subst 8511 5341 137 8218 8637
mp 8508 8509 8638
intro 8639
mp 8506 1016 8640
intro 8641
gen 8642
mp 126 1016 8643
intro 8644
dne 8645
mp 8500 1016 8646
intro 8647
gen 8648
mp 141 1016 8649
intro 8650
dne 8651
intro 8652
intro 8653
gen 8654
gen 8655
gen 8656
gen 8657
mp 155 8494 8658
intro 8659
= 7589 17
spec 6716 8 1016
+ 257 18
= 8663 1
= 8663 13
= 1 8120
refl 5204
law 8667
subst 8666 5204 122 1016 8668
subst 1038 122 5204 8669 6530
+ 1 7436
+ 8120 5
= 1 8672
= 8672 1
+ 17 257
+ 8675 5
= 8676 1
+ 5 4472
spec 32 137 8138
+ 17 5341
= 8680 25
spec 4584 1 4585
refl 7590
law 8683
subst 8681 138 4472 8682 8684
+ 8675 1
+ 17 4582
= 8686 8687
spec 8149 137 8150
spec 8688 1 8689
subst 8677 7590 8678 8685 8690
subst 8677 8678 8671 8679 8691
= 8672 13
spec 4584 5 4585
refl 5330
law 8695
subst 8693 5204 7436 8694 8696
subst 8674 8170 8671 8692 8697
subst 8673 5330 8671 8698 8696
+ 137 13
+ 257 5272
= 8701 1
+ 5 8120
= 8703 8
refl 8565
law 8705
subst 8704 5204 7436 8694 8706
spec 4820 1 4821
spec 7594 5 8708
subst 8702 8565 8671 8707 8709
= 8663 4582
refl 7589
law 8712
subst 8711 8 13 5294 8713
subst 8664 8700 8671 8710 8714
subst 8664 8671 5330 8699 8715
subst 8665 5204 122 8670 8716
subst 8664 123 17 8228 8717
mp 8661 8662 8718
intro 8719
mp 6718 1016 8720
intro 8721
gen 8722
mp 126 1016 8723
intro 8724
dne 8725
mp 5730 1016 8726
intro 8727
gen 8728
mp 126 1016 8729
intro 8730
dne 8731
intro 8732
intro 8733
gen 8734
gen 8735
gen 8736
mp 136 8660 8737
intro 8738
= 4391 1
spec 116 0 1016
= 5784 1
subst 8742 5 1 1016 4393
mp 8740 8741 8743
intro 8744
intro 8745
gen 8746
gen 8747
mp 121 8739 8748
intro 8749
spec 110 1 1016
mp 3 8751 3680
intro 8752
gen 8753
mp 113 8750 8754
intro 8755
= 1369 1
spec 105 0 1016
mp 8757 8758 5843
intro 8759
gen 8760
mp 108 8756 8761
intro 8762
* 1 0
= 8764 0
spec 100 0 1016
mul0 1
law 8767
mp 8765 8766 8768
intro 8769
gen 8770
mp 103 8763 8771
intro 8772
spec 95 1 1016
spec 56 1 1016
mp 56 8774 8775
intro 8776
gen 8777
mp 98 8773 8778
intro 8779
spec 90 51 1016
mp 53 8781 7503
intro 8782
gen 8783
mp 93 8780 8784
intro 8785
* 69 203
* 17 231
= 8787 8788
imp 84 8789
all 8790
* 59 0
* 5 8764
= 8792 8793
ind 84
* 69 0
= 8796 1
= 3464 70
= 1 3982
refl 8764
law 8800
subst 8799 8764 0 8768 8801
refl 3982
law 8803
subst 8798 0 8764 8802 8804
= 1 3464
mul0 5
law 8807
subst 8806 3982 0 8808 8804
subst 3109 3982 8793 8805 8809
mul0 59
law 8811
subst 8797 0 8793 8810 8812
mp 8794 8795 8813
* 324 6
= 8815 1
+ 82 69
* 324 5
+ 8818 324
= 8819 1
+ 83 69
* 122 69
+ 8822 324
= 8823 1
+ 59 5
* 17 8825
+ 69 17
* 122 8827
= 8828 370
= 1 7410
mulS 5 1
law 8831
refl 231
law 8833
subst 8830 231 8825 8832 8834
refl 8826
law 8836
subst 8829 8825 231 8835 8837
= 1 8828
* 122 360
+ 8822 370
= 8840 8841
* 137 8
+ 294 593
= 8843 8844
all 8845
spec 74 17 1016
spec 8846 59 8847
spec 8842 5 8848
subst 8839 8826 8821 8849 8837
subst 8824 8826 8788 8838 8850
+ 1 324
= 8819 8852
refl 8817
law 8854
subst 8853 82 83 1016 8855
subst 8820 8821 8788 8851 8856
mulS 69 1
law 8858
subst 8816 8817 8788 8857 8859
intro 8860
gen 8861
mp 8791 8814 8862
gen 8863
gen 8864
mp 87 8786 8865
intro 8866
* 5304 5
= 8868 1
* 1 18
* 5 5304
= 8871 1
+ 1359 64
+ 1615 2363
= 8874 1
+ 70 64
+ 158 2363
= 8877 338
spec 66 1 1016
spec 65 5 8879
refl 8876
law 8881
subst 8878 64 59 8880 8882
= 8874 7501
spec 65 17 8879
refl 8873
law 8886
subst 8884 1359 70 8885 8887
subst 8875 8876 77 8883 8888
* 5 123
+ 1615 59
= 8890 8891
spec 73 17 7510
spec 8892 5 8893
subst 8872 8873 77 8889 8894
* 5304 1
* 1 5304
= 8896 8897
spec 66 18 1016
spec 8898 1 8899
subst 8869 8870 77 8895 8900
gen 8901
gen 8902
gen 8903
mp 81 8867 8904
intro 8905
* 17 7652
+ 69 230
= 8907 8908
imp 72 8909
all 8910
* 5 1369
+ 59 3982
= 8912 8913
ind 72
* 17 4391
= 8916 1
= 69 1
+ 59 0
+ 69 0
= 8920 360
refl 8919
law 8922
subst 8921 0 3982 8809 8923
= 1 8920
add0 59
law 8926
subst 8925 8919 59 8927 8923
subst 8918 8919 8913 8924 8928
= 8916 70
refl 8912
law 8931
subst 8930 1369 1 5843 8932
subst 8917 59 8913 8929 8933
mp 8914 8915 8934
* 122 7667
= 8936 1
* 17 9
* 122 7665
= 8939 1
+ 68 17
* 122 18
+ 8942 122
= 8943 1
+ 71 17
+ 324 158
+ 8946 122
= 8947 1
+ 70 17
+ 69 8949
+ 158 122
+ 324 8951
= 8952 325
mulS 17 1
law 8954
subst 7328 230 8949 8955 7330
refl 8950
law 8957
subst 8953 8949 230 8956 8958
+ 8946 1
+ 324 338
= 8960 8961
+ 3738 1
+ 284 8
= 8963 8964
all 8965
spec 23 69 1016
spec 8966 70 8967
spec 8962 17 8968
subst 8948 8950 8908 8959 8969
= 8943 4859
refl 8941
law 8972
subst 8971 68 71 1016 8973
subst 8944 8945 8908 8970 8974
mulS 17 8
law 8976
subst 8940 8941 8908 8975 8977
= 8936 370
refl 8907
law 8980
subst 8979 7652 9 7670 8981
subst 8937 8938 8908 8978 8982
intro 8983
gen 8984
mp 8911 8935 8985
gen 8986
gen 8987
mp 75 8906 8988
intro 8989
* 203 5
= 231 8991
imp 65 8992
all 8993
= 8764 48
ind 65
= 3982 1
subst 8997 0 48 6538 8768
mp 8995 8996 8998
= 7410 1
= 8827 1
+ 64 5
* 6 17
= 1 9003
spec 62 1 1016
spec 61 5 9005
refl 8991
law 9007
subst 9004 8991 9002 9006 9008
= 8827 42
refl 8825
law 9011
subst 9010 59 64 1016 9012
subst 9001 9002 8991 9009 9013
subst 9000 8825 8991 9014 8832
intro 9015
gen 9016
mp 8994 8999 9017
gen 9018
mp 67 8990 9019
intro 9020
* 6 203
+ 231 203
= 9022 9023
imp 61 9024
all 9025
+ 8764 0
= 6117 9027
ind 61
= 6121 1
+ 3982 0
= 1 9031
add0 8764
law 9033
refl 9027
law 9035
subst 9032 9027 8764 9034 9036
subst 3109 8764 9027 9037 8802
subst 9030 0 9027 9038 6125
mp 9028 9029 9039
* 178 6
= 9041 1
+ 6744 178
= 9043 1
+ 60 6
+ 69 5
+ 9046 178
= 9047 1
+ 60 5
s 9049
+ 9046 17
s 9051
= 9052 1
+ 8825 1
s 9054
+ 8827 5
s 9056
= 9057 1
+ 8825 203
+ 8827 6
= 9060 7938
refl 9059
law 9062
subst 9061 8825 231 8835 9063
= 1 9060
addS 8825 1
law 9066
subst 9065 9059 9055 9067 9063
subst 9058 9059 9023 9064 9068
= 9052 203
+ 9046 1
+ 360 5
= 9071 9072
+ 3671 1
+ 325 5
= 9074 9075
all 9076
spec 29 59 1016
spec 9077 1 9078
spec 9073 5 9079
refl 9050
law 9081
subst 9070 9049 9054 9080 9082
subst 9053 9055 9023 9069 9083
addS 60 5
law 9085
subst 9048 9050 9023 9084 9086
= 9043 7942
subst 9088 58 60 1016 6258
subst 9044 9045 9023 9087 9089
mulS 6 1
law 9091
subst 9042 6256 9023 9090 9092
intro 9093
gen 9094
mp 9026 9040 9095
gen 9096
mp 63 9021 9097
intro 9098
* 51 203
= 9100 203
imp 56 9101
all 9102
* 51 0
= 9104 0
ind 56
mul0 51
law 9107
mp 9105 9106 9108
* 51 6
= 9110 1
+ 55 51
+ 1213 51
= 9113 1
+ 55 0
s 9115
+ 1213 0
s 9117
= 9118 1
s 55
s 1213
= 9121 203
refl 9120
law 9123
subst 9122 55 1 1016 9124
= 9118 203
add0 55
law 9127
refl 9116
law 9129
subst 9126 9115 55 9128 9130
subst 9119 9120 203 9125 9131
addS 55 0
law 9133
subst 9114 9116 203 9132 9134
mulS 51 1
law 9136
subst 9111 9112 203 9135 9137
intro 9138
gen 9139
mp 9103 9109 9140
mp 57 9099 9141
intro 9142
= 7499 1
+ 8764 1
+ 3982 5
= 9146 1
= 9146 13
refl 9145
law 9149
subst 9148 8764 0 8768 9150
subst 9147 2 1 3680 9151
mulS 1 0
law 9153
subst 9144 9145 1 9152 9154
gen 9155
mp 54 9143 9156
intro 9157
* 0 203
= 9159 0
imp 49 9160
all 9161
* 0 0
= 9163 0
ind 49
mul0 0
law 9166
mp 9164 9165 9167
* 0 6
= 9169 1
+ 48 0
+ 815 0
= 9172 1
add0 48
law 9174
subst 9173 48 0 1016 9175
mulS 0 1
law 9177
subst 9170 9171 0 9176 9178
intro 9179
gen 9180
mp 9162 9168 9181
mp 50 9158 9182
intro 9183
= 123 25
imp 9185 6584
= 138 8
imp 9187 3756
all 9188
spec 40 17 1016
spec 9189 5 9190
spec 9186 1 9191
= 145 1
= 4828 1
spec 14 5 5834
subst 9194 13 8 9195 1016
subst 9193 42 8 9196 4862
mp 36 9192 9197
intro 9198
gen 9199
gen 9200
gen 9201
mp 47 9184 9202
intro 9203
+ 17 203
= 9205 7652
imp 9206 37
imp 38 9207
all 9208
= 4391 1369
imp 9210 114
ind 38
subst 8742 1369 1 5843 1016
subst 301 4391 1 9213 7956
intro 9214
mp 9211 9212 9215
= 8019 9
inj 25 8
law 9218
+ 122 6
= 9220 1
subst 9221 7652 9 7670 1016
= 1 9220
addS 17 1
law 9224
refl 9205
law 9226
subst 9223 9205 8019 9225 9227
subst 8022 9205 9 9222 9228
mp 9217 9219 9229
mp 36 1016 9230
intro 9231
intro 9232
gen 9233
mp 9209 9216 9234
gen 9235
gen 9236
mp 41 9204 9237
intro 9238
+ 122 18
= 9240 1
+ 5304 5
= 9242 1
+ 5272 1
+ 5396 1
+ 17 123
= 9245 9246
spec 8149 17 8150
spec 9247 1 9248
= 9242 13
spec 4860 5 4861
refl 19
law 9252
subst 9250 18 5272 9251 9253
subst 9243 9244 31 9249 9254
= 1 9242
+ 5304 1
+ 122 25
= 9257 9258
= 5330 7589
all 9260
spec 23 17 1016
spec 9261 5 9262
spec 9259 1 9263
subst 9256 19 20 9264 9253
subst 9241 19 31 9255 9265
gen 9266
gen 9267
gen 9268
mp 35 9239 9269
intro 9270
+ 17 13
+ 145 17
= 1 9273
spec 9261 1 9262
spec 8148 5 9275
refl 26
law 9277
subst 9274 26 9272 9276 9278
= 9240 123
refl 20
law 9281
subst 9280 8 13 5294 9282
subst 9241 9272 26 9279 9283
subst 9243 20 26 9284 9264
gen 9285
gen 9286
gen 9287
mp 30 9271 9288
intro 9289
+ 18 203
+ 17 7652
= 9291 9292
imp 21 9293
all 9294
+ 8 0
+ 5 1369
= 9296 9297
ind 21
+ 18 0
= 9300 1
= 18 25
= 1 4391
refl 1369
law 9304
subst 9303 1369 1 5843 9305
refl 8
law 9307
subst 9302 1 1369 9306 9308
add0 8
law 9310
subst 9301 8 9297 9309 9311
mp 9298 9299 9312
+ 5304 6
= 9314 1
s 19
s 9242
= 9317 1
s 20
s 9240
= 9320 1
+ 17 9
+ 122 7665
= 9323 123
refl 9322
law 9325
subst 9324 9 7652 7673 9326
= 1 9323
addS 17 8
law 9329
subst 9328 9322 9319 9330 9326
subst 9321 9322 9292 9327 9331
= 9317 203
refl 9316
law 9334
subst 9333 19 20 1016 9335
subst 9318 9319 9292 9332 9336
addS 18 1
law 9338
subst 9315 9316 9292 9337 9339
intro 9340
gen 9341
mp 9295 9313 9342
gen 9343
gen 9344
mp 24 9290 9345
intro 9346
+ 203 5
= 7652 9348
imp 14 9349
all 9350
= 1369 2
ind 14
= 1 5331
refl 2
law 9355
subst 9354 2 1 3680 9356
subst 8740 1 2 9357 5843
mp 9352 9353 9358
s 13
+ 6 17
= 1 9361
spec 11 1 1016
spec 10 5 9363
refl 9348
law 9365
subst 9362 9348 9360 9364 9366
= 7665 203
refl 9
law 9369
subst 9368 8 13 1016 9370
subst 7666 9360 9348 9367 9371
subst 7950 9 9348 9372 7670
intro 9373
gen 9374
mp 9351 9359 9375
gen 9376
mp 16 9347 9377
intro 9378
+ 6 203
s 7652
= 9380 9381
imp 10 9382
all 9383
+ 203 0
= 9385 5840
ind 10
+ 6 0
= 9388 1
subst 7891 1 1369 9306 7913
add0 203
law 9391
subst 9389 203 5840 9390 9392
mp 9386 9387 9393
+ 178 6
= 9395 1
s 7
s 7951
= 9398 1
s 9
s 7665
= 9401 203
refl 9400
law 9403
subst 9402 9 7652 7673 9404
= 9398 203
refl 9397
law 9407
subst 9406 7 9 1016 9408
subst 9399 9400 9381 9405 9409
addS 6 1
law 9411
subst 9396 9397 9381 9410 9412
intro 9413
gen 9414
mp 9384 9394 9415
gen 9416
mp 12 9379 9417
intro 9418
+ 0 203
= 9420 203
imp 3 9421
all 9422
+ 0 0
= 9424 0
ind 3
add0 0
law 9427
mp 9425 9426 9428
+ 0 6
= 9430 1
s 2
s 5331
= 9433 203
refl 9432
law 9435
subst 9434 2 1 1016 9436
addS 0 1
law 9438
subst 9431 9432 203 9437 9439
intro 9440
gen 9441
mp 9423 9429 9442
mp 4 9419 9443"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = n1) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n1) * n3) = n2) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = n1) → False) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, (((n0 * n1) * n3) = n2)))))))))) :=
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
