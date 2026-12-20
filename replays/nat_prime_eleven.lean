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
s 2
s 5
s 6
s 7
s 8
s 9
s 10
s 11
s 12
= 4 13
bot
imp 14 15
all 16
imp 17 15
v n1
* 19 3
= 20 13
imp 21 15
all 22
imp 23 15
= 3 1
imp 25 15
= 3 13
imp 26 27
imp 24 28
all 29
imp 30 15
imp 18 31
imp 32 15"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
* 0 0
+ 215 1
= 216 0
imp 217 83
all 218
imp 219 83
+ 51 1
* 51 51
= 221 222
imp 223 83
all 224
imp 225 83
imp 226 83
imp 220 227
imp 228 83
= 7 17
imp 230 83
all 231
imp 232 83
imp 199 233
all 234
all 235
imp 185 83
imp 237 203
all 238
all 239
* 5 5
s 241
+ 242 1
* 6 6
= 243 244
imp 245 83
all 246
imp 247 83
all 248
+ 241 1
= 250 241
imp 251 83
all 252
imp 253 83
imp 248 83
imp 254 255
imp 256 83
all 257
= 250 17
imp 259 83
all 260
imp 261 83
= 168 244
imp 263 83
all 264
imp 265 83
imp 266 83
imp 262 267
imp 268 83
s 111
= 250 270
imp 271 83
all 272
imp 273 83
s 270
+ 275 1
= 276 244
imp 277 83
all 278
imp 279 83
imp 280 83
imp 274 281
imp 282 83
imp 283 83
all 284
imp 285 83
imp 269 286
all 287
all 288
imp 269 83
all 290
imp 291 83
all 292
= 70 5
imp 294 83
all 295
imp 296 83
= 5 51
imp 298 83
s 51
+ 300 1
= 301 5
imp 302 83
all 303
imp 304 83
= 59 17
imp 306 83
all 307
imp 308 83
= 1 51
imp 310 83
= 1 5
imp 311 312
imp 309 313
all 314
imp 315 83
imp 305 316
imp 317 83
imp 318 83
imp 186 319
imp 299 320
imp 297 321
all 322
all 323
= 301 17
imp 325 83
all 326
imp 327 83
imp 185 319
imp 328 329
imp 297 330
all 331
all 332
s 126
+ 334 1
= 335 111
imp 336 83
all 337
imp 338 83
= 221 17
imp 340 83
all 341
imp 342 83
s 145
+ 344 1
= 345 147
imp 346 83
all 347
imp 348 83
imp 107 349
imp 343 350
imp 339 351
all 352
all 353
all 354
all 355
= 7 241
imp 357 83
all 358
imp 359 83
imp 305 360
all 361
imp 269 233
imp 328 363
all 364
all 365
all 363
imp 305 367
all 368
imp 312 83
imp 370 83
imp 311 371
imp 372 83
imp 373 83
imp 309 374
imp 375 83
imp 376 83
all 377
imp 378 83
imp 319 379
imp 305 380
all 381
= 48 5
imp 383 83
all 384
imp 385 83
imp 386 190
all 387
= 5 0
imp 389 83
imp 191 390
imp 297 391
all 392
all 393
= 221 5
imp 395 83
all 396
imp 397 83
= 25 69
imp 399 83
all 400
imp 401 83
imp 398 402
all 403
all 404
imp 191 107
imp 297 406
all 407
all 408
imp 233 83
imp 305 410
imp 411 83
imp 412 83
imp 309 413
imp 414 83
imp 415 83
all 416
imp 417 83
imp 319 418
imp 305 419
all 420
* 17 17
+ 422 1
= 423 111
imp 424 83
all 425
imp 426 83
= 250 111
imp 428 83
all 429
imp 430 83
+ 270 1
= 432 244
imp 433 83
all 434
imp 435 83
imp 436 83
imp 431 437
imp 438 83
imp 439 107
imp 427 440
all 441
all 442
all 443
all 440
imp 309 83
imp 445 446
imp 305 447
all 448
imp 449 83
imp 305 450
imp 451 83
imp 318 452
imp 452 318
imp 454 83
imp 453 455
imp 456 83
all 457
= 59 111
imp 459 83
all 460
imp 461 83
imp 462 83
imp 203 463
imp 305 464
all 465
= 1 17
imp 311 467
imp 462 468
all 469
imp 470 83
imp 328 471
imp 472 83
imp 466 473
imp 266 474
imp 328 475
all 476
all 477
= 8 0
imp 479 83
all 480
imp 481 83
imp 482 190
all 483
* 111 1
= 485 17
imp 486 83
all 487
imp 488 83
= 485 18
imp 490 83
all 491
imp 492 83
= 485 5
imp 494 83
all 495
imp 496 83
imp 493 497
imp 489 498
all 499
all 500
all 501
* 300 1
* 300 5
+ 504 51
= 503 505
imp 506 83
all 507
all 508
imp 508 83
imp 510 83
all 511
s 300
= 8 513
imp 514 83
all 515
imp 516 83
s 513
s 518
s 519
s 520
s 521
s 522
s 523
s 524
= 59 525
imp 526 83
all 527
imp 528 83
imp 529 83
imp 517 530
imp 305 531
all 532
s 525
+ 534 1
* 518 518
= 535 536
imp 537 83
all 538
imp 539 83
= 301 525
imp 541 83
all 542
imp 543 83
= 535 244
imp 545 83
all 546
imp 547 83
imp 203 530
imp 305 549
all 550
= 1 525
imp 311 552
imp 529 553
all 554
imp 555 83
imp 544 556
imp 557 83
imp 551 558
imp 548 559
imp 544 560
hyp
spec 477 525 562
spec 561 513 563
+ 300 523
= 565 525
spec 542 523 562
= 565 1
+ 51 51
+ 51 569
+ 51 570
+ 51 571
+ 51 572
+ 51 573
+ 51 574
+ 51 575
+ 51 576
+ 51 577
= 525 1
+ 577 51
= 580 1
+ 576 51
+ 51 582
= 583 221
= 582 1
+ 575 51
+ 51 586
= 587 221
= 586 1
+ 574 51
+ 51 590
= 591 221
= 590 1
+ 573 51
+ 51 594
= 595 221
= 594 1
+ 572 51
+ 51 598
= 599 221
= 598 1
+ 571 51
+ 51 602
= 603 221
= 602 1
+ 570 51
+ 51 606
= 607 221
= 606 1
+ 569 51
+ 51 610
= 611 221
+ 569 1
+ 51 221
= 613 614
+ 51 5
+ 616 1
+ 51 8
= 617 618
all 619
spec 23 51 562
spec 620 51 621
spec 615 51 622
refl 611
law 624
subst 612 610 570 623 625
+ 570 1
+ 51 613
= 627 628
spec 620 569 621
spec 629 51 630
subst 609 611 571 626 631
refl 607
law 633
subst 608 606 571 632 634
+ 571 1
+ 51 627
= 636 637
spec 620 570 621
spec 638 51 639
subst 605 607 572 635 640
refl 603
law 642
subst 604 602 572 641 643
+ 572 1
+ 51 636
= 645 646
spec 620 571 621
spec 647 51 648
subst 601 603 573 644 649
refl 599
law 651
subst 600 598 573 650 652
+ 573 1
+ 51 645
= 654 655
spec 620 572 621
spec 656 51 657
subst 597 599 574 653 658
refl 595
law 660
subst 596 594 574 659 661
+ 574 1
+ 51 654
= 663 664
spec 620 573 621
spec 665 51 666
subst 593 595 575 662 667
refl 591
law 669
subst 592 590 575 668 670
+ 575 1
+ 51 663
= 672 673
spec 620 574 621
spec 674 51 675
subst 589 591 576 671 676
refl 587
law 678
subst 588 586 576 677 679
+ 576 1
+ 51 672
= 681 682
spec 620 575 621
spec 683 51 684
subst 585 587 577 680 685
refl 583
law 687
subst 584 582 577 686 688
+ 577 1
+ 51 681
= 690 691
spec 620 576 621
spec 692 51 693
subst 581 583 578 689 694
s 577
= 1 580
+ 577 0
s 698
= 699 192
add0 577
law 701
refl 699
law 703
subst 700 698 577 702 704
addS 577 0
law 706
subst 581 699 696 705 707
refl 580
law 709
subst 697 580 696 708 710
= 525 192
= 524 1
s 576
= 1 582
+ 576 0
s 716
= 717 192
add0 576
law 719
refl 717
law 721
subst 718 716 576 720 722
addS 576 0
law 724
subst 585 717 714 723 725
refl 582
law 727
subst 715 582 714 726 728
= 524 192
= 523 1
s 575
= 1 586
+ 575 0
s 734
= 735 192
add0 575
law 737
refl 735
law 739
subst 736 734 575 738 740
addS 575 0
law 742
subst 589 735 732 741 743
refl 586
law 745
subst 733 586 732 744 746
= 523 192
= 522 1
s 574
= 1 590
+ 574 0
s 752
= 753 192
add0 574
law 755
refl 753
law 757
subst 754 752 574 756 758
addS 574 0
law 760
subst 593 753 750 759 761
refl 590
law 763
subst 751 590 750 762 764
= 522 192
= 521 1
s 573
= 1 594
+ 573 0
s 770
= 771 192
add0 573
law 773
refl 771
law 775
subst 772 770 573 774 776
addS 573 0
law 778
subst 597 771 768 777 779
refl 594
law 781
subst 769 594 768 780 782
= 521 192
= 520 1
s 572
= 1 598
+ 572 0
s 788
= 789 192
add0 572
law 791
refl 789
law 793
subst 790 788 572 792 794
addS 572 0
law 796
subst 601 789 786 795 797
refl 598
law 799
subst 787 598 786 798 800
= 520 192
= 519 1
s 571
= 1 602
+ 571 0
s 806
= 807 192
add0 571
law 809
refl 807
law 811
subst 808 806 571 810 812
addS 571 0
law 814
subst 605 807 804 813 815
refl 602
law 817
subst 805 602 804 816 818
= 519 192
= 518 1
s 570
= 1 606
+ 570 0
s 824
= 825 192
add0 570
law 827
refl 825
law 829
subst 826 824 570 828 830
addS 570 0
law 832
subst 609 825 822 831 833
refl 606
law 835
subst 823 606 822 834 836
= 518 192
= 513 1
s 569
= 1 610
= 610 1
+ 569 0
s 843
= 844 192
add0 569
law 846
refl 844
law 848
subst 845 843 569 847 849
addS 569 0
law 851
subst 842 844 840 850 852
refl 610
law 854
subst 841 610 840 853 855
= 513 192
= 1 569
= 569 1
+ 51 0
s 860
= 861 192
add0 51
law 863
refl 861
law 865
subst 862 860 51 864 866
addS 51 0
law 868
subst 859 861 300 867 869
refl 569
law 871
subst 858 569 300 870 872
refl 513
law 874
subst 857 300 569 873 875
subst 839 840 610 856 876
subst 839 610 570 623 877
refl 518
law 879
subst 838 513 570 878 880
subst 821 822 606 837 881
subst 821 606 571 632 882
refl 519
law 884
subst 820 518 571 883 885
subst 803 804 602 819 886
subst 803 602 572 641 887
refl 520
law 889
subst 802 519 572 888 890
subst 785 786 598 801 891
subst 785 598 573 650 892
refl 521
law 894
subst 784 520 573 893 895
subst 767 768 594 783 896
subst 767 594 574 659 897
refl 522
law 899
subst 766 521 574 898 900
subst 749 750 590 765 901
subst 749 590 575 668 902
refl 523
law 904
subst 748 522 575 903 905
subst 731 732 586 747 906
subst 731 586 576 677 907
refl 524
law 909
subst 730 523 576 908 910
subst 713 714 582 729 911
subst 713 582 577 686 912
refl 525
law 914
subst 712 524 577 913 915
subst 579 696 580 711 916
subst 579 580 578 695 917
subst 552 525 578 918 915
+ 569 576
spec 615 576 622
+ 569 523
= 922 613
refl 922
law 924
subst 923 523 576 908 925
+ 1 523
= 565 927
refl 565
law 929
subst 928 300 569 873 930
subst 568 922 920 926 931
subst 568 920 578 921 932
subst 568 578 525 919 933
mp 566 567 934
intro 935
mp 544 564 936
+ 534 518
= 938 536
spec 538 518 562
= 938 1
+ 51 578
+ 51 942
+ 51 943
+ 51 944
+ 51 945
= 1 536
= 536 1
* 571 571
= 949 1
+ 571 942
= 951 1
+ 570 942
+ 51 953
= 954 221
= 953 1
+ 569 942
+ 51 957
= 958 221
spec 615 942 622
refl 958
law 961
subst 959 957 944 960 962
spec 629 942 630
subst 956 958 945 963 964
refl 954
law 966
subst 955 953 945 965 967
spec 638 942 639
subst 952 954 946 968 969
* 51 571
* 570 571
+ 971 972
= 973 1
+ 571 972
= 975 636
= 972 1
+ 571 575
= 978 1
+ 570 575
+ 51 980
= 981 221
= 980 1
+ 569 575
+ 51 984
= 985 221
spec 615 575 622
refl 985
law 988
subst 986 984 577 987 989
spec 629 575 630
subst 983 985 578 990 991
refl 981
law 993
subst 982 980 578 992 994
spec 638 575 639
subst 979 981 942 995 996
* 569 571
+ 971 998
= 999 1
+ 571 998
= 1001 636
= 998 1
+ 571 571
= 1004 1
+ 570 571
+ 51 1006
= 1007 221
= 1006 1
+ 569 571
+ 51 1010
= 1011 221
spec 615 571 622
refl 1011
law 1014
subst 1012 1010 573 1013 1015
spec 629 571 630
subst 1009 1011 574 1016 1017
refl 1007
law 1019
subst 1008 1006 574 1018 1020
spec 638 571 639
subst 1005 1007 575 1021 1022
+ 971 971
= 1024 1
+ 571 971
= 1026 636
= 971 1
* 51 570
+ 222 1029
= 1030 1
+ 51 1029
= 1032 221
= 1029 1
* 51 569
+ 222 1035
= 1036 1
+ 51 1035
= 1038 221
= 1035 1
+ 222 222
= 1041 1
+ 51 222
= 1043 221
spec 56 51 562
refl 1043
law 1046
subst 1044 222 51 1045 1047
+ 1 222
= 1041 1049
refl 1041
law 1051
subst 1050 222 51 1045 1052
subst 1042 1043 569 1048 1053
* 51 221
+ 222 55
= 1055 1056
* 51 8
* 51 5
+ 1059 55
= 1058 1060
all 1061
spec 74 51 562
spec 1062 51 1063
spec 1057 51 1064
subst 1040 1041 569 1054 1065
refl 1038
law 1067
subst 1039 1035 569 1066 1068
+ 1 1035
= 1036 1070
refl 1036
law 1072
subst 1071 222 51 1045 1073
subst 1037 1038 570 1069 1074
spec 1057 569 1064
subst 1034 1036 570 1075 1076
refl 1032
law 1078
subst 1033 1029 570 1077 1079
+ 1 1029
= 1030 1081
refl 1030
law 1083
subst 1082 222 51 1045 1084
subst 1031 1032 571 1080 1085
spec 1057 570 1064
subst 1028 1030 571 1086 1087
refl 1026
law 1089
subst 1027 971 571 1088 1090
+ 1 971
= 1024 1092
refl 1024
law 1094
subst 1093 971 571 1088 1095
subst 1025 1026 1004 1091 1096
* 569 1
+ 55 55
= 1098 1099
* 616 1
+ 55 59
= 1101 1102
all 1103
spec 80 51 562
spec 1104 51 1105
spec 1100 571 1106
subst 1003 1024 1004 1097 1107
subst 1003 1004 575 1023 1108
refl 1001
law 1110
subst 1002 998 575 1109 1111
+ 1 998
= 999 1113
refl 999
law 1115
subst 1114 971 571 1088 1116
subst 1000 1001 978 1112 1117
* 570 1
+ 55 1098
= 1119 1120
spec 1104 569 1105
spec 1121 571 1122
subst 977 999 978 1118 1123
subst 977 978 942 997 1124
refl 975
law 1126
subst 976 972 942 1125 1127
+ 1 972
= 973 1129
refl 973
law 1131
subst 1130 971 571 1088 1132
subst 974 975 951 1128 1133
* 571 1
+ 55 1119
= 1135 1136
spec 1104 570 1105
spec 1137 571 1138
subst 950 973 951 1134 1139
subst 950 951 946 970 1140
* 571 518
= 1142 1135
refl 1142
law 1144
subst 1143 518 571 883 1145
* 1 518
= 536 1147
refl 536
law 1149
subst 1148 518 571 883 1150
subst 948 1142 949 1146 1151
subst 948 949 946 1141 1152
subst 947 536 946 1153 1150
+ 942 571
= 1155 1
+ 578 571
+ 51 1157
= 1158 221
= 1157 1
+ 577 571
+ 51 1161
= 1162 221
= 1161 1
+ 576 571
+ 51 1165
= 1166 221
= 1165 1
+ 575 571
+ 51 1169
= 1170 221
= 1169 1
+ 574 571
+ 51 1173
= 1174 221
= 1173 1
+ 573 571
+ 51 1177
= 1178 221
= 1177 1
+ 572 571
+ 51 1181
= 1182 221
= 1181 1
+ 51 1004
= 1185 221
refl 1185
law 1187
subst 1186 1004 575 1023 1188
spec 647 571 648
subst 1184 1185 576 1189 1190
refl 1182
law 1192
subst 1183 1181 576 1191 1193
spec 656 571 657
subst 1180 1182 577 1194 1195
refl 1178
law 1197
subst 1179 1177 577 1196 1198
spec 665 571 666
subst 1176 1178 578 1199 1200
refl 1174
law 1202
subst 1175 1173 578 1201 1203
spec 674 571 675
subst 1172 1174 942 1204 1205
refl 1170
law 1207
subst 1171 1169 942 1206 1208
spec 683 571 684
subst 1168 1170 943 1209 1210
refl 1166
law 1212
subst 1167 1165 943 1211 1213
spec 692 571 693
subst 1164 1166 944 1214 1215
refl 1162
law 1217
subst 1163 1161 944 1216 1218
+ 578 1
+ 51 690
= 1220 1221
spec 620 577 621
spec 1222 571 1223
subst 1160 1162 945 1219 1224
refl 1158
law 1226
subst 1159 1157 945 1225 1227
+ 942 1
+ 51 1220
= 1229 1230
spec 620 578 621
spec 1231 571 1232
subst 1156 1158 946 1228 1233
+ 942 518
= 1235 1229
refl 1235
law 1237
subst 1236 518 571 883 1238
+ 1 518
= 938 1240
= 534 1
+ 578 51
= 1243 1
+ 51 580
= 1245 221
refl 1245
law 1247
subst 1246 580 578 695 1248
spec 1222 51 1223
subst 1244 1245 942 1249 1250
s 578
= 1 1243
+ 578 0
s 1254
= 1255 192
add0 578
law 1257
refl 1255
law 1259
subst 1256 1254 578 1258 1260
addS 578 0
law 1262
subst 1244 1255 1252 1261 1263
refl 1243
law 1265
subst 1253 1243 1252 1264 1266
= 534 192
refl 534
law 1269
subst 1268 525 578 918 1270
subst 1242 1252 1243 1267 1271
subst 1242 1243 942 1251 1272
refl 938
law 1274
subst 1241 534 942 1273 1275
subst 941 1235 1155 1239 1276
subst 941 1155 946 1234 1277
subst 941 946 536 1154 1278
mp 939 940 1279
intro 1280
mp 540 937 1281
= 1 300
imp 1283 83
= 1 513
+ 513 1
= 1286 300
imp 1287 83
all 1288
imp 1289 83
spec 180 300 562
= 1286 513
imp 1292 83
all 1293
imp 1294 83
= 1286 5
imp 1296 83
all 1297
imp 1298 83
imp 1299 1299
imp 1295 1300
= 1286 17
imp 1302 83
all 1303
imp 1304 83
imp 107 1299
imp 1305 1306
all 1307
spec 124 513 562
spec 1308 513 1309
spec 1301 300 1310
spec 91 513 562
mp 1295 1311 1312
= 300 0
imp 1314 83
* 513 1
= 1316 300
imp 1317 83
all 1318
imp 1319 83
= 1316 5
imp 1321 83
all 1322
imp 1323 83
imp 191 1299
imp 1324 1325
spec 408 513 562
spec 1326 300 1327
* 513 513
+ 1329 300
= 1316 1330
imp 1331 83
all 1332
imp 1333 83
= 1316 1329
imp 1335 83
all 1336
imp 1337 83
+ 1329 5
= 1316 1339
imp 1340 83
all 1341
imp 1342 83
imp 1343 1324
imp 1338 1344
= 1316 17
imp 1346 83
all 1347
imp 1348 83
= 1316 18
imp 1350 83
all 1351
imp 1352 83
imp 1353 1324
imp 1349 1354
all 1355
spec 501 513 562
spec 1356 1329 1357
spec 1345 300 1358
= 1329 1329
spec 1336 513 562
refl 1329
law 1362
mp 1360 1361 1363
intro 1364
mp 1338 1359 1365
= 1 1330
= 1330 1
+ 576 569
= 1369 1
+ 575 569
+ 51 1371
= 1372 221
= 1371 1
+ 574 569
+ 51 1375
= 1376 221
= 1375 1
+ 573 569
+ 51 1379
= 1380 221
= 1379 1
+ 572 569
+ 51 1383
= 1384 221
= 1383 1
+ 571 569
+ 51 1387
= 1388 221
= 1387 1
+ 570 569
+ 51 1391
= 1392 221
= 1391 1
+ 569 569
+ 51 1395
= 1396 221
spec 615 569 622
refl 1396
law 1399
subst 1397 1395 571 1398 1400
spec 629 569 630
subst 1394 1396 572 1401 1402
refl 1392
law 1404
subst 1393 1391 572 1403 1405
spec 638 569 639
subst 1390 1392 573 1406 1407
refl 1388
law 1409
subst 1389 1387 573 1408 1410
spec 647 569 648
subst 1386 1388 574 1411 1412
refl 1384
law 1414
subst 1385 1383 574 1413 1415
spec 656 569 657
subst 1382 1384 575 1416 1417
refl 1380
law 1419
subst 1381 1379 575 1418 1420
spec 665 569 666
subst 1378 1380 576 1421 1422
refl 1376
law 1424
subst 1377 1375 576 1423 1425
spec 674 569 675
subst 1374 1376 577 1426 1427
refl 1372
law 1429
subst 1373 1371 577 1428 1430
spec 683 569 684
subst 1370 1372 578 1431 1432
+ 576 300
= 1434 681
refl 1434
law 1436
subst 1435 300 569 873 1437
+ 1 300
= 1330 1439
= 1329 1
* 570 570
= 1442 1
+ 570 573
= 1444 1
+ 569 573
+ 51 1446
= 1447 221
spec 615 573 622
refl 1447
law 1450
subst 1448 1446 575 1449 1451
spec 629 573 630
subst 1445 1447 576 1452 1453
* 569 570
+ 1029 1455
= 1456 1
+ 570 1455
= 1458 627
= 1455 1
+ 570 570
= 1461 1
+ 569 570
+ 51 1463
= 1464 221
spec 615 570 622
refl 1464
law 1467
subst 1465 1463 572 1466 1468
spec 629 570 630
subst 1462 1464 573 1469 1470
+ 1029 1029
= 1472 1
+ 570 1029
= 1474 627
refl 1474
law 1476
subst 1475 1029 570 1077 1477
= 1472 1081
refl 1472
law 1480
subst 1479 1029 570 1077 1481
subst 1473 1474 1461 1478 1482
spec 1100 570 1106
subst 1460 1472 1461 1483 1484
subst 1460 1461 573 1471 1485
refl 1458
law 1487
subst 1459 1455 573 1486 1488
+ 1 1455
= 1456 1490
refl 1456
law 1492
subst 1491 1029 570 1077 1493
subst 1457 1458 1444 1489 1494
spec 1121 570 1122
subst 1443 1456 1444 1495 1496
subst 1443 1444 576 1454 1497
* 570 513
= 1499 1119
refl 1499
law 1501
subst 1500 513 570 878 1502
* 1 513
= 1329 1504
subst 1505 513 570 878 1363
subst 1441 1499 1442 1503 1506
subst 1441 1442 576 1498 1507
refl 1330
law 1509
subst 1440 1329 576 1508 1510
subst 1368 1434 1369 1438 1511
subst 1368 1369 578 1433 1512
subst 1367 1330 578 1513 1510
subst 579 578 1330 1514 918
subst 529 1 513 562 562
subst 1324 525 1330 1515 1516
mp 1334 1366 1517
mp 1320 1328 1518
nz 51
law 1520
mp 1315 1519 1521
mp 1290 1313 1522
mp 1290 1291 1523
intro 1524
spec 213 1 562
spec 212 513 1526
mp 517 1527 562
= 300 1
imp 1529 83
imp 1530 1299
imp 305 1531
spec 209 300 562
spec 1532 1 1533
mp 305 1534 562
refl 300
law 1536
subst 1283 300 1 562 1537
mp 1283 562 1538
intro 1539
mp 1530 1535 1540
mp 1299 1528 1541
mp 1285 1525 1542
mp 83 562 1543
intro 1544
= 503 525
imp 1546 83
all 1547
imp 1548 83
= 503 5
imp 1550 83
all 1551
imp 1552 83
imp 1553 83
* 300 519
+ 1555 51
= 1556 1
+ 1 51
= 1556 1558
= 1555 1
* 569 572
= 1561 1
+ 572 572
= 1563 1
+ 571 572
+ 51 1565
= 1566 221
= 1565 1
+ 570 572
+ 51 1569
= 1570 221
= 1569 1
+ 569 572
+ 51 1573
= 1574 221
spec 615 572 622
refl 1574
law 1577
subst 1575 1573 574 1576 1578
spec 629 572 630
subst 1572 1574 575 1579 1580
refl 1570
law 1582
subst 1571 1569 575 1581 1583
spec 638 572 639
subst 1568 1570 576 1584 1585
refl 1566
law 1587
subst 1567 1565 576 1586 1588
spec 647 572 648
subst 1564 1566 577 1589 1590
* 51 572
+ 1592 1592
= 1593 1
+ 572 1592
= 1595 645
= 1592 1
+ 222 971
= 1598 1
+ 51 971
= 1600 221
refl 1600
law 1602
subst 1601 971 571 1088 1603
= 1598 1092
refl 1598
law 1606
subst 1605 222 51 1045 1607
subst 1599 1600 572 1604 1608
spec 1057 571 1064
subst 1597 1598 572 1609 1610
refl 1595
law 1612
subst 1596 1592 572 1611 1613
+ 1 1592
= 1593 1615
refl 1593
law 1617
subst 1616 1592 572 1611 1618
subst 1594 1595 1563 1614 1619
spec 1100 572 1106
subst 1562 1593 1563 1620 1621
subst 1562 1563 577 1591 1622
* 569 519
= 1624 1098
refl 1624
law 1626
subst 1625 519 572 888 1627
* 1 519
= 1555 1629
refl 1555
law 1631
subst 1630 300 569 873 1632
subst 1560 1624 1561 1628 1633
subst 1560 1561 577 1623 1634
refl 1556
law 1636
subst 1559 1555 577 1635 1637
subst 1557 580 578 695 1638
subst 1557 578 525 919 1639
spec 511 519 562
subst 1554 1556 525 1640 1641
subst 529 1 300 562 562
mp 1549 1642 1643
mp 83 562 1644
intro 1645
mp 1284 1545 1646
intro 1647
dne 1648
intro 1649
intro 1650
intro 1651
gen 1652
mp 533 1282 1653
intro 1654
* 300 17
+ 1656 51
= 503 1657
imp 1658 83
spec 508 5 562
spec 1659 1 1660
mp 506 1661 562
mp 83 562 1662
intro 1663
gen 1664
mp 508 562 1665
intro 1666
dne 1667
intro 1668
gen 1669
mp 512 1655 1670
intro 1671
imp 203 83
s 1657
+ 1674 1
= 1675 1657
imp 1676 83
all 1677
imp 1678 83
spec 180 505 562
+ 1657 1
= 1681 1657
imp 1682 83
all 1683
imp 1684 83
* 300 111
+ 1686 51
s 1687
+ 1688 1
= 1689 1687
imp 1690 83
all 1691
imp 1692 83
+ 1687 1
= 1694 5
imp 1695 83
all 1696
imp 1697 83
= 1689 5
imp 1699 83
all 1700
imp 1701 83
imp 1698 1702
imp 1693 1703
* 300 126
+ 1705 51
s 1706
+ 1707 1
= 1708 17
imp 1709 83
all 1710
imp 1711 83
= 1708 5
imp 1713 83
all 1714
imp 1715 83
imp 107 1716
imp 1712 1717
all 1718
s 505
spec 124 1720 562
spec 1719 505 1721
spec 1704 505 1722
* 300 167
+ 1724 1
= 1725 1657
imp 1726 83
all 1727
imp 1728 83
= 1675 1724
imp 1730 83
all 1731
imp 1732 83
* 300 270
= 1689 1734
imp 1735 83
all 1736
imp 1737 83
+ 1734 1
= 1739 5
imp 1740 83
all 1741
imp 1742 83
imp 1743 1702
imp 1738 1744
* 300 6
spec 1719 1746 1721
spec 1745 505 1747
= 1720 1746
= 1674 1
imp 1750 1702
spec 109 1720 562
spec 1751 1746 1752
+ 5 5
+ 51 1754
+ 51 1755
= 1 1724
= 1724 1
* 569 616
+ 51 17
* 569 1760
= 1761 1
+ 616 616
+ 1760 1760
= 1764 1
+ 5 616
+ 51 1766
+ 17 1760
+ 51 1768
= 1769 221
+ 17 221
+ 51 25
= 1771 1772
+ 111 8
+ 5 112
= 1774 1775
all 1776
spec 34 5 562
spec 1777 51 1778
spec 1773 5 1779
refl 1767
law 1781
subst 1770 1766 1755 1780 1782
+ 1760 1
= 1784 1772
spec 620 5 621
spec 1785 616 1786
subst 1765 1767 1756 1783 1787
* 51 616
+ 1789 1789
* 51 1760
+ 1791 1791
= 1792 1
+ 616 1789
+ 1760 1791
= 1795 1784
= 1791 1
+ 222 1059
* 51 17
+ 222 1799
= 1800 1
+ 51 1059
+ 51 1799
= 1803 221
spec 56 5 562
refl 1802
law 1806
subst 1804 1059 5 1805 1807
+ 1 1799
= 1800 1809
refl 1798
law 1811
subst 1810 222 51 1045 1812
subst 1801 1802 616 1808 1813
spec 1057 5 1064
subst 1797 1798 616 1814 1815
refl 1794
law 1817
subst 1796 1789 616 1816 1818
+ 1 1791
= 1792 1820
refl 1790
law 1822
subst 1821 1789 616 1816 1823
subst 1793 1794 1763 1819 1824
spec 1100 616 1106
subst 1762 1790 1763 1825 1826
subst 1762 1763 1756 1788 1827
* 569 6
* 569 167
= 1830 1098
= 167 1
+ 5 51
= 25 42
spec 15 5 562
spec 1834 51 1835
+ 17 51
= 1 1837
= 1837 1
+ 5 0
s 1840
+ 17 0
s 1842
= 1843 192
add0 5
law 1845
refl 1841
law 1847
subst 1844 1840 5 1846 1848
addS 5 0
law 1850
subst 1839 1841 6 1849 1851
refl 1833
law 1853
subst 1838 1833 6 1852 1854
subst 1832 1833 616 1836 1855
refl 1829
law 1857
subst 1831 6 616 1856 1858
* 1 167
= 1724 1860
refl 1746
law 1862
subst 1861 300 569 873 1863
subst 1758 1829 1759 1859 1864
subst 1758 1759 1756 1828 1865
subst 1757 1746 1756 1866 1863
+ 1755 51
+ 17 17
+ 51 1869
+ 1870 51
= 1871 1
+ 1754 51
+ 51 1873
+ 1869 51
+ 51 1875
= 1876 221
= 1875 1
+ 5 1833
+ 17 1837
= 1880 25
refl 1879
law 1882
subst 1881 1833 616 1836 1883
+ 1869 1
+ 17 25
= 1885 1886
= 158 1774
all 1888
spec 23 5 562
spec 1889 5 1890
spec 1887 51 1891
subst 1878 1879 1766 1884 1892
subst 1878 1766 1755 1780 1893
refl 1874
law 1895
subst 1877 1873 1755 1894 1896
+ 1870 1
+ 51 1885
= 1898 1899
spec 620 1754 621
spec 1900 51 1901
subst 1872 1874 1756 1897 1902
s 1755
= 1 1871
+ 1755 0
s 1906
+ 1870 0
s 1908
= 1909 192
add0 1755
law 1911
refl 1907
law 1913
subst 1910 1906 1755 1912 1914
addS 1755 0
law 1916
subst 1872 1907 1904 1915 1917
refl 1868
law 1919
subst 1905 1868 1904 1918 1920
= 1674 192
= 1657 1
= 1657 1558
= 1656 1
* 569 5
* 569 17
= 1927 1
+ 1059 1059
+ 1799 1799
= 1930 1
+ 5 1059
+ 17 1799
= 1933 25
refl 1932
law 1935
subst 1934 1059 5 1805 1936
= 1930 1809
refl 1929
law 1939
subst 1938 1059 5 1805 1940
subst 1931 1932 1754 1937 1941
spec 1100 5 1106
subst 1928 1929 1754 1942 1943
* 1 17
= 1656 1945
refl 504
law 1947
subst 1946 300 569 873 1948
subst 1925 1926 1754 1944 1949
refl 505
law 1951
subst 1924 504 1754 1950 1952
subst 1923 1873 1755 1894 1953
refl 1720
law 1955
subst 1922 505 1755 1954 1956
subst 1750 1904 1868 1921 1957
subst 1750 1868 1756 1903 1958
subst 1750 1756 1746 1867 1959
mp 1749 1753 1960
mp 1733 1748 1961
+ 504 1
= 1963 1657
imp 1964 83
all 1965
imp 1966 83
= 1725 504
imp 1968 83
all 1969
imp 1970 83
= 1739 1656
imp 1972 83
all 1973
imp 1974 83
+ 1656 1
= 1976 5
imp 1977 83
all 1978
imp 1979 83
imp 1980 1743
imp 1975 1981
* 300 334
+ 1983 1
= 1984 17
imp 1985 83
all 1986
imp 1987 83
= 1984 5
imp 1989 83
all 1990
imp 1991 83
imp 107 1992
imp 1988 1993
all 1994
spec 124 1746 562
spec 1995 503 1996
spec 1982 505 1997
= 301 300
imp 1999 83
all 2000
imp 2001 83
= 432 5
imp 2003 83
all 2004
imp 2005 83
= 1739 504
imp 2007 83
all 2008
imp 2009 83
imp 2006 2010
imp 2002 2011
= 1976 504
imp 2013 83
all 2014
imp 2015 83
imp 107 2016
imp 2002 2017
all 2018
= 301 111
imp 2020 83
all 2021
imp 2022 83
= 1976 147
imp 2024 83
all 2025
imp 2026 83
imp 107 2027
imp 2023 2028
all 2029
all 2030
spec 156 300 562
spec 2031 300 2032
spec 2019 6 2033
spec 2012 1 2034
spec 91 300 562
mp 2002 2035 2036
spec 235 1 562
spec 234 5 2038
mp 1673 2039 562
mp 185 2037 2040
mp 1971 1998 2041
= 504 1
imp 2043 1980
spec 109 503 562
spec 2044 505 2045
mp 506 2046 562
mp 1967 2042 2047
mp 1729 1962 2048
mp 1679 1723 2049
spec 91 505 562
mp 1685 2050 2051
mp 1679 1680 2052
mp 83 562 2053
intro 2054
s 1656
+ 2056 1
= 2057 1656
imp 2058 83
all 2059
imp 2060 83
spec 180 504 562
= 1976 1656
imp 2063 83
all 2064
imp 2065 83
s 1686
+ 2067 1
= 2068 1686
imp 2069 83
all 2070
imp 2071 83
+ 1686 1
= 2073 5
imp 2074 83
all 2075
imp 2076 83
= 2068 5
imp 2078 83
all 2079
imp 2080 83
imp 2077 2081
imp 2072 2082
s 1705
+ 2084 1
= 2085 17
imp 2086 83
all 2087
imp 2088 83
= 2085 5
imp 2090 83
all 2091
imp 2092 83
imp 107 2093
imp 2089 2094
all 2095
s 504
spec 124 2097 562
spec 2096 504 2098
spec 2083 504 2099
= 1963 1656
imp 2101 83
all 2102
imp 2103 83
= 2057 504
imp 2105 83
all 2106
imp 2107 83
= 2068 1656
imp 2109 83
all 2110
imp 2111 83
imp 1980 2081
imp 2112 2113
spec 2096 503 2098
spec 2114 504 2115
= 2097 503
= 2056 1
imp 2118 2081
spec 109 2097 562
spec 2119 503 2120
= 1 504
refl 503
law 2123
subst 2122 503 505 562 2124
= 1 1657
subst 2126 505 1755 1954 1952
s 1754
= 1 1875
+ 1754 0
s 2130
+ 1869 0
s 2132
= 2133 192
add0 1754
law 2135
refl 2131
law 2137
subst 2134 2130 1754 2136 2138
addS 1754 0
law 2140
subst 1878 2131 2128 2139 2141
refl 1873
law 2143
subst 2129 1873 2128 2142 2144
= 2056 192
refl 2097
law 2147
subst 2146 504 1754 1950 2148
subst 2118 2128 1873 2145 2149
subst 2118 1873 1755 1894 2150
subst 2118 1755 505 2127 2151
subst 2118 505 503 2125 2152
mp 2117 2121 2153
mp 2108 2116 2154
spec 2019 1 2033
spec 2018 5 2156
mp 2002 2157 2036
mp 203 2158 562
mp 2104 2155 2159
mp 2061 2100 2160
spec 91 504 562
mp 2066 2161 2162
mp 2061 2062 2163
mp 83 562 2164
intro 2165
mp 1673 2055 2166
intro 2167
dne 2168
intro 2169
gen 2170
gen 2171
mp 509 1672 2172
intro 2173
* 126 1
= 2175 17
imp 2176 83
all 2177
imp 2178 83
+ 111 17
= 2175 2180
imp 2181 83
all 2182
v n5
* 2184 1
= 2185 111
imp 2186 83
all 2187
imp 2188 83
+ 126 111
+ 2190 1
= 2191 126
imp 2192 83
all 2193
imp 2194 83
= 17 0
v n6
* 2197 1
= 2198 5
imp 2199 83
all 2200
imp 2201 83
= 1 111
refl 17
law 2204
subst 2203 17 0 562 2205
spec 86 126 562
subst 2202 0 17 2206 2207
intro 2208
= 112 0
imp 2210 83
all 2211
imp 2212 83
spec 483 17 562
+ 111 126
+ 2215 1
+ 0 126
= 2216 2217
imp 2218 83
all 2219
imp 2220 83
+ 126 5
+ 2222 1
+ 0 5
= 2223 2224
imp 2225 83
all 2226
imp 2227 83
= 127 0
imp 2229 83
all 2230
imp 2231 83
imp 2228 2232
+ 2184 5
+ 2234 1
= 2235 18
imp 2236 83
all 2237
imp 2238 83
+ 2184 1
= 2240 17
imp 2241 83
all 2242
imp 2243 83
imp 2239 2244
all 2245
spec 165 17 562
spec 2246 0 2247
spec 2233 111 2248
= 2191 2217
imp 2250 83
all 2251
imp 2252 83
= 2216 2190
imp 2254 83
all 2255
imp 2256 83
+ 126 2184
+ 2258 1
+ 2184 126
= 2259 2260
imp 2261 83
all 2262
imp 2263 83
+ 2260 1
= 2265 5
imp 2266 83
all 2267
imp 2268 83
= 2259 5
imp 2270 83
all 2271
imp 2272 83
imp 2269 2273
imp 2264 2274
+ 0 111
+ 2184 2197
+ 2277 1
= 2278 17
imp 2279 83
all 2280
imp 2281 83
= 2278 5
imp 2283 83
all 2284
imp 2285 83
imp 107 2286
imp 2282 2287
all 2288
+ 17 111
spec 124 2290 562
spec 2289 2180 2291
spec 2275 2276 2292
= 2290 2180
= 2215 1
imp 2295 2273
spec 109 2290 562
spec 2296 2180 2297
= 1 2190
+ 1 126
= 127 2300
spec 15 111 562
spec 2301 17 2302
refl 2180
law 2304
subst 2299 2180 2290 2303 2305
mp 2294 2298 2306
mp 2257 2293 2307
= 127 2217
imp 2309 83
all 2310
imp 2311 83
= 2265 2184
imp 2313 83
all 2314
imp 2315 83
= 2240 5
imp 2317 83
all 2318
imp 2319 83
imp 2320 2269
imp 2316 2321
+ 2197 2184
+ 2323 1
= 2324 17
imp 2325 83
all 2326
imp 2327 83
= 2324 5
imp 2329 83
all 2330
imp 2331 83
imp 107 2332
imp 2328 2333
all 2334
spec 124 2180 562
spec 2335 111 2336
spec 2322 2276 2337
mp 2195 2338 562
= 111 2276
= 126 1
imp 2341 2320
spec 109 111 562
spec 2342 2276 2343
= 1 2217
spec 3 111 562
refl 2276
law 2347
subst 2345 2276 111 2346 2348
mp 2340 2344 2349
mp 2312 2339 2350
mp 2253 2308 2351
mp 2221 2249 2352
mp 2213 2214 2353
mp 2196 2209 2354
intro 2355
* 2184 5
+ 2357 1
= 2358 126
imp 2359 83
all 2360
imp 2361 83
= 2191 2357
imp 2363 83
all 2364
imp 2365 83
* 2197 17
= 2265 2367
imp 2368 83
all 2369
imp 2370 83
+ 2367 1
= 2372 5
imp 2373 83
all 2374
imp 2375 83
imp 2376 2269
imp 2371 2377
spec 2335 2175 2336
spec 2378 111 2379
= 2180 2175
= 2190 1
imp 2382 2269
spec 109 2180 562
spec 2383 2175 2384
= 1 2357
refl 2175
law 2387
subst 2386 2175 2180 562 2388
mp 2381 2385 2389
mp 2366 2380 2390
* 2184 17
+ 2392 1
= 2393 126
imp 2394 83
all 2395
imp 2396 83
= 2358 2392
imp 2398 83
all 2399
imp 2400 83
* 2197 111
= 2372 2402
imp 2403 83
all 2404
imp 2405 83
+ 2402 1
= 2407 5
imp 2408 83
all 2409
imp 2410 83
imp 2411 2376
imp 2406 2412
v n7
* 2414 111
+ 2415 1
= 2416 17
imp 2417 83
all 2418
imp 2419 83
= 2416 5
imp 2421 83
all 2422
imp 2423 83
imp 107 2424
imp 2420 2425
all 2426
* 126 5
spec 124 2175 562
spec 2427 2428 2429
spec 2413 111 2430
= 2240 2184
imp 2432 83
all 2433
imp 2434 83
+ 2197 1
= 2436 2197
imp 2437 83
all 2438
imp 2439 83
* 2197 5
= 2372 2441
imp 2442 83
all 2443
imp 2444 83
imp 107 2445
imp 2440 2446
+ 2414 1
= 2448 2414
imp 2449 83
all 2450
imp 2451 83
* 2414 17
+ 2453 1
* 2414 5
= 2454 2455
imp 2456 83
all 2457
imp 2458 83
imp 107 2459
imp 2452 2460
all 2461
v n8
+ 2463 1
= 2464 111
imp 2465 83
all 2466
imp 2467 83
* 2463 17
+ 2469 1
= 2470 147
imp 2471 83
all 2472
imp 2473 83
imp 107 2474
imp 2468 2475
all 2476
all 2477
spec 156 126 562
spec 2478 126 2479
spec 2462 1 2480
spec 2447 5 2481
spec 91 126 562
mp 2435 2482 2483
imp 120 83
= 8 111
imp 2486 83
all 2487
imp 2488 83
imp 2485 2489
spec 205 5 562
spec 2490 1 2491
mp 199 2492 562
mp 203 2484 2493
mp 2401 2431 2494
= 2428 111
= 2392 1
imp 2497 2411
spec 109 2428 562
spec 2498 111 2499
mp 2496 2500 562
mp 2397 2495 2501
mp 2362 2391 2502
mp 2195 2356 2503
mp 2189 562 2504
intro 2505
= 2198 126
imp 2507 83
all 2508
imp 2509 83
spec 2508 1 562
+ 126 2185
= 2512 2190
+ 1 2441
= 2514 2300
= 2441 126
imp 2515 2516
+ 1 2453
= 2518 13
= 2453 5
imp 2519 2520
all 2521
spec 46 2185 562
spec 2522 111 2523
spec 2517 126 2524
+ 2184 2441
= 2526 1
+ 2392 2185
+ 2402 2441
= 2529 1
* 2184 25
* 2197 134
= 2532 1
= 2532 2198
refl 2531
law 2535
subst 2534 25 5 562 2536
subst 2533 2357 2190 562 2537
= 1 2532
* 2197 112
+ 2402 2198
= 2540 2541
* 2414 8
* 2414 1
+ 2455 2544
= 2543 2545
all 2546
spec 74 2184 562
spec 2547 17 2548
spec 2542 1 2549
subst 2539 2531 2528 2550 2536
subst 2530 2531 2190 2538 2551
= 2526 2514
= 1 2402
refl 2392
law 2555
subst 2554 2392 126 562 2556
refl 2512
law 2558
subst 2553 126 2392 2557 2559
subst 2527 2528 2190 2552 2560
mp 2513 2525 2561
mp 2186 2511 2562
intro 2563
mp 2510 562 2564
intro 2565
gen 2566
mp 106 562 2567
intro 2568
dne 2569
mp 2189 562 2570
intro 2571
mp 199 2506 2572
intro 2573
dne 2574
mp 2189 562 2575
intro 2576
gen 2577
mp 2183 562 2578
intro 2579
dne 2580
mp 2179 562 2581
intro 2582
gen 2583
mp 488 562 2584
intro 2585
dne 2586
intro 2587
intro 2588
gen 2589
gen 2590
gen 2591
mp 502 2174 2592
intro 2593
spec 212 0 1526
mp 482 2595 562
spec 96 1 562
mp 96 2596 2597
intro 2598
gen 2599
mp 484 2594 2600
intro 2601
= 250 126
imp 2603 83
all 2604
imp 2605 83
= 335 244
imp 2607 83
all 2608
imp 2609 83
imp 2610 83
imp 2606 2611
imp 2612 83
imp 2613 107
all 2614
imp 2615 463
imp 305 2616
all 2617
imp 2618 83
imp 328 2619
imp 2620 83
imp 473 2621
imp 2621 473
imp 2623 83
imp 2622 2624
spec 457 5 562
mp 2623 562 562
intro 2627
intro 2628
mp 2625 2626 2629
intro 2630
dne 2631
mp 328 562 562
= 59 126
imp 2634 83
all 2635
imp 2636 83
imp 2637 83
imp 2489 2638
imp 305 2639
spec 2640 1 562
mp 305 2641 562
imp 2006 83
imp 2643 2489
spec 239 5 562
spec 2644 1 2645
imp 2613 83
all 2647
spec 292 17 562
= 335 126
imp 2650 83
all 2651
imp 2652 83
spec 180 111 562
* 270 270
+ 2655 1
= 2656 126
imp 2657 83
all 2658
imp 2659 83
= 335 2655
imp 2661 83
all 2662
imp 2663 83
s 2184
+ 2665 1
* 334 334
= 2666 2667
imp 2668 83
all 2669
imp 2670 83
+ 2667 1
= 2672 5
imp 2673 83
all 2674
imp 2675 83
= 2666 5
imp 2677 83
all 2678
imp 2679 83
imp 2676 2680
imp 2671 2681
s 2197
+ 2683 1
= 2684 17
imp 2685 83
all 2686
imp 2687 83
= 2684 5
imp 2689 83
all 2690
imp 2691 83
imp 107 2692
imp 2688 2693
all 2694
* 167 167
spec 124 270 562
spec 2695 2696 2697
spec 2682 111 2698
mp 2664 2699 562
= 2656 241
imp 2701 83
all 2702
imp 2703 83
= 2672 422
imp 2705 83
all 2706
imp 2707 83
= 423 5
imp 2709 83
all 2710
imp 2711 83
imp 2712 2676
imp 2708 2713
* 2665 2665
+ 2715 1
= 2716 17
imp 2717 83
all 2718
imp 2719 83
= 2716 5
imp 2721 83
all 2722
imp 2723 83
imp 107 2724
imp 2720 2725
all 2726
* 1 1
spec 124 2696 562
spec 2727 2728 2729
spec 2714 111 2730
= 335 17
imp 2732 83
all 2733
imp 2734 83
= 335 5
imp 2736 83
all 2737
imp 2738 83
= 2672 69
imp 2740 83
all 2741
imp 2742 83
imp 2739 2743
imp 2735 2744
= 2666 111
imp 2746 83
all 2747
imp 2748 83
* 2665 17
+ 2750 1
= 2751 147
imp 2752 83
all 2753
imp 2754 83
imp 107 2755
imp 2749 2756
all 2757
= 2684 111
imp 2759 83
all 2760
imp 2761 83
* 2683 17
+ 2763 1
= 2764 147
imp 2765 83
all 2766
imp 2767 83
imp 107 2768
imp 2762 2769
all 2770
all 2771
spec 156 167 562
spec 2772 1 2773
spec 2758 167 2774
spec 2745 1 2775
= 432 17
imp 2777 83
all 2778
imp 2779 83
imp 120 2739
imp 339 2781
= 2666 17
imp 2783 83
all 2784
imp 2785 83
imp 107 2680
imp 2786 2787
all 2788
spec 124 167 562
spec 2789 5 2790
spec 2782 1 2791
mp 2780 2792 562
= 250 2184
imp 2794 83
all 2795
imp 2796 83
= 2666 244
imp 2798 83
all 2799
imp 2800 83
imp 2801 83
imp 2797 2802
imp 2803 83
imp 2804 120
spec 2805 1 562
mp 2613 2806 562
mp 107 2793 2807
mp 2006 2776 2808
mp 2006 2809 2808
mp 2704 2731 2810
mp 2606 562 562
intro 2812
intro 2813
mp 2612 562 2814
intro 2815
dne 2816
mp 2606 2811 2817
mp 2660 2700 2818
mp 2653 2654 2819
mp 83 562 2820
intro 2821
gen 2822
mp 2648 2649 2823
intro 2824
dne 2825
intro 2826
mp 237 2646 2827
mp 203 2642 2828
mp 462 2829 562
intro 2830
intro 2831
intro 2832
gen 2833
mp 2618 2633 2834
intro 2835
mp 2621 2632 2836
intro 2837
intro 2838
intro 2839
gen 2840
gen 2841
mp 478 2602 2842
intro 2843
mp 305 562 562
intro 2845
intro 2846
mp 317 562 2847
intro 2848
dne 2849
mp 305 562 2850
imp 439 83
all 2852
spec 292 5 562
imp 311 2203
imp 2637 2855
all 2856
imp 2857 83
imp 2023 2858
imp 2859 83
= 168 111
imp 2861 83
all 2862
imp 2863 83
= 70 111
imp 2865 83
all 2866
imp 2867 83
imp 2006 319
imp 2023 2869
imp 497 2870
spec 332 5 562
spec 2871 17 2872
mp 2868 2873 562
mp 328 2874 562
= 7 111
imp 2876 83
all 2877
imp 2878 83
= 432 167
imp 2880 83
all 2881
imp 2882 83
imp 185 2006
imp 2883 2884
imp 107 2739
imp 2735 2886
all 2887
spec 124 6 562
spec 2888 192 2889
spec 2885 17 2890
= 432 6
imp 2892 83
all 2893
imp 2894 83
imp 120 2895
spec 174 5 562
spec 2896 1 2897
imp 2613 120
spec 2899 1 562
mp 439 2900 562
mp 107 2898 2901
mp 172 2891 2902
= 7 126
imp 2904 83
all 2905
imp 2906 83
imp 2613 2907
spec 368 17 562
mp 2023 562 562
intro 2910
intro 2911
mp 2859 562 2912
intro 2913
dne 2914
mp 2023 2909 2915
spec 2908 1 2916
mp 439 2917 562
mp 2879 2903 2918
mp 2864 2875 2919
mp 2860 2920 562
mp 83 562 2921
intro 2922
gen 2923
mp 2853 2854 2924
intro 2925
dne 2926
intro 2927
intro 2928
intro 2929
gen 2930
mp 449 2851 2931
intro 2932
intro 2933
mp 453 562 2934
spec 420 1 562
mp 305 2936 562
mp 319 2937 562
imp 2804 107
all 2939
imp 2940 2638
imp 305 2941
spec 2942 1 562
= 51 1
imp 2944 83
imp 2945 305
imp 398 2946
spec 209 51 562
spec 2947 1 2948
= 0 1
imp 2950 83
imp 2951 398
imp 96 2952
spec 209 0 562
spec 2953 1 2954
mp 96 2955 2597
imp 2196 83
spec 393 1 562
spec 392 17 2958
= 64 17
spec 460 5 562
* 5 17
= 2962 1
= 1 69
= 70 1945
spec 66 5 562
spec 2965 1 2966
refl 59
law 2968
subst 2964 59 64 2967 2969
subst 2963 59 17 562 2970
mp 2960 2961 2971
intro 2972
mp 462 2959 2973
= 0 17
= 221 111
imp 2976 83
all 2977
imp 2978 83
imp 398 2951
spec 188 0 562
spec 2980 17 2981
= 221 300
imp 2983 83
all 2984
imp 2985 83
imp 305 398
imp 2986 2987
imp 107 398
imp 343 2989
all 2990
spec 124 51 562
spec 2991 300 2992
spec 2988 17 2993
spec 101 51 562
mp 2986 2994 2995
mp 2023 2996 562
mp 2979 2982 2997
mp 2975 2998 2206
intro 2999
mp 2957 2974 3000
refl 0
law 3002
subst 190 0 1 562 3003
mp 190 3001 3004
intro 3005
mp 2951 2956 3006
mp 398 2949 3007
= 5 17
= 17 1
imp 3010 83
imp 2006 3011
spec 188 5 562
spec 3012 17 3013
mp 2864 3014 562
= 70 17
refl 1
law 3017
subst 312 1 51 562 3018
spec 53 5 562
subst 3016 51 1 3019 3020
subst 2964 59 5 3021 2969
subst 3010 59 17 562 3022
mp 3009 3015 3023
intro 3024
refl 51
law 3026
subst 310 51 1 562 3027
mp 310 3025 3028
intro 3029
mp 2945 3008 3030
mp 305 2943 3031
= 423 126
imp 3033 83
all 3034
imp 3035 83
* 111 111
+ 3037 1
= 3038 2184
imp 3039 83
all 3040
imp 3041 83
imp 3042 2805
= 423 2197
imp 3044 83
all 3045
imp 3046 83
= 250 2197
imp 3048 83
all 3049
imp 3050 83
= 2684 244
imp 3052 83
all 3053
imp 3054 83
imp 3055 83
imp 3051 3056
imp 3057 83
imp 3058 107
imp 3047 3059
all 3060
spec 443 111 562
spec 3061 5 3062
spec 3043 1 3063
* 111 17
+ 3065 1
= 3066 126
imp 3067 83
all 3068
imp 3069 83
= 423 3065
imp 3071 83
all 3072
imp 3073 83
* 126 111
= 3038 3075
imp 3076 83
all 3077
imp 3078 83
+ 3075 1
= 3080 5
imp 3081 83
all 3082
imp 3083 83
= 3038 5
imp 3085 83
all 3086
imp 3087 83
imp 3084 3088
imp 3079 3089
* 126 126
+ 3091 1
= 3092 17
imp 3093 83
all 3094
imp 3095 83
= 3092 5
imp 3097 83
all 3098
imp 3099 83
imp 107 3100
imp 3096 3101
all 3102
spec 124 241 562
spec 3103 69 3104
spec 3090 111 3105
= 25 17
imp 3107 83
all 3108
imp 3109 83
= 25 111
imp 3111 83
all 3112
imp 3113 83
= 112 126
imp 3115 83
all 3116
imp 3117 83
= 3038 2428
imp 3119 83
all 3120
imp 3121 83
imp 120 3122
imp 3118 3123
= 127 2184
imp 3125 83
all 3126
imp 3127 83
= 146 2357
imp 3129 83
all 3130
imp 3131 83
imp 107 3132
imp 3128 3133
all 3134
= 2240 111
imp 3136 83
all 3137
imp 3138 83
= 2393 147
imp 3140 83
all 3141
imp 3142 83
imp 107 3143
imp 3139 3144
all 3145
all 3146
spec 156 5 562
spec 3147 17 3148
spec 3135 5 3149
spec 3124 5 3150
imp 116 83
= 127 5
imp 3153 83
all 3154
imp 3155 83
imp 3156 83
= 8 126
imp 3158 83
all 3159
imp 3160 83
imp 3157 3161
spec 205 17 562
spec 3162 5 3163
mp 3152 3164 562
mp 3114 3151 3165
spec 91 5 562
mp 3110 3166 3167
mp 3074 3106 3168
= 69 111
= 3065 1
imp 3171 3084
spec 109 69 562
spec 3172 111 3173
mp 3170 3174 562
mp 3070 3169 3175
mp 3036 3064 3176
mp 2613 3177 562
intro 3178
gen 3179
mp 2615 3032 3180
mp 462 3181 2973
mp 83 562 3182
intro 3183
all 2899
spec 2942 5 562
mp 328 3186 562
= 3038 126
imp 3188 83
all 3189
imp 3190 83
= 3092 2184
imp 3192 83
all 3193
imp 3194 83
imp 2804 3156
imp 3195 3196
spec 3061 17 3062
spec 3197 1 3198
= 3038 3065
imp 3200 83
all 3201
imp 3202 83
= 3092 3075
imp 3204 83
all 3205
imp 3206 83
imp 3084 3100
imp 3207 3208
* 2184 2184
+ 3210 1
= 3211 17
imp 3212 83
all 3213
imp 3214 83
= 3211 5
imp 3216 83
all 3217
imp 3218 83
imp 107 3219
imp 3215 3220
all 3221
spec 124 422 562
spec 3222 69 3223
spec 3209 111 3224
= 112 111
imp 3226 83
all 3227
imp 3228 83
= 127 126
imp 3230 83
all 3231
imp 3232 83
= 3092 2428
imp 3234 83
all 3235
imp 3236 83
imp 3156 3237
imp 3233 3238
= 2393 2357
imp 3240 83
all 3241
imp 3242 83
imp 107 3243
imp 2435 3244
all 3245
= 2436 111
imp 3247 83
all 3248
imp 3249 83
= 2372 147
imp 3251 83
all 3252
imp 3253 83
imp 107 3254
imp 3250 3255
all 3256
all 3257
spec 156 17 562
spec 3258 17 3259
spec 3246 17 3260
spec 3239 5 3261
spec 91 17 562
mp 3229 3262 3263
mp 116 3264 562
mp 3203 3225 3265
mp 3070 3266 3175
mp 3191 3199 3267
mp 2613 3268 562
intro 3269
gen 3270
mp 3185 3187 3271
mp 2868 3272 562
mp 83 562 3273
intro 3274
mp 199 3184 3275
intro 3276
dne 3277
mp 83 562 3278
intro 3279
gen 3280
mp 308 562 3281
intro 3282
dne 3283
intro 3284
mp 233 562 562
intro 3286
intro 3287
mp 411 562 3288
intro 3289
dne 3290
mp 233 3285 3291
intro 3292
mp 411 562 2847
intro 3294
dne 3295
mp 305 3293 3296
intro 3297
mp 412 562 562
intro 3299
intro 3300
mp 414 562 3301
intro 3302
dne 3303
mp 412 3298 3304
intro 3305
mp 309 562 562
intro 3307
intro 3308
mp 414 562 3309
intro 3310
dne 3311
mp 309 3306 3312
intro 3313
mp 415 3314 562
mp 83 562 3315
intro 3316
gen 3317
mp 417 2938 3318
intro 3319
dne 3320
intro 3321
dne 3322
intro 3323
mp 449 562 562
intro 3325
intro 3326
mp 451 562 3327
intro 3328
dne 3329
mp 449 3324 3330
intro 3331
mp 451 562 2847
intro 3333
dne 3334
mp 305 3332 3335
intro 3336
mp 452 3337 562
intro 3338
mp 454 2935 3339
intro 3340
gen 3341
mp 458 2844 3342
intro 3343
spec 239 1 562
spec 238 5 3345
= 432 111
imp 3347 83
all 3348
imp 3349 83
spec 180 17 562
+ 244 1
= 3352 111
imp 3353 83
all 3354
imp 3355 83
= 335 2696
imp 3357 83
all 3358
imp 3359 83
+ 2696 1
= 3361 5
imp 3362 83
all 3363
imp 3364 83
imp 3365 2739
imp 3360 3366
* 192 192
spec 2789 3368 2790
spec 3367 17 3369
mp 436 562 562
intro 3371
intro 3372
mp 438 562 3373
intro 3374
dne 3375
mp 436 3370 3376
= 3352 422
imp 3378 83
all 3379
imp 3380 83
= 3361 3037
imp 3382 83
all 3383
imp 3384 83
imp 3088 3365
imp 3385 3386
= 2656 17
imp 3388 83
all 3389
imp 3390 83
= 2656 5
imp 3392 83
all 3393
imp 3394 83
imp 107 3395
imp 3391 3396
all 3397
spec 124 3368 562
spec 3398 241 3399
spec 3387 17 3400
= 3361 147
imp 3402 83
all 3403
imp 3404 83
imp 185 3405
imp 2864 3406
= 432 126
imp 3408 83
all 3409
imp 3410 83
* 270 17
+ 3412 1
= 3413 2428
imp 3414 83
all 3415
imp 3416 83
imp 107 3417
imp 3411 3418
all 3419
* 334 17
+ 3421 1
= 3422 147
imp 3423 83
all 3424
imp 3425 83
imp 107 3426
imp 339 3427
all 3428
all 3429
spec 156 192 562
spec 3430 5 3431
spec 3420 192 3432
spec 3407 5 3433
mp 233 3434 562
mp 233 3435 562
mp 3381 3401 3436
mp 427 3437 562
mp 3356 3377 3438
mp 3350 3351 3439
intro 3440
mp 410 3346 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
mp 444 3344 3447
intro 3448
spec 381 1 562
mp 305 3450 562
mp 319 3451 562
imp 2879 83
imp 305 3453
imp 3454 83
imp 3455 83
imp 462 3456
imp 3457 83
imp 3458 83
all 3459
imp 3460 83
spec 3459 1 562
spec 392 5 2958
mp 309 3463 562
= 0 5
spec 2980 5 2981
spec 2988 5 2993
mp 2986 3467 2995
mp 328 3468 562
mp 343 3466 3469
refl 5
law 3471
subst 467 5 0 562 3472
mp 3465 3470 3473
intro 3474
mp 390 3464 3475
mp 190 3476 3004
intro 3477
mp 2951 2956 3478
mp 398 2949 3479
mp 310 562 3028
intro 3481
mp 2945 3480 3482
mp 305 562 3483
spec 209 1 562
spec 208 5 3485
spec 408 1 562
spec 407 5 3487
mp 309 3488 562
mp 390 3489 3475
mp 203 3486 3490
mp 370 3491 562
mp 233 3484 3492
intro 3493
mp 412 3307 3494
intro 3495
mp 415 3462 3496
intro 3497
intro 3498
mp 370 562 562
intro 3500
intro 3501
mp 372 562 3502
intro 3503
dne 3504
mp 370 3499 3505
intro 3506
mp 311 562 562
intro 3508
intro 3509
mp 372 562 3510
intro 3511
dne 3512
mp 311 3507 3513
intro 3514
mp 373 562 562
intro 3516
intro 3517
mp 375 562 3518
intro 3519
dne 3520
mp 373 3515 3521
intro 3522
mp 375 562 3309
intro 3524
dne 3525
mp 309 3523 3526
intro 3527
mp 376 3528 562
mp 3461 562 3529
intro 3530
gen 3531
mp 378 3452 3532
intro 3533
dne 3534
intro 3535
intro 3536
gen 3537
mp 421 3449 3538
intro 3539
+ 147 1
= 3541 17
imp 3542 83
all 3543
imp 3544 83
= 112 147
imp 3546 83
all 3547
imp 3548 83
= 127 145
imp 3550 83
all 3551
imp 3552 83
= 146 5
imp 3554 83
all 3555
imp 3556 83
imp 3557 3156
imp 3553 3558
imp 107 2320
imp 2244 3560
all 3561
spec 124 17 562
spec 3562 70 3563
spec 3559 5 3564
= 127 2428
imp 3566 83
all 3567
imp 3568 83
imp 398 3569
spec 404 17 562
spec 3570 1 3571
mp 190 562 3004
intro 3573
mp 2951 2956 3574
mp 398 3572 3575
mp 3549 3565 3576
= 147 1
imp 3578 3557
spec 109 70 562
spec 3579 5 3580
mp 294 3581 562
mp 3545 3577 3582
intro 3583
* 17 0
mul0 17
law 3586
= 147 485
refl 70
law 3589
subst 3588 1 0 562 3590
subst 3578 3585 0 3587 3591
= 1 147
subst 3593 70 5 562 3590
subst 3010 70 0 3592 3594
mp 389 562 3595
intro 3596
mp 191 3584 3597
mp 116 562 3598
intro 3599
gen 3600
mp 296 562 3601
intro 3602
dne 3603
intro 3604
intro 3605
gen 3606
gen 3607
mp 409 3540 3608
intro 3609
* 17 51
+ 3611 1
= 3612 69
imp 3613 83
all 3614
imp 3615 83
= 25 3611
imp 3617 83
all 3618
imp 3619 83
* 111 51
= 112 3621
imp 3622 83
all 3623
imp 3624 83
+ 3621 1
= 3626 5
imp 3627 83
all 3628
imp 3629 83
imp 3630 120
imp 3625 3631
= 127 17
imp 3633 83
all 3634
imp 3635 83
imp 107 3156
imp 3636 3637
all 3638
* 5 51
spec 124 5 562
spec 3639 3640 3641
spec 3632 59 3642
= 5 3640
imp 3010 120
spec 109 5 562
spec 3645 3640 3646
= 1 3611
refl 3640
law 3649
subst 3648 3640 5 3020 3650
mp 3644 3647 3651
mp 3620 3643 3652
= 3626 147
imp 3654 83
all 3655
imp 3656 83
imp 398 3657
imp 3229 3658
= 146 2428
imp 3660 83
all 3661
imp 3662 83
imp 107 3663
imp 3233 3664
all 3665
spec 3147 5 3148
spec 3666 51 3667
spec 3659 1 3668
mp 3110 3669 3167
mp 398 3670 562
mp 3616 3653 3671
intro 3672
gen 3673
gen 3674
mp 405 3610 3675
intro 3676
spec 387 1 562
subst 309 5 0 562 562
mp 386 3678 3679
mp 190 562 3680
intro 3681
intro 3682
intro 3683
gen 3684
gen 3685
mp 394 3677 3686
intro 3687
spec 49 1 562
* 0 5
= 1 3690
refl 48
law 3692
subst 3691 48 5 562 3693
subst 3010 48 0 3689 3694
mp 389 562 3695
intro 3696
gen 3697
mp 385 562 3698
intro 3699
dne 3700
intro 3701
gen 3702
mp 388 3688 3703
intro 3704
imp 467 83
imp 3706 83
imp 311 3707
imp 3708 83
imp 3709 83
imp 462 3710
imp 3711 83
imp 3712 83
all 3713
imp 3714 83
spec 3713 1 562
mp 370 3508 562
intro 3717
mp 373 3307 3718
intro 3719
mp 376 3716 3720
intro 3721
mp 3715 562 3722
intro 3723
dne 3724
intro 3725
intro 3726
gen 3727
mp 315 2845 3728
intro 3729
mp 318 562 3730
intro 3731
dne 3732
intro 3733
intro 3734
gen 3735
mp 382 3705 3736
intro 3737
imp 439 2879
imp 2023 3739
spec 365 5 562
spec 3740 1 3741
mp 328 3742 562
mp 269 3743 562
intro 3744
gen 3745
intro 3746
gen 3747
mp 369 3738 3748
intro 3749
imp 2485 2879
spec 235 5 562
spec 3751 1 3752
= 168 17
imp 3754 83
all 3755
imp 3756 83
spec 180 5 562
= 423 17
imp 3759 83
all 3760
imp 3761 83
= 168 422
imp 3763 83
all 3764
imp 3765 83
= 432 3037
imp 3767 83
all 3768
imp 3769 83
imp 3088 2006
imp 3770 3771
spec 2888 241 2889
spec 3772 5 3773
spec 361 5 562
mp 328 3775 562
mp 3766 3774 3776
= 423 241
imp 3778 83
all 3779
imp 3780 83
= 3038 422
imp 3782 83
all 3783
imp 3784 83
imp 2712 3088
imp 3785 3786
spec 3103 2728 3104
spec 3787 5 3788
= 3038 69
imp 3790 83
all 3791
imp 3792 83
imp 120 3793
imp 116 3794
spec 3147 1 3148
spec 154 5 3796
spec 3795 1 3797
mp 107 3798 562
mp 107 3799 562
mp 3781 3789 3800
mp 262 562 562
intro 3802
intro 3803
mp 268 562 3804
intro 3805
dne 3806
mp 262 3801 3807
mp 3762 3777 3808
mp 3757 3758 3809
intro 3810
mp 199 3753 3811
intro 3812
intro 3813
gen 3814
gen 3815
mp 366 3750 3816
intro 3817
s 1059
+ 3819 1
= 3820 241
imp 3821 83
all 3822
imp 3823 83
= 7 3819
imp 3825 83
all 3826
imp 3827 83
s 1799
= 168 3829
imp 3830 83
all 3831
imp 3832 83
+ 3829 1
= 3834 5
imp 3835 83
all 3836
imp 3837 83
imp 3838 185
imp 3833 3839
imp 107 2006
imp 2780 3841
all 3842
s 55
spec 124 192 562
spec 3843 3844 3845
spec 3840 2728 3846
= 192 3844
= 6 1
imp 3849 185
spec 109 192 562
spec 3850 3844 3851
= 1 3819
= 3819 1
spec 15 1 562
spec 14 51 3855
= 1 1833
= 1833 1
+ 1 0
s 3859
= 1841 192
add0 1
law 3862
refl 3860
law 3864
subst 3861 3859 1 3863 3865
addS 1 0
law 3867
subst 3858 3860 192 3866 3868
refl 1558
law 3870
subst 3857 1558 192 3869 3871
= 3819 192
spec 56 1 562
refl 3844
law 3875
subst 3873 55 1 3874 3876
subst 3854 192 1558 3872 3877
subst 3854 1558 221 3856 3878
subst 3853 3844 221 3879 3876
subst 3849 1558 221 3856 3872
subst 3849 221 3844 3880 3881
mp 3848 3852 3882
mp 3828 3847 3883
= 3834 422
imp 3885 83
all 3886
imp 3887 83
imp 2712 3838
imp 3888 3889
* 51 111
s 3891
+ 3892 1
= 3893 17
imp 3894 83
all 3895
imp 3896 83
= 3893 5
imp 3898 83
all 3899
imp 3900 83
imp 107 3901
imp 3897 3902
all 3903
spec 124 3844 562
spec 3904 2728 3905
spec 3890 2728 3906
= 3834 69
imp 3908 83
all 3909
imp 3910 83
imp 107 3911
imp 343 3912
imp 328 3913
= 3834 147
imp 3915 83
all 3916
imp 3917 83
imp 107 3918
imp 343 3919
imp 2023 3920
all 3921
all 3922
spec 355 51 562
spec 3923 1 3924
spec 3922 1 3925
spec 3914 1 3926
mp 305 3927 562
spec 2988 1 2993
mp 2986 3929 2995
mp 305 3930 562
mp 398 3928 3931
spec 91 1 562
mp 91 3932 3933
mp 3824 3907 3934
= 2728 2728
= 241 1
imp 3937 2712
spec 109 2728 562
spec 3938 2728 3939
refl 2728
law 3941
mp 3936 3940 3942
mp 254 3935 3943
mp 3824 3884 3944
intro 3945
gen 3946
mp 362 3818 3947
intro 3948
= 345 3421
imp 3950 83
all 3951
imp 3952 83
* 2184 111
s 3954
+ 3955 1
* 2665 111
= 3956 3957
imp 3958 83
all 3959
imp 3960 83
+ 3957 1
= 3962 5
imp 3963 83
all 3964
imp 3965 83
= 3956 5
imp 3967 83
all 3968
imp 3969 83
imp 3966 3970
imp 3961 3971
* 2197 126
s 3973
+ 3974 1
= 3975 17
imp 3976 83
all 3977
imp 3978 83
= 3975 5
imp 3980 83
all 3981
imp 3982 83
imp 107 3983
imp 3979 3984
all 3985
* 270 5
s 147
spec 124 3988 562
spec 3986 3987 3989
spec 3972 70 3990
+ 145 51
+ 3992 1
= 3993 3421
imp 3994 83
all 3995
imp 3996 83
= 345 3992
imp 3998 83
all 3999
imp 4000 83
+ 3954 51
= 3956 4002
imp 4003 83
all 4004
imp 4005 83
+ 4002 1
= 4007 5
imp 4008 83
all 4009
imp 4010 83
imp 4011 3970
imp 4006 4012
+ 147 51
spec 3986 4014 3989
spec 4013 3987 4015
= 3988 4014
= 344 1
imp 4018 3970
spec 109 3988 562
spec 4019 4014 4020
* 5 111
+ 51 4022
= 1 3992
= 3992 1
+ 4022 51
* 17 126
+ 4027 1
+ 1 4027
= 4028 4029
spec 15 4022 562
spec 4030 51 4031
= 3992 1558
* 1 126
= 2175 4034
spec 66 111 562
spec 4035 5 4036
refl 4014
law 4038
subst 4033 147 4022 4037 4039
subst 4025 4026 4023 4032 4040
subst 4024 4014 4023 4041 4039
s 4022
+ 4027 51
= 1 4044
= 4044 1
+ 4022 0
s 4047
+ 4027 0
s 4049
= 4050 192
add0 4022
law 4052
refl 4048
law 4054
subst 4051 4047 4022 4053 4055
addS 4022 0
law 4057
subst 4046 4048 4043 4056 4058
refl 4026
law 4060
subst 4045 4026 4043 4059 4061
= 344 192
refl 3988
law 4064
subst 4063 147 4022 4037 4065
subst 4018 4043 4026 4062 4066
subst 4018 4026 4023 4032 4067
subst 4018 4023 4014 4042 4068
mp 4017 4021 4069
mp 4001 4016 4070
+ 145 17
+ 4072 1
= 4073 3421
imp 4074 83
all 4075
imp 4076 83
= 3993 4072
imp 4078 83
all 4079
imp 4080 83
+ 3954 111
= 4007 4082
imp 4083 83
all 4084
imp 4085 83
+ 4082 1
= 4087 5
imp 4088 83
all 4089
imp 4090 83
imp 4091 4011
imp 4086 4092
+ 3973 51
+ 4094 1
= 4095 17
imp 4096 83
all 4097
imp 4098 83
= 4095 5
imp 4100 83
all 4101
imp 4102 83
imp 107 4103
imp 4099 4104
all 4105
+ 147 5
spec 124 4014 562
spec 4106 4107 4108
spec 4093 3987 4109
= 146 145
imp 4111 83
all 4112
imp 4113 83
+ 3954 1
= 4115 3954
imp 4116 83
all 4117
imp 4118 83
+ 3954 5
= 4007 4120
imp 4121 83
all 4122
imp 4123 83
imp 398 4124
imp 4119 4125
+ 3973 1
= 4127 3973
imp 4128 83
all 4129
imp 4130 83
+ 3973 17
+ 4132 1
+ 3973 5
= 4133 4134
imp 4135 83
all 4136
imp 4137 83
imp 107 4138
imp 4131 4139
all 4140
* 2414 2184
+ 4142 1
= 4143 111
imp 4144 83
all 4145
imp 4146 83
+ 4142 17
+ 4148 1
= 4149 134
imp 4150 83
all 4151
imp 4152 83
imp 107 4153
imp 4147 4154
all 4155
all 4156
spec 143 147 562
spec 4157 147 4158
spec 4141 51 4159
spec 4126 5 4160
spec 91 147 562
mp 4114 4161 4162
mp 343 4163 562
mp 4081 4110 4164
= 4107 3987
= 4072 1
imp 4167 4091
spec 109 4107 562
spec 4168 3987 4169
+ 5 4022
= 1 3421
= 3421 1
+ 51 111
* 4174 5
+ 51 126
* 4176 17
= 4177 1
+ 1059 147
+ 1799 145
= 4180 1
+ 5 147
+ 17 145
= 4183 25
refl 4182
law 4185
subst 4184 147 4022 4037 4186
+ 1 145
= 4180 4188
refl 4179
law 4190
subst 4189 1059 5 1805 4191
subst 4181 4182 4171 4187 4192
* 4176 1
+ 55 2175
= 4194 4195
spec 1104 111 1105
spec 4196 5 4197
subst 4178 4179 4171 4193 4198
= 3421 1945
= 334 1
+ 111 51
spec 2301 51 2302
+ 126 51
= 1 4204
= 4204 1
+ 111 0
s 4207
+ 126 0
s 4209
= 4210 192
add0 111
law 4212
refl 4208
law 4214
subst 4211 4207 111 4213 4215
addS 111 0
law 4217
subst 4206 4208 270 4216 4218
refl 4202
law 4220
subst 4205 4202 270 4219 4221
subst 4201 4202 4174 4203 4222
refl 3987
law 4224
subst 4200 270 4174 4223 4225
subst 4173 4175 4171 4199 4226
subst 4172 3987 4171 4227 4225
+ 4022 5
spec 4030 5 4031
= 4072 42
refl 4107
law 4232
subst 4231 147 4022 4037 4233
subst 4167 4229 4171 4230 4234
subst 4167 4171 3987 4228 4235
mp 4166 4170 4236
mp 4077 4165 4237
mp 3997 4071 4238
mp 3953 3991 4239
= 2666 126
imp 4241 83
all 4242
imp 4243 83
= 3962 2428
imp 4245 83
all 4246
imp 4247 83
imp 120 4248
imp 4244 4249
= 2684 2184
imp 4251 83
all 4252
imp 4253 83
= 2764 2357
imp 4255 83
all 4256
imp 4257 83
imp 107 4258
imp 4254 4259
all 4260
s 2414
+ 4262 1
= 4263 111
imp 4264 83
all 4265
imp 4266 83
* 4262 17
+ 4268 1
= 4269 147
imp 4270 83
all 4271
imp 4272 83
imp 107 4273
imp 4267 4274
all 4275
all 4276
spec 156 270 562
spec 4277 17 4278
spec 4261 5 4279
spec 4250 1 4280
mp 339 4281 562
mp 107 4282 562
mp 3426 4240 4283
intro 4284
intro 4285
intro 4286
gen 4287
gen 4288
gen 4289
gen 4290
mp 356 3949 4291
intro 4292
= 17 51
imp 4294 83
imp 3011 319
imp 4295 4296
imp 497 4297
spec 323 5 562
spec 4298 1 4299
mp 297 4300 562
= 51 5
imp 305 2945
spec 188 51 562
spec 4303 5 4304
mp 328 4305 562
subst 467 5 51 562 3472
mp 4302 4306 4307
intro 4308
mp 299 4301 4309
spec 3012 1 3013
mp 185 4311 562
mp 186 4310 4312
intro 4313
intro 4314
intro 4315
gen 4316
gen 4317
mp 333 4293 4318
intro 4319
mp 315 562 562
intro 4321
intro 4322
mp 317 562 4323
intro 4324
dne 4325
spec 314 5 4326
mp 297 4327 562
mp 299 4328 562
mp 103 562 4329
intro 4330
intro 4331
intro 4332
intro 4333
gen 4334
gen 4335
mp 324 4320 4336
intro 4337
= 250 167
imp 4339 83
all 4340
imp 4341 83
s 167
+ 4343 1
= 4344 244
imp 4345 83
all 4346
imp 4347 83
imp 4348 83
imp 4342 4349
imp 4350 83
imp 4351 83
all 4352
imp 4353 83
imp 292 4354
all 4355
= 250 0
imp 4357 83
all 4358
imp 4359 83
= 221 244
imp 4361 83
all 4362
imp 4363 83
imp 4364 83
imp 4360 4365
imp 4366 83
imp 4367 83
all 4368
imp 4369 83
ind 292
spec 4368 0 562
mp 229 4372 562
intro 4373
mp 4370 4371 4374
= 250 334
imp 4376 83
all 4377
imp 4378 83
s 334
+ 4380 1
= 4381 244
imp 4382 83
all 4383
imp 4384 83
imp 4385 83
imp 4379 4386
imp 4387 83
imp 4388 83
all 4389
imp 4390 83
imp 439 4391
spec 288 5 562
spec 4392 1 4393
mp 269 4394 562
mp 286 562 4395
intro 4396
gen 4397
mp 291 562 4398
intro 4399
dne 4400
intro 4401
gen 4402
mp 4356 4375 4403
mp 293 4338 4404
intro 4405
= 3352 167
imp 4407 83
all 4408
imp 4409 83
s 6
* 4411 4411
= 4344 4412
imp 4413 83
all 4414
imp 4415 83
imp 4416 83
imp 4410 4417
imp 4418 83
spec 284 192 562
* 4343 4343
= 7 4421
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
imp 3365 4426
imp 4427 83
= 8 2696
imp 4429 83
all 4430
imp 4431 83
= 244 1
imp 4432 4433
imp 3365 4434
spec 213 3368 562
spec 4435 6 4436
= 276 5
imp 4438 83
all 4439
imp 4440 83
imp 4441 83
= 8 270
imp 4443 83
all 4444
imp 4445 83
imp 4442 4446
spec 239 6 562
spec 4447 3368 4448
mp 4349 4449 562
mp 4410 4437 4450
mp 266 562 562
intro 4452
intro 4453
mp 268 562 4454
intro 4455
dne 4456
mp 266 4451 4457
spec 257 192 562
subst 4428 3368 6 4458 4459
mp 4419 4420 4460
intro 4461
mp 286 562 4462
intro 4463
spec 284 1 562
= 25 167
imp 4466 83
all 4467
imp 4468 83
imp 120 2712
imp 427 4470
= 3038 17
imp 4472 83
all 4473
imp 4474 83
imp 107 3088
imp 4475 4476
all 4477
spec 124 2728 562
spec 4478 5 4479
spec 4471 6 4480
mp 262 4481 3807
spec 101 5 562
mp 4469 4482 4483
mp 4342 562 4484
mp 4348 4485 562
intro 4486
mp 4351 4465 4487
intro 4488
mp 286 562 4489
intro 4490
mp 4349 4464 4491
intro 4492
dne 4493
intro 4494
gen 4495
gen 4496
mp 289 4406 4497
intro 4498
spec 91 2728 562
mp 254 562 4500
spec 248 1 562
mp 248 4501 4502
intro 4503
gen 4504
mp 258 4499 4505
intro 4506
s 2728
+ 1 1
+ 4508 4509
= 4510 3368
spec 246 4509 562
+ 242 1754
= 4513 1
+ 1 2728
+ 1 4515
+ 51 4516
= 1 244
* 221 221
* 616 616
= 4520 1
+ 221 4515
spec 620 1 621
spec 619 4515 4523
* 1 221
+ 1055 4525
* 5 616
+ 1789 4527
= 4528 1
+ 221 4525
+ 616 4527
= 4531 617
= 4527 1
+ 52 2728
+ 3640 241
+ 1 241
= 4535 4536
spec 53 1 562
refl 4534
law 4539
subst 4537 52 1 4538 4540
* 5 221
+ 3640 59
= 4542 4543
spec 74 1 562
spec 73 51 4545
spec 4544 1 4546
subst 4533 4534 4515 4541 4547
refl 4530
law 4549
subst 4532 4525 4515 4548 4550
+ 1 4527
= 4528 4552
= 1789 1
= 1798 1
+ 51 55
= 1802 221
refl 4556
law 4558
subst 4557 55 1 3874 4559
+ 1 1059
= 1798 4561
refl 1056
law 4563
subst 4562 222 51 1045 4564
subst 4555 4556 221 4560 4565
spec 1057 1 1064
subst 4554 1056 221 4566 4567
refl 4526
law 4569
subst 4553 1055 221 4568 4570
subst 4529 4530 4522 4551 4571
spec 1104 1 1105
spec 1103 221 4573
subst 4521 4526 4522 4572 4574
subst 4521 4522 4517 4524 4575
* 221 192
* 616 6
= 4578 1101
refl 4577
law 4580
subst 4579 192 221 3881 4581
* 1 6
= 244 4583
refl 3368
law 4585
subst 4584 192 221 3881 4586
subst 4433 4577 4519 4582 4587
subst 4433 4519 4517 4576 4588
subst 4518 3368 4517 4589 4586
+ 51 2728
+ 4591 4509
+ 51 241
+ 4593 1754
= 4594 1
+ 2728 4509
+ 51 4596
+ 241 1754
+ 51 4598
= 4599 221
= 4598 1
+ 2728 1
+ 1 4602
+ 241 5
+ 5 4604
= 4605 8
= 250 4536
spec 15 2728 562
spec 4607 1 4608
refl 4603
law 4610
subst 4606 4602 4515 4609 4611
+ 241 8
+ 5 250
= 4613 4614
+ 422 8
+ 5 423
= 4616 4617
all 4618
spec 34 2728 562
spec 4619 1 4620
spec 4615 1 4621
subst 4601 4603 4516 4612 4622
refl 4597
law 4624
subst 4600 4596 4516 4623 4625
+ 4593 1
+ 51 250
= 4627 4628
spec 620 2728 621
spec 4629 4509 4630
subst 4595 4597 4517 4626 4631
+ 1 1754
= 4513 4633
= 242 1
+ 2728 51
spec 4607 51 4608
+ 241 51
= 1 4638
= 4638 1
+ 2728 0
s 4641
+ 241 0
s 4643
= 4644 192
add0 2728
law 4646
refl 4642
law 4648
subst 4645 4641 2728 4647 4649
addS 2728 0
law 4651
subst 4640 4642 4508 4650 4652
refl 4636
law 4654
subst 4639 4636 4508 4653 4655
subst 4635 4636 4591 4637 4656
refl 4510
law 4658
subst 4634 4508 4591 4657 4659
subst 4514 4592 4517 4632 4660
subst 4514 4517 3368 4590 4661
mp 4511 4512 4662
intro 4663
gen 4664
mp 249 4507 4665
intro 4666
mp 185 562 2040
intro 4668
dne 4669
intro 4670
gen 4671
gen 4672
mp 240 4667 4673
intro 4674
mp 203 3486 2493
spec 3645 1 3646
subst 312 1 5 562 3018
mp 103 4677 4678
mp 107 562 4679
intro 4680
mp 370 4676 4681
intro 4682
gen 4683
gen 4684
mp 236 4675 4685
intro 4686
+ 215 0
= 4688 0
spec 218 0 562
= 4688 1
+ 0 0
add0 0
law 4693
= 4688 3859
mul0 0
law 4696
refl 4688
law 4698
subst 4695 215 0 4697 4699
subst 4691 4692 0 4694 4700
mp 4689 4690 4701
intro 4702
mp 220 562 4703
= 860 222
spec 224 0 562
= 860 1
= 1 222
refl 222
law 4709
subst 4708 222 51 1045 4710
subst 4707 51 222 4711 864
mp 4705 4706 4712
intro 4713
mp 226 4704 4714
intro 4715
mp 229 4687 4716
intro 4717
spec 2888 1 2889
spec 3842 5 4719
imp 3011 2006
imp 120 4721
spec 209 5 562
spec 4722 1 4723
mp 107 4724 562
mp 186 4725 562
mp 185 4720 4726
mp 203 4727 562
mp 3757 3758 4728
intro 4729
dne 4730
intro 4731
intro 4732
gen 4733
gen 4734
mp 214 4718 4735
intro 4736
spec 197 1 562
mp 191 4738 562
spec 337 1 562
+ 334 5
= 4741 1
= 1 132
refl 134
law 4744
subst 4743 134 17 562 4745
subst 2203 17 134 4746 2205
= 4741 127
subst 467 5 192 562 3472
+ 1 111
+ 51 4750
+ 111 192
+ 126 6
= 1 4753
= 4753 1
+ 111 221
+ 126 616
= 4757 1
+ 51 112
+ 51 2222
= 4760 221
spec 2301 1 2302
refl 4759
law 4763
subst 4761 112 4750 4762 4764
+ 126 221
+ 51 127
= 4766 4767
+ 2184 8
+ 5 2240
= 4769 4770
all 4771
spec 34 111 562
spec 4772 51 4773
spec 4768 1 4774
subst 4758 4759 4751 4765 4775
= 4753 127
refl 4752
law 4778
subst 4777 192 221 3881 4779
subst 4755 4756 4751 4776 4780
subst 4754 4752 4751 4781 4779
+ 4174 1
+ 4176 5
= 4784 1
+ 4176 1
= 4786 4767
spec 620 111 621
spec 4787 1 4788
subst 4785 4759 4751 4765 4789
= 4741 13
refl 432
law 4792
subst 4791 270 4174 4223 4793
subst 4742 4783 4751 4790 4794
subst 4742 4751 4752 4782 4795
subst 4748 192 5 4749 4796
subst 4742 134 17 4747 4797
mp 2777 4740 4798
intro 4799
mp 339 562 4800
intro 4801
gen 4802
mp 195 4739 4803
intro 4804
dne 4805
mp 2780 562 4806
intro 4807
= 111 1
= 111 112
subst 312 1 0 562 3018
= 1 4207
add0 17
law 4813
refl 1842
law 4815
subst 4812 1842 17 4814 4816
subst 4810 0 1 4811 4817
subst 4809 25 5 562 4818
mp 37 562 4819
intro 4820
dne 4821
mp 2780 562 4822
intro 4823
mp 191 4808 4824
intro 4825
dne 4826
mp 2780 562 4827
intro 4828
gen 4829
mp 106 562 4830
intro 4831
dne 4832
intro 4833
intro 4834
gen 4835
gen 4836
mp 210 4737 4837
intro 4838
= 8 167
imp 4840 83
all 4841
imp 4842 83
imp 237 4843
all 4844
imp 205 4845
all 4846
imp 96 83
imp 4848 482
all 4849
ind 205
mp 96 562 2597
intro 4852
dne 4853
intro 4854
gen 4855
mp 4850 4851 4856
= 25 270
imp 4858 83
all 4859
imp 4860 83
= 8 334
imp 4862 83
all 4863
imp 4864 83
spec 174 1 562
spec 173 17 4866
spec 3162 1 562
= 335 6
imp 4869 83
all 4870
imp 4871 83
imp 3156 4872
spec 174 17 562
spec 4873 1 4874
mp 120 4875 562
subst 2739 192 5 4749 4876
mp 2780 562 4877
intro 4878
mp 2485 4868 4879
mp 2489 4867 4880
subst 4865 192 5 4749 4881
mp 4861 562 4882
intro 4883
gen 4884
mp 195 4739 4885
intro 4886
dne 4887
mp 4843 562 4888
intro 4889
spec 96 6 562
subst 4446 0 1 4811 4891
mp 4843 562 4892
intro 4893
mp 191 4890 4894
intro 4895
dne 4896
intro 4897
gen 4898
intro 4899
gen 4900
mp 4847 4857 4901
mp 206 4839 4902
intro 4903
= 192 0
imp 4905 83
= 6 192
imp 4907 83
all 4908
imp 4909 83
imp 4906 4910
imp 197 4911
all 4912
= 0 0
imp 4914 83
= 0 192
imp 4916 83
all 4917
imp 4918 83
imp 4915 4919
ind 197
mp 4914 562 3003
intro 4922
dne 4923
intro 4924
mp 4920 4921 4925
= 192 192
spec 4908 1 562
refl 192
law 4929
mp 4927 4928 4930
intro 4931
intro 4932
intro 4933
gen 4934
mp 4913 4926 4935
mp 198 4904 4936
intro 4937
mp 185 4720 562
spec 109 1 562
spec 108 5 4940
subst 467 5 1 562 3472
mp 312 4941 4942
mp 203 4939 4943
mp 3757 3758 4944
intro 4945
intro 4946
gen 4947
gen 4948
mp 189 4938 4949
intro 4950
nz 1
law 4952
+ 5 192
= 4954 1840
+ 1 6
= 4956 3859
= 6 0
imp 4957 4958
+ 1 167
= 4960 13
= 167 5
imp 4961 4962
all 4963
spec 46 192 562
spec 4964 0 4965
spec 4959 5 4966
+ 17 6
= 4968 1
+ 167 5
= 4970 1
= 1 1842
refl 1840
law 4973
subst 4972 1840 5 1846 4974
subst 4971 5 1840 4975 562
+ 51 13
= 1 4970
+ 1760 5
= 4979 1
+ 51 18
= 4981 221
spec 1834 1 1835
refl 618
law 4984
subst 4982 8 13 4983 4985
spec 1785 1 1786
subst 4980 618 4977 4986 4987
= 4970 13
refl 7
law 4990
subst 4989 6 616 1856 4991
subst 4971 617 4977 4988 4992
subst 4978 7 4977 4993 4991
+ 5 221
+ 17 616
= 4996 1
spec 1773 1 1779
subst 4997 618 4977 4986 4998
= 4968 25
refl 4954
law 5001
subst 5000 192 221 3881 5002
subst 4969 4995 4977 4999 5003
subst 4969 4977 7 4994 5004
subst 4969 7 1840 4976 5005
mp 4955 4967 5006
mp 4905 4953 5007
mp 83 562 5008
intro 5009
gen 5010
mp 178 562 5011
intro 5012
dne 5013
intro 5014
gen 5015
mp 181 4951 5016
intro 5017
spec 2881 1 562
+ 270 5
= 5020 192
= 1 134
refl 25
law 5023
subst 5022 25 5 562 5024
subst 467 5 25 5025 3472
= 5020 1
+ 51 42
s 25
s 134
= 1 5030
= 5030 1
+ 42 51
+ 5 111
+ 5034 51
= 5035 1
+ 1 1760
= 4995 618
spec 34 1 562
spec 33 51 5039
spec 5038 17 5040
+ 1 1837
+ 5 4202
= 5043 8
= 112 4750
spec 15 17 562
spec 5045 51 5046
refl 5042
law 5048
subst 5044 1837 1760 5047 5049
+ 5034 1
= 5051 1775
spec 23 1 562
spec 22 17 5053
spec 5052 51 5054
subst 5036 5042 5037 5050 5055
subst 5036 5037 5028 5041 5056
s 42
= 1 5035
+ 42 0
s 5060
+ 5034 0
s 5062
= 5063 192
add0 42
law 5065
refl 5061
law 5067
subst 5064 5060 42 5066 5068
addS 42 0
law 5070
subst 5036 5061 5058 5069 5071
refl 5033
law 5073
subst 5059 5033 5058 5072 5074
= 5030 192
spec 5045 1 5046
refl 5029
law 5078
subst 5076 25 42 5077 5079
subst 5032 5058 5033 5075 5080
subst 5032 5033 5028 5057 5081
subst 5031 5029 5028 5082 5079
+ 4174 5
= 5084 1
+ 51 134
= 5086 221
refl 1772
law 5088
subst 5087 25 42 5077 5089
= 4783 4759
spec 620 17 621
spec 5091 1 5092
subst 5085 1772 5028 5090 5093
= 5020 13
= 270 1
= 1 4202
= 4202 1
= 4208 192
refl 1843
law 5100
subst 5099 1842 17 4814 5101
addS 17 0
law 5103
subst 5098 1843 167 5102 5104
refl 1837
law 5106
subst 5097 1837 167 5105 5107
subst 5096 1837 1760 5047 5108
refl 168
law 5110
subst 5095 167 1760 5109 5111
subst 5027 1784 5028 5094 5112
subst 5027 5028 5029 5083 5113
subst 5021 25 5 5026 5114
mp 169 5019 5115
intro 5116
mp 2883 562 5117
intro 5118
gen 5119
mp 106 562 5120
intro 5121
dne 5122
intro 5123
gen 5124
gen 5125
mp 175 5018 5126
intro 5127
spec 129 1 562
+ 112 5
= 5130 18
= 2223 112
= 2222 111
imp 5132 5133
+ 2184 17
+ 5135 1
= 5136 8
= 5135 5
imp 5137 5138
all 5139
spec 40 112 562
spec 5140 17 5141
spec 5134 5 5142
+ 2222 17
= 5144 1
+ 1 5034
+ 132 5
= 1 5147
= 5147 1
+ 17 126
+ 5150 5
= 5151 1
+ 5 4750
spec 1777 1 1778
spec 32 111 5154
+ 17 2222
= 5156 25
refl 1775
law 5158
subst 5157 112 4750 4762 5159
+ 5150 1
+ 17 127
= 5161 5162
spec 1889 111 1890
spec 5163 1 5164
subst 5152 1775 5153 5160 5165
subst 5152 5153 5146 5155 5166
= 5147 13
spec 2301 5 2302
refl 158
law 5170
subst 5168 134 5034 5169 5171
subst 5149 5051 5146 5167 5172
subst 5148 158 5146 5173 5171
+ 4750 5
+ 5 126
+ 5176 17
= 5177 1
+ 1 134
+ 5 132
= 5180 8
refl 5179
law 5182
subst 5181 134 5034 5169 5183
+ 5176 1
+ 5 127
= 5185 5186
spec 22 111 5053
spec 5187 5 5188
subst 5178 5179 5146 5184 5189
= 5144 42
refl 5130
law 5192
subst 5191 112 4750 4762 5193
subst 5145 5175 5146 5190 5194
subst 5145 5146 158 5174 5195
subst 5145 158 18 562 5196
mp 5131 5143 5197
mp 113 5129 5198
intro 5199
mp 131 562 5200
intro 5201
gen 5202
mp 161 562 5203
intro 5204
dne 5205
intro 5206
gen 5207
gen 5208
gen 5209
mp 166 5128 5210
intro 5211
= 4115 145
imp 5213 83
all 5214
imp 5215 83
= 4127 3954
imp 5217 83
all 5218
imp 5219 83
+ 4022 2175
+ 3954 5221
= 5222 145
spec 5218 5221 562
+ 4027 64
+ 3973 5225
* 1 111
= 5226 5227
= 1 2184
+ 2197 17
= 1 5230
refl 2234
law 5232
subst 5231 2234 126 562 5233
refl 126
law 5235
subst 5229 126 2234 5234 5236
* 5230 5
+ 4027 5238
+ 3973 5239
* 5230 1
= 5240 5241
= 1 2222
refl 112
law 5244
subst 5243 112 17 562 5245
subst 2203 17 112 5246 2205
= 5240 1
* 1 2184
* 111 2184
+ 4022 5250
+ 5249 5251
+ 64 5252
* 2234 112
* 5230 2222
= 1 5255
= 5255 1
+ 5 2184
* 5258 4750
+ 17 2197
* 5260 5176
= 5261 1
+ 64 4022
+ 5249 5250
+ 5263 5264
+ 2962 4027
* 5 2197
* 126 2197
+ 5267 5268
+ 5266 5269
= 5270 1
+ 4022 5264
+ 64 5272
+ 4027 5269
+ 2962 5274
+ 2962 1
= 5275 5276
+ 5267 1
+ 4027 5278
+ 5267 4028
= 5279 5280
+ 5250 8
+ 5250 1
+ 5 5283
= 5282 5284
all 5285
spec 34 4022 562
spec 5286 5249 5287
spec 5281 5250 5288
refl 5273
law 5290
subst 5277 5272 5252 5289 5291
+ 5266 1
+ 2962 4028
= 5293 5294
* 17 111
+ 5296 5
+ 5297 1
+ 5296 8
= 5298 5299
all 5300
spec 23 64 562
spec 5301 4022 5302
spec 5295 5264 5303
subst 5271 5273 5253 5292 5304
* 5 4750
* 2184 4750
+ 5306 5307
* 17 5176
* 2197 5176
+ 5309 5310
= 5311 1
+ 5263 5307
+ 5266 5310
= 5314 5293
= 5310 1
+ 2185 3954
+ 2441 3973
= 5318 1
+ 5249 3954
+ 5267 3973
= 5321 5278
* 1 2197
= 2198 5323
spec 66 2184 562
spec 5324 111 5325
refl 5320
law 5327
subst 5322 3954 5250 5326 5328
+ 1 3973
= 5318 5330
spec 5324 1 5325
refl 5317
law 5333
subst 5331 2185 5249 5332 5334
subst 5319 5320 5264 5329 5335
* 2197 8
+ 2441 2198
= 5337 5338
spec 2547 1 2548
spec 5339 111 5340
subst 5316 5317 5264 5336 5341
refl 5313
law 5343
subst 5315 5307 5264 5342 5344
+ 1 5310
= 5311 5346
= 5309 1
+ 59 4022
+ 69 4027
= 5350 4029
refl 5349
law 5352
subst 5351 59 64 2967 5353
* 111 8
+ 147 485
= 5355 5356
all 5357
spec 74 5 562
spec 5358 1 5359
spec 72 111 5360
subst 5348 5349 5263 5354 5361
refl 5308
law 5363
subst 5347 5306 5263 5362 5364
subst 5312 5313 5265 5345 5365
* 5260 1
+ 70 2198
= 5367 5368
* 134 1
+ 485 59
= 5370 5371
all 5372
spec 80 5 562
spec 5373 2184 5374
spec 5369 4750 5375
subst 5262 5308 5265 5366 5376
subst 5262 5265 5253 5305 5377
* 5258 112
* 5260 2222
= 5380 5367
refl 5379
law 5382
subst 5381 112 4750 4762 5383
* 1 2222
= 5255 5385
+ 1 2197
= 2436 5387
spec 15 2184 562
spec 5388 5 5389
refl 5254
law 5391
subst 5386 2234 5258 5390 5392
subst 5257 5379 5259 5384 5393
subst 5257 5259 5253 5378 5394
subst 5256 5254 5253 5395 5392
+ 5249 4022
+ 64 5397
+ 5250 5398
+ 5267 4027
+ 2962 5400
+ 5268 5401
= 5402 1
+ 5250 5397
+ 64 5404
+ 5268 5400
+ 2962 5406
= 5407 5276
= 5406 1
+ 5250 4022
+ 5249 5410
+ 5268 4027
+ 5267 5412
= 5413 5278
+ 5268 1
+ 1 5268
= 5415 5416
spec 15 5250 562
spec 5417 4022 5418
refl 5411
law 5420
subst 5414 5410 5251 5419 5421
+ 5268 5278
+ 5267 5415
= 5423 5424
* 2184 2414
+ 5426 8
+ 5426 1
+ 5 5428
= 5427 5429
all 5430
spec 34 5250 562
spec 5431 5249 5432
spec 5425 4022 5433
subst 5409 5411 5252 5422 5434
refl 5405
law 5436
subst 5408 5404 5252 5435 5437
+ 5268 5276
+ 2962 5415
= 5439 5440
spec 5431 64 5432
spec 5441 5397 5442
subst 5403 5405 5253 5438 5443
* 2234 1
+ 4022 5445
+ 5250 5446
+ 5268 5239
= 5448 5415
= 5239 1
+ 64 5249
+ 4022 5451
+ 2962 5267
+ 4027 5453
= 5454 1
+ 4022 5249
+ 64 5456
+ 4027 5267
+ 2962 5458
= 5459 5276
spec 4030 5249 4031
refl 5457
law 5462
subst 5460 5456 5397 5461 5463
+ 4027 5276
= 5465 5294
spec 5286 64 5287
spec 5466 5249 5467
subst 5455 5457 5398 5464 5468
= 5239 4028
= 5238 1
* 5258 1
* 5260 5
= 5473 1
+ 59 2185
+ 69 2441
= 5476 1
+ 64 2185
+ 2962 2441
= 5479 5276
refl 5478
law 5481
subst 5480 2185 5249 5332 5482
= 5476 2514
refl 5475
law 5485
subst 5484 59 64 2967 5486
subst 5477 5478 5451 5483 5487
spec 5369 1 5375
subst 5474 5475 5451 5488 5489
= 5238 64
refl 5445
law 5492
subst 5491 2234 5258 5390 5493
subst 5471 5472 5451 5490 5494
refl 5446
law 5496
subst 5470 5445 5451 5495 5497
subst 5450 5452 5398 5469 5498
refl 5447
law 5500
subst 5449 5446 5398 5499 5501
+ 1 5239
= 5240 5503
+ 3954 5446
refl 5505
law 5506
subst 5504 3954 5250 5326 5507
subst 5248 5447 5399 5502 5508
subst 5248 5399 5253 5444 5509
subst 5248 5253 5254 5396 5510
subst 5242 112 17 5247 5511
subst 5228 2234 126 5237 5512
mp 5223 5224 5513
intro 5514
mp 5220 562 5515
intro 5516
gen 5517
mp 115 562 5518
intro 5519
dne 5520
mp 5216 562 5521
intro 5522
gen 5523
mp 130 562 5524
intro 5525
dne 5526
intro 5527
intro 5528
gen 5529
gen 5530
gen 5531
gen 5532
mp 157 5212 5533
intro 5534
+ 2184 111
+ 5536 1
= 5537 132
imp 5538 83
all 5539
imp 5540 83
+ 2197 126
+ 5542 1
= 5543 5536
imp 5544 83
all 5545
imp 5546 83
+ 5536 8
= 5548 132
spec 5545 8 562
+ 5542 18
= 5551 4750
+ 5230 1
= 5551 5553
= 5551 1
+ 111 2184
+ 5 5556
+ 1 5557
+ 2234 112
+ 5230 2222
= 1 5560
= 5560 1
+ 5258 4750
+ 5260 5176
= 5564 1
+ 1 5556
+ 5 5566
spec 32 5556 5154
+ 2184 4750
+ 5 5569
+ 2197 5176
+ 17 5571
= 5572 25
= 5571 1
+ 1 5536
+ 5 5542
= 5576 8
spec 5388 111 5389
refl 5575
law 5579
subst 5577 5536 5556 5578 5580
+ 2197 8
+ 5 2436
= 5582 5583
+ 2414 8
+ 5 2448
= 5585 5586
all 5587
spec 34 2184 562
spec 5588 1 5589
spec 5584 111 5590
subst 5574 5575 5566 5581 5591
refl 5570
law 5593
subst 5573 5569 5566 5592 5594
+ 5260 1
+ 17 2436
= 5596 5597
spec 1889 2184 1890
spec 5598 4750 5599
subst 5565 5570 5567 5595 5600
subst 5565 5567 5558 5568 5601
+ 5258 112
+ 5260 2222
= 5604 5596
refl 5603
law 5606
subst 5605 112 4750 4762 5607
+ 1 2222
= 5560 5609
refl 5559
law 5611
subst 5610 2234 5258 5390 5612
subst 5562 5603 5563 5608 5613
subst 5562 5563 5558 5602 5614
subst 5561 5559 5558 5615 5612
+ 5556 13
+ 126 2197
+ 5 17
+ 5618 5619
= 5620 1
+ 1 5258
+ 111 5622
+ 5 5260
+ 126 5624
= 5625 1
+ 111 5258
+ 1 5627
+ 126 5260
+ 5 5629
= 5630 8
+ 126 25
= 5632 5162
spec 4772 5 4773
spec 5633 2184 5634
refl 5628
law 5636
subst 5631 5627 5557 5635 5637
+ 126 8
= 5639 5186
spec 4772 1 4773
spec 5640 5258 5641
subst 5626 5628 5558 5638 5642
+ 2184 13
+ 111 5644
+ 2197 5619
+ 126 5646
= 5647 127
= 5646 1
+ 1 2234
+ 5 5230
= 5651 8
refl 5650
law 5653
subst 5652 2234 5258 5390 5654
spec 5584 5 5590
subst 5649 5650 5622 5655 5656
refl 5645
law 5658
subst 5648 5644 5622 5657 5659
+ 5618 1
+ 126 2436
= 5661 5662
= 2235 4769
all 5664
spec 23 111 562
spec 5665 2184 5666
spec 5663 13 5667
subst 5621 5645 5623 5660 5668
subst 5621 5623 5558 5643 5669
+ 5556 8
+ 5618 18
= 5672 5661
refl 5671
law 5674
subst 5673 8 13 4983 5675
+ 1 18
= 5551 5677
refl 5548
law 5679
subst 5678 5536 5556 5578 5680
subst 5555 5671 5617 5676 5681
subst 5555 5617 5558 5670 5682
subst 5555 5558 5559 5616 5683
subst 5554 112 17 5247 5684
subst 5552 2234 126 5237 5685
mp 5549 5550 5686
intro 5687
mp 5547 562 5688
intro 5689
gen 5690
mp 115 562 5691
intro 5692
dne 5693
mp 5541 562 5694
intro 5695
gen 5696
mp 130 562 5697
intro 5698
dne 5699
intro 5700
intro 5701
gen 5702
gen 5703
gen 5704
gen 5705
mp 144 5535 5706
intro 5707
= 5639 17
spec 3137 8 562
+ 2184 18
= 5711 1
= 5711 13
= 1 126
= 1 5135
refl 2222
law 5716
subst 5715 2222 111 562 5717
refl 111
law 5719
subst 5714 111 2222 5718 5720
+ 1 5176
+ 5135 5
= 1 5723
= 5723 1
+ 17 2184
+ 5726 5
= 5727 1
+ 5 2300
spec 32 126 5154
+ 17 2234
= 5731 25
+ 1 2184
= 2240 5733
spec 15 126 562
spec 5734 1 5735
refl 5186
law 5737
subst 5732 127 2300 5736 5738
+ 5726 1
+ 17 2240
= 5740 5741
spec 1889 126 1890
spec 5742 1 5743
subst 5728 5186 5729 5739 5744
subst 5728 5729 5722 5730 5745
= 5723 13
spec 5734 5 5735
refl 2223
law 5749
subst 5747 2222 5176 5748 5750
subst 5725 5185 5722 5746 5751
subst 5724 2223 5722 5752 5750
+ 126 13
+ 2184 5619
= 5755 1
+ 5 5135
= 5757 8
refl 5609
law 5759
subst 5758 2222 5176 5748 5760
all 5584
spec 34 126 562
spec 5762 1 5763
spec 4771 5 5764
subst 5756 5609 5722 5761 5765
= 5711 2240
refl 5639
law 5768
subst 5767 8 13 4983 5769
subst 5712 5754 5722 5766 5770
subst 5712 5722 2223 5753 5771
subst 5713 2222 111 5721 5772
subst 5712 112 17 5247 5773
mp 5709 5710 5774
intro 5775
mp 3139 562 5776
intro 5777
gen 5778
mp 115 562 5779
intro 5780
dne 5781
mp 3636 562 5782
intro 5783
gen 5784
mp 115 562 5785
intro 5786
dne 5787
intro 5788
intro 5789
gen 5790
gen 5791
gen 5792
mp 125 5708 5793
intro 5794
= 1840 1
spec 105 0 562
= 1842 1
subst 5798 5 1 562 1846
mp 5796 5797 5799
intro 5800
intro 5801
gen 5802
gen 5803
mp 110 5795 5804
intro 5805
= 1558 192
spec 99 51 562
= 1 6
subst 5809 192 221 3881 4930
subst 3858 221 192 5810 3856
mp 5807 5808 5811
intro 5812
gen 5813
mp 102 5806 5814
intro 5815
spec 94 1 562
spec 3 1 562
mp 3 5817 5818
intro 5819
gen 5820
mp 97 5816 5821
intro 5822
= 3859 1
spec 89 0 562
mp 5824 5825 3863
intro 5826
gen 5827
mp 92 5823 5828
intro 5829
* 1 0
= 5831 0
spec 84 0 562
mul0 1
law 5834
mp 5832 5833 5835
intro 5836
gen 5837
mp 87 5830 5838
intro 5839
* 2180 5
= 5841 1
* 1 18
* 5 2180
= 5844 1
+ 1945 64
+ 4022 2962
= 5847 1
+ 70 64
+ 147 2962
= 5850 3541
spec 66 1 562
spec 65 5 5852
refl 5849
law 5854
subst 5851 64 59 5853 5855
+ 1 2962
= 5847 5857
spec 65 17 5852
refl 5846
law 5860
subst 5858 1945 70 5859 5861
subst 5848 5849 77 5856 5862
* 5 112
+ 4022 59
= 5864 5865
spec 73 17 4545
spec 5866 5 5867
subst 5845 5846 77 5863 5868
* 2180 1
* 1 2180
= 5870 5871
spec 66 18 562
spec 5872 1 5873
subst 5842 5843 77 5869 5874
gen 5875
gen 5876
gen 5877
mp 81 5840 5878
intro 5879
* 17 4954
* 17 192
+ 69 5882
= 5881 5883
imp 72 5884
all 5885
* 5 3859
* 5 0
+ 59 5888
= 5887 5889
ind 72
* 17 1840
= 5892 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5896 5897
= 1 3585
mul0 5
law 5900
refl 5888
law 5902
subst 5899 5888 0 5901 5903
refl 5895
law 5905
subst 5898 0 5888 5904 5906
= 1 5896
add0 59
law 5909
subst 5908 5895 59 5910 5906
subst 5894 5895 5889 5907 5911
= 5892 70
refl 5887
law 5914
subst 5913 3859 1 3863 5915
subst 5893 59 5889 5912 5916
mp 5890 5891 5917
* 111 4968
= 5919 1
* 17 9
s 18
* 111 5922
= 5923 1
+ 68 17
* 111 18
+ 5926 111
= 5927 1
+ 71 17
+ 3065 147
+ 5930 111
= 5931 1
+ 70 17
+ 69 5933
+ 147 111
+ 3065 5935
= 5936 3066
* 111 6
= 1 5938
mulS 17 1
law 5940
refl 5882
law 5942
subst 5939 5882 5933 5941 5943
refl 5934
law 5945
subst 5937 5933 5882 5944 5946
+ 5930 1
+ 3065 3541
= 5948 5949
+ 3075 5
+ 5951 1
+ 3075 8
= 5952 5953
all 5954
spec 23 69 562
spec 5955 70 5956
spec 5950 17 5957
subst 5932 5934 5883 5947 5958
= 5927 4750
refl 5925
law 5961
subst 5960 68 71 562 5962
subst 5928 5929 5883 5959 5963
mulS 17 8
law 5965
subst 5924 5925 5883 5964 5966
= 5919 485
addS 5 1
law 5969
refl 5881
law 5971
subst 5968 4954 9 5970 5972
subst 5920 5921 5883 5967 5973
intro 5974
gen 5975
mp 5886 5918 5976
gen 5977
gen 5978
mp 75 5880 5979
intro 5980
* 5 192
* 192 5
= 5982 5983
imp 65 5984
all 5985
= 5831 48
ind 65
= 5888 1
subst 3691 48 0 3689 3693
subst 5989 0 48 5990 5835
mp 5987 5988 5991
* 17 6
= 5993 1
+ 59 5
+ 69 17
= 5996 1
+ 64 5
* 6 17
= 1 5999
spec 62 1 562
spec 61 5 6001
refl 5983
law 6003
subst 6000 5983 5998 6002 6004
= 5996 42
refl 5995
law 6007
subst 6006 59 64 562 6008
subst 5997 5998 5983 6005 6009
mulS 5 1
law 6011
subst 5994 5995 5983 6010 6012
intro 6013
gen 6014
mp 5986 5992 6015
gen 6016
mp 67 5981 6017
intro 6018
* 6 192
+ 5982 192
= 6020 6021
imp 61 6022
all 6023
* 192 0
+ 5831 0
= 6025 6026
ind 61
* 6 0
= 6029 1
+ 5888 0
= 1 6031
add0 5831
law 6033
refl 6026
law 6035
subst 6032 6026 5831 6034 6036
= 1 5888
refl 5831
law 6039
subst 6038 5831 0 5835 6040
subst 2950 5831 6026 6037 6041
mul0 192
law 6043
subst 6030 0 6026 6042 6044
mp 6027 6028 6045
* 167 6
= 6047 1
+ 58 6
* 167 5
+ 6050 167
= 6051 1
+ 60 6
+ 69 5
+ 6054 167
= 6055 1
+ 60 5
s 6057
+ 6054 17
s 6059
= 6060 1
+ 5995 1
s 6062
+ 5996 5
s 6064
= 6065 1
+ 5995 192
+ 5996 6
= 6068 4956
= 1 5993
refl 5982
law 6071
subst 6070 5982 5995 6012 6072
refl 6067
law 6074
subst 6069 5995 5982 6073 6075
= 1 6068
addS 5995 1
law 6078
subst 6077 6067 6063 6079 6075
subst 6066 6067 6021 6076 6080
= 6060 192
+ 6054 1
+ 5897 5
= 6083 6084
+ 3065 5
+ 6086 1
+ 3066 5
= 6087 6088
all 6089
spec 29 59 562
spec 6090 1 6091
spec 6085 5 6092
refl 6058
law 6094
subst 6082 6057 6062 6093 6095
subst 6061 6063 6021 6081 6096
addS 60 5
law 6098
subst 6056 6058 6021 6097 6099
= 6051 4960
refl 6049
law 6102
subst 6101 58 60 562 6103
subst 6052 6053 6021 6100 6104
mulS 6 1
law 6106
subst 6048 6049 6021 6105 6107
intro 6108
gen 6109
mp 6024 6046 6110
gen 6111
mp 63 6019 6112
intro 6113
* 51 192
= 6115 192
imp 56 6116
all 6117
* 51 0
= 6119 0
ind 56
mul0 51
law 6122
mp 6120 6121 6123
* 51 6
= 6125 1
+ 55 51
+ 1059 51
= 6128 1
+ 55 0
s 6130
+ 1059 0
s 6132
= 6133 1
subst 3873 55 1 562 3876
= 6133 192
add0 55
law 6137
refl 6131
law 6139
subst 6136 6130 55 6138 6140
subst 6134 3844 192 6135 6141
addS 55 0
law 6143
subst 6129 6131 192 6142 6144
mulS 51 1
law 6146
subst 6126 6127 192 6145 6147
intro 6148
gen 6149
mp 6118 6124 6150
mp 57 6114 6151
intro 6152
= 3640 1
+ 5831 1
+ 5888 5
= 6156 1
= 6156 13
refl 6155
law 6159
subst 6158 5831 0 5835 6160
subst 6157 2 1 5818 6161
mulS 1 0
law 6163
subst 6154 6155 1 6162 6164
gen 6165
mp 54 6153 6166
intro 6167
* 0 192
= 6169 0
imp 49 6170
all 6171
= 215 0
ind 49
mp 6173 6174 4697
* 0 6
= 6176 1
+ 48 0
+ 3690 0
= 6179 1
add0 48
law 6181
subst 6180 48 0 562 6182
mulS 0 1
law 6184
subst 6177 6178 0 6183 6185
intro 6186
gen 6187
mp 6172 6175 6188
mp 50 6168 6189
intro 6190
= 112 25
= 111 17
imp 6192 6193
= 127 8
= 126 5
imp 6195 6196
all 6197
spec 40 17 562
spec 6198 5 6199
spec 6194 1 6200
= 134 1
= 5034 1
spec 14 5 3855
subst 6203 13 8 6204 562
subst 6202 42 8 6205 5077
mp 36 6201 6206
intro 6207
gen 6208
gen 6209
gen 6210
mp 47 6191 6211
intro 6212
+ 17 192
= 6214 4954
imp 6215 37
imp 38 6216
all 6217
= 1840 3859
imp 6219 103
ind 38
subst 5798 3859 1 3863 562
subst 3010 1840 1 6222 4975
intro 6223
mp 6220 6221 6224
= 5029 9
inj 25 8
law 6227
+ 111 6
= 6229 1
subst 6230 4954 9 5970 562
= 1 6229
addS 17 1
law 6233
refl 6214
law 6235
subst 6232 6214 5029 6234 6236
subst 5032 6214 9 6231 6237
mp 6226 6228 6238
mp 36 562 6239
intro 6240
intro 6241
gen 6242
mp 6218 6225 6243
gen 6244
gen 6245
mp 41 6213 6246
intro 6247
+ 111 18
= 6249 1
+ 2180 5
= 6251 1
+ 5619 1
+ 2290 1
+ 17 112
= 6254 6255
spec 1889 17 1890
spec 6256 1 6257
= 6251 13
spec 5045 5 5046
refl 19
law 6261
subst 6259 18 5619 6260 6262
subst 6252 6253 31 6258 6263
= 1 6251
+ 2180 1
+ 111 25
= 6266 6267
= 2223 5639
all 6269
spec 23 17 562
spec 6270 5 6271
spec 6268 1 6272
subst 6265 19 20 6273 6262
subst 6250 19 31 6264 6274
gen 6275
gen 6276
gen 6277
mp 35 6248 6278
intro 6279
+ 17 13
+ 134 17
= 1 6282
spec 6270 1 6271
spec 1888 5 6284
refl 26
law 6286
subst 6283 26 6281 6285 6287
= 6249 112
refl 20
law 6290
subst 6289 8 13 4983 6291
subst 6250 6281 26 6288 6292
subst 6252 20 26 6293 6273
gen 6294
gen 6295
gen 6296
mp 30 6280 6297
intro 6298
+ 18 192
+ 17 4954
= 6300 6301
imp 21 6302
all 6303
+ 8 0
+ 5 3859
= 6305 6306
ind 21
+ 18 0
= 6309 1
= 18 25
= 1 1840
refl 3859
law 6313
subst 6312 3859 1 3863 6314
refl 8
law 6316
subst 6311 1 3859 6315 6317
add0 8
law 6319
subst 6310 8 6306 6318 6320
mp 6307 6308 6321
+ 2180 6
= 6323 1
s 19
s 6251
= 6326 1
s 20
s 6249
= 6329 1
+ 17 9
+ 111 5922
= 6332 112
= 1 4968
subst 6334 4954 9 5970 5002
refl 6331
law 6336
subst 6333 9 4954 6335 6337
= 1 6332
addS 17 8
law 6340
subst 6339 6331 6328 6341 6337
subst 6330 6331 6301 6338 6342
= 6326 192
refl 6325
law 6345
subst 6344 19 20 562 6346
subst 6327 6328 6301 6343 6347
addS 18 1
law 6349
subst 6324 6325 6301 6348 6350
intro 6351
gen 6352
mp 6304 6322 6353
gen 6354
gen 6355
mp 24 6299 6356
intro 6357
+ 192 5
= 4954 6359
imp 14 6360
all 6361
= 3859 2
ind 14
= 1 2224
refl 2
law 6366
subst 6365 2 1 5818 6367
subst 5796 1 2 6368 3863
mp 6363 6364 6369
= 5922 1
s 13
+ 6 17
= 1 6373
spec 11 1 562
spec 10 5 6375
refl 6359
law 6377
subst 6374 6359 6372 6376 6378
= 5922 192
refl 9
law 6381
subst 6380 8 13 562 6382
subst 6371 6372 6359 6379 6383
subst 4969 9 6359 6384 5970
intro 6385
gen 6386
mp 6362 6370 6387
gen 6388
mp 16 6358 6389
intro 6390
+ 6 192
s 4954
= 6392 6393
imp 10 6394
all 6395
+ 192 0
= 6397 3860
ind 10
+ 6 0
= 6400 1
subst 4907 1 3859 6315 4930
add0 192
law 6403
subst 6401 192 3860 6402 6404
mp 6398 6399 6405
+ 167 6
= 6407 1
s 7
s 4970
= 6410 1
s 9
s 5922
= 6413 192
refl 6412
law 6415
subst 6414 9 4954 6335 6416
= 6410 192
refl 6409
law 6419
subst 6418 7 9 562 6420
subst 6411 6412 6393 6417 6421
addS 6 1
law 6423
subst 6408 6409 6393 6422 6424
intro 6425
gen 6426
mp 6396 6406 6427
gen 6428
mp 12 6391 6429
intro 6430
+ 0 192
= 6432 192
imp 3 6433
all 6434
= 4692 0
ind 3
mp 6436 6437 4694
+ 0 6
= 6439 1
s 2
s 2224
= 6442 192
refl 6441
law 6444
subst 6443 2 1 562 6445
addS 0 1
law 6447
subst 6440 6441 192 6446 6448
intro 6449
gen 6450
mp 6435 6438 6451
mp 4 6431 6452"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4 bodyOk)))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) :=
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
