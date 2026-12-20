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
+ 3 3
= 5 26
imp 27 7
all 28
imp 29 7
= 3 2
imp 30 31
imp 31 30
imp 33 7
imp 32 34
imp 35 7
imp 25 36
all 37"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
+ 1 1
= 5 201
imp 202 83
all 203
imp 204 83
s 51
* 206 1
= 207 5
imp 208 83
all 209
imp 210 83
imp 205 211
imp 211 205
imp 213 83
imp 212 214
imp 215 83
all 216
* 0 0
+ 218 1
= 219 0
imp 220 83
all 221
imp 222 83
+ 51 1
* 51 51
= 224 225
imp 226 83
all 227
imp 228 83
imp 229 83
imp 223 230
imp 231 83
= 7 17
imp 233 83
all 234
imp 235 83
imp 185 236
all 237
all 238
imp 171 83
imp 240 189
all 241
all 242
* 5 5
s 244
+ 245 1
* 6 6
= 246 247
imp 248 83
all 249
imp 250 83
all 251
+ 244 1
= 253 244
imp 254 83
all 255
imp 256 83
imp 251 83
imp 257 258
imp 259 83
all 260
= 253 17
imp 262 83
all 263
imp 264 83
= 154 247
imp 266 83
all 267
imp 268 83
imp 269 83
imp 265 270
imp 271 83
s 106
= 253 273
imp 274 83
all 275
imp 276 83
s 273
+ 278 1
= 279 247
imp 280 83
all 281
imp 282 83
imp 283 83
imp 277 284
imp 285 83
imp 286 83
all 287
imp 288 83
imp 272 289
all 290
all 291
imp 272 83
all 293
imp 294 83
all 295
= 70 5
imp 297 83
all 298
imp 299 83
= 5 51
imp 301 83
+ 206 1
= 303 5
imp 304 83
all 305
imp 306 83
= 59 17
imp 308 83
all 309
imp 310 83
= 1 51
imp 312 83
= 1 5
imp 313 314
imp 311 315
all 316
imp 317 83
imp 307 318
imp 319 83
imp 320 83
imp 172 321
imp 302 322
imp 300 323
all 324
all 325
= 303 17
imp 327 83
all 328
imp 329 83
imp 171 321
imp 330 331
imp 300 332
all 333
all 334
s 121
+ 336 1
= 337 106
imp 338 83
all 339
imp 340 83
= 224 17
imp 342 83
all 343
imp 344 83
s 140
+ 346 1
= 347 142
imp 348 83
all 349
imp 350 83
imp 102 351
imp 345 352
imp 341 353
all 354
all 355
all 356
all 357
= 7 244
imp 359 83
all 360
imp 361 83
imp 307 362
all 363
imp 272 236
imp 330 365
all 366
all 367
all 365
imp 307 369
all 370
imp 314 83
imp 372 83
imp 313 373
imp 374 83
imp 375 83
imp 311 376
imp 377 83
imp 378 83
all 379
imp 380 83
imp 321 381
imp 307 382
all 383
= 48 5
imp 385 83
all 386
imp 387 83
imp 388 176
all 389
= 5 0
imp 391 83
imp 177 392
imp 300 393
all 394
all 395
= 224 5
imp 397 83
all 398
imp 399 83
= 25 69
imp 401 83
all 402
imp 403 83
imp 400 404
all 405
all 406
imp 177 102
imp 300 408
all 409
all 410
imp 236 83
imp 307 412
imp 413 83
imp 414 83
imp 311 415
imp 416 83
imp 417 83
all 418
imp 419 83
imp 321 420
imp 307 421
all 422
* 17 17
+ 424 1
= 425 106
imp 426 83
all 427
imp 428 83
= 253 106
imp 430 83
all 431
imp 432 83
+ 273 1
= 434 247
imp 435 83
all 436
imp 437 83
imp 438 83
imp 433 439
imp 440 83
imp 441 102
imp 429 442
all 443
all 444
all 445
all 442
imp 311 83
imp 447 448
imp 307 449
all 450
imp 451 83
imp 307 452
imp 453 83
imp 320 454
imp 454 320
imp 456 83
imp 455 457
imp 458 83
all 459
= 59 106
imp 461 83
all 462
imp 463 83
imp 464 83
imp 189 465
imp 307 466
all 467
= 1 17
imp 313 469
imp 464 470
all 471
imp 472 83
imp 330 473
imp 474 83
imp 468 475
imp 269 476
imp 330 477
all 478
all 479
= 303 206
imp 481 83
all 482
imp 483 83
= 59 206
imp 485 83
all 486
imp 487 83
= 1 206
imp 313 489
imp 488 490
all 491
imp 492 83
imp 484 493
imp 494 83
imp 489 205
imp 205 489
hyp
= 206 51
imp 499 83
mp 317 498 498
intro 501
intro 502
mp 319 498 503
intro 504
dne 505
spec 316 206 506
spec 216 1 498
mp 212 498 498
intro 509
intro 510
mp 215 508 511
intro 512
dne 513
mp 205 514 498
mp 211 507 515
= 51 206
= 51 1
imp 518 83
imp 307 519
spec 174 51 498
spec 520 206 521
mp 484 498 498
intro 523
intro 524
mp 494 498 525
intro 526
dne 527
mp 484 522 528
refl 206
law 530
subst 489 206 51 498 531
mp 517 529 532
intro 533
mp 500 516 534
subst 489 206 1 535 531
intro 536
mp 497 498 537
refl 1
law 539
subst 314 1 206 498 540
+ 51 51
= 206 542
= 206 201
imp 544 83
spec 545 51 498
= 1 542
= 542 1
+ 51 0
s 549
= 550 178
add0 51
law 552
refl 550
law 554
subst 551 549 51 553 555
addS 51 0
law 557
subst 548 550 206 556 558
refl 542
law 560
subst 547 542 206 559 561
mp 543 546 562
intro 563
subst 205 206 1 541 564
intro 565
mp 496 538 566
intro 567
intro 568
gen 569
intro 570
= 8 51
imp 572 83
all 573
imp 574 83
imp 488 83
imp 575 576
imp 307 577
all 578
s 206
+ 580 1
* 206 206
= 581 582
imp 583 83
all 584
imp 585 83
= 581 247
imp 587 83
all 588
imp 589 83
imp 189 576
imp 307 591
all 592
imp 593 495
imp 590 594
imp 484 595
spec 479 206 498
spec 596 51 597
+ 206 0
= 599 206
spec 482 0 498
= 599 1
subst 489 206 542 562 531
+ 542 0
add0 542
law 605
+ 1 0
= 599 607
refl 599
law 609
subst 608 206 542 562 610
subst 602 604 542 606 611
subst 602 542 206 603 612
mp 600 601 613
intro 614
mp 484 598 615
+ 580 51
= 617 582
spec 584 51 498
= 617 1
+ 51 542
+ 51 621
= 1 582
= 582 1
* 542 542
= 625 1
+ 542 542
+ 542 1
+ 51 224
= 628 629
+ 51 5
+ 631 1
+ 51 8
= 632 633
all 634
spec 23 51 498
spec 635 51 636
spec 630 542 637
* 51 542
+ 639 639
= 640 1
+ 542 639
= 642 628
= 639 1
+ 225 225
= 645 1
+ 51 225
= 647 224
spec 56 51 498
refl 647
law 650
subst 648 225 51 649 651
+ 1 225
= 645 653
refl 645
law 655
subst 654 225 51 649 656
subst 646 647 542 652 657
* 51 224
+ 225 55
= 659 660
* 51 8
* 51 5
+ 663 55
= 662 664
all 665
spec 74 51 498
spec 666 51 667
spec 661 51 668
subst 644 645 542 658 669
refl 642
law 671
subst 643 639 542 670 672
+ 1 639
= 640 674
refl 640
law 676
subst 675 639 542 670 677
subst 641 642 627 673 678
* 542 1
+ 55 55
= 680 681
* 631 1
+ 55 59
= 683 684
all 685
spec 80 51 498
spec 686 51 687
spec 682 542 688
subst 626 640 627 679 689
subst 626 627 622 638 690
* 542 206
= 692 680
refl 692
law 694
subst 693 206 542 562 695
* 1 206
= 582 697
refl 582
law 699
subst 698 206 542 562 700
subst 624 692 625 696 701
subst 624 625 622 691 702
subst 623 582 622 703 700
+ 621 51
= 705 1
+ 542 51
+ 51 707
= 708 224
spec 630 51 637
refl 708
law 711
subst 709 707 621 710 712
+ 621 1
+ 51 628
= 714 715
spec 635 542 636
spec 716 51 717
subst 706 708 622 713 718
+ 1 51
= 617 720
= 580 1
s 542
= 1 707
= 707 1
s 604
= 726 178
refl 726
law 728
subst 727 604 542 606 729
addS 542 0
law 731
subst 725 726 723 730 732
refl 707
law 734
subst 724 707 723 733 735
= 580 178
refl 580
law 738
subst 737 206 542 562 739
subst 722 723 707 736 740
subst 722 707 621 710 741
refl 617
law 743
subst 721 580 621 742 744
subst 620 705 622 719 745
subst 620 622 582 704 746
mp 618 619 747
intro 748
mp 586 616 749
= 303 51
imp 751 83
all 752
imp 753 83
spec 166 51 498
imp 102 307
imp 330 756
all 757
spec 119 206 498
spec 758 1 759
spec 757 51 760
mp 307 761 498
mp 575 762 498
mp 754 755 763
intro 764
intro 765
intro 766
gen 767
mp 579 750 768
mp 495 571 769
intro 770
= 253 121
imp 772 83
all 773
imp 774 83
= 337 247
imp 776 83
all 777
imp 778 83
imp 779 83
imp 775 780
imp 781 83
imp 782 102
all 783
imp 784 465
imp 307 785
all 786
imp 787 83
imp 330 788
imp 789 83
imp 475 790
imp 790 475
imp 792 83
imp 791 793
spec 459 5 498
mp 792 498 498
intro 796
intro 797
mp 794 795 798
intro 799
dne 800
mp 330 498 498
= 8 106
imp 803 83
all 804
imp 805 83
= 59 121
imp 807 83
all 808
imp 809 83
imp 810 83
imp 806 811
imp 307 812
spec 813 1 498
mp 307 814 498
= 434 5
imp 816 83
all 817
imp 818 83
imp 819 83
imp 820 806
spec 242 5 498
spec 821 1 822
imp 782 83
all 824
spec 295 17 498
= 337 121
imp 827 83
all 828
imp 829 83
spec 166 106 498
* 273 273
+ 832 1
= 833 121
imp 834 83
all 835
imp 836 83
= 337 832
imp 838 83
all 839
imp 840 83
v n5
s 842
+ 843 1
* 336 336
= 844 845
imp 846 83
all 847
imp 848 83
+ 845 1
= 850 5
imp 851 83
all 852
imp 853 83
= 844 5
imp 855 83
all 856
imp 857 83
imp 854 858
imp 849 859
v n6
s 861
+ 862 1
= 863 17
imp 864 83
all 865
imp 866 83
= 863 5
imp 868 83
all 869
imp 870 83
imp 102 871
imp 867 872
all 873
* 153 153
spec 119 273 498
spec 874 875 876
spec 860 106 877
mp 841 878 498
= 833 244
imp 880 83
all 881
imp 882 83
= 850 424
imp 884 83
all 885
imp 886 83
= 425 5
imp 888 83
all 889
imp 890 83
imp 891 854
imp 887 892
* 843 843
+ 894 1
= 895 17
imp 896 83
all 897
imp 898 83
= 895 5
imp 900 83
all 901
imp 902 83
imp 102 903
imp 899 904
all 905
* 1 1
spec 119 875 498
spec 906 907 908
spec 893 106 909
= 337 17
imp 911 83
all 912
imp 913 83
= 337 5
imp 915 83
all 916
imp 917 83
= 850 69
imp 919 83
all 920
imp 921 83
imp 918 922
imp 914 923
= 844 106
imp 925 83
all 926
imp 927 83
* 843 17
+ 929 1
= 930 142
imp 931 83
all 932
imp 933 83
imp 102 934
imp 928 935
all 936
= 863 106
imp 938 83
all 939
imp 940 83
* 862 17
+ 942 1
= 943 142
imp 944 83
all 945
imp 946 83
imp 102 947
imp 941 948
all 949
all 950
spec 151 153 498
spec 951 1 952
spec 937 153 953
spec 924 1 954
= 434 17
imp 956 83
all 957
imp 958 83
imp 115 918
imp 341 960
= 844 17
imp 962 83
all 963
imp 964 83
imp 102 858
imp 965 966
all 967
spec 119 153 498
spec 968 5 969
spec 961 1 970
mp 959 971 498
= 253 842
imp 973 83
all 974
imp 975 83
= 844 247
imp 977 83
all 978
imp 979 83
imp 980 83
imp 976 981
imp 982 83
imp 983 115
spec 984 1 498
mp 782 985 498
mp 102 972 986
mp 819 955 987
mp 819 988 987
mp 883 910 989
mp 775 498 498
intro 991
intro 992
mp 781 498 993
intro 994
dne 995
mp 775 990 996
mp 837 879 997
mp 830 831 998
mp 83 498 999
intro 1000
gen 1001
mp 825 826 1002
intro 1003
dne 1004
intro 1005
mp 240 823 1006
mp 189 815 1007
mp 464 1008 498
intro 1009
intro 1010
intro 1011
gen 1012
mp 787 802 1013
intro 1014
mp 790 801 1015
intro 1016
intro 1017
intro 1018
gen 1019
gen 1020
mp 480 771 1021
intro 1022
mp 307 498 498
intro 1024
intro 1025
mp 319 498 1026
intro 1027
dne 1028
mp 307 498 1029
imp 441 83
all 1031
spec 295 5 498
= 303 106
imp 1034 83
all 1035
imp 1036 83
= 1 106
imp 313 1038
imp 810 1039
all 1040
imp 1041 83
imp 1037 1042
imp 1043 83
= 154 106
imp 1045 83
all 1046
imp 1047 83
= 70 106
imp 1049 83
all 1050
imp 1051 83
* 106 1
= 1053 5
imp 1054 83
all 1055
imp 1056 83
imp 819 321
imp 1037 1058
imp 1057 1059
spec 334 5 498
spec 1060 17 1061
mp 1052 1062 498
mp 330 1063 498
= 7 106
imp 1065 83
all 1066
imp 1067 83
= 434 153
imp 1069 83
all 1070
imp 1071 83
imp 171 819
imp 1072 1073
imp 102 918
imp 914 1075
all 1076
spec 119 6 498
spec 1077 178 1078
spec 1074 17 1079
= 434 6
imp 1081 83
all 1082
imp 1083 83
imp 115 1084
spec 160 5 498
spec 1085 1 1086
imp 782 115
spec 1088 1 498
mp 441 1089 498
mp 102 1087 1090
mp 158 1080 1091
= 7 121
imp 1093 83
all 1094
imp 1095 83
imp 782 1096
spec 370 17 498
mp 1037 498 498
intro 1099
intro 1100
mp 1043 498 1101
intro 1102
dne 1103
mp 1037 1098 1104
spec 1097 1 1105
mp 441 1106 498
mp 1068 1092 1107
mp 1048 1064 1108
mp 1044 1109 498
mp 83 498 1110
intro 1111
gen 1112
mp 1032 1033 1113
intro 1114
dne 1115
intro 1116
intro 1117
intro 1118
gen 1119
mp 451 1030 1120
intro 1121
intro 1122
mp 455 498 1123
spec 422 1 498
mp 307 1125 498
mp 321 1126 498
imp 983 102
all 1128
imp 1129 811
imp 307 1130
spec 1131 1 498
imp 519 307
imp 400 1133
spec 195 51 498
spec 1134 1 1135
= 0 1
imp 1137 83
imp 1138 400
imp 91 1139
spec 195 0 498
spec 1140 1 1141
spec 91 1 498
mp 91 1142 1143
= 17 0
imp 1145 83
spec 395 1 498
spec 394 17 1147
= 64 17
spec 462 5 498
* 5 17
= 1151 1
= 1 69
* 1 17
= 70 1154
spec 66 5 498
spec 1155 1 1156
refl 59
law 1158
subst 1153 59 64 1157 1159
subst 1152 59 17 498 1160
mp 1149 1150 1161
intro 1162
mp 464 1148 1163
= 0 17
= 224 106
imp 1166 83
all 1167
imp 1168 83
imp 400 1138
spec 174 0 498
spec 1170 17 1171
= 224 206
imp 1173 83
all 1174
imp 1175 83
imp 307 400
imp 1176 1177
imp 102 400
imp 345 1179
all 1180
spec 119 51 498
spec 1181 206 1182
spec 1178 17 1183
spec 96 51 498
mp 1176 1184 1185
mp 1037 1186 498
mp 1169 1172 1187
refl 17
law 1189
subst 1038 17 0 498 1190
mp 1165 1188 1191
intro 1192
mp 1146 1164 1193
refl 0
law 1195
subst 176 0 1 498 1196
mp 176 1194 1197
intro 1198
mp 1138 1144 1199
mp 400 1136 1200
= 5 17
= 17 1
imp 1203 83
imp 819 1204
spec 174 5 498
spec 1205 17 1206
mp 1048 1207 498
= 70 17
subst 314 1 51 498 540
spec 53 5 498
subst 1209 51 1 1210 1211
subst 1153 59 5 1212 1159
subst 1203 59 17 498 1213
mp 1202 1208 1214
intro 1215
refl 51
law 1217
subst 312 51 1 498 1218
mp 312 1216 1219
intro 1220
mp 519 1201 1221
mp 307 1132 1222
= 425 121
imp 1224 83
all 1225
imp 1226 83
* 106 106
+ 1228 1
= 1229 842
imp 1230 83
all 1231
imp 1232 83
imp 1233 984
= 425 861
imp 1235 83
all 1236
imp 1237 83
= 253 861
imp 1239 83
all 1240
imp 1241 83
= 863 247
imp 1243 83
all 1244
imp 1245 83
imp 1246 83
imp 1242 1247
imp 1248 83
imp 1249 102
imp 1238 1250
all 1251
spec 445 106 498
spec 1252 5 1253
spec 1234 1 1254
* 106 17
+ 1256 1
= 1257 121
imp 1258 83
all 1259
imp 1260 83
= 425 1256
imp 1262 83
all 1263
imp 1264 83
* 121 106
= 1229 1266
imp 1267 83
all 1268
imp 1269 83
+ 1266 1
= 1271 5
imp 1272 83
all 1273
imp 1274 83
= 1229 5
imp 1276 83
all 1277
imp 1278 83
imp 1275 1279
imp 1270 1280
* 121 121
+ 1282 1
= 1283 17
imp 1284 83
all 1285
imp 1286 83
= 1283 5
imp 1288 83
all 1289
imp 1290 83
imp 102 1291
imp 1287 1292
all 1293
spec 119 244 498
spec 1294 69 1295
spec 1281 106 1296
= 25 17
imp 1298 83
all 1299
imp 1300 83
= 25 106
imp 1302 83
all 1303
imp 1304 83
= 107 121
imp 1306 83
all 1307
imp 1308 83
* 121 5
= 1229 1310
imp 1311 83
all 1312
imp 1313 83
imp 115 1314
imp 1309 1315
= 122 842
imp 1317 83
all 1318
imp 1319 83
* 842 5
= 141 1321
imp 1322 83
all 1323
imp 1324 83
imp 102 1325
imp 1320 1326
all 1327
+ 842 1
= 1329 106
imp 1330 83
all 1331
imp 1332 83
* 842 17
+ 1334 1
= 1335 142
imp 1336 83
all 1337
imp 1338 83
imp 102 1339
imp 1333 1340
all 1341
all 1342
spec 151 5 498
spec 1343 17 1344
spec 1328 5 1345
spec 1316 5 1346
imp 111 83
= 122 5
imp 1349 83
all 1350
imp 1351 83
imp 1352 83
= 8 121
imp 1354 83
all 1355
imp 1356 83
imp 1353 1357
spec 191 17 498
spec 1358 5 1359
mp 1348 1360 498
mp 1305 1347 1361
spec 86 5 498
mp 1301 1362 1363
mp 1265 1297 1364
= 69 106
= 1256 1
imp 1367 1275
spec 104 69 498
spec 1368 106 1369
mp 1366 1370 498
mp 1261 1365 1371
mp 1227 1255 1372
mp 782 1373 498
intro 1374
gen 1375
mp 784 1223 1376
mp 464 1377 1163
mp 83 498 1378
intro 1379
all 1088
spec 1131 5 498
mp 330 1382 498
= 1229 121
imp 1384 83
all 1385
imp 1386 83
= 1283 842
imp 1388 83
all 1389
imp 1390 83
imp 983 1352
imp 1391 1392
spec 1252 17 1253
spec 1393 1 1394
= 1229 1256
imp 1396 83
all 1397
imp 1398 83
= 1283 1266
imp 1400 83
all 1401
imp 1402 83
imp 1275 1291
imp 1403 1404
* 842 842
+ 1406 1
= 1407 17
imp 1408 83
all 1409
imp 1410 83
= 1407 5
imp 1412 83
all 1413
imp 1414 83
imp 102 1415
imp 1411 1416
all 1417
spec 119 424 498
spec 1418 69 1419
spec 1405 106 1420
= 107 106
imp 1422 83
all 1423
imp 1424 83
= 122 121
imp 1426 83
all 1427
imp 1428 83
= 1283 1310
imp 1430 83
all 1431
imp 1432 83
imp 1352 1433
imp 1429 1434
= 1329 842
imp 1436 83
all 1437
imp 1438 83
= 1335 1321
imp 1440 83
all 1441
imp 1442 83
imp 102 1443
imp 1439 1444
all 1445
+ 861 1
= 1447 106
imp 1448 83
all 1449
imp 1450 83
* 861 17
+ 1452 1
= 1453 142
imp 1454 83
all 1455
imp 1456 83
imp 102 1457
imp 1451 1458
all 1459
all 1460
spec 151 17 498
spec 1461 17 1462
spec 1446 17 1463
spec 1435 5 1464
spec 86 17 498
mp 1425 1465 1466
mp 111 1467 498
mp 1399 1421 1468
mp 1261 1469 1371
mp 1387 1395 1470
mp 782 1471 498
intro 1472
gen 1473
mp 1381 1383 1474
mp 1052 1475 498
mp 83 498 1476
intro 1477
mp 185 1380 1478
intro 1479
dne 1480
mp 83 498 1481
intro 1482
gen 1483
mp 310 498 1484
intro 1485
dne 1486
intro 1487
mp 236 498 498
intro 1489
intro 1490
mp 413 498 1491
intro 1492
dne 1493
mp 236 1488 1494
intro 1495
mp 413 498 1026
intro 1497
dne 1498
mp 307 1496 1499
intro 1500
mp 414 498 498
intro 1502
intro 1503
mp 416 498 1504
intro 1505
dne 1506
mp 414 1501 1507
intro 1508
mp 311 498 498
intro 1510
intro 1511
mp 416 498 1512
intro 1513
dne 1514
mp 311 1509 1515
intro 1516
mp 417 1517 498
mp 83 498 1518
intro 1519
gen 1520
mp 419 1127 1521
intro 1522
dne 1523
intro 1524
dne 1525
intro 1526
mp 451 498 498
intro 1528
intro 1529
mp 453 498 1530
intro 1531
dne 1532
mp 451 1527 1533
intro 1534
mp 453 498 1026
intro 1536
dne 1537
mp 307 1535 1538
intro 1539
mp 454 1540 498
intro 1541
mp 456 1124 1542
intro 1543
gen 1544
mp 460 1023 1545
intro 1546
spec 242 1 498
spec 241 5 1548
= 434 106
imp 1550 83
all 1551
imp 1552 83
spec 166 17 498
+ 247 1
= 1555 106
imp 1556 83
all 1557
imp 1558 83
= 337 875
imp 1560 83
all 1561
imp 1562 83
+ 875 1
= 1564 5
imp 1565 83
all 1566
imp 1567 83
imp 1568 918
imp 1563 1569
* 178 178
spec 968 1571 969
spec 1570 17 1572
mp 438 498 498
intro 1574
intro 1575
mp 440 498 1576
intro 1577
dne 1578
mp 438 1573 1579
= 1555 424
imp 1581 83
all 1582
imp 1583 83
= 1564 1228
imp 1585 83
all 1586
imp 1587 83
imp 1279 1568
imp 1588 1589
= 833 17
imp 1591 83
all 1592
imp 1593 83
= 833 5
imp 1595 83
all 1596
imp 1597 83
imp 102 1598
imp 1594 1599
all 1600
spec 119 1571 498
spec 1601 244 1602
spec 1590 17 1603
= 1564 142
imp 1605 83
all 1606
imp 1607 83
imp 171 1608
imp 1048 1609
= 434 121
imp 1611 83
all 1612
imp 1613 83
* 273 17
+ 1615 1
= 1616 1310
imp 1617 83
all 1618
imp 1619 83
imp 102 1620
imp 1614 1621
all 1622
* 336 17
+ 1624 1
= 1625 142
imp 1626 83
all 1627
imp 1628 83
imp 102 1629
imp 341 1630
all 1631
all 1632
spec 151 178 498
spec 1633 5 1634
spec 1623 178 1635
spec 1610 5 1636
mp 236 1637 498
mp 236 1638 498
mp 1584 1604 1639
mp 429 1640 498
mp 1559 1580 1641
mp 1553 1554 1642
intro 1643
mp 412 1549 1644
intro 1645
intro 1646
gen 1647
gen 1648
gen 1649
mp 446 1547 1650
intro 1651
spec 383 1 498
mp 307 1653 498
mp 321 1654 498
imp 1068 83
imp 307 1656
imp 1657 83
imp 1658 83
imp 464 1659
imp 1660 83
imp 1661 83
all 1662
imp 1663 83
spec 1662 1 498
spec 394 5 1147
mp 311 1666 498
= 0 5
spec 1170 5 1171
spec 1178 5 1183
mp 1176 1670 1185
mp 330 1671 498
mp 345 1669 1672
refl 5
law 1674
subst 469 5 0 498 1675
mp 1668 1673 1676
intro 1677
mp 392 1667 1678
mp 176 1679 1197
intro 1680
mp 1138 1144 1681
mp 400 1136 1682
mp 312 498 1219
intro 1684
mp 519 1683 1685
mp 307 498 1686
spec 195 1 498
spec 194 5 1688
spec 410 1 498
spec 409 5 1690
mp 311 1691 498
mp 392 1692 1678
mp 189 1689 1693
mp 372 1694 498
mp 236 1687 1695
intro 1696
mp 414 1510 1697
intro 1698
mp 417 1665 1699
intro 1700
intro 1701
mp 372 498 498
intro 1703
intro 1704
mp 374 498 1705
intro 1706
dne 1707
mp 372 1702 1708
intro 1709
mp 313 498 498
intro 1711
intro 1712
mp 374 498 1713
intro 1714
dne 1715
mp 313 1710 1716
intro 1717
mp 375 498 498
intro 1719
intro 1720
mp 377 498 1721
intro 1722
dne 1723
mp 375 1718 1724
intro 1725
mp 377 498 1512
intro 1727
dne 1728
mp 311 1726 1729
intro 1730
mp 378 1731 498
mp 1664 498 1732
intro 1733
gen 1734
mp 380 1655 1735
intro 1736
dne 1737
intro 1738
intro 1739
gen 1740
mp 423 1652 1741
intro 1742
+ 142 1
= 1744 17
imp 1745 83
all 1746
imp 1747 83
= 107 142
imp 1749 83
all 1750
imp 1751 83
= 122 140
imp 1753 83
all 1754
imp 1755 83
= 141 5
imp 1757 83
all 1758
imp 1759 83
imp 1760 1352
imp 1756 1761
= 1329 17
imp 1763 83
all 1764
imp 1765 83
= 1329 5
imp 1767 83
all 1768
imp 1769 83
imp 102 1770
imp 1766 1771
all 1772
spec 119 17 498
spec 1773 70 1774
spec 1762 5 1775
= 122 1310
imp 1777 83
all 1778
imp 1779 83
imp 400 1780
spec 406 17 498
spec 1781 1 1782
mp 176 498 1197
intro 1784
mp 1138 1144 1785
mp 400 1783 1786
mp 1752 1776 1787
= 142 1
imp 1789 1760
spec 104 70 498
spec 1790 5 1791
mp 297 1792 498
mp 1748 1788 1793
intro 1794
* 17 0
mul0 17
law 1797
= 142 1053
refl 70
law 1800
subst 1799 1 0 498 1801
subst 1789 1796 0 1798 1802
= 1 142
subst 1804 70 5 498 1801
subst 1203 70 0 1803 1805
mp 391 498 1806
intro 1807
mp 177 1795 1808
mp 111 498 1809
intro 1810
gen 1811
mp 299 498 1812
intro 1813
dne 1814
intro 1815
intro 1816
gen 1817
gen 1818
mp 411 1743 1819
intro 1820
* 17 51
+ 1822 1
= 1823 69
imp 1824 83
all 1825
imp 1826 83
= 25 1822
imp 1828 83
all 1829
imp 1830 83
* 106 51
= 107 1832
imp 1833 83
all 1834
imp 1835 83
+ 1832 1
= 1837 5
imp 1838 83
all 1839
imp 1840 83
imp 1841 115
imp 1836 1842
= 122 17
imp 1844 83
all 1845
imp 1846 83
imp 102 1352
imp 1847 1848
all 1849
* 5 51
spec 119 5 498
spec 1850 1851 1852
spec 1843 59 1853
= 5 1851
imp 1203 115
spec 104 5 498
spec 1856 1851 1857
= 1 1822
refl 1851
law 1860
subst 1859 1851 5 1211 1861
mp 1855 1858 1862
mp 1831 1854 1863
= 1837 142
imp 1865 83
all 1866
imp 1867 83
imp 400 1868
imp 1425 1869
= 141 1310
imp 1871 83
all 1872
imp 1873 83
imp 102 1874
imp 1429 1875
all 1876
spec 1343 5 1344
spec 1877 51 1878
spec 1870 1 1879
mp 1301 1880 1363
mp 400 1881 498
mp 1827 1864 1882
intro 1883
gen 1884
gen 1885
mp 407 1821 1886
intro 1887
spec 389 1 498
subst 311 5 0 498 498
mp 388 1889 1890
mp 176 498 1891
intro 1892
intro 1893
intro 1894
gen 1895
gen 1896
mp 396 1888 1897
intro 1898
spec 49 1 498
* 0 5
= 1 1901
refl 48
law 1903
subst 1902 48 5 498 1904
subst 1203 48 0 1900 1905
mp 391 498 1906
intro 1907
gen 1908
mp 387 498 1909
intro 1910
dne 1911
intro 1912
gen 1913
mp 390 1899 1914
intro 1915
imp 469 83
imp 1917 83
imp 313 1918
imp 1919 83
imp 1920 83
imp 464 1921
imp 1922 83
imp 1923 83
all 1924
imp 1925 83
spec 1924 1 498
mp 372 1711 498
intro 1928
mp 375 1510 1929
intro 1930
mp 378 1927 1931
intro 1932
mp 1926 498 1933
intro 1934
dne 1935
intro 1936
intro 1937
gen 1938
mp 317 1024 1939
intro 1940
mp 320 498 1941
intro 1942
dne 1943
intro 1944
intro 1945
gen 1946
mp 384 1916 1947
intro 1948
imp 441 1068
imp 1037 1950
spec 367 5 498
spec 1951 1 1952
mp 330 1953 498
mp 272 1954 498
intro 1955
gen 1956
intro 1957
gen 1958
mp 371 1949 1959
intro 1960
imp 115 83
imp 1962 1068
spec 238 5 498
spec 1963 1 1964
= 154 17
imp 1966 83
all 1967
imp 1968 83
spec 166 5 498
= 425 17
imp 1971 83
all 1972
imp 1973 83
= 154 424
imp 1975 83
all 1976
imp 1977 83
= 434 1228
imp 1979 83
all 1980
imp 1981 83
imp 1279 819
imp 1982 1983
spec 1077 244 1078
spec 1984 5 1985
spec 363 5 498
mp 330 1987 498
mp 1978 1986 1988
= 425 244
imp 1990 83
all 1991
imp 1992 83
= 1229 424
imp 1994 83
all 1995
imp 1996 83
imp 891 1279
imp 1997 1998
spec 1294 907 1295
spec 1999 5 2000
= 1229 69
imp 2002 83
all 2003
imp 2004 83
imp 115 2005
imp 111 2006
spec 1343 1 1344
spec 149 5 2008
spec 2007 1 2009
mp 102 2010 498
mp 102 2011 498
mp 1993 2001 2012
mp 265 498 498
intro 2014
intro 2015
mp 271 498 2016
intro 2017
dne 2018
mp 265 2013 2019
mp 1974 1989 2020
mp 1969 1970 2021
intro 2022
mp 185 1965 2023
intro 2024
intro 2025
gen 2026
gen 2027
mp 368 1961 2028
intro 2029
s 663
+ 2031 1
= 2032 244
imp 2033 83
all 2034
imp 2035 83
= 7 2031
imp 2037 83
all 2038
imp 2039 83
* 51 17
s 2041
= 154 2042
imp 2043 83
all 2044
imp 2045 83
+ 2042 1
= 2047 5
imp 2048 83
all 2049
imp 2050 83
imp 2051 171
imp 2046 2052
imp 102 819
imp 959 2054
all 2055
s 55
spec 119 178 498
spec 2056 2057 2058
spec 2053 907 2059
= 178 2057
= 6 1
imp 2062 171
spec 104 178 498
spec 2063 2057 2064
= 1 2031
= 2031 1
spec 15 1 498
spec 14 51 2068
+ 5 51
= 1 2070
= 2070 1
s 607
+ 5 0
s 2074
= 2075 178
add0 1
law 2077
refl 2073
law 2079
subst 2076 607 1 2078 2080
addS 1 0
law 2082
subst 2072 2073 178 2081 2083
refl 720
law 2085
subst 2071 720 178 2084 2086
= 2031 178
spec 56 1 498
refl 2057
law 2090
subst 2088 55 1 2089 2091
subst 2067 178 720 2087 2092
subst 2067 720 224 2069 2093
subst 2066 2057 224 2094 2091
subst 2062 720 224 2069 2087
subst 2062 224 2057 2095 2096
mp 2061 2065 2097
mp 2040 2060 2098
= 2047 424
imp 2100 83
all 2101
imp 2102 83
imp 891 2051
imp 2103 2104
* 51 106
s 2106
+ 2107 1
= 2108 17
imp 2109 83
all 2110
imp 2111 83
= 2108 5
imp 2113 83
all 2114
imp 2115 83
imp 102 2116
imp 2112 2117
all 2118
spec 119 2057 498
spec 2119 907 2120
spec 2105 907 2121
= 2047 69
imp 2123 83
all 2124
imp 2125 83
imp 102 2126
imp 345 2127
imp 330 2128
= 2047 142
imp 2130 83
all 2131
imp 2132 83
imp 102 2133
imp 345 2134
imp 1037 2135
all 2136
all 2137
spec 357 51 498
spec 2138 1 2139
spec 2137 1 2140
spec 2129 1 2141
mp 307 2142 498
spec 1178 1 1183
mp 1176 2144 1185
mp 307 2145 498
mp 400 2143 2146
spec 86 1 498
mp 86 2147 2148
mp 2036 2122 2149
= 907 907
= 244 1
imp 2152 891
spec 104 907 498
spec 2153 907 2154
refl 907
law 2156
mp 2151 2155 2157
mp 257 2150 2158
mp 2036 2099 2159
intro 2160
gen 2161
mp 364 2030 2162
intro 2163
= 347 1624
imp 2165 83
all 2166
imp 2167 83
* 842 106
s 2169
+ 2170 1
* 843 106
= 2171 2172
imp 2173 83
all 2174
imp 2175 83
+ 2172 1
= 2177 5
imp 2178 83
all 2179
imp 2180 83
= 2171 5
imp 2182 83
all 2183
imp 2184 83
imp 2181 2185
imp 2176 2186
* 861 121
s 2188
+ 2189 1
= 2190 17
imp 2191 83
all 2192
imp 2193 83
= 2190 5
imp 2195 83
all 2196
imp 2197 83
imp 102 2198
imp 2194 2199
all 2200
* 273 5
s 142
spec 119 2203 498
spec 2201 2202 2204
spec 2187 70 2205
+ 140 51
+ 2207 1
= 2208 1624
imp 2209 83
all 2210
imp 2211 83
= 347 2207
imp 2213 83
all 2214
imp 2215 83
+ 2169 51
= 2171 2217
imp 2218 83
all 2219
imp 2220 83
+ 2217 1
= 2222 5
imp 2223 83
all 2224
imp 2225 83
imp 2226 2185
imp 2221 2227
+ 142 51
spec 2201 2229 2204
spec 2228 2202 2230
= 2203 2229
= 346 1
imp 2233 2185
spec 104 2203 498
spec 2234 2229 2235
* 5 106
+ 51 2237
= 1 2207
= 2207 1
+ 2237 51
* 17 121
+ 2242 1
+ 1 2242
= 2243 2244
spec 15 2237 498
spec 2245 51 2246
= 2207 720
* 121 1
* 1 121
= 2249 2250
spec 66 106 498
spec 2251 5 2252
refl 2229
law 2254
subst 2248 142 2237 2253 2255
subst 2240 2241 2238 2247 2256
subst 2239 2229 2238 2257 2255
s 2237
+ 2242 51
= 1 2260
= 2260 1
+ 2237 0
s 2263
+ 2242 0
s 2265
= 2266 178
add0 2237
law 2268
refl 2264
law 2270
subst 2267 2263 2237 2269 2271
addS 2237 0
law 2273
subst 2262 2264 2259 2272 2274
refl 2241
law 2276
subst 2261 2241 2259 2275 2277
= 346 178
refl 2203
law 2280
subst 2279 142 2237 2253 2281
subst 2233 2259 2241 2278 2282
subst 2233 2241 2238 2247 2283
subst 2233 2238 2229 2258 2284
mp 2232 2236 2285
mp 2216 2231 2286
+ 140 17
+ 2288 1
= 2289 1624
imp 2290 83
all 2291
imp 2292 83
= 2208 2288
imp 2294 83
all 2295
imp 2296 83
+ 2169 106
= 2222 2298
imp 2299 83
all 2300
imp 2301 83
+ 2298 1
= 2303 5
imp 2304 83
all 2305
imp 2306 83
imp 2307 2226
imp 2302 2308
+ 2188 51
+ 2310 1
= 2311 17
imp 2312 83
all 2313
imp 2314 83
= 2311 5
imp 2316 83
all 2317
imp 2318 83
imp 102 2319
imp 2315 2320
all 2321
+ 142 5
spec 119 2229 498
spec 2322 2323 2324
spec 2309 2202 2325
= 141 140
imp 2327 83
all 2328
imp 2329 83
+ 2169 1
= 2331 2169
imp 2332 83
all 2333
imp 2334 83
+ 2169 5
= 2222 2336
imp 2337 83
all 2338
imp 2339 83
imp 400 2340
imp 2335 2341
+ 2188 1
= 2343 2188
imp 2344 83
all 2345
imp 2346 83
+ 2188 17
+ 2348 1
+ 2188 5
= 2349 2350
imp 2351 83
all 2352
imp 2353 83
imp 102 2354
imp 2347 2355
all 2356
v n7
* 2358 842
+ 2359 1
= 2360 106
imp 2361 83
all 2362
imp 2363 83
+ 2359 17
+ 2365 1
= 2366 129
imp 2367 83
all 2368
imp 2369 83
imp 102 2370
imp 2364 2371
all 2372
all 2373
spec 138 142 498
spec 2374 142 2375
spec 2357 51 2376
spec 2342 5 2377
spec 86 142 498
mp 2330 2378 2379
mp 345 2380 498
mp 2297 2326 2381
= 2323 2202
= 2288 1
imp 2384 2307
spec 104 2323 498
spec 2385 2202 2386
+ 5 2237
= 1 1624
= 1624 1
+ 51 106
* 2391 5
+ 51 121
* 2393 17
= 2394 1
+ 663 142
+ 2041 140
= 2397 1
+ 5 142
+ 17 140
= 2400 25
refl 2399
law 2402
subst 2401 142 2237 2253 2403
+ 1 140
= 2397 2405
spec 56 5 498
refl 2396
law 2408
subst 2406 663 5 2407 2409
subst 2398 2399 2388 2404 2410
* 2393 1
+ 55 2249
= 2412 2413
spec 686 106 687
spec 2414 5 2415
subst 2395 2396 2388 2411 2416
= 1624 1154
= 336 1
+ 106 51
+ 1 121
= 122 2421
spec 15 106 498
spec 2422 51 2423
+ 121 51
= 1 2425
= 2425 1
+ 106 0
s 2428
+ 121 0
s 2430
= 2431 178
add0 106
law 2433
refl 2429
law 2435
subst 2432 2428 106 2434 2436
addS 106 0
law 2438
subst 2427 2429 273 2437 2439
refl 2420
law 2441
subst 2426 2420 273 2440 2442
subst 2419 2420 2391 2424 2443
refl 2202
law 2445
subst 2418 273 2391 2444 2446
subst 2390 2392 2388 2417 2447
subst 2389 2202 2388 2448 2446
+ 2237 5
spec 2245 5 2246
= 2288 42
refl 2323
law 2453
subst 2452 142 2237 2253 2454
subst 2384 2450 2388 2451 2455
subst 2384 2388 2202 2449 2456
mp 2383 2387 2457
mp 2293 2382 2458
mp 2212 2287 2459
mp 2168 2206 2460
= 844 121
imp 2462 83
all 2463
imp 2464 83
= 2177 1310
imp 2466 83
all 2467
imp 2468 83
imp 115 2469
imp 2465 2470
= 863 842
imp 2472 83
all 2473
imp 2474 83
= 943 1321
imp 2476 83
all 2477
imp 2478 83
imp 102 2479
imp 2475 2480
all 2481
s 2358
+ 2483 1
= 2484 106
imp 2485 83
all 2486
imp 2487 83
* 2483 17
+ 2489 1
= 2490 142
imp 2491 83
all 2492
imp 2493 83
imp 102 2494
imp 2488 2495
all 2496
all 2497
spec 151 273 498
spec 2498 17 2499
spec 2482 5 2500
spec 2471 1 2501
mp 341 2502 498
mp 102 2503 498
mp 1629 2461 2504
intro 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
gen 2511
mp 358 2164 2512
intro 2513
= 17 51
imp 2515 83
imp 1204 321
imp 2516 2517
imp 1057 2518
spec 325 5 498
spec 2519 1 2520
mp 300 2521 498
= 51 5
spec 520 5 521
mp 330 2524 498
subst 469 5 51 498 1675
mp 2523 2525 2526
intro 2527
mp 302 2522 2528
spec 1205 1 1206
mp 171 2530 498
mp 172 2529 2531
intro 2532
intro 2533
intro 2534
gen 2535
gen 2536
mp 335 2514 2537
intro 2538
spec 316 5 506
mp 300 2540 498
mp 302 2541 498
mp 98 498 2542
intro 2543
intro 2544
intro 2545
intro 2546
gen 2547
gen 2548
mp 326 2539 2549
intro 2550
= 253 153
imp 2552 83
all 2553
imp 2554 83
s 153
+ 2556 1
= 2557 247
imp 2558 83
all 2559
imp 2560 83
imp 2561 83
imp 2555 2562
imp 2563 83
imp 2564 83
all 2565
imp 2566 83
imp 295 2567
all 2568
= 253 0
imp 2570 83
all 2571
imp 2572 83
= 224 247
imp 2574 83
all 2575
imp 2576 83
imp 2577 83
imp 2573 2578
imp 2579 83
imp 2580 83
all 2581
imp 2582 83
ind 295
spec 2581 0 498
mp 232 2585 498
intro 2586
mp 2583 2584 2587
= 253 336
imp 2589 83
all 2590
imp 2591 83
s 336
+ 2593 1
= 2594 247
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
imp 2592 2599
imp 2600 83
imp 2601 83
all 2602
imp 2603 83
imp 441 2604
spec 291 5 498
spec 2605 1 2606
mp 272 2607 498
mp 289 498 2608
intro 2609
gen 2610
mp 294 498 2611
intro 2612
dne 2613
intro 2614
gen 2615
mp 2569 2588 2616
mp 296 2551 2617
intro 2618
= 1555 153
imp 2620 83
all 2621
imp 2622 83
s 6
* 2624 2624
= 2557 2625
imp 2626 83
all 2627
imp 2628 83
imp 2629 83
imp 2623 2630
imp 2631 83
spec 287 178 498
* 2556 2556
= 7 2634
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
imp 1568 2639
imp 2640 83
= 8 875
imp 2642 83
all 2643
imp 2644 83
= 247 1
imp 2645 2646
imp 1568 2647
spec 199 1571 498
spec 2648 6 2649
= 279 5
imp 2651 83
all 2652
imp 2653 83
imp 2654 83
= 8 273
imp 2656 83
all 2657
imp 2658 83
imp 2655 2659
spec 242 6 498
spec 2660 1571 2661
mp 2562 2662 498
mp 2623 2650 2663
mp 269 498 498
intro 2665
intro 2666
mp 271 498 2667
intro 2668
dne 2669
mp 269 2664 2670
spec 260 178 498
subst 2641 1571 6 2671 2672
mp 2632 2633 2673
intro 2674
mp 289 498 2675
intro 2676
spec 287 1 498
= 25 153
imp 2679 83
all 2680
imp 2681 83
imp 115 891
imp 429 2683
= 1229 17
imp 2685 83
all 2686
imp 2687 83
imp 102 1279
imp 2688 2689
all 2690
spec 119 907 498
spec 2691 5 2692
spec 2684 6 2693
mp 265 2694 2019
spec 96 5 498
mp 2682 2695 2696
mp 2555 498 2697
mp 2561 2698 498
intro 2699
mp 2564 2678 2700
intro 2701
mp 289 498 2702
intro 2703
mp 2562 2677 2704
intro 2705
dne 2706
intro 2707
gen 2708
gen 2709
mp 292 2619 2710
intro 2711
spec 86 907 498
mp 257 498 2713
spec 251 1 498
mp 251 2714 2715
intro 2716
gen 2717
mp 261 2712 2718
intro 2719
s 907
+ 2721 201
= 2722 1571
spec 249 201 498
+ 5 5
+ 245 2725
= 2726 1
+ 1 907
+ 1 2728
+ 51 2729
= 1 247
* 224 224
* 631 631
= 2733 1
+ 224 2728
spec 635 1 636
spec 634 2728 2736
* 1 224
+ 659 2738
* 51 631
* 5 631
+ 2740 2741
= 2742 1
+ 224 2738
+ 631 2741
= 2745 632
= 2741 1
+ 52 907
+ 1851 244
+ 1 244
= 2749 2750
spec 53 1 498
refl 2748
law 2753
subst 2751 52 1 2752 2754
* 5 224
+ 1851 59
= 2756 2757
spec 74 1 498
spec 73 51 2759
spec 2758 1 2760
subst 2747 2748 2728 2755 2761
refl 2744
law 2763
subst 2746 2738 2728 2762 2764
+ 1 2741
= 2742 2766
= 2740 1
+ 225 663
= 2769 1
+ 51 55
+ 51 663
= 2772 224
refl 2771
law 2774
subst 2773 55 1 2089 2775
+ 1 663
= 2769 2777
refl 660
law 2779
subst 2778 225 51 649 2780
subst 2770 2771 224 2776 2781
spec 661 1 668
subst 2768 660 224 2782 2783
refl 2739
law 2785
subst 2767 659 224 2784 2786
subst 2743 2744 2735 2765 2787
spec 686 1 687
spec 685 224 2789
subst 2734 2739 2735 2788 2790
subst 2734 2735 2730 2737 2791
* 224 178
* 631 6
= 2794 683
refl 2793
law 2796
subst 2795 178 224 2096 2797
* 1 6
= 247 2799
refl 1571
law 2801
subst 2800 178 224 2096 2802
subst 2646 2793 2732 2798 2803
subst 2646 2732 2730 2792 2804
subst 2731 1571 2730 2805 2802
+ 51 907
+ 2807 201
+ 51 244
+ 2809 2725
= 2810 1
+ 907 201
+ 51 2812
+ 244 2725
+ 51 2814
= 2815 224
= 2814 1
+ 907 1
+ 1 2818
+ 244 5
+ 5 2820
= 2821 8
= 253 2750
spec 15 907 498
spec 2823 1 2824
refl 2819
law 2826
subst 2822 2818 2728 2825 2827
+ 244 8
+ 5 253
= 2829 2830
+ 424 8
+ 5 425
= 2832 2833
all 2834
spec 34 907 498
spec 2835 1 2836
spec 2831 1 2837
subst 2817 2819 2729 2828 2838
refl 2813
law 2840
subst 2816 2812 2729 2839 2841
+ 2809 1
+ 51 253
= 2843 2844
spec 635 907 636
spec 2845 201 2846
subst 2811 2813 2730 2842 2847
+ 1 2725
= 2726 2849
= 245 1
+ 907 51
spec 2823 51 2824
+ 244 51
= 1 2854
= 2854 1
+ 907 0
s 2857
+ 244 0
s 2859
= 2860 178
add0 907
law 2862
refl 2858
law 2864
subst 2861 2857 907 2863 2865
addS 907 0
law 2867
subst 2856 2858 2721 2866 2868
refl 2852
law 2870
subst 2855 2852 2721 2869 2871
subst 2851 2852 2807 2853 2872
refl 2722
law 2874
subst 2850 2721 2807 2873 2875
subst 2727 2808 2730 2848 2876
subst 2727 2730 1571 2806 2877
mp 2723 2724 2878
intro 2879
gen 2880
mp 252 2720 2881
intro 2882
imp 189 83
spec 238 1 498
spec 237 5 2885
mp 2884 2886 498
mp 171 498 2887
intro 2888
dne 2889
intro 2890
gen 2891
gen 2892
mp 243 2883 2893
intro 2894
imp 1962 806
spec 191 5 498
spec 2896 1 2897
mp 185 2898 498
mp 189 1689 2899
spec 1856 1 1857
subst 314 1 5 498 540
mp 98 2901 2902
mp 102 498 2903
intro 2904
mp 372 2900 2905
intro 2906
gen 2907
gen 2908
mp 239 2895 2909
intro 2910
+ 218 0
= 2912 0
spec 221 0 498
= 2912 1
+ 0 0
add0 0
law 2917
= 2912 607
mul0 0
law 2920
refl 2912
law 2922
subst 2919 218 0 2921 2923
subst 2915 2916 0 2918 2924
mp 2913 2914 2925
intro 2926
mp 223 498 2927
= 549 225
spec 227 0 498
= 549 1
= 1 225
refl 225
law 2933
subst 2932 225 51 649 2934
subst 2931 51 225 2935 553
mp 2929 2930 2936
intro 2937
mp 229 2928 2938
intro 2939
mp 232 2911 2940
intro 2941
= 207 17
imp 2943 83
all 2944
imp 2945 83
spec 2944 1 498
* 206 5
= 2948 1
subst 469 5 201 498 1675
* 542 5
= 2951 1
+ 663 663
= 2953 1
+ 1 55
+ 5 663
= 2956 8
refl 2955
law 2958
subst 2957 55 1 2089 2959
= 2953 2777
refl 681
law 2962
subst 2961 55 1 2089 2963
subst 2954 2955 201 2960 2964
spec 682 1 688
subst 2952 681 201 2965 2966
= 2948 64
refl 207
law 2969
subst 2968 206 542 562 2970
subst 2949 680 201 2967 2971
subst 2949 201 5 2950 2972
mp 208 2947 2973
intro 2974
mp 2946 498 2975
intro 2976
gen 2977
mp 204 498 2978
intro 2979
dne 2980
intro 2981
mp 212 498 2982
= 17 201
imp 2984 83
all 2985
imp 2986 83
spec 2985 1 498
= 1 2948
subst 2989 207 5 498 2970
subst 1203 207 201 2972 2990
mp 202 2988 2991
intro 2992
mp 2987 498 2993
intro 2994
gen 2995
mp 210 498 2996
intro 2997
dne 2998
intro 2999
mp 213 2983 3000
intro 3001
gen 3002
mp 217 2942 3003
intro 3004
spec 1077 1 1078
spec 2055 5 3006
imp 1204 819
imp 115 3008
spec 195 5 498
spec 3009 1 3010
mp 102 3011 498
mp 172 3012 498
mp 171 3007 3013
mp 189 3014 498
mp 1969 1970 3015
intro 3016
dne 3017
intro 3018
intro 3019
gen 3020
gen 3021
mp 200 3005 3022
intro 3023
spec 183 1 498
mp 177 3025 498
spec 339 1 498
+ 336 5
= 3028 1
= 1 127
refl 129
law 3031
subst 3030 129 17 498 3032
subst 1038 17 129 3033 1190
= 3028 122
subst 469 5 178 498 1675
+ 1 106
+ 51 3037
+ 106 178
+ 121 6
= 1 3040
= 3040 1
+ 106 224
+ 121 631
= 3044 1
+ 51 107
+ 121 5
+ 51 3047
= 3048 224
spec 2422 1 2423
refl 3046
law 3051
subst 3049 107 3037 3050 3052
+ 121 224
+ 51 122
= 3054 3055
+ 842 8
+ 5 1329
= 3057 3058
all 3059
spec 34 106 498
spec 3060 51 3061
spec 3056 1 3062
subst 3045 3046 3038 3053 3063
= 3040 122
refl 3039
law 3066
subst 3065 178 224 2096 3067
subst 3042 3043 3038 3064 3068
subst 3041 3039 3038 3069 3067
+ 2391 1
+ 2393 5
= 3072 1
+ 2393 1
= 3074 3055
spec 635 106 636
spec 3075 1 3076
subst 3073 3046 3038 3053 3077
= 3028 13
refl 434
law 3080
subst 3079 273 2391 2444 3081
subst 3029 3071 3038 3078 3082
subst 3029 3038 3039 3070 3083
subst 3035 178 5 3036 3084
subst 3029 129 17 3034 3085
mp 956 3027 3086
intro 3087
mp 341 498 3088
intro 3089
gen 3090
mp 181 3026 3091
intro 3092
dne 3093
mp 959 498 3094
intro 3095
= 106 1
= 106 107
subst 314 1 0 498 540
= 1 2428
+ 17 0
add0 17
law 3102
refl 3101
law 3104
subst 3100 3101 17 3103 3105
subst 3098 0 1 3099 3106
subst 3097 25 5 498 3107
mp 37 498 3108
intro 3109
dne 3110
mp 959 498 3111
intro 3112
mp 177 3096 3113
intro 3114
dne 3115
mp 959 498 3116
intro 3117
gen 3118
mp 101 498 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
mp 196 3024 3126
intro 3127
= 8 153
imp 3129 83
all 3130
imp 3131 83
imp 240 3132
all 3133
imp 191 3134
all 3135
imp 91 83
= 8 0
imp 3138 83
all 3139
imp 3140 83
imp 3137 3141
all 3142
ind 191
mp 91 498 1143
intro 3145
dne 3146
intro 3147
gen 3148
mp 3143 3144 3149
= 25 273
imp 3151 83
all 3152
imp 3153 83
= 8 336
imp 3155 83
all 3156
imp 3157 83
spec 160 1 498
spec 159 17 3159
spec 1358 1 498
= 337 6
imp 3162 83
all 3163
imp 3164 83
imp 1352 3165
spec 160 17 498
spec 3166 1 3167
mp 115 3168 498
subst 918 178 5 3036 3169
mp 959 498 3170
intro 3171
mp 1962 3161 3172
mp 806 3160 3173
subst 3158 178 5 3036 3174
mp 3154 498 3175
intro 3176
gen 3177
mp 181 3026 3178
intro 3179
dne 3180
mp 3132 498 3181
intro 3182
spec 91 6 498
subst 2659 0 1 3099 3184
mp 3132 498 3185
intro 3186
mp 177 3183 3187
intro 3188
dne 3189
intro 3190
gen 3191
intro 3192
gen 3193
mp 3136 3150 3194
mp 192 3128 3195
intro 3196
= 178 0
imp 3198 83
= 6 178
imp 3200 83
all 3201
imp 3202 83
imp 3199 3203
imp 183 3204
all 3205
= 0 0
imp 3207 83
= 0 178
imp 3209 83
all 3210
imp 3211 83
imp 3208 3212
ind 183
mp 3207 498 1196
intro 3215
dne 3216
intro 3217
mp 3213 3214 3218
= 178 178
spec 3201 1 498
refl 178
law 3222
mp 3220 3221 3223
intro 3224
intro 3225
intro 3226
gen 3227
mp 3206 3219 3228
mp 184 3197 3229
intro 3230
mp 171 3007 498
spec 104 1 498
spec 103 5 3233
subst 469 5 1 498 1675
mp 314 3234 3235
mp 189 3232 3236
mp 1969 1970 3237
intro 3238
intro 3239
gen 3240
gen 3241
mp 175 3231 3242
intro 3243
nz 1
law 3245
+ 5 178
= 3247 2074
+ 1 6
= 3249 607
= 6 0
imp 3250 3251
+ 1 153
= 3253 13
= 153 5
imp 3254 3255
all 3256
spec 46 178 498
spec 3257 0 3258
spec 3252 5 3259
+ 17 6
= 3261 1
+ 153 5
= 3263 1
= 1 3101
add0 5
law 3266
refl 2074
law 3268
subst 3265 2074 5 3267 3269
subst 3264 5 2074 3270 498
+ 51 13
= 1 3263
+ 51 17
+ 3274 5
= 3275 1
+ 51 18
= 3277 224
= 25 42
spec 15 5 498
spec 3279 1 3280
refl 633
law 3282
subst 3278 8 13 3281 3283
+ 3274 1
+ 51 25
= 3285 3286
spec 635 5 636
spec 3287 1 3288
subst 3276 633 3272 3284 3289
= 3263 13
= 153 1
spec 3279 51 3280
+ 17 51
= 1 3294
= 3294 1
s 3101
= 3297 178
refl 2075
law 3299
subst 3298 2074 5 3267 3300
addS 5 0
law 3302
subst 3296 2075 6 3301 3303
refl 2070
law 3305
subst 3295 2070 6 3304 3306
subst 3292 2070 631 3293 3307
refl 7
law 3309
subst 3291 6 631 3308 3310
subst 3264 632 3272 3290 3311
subst 3273 7 3272 3312 3310
+ 5 224
+ 17 631
= 3315 1
+ 17 224
= 3317 3286
+ 106 8
+ 5 107
= 3319 3320
all 3321
spec 34 5 498
spec 3322 51 3323
spec 3318 1 3324
subst 3316 633 3272 3284 3325
= 3261 25
refl 3247
law 3328
subst 3327 178 224 2096 3329
subst 3262 3314 3272 3326 3330
subst 3262 3272 7 3313 3331
subst 3262 7 2074 3271 3332
mp 3248 3260 3333
mp 3198 3246 3334
mp 83 498 3335
intro 3336
gen 3337
mp 164 498 3338
intro 3339
dne 3340
intro 3341
gen 3342
mp 167 3244 3343
intro 3344
spec 1070 1 498
+ 273 5
= 3347 178
= 1 129
refl 25
law 3350
subst 3349 25 5 498 3351
subst 469 5 25 3352 1675
= 3347 1
+ 51 42
s 25
s 129
= 1 3357
= 3357 1
+ 42 51
+ 5 106
+ 3361 51
= 3362 1
+ 1 3274
= 3314 633
spec 34 1 498
spec 33 51 3366
spec 3365 17 3367
+ 1 3294
+ 5 2420
= 3370 8
= 107 3037
spec 15 17 498
spec 3372 51 3373
refl 3369
law 3375
subst 3371 3294 3274 3374 3376
+ 3361 1
= 3378 3320
spec 23 1 498
spec 22 17 3380
spec 3379 51 3381
subst 3363 3369 3364 3377 3382
subst 3363 3364 3355 3368 3383
s 42
= 1 3362
+ 42 0
s 3387
+ 3361 0
s 3389
= 3390 178
add0 42
law 3392
refl 3388
law 3394
subst 3391 3387 42 3393 3395
addS 42 0
law 3397
subst 3363 3388 3385 3396 3398
refl 3360
law 3400
subst 3386 3360 3385 3399 3401
= 3357 178
spec 3372 1 3373
refl 3356
law 3405
subst 3403 25 42 3404 3406
subst 3359 3385 3360 3402 3407
subst 3359 3360 3355 3384 3408
subst 3358 3356 3355 3409 3406
+ 2391 5
= 3411 1
+ 51 129
= 3413 224
refl 3286
law 3415
subst 3414 25 42 3404 3416
= 3071 3046
spec 635 17 636
spec 3418 1 3419
subst 3412 3286 3355 3417 3420
= 3347 13
= 273 1
= 1 2420
= 2420 1
= 2429 178
refl 3297
law 3427
subst 3426 3101 17 3103 3428
addS 17 0
law 3430
subst 3425 3297 153 3429 3431
refl 3294
law 3433
subst 3424 3294 153 3432 3434
subst 3423 3294 3274 3374 3435
refl 154
law 3437
subst 3422 153 3274 3436 3438
subst 3354 3285 3355 3421 3439
subst 3354 3355 3356 3410 3440
subst 3348 25 5 3353 3441
mp 155 3346 3442
intro 3443
mp 1072 498 3444
intro 3445
gen 3446
mp 101 498 3447
intro 3448
dne 3449
intro 3450
gen 3451
gen 3452
mp 161 3345 3453
intro 3454
= 2331 140
imp 3456 83
all 3457
imp 3458 83
= 2343 2169
imp 3460 83
all 3461
imp 3462 83
+ 2237 2249
+ 2169 3464
= 3465 140
spec 3461 3464 498
+ 2242 64
+ 2188 3468
* 1 106
= 3469 3470
+ 842 5
= 1 842
+ 861 17
= 1 3474
refl 3472
law 3476
subst 3475 3472 121 498 3477
refl 121
law 3479
subst 3473 121 3472 3478 3480
* 3474 5
+ 2242 3482
+ 2188 3483
* 3474 1
= 3484 3485
= 1 3047
refl 107
law 3488
subst 3487 107 17 498 3489
subst 1038 17 107 3490 1190
= 3484 1
* 1 842
* 106 842
+ 2237 3494
+ 3493 3495
+ 64 3496
* 3472 107
* 3474 3047
= 1 3499
= 3499 1
+ 5 842
* 3502 3037
+ 17 861
+ 5 121
* 3504 3505
= 3506 1
+ 64 2237
+ 3493 3494
+ 3508 3509
+ 1151 2242
* 5 861
* 121 861
+ 3512 3513
+ 3511 3514
= 3515 1
+ 2237 3509
+ 64 3517
+ 2242 3514
+ 1151 3519
+ 1151 1
= 3520 3521
+ 3512 1
+ 2242 3523
+ 3512 2243
= 3524 3525
+ 3494 8
+ 3494 1
+ 5 3528
= 3527 3529
all 3530
spec 34 2237 498
spec 3531 3493 3532
spec 3526 3494 3533
refl 3518
law 3535
subst 3522 3517 3496 3534 3536
+ 3511 1
+ 1151 2243
= 3538 3539
* 17 106
+ 3541 5
+ 3542 1
+ 3541 8
= 3543 3544
all 3545
spec 23 64 498
spec 3546 2237 3547
spec 3540 3509 3548
subst 3516 3518 3497 3537 3549
* 5 3037
* 842 3037
+ 3551 3552
* 17 3505
* 861 3505
+ 3554 3555
= 3556 1
+ 3508 3552
+ 3511 3555
= 3559 3538
= 3555 1
* 842 1
+ 3562 2169
* 861 5
+ 3564 2188
= 3565 1
+ 3493 2169
+ 3512 2188
= 3568 3523
* 861 1
* 1 861
= 3570 3571
spec 66 842 498
spec 3572 106 3573
refl 3567
law 3575
subst 3569 2169 3494 3574 3576
+ 1 2188
= 3565 3578
spec 3572 1 3573
refl 3563
law 3581
subst 3579 3562 3493 3580 3582
subst 3566 3567 3509 3577 3583
* 861 8
+ 3564 3570
= 3585 3586
* 2358 8
* 2358 5
* 2358 1
+ 3589 3590
= 3588 3591
all 3592
spec 74 842 498
spec 3593 1 3594
spec 3587 106 3595
subst 3561 3563 3509 3584 3596
refl 3558
law 3598
subst 3560 3552 3509 3597 3599
+ 1 3555
= 3556 3601
= 3554 1
+ 59 2237
+ 69 2242
= 3605 2244
refl 3604
law 3607
subst 3606 59 64 1157 3608
* 106 8
+ 142 1053
= 3610 3611
all 3612
spec 74 5 498
spec 3613 1 3614
spec 72 106 3615
subst 3603 3604 3508 3609 3616
refl 3553
law 3618
subst 3602 3551 3508 3617 3619
subst 3557 3558 3510 3600 3620
* 3504 1
+ 70 3570
= 3622 3623
* 129 1
+ 1053 59
= 3625 3626
all 3627
spec 80 5 498
spec 3628 842 3629
spec 3624 3037 3630
subst 3507 3553 3510 3621 3631
subst 3507 3510 3497 3550 3632
* 3502 107
* 3504 3047
= 3635 3622
refl 3634
law 3637
subst 3636 107 3037 3050 3638
* 1 3047
= 3499 3640
+ 1 861
= 1447 3642
spec 15 842 498
spec 3643 5 3644
refl 3498
law 3646
subst 3641 3472 3502 3645 3647
subst 3501 3634 3503 3639 3648
subst 3501 3503 3497 3633 3649
subst 3500 3498 3497 3650 3647
+ 3493 2237
+ 64 3652
+ 3494 3653
+ 3512 2242
+ 1151 3655
+ 3513 3656
= 3657 1
+ 3494 3652
+ 64 3659
+ 3513 3655
+ 1151 3661
= 3662 3521
= 3661 1
+ 3494 2237
+ 3493 3665
+ 3513 2242
+ 3512 3667
= 3668 3523
+ 3513 1
+ 1 3513
= 3670 3671
spec 15 3494 498
spec 3672 2237 3673
refl 3666
law 3675
subst 3669 3665 3495 3674 3676
+ 3513 3523
+ 3512 3670
= 3678 3679
* 842 2358
+ 3681 8
+ 3681 1
+ 5 3683
= 3682 3684
all 3685
spec 34 3494 498
spec 3686 3493 3687
spec 3680 2237 3688
subst 3664 3666 3496 3677 3689
refl 3660
law 3691
subst 3663 3659 3496 3690 3692
+ 3513 3521
+ 1151 3670
= 3694 3695
spec 3686 64 3687
spec 3696 3652 3697
subst 3658 3660 3497 3693 3698
* 3472 1
+ 2237 3700
+ 3494 3701
+ 3513 3483
= 3703 3670
= 3483 1
+ 64 3493
+ 2237 3706
+ 1151 3512
+ 2242 3708
= 3709 1
+ 2237 3493
+ 64 3711
+ 2242 3512
+ 1151 3713
= 3714 3521
spec 2245 3493 2246
refl 3712
law 3717
subst 3715 3711 3652 3716 3718
+ 2242 3521
= 3720 3539
spec 3531 64 3532
spec 3721 3493 3722
subst 3710 3712 3653 3719 3723
= 3483 2243
= 3482 1
* 3502 1
* 3504 5
= 3728 1
+ 59 3562
+ 69 3564
= 3731 1
+ 64 3562
+ 1151 3564
= 3734 3521
refl 3733
law 3736
subst 3735 3562 3493 3580 3737
+ 1 3564
= 3731 3739
refl 3730
law 3741
subst 3740 59 64 1157 3742
subst 3732 3733 3706 3738 3743
spec 3624 1 3630
subst 3729 3730 3706 3744 3745
= 3482 64
refl 3700
law 3748
subst 3747 3472 3502 3645 3749
subst 3726 3727 3706 3746 3750
refl 3701
law 3752
subst 3725 3700 3706 3751 3753
subst 3705 3707 3653 3724 3754
refl 3702
law 3756
subst 3704 3701 3653 3755 3757
+ 1 3483
= 3484 3759
+ 2169 3701
refl 3761
law 3762
subst 3760 2169 3494 3574 3763
subst 3492 3702 3654 3758 3764
subst 3492 3654 3497 3699 3765
subst 3492 3497 3498 3651 3766
subst 3486 107 17 3491 3767
subst 3471 3472 121 3481 3768
mp 3466 3467 3769
intro 3770
mp 3463 498 3771
intro 3772
gen 3773
mp 110 498 3774
intro 3775
dne 3776
mp 3459 498 3777
intro 3778
gen 3779
mp 125 498 3780
intro 3781
dne 3782
intro 3783
intro 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 152 3455 3789
intro 3790
+ 842 106
+ 3792 1
= 3793 127
imp 3794 83
all 3795
imp 3796 83
+ 861 121
+ 3798 1
= 3799 3792
imp 3800 83
all 3801
imp 3802 83
+ 3792 8
= 3804 127
spec 3801 8 498
+ 3798 18
= 3807 3037
+ 3474 1
= 3807 3809
= 3807 1
+ 106 842
+ 5 3812
+ 1 3813
+ 3472 107
+ 3474 3047
= 1 3816
= 3816 1
+ 3502 3037
+ 3504 3505
= 3820 1
+ 1 3812
+ 5 3822
spec 3322 1 3323
spec 32 3812 3824
+ 842 3037
+ 5 3826
+ 861 3505
+ 17 3828
= 3829 25
= 3828 1
+ 1 3792
+ 5 3798
= 3833 8
spec 3643 106 3644
refl 3832
law 3836
subst 3834 3792 3812 3835 3837
+ 861 8
+ 5 1447
= 3839 3840
+ 2358 8
+ 2358 1
+ 5 3843
= 3842 3844
all 3845
spec 34 842 498
spec 3846 1 3847
spec 3841 106 3848
subst 3831 3832 3822 3838 3849
refl 3827
law 3851
subst 3830 3826 3822 3850 3852
+ 3504 1
+ 17 1447
= 3854 3855
+ 129 1
= 3857 3319
all 3858
spec 23 5 498
spec 3859 842 3860
spec 3856 3037 3861
subst 3821 3827 3823 3853 3862
subst 3821 3823 3814 3825 3863
+ 3502 107
+ 3504 3047
= 3866 3854
refl 3865
law 3868
subst 3867 107 3037 3050 3869
+ 1 3047
= 3816 3871
refl 3815
law 3873
subst 3872 3472 3502 3645 3874
subst 3818 3865 3819 3870 3875
subst 3818 3819 3814 3864 3876
subst 3817 3815 3814 3877 3874
+ 3812 13
+ 121 861
+ 5 17
+ 3880 3881
= 3882 1
+ 1 3502
+ 106 3884
+ 5 3504
+ 121 3886
= 3887 1
+ 106 3502
+ 1 3889
+ 121 3504
+ 5 3891
= 3892 8
+ 121 25
+ 17 122
= 3894 3895
spec 3060 5 3061
spec 3896 842 3897
refl 3890
law 3899
subst 3893 3889 3813 3898 3900
+ 121 8
+ 5 122
= 3902 3903
spec 3060 1 3061
spec 3904 3502 3905
subst 3888 3890 3814 3901 3906
+ 842 13
+ 106 3908
+ 861 3881
+ 121 3910
= 3911 122
= 3910 1
+ 1 3472
+ 5 3474
= 3915 8
refl 3914
law 3917
subst 3916 3472 3502 3645 3918
spec 3841 5 3848
subst 3913 3914 3884 3919 3920
refl 3909
law 3922
subst 3912 3908 3884 3921 3923
+ 3880 1
+ 121 1447
= 3925 3926
+ 3472 1
= 3928 3057
all 3929
spec 23 106 498
spec 3930 842 3931
spec 3927 13 3932
subst 3883 3909 3885 3924 3933
subst 3883 3885 3814 3907 3934
+ 3812 8
+ 3880 18
= 3937 3925
refl 3936
law 3939
subst 3938 8 13 3281 3940
+ 1 18
= 3807 3942
refl 3804
law 3944
subst 3943 3792 3812 3835 3945
subst 3811 3936 3879 3941 3946
subst 3811 3879 3814 3935 3947
subst 3811 3814 3815 3878 3948
subst 3810 107 17 3491 3949
subst 3808 3472 121 3481 3950
mp 3805 3806 3951
intro 3952
mp 3803 498 3953
intro 3954
gen 3955
mp 110 498 3956
intro 3957
dne 3958
mp 3797 498 3959
intro 3960
gen 3961
mp 125 498 3962
intro 3963
dne 3964
intro 3965
intro 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 139 3791 3971
intro 3972
= 3902 17
spec 1331 8 498
+ 842 18
= 3976 1
= 3976 13
= 1 121
+ 842 17
= 1 3980
refl 3047
law 3982
subst 3981 3047 106 498 3983
refl 106
law 3985
subst 3979 106 3047 3984 3986
+ 1 3505
+ 3047 1
+ 3980 5
= 1 3990
= 3990 1
+ 3505 1
+ 17 842
+ 3994 5
= 3995 1
+ 5 2421
spec 32 121 3824
+ 17 3472
= 3999 25
+ 1 842
= 1329 4001
spec 15 121 498
spec 4002 1 4003
refl 3903
law 4005
subst 4000 122 2421 4004 4006
+ 3994 1
+ 17 1329
= 4008 4009
spec 3859 121 3860
spec 4010 1 4011
subst 3996 3903 3997 4007 4012
subst 3996 3997 3988 3998 4013
= 3990 13
spec 4002 5 4003
refl 3989
law 4017
subst 4015 3047 3505 4016 4018
subst 3992 3993 3988 4014 4019
subst 3991 3989 3988 4020 4018
+ 121 13
+ 842 3881
= 4023 1
+ 5 3980
= 4025 8
refl 3871
law 4027
subst 4026 3047 3505 4016 4028
all 3841
spec 34 121 498
spec 4030 1 4031
spec 3059 5 4032
subst 4024 3871 3988 4029 4033
= 3976 1329
refl 3902
law 4036
subst 4035 8 13 3281 4037
subst 3977 4022 3988 4034 4038
subst 3977 3988 3989 4021 4039
subst 3978 3047 106 3987 4040
subst 3977 107 17 3491 4041
mp 3974 3975 4042
intro 4043
mp 1333 498 4044
intro 4045
gen 4046
mp 110 498 4047
intro 4048
dne 4049
mp 1847 498 4050
intro 4051
gen 4052
mp 110 498 4053
intro 4054
dne 4055
intro 4056
intro 4057
gen 4058
gen 4059
gen 4060
mp 120 3973 4061
intro 4062
= 2074 1
spec 100 0 498
= 3101 1
subst 4066 5 1 498 3267
mp 4064 4065 4067
intro 4068
intro 4069
gen 4070
gen 4071
mp 105 4063 4072
intro 4073
= 720 178
spec 94 51 498
= 1 6
subst 4077 178 224 2096 3223
subst 2072 224 178 4078 2069
mp 4075 4076 4079
intro 4080
gen 4081
mp 97 4074 4082
intro 4083
spec 89 1 498
spec 3 1 498
mp 3 4085 4086
intro 4087
gen 4088
mp 92 4084 4089
intro 4090
= 607 1
spec 84 0 498
mp 4092 4093 2078
intro 4094
gen 4095
mp 87 4091 4096
intro 4097
+ 106 17
* 4099 5
= 4100 1
* 1 18
* 5 4099
= 4103 1
+ 1154 64
+ 2237 1151
= 4106 1
+ 70 64
+ 142 1151
= 4109 1744
spec 66 1 498
spec 65 5 4111
refl 4108
law 4113
subst 4110 64 59 4112 4114
+ 1 1151
= 4106 4116
spec 65 17 4111
refl 4105
law 4119
subst 4117 1154 70 4118 4120
subst 4107 4108 77 4115 4121
* 5 107
+ 2237 59
= 4123 4124
spec 73 17 2759
spec 4125 5 4126
subst 4104 4105 77 4122 4127
* 4099 1
* 1 4099
= 4129 4130
spec 66 18 498
spec 4131 1 4132
subst 4101 4102 77 4128 4133
gen 4134
gen 4135
gen 4136
mp 81 4098 4137
intro 4138
* 17 3247
* 17 178
+ 69 4141
= 4140 4142
imp 72 4143
all 4144
* 5 607
* 5 0
+ 59 4147
= 4146 4148
ind 72
* 17 2074
= 4151 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4155 4156
= 1 1796
mul0 5
law 4159
refl 4147
law 4161
subst 4158 4147 0 4160 4162
refl 4154
law 4164
subst 4157 0 4147 4163 4165
= 1 4155
add0 59
law 4168
subst 4167 4154 59 4169 4165
subst 4153 4154 4148 4166 4170
= 4151 70
refl 4146
law 4173
subst 4172 607 1 2078 4174
subst 4152 59 4148 4171 4175
mp 4149 4150 4176
* 106 3261
= 4178 1
* 17 9
s 18
* 106 4181
= 4182 1
+ 68 17
* 106 18
+ 4185 106
= 4186 1
+ 71 17
+ 1256 142
+ 4189 106
= 4190 1
+ 70 17
+ 69 4192
+ 142 106
+ 1256 4194
= 4195 1257
* 106 6
= 1 4197
mulS 17 1
law 4199
refl 4141
law 4201
subst 4198 4141 4192 4200 4202
refl 4193
law 4204
subst 4196 4192 4141 4203 4205
+ 4189 1
+ 1256 1744
= 4207 4208
+ 1266 5
+ 4210 1
+ 1266 8
= 4211 4212
all 4213
spec 23 69 498
spec 4214 70 4215
spec 4209 17 4216
subst 4191 4193 4142 4206 4217
= 4186 3037
refl 4184
law 4220
subst 4219 68 71 498 4221
subst 4187 4188 4142 4218 4222
mulS 17 8
law 4224
subst 4183 4184 4142 4223 4225
= 4178 1053
addS 5 1
law 4228
refl 4140
law 4230
subst 4227 3247 9 4229 4231
subst 4179 4180 4142 4226 4232
intro 4233
gen 4234
mp 4145 4177 4235
gen 4236
gen 4237
mp 75 4139 4238
intro 4239
* 5 178
* 178 5
= 4241 4242
imp 65 4243
all 4244
* 1 0
= 4246 48
ind 65
= 4147 1
subst 1902 48 0 1900 1904
mul0 1
law 4251
subst 4249 0 48 4250 4252
mp 4247 4248 4253
* 17 6
= 4255 1
+ 59 5
+ 69 17
= 4258 1
+ 64 5
* 6 17
= 1 4261
spec 62 1 498
spec 61 5 4263
refl 4242
law 4265
subst 4262 4242 4260 4264 4266
= 4258 42
refl 4257
law 4269
subst 4268 59 64 498 4270
subst 4259 4260 4242 4267 4271
mulS 5 1
law 4273
subst 4256 4257 4242 4272 4274
intro 4275
gen 4276
mp 4245 4254 4277
gen 4278
mp 67 4240 4279
intro 4280
* 6 178
+ 4241 178
= 4282 4283
imp 61 4284
all 4285
* 178 0
+ 4246 0
= 4287 4288
ind 61
* 6 0
= 4291 1
+ 4147 0
= 1 4293
add0 4246
law 4295
refl 4288
law 4297
subst 4294 4288 4246 4296 4298
= 1 4147
refl 4246
law 4301
subst 4300 4246 0 4252 4302
subst 1137 4246 4288 4299 4303
mul0 178
law 4305
subst 4292 0 4288 4304 4306
mp 4289 4290 4307
* 153 6
= 4309 1
+ 58 6
* 153 5
+ 4312 153
= 4313 1
+ 60 6
+ 69 5
+ 4316 153
= 4317 1
+ 60 5
s 4319
+ 4316 17
s 4321
= 4322 1
+ 4257 1
s 4324
+ 4258 5
s 4326
= 4327 1
+ 4257 178
+ 4258 6
= 4330 3249
= 1 4255
refl 4241
law 4333
subst 4332 4241 4257 4274 4334
refl 4329
law 4336
subst 4331 4257 4241 4335 4337
= 1 4330
addS 4257 1
law 4340
subst 4339 4329 4325 4341 4337
subst 4328 4329 4283 4338 4342
= 4322 178
+ 4316 1
+ 4156 5
= 4345 4346
+ 1256 5
+ 4348 1
+ 1257 5
= 4349 4350
all 4351
spec 29 59 498
spec 4352 1 4353
spec 4347 5 4354
refl 4320
law 4356
subst 4344 4319 4324 4355 4357
subst 4323 4325 4283 4343 4358
addS 60 5
law 4360
subst 4318 4320 4283 4359 4361
= 4313 3253
refl 4311
law 4364
subst 4363 58 60 498 4365
subst 4314 4315 4283 4362 4366
mulS 6 1
law 4368
subst 4310 4311 4283 4367 4369
intro 4370
gen 4371
mp 4286 4308 4372
gen 4373
mp 63 4281 4374
intro 4375
* 51 178
= 4377 178
imp 56 4378
all 4379
* 51 0
= 4381 0
ind 56
mul0 51
law 4384
mp 4382 4383 4385
* 51 6
= 4387 1
+ 55 51
+ 663 51
= 4390 1
+ 55 0
s 4392
+ 663 0
s 4394
= 4395 1
subst 2088 55 1 498 2091
= 4395 178
add0 55
law 4399
refl 4393
law 4401
subst 4398 4392 55 4400 4402
subst 4396 2057 178 4397 4403
addS 55 0
law 4405
subst 4391 4393 178 4404 4406
mulS 51 1
law 4408
subst 4388 4389 178 4407 4409
intro 4410
gen 4411
mp 4380 4386 4412
mp 57 4376 4413
intro 4414
= 1851 1
+ 4246 1
+ 4147 5
= 4418 1
= 4418 13
refl 4417
law 4421
subst 4420 4246 0 4252 4422
subst 4419 2 1 4086 4423
mulS 1 0
law 4425
subst 4416 4417 1 4424 4426
gen 4427
mp 54 4415 4428
intro 4429
* 0 178
= 4431 0
imp 49 4432
all 4433
= 218 0
ind 49
mp 4435 4436 2921
* 0 6
= 4438 1
+ 48 0
+ 1901 0
= 4441 1
add0 48
law 4443
subst 4442 48 0 498 4444
mulS 0 1
law 4446
subst 4439 4440 0 4445 4447
intro 4448
gen 4449
mp 4434 4437 4450
mp 50 4430 4451
intro 4452
= 107 25
= 106 17
imp 4454 4455
= 122 8
= 121 5
imp 4457 4458
all 4459
spec 40 17 498
spec 4460 5 4461
spec 4456 1 4462
= 129 1
= 3361 1
spec 14 5 2068
subst 4465 13 8 4466 498
subst 4464 42 8 4467 3404
mp 36 4463 4468
intro 4469
gen 4470
gen 4471
gen 4472
mp 47 4453 4473
intro 4474
+ 17 178
= 4476 3247
imp 4477 37
imp 38 4478
all 4479
= 2074 607
imp 4481 98
ind 38
subst 4066 607 1 2078 498
subst 1203 2074 1 4484 3270
intro 4485
mp 4482 4483 4486
= 3356 9
inj 25 8
law 4489
+ 106 6
= 4491 1
subst 4492 3247 9 4229 498
= 1 4491
addS 17 1
law 4495
refl 4476
law 4497
subst 4494 4476 3356 4496 4498
subst 3359 4476 9 4493 4499
mp 4488 4490 4500
mp 36 498 4501
intro 4502
intro 4503
gen 4504
mp 4480 4487 4505
gen 4506
gen 4507
mp 41 4475 4508
intro 4509
+ 106 18
= 4511 1
+ 4099 5
= 4513 1
+ 3881 1
+ 17 106
+ 4516 1
+ 17 107
= 4517 4518
spec 3859 17 3860
spec 4519 1 4520
= 4513 13
spec 3372 5 3373
refl 19
law 4524
subst 4522 18 3881 4523 4525
subst 4514 4515 31 4521 4526
= 1 4513
+ 4099 1
+ 106 25
= 4529 4530
= 3989 3902
all 4532
spec 23 17 498
spec 4533 5 4534
spec 4531 1 4535
subst 4528 19 20 4536 4525
subst 4512 19 31 4527 4537
gen 4538
gen 4539
gen 4540
mp 35 4510 4541
intro 4542
+ 17 13
+ 129 17
= 1 4545
spec 4533 1 4534
spec 3858 5 4547
refl 26
law 4549
subst 4546 26 4544 4548 4550
= 4511 107
refl 20
law 4553
subst 4552 8 13 3281 4554
subst 4512 4544 26 4551 4555
subst 4514 20 26 4556 4536
gen 4557
gen 4558
gen 4559
mp 30 4543 4560
intro 4561
+ 18 178
+ 17 3247
= 4563 4564
imp 21 4565
all 4566
+ 8 0
+ 5 607
= 4568 4569
ind 21
+ 18 0
= 4572 1
= 18 25
= 1 2074
refl 607
law 4576
subst 4575 607 1 2078 4577
refl 8
law 4579
subst 4574 1 607 4578 4580
add0 8
law 4582
subst 4573 8 4569 4581 4583
mp 4570 4571 4584
+ 4099 6
= 4586 1
s 19
s 4513
= 4589 1
s 20
s 4511
= 4592 1
+ 17 9
+ 106 4181
= 4595 107
= 1 3261
subst 4597 3247 9 4229 3329
refl 4594
law 4599
subst 4596 9 3247 4598 4600
= 1 4595
addS 17 8
law 4603
subst 4602 4594 4591 4604 4600
subst 4593 4594 4564 4601 4605
= 4589 178
refl 4588
law 4608
subst 4607 19 20 498 4609
subst 4590 4591 4564 4606 4610
addS 18 1
law 4612
subst 4587 4588 4564 4611 4613
intro 4614
gen 4615
mp 4567 4585 4616
gen 4617
gen 4618
mp 24 4562 4619
intro 4620
+ 178 5
= 3247 4622
imp 14 4623
all 4624
= 607 2
ind 14
+ 0 5
= 1 4628
refl 2
law 4630
subst 4629 2 1 4086 4631
subst 4064 1 2 4632 2078
mp 4626 4627 4633
= 4181 1
s 13
+ 6 17
= 1 4637
spec 11 1 498
spec 10 5 4639
refl 4622
law 4641
subst 4638 4622 4636 4640 4642
= 4181 178
refl 9
law 4645
subst 4644 8 13 498 4646
subst 4635 4636 4622 4643 4647
subst 3262 9 4622 4648 4229
intro 4649
gen 4650
mp 4625 4634 4651
gen 4652
mp 16 4621 4653
intro 4654
+ 6 178
s 3247
= 4656 4657
imp 10 4658
all 4659
+ 178 0
= 4661 2073
ind 10
+ 6 0
= 4664 1
subst 3200 1 607 4578 3223
add0 178
law 4667
subst 4665 178 2073 4666 4668
mp 4662 4663 4669
+ 153 6
= 4671 1
s 7
s 3263
= 4674 1
s 9
s 4181
= 4677 178
refl 4676
law 4679
subst 4678 9 3247 4598 4680
= 4674 178
refl 4673
law 4683
subst 4682 7 9 498 4684
subst 4675 4676 4657 4681 4685
addS 6 1
law 4687
subst 4672 4673 4657 4686 4688
intro 4689
gen 4690
mp 4660 4670 4691
gen 4692
mp 12 4655 4693
intro 4694
+ 0 178
= 4696 178
imp 3 4697
all 4698
= 2916 0
ind 3
mp 4700 4701 2918
+ 0 6
= 4703 1
s 2
s 4628
= 4706 178
refl 4705
law 4708
subst 4707 2 1 498 4709
addS 0 1
law 4711
subst 4704 4705 178 4710 4712
intro 4713
gen 4714
mp 4699 4702 4715
mp 4 4695 4716"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ (Nat.succ 0))) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, (n0 = (n1 + n1))) → (n0 = (Nat.succ (Nat.succ 0)))) ∧ ((n0 = (Nat.succ (Nat.succ 0))) → (∃ n1 : Nat, (n0 = (n1 + n1))))))) :=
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
