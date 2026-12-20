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
= 3 2
imp 26 7
s 2
= 3 28
imp 29 7
s 28
s 31
+ 32 3
= 33 5
imp 34 7
all 35
imp 36 7
imp 30 37
imp 27 38
imp 25 39
all 40"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 59 0
imp 88 83
all 89
imp 90 83
all 91
= 8 5
imp 93 83
all 94
imp 95 83
all 96
= 2 5
imp 98 83
all 99
imp 100 83
all 101
= 8 6
imp 103 83
all 104
imp 105 83
all 106
= 5 1
= 25 5
imp 109 83
all 110
imp 111 83
imp 108 112
all 113
all 114
v n3
+ 116 1
= 117 17
imp 118 83
all 119
imp 120 83
= 117 5
imp 122 83
all 123
imp 124 83
imp 112 125
imp 121 126
all 127
all 128
all 129
v n4
+ 131 1
= 132 116
imp 133 83
all 134
imp 135 83
+ 131 17
+ 137 1
+ 116 5
= 138 139
imp 140 83
all 141
imp 142 83
imp 112 143
imp 136 144
all 145
all 146
all 147
all 148
* 131 17
+ 150 1
* 116 5
= 151 152
imp 153 83
all 154
imp 155 83
imp 112 156
imp 136 157
all 158
all 159
all 160
all 161
+ 139 1
= 163 18
imp 164 83
all 165
imp 166 83
imp 167 121
all 168
all 169
all 170
s 17
+ 172 1
= 173 6
imp 174 83
all 175
imp 176 83
imp 112 177
all 178
all 179
= 7 5
imp 181 83
all 182
imp 183 83
imp 184 83
all 185
= 173 5
imp 187 83
all 188
imp 189 83
imp 108 83
imp 190 191
all 192
all 193
= 1 0
imp 195 83
s 1
= 5 197
imp 198 83
all 199
imp 200 83
imp 196 201
all 202
imp 112 83
= 8 17
imp 205 83
all 206
imp 207 83
imp 204 208
all 209
all 210
imp 191 190
imp 112 212
all 213
all 214
imp 208 108
imp 112 216
all 217
all 218
= 8 0
imp 220 195
all 221
all 222
* 17 197
* 5 197
= 224 225
imp 226 37
imp 121 227
all 228
all 229
all 230
all 227
all 232
all 233
+ 51 1
= 235 5
imp 236 83
all 237
imp 238 83
imp 239 201
all 240
= 235 6
imp 242 83
all 243
imp 244 83
all 245
s 116
= 7 247
imp 248 83
all 249
imp 250 83
* 247 1
+ 252 5
= 253 17
imp 254 83
all 255
imp 256 83
imp 257 83
imp 251 258
imp 259 83
imp 260 83
all 261
imp 262 83
all 263
all 264
= 7 116
imp 266 83
all 267
imp 268 83
+ 69 1
= 270 116
imp 271 83
imp 269 272
imp 273 83
imp 274 83
all 275
imp 276 83
imp 277 83
all 278
imp 279 83
imp 239 280
all 281
all 282
= 17 0
= 5 0
imp 284 285
= 235 116
imp 287 83
all 288
imp 289 83
= 7 131
imp 291 83
all 292
imp 293 83
* 116 17
+ 295 1
= 296 131
imp 297 83
imp 294 298
imp 299 83
imp 300 83
all 301
imp 302 83
imp 290 303
imp 304 83
imp 286 305
imp 306 83
imp 274 307
all 308
all 309
all 310
all 311
imp 285 195
= 235 17
imp 314 83
all 315
imp 316 83
imp 317 277
imp 318 83
imp 313 319
imp 320 83
imp 321 83
all 322
imp 323 83
all 324
all 325
= 1 116
imp 284 327
* 116 1
+ 329 5
= 330 131
imp 331 83
all 332
imp 333 83
imp 334 83
imp 269 335
imp 336 83
imp 290 337
imp 338 83
imp 328 339
imp 340 83
imp 274 341
all 342
all 343
all 344
all 345
= 1 17
imp 285 347
= 7 17
imp 349 83
all 350
imp 351 83
+ 70 5
= 353 116
imp 354 83
all 355
imp 356 83
imp 357 83
imp 352 358
imp 359 83
imp 317 360
imp 361 83
imp 348 362
imp 363 83
imp 364 83
all 365
imp 366 83
all 367
all 368
imp 177 112
all 370
all 371
s 51
= 373 0
= 1 5
imp 374 375
= 235 373
imp 377 83
all 378
imp 379 83
= 7 373
imp 381 83
all 382
imp 383 83
* 373 1
+ 385 5
= 386 17
imp 387 83
all 388
imp 389 83
imp 390 83
imp 384 391
imp 392 83
imp 380 393
imp 394 83
imp 376 395
imp 396 83
= 1 51
imp 196 398
imp 397 399
all 400
all 401
+ 1 1
= 5 403
imp 404 83
all 405
imp 406 83
= 385 5
imp 408 83
all 409
imp 410 83
imp 407 411
imp 411 407
imp 413 83
imp 412 414
imp 415 83
all 416
imp 220 83
all 418
imp 419 83
imp 420 195
all 421
= 329 17
imp 423 83
all 424
imp 425 83
= 329 18
imp 427 83
all 428
imp 429 83
= 329 5
imp 431 83
all 432
imp 433 83
imp 430 434
imp 426 435
all 436
all 437
all 438
imp 430 426
imp 434 440
all 441
all 442
all 443
+ 17 152
+ 0 329
= 445 446
imp 447 83
all 448
imp 449 83
imp 450 83
all 451
imp 452 83
= 70 5
imp 454 83
all 455
imp 456 83
imp 453 457
all 458
all 459
* 131 5
+ 116 461
* 131 1
+ 17 463
= 462 464
imp 465 83
all 466
imp 467 83
imp 468 83
all 469
imp 470 83
+ 17 461
+ 116 463
= 472 473
imp 474 83
all 475
imp 476 83
imp 477 83
all 478
imp 479 83
imp 471 480
all 481
all 482
all 483
imp 204 352
all 485
all 486
s 131
+ 488 1
v n5
s 490
= 489 491
imp 492 83
all 493
imp 494 83
* 488 5
+ 496 116
= 497 490
* 488 1
+ 499 17
= 500 490
imp 501 208
imp 498 502
imp 495 503
all 504
all 505
all 506
all 507
all 508
all 509
+ 247 1
= 511 490
imp 512 83
all 513
imp 514 83
* 131 116
+ 516 17
= 517 490
imp 518 83
imp 515 519
imp 520 83
= 7 490
imp 522 83
all 523
imp 524 83
+ 461 1
= 526 490
imp 527 83
imp 525 528
imp 529 83
= 116 5
= 17 1
imp 532 83
imp 531 533
imp 534 83
imp 530 535
imp 521 536
all 537
all 538
all 539
all 540
all 541
all 542
imp 341 274
imp 307 544
imp 290 545
all 546
all 547
all 548
all 549
imp 341 271
imp 307 551
all 552
all 553
all 554
all 555
+ 131 329
= 445 557
imp 558 83
all 559
imp 560 83
imp 561 83
all 562
imp 563 83
imp 364 564
all 565
all 566
all 567
= 25 69
imp 569 83
all 570
imp 571 83
imp 239 572
all 573
all 574
imp 196 112
imp 457 576
all 577
all 578
+ 17 131
* 490 5
+ 580 581
+ 17 116
* 490 1
+ 583 584
= 582 585
imp 586 83
all 587
imp 588 83
imp 589 83
all 590
imp 591 83
+ 131 581
+ 116 584
= 593 594
imp 595 83
all 596
imp 597 83
imp 598 83
all 599
imp 600 83
imp 592 601
all 602
all 603
all 604
all 605
imp 601 592
all 607
all 608
all 609
all 610
imp 457 453
all 612
all 613
+ 116 17
+ 615 463
= 462 616
imp 617 83
all 618
imp 619 83
imp 620 83
all 621
imp 622 83
imp 623 434
imp 434 623
imp 625 83
imp 624 626
imp 627 83
all 628
all 629
all 630
+ 583 1
= 632 5
imp 633 83
all 634
imp 635 83
imp 190 636
imp 471 637
all 638
all 639
all 640
+ 5 116
= 173 642
imp 643 83
all 644
imp 645 83
imp 646 112
imp 471 647
all 648
all 649
all 650
= 173 116
imp 652 83
all 653
imp 654 83
imp 269 108
imp 655 656
imp 471 657
all 658
all 659
all 660
+ 116 581
+ 17 584
= 662 663
imp 664 83
all 665
imp 666 83
imp 667 83
all 668
imp 669 83
= 593 663
imp 671 83
all 672
imp 673 83
imp 674 83
all 675
imp 676 83
imp 670 677
imp 601 678
all 679
all 680
all 681
all 682
+ 17 329
= 445 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
all 691
all 692
* 0 5
+ 116 694
+ 17 48
= 695 696
imp 697 83
all 698
imp 699 83
imp 700 83
all 701
imp 702 83
imp 703 108
imp 108 703
imp 705 83
imp 704 706
imp 707 83
all 708
all 709
= 131 0
= 5 116
imp 711 712
= 235 490
imp 714 83
all 715
imp 716 83
= 173 490
imp 718 83
all 719
imp 720 83
+ 584 17
= 722 131
imp 723 83
all 724
imp 725 83
imp 726 83
imp 721 727
imp 728 83
imp 717 729
imp 730 83
imp 713 731
imp 732 83
imp 711 347
+ 584 5
= 735 116
imp 736 83
all 737
imp 738 83
imp 739 83
imp 525 740
imp 741 83
imp 717 742
imp 743 83
imp 734 744
imp 745 83
v n6
* 747 5
+ 490 748
* 747 1
+ 131 750
= 749 751
imp 752 83
all 753
imp 754 83
imp 755 83
all 756
imp 757 83
imp 758 108
imp 108 758
imp 760 83
imp 759 761
imp 762 83
imp 746 763
imp 733 764
all 765
all 766
all 767
all 768
all 769
imp 284 712
+ 329 17
= 772 131
imp 773 83
all 774
imp 775 83
imp 776 83
imp 655 777
imp 778 83
imp 290 779
imp 780 83
imp 771 781
imp 782 83
imp 341 108
imp 783 784
all 785
all 786
all 787
all 788
= 353 0
imp 790 83
all 791
imp 792 83
imp 793 83
imp 352 794
imp 795 83
imp 317 796
imp 797 83
imp 313 798
imp 799 83
imp 800 195
all 801
all 802
= 70 116
imp 804 83
all 805
imp 806 83
imp 195 807
imp 807 195
imp 809 83
imp 808 810
imp 811 83
imp 364 812
all 813
all 814
all 815
+ 131 69
+ 116 70
= 817 818
imp 819 83
all 820
imp 821 83
imp 822 83
all 823
imp 824 83
imp 285 327
= 353 131
imp 827 83
all 828
imp 829 83
imp 830 83
imp 352 831
imp 832 83
imp 317 833
imp 834 83
imp 826 835
imp 836 83
imp 837 347
all 838
imp 190 839
imp 825 840
all 841
all 842
all 843
imp 397 195
all 845
imp 407 846
imp 846 407
imp 848 83
imp 847 849
imp 850 83
all 851
imp 407 83
imp 397 398
all 854
imp 853 855
imp 855 853
imp 857 83
imp 856 858
imp 859 83
all 860
* 373 5
+ 862 51
= 385 863
imp 864 83
all 865
all 866
imp 866 83
imp 868 83
all 869
= 863 403
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
+ 385 51
= 5 877
imp 878 83
all 879
imp 880 83
imp 853 881
imp 881 853
imp 883 83
imp 882 884
imp 885 83
all 886
* 0 0
+ 888 1
= 889 0
imp 890 83
all 891
imp 892 83
* 51 51
= 235 894
imp 895 83
all 896
imp 897 83
imp 898 83
imp 893 899
imp 900 83
imp 190 83
imp 902 208
all 903
all 904
* 5 5
s 906
+ 907 1
* 6 6
= 908 909
imp 910 83
all 911
imp 912 83
all 913
+ 906 1
= 915 906
imp 916 83
all 917
imp 918 83
imp 913 83
imp 919 920
imp 921 83
all 922
= 915 17
imp 924 83
all 925
imp 926 83
= 173 909
imp 928 83
all 929
imp 930 83
imp 931 83
imp 927 932
imp 933 83
= 915 247
imp 935 83
all 936
imp 937 83
s 247
+ 939 1
= 940 909
imp 941 83
all 942
imp 943 83
imp 944 83
imp 938 945
imp 946 83
imp 947 83
all 948
imp 949 83
imp 934 950
all 951
all 952
imp 934 83
all 954
imp 955 83
all 956
= 5 51
imp 958 83
+ 373 1
= 960 5
imp 961 83
all 962
imp 963 83
= 59 17
imp 965 83
all 966
imp 967 83
imp 398 83
imp 969 375
imp 968 970
all 971
imp 972 83
imp 964 973
imp 974 83
imp 975 83
imp 191 976
imp 959 977
imp 457 978
all 979
all 980
= 960 17
imp 982 83
all 983
imp 984 83
imp 190 976
imp 985 986
imp 457 987
all 988
all 989
= 489 116
imp 991 83
all 992
imp 993 83
s 150
+ 995 1
= 996 152
imp 997 83
all 998
imp 999 83
imp 112 1000
imp 317 1001
imp 994 1002
all 1003
all 1004
all 1005
all 1006
= 7 906
imp 1008 83
all 1009
imp 1010 83
imp 964 1011
all 1012
imp 934 352
imp 985 1014
all 1015
all 1016
all 1014
imp 964 1018
all 1019
imp 375 83
imp 1021 83
imp 969 1022
imp 1023 83
imp 1024 83
imp 968 1025
imp 1026 83
imp 1027 83
all 1028
imp 1029 83
imp 976 1030
imp 964 1031
all 1032
= 48 5
imp 1034 83
all 1035
imp 1036 83
imp 1037 195
all 1038
imp 285 83
imp 196 1040
imp 457 1041
all 1042
all 1043
imp 352 83
imp 964 1045
imp 1046 83
imp 1047 83
imp 968 1048
imp 1049 83
imp 1050 83
all 1051
imp 1052 83
imp 976 1053
imp 964 1054
all 1055
* 17 17
+ 1057 1
= 1058 116
imp 1059 83
all 1060
imp 1061 83
= 915 116
imp 1063 83
all 1064
imp 1065 83
= 511 909
imp 1067 83
all 1068
imp 1069 83
imp 1070 83
imp 1066 1071
imp 1072 83
imp 1073 112
imp 1062 1074
all 1075
all 1076
all 1077
all 1074
imp 968 83
imp 1079 1080
imp 964 1081
all 1082
imp 1083 83
imp 964 1084
imp 1085 83
imp 975 1086
imp 1086 975
imp 1088 83
imp 1087 1089
imp 1090 83
all 1091
= 59 116
imp 1093 83
all 1094
imp 1095 83
imp 1096 83
imp 208 1097
imp 964 1098
all 1099
imp 969 347
imp 1096 1101
all 1102
imp 1103 83
imp 985 1104
imp 1105 83
imp 1100 1106
imp 931 1107
imp 985 1108
all 1109
all 1110
= 960 373
imp 1112 83
all 1113
imp 1114 83
= 59 373
imp 1116 83
all 1117
imp 1118 83
= 1 373
imp 969 1120
imp 1119 1121
all 1122
imp 1123 83
imp 1115 1124
imp 1125 83
imp 411 83
imp 881 1127
all 1128
= 5 373
imp 1130 83
imp 457 1131
imp 881 1132
all 1133
all 1134
= 960 69
imp 1136 83
all 1137
imp 1138 83
= 59 295
imp 1140 83
all 1141
imp 1142 83
= 1 69
imp 969 1144
imp 1143 1145
all 1146
imp 1147 83
imp 1139 1148
imp 1149 83
imp 1150 83
imp 969 1151
imp 959 1152
all 1153
all 1154
s 373
s 1156
= 1157 1
imp 1158 83
+ 1157 1
= 1160 5
imp 1161 83
all 1162
imp 1163 83
s 1157
+ 1165 1
= 1166 5
imp 1167 83
all 1168
imp 1169 83
imp 1159 1170
imp 1164 1171
hyp
spec 214 1157 1173
spec 1172 1 1174
= 1156 1
imp 1176 83
+ 1156 1
= 1178 5
imp 1179 83
all 1180
imp 1181 83
imp 1177 1164
imp 1182 1183
spec 214 1156 1173
spec 1184 1 1185
= 373 1
imp 1187 83
imp 1188 1182
imp 964 1189
spec 214 373 1173
spec 1190 1 1191
mp 964 1173 1173
intro 1193
intro 1194
mp 974 1173 1195
intro 1196
dne 1197
mp 964 1192 1198
spec 1134 1 1173
spec 1133 1 1200
mp 881 1201 1173
spec 86 1 1173
mp 86 1202 1203
refl 373
law 1205
subst 1120 373 1 1173 1206
mp 1120 1204 1207
intro 1208
mp 1188 1199 1209
intro 1210
spec 886 1 1173
mp 882 1173 1173
intro 1213
intro 1214
mp 885 1212 1215
intro 1216
dne 1217
= 373 51
imp 1219 83
mp 972 1173 1173
intro 1221
intro 1222
mp 974 1173 1223
intro 1224
dne 1225
spec 971 373 1226
spec 416 1 1173
mp 412 1173 1173
intro 1229
intro 1230
mp 415 1228 1231
intro 1232
dne 1233
mp 407 1234 1173
mp 411 1227 1235
= 51 373
= 51 1
imp 1238 83
imp 964 1239
spec 193 51 1173
spec 1240 373 1241
mp 1115 1173 1173
intro 1243
intro 1244
mp 1125 1173 1245
intro 1246
dne 1247
mp 1115 1242 1248
subst 1120 373 51 1173 1206
mp 1237 1249 1250
intro 1251
mp 1220 1236 1252
subst 1120 373 1 1253 1206
mp 1120 1173 1254
intro 1255
mp 853 1218 1256
mp 881 1211 1257
mp 1182 1186 1258
= 1 1156
refl 1156
law 1261
subst 1260 1156 1 1173 1262
mp 1260 1173 1263
intro 1264
mp 1177 1259 1265
mp 1164 1175 1266
= 960 1157
imp 1268 83
all 1269
imp 1270 83
= 59 1157
imp 1272 83
all 1273
imp 1274 83
= 1 1157
imp 969 1276
imp 1275 1277
all 1278
imp 1279 83
imp 1271 1280
imp 1281 83
* 373 373
= 1283 1
+ 51 51
+ 51 1285
+ 51 1286
+ 1286 51
= 1288 1
+ 1285 51
+ 51 1290
= 1291 235
+ 1285 1
+ 51 235
= 1293 1294
+ 51 5
+ 1296 1
+ 51 8
= 1297 1298
all 1299
spec 23 51 1173
spec 1300 51 1301
spec 1295 51 1302
refl 1291
law 1304
subst 1292 1290 1286 1303 1305
+ 1286 1
+ 51 1293
= 1307 1308
spec 1300 1285 1301
spec 1309 51 1310
subst 1289 1291 1287 1306 1311
s 1286
= 1 1288
+ 1286 0
s 1315
= 1316 197
add0 1286
law 1318
refl 1316
law 1320
subst 1317 1315 1286 1319 1321
addS 1286 0
law 1323
subst 1289 1316 1313 1322 1324
refl 1288
law 1326
subst 1314 1288 1313 1325 1327
= 1157 197
s 1285
= 1 1290
= 1290 1
+ 1285 0
s 1333
= 1334 197
add0 1285
law 1336
refl 1334
law 1338
subst 1335 1333 1285 1337 1339
addS 1285 0
law 1341
subst 1332 1334 1330 1340 1342
refl 1290
law 1344
subst 1331 1290 1330 1343 1345
= 1156 197
= 1 1285
= 1285 1
+ 51 0
s 1350
= 1351 197
add0 51
law 1353
refl 1351
law 1355
subst 1352 1350 51 1354 1356
addS 51 0
law 1358
subst 1349 1351 373 1357 1359
refl 1285
law 1361
subst 1348 1285 373 1360 1362
subst 1347 373 1285 1363 1262
subst 1176 1330 1290 1346 1364
subst 1176 1290 1286 1303 1365
refl 1157
law 1367
subst 1329 1156 1286 1366 1368
subst 1158 1313 1288 1328 1369
subst 1158 1288 1287 1312 1370
subst 1276 1157 1287 1371 1368
* 1285 1285
= 1373 1
+ 1285 1285
spec 1295 1285 1302
* 51 1285
+ 1377 1377
= 1378 1
+ 1285 1377
= 1380 1293
= 1377 1
+ 894 894
= 1383 1
+ 51 894
= 1385 235
spec 56 51 1173
refl 1385
law 1388
subst 1386 894 51 1387 1389
+ 1 894
= 1383 1391
refl 1383
law 1393
subst 1392 894 51 1387 1394
subst 1384 1385 1285 1390 1395
* 51 235
+ 894 55
= 1397 1398
* 51 8
* 51 5
+ 1401 55
= 1400 1402
all 1403
spec 74 51 1173
spec 1404 51 1405
spec 1399 51 1406
subst 1382 1383 1285 1396 1407
refl 1380
law 1409
subst 1381 1377 1285 1408 1410
+ 1 1377
= 1378 1412
refl 1378
law 1414
subst 1413 1377 1285 1408 1415
subst 1379 1380 1375 1411 1416
* 1285 1
+ 55 55
= 1418 1419
* 1296 1
+ 55 59
= 1421 1422
all 1423
spec 80 51 1173
spec 1424 51 1425
spec 1420 1285 1426
subst 1374 1378 1375 1417 1427
subst 1374 1375 1287 1376 1428
* 1285 373
= 1430 1418
refl 1430
law 1432
subst 1431 373 1285 1363 1433
* 1 373
= 1283 1435
refl 1283
law 1437
subst 1436 373 1285 1363 1438
subst 1284 1430 1373 1434 1439
subst 1284 1373 1287 1429 1440
subst 1284 1287 1157 1372 1441
= 960 862
imp 1443 83
all 1444
imp 1445 83
* 373 17
= 59 1447
imp 1448 83
all 1449
imp 1450 83
= 1 862
imp 969 1452
imp 1451 1453
all 1454
imp 1455 83
imp 1446 1456
imp 1457 83
imp 1458 83
imp 969 1459
imp 1220 1460
spec 1154 373 1173
spec 1461 373 1462
mp 1220 1463 1252
mp 1220 1464 1252
subst 976 1283 1157 1442 1465
subst 1276 1157 1 1173 1368
subst 975 1 1157 1467 1173
mp 1282 1466 1468
intro 1469
mp 1159 1267 1470
intro 1471
intro 1472
intro 1473
gen 1474
intro 1475
= 17 197
imp 1477 83
all 1478
spec 202 5 1173
= 70 69
imp 1481 83
all 1482
imp 1483 83
imp 284 83
imp 196 1485
imp 434 1486
spec 1043 5 1173
spec 1487 59 1488
= 59 59
spec 1482 1 1173
refl 59
law 1492
mp 1490 1491 1493
intro 1494
mp 1484 1489 1495
= 0 59
= 235 69
imp 1498 83
all 1499
imp 1500 83
= 0 1
imp 1502 83
imp 239 1503
spec 193 0 1173
spec 1504 59 1505
imp 964 239
imp 380 1507
imp 112 239
imp 317 1509
all 1510
spec 129 51 1173
spec 1511 373 1512
spec 1508 59 1513
spec 106 51 1173
mp 380 1514 1515
mp 1139 1173 1173
intro 1517
intro 1518
mp 1149 1173 1519
intro 1520
dne 1521
mp 1139 1516 1522
mp 1501 1506 1523
subst 1144 59 0 1173 1493
mp 1497 1524 1525
intro 1526
mp 89 1496 1527
mp 1040 1480 1528
* 51 197
= 225 1530
= 224 1530
= 17 51
imp 1532 1533
* 116 197
= 1535 225
imp 1536 531
all 1537
spec 233 5 1173
spec 1538 51 1539
spec 1534 1 1540
= 70 55
* 17 116
= 1543 1
* 51 17
= 295 1
* 51 116
= 1 1547
spec 56 17 1173
refl 1545
law 1550
subst 1548 1545 17 1549 1551
imp 1533 83
= 329 295
imp 1554 83
all 1555
imp 1556 83
= 59 516
imp 1558 83
all 1559
imp 1560 83
= 1 295
imp 969 1562
imp 1561 1563
= 960 295
imp 1565 83
all 1566
imp 1567 83
all 1564
imp 1569 83
imp 1568 1570
mp 1569 1173 1173
intro 1572
intro 1573
mp 1571 1173 1574
intro 1575
dne 1576
spec 1564 17 1577
= 69 69
spec 1555 5 1173
refl 69
law 1581
mp 1579 1580 1582
intro 1583
mp 1557 1578 1584
mp 1553 1585 1173
refl 17
law 1587
subst 327 17 69 1586 1588
subst 1546 17 1545 1552 1589
* 5 17
* 1 116
= 329 1592
spec 66 17 1173
spec 1593 5 1594
subst 1562 69 1591 1595 1582
subst 1544 69 1545 1590 1596
subst 1542 17 197 1173 1597
mp 1531 1541 1598
mp 958 1173 1599
intro 1600
gen 1601
mp 1479 1529 1602
intro 1603
dne 1604
mp 398 1173 1605
intro 1606
intro 1607
intro 1608
gen 1609
gen 1610
mp 1155 1476 1611
intro 1612
spec 1128 1 1173
mp 881 1614 1173
subst 968 5 373 1173 1173
mp 411 1615 1616
intro 1617
intro 1618
intro 1619
gen 1620
gen 1621
mp 1135 1613 1622
intro 1623
mp 883 1173 1173
intro 1625
intro 1626
mp 885 1212 1627
intro 1628
dne 1629
mp 881 1630 1173
mp 413 1173 1173
intro 1632
intro 1633
mp 415 1228 1634
intro 1635
dne 1636
mp 411 1637 1173
mp 407 1631 1638
intro 1639
intro 1640
gen 1641
mp 1129 1624 1642
intro 1643
= 8 51
imp 1645 83
all 1646
imp 1647 83
imp 1119 83
imp 1648 1649
imp 964 1650
all 1651
= 1178 1283
imp 1653 83
all 1654
imp 1655 83
= 1178 909
imp 1657 83
all 1658
imp 1659 83
imp 208 1649
imp 964 1661
all 1662
imp 1663 1126
imp 1660 1664
imp 1115 1665
spec 1110 373 1173
spec 1666 51 1667
+ 373 0
= 1669 373
spec 1113 0 1173
= 1669 1
subst 1120 373 1285 1363 1206
+ 1 0
= 1669 1674
refl 1669
law 1676
subst 1675 373 1285 1363 1677
subst 1672 1333 1285 1337 1678
subst 1672 1285 373 1673 1679
mp 1670 1671 1680
intro 1681
mp 1115 1668 1682
+ 1156 51
= 1684 1283
spec 1654 51 1173
= 1684 1
= 1 1283
subst 1688 1283 1287 1441 1438
+ 1 51
= 1684 1690
refl 1684
law 1692
subst 1691 1156 1286 1366 1693
subst 1687 1288 1287 1312 1694
subst 1687 1287 1283 1689 1695
mp 1685 1686 1696
intro 1697
mp 1656 1683 1698
= 960 51
imp 1700 83
all 1701
imp 1702 83
spec 185 51 1173
imp 112 964
imp 985 1705
all 1706
spec 129 373 1173
spec 1707 1 1708
spec 1706 51 1709
mp 964 1710 1173
mp 1648 1711 1173
mp 1703 1704 1712
intro 1713
intro 1714
intro 1715
gen 1716
mp 1652 1699 1717
mp 1126 1644 1718
intro 1719
= 915 131
imp 1721 83
all 1722
imp 1723 83
= 489 909
imp 1725 83
all 1726
imp 1727 83
imp 1728 83
imp 1724 1729
imp 1730 83
imp 1731 112
all 1732
imp 1733 1097
imp 964 1734
all 1735
imp 1736 83
imp 985 1737
imp 1738 83
imp 1106 1739
imp 1739 1106
imp 1741 83
imp 1740 1742
spec 1091 5 1173
mp 1741 1173 1173
intro 1745
intro 1746
mp 1743 1744 1747
intro 1748
dne 1749
mp 985 1173 1173
= 8 116
imp 1752 83
all 1753
imp 1754 83
= 59 131
imp 1756 83
all 1757
imp 1758 83
imp 1759 83
imp 1755 1760
imp 964 1761
spec 1762 1 1173
mp 964 1763 1173
= 511 5
imp 1765 83
all 1766
imp 1767 83
imp 1768 83
imp 1769 1755
spec 904 5 1173
spec 1770 1 1771
imp 1731 83
all 1773
spec 956 17 1173
= 489 131
imp 1776 83
all 1777
imp 1778 83
spec 185 116 1173
* 247 247
+ 1781 1
= 1782 131
imp 1783 83
all 1784
imp 1785 83
= 489 1781
imp 1787 83
all 1788
imp 1789 83
+ 491 1
* 488 488
= 1791 1792
imp 1793 83
all 1794
imp 1795 83
+ 1792 1
= 1797 5
imp 1798 83
all 1799
imp 1800 83
= 1791 5
imp 1802 83
all 1803
imp 1804 83
imp 1801 1805
imp 1796 1806
s 747
+ 1808 1
= 1809 17
imp 1810 83
all 1811
imp 1812 83
= 1809 5
imp 1814 83
all 1815
imp 1816 83
imp 112 1817
imp 1813 1818
all 1819
* 172 172
spec 129 247 1173
spec 1820 1821 1822
spec 1807 116 1823
mp 1790 1824 1173
= 1782 906
imp 1826 83
all 1827
imp 1828 83
= 1797 1057
imp 1830 83
all 1831
imp 1832 83
= 1058 5
imp 1834 83
all 1835
imp 1836 83
imp 1837 1801
imp 1833 1838
* 491 491
+ 1840 1
= 1841 17
imp 1842 83
all 1843
imp 1844 83
= 1841 5
imp 1846 83
all 1847
imp 1848 83
imp 112 1849
imp 1845 1850
all 1851
* 1 1
spec 129 1821 1173
spec 1852 1853 1854
spec 1839 116 1855
= 489 17
imp 1857 83
all 1858
imp 1859 83
= 489 5
imp 1861 83
all 1862
imp 1863 83
= 1797 69
imp 1865 83
all 1866
imp 1867 83
imp 1864 1868
imp 1860 1869
= 1791 116
imp 1871 83
all 1872
imp 1873 83
* 491 17
+ 1875 1
= 1876 152
imp 1877 83
all 1878
imp 1879 83
imp 112 1880
imp 1874 1881
all 1882
= 1809 116
imp 1884 83
all 1885
imp 1886 83
* 1808 17
+ 1888 1
= 1889 152
imp 1890 83
all 1891
imp 1892 83
imp 112 1893
imp 1887 1894
all 1895
all 1896
spec 161 172 1173
spec 1897 1 1898
spec 1883 172 1899
spec 1870 1 1900
= 511 17
imp 1902 83
all 1903
imp 1904 83
imp 125 1864
imp 994 1906
= 1791 17
imp 1908 83
all 1909
imp 1910 83
imp 112 1805
imp 1911 1912
all 1913
spec 129 172 1173
spec 1914 5 1915
spec 1907 1 1916
mp 1905 1917 1173
= 915 490
imp 1919 83
all 1920
imp 1921 83
= 1791 909
imp 1923 83
all 1924
imp 1925 83
imp 1926 83
imp 1922 1927
imp 1928 83
imp 1929 125
spec 1930 1 1173
mp 1731 1931 1173
mp 112 1918 1932
mp 1768 1901 1933
mp 1768 1934 1933
mp 1829 1856 1935
mp 1724 1173 1173
intro 1937
intro 1938
mp 1730 1173 1939
intro 1940
dne 1941
mp 1724 1936 1942
mp 1786 1825 1943
mp 1779 1780 1944
mp 83 1173 1945
intro 1946
gen 1947
mp 1774 1775 1948
intro 1949
dne 1950
intro 1951
mp 902 1772 1952
mp 208 1764 1953
mp 1096 1954 1173
intro 1955
intro 1956
intro 1957
gen 1958
mp 1736 1751 1959
intro 1960
mp 1739 1750 1961
intro 1962
intro 1963
intro 1964
gen 1965
gen 1966
mp 1111 1720 1967
intro 1968
mp 964 1173 1198
imp 1073 83
all 1971
spec 956 5 1173
= 960 116
imp 1974 83
all 1975
imp 1976 83
imp 969 327
imp 1759 1978
all 1979
imp 1980 83
imp 1977 1981
imp 1982 83
imp 1768 976
imp 1977 1984
imp 434 1985
spec 989 5 1173
spec 1986 17 1987
mp 807 1988 1173
mp 985 1989 1173
= 511 172
imp 1991 83
all 1992
imp 1993 83
imp 190 1768
imp 1994 1995
imp 112 1864
imp 1860 1997
all 1998
spec 129 6 1173
spec 1999 197 2000
spec 1996 17 2001
= 511 6
imp 2003 83
all 2004
imp 2005 83
imp 125 2006
spec 179 5 1173
spec 2007 1 2008
imp 1731 125
spec 2010 1 1173
mp 1073 2011 1173
mp 112 2009 2012
mp 177 2002 2013
imp 1731 294
spec 1019 17 1173
mp 1977 1173 1173
intro 2017
intro 2018
mp 1982 1173 2019
intro 2020
dne 2021
mp 1977 2016 2022
spec 2015 1 2023
mp 1073 2024 1173
mp 269 2014 2025
mp 655 1990 2026
mp 1983 2027 1173
mp 83 1173 2028
intro 2029
gen 2030
mp 1972 1973 2031
intro 2032
dne 2033
intro 2034
intro 2035
intro 2036
gen 2037
mp 1083 1970 2038
intro 2039
intro 2040
mp 1087 1173 2041
spec 1055 1 1173
mp 964 2043 1173
mp 976 2044 1173
imp 1929 112
all 2046
imp 2047 1760
imp 964 2048
spec 2049 1 1173
imp 1239 964
imp 239 2051
spec 214 51 1173
spec 2052 1 2053
imp 1503 239
imp 101 2055
spec 214 0 1173
spec 2056 1 2057
spec 101 1 1173
mp 101 2058 2059
spec 1043 1 1173
spec 1042 17 2061
= 64 17
spec 1094 5 1173
= 1591 1
* 1 17
= 70 2066
spec 66 5 1173
spec 2067 1 2068
subst 1144 59 64 2069 1493
subst 2065 59 17 1173 2070
mp 2063 2064 2071
intro 2072
mp 1096 2062 2073
= 0 17
spec 1504 17 1505
spec 1508 17 1513
mp 380 2077 1515
mp 1977 2078 1173
mp 290 2076 2079
subst 327 17 0 1173 1588
mp 2075 2080 2081
intro 2082
mp 1485 2074 2083
refl 0
law 2085
subst 195 0 1 1173 2086
mp 195 2084 2087
intro 2088
mp 1503 2060 2089
mp 239 2054 2090
= 5 17
imp 1768 533
spec 193 5 1173
spec 2093 17 2094
mp 655 2095 1173
= 70 17
refl 1
law 2098
subst 375 1 51 1173 2099
spec 53 5 1173
subst 2097 51 1 2100 2101
subst 1144 59 5 2102 1493
subst 532 59 17 1173 2103
mp 2092 2096 2104
intro 2105
refl 51
law 2107
subst 398 51 1 1173 2108
mp 398 2106 2109
intro 2110
mp 1239 2091 2111
mp 964 2050 2112
= 1058 131
imp 2114 83
all 2115
imp 2116 83
* 116 116
+ 2118 1
= 2119 490
imp 2120 83
all 2121
imp 2122 83
imp 2123 1930
= 1058 747
imp 2125 83
all 2126
imp 2127 83
= 915 747
imp 2129 83
all 2130
imp 2131 83
= 1809 909
imp 2133 83
all 2134
imp 2135 83
imp 2136 83
imp 2132 2137
imp 2138 83
imp 2139 112
imp 2128 2140
all 2141
spec 1077 116 1173
spec 2142 5 2143
spec 2124 1 2144
all 298
imp 2146 83
= 1058 295
imp 2148 83
all 2149
imp 2150 83
= 2119 516
imp 2152 83
all 2153
imp 2154 83
+ 516 1
= 2156 5
imp 2157 83
all 2158
imp 2159 83
= 2119 5
imp 2161 83
all 2162
imp 2163 83
imp 2160 2164
imp 2155 2165
* 131 131
+ 2167 1
= 2168 17
imp 2169 83
all 2170
imp 2171 83
= 2168 5
imp 2173 83
all 2174
imp 2175 83
imp 112 2176
imp 2172 2177
all 2178
spec 129 906 1173
spec 2179 69 2180
spec 2166 116 2181
= 25 17
imp 2183 83
all 2184
imp 2185 83
= 25 116
imp 2187 83
all 2188
imp 2189 83
= 117 131
imp 2191 83
all 2192
imp 2193 83
= 2119 461
imp 2195 83
all 2196
imp 2197 83
imp 125 2198
imp 2194 2199
= 132 490
imp 2201 83
all 2202
imp 2203 83
= 151 581
imp 2205 83
all 2206
imp 2207 83
imp 112 2208
imp 2204 2209
all 2210
+ 490 1
= 2212 116
imp 2213 83
all 2214
imp 2215 83
* 490 17
+ 2217 1
= 2218 152
imp 2219 83
all 2220
imp 2221 83
imp 112 2222
imp 2216 2223
all 2224
all 2225
spec 161 5 1173
spec 2226 17 2227
spec 2211 5 2228
spec 2200 5 2229
imp 121 83
= 132 5
imp 2232 83
all 2233
imp 2234 83
imp 2235 83
= 8 131
imp 2237 83
all 2238
imp 2239 83
imp 2236 2240
spec 210 17 1173
spec 2241 5 2242
mp 2231 2243 1173
mp 2190 2230 2244
spec 96 5 1173
mp 2186 2245 2246
mp 2151 2182 2247
= 69 116
imp 1546 2160
spec 114 69 1173
spec 2250 116 2251
mp 2249 2252 1173
mp 2147 2248 2253
mp 2117 2145 2254
mp 1731 2255 1173
intro 2256
gen 2257
mp 1733 2113 2258
mp 1096 2259 2073
mp 83 1173 2260
intro 2261
all 2010
spec 2049 5 1173
mp 985 2264 1173
= 2119 131
imp 2266 83
all 2267
imp 2268 83
= 2168 490
imp 2270 83
all 2271
imp 2272 83
imp 1929 2235
imp 2273 2274
spec 2142 17 2143
spec 2275 1 2276
= 2119 295
imp 2278 83
all 2279
imp 2280 83
= 2168 516
imp 2282 83
all 2283
imp 2284 83
imp 2160 2176
imp 2285 2286
* 490 490
+ 2288 1
= 2289 17
imp 2290 83
all 2291
imp 2292 83
= 2289 5
imp 2294 83
all 2295
imp 2296 83
imp 112 2297
imp 2293 2298
all 2299
spec 129 1057 1173
spec 2300 69 2301
spec 2287 116 2302
= 117 116
imp 2304 83
all 2305
imp 2306 83
= 132 131
imp 2308 83
all 2309
imp 2310 83
= 2168 461
imp 2312 83
all 2313
imp 2314 83
imp 2235 2315
imp 2311 2316
= 2212 490
imp 2318 83
all 2319
imp 2320 83
= 2218 581
imp 2322 83
all 2323
imp 2324 83
imp 112 2325
imp 2321 2326
all 2327
+ 747 1
= 2329 116
imp 2330 83
all 2331
imp 2332 83
* 747 17
+ 2334 1
= 2335 152
imp 2336 83
all 2337
imp 2338 83
imp 112 2339
imp 2333 2340
all 2341
all 2342
spec 161 17 1173
spec 2343 17 2344
spec 2328 17 2345
spec 2317 5 2346
spec 96 17 1173
mp 2307 2347 2348
mp 121 2349 1173
mp 2281 2303 2350
mp 2147 2351 2253
mp 2269 2277 2352
mp 1731 2353 1173
intro 2354
gen 2355
mp 2263 2265 2356
mp 807 2357 1173
mp 83 1173 2358
intro 2359
mp 204 2262 2360
intro 2361
dne 2362
mp 83 1173 2363
intro 2364
gen 2365
mp 967 1173 2366
intro 2367
dne 2368
intro 2369
mp 352 1173 1173
intro 2371
intro 2372
mp 1046 1173 2373
intro 2374
dne 2375
mp 352 2370 2376
intro 2377
mp 1046 1173 1195
intro 2379
dne 2380
mp 964 2378 2381
intro 2382
mp 1047 1173 1173
intro 2384
intro 2385
mp 1049 1173 2386
intro 2387
dne 2388
mp 1047 2383 2389
intro 2390
mp 968 1173 1173
intro 2392
intro 2393
mp 1049 1173 2394
intro 2395
dne 2396
mp 968 2391 2397
intro 2398
mp 1050 2399 1173
mp 83 1173 2400
intro 2401
gen 2402
mp 1052 2045 2403
intro 2404
dne 2405
intro 2406
dne 2407
intro 2408
mp 1083 1173 1173
intro 2410
intro 2411
mp 1085 1173 2412
intro 2413
dne 2414
mp 1083 2409 2415
intro 2416
mp 1085 1173 1195
intro 2418
dne 2419
mp 964 2417 2420
intro 2421
mp 1086 2422 1173
intro 2423
mp 1088 2042 2424
intro 2425
gen 2426
mp 1092 1969 2427
intro 2428
spec 904 1 1173
spec 903 5 2430
= 511 116
imp 2432 83
all 2433
imp 2434 83
spec 185 17 1173
+ 909 1
= 2437 116
imp 2438 83
all 2439
imp 2440 83
= 489 1821
imp 2442 83
all 2443
imp 2444 83
+ 1821 1
= 2446 5
imp 2447 83
all 2448
imp 2449 83
imp 2450 1864
imp 2445 2451
* 197 197
spec 1914 2453 1915
spec 2452 17 2454
mp 1070 1173 1173
intro 2456
intro 2457
mp 1072 1173 2458
intro 2459
dne 2460
mp 1070 2455 2461
= 2437 1057
imp 2463 83
all 2464
imp 2465 83
= 2446 2118
imp 2467 83
all 2468
imp 2469 83
imp 2164 2450
imp 2470 2471
= 1782 17
imp 2473 83
all 2474
imp 2475 83
= 1782 5
imp 2477 83
all 2478
imp 2479 83
imp 112 2480
imp 2476 2481
all 2482
spec 129 2453 1173
spec 2483 906 2484
spec 2472 17 2485
= 2446 152
imp 2487 83
all 2488
imp 2489 83
imp 190 2490
imp 655 2491
= 511 131
imp 2493 83
all 2494
imp 2495 83
* 247 17
+ 2497 1
= 2498 461
imp 2499 83
all 2500
imp 2501 83
imp 112 2502
imp 2496 2503
all 2504
* 488 17
+ 2506 1
= 2507 152
imp 2508 83
all 2509
imp 2510 83
imp 112 2511
imp 994 2512
all 2513
all 2514
spec 161 197 1173
spec 2515 5 2516
spec 2505 197 2517
spec 2492 5 2518
mp 352 2519 1173
mp 352 2520 1173
mp 2466 2486 2521
mp 1062 2522 1173
mp 2441 2462 2523
mp 2435 2436 2524
intro 2525
mp 1045 2431 2526
intro 2527
intro 2528
gen 2529
gen 2530
gen 2531
mp 1078 2429 2532
intro 2533
spec 1032 1 1173
mp 964 2535 1173
mp 976 2536 1173
imp 269 83
imp 964 2538
imp 2539 83
imp 2540 83
imp 1096 2541
imp 2542 83
imp 2543 83
all 2544
imp 2545 83
spec 2544 1 1173
spec 1042 5 2061
mp 968 2548 1173
= 0 5
spec 1504 5 1505
spec 1508 5 1513
mp 380 2552 1515
mp 985 2553 1173
mp 317 2551 2554
refl 5
law 2556
subst 347 5 0 1173 2557
mp 2550 2555 2558
intro 2559
mp 1040 2549 2560
mp 195 2561 2087
intro 2562
mp 1503 2060 2563
mp 239 2054 2564
mp 398 1173 2109
intro 2566
mp 1239 2565 2567
mp 964 1173 2568
spec 214 1 1173
spec 213 5 2570
spec 578 1 1173
spec 577 5 2572
mp 968 2573 1173
mp 1040 2574 2560
mp 208 2571 2575
mp 1021 2576 1173
mp 352 2569 2577
intro 2578
mp 1047 2392 2579
intro 2580
mp 1050 2547 2581
intro 2582
intro 2583
mp 1021 1173 1173
intro 2585
intro 2586
mp 1023 1173 2587
intro 2588
dne 2589
mp 1021 2584 2590
intro 2591
mp 969 1173 1173
intro 2593
intro 2594
mp 1023 1173 2595
intro 2596
dne 2597
mp 969 2592 2598
intro 2599
mp 1024 1173 1173
intro 2601
intro 2602
mp 1026 1173 2603
intro 2604
dne 2605
mp 1024 2600 2606
intro 2607
mp 1026 1173 2394
intro 2609
dne 2610
mp 968 2608 2611
intro 2612
mp 1027 2613 1173
mp 2546 1173 2614
intro 2615
gen 2616
mp 1029 2537 2617
intro 2618
dne 2619
intro 2620
intro 2621
gen 2622
mp 1056 2534 2623
intro 2624
spec 1038 1 1173
subst 968 5 0 1173 1173
mp 1037 2626 2627
mp 195 1173 2628
intro 2629
intro 2630
intro 2631
gen 2632
gen 2633
mp 1044 2625 2634
intro 2635
spec 49 1 1173
= 1 694
refl 48
law 2639
subst 2638 48 5 1173 2640
subst 532 48 0 2637 2641
mp 285 1173 2642
intro 2643
gen 2644
mp 1036 1173 2645
intro 2646
dne 2647
intro 2648
gen 2649
mp 1039 2636 2650
intro 2651
imp 347 83
imp 2653 83
imp 969 2654
imp 2655 83
imp 2656 83
imp 1096 2657
imp 2658 83
imp 2659 83
all 2660
imp 2661 83
spec 2660 1 1173
mp 1021 2593 1173
intro 2664
mp 1024 2392 2665
intro 2666
mp 1027 2663 2667
intro 2668
mp 2662 1173 2669
intro 2670
dne 2671
intro 2672
intro 2673
gen 2674
mp 972 1193 2675
intro 2676
mp 975 1173 2677
intro 2678
dne 2679
intro 2680
intro 2681
gen 2682
mp 1033 2652 2683
intro 2684
imp 1073 269
imp 1977 2686
spec 1016 5 1173
spec 2687 1 2688
mp 985 2689 1173
mp 934 2690 1173
intro 2691
gen 2692
intro 2693
gen 2694
mp 1020 2685 2695
intro 2696
imp 125 83
imp 2698 269
spec 486 5 1173
spec 2699 1 2700
= 173 17
imp 2702 83
all 2703
imp 2704 83
spec 185 5 1173
= 1058 17
imp 2707 83
all 2708
imp 2709 83
= 173 1057
imp 2711 83
all 2712
imp 2713 83
= 511 2118
imp 2715 83
all 2716
imp 2717 83
imp 2164 1768
imp 2718 2719
spec 1999 906 2000
spec 2720 5 2721
spec 1012 5 1173
mp 985 2723 1173
mp 2714 2722 2724
= 1058 906
imp 2726 83
all 2727
imp 2728 83
= 2119 1057
imp 2730 83
all 2731
imp 2732 83
imp 1837 2164
imp 2733 2734
spec 2179 1853 2180
spec 2735 5 2736
= 2119 69
imp 2738 83
all 2739
imp 2740 83
imp 125 2741
imp 121 2742
spec 2226 1 2227
spec 159 5 2744
spec 2743 1 2745
mp 112 2746 1173
mp 112 2747 1173
mp 2729 2737 2748
mp 927 1173 1173
intro 2750
intro 2751
mp 933 1173 2752
intro 2753
dne 2754
mp 927 2749 2755
mp 2710 2725 2756
mp 2705 2706 2757
intro 2758
mp 204 2701 2759
intro 2760
intro 2761
gen 2762
gen 2763
mp 1017 2697 2764
intro 2765
s 1401
+ 2767 1
= 2768 906
imp 2769 83
all 2770
imp 2771 83
= 7 2767
imp 2773 83
all 2774
imp 2775 83
s 1545
= 173 2777
imp 2778 83
all 2779
imp 2780 83
+ 2777 1
= 2782 5
imp 2783 83
all 2784
imp 2785 83
imp 2786 190
imp 2781 2787
imp 112 1768
imp 1905 2789
all 2790
s 55
spec 129 197 1173
spec 2791 2792 2793
spec 2788 1853 2794
= 197 2792
= 6 1
imp 2797 190
spec 114 197 1173
spec 2798 2792 2799
= 1 2767
= 2767 1
spec 15 1 1173
spec 14 51 2803
+ 5 51
= 1 2805
= 2805 1
s 1674
+ 5 0
s 2809
= 2810 197
add0 1
law 2812
refl 2808
law 2814
subst 2811 1674 1 2813 2815
addS 1 0
law 2817
subst 2807 2808 197 2816 2818
refl 1690
law 2820
subst 2806 1690 197 2819 2821
= 2767 197
spec 56 1 1173
refl 2792
law 2825
subst 2823 55 1 2824 2826
subst 2802 197 1690 2822 2827
subst 2802 1690 235 2804 2828
subst 2801 2792 235 2829 2826
subst 2797 1690 235 2804 2822
subst 2797 235 2792 2830 2831
mp 2796 2800 2832
mp 2776 2795 2833
= 2782 1057
imp 2835 83
all 2836
imp 2837 83
imp 1837 2786
imp 2838 2839
s 1547
+ 2841 1
= 2842 17
imp 2843 83
all 2844
imp 2845 83
= 2842 5
imp 2847 83
all 2848
imp 2849 83
imp 112 2850
imp 2846 2851
all 2852
spec 129 2792 1173
spec 2853 1853 2854
spec 2840 1853 2855
= 2782 69
imp 2857 83
all 2858
imp 2859 83
imp 112 2860
imp 317 2861
imp 985 2862
= 2782 152
imp 2864 83
all 2865
imp 2866 83
imp 112 2867
imp 317 2868
imp 1977 2869
all 2870
all 2871
spec 1006 51 1173
spec 2872 1 2873
spec 2871 1 2874
spec 2863 1 2875
mp 964 2876 1173
spec 1508 1 1513
mp 380 2878 1515
mp 964 2879 1173
mp 239 2877 2880
spec 96 1 1173
mp 96 2881 2882
mp 2772 2856 2883
= 1853 1853
= 906 1
imp 2886 1837
spec 114 1853 1173
spec 2887 1853 2888
refl 1853
law 2890
mp 2885 2889 2891
mp 919 2884 2892
mp 2772 2834 2893
intro 2894
gen 2895
mp 1013 2766 2896
intro 2897
= 996 2506
imp 2899 83
all 2900
imp 2901 83
* 490 116
s 2903
+ 2904 1
* 491 116
= 2905 2906
imp 2907 83
all 2908
imp 2909 83
+ 2906 1
= 2911 5
imp 2912 83
all 2913
imp 2914 83
= 2905 5
imp 2916 83
all 2917
imp 2918 83
imp 2915 2919
imp 2910 2920
* 747 131
s 2922
+ 2923 1
= 2924 17
imp 2925 83
all 2926
imp 2927 83
= 2924 5
imp 2929 83
all 2930
imp 2931 83
imp 112 2932
imp 2928 2933
all 2934
* 247 5
s 152
spec 129 2937 1173
spec 2935 2936 2938
spec 2921 70 2939
+ 150 51
+ 2941 1
= 2942 2506
imp 2943 83
all 2944
imp 2945 83
= 996 2941
imp 2947 83
all 2948
imp 2949 83
+ 2903 51
= 2905 2951
imp 2952 83
all 2953
imp 2954 83
+ 2951 1
= 2956 5
imp 2957 83
all 2958
imp 2959 83
imp 2960 2919
imp 2955 2961
+ 152 51
spec 2935 2963 2938
spec 2962 2936 2964
= 2937 2963
= 995 1
imp 2967 2919
spec 114 2937 1173
spec 2968 2963 2969
* 5 116
+ 51 2971
= 1 2941
= 2941 1
+ 2971 51
* 17 131
+ 2976 1
+ 1 2976
= 2977 2978
spec 15 2971 1173
spec 2979 51 2980
= 2941 1690
* 1 131
= 463 2983
spec 66 116 1173
spec 2984 5 2985
refl 2963
law 2987
subst 2982 152 2971 2986 2988
subst 2974 2975 2972 2981 2989
subst 2973 2963 2972 2990 2988
s 2971
+ 2976 51
= 1 2993
= 2993 1
+ 2971 0
s 2996
+ 2976 0
s 2998
= 2999 197
add0 2971
law 3001
refl 2997
law 3003
subst 3000 2996 2971 3002 3004
addS 2971 0
law 3006
subst 2995 2997 2992 3005 3007
refl 2975
law 3009
subst 2994 2975 2992 3008 3010
= 995 197
refl 2937
law 3013
subst 3012 152 2971 2986 3014
subst 2967 2992 2975 3011 3015
subst 2967 2975 2972 2981 3016
subst 2967 2972 2963 2991 3017
mp 2966 2970 3018
mp 2950 2965 3019
+ 150 17
+ 3021 1
= 3022 2506
imp 3023 83
all 3024
imp 3025 83
= 2942 3021
imp 3027 83
all 3028
imp 3029 83
+ 2903 116
= 2956 3031
imp 3032 83
all 3033
imp 3034 83
+ 3031 1
= 3036 5
imp 3037 83
all 3038
imp 3039 83
imp 3040 2960
imp 3035 3041
+ 2922 51
+ 3043 1
= 3044 17
imp 3045 83
all 3046
imp 3047 83
= 3044 5
imp 3049 83
all 3050
imp 3051 83
imp 112 3052
imp 3048 3053
all 3054
+ 152 5
spec 129 2963 1173
spec 3055 3056 3057
spec 3042 2936 3058
= 151 150
imp 3060 83
all 3061
imp 3062 83
+ 2903 1
= 3064 2903
imp 3065 83
all 3066
imp 3067 83
+ 2903 5
= 2956 3069
imp 3070 83
all 3071
imp 3072 83
imp 239 3073
imp 3068 3074
+ 2922 1
= 3076 2922
imp 3077 83
all 3078
imp 3079 83
+ 2922 17
+ 3081 1
+ 2922 5
= 3082 3083
imp 3084 83
all 3085
imp 3086 83
imp 112 3087
imp 3080 3088
all 3089
v n7
* 3091 490
+ 3092 1
= 3093 116
imp 3094 83
all 3095
imp 3096 83
+ 3092 17
+ 3098 1
= 3099 139
imp 3100 83
all 3101
imp 3102 83
imp 112 3103
imp 3097 3104
all 3105
all 3106
spec 148 152 1173
spec 3107 152 3108
spec 3090 51 3109
spec 3075 5 3110
spec 96 152 1173
mp 3063 3111 3112
mp 317 3113 1173
mp 3030 3059 3114
= 3056 2936
= 3021 1
imp 3117 3040
spec 114 3056 1173
spec 3118 2936 3119
+ 5 2971
= 1 2506
= 2506 1
+ 51 116
* 3124 5
+ 51 131
* 3126 17
= 3127 1
+ 1401 152
+ 1545 150
= 3130 1
+ 5 152
+ 17 150
= 3133 25
refl 3132
law 3135
subst 3134 152 2971 2986 3136
+ 1 150
= 3130 3138
spec 56 5 1173
refl 3129
law 3141
subst 3139 1401 5 3140 3142
subst 3131 3132 3121 3137 3143
* 3126 1
+ 55 463
= 3145 3146
spec 1424 116 1425
spec 3147 5 3148
subst 3128 3129 3121 3144 3149
= 2506 2066
= 488 1
+ 116 51
+ 1 131
= 132 3154
spec 15 116 1173
spec 3155 51 3156
+ 131 51
= 1 3158
= 3158 1
+ 116 0
s 3161
+ 131 0
s 3163
= 3164 197
add0 116
law 3166
refl 3162
law 3168
subst 3165 3161 116 3167 3169
addS 116 0
law 3171
subst 3160 3162 247 3170 3172
refl 3153
law 3174
subst 3159 3153 247 3173 3175
subst 3152 3153 3124 3157 3176
refl 2936
law 3178
subst 3151 247 3124 3177 3179
subst 3123 3125 3121 3150 3180
subst 3122 2936 3121 3181 3179
+ 2971 5
spec 2979 5 2980
= 3021 42
refl 3056
law 3186
subst 3185 152 2971 2986 3187
subst 3117 3183 3121 3184 3188
subst 3117 3121 2936 3182 3189
mp 3116 3120 3190
mp 3026 3115 3191
mp 2946 3020 3192
mp 2902 2940 3193
= 1791 131
imp 3195 83
all 3196
imp 3197 83
= 2911 461
imp 3199 83
all 3200
imp 3201 83
imp 125 3202
imp 3198 3203
= 1809 490
imp 3205 83
all 3206
imp 3207 83
= 1889 581
imp 3209 83
all 3210
imp 3211 83
imp 112 3212
imp 3208 3213
all 3214
s 3091
+ 3216 1
= 3217 116
imp 3218 83
all 3219
imp 3220 83
* 3216 17
+ 3222 1
= 3223 152
imp 3224 83
all 3225
imp 3226 83
imp 112 3227
imp 3221 3228
all 3229
all 3230
spec 161 247 1173
spec 3231 17 3232
spec 3215 5 3233
spec 3204 1 3234
mp 994 3235 1173
mp 112 3236 1173
mp 2511 3194 3237
intro 3238
intro 3239
intro 3240
gen 3241
gen 3242
gen 3243
gen 3244
mp 1007 2898 3245
intro 3246
imp 533 976
imp 1553 3248
imp 434 3249
spec 980 5 1173
spec 3250 1 3251
mp 457 3252 1173
= 51 5
spec 1240 5 1241
mp 985 3255 1173
subst 347 5 51 1173 2557
mp 3254 3256 3257
intro 3258
mp 959 3253 3259
spec 2093 1 2094
mp 190 3261 1173
mp 191 3260 3262
intro 3263
intro 3264
intro 3265
gen 3266
gen 3267
mp 990 3247 3268
intro 3269
spec 971 5 1226
mp 457 3271 1173
mp 959 3272 1173
mp 108 1173 3273
intro 3274
intro 3275
intro 3276
intro 3277
gen 3278
gen 3279
mp 981 3270 3280
intro 3281
= 915 172
imp 3283 83
all 3284
imp 3285 83
s 172
+ 3287 1
= 3288 909
imp 3289 83
all 3290
imp 3291 83
imp 3292 83
imp 3286 3293
imp 3294 83
imp 3295 83
all 3296
imp 3297 83
imp 956 3298
all 3299
= 915 0
imp 3301 83
all 3302
imp 3303 83
= 235 909
imp 3305 83
all 3306
imp 3307 83
imp 3308 83
imp 3304 3309
imp 3310 83
imp 3311 83
all 3312
imp 3313 83
ind 956
spec 3312 0 1173
mp 901 3316 1173
intro 3317
mp 3314 3315 3318
= 915 488
imp 3320 83
all 3321
imp 3322 83
s 488
+ 3324 1
= 3325 909
imp 3326 83
all 3327
imp 3328 83
imp 3329 83
imp 3323 3330
imp 3331 83
imp 3332 83
all 3333
imp 3334 83
imp 1073 3335
spec 952 5 1173
spec 3336 1 3337
mp 934 3338 1173
mp 950 1173 3339
intro 3340
gen 3341
mp 955 1173 3342
intro 3343
dne 3344
intro 3345
gen 3346
mp 3300 3319 3347
mp 957 3282 3348
intro 3349
= 2437 172
imp 3351 83
all 3352
imp 3353 83
s 6
* 3355 3355
= 3288 3356
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
imp 3354 3361
imp 3362 83
spec 948 197 1173
* 3287 3287
= 7 3365
imp 3366 83
all 3367
imp 3368 83
imp 3369 83
imp 2450 3370
imp 3371 83
= 8 1821
imp 3373 83
all 3374
imp 3375 83
= 909 1
imp 3376 3377
imp 2450 3378
spec 218 2453 1173
spec 3379 6 3380
= 940 5
imp 3382 83
all 3383
imp 3384 83
imp 3385 83
= 8 247
imp 3387 83
all 3388
imp 3389 83
imp 3386 3390
spec 904 6 1173
spec 3391 2453 3392
mp 3293 3393 1173
mp 3354 3381 3394
mp 931 1173 1173
intro 3396
intro 3397
mp 933 1173 3398
intro 3399
dne 3400
mp 931 3395 3401
spec 922 197 1173
subst 3372 2453 6 3402 3403
mp 3363 3364 3404
intro 3405
mp 950 1173 3406
intro 3407
spec 948 1 1173
= 25 172
imp 3410 83
all 3411
imp 3412 83
imp 125 1837
imp 1062 3414
= 2119 17
imp 3416 83
all 3417
imp 3418 83
imp 112 2164
imp 3419 3420
all 3421
spec 129 1853 1173
spec 3422 5 3423
spec 3415 6 3424
mp 927 3425 2755
spec 106 5 1173
mp 3413 3426 3427
mp 3286 1173 3428
mp 3292 3429 1173
intro 3430
mp 3295 3409 3431
intro 3432
mp 950 1173 3433
intro 3434
mp 3293 3408 3435
intro 3436
dne 3437
intro 3438
gen 3439
gen 3440
mp 953 3350 3441
intro 3442
spec 96 1853 1173
mp 919 1173 3444
spec 913 1 1173
mp 913 3445 3446
intro 3447
gen 3448
mp 923 3443 3449
intro 3450
s 1853
+ 3452 403
= 3453 2453
spec 911 403 1173
+ 5 5
+ 907 3456
= 3457 1
+ 1 1853
+ 1 3459
+ 51 3460
= 1 909
* 235 235
* 1296 1296
= 3464 1
+ 235 3459
spec 1300 1 1301
spec 1299 3459 3467
* 1 235
+ 1397 3469
* 51 1296
* 5 1296
+ 3471 3472
= 3473 1
+ 235 3469
+ 1296 3472
= 3476 1297
= 3472 1
+ 52 1853
* 5 51
+ 3480 906
+ 1 906
= 3481 3482
spec 53 1 1173
refl 3479
law 3485
subst 3483 52 1 3484 3486
* 5 235
+ 3480 59
= 3488 3489
spec 74 1 1173
spec 73 51 3491
spec 3490 1 3492
subst 3478 3479 3459 3487 3493
refl 3475
law 3495
subst 3477 3469 3459 3494 3496
+ 1 3472
= 3473 3498
= 3471 1
+ 894 1401
= 3501 1
+ 51 55
+ 51 1401
= 3504 235
refl 3503
law 3506
subst 3505 55 1 2824 3507
+ 1 1401
= 3501 3509
refl 1398
law 3511
subst 3510 894 51 1387 3512
subst 3502 3503 235 3508 3513
spec 1399 1 1406
subst 3500 1398 235 3514 3515
refl 3470
law 3517
subst 3499 1397 235 3516 3518
subst 3474 3475 3466 3497 3519
spec 1424 1 1425
spec 1423 235 3521
subst 3465 3470 3466 3520 3522
subst 3465 3466 3461 3468 3523
* 235 197
* 1296 6
= 3526 1421
refl 3525
law 3528
subst 3527 197 235 2831 3529
* 1 6
= 909 3531
refl 2453
law 3533
subst 3532 197 235 2831 3534
subst 3377 3525 3463 3530 3535
subst 3377 3463 3461 3524 3536
subst 3462 2453 3461 3537 3534
+ 51 1853
+ 3539 403
+ 51 906
+ 3541 3456
= 3542 1
+ 1853 403
+ 51 3544
+ 906 3456
+ 51 3546
= 3547 235
= 3546 1
+ 1853 1
+ 1 3550
+ 906 5
+ 5 3552
= 3553 8
= 915 3482
spec 15 1853 1173
spec 3555 1 3556
refl 3551
law 3558
subst 3554 3550 3459 3557 3559
+ 906 8
+ 5 915
= 3561 3562
+ 1057 8
+ 5 1058
= 3564 3565
all 3566
spec 34 1853 1173
spec 3567 1 3568
spec 3563 1 3569
subst 3549 3551 3460 3560 3570
refl 3545
law 3572
subst 3548 3544 3460 3571 3573
+ 3541 1
+ 51 915
= 3575 3576
spec 1300 1853 1301
spec 3577 403 3578
subst 3543 3545 3461 3574 3579
+ 1 3456
= 3457 3581
= 907 1
+ 1853 51
spec 3555 51 3556
+ 906 51
= 1 3586
= 3586 1
+ 1853 0
s 3589
+ 906 0
s 3591
= 3592 197
add0 1853
law 3594
refl 3590
law 3596
subst 3593 3589 1853 3595 3597
addS 1853 0
law 3599
subst 3588 3590 3452 3598 3600
refl 3584
law 3602
subst 3587 3584 3452 3601 3603
subst 3583 3584 3539 3585 3604
refl 3453
law 3606
subst 3582 3452 3539 3605 3607
subst 3458 3540 3461 3580 3608
subst 3458 3461 2453 3538 3609
mp 3454 3455 3610
intro 3611
gen 3612
mp 914 3451 3613
intro 3614
imp 208 83
spec 486 1 1173
spec 485 5 3617
mp 3616 3618 1173
mp 190 1173 3619
intro 3620
dne 3621
intro 3622
gen 3623
gen 3624
mp 905 3615 3625
intro 3626
+ 888 0
= 3628 0
spec 891 0 1173
= 3628 1
+ 0 0
add0 0
law 3633
= 3628 1674
mul0 0
law 3636
refl 3628
law 3638
subst 3635 888 0 3637 3639
subst 3631 3632 0 3634 3640
mp 3629 3630 3641
intro 3642
mp 893 1173 3643
= 1350 894
spec 896 0 1173
= 1350 1
= 1 894
refl 894
law 3649
subst 3648 894 51 1387 3650
subst 3647 51 894 3651 1354
mp 3645 3646 3652
intro 3653
mp 898 3644 3654
intro 3655
mp 901 3627 3656
intro 3657
imp 374 195
+ 862 1
= 3660 17
imp 3661 83
imp 384 3662
imp 3663 83
imp 3664 83
all 3665
imp 3666 83
imp 380 3667
imp 3668 83
imp 3659 3669
imp 3670 83
imp 3671 83
all 3672
spec 325 1 1173
spec 324 373 3674
= 17 877
imp 3676 83
all 3677
imp 3678 83
imp 374 347
= 386 116
imp 3681 83
all 3682
imp 3683 83
imp 3684 83
imp 384 3685
imp 3686 83
imp 380 3687
imp 3688 83
imp 3680 3689
imp 3690 83
imp 3691 83
all 3692
imp 837 83
all 3694
imp 3695 83
spec 368 5 1173
spec 3696 373 3697
= 116 877
imp 3699 83
all 3700
imp 3701 83
= 17 863
spec 3700 5 1173
+ 1447 51
= 1 3705
= 3705 1
imp 374 285
+ 1447 1
= 3709 116
imp 3710 83
imp 384 3711
imp 3712 83
imp 3713 83
all 3714
imp 3715 83
imp 380 3716
imp 3717 83
imp 3708 3718
imp 3719 83
imp 374 284
* 373 116
+ 3722 1
= 3723 131
imp 3724 83
imp 384 3725
imp 3726 83
imp 3727 83
all 3728
imp 3729 83
imp 380 3730
imp 3731 83
imp 3721 3732
imp 3733 83
imp 374 327
= 386 131
imp 3736 83
all 3737
imp 3738 83
imp 3739 83
imp 384 3740
imp 3741 83
imp 380 3742
imp 3743 83
imp 3735 3744
imp 3745 83
imp 3746 3710
imp 3734 3747
= 3709 490
imp 3749 83
imp 384 3750
imp 3751 83
imp 3752 83
all 3753
imp 3754 83
imp 380 3755
imp 3756 83
imp 3708 3757
imp 3758 83
= 1 131
imp 374 3760
= 386 490
imp 3762 83
all 3763
imp 3764 83
imp 3765 83
imp 384 3766
imp 3767 83
imp 380 3768
imp 3769 83
imp 3761 3770
imp 3771 83
= 3660 131
imp 3772 3773
imp 3759 3774
all 3775
= 296 747
imp 3777 83
imp 294 3778
imp 3779 83
imp 3780 83
all 3781
imp 3782 83
imp 290 3783
imp 3784 83
imp 286 3785
imp 3786 83
= 1 490
imp 284 3788
= 330 747
imp 3790 83
all 3791
imp 3792 83
imp 3793 83
imp 269 3794
imp 3795 83
imp 290 3796
imp 3797 83
imp 3789 3798
imp 3799 83
= 270 490
imp 3800 3801
imp 3787 3802
all 3803
all 3804
spec 555 17 1173
spec 3805 373 3806
spec 3776 5 3807
spec 3748 1 3808
mp 3720 3809 1173
mp 3691 3810 1173
= 3705 3709
imp 3746 398
= 116 403
imp 3814 83
all 3815
imp 3816 83
imp 3817 83
all 3813
imp 3818 3819
imp 3819 3818
imp 3821 83
imp 3820 3822
spec 860 17 1173
mp 3820 1173 1173
intro 3825
intro 3826
mp 3823 3824 3827
intro 3828
dne 3829
mp 3818 3830 1173
spec 3813 1 3831
mp 3691 3832 1173
subst 375 1 51 3833 2099
refl 863
law 3835
subst 3812 51 1 3834 3836
subst 3707 3660 17 3811 3837
subst 3706 863 17 3838 3836
mp 3703 3704 3839
intro 3840
mp 3702 1173 3841
intro 3842
gen 3843
mp 3693 3698 3844
intro 3845
dne 3846
mp 3679 1173 3847
intro 3848
gen 3849
mp 3673 3675 3850
intro 3851
dne 3852
intro 3853
mp 882 1173 3854
= 17 403
imp 3856 83
all 3857
imp 3858 83
imp 3859 83
subst 347 5 877 1173 2557
spec 875 1 1173
subst 853 877 5 3861 3862
mp 3860 1173 3863
intro 3864
gen 3865
mp 880 1173 3866
intro 3867
dne 3868
intro 3869
mp 883 3855 3870
intro 3871
gen 3872
mp 887 3658 3873
intro 3874
spec 869 1 1173
imp 874 868
imp 868 874
imp 3878 83
imp 3877 3879
spec 416 877 1173
mp 3877 1173 1173
intro 3882
intro 3883
mp 3880 3881 3884
intro 3885
dne 3886
mp 874 3887 1173
mp 868 3876 3888
intro 3889
gen 3890
mp 876 3875 3891
intro 3892
= 385 3705
imp 3894 83
spec 866 5 1173
spec 3895 1 3896
mp 864 3897 1173
mp 83 1173 3898
intro 3899
gen 3900
mp 866 1173 3901
intro 3902
dne 3903
intro 3904
gen 3905
mp 870 3893 3906
intro 3907
s 3705
+ 3909 1
= 3910 3705
imp 3911 83
all 3912
imp 3913 83
spec 185 863 1173
+ 3705 1
= 3916 3705
imp 3917 83
all 3918
imp 3919 83
+ 3722 51
s 3921
+ 3922 1
= 3923 3921
imp 3924 83
all 3925
imp 3926 83
+ 3921 1
= 3928 5
imp 3929 83
all 3930
imp 3931 83
= 3923 5
imp 3933 83
all 3934
imp 3935 83
imp 3932 3936
imp 3927 3937
* 373 131
+ 3939 51
s 3940
+ 3941 1
= 3942 17
imp 3943 83
all 3944
imp 3945 83
= 3942 5
imp 3947 83
all 3948
imp 3949 83
imp 112 3950
imp 3946 3951
all 3952
s 863
spec 129 3954 1173
spec 3953 863 3955
spec 3938 863 3956
* 373 172
+ 3958 1
= 3959 3705
imp 3960 83
all 3961
imp 3962 83
= 3910 3958
imp 3964 83
all 3965
imp 3966 83
* 373 247
= 3923 3968
imp 3969 83
all 3970
imp 3971 83
+ 3968 1
= 3973 5
imp 3974 83
all 3975
imp 3976 83
imp 3977 3936
imp 3972 3978
* 373 6
spec 3953 3980 3955
spec 3979 863 3981
= 3954 3980
= 3909 1
imp 3984 3936
spec 114 3954 1173
spec 3985 3980 3986
+ 51 3456
+ 51 3988
= 1 3958
= 3958 1
* 1285 1296
+ 51 17
* 1285 3993
= 3994 1
+ 1296 1296
+ 3993 3993
= 3997 1
+ 5 1296
+ 51 3999
+ 17 3993
+ 51 4001
= 4002 235
+ 17 235
+ 51 25
= 4004 4005
+ 116 8
+ 5 117
= 4007 4008
all 4009
spec 34 5 1173
spec 4010 51 4011
spec 4006 5 4012
refl 4000
law 4014
subst 4003 3999 3988 4013 4015
+ 3993 1
= 4017 4005
spec 1300 5 1301
spec 4018 1296 4019
subst 3998 4000 3989 4016 4020
+ 3471 3471
* 51 3993
+ 4023 4023
= 4024 1
+ 1296 3471
+ 3993 4023
= 4027 4017
= 4023 1
+ 894 1545
= 4030 1
+ 51 1545
= 4032 235
refl 3504
law 4034
subst 4033 1401 5 3140 4035
+ 1 1545
= 4030 4037
refl 3501
law 4039
subst 4038 894 51 1387 4040
subst 4031 3504 1296 4036 4041
spec 1399 5 1406
subst 4029 3501 1296 4042 4043
refl 4026
law 4045
subst 4028 3471 1296 4044 4046
+ 1 4023
= 4024 4048
refl 4022
law 4050
subst 4049 3471 1296 4044 4051
subst 4025 4026 3996 4047 4052
spec 1420 1296 1426
subst 3995 4022 3996 4053 4054
subst 3995 3996 3989 4021 4055
* 1285 6
* 1285 172
= 4058 1418
= 172 1
= 25 42
spec 15 5 1173
spec 4061 51 4062
+ 17 51
= 1 4064
= 4064 1
+ 17 0
s 4067
= 4068 197
add0 5
law 4070
refl 2810
law 4072
subst 4069 2809 5 4071 4073
addS 5 0
law 4075
subst 4066 2810 6 4074 4076
refl 2805
law 4078
subst 4065 2805 6 4077 4079
subst 4060 2805 1296 4063 4080
refl 4057
law 4082
subst 4059 6 1296 4081 4083
* 1 172
= 3958 4085
refl 3980
law 4087
subst 4086 373 1285 1363 4088
subst 3991 4057 3992 4084 4089
subst 3991 3992 3989 4056 4090
subst 3990 3980 3989 4091 4088
+ 3988 51
+ 17 17
+ 51 4094
+ 4095 51
= 4096 1
+ 3456 51
+ 51 4098
+ 4094 51
+ 51 4100
= 4101 235
= 4100 1
+ 5 2805
+ 17 4064
= 4105 25
refl 4104
law 4107
subst 4106 2805 1296 4063 4108
+ 4094 1
+ 17 25
= 4110 4111
= 163 4007
all 4113
spec 23 5 1173
spec 4114 5 4115
spec 4112 51 4116
subst 4103 4104 3999 4109 4117
subst 4103 3999 3988 4013 4118
refl 4099
law 4120
subst 4102 4098 3988 4119 4121
+ 4095 1
+ 51 4110
= 4123 4124
spec 1300 3456 1301
spec 4125 51 4126
subst 4097 4099 3989 4122 4127
s 3988
= 1 4096
+ 3988 0
s 4131
+ 4095 0
s 4133
= 4134 197
add0 3988
law 4136
refl 4132
law 4138
subst 4135 4131 3988 4137 4139
addS 3988 0
law 4141
subst 4097 4132 4129 4140 4142
refl 4093
law 4144
subst 4130 4093 4129 4143 4145
= 3909 197
= 3705 1690
= 1447 1
* 1285 5
* 1285 17
= 4151 1
+ 1401 1401
+ 1545 1545
= 4154 1
+ 5 1401
+ 17 1545
= 4157 25
refl 4156
law 4159
subst 4158 1401 5 3140 4160
= 4154 4037
refl 4153
law 4163
subst 4162 1401 5 3140 4164
subst 4155 4156 3456 4161 4165
spec 1420 5 1426
subst 4152 4153 3456 4166 4167
= 1447 2066
refl 862
law 4170
subst 4169 373 1285 1363 4171
subst 4149 4150 3456 4168 4172
subst 4148 862 3456 4173 3836
subst 3707 4098 3988 4119 4174
refl 3954
law 4176
subst 4147 863 3988 4175 4177
subst 3984 4129 4093 4146 4178
subst 3984 4093 3989 4128 4179
subst 3984 3989 3980 4092 4180
mp 3983 3987 4181
mp 3967 3982 4182
= 3660 3705
imp 4184 83
all 4185
imp 4186 83
= 3959 862
imp 4188 83
all 4189
imp 4190 83
= 3973 1447
imp 4192 83
all 4193
imp 4194 83
= 3709 5
imp 4196 83
all 4197
imp 4198 83
imp 4199 3977
imp 4195 4200
* 373 488
+ 4202 1
= 4203 17
imp 4204 83
all 4205
imp 4206 83
= 4203 5
imp 4208 83
all 4209
imp 4210 83
imp 112 4211
imp 4207 4212
all 4213
spec 129 3980 1173
spec 4214 385 4215
spec 4201 863 4216
= 3973 862
imp 4218 83
all 4219
imp 4220 83
imp 1768 4221
imp 1115 4222
= 3709 862
imp 4224 83
all 4225
imp 4226 83
imp 112 4227
imp 1115 4228
all 4229
= 3709 152
imp 4231 83
all 4232
imp 4233 83
imp 112 4234
imp 1977 4235
all 4236
all 4237
spec 161 373 1173
spec 4238 373 4239
spec 4230 6 4240
spec 4223 1 4241
spec 96 373 1173
mp 1115 4242 4243
mp 190 4244 3619
mp 4191 4217 4245
= 862 1
imp 4247 4199
spec 114 385 1173
spec 4248 863 4249
mp 864 4250 1173
mp 4187 4246 4251
mp 3963 4183 4252
mp 3914 3957 4253
spec 96 863 1173
mp 3920 4254 4255
mp 3914 3915 4256
mp 83 1173 4257
intro 4258
s 1447
+ 4260 1
= 4261 1447
imp 4262 83
all 4263
imp 4264 83
spec 185 862 1173
= 3709 1447
imp 4267 83
all 4268
imp 4269 83
s 3722
+ 4271 1
= 4272 3722
imp 4273 83
all 4274
imp 4275 83
= 3723 5
imp 4277 83
all 4278
imp 4279 83
= 4272 5
imp 4281 83
all 4282
imp 4283 83
imp 4280 4284
imp 4276 4285
s 3939
+ 4287 1
= 4288 17
imp 4289 83
all 4290
imp 4291 83
= 4288 5
imp 4293 83
all 4294
imp 4295 83
imp 112 4296
imp 4292 4297
all 4298
s 862
spec 129 4300 1173
spec 4299 862 4301
spec 4286 862 4302
= 3660 1447
imp 4304 83
all 4305
imp 4306 83
= 4261 862
imp 4308 83
all 4309
imp 4310 83
= 4272 1447
imp 4312 83
all 4313
imp 4314 83
imp 4199 4284
imp 4315 4316
spec 4299 385 4301
spec 4317 862 4318
= 4300 385
= 4260 1
imp 4321 4284
spec 114 4300 1173
spec 4322 385 4323
refl 385
law 4325
subst 1452 385 863 1173 4326
subst 3706 863 3988 4175 3836
s 3456
= 1 4100
+ 3456 0
s 4331
+ 4094 0
s 4333
= 4334 197
add0 3456
law 4336
refl 4332
law 4338
subst 4335 4331 3456 4337 4339
addS 3456 0
law 4341
subst 4103 4332 4329 4340 4342
refl 4098
law 4344
subst 4330 4098 4329 4343 4345
= 4260 197
refl 4300
law 4348
subst 4347 862 3456 4173 4349
subst 4321 4329 4098 4346 4350
subst 4321 4098 3988 4119 4351
subst 4321 3988 863 4328 4352
subst 4321 863 385 4327 4353
mp 4320 4324 4354
mp 4311 4319 4355
spec 4230 1 4240
spec 4229 5 4357
mp 1115 4358 4243
mp 208 4359 1173
mp 4307 4356 4360
mp 4265 4303 4361
spec 96 862 1173
mp 4270 4362 4363
mp 4265 4266 4364
mp 83 1173 4365
intro 4366
mp 3616 4259 4367
intro 4368
dne 4369
intro 4370
gen 4371
gen 4372
mp 867 3908 4373
intro 4374
imp 3691 399
spec 401 5 1173
spec 4376 1 4377
mp 397 4378 1173
= 385 17
imp 4380 83
all 4381
imp 4382 83
imp 3859 4383
imp 4383 3859
imp 4385 83
imp 4384 4386
spec 416 5 1173
mp 4385 1173 1173
intro 4389
intro 4390
mp 4387 4388 4391
intro 4392
dne 4393
imp 195 4383
imp 4383 195
imp 4396 83
imp 4395 4397
= 385 116
imp 4399 83
all 4400
imp 4401 83
imp 195 4402
imp 4402 195
imp 4404 83
imp 4403 4405
imp 4406 83
imp 3691 4407
= 70 131
imp 4409 83
all 4410
imp 4411 83
imp 195 4412
imp 4412 195
imp 4414 83
imp 4413 4415
imp 4416 83
imp 837 4417
all 4418
spec 815 5 1173
spec 4419 373 4420
spec 4408 1 4421
mp 397 4422 1173
mp 4395 1173 1173
intro 4424
intro 4425
mp 4398 4423 4426
intro 4427
dne 4428
mp 195 4429 1173
mp 4383 4394 4430
mp 3859 1173 4431
intro 4432
mp 196 4379 4433
intro 4434
gen 4435
intro 4436
mp 856 1173 4437
imp 397 83
all 4439
spec 368 1 1173
spec 367 373 4441
= 0 51
= 235 51
imp 4444 83
all 4445
imp 4446 83
spec 1504 51 1505
spec 245 0 1173
mp 4447 4448 4449
imp 3691 398
spec 4451 1 1173
mp 397 4452 1173
imp 3691 195
all 4454
imp 3859 4455
imp 4455 3859
imp 4457 83
imp 4456 4458
spec 851 5 1173
mp 4456 1173 1173
intro 4461
intro 4462
mp 4459 4460 4463
intro 4464
dne 4465
mp 3859 4466 1173
spec 4454 1 4467
mp 397 4468 1173
subst 375 1 0 4469 2099
subst 1502 1 51 4453 4470
mp 4443 4450 4471
mp 83 1173 4472
intro 4473
gen 4474
mp 4440 4442 4475
intro 4476
dne 4477
intro 4478
intro 4479
mp 857 4438 4480
intro 4481
gen 4482
mp 861 4375 4483
intro 4484
+ 17 862
+ 0 385
= 4486 4487
imp 4488 83
all 4489
imp 4490 83
imp 4491 83
all 4492
imp 4493 83
+ 116 69
+ 0 70
= 4495 4496
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
imp 364 195
all 4504
imp 239 4505
imp 4503 4506
spec 843 1 1173
spec 842 0 4508
spec 4507 373 4509
imp 411 4494
spec 613 373 1173
spec 4511 1 4512
mp 411 4513 1235
mp 4494 4510 4514
= 1285 373
spec 378 51 1173
mp 4516 4517 1673
intro 4518
mp 380 4515 4519
intro 4520
mp 847 1173 4521
imp 4494 411
spec 459 373 1173
spec 4523 1 4524
+ 116 862
= 4526 4487
imp 4527 83
all 4528
imp 4529 83
imp 4530 83
all 4531
imp 4532 83
+ 131 862
+ 17 385
= 4534 4535
imp 4536 83
all 4537
imp 4538 83
imp 4539 83
all 4540
imp 4541 83
spec 4454 1 1173
mp 397 4543 1173
+ 116 385
= 4486 4545
imp 4546 83
all 4547
imp 4548 83
imp 4549 83
all 4550
imp 4551 83
= 4526 4535
imp 4553 83
all 4554
imp 4555 83
imp 4556 83
all 4557
imp 4558 83
imp 4559 4552
all 4560
spec 483 373 1173
spec 4561 1 4562
spec 4560 5 4563
+ 131 385
= 4486 4565
imp 4566 83
all 4567
imp 4568 83
imp 4569 83
all 4570
imp 4571 83
imp 3691 4572
+ 490 329
= 445 4574
imp 4575 83
all 4576
imp 4577 83
imp 4578 83
all 4579
imp 4580 83
imp 837 4581
all 4582
spec 567 5 1173
spec 4583 373 4584
spec 4573 1 4585
mp 397 4586 1173
mp 4552 4564 4587
subst 4542 1 0 4544 4588
mp 4533 1173 4589
intro 4590
gen 4591
mp 4440 4442 4592
intro 4593
dne 4594
mp 4494 4525 4595
mp 411 1637 4596
intro 4597
mp 848 4522 4598
intro 4599
gen 4600
mp 852 4485 4601
intro 4602
= 173 131
imp 4604 83
all 4605
imp 4606 83
imp 294 108
imp 4607 4608
imp 670 4609
all 4610
spec 660 5 1173
spec 4611 1 4612
spec 658 17 4613
+ 490 152
= 4615 557
imp 4616 83
all 4617
imp 4618 83
imp 4619 83
all 4620
imp 4621 83
+ 747 463
= 462 4623
imp 4624 83
all 4625
imp 4626 83
imp 4627 83
all 4628
imp 4629 83
+ 747 461
= 4631 464
imp 4632 83
all 4633
imp 4634 83
imp 4635 83
all 4636
imp 4637 83
imp 4638 471
imp 4630 4639
+ 131 748
+ 116 750
= 4641 4642
imp 4643 83
all 4644
imp 4645 83
imp 4646 83
all 4647
imp 4648 83
+ 116 748
+ 17 750
= 4650 4651
imp 4652 83
all 4653
imp 4654 83
imp 4655 83
all 4656
imp 4657 83
= 4641 4651
imp 4659 83
all 4660
imp 4661 83
imp 4662 83
all 4663
imp 4664 83
imp 4658 4665
imp 4649 4666
all 4667
all 4668
spec 682 5 1173
spec 4669 1 4670
spec 680 116 4671
spec 4640 17 4672
imp 284 3760
= 330 490
imp 4675 83
all 4676
imp 4677 83
imp 4678 83
imp 269 4679
imp 4680 83
imp 290 4681
imp 4682 83
imp 4674 4683
imp 4684 83
= 472 4623
imp 4686 83
all 4687
imp 4688 83
imp 4689 83
all 4690
imp 4691 83
imp 4685 4692
imp 285 3788
= 353 747
imp 4695 83
all 4696
imp 4697 83
imp 4698 83
imp 352 4699
imp 4700 83
imp 317 4701
imp 4702 83
imp 4694 4703
imp 4704 83
+ 3091 329
= 445 4706
imp 4707 83
all 4708
imp 4709 83
imp 4710 83
all 4711
imp 4712 83
imp 4705 4713
all 4714
spec 567 116 1173
spec 4715 5 4716
spec 4693 1 4717
mp 837 4718 1173
mp 4581 4673 4719
mp 4622 4720 1173
mp 564 4614 4721
mp 834 1173 1173
intro 4723
intro 4724
mp 836 1173 4725
intro 4726
dne 4727
= 235 247
imp 4729 83
all 4730
imp 4731 83
= 235 488
imp 4733 83
all 4734
imp 4735 83
imp 1864 239
imp 4736 4737
spec 1511 172 1512
spec 4738 5 4739
= 2 116
imp 4741 83
all 4742
imp 4743 83
imp 101 245
spec 179 0 1173
spec 4745 17 4746
spec 101 17 1173
mp 4744 4747 4748
mp 4732 4740 4749
mp 1905 4750 1173
mp 317 4728 4751
mp 832 4752 2373
intro 4753
dne 4754
mp 352 4722 4755
mp 1905 4756 1173
intro 4757
gen 4758
intro 4759
intro 4760
gen 4761
gen 4762
gen 4763
mp 844 4603 4764
intro 4765
+ 131 152
= 4767 446
imp 4768 83
all 4769
imp 4770 83
imp 4771 83
all 4772
imp 4773 83
+ 0 463
= 472 4775
imp 4776 83
all 4777
imp 4778 83
imp 4779 83
all 4780
imp 4781 83
imp 4782 434
spec 459 5 1173
spec 4783 17 4784
+ 490 461
= 4786 464
imp 4787 83
all 4788
imp 4789 83
imp 4790 83
all 4791
imp 4792 83
+ 17 581
= 4794 594
imp 4795 83
all 4796
imp 4797 83
imp 4798 83
all 4799
imp 4800 83
imp 670 4801
all 4802
spec 483 5 1173
spec 4803 1 4804
spec 481 17 4805
+ 490 463
= 472 4807
imp 4808 83
all 4809
imp 4810 83
imp 4811 83
all 4812
imp 4813 83
imp 341 4814
imp 285 3760
= 353 490
imp 4817 83
all 4818
imp 4819 83
imp 4820 83
imp 352 4821
imp 4822 83
imp 317 4823
imp 4824 83
imp 4816 4825
imp 4826 83
+ 747 329
= 445 4828
imp 4829 83
all 4830
imp 4831 83
imp 4832 83
all 4833
imp 4834 83
imp 4827 4835
all 4836
spec 567 17 1173
spec 4837 5 4838
spec 4815 1 4839
mp 364 4840 1173
mp 564 4806 4841
subst 4793 1 0 1173 4842
mp 4774 4785 4843
intro 4844
mp 808 1173 4845
imp 284 195
= 330 0
imp 4848 83
all 4849
imp 4850 83
imp 4851 83
imp 269 4852
imp 4853 83
imp 290 4854
imp 4855 83
imp 4847 4856
imp 4857 83
imp 4858 83
all 4859
imp 800 83
all 4861
imp 4862 83
spec 368 0 1173
spec 4863 5 4864
= 116 0
imp 4866 195
= 235 131
imp 4868 83
all 4869
imp 4870 83
+ 463 5
= 4872 0
imp 4873 83
all 4874
imp 4875 83
imp 4876 83
imp 294 4877
imp 4878 83
imp 4871 4879
imp 4880 83
imp 4867 4881
imp 4882 83
imp 4883 195
spec 802 17 1173
spec 4884 1 4885
mp 4858 4886 1173
= 4786 4775
imp 4888 83
all 4889
imp 4890 83
imp 4891 83
all 4892
imp 4893 83
imp 4894 108
imp 108 4894
imp 4896 83
imp 4895 4897
= 17 131
imp 4866 4899
+ 463 116
= 4901 490
imp 4902 83
all 4903
imp 4904 83
imp 4905 83
imp 2496 4906
imp 4907 83
imp 4871 4908
imp 4909 83
imp 4900 4910
imp 4911 83
+ 747 581
+ 0 584
= 4913 4914
imp 4915 83
all 4916
imp 4917 83
imp 4918 83
all 4919
imp 4920 83
imp 4921 532
imp 532 4921
imp 4923 83
imp 4922 4924
imp 4925 83
imp 4883 4926
imp 4912 4927
= 5 490
imp 711 4929
= 722 747
imp 4931 83
all 4932
imp 4933 83
imp 4934 83
imp 721 4935
imp 4936 83
imp 717 4937
imp 4938 83
imp 4930 4939
imp 4940 83
imp 711 195
= 735 0
imp 4943 83
all 4944
imp 4945 83
imp 4946 83
imp 525 4947
imp 4948 83
imp 717 4949
imp 4950 83
imp 4942 4951
imp 4952 83
+ 3091 748
+ 0 750
= 4954 4955
imp 4956 83
all 4957
imp 4958 83
imp 4959 83
all 4960
imp 4961 83
imp 4962 108
imp 108 4962
imp 4964 83
imp 4963 4965
imp 4966 83
imp 4953 4967
imp 4941 4968
all 4969
= 490 0
= 5 747
imp 4971 4972
= 235 747
imp 4974 83
all 4975
imp 4976 83
= 173 747
imp 4978 83
all 4979
imp 4980 83
+ 750 17
= 4982 3091
imp 4983 83
all 4984
imp 4985 83
imp 4986 83
imp 4981 4987
imp 4988 83
imp 4977 4989
imp 4990 83
imp 4973 4991
imp 4992 83
imp 4971 347
= 7 747
imp 4995 83
all 4996
imp 4997 83
+ 750 5
= 4999 116
imp 5000 83
all 5001
imp 5002 83
imp 5003 83
imp 4998 5004
imp 5005 83
imp 4977 5006
imp 5007 83
imp 4994 5008
imp 5009 83
v n8
* 3091 5
+ 5011 5012
* 3091 1
+ 131 5014
= 5013 5015
imp 5016 83
all 5017
imp 5018 83
imp 5019 83
all 5020
imp 5021 83
imp 5022 108
imp 108 5022
imp 5024 83
imp 5023 5025
imp 5026 83
imp 5010 5027
imp 4993 5028
all 5029
all 5030
= 747 0
imp 5032 712
= 235 3091
imp 5034 83
all 5035
imp 5036 83
= 173 3091
imp 5038 83
all 5039
imp 5040 83
+ 5014 17
= 5042 131
imp 5043 83
all 5044
imp 5045 83
imp 5046 83
imp 5041 5047
imp 5048 83
imp 5037 5049
imp 5050 83
imp 5033 5051
imp 5052 83
imp 5032 347
= 7 3091
imp 5055 83
all 5056
imp 5057 83
+ 5014 5
= 5059 116
imp 5060 83
all 5061
imp 5062 83
imp 5063 83
imp 5058 5064
imp 5065 83
imp 5037 5066
imp 5067 83
imp 5054 5068
imp 5069 83
* 5011 5
+ 490 5071
* 5011 1
+ 131 5073
= 5072 5074
imp 5075 83
all 5076
imp 5077 83
imp 5078 83
all 5079
imp 5080 83
imp 5081 108
imp 108 5081
imp 5083 83
imp 5082 5084
imp 5085 83
imp 5070 5086
imp 5053 5087
all 5088
all 5089
all 5090
spec 769 17 1173
spec 5091 116 5092
spec 5031 0 5093
spec 4970 5 5094
spec 4928 1 5095
mp 783 5096 1173
mp 4858 5097 1173
mp 4895 1173 1173
intro 5099
intro 5100
mp 4898 5098 5101
intro 5102
dne 5103
= 329 131
imp 5105 83
all 5106
imp 5107 83
= 463 5
imp 5109 83
all 5110
imp 5111 83
= 4794 4914
imp 5113 83
all 5114
imp 5115 83
imp 5116 83
all 5117
imp 5118 83
imp 5112 5119
spec 613 17 1173
spec 5120 116 5121
mp 5108 5122 1173
mp 4894 5104 5123
subst 532 1 0 4887 5124
mp 285 1173 5125
intro 5126
gen 5127
mp 4860 4865 5128
intro 5129
dne 5130
intro 5131
mp 809 4846 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
mp 816 4766 5138
intro 5139
= 0 0
imp 285 5141
+ 70 0
= 5143 0
imp 5144 83
all 5145
imp 5146 83
imp 5147 83
imp 317 5148
imp 5149 83
imp 317 5150
imp 5151 83
imp 5142 5152
imp 5153 83
= 772 0
imp 5155 83
all 5156
imp 5157 83
imp 5158 83
imp 655 5159
imp 5160 83
imp 290 5161
imp 5162 83
imp 286 5163
imp 5164 83
imp 4858 108
imp 5165 5166
imp 4866 285
+ 463 17
= 5169 0
imp 5170 83
all 5171
imp 5172 83
imp 5173 83
imp 4607 5174
imp 5175 83
imp 4871 5176
imp 5177 83
imp 5168 5178
imp 5179 83
imp 4883 108
imp 5180 5181
all 5182
all 5167
all 5184
spec 788 0 1173
spec 5185 5 5186
spec 5183 1 5187
spec 5167 0 5188
mp 800 5189 1173
intro 2086
mp 5142 1173 5191
mp 317 1173 1173
* 5 0
+ 5194 0
= 5195 0
spec 5145 0 1173
* 17 0
+ 5198 0
= 5199 1
= 5199 1674
mul0 5
law 5202
refl 5195
law 5204
subst 5201 5194 0 5203 5205
subst 5200 3632 0 3634 5206
mp 5196 5197 5207
intro 5208
mp 5147 5193 5209
intro 5210
intro 5211
mp 5151 5192 5212
intro 5213
mp 5154 5190 5214
intro 5215
gen 5216
gen 5217
mp 803 5140 5218
intro 5219
imp 2496 774
imp 5221 83
= 5169 490
imp 5223 83
all 5224
imp 5225 83
imp 5226 83
imp 4607 5227
imp 5228 83
= 116 17
imp 515 5224
imp 5231 83
imp 5230 83
imp 108 5233
= 489 490
imp 5235 83
all 5236
imp 5237 83
+ 461 116
= 5239 490
imp 5240 83
imp 5238 5241
imp 5242 83
= 1791 747
imp 5244 83
all 5245
imp 5246 83
+ 2217 131
= 5248 747
imp 5249 83
imp 5247 5250
imp 5251 83
+ 581 1
= 5253 747
imp 5254 83
imp 4998 5255
imp 5256 83
= 131 1
imp 5258 83
imp 37 5259
imp 5260 83
imp 5257 5261
imp 5252 5262
= 1809 3091
imp 5264 83
all 5265
imp 5266 83
* 747 116
+ 5268 490
= 5269 3091
imp 5270 83
imp 5267 5271
imp 5272 83
+ 748 1
= 5274 3091
imp 5275 83
imp 5058 5276
imp 5277 83
= 490 1
imp 5279 83
imp 531 5280
imp 5281 83
imp 5278 5282
imp 5273 5283
all 5284
= 511 5011
imp 5286 83
all 5287
imp 5288 83
* 3091 131
+ 5290 17
= 5291 5011
imp 5292 83
imp 5289 5293
imp 5294 83
= 7 5011
imp 5296 83
all 5297
imp 5298 83
+ 5012 1
= 5300 5011
imp 5301 83
imp 5299 5302
imp 5303 83
= 131 5
imp 5305 533
imp 5306 83
imp 5304 5307
imp 5295 5308
all 5309
all 5310
v n9
= 511 5312
imp 5313 83
all 5314
imp 5315 83
* 5011 116
+ 5317 17
= 5318 5312
imp 5319 83
imp 5316 5320
imp 5321 83
= 7 5312
imp 5323 83
all 5324
imp 5325 83
+ 5071 1
= 5327 5312
imp 5328 83
imp 5326 5329
imp 5330 83
imp 5331 535
imp 5322 5332
all 5333
all 5334
all 5335
v n10
= 517 5337
imp 5338 83
imp 515 5339
imp 5340 83
= 526 5337
imp 5342 83
imp 525 5343
imp 5344 83
imp 5345 535
imp 5341 5346
all 5347
all 5348
all 5349
all 5350
spec 542 490 1173
spec 5351 131 5352
spec 5336 5 5353
spec 5311 116 5354
spec 5285 1 5355
spec 5263 17 5356
mp 5243 5357 1173
mp 5232 5358 1173
mp 5230 1173 1173
intro 5360
intro 5361
mp 5234 5359 5362
intro 5363
dne 5364
intro 5365
mp 515 1173 1173
mp 5223 5367 1173
intro 5368
mp 5232 5366 5369
mp 5230 1173 5370
intro 5371
gen 5372
mp 5225 1173 5373
intro 5374
dne 5375
intro 5376
mp 5226 1173 1173
intro 5378
intro 5379
mp 5228 1173 5380
intro 5381
dne 5382
mp 5226 5377 5383
intro 5384
mp 4607 1173 1173
intro 5386
intro 5387
mp 5228 1173 5388
intro 5389
dne 5390
mp 4607 5385 5391
intro 5392
= 5 131
imp 4866 5394
imp 4871 5229
imp 5396 83
imp 5395 5397
mp 5396 1173 1173
intro 5399
intro 5400
mp 5398 1173 5401
intro 5402
dne 5403
= 0 116
imp 5405 83
= 2 131
imp 5407 83
all 5408
imp 5409 83
spec 2056 116 2057
spec 101 116 1173
mp 5410 5411 5412
subst 195 0 116 1173 2086
mp 4866 1173 5414
intro 5415
mp 5406 5413 5416
mp 4871 5404 5417
mp 5229 5393 5418
intro 5419
mp 2496 1173 1173
mp 773 5421 1173
intro 5422
mp 5222 5420 5423
mp 37 1173 5424
intro 5425
gen 5426
mp 775 1173 5427
intro 5428
dne 5429
intro 5430
mp 776 1173 1173
intro 5432
intro 5433
mp 778 1173 5434
intro 5435
dne 5436
mp 776 5431 5437
intro 5438
mp 655 1173 1173
intro 5440
intro 5441
mp 778 1173 5442
intro 5443
dne 5444
mp 655 5439 5445
intro 5446
mp 780 1173 1173
intro 5448
intro 5449
mp 782 1173 5450
intro 5451
dne 5452
imp 2075 83
spec 2056 17 2057
mp 4744 5455 4748
subst 195 0 17 1173 2086
mp 284 1173 5457
intro 5458
mp 5454 5456 5459
mp 290 5453 5460
mp 779 5447 5461
mp 108 1173 5462
intro 5463
mp 328 1173 1173
intro 5465
intro 5466
mp 340 1173 5467
intro 5468
dne 5469
mp 284 5470 1173
subst 375 1 116 5471 2099
mp 771 1173 1173
intro 5473
intro 5474
mp 782 1173 5475
intro 5476
dne 5477
mp 284 5478 1173
subst 532 116 1 5472 5479
mp 108 1173 5480
intro 5481
mp 1485 5464 5482
intro 5483
dne 5484
intro 5485
intro 5486
gen 5487
gen 5488
gen 5489
gen 5490
mp 789 5220 5491
intro 5492
imp 711 83
+ 131 5012
+ 17 5014
= 5495 5496
imp 5497 83
all 5498
imp 5499 83
imp 5500 83
all 5501
imp 5502 83
= 511 747
imp 5504 83
all 5505
imp 5506 83
imp 4998 532
imp 5507 5508
imp 5503 5509
+ 116 5071
+ 17 5073
= 5511 5512
imp 5513 83
all 5514
imp 5515 83
imp 5516 83
all 5517
imp 5518 83
imp 5058 108
imp 5041 5520
imp 5519 5521
all 5522
spec 660 131 1173
spec 5523 5 5524
spec 5510 1 5525
= 749 4651
imp 5527 83
all 5528
imp 5529 83
imp 5530 83
all 5531
imp 5532 83
+ 490 750
= 4650 5534
imp 5535 83
all 5536
imp 5537 83
imp 5538 83
all 5539
imp 5540 83
+ 747 5014
= 5495 5542
imp 5543 83
all 5544
imp 5545 83
imp 5546 83
all 5547
imp 5548 83
+ 747 5012
= 5550 5496
imp 5551 83
all 5552
imp 5553 83
imp 5554 83
all 5555
imp 5556 83
imp 5557 5503
imp 5549 5558
+ 116 5073
= 5072 5560
imp 5561 83
all 5562
imp 5563 83
imp 5564 83
all 5565
imp 5566 83
= 5072 5512
imp 5568 83
all 5569
imp 5570 83
imp 5571 83
all 5572
imp 5573 83
imp 5519 5574
imp 5567 5575
all 5576
* 5312 5
+ 131 5578
* 5312 1
+ 116 5580
= 5579 5581
imp 5582 83
all 5583
imp 5584 83
imp 5585 83
all 5586
imp 5587 83
+ 116 5578
+ 17 5580
= 5589 5590
imp 5591 83
all 5592
imp 5593 83
imp 5594 83
all 5595
imp 5596 83
= 5579 5590
imp 5598 83
all 5599
imp 5600 83
imp 5601 83
all 5602
imp 5603 83
imp 5597 5604
imp 5588 5605
all 5606
all 5607
spec 682 131 1173
spec 5608 5 5609
spec 5577 116 5610
spec 5559 1 5611
imp 4971 3760
= 4999 490
imp 5614 83
all 5615
imp 5616 83
imp 5617 83
imp 4998 5618
imp 5619 83
imp 4977 5620
imp 5621 83
imp 5613 5622
imp 5623 83
+ 17 5012
= 5625 5542
imp 5626 83
all 5627
imp 5628 83
imp 5629 83
all 5630
imp 5631 83
imp 5624 5632
spec 4715 131 4716
spec 5633 5 5634
mp 733 5635 1173
mp 5541 5612 5636
+ 490 5014
= 5550 5638
imp 5639 83
all 5640
imp 5641 83
imp 5642 83
all 5643
imp 5644 83
+ 490 5012
= 5646 5496
imp 5647 83
all 5648
imp 5649 83
imp 5650 83
all 5651
imp 5652 83
imp 5653 5557
imp 5645 5654
+ 3091 5071
= 5656 5560
imp 5657 83
all 5658
imp 5659 83
imp 5660 83
all 5661
imp 5662 83
= 5656 5512
imp 5664 83
all 5665
imp 5666 83
imp 5667 83
all 5668
imp 5669 83
imp 5519 5670
imp 5663 5671
all 5672
spec 5608 116 5609
spec 5673 17 5674
spec 5655 1 5675
mp 758 5676 1173
+ 17 748
= 5678 751
imp 5679 83
all 5680
imp 5681 83
imp 5682 83
all 5683
imp 5684 83
+ 116 5012
= 5686 5496
imp 5687 83
all 5688
imp 5689 83
imp 5690 83
all 5691
imp 5692 83
+ 116 5014
= 5625 5694
imp 5695 83
all 5696
imp 5697 83
imp 5698 83
all 5699
imp 5700 83
imp 5693 5701
+ 17 5071
= 5703 5560
imp 5704 83
all 5705
imp 5706 83
imp 5707 83
all 5708
imp 5709 83
imp 5519 5710
all 5711
spec 483 131 1173
spec 5712 1 5713
spec 5702 17 5714
imp 4971 327
= 4999 131
imp 5717 83
all 5718
imp 5719 83
imp 5720 83
imp 4998 5721
imp 5722 83
imp 4977 5723
imp 5724 83
imp 5716 5725
imp 5726 83
= 5625 5638
imp 5728 83
all 5729
imp 5730 83
imp 5731 83
all 5732
imp 5733 83
imp 5727 5734
spec 4837 131 4838
spec 5735 1 5736
mp 746 5737 1173
mp 5685 5715 5738
mp 4665 5677 5739
mp 5533 5637 5740
mp 4658 5526 5741
mp 730 1173 1173
intro 5743
intro 5744
mp 732 1173 5745
intro 5746
dne 5747
= 0 131
imp 5749 83
= 2 490
imp 5751 83
all 5752
imp 5753 83
spec 2056 131 2057
spec 101 131 1173
mp 5754 5755 5756
subst 195 0 131 1173 2086
mp 711 1173 5758
intro 5759
mp 5750 5757 5760
mp 717 5748 5761
mp 721 1173 1173
intro 5763
intro 5764
mp 728 5762 5765
intro 5766
dne 5767
mp 721 5742 5768
mp 743 1173 1173
intro 5770
intro 5771
mp 745 1173 5772
intro 5773
dne 5774
mp 717 5775 5761
mp 525 1173 1173
intro 5777
intro 5778
mp 741 5776 5779
intro 5780
dne 5781
mp 525 5769 5782
mp 108 1173 5783
intro 5784
mp 734 1173 1173
intro 5786
intro 5787
mp 745 1173 5788
intro 5789
dne 5790
mp 711 5791 1173
subst 375 1 17 5792 2099
+ 490 694
+ 131 48
= 5794 5795
imp 5796 83
all 5797
imp 5798 83
imp 5799 83
all 5800
imp 5801 83
imp 5802 5230
imp 5230 5802
imp 5804 83
imp 5803 5805
+ 747 694
= 5807 696
imp 5808 83
all 5809
imp 5810 83
imp 5811 83
all 5812
imp 5813 83
imp 5814 5258
imp 5258 5814
imp 5816 83
imp 5815 5817
imp 5818 83
spec 709 116 1173
spec 5819 17 5820
mp 5803 1173 1173
intro 5822
intro 5823
mp 5806 5821 5824
intro 5825
dne 5826
+ 747 69
+ 490 70
= 5828 5829
imp 5830 83
all 5831
imp 5832 83
imp 5833 83
all 5834
imp 5835 83
subst 5836 131 0 1173 1173
mp 5802 5827 5837
subst 5258 17 1 5793 5838
mp 713 1173 1173
intro 5840
intro 5841
mp 732 1173 5842
intro 5843
dne 5844
mp 711 5845 1173
subst 532 116 1 5839 5846
mp 108 1173 5847
intro 5848
mp 5494 5785 5849
intro 5850
dne 5851
intro 5852
mp 759 1173 5853
= 4650 751
imp 5855 83
all 5856
imp 5857 83
imp 5858 83
all 5859
imp 5860 83
= 749 4642
imp 5862 83
all 5863
imp 5864 83
imp 5865 83
all 5866
imp 5867 83
= 5550 5015
imp 5869 83
all 5870
imp 5871 83
imp 5872 83
all 5873
imp 5874 83
imp 5503 5557
imp 5875 5876
spec 5673 5 5674
spec 5877 17 5878
= 5625 5015
imp 5880 83
all 5881
imp 5882 83
imp 5883 83
all 5884
imp 5885 83
imp 5503 5886
spec 5712 5 5713
spec 5887 116 5888
mp 5541 5889 5636
mp 5868 5879 5890
subst 347 5 1 1173 2557
subst 5734 1 5 5892 5738
mp 5861 5891 5893
intro 5894
mp 760 5854 5895
intro 5896
intro 5897
intro 5898
gen 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 770 5493 5904
intro 5905
* 0 17
+ 131 5907
= 5908 1
= 695 1
add0 17
law 5911
= 695 117
refl 696
law 5914
subst 5913 48 0 2637 5915
subst 5910 4067 17 5912 5916
subst 5909 696 17 5917 1173
= 1 5908
= 5908 132
spec 49 5 1173
refl 695
law 5922
subst 5920 694 0 5921 5923
subst 5909 3161 116 3167 5924
subst 5919 695 116 5925 5923
subst 5258 695 17 5918 5926
mp 5230 1173 5927
intro 5928
gen 5929
mp 699 1173 5930
intro 5931
dne 5932
mp 37 1173 5933
intro 5934
gen 5935
mp 702 1173 5936
intro 5937
dne 5938
intro 5939
mp 704 1173 5940
+ 131 694
= 5942 696
imp 5943 83
all 5944
imp 5945 83
imp 5946 83
all 5947
imp 5948 83
+ 17 694
= 5950 696
imp 5951 83
all 5952
imp 5953 83
imp 5954 83
all 5955
imp 5956 83
spec 692 0 1173
spec 5957 5 5958
subst 5949 5 1 1173 5959
intro 5960
mp 705 5941 5961
intro 5962
gen 5963
gen 5964
mp 710 5906 5965
intro 5966
+ 5 5198
+ 5 70
= 5968 5969
imp 5970 83
all 5971
imp 5972 83
spec 689 0 1173
+ 1 5194
= 5975 5975
spec 5971 0 1173
refl 5975
law 5978
mp 5976 5977 5979
intro 5980
mp 5973 5974 5981
intro 5982
gen 5983
gen 5984
mp 693 5967 5985
intro 5986
= 5646 5015
imp 5988 83
all 5989
imp 5990 83
imp 5991 83
all 5992
+ 490 5073
= 5656 5994
imp 5995 83
all 5996
imp 5997 83
imp 5998 83
all 5999
imp 6000 83
+ 5011 5578
+ 747 5580
= 6002 6003
imp 6004 83
all 6005
imp 6006 83
imp 6007 83
all 6008
imp 6009 83
* 5011 137
+ 3091 6011
= 6012 5994
imp 6013 83
all 6014
imp 6015 83
spec 6008 139 1173
* 3091 139
+ 747 6018
* 3091 25
+ 131 6020
= 6019 6021
spec 6014 25 1173
= 6012 1
* 3091 116
+ 747 6025
+ 6026 5012
* 5011 131
+ 3091 6028
* 5011 17
+ 6029 6030
= 6031 1
* 3091 17
+ 490 6033
+ 6034 5012
+ 747 5317
+ 6036 6030
= 6037 1
+ 5646 6033
+ 747 6030
+ 6040 5317
= 6041 1
+ 5015 6033
+ 5072 5317
= 6044 1
* 1 3091
* 17 3091
+ 6047 131
+ 6046 6048
* 5011 139
+ 490 6050
= 1 6051
= 6051 1
+ 6046 6047
+ 131 6054
* 5 5011
* 116 5011
+ 6056 6057
+ 490 6058
= 6059 1
+ 131 6047
+ 6046 6061
+ 490 6057
+ 6056 6063
+ 6056 1
= 6064 6065
+ 1 490
= 2212 6067
spec 15 131 1173
spec 6068 6047 6069
refl 6062
law 6071
subst 6066 6061 6048 6070 6072
+ 490 6065
+ 6056 2212
= 6074 6075
+ 747 8
+ 5 2329
= 6077 6078
all 6079
spec 34 131 1173
spec 6080 6046 6081
spec 6076 6047 6082
subst 6060 6062 6049 6073 6083
= 6051 2212
= 6050 1
* 3091 42
* 5011 642
= 6088 1
+ 5014 6033
+ 5071 5317
= 6091 1
+ 6046 6033
+ 6056 5317
= 6094 6065
* 1 5011
= 5073 6096
spec 66 3091 1173
spec 6097 17 6098
refl 6093
law 6100
subst 6095 6033 6047 6099 6101
+ 1 5317
= 6091 6103
spec 6097 1 6098
refl 6090
law 6106
subst 6104 5014 6046 6105 6107
subst 6092 6093 6054 6102 6108
* 5011 8
+ 5071 5073
= 6110 6111
* 5312 8
+ 5578 5580
= 6113 6114
all 6115
spec 74 3091 1173
spec 6116 1 6117
spec 6112 17 6118
subst 6089 6090 6054 6109 6119
= 6050 5073
+ 1 116
= 117 6122
spec 15 17 1173
spec 6123 1 6124
refl 6020
law 6126
subst 6121 25 42 6125 6127
subst 6086 6087 6054 6120 6128
refl 6021
law 6130
subst 6085 6020 6054 6129 6131
subst 6053 6055 6049 6084 6132
subst 6052 6021 6049 6133 6131
+ 6046 131
+ 6135 6047
+ 6056 490
+ 6137 6057
= 6138 1
+ 6137 1
= 6140 6075
* 17 5312
+ 6142 5
+ 6143 1
+ 6142 8
= 6144 6145
all 6146
spec 23 6046 1173
spec 6147 131 6148
spec 6141 6047 6149
subst 6139 6062 6049 6073 6150
+ 6135 6033
+ 6137 5317
= 6153 6140
refl 6152
law 6155
subst 6154 6033 6047 6099 6156
= 6044 6103
= 5072 1
+ 131 6046
spec 6068 6046 6069
= 5072 2212
refl 5015
law 6163
subst 6162 5014 6046 6105 6164
subst 6159 6160 6135 6161 6165
refl 6043
law 6167
subst 6158 5015 6135 6166 6168
subst 6045 6152 6136 6157 6169
subst 6045 6136 6049 6151 6170
subst 6045 6049 6021 6134 6171
= 6041 6103
refl 6039
law 6174
subst 6173 5646 5015 1173 6175
subst 6042 6043 6021 6172 6176
* 5 3091
+ 6047 490
+ 6178 6179
= 1 6041
+ 6178 490
+ 6182 6047
* 17 5011
+ 6184 747
+ 6185 6057
= 6186 1
+ 490 6047
+ 6178 6188
+ 747 6057
+ 6184 6190
+ 6184 1
= 6191 6192
+ 1 747
= 2329 6194
spec 15 490 1173
spec 6195 6047 6196
refl 6189
law 6198
subst 6193 6188 6179 6197 6199
+ 6185 1
+ 6184 2329
= 6201 6202
* 116 5312
+ 6204 5
+ 6205 1
+ 6204 8
= 6206 6207
all 6208
spec 23 6178 1173
spec 6209 490 6210
spec 6203 6047 6211
subst 6187 6189 6180 6200 6212
+ 6182 6033
+ 6185 5317
= 6215 6201
refl 6214
law 6217
subst 6216 6033 6047 6099 6218
= 6040 1
+ 490 6178
spec 6195 6178 6196
= 6040 2329
spec 6097 5 6098
refl 5646
law 6225
subst 6223 5012 6178 6224 6226
subst 6220 6221 6182 6222 6227
subst 6173 5646 6182 6228 6175
subst 6042 6214 6183 6219 6229
subst 6042 6183 6180 6213 6230
subst 6181 6039 6180 6231 6175
+ 6179 6178
+ 6057 747
+ 6234 6184
= 6235 1
+ 6047 6182
+ 6057 6192
+ 6057 1
+ 6184 6239
= 6238 6240
* 131 5312
+ 6242 8
+ 6242 1
+ 5 6244
= 6243 6245
all 6246
spec 34 6047 1173
spec 6247 6178 6248
spec 6241 490 6249
+ 6047 6221
+ 747 6184
+ 6057 6252
= 6253 6239
refl 6251
law 6255
subst 6254 6221 6182 6222 6256
+ 6234 1
+ 6057 2329
= 6258 6259
+ 6242 5
+ 6261 1
= 6262 6243
all 6263
spec 23 6047 1173
spec 6264 490 6265
spec 6260 6178 6266
subst 6236 6251 6237 6257 6267
subst 6236 6237 6180 6250 6268
+ 6179 5012
+ 6234 6030
= 6271 6258
refl 6270
law 6273
subst 6272 5012 6178 6224 6274
+ 1 6030
= 6037 6276
= 6036 1
= 6036 2329
refl 6034
law 6280
subst 6279 6033 6047 6099 6281
subst 6278 6188 6179 6197 6282
refl 6035
law 6284
subst 6277 6034 6179 6283 6285
subst 6038 6270 6233 6275 6286
subst 6038 6233 6180 6269 6287
subst 6038 6180 6039 6232 6288
subst 6038 6039 6021 6177 6289
= 6031 6276
refl 6027
law 6292
subst 6291 6026 6034 1173 6293
subst 6032 6035 6021 6290 6294
* 116 3091
+ 6296 747
+ 6178 6297
= 1 6031
+ 6297 6178
* 131 5011
+ 6301 3091
+ 6302 6184
= 6303 1
+ 6178 747
+ 6296 6305
+ 6301 6192
+ 6301 1
+ 6184 6308
= 6307 6309
* 490 5312
+ 6311 8
+ 6311 1
+ 5 6313
= 6312 6314
all 6315
spec 34 6296 1173
spec 6316 6178 6317
spec 6310 747 6318
+ 747 6178
+ 6296 6320
+ 3091 6184
+ 6301 6322
= 6323 6308
+ 3091 1
+ 1 3091
= 6325 6326
spec 15 747 1173
spec 6327 6178 6328
refl 6321
law 6330
subst 6324 6320 6305 6329 6331
+ 6302 1
+ 6301 6325
= 6333 6334
+ 6311 5
+ 6336 1
= 6337 6312
all 6338
spec 23 6296 1173
spec 6339 747 6340
spec 6335 6178 6341
subst 6304 6321 6306 6332 6342
subst 6304 6306 6298 6319 6343
+ 6297 5012
+ 6302 6030
= 6346 6333
refl 6345
law 6348
subst 6347 5012 6178 6224 6349
= 6029 1
+ 747 6296
spec 6327 6296 6328
= 6029 6325
spec 6097 116 6098
refl 6026
law 6356
subst 6354 6025 6296 6355 6357
subst 6351 6352 6297 6353 6358
subst 6291 6026 6297 6359 6293
subst 6032 6345 6300 6350 6360
subst 6032 6300 6298 6344 6361
subst 6299 6027 6298 6362 6293
+ 6178 6296
+ 747 6364
+ 6184 6301
+ 3091 6366
= 6367 1
+ 6178 6352
+ 3091 6301
+ 6184 6370
= 6371 6192
refl 6369
law 6373
subst 6372 6352 6297 6353 6374
+ 3091 6192
+ 6184 6325
= 6376 6377
+ 5011 8
+ 5011 1
+ 5 6380
= 6379 6381
all 6382
spec 34 747 1173
spec 6383 6178 6384
spec 6378 6296 6385
subst 6368 6369 6298 6375 6386
= 6012 6325
= 6011 1
* 3091 642
* 5011 580
= 6391 1
+ 5012 6025
+ 6030 6028
= 6394 1
+ 6178 6025
+ 6184 6028
= 6397 6192
refl 6396
law 6399
subst 6398 6025 6296 6355 6400
+ 1 6028
= 6394 6402
refl 6393
law 6404
subst 6403 5012 6178 6224 6405
subst 6395 6396 6364 6401 6406
* 5011 25
+ 6030 5073
= 6408 6409
spec 6116 5 6117
spec 6410 116 6411
subst 6392 6393 6364 6407 6412
= 6011 5073
spec 3155 5 3156
refl 6018
law 6416
subst 6414 139 642 6415 6417
subst 6389 6390 6364 6413 6418
refl 6019
law 6420
subst 6388 6018 6364 6419 6421
subst 6024 6365 6298 6387 6422
subst 6024 6298 6027 6363 6423
subst 6024 6027 6021 6295 6424
mp 6022 6023 6425
intro 6426
mp 6016 6017 6427
intro 6428
mp 6010 1173 6429
intro 6430
gen 6431
mp 5990 1173 6432
intro 6433
dne 6434
mp 6001 1173 6435
intro 6436
gen 6437
mp 5993 1173 6438
intro 6439
dne 6440
mp 5875 1173 6441
intro 6442
gen 6443
mp 597 1173 6444
intro 6445
dne 6446
mp 5868 1173 6447
intro 6448
gen 6449
mp 600 1173 6450
intro 6451
dne 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 683 5987 6459
intro 6460
imp 1755 532
imp 125 6462
spec 218 5 1173
spec 6463 1 6464
+ 5 131
= 511 6466
imp 6467 83
all 6468
imp 6469 83
imp 6470 125
imp 677 6471
+ 5 490
= 173 6473
imp 6474 83
all 6475
imp 6476 83
imp 6477 112
imp 4658 6478
all 6479
spec 650 17 1173
spec 6480 5 6481
spec 6472 1 6482
mp 471 6483 1173
= 117 642
imp 6485 83
all 6486
imp 6487 83
imp 2235 1768
imp 2496 6489
spec 1999 17 2000
spec 6490 42 6491
mp 655 6492 1173
spec 6486 1 1173
mp 4061 6494 6125
intro 6495
mp 6488 6493 6496
mp 646 6484 6497
mp 112 6465 6498
= 7 583
imp 6500 83
all 6501
imp 6502 83
= 173 6466
imp 6504 83
all 6505
imp 6506 83
imp 6507 112
imp 670 6508
spec 6480 1 6481
spec 6509 5 6510
+ 131 584
= 4794 6512
imp 6513 83
all 6514
imp 6515 83
imp 6516 83
all 6517
imp 6518 83
imp 677 6519
= 5678 4642
imp 6521 83
all 6522
imp 6523 83
imp 6524 83
all 6525
imp 6526 83
imp 4658 6527
all 6528
spec 483 17 1173
spec 6529 5 6530
spec 6520 1 6531
mp 471 6532 1173
mp 480 6511 6533
= 117 583
imp 6535 83
all 6536
imp 6537 83
imp 2235 190
imp 4607 6539
+ 5 17
spec 2791 17 2793
spec 6540 6541 6542
mp 269 6543 1173
= 18 6541
spec 6536 5 1173
spec 6123 5 6124
mp 6545 6546 6547
intro 6548
mp 6538 6544 6549
mp 6503 6534 6550
mp 208 6499 6551
intro 6552
intro 6553
intro 6554
gen 6555
gen 6556
gen 6557
mp 661 6461 6558
intro 6559
+ 642 1
= 6561 17
imp 6562 83
all 6563
imp 6564 83
= 511 580
imp 6566 83
all 6567
imp 6568 83
+ 580 1
= 6570 5
imp 6571 83
all 6572
imp 6573 83
imp 6574 1768
imp 6569 6575
spec 1999 42 2000
spec 6576 5 6577
mp 646 6578 1173
imp 190 6574
imp 670 6580
+ 17 490
+ 6582 1
= 6583 5
imp 6584 83
all 6585
imp 6586 83
imp 190 6587
imp 4658 6588
all 6589
spec 640 17 1173
spec 6590 1 6591
spec 6581 5 6592
mp 480 6593 6533
mp 204 2701 1173
mp 352 6594 6595
mp 6565 6579 6596
mp 2705 2706 6597
intro 6598
dne 6599
intro 6600
intro 6601
gen 6602
gen 6603
gen 6604
mp 651 6560 6605
intro 6606
= 117 247
imp 6608 83
all 6609
imp 6610 83
imp 1768 125
imp 6611 6612
= 132 17
imp 6614 83
all 6615
imp 6616 83
imp 112 2235
imp 6617 6618
all 6619
spec 129 5 1173
spec 6620 6 6621
spec 6613 1 6622
mp 3413 6623 3427
mp 190 6624 1173
+ 116 131
+ 6626 1
= 6627 17
imp 6628 83
all 6629
imp 6630 83
= 163 17
imp 6632 83
all 6633
imp 6634 83
= 6627 139
imp 6636 83
all 6637
imp 6638 83
+ 131 490
+ 6640 1
= 6641 137
imp 6642 83
all 6643
imp 6644 83
= 138 5
imp 6646 83
all 6647
imp 6648 83
= 6641 5
imp 6650 83
all 6651
imp 6652 83
imp 6649 6653
imp 6645 6654
+ 490 747
+ 6656 1
= 6657 17
imp 6658 83
all 6659
imp 6660 83
= 6657 5
imp 6662 83
all 6663
imp 6664 83
imp 112 6665
imp 6661 6666
all 6667
spec 129 583 1173
spec 6668 25 6669
spec 6655 5 6670
= 2212 5
imp 6672 83
all 6673
imp 6674 83
+ 131 5
= 6641 6676
imp 6677 83
all 6678
imp 6679 83
imp 6675 6680
imp 2311 6681
+ 490 17
+ 6683 1
+ 490 5
= 6684 6685
imp 6686 83
all 6687
imp 6688 83
imp 112 6689
imp 2321 6690
all 6691
+ 747 17
+ 6693 1
= 6694 139
imp 6695 83
all 6696
imp 6697 83
imp 112 6698
imp 2333 6699
all 6700
all 6701
spec 148 17 1173
spec 6702 17 6703
spec 6692 116 6704
spec 6682 1 6705
mp 2307 6706 2348
= 584 5
imp 6708 83
all 6709
imp 6710 83
imp 196 6675
imp 6711 6712
spec 578 116 1173
spec 6713 1 6714
+ 137 584
= 593 6716
imp 6717 83
all 6718
imp 6719 83
imp 6720 83
all 6721
imp 6722 83
imp 6723 5112
imp 5112 6723
imp 6725 83
imp 6724 6726
+ 6683 750
= 749 6728
imp 6729 83
all 6730
imp 6731 83
imp 6732 83
all 6733
imp 6734 83
imp 6735 6711
imp 6711 6735
imp 6737 83
imp 6736 6738
imp 6739 83
+ 615 5014
= 5686 6741
imp 6742 83
all 6743
imp 6744 83
imp 6745 83
all 6746
imp 6747 83
= 750 5
imp 6749 83
all 6750
imp 6751 83
imp 6748 6752
imp 6752 6748
imp 6754 83
imp 6753 6755
imp 6756 83
all 6757
spec 630 116 1173
spec 6758 17 6759
spec 6740 1 6760
mp 6724 1173 1173
intro 6762
intro 6763
mp 6727 6761 6764
intro 6765
dne 6766
= 1 139
refl 25
law 6769
subst 6768 25 5 1173 6770
subst 5533 5 25 6771 1173
mp 6723 6767 6772
mp 5112 6715 6773
mp 196 6774 1173
mp 2235 6707 6775
mp 6639 6671 6776
= 139 1
imp 6778 6649
spec 114 25 1173
spec 6779 5 6780
mp 109 6781 1173
mp 6635 6777 6782
intro 6783
= 116 1
imp 6785 83
imp 1864 6786
spec 193 17 1173
spec 6787 5 6788
mp 1905 6789 1173
= 3161 1
= 3161 117
subst 375 1 0 1173 2099
refl 4067
law 6794
subst 6792 0 1 6793 6795
subst 6791 25 5 1173 6796
= 1 3161
subst 6798 4067 17 5912 6795
subst 6785 4067 5 6797 6799
mp 37 6790 6800
intro 6801
mp 196 6784 6802
mp 6631 1173 6803
intro 6804
gen 6805
mp 111 6625 6806
intro 6807
dne 6808
intro 6809
intro 6810
gen 6811
gen 6812
gen 6813
mp 641 6607 6814
intro 6815
imp 5119 5112
spec 459 17 1173
spec 6817 1 6818
+ 615 461
+ 3161 463
= 6820 6821
imp 6822 83
all 6823
imp 6824 83
imp 6825 83
all 6826
imp 6827 83
+ 583 581
+ 4067 584
= 6829 6830
imp 6831 83
all 6832
imp 6833 83
imp 6834 83
all 6835
imp 6836 83
= 662 4914
imp 6838 83
all 6839
imp 6840 83
imp 6841 83
all 6842
imp 6843 83
imp 6837 6844
+ 580 748
+ 583 750
= 6846 6847
imp 6848 83
all 6849
imp 6850 83
imp 6851 83
all 6852
imp 6853 83
imp 6854 4649
all 6855
+ 580 5012
+ 583 5014
= 6857 6858
imp 6859 83
all 6860
imp 6861 83
imp 6862 83
all 6863
imp 6864 83
= 5495 5694
imp 6866 83
all 6867
imp 6868 83
imp 6869 83
all 6870
imp 6871 83
imp 6865 6872
all 6873
all 6874
spec 605 17 1173
spec 6875 1 6876
spec 6856 0 6877
spec 6845 5 6878
+ 131 116
+ 6880 581
= 6881 663
imp 6882 83
all 6883
imp 6884 83
imp 6885 83
all 6886
imp 6887 83
= 1 4067
refl 2809
law 6890
subst 6889 2809 5 4071 6891
refl 8
law 6893
spec 6520 8 6531
mp 623 6895 1173
subst 6519 8 8 6894 6896
subst 6888 5 2809 6892 6897
mp 6828 6879 6898
mp 4782 6819 6899
intro 6900
mp 624 1173 6901
= 6820 473
imp 6903 83
all 6904
imp 6905 83
imp 6906 83
all 6907
imp 6908 83
+ 6880 584
= 4794 6910
imp 6911 83
all 6912
imp 6913 83
imp 6914 83
all 6915
imp 6916 83
imp 6888 6917
spec 6529 8 6530
spec 6918 5 6919
+ 3163 584
= 4794 6921
imp 6922 83
all 6923
imp 6924 83
imp 6925 83
all 6926
imp 6927 83
imp 6844 6837
imp 4649 6854
all 6930
imp 6872 6865
all 6932
all 6933
spec 610 17 1173
spec 6934 1 6935
spec 6931 0 6936
spec 6929 5 6937
spec 5120 1 5121
mp 434 6939 1173
mp 4782 6938 6940
subst 6928 8 8 6894 6941
subst 6888 2809 5 4071 6942
mp 6909 6920 6943
intro 6944
mp 625 6902 6945
intro 6946
gen 6947
gen 6948
gen 6949
mp 631 6816 6950
intro 6951
= 462 4775
imp 6953 83
all 6954
imp 6955 83
imp 6956 83
all 6957
imp 6958 83
* 116 0
+ 17 6960
= 6961 446
imp 6962 83
all 6963
imp 6964 83
spec 6957 0 1173
= 5968 4496
spec 6963 1 1173
= 6961 1
= 152 1
+ 0 152
= 1 6971
= 6971 1
+ 0 2066
spec 3 2066 1173
= 6971 2
spec 1593 1 1594
refl 4496
law 6978
subst 6976 70 2066 6977 6979
subst 6973 6974 2066 6975 6980
subst 6972 4496 2066 6981 6979
subst 6970 2066 4496 6982 6977
= 1 152
refl 70
law 6985
subst 6984 70 5 1173 6986
subst 532 70 4496 6983 6987
= 6961 25
mul0 17
law 6990
refl 5968
law 6992
subst 6989 5198 0 6991 6993
subst 6969 2809 5 4071 6994
subst 6969 5 4496 6988 6995
mp 6967 6968 6996
intro 6997
mp 6965 6966 6998
intro 6999
mp 6959 1173 7000
intro 7001
gen 7002
mp 456 1173 7003
intro 7004
dne 7005
intro 7006
gen 7007
gen 7008
mp 614 6952 7009
intro 7010
+ 116 490
+ 7012 748
+ 6626 750
= 7013 7014
imp 7015 83
all 7016
imp 7017 83
imp 7018 83
all 7019
imp 7020 83
+ 131 747
+ 7022 5012
+ 6640 5014
= 7023 7024
imp 7025 83
all 7026
imp 7027 83
imp 7028 83
all 7029
imp 7030 83
+ 7012 2334
= 7032 7014
imp 7033 83
all 7034
imp 7035 83
spec 7029 5 1173
spec 7034 1 1173
= 7032 1
+ 17 593
+ 490 2334
+ 116 7041
= 7042 1
+ 17 594
+ 116 4641
= 7045 1
* 1 490
+ 7047 583
+ 6626 748
= 1 7049
= 7049 1
+ 583 7047
* 5 747
+ 6626 7053
= 7054 1
+ 7047 116
+ 17 7056
+ 7053 1
+ 116 7058
+ 7053 117
= 7059 7060
+ 131 8
+ 5 132
= 7062 7063
all 7064
spec 34 17 1173
spec 7065 7047 7066
spec 7061 116 7067
+ 116 7047
+ 17 7069
+ 131 7053
+ 116 7071
= 7072 117
spec 3155 7047 3156
refl 7070
law 7075
subst 7073 7069 7056 7074 7076
+ 116 132
= 6627 7078
+ 6676 1
= 7080 7062
all 7081
spec 23 17 1173
spec 7082 116 7083
spec 7079 7047 7084
subst 7055 7070 7057 7077 7085
subst 7055 7057 7048 7068 7086
= 7049 6627
* 1 747
= 750 7089
spec 66 490 1173
spec 7090 1 7091
refl 585
law 7093
subst 7088 584 7047 7092 7094
subst 7051 7052 7048 7087 7095
subst 7050 585 7048 7096 7094
= 7045 117
= 4641 1
= 4641 132
refl 594
law 7101
subst 7100 584 7047 7092 7102
subst 7099 7069 7056 7074 7103
refl 7044
law 7105
subst 7098 594 7056 7104 7106
subst 7046 7057 7048 7068 7107
subst 7046 7048 585 7097 7108
= 7042 117
refl 7040
law 7111
subst 7110 593 594 1173 7112
subst 7043 7044 585 7109 7113
* 5 490
+ 7115 580
= 1 7042
+ 7115 131
+ 17 7118
* 17 747
+ 7120 1
+ 116 7121
+ 7120 117
= 7122 7123
spec 7065 7115 7066
spec 7124 131 7125
= 7041 1
+ 131 7115
spec 6068 7115 6069
= 7041 2212
spec 7090 5 7091
refl 593
law 7132
subst 7130 581 7115 7131 7133
subst 7127 7128 7118 7129 7134
subst 7110 593 7118 7135 7112
subst 7043 7119 7116 7126 7136
subst 7117 7040 7116 7137 7112
+ 580 7115
+ 7012 7120
= 7140 1
+ 17 7128
+ 490 7120
+ 116 7143
= 7144 117
refl 7142
law 7146
subst 7145 7128 7118 7129 7147
+ 7012 1
+ 116 2212
= 7149 7150
spec 7082 131 7083
spec 7151 7115 7152
subst 7141 7142 7119 7148 7153
subst 7141 7119 7116 7126 7154
= 7032 7149
refl 582
law 7157
subst 7156 581 7115 7131 7158
subst 7039 7139 7116 7155 7159
subst 7039 7116 7040 7138 7160
subst 7039 7040 585 7114 7161
mp 586 7038 7162
intro 7163
mp 7036 7037 7164
intro 7165
mp 7031 1173 7166
intro 7167
gen 7168
mp 597 1173 7169
intro 7170
dne 7171
mp 7021 1173 7172
intro 7173
gen 7174
mp 600 1173 7175
intro 7176
dne 7177
intro 7178
gen 7179
gen 7180
gen 7181
gen 7182
mp 611 7011 7183
intro 7184
= 7041 751
imp 7186 83
all 7187
imp 7188 83
spec 5643 5 1173
spec 7187 1 1173
= 7040 7044
+ 1 7041
+ 1 4641
= 7193 7194
= 7041 4641
imp 7195 7196
+ 1 6026
= 7198 13
= 6026 5
imp 7199 7200
all 7201
spec 46 593 1173
spec 7202 594 7203
spec 7197 17 7204
= 1 7045
subst 7206 7044 7048 7108 7106
subst 7051 7048 7044 7207 7096
subst 7039 585 7044 7208 1173
= 1 7032
subst 7210 582 7116 7160 7158
subst 7043 7116 582 7211 7137
subst 7043 582 7044 7209 7212
mp 7192 7205 7213
mp 595 7191 7214
intro 7215
mp 7189 7190 7216
intro 7217
mp 5645 1173 7218
intro 7219
gen 7220
mp 588 1173 7221
intro 7222
dne 7223
mp 758 1173 7224
intro 7225
gen 7226
mp 591 1173 7227
intro 7228
dne 7229
intro 7230
gen 7231
gen 7232
gen 7233
gen 7234
mp 606 7185 7235
intro 7236
+ 152 1
= 7238 17
imp 7239 83
all 7240
imp 7241 83
= 117 152
imp 7243 83
all 7244
imp 7245 83
= 132 150
imp 7247 83
all 7248
imp 7249 83
= 151 5
imp 7251 83
all 7252
imp 7253 83
imp 7254 2235
imp 7250 7255
= 2212 17
imp 7257 83
all 7258
imp 7259 83
imp 112 6675
imp 7260 7261
all 7262
spec 129 17 1173
spec 7263 70 7264
spec 7256 5 7265
= 132 461
imp 7267 83
all 7268
imp 7269 83
imp 239 7270
spec 574 17 1173
spec 7271 1 7272
mp 195 1173 2087
intro 7274
mp 1503 2060 7275
mp 239 7273 7276
mp 7246 7266 7277
imp 6970 7254
spec 114 70 1173
spec 7279 5 7280
mp 454 7281 1173
mp 7242 7278 7282
intro 7283
= 152 329
subst 7285 1 0 1173 6986
subst 6970 5198 0 6991 7286
subst 532 70 0 7287 6987
mp 285 1173 7288
intro 7289
mp 196 7284 7290
mp 121 1173 7291
intro 7292
gen 7293
mp 456 1173 7294
intro 7295
dne 7296
intro 7297
intro 7298
gen 7299
gen 7300
mp 579 7237 7301
intro 7302
* 17 51
+ 7304 1
= 7305 69
imp 7306 83
all 7307
imp 7308 83
= 25 7304
imp 7310 83
all 7311
imp 7312 83
* 116 51
= 117 7314
imp 7315 83
all 7316
imp 7317 83
+ 7314 1
= 7319 5
imp 7320 83
all 7321
imp 7322 83
imp 7323 125
imp 7318 7324
spec 6620 3480 6621
spec 7325 59 7326
= 5 3480
imp 532 125
spec 114 5 1173
spec 7329 3480 7330
= 1 7304
refl 3480
law 7333
subst 7332 3480 5 2101 7334
mp 7328 7331 7335
mp 7313 7327 7336
= 7319 152
imp 7338 83
all 7339
imp 7340 83
imp 239 7341
imp 2307 7342
= 151 461
imp 7344 83
all 7345
imp 7346 83
imp 112 7347
imp 2311 7348
all 7349
spec 2226 5 2227
spec 7350 51 7351
spec 7343 1 7352
mp 2186 7353 2246
mp 239 7354 1173
mp 7309 7337 7355
intro 7356
gen 7357
gen 7358
mp 575 7303 7359
intro 7360
= 7238 131
imp 7362 83
imp 294 7363
imp 7364 83
imp 7365 83
all 7366
imp 7367 83
imp 290 7368
imp 7369 83
imp 4847 7370
imp 7371 83
imp 7372 83
all 7373
imp 3801 83
imp 269 7375
imp 7376 83
imp 7377 83
all 7378
imp 7379 83
imp 317 7380
imp 7381 83
imp 313 7382
imp 7383 83
imp 7384 83
all 7385
imp 7386 83
spec 325 17 1173
spec 7387 5 7388
= 462 4807
imp 7390 83
all 7391
imp 7392 83
imp 7393 83
all 7394
imp 7395 83
spec 7394 1 1173
+ 116 5198
= 5969 7398
spec 559 0 1173
= 445 1
+ 152 17
= 7402 1
+ 131 6960
= 1 7404
= 7404 1
= 7404 132
refl 7398
law 7408
subst 7407 5198 0 6991 7409
subst 7406 3161 116 3167 7410
subst 7405 7398 116 7411 7409
= 151 490
imp 7413 83
imp 525 7414
imp 7415 83
imp 7416 83
all 7417
imp 7418 83
imp 4871 7419
imp 7420 83
imp 5168 7421
imp 7422 83
imp 4866 3760
= 4872 490
imp 7425 83
all 7426
imp 7427 83
imp 7428 83
imp 294 7429
imp 7430 83
imp 4871 7431
imp 7432 83
imp 7424 7433
imp 7434 83
imp 7435 7362
imp 7423 7436
imp 711 285
= 2218 747
imp 7439 83
imp 4998 7440
imp 7441 83
imp 7442 83
all 7443
imp 7444 83
imp 717 7445
imp 7446 83
imp 7438 7447
imp 7448 83
imp 711 3788
= 735 747
imp 7451 83
all 7452
imp 7453 83
imp 7454 83
imp 525 7455
imp 7456 83
imp 717 7457
imp 7458 83
imp 7450 7459
imp 7460 83
imp 7461 527
imp 7449 7462
all 7463
= 296 3091
imp 7465 83
imp 294 7466
imp 7467 83
imp 7468 83
all 7469
imp 7470 83
imp 290 7471
imp 7472 83
imp 286 7473
imp 7474 83
= 1 747
imp 284 7476
= 330 3091
imp 7478 83
all 7479
imp 7480 83
imp 7481 83
imp 269 7482
imp 7483 83
imp 290 7484
imp 7485 83
imp 7477 7486
imp 7487 83
= 270 747
imp 7488 7489
imp 7475 7490
all 7491
all 7492
spec 555 116 1173
spec 7493 17 7494
spec 7464 1 7495
spec 7437 5 7496
mp 7372 7497 1173
mp 783 7498 1173
subst 7403 116 7398 7412 7499
+ 2066 5
= 1 7402
= 7402 42
refl 353
law 7504
subst 7503 70 2066 6977 7505
subst 7502 353 7501 7506 7505
+ 5 2066
spec 4061 2066 4062
= 445 25
refl 5969
law 7511
subst 7510 70 2066 6977 7512
subst 7401 7508 7501 7509 7513
subst 7401 7501 353 7507 7514
subst 7401 353 7398 7500 7515
mp 7399 7400 7516
intro 7517
mp 561 7397 7518
intro 7519
mp 7396 1173 7520
intro 7521
gen 7522
mp 7374 7389 7523
intro 7524
dne 7525
intro 7526
gen 7527
gen 7528
gen 7529
mp 568 7361 7530
intro 7531
imp 4866 284
= 2156 490
imp 7534 83
imp 525 7535
imp 7536 83
imp 7537 83
all 7538
imp 7539 83
imp 4871 7540
imp 7541 83
imp 7533 7542
imp 7543 83
imp 7435 300
imp 7544 7545
imp 4871 7546
imp 7461 530
imp 7449 7548
imp 717 7549
all 7550
imp 7489 83
imp 269 7552
imp 7553 83
imp 7488 7554
imp 7475 7555
imp 290 7556
all 7557
all 7558
spec 549 116 1173
spec 7559 17 7560
spec 7551 5 7561
spec 7547 1 7562
mp 290 7563 5460
mp 307 7564 1173
mp 341 7565 1173
mp 271 1173 1173
intro 7567
intro 7568
mp 273 7566 7569
intro 7570
dne 7571
mp 271 1173 7572
intro 7573
+ 295 5
= 7575 1
spec 3 1 1173
= 7575 13
= 295 2066
subst 7579 17 0 1173 1582
subst 1546 694 0 5921 7580
refl 270
law 7582
subst 7578 69 0 7581 7583
subst 7576 2 1 7577 7584
subst 7576 1 116 5471 7585
mp 271 1173 7586
intro 7587
mp 1485 7574 7588
intro 7589
dne 7590
intro 7591
intro 7592
gen 7593
gen 7594
gen 7595
gen 7596
mp 556 7532 7597
intro 7598
mp 304 1173 1173
intro 7600
intro 7601
mp 306 1173 7602
intro 7603
dne 7604
mp 290 7605 1173
= 7575 131
imp 7607 83
imp 4607 7608
imp 7609 83
* 490 131
+ 7611 1
= 7612 747
imp 7613 83
imp 4998 7614
imp 7615 83
imp 2092 83
imp 6785 7617
+ 516 5
= 7619 490
imp 7620 83
imp 721 7621
imp 7622 83
+ 7611 17
= 7624 747
imp 7625 83
imp 5507 7626
imp 7627 83
imp 5257 5307
imp 7628 7629
= 489 3091
imp 7631 83
all 7632
imp 7633 83
* 747 490
+ 7635 116
= 7636 3091
imp 7637 83
imp 7634 7638
imp 7639 83
= 490 5
imp 7641 6786
imp 7642 83
imp 5278 7643
imp 7640 7644
all 7645
* 3091 747
+ 7647 17
= 7648 5011
imp 7649 83
imp 5289 7650
imp 7651 83
= 747 5
imp 7653 533
imp 7654 83
imp 5304 7655
imp 7652 7656
all 7657
all 7658
spec 5336 116 5353
spec 7659 5 7660
spec 7646 1 7661
spec 7630 17 7662
mp 7623 7663 1173
mp 5232 7664 1173
mp 2092 1173 1173
intro 7666
intro 7667
mp 7618 7665 7668
intro 7669
dne 7670
subst 7616 5 17 7671 1173
intro 7672
mp 5232 7673 5369
mp 521 1173 7674
intro 7675
gen 7676
mp 5225 1173 7677
intro 7678
dne 7679
intro 7680
mp 5226 7681 5383
intro 7682
mp 4607 7683 5391
intro 7684
mp 4871 5404 1173
mp 5229 7685 7686
intro 7687
mp 297 1173 1173
intro 7689
intro 7690
mp 299 1173 7691
intro 7692
dne 7693
mp 297 7688 7694
intro 7695
mp 294 1173 1173
intro 7697
intro 7698
mp 299 1173 7699
intro 7700
dne 7701
mp 294 7696 7702
intro 7703
mp 300 7704 1173
mp 7610 1173 7705
intro 7706
gen 7707
mp 302 7606 7708
intro 7709
dne 7710
intro 7711
intro 7712
intro 7713
gen 7714
gen 7715
gen 7716
gen 7717
mp 550 7599 7718
intro 7719
= 490 197
imp 7721 83
all 7722
spec 240 131 1173
spec 4738 131 4739
mp 4732 7725 4749
intro 5367
intro 7727
mp 520 1173 7728
intro 7729
dne 7730
mp 515 7726 7731
mp 717 7724 7732
= 131 17
imp 531 83
imp 7734 7735
imp 7736 83
= 489 6
imp 7738 83
all 7739
imp 7740 83
* 197 131
+ 7742 116
= 7743 747
imp 7744 83
imp 7741 7745
imp 7746 83
* 197 17
+ 7748 5
= 7749 747
imp 7750 83
imp 177 7751
imp 7752 83
= 117 490
imp 7754 83
all 7755
imp 7756 83
= 2329 5
imp 7758 83
all 7759
imp 7760 83
= 8 747
imp 7762 83
all 7763
imp 7764 83
imp 7765 5279
imp 7761 7766
spec 218 131 1173
spec 7767 17 7768
* 6 116
+ 7770 17
= 7771 3091
+ 58 131
= 7773 3091
imp 7774 2240
imp 7772 7775
imp 1994 7776
= 489 247
imp 7778 83
all 7779
imp 7780 83
* 172 5
+ 7782 116
= 7783 5011
* 172 1
+ 7785 490
= 7786 5011
imp 7787 208
imp 7784 7788
imp 7781 7789
all 7790
= 1791 488
imp 7792 83
all 7793
imp 7794 83
+ 2936 131
= 7796 5312
+ 252 17
= 7798 5312
imp 7799 208
imp 7797 7800
imp 7795 7801
all 7802
all 7803
= 497 5337
= 500 5337
imp 7806 208
imp 7805 7807
imp 495 7808
all 7809
all 7810
all 7811
v n11
= 497 7813
= 500 7813
imp 7815 208
imp 7814 7816
imp 495 7817
all 7818
all 7819
all 7820
all 7821
spec 509 747 1173
spec 7822 1 7823
spec 7812 5 7824
spec 7804 116 7825
spec 7791 17 7826
spec 7777 131 7827
mp 177 7828 1173
mp 7750 7829 1173
mp 7744 7830 1173
mp 2216 7769 7831
= 1791 172
imp 7833 83
all 7834
imp 7835 83
* 6 490
+ 7837 131
= 7838 3091
+ 58 17
= 7840 3091
imp 7841 7765
imp 7839 7842
imp 7836 7843
= 1809 247
imp 7845 83
all 7846
imp 7847 83
+ 7782 490
= 7849 5011
+ 7785 116
= 7851 5011
imp 7852 208
imp 7850 7853
imp 7848 7854
all 7855
= 3217 488
imp 7857 83
all 7858
imp 7859 83
+ 2936 747
= 7861 5312
imp 7862 7800
imp 7860 7863
all 7864
all 7865
spec 7812 116 7824
spec 7866 5 7867
spec 7856 131 7868
spec 7844 17 7869
mp 7741 7870 1173
mp 7744 7871 1173
mp 7750 7872 1173
mp 7757 7832 7873
mp 7734 1173 7874
+ 7742 5
= 7743 7876
= 3154 42
imp 7878 7734
= 6067 13
imp 7880 7641
all 7881
spec 46 116 1173
spec 7882 5 7883
spec 7879 7742 7884
= 7838 1
= 3091 1
= 7771 7840
refl 131
law 7889
subst 3788 131 17 7874 7890
refl 7749
law 7892
subst 7888 17 131 7891 7893
= 1 7771
subst 7895 7749 747 1173 7893
subst 7887 7749 7876 7894 7896
subst 7886 747 7876 7897 1173
mp 7877 7885 7898
mp 531 7875 7899
intro 7900
intro 7901
mp 7750 1173 1173
intro 7903
intro 7904
mp 7752 1173 7905
intro 7906
dne 7907
mp 7750 7902 7908
intro 7909
mp 177 1173 1173
intro 7911
intro 7912
mp 7752 1173 7913
intro 7914
dne 7915
mp 177 7910 7916
intro 7917
+ 1592 17
= 7919 3091
imp 7920 83
imp 1768 7921
imp 7922 83
subst 7923 490 197 1173 1173
mp 7753 7918 7924
intro 7925
mp 7744 1173 1173
intro 7927
intro 7928
mp 7746 1173 7929
intro 7930
dne 7931
mp 7744 7926 7932
intro 7933
mp 7741 1173 1173
intro 7935
intro 7936
mp 7746 1173 7937
intro 7938
dne 7939
mp 7741 7934 7940
intro 7941
+ 7047 131
= 7943 3091
imp 7944 83
imp 1805 7945
imp 7946 83
subst 7947 490 197 1173 1173
mp 7747 7942 7948
mp 7737 1173 7949
intro 7950
gen 7951
mp 7723 7733 7952
intro 7953
dne 7954
intro 7955
intro 7956
gen 7957
gen 7958
gen 7959
gen 7960
gen 7961
gen 7962
mp 543 7720 7963
intro 7964
+ 1875 131
s 7966
+ 7967 1
= 7968 7966
imp 7969 83
all 7970
imp 7971 83
spec 185 497 1173
* 491 5
+ 7974 116
+ 7975 1
= 7976 7966
imp 7977 83
all 7978
imp 7979 83
= 7968 7975
imp 7981 83
all 7982
imp 7983 83
* 1808 116
+ 7985 490
s 7986
+ 7987 1
+ 1888 131
= 7988 7989
imp 7990 83
all 7991
imp 7992 83
+ 7989 1
= 7994 5
imp 7995 83
all 7996
imp 7997 83
= 7988 5
imp 7999 83
all 8000
imp 8001 83
imp 7998 8002
imp 7993 8003
* 3216 131
+ 8005 747
s 8006
+ 8007 1
= 8008 17
imp 8009 83
all 8010
imp 8011 83
= 8008 5
imp 8013 83
all 8014
imp 8015 83
imp 112 8016
imp 8012 8017
all 8018
s 497
spec 129 8020 1173
spec 8019 500 8021
spec 8004 497 8022
+ 1875 491
+ 8024 1
= 8025 7975
imp 8026 83
all 8027
imp 8028 83
= 7968 8024
imp 8030 83
all 8031
imp 8032 83
+ 7985 1808
= 7988 8034
imp 8035 83
all 8036
imp 8037 83
+ 8034 1
= 8039 5
imp 8040 83
all 8041
imp 8042 83
imp 8043 8002
imp 8038 8044
+ 496 488
spec 8019 8046 8021
spec 8045 500 8047
+ 1875 488
+ 8049 1
= 8050 8024
imp 8051 83
all 8052
imp 8053 83
= 7968 8049
imp 8055 83
all 8056
imp 8057 83
+ 7985 491
= 7988 8059
imp 8060 83
all 8061
imp 8062 83
+ 8059 1
= 8064 5
imp 8065 83
all 8066
imp 8067 83
imp 8068 8002
imp 8063 8069
+ 496 247
spec 8019 8071 8021
spec 8070 8046 8072
= 8020 8071
= 7967 1
imp 8075 8002
spec 114 8020 1173
spec 8076 8071 8077
= 1 8049
addS 496 116
law 8080
refl 8071
law 8082
subst 8079 8071 8020 8081 8083
mp 8074 8078 8084
mp 8058 8073 8085
= 1876 1875
imp 8087 83
all 8088
imp 8089 83
+ 7985 1
= 8091 7985
imp 8092 83
all 8093
imp 8094 83
+ 7985 5
= 8064 8096
imp 8097 83
all 8098
imp 8099 83
imp 1805 8100
imp 8095 8101
+ 8005 1
= 8103 8005
imp 8104 83
all 8105
imp 8106 83
+ 8005 17
+ 8108 1
+ 8005 5
= 8109 8110
imp 8111 83
all 8112
imp 8113 83
imp 112 8114
imp 8107 8115
all 8116
s 5011
* 8118 490
+ 8119 1
= 8120 116
imp 8121 83
all 8122
imp 8123 83
+ 8119 17
+ 8125 1
= 8126 139
imp 8127 83
all 8128
imp 8129 83
imp 112 8130
imp 8124 8131
all 8132
all 8133
spec 148 496 1173
spec 8134 496 8135
spec 8117 247 8136
spec 8102 488 8137
spec 96 496 1173
mp 8090 8138 8139
mp 495 8140 1173
mp 8054 8086 8141
mp 8033 8048 8142
+ 7974 1
= 8144 7975
imp 8145 83
all 8146
imp 8147 83
= 8025 7974
imp 8149 83
all 8150
imp 8151 83
= 8039 1888
imp 8153 83
all 8154
imp 8155 83
= 1889 5
imp 8157 83
all 8158
imp 8159 83
imp 8160 8043
imp 8156 8161
+ 8005 3216
+ 8163 1
= 8164 17
imp 8165 83
all 8166
imp 8167 83
= 8164 5
imp 8169 83
all 8170
imp 8171 83
imp 112 8172
imp 8168 8173
all 8174
spec 129 8046 1173
spec 8175 499 8176
spec 8162 500 8177
* 491 172
+ 8179 1
= 8180 7974
imp 8181 83
all 8182
imp 8183 83
= 8025 8179
imp 8185 83
all 8186
imp 8187 83
* 1808 247
= 8039 8189
imp 8190 83
all 8191
imp 8192 83
+ 8189 1
= 8194 5
imp 8195 83
all 8196
imp 8197 83
imp 8198 8043
imp 8193 8199
* 488 6
spec 8175 8201 8176
spec 8200 499 8202
= 8046 8201
= 8024 1
imp 8205 8043
spec 114 8046 1173
spec 8206 8201 8207
= 1 8179
mulS 488 5
law 8210
refl 8201
law 8212
subst 8209 8201 8046 8211 8213
mp 8204 8208 8214
mp 8188 8203 8215
= 1791 491
imp 8217 83
all 8218
imp 8219 83
= 1809 1808
imp 8221 83
all 8222
imp 8223 83
* 1808 5
= 8194 8225
imp 8226 83
all 8227
imp 8228 83
imp 1768 8229
imp 8224 8230
= 3217 3216
imp 8232 83
all 8233
imp 8234 83
* 3216 5
= 3223 8236
imp 8237 83
all 8238
imp 8239 83
imp 112 8240
imp 8235 8241
all 8242
+ 8118 1
= 8244 116
imp 8245 83
all 8246
imp 8247 83
* 8118 17
+ 8249 1
= 8250 152
imp 8251 83
all 8252
imp 8253 83
imp 112 8254
imp 8248 8255
all 8256
all 8257
spec 161 488 1173
spec 8258 488 8259
spec 8243 6 8260
spec 8231 1 8261
spec 96 488 1173
mp 8220 8262 8263
mp 190 8264 1173
mp 8184 8216 8265
mp 8152 8178 8266
= 500 500
spec 8146 17 1173
refl 500
law 8270
mp 8268 8269 8271
intro 8272
mp 8148 8267 8273
mp 8029 8143 8274
mp 7984 8023 8275
= 500 497
= 7975 1
imp 8278 7998
spec 114 500 1173
spec 8279 497 8280
= 1 7966
refl 497
law 8283
subst 8282 497 490 1173 8284
subst 8278 490 497 8285 1173
mp 8277 8281 8286
mp 7980 8276 8287
mp 7972 7973 8288
intro 8289
mp 190 8290 3619
intro 8291
dne 8292
intro 8293
intro 8294
intro 8295
gen 8296
gen 8297
gen 8298
gen 8299
gen 8300
gen 8301
mp 510 7965 8302
intro 8303
imp 2698 1755
spec 210 5 1173
spec 8305 1 8306
mp 204 8307 1173
mp 208 2571 8308
spec 7329 1 7330
subst 375 1 5 1173 2099
mp 108 8310 8311
mp 112 1173 8312
intro 8313
mp 1021 8309 8314
intro 8315
gen 8316
gen 8317
mp 487 8304 8318
intro 8319
= 662 6512
imp 8321 83
all 8322
imp 8323 83
imp 8324 83
all 8325
imp 8326 83
= 4641 5534
imp 8328 83
all 8329
imp 8330 83
imp 8331 83
all 8332
imp 8333 83
spec 8332 1 1173
= 464 462
spec 8322 5 1173
+ 131 2217
= 1 8338
refl 462
law 8340
subst 8339 462 464 1173 8341
mp 8336 8337 8342
intro 8343
mp 8324 8335 8344
intro 8345
mp 8334 1173 8346
intro 8347
gen 8348
mp 467 1173 8349
intro 8350
dne 8351
mp 8327 1173 8352
intro 8353
gen 8354
mp 470 1173 8355
intro 8356
dne 8357
intro 8358
gen 8359
gen 8360
gen 8361
mp 484 8320 8362
intro 8363
= 463 116
imp 8365 83
all 8366
imp 8367 83
+ 116 150
= 463 8369
imp 8370 83
all 8371
imp 8372 83
= 463 150
imp 8374 83
all 8375
imp 8376 83
= 584 6676
imp 8378 83
all 8379
imp 8380 83
= 584 131
imp 8382 83
all 8383
imp 8384 83
imp 8381 8385
imp 6711 8386
= 750 18
imp 8388 83
all 8389
imp 8390 83
= 750 17
imp 8392 83
all 8393
imp 8394 83
imp 8391 8395
imp 6752 8396
all 8397
spec 443 116 1173
spec 8398 17 8399
spec 8387 152 8400
= 152 152
spec 8375 5 1173
refl 152
law 8404
mp 8402 8403 8405
intro 8406
mp 8377 8401 8407
= 329 445
spec 8371 1 1173
= 461 1
= 1 8369
refl 445
law 8413
subst 8412 445 446 1173 8414
+ 0 461
= 1 8416
= 8416 1
+ 0 1592
spec 3 1592 1173
= 8416 2
spec 2984 1 2985
refl 446
law 8423
subst 8421 329 1592 8422 8424
subst 8418 8419 1592 8420 8425
subst 8417 446 1592 8426 8424
subst 8411 1592 446 8427 8422
subst 8411 446 445 8415 8428
mp 8409 8410 8429
intro 8430
mp 8373 8408 8431
mp 8368 1173 8432
intro 8433
gen 8434
mp 449 1173 8435
intro 8436
dne 8437
mp 426 1173 8438
intro 8439
gen 8440
mp 452 1173 8441
intro 8442
dne 8443
intro 8444
gen 8445
gen 8446
mp 460 8364 8447
intro 8448
= 329 6541
imp 8450 83
all 8451
imp 8452 83
= 463 17
imp 8454 83
all 8455
imp 8456 83
= 463 18
imp 8458 83
all 8459
imp 8460 83
imp 8461 5112
imp 8457 8462
= 584 17
imp 8464 83
all 8465
imp 8466 83
= 584 18
imp 8468 83
all 8469
imp 8470 83
imp 8471 6711
imp 8467 8472
all 8473
spec 438 17 1173
spec 8474 1 8475
spec 8463 5 8476
mp 434 8477 1173
spec 4061 1 4062
subst 5112 8 13 8479 1173
mp 8453 8478 8480
intro 8481
intro 8482
gen 8483
gen 8484
gen 8485
mp 444 8449 8486
intro 8487
= 463 615
imp 8489 83
all 8490
= 584 116
imp 8492 83
all 8493
imp 8494 83
+ 6880 1
= 8496 131
imp 8497 83
all 8498
imp 8499 83
spec 91 131 1173
subst 6752 0 17 2081 8501
intro 8502
= 117 0
imp 8504 83
all 8505
imp 8506 83
spec 421 17 1173
+ 0 131
= 6627 8509
imp 8510 83
all 8511
imp 8512 83
+ 0 5
= 7080 8514
imp 8515 83
all 8516
imp 8517 83
= 132 0
imp 8519 83
all 8520
imp 8521 83
imp 8518 8522
+ 6685 1
= 8524 18
imp 8525 83
all 8526
imp 8527 83
imp 8528 7260
all 8529
spec 170 17 1173
spec 8530 0 8531
spec 8523 116 8532
= 8496 8509
imp 8534 83
all 8535
imp 8536 83
= 6627 6880
imp 8538 83
all 8539
imp 8540 83
+ 490 131
= 6641 8542
imp 8543 83
all 8544
imp 8545 83
+ 8542 1
= 8547 5
imp 8548 83
all 8549
imp 8550 83
imp 8551 6653
imp 8546 8552
+ 0 116
spec 6668 615 6669
spec 8553 8554 8555
= 583 615
= 6626 1
imp 8558 6653
spec 114 583 1173
spec 8559 615 8560
= 1 6880
spec 3155 17 3156
refl 615
law 8564
subst 8562 615 583 8563 8565
mp 8557 8561 8566
mp 8541 8556 8567
= 132 8509
imp 8569 83
all 8570
imp 8571 83
= 8547 490
imp 8573 83
all 8574
imp 8575 83
imp 6675 8551
imp 8576 8577
+ 747 490
+ 8579 1
= 8580 17
imp 8581 83
all 8582
imp 8583 83
= 8580 5
imp 8585 83
all 8586
imp 8587 83
imp 112 8588
imp 8584 8589
all 8590
spec 129 615 1173
spec 8591 116 8592
spec 8578 8554 8593
mp 8500 8594 1173
= 116 8554
imp 5258 6675
spec 114 116 1173
spec 8597 8554 8598
= 1 8509
spec 3 116 1173
refl 8554
law 8602
subst 8600 8554 116 8601 8603
mp 8596 8599 8604
mp 8572 8595 8605
mp 8537 8568 8606
mp 8513 8533 8607
mp 8507 8508 8608
mp 284 8503 8609
intro 8610
= 5253 131
imp 8612 83
all 8613
imp 8614 83
= 8496 581
imp 8616 83
all 8617
imp 8618 83
= 8547 2334
imp 8620 83
all 8621
imp 8622 83
= 2335 5
imp 8624 83
all 8625
imp 8626 83
imp 8627 8551
imp 8623 8628
spec 8591 463 8592
spec 8629 116 8630
= 615 463
= 6880 1
imp 8633 8551
spec 114 615 1173
spec 8634 463 8635
= 1 581
refl 463
law 8638
subst 8637 463 615 1173 8639
mp 8632 8636 8640
mp 8619 8631 8641
= 2218 131
imp 8643 83
all 8644
imp 8645 83
= 5253 2217
imp 8647 83
all 8648
imp 8649 83
= 2335 5268
imp 8651 83
all 8652
imp 8653 83
+ 5268 1
= 8655 5
imp 8656 83
all 8657
imp 8658 83
imp 8659 8627
imp 8654 8660
+ 6025 1
= 8662 17
imp 8663 83
all 8664
imp 8665 83
= 8662 5
imp 8667 83
all 8668
imp 8669 83
imp 112 8670
imp 8666 8671
all 8672
spec 129 463 1173
spec 8673 461 8674
spec 8661 116 8675
= 2329 747
imp 8677 83
all 8678
imp 8679 83
= 2335 748
imp 8681 83
all 8682
imp 8683 83
imp 112 8684
imp 8680 8685
= 6325 3091
imp 8687 83
all 8688
imp 8689 83
+ 6033 1
= 8691 5012
imp 8692 83
all 8693
imp 8694 83
imp 112 8695
imp 8690 8696
all 8697
= 6380 116
imp 8699 83
all 8700
imp 8701 83
+ 6030 1
= 8703 152
imp 8704 83
all 8705
imp 8706 83
imp 112 8707
imp 8702 8708
all 8709
all 8710
spec 161 131 1173
spec 8711 131 8712
spec 8698 1 8713
spec 8686 5 8714
spec 96 131 1173
mp 2321 8715 8716
mp 208 8717 8308
mp 8650 8676 8718
= 461 116
= 2217 1
imp 8721 8659
spec 114 461 1173
spec 8722 116 8723
mp 8720 8724 1173
mp 8646 8719 8725
mp 8615 8642 8726
mp 8500 8611 8727
mp 8495 1173 8728
intro 8729
= 750 131
imp 8731 83
all 8732
imp 8733 83
spec 8732 1 1173
= 6512 6880
+ 1 748
= 8737 3154
= 748 131
imp 8738 8739
+ 1 6033
= 8741 13
= 6033 5
imp 8742 8743
all 8744
spec 46 584 1173
spec 8745 116 8746
spec 8740 131 8747
= 749 1
+ 2217 584
+ 5268 748
= 8751 1
* 490 25
* 747 139
= 8754 1
= 8754 750
refl 8753
law 8757
subst 8756 25 5 1173 8758
subst 8755 581 6880 1173 8759
= 1 8754
* 747 117
+ 5268 750
= 8762 8763
* 3091 8
+ 5012 5014
= 8765 8766
all 8767
spec 74 490 1173
spec 8768 17 8769
spec 8764 1 8770
subst 8761 8753 8750 8771 8758
subst 8752 8753 6880 8760 8772
= 749 8737
= 1 5268
refl 2217
law 8776
subst 8775 2217 131 1173 8777
refl 6512
law 8779
subst 8774 131 2217 8778 8780
subst 8749 8750 6880 8773 8781
mp 8736 8748 8782
mp 8492 8735 8783
intro 8784
mp 8734 1173 8785
intro 8786
gen 8787
mp 111 1173 8788
intro 8789
dne 8790
mp 8495 1173 8791
intro 8792
mp 204 8730 8793
intro 8794
dne 8795
mp 8495 1173 8796
intro 8797
gen 8798
mp 8491 1173 8799
intro 8800
dne 8801
mp 8457 1173 8802
intro 8803
gen 8804
mp 425 1173 8805
intro 8806
dne 8807
intro 8808
intro 8809
gen 8810
gen 8811
gen 8812
mp 439 8488 8813
intro 8814
spec 218 1 1173
spec 217 0 8816
mp 420 8817 1173
mp 101 8818 2059
intro 8819
gen 8820
mp 422 8815 8821
intro 8822
spec 4381 1 1173
subst 347 5 403 1173 2557
= 4150 1
= 4153 1
+ 1 55
= 4156 8
refl 8828
law 8830
subst 8829 55 1 2824 8831
= 4153 3509
refl 1419
law 8834
subst 8833 55 1 2824 8835
subst 8827 8828 403 8832 8836
spec 1420 1 1426
subst 8826 1419 403 8837 8838
= 862 64
subst 8840 373 1285 1363 4326
subst 4247 1418 403 8839 8841
subst 4247 403 5 8825 8842
mp 408 8824 8843
intro 8844
mp 4383 1173 8845
intro 8846
gen 8847
mp 406 1173 8848
intro 8849
dne 8850
intro 8851
mp 412 1173 8852
spec 3857 1 1173
subst 1452 385 5 1173 4326
subst 532 385 403 8842 8855
mp 404 8854 8856
intro 8857
mp 3859 1173 8858
intro 8859
gen 8860
mp 410 1173 8861
intro 8862
dne 8863
intro 8864
mp 413 8853 8865
intro 8866
gen 8867
mp 417 8823 8868
intro 8869
spec 217 51 8816
spec 371 1 1173
spec 370 51 8872
mp 394 1173 1173
intro 8874
intro 8875
mp 396 1173 8876
intro 8877
dne 8878
spec 245 51 1173
mp 380 8879 8880
mp 384 1173 1173
intro 8882
intro 8883
mp 392 8881 8884
intro 8885
dne 8886
mp 384 8873 8887
mp 1648 8871 8888
mp 239 8889 7276
intro 8890
intro 8891
gen 8892
gen 8893
mp 402 8870 8894
intro 8895
+ 4064 1
= 8897 2805
imp 8898 83
all 8899
imp 8900 83
= 7080 18
imp 8902 83
all 8903
imp 8904 83
imp 8905 6617
all 8906
spec 170 5 1173
spec 8907 1 8908
spec 168 51 8909
= 173 2805
imp 8911 83
all 8912
imp 8913 83
= 8897 172
imp 8915 83
all 8916
imp 8917 83
+ 3153 1
= 8919 247
imp 8920 83
all 8921
imp 8922 83
= 8919 5
imp 8924 83
all 8925
imp 8926 83
imp 1768 8927
imp 8923 8928
+ 3158 1
= 8930 17
imp 8931 83
all 8932
imp 8933 83
= 8930 5
imp 8935 83
all 8936
imp 8937 83
imp 112 8938
imp 8934 8939
all 8940
spec 129 2805 1173
spec 8941 6 8942
spec 8929 1690 8943
= 2805 6
imp 4066 8927
spec 114 2805 1173
spec 8946 6 8947
= 1 172
refl 6
law 8950
subst 8949 6 1296 4081 8951
subst 4066 1296 6 8952 4063
mp 8945 8948 8953
mp 8918 8944 8954
= 7 2805
imp 8956 83
all 8957
imp 8958 83
spec 1996 1690 2001
mp 177 8960 1173
= 197 1690
spec 2798 1690 2799
subst 2806 1690 235 2804 2821
subst 2797 235 1690 8964 2831
mp 8962 8963 8965
mp 8959 8961 8966
mp 8914 8955 8967
mp 8901 8910 8968
intro 8969
gen 8970
gen 8971
mp 372 8896 8972
intro 8973
= 270 131
imp 8975 83
imp 269 8976
imp 8977 83
imp 8978 83
all 8979
imp 8980 83
imp 8981 83
all 8982
imp 8983 83
imp 239 8984
spec 282 5 1173
spec 8985 1 8986
mp 239 8987 7276
imp 341 83
all 8989
imp 8990 83
imp 7435 83
all 8992
imp 8993 83
spec 8992 1 1173
imp 300 7435
imp 530 7461
all 8997
imp 7554 7488
all 8999
all 9000
spec 345 116 1173
spec 9001 17 9002
spec 8998 5 9003
spec 8996 1 9004
mp 274 9005 1173
mp 341 8995 9006
intro 9007
mp 8994 1173 9008
intro 9009
gen 9010
mp 276 1173 9011
intro 9012
dne 9013
mp 8991 1173 9014
intro 9015
gen 9016
mp 279 8988 9017
intro 9018
dne 9019
mp 367 1173 9020
intro 9021
= 5 5
imp 195 9023
+ 59 17
= 9025 17
imp 9026 83
all 9027
imp 9028 83
imp 9029 83
imp 190 9030
imp 9031 83
imp 239 9032
imp 9033 83
imp 9024 9034
imp 9035 83
spec 365 5 1173
intro 2557
mp 9024 1173 9038
spec 1504 1 1505
mp 239 9040 1173
mp 1502 9041 6793
intro 9042
dne 9043
intro 9044
mp 9033 9039 9045
intro 9046
mp 9036 9037 9047
intro 9048
mp 367 1173 9049
intro 9050
mp 196 9022 9051
intro 9052
dne 9053
gen 9054
gen 9055
mp 369 8974 9056
intro 9057
= 235 172
imp 9059 83
all 9060
imp 9061 83
imp 190 239
imp 9062 9063
spec 1511 197 1512
spec 9064 17 9065
spec 4745 1 4746
mp 101 9067 2059
mp 245 9066 9068
mp 269 1173 1173
intro 9070
intro 9071
mp 273 1173 9072
intro 9073
dne 9074
mp 269 9069 9075
mp 290 2076 9076
mp 2075 9077 2081
intro 9078
dne 9079
intro 9080
mp 328 1173 9081
mp 269 1173 9075
spec 332 5 1173
mp 273 1173 7569
intro 9085
dne 9086
mp 271 9084 9087
intro 9088
mp 334 9083 9089
intro 9090
intro 9091
mp 338 9082 9092
intro 9093
intro 9094
gen 9095
gen 9096
gen 9097
gen 9098
mp 346 9058 9099
intro 9100
imp 7374 83
imp 530 83
all 9103
imp 9104 83
imp 4871 9105
imp 9106 83
imp 4867 9107
imp 9108 83
imp 9109 83
all 9110
imp 9111 83
spec 9110 5 1173
imp 300 7544
imp 530 7449
all 9115
imp 7554 7475
all 9117
all 9118
spec 311 116 1173
spec 9119 17 9120
spec 9116 5 9121
spec 9114 1 9122
mp 274 9123 1173
mp 307 9113 9124
intro 9125
mp 9112 1173 9126
intro 9127
gen 9128
mp 276 1173 9129
intro 9130
dne 9131
mp 9102 1173 9132
intro 9133
gen 9134
mp 279 8988 9135
intro 9136
dne 9137
mp 324 1173 9138
intro 9139
imp 195 5141
+ 5194 1
= 9142 17
imp 9143 83
imp 352 9144
imp 9145 83
imp 9146 83
all 9147
imp 9148 83
imp 239 9149
imp 9150 83
imp 9141 9151
imp 9152 83
spec 322 0 1173
mp 9141 1173 5191
mp 9150 9155 9045
intro 9156
mp 9153 9154 9157
intro 9158
mp 324 1173 9159
intro 9160
mp 196 9140 9161
intro 9162
dne 9163
gen 9164
gen 9165
mp 326 9101 9166
intro 9167
mp 286 1173 9081
spec 301 1 1173
mp 274 9170 1173
intro 9171
intro 9172
mp 304 9169 9173
intro 9174
intro 9175
gen 9176
gen 9177
gen 9178
gen 9179
mp 312 9168 9180
intro 9181
spec 240 1 1173
mp 239 9183 1173
imp 7368 83
all 9185
imp 9186 83
imp 7380 83
all 9188
imp 9189 83
subst 347 5 197 1173 2557
= 7 172
imp 9192 83
all 9193
imp 9194 83
+ 7785 5
= 9196 131
imp 9197 83
all 9198
imp 9199 83
imp 9200 83
imp 9195 9201
imp 9202 83
imp 9203 83
all 9204
spec 264 1 1173
spec 263 17 9206
= 7 488
imp 9208 83
all 9209
imp 9210 83
+ 2936 1
= 9212 490
imp 9213 83
imp 9211 9214
imp 9215 83
imp 9216 83
all 9217
imp 9218 83
imp 9219 83
all 9220
imp 9221 83
= 7 491
imp 9223 83
all 9224
imp 9225 83
+ 496 1
= 9227 747
imp 9228 83
imp 9226 9229
imp 9230 83
imp 9231 83
all 9232
imp 9233 83
imp 9234 83
all 9235
imp 9236 83
spec 9235 1 1173
= 173 247
imp 9239 83
all 9240
imp 9241 83
imp 9242 9198
imp 9243 83
spec 9217 5 1173
mp 9242 1173 1173
mp 9197 9246 1173
intro 9247
mp 9244 9245 9248
intro 9249
mp 9219 9238 9250
intro 9251
mp 9237 1173 9252
intro 9253
gen 9254
mp 9199 1173 9255
intro 9256
dne 9257
intro 9258
mp 9200 1173 1173
intro 9260
intro 9261
mp 9202 1173 9262
intro 9263
dne 9264
mp 9200 9259 9265
intro 9266
mp 9195 1173 1173
intro 9268
intro 9269
mp 9202 1173 9270
intro 9271
dne 9272
mp 9195 9267 9273
intro 9274
mp 9203 9275 1173
mp 9222 1173 9276
intro 9277
gen 9278
mp 9205 9207 9279
intro 9280
dne 9281
subst 9190 197 5 9191 9282
mp 9187 1173 9283
intro 9284
gen 9285
mp 200 9184 9286
intro 9287
dne 9288
intro 9289
gen 9290
gen 9291
mp 283 9182 9292
intro 9293
= 253 172
imp 9295 83
all 9296
imp 9297 83
imp 9298 83
imp 251 9299
imp 9300 83
imp 9301 83
all 9302
imp 9303 83
imp 263 9304
all 9305
= 9196 0
imp 9307 83
all 9308
imp 9309 83
imp 9310 83
imp 9195 9311
imp 9312 83
imp 9313 83
all 9314
imp 9315 83
ind 263
+ 58 0
= 9318 0
imp 9319 83
all 9320
imp 9321 83
imp 9322 83
imp 245 9323
imp 9324 83
spec 9314 0 1173
spec 245 1 1173
mp 245 1173 9327
* 197 0
+ 9329 0
= 9330 0
spec 9320 0 1173
* 6 0
+ 9333 0
= 9334 1
mul0 197
law 9336
add0 9329
law 9338
subst 9335 9329 0 9337 9339
mp 9331 9332 9340
intro 9341
mp 9322 9328 9342
intro 9343
mp 9325 9326 9344
intro 9345
mp 9316 9317 9346
+ 499 5
= 9348 247
imp 9349 83
all 9350
imp 9351 83
imp 9352 83
imp 9211 9353
imp 9354 83
imp 9355 83
all 9356
imp 9357 83
mp 257 1173 1173
intro 9359
intro 9360
mp 259 1173 9361
intro 9362
dne 9363
* 491 1
+ 9365 5
= 9366 488
imp 9367 83
all 9368
imp 9369 83
imp 9370 83
imp 9226 9371
imp 9372 83
imp 9373 83
all 9374
imp 9375 83
= 6 247
imp 9377 83
= 3288 488
imp 9379 83
all 9380
imp 9381 83
+ 499 172
= 9383 247
imp 9384 83
all 9385
imp 9386 83
imp 9387 83
imp 9382 9388
imp 9389 83
spec 9374 6 1173
= 173 488
imp 9392 83
all 9393
imp 9394 83
imp 4060 83
imp 9396 3385
imp 1768 9397
spec 214 6 1173
spec 9398 247 9399
mp 9395 9400 1173
mp 9378 9401 1173
mp 9382 1173 9402
+ 252 6
= 9404 172
spec 9385 1 1173
+ 496 172
= 9407 1
s 253
+ 496 17
s 9410
= 9411 197
refl 9409
law 9413
subst 9412 253 17 1173 9414
addS 252 5
law 9416
subst 9408 9409 172 9415 9417
mp 9405 9406 9418
intro 9419
mp 9387 9403 9420
intro 9421
mp 9390 9391 9422
intro 9423
mp 9376 1173 9424
intro 9425
+ 499 0
= 9427 247
imp 9428 83
all 9429
imp 9430 83
imp 9431 83
imp 4736 9432
imp 9433 83
spec 9374 0 1173
spec 245 116 1173
mp 4736 1173 9436
* 247 197
+ 9438 0
= 9439 172
spec 9429 197 1173
+ 8201 0
= 9442 1
+ 252 247
= 8046 1
+ 64 1
+ 64 172
= 9446 9447
= 1 488
subst 8949 6 247 1173 8951
refl 247
law 9451
subst 9449 247 6 9450 9452
+ 58 6
refl 9454
law 9455
subst 9448 6 247 9453 9456
subst 9445 9404 172 9418 9457
mulS 247 1
law 9459
add0 9438
law 9461
subst 9443 9438 9444 9460 9462
subst 9443 9444 172 9458 9463
mp 9440 9441 9464
intro 9465
mp 9431 9437 9466
intro 9467
mp 9434 9435 9468
intro 9469
mp 9376 1173 9470
intro 9471
mp 9378 9426 9472
intro 9473
dne 9474
mp 9376 1173 9475
intro 9476
gen 9477
mp 256 9364 9478
intro 9479
dne 9480
intro 9481
mp 251 1173 1173
intro 9483
intro 9484
mp 259 1173 9485
intro 9486
dne 9487
mp 251 9482 9488
mp 9358 1173 9489
intro 9490
gen 9491
mp 262 1173 9492
intro 9493
dne 9494
intro 9495
gen 9496
mp 9306 9347 9497
gen 9498
mp 265 9294 9499
intro 9500
gen 9068
mp 246 9501 9502
intro 9503
spec 202 1 1173
mp 196 9505 9043
intro 9506
gen 9507
mp 241 9504 9508
intro 9509
= 225 224
= 224 1535
= 17 116
imp 9512 9513
imp 2194 9514
imp 6617 1537
all 9516
spec 230 5 1173
spec 9517 17 9518
spec 9515 1 9519
mp 2190 9520 2244
* 116 6
= 1 9522
refl 224
law 9524
subst 9523 224 225 1173 9525
mp 9511 9521 9526
subst 347 5 17 9527 2557
mp 37 1173 9528
intro 9529
= 1535 224
imp 9531 5230
imp 136 9532
* 131 197
= 9534 225
imp 9535 5305
imp 7260 9536
all 9537
spec 230 17 1173
spec 9538 5 9539
spec 9533 1 9540
mp 121 9541 1173
mp 226 9542 1173
mp 37 1173 9543
intro 9544
mp 2231 9530 9545
intro 9546
dne 9547
intro 9548
gen 9549
gen 9550
gen 9551
mp 234 9510 9552
intro 9553
= 3531 0
= 131 132
= 1 3163
refl 3161
law 9558
subst 9557 3161 116 3167 9559
subst 9556 0 1 6793 9560
subst 5258 117 17 1173 9561
intro 9562
= 9446 0
+ 1591 1
= 9565 0
imp 9566 195
spec 222 64 1173
spec 9567 1 9568
+ 1591 5
= 9570 1
* 5 172
= 1 9572
mulS 1 5
law 9574
refl 3531
law 9576
subst 9573 3531 9446 9575 9577
subst 9571 3531 0 1173 9578
mp 9564 9569 9579
mp 195 9563 9580
intro 9581
+ 9522 3531
+ 9522 0
= 9583 9584
+ 1 9572
= 9586 1674
= 9572 0
imp 9587 9588
* 17 247
+ 1 9590
= 9591 13
= 9590 5
imp 9592 9593
all 9594
spec 46 3531 1173
spec 9595 0 9596
spec 9589 9522 9597
* 131 172
+ 9599 9572
= 9600 1
* 117 6
* 6676 172
= 9603 1
* 17 6
* 116 172
= 9606 1
+ 9599 0
= 1 9608
add0 9522
law 9610
refl 9584
law 9612
subst 9609 9584 9522 9611 9613
= 1 9599
refl 9522
law 9616
subst 9615 9522 9605 1173 9617
subst 9607 9522 9584 9614 9618
= 9603 4085
refl 9602
law 9621
subst 9620 117 17 1173 9622
subst 9604 9605 9584 9619 9623
+ 2971 116
+ 64 9625
+ 1 9626
= 1 9603
* 6122 1296
* 6466 3993
= 9630 1
+ 1 64
+ 9632 9625
+ 5 1591
+ 9634 1
+ 5 9565
= 9635 9636
spec 23 1 1173
spec 22 64 9638
spec 9637 9625 9639
* 1 1296
* 116 1296
+ 9641 9642
* 5 3993
* 131 3993
+ 9644 9645
= 9646 1
+ 9632 9642
+ 9634 9645
= 9649 9635
= 9645 1
+ 116 2971
spec 3155 2971 3156
+ 7314 152
* 131 51
+ 9655 150
= 9656 1
+ 116 152
+ 131 150
= 9659 132
refl 9658
law 9661
subst 9660 152 2971 2986 9662
= 9656 3138
spec 53 116 1173
refl 9654
law 9666
subst 9664 7314 116 9665 9667
subst 9657 9658 9652 9663 9668
* 131 235
+ 9655 463
= 9670 9671
* 490 8
+ 581 584
= 9673 9674
all 9675
spec 74 116 1173
spec 9676 51 9677
spec 9672 5 9678
subst 9651 9654 9652 9669 9679
subst 9651 9652 9625 9653 9680
refl 9648
law 9682
subst 9650 9642 9625 9681 9683
+ 1 9645
= 9646 9685
= 9644 1
+ 52 64
+ 3480 1591
+ 1 1591
= 9689 9690
refl 9688
law 9692
subst 9691 52 1 3484 9693
spec 3490 5 3492
subst 9687 9688 9632 9694 9695
refl 9643
law 9697
subst 9686 9641 9632 9696 9698
subst 9647 9648 9633 9684 9699
* 6466 1
+ 59 463
= 9701 9702
spec 80 1 1173
spec 79 116 9704
spec 9703 1296 9705
subst 9631 9643 9633 9700 9706
subst 9631 9633 9627 9640 9707
* 6122 6
* 6466 172
= 9710 9701
refl 9709
law 9712
subst 9711 6 1296 4081 9713
spec 3155 1 3156
subst 9620 117 6122 9715 9622
subst 9604 9709 9629 9714 9716
subst 9604 9629 9627 9708 9717
subst 9628 9602 9627 9718 9622
+ 9625 9632
+ 2976 131
+ 9721 9634
= 9722 1
+ 64 116
+ 1 9724
+ 2971 9725
+ 1591 131
+ 5 9727
+ 2976 9728
= 9729 1
+ 2971 9724
+ 1 9731
+ 2976 9727
+ 5 9733
= 9734 8
+ 2976 9565
+ 1591 2977
= 9736 9737
* 116 490
+ 9739 8
+ 9739 1
+ 5 9741
= 9740 9742
all 9743
spec 34 2971 1173
spec 9744 64 9745
spec 9738 116 9746
refl 9732
law 9748
subst 9735 9731 9626 9747 9749
+ 2976 8
+ 5 2977
= 9751 9752
spec 9744 1 9745
spec 9753 9724 9754
subst 9730 9732 9627 9750 9755
+ 116 9632
+ 2971 9757
+ 131 9634
+ 2976 9759
= 9760 2977
= 9759 1
+ 116 64
+ 1 9763
+ 131 1591
+ 5 9765
= 9766 8
spec 3155 64 3156
refl 9764
law 9769
subst 9767 9763 9724 9768 9770
+ 490 8
+ 5 2212
= 9772 9773
all 9774
spec 34 116 1173
spec 9775 1 9776
spec 7064 64 9777
subst 9762 9764 9725 9771 9778
refl 9758
law 9780
subst 9761 9757 9725 9779 9781
+ 9721 1
+ 2976 132
= 9783 9784
+ 9739 5
+ 9786 1
= 9787 9740
all 9788
spec 23 2971 1173
spec 9789 116 9790
spec 9785 9632 9791
subst 9723 9758 9726 9782 9792
subst 9723 9726 9627 9756 9793
+ 9625 3531
+ 9721 9572
= 9796 9783
= 9572 1
= 9572 59
subst 9799 6 1296 4081 9577
subst 9798 9641 9632 9696 9800
refl 9795
law 9802
subst 9797 3531 9632 9801 9803
= 9600 9586
= 9599 1
= 9599 463
subst 9807 6 1296 4081 9617
subst 9806 9642 9625 9681 9808
refl 9583
law 9810
subst 9805 9522 9625 9809 9811
subst 9601 9795 9720 9804 9812
subst 9601 9720 9627 9794 9813
subst 9601 9627 9602 9719 9814
subst 9601 9602 9584 9624 9815
mp 9585 9598 9816
mp 9555 9582 9817
mp 5230 1173 9818
intro 9819
gen 9820
mp 120 1173 9821
intro 9822
dne 9823
intro 9824
intro 9825
gen 9826
gen 9827
gen 9828
mp 231 9554 9829
intro 9830
+ 5 197
= 9832 0
= 197 0
imp 9833 9834
imp 221 9835
all 9836
= 1674 0
imp 9838 5141
ind 221
mp 9839 9840 5191
= 9 0
nz 8
law 9843
s 18
= 9845 1
+ 17 6
= 1 9847
addS 5 1
law 9849
refl 9832
law 9851
subst 9848 9832 9 9850 9852
subst 9846 9832 0 1173 9853
mp 9842 9844 9854
intro 9855
dne 9856
intro 9857
intro 9858
gen 9859
mp 9837 9841 9860
gen 9861
mp 223 9831 9862
intro 9863
spec 1999 1 2000
spec 2790 5 9865
imp 533 1768
imp 125 9867
spec 214 5 1173
spec 9868 1 9869
mp 112 9870 1173
mp 191 9871 1173
mp 190 9866 9872
mp 208 9873 1173
mp 2705 2706 9874
intro 9875
dne 9876
intro 9877
intro 9878
gen 9879
gen 9880
mp 219 9864 9881
intro 9882
mp 196 9505 1173
spec 992 1 1173
+ 488 5
= 9886 1
= 1 137
refl 139
law 9889
subst 9888 139 17 1173 9890
subst 327 17 139 9891 1588
= 9886 132
+ 51 6122
+ 116 197
+ 131 6
= 1 9896
= 9896 1
+ 116 235
+ 131 1296
= 9900 1
+ 51 117
+ 51 6676
= 9903 235
refl 9902
law 9905
subst 9904 117 6122 9715 9906
+ 131 235
+ 51 132
= 9908 9909
spec 9775 51 9776
spec 9910 1 9911
subst 9901 9902 9894 9907 9912
= 9896 132
refl 9895
law 9915
subst 9914 197 235 2831 9916
subst 9898 9899 9894 9913 9917
subst 9897 9895 9894 9918 9916
+ 3124 1
+ 3126 5
= 9921 1
+ 3126 1
= 9923 9909
spec 1300 116 1301
spec 9924 1 9925
subst 9922 9902 9894 9907 9926
= 9886 13
refl 511
law 9929
subst 9928 247 3124 3177 9930
subst 9887 9920 9894 9927 9931
subst 9887 9894 9895 9919 9932
subst 9893 197 5 9191 9933
subst 9887 139 17 9892 9934
mp 1902 9885 9935
intro 9936
mp 994 1173 9937
intro 9938
gen 9939
mp 200 9884 9940
intro 9941
dne 9942
mp 1905 1173 9943
intro 9944
= 116 117
subst 9946 0 1 6793 6799
subst 6785 25 5 1173 9947
mp 37 1173 9948
intro 9949
dne 9950
mp 1905 1173 9951
intro 9952
mp 196 9945 9953
intro 9954
dne 9955
mp 1905 1173 9956
intro 9957
gen 9958
mp 111 1173 9959
intro 9960
dne 9961
intro 9962
intro 9963
gen 9964
gen 9965
mp 215 9883 9966
intro 9967
= 8 172
imp 9969 83
all 9970
imp 9971 83
imp 902 9972
all 9973
imp 210 9974
all 9975
imp 101 83
imp 9977 420
all 9978
ind 210
mp 101 1173 2059
intro 9981
dne 9982
intro 9983
gen 9984
mp 9979 9980 9985
= 25 247
imp 9987 83
all 9988
imp 9989 83
= 8 488
imp 9991 83
all 9992
imp 9993 83
spec 179 1 1173
spec 178 17 9995
spec 2241 1 1173
imp 2235 7741
spec 179 17 1173
spec 9998 1 9999
mp 125 10000 1173
subst 1864 197 5 9191 10001
mp 1905 1173 10002
intro 10003
mp 2698 9997 10004
mp 1755 9996 10005
subst 9994 197 5 9191 10006
mp 9990 1173 10007
intro 10008
gen 10009
mp 200 9884 10010
intro 10011
dne 10012
mp 9972 1173 10013
intro 10014
spec 101 6 1173
subst 3390 0 1 6793 10016
mp 9972 1173 10017
intro 10018
mp 196 10015 10019
intro 10020
dne 10021
intro 10022
gen 10023
intro 10024
gen 10025
mp 9976 9986 10026
mp 211 9968 10027
intro 10028
imp 9834 83
= 6 197
imp 10031 83
all 10032
imp 10033 83
imp 10030 10034
imp 202 10035
all 10036
imp 5141 83
= 0 197
imp 10039 83
all 10040
imp 10041 83
imp 10038 10042
ind 202
mp 5141 1173 2086
intro 10045
dne 10046
intro 10047
mp 10043 10044 10048
= 197 197
spec 10032 1 1173
refl 197
law 10052
mp 10050 10051 10053
intro 10054
intro 10055
intro 10056
gen 10057
mp 10037 10049 10058
mp 203 10029 10059
intro 10060
mp 190 9866 1173
spec 114 1 1173
spec 113 5 10063
mp 375 10064 5892
mp 208 10062 10065
mp 2705 2706 10066
intro 10067
intro 10068
gen 10069
gen 10070
mp 194 10061 10071
intro 10072
nz 1
law 10074
= 9832 2809
+ 1 6
= 10077 1674
= 6 0
imp 10078 10079
+ 1 172
= 10081 13
= 172 5
imp 10082 10083
all 10084
spec 46 197 1173
spec 10085 0 10086
spec 10080 5 10087
= 9847 1
+ 172 5
= 10090 1
subst 10091 5 2809 6892 1173
+ 51 13
= 1 10090
+ 3993 5
= 10095 1
+ 51 18
= 10097 235
refl 1298
law 10099
subst 10098 8 13 8479 10100
spec 4018 1 4019
subst 10096 1298 10093 10101 10102
= 10090 13
refl 7
law 10105
subst 10104 6 1296 4081 10106
subst 10091 1297 10093 10103 10107
subst 10094 7 10093 10108 10106
+ 5 235
+ 17 1296
= 10111 1
spec 4006 1 4012
subst 10112 1298 10093 10101 10113
= 9847 25
subst 10115 197 235 2831 9852
subst 10089 10110 10093 10114 10116
subst 10089 10093 7 10109 10117
subst 10089 7 2809 10092 10118
mp 10076 10088 10119
mp 9834 10075 10120
mp 83 1173 10121
intro 10122
gen 10123
mp 183 1173 10124
intro 10125
dne 10126
intro 10127
gen 10128
mp 186 10073 10129
intro 10130
spec 1992 1 1173
+ 247 5
= 10133 197
subst 347 5 25 6771 2557
= 10133 1
+ 51 42
s 25
s 139
= 1 10139
= 10139 1
+ 42 51
+ 642 51
= 10143 1
+ 1 3993
= 10110 1298
spec 34 1 1173
spec 33 51 10147
spec 10146 17 10148
+ 1 4064
+ 5 3153
= 10151 8
spec 6123 51 6124
refl 10150
law 10154
subst 10152 4064 3993 10153 10155
= 6561 4008
spec 22 17 9638
spec 10157 51 10158
subst 10144 10150 10145 10156 10159
subst 10144 10145 10137 10149 10160
s 42
= 1 10143
+ 42 0
s 10164
+ 642 0
s 10166
= 10167 197
add0 42
law 10169
refl 10165
law 10171
subst 10168 10164 42 10170 10172
addS 42 0
law 10174
subst 10144 10165 10162 10173 10175
refl 10142
law 10177
subst 10163 10142 10162 10176 10178
= 10139 197
refl 10138
law 10181
subst 10180 25 42 6125 10182
subst 10141 10162 10142 10179 10183
subst 10141 10142 10137 10161 10184
subst 10140 10138 10137 10185 10182
+ 3124 5
= 10187 1
+ 51 139
= 10189 235
refl 4005
law 10191
subst 10190 25 42 6125 10192
= 9920 9902
spec 1300 17 1301
spec 10194 1 10195
subst 10188 4005 10137 10193 10196
= 10133 13
= 247 1
= 1 3153
= 3153 1
= 3162 197
refl 4068
law 10203
subst 10202 4067 17 5912 10204
addS 17 0
law 10206
subst 10201 4068 172 10205 10207
refl 4064
law 10209
subst 10200 4064 172 10208 10210
subst 10199 4064 3993 10153 10211
refl 173
law 10213
subst 10198 172 3993 10212 10214
subst 10136 4017 10137 10197 10215
subst 10136 10137 10138 10186 10216
subst 10134 25 5 10135 10217
mp 174 10132 10218
intro 10219
mp 1994 1173 10220
intro 10221
gen 10222
mp 111 1173 10223
intro 10224
dne 10225
intro 10226
gen 10227
gen 10228
mp 180 10131 10229
intro 10230
spec 134 1 1173
+ 117 5
= 10233 18
= 7080 117
= 6676 116
imp 10235 10236
= 6684 8
= 6683 5
imp 10238 10239
all 10240
spec 40 117 1173
spec 10241 17 10242
spec 10237 5 10243
+ 6676 17
= 10245 1
+ 1 642
+ 137 5
= 1 10248
= 10248 1
+ 580 5
= 10251 1
+ 5 6122
spec 4010 1 4011
spec 32 116 10254
+ 17 6676
= 10256 25
refl 4008
law 10258
subst 10257 117 6122 9715 10259
+ 17 132
= 6570 10261
spec 4114 116 4115
spec 10262 1 10263
subst 10252 4008 10253 10260 10264
subst 10252 10253 10247 10255 10265
= 10248 13
refl 163
law 10268
subst 10267 139 642 6415 10269
subst 10250 6561 10247 10266 10270
subst 10249 163 10247 10271 10269
+ 6122 5
+ 6466 17
= 10274 1
+ 1 139
+ 5 137
= 10277 8
refl 10276
law 10279
subst 10278 139 642 6415 10280
+ 6466 1
= 10282 7063
spec 22 116 9638
spec 10283 5 10284
subst 10275 10276 10247 10281 10285
= 10245 42
refl 10233
law 10288
subst 10287 117 6122 9715 10289
subst 10246 10273 10247 10286 10290
subst 10246 10247 163 10272 10291
subst 10246 163 18 1173 10292
mp 10234 10244 10293
mp 118 10232 10294
intro 10295
mp 136 1173 10296
intro 10297
gen 10298
mp 166 1173 10299
intro 10300
dne 10301
intro 10302
gen 10303
gen 10304
gen 10305
mp 171 10231 10306
intro 10307
= 3064 150
imp 10309 83
all 10310
imp 10311 83
= 3076 2903
imp 10313 83
all 10314
imp 10315 83
+ 2971 463
+ 2903 10317
= 10318 150
spec 10314 10317 1173
+ 2976 64
+ 2922 10321
= 10322 1592
= 1 6693
refl 6685
law 10325
subst 10324 6685 131 1173 10326
subst 3788 131 6685 10327 7890
* 6693 5
+ 2976 10329
+ 2922 10330
* 6693 1
= 10331 10332
= 1 6676
refl 117
law 10335
subst 10334 117 17 1173 10336
subst 327 17 117 10337 1588
= 10331 1
+ 2971 9739
+ 7047 10340
+ 64 10341
* 6685 117
* 6693 6676
= 1 10344
= 10344 1
* 6473 6122
+ 17 747
* 10348 6466
= 10349 1
+ 64 2971
+ 7047 9739
+ 10351 10352
+ 1591 2976
* 131 747
+ 7053 10355
+ 10354 10356
= 10357 1
+ 2971 10352
+ 64 10359
+ 2976 10356
+ 1591 10361
= 10362 9565
+ 2976 7058
+ 7053 2977
= 10364 10365
spec 9744 7047 9745
spec 10366 9739 10367
refl 10360
law 10369
subst 10363 10359 10341 10368 10370
+ 10354 1
= 10372 9737
+ 1543 5
+ 10374 1
+ 1543 8
= 10375 10376
all 10377
spec 23 64 1173
spec 10378 2971 10379
spec 10373 10352 10380
subst 10358 10360 10342 10371 10381
* 5 6122
* 490 6122
+ 10383 10384
* 17 6466
* 747 6466
+ 10386 10387
= 10388 1
+ 10351 10384
+ 10354 10387
= 10391 10372
= 10387 1
+ 584 2903
+ 748 2922
= 10395 1
+ 7047 2903
+ 7053 2922
= 10398 7058
spec 7090 116 7091
refl 10397
law 10401
subst 10399 2903 9739 10400 10402
+ 1 2922
= 10395 10404
refl 10394
law 10406
subst 10405 584 7047 7092 10407
subst 10396 10397 10352 10403 10408
* 747 8
+ 748 750
= 10410 10411
spec 8768 1 8769
spec 10412 116 10413
subst 10393 10394 10352 10409 10414
refl 10390
law 10416
subst 10392 10384 10352 10415 10417
+ 1 10387
= 10388 10419
= 10386 1
+ 59 2971
+ 69 2976
= 10423 2978
refl 10422
law 10425
subst 10424 59 64 2069 10426
* 116 8
+ 152 329
= 10428 10429
all 10430
spec 74 5 1173
spec 10431 1 10432
spec 72 116 10433
subst 10421 10422 10351 10427 10434
refl 10385
law 10436
subst 10420 10383 10351 10435 10437
subst 10389 10390 10353 10418 10438
* 10348 1
+ 70 750
= 10440 10441
* 139 1
+ 329 59
= 10443 10444
all 10445
spec 80 5 1173
spec 10446 490 10447
spec 10442 6122 10448
subst 10350 10385 10353 10439 10449
subst 10350 10353 10342 10382 10450
* 6473 117
* 10348 6676
= 10453 10440
refl 10452
law 10455
subst 10454 117 6122 9715 10456
* 1 6676
= 10344 10458
spec 6195 5 6196
refl 10343
law 10461
subst 10459 6685 6473 10460 10462
subst 10346 10452 10347 10457 10463
subst 10346 10347 10342 10451 10464
subst 10345 10343 10342 10465 10462
+ 7047 2971
+ 64 10467
+ 9739 10468
+ 7053 2976
+ 1591 10470
+ 10355 10471
= 10472 1
+ 9739 10467
+ 64 10474
+ 10355 10470
+ 1591 10476
= 10477 9565
= 10476 1
+ 9739 2971
+ 7047 10480
+ 10355 2976
+ 7053 10482
= 10483 7058
+ 10355 1
+ 1 10355
= 10485 10486
spec 15 9739 1173
spec 10487 2971 10488
refl 10481
law 10490
subst 10484 10480 10340 10489 10491
+ 10355 7058
+ 7053 10485
= 10493 10494
* 490 3091
+ 10496 8
+ 10496 1
+ 5 10498
= 10497 10499
all 10500
spec 34 9739 1173
spec 10501 7047 10502
spec 10495 2971 10503
subst 10479 10481 10341 10492 10504
refl 10475
law 10506
subst 10478 10474 10341 10505 10507
+ 10355 9565
+ 1591 10485
= 10509 10510
spec 10501 64 10502
spec 10511 10467 10512
subst 10473 10475 10342 10508 10513
* 6685 1
+ 2971 10515
+ 9739 10516
+ 10355 10330
= 10518 10485
= 10330 1
+ 64 7047
+ 2971 10521
+ 1591 7053
+ 2976 10523
= 10524 1
+ 2971 7047
+ 64 10526
+ 2976 7053
+ 1591 10528
= 10529 9565
spec 2979 7047 2980
refl 10527
law 10532
subst 10530 10526 10467 10531 10533
spec 9738 7047 9746
subst 10525 10527 10468 10534 10535
= 10330 2977
= 10329 1
* 6473 1
* 10348 5
= 10540 1
+ 59 584
+ 69 748
= 10543 1
+ 64 584
+ 1591 748
= 10546 9565
refl 10545
law 10548
subst 10547 584 7047 7092 10549
= 10543 8737
refl 10542
law 10552
subst 10551 59 64 2069 10553
subst 10544 10545 10521 10550 10554
spec 10442 1 10448
subst 10541 10542 10521 10555 10556
= 10329 64
refl 10515
law 10559
subst 10558 6685 6473 10460 10560
subst 10538 10539 10521 10557 10561
refl 10516
law 10563
subst 10537 10515 10521 10562 10564
subst 10520 10522 10468 10536 10565
refl 10517
law 10567
subst 10519 10516 10468 10566 10568
+ 1 10330
= 10331 10570
+ 2903 10516
refl 10572
law 10573
subst 10571 2903 9739 10400 10574
subst 10339 10517 10469 10569 10575
subst 10339 10469 10342 10514 10576
subst 10339 10342 10343 10466 10577
subst 10333 117 17 10338 10578
subst 10323 6685 131 10328 10579
mp 10319 10320 10580
intro 10581
mp 10316 1173 10582
intro 10583
gen 10584
mp 120 1173 10585
intro 10586
dne 10587
mp 10312 1173 10588
intro 10589
gen 10590
mp 135 1173 10591
intro 10592
dne 10593
intro 10594
intro 10595
gen 10596
gen 10597
gen 10598
gen 10599
mp 162 10308 10600
intro 10601
+ 490 116
+ 10603 1
= 10604 137
imp 10605 83
all 10606
imp 10607 83
+ 747 131
+ 10609 1
= 10610 10603
imp 10611 83
all 10612
imp 10613 83
+ 10603 8
= 10615 137
spec 10612 8 1173
+ 10609 18
= 10618 6122
= 10618 6694
= 10618 1
+ 5 7012
+ 1 10622
+ 6685 117
+ 6693 6676
= 1 10625
= 10625 1
+ 6473 6122
+ 10348 6466
= 10629 1
+ 1 7012
+ 5 10631
spec 32 7012 10254
+ 490 6122
+ 5 10634
+ 747 6466
+ 17 10636
= 10637 25
= 10636 1
+ 1 10603
+ 5 10609
= 10641 8
spec 6195 116 6196
refl 10640
law 10644
subst 10642 10603 7012 10643 10645
+ 3091 8
+ 5 6325
= 10647 10648
all 10649
spec 34 490 1173
spec 10650 1 10651
spec 6079 116 10652
subst 10639 10640 10631 10646 10653
refl 10635
law 10655
subst 10638 10634 10631 10654 10656
+ 10348 1
+ 17 2329
= 10658 10659
spec 4114 490 4115
spec 10660 6122 10661
subst 10630 10635 10632 10657 10662
subst 10630 10632 10623 10633 10663
+ 6473 117
+ 10348 6676
= 10666 10658
refl 10665
law 10668
subst 10667 117 6122 9715 10669
+ 1 6676
= 10625 10671
refl 10624
law 10673
subst 10672 6685 6473 10460 10674
subst 10627 10665 10628 10670 10675
subst 10627 10628 10623 10664 10676
subst 10626 10624 10623 10677 10674
+ 7012 13
+ 7022 6541
= 10680 1
+ 1 6473
+ 116 10682
+ 5 10348
+ 131 10684
= 10685 1
+ 116 6473
+ 1 10687
+ 131 10348
+ 5 10689
= 10690 8
+ 131 25
= 10692 10261
spec 9775 5 9776
spec 10693 490 10694
refl 10688
law 10696
subst 10691 10687 10622 10695 10697
spec 7064 6473 9777
subst 10686 10688 10623 10698 10699
+ 490 13
+ 116 10701
+ 747 6541
+ 131 10703
= 10704 132
= 10703 1
+ 1 6685
+ 5 6693
= 10708 8
refl 10707
law 10710
subst 10709 6685 6473 10460 10711
spec 6079 5 10652
subst 10706 10707 10682 10712 10713
refl 10702
law 10715
subst 10705 10701 10682 10714 10716
+ 7022 1
+ 131 2329
= 10718 10719
= 8524 9772
all 10721
spec 23 116 1173
spec 10722 490 10723
spec 10720 13 10724
subst 10681 10702 10683 10717 10725
subst 10681 10683 10623 10700 10726
+ 7012 8
+ 7022 18
= 10729 10718
refl 10728
law 10731
subst 10730 8 13 8479 10732
+ 1 18
= 10618 10734
refl 10615
law 10736
subst 10735 10603 7012 10643 10737
subst 10621 10728 10679 10733 10738
subst 10621 10679 10623 10727 10739
subst 10621 10623 10624 10678 10740
subst 10620 117 17 10338 10741
subst 10619 6685 131 10328 10742
mp 10616 10617 10743
intro 10744
mp 10614 1173 10745
intro 10746
gen 10747
mp 120 1173 10748
intro 10749
dne 10750
mp 10608 1173 10751
intro 10752
gen 10753
mp 135 1173 10754
intro 10755
dne 10756
intro 10757
intro 10758
gen 10759
gen 10760
gen 10761
gen 10762
mp 149 10602 10763
intro 10764
= 7062 17
spec 2214 8 1173
+ 490 18
= 10768 1
= 10768 13
= 1 6683
refl 6676
law 10772
subst 10771 6676 116 1173 10773
refl 116
law 10775
subst 3760 116 6676 10774 10776
+ 1 6466
+ 6683 5
= 1 10779
= 10779 1
+ 6582 5
= 10782 1
+ 5 3154
spec 32 131 10254
+ 17 6685
= 10786 25
spec 6068 1 6069
refl 7063
law 10789
subst 10787 132 3154 10788 10790
+ 17 2212
= 6583 10792
spec 4114 131 4115
spec 10793 1 10794
subst 10783 7063 10784 10791 10795
subst 10783 10784 10778 10785 10796
= 10779 13
spec 6068 5 6069
refl 7080
law 10800
subst 10798 6676 6466 10799 10801
subst 10781 10282 10778 10797 10802
subst 10780 7080 10778 10803 10801
+ 131 13
+ 490 6541
= 10806 1
+ 5 6683
= 10808 8
refl 10671
law 10810
subst 10809 6676 6466 10799 10811
spec 6080 1 6081
spec 9774 5 10813
subst 10807 10671 10778 10812 10814
= 10768 2212
refl 7062
law 10817
subst 10816 8 13 8479 10818
subst 10769 10805 10778 10815 10819
subst 10769 10778 7080 10804 10820
subst 10770 6676 116 10777 10821
subst 10769 117 17 10338 10822
mp 10766 10767 10823
intro 10824
mp 2216 1173 10825
intro 10826
gen 10827
mp 120 1173 10828
intro 10829
dne 10830
mp 6617 1173 10831
intro 10832
gen 10833
mp 120 1173 10834
intro 10835
dne 10836
intro 10837
intro 10838
gen 10839
gen 10840
gen 10841
mp 130 10765 10842
intro 10843
= 2809 1
spec 110 0 1173
= 4067 1
subst 10847 5 1 1173 4071
mp 10845 10846 10848
intro 10849
intro 10850
gen 10851
gen 10852
mp 115 10844 10853
intro 10854
= 1690 197
spec 104 51 1173
= 1 6
subst 10858 197 235 2831 10053
subst 2807 235 197 10859 2804
mp 10856 10857 10860
intro 10861
gen 10862
mp 107 10855 10863
intro 10864
spec 99 1 1173
mp 3 10866 7577
intro 10867
gen 10868
mp 102 10865 10869
intro 10870
= 1674 1
spec 94 0 1173
mp 10872 10873 2813
intro 10874
gen 10875
mp 97 10871 10876
intro 10877
* 1 0
= 10879 0
spec 89 0 1173
mul0 1
law 10882
mp 10880 10881 10883
intro 10884
gen 10885
mp 92 10878 10886
intro 10887
spec 84 51 1173
mp 53 10889 3484
intro 10890
gen 10891
mp 87 10888 10892
intro 10893
* 615 5
= 10895 1
* 1 18
* 5 615
= 10898 1
+ 2066 64
+ 2971 1591
= 10901 1
+ 70 64
+ 152 1591
= 10904 7238
spec 66 1 1173
spec 65 5 10906
refl 10903
law 10908
subst 10905 64 59 10907 10909
= 10901 9690
spec 65 17 10906
refl 10900
law 10913
subst 10911 2066 70 10912 10914
subst 10902 10903 77 10910 10915
* 5 117
+ 2971 59
= 10917 10918
spec 73 17 3491
spec 10919 5 10920
subst 10899 10900 77 10916 10921
* 615 1
* 1 615
= 10923 10924
spec 66 18 1173
spec 10925 1 10926
subst 10896 10897 77 10922 10927
gen 10928
gen 10929
gen 10930
mp 81 10894 10931
intro 10932
* 17 9832
+ 69 224
= 10934 10935
imp 72 10936
all 10937
* 5 1674
+ 59 5194
= 10939 10940
ind 72
* 17 2809
= 10943 1
= 69 1
+ 59 0
+ 69 0
= 10947 270
= 1 5198
refl 5194
law 10950
subst 10949 5194 0 5203 10951
refl 10946
law 10953
subst 10948 0 5194 10952 10954
= 1 10947
add0 59
law 10957
subst 10956 10946 59 10958 10954
subst 10945 10946 10940 10955 10959
= 10943 70
refl 10939
law 10962
subst 10961 1674 1 2813 10963
subst 10944 59 10940 10960 10964
mp 10941 10942 10965
* 116 9847
= 10967 1
* 17 9
* 116 9845
= 10970 1
+ 68 17
* 116 18
+ 10973 116
= 10974 1
+ 71 17
+ 295 152
+ 10977 116
= 10978 1
+ 70 17
+ 69 10980
+ 152 116
+ 295 10982
= 10983 296
mulS 17 1
law 10985
subst 9523 224 10980 10986 9525
refl 10981
law 10988
subst 10984 10980 224 10987 10989
+ 10977 1
+ 295 7238
= 10991 10992
+ 7619 1
+ 516 8
= 10994 10995
all 10996
spec 23 69 1173
spec 10997 70 10998
spec 10993 17 10999
subst 10979 10981 10935 10990 11000
= 10974 6122
refl 10972
law 11003
subst 11002 68 71 1173 11004
subst 10975 10976 10935 11001 11005
mulS 17 8
law 11007
subst 10971 10972 10935 11006 11008
= 10967 329
refl 10934
law 11011
subst 11010 9832 9 9850 11012
subst 10968 10969 10935 11009 11013
intro 11014
gen 11015
mp 10938 10966 11016
gen 11017
gen 11018
mp 75 10933 11019
intro 11020
* 197 5
= 225 11022
imp 65 11023
all 11024
= 10879 48
ind 65
= 5194 1
subst 2638 48 0 2637 2640
subst 11028 0 48 11029 10883
mp 11026 11027 11030
= 9605 1
+ 59 5
+ 69 17
= 11034 1
+ 64 5
* 6 17
= 1 11037
spec 62 1 1173
spec 61 5 11039
refl 11022
law 11041
subst 11038 11022 11036 11040 11042
= 11034 42
refl 11033
law 11045
subst 11044 59 64 1173 11046
subst 11035 11036 11022 11043 11047
mulS 5 1
law 11049
subst 11032 11033 11022 11048 11050
intro 11051
gen 11052
mp 11025 11031 11053
gen 11054
mp 67 11021 11055
intro 11056
* 6 197
+ 225 197
= 11058 11059
imp 61 11060
all 11061
+ 10879 0
= 9329 11063
ind 61
= 9333 1
= 1 5195
add0 10879
law 11068
refl 11063
law 11070
subst 11067 11063 10879 11069 11071
= 1 5194
refl 10879
law 11074
subst 11073 10879 0 10883 11075
subst 1502 10879 11063 11072 11076
subst 11066 0 11063 11077 9337
mp 11064 11065 11078
* 172 6
= 11080 1
+ 7782 172
= 11082 1
+ 60 6
+ 69 5
+ 11085 172
= 11086 1
+ 60 5
s 11088
+ 11085 17
s 11090
= 11091 1
+ 11033 1
s 11093
+ 11034 5
s 11095
= 11096 1
+ 11033 197
+ 11034 6
= 11099 10077
= 1 9605
refl 225
law 11102
subst 11101 225 11033 11050 11103
refl 11098
law 11105
subst 11100 11033 225 11104 11106
= 1 11099
addS 11033 1
law 11109
subst 11108 11098 11094 11110 11106
subst 11097 11098 11059 11107 11111
= 11091 197
+ 11085 1
+ 270 5
= 11114 11115
+ 7575 1
+ 296 5
= 11117 11118
all 11119
spec 29 59 1173
spec 11120 1 11121
spec 11116 5 11122
refl 11089
law 11124
subst 11113 11088 11093 11123 11125
subst 11092 11094 11059 11112 11126
addS 60 5
law 11128
subst 11087 11089 11059 11127 11129
= 11082 10081
subst 11131 58 60 1173 9456
subst 11083 11084 11059 11130 11132
mulS 6 1
law 11134
subst 11081 9454 11059 11133 11135
intro 11136
gen 11137
mp 11062 11079 11138
gen 11139
mp 63 11057 11140
intro 11141
= 1530 197
imp 56 11143
all 11144
* 51 0
= 11146 0
ind 56
mul0 51
law 11149
mp 11147 11148 11150
* 51 6
= 11152 1
+ 55 51
+ 1401 51
= 11155 1
+ 55 0
s 11157
+ 1401 0
s 11159
= 11160 1
subst 2823 55 1 1173 2826
= 11160 197
add0 55
law 11164
refl 11158
law 11166
subst 11163 11157 55 11165 11167
subst 11161 2792 197 11162 11168
addS 55 0
law 11170
subst 11156 11158 197 11169 11171
mulS 51 1
law 11173
subst 11153 11154 197 11172 11174
intro 11175
gen 11176
mp 11145 11151 11177
mp 57 11142 11178
intro 11179
= 3480 1
+ 10879 1
+ 5194 5
= 11183 1
= 11183 13
refl 11182
law 11186
subst 11185 10879 0 10883 11187
subst 11184 2 1 7577 11188
mulS 1 0
law 11190
subst 11181 11182 1 11189 11191
gen 11192
mp 54 11180 11193
intro 11194
* 0 197
= 11196 0
imp 49 11197
all 11198
= 888 0
ind 49
mp 11200 11201 3637
* 0 6
= 11203 1
+ 48 0
+ 694 0
= 11206 1
add0 48
law 11208
subst 11207 48 0 1173 11209
mulS 0 1
law 11211
subst 11204 11205 0 11210 11212
intro 11213
gen 11214
mp 11199 11202 11215
mp 50 11195 11216
intro 11217
= 117 25
imp 11219 5230
= 132 8
imp 11221 5305
all 11222
spec 40 17 1173
spec 11223 5 11224
spec 11220 1 11225
= 642 1
spec 14 5 2803
subst 11227 13 8 11228 1173
subst 6778 42 8 11229 6125
mp 36 11226 11230
intro 11231
gen 11232
gen 11233
gen 11234
mp 47 11218 11235
intro 11236
+ 17 197
= 11238 9832
imp 11239 37
imp 38 11240
all 11241
= 2809 1674
imp 11243 108
ind 38
subst 10847 1674 1 2813 1173
subst 532 2809 1 11246 6892
intro 11247
mp 11244 11245 11248
= 10138 9
inj 25 8
law 11251
+ 116 6
= 11253 1
subst 11254 9832 9 9850 1173
= 1 11253
addS 17 1
law 11257
refl 11238
law 11259
subst 11256 11238 10138 11258 11260
subst 10141 11238 9 11255 11261
mp 11250 11252 11262
mp 36 1173 11263
intro 11264
intro 11265
gen 11266
mp 11242 11249 11267
gen 11268
gen 11269
mp 41 11237 11270
intro 11271
+ 116 18
= 11273 1
+ 615 5
= 11275 1
+ 6541 1
+ 17 117
= 632 11278
spec 4114 17 4115
spec 11279 1 11280
= 11275 13
refl 19
law 11283
subst 11282 18 6541 6547 11284
subst 11276 11277 31 11281 11285
= 1 11275
+ 615 1
+ 116 25
= 11288 11289
spec 7082 5 7083
spec 11290 1 11291
subst 11287 19 20 11292 11284
subst 11274 19 31 11286 11293
gen 11294
gen 11295
gen 11296
mp 35 11272 11297
intro 11298
+ 17 13
+ 139 17
= 1 11301
spec 7082 1 7083
spec 4113 5 11303
refl 26
law 11305
subst 11302 26 11300 11304 11306
= 11273 117
refl 20
law 11309
subst 11308 8 13 8479 11310
subst 11274 11300 26 11307 11311
subst 11276 20 26 11312 11292
gen 11313
gen 11314
gen 11315
mp 30 11299 11316
intro 11317
+ 18 197
+ 17 9832
= 11319 11320
imp 21 11321
all 11322
+ 8 0
+ 5 1674
= 11324 11325
ind 21
+ 18 0
= 11328 1
= 18 25
= 1 2809
refl 1674
law 11332
subst 11331 1674 1 2813 11333
subst 11330 1 1674 11334 6894
add0 8
law 11336
subst 11329 8 11325 11335 11337
mp 11326 11327 11338
+ 615 6
= 11340 1
s 19
s 11275
= 11343 1
s 20
s 11273
= 11346 1
+ 17 9
+ 116 9845
= 11349 117
refl 11348
law 11351
subst 11350 9 9832 9853 11352
= 1 11349
addS 17 8
law 11355
subst 11354 11348 11345 11356 11352
subst 11347 11348 11320 11353 11357
= 11343 197
refl 11342
law 11360
subst 11359 19 20 1173 11361
subst 11344 11345 11320 11358 11362
addS 18 1
law 11364
subst 11341 11342 11320 11363 11365
intro 11366
gen 11367
mp 11323 11339 11368
gen 11369
gen 11370
mp 24 11318 11371
intro 11372
+ 197 5
= 9832 11374
imp 14 11375
all 11376
= 1674 2
ind 14
= 1 8514
refl 2
law 11381
subst 11380 2 1 7577 11382
subst 10845 1 2 11383 2813
mp 11378 11379 11384
s 13
+ 6 17
= 1 11387
spec 11 1 1173
spec 10 5 11389
refl 11374
law 11391
subst 11388 11374 11386 11390 11392
= 9845 197
refl 9
law 11395
subst 11394 8 13 1173 11396
subst 9846 11386 11374 11393 11397
subst 10089 9 11374 11398 9850
intro 11399
gen 11400
mp 11377 11385 11401
gen 11402
mp 16 11373 11403
intro 11404
+ 6 197
s 9832
= 11406 11407
imp 10 11408
all 11409
+ 197 0
= 11411 2808
ind 10
+ 6 0
= 11414 1
subst 10031 1 1674 11334 10053
add0 197
law 11417
subst 11415 197 2808 11416 11418
mp 11412 11413 11419
+ 172 6
= 11421 1
s 7
s 10090
= 11424 1
s 9
s 9845
= 11427 197
refl 11426
law 11429
subst 11428 9 9832 9853 11430
= 11424 197
refl 11423
law 11433
subst 11432 7 9 1173 11434
subst 11425 11426 11407 11431 11435
addS 6 1
law 11437
subst 11422 11423 11407 11436 11438
intro 11439
gen 11440
mp 11410 11420 11441
gen 11442
mp 12 11405 11443
intro 11444
+ 0 197
= 11446 197
imp 3 11447
all 11448
= 3632 0
ind 3
mp 11450 11451 3634
+ 0 6
= 11453 1
s 2
s 8514
= 11456 197
refl 11455
law 11458
subst 11457 2 1 1173 11459
addS 0 1
law 11461
subst 11454 11455 197 11460 11462
intro 11463
gen 11464
mp 11449 11452 11465
mp 4 11445 11466"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 15
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 9 result6
    (link Peanis.Theory.pa target part6.rest 15 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n1) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n1) = n0)))))) :=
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
