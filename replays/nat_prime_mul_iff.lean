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
v n2
v n1
* 5 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
* 6 3
v n3
* 14 5
= 13 15
imp 16 9
all 17
imp 18 9
= 3 1
imp 20 9
= 3 7
imp 21 22
imp 19 23
all 24
imp 25 9
imp 12 26
imp 27 9
= 4 5
imp 29 9
all 30
imp 31 9
= 13 14
imp 33 9
all 34
imp 35 9
= 3 5
imp 21 37
imp 36 38
all 39
imp 40 9
imp 32 41
imp 42 9
imp 43 21
imp 44 9
imp 45 9
= 4 6
imp 47 9
all 48
imp 49 9
= 13 5
imp 51 9
all 52
imp 53 9
= 3 6
imp 21 55
imp 54 56
all 57
imp 58 9
imp 50 59
imp 60 9
= 6 1
imp 62 9
imp 61 63
imp 64 9
imp 46 65
imp 28 66
imp 66 28
imp 68 9
imp 67 69
imp 70 9
all 71
all 72"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 6
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
s 17
+ 116 1
= 117 6
imp 118 83
all 119
imp 120 83
imp 97 121
all 122
all 123
= 7 5
imp 125 83
all 126
imp 127 83
imp 128 83
all 129
= 117 5
imp 131 83
all 132
imp 133 83
imp 93 83
imp 134 135
all 136
all 137
= 1 0
imp 139 83
s 1
= 5 141
imp 142 83
all 143
imp 144 83
imp 140 145
all 146
imp 97 83
= 8 17
imp 149 83
all 150
imp 151 83
imp 148 152
all 153
all 154
= 8 0
imp 156 139
all 157
all 158
* 17 141
* 5 141
= 160 161
imp 162 37
imp 106 163
all 164
all 165
all 166
all 163
all 168
all 169
= 48 5
imp 171 83
all 172
imp 173 83
imp 174 139
all 175
= 70 5
imp 177 83
all 178
imp 179 83
= 5 0
imp 181 83
imp 140 182
imp 180 183
all 184
all 185
s 51
+ 187 1
= 188 17
imp 189 83
all 190
imp 191 83
= 59 101
imp 193 83
all 194
imp 195 83
= 1 51
imp 197 83
= 1 17
imp 198 199
imp 196 200
all 201
imp 202 83
imp 192 203
imp 204 83
imp 205 198
imp 206 83
imp 207 83
= 188 5
imp 209 83
all 210
imp 211 83
= 59 17
imp 213 83
all 214
imp 215 83
= 1 5
imp 198 217
imp 216 218
all 219
imp 220 83
imp 212 221
imp 222 83
= 5 51
imp 224 83
imp 223 225
imp 226 83
imp 208 227
= 188 69
imp 229 83
all 230
imp 231 83
* 101 17
= 59 233
imp 234 83
all 235
imp 236 83
= 1 69
imp 198 238
imp 237 239
all 240
imp 241 83
imp 232 242
imp 243 83
imp 228 244
imp 244 228
hyp
= 70 17
refl 1
law 249
subst 217 1 51 247 250
spec 53 5 247
subst 248 51 1 251 252
subst 223 59 5 253 247
mp 205 247 254
mp 197 255 247
intro 256
intro 257
= 17 141
imp 259 83
all 260
spec 146 5 247
= 59 0
imp 263 83
= 70 69
imp 265 83
all 266
imp 267 83
* 101 1
= 269 5
imp 270 83
all 271
imp 272 83
= 17 0
imp 274 83
imp 140 275
imp 273 276
spec 185 5 247
spec 277 59 278
= 59 59
spec 266 1 247
refl 59
law 282
mp 280 281 283
intro 284
mp 268 279 285
= 0 59
+ 51 1
= 288 69
imp 289 83
all 290
imp 291 83
= 288 5
imp 293 83
all 294
imp 295 83
= 0 1
imp 297 83
imp 296 298
spec 137 0 247
spec 299 59 300
= 288 187
imp 302 83
all 303
imp 304 83
imp 212 296
imp 305 306
= 288 17
imp 308 83
all 309
imp 310 83
imp 97 296
imp 311 312
all 313
spec 114 51 247
spec 314 187 315
spec 307 59 316
spec 91 51 247
mp 305 317 318
mp 232 247 247
intro 320
intro 321
mp 243 247 322
intro 323
dne 324
mp 232 319 325
mp 292 301 326
subst 238 59 0 247 283
mp 287 327 328
intro 329
mp 264 286 330
mp 182 262 331
* 51 141
= 161 333
= 160 333
= 17 51
imp 335 336
* 101 141
= 338 161
= 101 5
imp 339 340
all 341
spec 169 5 247
spec 342 51 343
spec 337 1 344
= 70 55
* 17 101
= 347 1
* 51 17
= 233 1
* 51 101
= 1 351
spec 56 17 247
refl 349
law 354
subst 352 349 17 353 355
= 1 101
imp 336 83
= 269 233
imp 359 83
all 360
imp 361 83
v n4
* 363 101
= 59 364
imp 365 83
all 366
imp 367 83
= 1 233
imp 198 369
imp 368 370
= 188 233
imp 372 83
all 373
imp 374 83
all 371
imp 376 83
imp 375 377
mp 376 247 247
intro 379
intro 380
mp 378 247 381
intro 382
dne 383
spec 371 17 384
= 69 69
spec 360 5 247
refl 69
law 388
mp 386 387 389
intro 390
mp 362 385 391
mp 358 392 247
refl 17
law 394
subst 357 17 69 393 395
subst 350 17 349 356 396
* 5 17
* 1 101
= 269 399
spec 66 17 247
spec 400 5 401
subst 369 69 398 402 389
subst 348 69 349 397 403
subst 346 17 141 247 404
mp 334 345 405
mp 224 247 406
intro 407
gen 408
mp 261 332 409
intro 410
dne 411
mp 197 258 412
mp 207 247 413
intro 414
dne 415
mp 227 247 416
intro 417
= 64 5
refl 5
law 420
subst 199 5 51 247 421
spec 56 1 247
subst 419 51 5 422 423
subst 223 59 1 424 247
mp 223 247 425
mp 224 426 247
intro 427
mp 227 247 428
intro 429
mp 225 418 430
intro 431
dne 432
intro 433
intro 434
mp 246 247 435
subst 238 59 1 424 283
subst 223 1 59 437 247
intro 438
mp 224 247 247
intro 440
intro 441
mp 226 247 442
intro 443
dne 444
mp 224 439 445
intro 446
mp 223 247 247
intro 448
intro 449
mp 226 247 450
intro 451
dne 452
mp 223 447 453
intro 454
mp 208 247 247
mp 227 455 456
mp 244 247 457
intro 458
subst 238 59 5 253 283
subst 223 5 59 460 247
intro 461
mp 197 247 247
intro 463
intro 464
mp 206 247 465
intro 466
dne 467
mp 197 462 468
intro 469
mp 205 247 247
intro 471
intro 472
mp 206 247 473
intro 474
dne 475
mp 205 470 476
intro 477
mp 207 478 247
mp 244 247 479
intro 480
mp 208 459 481
intro 482
dne 483
intro 484
mp 245 436 485
intro 486
gen 487
gen 488
intro 489
spec 175 1 247
subst 216 5 0 247 247
mp 174 491 492
mp 139 247 493
intro 494
intro 495
intro 496
gen 497
gen 498
mp 186 490 499
intro 500
= 17 1
spec 49 1 247
* 0 5
= 1 504
refl 48
law 506
subst 505 48 5 247 507
subst 502 48 0 503 508
mp 181 247 509
intro 510
gen 511
mp 173 247 512
intro 513
dne 514
intro 515
gen 516
mp 176 501 517
intro 518
imp 106 83
= 161 160
= 25 101
imp 522 83
all 523
imp 524 83
= 102 363
imp 526 83
all 527
imp 528 83
= 160 338
= 17 101
imp 530 531
imp 529 532
+ 363 1
= 534 17
imp 535 83
all 536
imp 537 83
imp 538 341
all 539
spec 166 5 247
spec 540 17 541
spec 533 1 542
= 534 5
imp 544 83
all 545
imp 546 83
imp 547 83
= 8 363
imp 549 83
all 550
imp 551 83
imp 548 552
spec 154 17 247
spec 553 5 554
mp 520 555 247
mp 525 543 556
* 101 6
= 1 558
refl 160
law 560
subst 559 160 161 247 561
mp 521 557 562
subst 199 5 17 563 421
mp 37 247 564
intro 565
= 534 101
imp 567 83
all 568
imp 569 83
= 338 160
= 101 17
imp 571 572
imp 570 573
v n5
+ 575 1
= 576 17
imp 577 83
all 578
imp 579 83
* 363 141
= 581 161
= 363 5
imp 582 583
imp 580 584
all 585
spec 166 17 247
spec 586 5 587
spec 574 1 588
mp 106 589 247
mp 162 590 247
mp 37 247 591
intro 592
mp 520 566 593
intro 594
dne 595
intro 596
gen 597
gen 598
gen 599
mp 170 519 600
intro 601
* 1 6
= 603 0
= 363 1
= 363 534
subst 217 1 0 247 250
+ 363 0
= 1 608
+ 101 0
add0 101
law 611
refl 610
law 613
subst 609 610 101 612 614
subst 606 0 1 607 615
subst 605 102 17 247 616
intro 617
+ 64 1
= 619 0
+ 398 1
= 621 0
imp 622 139
spec 158 64 247
spec 623 1 624
+ 398 5
= 626 1
* 5 116
= 1 628
mulS 1 5
law 630
refl 603
law 632
subst 629 603 619 631 633
subst 627 603 0 247 634
mp 620 625 635
mp 139 618 636
intro 637
+ 558 603
+ 558 0
= 639 640
+ 1 628
+ 1 0
= 642 643
= 628 0
imp 644 645
s 101
* 17 647
+ 1 648
= 649 13
= 648 5
imp 650 651
all 652
spec 46 603 247
spec 653 0 654
spec 646 558 655
* 363 116
+ 657 628
= 658 1
* 102 6
+ 363 5
* 661 116
= 662 1
* 17 6
* 101 116
= 665 1
+ 657 0
= 1 667
add0 558
law 669
refl 640
law 671
subst 668 640 558 670 672
= 1 657
refl 558
law 675
subst 674 558 664 247 676
subst 666 558 640 673 677
* 1 116
= 662 679
refl 660
law 681
subst 680 102 17 247 682
subst 663 664 640 678 683
* 5 101
+ 685 101
+ 64 686
+ 1 687
= 1 662
+ 1 101
+ 51 5
* 690 691
+ 5 363
+ 51 17
* 693 694
= 695 1
+ 1 64
+ 697 686
+ 5 398
+ 699 1
+ 5 621
= 700 701
spec 23 1 247
spec 22 64 703
spec 702 686 704
* 1 691
* 101 691
+ 706 707
* 5 694
* 363 694
+ 709 710
= 711 1
+ 697 707
+ 699 710
= 714 700
= 710 1
+ 101 685
+ 1 363
= 534 718
spec 15 101 247
spec 719 685 720
* 101 51
* 101 5
+ 722 723
* 363 51
* 363 17
+ 725 726
= 727 1
+ 101 723
+ 363 726
= 730 534
* 363 1
* 1 363
= 732 733
spec 66 101 247
spec 734 5 735
refl 729
law 737
subst 731 723 685 736 738
+ 1 726
= 727 740
spec 53 101 247
refl 724
law 743
subst 741 722 101 742 744
subst 728 729 717 739 745
* 363 288
+ 725 732
= 747 748
* 575 8
* 575 5
* 575 1
+ 751 752
= 750 753
all 754
spec 74 101 247
spec 755 51 756
spec 749 5 757
subst 716 724 717 746 758
subst 716 717 686 721 759
refl 713
law 761
subst 715 707 686 760 762
+ 1 710
= 711 764
= 709 1
+ 52 64
* 5 51
+ 768 398
+ 1 398
= 769 770
spec 53 1 247
refl 767
law 773
subst 771 52 1 772 774
* 5 288
+ 768 59
= 776 777
spec 74 1 247
spec 73 51 779
spec 778 5 780
subst 766 767 697 775 781
refl 708
law 783
subst 765 706 697 782 784
subst 712 713 698 763 785
* 693 1
+ 59 732
= 787 788
spec 80 1 247
spec 79 101 790
spec 789 691 791
subst 696 708 698 786 792
subst 696 698 688 705 793
* 690 6
* 693 116
= 796 787
= 116 1
+ 5 51
= 25 42
spec 15 5 247
spec 800 51 801
+ 17 51
= 1 803
= 803 1
+ 5 0
s 806
+ 17 0
s 808
= 809 141
add0 5
law 811
refl 807
law 813
subst 810 806 5 812 814
addS 5 0
law 816
subst 805 807 6 815 817
refl 799
law 819
subst 804 799 6 818 820
subst 798 799 691 802 821
refl 795
law 823
subst 797 6 691 822 824
spec 719 1 720
subst 680 102 690 826 682
subst 663 795 692 825 827
subst 663 692 688 794 828
subst 689 660 688 829 682
+ 686 697
* 17 363
+ 832 363
+ 833 699
= 834 1
+ 64 101
+ 1 836
+ 685 837
+ 398 363
+ 5 839
+ 832 840
= 841 1
+ 685 836
+ 1 843
+ 832 839
+ 5 845
= 846 8
+ 832 621
+ 832 1
+ 398 849
= 848 850
* 101 575
+ 852 8
+ 852 1
+ 5 854
= 853 855
all 856
spec 34 685 247
spec 857 64 858
spec 851 101 859
refl 844
law 861
subst 847 843 687 860 862
+ 832 8
+ 5 849
= 864 865
spec 857 1 858
spec 866 836 867
subst 842 844 688 863 868
+ 101 697
+ 685 870
+ 363 699
+ 832 872
= 873 849
= 872 1
+ 101 64
+ 1 876
+ 363 398
+ 5 878
= 879 8
spec 719 64 720
refl 877
law 882
subst 880 876 836 881 883
+ 363 8
+ 5 534
= 885 886
+ 575 8
+ 5 576
= 888 889
all 890
spec 34 101 247
spec 891 1 892
spec 887 64 893
subst 875 877 837 884 894
refl 871
law 896
subst 874 870 837 895 897
+ 833 1
+ 832 534
= 899 900
+ 852 5
+ 902 1
= 903 853
all 904
spec 23 685 247
spec 905 101 906
spec 901 697 907
subst 835 871 838 898 908
subst 835 838 688 869 909
+ 686 603
+ 833 628
= 912 899
= 628 1
= 628 59
subst 915 6 691 822 633
subst 914 706 697 782 916
refl 911
law 918
subst 913 603 697 917 919
= 658 642
= 657 1
= 657 732
subst 923 6 691 822 676
subst 922 707 686 760 924
refl 639
law 926
subst 921 558 686 925 927
subst 659 911 831 920 928
subst 659 831 688 910 929
subst 659 688 660 830 930
subst 659 660 640 684 931
mp 641 656 932
mp 604 638 933
mp 572 247 934
intro 935
gen 936
mp 105 247 937
intro 938
dne 939
intro 940
intro 941
gen 942
gen 943
gen 944
mp 167 602 945
intro 946
+ 5 141
= 948 0
= 141 0
imp 949 950
imp 157 951
all 952
= 643 0
= 0 0
imp 954 955
ind 157
refl 0
law 958
intro 959
mp 956 957 960
= 9 0
nz 8
law 963
s 18
= 965 1
+ 17 6
= 1 967
addS 5 1
law 969
refl 948
law 971
subst 968 948 9 970 972
subst 966 948 0 247 973
mp 962 964 974
intro 975
dne 976
intro 977
intro 978
gen 979
mp 953 961 980
gen 981
mp 159 947 982
intro 983
imp 134 83
= 8 116
imp 986 83
all 987
imp 988 83
imp 985 989
all 990
imp 154 991
all 992
imp 86 83
imp 156 83
all 995
imp 996 83
imp 994 997
all 998
ind 154
spec 86 1 247
mp 86 247 1001
intro 1002
dne 1003
intro 1004
gen 1005
mp 999 1000 1006
spec 146 1 247
mp 140 1008 247
= 25 647
imp 1010 83
all 1011
imp 1012 83
s 363
= 8 1014
imp 1015 83
all 1016
imp 1017 83
subst 199 5 141 247 421
= 8 101
imp 1020 83
all 1021
imp 1022 83
spec 123 1 247
spec 122 17 1024
imp 110 83
spec 553 1 247
+ 647 1
= 1028 17
imp 1029 83
all 1030
imp 1031 83
+ 1014 1
= 1033 5
imp 1034 83
all 1035
imp 1036 83
= 1033 6
imp 1038 83
all 1039
imp 1040 83
imp 547 1041
spec 123 17 247
spec 1042 1 1043
mp 110 1044 247
subst 1037 141 5 1019 1045
mp 1032 247 1046
intro 1047
mp 1026 1027 1048
mp 1023 1025 1049
subst 1018 141 5 1019 1050
mp 1013 247 1051
intro 1052
gen 1053
mp 144 1009 1054
intro 1055
dne 1056
mp 989 247 1057
intro 1058
= 8 647
imp 1060 83
all 1061
imp 1062 83
spec 86 6 247
subst 1063 0 1 607 1064
mp 989 247 1065
intro 1066
mp 140 1059 1067
intro 1068
dne 1069
intro 1070
gen 1071
intro 1072
gen 1073
mp 993 1007 1074
mp 155 984 1075
intro 1076
imp 950 83
= 6 141
imp 1079 83
all 1080
imp 1081 83
imp 1078 1082
imp 146 1083
all 1084
imp 955 83
= 0 141
imp 1087 83
all 1088
imp 1089 83
imp 1086 1090
ind 146
mp 955 247 959
intro 1093
dne 1094
intro 1095
mp 1091 1092 1096
= 141 141
spec 1080 1 247
refl 141
law 1100
mp 1098 1099 1101
intro 1102
intro 1103
intro 1104
gen 1105
mp 1085 1097 1106
mp 147 1077 1107
intro 1108
= 117 17
imp 1110 83
all 1111
imp 1112 83
spec 129 5 247
= 1028 5
imp 1115 83
all 1116
imp 1117 83
imp 97 1118
imp 1032 1119
= 1033 17
imp 1121 83
all 1122
imp 1123 83
imp 97 1037
imp 1124 1125
all 1126
spec 114 6 247
spec 1127 1 1128
spec 1120 5 1129
mp 134 1130 247
spec 99 1 247
spec 98 5 1132
subst 199 5 1 247 421
mp 217 1133 1134
mp 152 1131 1135
mp 1113 1114 1136
intro 1137
intro 1138
gen 1139
gen 1140
mp 138 1109 1141
intro 1142
nz 1
law 1144
= 948 806
+ 1 6
= 1147 643
= 6 0
imp 1148 1149
+ 1 116
= 1151 13
= 116 5
imp 1152 1153
all 1154
spec 46 141 247
spec 1155 0 1156
spec 1150 5 1157
= 967 1
+ 116 5
= 1160 1
= 1 808
refl 806
law 1163
subst 1162 806 5 812 1164
subst 1161 5 806 1165 247
+ 51 13
= 1 1160
+ 691 1
+ 694 5
= 1170 1
+ 51 8
+ 51 18
= 1173 288
spec 800 1 801
refl 1172
law 1176
subst 1174 8 13 1175 1177
+ 694 1
+ 51 25
= 1179 1180
= 1169 1172
all 1182
spec 23 51 247
spec 1183 5 1184
spec 1181 1 1185
subst 1171 1172 1167 1178 1186
= 1160 13
refl 7
law 1189
subst 1188 6 691 822 1190
subst 1161 1169 1167 1187 1191
subst 1168 7 1167 1192 1190
+ 5 288
+ 17 691
= 1195 1
+ 17 288
= 1197 1180
+ 101 8
+ 5 102
= 1199 1200
all 1201
spec 34 5 247
spec 1202 51 1203
spec 1198 1 1204
subst 1196 1172 1167 1178 1205
= 967 25
= 6 1
+ 1 51
spec 15 1 247
spec 14 51 1210
= 1 799
= 799 1
s 643
= 807 141
add0 1
law 1216
refl 1214
law 1218
subst 1215 643 1 1217 1219
addS 1 0
law 1221
subst 1213 1214 141 1220 1222
refl 1209
law 1224
subst 1212 1209 141 1223 1225
subst 1208 1209 288 1211 1226
subst 1207 141 288 1227 972
subst 1159 1194 1167 1206 1228
subst 1159 1167 7 1193 1229
subst 1159 7 806 1166 1230
mp 1146 1158 1231
mp 950 1145 1232
mp 83 247 1233
intro 1234
gen 1235
mp 127 247 1236
intro 1237
dne 1238
intro 1239
gen 1240
mp 130 1143 1241
intro 1242
= 1028 116
imp 1244 83
all 1245
imp 1246 83
spec 1245 1 247
+ 647 5
= 1249 141
+ 101 5
= 1 1251
refl 25
law 1253
subst 1252 25 5 247 1254
subst 199 5 25 1255 421
= 1249 1
+ 51 42
s 25
s 1251
= 1 1260
= 1260 1
+ 42 51
+ 5 101
+ 1264 51
= 1265 1
+ 1 694
= 1194 1172
spec 34 1 247
spec 33 51 1269
spec 1268 17 1270
+ 1 803
+ 101 51
+ 5 1273
= 1274 8
= 102 690
spec 15 17 247
spec 1276 51 1277
refl 1272
law 1279
subst 1275 803 694 1278 1280
+ 1264 1
= 1282 1200
spec 22 17 703
spec 1283 51 1284
subst 1266 1272 1267 1281 1285
subst 1266 1267 1258 1271 1286
s 42
= 1 1265
+ 42 0
s 1290
+ 1264 0
s 1292
= 1293 141
add0 42
law 1295
refl 1291
law 1297
subst 1294 1290 42 1296 1298
addS 42 0
law 1300
subst 1266 1291 1288 1299 1301
refl 1263
law 1303
subst 1289 1263 1288 1302 1304
= 1260 141
spec 1276 1 1277
refl 1259
law 1308
subst 1306 25 42 1307 1309
subst 1262 1288 1263 1305 1310
subst 1262 1263 1258 1287 1311
subst 1261 1259 1258 1312 1309
+ 51 101
+ 1314 5
= 1315 1
+ 51 1251
= 1317 288
refl 1180
law 1319
subst 1318 25 42 1307 1320
+ 1314 1
+ 51 102
= 1322 1323
spec 1183 17 1184
spec 1324 1 1325
subst 1316 1180 1258 1321 1326
= 1249 13
= 647 1
= 1 1273
= 1273 1
s 610
= 1332 141
add0 17
law 1334
refl 809
law 1336
subst 1333 808 17 1335 1337
addS 17 0
law 1339
subst 1331 809 116 1338 1340
refl 803
law 1342
subst 1330 803 116 1341 1343
subst 1329 803 694 1278 1344
refl 117
law 1346
subst 1328 116 694 1345 1347
subst 1257 1179 1258 1327 1348
subst 1257 1258 1259 1313 1349
subst 1250 25 5 1256 1350
mp 118 1248 1351
intro 1352
mp 1247 247 1353
intro 1354
gen 1355
mp 96 247 1356
intro 1357
dne 1358
intro 1359
gen 1360
gen 1361
mp 124 1243 1362
intro 1363
= 576 101
imp 1365 83
all 1366
imp 1367 83
= 885 17
spec 1366 8 247
+ 575 18
= 1371 1
= 1 661
refl 102
law 1374
subst 1373 102 17 247 1375
subst 357 17 102 1376 395
= 1371 13
= 1 363
+ 575 17
= 1 1380
refl 661
law 1382
subst 1381 661 101 247 1383
refl 101
law 1385
subst 1379 101 661 1384 1386
+ 1 693
+ 661 1
+ 1380 5
= 1 1390
= 1390 1
+ 693 1
+ 17 575
+ 1394 5
= 1395 1
+ 5 718
spec 1202 1 1203
spec 32 363 1398
+ 575 5
+ 17 1400
= 1401 25
+ 1 575
= 576 1403
spec 15 363 247
spec 1404 1 1405
refl 886
law 1407
subst 1402 534 718 1406 1408
+ 1394 1
+ 17 576
= 1410 1411
+ 1251 1
= 1413 1199
all 1414
spec 23 5 247
spec 1415 363 1416
spec 1412 1 1417
subst 1396 886 1397 1409 1418
subst 1396 1397 1388 1399 1419
= 1390 13
spec 1404 5 1405
refl 1389
law 1423
subst 1421 661 693 1422 1424
subst 1392 1393 1388 1420 1425
subst 1391 1389 1388 1426 1424
+ 363 13
+ 5 17
+ 575 1429
= 1430 1
+ 1 661
+ 5 1380
= 1433 8
refl 1432
law 1435
subst 1434 661 693 1422 1436
v n6
+ 1438 8
+ 1438 1
+ 5 1440
= 1439 1441
all 1442
spec 34 363 247
spec 1443 1 1444
spec 890 5 1445
subst 1431 1432 1388 1437 1446
= 1371 576
refl 885
law 1449
subst 1448 8 13 1175 1450
subst 1372 1428 1388 1447 1451
subst 1372 1388 1389 1427 1452
subst 1378 661 101 1387 1453
subst 1372 102 17 1377 1454
mp 1369 1370 1455
intro 1456
mp 1368 247 1457
intro 1458
gen 1459
mp 105 247 1460
intro 1461
dne 1462
mp 538 247 1463
intro 1464
gen 1465
mp 105 247 1466
intro 1467
dne 1468
intro 1469
intro 1470
gen 1471
gen 1472
gen 1473
mp 115 1364 1474
intro 1475
= 806 1
spec 95 0 247
= 808 1
subst 1479 5 1 247 812
mp 1477 1478 1480
intro 1481
intro 1482
gen 1483
gen 1484
mp 100 1476 1485
intro 1486
= 1209 141
spec 89 51 247
= 1 6
subst 1490 141 288 1227 1101
subst 1213 288 141 1491 1211
mp 1488 1489 1492
intro 1493
gen 1494
mp 92 1487 1495
intro 1496
spec 84 1 247
spec 3 1 247
mp 3 1498 1499
intro 1500
gen 1501
mp 87 1497 1502
intro 1503
+ 101 17
* 1505 5
= 1506 1
* 1 18
* 5 1505
= 1509 1
* 1 17
+ 1511 64
+ 685 398
= 1513 1
+ 70 64
+ 723 398
+ 723 1
= 1516 1517
spec 66 1 247
spec 65 5 1519
refl 1515
law 1521
subst 1518 64 59 1520 1522
= 1513 770
spec 65 17 1519
refl 1512
law 1526
subst 1524 1511 70 1525 1527
subst 1514 1515 77 1523 1528
* 5 102
+ 685 59
= 1530 1531
spec 73 17 779
spec 1532 5 1533
subst 1510 1512 77 1529 1534
* 1505 1
* 1 1505
= 1536 1537
spec 66 18 247
spec 1538 1 1539
subst 1507 1508 77 1535 1540
gen 1541
gen 1542
gen 1543
mp 81 1504 1544
intro 1545
* 17 948
+ 69 160
= 1547 1548
imp 72 1549
all 1550
* 5 643
* 5 0
+ 59 1553
= 1552 1554
ind 72
* 17 806
= 1557 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1561 1562
* 17 0
= 1 1564
mul0 5
law 1566
refl 1553
law 1568
subst 1565 1553 0 1567 1569
refl 1560
law 1571
subst 1563 0 1553 1570 1572
= 1 1561
add0 59
law 1575
subst 1574 1560 59 1576 1572
subst 1559 1560 1554 1573 1577
= 1557 70
refl 1552
law 1580
subst 1579 643 1 1217 1581
subst 1558 59 1554 1578 1582
mp 1555 1556 1583
* 101 967
= 1585 1
* 17 9
* 101 965
= 1588 1
+ 68 17
* 101 18
+ 1591 101
= 1592 1
+ 71 17
+ 233 723
+ 1595 101
= 1596 1
+ 70 17
+ 69 1598
+ 723 101
+ 233 1600
+ 233 1
= 1601 1602
mulS 17 1
law 1604
subst 559 160 1598 1605 561
refl 1599
law 1607
subst 1603 1598 160 1606 1608
+ 1595 1
+ 233 1517
= 1610 1611
+ 364 5
+ 1613 1
+ 364 8
= 1614 1615
all 1616
spec 23 69 247
spec 1617 70 1618
spec 1612 17 1619
subst 1597 1599 1548 1609 1620
= 1592 690
refl 1590
law 1623
subst 1622 68 71 247 1624
subst 1593 1594 1548 1621 1625
mulS 17 8
law 1627
subst 1589 1590 1548 1626 1628
= 1585 269
refl 1547
law 1631
subst 1630 948 9 970 1632
subst 1586 1587 1548 1629 1633
intro 1634
gen 1635
mp 1551 1584 1636
gen 1637
gen 1638
mp 75 1546 1639
intro 1640
* 141 5
= 161 1642
imp 65 1643
all 1644
* 1 0
= 1646 48
ind 65
= 1553 1
subst 505 48 0 503 507
mul0 1
law 1651
subst 1649 0 48 1650 1652
mp 1647 1648 1653
= 664 1
+ 59 5
+ 69 17
= 1657 1
+ 64 5
* 6 17
= 1 1660
spec 62 1 247
spec 61 5 1662
refl 1642
law 1664
subst 1661 1642 1659 1663 1665
= 1657 42
refl 1656
law 1668
subst 1667 59 64 247 1669
subst 1658 1659 1642 1666 1670
mulS 5 1
law 1672
subst 1655 1656 1642 1671 1673
intro 1674
gen 1675
mp 1645 1654 1676
gen 1677
mp 67 1641 1678
intro 1679
* 6 141
+ 161 141
= 1681 1682
imp 61 1683
all 1684
* 141 0
+ 1646 0
= 1686 1687
ind 61
* 6 0
= 1690 1
+ 1553 0
= 1 1692
add0 1646
law 1694
refl 1687
law 1696
subst 1693 1687 1646 1695 1697
= 1 1553
refl 1646
law 1700
subst 1699 1646 0 1652 1701
subst 297 1646 1687 1698 1702
mul0 141
law 1704
subst 1691 0 1687 1703 1705
mp 1688 1689 1706
* 116 6
= 1708 1
+ 58 6
* 116 5
+ 1711 116
= 1712 1
+ 60 6
+ 69 5
+ 1715 116
= 1716 1
+ 60 5
s 1718
+ 1715 17
s 1720
= 1721 1
+ 1656 1
s 1723
+ 1657 5
s 1725
= 1726 1
+ 1656 141
+ 1657 6
= 1729 1147
= 1 664
refl 161
law 1732
subst 1731 161 1656 1673 1733
refl 1728
law 1735
subst 1730 1656 161 1734 1736
= 1 1729
addS 1656 1
law 1739
subst 1738 1728 1724 1740 1736
subst 1727 1728 1682 1737 1741
= 1721 141
+ 1715 1
+ 1562 5
= 1744 1745
+ 233 5
+ 1747 1
+ 1602 5
= 1748 1749
all 1750
spec 29 59 247
spec 1751 1 1752
spec 1746 5 1753
refl 1719
law 1755
subst 1743 1718 1723 1754 1756
subst 1722 1724 1682 1742 1757
addS 60 5
law 1759
subst 1717 1719 1682 1758 1760
= 1712 1151
refl 1710
law 1763
subst 1762 58 60 247 1764
subst 1713 1714 1682 1761 1765
mulS 6 1
law 1767
subst 1709 1710 1682 1766 1768
intro 1769
gen 1770
mp 1685 1707 1771
gen 1772
mp 63 1680 1773
intro 1774
= 333 141
imp 56 1776
all 1777
* 51 0
= 1779 0
ind 56
mul0 51
law 1782
mp 1780 1781 1783
* 51 6
= 1785 1
+ 55 51
* 51 5
+ 1788 51
= 1789 1
+ 55 0
s 1791
+ 1788 0
s 1793
= 1794 1
s 55
s 1788
= 1797 141
refl 1796
law 1799
subst 1798 55 1 247 1800
= 1794 141
add0 55
law 1803
refl 1792
law 1805
subst 1802 1791 55 1804 1806
subst 1795 1796 141 1801 1807
addS 55 0
law 1809
subst 1790 1792 141 1808 1810
mulS 51 1
law 1812
subst 1786 1787 141 1811 1813
intro 1814
gen 1815
mp 1778 1784 1816
mp 57 1775 1817
intro 1818
= 768 1
+ 1646 1
+ 1553 5
= 1822 1
= 1822 13
refl 1821
law 1825
subst 1824 1646 0 1652 1826
subst 1823 2 1 1499 1827
mulS 1 0
law 1829
subst 1820 1821 1 1828 1830
gen 1831
mp 54 1819 1832
intro 1833
* 0 141
= 1835 0
imp 49 1836
all 1837
* 0 0
= 1839 0
ind 49
mul0 0
law 1842
mp 1840 1841 1843
* 0 6
= 1845 1
+ 48 0
+ 504 0
= 1848 1
add0 48
law 1850
subst 1849 48 0 247 1851
mulS 0 1
law 1853
subst 1846 1847 0 1852 1854
intro 1855
gen 1856
mp 1838 1844 1857
mp 50 1834 1858
intro 1859
= 102 25
imp 1861 572
= 534 8
imp 1863 583
all 1864
spec 40 17 247
spec 1865 5 1866
spec 1862 1 1867
= 1251 1
= 1264 1
spec 14 5 1210
subst 1870 13 8 1871 247
subst 1869 42 8 1872 1307
mp 36 1868 1873
intro 1874
gen 1875
gen 1876
gen 1877
mp 47 1860 1878
intro 1879
+ 17 141
= 1881 948
imp 1882 37
imp 38 1883
all 1884
= 806 643
imp 1886 93
ind 38
subst 1479 643 1 1217 247
subst 502 806 1 1889 1165
intro 1890
mp 1887 1888 1891
= 1259 9
inj 25 8
law 1894
+ 101 6
= 1896 1
subst 1897 948 9 970 247
= 1 1896
addS 17 1
law 1900
refl 1881
law 1902
subst 1899 1881 1259 1901 1903
subst 1262 1881 9 1898 1904
mp 1893 1895 1905
mp 36 247 1906
intro 1907
intro 1908
gen 1909
mp 1885 1892 1910
gen 1911
gen 1912
mp 41 1880 1913
intro 1914
+ 101 18
= 1916 1
+ 1505 5
= 1918 1
+ 1429 1
+ 17 101
+ 1921 1
+ 17 102
= 1922 1923
spec 1415 17 1416
spec 1924 1 1925
= 1918 13
spec 1276 5 1277
refl 19
law 1929
subst 1927 18 1429 1928 1930
subst 1919 1920 31 1926 1931
= 1 1918
+ 1505 1
+ 101 25
= 1934 1935
= 1389 885
all 1937
spec 23 17 247
spec 1938 5 1939
spec 1936 1 1940
subst 1933 19 20 1941 1930
subst 1917 19 31 1932 1942
gen 1943
gen 1944
gen 1945
mp 35 1915 1946
intro 1947
+ 17 13
+ 1251 17
= 1 1950
spec 1938 1 1939
spec 1414 5 1952
refl 26
law 1954
subst 1951 26 1949 1953 1955
= 1916 102
refl 20
law 1958
subst 1957 8 13 1175 1959
subst 1917 1949 26 1956 1960
subst 1919 20 26 1961 1941
gen 1962
gen 1963
gen 1964
mp 30 1948 1965
intro 1966
+ 18 141
+ 17 948
= 1968 1969
imp 21 1970
all 1971
+ 8 0
+ 5 643
= 1973 1974
ind 21
+ 18 0
= 1977 1
= 18 25
= 1 806
refl 643
law 1981
subst 1980 643 1 1217 1982
refl 8
law 1984
subst 1979 1 643 1983 1985
add0 8
law 1987
subst 1978 8 1974 1986 1988
mp 1975 1976 1989
+ 1505 6
= 1991 1
s 19
s 1918
= 1994 1
s 20
s 1916
= 1997 1
+ 17 9
+ 101 965
= 2000 102
refl 1999
law 2002
subst 2001 9 948 973 2003
= 1 2000
addS 17 8
law 2006
subst 2005 1999 1996 2007 2003
subst 1998 1999 1969 2004 2008
= 1994 141
refl 1993
law 2011
subst 2010 19 20 247 2012
subst 1995 1996 1969 2009 2013
addS 18 1
law 2015
subst 1992 1993 1969 2014 2016
intro 2017
gen 2018
mp 1972 1990 2019
gen 2020
gen 2021
mp 24 1967 2022
intro 2023
+ 141 5
= 948 2025
imp 14 2026
all 2027
= 643 2
ind 14
+ 0 5
= 1 2031
refl 2
law 2033
subst 2032 2 1 1499 2034
subst 1477 1 2 2035 1217
mp 2029 2030 2036
s 13
+ 6 17
= 1 2039
spec 11 1 247
spec 10 5 2041
refl 2025
law 2043
subst 2040 2025 2038 2042 2044
= 965 141
refl 9
law 2047
subst 2046 8 13 247 2048
subst 966 2038 2025 2045 2049
subst 1159 9 2025 2050 970
intro 2051
gen 2052
mp 2028 2037 2053
gen 2054
mp 16 2024 2055
intro 2056
+ 6 141
s 948
= 2058 2059
imp 10 2060
all 2061
+ 141 0
= 2063 1214
ind 10
+ 6 0
= 2066 1
subst 1079 1 643 1983 1101
add0 141
law 2069
subst 2067 141 1214 2068 2070
mp 2064 2065 2071
+ 116 6
= 2073 1
s 7
s 1160
= 2076 1
s 9
s 965
= 2079 141
refl 2078
law 2081
subst 2080 9 948 973 2082
= 2076 141
refl 2075
law 2085
subst 2084 7 9 247 2086
subst 2077 2078 2059 2083 2087
addS 6 1
law 2089
subst 2074 2075 2059 2088 2090
intro 2091
gen 2092
mp 2062 2072 2093
gen 2094
mp 12 2057 2095
intro 2096
+ 0 141
= 2098 141
imp 3 2099
all 2100
+ 0 0
= 2102 0
ind 3
add0 0
law 2105
mp 2103 2104 2106
+ 0 6
= 2108 1
s 2
s 2031
= 2111 141
refl 2110
law 2113
subst 2112 2 1 247 2114
addS 0 1
law 2116
subst 2109 2110 141 2115 2117
intro 2118
gen 2119
mp 2101 2107 2120
mp 4 2097 2121"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1))))) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((n1 = (Nat.succ 0)) → False)) → False) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((n0 = (Nat.succ 0)) → False)) → False))) → ((((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((n1 = (Nat.succ 0)) → False)) → False) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((n0 = (Nat.succ 0)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1))))) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1)))))) → (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) ∧ (n1 = (Nat.succ 0))) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (n0 = (Nat.succ 0))))) ∧ ((((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) ∧ (n1 = (Nat.succ 0))) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (n0 = (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1)))))))))) :=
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
