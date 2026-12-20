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
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
imp 19 5
s 15
+ 21 1
= 22 0
imp 23 5
all 24
imp 25 5
imp 16 5
= 1 0
imp 27 28
imp 13 29
all 30
imp 31 5
imp 26 32
imp 33 5
imp 13 5
imp 8 35
imp 36 5
imp 37 5
imp 34 38
imp 39 5
imp 40 5
all 41
imp 42 5
imp 20 43
imp 43 20
imp 45 5
imp 44 46
imp 47 5
all 48
all 49"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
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
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
all 527
imp 490 474
imp 247 529
all 530
imp 238 239
imp 490 532
all 533
imp 531 534
all 535
all 536
imp 529 89
imp 538 89
imp 247 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 534 89
imp 544 545
imp 545 544
hyp
= 59 137
imp 549 89
all 550
imp 551 89
imp 552 474
imp 247 553
all 554
imp 552 532
all 556
imp 555 557
spec 536 5 548
spec 558 1 559
imp 552 491
imp 561 89
imp 562 89
imp 247 563
imp 564 89
imp 565 89
all 566
imp 567 89
spec 566 1 548
mp 247 548 548
mp 490 548 548
mp 238 571 548
intro 572
mp 538 570 573
intro 574
mp 541 569 575
intro 576
mp 568 548 577
intro 578
intro 579
intro 580
gen 581
mp 531 560 582
mp 534 548 583
intro 584
dne 585
intro 586
mp 547 548 587
imp 490 239
imp 552 589
all 590
imp 591 89
= 51 1
imp 593 89
imp 234 594
spec 199 51 548
spec 595 1 596
mp 234 548 548
intro 598
intro 599
mp 246 548 600
intro 601
dne 602
mp 234 597 603
refl 1
law 605
subst 241 1 51 548 606
mp 593 604 607
intro 608
spec 590 1 548
mp 490 610 548
mp 238 611 548
mp 239 609 612
intro 613
intro 614
mp 238 548 548
intro 616
intro 617
mp 529 548 618
intro 619
dne 620
mp 238 615 621
intro 622
intro 571
intro 624
mp 529 548 625
intro 626
dne 627
mp 490 623 628
intro 629
mp 538 548 548
intro 631
intro 632
mp 540 548 633
intro 634
dne 635
mp 538 630 636
intro 637
intro 570
intro 639
mp 540 548 640
intro 641
dne 642
mp 247 638 643
intro 644
mp 541 645 548
mp 592 548 646
intro 647
gen 648
mp 543 548 649
intro 650
dne 651
intro 652
mp 546 588 653
intro 654
gen 655
gen 656
intro 657
spec 527 1 548
mp 240 659 548
v n5
= 59 661
imp 662 89
all 663
imp 664 89
imp 552 89
imp 665 666
imp 247 667
spec 668 1 548
mp 247 669 548
= 70 137
imp 671 89
all 672
imp 673 89
= 70 122
imp 675 89
all 676
imp 677 89
imp 318 271
imp 678 679
spec 322 1 548
spec 321 5 681
spec 680 122 682
mp 238 683 548
mp 674 684 548
mp 552 670 685
spec 680 17 682
mp 238 687 548
mp 678 688 548
mp 490 686 689
intro 690
mp 522 548 618
intro 692
dne 693
mp 238 691 694
intro 695
mp 522 548 640
intro 697
dne 698
mp 247 696 699
intro 700
mp 523 701 548
mp 89 548 702
intro 703
gen 704
mp 525 660 705
intro 706
dne 707
intro 708
dne 709
intro 710
intro 711
gen 712
intro 713
gen 714
gen 715
mp 537 658 716
intro 717
imp 297 527
all 719
all 720
= 7 6
imp 722 89
all 723
imp 724 89
= 7 178
imp 726 89
all 727
imp 728 89
imp 729 527
spec 720 203 548
spec 730 1 731
spec 102 203 548
mp 725 732 733
gen 734
intro 735
all 730
imp 720 737
all 738
= 7 0
imp 740 89
all 741
imp 742 89
imp 743 527
all 744
ind 720
spec 191 1 548
= 179 0
imp 748 89
all 749
imp 750 89
imp 107 196
imp 751 752
= 460 17
imp 754 89
all 755
imp 756 89
= 460 5
imp 758 89
all 759
imp 760 89
imp 118 761
imp 757 762
all 763
spec 135 203 548
spec 764 0 765
spec 753 1 766
mp 743 767 548
spec 107 1 548
mp 107 768 769
mp 190 747 770
intro 771
dne 772
intro 773
gen 774
mp 745 746 775
spec 308 1 548
imp 594 234
imp 282 778
spec 220 51 548
spec 779 1 780
= 0 1
imp 782 89
imp 783 282
imp 107 784
spec 220 0 548
spec 785 1 786
mp 107 787 769
refl 0
law 789
subst 201 0 1 548 790
mp 201 548 791
intro 792
mp 783 788 793
mp 282 781 794
refl 51
law 796
subst 239 51 1 548 797
mp 239 548 798
intro 799
mp 594 795 800
mp 234 777 801
mp 248 802 548
imp 247 491
imp 804 89
imp 805 89
all 806
imp 807 89
= 7 122
imp 809 89
all 810
imp 811 89
imp 812 527
spec 813 1 548
mp 297 814 548
mp 234 597 548
mp 593 816 607
intro 817
mp 240 815 818
imp 247 666
imp 820 89
imp 821 89
all 822
imp 823 89
spec 822 1 548
mp 490 570 689
intro 826
mp 805 825 827
intro 828
intro 829
mp 238 830 694
intro 831
mp 247 832 699
intro 833
mp 523 834 548
mp 824 548 835
intro 836
gen 837
mp 525 819 838
intro 839
dne 840
intro 841
mp 297 548 548
intro 843
intro 844
mp 299 548 845
intro 846
dne 847
mp 297 842 848
intro 849
mp 299 548 600
intro 851
dne 852
mp 234 850 853
intro 854
mp 300 548 548
intro 856
intro 857
mp 302 548 858
intro 859
dne 860
mp 300 855 861
intro 862
mp 302 548 618
intro 864
dne 865
mp 238 863 866
intro 867
mp 303 868 548
mp 808 548 869
intro 870
gen 871
mp 305 803 872
intro 873
dne 874
mp 526 548 875
intro 876
imp 92 89
imp 247 878
imp 879 89
spec 524 1 548
spec 92 1 548
mp 92 570 882
intro 883
mp 880 881 884
intro 885
mp 526 548 886
intro 887
mp 248 877 888
intro 889
dne 890
mp 526 548 891
intro 892
* 229 1
= 894 5
imp 895 89
all 896
imp 897 89
imp 898 89
imp 521 899
imp 900 89
spec 524 229 548
mp 521 548 548
subst 241 1 0 548 606
spec 97 229 548
subst 898 0 1 904 905
mp 898 903 906
intro 907
mp 901 902 908
intro 909
mp 526 548 910
intro 911
mp 202 893 912
intro 913
dne 914
intro 915
intro 916
= 7 137
imp 918 89
all 919
imp 920 89
imp 921 527
spec 922 1 548
= 25 122
imp 924 89
all 925
imp 926 89
= 179 122
imp 928 89
all 929
imp 930 89
imp 131 196
imp 931 932
spec 764 5 765
spec 933 17 934
mp 297 935 548
= 179 374
imp 937 89
all 938
imp 939 89
= 460 6
imp 941 89
all 942
imp 943 89
imp 944 131
spec 227 5 548
spec 945 17 946
mp 940 947 548
mp 927 936 948
mp 812 923 949
intro 950
gen 951
mp 720 917 952
intro 953
gen 954
intro 955
gen 956
mp 739 776 957
mp 721 736 958
mp 528 718 959
intro 960
= 8 51
imp 962 89
all 963
imp 964 89
imp 514 89
imp 965 966
imp 234 967
all 968
s 229
+ 970 1
* 229 229
= 971 972
imp 973 89
all 974
imp 975 89
= 971 348
imp 977 89
all 978
imp 979 89
imp 214 966
imp 234 981
all 982
imp 983 521
imp 980 984
imp 510 985
spec 505 229 548
spec 986 51 987
+ 229 0
= 989 229
spec 508 0 548
= 989 1
+ 51 51
= 1 993
= 993 1
+ 51 0
s 996
= 997 203
add0 51
law 999
refl 997
law 1001
subst 998 996 51 1000 1002
addS 51 0
law 1004
subst 995 997 229 1003 1005
refl 993
law 1007
subst 994 993 229 1006 1008
refl 229
law 1010
subst 515 229 993 1009 1011
+ 993 0
add0 993
law 1014
+ 1 0
= 989 1016
refl 989
law 1018
subst 1017 229 993 1009 1019
subst 992 1013 993 1015 1020
subst 992 993 229 1012 1021
mp 990 991 1022
intro 1023
mp 510 988 1024
+ 970 51
= 1026 972
spec 974 51 548
= 1026 1
+ 51 993
+ 51 1030
= 1 972
= 972 1
* 993 993
= 1034 1
+ 993 993
+ 993 1
+ 51 278
= 1037 1038
+ 51 5
+ 1040 1
+ 51 8
= 1041 1042
all 1043
spec 23 51 548
spec 1044 51 1045
spec 1039 993 1046
* 51 993
+ 1048 1048
= 1049 1
+ 993 1048
= 1051 1037
= 1048 1
+ 330 330
= 1054 1
+ 51 330
= 1056 278
spec 56 51 548
refl 1056
law 1059
subst 1057 330 51 1058 1060
+ 1 330
= 1054 1062
refl 1054
law 1064
subst 1063 330 51 1058 1065
subst 1055 1056 993 1061 1066
* 51 278
+ 330 55
= 1068 1069
* 51 8
* 51 5
+ 1072 55
= 1071 1073
all 1074
spec 74 51 548
spec 1075 51 1076
spec 1070 51 1077
subst 1053 1054 993 1067 1078
refl 1051
law 1080
subst 1052 1048 993 1079 1081
+ 1 1048
= 1049 1083
refl 1049
law 1085
subst 1084 1048 993 1079 1086
subst 1050 1051 1036 1082 1087
* 993 1
+ 55 55
= 1089 1090
* 1040 1
+ 55 59
= 1092 1093
all 1094
spec 80 51 548
spec 1095 51 1096
spec 1091 993 1097
subst 1035 1049 1036 1088 1098
subst 1035 1036 1031 1047 1099
* 993 229
= 1101 1089
refl 1101
law 1103
subst 1102 229 993 1009 1104
* 1 229
= 972 1106
refl 972
law 1108
subst 1107 229 993 1009 1109
subst 1033 1101 1034 1105 1110
subst 1033 1034 1031 1100 1111
subst 1032 972 1031 1112 1109
+ 1030 51
= 1114 1
+ 993 51
+ 51 1116
= 1117 278
spec 1039 51 1046
refl 1117
law 1120
subst 1118 1116 1030 1119 1121
+ 1030 1
+ 51 1037
= 1123 1124
spec 1044 993 1045
spec 1125 51 1126
subst 1115 1117 1031 1122 1127
+ 1 51
= 1026 1129
= 970 1
s 993
= 1 1116
= 1116 1
s 1013
= 1135 203
refl 1135
law 1137
subst 1136 1013 993 1015 1138
addS 993 0
law 1140
subst 1134 1135 1132 1139 1141
refl 1116
law 1143
subst 1133 1116 1132 1142 1144
= 970 203
refl 970
law 1147
subst 1146 229 993 1009 1148
subst 1131 1132 1116 1145 1149
subst 1131 1116 1030 1119 1150
refl 1026
law 1152
subst 1130 970 1030 1151 1153
subst 1029 1114 1031 1128 1154
subst 1029 1031 972 1113 1155
mp 1027 1028 1156
intro 1157
mp 976 1025 1158
= 230 51
imp 1160 89
all 1161
imp 1162 89
spec 191 51 548
imp 118 234
imp 408 1165
all 1166
spec 135 229 548
spec 1167 1 1168
spec 1166 51 1169
mp 234 1170 548
mp 965 1171 548
mp 1163 1164 1172
intro 1173
intro 1174
intro 1175
gen 1176
mp 969 1159 1177
mp 521 961 1178
intro 1179
= 354 137
imp 1181 89
all 1182
imp 1183 89
= 415 348
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1184 1189
imp 1190 89
imp 1191 118
all 1192
imp 1193 491
imp 234 1194
all 1195
imp 1196 89
imp 408 1197
imp 1198 89
imp 501 1199
imp 1199 501
imp 1201 89
imp 1200 1202
spec 485 5 548
mp 1201 548 548
intro 1205
intro 1206
mp 1203 1204 1207
intro 1208
dne 1209
mp 408 548 548
= 8 122
imp 1212 89
all 1213
imp 1214 89
imp 1215 666
imp 234 1216
spec 1217 1 548
mp 234 1218 548
imp 761 89
imp 1220 1215
spec 343 5 548
spec 1221 1 1222
imp 1191 89
all 1224
spec 396 17 548
= 415 137
imp 1227 89
all 1228
imp 1229 89
spec 191 122 548
* 374 374
+ 1232 1
= 1233 137
imp 1234 89
all 1235
imp 1236 89
= 415 1232
imp 1238 89
all 1239
imp 1240 89
s 661
+ 1242 1
* 414 414
= 1243 1244
imp 1245 89
all 1246
imp 1247 89
+ 1244 1
= 1249 5
imp 1250 89
all 1251
imp 1252 89
= 1243 5
imp 1254 89
all 1255
imp 1256 89
imp 1253 1257
imp 1248 1258
v n6
s 1260
+ 1261 1
= 1262 17
imp 1263 89
all 1264
imp 1265 89
= 1262 5
imp 1267 89
all 1268
imp 1269 89
imp 118 1270
imp 1266 1271
all 1272
* 178 178
spec 135 374 548
spec 1273 1274 1275
spec 1259 122 1276
mp 1241 1277 548
= 1233 345
imp 1279 89
all 1280
imp 1281 89
= 1249 450
imp 1283 89
all 1284
imp 1285 89
= 451 5
imp 1287 89
all 1288
imp 1289 89
imp 1290 1253
imp 1286 1291
* 1242 1242
+ 1293 1
= 1294 17
imp 1295 89
all 1296
imp 1297 89
= 1294 5
imp 1299 89
all 1300
imp 1301 89
imp 118 1302
imp 1298 1303
all 1304
* 1 1
spec 135 1274 548
spec 1305 1306 1307
spec 1292 122 1308
= 415 17
imp 1310 89
all 1311
imp 1312 89
= 415 5
imp 1314 89
all 1315
imp 1316 89
= 1249 69
imp 1318 89
all 1319
imp 1320 89
imp 1317 1321
imp 1313 1322
= 1243 122
imp 1324 89
all 1325
imp 1326 89
* 1242 17
+ 1328 1
= 1329 158
imp 1330 89
all 1331
imp 1332 89
imp 118 1333
imp 1327 1334
all 1335
= 1262 122
imp 1337 89
all 1338
imp 1339 89
* 1261 17
+ 1341 1
= 1342 158
imp 1343 89
all 1344
imp 1345 89
imp 118 1346
imp 1340 1347
all 1348
all 1349
spec 167 178 548
spec 1350 1 1351
spec 1336 178 1352
spec 1323 1 1353
imp 131 1317
imp 419 1355
= 1243 17
imp 1357 89
all 1358
imp 1359 89
imp 118 1257
imp 1360 1361
all 1362
spec 135 178 548
spec 1363 5 1364
spec 1356 1 1365
mp 757 1366 548
= 354 661
imp 1368 89
all 1369
imp 1370 89
= 1243 348
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1371 1376
imp 1377 89
imp 1378 131
spec 1379 1 548
mp 1191 1380 548
mp 118 1367 1381
mp 761 1354 1382
mp 761 1383 1382
mp 1282 1309 1384
mp 1184 548 548
intro 1386
intro 1387
mp 1190 548 1388
intro 1389
dne 1390
mp 1184 1385 1391
mp 1237 1278 1392
mp 1230 1231 1393
mp 89 548 1394
intro 1395
gen 1396
mp 1225 1226 1397
intro 1398
dne 1399
intro 1400
mp 341 1223 1401
mp 214 1219 1402
mp 490 1403 548
intro 1404
intro 1405
intro 1406
gen 1407
mp 1196 1211 1408
intro 1409
mp 1199 1210 1410
intro 1411
intro 1412
intro 1413
gen 1414
gen 1415
mp 506 1180 1416
intro 1417
mp 234 548 603
imp 467 89
all 1420
spec 396 5 548
= 230 122
imp 1423 89
all 1424
imp 1425 89
= 1 122
imp 240 1427
imp 552 1428
all 1429
imp 1430 89
imp 1426 1431
imp 1432 89
imp 761 248
imp 1426 1434
imp 318 1435
spec 412 5 548
spec 1436 17 1437
mp 678 1438 548
mp 408 1439 548
= 460 178
imp 1441 89
all 1442
imp 1443 89
imp 196 761
imp 1444 1445
imp 118 1317
imp 1313 1447
all 1448
spec 135 6 548
spec 1449 203 1450
spec 1446 17 1451
imp 131 944
spec 185 5 548
spec 1453 1 1454
imp 1191 131
spec 1456 1 548
mp 467 1457 548
mp 118 1455 1458
mp 183 1452 1459
imp 1191 921
spec 448 17 548
mp 1426 548 548
intro 1463
intro 1464
mp 1432 548 1465
intro 1466
dne 1467
mp 1426 1462 1468
spec 1461 1 1469
mp 467 1470 548
mp 812 1460 1471
mp 931 1440 1472
mp 1433 1473 548
mp 89 548 1474
intro 1475
gen 1476
mp 1421 1422 1477
intro 1478
dne 1479
intro 1480
intro 1481
intro 1482
gen 1483
mp 477 1419 1484
intro 1485
intro 1486
mp 481 548 1487
mp 234 777 548
mp 248 1489 548
imp 1378 118
all 1491
imp 1492 666
imp 234 1493
spec 1494 1 548
= 17 0
imp 1496 89
spec 276 1 548
spec 275 17 1498
= 64 17
spec 488 5 548
* 5 17
= 1502 1
= 1 69
* 1 17
= 70 1505
spec 66 5 548
spec 1506 1 1507
refl 59
law 1509
subst 1504 59 64 1508 1510
subst 1503 59 17 548 1511
mp 1500 1501 1512
intro 1513
mp 490 1499 1514
= 0 17
= 278 122
imp 1517 89
all 1518
imp 1519 89
imp 282 783
spec 199 0 548
spec 1521 17 1522
= 278 229
imp 1524 89
all 1525
imp 1526 89
imp 234 282
imp 1527 1528
imp 118 282
imp 423 1530
all 1531
spec 135 51 548
spec 1532 229 1533
spec 1529 17 1534
spec 112 51 548
mp 1527 1535 1536
mp 1426 1537 548
mp 1520 1523 1538
refl 17
law 1540
subst 1427 17 0 548 1541
mp 1516 1539 1542
intro 1543
mp 1497 1515 1544
mp 201 1545 791
intro 1546
mp 783 788 1547
mp 282 781 1548
= 5 17
= 17 1
imp 1551 89
imp 761 1552
spec 199 5 548
spec 1553 17 1554
mp 931 1555 548
= 70 17
spec 53 5 548
subst 1557 51 1 607 1558
subst 1504 59 5 1559 1510
subst 1551 59 17 548 1560
mp 1550 1556 1561
intro 1562
mp 239 1563 798
intro 1564
mp 594 1549 1565
mp 234 1495 1566
= 451 137
imp 1568 89
all 1569
imp 1570 89
* 122 122
+ 1572 1
= 1573 661
imp 1574 89
all 1575
imp 1576 89
imp 1577 1379
= 451 1260
imp 1579 89
all 1580
imp 1581 89
= 354 1260
imp 1583 89
all 1584
imp 1585 89
= 1262 348
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1586 1591
imp 1592 89
imp 1593 118
imp 1582 1594
all 1595
spec 471 122 548
spec 1596 5 1597
spec 1578 1 1598
* 122 17
+ 1600 1
= 1601 137
imp 1602 89
all 1603
imp 1604 89
= 451 1600
imp 1606 89
all 1607
imp 1608 89
* 137 122
= 1573 1610
imp 1611 89
all 1612
imp 1613 89
+ 1610 1
= 1615 5
imp 1616 89
all 1617
imp 1618 89
= 1573 5
imp 1620 89
all 1621
imp 1622 89
imp 1619 1623
imp 1614 1624
* 137 137
+ 1626 1
= 1627 17
imp 1628 89
all 1629
imp 1630 89
= 1627 5
imp 1632 89
all 1633
imp 1634 89
imp 118 1635
imp 1631 1636
all 1637
spec 135 345 548
spec 1638 69 1639
spec 1625 122 1640
= 25 17
imp 1642 89
all 1643
imp 1644 89
= 123 137
imp 1646 89
all 1647
imp 1648 89
* 137 5
= 1573 1650
imp 1651 89
all 1652
imp 1653 89
imp 131 1654
imp 1649 1655
= 138 661
imp 1657 89
all 1658
imp 1659 89
* 661 5
= 157 1661
imp 1662 89
all 1663
imp 1664 89
imp 118 1665
imp 1660 1666
all 1667
+ 661 1
= 1669 122
imp 1670 89
all 1671
imp 1672 89
* 661 17
+ 1674 1
= 1675 158
imp 1676 89
all 1677
imp 1678 89
imp 118 1679
imp 1673 1680
all 1681
all 1682
spec 167 5 548
spec 1683 17 1684
spec 1668 5 1685
spec 1656 5 1686
imp 127 89
= 138 5
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
= 8 137
imp 1694 89
all 1695
imp 1696 89
imp 1693 1697
spec 216 17 548
spec 1698 5 1699
mp 1688 1700 548
mp 927 1687 1701
spec 102 5 548
mp 1645 1702 1703
mp 1609 1641 1704
= 69 122
= 1600 1
imp 1707 1619
spec 120 69 548
spec 1708 122 1709
mp 1706 1710 548
mp 1605 1705 1711
mp 1571 1599 1712
mp 1191 1713 548
intro 1714
gen 1715
mp 1193 1567 1716
mp 490 1717 1514
mp 89 548 1718
intro 1719
all 1456
spec 1494 5 548
mp 408 1722 548
= 1573 137
imp 1724 89
all 1725
imp 1726 89
= 1627 661
imp 1728 89
all 1729
imp 1730 89
imp 1378 1692
imp 1731 1732
spec 1596 17 1597
spec 1733 1 1734
= 1573 1600
imp 1736 89
all 1737
imp 1738 89
= 1627 1610
imp 1740 89
all 1741
imp 1742 89
imp 1619 1635
imp 1743 1744
* 661 661
+ 1746 1
= 1747 17
imp 1748 89
all 1749
imp 1750 89
= 1747 5
imp 1752 89
all 1753
imp 1754 89
imp 118 1755
imp 1751 1756
all 1757
spec 135 450 548
spec 1758 69 1759
spec 1745 122 1760
= 123 122
imp 1762 89
all 1763
imp 1764 89
= 138 137
imp 1766 89
all 1767
imp 1768 89
= 1627 1650
imp 1770 89
all 1771
imp 1772 89
imp 1692 1773
imp 1769 1774
= 1669 661
imp 1776 89
all 1777
imp 1778 89
= 1675 1661
imp 1780 89
all 1781
imp 1782 89
imp 118 1783
imp 1779 1784
all 1785
+ 1260 1
= 1787 122
imp 1788 89
all 1789
imp 1790 89
* 1260 17
+ 1792 1
= 1793 158
imp 1794 89
all 1795
imp 1796 89
imp 118 1797
imp 1791 1798
all 1799
all 1800
spec 167 17 548
spec 1801 17 1802
spec 1786 17 1803
spec 1775 5 1804
spec 102 17 548
mp 1765 1805 1806
mp 127 1807 548
mp 1739 1761 1808
mp 1605 1809 1711
mp 1727 1735 1810
mp 1191 1811 548
intro 1812
gen 1813
mp 1721 1723 1814
mp 678 1815 548
mp 89 548 1816
intro 1817
mp 210 1720 1818
intro 1819
dne 1820
mp 89 548 1821
intro 1822
gen 1823
mp 237 548 1824
intro 1825
dne 1826
intro 1827
mp 297 1828 848
intro 1829
mp 234 1830 853
intro 1831
mp 300 1832 861
intro 1833
mp 238 1834 866
intro 1835
mp 303 1836 548
mp 89 548 1837
intro 1838
gen 1839
mp 305 1490 1840
intro 1841
dne 1842
intro 1843
dne 1844
intro 1845
mp 477 548 548
intro 1847
intro 1848
mp 479 548 1849
intro 1850
dne 1851
mp 477 1846 1852
intro 1853
mp 479 548 600
intro 1855
dne 1856
mp 234 1854 1857
intro 1858
mp 480 1859 548
intro 1860
mp 482 1488 1861
intro 1862
gen 1863
mp 486 1418 1864
intro 1865
spec 343 1 548
spec 342 5 1867
= 460 122
imp 1869 89
all 1870
imp 1871 89
spec 191 17 548
+ 348 1
= 1874 122
imp 1875 89
all 1876
imp 1877 89
= 415 1274
imp 1879 89
all 1880
imp 1881 89
+ 1274 1
= 1883 5
imp 1884 89
all 1885
imp 1886 89
imp 1887 1317
imp 1882 1888
* 203 203
spec 1363 1890 1364
spec 1889 17 1891
mp 464 548 548
intro 1893
intro 1894
mp 466 548 1895
intro 1896
dne 1897
mp 464 1892 1898
= 1874 450
imp 1900 89
all 1901
imp 1902 89
= 1883 1572
imp 1904 89
all 1905
imp 1906 89
imp 1623 1887
imp 1907 1908
= 1233 17
imp 1910 89
all 1911
imp 1912 89
= 1233 5
imp 1914 89
all 1915
imp 1916 89
imp 118 1917
imp 1913 1918
all 1919
spec 135 1890 548
spec 1920 345 1921
spec 1909 17 1922
= 1883 158
imp 1924 89
all 1925
imp 1926 89
imp 196 1927
imp 931 1928
= 460 137
imp 1930 89
all 1931
imp 1932 89
* 374 17
+ 1934 1
= 1935 1650
imp 1936 89
all 1937
imp 1938 89
imp 118 1939
imp 1933 1940
all 1941
* 414 17
+ 1943 1
= 1944 158
imp 1945 89
all 1946
imp 1947 89
imp 118 1948
imp 419 1949
all 1950
all 1951
spec 167 203 548
spec 1952 5 1953
spec 1942 203 1954
spec 1929 5 1955
mp 297 1956 548
mp 297 1957 548
mp 1903 1923 1958
mp 455 1959 548
mp 1878 1899 1960
mp 1872 1873 1961
intro 1962
mp 298 1868 1963
intro 1964
intro 1965
gen 1966
gen 1967
gen 1968
mp 472 1866 1969
intro 1970
imp 467 812
imp 1426 1972
spec 445 5 548
spec 1973 1 1974
mp 408 1975 548
mp 373 1976 548
intro 1977
gen 1978
intro 1979
gen 1980
mp 449 1971 1981
intro 1982
imp 131 89
imp 1984 812
spec 339 5 548
spec 1985 1 1986
= 179 17
imp 1988 89
all 1989
imp 1990 89
spec 191 5 548
= 451 17
imp 1993 89
all 1994
imp 1995 89
= 179 450
imp 1997 89
all 1998
imp 1999 89
= 460 1572
imp 2001 89
all 2002
imp 2003 89
imp 1623 761
imp 2004 2005
spec 1449 345 1450
spec 2006 5 2007
spec 441 5 548
mp 408 2009 548
mp 2000 2008 2010
= 451 345
imp 2012 89
all 2013
imp 2014 89
= 1573 450
imp 2016 89
all 2017
imp 2018 89
imp 1290 1623
imp 2019 2020
spec 1638 1306 1639
spec 2021 5 2022
= 1573 69
imp 2024 89
all 2025
imp 2026 89
imp 131 2027
imp 127 2028
spec 1683 1 1684
spec 165 5 2030
spec 2029 1 2031
mp 118 2032 548
mp 118 2033 548
mp 2015 2023 2034
mp 366 548 548
intro 2036
intro 2037
mp 372 548 2038
intro 2039
dne 2040
mp 366 2035 2041
mp 1996 2011 2042
mp 1991 1992 2043
intro 2044
mp 210 1987 2045
intro 2046
intro 2047
gen 2048
gen 2049
mp 446 1983 2050
intro 2051
s 1072
+ 2053 1
= 2054 345
imp 2055 89
all 2056
imp 2057 89
= 7 2053
imp 2059 89
all 2060
imp 2061 89
* 51 17
s 2063
= 179 2064
imp 2065 89
all 2066
imp 2067 89
+ 2064 1
= 2069 5
imp 2070 89
all 2071
imp 2072 89
imp 2073 196
imp 2068 2074
s 55
spec 764 2076 765
spec 2075 1306 2077
= 203 2076
= 6 1
imp 2080 196
spec 120 203 548
spec 2081 2076 2082
= 1 2053
= 2053 1
spec 15 1 548
spec 14 51 2086
+ 5 51
= 1 2088
= 2088 1
s 1016
+ 5 0
s 2092
= 2093 203
add0 1
law 2095
refl 2091
law 2097
subst 2094 1016 1 2096 2098
addS 1 0
law 2100
subst 2090 2091 203 2099 2101
refl 1129
law 2103
subst 2089 1129 203 2102 2104
= 2053 203
spec 56 1 548
refl 2076
law 2108
subst 2106 55 1 2107 2109
subst 2085 203 1129 2105 2110
subst 2085 1129 278 2087 2111
subst 2084 2076 278 2112 2109
subst 2080 1129 278 2087 2105
subst 2080 278 2076 2113 2114
mp 2079 2083 2115
mp 2062 2078 2116
= 2069 450
imp 2118 89
all 2119
imp 2120 89
imp 1290 2073
imp 2121 2122
* 51 122
s 2124
+ 2125 1
= 2126 17
imp 2127 89
all 2128
imp 2129 89
= 2126 5
imp 2131 89
all 2132
imp 2133 89
imp 118 2134
imp 2130 2135
all 2136
spec 135 2076 548
spec 2137 1306 2138
spec 2123 1306 2139
= 2069 69
imp 2141 89
all 2142
imp 2143 89
imp 118 2144
imp 423 2145
imp 408 2146
= 2069 158
imp 2148 89
all 2149
imp 2150 89
imp 118 2151
imp 423 2152
imp 1426 2153
all 2154
all 2155
spec 435 51 548
spec 2156 1 2157
spec 2155 1 2158
spec 2147 1 2159
mp 234 2160 548
spec 1529 1 1534
mp 1527 2162 1536
mp 234 2163 548
mp 282 2161 2164
spec 102 1 548
mp 102 2165 2166
mp 2058 2140 2167
= 1306 1306
= 345 1
imp 2170 1290
spec 120 1306 548
spec 2171 1306 2172
refl 1306
law 2174
mp 2169 2173 2175
mp 358 2168 2176
mp 2058 2117 2177
intro 2178
gen 2179
mp 442 2052 2180
intro 2181
= 425 1943
imp 2183 89
all 2184
imp 2185 89
* 661 122
s 2187
+ 2188 1
* 1242 122
= 2189 2190
imp 2191 89
all 2192
imp 2193 89
+ 2190 1
= 2195 5
imp 2196 89
all 2197
imp 2198 89
= 2189 5
imp 2200 89
all 2201
imp 2202 89
imp 2199 2203
imp 2194 2204
* 1260 137
s 2206
+ 2207 1
= 2208 17
imp 2209 89
all 2210
imp 2211 89
= 2208 5
imp 2213 89
all 2214
imp 2215 89
imp 118 2216
imp 2212 2217
all 2218
* 374 5
s 158
spec 135 2221 548
spec 2219 2220 2222
spec 2205 70 2223
+ 156 51
+ 2225 1
= 2226 1943
imp 2227 89
all 2228
imp 2229 89
= 425 2225
imp 2231 89
all 2232
imp 2233 89
+ 2187 51
= 2189 2235
imp 2236 89
all 2237
imp 2238 89
+ 2235 1
= 2240 5
imp 2241 89
all 2242
imp 2243 89
imp 2244 2203
imp 2239 2245
+ 158 51
spec 2219 2247 2222
spec 2246 2220 2248
= 2221 2247
= 424 1
imp 2251 2203
spec 120 2221 548
spec 2252 2247 2253
* 5 122
+ 51 2255
= 1 2225
= 2225 1
+ 2255 51
* 17 137
+ 2260 1
+ 1 2260
= 2261 2262
spec 15 2255 548
spec 2263 51 2264
= 2225 1129
* 137 1
* 1 137
= 2267 2268
spec 66 122 548
spec 2269 5 2270
refl 2247
law 2272
subst 2266 158 2255 2271 2273
subst 2258 2259 2256 2265 2274
subst 2257 2247 2256 2275 2273
s 2255
+ 2260 51
= 1 2278
= 2278 1
+ 2255 0
s 2281
+ 2260 0
s 2283
= 2284 203
add0 2255
law 2286
refl 2282
law 2288
subst 2285 2281 2255 2287 2289
addS 2255 0
law 2291
subst 2280 2282 2277 2290 2292
refl 2259
law 2294
subst 2279 2259 2277 2293 2295
= 424 203
refl 2221
law 2298
subst 2297 158 2255 2271 2299
subst 2251 2277 2259 2296 2300
subst 2251 2259 2256 2265 2301
subst 2251 2256 2247 2276 2302
mp 2250 2254 2303
mp 2234 2249 2304
+ 156 17
+ 2306 1
= 2307 1943
imp 2308 89
all 2309
imp 2310 89
= 2226 2306
imp 2312 89
all 2313
imp 2314 89
+ 2187 122
= 2240 2316
imp 2317 89
all 2318
imp 2319 89
+ 2316 1
= 2321 5
imp 2322 89
all 2323
imp 2324 89
imp 2325 2244
imp 2320 2326
+ 2206 51
+ 2328 1
= 2329 17
imp 2330 89
all 2331
imp 2332 89
= 2329 5
imp 2334 89
all 2335
imp 2336 89
imp 118 2337
imp 2333 2338
all 2339
+ 158 5
spec 135 2247 548
spec 2340 2341 2342
spec 2327 2220 2343
= 157 156
imp 2345 89
all 2346
imp 2347 89
+ 2187 1
= 2349 2187
imp 2350 89
all 2351
imp 2352 89
+ 2187 5
= 2240 2354
imp 2355 89
all 2356
imp 2357 89
imp 282 2358
imp 2353 2359
+ 2206 1
= 2361 2206
imp 2362 89
all 2363
imp 2364 89
+ 2206 17
+ 2366 1
+ 2206 5
= 2367 2368
imp 2369 89
all 2370
imp 2371 89
imp 118 2372
imp 2365 2373
all 2374
v n7
* 2376 661
+ 2377 1
= 2378 122
imp 2379 89
all 2380
imp 2381 89
+ 2377 17
+ 2383 1
= 2384 145
imp 2385 89
all 2386
imp 2387 89
imp 118 2388
imp 2382 2389
all 2390
all 2391
spec 154 158 548
spec 2392 158 2393
spec 2375 51 2394
spec 2360 5 2395
spec 102 158 548
mp 2348 2396 2397
mp 423 2398 548
mp 2315 2344 2399
= 2341 2220
= 2306 1
imp 2402 2325
spec 120 2341 548
spec 2403 2220 2404
+ 5 2255
= 1 1943
= 1943 1
+ 51 122
* 2409 5
+ 51 137
* 2411 17
= 2412 1
+ 1072 158
+ 2063 156
= 2415 1
+ 5 158
+ 17 156
= 2418 25
refl 2417
law 2420
subst 2419 158 2255 2271 2421
+ 1 156
= 2415 2423
spec 56 5 548
refl 2414
law 2426
subst 2424 1072 5 2425 2427
subst 2416 2417 2406 2422 2428
* 2411 1
+ 55 2267
= 2430 2431
spec 1095 122 1096
spec 2432 5 2433
subst 2413 2414 2406 2429 2434
= 1943 1505
= 414 1
+ 122 51
+ 1 137
= 138 2439
spec 15 122 548
spec 2440 51 2441
+ 137 51
= 1 2443
= 2443 1
+ 122 0
s 2446
+ 137 0
s 2448
= 2449 203
add0 122
law 2451
refl 2447
law 2453
subst 2450 2446 122 2452 2454
addS 122 0
law 2456
subst 2445 2447 374 2455 2457
refl 2438
law 2459
subst 2444 2438 374 2458 2460
subst 2437 2438 2409 2442 2461
refl 2220
law 2463
subst 2436 374 2409 2462 2464
subst 2408 2410 2406 2435 2465
subst 2407 2220 2406 2466 2464
+ 2255 5
spec 2263 5 2264
= 2306 42
refl 2341
law 2471
subst 2470 158 2255 2271 2472
subst 2402 2468 2406 2469 2473
subst 2402 2406 2220 2467 2474
mp 2401 2405 2475
mp 2311 2400 2476
mp 2230 2305 2477
mp 2186 2224 2478
= 1243 137
imp 2480 89
all 2481
imp 2482 89
= 2195 1650
imp 2484 89
all 2485
imp 2486 89
imp 131 2487
imp 2483 2488
= 1262 661
imp 2490 89
all 2491
imp 2492 89
= 1342 1661
imp 2494 89
all 2495
imp 2496 89
imp 118 2497
imp 2493 2498
all 2499
s 2376
+ 2501 1
= 2502 122
imp 2503 89
all 2504
imp 2505 89
* 2501 17
+ 2507 1
= 2508 158
imp 2509 89
all 2510
imp 2511 89
imp 118 2512
imp 2506 2513
all 2514
all 2515
spec 167 374 548
spec 2516 17 2517
spec 2500 5 2518
spec 2489 1 2519
mp 419 2520 548
mp 118 2521 548
mp 1948 2479 2522
intro 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 436 2182 2530
intro 2531
= 17 51
imp 2533 89
imp 1552 248
imp 2534 2535
imp 318 2536
spec 403 5 548
spec 2537 1 2538
mp 271 2539 548
= 51 5
spec 595 5 596
mp 408 2542 548
refl 5
law 2544
subst 495 5 51 548 2545
mp 2541 2543 2546
intro 2547
mp 399 2540 2548
spec 1553 1 1554
mp 196 2550 548
mp 197 2549 2551
intro 2552
intro 2553
intro 2554
gen 2555
gen 2556
mp 413 2532 2557
intro 2558
mp 244 548 548
intro 2560
intro 2561
mp 246 548 2562
intro 2563
dne 2564
spec 243 5 2565
mp 271 2566 548
mp 399 2567 548
mp 114 548 2568
intro 2569
intro 2570
intro 2571
intro 2572
gen 2573
gen 2574
mp 404 2559 2575
intro 2576
= 354 178
imp 2578 89
all 2579
imp 2580 89
s 178
+ 2582 1
= 2583 348
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 396 2593
all 2594
= 354 0
imp 2596 89
all 2597
imp 2598 89
= 278 348
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2599 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
ind 396
spec 2607 0 548
mp 337 2611 548
intro 2612
mp 2609 2610 2613
= 354 414
imp 2615 89
all 2616
imp 2617 89
s 414
+ 2619 1
= 2620 348
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 467 2630
spec 392 5 548
spec 2631 1 2632
mp 373 2633 548
mp 390 548 2634
intro 2635
gen 2636
mp 395 548 2637
intro 2638
dne 2639
intro 2640
gen 2641
mp 2595 2614 2642
mp 397 2577 2643
intro 2644
= 1874 178
imp 2646 89
all 2647
imp 2648 89
s 6
* 2650 2650
= 2583 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
spec 388 203 548
* 2582 2582
= 7 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 1887 2665
imp 2666 89
= 8 1274
imp 2668 89
all 2669
imp 2670 89
= 348 1
imp 2671 2672
imp 1887 2673
spec 224 1890 548
spec 2674 6 2675
= 380 5
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
= 8 374
imp 2682 89
all 2683
imp 2684 89
imp 2681 2685
spec 343 6 548
spec 2686 1890 2687
mp 2588 2688 548
mp 2649 2676 2689
mp 370 548 548
intro 2691
intro 2692
mp 372 548 2693
intro 2694
dne 2695
mp 370 2690 2696
spec 361 203 548
subst 2667 1890 6 2697 2698
mp 2658 2659 2699
intro 2700
mp 390 548 2701
intro 2702
spec 388 1 548
= 25 178
imp 2705 89
all 2706
imp 2707 89
imp 131 1290
imp 455 2709
= 1573 17
imp 2711 89
all 2712
imp 2713 89
imp 118 1623
imp 2714 2715
all 2716
spec 135 1306 548
spec 2717 5 2718
spec 2710 6 2719
mp 366 2720 2041
spec 112 5 548
mp 2708 2721 2722
mp 2581 548 2723
mp 2587 2724 548
intro 2725
mp 2590 2704 2726
intro 2727
mp 390 548 2728
intro 2729
mp 2588 2703 2730
intro 2731
dne 2732
intro 2733
gen 2734
gen 2735
mp 393 2645 2736
intro 2737
spec 102 1306 548
mp 358 548 2739
spec 352 1 548
mp 352 2740 2741
intro 2742
gen 2743
mp 362 2738 2744
intro 2745
s 1306
+ 1 1
+ 2747 2748
= 2749 1890
spec 350 2748 548
+ 5 5
+ 346 2752
= 2753 1
+ 1 1306
+ 1 2755
+ 51 2756
= 1 348
* 278 278
* 1040 1040
= 2760 1
+ 278 2755
spec 1044 1 1045
spec 1043 2755 2763
* 1 278
+ 1068 2765
* 51 1040
* 5 1040
+ 2767 2768
= 2769 1
+ 278 2765
+ 1040 2768
= 2772 1041
= 2768 1
+ 52 1306
* 5 51
+ 2776 345
+ 1 345
= 2777 2778
spec 53 1 548
refl 2775
law 2781
subst 2779 52 1 2780 2782
* 5 278
+ 2776 59
= 2784 2785
spec 74 1 548
spec 73 51 2787
spec 2786 1 2788
subst 2774 2775 2755 2783 2789
refl 2771
law 2791
subst 2773 2765 2755 2790 2792
+ 1 2768
= 2769 2794
= 2767 1
+ 330 1072
= 2797 1
+ 51 55
+ 51 1072
= 2800 278
refl 2799
law 2802
subst 2801 55 1 2107 2803
+ 1 1072
= 2797 2805
refl 1069
law 2807
subst 2806 330 51 1058 2808
subst 2798 2799 278 2804 2809
spec 1070 1 1077
subst 2796 1069 278 2810 2811
refl 2766
law 2813
subst 2795 1068 278 2812 2814
subst 2770 2771 2762 2793 2815
spec 1095 1 1096
spec 1094 278 2817
subst 2761 2766 2762 2816 2818
subst 2761 2762 2757 2764 2819
* 278 203
* 1040 6
= 2822 1092
refl 2821
law 2824
subst 2823 203 278 2114 2825
* 1 6
= 348 2827
refl 1890
law 2829
subst 2828 203 278 2114 2830
subst 2672 2821 2759 2826 2831
subst 2672 2759 2757 2820 2832
subst 2758 1890 2757 2833 2830
+ 51 1306
+ 2835 2748
+ 51 345
+ 2837 2752
= 2838 1
+ 1306 2748
+ 51 2840
+ 345 2752
+ 51 2842
= 2843 278
= 2842 1
+ 1306 1
+ 1 2846
+ 345 5
+ 5 2848
= 2849 8
= 354 2778
spec 15 1306 548
spec 2851 1 2852
refl 2847
law 2854
subst 2850 2846 2755 2853 2855
+ 345 8
+ 5 354
= 2857 2858
+ 450 8
+ 5 451
= 2860 2861
all 2862
spec 34 1306 548
spec 2863 1 2864
spec 2859 1 2865
subst 2845 2847 2756 2856 2866
refl 2841
law 2868
subst 2844 2840 2756 2867 2869
+ 2837 1
+ 51 354
= 2871 2872
spec 1044 1306 1045
spec 2873 2748 2874
subst 2839 2841 2757 2870 2875
+ 1 2752
= 2753 2877
= 346 1
+ 1306 51
spec 2851 51 2852
+ 345 51
= 1 2882
= 2882 1
+ 1306 0
s 2885
+ 345 0
s 2887
= 2888 203
add0 1306
law 2890
refl 2886
law 2892
subst 2889 2885 1306 2891 2893
addS 1306 0
law 2895
subst 2884 2886 2747 2894 2896
refl 2880
law 2898
subst 2883 2880 2747 2897 2899
subst 2879 2880 2835 2881 2900
refl 2749
law 2902
subst 2878 2747 2835 2901 2903
subst 2754 2836 2757 2876 2904
subst 2754 2757 1890 2834 2905
mp 2750 2751 2906
intro 2907
gen 2908
mp 353 2746 2909
intro 2910
imp 214 89
spec 339 1 548
spec 338 5 2913
mp 2912 2914 548
mp 196 548 2915
intro 2916
dne 2917
intro 2918
gen 2919
gen 2920
mp 344 2911 2921
intro 2922
spec 220 1 548
spec 219 5 2924
imp 1984 1215
spec 216 5 548
spec 2926 1 2927
mp 210 2928 548
mp 214 2925 2929
imp 1551 131
spec 120 5 548
spec 2931 1 2932
subst 241 1 5 548 606
mp 114 2933 2934
mp 118 548 2935
intro 2936
mp 249 2930 2937
intro 2938
gen 2939
gen 2940
mp 340 2923 2941
intro 2942
+ 324 0
= 2944 0
spec 327 0 548
= 2944 1
+ 0 0
add0 0
law 2949
= 2944 1016
mul0 0
law 2952
refl 2944
law 2954
subst 2951 324 0 2953 2955
subst 2947 2948 0 2950 2956
mp 2945 2946 2957
intro 2958
mp 329 548 2959
= 996 330
spec 332 0 548
= 996 1
= 1 330
refl 330
law 2965
subst 2964 330 51 1058 2966
subst 2963 51 330 2967 1000
mp 2961 2962 2968
intro 2969
mp 334 2960 2970
intro 2971
mp 337 2943 2972
intro 2973
= 2267 17
imp 2975 89
all 2976
imp 2977 89
* 661 1
= 2979 122
imp 2980 89
all 2981
imp 2982 89
* 137 59
= 2984 17
spec 2981 59 548
* 661 69
= 2987 1
* 1650 1
* 1674 5
= 2990 1
= 2990 64
refl 2989
law 2993
subst 2992 1650 122 548 2994
subst 2991 310 17 548 2995
= 1 2990
* 1674 1
* 661 70
= 2998 2999
* 1260 5
* 3001 1
* 1260 59
= 3002 3003
all 3004
spec 86 137 548
spec 3005 5 3006
spec 3000 1 3007
subst 2997 2989 2984 3008 2994
subst 2988 2989 17 2996 3009
mp 2985 2986 3010
intro 3011
mp 2983 548 3012
intro 3013
gen 3014
mp 313 548 3015
intro 3016
dne 3017
mp 2978 548 3018
intro 3019
gen 3020
mp 313 548 3021
intro 3022
dne 3023
intro 3024
intro 3025
gen 3026
gen 3027
gen 3028
mp 323 2974 3029
intro 3030
spec 260 1 548
mp 234 3032 548
mp 248 3033 548
imp 812 89
imp 234 3035
imp 3036 89
imp 3037 89
imp 490 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
spec 3041 1 548
spec 275 5 1498
mp 238 3045 548
= 0 5
spec 1521 5 1522
spec 1529 5 1534
mp 1527 3049 1536
mp 408 3050 548
mp 423 3048 3051
subst 495 5 0 548 2545
mp 3047 3052 3053
intro 3054
mp 273 3046 3055
mp 201 3056 791
intro 3057
mp 783 788 3058
mp 282 781 3059
mp 594 3060 800
mp 234 548 3061
spec 292 1 548
spec 291 5 3063
mp 238 3064 548
mp 273 3065 3055
mp 214 2925 3066
mp 249 3067 548
mp 297 3062 3068
intro 3069
mp 300 616 3070
intro 3071
mp 303 3044 3072
intro 3073
intro 3074
mp 249 548 548
intro 3076
intro 3077
mp 251 548 3078
intro 3079
dne 3080
mp 249 3075 3081
intro 3082
mp 240 548 548
intro 3084
intro 3085
mp 251 548 3086
intro 3087
dne 3088
mp 240 3083 3089
intro 3090
mp 252 548 548
intro 3092
intro 3093
mp 254 548 3094
intro 3095
dne 3096
mp 252 3091 3097
intro 3098
mp 254 548 618
intro 3100
dne 3101
mp 238 3099 3102
intro 3103
mp 255 3104 548
mp 3043 548 3105
intro 3106
gen 3107
mp 257 3034 3108
intro 3109
dne 3110
intro 3111
intro 3112
gen 3113
mp 309 3031 3114
intro 3115
+ 158 1
= 3117 17
imp 3118 89
all 3119
imp 3120 89
= 123 158
imp 3122 89
all 3123
imp 3124 89
= 138 156
imp 3126 89
all 3127
imp 3128 89
= 157 5
imp 3130 89
all 3131
imp 3132 89
imp 3133 1692
imp 3129 3134
= 1669 17
imp 3136 89
all 3137
imp 3138 89
= 1669 5
imp 3140 89
all 3141
imp 3142 89
imp 118 3143
imp 3139 3144
all 3145
spec 135 17 548
spec 3146 70 3147
spec 3135 5 3148
= 138 1650
imp 3150 89
all 3151
imp 3152 89
imp 282 3153
spec 288 17 548
spec 3154 1 3155
mp 282 3156 794
mp 3125 3149 3157
= 158 1
imp 3159 3133
spec 120 70 548
spec 3160 5 3161
mp 268 3162 548
mp 3121 3158 3163
intro 3164
* 17 0
mul0 17
law 3167
= 158 310
refl 70
law 3170
subst 3169 1 0 548 3171
subst 3159 3166 0 3168 3172
= 1 158
subst 3174 70 5 548 3171
subst 1551 70 0 3173 3175
mp 272 548 3176
intro 3177
mp 202 3165 3178
mp 127 548 3179
intro 3180
gen 3181
mp 270 548 3182
intro 3183
dne 3184
intro 3185
intro 3186
gen 3187
gen 3188
mp 293 3116 3189
intro 3190
* 17 51
+ 3192 1
= 3193 69
imp 3194 89
all 3195
imp 3196 89
= 25 3192
imp 3198 89
all 3199
imp 3200 89
* 122 51
= 123 3202
imp 3203 89
all 3204
imp 3205 89
+ 3202 1
= 3207 5
imp 3208 89
all 3209
imp 3210 89
imp 3211 131
imp 3206 3212
= 138 17
imp 3214 89
all 3215
imp 3216 89
imp 118 1692
imp 3217 3218
all 3219
spec 135 5 548
spec 3220 2776 3221
spec 3213 59 3222
= 5 2776
spec 2931 2776 2932
= 1 3192
refl 2776
law 3227
subst 3226 2776 5 1558 3228
mp 3224 3225 3229
mp 3201 3223 3230
= 3207 158
imp 3232 89
all 3233
imp 3234 89
imp 282 3235
imp 1765 3236
= 157 1650
imp 3238 89
all 3239
imp 3240 89
imp 118 3241
imp 1769 3242
all 3243
spec 1683 5 1684
spec 3244 51 3245
spec 3237 1 3246
mp 1645 3247 1703
mp 282 3248 548
mp 3197 3231 3249
intro 3250
gen 3251
gen 3252
mp 289 3191 3253
intro 3254
spec 266 1 548
subst 238 5 0 548 548
mp 265 3256 3257
mp 201 548 3258
intro 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 277 3255 3264
intro 3265
spec 49 1 548
* 0 5
= 1 3268
refl 48
law 3270
subst 3269 48 5 548 3271
subst 1551 48 0 3267 3272
mp 272 548 3273
intro 3274
gen 3275
mp 264 548 3276
intro 3277
dne 3278
intro 3279
gen 3280
mp 267 3266 3281
intro 3282
imp 495 89
imp 3284 89
imp 240 3285
imp 3286 89
imp 3287 89
imp 490 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
spec 3291 1 548
mp 249 3084 548
intro 3295
mp 252 616 3296
intro 3297
mp 255 3294 3298
intro 3299
mp 3293 548 3300
intro 3301
dne 3302
intro 3303
intro 3304
gen 3305
mp 244 598 3306
intro 3307
mp 247 548 3308
intro 3309
dne 3310
intro 3311
intro 3312
gen 3313
mp 261 3283 3314
intro 3315
+ 17 51
+ 3317 1
= 3318 2088
imp 3319 89
all 3320
imp 3321 89
+ 137 5
+ 3323 1
= 3324 18
imp 3325 89
all 3326
imp 3327 89
imp 3328 3217
all 3329
spec 176 5 548
spec 3330 1 3331
spec 174 51 3332
= 179 2088
imp 3334 89
all 3335
imp 3336 89
= 3318 178
imp 3338 89
all 3339
imp 3340 89
+ 2438 1
= 3342 374
imp 3343 89
all 3344
imp 3345 89
= 3342 5
imp 3347 89
all 3348
imp 3349 89
imp 761 3350
imp 3346 3351
+ 2443 1
= 3353 17
imp 3354 89
all 3355
imp 3356 89
= 3353 5
imp 3358 89
all 3359
imp 3360 89
imp 118 3361
imp 3357 3362
all 3363
spec 135 2088 548
spec 3364 6 3365
spec 3352 1129 3366
= 2088 6
= 3317 1
imp 3369 3350
spec 120 2088 548
spec 3370 6 3371
= 1 178
= 178 1
= 25 42
spec 15 5 548
spec 3375 51 3376
= 1 3317
+ 17 0
s 3379
= 3380 203
add0 5
law 3382
refl 2093
law 3384
subst 3381 2092 5 3383 3385
addS 5 0
law 3387
subst 3369 2093 6 3386 3388
refl 2088
law 3390
subst 3378 2088 6 3389 3391
subst 3374 2088 1040 3377 3392
refl 6
law 3394
subst 3373 6 1040 3393 3395
subst 3369 1040 6 3396 3377
mp 3368 3372 3397
mp 3341 3367 3398
= 7 2088
imp 3400 89
all 3401
imp 3402 89
spec 1446 1129 1451
mp 183 3404 548
= 203 1129
spec 2081 1129 2082
subst 2089 1129 278 2087 2104
subst 2080 278 1129 3408 2114
mp 3406 3407 3409
mp 3403 3405 3410
mp 3337 3399 3411
mp 3322 3333 3412
intro 3413
gen 3414
gen 3415
mp 228 3316 3416
intro 3417
spec 1449 1 1450
spec 763 5 3419
imp 1552 761
imp 131 3421
spec 220 5 548
spec 3422 1 3423
mp 118 3424 548
mp 197 3425 548
mp 196 3420 3426
mp 214 3427 548
mp 1991 1992 3428
intro 3429
dne 3430
intro 3431
intro 3432
gen 3433
gen 3434
mp 225 3418 3435
intro 3436
spec 208 1 548
mp 202 3438 548
spec 417 1 548
+ 414 5
= 3441 1
= 1 143
refl 145
law 3444
subst 3443 145 17 548 3445
subst 1427 17 145 3446 1541
= 3441 138
subst 495 5 203 548 2545
+ 1 122
+ 51 3450
+ 122 203
+ 137 6
= 1 3453
= 3453 1
+ 122 278
+ 137 1040
= 3457 1
+ 51 123
+ 51 3323
= 3460 278
spec 2440 1 2441
refl 3459
law 3463
subst 3461 123 3450 3462 3464
+ 137 278
+ 51 138
= 3466 3467
+ 661 8
+ 5 1669
= 3469 3470
all 3471
spec 34 122 548
spec 3472 51 3473
spec 3468 1 3474
subst 3458 3459 3451 3465 3475
= 3453 138
refl 3452
law 3478
subst 3477 203 278 2114 3479
subst 3455 3456 3451 3476 3480
subst 3454 3452 3451 3481 3479
+ 2409 1
+ 2411 5
= 3484 1
+ 2411 1
= 3486 3467
spec 1044 122 1045
spec 3487 1 3488
subst 3485 3459 3451 3465 3489
= 3441 13
refl 460
law 3492
subst 3491 374 2409 2462 3493
subst 3442 3483 3451 3490 3494
subst 3442 3451 3452 3482 3495
subst 3448 203 5 3449 3496
subst 3442 145 17 3447 3497
mp 754 3440 3498
intro 3499
mp 419 548 3500
intro 3501
gen 3502
mp 206 3439 3503
intro 3504
dne 3505
mp 757 548 3506
intro 3507
= 122 1
= 122 123
= 1 2446
add0 17
law 3512
refl 3379
law 3514
subst 3511 3379 17 3513 3515
subst 3510 0 1 904 3516
subst 3509 25 5 548 3517
mp 37 548 3518
intro 3519
dne 3520
mp 757 548 3521
intro 3522
mp 202 3508 3523
intro 3524
dne 3525
mp 757 548 3526
intro 3527
gen 3528
mp 117 548 3529
intro 3530
dne 3531
intro 3532
intro 3533
gen 3534
gen 3535
mp 221 3437 3536
intro 3537
= 8 178
imp 3539 89
all 3540
imp 3541 89
imp 341 3542
all 3543
imp 216 3544
all 3545
imp 107 89
= 8 0
imp 3548 89
all 3549
imp 3550 89
imp 3547 3551
all 3552
ind 216
mp 107 548 769
intro 3555
dne 3556
intro 3557
gen 3558
mp 3553 3554 3559
= 25 374
imp 3561 89
all 3562
imp 3563 89
= 8 414
imp 3565 89
all 3566
imp 3567 89
spec 185 1 548
spec 184 17 3569
spec 1698 1 548
= 415 6
imp 3572 89
all 3573
imp 3574 89
imp 1692 3575
spec 185 17 548
spec 3576 1 3577
mp 131 3578 548
subst 1317 203 5 3449 3579
mp 757 548 3580
intro 3581
mp 1984 3571 3582
mp 1215 3570 3583
subst 3568 203 5 3449 3584
mp 3564 548 3585
intro 3586
gen 3587
mp 206 3439 3588
intro 3589
dne 3590
mp 3542 548 3591
intro 3592
spec 107 6 548
subst 2685 0 1 904 3594
mp 3542 548 3595
intro 3596
mp 202 3593 3597
intro 3598
dne 3599
intro 3600
gen 3601
intro 3602
gen 3603
mp 3546 3560 3604
mp 217 3538 3605
intro 3606
= 203 0
imp 3608 89
= 6 203
imp 3610 89
all 3611
imp 3612 89
imp 3609 3613
imp 208 3614
all 3615
= 0 0
imp 3617 89
= 0 203
imp 3619 89
all 3620
imp 3621 89
imp 3618 3622
ind 208
mp 3617 548 790
intro 3625
dne 3626
intro 3627
mp 3623 3624 3628
= 203 203
spec 3611 1 548
refl 203
law 3632
mp 3630 3631 3633
intro 3634
intro 3635
intro 3636
gen 3637
mp 3616 3629 3638
mp 209 3607 3639
intro 3640
mp 196 3420 548
spec 120 1 548
spec 119 5 3643
subst 495 5 1 548 2545
mp 241 3644 3645
mp 214 3642 3646
mp 1991 1992 3647
intro 3648
intro 3649
gen 3650
gen 3651
mp 200 3641 3652
intro 3653
nz 1
law 3655
+ 5 203
= 3657 2092
+ 1 6
= 3659 1016
= 6 0
imp 3660 3661
+ 1 178
= 3663 13
= 178 5
imp 3664 3665
all 3666
spec 46 203 548
spec 3667 0 3668
spec 3662 5 3669
+ 17 6
= 3671 1
+ 178 5
= 3673 1
= 1 3379
refl 2092
law 3676
subst 3675 2092 5 3383 3677
subst 3674 5 2092 3678 548
+ 51 13
= 1 3673
+ 51 17
+ 3682 5
= 3683 1
+ 51 18
= 3685 278
spec 3375 1 3376
refl 1042
law 3688
subst 3686 8 13 3687 3689
+ 3682 1
+ 51 25
= 3691 3692
spec 1044 5 1045
spec 3693 1 3694
subst 3684 1042 3680 3690 3695
= 3673 13
refl 7
law 3698
subst 3697 6 1040 3393 3699
subst 3674 1041 3680 3696 3700
subst 3681 7 3680 3701 3699
+ 5 278
+ 17 1040
= 3704 1
+ 17 278
= 3706 3692
+ 122 8
+ 5 123
= 3708 3709
all 3710
spec 34 5 548
spec 3711 51 3712
spec 3707 1 3713
subst 3705 1042 3680 3690 3714
= 3671 25
refl 3657
law 3717
subst 3716 203 278 2114 3718
subst 3672 3703 3680 3715 3719
subst 3672 3680 7 3702 3720
subst 3672 7 2092 3679 3721
mp 3658 3670 3722
mp 3608 3656 3723
mp 89 548 3724
intro 3725
gen 3726
mp 189 548 3727
intro 3728
dne 3729
intro 3730
gen 3731
mp 192 3654 3732
intro 3733
spec 1442 1 548
+ 374 5
= 3736 203
= 1 145
refl 25
law 3739
subst 3738 25 5 548 3740
subst 495 5 25 3741 2545
= 3736 1
+ 51 42
s 25
s 145
= 1 3746
= 3746 1
+ 42 51
+ 5 122
+ 3750 51
= 3751 1
+ 1 3682
= 3703 1042
spec 34 1 548
spec 33 51 3755
spec 3754 17 3756
+ 1 3317
+ 5 2438
= 3759 8
= 123 3450
spec 15 17 548
spec 3761 51 3762
refl 3758
law 3764
subst 3760 3317 3682 3763 3765
+ 3750 1
= 3767 3709
spec 23 1 548
spec 22 17 3769
spec 3768 51 3770
subst 3752 3758 3753 3766 3771
subst 3752 3753 3744 3757 3772
s 42
= 1 3751
+ 42 0
s 3776
+ 3750 0
s 3778
= 3779 203
add0 42
law 3781
refl 3777
law 3783
subst 3780 3776 42 3782 3784
addS 42 0
law 3786
subst 3752 3777 3774 3785 3787
refl 3749
law 3789
subst 3775 3749 3774 3788 3790
= 3746 203
spec 3761 1 3762
refl 3745
law 3794
subst 3792 25 42 3793 3795
subst 3748 3774 3749 3791 3796
subst 3748 3749 3744 3773 3797
subst 3747 3745 3744 3798 3795
+ 2409 5
= 3800 1
+ 51 145
= 3802 278
refl 3692
law 3804
subst 3803 25 42 3793 3805
= 3483 3459
spec 1044 17 1045
spec 3807 1 3808
subst 3801 3692 3744 3806 3809
= 3736 13
= 374 1
= 1 2438
= 2438 1
= 2447 203
refl 3380
law 3816
subst 3815 3379 17 3513 3817
addS 17 0
law 3819
subst 3814 3380 178 3818 3820
refl 3317
law 3822
subst 3813 3317 178 3821 3823
subst 3812 3317 3682 3763 3824
refl 179
law 3826
subst 3811 178 3682 3825 3827
subst 3743 3691 3744 3810 3828
subst 3743 3744 3745 3799 3829
subst 3737 25 5 3742 3830
mp 180 3735 3831
intro 3832
mp 1444 548 3833
intro 3834
gen 3835
mp 117 548 3836
intro 3837
dne 3838
intro 3839
gen 3840
gen 3841
mp 186 3734 3842
intro 3843
spec 140 1 548
+ 123 5
= 3846 18
= 3324 123
= 3323 122
imp 3848 3849
+ 661 17
+ 3851 1
= 3852 8
= 3851 5
imp 3853 3854
all 3855
spec 40 123 548
spec 3856 17 3857
spec 3850 5 3858
+ 3323 17
= 3860 1
+ 1 3750
+ 143 5
= 1 3863
= 3863 1
+ 17 137
+ 3866 5
= 3867 1
+ 5 3450
spec 3711 1 3712
spec 32 122 3870
+ 17 3323
= 3872 25
refl 3709
law 3874
subst 3873 123 3450 3462 3875
+ 3866 1
+ 17 138
= 3877 3878
= 169 3708
all 3880
spec 23 5 548
spec 3881 122 3882
spec 3879 1 3883
subst 3868 3709 3869 3876 3884
subst 3868 3869 3862 3871 3885
= 3863 13
spec 2440 5 2441
refl 169
law 3889
subst 3887 145 3750 3888 3890
subst 3865 3767 3862 3886 3891
subst 3864 169 3862 3892 3890
+ 3450 5
+ 5 137
+ 3895 17
= 3896 1
+ 1 145
+ 5 143
= 3899 8
refl 3898
law 3901
subst 3900 145 3750 3888 3902
+ 3895 1
+ 5 138
= 3904 3905
spec 22 122 3769
spec 3906 5 3907
subst 3897 3898 3862 3903 3908
= 3860 42
refl 3846
law 3911
subst 3910 123 3450 3462 3912
subst 3861 3894 3862 3909 3913
subst 3861 3862 169 3893 3914
subst 3861 169 18 548 3915
mp 3847 3859 3916
mp 124 3845 3917
intro 3918
mp 142 548 3919
intro 3920
gen 3921
mp 172 548 3922
intro 3923
dne 3924
intro 3925
gen 3926
gen 3927
gen 3928
mp 177 3844 3929
intro 3930
= 2349 156
imp 3932 89
all 3933
imp 3934 89
= 2361 2187
imp 3936 89
all 3937
imp 3938 89
+ 2255 2267
+ 2187 3940
= 3941 156
spec 3937 3940 548
+ 2260 64
+ 2206 3944
* 1 122
= 3945 3946
+ 661 5
= 1 661
+ 1260 17
= 1 3950
refl 3948
law 3952
subst 3951 3948 137 548 3953
refl 137
law 3955
subst 3949 137 3948 3954 3956
* 3950 5
+ 2260 3958
+ 2206 3959
* 3950 1
= 3960 3961
= 1 3323
refl 123
law 3964
subst 3963 123 17 548 3965
subst 1427 17 123 3966 1541
= 3960 1
* 1 661
* 122 661
+ 2255 3970
+ 3969 3971
+ 64 3972
* 3948 123
* 3950 3323
= 1 3975
= 3975 1
+ 5 661
* 3978 3450
+ 17 1260
* 3980 3895
= 3981 1
+ 64 2255
+ 3969 3970
+ 3983 3984
+ 1502 2260
* 5 1260
* 137 1260
+ 3987 3988
+ 3986 3989
= 3990 1
+ 2255 3984
+ 64 3992
+ 2260 3989
+ 1502 3994
+ 1502 1
= 3995 3996
+ 3987 1
+ 2260 3998
+ 3987 2261
= 3999 4000
+ 3970 8
+ 3970 1
+ 5 4003
= 4002 4004
all 4005
spec 34 2255 548
spec 4006 3969 4007
spec 4001 3970 4008
refl 3993
law 4010
subst 3997 3992 3972 4009 4011
+ 3986 1
+ 1502 2261
= 4013 4014
* 17 122
+ 4016 5
+ 4017 1
+ 4016 8
= 4018 4019
all 4020
spec 23 64 548
spec 4021 2255 4022
spec 4015 3984 4023
subst 3991 3993 3973 4012 4024
* 5 3450
* 661 3450
+ 4026 4027
* 17 3895
* 1260 3895
+ 4029 4030
= 4031 1
+ 3983 4027
+ 3986 4030
= 4034 4013
= 4030 1
+ 2979 2187
+ 3001 2206
= 4038 1
+ 3969 2187
+ 3987 2206
= 4041 3998
* 1260 1
* 1 1260
= 4043 4044
spec 66 661 548
spec 4045 122 4046
refl 4040
law 4048
subst 4042 2187 3970 4047 4049
+ 1 2206
= 4038 4051
spec 4045 1 4046
refl 4037
law 4054
subst 4052 2979 3969 4053 4055
subst 4039 4040 3984 4050 4056
* 1260 8
+ 3001 4043
= 4058 4059
* 2376 8
* 2376 5
* 2376 1
+ 4062 4063
= 4061 4064
all 4065
spec 74 661 548
spec 4066 1 4067
spec 4060 122 4068
subst 4036 4037 3984 4057 4069
refl 4033
law 4071
subst 4035 4027 3984 4070 4072
+ 1 4030
= 4031 4074
= 4029 1
+ 59 2255
+ 69 2260
= 4078 2262
refl 4077
law 4080
subst 4079 59 64 1508 4081
* 122 8
+ 158 310
= 4083 4084
all 4085
spec 74 5 548
spec 4086 1 4087
spec 72 122 4088
subst 4076 4077 3983 4082 4089
refl 4028
law 4091
subst 4075 4026 3983 4090 4092
subst 4032 4033 3985 4073 4093
* 3980 1
+ 70 4043
= 4095 4096
* 145 1
+ 310 59
= 4098 4099
all 4100
spec 80 5 548
spec 4101 661 4102
spec 4097 3450 4103
subst 3982 4028 3985 4094 4104
subst 3982 3985 3973 4025 4105
* 3978 123
* 3980 3323
= 4108 4095
refl 4107
law 4110
subst 4109 123 3450 3462 4111
* 1 3323
= 3975 4113
+ 1 1260
= 1787 4115
spec 15 661 548
spec 4116 5 4117
refl 3974
law 4119
subst 4114 3948 3978 4118 4120
subst 3977 4107 3979 4112 4121
subst 3977 3979 3973 4106 4122
subst 3976 3974 3973 4123 4120
+ 3969 2255
+ 64 4125
+ 3970 4126
+ 3987 2260
+ 1502 4128
+ 3988 4129
= 4130 1
+ 3970 4125
+ 64 4132
+ 3988 4128
+ 1502 4134
= 4135 3996
= 4134 1
+ 3970 2255
+ 3969 4138
+ 3988 2260
+ 3987 4140
= 4141 3998
+ 3988 1
+ 1 3988
= 4143 4144
spec 15 3970 548
spec 4145 2255 4146
refl 4139
law 4148
subst 4142 4138 3971 4147 4149
+ 3988 3998
+ 3987 4143
= 4151 4152
* 661 2376
+ 4154 8
+ 4154 1
+ 5 4156
= 4155 4157
all 4158
spec 34 3970 548
spec 4159 3969 4160
spec 4153 2255 4161
subst 4137 4139 3972 4150 4162
refl 4133
law 4164
subst 4136 4132 3972 4163 4165
+ 3988 3996
+ 1502 4143
= 4167 4168
spec 4159 64 4160
spec 4169 4125 4170
subst 4131 4133 3973 4166 4171
* 3948 1
+ 2255 4173
+ 3970 4174
+ 3988 3959
= 4176 4143
= 3959 1
+ 64 3969
+ 2255 4179
+ 1502 3987
+ 2260 4181
= 4182 1
+ 2255 3969
+ 64 4184
+ 2260 3987
+ 1502 4186
= 4187 3996
spec 2263 3969 2264
refl 4185
law 4190
subst 4188 4184 4125 4189 4191
+ 2260 3996
= 4193 4014
spec 4006 64 4007
spec 4194 3969 4195
subst 4183 4185 4126 4192 4196
= 3959 2261
= 3958 1
* 3978 1
* 3980 5
= 4201 1
+ 59 2979
+ 69 3001
= 4204 1
+ 64 2979
+ 1502 3001
= 4207 3996
refl 4206
law 4209
subst 4208 2979 3969 4053 4210
+ 1 3001
= 4204 4212
refl 4203
law 4214
subst 4213 59 64 1508 4215
subst 4205 4206 4179 4211 4216
spec 4097 1 4103
subst 4202 4203 4179 4217 4218
= 3958 64
refl 4173
law 4221
subst 4220 3948 3978 4118 4222
subst 4199 4200 4179 4219 4223
refl 4174
law 4225
subst 4198 4173 4179 4224 4226
subst 4178 4180 4126 4197 4227
refl 4175
law 4229
subst 4177 4174 4126 4228 4230
+ 1 3959
= 3960 4232
+ 2187 4174
refl 4234
law 4235
subst 4233 2187 3970 4047 4236
subst 3968 4175 4127 4231 4237
subst 3968 4127 3973 4172 4238
subst 3968 3973 3974 4124 4239
subst 3962 123 17 3967 4240
subst 3947 3948 137 3957 4241
mp 3942 3943 4242
intro 4243
mp 3939 548 4244
intro 4245
gen 4246
mp 126 548 4247
intro 4248
dne 4249
mp 3935 548 4250
intro 4251
gen 4252
mp 141 548 4253
intro 4254
dne 4255
intro 4256
intro 4257
gen 4258
gen 4259
gen 4260
gen 4261
mp 168 3931 4262
intro 4263
+ 661 122
+ 4265 1
= 4266 143
imp 4267 89
all 4268
imp 4269 89
+ 1260 137
+ 4271 1
= 4272 4265
imp 4273 89
all 4274
imp 4275 89
+ 4265 8
= 4277 143
spec 4274 8 548
+ 4271 18
= 4280 3450
+ 3950 1
= 4280 4282
= 4280 1
+ 122 661
+ 5 4285
+ 1 4286
+ 3948 123
+ 3950 3323
= 1 4289
= 4289 1
+ 3978 3450
+ 3980 3895
= 4293 1
+ 1 4285
+ 5 4295
spec 32 4285 3870
+ 661 3450
+ 5 4298
+ 1260 3895
+ 17 4300
= 4301 25
= 4300 1
+ 1 4265
+ 5 4271
= 4305 8
spec 4116 122 4117
refl 4304
law 4308
subst 4306 4265 4285 4307 4309
+ 1260 8
+ 5 1787
= 4311 4312
+ 2376 8
+ 2376 1
+ 5 4315
= 4314 4316
all 4317
spec 34 661 548
spec 4318 1 4319
spec 4313 122 4320
subst 4303 4304 4295 4310 4321
refl 4299
law 4323
subst 4302 4298 4295 4322 4324
+ 3980 1
+ 17 1787
= 4326 4327
spec 3881 661 3882
spec 4328 3450 4329
subst 4294 4299 4296 4325 4330
subst 4294 4296 4287 4297 4331
+ 3978 123
+ 3980 3323
= 4334 4326
refl 4333
law 4336
subst 4335 123 3450 3462 4337
+ 1 3323
= 4289 4339
refl 4288
law 4341
subst 4340 3948 3978 4118 4342
subst 4291 4333 4292 4338 4343
subst 4291 4292 4287 4332 4344
subst 4290 4288 4287 4345 4342
+ 4285 13
+ 137 1260
+ 5 17
+ 4348 4349
= 4350 1
+ 1 3978
+ 122 4352
+ 5 3980
+ 137 4354
= 4355 1
+ 122 3978
+ 1 4357
+ 137 3980
+ 5 4359
= 4360 8
+ 137 25
= 4362 3878
spec 3472 5 3473
spec 4363 661 4364
refl 4358
law 4366
subst 4361 4357 4286 4365 4367
+ 137 8
= 4369 3905
spec 3472 1 3473
spec 4370 3978 4371
subst 4356 4358 4287 4368 4372
+ 661 13
+ 122 4374
+ 1260 4349
+ 137 4376
= 4377 138
= 4376 1
+ 1 3948
+ 5 3950
= 4381 8
refl 4380
law 4383
subst 4382 3948 3978 4118 4384
spec 4313 5 4320
subst 4379 4380 4352 4385 4386
refl 4375
law 4388
subst 4378 4374 4352 4387 4389
+ 4348 1
+ 137 1787
= 4391 4392
+ 3948 1
= 4394 3469
all 4395
spec 23 122 548
spec 4396 661 4397
spec 4393 13 4398
subst 4351 4375 4353 4390 4399
subst 4351 4353 4287 4373 4400
+ 4285 8
+ 4348 18
= 4403 4391
refl 4402
law 4405
subst 4404 8 13 3687 4406
+ 1 18
= 4280 4408
refl 4277
law 4410
subst 4409 4265 4285 4307 4411
subst 4284 4402 4347 4407 4412
subst 4284 4347 4287 4401 4413
subst 4284 4287 4288 4346 4414
subst 4283 123 17 3967 4415
subst 4281 3948 137 3957 4416
mp 4278 4279 4417
intro 4418
mp 4276 548 4419
intro 4420
gen 4421
mp 126 548 4422
intro 4423
dne 4424
mp 4270 548 4425
intro 4426
gen 4427
mp 141 548 4428
intro 4429
dne 4430
intro 4431
intro 4432
gen 4433
gen 4434
gen 4435
gen 4436
mp 155 4264 4437
intro 4438
= 4369 17
spec 1671 8 548
+ 661 18
= 4442 1
= 4442 13
= 1 137
= 1 3851
refl 3323
law 4447
subst 4446 3323 122 548 4448
refl 122
law 4450
subst 4445 122 3323 4449 4451
+ 1 3895
+ 3851 5
= 1 4454
= 4454 1
+ 17 661
+ 4457 5
= 4458 1
+ 5 2439
spec 32 137 3870
+ 17 3948
= 4462 25
+ 1 661
= 1669 4464
spec 15 137 548
spec 4465 1 4466
refl 3905
law 4468
subst 4463 138 2439 4467 4469
+ 4457 1
+ 17 1669
= 4471 4472
spec 3881 137 3882
spec 4473 1 4474
subst 4459 3905 4460 4470 4475
subst 4459 4460 4453 4461 4476
= 4454 13
spec 4465 5 4466
refl 3324
law 4480
subst 4478 3323 3895 4479 4481
subst 4456 3904 4453 4477 4482
subst 4455 3324 4453 4483 4481
+ 137 13
+ 661 4349
= 4486 1
+ 5 3851
= 4488 8
refl 4339
law 4490
subst 4489 3323 3895 4479 4491
all 4313
spec 34 137 548
spec 4493 1 4494
spec 3471 5 4495
subst 4487 4339 4453 4492 4496
= 4442 1669
refl 4369
law 4499
subst 4498 8 13 3687 4500
subst 4443 4485 4453 4497 4501
subst 4443 4453 3324 4484 4502
subst 4444 3323 122 4452 4503
subst 4443 123 17 3967 4504
mp 4440 4441 4505
intro 4506
mp 1673 548 4507
intro 4508
gen 4509
mp 126 548 4510
intro 4511
dne 4512
mp 3217 548 4513
intro 4514
gen 4515
mp 126 548 4516
intro 4517
dne 4518
intro 4519
intro 4520
gen 4521
gen 4522
gen 4523
mp 136 4439 4524
intro 4525
= 2092 1
spec 116 0 548
= 3379 1
subst 4529 5 1 548 3383
mp 4527 4528 4530
intro 4531
intro 4532
gen 4533
gen 4534
mp 121 4526 4535
intro 4536
= 1129 203
spec 110 51 548
= 1 6
subst 4540 203 278 2114 3633
subst 2090 278 203 4541 2087
mp 4538 4539 4542
intro 4543
gen 4544
mp 113 4537 4545
intro 4546
spec 105 1 548
spec 3 1 548
mp 3 4548 4549
intro 4550
gen 4551
mp 108 4547 4552
intro 4553
= 1016 1
spec 100 0 548
mp 4555 4556 2096
intro 4557
gen 4558
mp 103 4554 4559
intro 4560
* 1 0
= 4562 0
spec 95 0 548
mul0 1
law 4565
mp 4563 4564 4566
intro 4567
gen 4568
mp 98 4561 4569
intro 4570
spec 90 51 548
mp 53 4572 2780
intro 4573
gen 4574
mp 93 4571 4575
intro 4576
* 69 203
* 5 203
* 17 4579
= 4578 4580
imp 84 4581
all 4582
* 59 0
* 5 4562
= 4584 4585
ind 84
* 69 0
= 4588 1
* 5 0
= 3166 70
= 1 4590
refl 4562
law 4593
subst 4592 4562 0 4566 4594
refl 4590
law 4596
subst 4591 0 4562 4595 4597
= 1 3166
mul0 5
law 4600
subst 4599 4590 0 4601 4597
subst 782 4590 4585 4598 4602
mul0 59
law 4604
subst 4589 0 4585 4603 4605
mp 4586 4587 4606
* 1600 6
= 4608 1
+ 82 69
* 1600 5
+ 4611 1600
= 4612 1
+ 83 69
* 122 69
+ 4615 1600
= 4616 1
+ 59 5
* 17 4618
+ 69 17
* 122 4620
= 4621 310
* 17 6
= 1 4623
mulS 5 1
law 4625
refl 4579
law 4627
subst 4624 4579 4618 4626 4628
refl 4619
law 4630
subst 4622 4618 4579 4629 4631
= 1 4621
+ 69 1
* 122 4634
+ 4615 310
= 4635 4636
* 137 8
+ 1650 2267
= 4638 4639
all 4640
spec 74 17 548
spec 4641 59 4642
spec 4637 5 4643
subst 4633 4619 4614 4644 4631
subst 4617 4619 4580 4632 4645
+ 1 1600
= 4612 4647
refl 4610
law 4649
subst 4648 82 83 548 4650
subst 4613 4614 4580 4646 4651
mulS 69 1
law 4653
subst 4609 4610 4580 4652 4654
intro 4655
gen 4656
mp 4583 4607 4657
gen 4658
gen 4659
mp 87 4577 4660
intro 4661
+ 122 17
* 4663 5
= 4664 1
* 1 18
* 5 4663
= 4667 1
+ 1505 64
+ 2255 1502
= 4670 1
+ 70 64
+ 158 1502
= 4673 3117
spec 66 1 548
spec 65 5 4675
refl 4672
law 4677
subst 4674 64 59 4676 4678
+ 1 1502
= 4670 4680
spec 65 17 4675
refl 4669
law 4683
subst 4681 1505 70 4682 4684
subst 4671 4672 77 4679 4685
* 5 123
+ 2255 59
= 4687 4688
spec 73 17 2787
spec 4689 5 4690
subst 4668 4669 77 4686 4691
* 4663 1
* 1 4663
= 4693 4694
spec 66 18 548
spec 4695 1 4696
subst 4665 4666 77 4692 4697
gen 4698
gen 4699
gen 4700
mp 81 4662 4701
intro 4702
* 17 3657
* 17 203
+ 69 4705
= 4704 4706
imp 72 4707
all 4708
* 5 1016
+ 59 4590
= 4710 4711
ind 72
* 17 2092
= 4714 1
= 69 1
+ 59 0
+ 69 0
= 4718 4634
refl 4717
law 4720
subst 4719 0 4590 4602 4721
= 1 4718
add0 59
law 4724
subst 4723 4717 59 4725 4721
subst 4716 4717 4711 4722 4726
= 4714 70
refl 4710
law 4729
subst 4728 1016 1 2096 4730
subst 4715 59 4711 4727 4731
mp 4712 4713 4732
* 122 3671
= 4734 1
* 17 9
s 18
* 122 4737
= 4738 1
+ 68 17
* 122 18
+ 4741 122
= 4742 1
+ 71 17
+ 1600 158
+ 4745 122
= 4746 1
+ 70 17
+ 69 4748
+ 158 122
+ 1600 4750
= 4751 1601
* 122 6
= 1 4753
mulS 17 1
law 4755
refl 4705
law 4757
subst 4754 4705 4748 4756 4758
refl 4749
law 4760
subst 4752 4748 4705 4759 4761
+ 4745 1
+ 1600 3117
= 4763 4764
+ 1610 5
+ 4766 1
+ 1610 8
= 4767 4768
all 4769
spec 23 69 548
spec 4770 70 4771
spec 4765 17 4772
subst 4747 4749 4706 4762 4773
= 4742 3450
refl 4740
law 4776
subst 4775 68 71 548 4777
subst 4743 4744 4706 4774 4778
mulS 17 8
law 4780
subst 4739 4740 4706 4779 4781
= 4734 310
addS 5 1
law 4784
refl 4704
law 4786
subst 4783 3657 9 4785 4787
subst 4735 4736 4706 4782 4788
intro 4789
gen 4790
mp 4709 4733 4791
gen 4792
gen 4793
mp 75 4703 4794
intro 4795
* 203 5
= 4579 4797
imp 65 4798
all 4799
= 4562 48
ind 65
= 4590 1
subst 3269 48 0 3267 3271
subst 4803 0 48 4804 4566
mp 4801 4802 4805
= 4623 1
= 4620 1
+ 64 5
* 6 17
= 1 4810
spec 62 1 548
spec 61 5 4812
refl 4797
law 4814
subst 4811 4797 4809 4813 4815
= 4620 42
refl 4618
law 4818
subst 4817 59 64 548 4819
subst 4808 4809 4797 4816 4820
subst 4807 4618 4797 4821 4626
intro 4822
gen 4823
mp 4800 4806 4824
gen 4825
mp 67 4796 4826
intro 4827
* 6 203
+ 4579 203
= 4829 4830
imp 61 4831
all 4832
* 203 0
+ 4562 0
= 4834 4835
ind 61
* 6 0
= 4838 1
+ 4590 0
= 1 4840
add0 4562
law 4842
refl 4835
law 4844
subst 4841 4835 4562 4843 4845
subst 782 4562 4835 4846 4595
mul0 203
law 4848
subst 4839 0 4835 4847 4849
mp 4836 4837 4850
* 178 6
= 4852 1
+ 58 6
* 178 5
+ 4855 178
= 4856 1
+ 60 6
+ 69 5
+ 4859 178
= 4860 1
+ 60 5
s 4862
+ 4859 17
s 4864
= 4865 1
+ 4618 1
s 4867
+ 4620 5
s 4869
= 4870 1
+ 4618 203
+ 4620 6
= 4873 3659
refl 4872
law 4875
subst 4874 4618 4579 4629 4876
= 1 4873
addS 4618 1
law 4879
subst 4878 4872 4868 4880 4876
subst 4871 4872 4830 4877 4881
= 4865 203
+ 4859 1
+ 4634 5
= 4884 4885
+ 1600 5
+ 4887 1
+ 1601 5
= 4888 4889
all 4890
spec 29 59 548
spec 4891 1 4892
spec 4886 5 4893
refl 4863
law 4895
subst 4883 4862 4867 4894 4896
subst 4866 4868 4830 4882 4897
addS 60 5
law 4899
subst 4861 4863 4830 4898 4900
= 4856 3663
refl 4854
law 4903
subst 4902 58 60 548 4904
subst 4857 4858 4830 4901 4905
mulS 6 1
law 4907
subst 4853 4854 4830 4906 4908
intro 4909
gen 4910
mp 4833 4851 4911
gen 4912
mp 63 4828 4913
intro 4914
* 51 203
= 4916 203
imp 56 4917
all 4918
* 51 0
= 4920 0
ind 56
mul0 51
law 4923
mp 4921 4922 4924
* 51 6
= 4926 1
+ 55 51
+ 1072 51
= 4929 1
+ 55 0
s 4931
+ 1072 0
s 4933
= 4934 1
subst 2106 55 1 548 2109
= 4934 203
add0 55
law 4938
refl 4932
law 4940
subst 4937 4931 55 4939 4941
subst 4935 2076 203 4936 4942
addS 55 0
law 4944
subst 4930 4932 203 4943 4945
mulS 51 1
law 4947
subst 4927 4928 203 4946 4948
intro 4949
gen 4950
mp 4919 4925 4951
mp 57 4915 4952
intro 4953
= 2776 1
+ 4562 1
+ 4590 5
= 4957 1
= 4957 13
refl 4956
law 4960
subst 4959 4562 0 4566 4961
subst 4958 2 1 4549 4962
mulS 1 0
law 4964
subst 4955 4956 1 4963 4965
gen 4966
mp 54 4954 4967
intro 4968
* 0 203
= 4970 0
imp 49 4971
all 4972
= 324 0
ind 49
mp 4974 4975 2953
* 0 6
= 4977 1
+ 48 0
+ 3268 0
= 4980 1
add0 48
law 4982
subst 4981 48 0 548 4983
mulS 0 1
law 4985
subst 4978 4979 0 4984 4986
intro 4987
gen 4988
mp 4973 4976 4989
mp 50 4969 4990
intro 4991
= 123 25
= 122 17
imp 4993 4994
= 138 8
= 137 5
imp 4996 4997
all 4998
spec 40 17 548
spec 4999 5 5000
spec 4995 1 5001
= 145 1
= 3750 1
spec 14 5 2086
subst 5004 13 8 5005 548
subst 5003 42 8 5006 3793
mp 36 5002 5007
intro 5008
gen 5009
gen 5010
gen 5011
mp 47 4992 5012
intro 5013
+ 17 203
= 5015 3657
imp 5016 37
imp 38 5017
all 5018
= 2092 1016
imp 5020 114
ind 38
subst 4529 1016 1 2096 548
subst 1551 2092 1 5023 3678
intro 5024
mp 5021 5022 5025
= 3745 9
inj 25 8
law 5028
+ 122 6
= 5030 1
subst 5031 3657 9 4785 548
= 1 5030
addS 17 1
law 5034
refl 5015
law 5036
subst 5033 5015 3745 5035 5037
subst 3748 5015 9 5032 5038
mp 5027 5029 5039
mp 36 548 5040
intro 5041
intro 5042
gen 5043
mp 5019 5026 5044
gen 5045
gen 5046
mp 41 5014 5047
intro 5048
+ 122 18
= 5050 1
+ 4663 5
= 5052 1
+ 4349 1
+ 17 122
+ 5055 1
+ 17 123
= 5056 5057
spec 3881 17 3882
spec 5058 1 5059
= 5052 13
spec 3761 5 3762
refl 19
law 5063
subst 5061 18 4349 5062 5064
subst 5053 5054 31 5060 5065
= 1 5052
+ 4663 1
+ 122 25
= 5068 5069
= 3324 4369
all 5071
spec 23 17 548
spec 5072 5 5073
spec 5070 1 5074
subst 5067 19 20 5075 5064
subst 5051 19 31 5066 5076
gen 5077
gen 5078
gen 5079
mp 35 5049 5080
intro 5081
+ 17 13
+ 145 17
= 1 5084
spec 5072 1 5073
spec 3880 5 5086
refl 26
law 5088
subst 5085 26 5083 5087 5089
= 5050 123
refl 20
law 5092
subst 5091 8 13 3687 5093
subst 5051 5083 26 5090 5094
subst 5053 20 26 5095 5075
gen 5096
gen 5097
gen 5098
mp 30 5082 5099
intro 5100
+ 18 203
+ 17 3657
= 5102 5103
imp 21 5104
all 5105
+ 8 0
+ 5 1016
= 5107 5108
ind 21
+ 18 0
= 5111 1
= 18 25
= 1 2092
refl 1016
law 5115
subst 5114 1016 1 2096 5116
refl 8
law 5118
subst 5113 1 1016 5117 5119
add0 8
law 5121
subst 5112 8 5108 5120 5122
mp 5109 5110 5123
+ 4663 6
= 5125 1
s 19
s 5052
= 5128 1
s 20
s 5050
= 5131 1
+ 17 9
+ 122 4737
= 5134 123
= 1 3671
subst 5136 3657 9 4785 3718
refl 5133
law 5138
subst 5135 9 3657 5137 5139
= 1 5134
addS 17 8
law 5142
subst 5141 5133 5130 5143 5139
subst 5132 5133 5103 5140 5144
= 5128 203
refl 5127
law 5147
subst 5146 19 20 548 5148
subst 5129 5130 5103 5145 5149
addS 18 1
law 5151
subst 5126 5127 5103 5150 5152
intro 5153
gen 5154
mp 5106 5124 5155
gen 5156
gen 5157
mp 24 5101 5158
intro 5159
+ 203 5
= 3657 5161
imp 14 5162
all 5163
= 1016 2
ind 14
+ 0 5
= 1 5167
refl 2
law 5169
subst 5168 2 1 4549 5170
subst 4527 1 2 5171 2096
mp 5165 5166 5172
= 4737 1
s 13
+ 6 17
= 1 5176
spec 11 1 548
spec 10 5 5178
refl 5161
law 5180
subst 5177 5161 5175 5179 5181
= 4737 203
refl 9
law 5184
subst 5183 8 13 548 5185
subst 5174 5175 5161 5182 5186
subst 3672 9 5161 5187 4785
intro 5188
gen 5189
mp 5164 5173 5190
gen 5191
mp 16 5160 5192
intro 5193
+ 6 203
s 3657
= 5195 5196
imp 10 5197
all 5198
+ 203 0
= 5200 2091
ind 10
+ 6 0
= 5203 1
subst 3610 1 1016 5117 3633
add0 203
law 5206
subst 5204 203 2091 5205 5207
mp 5201 5202 5208
+ 178 6
= 5210 1
s 7
s 3673
= 5213 1
s 9
s 4737
= 5216 203
refl 5215
law 5218
subst 5217 9 3657 5137 5219
= 5213 203
refl 5212
law 5222
subst 5221 7 9 548 5223
subst 5214 5215 5196 5220 5224
addS 6 1
law 5226
subst 5211 5212 5196 5225 5227
intro 5228
gen 5229
mp 5199 5209 5230
gen 5231
mp 12 5194 5232
intro 5233
+ 0 203
= 5235 203
imp 3 5236
all 5237
= 2948 0
ind 3
mp 5239 5240 2950
+ 0 6
= 5242 1
s 2
s 5167
= 5245 203
refl 5244
law 5247
subst 5246 2 1 548 5248
addS 0 1
law 5250
subst 5243 5244 203 5249 5251
intro 5252
gen 5253
mp 5238 5241 5254
mp 4 5234 5255"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → False) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))))) → ((∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))) → False))) :=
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
