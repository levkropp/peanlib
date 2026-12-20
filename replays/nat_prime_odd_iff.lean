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
* 2 3
+ 26 1
= 5 27
imp 28 7
all 29
imp 30 7
s 2
+ 32 3
= 33 5
imp 34 7
all 35
imp 36 7
imp 31 37
imp 37 31
imp 39 7
imp 38 40
imp 41 7
imp 25 42
all 43"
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
+ 51 1
= 220 5
imp 221 83
all 222
imp 223 83
imp 224 201
all 225
= 220 6
imp 227 83
all 228
imp 229 83
all 230
s 116
= 7 232
imp 233 83
all 234
imp 235 83
* 232 1
+ 237 5
= 238 17
imp 239 83
all 240
imp 241 83
imp 242 83
imp 236 243
imp 244 83
imp 245 83
all 246
imp 247 83
all 248
all 249
= 7 116
imp 251 83
all 252
imp 253 83
+ 69 1
= 255 116
imp 256 83
imp 254 257
imp 258 83
imp 259 83
all 260
imp 261 83
imp 262 83
all 263
imp 264 83
imp 224 265
all 266
all 267
= 17 0
= 5 0
imp 269 270
= 220 116
imp 272 83
all 273
imp 274 83
= 7 131
imp 276 83
all 277
imp 278 83
* 116 17
+ 280 1
= 281 131
imp 282 83
imp 279 283
imp 284 83
imp 285 83
all 286
imp 287 83
imp 275 288
imp 289 83
imp 271 290
imp 291 83
imp 259 292
all 293
all 294
all 295
all 296
imp 270 195
= 220 17
imp 299 83
all 300
imp 301 83
imp 302 262
imp 303 83
imp 298 304
imp 305 83
imp 306 83
all 307
imp 308 83
all 309
all 310
= 1 116
imp 269 312
* 116 1
+ 314 5
= 315 131
imp 316 83
all 317
imp 318 83
imp 319 83
imp 254 320
imp 321 83
imp 275 322
imp 323 83
imp 313 324
imp 325 83
imp 259 326
all 327
all 328
all 329
all 330
= 1 17
imp 270 332
= 7 17
imp 334 83
all 335
imp 336 83
+ 70 5
= 338 116
imp 339 83
all 340
imp 341 83
imp 342 83
imp 337 343
imp 344 83
imp 302 345
imp 346 83
imp 333 347
imp 348 83
imp 349 83
all 350
imp 351 83
all 352
all 353
imp 177 112
all 355
all 356
s 51
= 358 0
= 1 5
imp 359 360
= 220 358
imp 362 83
all 363
imp 364 83
= 7 358
imp 366 83
all 367
imp 368 83
* 358 1
+ 370 5
= 371 17
imp 372 83
all 373
imp 374 83
imp 375 83
imp 369 376
imp 377 83
imp 365 378
imp 379 83
imp 361 380
imp 381 83
= 1 51
imp 196 383
imp 382 384
all 385
all 386
+ 1 1
= 5 388
imp 389 83
all 390
imp 391 83
= 370 5
imp 393 83
all 394
imp 395 83
imp 392 396
imp 396 392
imp 398 83
imp 397 399
imp 400 83
all 401
= 8 0
imp 403 83
all 404
imp 405 83
imp 406 195
all 407
= 314 17
imp 409 83
all 410
imp 411 83
= 314 18
imp 413 83
all 414
imp 415 83
= 314 5
imp 417 83
all 418
imp 419 83
imp 416 420
imp 412 421
all 422
all 423
all 424
imp 416 412
imp 420 426
all 427
all 428
all 429
+ 17 152
+ 0 314
= 431 432
imp 433 83
all 434
imp 435 83
imp 436 83
all 437
imp 438 83
= 70 5
imp 440 83
all 441
imp 442 83
imp 439 443
all 444
all 445
* 131 5
+ 116 447
* 131 1
+ 17 449
= 448 450
imp 451 83
all 452
imp 453 83
imp 454 83
all 455
imp 456 83
+ 17 447
+ 116 449
= 458 459
imp 460 83
all 461
imp 462 83
imp 463 83
all 464
imp 465 83
imp 457 466
all 467
all 468
all 469
imp 204 337
all 471
all 472
s 131
+ 474 1
v n5
s 476
= 475 477
imp 478 83
all 479
imp 480 83
* 474 5
+ 482 116
= 483 476
* 474 1
+ 485 17
= 486 476
imp 487 208
imp 484 488
imp 481 489
all 490
all 491
all 492
all 493
all 494
all 495
+ 232 1
= 497 476
imp 498 83
all 499
imp 500 83
* 131 116
+ 502 17
= 503 476
imp 504 83
imp 501 505
imp 506 83
= 7 476
imp 508 83
all 509
imp 510 83
+ 447 1
= 512 476
imp 513 83
imp 511 514
imp 515 83
= 116 5
= 17 1
imp 518 83
imp 517 519
imp 520 83
imp 516 521
imp 507 522
all 523
all 524
all 525
all 526
all 527
all 528
imp 326 259
imp 292 530
imp 275 531
all 532
all 533
all 534
all 535
imp 326 256
imp 292 537
all 538
all 539
all 540
all 541
+ 131 314
= 431 543
imp 544 83
all 545
imp 546 83
imp 547 83
all 548
imp 549 83
imp 349 550
all 551
all 552
all 553
= 25 69
imp 555 83
all 556
imp 557 83
imp 224 558
all 559
all 560
imp 196 112
imp 443 562
all 563
all 564
+ 17 131
* 476 5
+ 566 567
+ 17 116
* 476 1
+ 569 570
= 568 571
imp 572 83
all 573
imp 574 83
imp 575 83
all 576
imp 577 83
+ 131 567
+ 116 570
= 579 580
imp 581 83
all 582
imp 583 83
imp 584 83
all 585
imp 586 83
imp 578 587
all 588
all 589
all 590
all 591
imp 587 578
all 593
all 594
all 595
all 596
imp 443 439
all 598
all 599
+ 116 17
+ 601 449
= 448 602
imp 603 83
all 604
imp 605 83
imp 606 83
all 607
imp 608 83
imp 609 420
imp 420 609
imp 611 83
imp 610 612
imp 613 83
all 614
all 615
all 616
+ 569 1
= 618 5
imp 619 83
all 620
imp 621 83
imp 190 622
imp 457 623
all 624
all 625
all 626
+ 5 116
= 173 628
imp 629 83
all 630
imp 631 83
imp 632 112
imp 457 633
all 634
all 635
all 636
= 173 116
imp 638 83
all 639
imp 640 83
imp 254 108
imp 641 642
imp 457 643
all 644
all 645
all 646
+ 116 567
+ 17 570
= 648 649
imp 650 83
all 651
imp 652 83
imp 653 83
all 654
imp 655 83
= 579 649
imp 657 83
all 658
imp 659 83
imp 660 83
all 661
imp 662 83
imp 656 663
imp 587 664
all 665
all 666
all 667
all 668
+ 17 314
= 431 670
imp 671 83
all 672
imp 673 83
imp 674 83
all 675
imp 676 83
all 677
all 678
* 0 5
+ 116 680
+ 17 48
= 681 682
imp 683 83
all 684
imp 685 83
imp 686 83
all 687
imp 688 83
imp 689 108
imp 108 689
imp 691 83
imp 690 692
imp 693 83
all 694
all 695
= 131 0
= 5 116
imp 697 698
= 220 476
imp 700 83
all 701
imp 702 83
= 173 476
imp 704 83
all 705
imp 706 83
+ 570 17
= 708 131
imp 709 83
all 710
imp 711 83
imp 712 83
imp 707 713
imp 714 83
imp 703 715
imp 716 83
imp 699 717
imp 718 83
imp 697 332
+ 570 5
= 721 116
imp 722 83
all 723
imp 724 83
imp 725 83
imp 511 726
imp 727 83
imp 703 728
imp 729 83
imp 720 730
imp 731 83
v n6
* 733 5
+ 476 734
* 733 1
+ 131 736
= 735 737
imp 738 83
all 739
imp 740 83
imp 741 83
all 742
imp 743 83
imp 744 108
imp 108 744
imp 746 83
imp 745 747
imp 748 83
imp 732 749
imp 719 750
all 751
all 752
all 753
all 754
all 755
imp 269 698
+ 314 17
= 758 131
imp 759 83
all 760
imp 761 83
imp 762 83
imp 641 763
imp 764 83
imp 275 765
imp 766 83
imp 757 767
imp 768 83
imp 326 108
imp 769 770
all 771
all 772
all 773
all 774
= 338 0
imp 776 83
all 777
imp 778 83
imp 779 83
imp 337 780
imp 781 83
imp 302 782
imp 783 83
imp 298 784
imp 785 83
imp 786 195
all 787
all 788
= 70 116
imp 790 83
all 791
imp 792 83
imp 195 793
imp 793 195
imp 795 83
imp 794 796
imp 797 83
imp 349 798
all 799
all 800
all 801
+ 131 69
+ 116 70
= 803 804
imp 805 83
all 806
imp 807 83
imp 808 83
all 809
imp 810 83
imp 270 312
= 338 131
imp 813 83
all 814
imp 815 83
imp 816 83
imp 337 817
imp 818 83
imp 302 819
imp 820 83
imp 812 821
imp 822 83
imp 823 332
all 824
imp 190 825
imp 811 826
all 827
all 828
all 829
imp 382 195
all 831
imp 392 832
imp 832 392
imp 834 83
imp 833 835
imp 836 83
all 837
imp 392 83
imp 382 383
all 840
imp 839 841
imp 841 839
imp 843 83
imp 842 844
imp 845 83
all 846
* 358 5
+ 848 51
= 370 849
imp 850 83
all 851
all 852
imp 852 83
imp 854 83
all 855
= 849 388
imp 857 83
all 858
imp 859 83
imp 860 83
all 861
+ 370 51
= 5 863
imp 864 83
all 865
imp 866 83
imp 839 867
imp 867 839
imp 869 83
imp 868 870
imp 871 83
all 872
imp 396 83
imp 867 874
all 875
= 5 358
imp 877 83
imp 443 878
imp 867 879
all 880
all 881
* 0 0
+ 883 1
= 884 0
imp 885 83
all 886
imp 887 83
* 51 51
= 220 889
imp 890 83
all 891
imp 892 83
imp 893 83
imp 888 894
imp 895 83
imp 190 83
imp 897 208
all 898
all 899
* 5 5
s 901
+ 902 1
* 6 6
= 903 904
imp 905 83
all 906
imp 907 83
all 908
+ 901 1
= 910 901
imp 911 83
all 912
imp 913 83
imp 908 83
imp 914 915
imp 916 83
all 917
= 910 17
imp 919 83
all 920
imp 921 83
= 173 904
imp 923 83
all 924
imp 925 83
imp 926 83
imp 922 927
imp 928 83
= 910 232
imp 930 83
all 931
imp 932 83
s 232
+ 934 1
= 935 904
imp 936 83
all 937
imp 938 83
imp 939 83
imp 933 940
imp 941 83
imp 942 83
all 943
imp 944 83
imp 929 945
all 946
all 947
imp 929 83
all 949
imp 950 83
all 951
= 5 51
imp 953 83
+ 358 1
= 955 5
imp 956 83
all 957
imp 958 83
= 59 17
imp 960 83
all 961
imp 962 83
imp 383 83
imp 964 360
imp 963 965
all 966
imp 967 83
imp 959 968
imp 969 83
imp 970 83
imp 191 971
imp 954 972
imp 443 973
all 974
all 975
= 955 17
imp 977 83
all 978
imp 979 83
imp 190 971
imp 980 981
imp 443 982
all 983
all 984
= 475 116
imp 986 83
all 987
imp 988 83
s 150
+ 990 1
= 991 152
imp 992 83
all 993
imp 994 83
imp 112 995
imp 302 996
imp 989 997
all 998
all 999
all 1000
all 1001
= 7 901
imp 1003 83
all 1004
imp 1005 83
imp 959 1006
all 1007
imp 929 337
imp 980 1009
all 1010
all 1011
all 1009
imp 959 1013
all 1014
imp 360 83
imp 1016 83
imp 964 1017
imp 1018 83
imp 1019 83
imp 963 1020
imp 1021 83
imp 1022 83
all 1023
imp 1024 83
imp 971 1025
imp 959 1026
all 1027
= 48 5
imp 1029 83
all 1030
imp 1031 83
imp 1032 195
all 1033
imp 270 83
imp 196 1035
imp 443 1036
all 1037
all 1038
imp 337 83
imp 959 1040
imp 1041 83
imp 1042 83
imp 963 1043
imp 1044 83
imp 1045 83
all 1046
imp 1047 83
imp 971 1048
imp 959 1049
all 1050
* 17 17
+ 1052 1
= 1053 116
imp 1054 83
all 1055
imp 1056 83
= 910 116
imp 1058 83
all 1059
imp 1060 83
= 497 904
imp 1062 83
all 1063
imp 1064 83
imp 1065 83
imp 1061 1066
imp 1067 83
imp 1068 112
imp 1057 1069
all 1070
all 1071
all 1072
all 1069
imp 963 83
imp 1074 1075
imp 959 1076
all 1077
imp 1078 83
imp 959 1079
imp 1080 83
imp 970 1081
imp 1081 970
imp 1083 83
imp 1082 1084
imp 1085 83
all 1086
= 59 116
imp 1088 83
all 1089
imp 1090 83
imp 1091 83
imp 208 1092
imp 959 1093
all 1094
imp 964 332
imp 1091 1096
all 1097
imp 1098 83
imp 980 1099
imp 1100 83
imp 1095 1101
imp 926 1102
imp 980 1103
all 1104
all 1105
= 955 358
imp 1107 83
all 1108
imp 1109 83
= 59 358
imp 1111 83
all 1112
imp 1113 83
= 1 358
imp 964 1115
imp 1114 1116
all 1117
imp 1118 83
imp 1110 1119
imp 1120 83
imp 1115 83
imp 1122 867
imp 970 1123
all 1124
s 358
+ 1126 1
= 1127 5
imp 1128 83
all 1129
imp 1130 83
imp 1131 867
imp 867 1131
hyp
= 358 1
imp 1135 83
imp 1136 1131
imp 959 1137
spec 214 358 1134
spec 1138 1 1139
mp 959 1134 1134
intro 1141
intro 1142
mp 969 1134 1143
intro 1144
dne 1145
mp 959 1140 1146
spec 881 1 1134
spec 880 1 1148
mp 867 1149 1134
spec 86 1 1134
mp 86 1150 1151
refl 358
law 1153
subst 1115 358 1 1134 1154
mp 1115 1152 1155
intro 1156
mp 1136 1147 1157
intro 1158
mp 1133 1134 1159
spec 1124 1 1134
mp 970 1161 1134
imp 1131 1136
spec 193 358 1134
spec 1163 1 1164
mp 1131 1165 1134
refl 1
law 1167
subst 360 1 358 1134 1168
mp 1135 1166 1169
intro 1170
mp 1122 1162 1171
intro 1172
mp 1132 1160 1173
intro 1174
intro 1175
gen 1176
intro 1177
spec 872 1 1134
mp 868 1134 1134
intro 1180
intro 1181
mp 871 1179 1182
intro 1183
dne 1184
= 358 51
imp 1186 83
mp 967 1134 1134
intro 1188
intro 1189
mp 969 1134 1190
intro 1191
dne 1192
spec 966 358 1193
spec 401 1 1134
mp 397 1134 1134
intro 1196
intro 1197
mp 400 1195 1198
intro 1199
dne 1200
mp 392 1201 1134
mp 396 1194 1202
= 51 358
= 51 1
imp 1205 83
imp 959 1206
spec 193 51 1134
spec 1207 358 1208
mp 1110 1134 1134
intro 1210
intro 1211
mp 1120 1134 1212
intro 1213
dne 1214
mp 1110 1209 1215
subst 1115 358 51 1134 1154
mp 1204 1216 1217
intro 1218
mp 1187 1203 1219
subst 1115 358 1 1220 1154
mp 1115 1134 1221
intro 1222
mp 839 1185 1223
intro 1224
intro 1225
gen 1226
mp 1125 1178 1227
intro 1228
= 8 51
imp 1230 83
all 1231
imp 1232 83
imp 1114 83
imp 1233 1234
imp 959 1235
all 1236
* 358 358
= 1127 1238
imp 1239 83
all 1240
imp 1241 83
= 1127 904
imp 1243 83
all 1244
imp 1245 83
imp 208 1234
imp 959 1247
all 1248
imp 1249 1121
imp 1246 1250
imp 1110 1251
spec 1105 358 1134
spec 1252 51 1253
+ 358 0
= 1255 358
spec 1108 0 1134
= 1255 1
+ 51 51
= 1 1259
= 1259 1
+ 51 0
s 1262
= 1263 197
add0 51
law 1265
refl 1263
law 1267
subst 1264 1262 51 1266 1268
addS 51 0
law 1270
subst 1261 1263 358 1269 1271
refl 1259
law 1273
subst 1260 1259 358 1272 1274
subst 1115 358 1259 1275 1154
+ 1259 0
add0 1259
law 1278
+ 1 0
= 1255 1280
refl 1255
law 1282
subst 1281 358 1259 1275 1283
subst 1258 1277 1259 1279 1284
subst 1258 1259 358 1276 1285
mp 1256 1257 1286
intro 1287
mp 1110 1254 1288
+ 1126 51
= 1290 1238
spec 1240 51 1134
= 1290 1
+ 51 1259
+ 51 1294
= 1 1238
= 1238 1
* 1259 1259
= 1298 1
+ 1259 1259
+ 1259 1
+ 51 220
= 1301 1302
+ 51 5
+ 1304 1
+ 51 8
= 1305 1306
all 1307
spec 23 51 1134
spec 1308 51 1309
spec 1303 1259 1310
* 51 1259
+ 1312 1312
= 1313 1
+ 1259 1312
= 1315 1301
= 1312 1
+ 889 889
= 1318 1
+ 51 889
= 1320 220
spec 56 51 1134
refl 1320
law 1323
subst 1321 889 51 1322 1324
+ 1 889
= 1318 1326
refl 1318
law 1328
subst 1327 889 51 1322 1329
subst 1319 1320 1259 1325 1330
* 51 220
+ 889 55
= 1332 1333
* 51 8
* 51 5
+ 1336 55
= 1335 1337
all 1338
spec 74 51 1134
spec 1339 51 1340
spec 1334 51 1341
subst 1317 1318 1259 1331 1342
refl 1315
law 1344
subst 1316 1312 1259 1343 1345
+ 1 1312
= 1313 1347
refl 1313
law 1349
subst 1348 1312 1259 1343 1350
subst 1314 1315 1300 1346 1351
* 1259 1
+ 55 55
= 1353 1354
* 1304 1
+ 55 59
= 1356 1357
all 1358
spec 80 51 1134
spec 1359 51 1360
spec 1355 1259 1361
subst 1299 1313 1300 1352 1362
subst 1299 1300 1295 1311 1363
* 1259 358
= 1365 1353
refl 1365
law 1367
subst 1366 358 1259 1275 1368
* 1 358
= 1238 1370
refl 1238
law 1372
subst 1371 358 1259 1275 1373
subst 1297 1365 1298 1369 1374
subst 1297 1298 1295 1364 1375
subst 1296 1238 1295 1376 1373
+ 1294 51
= 1378 1
+ 1259 51
+ 51 1380
= 1381 220
spec 1303 51 1310
refl 1381
law 1384
subst 1382 1380 1294 1383 1385
+ 1294 1
+ 51 1301
= 1387 1388
spec 1308 1259 1309
spec 1389 51 1390
subst 1379 1381 1295 1386 1391
+ 1 51
= 1290 1393
= 1126 1
s 1259
= 1 1380
= 1380 1
s 1277
= 1399 197
refl 1399
law 1401
subst 1400 1277 1259 1279 1402
addS 1259 0
law 1404
subst 1398 1399 1396 1403 1405
refl 1380
law 1407
subst 1397 1380 1396 1406 1408
= 1126 197
refl 1126
law 1411
subst 1410 358 1259 1275 1412
subst 1395 1396 1380 1409 1413
subst 1395 1380 1294 1383 1414
refl 1290
law 1416
subst 1394 1126 1294 1415 1417
subst 1293 1378 1295 1392 1418
subst 1293 1295 1238 1377 1419
mp 1291 1292 1420
intro 1421
mp 1242 1289 1422
= 955 51
imp 1424 83
all 1425
imp 1426 83
spec 185 51 1134
imp 112 959
imp 980 1429
all 1430
spec 129 358 1134
spec 1431 1 1432
spec 1430 51 1433
mp 959 1434 1134
mp 1233 1435 1134
mp 1427 1428 1436
intro 1437
intro 1438
intro 1439
gen 1440
mp 1237 1423 1441
mp 1121 1229 1442
intro 1443
= 910 131
imp 1445 83
all 1446
imp 1447 83
= 475 904
imp 1449 83
all 1450
imp 1451 83
imp 1452 83
imp 1448 1453
imp 1454 83
imp 1455 112
all 1456
imp 1457 1092
imp 959 1458
all 1459
imp 1460 83
imp 980 1461
imp 1462 83
imp 1101 1463
imp 1463 1101
imp 1465 83
imp 1464 1466
spec 1086 5 1134
mp 1465 1134 1134
intro 1469
intro 1470
mp 1467 1468 1471
intro 1472
dne 1473
mp 980 1134 1134
= 8 116
imp 1476 83
all 1477
imp 1478 83
= 59 131
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
imp 1479 1484
imp 959 1485
spec 1486 1 1134
mp 959 1487 1134
= 497 5
imp 1489 83
all 1490
imp 1491 83
imp 1492 83
imp 1493 1479
spec 899 5 1134
spec 1494 1 1495
imp 1455 83
all 1497
spec 951 17 1134
= 475 131
imp 1500 83
all 1501
imp 1502 83
spec 185 116 1134
* 232 232
+ 1505 1
= 1506 131
imp 1507 83
all 1508
imp 1509 83
= 475 1505
imp 1511 83
all 1512
imp 1513 83
+ 477 1
* 474 474
= 1515 1516
imp 1517 83
all 1518
imp 1519 83
+ 1516 1
= 1521 5
imp 1522 83
all 1523
imp 1524 83
= 1515 5
imp 1526 83
all 1527
imp 1528 83
imp 1525 1529
imp 1520 1530
s 733
+ 1532 1
= 1533 17
imp 1534 83
all 1535
imp 1536 83
= 1533 5
imp 1538 83
all 1539
imp 1540 83
imp 112 1541
imp 1537 1542
all 1543
* 172 172
spec 129 232 1134
spec 1544 1545 1546
spec 1531 116 1547
mp 1514 1548 1134
= 1506 901
imp 1550 83
all 1551
imp 1552 83
= 1521 1052
imp 1554 83
all 1555
imp 1556 83
= 1053 5
imp 1558 83
all 1559
imp 1560 83
imp 1561 1525
imp 1557 1562
* 477 477
+ 1564 1
= 1565 17
imp 1566 83
all 1567
imp 1568 83
= 1565 5
imp 1570 83
all 1571
imp 1572 83
imp 112 1573
imp 1569 1574
all 1575
* 1 1
spec 129 1545 1134
spec 1576 1577 1578
spec 1563 116 1579
= 475 17
imp 1581 83
all 1582
imp 1583 83
= 475 5
imp 1585 83
all 1586
imp 1587 83
= 1521 69
imp 1589 83
all 1590
imp 1591 83
imp 1588 1592
imp 1584 1593
= 1515 116
imp 1595 83
all 1596
imp 1597 83
* 477 17
+ 1599 1
= 1600 152
imp 1601 83
all 1602
imp 1603 83
imp 112 1604
imp 1598 1605
all 1606
= 1533 116
imp 1608 83
all 1609
imp 1610 83
* 1532 17
+ 1612 1
= 1613 152
imp 1614 83
all 1615
imp 1616 83
imp 112 1617
imp 1611 1618
all 1619
all 1620
spec 161 172 1134
spec 1621 1 1622
spec 1607 172 1623
spec 1594 1 1624
= 497 17
imp 1626 83
all 1627
imp 1628 83
imp 125 1588
imp 989 1630
= 1515 17
imp 1632 83
all 1633
imp 1634 83
imp 112 1529
imp 1635 1636
all 1637
spec 129 172 1134
spec 1638 5 1639
spec 1631 1 1640
mp 1629 1641 1134
= 910 476
imp 1643 83
all 1644
imp 1645 83
= 1515 904
imp 1647 83
all 1648
imp 1649 83
imp 1650 83
imp 1646 1651
imp 1652 83
imp 1653 125
spec 1654 1 1134
mp 1455 1655 1134
mp 112 1642 1656
mp 1492 1625 1657
mp 1492 1658 1657
mp 1553 1580 1659
mp 1448 1134 1134
intro 1661
intro 1662
mp 1454 1134 1663
intro 1664
dne 1665
mp 1448 1660 1666
mp 1510 1549 1667
mp 1503 1504 1668
mp 83 1134 1669
intro 1670
gen 1671
mp 1498 1499 1672
intro 1673
dne 1674
intro 1675
mp 897 1496 1676
mp 208 1488 1677
mp 1091 1678 1134
intro 1679
intro 1680
intro 1681
gen 1682
mp 1460 1475 1683
intro 1684
mp 1463 1474 1685
intro 1686
intro 1687
intro 1688
gen 1689
gen 1690
mp 1106 1444 1691
intro 1692
mp 959 1134 1146
imp 1068 83
all 1695
spec 951 5 1134
= 955 116
imp 1698 83
all 1699
imp 1700 83
imp 964 312
imp 1483 1702
all 1703
imp 1704 83
imp 1701 1705
imp 1706 83
imp 1492 971
imp 1701 1708
imp 420 1709
spec 984 5 1134
spec 1710 17 1711
mp 793 1712 1134
mp 980 1713 1134
= 497 172
imp 1715 83
all 1716
imp 1717 83
imp 190 1492
imp 1718 1719
imp 112 1588
imp 1584 1721
all 1722
spec 129 6 1134
spec 1723 197 1724
spec 1720 17 1725
= 497 6
imp 1727 83
all 1728
imp 1729 83
imp 125 1730
spec 179 5 1134
spec 1731 1 1732
imp 1455 125
spec 1734 1 1134
mp 1068 1735 1134
mp 112 1733 1736
mp 177 1726 1737
imp 1455 279
spec 1014 17 1134
mp 1701 1134 1134
intro 1741
intro 1742
mp 1706 1134 1743
intro 1744
dne 1745
mp 1701 1740 1746
spec 1739 1 1747
mp 1068 1748 1134
mp 254 1738 1749
mp 641 1714 1750
mp 1707 1751 1134
mp 83 1134 1752
intro 1753
gen 1754
mp 1696 1697 1755
intro 1756
dne 1757
intro 1758
intro 1759
intro 1760
gen 1761
mp 1078 1694 1762
intro 1763
intro 1764
mp 1082 1134 1765
spec 1050 1 1134
mp 959 1767 1134
mp 971 1768 1134
imp 1653 112
all 1770
imp 1771 1484
imp 959 1772
spec 1773 1 1134
imp 1206 959
imp 224 1775
spec 214 51 1134
spec 1776 1 1777
= 0 1
imp 1779 83
imp 1780 224
imp 101 1781
spec 214 0 1134
spec 1782 1 1783
spec 101 1 1134
mp 101 1784 1785
imp 269 83
spec 1038 1 1134
spec 1037 17 1788
= 64 17
spec 1089 5 1134
* 5 17
= 1792 1
= 1 69
* 1 17
= 70 1795
spec 66 5 1134
spec 1796 1 1797
refl 59
law 1799
subst 1794 59 64 1798 1800
subst 1793 59 17 1134 1801
mp 1790 1791 1802
intro 1803
mp 1091 1789 1804
= 0 17
imp 224 1780
spec 193 0 1134
spec 1807 17 1808
imp 959 224
imp 365 1810
imp 112 224
imp 302 1812
all 1813
spec 129 51 1134
spec 1814 358 1815
spec 1811 17 1816
spec 106 51 1134
mp 365 1817 1818
mp 1701 1819 1134
mp 275 1809 1820
refl 17
law 1822
subst 312 17 0 1134 1823
mp 1806 1821 1824
intro 1825
mp 1787 1805 1826
refl 0
law 1828
subst 195 0 1 1134 1829
mp 195 1827 1830
intro 1831
mp 1780 1786 1832
mp 224 1778 1833
= 5 17
imp 1492 519
spec 193 5 1134
spec 1836 17 1837
mp 641 1838 1134
= 70 17
subst 360 1 51 1134 1168
spec 53 5 1134
subst 1840 51 1 1841 1842
subst 1794 59 5 1843 1800
subst 518 59 17 1134 1844
mp 1835 1839 1845
intro 1846
refl 51
law 1848
subst 383 51 1 1134 1849
mp 383 1847 1850
intro 1851
mp 1206 1834 1852
mp 959 1774 1853
= 1053 131
imp 1855 83
all 1856
imp 1857 83
* 116 116
+ 1859 1
= 1860 476
imp 1861 83
all 1862
imp 1863 83
imp 1864 1654
= 1053 733
imp 1866 83
all 1867
imp 1868 83
= 910 733
imp 1870 83
all 1871
imp 1872 83
= 1533 904
imp 1874 83
all 1875
imp 1876 83
imp 1877 83
imp 1873 1878
imp 1879 83
imp 1880 112
imp 1869 1881
all 1882
spec 1072 116 1134
spec 1883 5 1884
spec 1865 1 1885
all 283
imp 1887 83
= 1053 280
imp 1889 83
all 1890
imp 1891 83
= 1860 502
imp 1893 83
all 1894
imp 1895 83
+ 502 1
= 1897 5
imp 1898 83
all 1899
imp 1900 83
= 1860 5
imp 1902 83
all 1903
imp 1904 83
imp 1901 1905
imp 1896 1906
* 131 131
+ 1908 1
= 1909 17
imp 1910 83
all 1911
imp 1912 83
= 1909 5
imp 1914 83
all 1915
imp 1916 83
imp 112 1917
imp 1913 1918
all 1919
spec 129 901 1134
spec 1920 69 1921
spec 1907 116 1922
= 25 17
imp 1924 83
all 1925
imp 1926 83
= 25 116
imp 1928 83
all 1929
imp 1930 83
= 117 131
imp 1932 83
all 1933
imp 1934 83
= 1860 447
imp 1936 83
all 1937
imp 1938 83
imp 125 1939
imp 1935 1940
= 132 476
imp 1942 83
all 1943
imp 1944 83
= 151 567
imp 1946 83
all 1947
imp 1948 83
imp 112 1949
imp 1945 1950
all 1951
+ 476 1
= 1953 116
imp 1954 83
all 1955
imp 1956 83
* 476 17
+ 1958 1
= 1959 152
imp 1960 83
all 1961
imp 1962 83
imp 112 1963
imp 1957 1964
all 1965
all 1966
spec 161 5 1134
spec 1967 17 1968
spec 1952 5 1969
spec 1941 5 1970
imp 121 83
= 132 5
imp 1973 83
all 1974
imp 1975 83
imp 1976 83
= 8 131
imp 1978 83
all 1979
imp 1980 83
imp 1977 1981
spec 210 17 1134
spec 1982 5 1983
mp 1972 1984 1134
mp 1931 1971 1985
spec 96 5 1134
mp 1927 1986 1987
mp 1892 1923 1988
= 69 116
= 280 1
imp 1991 1901
spec 114 69 1134
spec 1992 116 1993
mp 1990 1994 1134
mp 1888 1989 1995
mp 1858 1886 1996
mp 1455 1997 1134
intro 1998
gen 1999
mp 1457 1854 2000
mp 1091 2001 1804
mp 83 1134 2002
intro 2003
all 1734
spec 1773 5 1134
mp 980 2006 1134
= 1860 131
imp 2008 83
all 2009
imp 2010 83
= 1909 476
imp 2012 83
all 2013
imp 2014 83
imp 1653 1976
imp 2015 2016
spec 1883 17 1884
spec 2017 1 2018
= 1860 280
imp 2020 83
all 2021
imp 2022 83
= 1909 502
imp 2024 83
all 2025
imp 2026 83
imp 1901 1917
imp 2027 2028
* 476 476
+ 2030 1
= 2031 17
imp 2032 83
all 2033
imp 2034 83
= 2031 5
imp 2036 83
all 2037
imp 2038 83
imp 112 2039
imp 2035 2040
all 2041
spec 129 1052 1134
spec 2042 69 2043
spec 2029 116 2044
= 117 116
imp 2046 83
all 2047
imp 2048 83
= 132 131
imp 2050 83
all 2051
imp 2052 83
= 1909 447
imp 2054 83
all 2055
imp 2056 83
imp 1976 2057
imp 2053 2058
= 1953 476
imp 2060 83
all 2061
imp 2062 83
= 1959 567
imp 2064 83
all 2065
imp 2066 83
imp 112 2067
imp 2063 2068
all 2069
+ 733 1
= 2071 116
imp 2072 83
all 2073
imp 2074 83
* 733 17
+ 2076 1
= 2077 152
imp 2078 83
all 2079
imp 2080 83
imp 112 2081
imp 2075 2082
all 2083
all 2084
spec 161 17 1134
spec 2085 17 2086
spec 2070 17 2087
spec 2059 5 2088
spec 96 17 1134
mp 2049 2089 2090
mp 121 2091 1134
mp 2023 2045 2092
mp 1888 2093 1995
mp 2011 2019 2094
mp 1455 2095 1134
intro 2096
gen 2097
mp 2005 2007 2098
mp 793 2099 1134
mp 83 1134 2100
intro 2101
mp 204 2004 2102
intro 2103
dne 2104
mp 83 1134 2105
intro 2106
gen 2107
mp 962 1134 2108
intro 2109
dne 2110
intro 2111
mp 337 1134 1134
intro 2113
intro 2114
mp 1041 1134 2115
intro 2116
dne 2117
mp 337 2112 2118
intro 2119
mp 1041 1134 1143
intro 2121
dne 2122
mp 959 2120 2123
intro 2124
mp 1042 1134 1134
intro 2126
intro 2127
mp 1044 1134 2128
intro 2129
dne 2130
mp 1042 2125 2131
intro 2132
mp 963 1134 1134
intro 2134
intro 2135
mp 1044 1134 2136
intro 2137
dne 2138
mp 963 2133 2139
intro 2140
mp 1045 2141 1134
mp 83 1134 2142
intro 2143
gen 2144
mp 1047 1769 2145
intro 2146
dne 2147
intro 2148
dne 2149
intro 2150
mp 1078 1134 1134
intro 2152
intro 2153
mp 1080 1134 2154
intro 2155
dne 2156
mp 1078 2151 2157
intro 2158
mp 1080 1134 1143
intro 2160
dne 2161
mp 959 2159 2162
intro 2163
mp 1081 2164 1134
intro 2165
mp 1083 1766 2166
intro 2167
gen 2168
mp 1087 1693 2169
intro 2170
spec 899 1 1134
spec 898 5 2172
= 497 116
imp 2174 83
all 2175
imp 2176 83
spec 185 17 1134
+ 904 1
= 2179 116
imp 2180 83
all 2181
imp 2182 83
= 475 1545
imp 2184 83
all 2185
imp 2186 83
+ 1545 1
= 2188 5
imp 2189 83
all 2190
imp 2191 83
imp 2192 1588
imp 2187 2193
* 197 197
spec 1638 2195 1639
spec 2194 17 2196
mp 1065 1134 1134
intro 2198
intro 2199
mp 1067 1134 2200
intro 2201
dne 2202
mp 1065 2197 2203
= 2179 1052
imp 2205 83
all 2206
imp 2207 83
= 2188 1859
imp 2209 83
all 2210
imp 2211 83
imp 1905 2192
imp 2212 2213
= 1506 17
imp 2215 83
all 2216
imp 2217 83
= 1506 5
imp 2219 83
all 2220
imp 2221 83
imp 112 2222
imp 2218 2223
all 2224
spec 129 2195 1134
spec 2225 901 2226
spec 2214 17 2227
= 2188 152
imp 2229 83
all 2230
imp 2231 83
imp 190 2232
imp 641 2233
= 497 131
imp 2235 83
all 2236
imp 2237 83
* 232 17
+ 2239 1
= 2240 447
imp 2241 83
all 2242
imp 2243 83
imp 112 2244
imp 2238 2245
all 2246
* 474 17
+ 2248 1
= 2249 152
imp 2250 83
all 2251
imp 2252 83
imp 112 2253
imp 989 2254
all 2255
all 2256
spec 161 197 1134
spec 2257 5 2258
spec 2247 197 2259
spec 2234 5 2260
mp 337 2261 1134
mp 337 2262 1134
mp 2208 2228 2263
mp 1057 2264 1134
mp 2183 2204 2265
mp 2177 2178 2266
intro 2267
mp 1040 2173 2268
intro 2269
intro 2270
gen 2271
gen 2272
gen 2273
mp 1073 2171 2274
intro 2275
spec 1027 1 1134
mp 959 2277 1134
mp 971 2278 1134
imp 254 83
imp 959 2280
imp 2281 83
imp 2282 83
imp 1091 2283
imp 2284 83
imp 2285 83
all 2286
imp 2287 83
spec 2286 1 1134
spec 1037 5 1788
mp 963 2290 1134
= 0 5
spec 1807 5 1808
spec 1811 5 1816
mp 365 2294 1818
mp 980 2295 1134
mp 302 2293 2296
refl 5
law 2298
subst 332 5 0 1134 2299
mp 2292 2297 2300
intro 2301
mp 1035 2291 2302
mp 195 2303 1830
intro 2304
mp 1780 1786 2305
mp 224 1778 2306
mp 383 1134 1850
intro 2308
mp 1206 2307 2309
mp 959 1134 2310
spec 214 1 1134
spec 213 5 2312
spec 564 1 1134
spec 563 5 2314
mp 963 2315 1134
mp 1035 2316 2302
mp 208 2313 2317
mp 1016 2318 1134
mp 337 2311 2319
intro 2320
mp 1042 2134 2321
intro 2322
mp 1045 2289 2323
intro 2324
intro 2325
mp 1016 1134 1134
intro 2327
intro 2328
mp 1018 1134 2329
intro 2330
dne 2331
mp 1016 2326 2332
intro 2333
mp 964 1134 1134
intro 2335
intro 2336
mp 1018 1134 2337
intro 2338
dne 2339
mp 964 2334 2340
intro 2341
mp 1019 1134 1134
intro 2343
intro 2344
mp 1021 1134 2345
intro 2346
dne 2347
mp 1019 2342 2348
intro 2349
mp 1021 1134 2136
intro 2351
dne 2352
mp 963 2350 2353
intro 2354
mp 1022 2355 1134
mp 2288 1134 2356
intro 2357
gen 2358
mp 1024 2279 2359
intro 2360
dne 2361
intro 2362
intro 2363
gen 2364
mp 1051 2276 2365
intro 2366
spec 1033 1 1134
subst 963 5 0 1134 1134
mp 1032 2368 2369
mp 195 1134 2370
intro 2371
intro 2372
intro 2373
gen 2374
gen 2375
mp 1039 2367 2376
intro 2377
spec 49 1 1134
= 1 680
refl 48
law 2381
subst 2380 48 5 1134 2382
subst 518 48 0 2379 2383
mp 270 1134 2384
intro 2385
gen 2386
mp 1031 1134 2387
intro 2388
dne 2389
intro 2390
gen 2391
mp 1034 2378 2392
intro 2393
imp 332 83
imp 2395 83
imp 964 2396
imp 2397 83
imp 2398 83
imp 1091 2399
imp 2400 83
imp 2401 83
all 2402
imp 2403 83
spec 2402 1 1134
mp 1016 2335 1134
intro 2406
mp 1019 2134 2407
intro 2408
mp 1022 2405 2409
intro 2410
mp 2404 1134 2411
intro 2412
dne 2413
intro 2414
intro 2415
gen 2416
mp 967 1141 2417
intro 2418
mp 970 1134 2419
intro 2420
dne 2421
intro 2422
intro 2423
gen 2424
mp 1028 2394 2425
intro 2426
imp 1068 254
imp 1701 2428
spec 1011 5 1134
spec 2429 1 2430
mp 980 2431 1134
mp 929 2432 1134
intro 2433
gen 2434
intro 2435
gen 2436
mp 1015 2427 2437
intro 2438
imp 125 83
imp 2440 254
spec 472 5 1134
spec 2441 1 2442
= 173 17
imp 2444 83
all 2445
imp 2446 83
spec 185 5 1134
= 1053 17
imp 2449 83
all 2450
imp 2451 83
= 173 1052
imp 2453 83
all 2454
imp 2455 83
= 497 1859
imp 2457 83
all 2458
imp 2459 83
imp 1905 1492
imp 2460 2461
spec 1723 901 1724
spec 2462 5 2463
spec 1007 5 1134
mp 980 2465 1134
mp 2456 2464 2466
= 1053 901
imp 2468 83
all 2469
imp 2470 83
= 1860 1052
imp 2472 83
all 2473
imp 2474 83
imp 1561 1905
imp 2475 2476
spec 1920 1577 1921
spec 2477 5 2478
= 1860 69
imp 2480 83
all 2481
imp 2482 83
imp 125 2483
imp 121 2484
spec 1967 1 1968
spec 159 5 2486
spec 2485 1 2487
mp 112 2488 1134
mp 112 2489 1134
mp 2471 2479 2490
mp 922 1134 1134
intro 2492
intro 2493
mp 928 1134 2494
intro 2495
dne 2496
mp 922 2491 2497
mp 2452 2467 2498
mp 2447 2448 2499
intro 2500
mp 204 2443 2501
intro 2502
intro 2503
gen 2504
gen 2505
mp 1012 2439 2506
intro 2507
s 1336
+ 2509 1
= 2510 901
imp 2511 83
all 2512
imp 2513 83
= 7 2509
imp 2515 83
all 2516
imp 2517 83
* 51 17
s 2519
= 173 2520
imp 2521 83
all 2522
imp 2523 83
+ 2520 1
= 2525 5
imp 2526 83
all 2527
imp 2528 83
imp 2529 190
imp 2524 2530
imp 112 1492
imp 1629 2532
all 2533
s 55
spec 129 197 1134
spec 2534 2535 2536
spec 2531 1577 2537
= 197 2535
= 6 1
imp 2540 190
spec 114 197 1134
spec 2541 2535 2542
= 1 2509
= 2509 1
spec 15 1 1134
spec 14 51 2546
+ 5 51
= 1 2548
= 2548 1
s 1280
+ 5 0
s 2552
= 2553 197
add0 1
law 2555
refl 2551
law 2557
subst 2554 1280 1 2556 2558
addS 1 0
law 2560
subst 2550 2551 197 2559 2561
refl 1393
law 2563
subst 2549 1393 197 2562 2564
= 2509 197
spec 56 1 1134
refl 2535
law 2568
subst 2566 55 1 2567 2569
subst 2545 197 1393 2565 2570
subst 2545 1393 220 2547 2571
subst 2544 2535 220 2572 2569
subst 2540 1393 220 2547 2565
subst 2540 220 2535 2573 2574
mp 2539 2543 2575
mp 2518 2538 2576
= 2525 1052
imp 2578 83
all 2579
imp 2580 83
imp 1561 2529
imp 2581 2582
* 51 116
s 2584
+ 2585 1
= 2586 17
imp 2587 83
all 2588
imp 2589 83
= 2586 5
imp 2591 83
all 2592
imp 2593 83
imp 112 2594
imp 2590 2595
all 2596
spec 129 2535 1134
spec 2597 1577 2598
spec 2583 1577 2599
= 2525 69
imp 2601 83
all 2602
imp 2603 83
imp 112 2604
imp 302 2605
imp 980 2606
= 2525 152
imp 2608 83
all 2609
imp 2610 83
imp 112 2611
imp 302 2612
imp 1701 2613
all 2614
all 2615
spec 1001 51 1134
spec 2616 1 2617
spec 2615 1 2618
spec 2607 1 2619
mp 959 2620 1134
spec 1811 1 1816
mp 365 2622 1818
mp 959 2623 1134
mp 224 2621 2624
spec 96 1 1134
mp 96 2625 2626
mp 2514 2600 2627
= 1577 1577
= 901 1
imp 2630 1561
spec 114 1577 1134
spec 2631 1577 2632
refl 1577
law 2634
mp 2629 2633 2635
mp 914 2628 2636
mp 2514 2577 2637
intro 2638
gen 2639
mp 1008 2508 2640
intro 2641
= 991 2248
imp 2643 83
all 2644
imp 2645 83
* 476 116
s 2647
+ 2648 1
* 477 116
= 2649 2650
imp 2651 83
all 2652
imp 2653 83
+ 2650 1
= 2655 5
imp 2656 83
all 2657
imp 2658 83
= 2649 5
imp 2660 83
all 2661
imp 2662 83
imp 2659 2663
imp 2654 2664
* 733 131
s 2666
+ 2667 1
= 2668 17
imp 2669 83
all 2670
imp 2671 83
= 2668 5
imp 2673 83
all 2674
imp 2675 83
imp 112 2676
imp 2672 2677
all 2678
* 232 5
s 152
spec 129 2681 1134
spec 2679 2680 2682
spec 2665 70 2683
+ 150 51
+ 2685 1
= 2686 2248
imp 2687 83
all 2688
imp 2689 83
= 991 2685
imp 2691 83
all 2692
imp 2693 83
+ 2647 51
= 2649 2695
imp 2696 83
all 2697
imp 2698 83
+ 2695 1
= 2700 5
imp 2701 83
all 2702
imp 2703 83
imp 2704 2663
imp 2699 2705
+ 152 51
spec 2679 2707 2682
spec 2706 2680 2708
= 2681 2707
= 990 1
imp 2711 2663
spec 114 2681 1134
spec 2712 2707 2713
* 5 116
+ 51 2715
= 1 2685
= 2685 1
+ 2715 51
* 17 131
+ 2720 1
+ 1 2720
= 2721 2722
spec 15 2715 1134
spec 2723 51 2724
= 2685 1393
* 1 131
= 449 2727
spec 66 116 1134
spec 2728 5 2729
refl 2707
law 2731
subst 2726 152 2715 2730 2732
subst 2718 2719 2716 2725 2733
subst 2717 2707 2716 2734 2732
s 2715
+ 2720 51
= 1 2737
= 2737 1
+ 2715 0
s 2740
+ 2720 0
s 2742
= 2743 197
add0 2715
law 2745
refl 2741
law 2747
subst 2744 2740 2715 2746 2748
addS 2715 0
law 2750
subst 2739 2741 2736 2749 2751
refl 2719
law 2753
subst 2738 2719 2736 2752 2754
= 990 197
refl 2681
law 2757
subst 2756 152 2715 2730 2758
subst 2711 2736 2719 2755 2759
subst 2711 2719 2716 2725 2760
subst 2711 2716 2707 2735 2761
mp 2710 2714 2762
mp 2694 2709 2763
+ 150 17
+ 2765 1
= 2766 2248
imp 2767 83
all 2768
imp 2769 83
= 2686 2765
imp 2771 83
all 2772
imp 2773 83
+ 2647 116
= 2700 2775
imp 2776 83
all 2777
imp 2778 83
+ 2775 1
= 2780 5
imp 2781 83
all 2782
imp 2783 83
imp 2784 2704
imp 2779 2785
+ 2666 51
+ 2787 1
= 2788 17
imp 2789 83
all 2790
imp 2791 83
= 2788 5
imp 2793 83
all 2794
imp 2795 83
imp 112 2796
imp 2792 2797
all 2798
+ 152 5
spec 129 2707 1134
spec 2799 2800 2801
spec 2786 2680 2802
= 151 150
imp 2804 83
all 2805
imp 2806 83
+ 2647 1
= 2808 2647
imp 2809 83
all 2810
imp 2811 83
+ 2647 5
= 2700 2813
imp 2814 83
all 2815
imp 2816 83
imp 224 2817
imp 2812 2818
+ 2666 1
= 2820 2666
imp 2821 83
all 2822
imp 2823 83
+ 2666 17
+ 2825 1
+ 2666 5
= 2826 2827
imp 2828 83
all 2829
imp 2830 83
imp 112 2831
imp 2824 2832
all 2833
v n7
* 2835 476
+ 2836 1
= 2837 116
imp 2838 83
all 2839
imp 2840 83
+ 2836 17
+ 2842 1
= 2843 139
imp 2844 83
all 2845
imp 2846 83
imp 112 2847
imp 2841 2848
all 2849
all 2850
spec 148 152 1134
spec 2851 152 2852
spec 2834 51 2853
spec 2819 5 2854
spec 96 152 1134
mp 2807 2855 2856
mp 302 2857 1134
mp 2774 2803 2858
= 2800 2680
= 2765 1
imp 2861 2784
spec 114 2800 1134
spec 2862 2680 2863
+ 5 2715
= 1 2248
= 2248 1
+ 51 116
* 2868 5
+ 51 131
* 2870 17
= 2871 1
+ 1336 152
+ 2519 150
= 2874 1
+ 5 152
+ 17 150
= 2877 25
refl 2876
law 2879
subst 2878 152 2715 2730 2880
+ 1 150
= 2874 2882
spec 56 5 1134
refl 2873
law 2885
subst 2883 1336 5 2884 2886
subst 2875 2876 2865 2881 2887
* 2870 1
+ 55 449
= 2889 2890
spec 1359 116 1360
spec 2891 5 2892
subst 2872 2873 2865 2888 2893
= 2248 1795
= 474 1
+ 116 51
+ 1 131
= 132 2898
spec 15 116 1134
spec 2899 51 2900
+ 131 51
= 1 2902
= 2902 1
+ 116 0
s 2905
+ 131 0
s 2907
= 2908 197
add0 116
law 2910
refl 2906
law 2912
subst 2909 2905 116 2911 2913
addS 116 0
law 2915
subst 2904 2906 232 2914 2916
refl 2897
law 2918
subst 2903 2897 232 2917 2919
subst 2896 2897 2868 2901 2920
refl 2680
law 2922
subst 2895 232 2868 2921 2923
subst 2867 2869 2865 2894 2924
subst 2866 2680 2865 2925 2923
+ 2715 5
spec 2723 5 2724
= 2765 42
refl 2800
law 2930
subst 2929 152 2715 2730 2931
subst 2861 2927 2865 2928 2932
subst 2861 2865 2680 2926 2933
mp 2860 2864 2934
mp 2770 2859 2935
mp 2690 2764 2936
mp 2646 2684 2937
= 1515 131
imp 2939 83
all 2940
imp 2941 83
= 2655 447
imp 2943 83
all 2944
imp 2945 83
imp 125 2946
imp 2942 2947
= 1533 476
imp 2949 83
all 2950
imp 2951 83
= 1613 567
imp 2953 83
all 2954
imp 2955 83
imp 112 2956
imp 2952 2957
all 2958
s 2835
+ 2960 1
= 2961 116
imp 2962 83
all 2963
imp 2964 83
* 2960 17
+ 2966 1
= 2967 152
imp 2968 83
all 2969
imp 2970 83
imp 112 2971
imp 2965 2972
all 2973
all 2974
spec 161 232 1134
spec 2975 17 2976
spec 2959 5 2977
spec 2948 1 2978
mp 989 2979 1134
mp 112 2980 1134
mp 2253 2938 2981
intro 2982
intro 2983
intro 2984
gen 2985
gen 2986
gen 2987
gen 2988
mp 1002 2642 2989
intro 2990
= 17 51
imp 2992 83
imp 519 971
imp 2993 2994
imp 420 2995
spec 975 5 1134
spec 2996 1 2997
mp 443 2998 1134
= 51 5
spec 1207 5 1208
mp 980 3001 1134
subst 332 5 51 1134 2299
mp 3000 3002 3003
intro 3004
mp 954 2999 3005
spec 1836 1 1837
mp 190 3007 1134
mp 191 3006 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
mp 985 2991 3014
intro 3015
spec 966 5 1193
mp 443 3017 1134
mp 954 3018 1134
mp 108 1134 3019
intro 3020
intro 3021
intro 3022
intro 3023
gen 3024
gen 3025
mp 976 3016 3026
intro 3027
= 910 172
imp 3029 83
all 3030
imp 3031 83
s 172
+ 3033 1
= 3034 904
imp 3035 83
all 3036
imp 3037 83
imp 3038 83
imp 3032 3039
imp 3040 83
imp 3041 83
all 3042
imp 3043 83
imp 951 3044
all 3045
= 910 0
imp 3047 83
all 3048
imp 3049 83
= 220 904
imp 3051 83
all 3052
imp 3053 83
imp 3054 83
imp 3050 3055
imp 3056 83
imp 3057 83
all 3058
imp 3059 83
ind 951
spec 3058 0 1134
mp 896 3062 1134
intro 3063
mp 3060 3061 3064
= 910 474
imp 3066 83
all 3067
imp 3068 83
s 474
+ 3070 1
= 3071 904
imp 3072 83
all 3073
imp 3074 83
imp 3075 83
imp 3069 3076
imp 3077 83
imp 3078 83
all 3079
imp 3080 83
imp 1068 3081
spec 947 5 1134
spec 3082 1 3083
mp 929 3084 1134
mp 945 1134 3085
intro 3086
gen 3087
mp 950 1134 3088
intro 3089
dne 3090
intro 3091
gen 3092
mp 3046 3065 3093
mp 952 3028 3094
intro 3095
= 2179 172
imp 3097 83
all 3098
imp 3099 83
s 6
* 3101 3101
= 3034 3102
imp 3103 83
all 3104
imp 3105 83
imp 3106 83
imp 3100 3107
imp 3108 83
spec 943 197 1134
* 3033 3033
= 7 3111
imp 3112 83
all 3113
imp 3114 83
imp 3115 83
imp 2192 3116
imp 3117 83
= 8 1545
imp 3119 83
all 3120
imp 3121 83
= 904 1
imp 3122 3123
imp 2192 3124
spec 218 2195 1134
spec 3125 6 3126
= 935 5
imp 3128 83
all 3129
imp 3130 83
imp 3131 83
= 8 232
imp 3133 83
all 3134
imp 3135 83
imp 3132 3136
spec 899 6 1134
spec 3137 2195 3138
mp 3039 3139 1134
mp 3100 3127 3140
mp 926 1134 1134
intro 3142
intro 3143
mp 928 1134 3144
intro 3145
dne 3146
mp 926 3141 3147
spec 917 197 1134
subst 3118 2195 6 3148 3149
mp 3109 3110 3150
intro 3151
mp 945 1134 3152
intro 3153
spec 943 1 1134
= 25 172
imp 3156 83
all 3157
imp 3158 83
imp 125 1561
imp 1057 3160
= 1860 17
imp 3162 83
all 3163
imp 3164 83
imp 112 1905
imp 3165 3166
all 3167
spec 129 1577 1134
spec 3168 5 3169
spec 3161 6 3170
mp 922 3171 2497
spec 106 5 1134
mp 3159 3172 3173
mp 3032 1134 3174
mp 3038 3175 1134
intro 3176
mp 3041 3155 3177
intro 3178
mp 945 1134 3179
intro 3180
mp 3039 3154 3181
intro 3182
dne 3183
intro 3184
gen 3185
gen 3186
mp 948 3096 3187
intro 3188
spec 96 1577 1134
mp 914 1134 3190
spec 908 1 1134
mp 908 3191 3192
intro 3193
gen 3194
mp 918 3189 3195
intro 3196
s 1577
+ 3198 388
= 3199 2195
spec 906 388 1134
+ 5 5
+ 902 3202
= 3203 1
+ 1 1577
+ 1 3205
+ 51 3206
= 1 904
* 220 220
* 1304 1304
= 3210 1
+ 220 3205
spec 1308 1 1309
spec 1307 3205 3213
* 1 220
+ 1332 3215
* 51 1304
* 5 1304
+ 3217 3218
= 3219 1
+ 220 3215
+ 1304 3218
= 3222 1305
= 3218 1
+ 52 1577
* 5 51
+ 3226 901
+ 1 901
= 3227 3228
spec 53 1 1134
refl 3225
law 3231
subst 3229 52 1 3230 3232
* 5 220
+ 3226 59
= 3234 3235
spec 74 1 1134
spec 73 51 3237
spec 3236 1 3238
subst 3224 3225 3205 3233 3239
refl 3221
law 3241
subst 3223 3215 3205 3240 3242
+ 1 3218
= 3219 3244
= 3217 1
+ 889 1336
= 3247 1
+ 51 55
+ 51 1336
= 3250 220
refl 3249
law 3252
subst 3251 55 1 2567 3253
+ 1 1336
= 3247 3255
refl 1333
law 3257
subst 3256 889 51 1322 3258
subst 3248 3249 220 3254 3259
spec 1334 1 1341
subst 3246 1333 220 3260 3261
refl 3216
law 3263
subst 3245 1332 220 3262 3264
subst 3220 3221 3212 3243 3265
spec 1359 1 1360
spec 1358 220 3267
subst 3211 3216 3212 3266 3268
subst 3211 3212 3207 3214 3269
* 220 197
* 1304 6
= 3272 1356
refl 3271
law 3274
subst 3273 197 220 2574 3275
* 1 6
= 904 3277
refl 2195
law 3279
subst 3278 197 220 2574 3280
subst 3123 3271 3209 3276 3281
subst 3123 3209 3207 3270 3282
subst 3208 2195 3207 3283 3280
+ 51 1577
+ 3285 388
+ 51 901
+ 3287 3202
= 3288 1
+ 1577 388
+ 51 3290
+ 901 3202
+ 51 3292
= 3293 220
= 3292 1
+ 1577 1
+ 1 3296
+ 901 5
+ 5 3298
= 3299 8
= 910 3228
spec 15 1577 1134
spec 3301 1 3302
refl 3297
law 3304
subst 3300 3296 3205 3303 3305
+ 901 8
+ 5 910
= 3307 3308
+ 1052 8
+ 5 1053
= 3310 3311
all 3312
spec 34 1577 1134
spec 3313 1 3314
spec 3309 1 3315
subst 3295 3297 3206 3306 3316
refl 3291
law 3318
subst 3294 3290 3206 3317 3319
+ 3287 1
+ 51 910
= 3321 3322
spec 1308 1577 1309
spec 3323 388 3324
subst 3289 3291 3207 3320 3325
+ 1 3202
= 3203 3327
= 902 1
+ 1577 51
spec 3301 51 3302
+ 901 51
= 1 3332
= 3332 1
+ 1577 0
s 3335
+ 901 0
s 3337
= 3338 197
add0 1577
law 3340
refl 3336
law 3342
subst 3339 3335 1577 3341 3343
addS 1577 0
law 3345
subst 3334 3336 3198 3344 3346
refl 3330
law 3348
subst 3333 3330 3198 3347 3349
subst 3329 3330 3285 3331 3350
refl 3199
law 3352
subst 3328 3198 3285 3351 3353
subst 3204 3286 3207 3326 3354
subst 3204 3207 2195 3284 3355
mp 3200 3201 3356
intro 3357
gen 3358
mp 909 3197 3359
intro 3360
imp 208 83
spec 472 1 1134
spec 471 5 3363
mp 3362 3364 1134
mp 190 1134 3365
intro 3366
dne 3367
intro 3368
gen 3369
gen 3370
mp 900 3361 3371
intro 3372
+ 883 0
= 3374 0
spec 886 0 1134
= 3374 1
+ 0 0
add0 0
law 3379
= 3374 1280
mul0 0
law 3382
refl 3374
law 3384
subst 3381 883 0 3383 3385
subst 3377 3378 0 3380 3386
mp 3375 3376 3387
intro 3388
mp 888 1134 3389
= 1262 889
spec 891 0 1134
= 1262 1
= 1 889
refl 889
law 3395
subst 3394 889 51 1322 3396
subst 3393 51 889 3397 1266
mp 3391 3392 3398
intro 3399
mp 893 3390 3400
intro 3401
mp 896 3373 3402
intro 3403
spec 875 1 1134
mp 867 3405 1134
subst 963 5 358 1134 1134
mp 396 3406 3407
intro 3408
intro 3409
intro 3410
gen 3411
gen 3412
mp 882 3404 3413
intro 3414
mp 869 1134 1134
intro 3416
intro 3417
mp 871 1179 3418
intro 3419
dne 3420
mp 867 3421 1134
mp 398 1134 1134
intro 3423
intro 3424
mp 400 1195 3425
intro 3426
dne 3427
mp 396 3428 1134
mp 392 3422 3429
intro 3430
intro 3431
gen 3432
mp 876 3415 3433
intro 3434
imp 359 195
+ 848 1
= 3437 17
imp 3438 83
imp 369 3439
imp 3440 83
imp 3441 83
all 3442
imp 3443 83
imp 365 3444
imp 3445 83
imp 3436 3446
imp 3447 83
imp 3448 83
all 3449
spec 310 1 1134
spec 309 358 3451
= 17 863
imp 3453 83
all 3454
imp 3455 83
imp 359 332
= 371 116
imp 3458 83
all 3459
imp 3460 83
imp 3461 83
imp 369 3462
imp 3463 83
imp 365 3464
imp 3465 83
imp 3457 3466
imp 3467 83
imp 3468 83
all 3469
imp 823 83
all 3471
imp 3472 83
spec 353 5 1134
spec 3473 358 3474
= 116 863
imp 3476 83
all 3477
imp 3478 83
= 17 849
spec 3477 5 1134
* 358 17
+ 3482 51
= 1 3483
= 3483 1
imp 359 270
+ 3482 1
= 3487 116
imp 3488 83
imp 369 3489
imp 3490 83
imp 3491 83
all 3492
imp 3493 83
imp 365 3494
imp 3495 83
imp 3486 3496
imp 3497 83
imp 359 269
* 358 116
+ 3500 1
= 3501 131
imp 3502 83
imp 369 3503
imp 3504 83
imp 3505 83
all 3506
imp 3507 83
imp 365 3508
imp 3509 83
imp 3499 3510
imp 3511 83
imp 359 312
= 371 131
imp 3514 83
all 3515
imp 3516 83
imp 3517 83
imp 369 3518
imp 3519 83
imp 365 3520
imp 3521 83
imp 3513 3522
imp 3523 83
imp 3524 3488
imp 3512 3525
= 3487 476
imp 3527 83
imp 369 3528
imp 3529 83
imp 3530 83
all 3531
imp 3532 83
imp 365 3533
imp 3534 83
imp 3486 3535
imp 3536 83
= 1 131
imp 359 3538
= 371 476
imp 3540 83
all 3541
imp 3542 83
imp 3543 83
imp 369 3544
imp 3545 83
imp 365 3546
imp 3547 83
imp 3539 3548
imp 3549 83
= 3437 131
imp 3550 3551
imp 3537 3552
all 3553
= 281 733
imp 3555 83
imp 279 3556
imp 3557 83
imp 3558 83
all 3559
imp 3560 83
imp 275 3561
imp 3562 83
imp 271 3563
imp 3564 83
= 1 476
imp 269 3566
= 315 733
imp 3568 83
all 3569
imp 3570 83
imp 3571 83
imp 254 3572
imp 3573 83
imp 275 3574
imp 3575 83
imp 3567 3576
imp 3577 83
= 255 476
imp 3578 3579
imp 3565 3580
all 3581
all 3582
spec 541 17 1134
spec 3583 358 3584
spec 3554 5 3585
spec 3526 1 3586
mp 3498 3587 1134
mp 3468 3588 1134
= 3483 3487
imp 3524 383
= 116 388
imp 3592 83
all 3593
imp 3594 83
imp 3595 83
all 3591
imp 3596 3597
imp 3597 3596
imp 3599 83
imp 3598 3600
spec 846 17 1134
mp 3598 1134 1134
intro 3603
intro 3604
mp 3601 3602 3605
intro 3606
dne 3607
mp 3596 3608 1134
spec 3591 1 3609
mp 3468 3610 1134
subst 360 1 51 3611 1168
refl 849
law 3613
subst 3590 51 1 3612 3614
subst 3485 3437 17 3589 3615
subst 3484 849 17 3616 3614
mp 3480 3481 3617
intro 3618
mp 3479 1134 3619
intro 3620
gen 3621
mp 3470 3475 3622
intro 3623
dne 3624
mp 3456 1134 3625
intro 3626
gen 3627
mp 3450 3452 3628
intro 3629
dne 3630
intro 3631
mp 868 1134 3632
= 17 388
imp 3634 83
all 3635
imp 3636 83
imp 3637 83
subst 332 5 863 1134 2299
spec 861 1 1134
subst 839 863 5 3639 3640
mp 3638 1134 3641
intro 3642
gen 3643
mp 866 1134 3644
intro 3645
dne 3646
intro 3647
mp 869 3633 3648
intro 3649
gen 3650
mp 873 3435 3651
intro 3652
spec 855 1 1134
imp 860 854
imp 854 860
imp 3656 83
imp 3655 3657
spec 401 863 1134
mp 3655 1134 1134
intro 3660
intro 3661
mp 3658 3659 3662
intro 3663
dne 3664
mp 860 3665 1134
mp 854 3654 3666
intro 3667
gen 3668
mp 862 3653 3669
intro 3670
= 370 3483
imp 3672 83
spec 852 5 1134
spec 3673 1 3674
mp 850 3675 1134
mp 83 1134 3676
intro 3677
gen 3678
mp 852 1134 3679
intro 3680
dne 3681
intro 3682
gen 3683
mp 856 3671 3684
intro 3685
s 3483
+ 3687 1
= 3688 3483
imp 3689 83
all 3690
imp 3691 83
spec 185 849 1134
+ 3483 1
= 3694 3483
imp 3695 83
all 3696
imp 3697 83
+ 3500 51
s 3699
+ 3700 1
= 3701 3699
imp 3702 83
all 3703
imp 3704 83
+ 3699 1
= 3706 5
imp 3707 83
all 3708
imp 3709 83
= 3701 5
imp 3711 83
all 3712
imp 3713 83
imp 3710 3714
imp 3705 3715
* 358 131
+ 3717 51
s 3718
+ 3719 1
= 3720 17
imp 3721 83
all 3722
imp 3723 83
= 3720 5
imp 3725 83
all 3726
imp 3727 83
imp 112 3728
imp 3724 3729
all 3730
s 849
spec 129 3732 1134
spec 3731 849 3733
spec 3716 849 3734
* 358 172
+ 3736 1
= 3737 3483
imp 3738 83
all 3739
imp 3740 83
= 3688 3736
imp 3742 83
all 3743
imp 3744 83
* 358 232
= 3701 3746
imp 3747 83
all 3748
imp 3749 83
+ 3746 1
= 3751 5
imp 3752 83
all 3753
imp 3754 83
imp 3755 3714
imp 3750 3756
* 358 6
spec 3731 3758 3733
spec 3757 849 3759
= 3732 3758
= 3687 1
imp 3762 3714
spec 114 3732 1134
spec 3763 3758 3764
+ 51 3202
+ 51 3766
= 1 3736
= 3736 1
* 1259 1304
+ 51 17
* 1259 3771
= 3772 1
+ 1304 1304
+ 3771 3771
= 3775 1
+ 5 1304
+ 51 3777
+ 17 3771
+ 51 3779
= 3780 220
+ 17 220
+ 51 25
= 3782 3783
+ 116 8
+ 5 117
= 3785 3786
all 3787
spec 34 5 1134
spec 3788 51 3789
spec 3784 5 3790
refl 3778
law 3792
subst 3781 3777 3766 3791 3793
+ 3771 1
= 3795 3783
spec 1308 5 1309
spec 3796 1304 3797
subst 3776 3778 3767 3794 3798
+ 3217 3217
* 51 3771
+ 3801 3801
= 3802 1
+ 1304 3217
+ 3771 3801
= 3805 3795
= 3801 1
+ 889 2519
= 3808 1
+ 51 2519
= 3810 220
refl 3250
law 3812
subst 3811 1336 5 2884 3813
+ 1 2519
= 3808 3815
refl 3247
law 3817
subst 3816 889 51 1322 3818
subst 3809 3250 1304 3814 3819
spec 1334 5 1341
subst 3807 3247 1304 3820 3821
refl 3804
law 3823
subst 3806 3217 1304 3822 3824
+ 1 3801
= 3802 3826
refl 3800
law 3828
subst 3827 3217 1304 3822 3829
subst 3803 3804 3774 3825 3830
spec 1355 1304 1361
subst 3773 3800 3774 3831 3832
subst 3773 3774 3767 3799 3833
* 1259 6
* 1259 172
= 3836 1353
= 172 1
= 25 42
spec 15 5 1134
spec 3839 51 3840
+ 17 51
= 1 3842
= 3842 1
+ 17 0
s 3845
= 3846 197
add0 5
law 3848
refl 2553
law 3850
subst 3847 2552 5 3849 3851
addS 5 0
law 3853
subst 3844 2553 6 3852 3854
refl 2548
law 3856
subst 3843 2548 6 3855 3857
subst 3838 2548 1304 3841 3858
refl 3835
law 3860
subst 3837 6 1304 3859 3861
* 1 172
= 3736 3863
refl 3758
law 3865
subst 3864 358 1259 1275 3866
subst 3769 3835 3770 3862 3867
subst 3769 3770 3767 3834 3868
subst 3768 3758 3767 3869 3866
+ 3766 51
+ 17 17
+ 51 3872
+ 3873 51
= 3874 1
+ 3202 51
+ 51 3876
+ 3872 51
+ 51 3878
= 3879 220
= 3878 1
+ 5 2548
+ 17 3842
= 3883 25
refl 3882
law 3885
subst 3884 2548 1304 3841 3886
+ 3872 1
+ 17 25
= 3888 3889
= 163 3785
all 3891
spec 23 5 1134
spec 3892 5 3893
spec 3890 51 3894
subst 3881 3882 3777 3887 3895
subst 3881 3777 3766 3791 3896
refl 3877
law 3898
subst 3880 3876 3766 3897 3899
+ 3873 1
+ 51 3888
= 3901 3902
spec 1308 3202 1309
spec 3903 51 3904
subst 3875 3877 3767 3900 3905
s 3766
= 1 3874
+ 3766 0
s 3909
+ 3873 0
s 3911
= 3912 197
add0 3766
law 3914
refl 3910
law 3916
subst 3913 3909 3766 3915 3917
addS 3766 0
law 3919
subst 3875 3910 3907 3918 3920
refl 3871
law 3922
subst 3908 3871 3907 3921 3923
= 3687 197
= 3483 1393
= 3482 1
* 1259 5
* 1259 17
= 3929 1
+ 1336 1336
+ 2519 2519
= 3932 1
+ 5 1336
+ 17 2519
= 3935 25
refl 3934
law 3937
subst 3936 1336 5 2884 3938
= 3932 3815
refl 3931
law 3941
subst 3940 1336 5 2884 3942
subst 3933 3934 3202 3939 3943
spec 1355 5 1361
subst 3930 3931 3202 3944 3945
= 3482 1795
refl 848
law 3948
subst 3947 358 1259 1275 3949
subst 3927 3928 3202 3946 3950
subst 3926 848 3202 3951 3614
subst 3485 3876 3766 3897 3952
refl 3732
law 3954
subst 3925 849 3766 3953 3955
subst 3762 3907 3871 3924 3956
subst 3762 3871 3767 3906 3957
subst 3762 3767 3758 3870 3958
mp 3761 3765 3959
mp 3745 3760 3960
= 3437 3483
imp 3962 83
all 3963
imp 3964 83
= 3737 848
imp 3966 83
all 3967
imp 3968 83
= 3751 3482
imp 3970 83
all 3971
imp 3972 83
= 3487 5
imp 3974 83
all 3975
imp 3976 83
imp 3977 3755
imp 3973 3978
* 358 474
+ 3980 1
= 3981 17
imp 3982 83
all 3983
imp 3984 83
= 3981 5
imp 3986 83
all 3987
imp 3988 83
imp 112 3989
imp 3985 3990
all 3991
spec 129 3758 1134
spec 3992 370 3993
spec 3979 849 3994
= 3751 848
imp 3996 83
all 3997
imp 3998 83
imp 1492 3999
imp 1110 4000
= 3487 848
imp 4002 83
all 4003
imp 4004 83
imp 112 4005
imp 1110 4006
all 4007
= 3487 152
imp 4009 83
all 4010
imp 4011 83
imp 112 4012
imp 1701 4013
all 4014
all 4015
spec 161 358 1134
spec 4016 358 4017
spec 4008 6 4018
spec 4001 1 4019
spec 96 358 1134
mp 1110 4020 4021
mp 190 4022 3365
mp 3969 3995 4023
= 848 1
imp 4025 3977
spec 114 370 1134
spec 4026 849 4027
mp 850 4028 1134
mp 3965 4024 4029
mp 3741 3961 4030
mp 3692 3735 4031
spec 96 849 1134
mp 3698 4032 4033
mp 3692 3693 4034
mp 83 1134 4035
intro 4036
s 3482
+ 4038 1
= 4039 3482
imp 4040 83
all 4041
imp 4042 83
spec 185 848 1134
= 3487 3482
imp 4045 83
all 4046
imp 4047 83
s 3500
+ 4049 1
= 4050 3500
imp 4051 83
all 4052
imp 4053 83
= 3501 5
imp 4055 83
all 4056
imp 4057 83
= 4050 5
imp 4059 83
all 4060
imp 4061 83
imp 4058 4062
imp 4054 4063
s 3717
+ 4065 1
= 4066 17
imp 4067 83
all 4068
imp 4069 83
= 4066 5
imp 4071 83
all 4072
imp 4073 83
imp 112 4074
imp 4070 4075
all 4076
s 848
spec 129 4078 1134
spec 4077 848 4079
spec 4064 848 4080
= 3437 3482
imp 4082 83
all 4083
imp 4084 83
= 4039 848
imp 4086 83
all 4087
imp 4088 83
= 4050 3482
imp 4090 83
all 4091
imp 4092 83
imp 3977 4062
imp 4093 4094
spec 4077 370 4079
spec 4095 848 4096
= 4078 370
= 4038 1
imp 4099 4062
spec 114 4078 1134
spec 4100 370 4101
= 1 848
refl 370
law 4104
subst 4103 370 849 1134 4105
subst 3484 849 3766 3953 3614
s 3202
= 1 3878
+ 3202 0
s 4110
+ 3872 0
s 4112
= 4113 197
add0 3202
law 4115
refl 4111
law 4117
subst 4114 4110 3202 4116 4118
addS 3202 0
law 4120
subst 3881 4111 4108 4119 4121
refl 3876
law 4123
subst 4109 3876 4108 4122 4124
= 4038 197
refl 4078
law 4127
subst 4126 848 3202 3951 4128
subst 4099 4108 3876 4125 4129
subst 4099 3876 3766 3897 4130
subst 4099 3766 849 4107 4131
subst 4099 849 370 4106 4132
mp 4098 4102 4133
mp 4089 4097 4134
spec 4008 1 4018
spec 4007 5 4136
mp 1110 4137 4021
mp 208 4138 1134
mp 4085 4135 4139
mp 4043 4081 4140
spec 96 848 1134
mp 4048 4141 4142
mp 4043 4044 4143
mp 83 1134 4144
intro 4145
mp 3362 4037 4146
intro 4147
dne 4148
intro 4149
gen 4150
gen 4151
mp 853 3686 4152
intro 4153
imp 3468 384
spec 386 5 1134
spec 4155 1 4156
mp 382 4157 1134
= 370 17
imp 4159 83
all 4160
imp 4161 83
imp 3637 4162
imp 4162 3637
imp 4164 83
imp 4163 4165
spec 401 5 1134
mp 4164 1134 1134
intro 4168
intro 4169
mp 4166 4167 4170
intro 4171
dne 4172
imp 195 4162
imp 4162 195
imp 4175 83
imp 4174 4176
= 370 116
imp 4178 83
all 4179
imp 4180 83
imp 195 4181
imp 4181 195
imp 4183 83
imp 4182 4184
imp 4185 83
imp 3468 4186
= 70 131
imp 4188 83
all 4189
imp 4190 83
imp 195 4191
imp 4191 195
imp 4193 83
imp 4192 4194
imp 4195 83
imp 823 4196
all 4197
spec 801 5 1134
spec 4198 358 4199
spec 4187 1 4200
mp 382 4201 1134
mp 4174 1134 1134
intro 4203
intro 4204
mp 4177 4202 4205
intro 4206
dne 4207
mp 195 4208 1134
mp 4162 4173 4209
mp 3637 1134 4210
intro 4211
mp 196 4158 4212
intro 4213
gen 4214
intro 4215
mp 842 1134 4216
imp 382 83
all 4218
spec 353 1 1134
spec 352 358 4220
= 0 51
= 220 51
imp 4223 83
all 4224
imp 4225 83
spec 1807 51 1808
spec 230 0 1134
mp 4226 4227 4228
imp 3468 383
spec 4230 1 1134
mp 382 4231 1134
imp 3468 195
all 4233
imp 3637 4234
imp 4234 3637
imp 4236 83
imp 4235 4237
spec 837 5 1134
mp 4235 1134 1134
intro 4240
intro 4241
mp 4238 4239 4242
intro 4243
dne 4244
mp 3637 4245 1134
spec 4233 1 4246
mp 382 4247 1134
subst 360 1 0 4248 1168
subst 1779 1 51 4232 4249
mp 4222 4229 4250
mp 83 1134 4251
intro 4252
gen 4253
mp 4219 4221 4254
intro 4255
dne 4256
intro 4257
intro 4258
mp 843 4217 4259
intro 4260
gen 4261
mp 847 4154 4262
intro 4263
+ 17 848
+ 0 370
= 4265 4266
imp 4267 83
all 4268
imp 4269 83
imp 4270 83
all 4271
imp 4272 83
+ 116 69
+ 0 70
= 4274 4275
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
imp 349 195
all 4283
imp 224 4284
imp 4282 4285
spec 829 1 1134
spec 828 0 4287
spec 4286 358 4288
imp 396 4273
spec 599 358 1134
spec 4290 1 4291
mp 396 4292 1202
mp 4273 4289 4293
= 1259 358
spec 363 51 1134
mp 4295 4296 1276
intro 4297
mp 365 4294 4298
intro 4299
mp 833 1134 4300
imp 4273 396
spec 445 358 1134
spec 4302 1 4303
+ 116 848
= 4305 4266
imp 4306 83
all 4307
imp 4308 83
imp 4309 83
all 4310
imp 4311 83
+ 131 848
+ 17 370
= 4313 4314
imp 4315 83
all 4316
imp 4317 83
imp 4318 83
all 4319
imp 4320 83
spec 4233 1 1134
mp 382 4322 1134
+ 116 370
= 4265 4324
imp 4325 83
all 4326
imp 4327 83
imp 4328 83
all 4329
imp 4330 83
= 4305 4314
imp 4332 83
all 4333
imp 4334 83
imp 4335 83
all 4336
imp 4337 83
imp 4338 4331
all 4339
spec 469 358 1134
spec 4340 1 4341
spec 4339 5 4342
+ 131 370
= 4265 4344
imp 4345 83
all 4346
imp 4347 83
imp 4348 83
all 4349
imp 4350 83
imp 3468 4351
+ 476 314
= 431 4353
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
imp 823 4360
all 4361
spec 553 5 1134
spec 4362 358 4363
spec 4352 1 4364
mp 382 4365 1134
mp 4331 4343 4366
subst 4321 1 0 4323 4367
mp 4312 1134 4368
intro 4369
gen 4370
mp 4219 4221 4371
intro 4372
dne 4373
mp 4273 4304 4374
mp 396 3428 4375
intro 4376
mp 834 4301 4377
intro 4378
gen 4379
mp 838 4264 4380
intro 4381
= 173 131
imp 4383 83
all 4384
imp 4385 83
imp 279 108
imp 4386 4387
imp 656 4388
all 4389
spec 646 5 1134
spec 4390 1 4391
spec 644 17 4392
+ 476 152
= 4394 543
imp 4395 83
all 4396
imp 4397 83
imp 4398 83
all 4399
imp 4400 83
+ 733 449
= 448 4402
imp 4403 83
all 4404
imp 4405 83
imp 4406 83
all 4407
imp 4408 83
+ 733 447
= 4410 450
imp 4411 83
all 4412
imp 4413 83
imp 4414 83
all 4415
imp 4416 83
imp 4417 457
imp 4409 4418
+ 131 734
+ 116 736
= 4420 4421
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
+ 116 734
+ 17 736
= 4429 4430
imp 4431 83
all 4432
imp 4433 83
imp 4434 83
all 4435
imp 4436 83
= 4420 4430
imp 4438 83
all 4439
imp 4440 83
imp 4441 83
all 4442
imp 4443 83
imp 4437 4444
imp 4428 4445
all 4446
all 4447
spec 668 5 1134
spec 4448 1 4449
spec 666 116 4450
spec 4419 17 4451
imp 269 3538
= 315 476
imp 4454 83
all 4455
imp 4456 83
imp 4457 83
imp 254 4458
imp 4459 83
imp 275 4460
imp 4461 83
imp 4453 4462
imp 4463 83
= 458 4402
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
all 4469
imp 4470 83
imp 4464 4471
imp 270 3566
= 338 733
imp 4474 83
all 4475
imp 4476 83
imp 4477 83
imp 337 4478
imp 4479 83
imp 302 4480
imp 4481 83
imp 4473 4482
imp 4483 83
+ 2835 314
= 431 4485
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
all 4490
imp 4491 83
imp 4484 4492
all 4493
spec 553 116 1134
spec 4494 5 4495
spec 4472 1 4496
mp 823 4497 1134
mp 4360 4452 4498
mp 4401 4499 1134
mp 550 4393 4500
mp 820 1134 1134
intro 4502
intro 4503
mp 822 1134 4504
intro 4505
dne 4506
= 220 232
imp 4508 83
all 4509
imp 4510 83
= 220 474
imp 4512 83
all 4513
imp 4514 83
imp 1588 224
imp 4515 4516
spec 1814 172 1815
spec 4517 5 4518
= 2 116
imp 4520 83
all 4521
imp 4522 83
imp 101 230
spec 179 0 1134
spec 4524 17 4525
spec 101 17 1134
mp 4523 4526 4527
mp 4511 4519 4528
mp 1629 4529 1134
mp 302 4507 4530
mp 818 4531 2115
intro 4532
dne 4533
mp 337 4501 4534
mp 1629 4535 1134
intro 4536
gen 4537
intro 4538
intro 4539
gen 4540
gen 4541
gen 4542
mp 830 4382 4543
intro 4544
+ 131 152
= 4546 432
imp 4547 83
all 4548
imp 4549 83
imp 4550 83
all 4551
imp 4552 83
+ 0 449
= 458 4554
imp 4555 83
all 4556
imp 4557 83
imp 4558 83
all 4559
imp 4560 83
imp 4561 420
spec 445 5 1134
spec 4562 17 4563
+ 476 447
= 4565 450
imp 4566 83
all 4567
imp 4568 83
imp 4569 83
all 4570
imp 4571 83
+ 17 567
= 4573 580
imp 4574 83
all 4575
imp 4576 83
imp 4577 83
all 4578
imp 4579 83
imp 656 4580
all 4581
spec 469 5 1134
spec 4582 1 4583
spec 467 17 4584
+ 476 449
= 458 4586
imp 4587 83
all 4588
imp 4589 83
imp 4590 83
all 4591
imp 4592 83
imp 326 4593
imp 270 3538
= 338 476
imp 4596 83
all 4597
imp 4598 83
imp 4599 83
imp 337 4600
imp 4601 83
imp 302 4602
imp 4603 83
imp 4595 4604
imp 4605 83
+ 733 314
= 431 4607
imp 4608 83
all 4609
imp 4610 83
imp 4611 83
all 4612
imp 4613 83
imp 4606 4614
all 4615
spec 553 17 1134
spec 4616 5 4617
spec 4594 1 4618
mp 349 4619 1134
mp 550 4585 4620
subst 4572 1 0 1134 4621
mp 4553 4564 4622
intro 4623
mp 794 1134 4624
imp 269 195
= 315 0
imp 4627 83
all 4628
imp 4629 83
imp 4630 83
imp 254 4631
imp 4632 83
imp 275 4633
imp 4634 83
imp 4626 4635
imp 4636 83
imp 4637 83
all 4638
imp 786 83
all 4640
imp 4641 83
spec 353 0 1134
spec 4642 5 4643
= 116 0
imp 4645 195
= 220 131
imp 4647 83
all 4648
imp 4649 83
+ 449 5
= 4651 0
imp 4652 83
all 4653
imp 4654 83
imp 4655 83
imp 279 4656
imp 4657 83
imp 4650 4658
imp 4659 83
imp 4646 4660
imp 4661 83
imp 4662 195
spec 788 17 1134
spec 4663 1 4664
mp 4637 4665 1134
= 4565 4554
imp 4667 83
all 4668
imp 4669 83
imp 4670 83
all 4671
imp 4672 83
imp 4673 108
imp 108 4673
imp 4675 83
imp 4674 4676
= 17 131
imp 4645 4678
+ 449 116
= 4680 476
imp 4681 83
all 4682
imp 4683 83
imp 4684 83
imp 2238 4685
imp 4686 83
imp 4650 4687
imp 4688 83
imp 4679 4689
imp 4690 83
+ 733 567
+ 0 570
= 4692 4693
imp 4694 83
all 4695
imp 4696 83
imp 4697 83
all 4698
imp 4699 83
imp 4700 518
imp 518 4700
imp 4702 83
imp 4701 4703
imp 4704 83
imp 4662 4705
imp 4691 4706
= 5 476
imp 697 4708
= 708 733
imp 4710 83
all 4711
imp 4712 83
imp 4713 83
imp 707 4714
imp 4715 83
imp 703 4716
imp 4717 83
imp 4709 4718
imp 4719 83
imp 697 195
= 721 0
imp 4722 83
all 4723
imp 4724 83
imp 4725 83
imp 511 4726
imp 4727 83
imp 703 4728
imp 4729 83
imp 4721 4730
imp 4731 83
+ 2835 734
+ 0 736
= 4733 4734
imp 4735 83
all 4736
imp 4737 83
imp 4738 83
all 4739
imp 4740 83
imp 4741 108
imp 108 4741
imp 4743 83
imp 4742 4744
imp 4745 83
imp 4732 4746
imp 4720 4747
all 4748
= 476 0
= 5 733
imp 4750 4751
= 220 733
imp 4753 83
all 4754
imp 4755 83
= 173 733
imp 4757 83
all 4758
imp 4759 83
+ 736 17
= 4761 2835
imp 4762 83
all 4763
imp 4764 83
imp 4765 83
imp 4760 4766
imp 4767 83
imp 4756 4768
imp 4769 83
imp 4752 4770
imp 4771 83
imp 4750 332
= 7 733
imp 4774 83
all 4775
imp 4776 83
+ 736 5
= 4778 116
imp 4779 83
all 4780
imp 4781 83
imp 4782 83
imp 4777 4783
imp 4784 83
imp 4756 4785
imp 4786 83
imp 4773 4787
imp 4788 83
v n8
* 2835 5
+ 4790 4791
* 2835 1
+ 131 4793
= 4792 4794
imp 4795 83
all 4796
imp 4797 83
imp 4798 83
all 4799
imp 4800 83
imp 4801 108
imp 108 4801
imp 4803 83
imp 4802 4804
imp 4805 83
imp 4789 4806
imp 4772 4807
all 4808
all 4809
= 733 0
imp 4811 698
= 220 2835
imp 4813 83
all 4814
imp 4815 83
= 173 2835
imp 4817 83
all 4818
imp 4819 83
+ 4793 17
= 4821 131
imp 4822 83
all 4823
imp 4824 83
imp 4825 83
imp 4820 4826
imp 4827 83
imp 4816 4828
imp 4829 83
imp 4812 4830
imp 4831 83
imp 4811 332
= 7 2835
imp 4834 83
all 4835
imp 4836 83
+ 4793 5
= 4838 116
imp 4839 83
all 4840
imp 4841 83
imp 4842 83
imp 4837 4843
imp 4844 83
imp 4816 4845
imp 4846 83
imp 4833 4847
imp 4848 83
* 4790 5
+ 476 4850
* 4790 1
+ 131 4852
= 4851 4853
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
all 4858
imp 4859 83
imp 4860 108
imp 108 4860
imp 4862 83
imp 4861 4863
imp 4864 83
imp 4849 4865
imp 4832 4866
all 4867
all 4868
all 4869
spec 755 17 1134
spec 4870 116 4871
spec 4810 0 4872
spec 4749 5 4873
spec 4707 1 4874
mp 769 4875 1134
mp 4637 4876 1134
mp 4674 1134 1134
intro 4878
intro 4879
mp 4677 4877 4880
intro 4881
dne 4882
= 314 131
imp 4884 83
all 4885
imp 4886 83
= 449 5
imp 4888 83
all 4889
imp 4890 83
= 4573 4693
imp 4892 83
all 4893
imp 4894 83
imp 4895 83
all 4896
imp 4897 83
imp 4891 4898
spec 599 17 1134
spec 4899 116 4900
mp 4887 4901 1134
mp 4673 4883 4902
subst 518 1 0 4666 4903
mp 270 1134 4904
intro 4905
gen 4906
mp 4639 4644 4907
intro 4908
dne 4909
intro 4910
mp 795 4625 4911
intro 4912
intro 4913
gen 4914
gen 4915
gen 4916
mp 802 4545 4917
intro 4918
= 0 0
imp 270 4920
+ 70 0
= 4922 0
imp 4923 83
all 4924
imp 4925 83
imp 4926 83
imp 302 4927
imp 4928 83
imp 302 4929
imp 4930 83
imp 4921 4931
imp 4932 83
= 758 0
imp 4934 83
all 4935
imp 4936 83
imp 4937 83
imp 641 4938
imp 4939 83
imp 275 4940
imp 4941 83
imp 271 4942
imp 4943 83
imp 4637 108
imp 4944 4945
imp 4645 270
+ 449 17
= 4948 0
imp 4949 83
all 4950
imp 4951 83
imp 4952 83
imp 4386 4953
imp 4954 83
imp 4650 4955
imp 4956 83
imp 4947 4957
imp 4958 83
imp 4662 108
imp 4959 4960
all 4961
all 4946
all 4963
spec 774 0 1134
spec 4964 5 4965
spec 4962 1 4966
spec 4946 0 4967
mp 786 4968 1134
intro 1829
mp 4921 1134 4970
mp 302 1134 1134
* 5 0
+ 4973 0
= 4974 0
spec 4924 0 1134
* 17 0
+ 4977 0
= 4978 1
= 4978 1280
mul0 5
law 4981
refl 4974
law 4983
subst 4980 4973 0 4982 4984
subst 4979 3378 0 3380 4985
mp 4975 4976 4986
intro 4987
mp 4926 4972 4988
intro 4989
intro 4990
mp 4930 4971 4991
intro 4992
mp 4933 4969 4993
intro 4994
gen 4995
gen 4996
mp 789 4919 4997
intro 4998
imp 2238 760
imp 5000 83
= 4948 476
imp 5002 83
all 5003
imp 5004 83
imp 5005 83
imp 4386 5006
imp 5007 83
= 116 17
imp 501 5003
imp 5010 83
imp 5009 83
imp 108 5012
= 475 476
imp 5014 83
all 5015
imp 5016 83
+ 447 116
= 5018 476
imp 5019 83
imp 5017 5020
imp 5021 83
= 1515 733
imp 5023 83
all 5024
imp 5025 83
+ 1958 131
= 5027 733
imp 5028 83
imp 5026 5029
imp 5030 83
+ 567 1
= 5032 733
imp 5033 83
imp 4777 5034
imp 5035 83
= 131 1
imp 5037 83
imp 37 5038
imp 5039 83
imp 5036 5040
imp 5031 5041
= 1533 2835
imp 5043 83
all 5044
imp 5045 83
* 733 116
+ 5047 476
= 5048 2835
imp 5049 83
imp 5046 5050
imp 5051 83
+ 734 1
= 5053 2835
imp 5054 83
imp 4837 5055
imp 5056 83
= 476 1
imp 5058 83
imp 517 5059
imp 5060 83
imp 5057 5061
imp 5052 5062
all 5063
= 497 4790
imp 5065 83
all 5066
imp 5067 83
* 2835 131
+ 5069 17
= 5070 4790
imp 5071 83
imp 5068 5072
imp 5073 83
= 7 4790
imp 5075 83
all 5076
imp 5077 83
+ 4791 1
= 5079 4790
imp 5080 83
imp 5078 5081
imp 5082 83
= 131 5
imp 5084 519
imp 5085 83
imp 5083 5086
imp 5074 5087
all 5088
all 5089
v n9
= 497 5091
imp 5092 83
all 5093
imp 5094 83
* 4790 116
+ 5096 17
= 5097 5091
imp 5098 83
imp 5095 5099
imp 5100 83
= 7 5091
imp 5102 83
all 5103
imp 5104 83
+ 4850 1
= 5106 5091
imp 5107 83
imp 5105 5108
imp 5109 83
imp 5110 521
imp 5101 5111
all 5112
all 5113
all 5114
v n10
= 503 5116
imp 5117 83
imp 501 5118
imp 5119 83
= 512 5116
imp 5121 83
imp 511 5122
imp 5123 83
imp 5124 521
imp 5120 5125
all 5126
all 5127
all 5128
all 5129
spec 528 476 1134
spec 5130 131 5131
spec 5115 5 5132
spec 5090 116 5133
spec 5064 1 5134
spec 5042 17 5135
mp 5022 5136 1134
mp 5011 5137 1134
mp 5009 1134 1134
intro 5139
intro 5140
mp 5013 5138 5141
intro 5142
dne 5143
intro 5144
mp 501 1134 1134
mp 5002 5146 1134
intro 5147
mp 5011 5145 5148
mp 5009 1134 5149
intro 5150
gen 5151
mp 5004 1134 5152
intro 5153
dne 5154
intro 5155
mp 5005 1134 1134
intro 5157
intro 5158
mp 5007 1134 5159
intro 5160
dne 5161
mp 5005 5156 5162
intro 5163
mp 4386 1134 1134
intro 5165
intro 5166
mp 5007 1134 5167
intro 5168
dne 5169
mp 4386 5164 5170
intro 5171
= 5 131
imp 4645 5173
imp 4650 5008
imp 5175 83
imp 5174 5176
mp 5175 1134 1134
intro 5178
intro 5179
mp 5177 1134 5180
intro 5181
dne 5182
= 0 116
imp 5184 83
= 2 131
imp 5186 83
all 5187
imp 5188 83
spec 1782 116 1783
spec 101 116 1134
mp 5189 5190 5191
subst 195 0 116 1134 1829
mp 4645 1134 5193
intro 5194
mp 5185 5192 5195
mp 4650 5183 5196
mp 5008 5172 5197
intro 5198
mp 2238 1134 1134
mp 759 5200 1134
intro 5201
mp 5001 5199 5202
mp 37 1134 5203
intro 5204
gen 5205
mp 761 1134 5206
intro 5207
dne 5208
intro 5209
mp 762 1134 1134
intro 5211
intro 5212
mp 764 1134 5213
intro 5214
dne 5215
mp 762 5210 5216
intro 5217
mp 641 1134 1134
intro 5219
intro 5220
mp 764 1134 5221
intro 5222
dne 5223
mp 641 5218 5224
intro 5225
mp 766 1134 1134
intro 5227
intro 5228
mp 768 1134 5229
intro 5230
dne 5231
imp 1806 83
spec 1782 17 1783
mp 4523 5234 4527
subst 195 0 17 1134 1829
mp 269 1134 5236
intro 5237
mp 5233 5235 5238
mp 275 5232 5239
mp 765 5226 5240
mp 108 1134 5241
intro 5242
mp 313 1134 1134
intro 5244
intro 5245
mp 325 1134 5246
intro 5247
dne 5248
mp 269 5249 1134
subst 360 1 116 5250 1168
mp 757 1134 1134
intro 5252
intro 5253
mp 768 1134 5254
intro 5255
dne 5256
mp 269 5257 1134
subst 518 116 1 5251 5258
mp 108 1134 5259
intro 5260
mp 1787 5243 5261
intro 5262
dne 5263
intro 5264
intro 5265
gen 5266
gen 5267
gen 5268
gen 5269
mp 775 4999 5270
intro 5271
imp 697 83
+ 131 4791
+ 17 4793
= 5274 5275
imp 5276 83
all 5277
imp 5278 83
imp 5279 83
all 5280
imp 5281 83
= 497 733
imp 5283 83
all 5284
imp 5285 83
imp 4777 518
imp 5286 5287
imp 5282 5288
+ 116 4850
+ 17 4852
= 5290 5291
imp 5292 83
all 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
imp 4837 108
imp 4820 5299
imp 5298 5300
all 5301
spec 646 131 1134
spec 5302 5 5303
spec 5289 1 5304
= 735 4430
imp 5306 83
all 5307
imp 5308 83
imp 5309 83
all 5310
imp 5311 83
+ 476 736
= 4429 5313
imp 5314 83
all 5315
imp 5316 83
imp 5317 83
all 5318
imp 5319 83
+ 733 4793
= 5274 5321
imp 5322 83
all 5323
imp 5324 83
imp 5325 83
all 5326
imp 5327 83
+ 733 4791
= 5329 5275
imp 5330 83
all 5331
imp 5332 83
imp 5333 83
all 5334
imp 5335 83
imp 5336 5282
imp 5328 5337
+ 116 4852
= 4851 5339
imp 5340 83
all 5341
imp 5342 83
imp 5343 83
all 5344
imp 5345 83
= 4851 5291
imp 5347 83
all 5348
imp 5349 83
imp 5350 83
all 5351
imp 5352 83
imp 5298 5353
imp 5346 5354
all 5355
* 5091 5
+ 131 5357
* 5091 1
+ 116 5359
= 5358 5360
imp 5361 83
all 5362
imp 5363 83
imp 5364 83
all 5365
imp 5366 83
+ 116 5357
+ 17 5359
= 5368 5369
imp 5370 83
all 5371
imp 5372 83
imp 5373 83
all 5374
imp 5375 83
= 5358 5369
imp 5377 83
all 5378
imp 5379 83
imp 5380 83
all 5381
imp 5382 83
imp 5376 5383
imp 5367 5384
all 5385
all 5386
spec 668 131 1134
spec 5387 5 5388
spec 5356 116 5389
spec 5338 1 5390
imp 4750 3538
= 4778 476
imp 5393 83
all 5394
imp 5395 83
imp 5396 83
imp 4777 5397
imp 5398 83
imp 4756 5399
imp 5400 83
imp 5392 5401
imp 5402 83
+ 17 4791
= 5404 5321
imp 5405 83
all 5406
imp 5407 83
imp 5408 83
all 5409
imp 5410 83
imp 5403 5411
spec 4494 131 4495
spec 5412 5 5413
mp 719 5414 1134
mp 5320 5391 5415
+ 476 4793
= 5329 5417
imp 5418 83
all 5419
imp 5420 83
imp 5421 83
all 5422
imp 5423 83
+ 476 4791
= 5425 5275
imp 5426 83
all 5427
imp 5428 83
imp 5429 83
all 5430
imp 5431 83
imp 5432 5336
imp 5424 5433
+ 2835 4850
= 5435 5339
imp 5436 83
all 5437
imp 5438 83
imp 5439 83
all 5440
imp 5441 83
= 5435 5291
imp 5443 83
all 5444
imp 5445 83
imp 5446 83
all 5447
imp 5448 83
imp 5298 5449
imp 5442 5450
all 5451
spec 5387 116 5388
spec 5452 17 5453
spec 5434 1 5454
mp 744 5455 1134
+ 17 734
= 5457 737
imp 5458 83
all 5459
imp 5460 83
imp 5461 83
all 5462
imp 5463 83
+ 116 4791
= 5465 5275
imp 5466 83
all 5467
imp 5468 83
imp 5469 83
all 5470
imp 5471 83
+ 116 4793
= 5404 5473
imp 5474 83
all 5475
imp 5476 83
imp 5477 83
all 5478
imp 5479 83
imp 5472 5480
+ 17 4850
= 5482 5339
imp 5483 83
all 5484
imp 5485 83
imp 5486 83
all 5487
imp 5488 83
imp 5298 5489
all 5490
spec 469 131 1134
spec 5491 1 5492
spec 5481 17 5493
imp 4750 312
= 4778 131
imp 5496 83
all 5497
imp 5498 83
imp 5499 83
imp 4777 5500
imp 5501 83
imp 4756 5502
imp 5503 83
imp 5495 5504
imp 5505 83
= 5404 5417
imp 5507 83
all 5508
imp 5509 83
imp 5510 83
all 5511
imp 5512 83
imp 5506 5513
spec 4616 131 4617
spec 5514 1 5515
mp 732 5516 1134
mp 5464 5494 5517
mp 4444 5456 5518
mp 5312 5416 5519
mp 4437 5305 5520
mp 716 1134 1134
intro 5522
intro 5523
mp 718 1134 5524
intro 5525
dne 5526
= 0 131
imp 5528 83
= 2 476
imp 5530 83
all 5531
imp 5532 83
spec 1782 131 1783
spec 101 131 1134
mp 5533 5534 5535
subst 195 0 131 1134 1829
mp 697 1134 5537
intro 5538
mp 5529 5536 5539
mp 703 5527 5540
mp 707 1134 1134
intro 5542
intro 5543
mp 714 5541 5544
intro 5545
dne 5546
mp 707 5521 5547
mp 729 1134 1134
intro 5549
intro 5550
mp 731 1134 5551
intro 5552
dne 5553
mp 703 5554 5540
mp 511 1134 1134
intro 5556
intro 5557
mp 727 5555 5558
intro 5559
dne 5560
mp 511 5548 5561
mp 108 1134 5562
intro 5563
mp 720 1134 1134
intro 5565
intro 5566
mp 731 1134 5567
intro 5568
dne 5569
mp 697 5570 1134
subst 360 1 17 5571 1168
+ 476 680
+ 131 48
= 5573 5574
imp 5575 83
all 5576
imp 5577 83
imp 5578 83
all 5579
imp 5580 83
imp 5581 5009
imp 5009 5581
imp 5583 83
imp 5582 5584
+ 733 680
= 5586 682
imp 5587 83
all 5588
imp 5589 83
imp 5590 83
all 5591
imp 5592 83
imp 5593 5037
imp 5037 5593
imp 5595 83
imp 5594 5596
imp 5597 83
spec 695 116 1134
spec 5598 17 5599
mp 5582 1134 1134
intro 5601
intro 5602
mp 5585 5600 5603
intro 5604
dne 5605
+ 733 69
+ 476 70
= 5607 5608
imp 5609 83
all 5610
imp 5611 83
imp 5612 83
all 5613
imp 5614 83
subst 5615 131 0 1134 1134
mp 5581 5606 5616
subst 5037 17 1 5572 5617
mp 699 1134 1134
intro 5619
intro 5620
mp 718 1134 5621
intro 5622
dne 5623
mp 697 5624 1134
subst 518 116 1 5618 5625
mp 108 1134 5626
intro 5627
mp 5273 5564 5628
intro 5629
dne 5630
intro 5631
mp 745 1134 5632
= 4429 737
imp 5634 83
all 5635
imp 5636 83
imp 5637 83
all 5638
imp 5639 83
= 735 4421
imp 5641 83
all 5642
imp 5643 83
imp 5644 83
all 5645
imp 5646 83
= 5329 4794
imp 5648 83
all 5649
imp 5650 83
imp 5651 83
all 5652
imp 5653 83
imp 5282 5336
imp 5654 5655
spec 5452 5 5453
spec 5656 17 5657
= 5404 4794
imp 5659 83
all 5660
imp 5661 83
imp 5662 83
all 5663
imp 5664 83
imp 5282 5665
spec 5491 5 5492
spec 5666 116 5667
mp 5320 5668 5415
mp 5647 5658 5669
subst 332 5 1 1134 2299
subst 5513 1 5 5671 5517
mp 5640 5670 5672
intro 5673
mp 746 5633 5674
intro 5675
intro 5676
intro 5677
gen 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 756 5272 5683
intro 5684
* 0 17
+ 131 5686
= 5687 1
= 681 1
add0 17
law 5690
= 681 117
refl 682
law 5693
subst 5692 48 0 2379 5694
subst 5689 3845 17 5691 5695
subst 5688 682 17 5696 1134
= 1 5687
= 5687 132
spec 49 5 1134
refl 681
law 5701
subst 5699 680 0 5700 5702
subst 5688 2905 116 2911 5703
subst 5698 681 116 5704 5702
subst 5037 681 17 5697 5705
mp 5009 1134 5706
intro 5707
gen 5708
mp 685 1134 5709
intro 5710
dne 5711
mp 37 1134 5712
intro 5713
gen 5714
mp 688 1134 5715
intro 5716
dne 5717
intro 5718
mp 690 1134 5719
+ 131 680
= 5721 682
imp 5722 83
all 5723
imp 5724 83
imp 5725 83
all 5726
imp 5727 83
+ 17 680
= 5729 682
imp 5730 83
all 5731
imp 5732 83
imp 5733 83
all 5734
imp 5735 83
spec 678 0 1134
spec 5736 5 5737
subst 5728 5 1 1134 5738
intro 5739
mp 691 5720 5740
intro 5741
gen 5742
gen 5743
mp 696 5685 5744
intro 5745
+ 5 4977
+ 5 70
= 5747 5748
imp 5749 83
all 5750
imp 5751 83
spec 675 0 1134
+ 1 4973
= 5754 5754
spec 5750 0 1134
refl 5754
law 5757
mp 5755 5756 5758
intro 5759
mp 5752 5753 5760
intro 5761
gen 5762
gen 5763
mp 679 5746 5764
intro 5765
= 5425 4794
imp 5767 83
all 5768
imp 5769 83
imp 5770 83
all 5771
+ 476 4852
= 5435 5773
imp 5774 83
all 5775
imp 5776 83
imp 5777 83
all 5778
imp 5779 83
+ 4790 5357
+ 733 5359
= 5781 5782
imp 5783 83
all 5784
imp 5785 83
imp 5786 83
all 5787
imp 5788 83
* 4790 137
+ 2835 5790
= 5791 5773
imp 5792 83
all 5793
imp 5794 83
spec 5787 139 1134
* 2835 139
+ 733 5797
* 2835 25
+ 131 5799
= 5798 5800
spec 5793 25 1134
= 5791 1
* 2835 116
+ 733 5804
+ 5805 4791
* 4790 131
+ 2835 5807
* 4790 17
+ 5808 5809
= 5810 1
* 2835 17
+ 476 5812
+ 5813 4791
+ 733 5096
+ 5815 5809
= 5816 1
+ 5425 5812
+ 733 5809
+ 5819 5096
= 5820 1
+ 4794 5812
+ 4851 5096
= 5823 1
* 1 2835
* 17 2835
+ 5826 131
+ 5825 5827
* 4790 139
+ 476 5829
= 1 5830
= 5830 1
+ 5825 5826
+ 131 5833
* 5 4790
* 116 4790
+ 5835 5836
+ 476 5837
= 5838 1
+ 131 5826
+ 5825 5840
+ 476 5836
+ 5835 5842
+ 5835 1
= 5843 5844
+ 1 476
= 1953 5846
spec 15 131 1134
spec 5847 5826 5848
refl 5841
law 5850
subst 5845 5840 5827 5849 5851
+ 476 5844
+ 5835 1953
= 5853 5854
+ 733 8
+ 5 2071
= 5856 5857
all 5858
spec 34 131 1134
spec 5859 5825 5860
spec 5855 5826 5861
subst 5839 5841 5828 5852 5862
= 5830 1953
= 5829 1
* 2835 42
* 4790 628
= 5867 1
+ 4793 5812
+ 4850 5096
= 5870 1
+ 5825 5812
+ 5835 5096
= 5873 5844
* 1 4790
= 4852 5875
spec 66 2835 1134
spec 5876 17 5877
refl 5872
law 5879
subst 5874 5812 5826 5878 5880
+ 1 5096
= 5870 5882
spec 5876 1 5877
refl 5869
law 5885
subst 5883 4793 5825 5884 5886
subst 5871 5872 5833 5881 5887
* 4790 8
+ 4850 4852
= 5889 5890
* 5091 8
+ 5357 5359
= 5892 5893
all 5894
spec 74 2835 1134
spec 5895 1 5896
spec 5891 17 5897
subst 5868 5869 5833 5888 5898
= 5829 4852
+ 1 116
= 117 5901
spec 15 17 1134
spec 5902 1 5903
refl 5799
law 5905
subst 5900 25 42 5904 5906
subst 5865 5866 5833 5899 5907
refl 5800
law 5909
subst 5864 5799 5833 5908 5910
subst 5832 5834 5828 5863 5911
subst 5831 5800 5828 5912 5910
+ 5825 131
+ 5914 5826
+ 5835 476
+ 5916 5836
= 5917 1
+ 5916 1
= 5919 5854
* 17 5091
+ 5921 5
+ 5922 1
+ 5921 8
= 5923 5924
all 5925
spec 23 5825 1134
spec 5926 131 5927
spec 5920 5826 5928
subst 5918 5841 5828 5852 5929
+ 5914 5812
+ 5916 5096
= 5932 5919
refl 5931
law 5934
subst 5933 5812 5826 5878 5935
= 5823 5882
= 4851 1
+ 131 5825
spec 5847 5825 5848
= 4851 1953
refl 4794
law 5942
subst 5941 4793 5825 5884 5943
subst 5938 5939 5914 5940 5944
refl 5822
law 5946
subst 5937 4794 5914 5945 5947
subst 5824 5931 5915 5936 5948
subst 5824 5915 5828 5930 5949
subst 5824 5828 5800 5913 5950
= 5820 5882
refl 5818
law 5953
subst 5952 5425 4794 1134 5954
subst 5821 5822 5800 5951 5955
* 5 2835
+ 5826 476
+ 5957 5958
= 1 5820
+ 5957 476
+ 5961 5826
* 17 4790
+ 5963 733
+ 5964 5836
= 5965 1
+ 476 5826
+ 5957 5967
+ 733 5836
+ 5963 5969
+ 5963 1
= 5970 5971
+ 1 733
= 2071 5973
spec 15 476 1134
spec 5974 5826 5975
refl 5968
law 5977
subst 5972 5967 5958 5976 5978
+ 5964 1
+ 5963 2071
= 5980 5981
* 116 5091
+ 5983 5
+ 5984 1
+ 5983 8
= 5985 5986
all 5987
spec 23 5957 1134
spec 5988 476 5989
spec 5982 5826 5990
subst 5966 5968 5959 5979 5991
+ 5961 5812
+ 5964 5096
= 5994 5980
refl 5993
law 5996
subst 5995 5812 5826 5878 5997
= 5819 1
+ 476 5957
spec 5974 5957 5975
= 5819 2071
spec 5876 5 5877
refl 5425
law 6004
subst 6002 4791 5957 6003 6005
subst 5999 6000 5961 6001 6006
subst 5952 5425 5961 6007 5954
subst 5821 5993 5962 5998 6008
subst 5821 5962 5959 5992 6009
subst 5960 5818 5959 6010 5954
+ 5958 5957
+ 5836 733
+ 6013 5963
= 6014 1
+ 5826 5961
+ 5836 5971
+ 5836 1
+ 5963 6018
= 6017 6019
* 131 5091
+ 6021 8
+ 6021 1
+ 5 6023
= 6022 6024
all 6025
spec 34 5826 1134
spec 6026 5957 6027
spec 6020 476 6028
+ 5826 6000
+ 733 5963
+ 5836 6031
= 6032 6018
refl 6030
law 6034
subst 6033 6000 5961 6001 6035
+ 6013 1
+ 5836 2071
= 6037 6038
+ 6021 5
+ 6040 1
= 6041 6022
all 6042
spec 23 5826 1134
spec 6043 476 6044
spec 6039 5957 6045
subst 6015 6030 6016 6036 6046
subst 6015 6016 5959 6029 6047
+ 5958 4791
+ 6013 5809
= 6050 6037
refl 6049
law 6052
subst 6051 4791 5957 6003 6053
+ 1 5809
= 5816 6055
= 5815 1
= 5815 2071
refl 5813
law 6059
subst 6058 5812 5826 5878 6060
subst 6057 5967 5958 5976 6061
refl 5814
law 6063
subst 6056 5813 5958 6062 6064
subst 5817 6049 6012 6054 6065
subst 5817 6012 5959 6048 6066
subst 5817 5959 5818 6011 6067
subst 5817 5818 5800 5956 6068
= 5810 6055
refl 5806
law 6071
subst 6070 5805 5813 1134 6072
subst 5811 5814 5800 6069 6073
* 116 2835
+ 6075 733
+ 5957 6076
= 1 5810
+ 6076 5957
* 131 4790
+ 6080 2835
+ 6081 5963
= 6082 1
+ 5957 733
+ 6075 6084
+ 6080 5971
+ 6080 1
+ 5963 6087
= 6086 6088
* 476 5091
+ 6090 8
+ 6090 1
+ 5 6092
= 6091 6093
all 6094
spec 34 6075 1134
spec 6095 5957 6096
spec 6089 733 6097
+ 733 5957
+ 6075 6099
+ 2835 5963
+ 6080 6101
= 6102 6087
+ 2835 1
+ 1 2835
= 6104 6105
spec 15 733 1134
spec 6106 5957 6107
refl 6100
law 6109
subst 6103 6099 6084 6108 6110
+ 6081 1
+ 6080 6104
= 6112 6113
+ 6090 5
+ 6115 1
= 6116 6091
all 6117
spec 23 6075 1134
spec 6118 733 6119
spec 6114 5957 6120
subst 6083 6100 6085 6111 6121
subst 6083 6085 6077 6098 6122
+ 6076 4791
+ 6081 5809
= 6125 6112
refl 6124
law 6127
subst 6126 4791 5957 6003 6128
= 5808 1
+ 733 6075
spec 6106 6075 6107
= 5808 6104
spec 5876 116 5877
refl 5805
law 6135
subst 6133 5804 6075 6134 6136
subst 6130 6131 6076 6132 6137
subst 6070 5805 6076 6138 6072
subst 5811 6124 6079 6129 6139
subst 5811 6079 6077 6123 6140
subst 6078 5806 6077 6141 6072
+ 5957 6075
+ 733 6143
+ 5963 6080
+ 2835 6145
= 6146 1
+ 5957 6131
+ 2835 6080
+ 5963 6149
= 6150 5971
refl 6148
law 6152
subst 6151 6131 6076 6132 6153
+ 2835 5971
+ 5963 6104
= 6155 6156
+ 4790 8
+ 4790 1
+ 5 6159
= 6158 6160
all 6161
spec 34 733 1134
spec 6162 5957 6163
spec 6157 6075 6164
subst 6147 6148 6077 6154 6165
= 5791 6104
= 5790 1
* 2835 628
* 4790 566
= 6170 1
+ 4791 5804
+ 5809 5807
= 6173 1
+ 5957 5804
+ 5963 5807
= 6176 5971
refl 6175
law 6178
subst 6177 5804 6075 6134 6179
+ 1 5807
= 6173 6181
refl 6172
law 6183
subst 6182 4791 5957 6003 6184
subst 6174 6175 6143 6180 6185
* 4790 25
+ 5809 4852
= 6187 6188
spec 5895 5 5896
spec 6189 116 6190
subst 6171 6172 6143 6186 6191
= 5790 4852
spec 2899 5 2900
refl 5797
law 6195
subst 6193 139 628 6194 6196
subst 6168 6169 6143 6192 6197
refl 5798
law 6199
subst 6167 5797 6143 6198 6200
subst 5803 6144 6077 6166 6201
subst 5803 6077 5806 6142 6202
subst 5803 5806 5800 6074 6203
mp 5801 5802 6204
intro 6205
mp 5795 5796 6206
intro 6207
mp 5789 1134 6208
intro 6209
gen 6210
mp 5769 1134 6211
intro 6212
dne 6213
mp 5780 1134 6214
intro 6215
gen 6216
mp 5772 1134 6217
intro 6218
dne 6219
mp 5654 1134 6220
intro 6221
gen 6222
mp 583 1134 6223
intro 6224
dne 6225
mp 5647 1134 6226
intro 6227
gen 6228
mp 586 1134 6229
intro 6230
dne 6231
intro 6232
intro 6233
gen 6234
gen 6235
gen 6236
gen 6237
mp 669 5766 6238
intro 6239
imp 1479 518
imp 125 6241
spec 218 5 1134
spec 6242 1 6243
+ 5 131
= 497 6245
imp 6246 83
all 6247
imp 6248 83
imp 6249 125
imp 663 6250
+ 5 476
= 173 6252
imp 6253 83
all 6254
imp 6255 83
imp 6256 112
imp 4437 6257
all 6258
spec 636 17 1134
spec 6259 5 6260
spec 6251 1 6261
mp 457 6262 1134
= 117 628
imp 6264 83
all 6265
imp 6266 83
imp 1976 1492
imp 2238 6268
spec 1723 17 1724
spec 6269 42 6270
mp 641 6271 1134
spec 6265 1 1134
mp 3839 6273 5904
intro 6274
mp 6267 6272 6275
mp 632 6263 6276
mp 112 6244 6277
= 7 569
imp 6279 83
all 6280
imp 6281 83
= 173 6245
imp 6283 83
all 6284
imp 6285 83
imp 6286 112
imp 656 6287
spec 6259 1 6260
spec 6288 5 6289
+ 131 570
= 4573 6291
imp 6292 83
all 6293
imp 6294 83
imp 6295 83
all 6296
imp 6297 83
imp 663 6298
= 5457 4421
imp 6300 83
all 6301
imp 6302 83
imp 6303 83
all 6304
imp 6305 83
imp 4437 6306
all 6307
spec 469 17 1134
spec 6308 5 6309
spec 6299 1 6310
mp 457 6311 1134
mp 466 6290 6312
= 117 569
imp 6314 83
all 6315
imp 6316 83
imp 1976 190
imp 4386 6318
+ 5 17
spec 2534 17 2536
spec 6319 6320 6321
mp 254 6322 1134
= 18 6320
spec 6315 5 1134
spec 5902 5 5903
mp 6324 6325 6326
intro 6327
mp 6317 6323 6328
mp 6282 6313 6329
mp 208 6278 6330
intro 6331
intro 6332
intro 6333
gen 6334
gen 6335
gen 6336
mp 647 6240 6337
intro 6338
+ 628 1
= 6340 17
imp 6341 83
all 6342
imp 6343 83
= 497 566
imp 6345 83
all 6346
imp 6347 83
+ 566 1
= 6349 5
imp 6350 83
all 6351
imp 6352 83
imp 6353 1492
imp 6348 6354
spec 1723 42 1724
spec 6355 5 6356
mp 632 6357 1134
imp 190 6353
imp 656 6359
+ 17 476
+ 6361 1
= 6362 5
imp 6363 83
all 6364
imp 6365 83
imp 190 6366
imp 4437 6367
all 6368
spec 626 17 1134
spec 6369 1 6370
spec 6360 5 6371
mp 466 6372 6312
mp 204 2443 1134
mp 337 6373 6374
mp 6344 6358 6375
mp 2447 2448 6376
intro 6377
dne 6378
intro 6379
intro 6380
gen 6381
gen 6382
gen 6383
mp 637 6339 6384
intro 6385
= 117 232
imp 6387 83
all 6388
imp 6389 83
imp 1492 125
imp 6390 6391
= 132 17
imp 6393 83
all 6394
imp 6395 83
imp 112 1976
imp 6396 6397
all 6398
spec 129 5 1134
spec 6399 6 6400
spec 6392 1 6401
mp 3159 6402 3173
mp 190 6403 1134
+ 116 131
+ 6405 1
= 6406 17
imp 6407 83
all 6408
imp 6409 83
= 163 17
imp 6411 83
all 6412
imp 6413 83
= 6406 139
imp 6415 83
all 6416
imp 6417 83
+ 131 476
+ 6419 1
= 6420 137
imp 6421 83
all 6422
imp 6423 83
= 138 5
imp 6425 83
all 6426
imp 6427 83
= 6420 5
imp 6429 83
all 6430
imp 6431 83
imp 6428 6432
imp 6424 6433
+ 476 733
+ 6435 1
= 6436 17
imp 6437 83
all 6438
imp 6439 83
= 6436 5
imp 6441 83
all 6442
imp 6443 83
imp 112 6444
imp 6440 6445
all 6446
spec 129 569 1134
spec 6447 25 6448
spec 6434 5 6449
= 1953 5
imp 6451 83
all 6452
imp 6453 83
+ 131 5
= 6420 6455
imp 6456 83
all 6457
imp 6458 83
imp 6454 6459
imp 2053 6460
+ 476 17
+ 6462 1
+ 476 5
= 6463 6464
imp 6465 83
all 6466
imp 6467 83
imp 112 6468
imp 2063 6469
all 6470
+ 733 17
+ 6472 1
= 6473 139
imp 6474 83
all 6475
imp 6476 83
imp 112 6477
imp 2075 6478
all 6479
all 6480
spec 148 17 1134
spec 6481 17 6482
spec 6471 116 6483
spec 6461 1 6484
mp 2049 6485 2090
= 570 5
imp 6487 83
all 6488
imp 6489 83
imp 196 6454
imp 6490 6491
spec 564 116 1134
spec 6492 1 6493
+ 137 570
= 579 6495
imp 6496 83
all 6497
imp 6498 83
imp 6499 83
all 6500
imp 6501 83
imp 6502 4891
imp 4891 6502
imp 6504 83
imp 6503 6505
+ 6462 736
= 735 6507
imp 6508 83
all 6509
imp 6510 83
imp 6511 83
all 6512
imp 6513 83
imp 6514 6490
imp 6490 6514
imp 6516 83
imp 6515 6517
imp 6518 83
+ 601 4793
= 5465 6520
imp 6521 83
all 6522
imp 6523 83
imp 6524 83
all 6525
imp 6526 83
= 736 5
imp 6528 83
all 6529
imp 6530 83
imp 6527 6531
imp 6531 6527
imp 6533 83
imp 6532 6534
imp 6535 83
all 6536
spec 616 116 1134
spec 6537 17 6538
spec 6519 1 6539
mp 6503 1134 1134
intro 6541
intro 6542
mp 6506 6540 6543
intro 6544
dne 6545
= 1 139
refl 25
law 6548
subst 6547 25 5 1134 6549
subst 5312 5 25 6550 1134
mp 6502 6546 6551
mp 4891 6494 6552
mp 196 6553 1134
mp 1976 6486 6554
mp 6418 6450 6555
= 139 1
imp 6557 6428
spec 114 25 1134
spec 6558 5 6559
mp 109 6560 1134
mp 6414 6556 6561
intro 6562
= 116 1
imp 6564 83
imp 1588 6565
spec 193 17 1134
spec 6566 5 6567
mp 1629 6568 1134
= 2905 1
= 2905 117
subst 360 1 0 1134 1168
refl 3845
law 6573
subst 6571 0 1 6572 6574
subst 6570 25 5 1134 6575
= 1 2905
subst 6577 3845 17 5691 6574
subst 6564 3845 5 6576 6578
mp 37 6569 6579
intro 6580
mp 196 6563 6581
mp 6410 1134 6582
intro 6583
gen 6584
mp 111 6404 6585
intro 6586
dne 6587
intro 6588
intro 6589
gen 6590
gen 6591
gen 6592
mp 627 6386 6593
intro 6594
imp 4898 4891
spec 445 17 1134
spec 6596 1 6597
+ 601 447
+ 2905 449
= 6599 6600
imp 6601 83
all 6602
imp 6603 83
imp 6604 83
all 6605
imp 6606 83
+ 569 567
+ 3845 570
= 6608 6609
imp 6610 83
all 6611
imp 6612 83
imp 6613 83
all 6614
imp 6615 83
= 648 4693
imp 6617 83
all 6618
imp 6619 83
imp 6620 83
all 6621
imp 6622 83
imp 6616 6623
+ 566 734
+ 569 736
= 6625 6626
imp 6627 83
all 6628
imp 6629 83
imp 6630 83
all 6631
imp 6632 83
imp 6633 4428
all 6634
+ 566 4791
+ 569 4793
= 6636 6637
imp 6638 83
all 6639
imp 6640 83
imp 6641 83
all 6642
imp 6643 83
= 5274 5473
imp 6645 83
all 6646
imp 6647 83
imp 6648 83
all 6649
imp 6650 83
imp 6644 6651
all 6652
all 6653
spec 591 17 1134
spec 6654 1 6655
spec 6635 0 6656
spec 6624 5 6657
+ 131 116
+ 6659 567
= 6660 649
imp 6661 83
all 6662
imp 6663 83
imp 6664 83
all 6665
imp 6666 83
= 1 3845
refl 2552
law 6669
subst 6668 2552 5 3849 6670
refl 8
law 6672
spec 6299 8 6310
mp 609 6674 1134
subst 6298 8 8 6673 6675
subst 6667 5 2552 6671 6676
mp 6607 6658 6677
mp 4561 6598 6678
intro 6679
mp 610 1134 6680
= 6599 459
imp 6682 83
all 6683
imp 6684 83
imp 6685 83
all 6686
imp 6687 83
+ 6659 570
= 4573 6689
imp 6690 83
all 6691
imp 6692 83
imp 6693 83
all 6694
imp 6695 83
imp 6667 6696
spec 6308 8 6309
spec 6697 5 6698
+ 2907 570
= 4573 6700
imp 6701 83
all 6702
imp 6703 83
imp 6704 83
all 6705
imp 6706 83
imp 6623 6616
imp 4428 6633
all 6709
imp 6651 6644
all 6711
all 6712
spec 596 17 1134
spec 6713 1 6714
spec 6710 0 6715
spec 6708 5 6716
spec 4899 1 4900
mp 420 6718 1134
mp 4561 6717 6719
subst 6707 8 8 6673 6720
subst 6667 2552 5 3849 6721
mp 6688 6699 6722
intro 6723
mp 611 6681 6724
intro 6725
gen 6726
gen 6727
gen 6728
mp 617 6595 6729
intro 6730
= 448 4554
imp 6732 83
all 6733
imp 6734 83
imp 6735 83
all 6736
imp 6737 83
* 116 0
+ 17 6739
= 6740 432
imp 6741 83
all 6742
imp 6743 83
spec 6736 0 1134
= 5747 4275
spec 6742 1 1134
= 6740 1
= 152 1
+ 0 152
= 1 6750
= 6750 1
+ 0 1795
spec 3 1795 1134
= 6750 2
* 1 116
= 314 6756
spec 66 17 1134
spec 6757 1 6758
refl 4275
law 6760
subst 6755 70 1795 6759 6761
subst 6752 6753 1795 6754 6762
subst 6751 4275 1795 6763 6761
subst 6749 1795 4275 6764 6759
= 1 152
refl 70
law 6767
subst 6766 70 5 1134 6768
subst 518 70 4275 6765 6769
= 6740 25
mul0 17
law 6772
refl 5747
law 6774
subst 6771 4977 0 6773 6775
subst 6748 2552 5 3849 6776
subst 6748 5 4275 6770 6777
mp 6746 6747 6778
intro 6779
mp 6744 6745 6780
intro 6781
mp 6738 1134 6782
intro 6783
gen 6784
mp 442 1134 6785
intro 6786
dne 6787
intro 6788
gen 6789
gen 6790
mp 600 6731 6791
intro 6792
+ 116 476
+ 6794 734
+ 6405 736
= 6795 6796
imp 6797 83
all 6798
imp 6799 83
imp 6800 83
all 6801
imp 6802 83
+ 131 733
+ 6804 4791
+ 6419 4793
= 6805 6806
imp 6807 83
all 6808
imp 6809 83
imp 6810 83
all 6811
imp 6812 83
+ 6794 2076
= 6814 6796
imp 6815 83
all 6816
imp 6817 83
spec 6811 5 1134
spec 6816 1 1134
= 6814 1
+ 17 579
+ 476 2076
+ 116 6823
= 6824 1
+ 17 580
+ 116 4420
= 6827 1
* 1 476
+ 6829 569
+ 6405 734
= 1 6831
= 6831 1
+ 569 6829
* 5 733
+ 6405 6835
= 6836 1
+ 6829 116
+ 17 6838
+ 6835 1
+ 116 6840
+ 6835 117
= 6841 6842
+ 131 8
+ 5 132
= 6844 6845
all 6846
spec 34 17 1134
spec 6847 6829 6848
spec 6843 116 6849
+ 116 6829
+ 17 6851
+ 131 6835
+ 116 6853
= 6854 117
spec 2899 6829 2900
refl 6852
law 6857
subst 6855 6851 6838 6856 6858
+ 116 132
= 6406 6860
+ 6455 1
= 6862 6844
all 6863
spec 23 17 1134
spec 6864 116 6865
spec 6861 6829 6866
subst 6837 6852 6839 6859 6867
subst 6837 6839 6830 6850 6868
= 6831 6406
* 1 733
= 736 6871
spec 66 476 1134
spec 6872 1 6873
refl 571
law 6875
subst 6870 570 6829 6874 6876
subst 6833 6834 6830 6869 6877
subst 6832 571 6830 6878 6876
= 6827 117
= 4420 1
= 4420 132
refl 580
law 6883
subst 6882 570 6829 6874 6884
subst 6881 6851 6838 6856 6885
refl 6826
law 6887
subst 6880 580 6838 6886 6888
subst 6828 6839 6830 6850 6889
subst 6828 6830 571 6879 6890
= 6824 117
refl 6822
law 6893
subst 6892 579 580 1134 6894
subst 6825 6826 571 6891 6895
* 5 476
+ 6897 566
= 1 6824
+ 6897 131
+ 17 6900
* 17 733
+ 6902 1
+ 116 6903
+ 6902 117
= 6904 6905
spec 6847 6897 6848
spec 6906 131 6907
= 6823 1
+ 131 6897
spec 5847 6897 5848
= 6823 1953
spec 6872 5 6873
refl 579
law 6914
subst 6912 567 6897 6913 6915
subst 6909 6910 6900 6911 6916
subst 6892 579 6900 6917 6894
subst 6825 6901 6898 6908 6918
subst 6899 6822 6898 6919 6894
+ 566 6897
+ 6794 6902
= 6922 1
+ 17 6910
+ 476 6902
+ 116 6925
= 6926 117
refl 6924
law 6928
subst 6927 6910 6900 6911 6929
+ 6794 1
+ 116 1953
= 6931 6932
spec 6864 131 6865
spec 6933 6897 6934
subst 6923 6924 6901 6930 6935
subst 6923 6901 6898 6908 6936
= 6814 6931
refl 568
law 6939
subst 6938 567 6897 6913 6940
subst 6821 6921 6898 6937 6941
subst 6821 6898 6822 6920 6942
subst 6821 6822 571 6896 6943
mp 572 6820 6944
intro 6945
mp 6818 6819 6946
intro 6947
mp 6813 1134 6948
intro 6949
gen 6950
mp 583 1134 6951
intro 6952
dne 6953
mp 6803 1134 6954
intro 6955
gen 6956
mp 586 1134 6957
intro 6958
dne 6959
intro 6960
gen 6961
gen 6962
gen 6963
gen 6964
mp 597 6793 6965
intro 6966
= 6823 737
imp 6968 83
all 6969
imp 6970 83
spec 5422 5 1134
spec 6969 1 1134
= 6822 6826
+ 1 6823
+ 1 4420
= 6975 6976
= 6823 4420
imp 6977 6978
+ 1 5805
= 6980 13
= 5805 5
imp 6981 6982
all 6983
spec 46 579 1134
spec 6984 580 6985
spec 6979 17 6986
= 1 6827
subst 6988 6826 6830 6890 6888
subst 6833 6830 6826 6989 6878
subst 6821 571 6826 6990 1134
= 1 6814
subst 6992 568 6898 6942 6940
subst 6825 6898 568 6993 6919
subst 6825 568 6826 6991 6994
mp 6974 6987 6995
mp 581 6973 6996
intro 6997
mp 6971 6972 6998
intro 6999
mp 5424 1134 7000
intro 7001
gen 7002
mp 574 1134 7003
intro 7004
dne 7005
mp 744 1134 7006
intro 7007
gen 7008
mp 577 1134 7009
intro 7010
dne 7011
intro 7012
gen 7013
gen 7014
gen 7015
gen 7016
mp 592 6967 7017
intro 7018
+ 152 1
= 7020 17
imp 7021 83
all 7022
imp 7023 83
= 117 152
imp 7025 83
all 7026
imp 7027 83
= 132 150
imp 7029 83
all 7030
imp 7031 83
= 151 5
imp 7033 83
all 7034
imp 7035 83
imp 7036 1976
imp 7032 7037
= 1953 17
imp 7039 83
all 7040
imp 7041 83
imp 112 6454
imp 7042 7043
all 7044
spec 129 17 1134
spec 7045 70 7046
spec 7038 5 7047
= 132 447
imp 7049 83
all 7050
imp 7051 83
imp 224 7052
spec 560 17 1134
spec 7053 1 7054
mp 195 1134 1830
intro 7056
mp 1780 1786 7057
mp 224 7055 7058
mp 7028 7048 7059
imp 6749 7036
spec 114 70 1134
spec 7061 5 7062
mp 440 7063 1134
mp 7024 7060 7064
intro 7065
= 152 314
subst 7067 1 0 1134 6768
subst 6749 4977 0 6773 7068
subst 518 70 0 7069 6769
mp 270 1134 7070
intro 7071
mp 196 7066 7072
mp 121 1134 7073
intro 7074
gen 7075
mp 442 1134 7076
intro 7077
dne 7078
intro 7079
intro 7080
gen 7081
gen 7082
mp 565 7019 7083
intro 7084
* 17 51
+ 7086 1
= 7087 69
imp 7088 83
all 7089
imp 7090 83
= 25 7086
imp 7092 83
all 7093
imp 7094 83
* 116 51
= 117 7096
imp 7097 83
all 7098
imp 7099 83
+ 7096 1
= 7101 5
imp 7102 83
all 7103
imp 7104 83
imp 7105 125
imp 7100 7106
spec 6399 3226 6400
spec 7107 59 7108
= 5 3226
imp 518 125
spec 114 5 1134
spec 7111 3226 7112
= 1 7086
refl 3226
law 7115
subst 7114 3226 5 1842 7116
mp 7110 7113 7117
mp 7095 7109 7118
= 7101 152
imp 7120 83
all 7121
imp 7122 83
imp 224 7123
imp 2049 7124
= 151 447
imp 7126 83
all 7127
imp 7128 83
imp 112 7129
imp 2053 7130
all 7131
spec 1967 5 1968
spec 7132 51 7133
spec 7125 1 7134
mp 1927 7135 1987
mp 224 7136 1134
mp 7091 7119 7137
intro 7138
gen 7139
gen 7140
mp 561 7085 7141
intro 7142
= 7020 131
imp 7144 83
imp 279 7145
imp 7146 83
imp 7147 83
all 7148
imp 7149 83
imp 275 7150
imp 7151 83
imp 4626 7152
imp 7153 83
imp 7154 83
all 7155
imp 3579 83
imp 254 7157
imp 7158 83
imp 7159 83
all 7160
imp 7161 83
imp 302 7162
imp 7163 83
imp 298 7164
imp 7165 83
imp 7166 83
all 7167
imp 7168 83
spec 310 17 1134
spec 7169 5 7170
= 448 4586
imp 7172 83
all 7173
imp 7174 83
imp 7175 83
all 7176
imp 7177 83
spec 7176 1 1134
+ 116 4977
= 5748 7180
spec 545 0 1134
= 431 1
+ 152 17
= 7184 1
+ 131 6739
= 1 7186
= 7186 1
= 7186 132
refl 7180
law 7190
subst 7189 4977 0 6773 7191
subst 7188 2905 116 2911 7192
subst 7187 7180 116 7193 7191
= 151 476
imp 7195 83
imp 511 7196
imp 7197 83
imp 7198 83
all 7199
imp 7200 83
imp 4650 7201
imp 7202 83
imp 4947 7203
imp 7204 83
imp 4645 3538
= 4651 476
imp 7207 83
all 7208
imp 7209 83
imp 7210 83
imp 279 7211
imp 7212 83
imp 4650 7213
imp 7214 83
imp 7206 7215
imp 7216 83
imp 7217 7144
imp 7205 7218
imp 697 270
= 1959 733
imp 7221 83
imp 4777 7222
imp 7223 83
imp 7224 83
all 7225
imp 7226 83
imp 703 7227
imp 7228 83
imp 7220 7229
imp 7230 83
imp 697 3566
= 721 733
imp 7233 83
all 7234
imp 7235 83
imp 7236 83
imp 511 7237
imp 7238 83
imp 703 7239
imp 7240 83
imp 7232 7241
imp 7242 83
imp 7243 513
imp 7231 7244
all 7245
= 281 2835
imp 7247 83
imp 279 7248
imp 7249 83
imp 7250 83
all 7251
imp 7252 83
imp 275 7253
imp 7254 83
imp 271 7255
imp 7256 83
= 1 733
imp 269 7258
= 315 2835
imp 7260 83
all 7261
imp 7262 83
imp 7263 83
imp 254 7264
imp 7265 83
imp 275 7266
imp 7267 83
imp 7259 7268
imp 7269 83
= 255 733
imp 7270 7271
imp 7257 7272
all 7273
all 7274
spec 541 116 1134
spec 7275 17 7276
spec 7246 1 7277
spec 7219 5 7278
mp 7154 7279 1134
mp 769 7280 1134
subst 7185 116 7180 7194 7281
+ 1795 5
= 1 7184
= 7184 42
refl 338
law 7286
subst 7285 70 1795 6759 7287
subst 7284 338 7283 7288 7287
+ 5 1795
spec 3839 1795 3840
= 431 25
refl 5748
law 7293
subst 7292 70 1795 6759 7294
subst 7183 7290 7283 7291 7295
subst 7183 7283 338 7289 7296
subst 7183 338 7180 7282 7297
mp 7181 7182 7298
intro 7299
mp 547 7179 7300
intro 7301
mp 7178 1134 7302
intro 7303
gen 7304
mp 7156 7171 7305
intro 7306
dne 7307
intro 7308
gen 7309
gen 7310
gen 7311
mp 554 7143 7312
intro 7313
imp 4645 269
= 1897 476
imp 7316 83
imp 511 7317
imp 7318 83
imp 7319 83
all 7320
imp 7321 83
imp 4650 7322
imp 7323 83
imp 7315 7324
imp 7325 83
imp 7217 285
imp 7326 7327
imp 4650 7328
imp 7243 516
imp 7231 7330
imp 703 7331
all 7332
imp 7271 83
imp 254 7334
imp 7335 83
imp 7270 7336
imp 7257 7337
imp 275 7338
all 7339
all 7340
spec 535 116 1134
spec 7341 17 7342
spec 7333 5 7343
spec 7329 1 7344
mp 275 7345 5239
mp 292 7346 1134
mp 326 7347 1134
mp 256 1134 1134
intro 7349
intro 7350
mp 258 7348 7351
intro 7352
dne 7353
mp 256 1134 7354
intro 7355
+ 280 5
= 7357 1
spec 3 1 1134
= 7357 13
= 280 1795
refl 69
law 7362
subst 7361 17 0 1134 7363
subst 1991 680 0 5700 7364
refl 255
law 7366
subst 7360 69 0 7365 7367
subst 7358 2 1 7359 7368
subst 7358 1 116 5250 7369
mp 256 1134 7370
intro 7371
mp 1787 7356 7372
intro 7373
dne 7374
intro 7375
intro 7376
gen 7377
gen 7378
gen 7379
gen 7380
mp 542 7314 7381
intro 7382
mp 289 1134 1134
intro 7384
intro 7385
mp 291 1134 7386
intro 7387
dne 7388
mp 275 7389 1134
= 7357 131
imp 7391 83
imp 4386 7392
imp 7393 83
* 476 131
+ 7395 1
= 7396 733
imp 7397 83
imp 4777 7398
imp 7399 83
imp 1835 83
imp 6564 7401
+ 502 5
= 7403 476
imp 7404 83
imp 707 7405
imp 7406 83
+ 7395 17
= 7408 733
imp 7409 83
imp 5286 7410
imp 7411 83
imp 5036 5086
imp 7412 7413
= 475 2835
imp 7415 83
all 7416
imp 7417 83
* 733 476
+ 7419 116
= 7420 2835
imp 7421 83
imp 7418 7422
imp 7423 83
= 476 5
imp 7425 6565
imp 7426 83
imp 5057 7427
imp 7424 7428
all 7429
* 2835 733
+ 7431 17
= 7432 4790
imp 7433 83
imp 5068 7434
imp 7435 83
= 733 5
imp 7437 519
imp 7438 83
imp 5083 7439
imp 7436 7440
all 7441
all 7442
spec 5115 116 5132
spec 7443 5 7444
spec 7430 1 7445
spec 7414 17 7446
mp 7407 7447 1134
mp 5011 7448 1134
mp 1835 1134 1134
intro 7450
intro 7451
mp 7402 7449 7452
intro 7453
dne 7454
subst 7400 5 17 7455 1134
intro 7456
mp 5011 7457 5148
mp 507 1134 7458
intro 7459
gen 7460
mp 5004 1134 7461
intro 7462
dne 7463
intro 7464
mp 5005 7465 5162
intro 7466
mp 4386 7467 5170
intro 7468
mp 4650 5183 1134
mp 5008 7469 7470
intro 7471
mp 282 1134 1134
intro 7473
intro 7474
mp 284 1134 7475
intro 7476
dne 7477
mp 282 7472 7478
intro 7479
mp 279 1134 1134
intro 7481
intro 7482
mp 284 1134 7483
intro 7484
dne 7485
mp 279 7480 7486
intro 7487
mp 285 7488 1134
mp 7394 1134 7489
intro 7490
gen 7491
mp 287 7390 7492
intro 7493
dne 7494
intro 7495
intro 7496
intro 7497
gen 7498
gen 7499
gen 7500
gen 7501
mp 536 7383 7502
intro 7503
= 476 197
imp 7505 83
all 7506
spec 225 131 1134
spec 4517 131 4518
mp 4511 7509 4528
intro 5146
intro 7511
mp 506 1134 7512
intro 7513
dne 7514
mp 501 7510 7515
mp 703 7508 7516
= 131 17
imp 517 83
imp 7518 7519
imp 7520 83
= 475 6
imp 7522 83
all 7523
imp 7524 83
* 197 131
+ 7526 116
= 7527 733
imp 7528 83
imp 7525 7529
imp 7530 83
* 197 17
+ 7532 5
= 7533 733
imp 7534 83
imp 177 7535
imp 7536 83
= 117 476
imp 7538 83
all 7539
imp 7540 83
= 2071 5
imp 7542 83
all 7543
imp 7544 83
= 8 733
imp 7546 83
all 7547
imp 7548 83
imp 7549 5058
imp 7545 7550
spec 218 131 1134
spec 7551 17 7552
* 6 116
+ 7554 17
= 7555 2835
+ 58 131
= 7557 2835
imp 7558 1981
imp 7556 7559
imp 1718 7560
= 475 232
imp 7562 83
all 7563
imp 7564 83
* 172 5
+ 7566 116
= 7567 4790
* 172 1
+ 7569 476
= 7570 4790
imp 7571 208
imp 7568 7572
imp 7565 7573
all 7574
= 1515 474
imp 7576 83
all 7577
imp 7578 83
+ 2680 131
= 7580 5091
+ 237 17
= 7582 5091
imp 7583 208
imp 7581 7584
imp 7579 7585
all 7586
all 7587
= 483 5116
= 486 5116
imp 7590 208
imp 7589 7591
imp 481 7592
all 7593
all 7594
all 7595
v n11
= 483 7597
= 486 7597
imp 7599 208
imp 7598 7600
imp 481 7601
all 7602
all 7603
all 7604
all 7605
spec 495 733 1134
spec 7606 1 7607
spec 7596 5 7608
spec 7588 116 7609
spec 7575 17 7610
spec 7561 131 7611
mp 177 7612 1134
mp 7534 7613 1134
mp 7528 7614 1134
mp 1957 7553 7615
= 1515 172
imp 7617 83
all 7618
imp 7619 83
* 6 476
+ 7621 131
= 7622 2835
+ 58 17
= 7624 2835
imp 7625 7549
imp 7623 7626
imp 7620 7627
= 1533 232
imp 7629 83
all 7630
imp 7631 83
+ 7566 476
= 7633 4790
+ 7569 116
= 7635 4790
imp 7636 208
imp 7634 7637
imp 7632 7638
all 7639
= 2961 474
imp 7641 83
all 7642
imp 7643 83
+ 2680 733
= 7645 5091
imp 7646 7584
imp 7644 7647
all 7648
all 7649
spec 7596 116 7608
spec 7650 5 7651
spec 7640 131 7652
spec 7628 17 7653
mp 7525 7654 1134
mp 7528 7655 1134
mp 7534 7656 1134
mp 7541 7616 7657
mp 7518 1134 7658
+ 7526 5
= 7527 7660
= 2898 42
imp 7662 7518
= 5846 13
imp 7664 7425
all 7665
spec 46 116 1134
spec 7666 5 7667
spec 7663 7526 7668
= 7622 1
= 2835 1
= 7555 7624
refl 131
law 7673
subst 3566 131 17 7658 7674
refl 7533
law 7676
subst 7672 17 131 7675 7677
= 1 7555
subst 7679 7533 733 1134 7677
subst 7671 7533 7660 7678 7680
subst 7670 733 7660 7681 1134
mp 7661 7669 7682
mp 517 7659 7683
intro 7684
intro 7685
mp 7534 1134 1134
intro 7687
intro 7688
mp 7536 1134 7689
intro 7690
dne 7691
mp 7534 7686 7692
intro 7693
mp 177 1134 1134
intro 7695
intro 7696
mp 7536 1134 7697
intro 7698
dne 7699
mp 177 7694 7700
intro 7701
+ 6756 17
= 7703 2835
imp 7704 83
imp 1492 7705
imp 7706 83
subst 7707 476 197 1134 1134
mp 7537 7702 7708
intro 7709
mp 7528 1134 1134
intro 7711
intro 7712
mp 7530 1134 7713
intro 7714
dne 7715
mp 7528 7710 7716
intro 7717
mp 7525 1134 1134
intro 7719
intro 7720
mp 7530 1134 7721
intro 7722
dne 7723
mp 7525 7718 7724
intro 7725
+ 6829 131
= 7727 2835
imp 7728 83
imp 1529 7729
imp 7730 83
subst 7731 476 197 1134 1134
mp 7531 7726 7732
mp 7521 1134 7733
intro 7734
gen 7735
mp 7507 7517 7736
intro 7737
dne 7738
intro 7739
intro 7740
gen 7741
gen 7742
gen 7743
gen 7744
gen 7745
gen 7746
mp 529 7504 7747
intro 7748
+ 1599 131
s 7750
+ 7751 1
= 7752 7750
imp 7753 83
all 7754
imp 7755 83
spec 185 483 1134
* 477 5
+ 7758 116
+ 7759 1
= 7760 7750
imp 7761 83
all 7762
imp 7763 83
= 7752 7759
imp 7765 83
all 7766
imp 7767 83
* 1532 116
+ 7769 476
s 7770
+ 7771 1
+ 1612 131
= 7772 7773
imp 7774 83
all 7775
imp 7776 83
+ 7773 1
= 7778 5
imp 7779 83
all 7780
imp 7781 83
= 7772 5
imp 7783 83
all 7784
imp 7785 83
imp 7782 7786
imp 7777 7787
* 2960 131
+ 7789 733
s 7790
+ 7791 1
= 7792 17
imp 7793 83
all 7794
imp 7795 83
= 7792 5
imp 7797 83
all 7798
imp 7799 83
imp 112 7800
imp 7796 7801
all 7802
s 483
spec 129 7804 1134
spec 7803 486 7805
spec 7788 483 7806
+ 1599 477
+ 7808 1
= 7809 7759
imp 7810 83
all 7811
imp 7812 83
= 7752 7808
imp 7814 83
all 7815
imp 7816 83
+ 7769 1532
= 7772 7818
imp 7819 83
all 7820
imp 7821 83
+ 7818 1
= 7823 5
imp 7824 83
all 7825
imp 7826 83
imp 7827 7786
imp 7822 7828
+ 482 474
spec 7803 7830 7805
spec 7829 486 7831
+ 1599 474
+ 7833 1
= 7834 7808
imp 7835 83
all 7836
imp 7837 83
= 7752 7833
imp 7839 83
all 7840
imp 7841 83
+ 7769 477
= 7772 7843
imp 7844 83
all 7845
imp 7846 83
+ 7843 1
= 7848 5
imp 7849 83
all 7850
imp 7851 83
imp 7852 7786
imp 7847 7853
+ 482 232
spec 7803 7855 7805
spec 7854 7830 7856
= 7804 7855
= 7751 1
imp 7859 7786
spec 114 7804 1134
spec 7860 7855 7861
= 1 7833
addS 482 116
law 7864
refl 7855
law 7866
subst 7863 7855 7804 7865 7867
mp 7858 7862 7868
mp 7842 7857 7869
= 1600 1599
imp 7871 83
all 7872
imp 7873 83
+ 7769 1
= 7875 7769
imp 7876 83
all 7877
imp 7878 83
+ 7769 5
= 7848 7880
imp 7881 83
all 7882
imp 7883 83
imp 1529 7884
imp 7879 7885
+ 7789 1
= 7887 7789
imp 7888 83
all 7889
imp 7890 83
+ 7789 17
+ 7892 1
+ 7789 5
= 7893 7894
imp 7895 83
all 7896
imp 7897 83
imp 112 7898
imp 7891 7899
all 7900
s 4790
* 7902 476
+ 7903 1
= 7904 116
imp 7905 83
all 7906
imp 7907 83
+ 7903 17
+ 7909 1
= 7910 139
imp 7911 83
all 7912
imp 7913 83
imp 112 7914
imp 7908 7915
all 7916
all 7917
spec 148 482 1134
spec 7918 482 7919
spec 7901 232 7920
spec 7886 474 7921
spec 96 482 1134
mp 7874 7922 7923
mp 481 7924 1134
mp 7838 7870 7925
mp 7817 7832 7926
+ 7758 1
= 7928 7759
imp 7929 83
all 7930
imp 7931 83
= 7809 7758
imp 7933 83
all 7934
imp 7935 83
= 7823 1612
imp 7937 83
all 7938
imp 7939 83
= 1613 5
imp 7941 83
all 7942
imp 7943 83
imp 7944 7827
imp 7940 7945
+ 7789 2960
+ 7947 1
= 7948 17
imp 7949 83
all 7950
imp 7951 83
= 7948 5
imp 7953 83
all 7954
imp 7955 83
imp 112 7956
imp 7952 7957
all 7958
spec 129 7830 1134
spec 7959 485 7960
spec 7946 486 7961
* 477 172
+ 7963 1
= 7964 7758
imp 7965 83
all 7966
imp 7967 83
= 7809 7963
imp 7969 83
all 7970
imp 7971 83
* 1532 232
= 7823 7973
imp 7974 83
all 7975
imp 7976 83
+ 7973 1
= 7978 5
imp 7979 83
all 7980
imp 7981 83
imp 7982 7827
imp 7977 7983
* 474 6
spec 7959 7985 7960
spec 7984 485 7986
= 7830 7985
= 7808 1
imp 7989 7827
spec 114 7830 1134
spec 7990 7985 7991
= 1 7963
mulS 474 5
law 7994
refl 7985
law 7996
subst 7993 7985 7830 7995 7997
mp 7988 7992 7998
mp 7972 7987 7999
= 1515 477
imp 8001 83
all 8002
imp 8003 83
= 1533 1532
imp 8005 83
all 8006
imp 8007 83
* 1532 5
= 7978 8009
imp 8010 83
all 8011
imp 8012 83
imp 1492 8013
imp 8008 8014
= 2961 2960
imp 8016 83
all 8017
imp 8018 83
* 2960 5
= 2967 8020
imp 8021 83
all 8022
imp 8023 83
imp 112 8024
imp 8019 8025
all 8026
+ 7902 1
= 8028 116
imp 8029 83
all 8030
imp 8031 83
* 7902 17
+ 8033 1
= 8034 152
imp 8035 83
all 8036
imp 8037 83
imp 112 8038
imp 8032 8039
all 8040
all 8041
spec 161 474 1134
spec 8042 474 8043
spec 8027 6 8044
spec 8015 1 8045
spec 96 474 1134
mp 8004 8046 8047
mp 190 8048 1134
mp 7968 8000 8049
mp 7936 7962 8050
= 486 486
spec 7930 17 1134
refl 486
law 8054
mp 8052 8053 8055
intro 8056
mp 7932 8051 8057
mp 7813 7927 8058
mp 7768 7807 8059
= 486 483
= 7759 1
imp 8062 7782
spec 114 486 1134
spec 8063 483 8064
= 1 7750
refl 483
law 8067
subst 8066 483 476 1134 8068
subst 8062 476 483 8069 1134
mp 8061 8065 8070
mp 7764 8060 8071
mp 7756 7757 8072
intro 8073
mp 190 8074 3365
intro 8075
dne 8076
intro 8077
intro 8078
intro 8079
gen 8080
gen 8081
gen 8082
gen 8083
gen 8084
gen 8085
mp 496 7749 8086
intro 8087
imp 2440 1479
spec 210 5 1134
spec 8089 1 8090
mp 204 8091 1134
mp 208 2313 8092
spec 7111 1 7112
subst 360 1 5 1134 1168
mp 108 8094 8095
mp 112 1134 8096
intro 8097
mp 1016 8093 8098
intro 8099
gen 8100
gen 8101
mp 473 8088 8102
intro 8103
= 648 6291
imp 8105 83
all 8106
imp 8107 83
imp 8108 83
all 8109
imp 8110 83
= 4420 5313
imp 8112 83
all 8113
imp 8114 83
imp 8115 83
all 8116
imp 8117 83
spec 8116 1 1134
= 450 448
spec 8106 5 1134
+ 131 1958
= 1 8122
refl 448
law 8124
subst 8123 448 450 1134 8125
mp 8120 8121 8126
intro 8127
mp 8108 8119 8128
intro 8129
mp 8118 1134 8130
intro 8131
gen 8132
mp 453 1134 8133
intro 8134
dne 8135
mp 8111 1134 8136
intro 8137
gen 8138
mp 456 1134 8139
intro 8140
dne 8141
intro 8142
gen 8143
gen 8144
gen 8145
mp 470 8104 8146
intro 8147
= 449 116
imp 8149 83
all 8150
imp 8151 83
+ 116 150
= 449 8153
imp 8154 83
all 8155
imp 8156 83
= 449 150
imp 8158 83
all 8159
imp 8160 83
= 570 6455
imp 8162 83
all 8163
imp 8164 83
= 570 131
imp 8166 83
all 8167
imp 8168 83
imp 8165 8169
imp 6490 8170
= 736 18
imp 8172 83
all 8173
imp 8174 83
= 736 17
imp 8176 83
all 8177
imp 8178 83
imp 8175 8179
imp 6531 8180
all 8181
spec 429 116 1134
spec 8182 17 8183
spec 8171 152 8184
= 152 152
spec 8159 5 1134
refl 152
law 8188
mp 8186 8187 8189
intro 8190
mp 8161 8185 8191
= 314 431
spec 8155 1 1134
= 447 1
= 1 8153
refl 431
law 8197
subst 8196 431 432 1134 8198
+ 0 447
= 1 8200
= 8200 1
+ 0 6756
spec 3 6756 1134
= 8200 2
spec 2728 1 2729
refl 432
law 8207
subst 8205 314 6756 8206 8208
subst 8202 8203 6756 8204 8209
subst 8201 432 6756 8210 8208
subst 8195 6756 432 8211 8206
subst 8195 432 431 8199 8212
mp 8193 8194 8213
intro 8214
mp 8157 8192 8215
mp 8152 1134 8216
intro 8217
gen 8218
mp 435 1134 8219
intro 8220
dne 8221
mp 412 1134 8222
intro 8223
gen 8224
mp 438 1134 8225
intro 8226
dne 8227
intro 8228
gen 8229
gen 8230
mp 446 8148 8231
intro 8232
= 314 6320
imp 8234 83
all 8235
imp 8236 83
= 449 17
imp 8238 83
all 8239
imp 8240 83
= 449 18
imp 8242 83
all 8243
imp 8244 83
imp 8245 4891
imp 8241 8246
= 570 17
imp 8248 83
all 8249
imp 8250 83
= 570 18
imp 8252 83
all 8253
imp 8254 83
imp 8255 6490
imp 8251 8256
all 8257
spec 424 17 1134
spec 8258 1 8259
spec 8247 5 8260
mp 420 8261 1134
spec 3839 1 3840
subst 4891 8 13 8263 1134
mp 8237 8262 8264
intro 8265
intro 8266
gen 8267
gen 8268
gen 8269
mp 430 8233 8270
intro 8271
= 449 601
imp 8273 83
all 8274
= 570 116
imp 8276 83
all 8277
imp 8278 83
+ 6659 1
= 8280 131
imp 8281 83
all 8282
imp 8283 83
spec 91 131 1134
subst 6531 0 17 1824 8285
intro 8286
= 117 0
imp 8288 83
all 8289
imp 8290 83
spec 407 17 1134
+ 0 131
= 6406 8293
imp 8294 83
all 8295
imp 8296 83
+ 0 5
= 6862 8298
imp 8299 83
all 8300
imp 8301 83
= 132 0
imp 8303 83
all 8304
imp 8305 83
imp 8302 8306
+ 6464 1
= 8308 18
imp 8309 83
all 8310
imp 8311 83
imp 8312 7042
all 8313
spec 170 17 1134
spec 8314 0 8315
spec 8307 116 8316
= 8280 8293
imp 8318 83
all 8319
imp 8320 83
= 6406 6659
imp 8322 83
all 8323
imp 8324 83
+ 476 131
= 6420 8326
imp 8327 83
all 8328
imp 8329 83
+ 8326 1
= 8331 5
imp 8332 83
all 8333
imp 8334 83
imp 8335 6432
imp 8330 8336
+ 0 116
spec 6447 601 6448
spec 8337 8338 8339
= 569 601
= 6405 1
imp 8342 6432
spec 114 569 1134
spec 8343 601 8344
= 1 6659
spec 2899 17 2900
refl 601
law 8348
subst 8346 601 569 8347 8349
mp 8341 8345 8350
mp 8325 8340 8351
= 132 8293
imp 8353 83
all 8354
imp 8355 83
= 8331 476
imp 8357 83
all 8358
imp 8359 83
imp 6454 8335
imp 8360 8361
+ 733 476
+ 8363 1
= 8364 17
imp 8365 83
all 8366
imp 8367 83
= 8364 5
imp 8369 83
all 8370
imp 8371 83
imp 112 8372
imp 8368 8373
all 8374
spec 129 601 1134
spec 8375 116 8376
spec 8362 8338 8377
mp 8284 8378 1134
= 116 8338
imp 5037 6454
spec 114 116 1134
spec 8381 8338 8382
= 1 8293
spec 3 116 1134
refl 8338
law 8386
subst 8384 8338 116 8385 8387
mp 8380 8383 8388
mp 8356 8379 8389
mp 8321 8352 8390
mp 8297 8317 8391
mp 8291 8292 8392
mp 269 8287 8393
intro 8394
= 5032 131
imp 8396 83
all 8397
imp 8398 83
= 8280 567
imp 8400 83
all 8401
imp 8402 83
= 8331 2076
imp 8404 83
all 8405
imp 8406 83
= 2077 5
imp 8408 83
all 8409
imp 8410 83
imp 8411 8335
imp 8407 8412
spec 8375 449 8376
spec 8413 116 8414
= 601 449
= 6659 1
imp 8417 8335
spec 114 601 1134
spec 8418 449 8419
= 1 567
refl 449
law 8422
subst 8421 449 601 1134 8423
mp 8416 8420 8424
mp 8403 8415 8425
= 1959 131
imp 8427 83
all 8428
imp 8429 83
= 5032 1958
imp 8431 83
all 8432
imp 8433 83
= 2077 5047
imp 8435 83
all 8436
imp 8437 83
+ 5047 1
= 8439 5
imp 8440 83
all 8441
imp 8442 83
imp 8443 8411
imp 8438 8444
+ 5804 1
= 8446 17
imp 8447 83
all 8448
imp 8449 83
= 8446 5
imp 8451 83
all 8452
imp 8453 83
imp 112 8454
imp 8450 8455
all 8456
spec 129 449 1134
spec 8457 447 8458
spec 8445 116 8459
= 2071 733
imp 8461 83
all 8462
imp 8463 83
= 2077 734
imp 8465 83
all 8466
imp 8467 83
imp 112 8468
imp 8464 8469
= 6104 2835
imp 8471 83
all 8472
imp 8473 83
+ 5812 1
= 8475 4791
imp 8476 83
all 8477
imp 8478 83
imp 112 8479
imp 8474 8480
all 8481
= 6159 116
imp 8483 83
all 8484
imp 8485 83
+ 5809 1
= 8487 152
imp 8488 83
all 8489
imp 8490 83
imp 112 8491
imp 8486 8492
all 8493
all 8494
spec 161 131 1134
spec 8495 131 8496
spec 8482 1 8497
spec 8470 5 8498
spec 96 131 1134
mp 2063 8499 8500
mp 208 8501 8092
mp 8434 8460 8502
= 447 116
= 1958 1
imp 8505 8443
spec 114 447 1134
spec 8506 116 8507
mp 8504 8508 1134
mp 8430 8503 8509
mp 8399 8426 8510
mp 8284 8395 8511
mp 8279 1134 8512
intro 8513
= 736 131
imp 8515 83
all 8516
imp 8517 83
spec 8516 1 1134
= 6291 6659
+ 1 734
= 8521 2898
= 734 131
imp 8522 8523
+ 1 5812
= 8525 13
= 5812 5
imp 8526 8527
all 8528
spec 46 570 1134
spec 8529 116 8530
spec 8524 131 8531
= 735 1
+ 1958 570
+ 5047 734
= 8535 1
* 476 25
* 733 139
= 8538 1
= 8538 736
refl 8537
law 8541
subst 8540 25 5 1134 8542
subst 8539 567 6659 1134 8543
= 1 8538
* 733 117
+ 5047 736
= 8546 8547
* 2835 8
+ 4791 4793
= 8549 8550
all 8551
spec 74 476 1134
spec 8552 17 8553
spec 8548 1 8554
subst 8545 8537 8534 8555 8542
subst 8536 8537 6659 8544 8556
= 735 8521
= 1 5047
refl 1958
law 8560
subst 8559 1958 131 1134 8561
refl 6291
law 8563
subst 8558 131 1958 8562 8564
subst 8533 8534 6659 8557 8565
mp 8520 8532 8566
mp 8276 8519 8567
intro 8568
mp 8518 1134 8569
intro 8570
gen 8571
mp 111 1134 8572
intro 8573
dne 8574
mp 8279 1134 8575
intro 8576
mp 204 8514 8577
intro 8578
dne 8579
mp 8279 1134 8580
intro 8581
gen 8582
mp 8275 1134 8583
intro 8584
dne 8585
mp 8241 1134 8586
intro 8587
gen 8588
mp 411 1134 8589
intro 8590
dne 8591
intro 8592
intro 8593
gen 8594
gen 8595
gen 8596
mp 425 8272 8597
intro 8598
spec 218 1 1134
spec 217 0 8600
mp 406 8601 1134
mp 101 8602 1785
intro 8603
gen 8604
mp 408 8599 8605
intro 8606
spec 4160 1 1134
subst 332 5 388 1134 2299
= 3928 1
= 3931 1
+ 1 55
= 3934 8
refl 8612
law 8614
subst 8613 55 1 2567 8615
= 3931 3255
refl 1354
law 8618
subst 8617 55 1 2567 8619
subst 8611 8612 388 8616 8620
spec 1355 1 1361
subst 8610 1354 388 8621 8622
= 848 64
subst 8624 358 1259 1275 4105
subst 4025 1353 388 8623 8625
subst 4025 388 5 8609 8626
mp 393 8608 8627
intro 8628
mp 4162 1134 8629
intro 8630
gen 8631
mp 391 1134 8632
intro 8633
dne 8634
intro 8635
mp 397 1134 8636
spec 3635 1 1134
subst 4103 370 5 1134 4105
subst 518 370 388 8626 8639
mp 389 8638 8640
intro 8641
mp 3637 1134 8642
intro 8643
gen 8644
mp 395 1134 8645
intro 8646
dne 8647
intro 8648
mp 398 8637 8649
intro 8650
gen 8651
mp 402 8607 8652
intro 8653
spec 217 51 8600
spec 356 1 1134
spec 355 51 8656
mp 379 1134 1134
intro 8658
intro 8659
mp 381 1134 8660
intro 8661
dne 8662
spec 230 51 1134
mp 365 8663 8664
mp 369 1134 1134
intro 8666
intro 8667
mp 377 8665 8668
intro 8669
dne 8670
mp 369 8657 8671
mp 1233 8655 8672
mp 224 8673 7058
intro 8674
intro 8675
gen 8676
gen 8677
mp 387 8654 8678
intro 8679
+ 3842 1
= 8681 2548
imp 8682 83
all 8683
imp 8684 83
= 6862 18
imp 8686 83
all 8687
imp 8688 83
imp 8689 6396
all 8690
spec 170 5 1134
spec 8691 1 8692
spec 168 51 8693
= 173 2548
imp 8695 83
all 8696
imp 8697 83
= 8681 172
imp 8699 83
all 8700
imp 8701 83
+ 2897 1
= 8703 232
imp 8704 83
all 8705
imp 8706 83
= 8703 5
imp 8708 83
all 8709
imp 8710 83
imp 1492 8711
imp 8707 8712
+ 2902 1
= 8714 17
imp 8715 83
all 8716
imp 8717 83
= 8714 5
imp 8719 83
all 8720
imp 8721 83
imp 112 8722
imp 8718 8723
all 8724
spec 129 2548 1134
spec 8725 6 8726
spec 8713 1393 8727
= 2548 6
imp 3844 8711
spec 114 2548 1134
spec 8730 6 8731
= 1 172
refl 6
law 8734
subst 8733 6 1304 3859 8735
subst 3844 1304 6 8736 3841
mp 8729 8732 8737
mp 8702 8728 8738
= 7 2548
imp 8740 83
all 8741
imp 8742 83
spec 1720 1393 1725
mp 177 8744 1134
= 197 1393
spec 2541 1393 2542
subst 2549 1393 220 2547 2564
subst 2540 220 1393 8748 2574
mp 8746 8747 8749
mp 8743 8745 8750
mp 8698 8739 8751
mp 8685 8694 8752
intro 8753
gen 8754
gen 8755
mp 357 8680 8756
intro 8757
= 255 131
imp 8759 83
imp 254 8760
imp 8761 83
imp 8762 83
all 8763
imp 8764 83
imp 8765 83
all 8766
imp 8767 83
imp 224 8768
spec 267 5 1134
spec 8769 1 8770
mp 224 8771 7058
imp 326 83
all 8773
imp 8774 83
imp 7217 83
all 8776
imp 8777 83
spec 8776 1 1134
imp 285 7217
imp 516 7243
all 8781
imp 7336 7270
all 8783
all 8784
spec 330 116 1134
spec 8785 17 8786
spec 8782 5 8787
spec 8780 1 8788
mp 259 8789 1134
mp 326 8779 8790
intro 8791
mp 8778 1134 8792
intro 8793
gen 8794
mp 261 1134 8795
intro 8796
dne 8797
mp 8775 1134 8798
intro 8799
gen 8800
mp 264 8772 8801
intro 8802
dne 8803
mp 352 1134 8804
intro 8805
= 5 5
imp 195 8807
+ 59 17
= 8809 17
imp 8810 83
all 8811
imp 8812 83
imp 8813 83
imp 190 8814
imp 8815 83
imp 224 8816
imp 8817 83
imp 8808 8818
imp 8819 83
spec 350 5 1134
intro 2299
mp 8808 1134 8822
spec 1807 1 1808
mp 224 8824 1134
mp 1779 8825 6572
intro 8826
dne 8827
intro 8828
mp 8817 8823 8829
intro 8830
mp 8820 8821 8831
intro 8832
mp 352 1134 8833
intro 8834
mp 196 8806 8835
intro 8836
dne 8837
gen 8838
gen 8839
mp 354 8758 8840
intro 8841
= 220 172
imp 8843 83
all 8844
imp 8845 83
imp 190 224
imp 8846 8847
spec 1814 197 1815
spec 8848 17 8849
spec 4524 1 4525
mp 101 8851 1785
mp 230 8850 8852
mp 254 1134 1134
intro 8854
intro 8855
mp 258 1134 8856
intro 8857
dne 8858
mp 254 8853 8859
mp 275 1809 8860
mp 1806 8861 1824
intro 8862
dne 8863
intro 8864
mp 313 1134 8865
mp 254 1134 8859
spec 317 5 1134
mp 258 1134 7351
intro 8869
dne 8870
mp 256 8868 8871
intro 8872
mp 319 8867 8873
intro 8874
intro 8875
mp 323 8866 8876
intro 8877
intro 8878
gen 8879
gen 8880
gen 8881
gen 8882
mp 331 8842 8883
intro 8884
imp 7156 83
imp 516 83
all 8887
imp 8888 83
imp 4650 8889
imp 8890 83
imp 4646 8891
imp 8892 83
imp 8893 83
all 8894
imp 8895 83
spec 8894 5 1134
imp 285 7326
imp 516 7231
all 8899
imp 7336 7257
all 8901
all 8902
spec 296 116 1134
spec 8903 17 8904
spec 8900 5 8905
spec 8898 1 8906
mp 259 8907 1134
mp 292 8897 8908
intro 8909
mp 8896 1134 8910
intro 8911
gen 8912
mp 261 1134 8913
intro 8914
dne 8915
mp 8886 1134 8916
intro 8917
gen 8918
mp 264 8772 8919
intro 8920
dne 8921
mp 309 1134 8922
intro 8923
imp 195 4920
+ 4973 1
= 8926 17
imp 8927 83
imp 337 8928
imp 8929 83
imp 8930 83
all 8931
imp 8932 83
imp 224 8933
imp 8934 83
imp 8925 8935
imp 8936 83
spec 307 0 1134
mp 8925 1134 4970
mp 8934 8939 8829
intro 8940
mp 8937 8938 8941
intro 8942
mp 309 1134 8943
intro 8944
mp 196 8924 8945
intro 8946
dne 8947
gen 8948
gen 8949
mp 311 8885 8950
intro 8951
mp 271 1134 8865
spec 286 1 1134
mp 259 8954 1134
intro 8955
intro 8956
mp 289 8953 8957
intro 8958
intro 8959
gen 8960
gen 8961
gen 8962
gen 8963
mp 297 8952 8964
intro 8965
spec 225 1 1134
mp 224 8967 1134
imp 7150 83
all 8969
imp 8970 83
imp 7162 83
all 8972
imp 8973 83
subst 332 5 197 1134 2299
= 7 172
imp 8976 83
all 8977
imp 8978 83
+ 7569 5
= 8980 131
imp 8981 83
all 8982
imp 8983 83
imp 8984 83
imp 8979 8985
imp 8986 83
imp 8987 83
all 8988
spec 249 1 1134
spec 248 17 8990
= 7 474
imp 8992 83
all 8993
imp 8994 83
+ 2680 1
= 8996 476
imp 8997 83
imp 8995 8998
imp 8999 83
imp 9000 83
all 9001
imp 9002 83
imp 9003 83
all 9004
imp 9005 83
= 7 477
imp 9007 83
all 9008
imp 9009 83
+ 482 1
= 9011 733
imp 9012 83
imp 9010 9013
imp 9014 83
imp 9015 83
all 9016
imp 9017 83
imp 9018 83
all 9019
imp 9020 83
spec 9019 1 1134
= 173 232
imp 9023 83
all 9024
imp 9025 83
imp 9026 8982
imp 9027 83
spec 9001 5 1134
mp 9026 1134 1134
mp 8981 9030 1134
intro 9031
mp 9028 9029 9032
intro 9033
mp 9003 9022 9034
intro 9035
mp 9021 1134 9036
intro 9037
gen 9038
mp 8983 1134 9039
intro 9040
dne 9041
intro 9042
mp 8984 1134 1134
intro 9044
intro 9045
mp 8986 1134 9046
intro 9047
dne 9048
mp 8984 9043 9049
intro 9050
mp 8979 1134 1134
intro 9052
intro 9053
mp 8986 1134 9054
intro 9055
dne 9056
mp 8979 9051 9057
intro 9058
mp 8987 9059 1134
mp 9006 1134 9060
intro 9061
gen 9062
mp 8989 8991 9063
intro 9064
dne 9065
subst 8974 197 5 8975 9066
mp 8971 1134 9067
intro 9068
gen 9069
mp 200 8968 9070
intro 9071
dne 9072
intro 9073
gen 9074
gen 9075
mp 268 8966 9076
intro 9077
= 238 172
imp 9079 83
all 9080
imp 9081 83
imp 9082 83
imp 236 9083
imp 9084 83
imp 9085 83
all 9086
imp 9087 83
imp 248 9088
all 9089
= 8980 0
imp 9091 83
all 9092
imp 9093 83
imp 9094 83
imp 8979 9095
imp 9096 83
imp 9097 83
all 9098
imp 9099 83
ind 248
+ 58 0
= 9102 0
imp 9103 83
all 9104
imp 9105 83
imp 9106 83
imp 230 9107
imp 9108 83
spec 9098 0 1134
spec 230 1 1134
mp 230 1134 9111
* 197 0
+ 9113 0
= 9114 0
spec 9104 0 1134
* 6 0
+ 9117 0
= 9118 1
mul0 197
law 9120
add0 9113
law 9122
subst 9119 9113 0 9121 9123
mp 9115 9116 9124
intro 9125
mp 9106 9112 9126
intro 9127
mp 9109 9110 9128
intro 9129
mp 9100 9101 9130
+ 485 5
= 9132 232
imp 9133 83
all 9134
imp 9135 83
imp 9136 83
imp 8995 9137
imp 9138 83
imp 9139 83
all 9140
imp 9141 83
mp 242 1134 1134
intro 9143
intro 9144
mp 244 1134 9145
intro 9146
dne 9147
* 477 1
+ 9149 5
= 9150 474
imp 9151 83
all 9152
imp 9153 83
imp 9154 83
imp 9010 9155
imp 9156 83
imp 9157 83
all 9158
imp 9159 83
= 6 232
imp 9161 83
= 3034 474
imp 9163 83
all 9164
imp 9165 83
+ 485 172
= 9167 232
imp 9168 83
all 9169
imp 9170 83
imp 9171 83
imp 9166 9172
imp 9173 83
spec 9158 6 1134
= 173 474
imp 9176 83
all 9177
imp 9178 83
imp 3838 83
imp 9180 3131
imp 1492 9181
spec 214 6 1134
spec 9182 232 9183
mp 9179 9184 1134
mp 9162 9185 1134
mp 9166 1134 9186
+ 237 6
= 9188 172
spec 9169 1 1134
+ 482 172
= 9191 1
s 238
+ 482 17
s 9194
= 9195 197
refl 9193
law 9197
subst 9196 238 17 1134 9198
addS 237 5
law 9200
subst 9192 9193 172 9199 9201
mp 9189 9190 9202
intro 9203
mp 9171 9187 9204
intro 9205
mp 9174 9175 9206
intro 9207
mp 9160 1134 9208
intro 9209
+ 485 0
= 9211 232
imp 9212 83
all 9213
imp 9214 83
imp 9215 83
imp 4515 9216
imp 9217 83
spec 9158 0 1134
spec 230 116 1134
mp 4515 1134 9220
* 232 197
+ 9222 0
= 9223 172
spec 9213 197 1134
+ 7985 0
= 9226 1
+ 237 232
= 7830 1
+ 64 1
+ 64 172
= 9230 9231
= 1 474
subst 8733 6 232 1134 8735
refl 232
law 9235
subst 9233 232 6 9234 9236
+ 58 6
refl 9238
law 9239
subst 9232 6 232 9237 9240
subst 9229 9188 172 9202 9241
mulS 232 1
law 9243
add0 9222
law 9245
subst 9227 9222 9228 9244 9246
subst 9227 9228 172 9242 9247
mp 9224 9225 9248
intro 9249
mp 9215 9221 9250
intro 9251
mp 9218 9219 9252
intro 9253
mp 9160 1134 9254
intro 9255
mp 9162 9210 9256
intro 9257
dne 9258
mp 9160 1134 9259
intro 9260
gen 9261
mp 241 9148 9262
intro 9263
dne 9264
intro 9265
mp 236 1134 1134
intro 9267
intro 9268
mp 244 1134 9269
intro 9270
dne 9271
mp 236 9266 9272
mp 9142 1134 9273
intro 9274
gen 9275
mp 247 1134 9276
intro 9277
dne 9278
intro 9279
gen 9280
mp 9090 9131 9281
gen 9282
mp 250 9078 9283
intro 9284
gen 8852
mp 231 9285 9286
intro 9287
spec 202 1 1134
mp 196 9289 8827
intro 9290
gen 9291
mp 226 9288 9292
intro 9293
spec 1723 1 1724
spec 2533 5 9295
imp 519 1492
imp 125 9297
spec 214 5 1134
spec 9298 1 9299
mp 112 9300 1134
mp 191 9301 1134
mp 190 9296 9302
mp 208 9303 1134
mp 2447 2448 9304
intro 9305
dne 9306
intro 9307
intro 9308
gen 9309
gen 9310
mp 219 9294 9311
intro 9312
mp 196 9289 1134
spec 987 1 1134
+ 474 5
= 9316 1
= 1 137
refl 139
law 9319
subst 9318 139 17 1134 9320
subst 312 17 139 9321 1823
= 9316 132
+ 51 5901
+ 116 197
+ 131 6
= 1 9326
= 9326 1
+ 116 220
+ 131 1304
= 9330 1
+ 51 117
+ 51 6455
= 9333 220
spec 2899 1 2900
refl 9332
law 9336
subst 9334 117 5901 9335 9337
+ 131 220
+ 51 132
= 9339 9340
+ 476 8
+ 5 1953
= 9342 9343
all 9344
spec 34 116 1134
spec 9345 51 9346
spec 9341 1 9347
subst 9331 9332 9324 9338 9348
= 9326 132
refl 9325
law 9351
subst 9350 197 220 2574 9352
subst 9328 9329 9324 9349 9353
subst 9327 9325 9324 9354 9352
+ 2868 1
+ 2870 5
= 9357 1
+ 2870 1
= 9359 9340
spec 1308 116 1309
spec 9360 1 9361
subst 9358 9332 9324 9338 9362
= 9316 13
refl 497
law 9365
subst 9364 232 2868 2921 9366
subst 9317 9356 9324 9363 9367
subst 9317 9324 9325 9355 9368
subst 9323 197 5 8975 9369
subst 9317 139 17 9322 9370
mp 1626 9315 9371
intro 9372
mp 989 1134 9373
intro 9374
gen 9375
mp 200 9314 9376
intro 9377
dne 9378
mp 1629 1134 9379
intro 9380
= 116 117
subst 9382 0 1 6572 6578
subst 6564 25 5 1134 9383
mp 37 1134 9384
intro 9385
dne 9386
mp 1629 1134 9387
intro 9388
mp 196 9381 9389
intro 9390
dne 9391
mp 1629 1134 9392
intro 9393
gen 9394
mp 111 1134 9395
intro 9396
dne 9397
intro 9398
intro 9399
gen 9400
gen 9401
mp 215 9313 9402
intro 9403
= 8 172
imp 9405 83
all 9406
imp 9407 83
imp 897 9408
all 9409
imp 210 9410
all 9411
imp 101 83
imp 9413 406
all 9414
ind 210
mp 101 1134 1785
intro 9417
dne 9418
intro 9419
gen 9420
mp 9415 9416 9421
= 25 232
imp 9423 83
all 9424
imp 9425 83
= 8 474
imp 9427 83
all 9428
imp 9429 83
spec 179 1 1134
spec 178 17 9431
spec 1982 1 1134
imp 1976 7525
spec 179 17 1134
spec 9434 1 9435
mp 125 9436 1134
subst 1588 197 5 8975 9437
mp 1629 1134 9438
intro 9439
mp 2440 9433 9440
mp 1479 9432 9441
subst 9430 197 5 8975 9442
mp 9426 1134 9443
intro 9444
gen 9445
mp 200 9314 9446
intro 9447
dne 9448
mp 9408 1134 9449
intro 9450
spec 101 6 1134
subst 3136 0 1 6572 9452
mp 9408 1134 9453
intro 9454
mp 196 9451 9455
intro 9456
dne 9457
intro 9458
gen 9459
intro 9460
gen 9461
mp 9412 9422 9462
mp 211 9404 9463
intro 9464
= 197 0
imp 9466 83
= 6 197
imp 9468 83
all 9469
imp 9470 83
imp 9467 9471
imp 202 9472
all 9473
imp 4920 83
= 0 197
imp 9476 83
all 9477
imp 9478 83
imp 9475 9479
ind 202
mp 4920 1134 1829
intro 9482
dne 9483
intro 9484
mp 9480 9481 9485
= 197 197
spec 9469 1 1134
refl 197
law 9489
mp 9487 9488 9490
intro 9491
intro 9492
intro 9493
gen 9494
mp 9474 9486 9495
mp 203 9465 9496
intro 9497
mp 190 9296 1134
spec 114 1 1134
spec 113 5 9500
mp 360 9501 5671
mp 208 9499 9502
mp 2447 2448 9503
intro 9504
intro 9505
gen 9506
gen 9507
mp 194 9498 9508
intro 9509
nz 1
law 9511
+ 5 197
= 9513 2552
+ 1 6
= 9515 1280
= 6 0
imp 9516 9517
+ 1 172
= 9519 13
= 172 5
imp 9520 9521
all 9522
spec 46 197 1134
spec 9523 0 9524
spec 9518 5 9525
+ 17 6
= 9527 1
+ 172 5
= 9529 1
subst 9530 5 2552 6671 1134
+ 51 13
= 1 9529
+ 3771 5
= 9534 1
+ 51 18
= 9536 220
refl 1306
law 9538
subst 9537 8 13 8263 9539
spec 3796 1 3797
subst 9535 1306 9532 9540 9541
= 9529 13
refl 7
law 9544
subst 9543 6 1304 3859 9545
subst 9530 1305 9532 9542 9546
subst 9533 7 9532 9547 9545
+ 5 220
+ 17 1304
= 9550 1
spec 3784 1 3790
subst 9551 1306 9532 9540 9552
= 9527 25
refl 9513
law 9555
subst 9554 197 220 2574 9556
subst 9528 9549 9532 9553 9557
subst 9528 9532 7 9548 9558
subst 9528 7 2552 9531 9559
mp 9514 9526 9560
mp 9466 9512 9561
mp 83 1134 9562
intro 9563
gen 9564
mp 183 1134 9565
intro 9566
dne 9567
intro 9568
gen 9569
mp 186 9510 9570
intro 9571
spec 1716 1 1134
+ 232 5
= 9574 197
subst 332 5 25 6550 2299
= 9574 1
+ 51 42
s 25
s 139
= 1 9580
= 9580 1
+ 42 51
+ 628 51
= 9584 1
+ 1 3771
= 9549 1306
spec 34 1 1134
spec 33 51 9588
spec 9587 17 9589
+ 1 3842
+ 5 2897
= 9592 8
spec 5902 51 5903
refl 9591
law 9595
subst 9593 3842 3771 9594 9596
= 6340 3786
spec 23 1 1134
spec 22 17 9599
spec 9598 51 9600
subst 9585 9591 9586 9597 9601
subst 9585 9586 9578 9590 9602
s 42
= 1 9584
+ 42 0
s 9606
+ 628 0
s 9608
= 9609 197
add0 42
law 9611
refl 9607
law 9613
subst 9610 9606 42 9612 9614
addS 42 0
law 9616
subst 9585 9607 9604 9615 9617
refl 9583
law 9619
subst 9605 9583 9604 9618 9620
= 9580 197
refl 9579
law 9623
subst 9622 25 42 5904 9624
subst 9582 9604 9583 9621 9625
subst 9582 9583 9578 9603 9626
subst 9581 9579 9578 9627 9624
+ 2868 5
= 9629 1
+ 51 139
= 9631 220
refl 3783
law 9633
subst 9632 25 42 5904 9634
= 9356 9332
spec 1308 17 1309
spec 9636 1 9637
subst 9630 3783 9578 9635 9638
= 9574 13
= 232 1
= 1 2897
= 2897 1
= 2906 197
refl 3846
law 9645
subst 9644 3845 17 5691 9646
addS 17 0
law 9648
subst 9643 3846 172 9647 9649
refl 3842
law 9651
subst 9642 3842 172 9650 9652
subst 9641 3842 3771 9594 9653
refl 173
law 9655
subst 9640 172 3771 9654 9656
subst 9577 3795 9578 9639 9657
subst 9577 9578 9579 9628 9658
subst 9575 25 5 9576 9659
mp 174 9573 9660
intro 9661
mp 1718 1134 9662
intro 9663
gen 9664
mp 111 1134 9665
intro 9666
dne 9667
intro 9668
gen 9669
gen 9670
mp 180 9572 9671
intro 9672
spec 134 1 1134
+ 117 5
= 9675 18
= 6862 117
= 6455 116
imp 9677 9678
= 6463 8
= 6462 5
imp 9680 9681
all 9682
spec 40 117 1134
spec 9683 17 9684
spec 9679 5 9685
+ 6455 17
= 9687 1
+ 1 628
+ 137 5
= 1 9690
= 9690 1
+ 566 5
= 9693 1
+ 5 5901
spec 3788 1 3789
spec 32 116 9696
+ 17 6455
= 9698 25
refl 3786
law 9700
subst 9699 117 5901 9335 9701
+ 17 132
= 6349 9703
spec 3892 116 3893
spec 9704 1 9705
subst 9694 3786 9695 9702 9706
subst 9694 9695 9689 9697 9707
= 9690 13
refl 163
law 9710
subst 9709 139 628 6194 9711
subst 9692 6340 9689 9708 9712
subst 9691 163 9689 9713 9711
+ 5901 5
+ 6245 17
= 9716 1
+ 1 139
+ 5 137
= 9719 8
refl 9718
law 9721
subst 9720 139 628 6194 9722
+ 6245 1
= 9724 6845
spec 22 116 9599
spec 9725 5 9726
subst 9717 9718 9689 9723 9727
= 9687 42
refl 9675
law 9730
subst 9729 117 5901 9335 9731
subst 9688 9715 9689 9728 9732
subst 9688 9689 163 9714 9733
subst 9688 163 18 1134 9734
mp 9676 9686 9735
mp 118 9674 9736
intro 9737
mp 136 1134 9738
intro 9739
gen 9740
mp 166 1134 9741
intro 9742
dne 9743
intro 9744
gen 9745
gen 9746
gen 9747
mp 171 9673 9748
intro 9749
= 2808 150
imp 9751 83
all 9752
imp 9753 83
= 2820 2647
imp 9755 83
all 9756
imp 9757 83
+ 2715 449
+ 2647 9759
= 9760 150
spec 9756 9759 1134
+ 2720 64
+ 2666 9763
= 9764 6756
= 1 6472
refl 6464
law 9767
subst 9766 6464 131 1134 9768
subst 3566 131 6464 9769 7674
* 6472 5
+ 2720 9771
+ 2666 9772
* 6472 1
= 9773 9774
= 1 6455
refl 117
law 9777
subst 9776 117 17 1134 9778
subst 312 17 117 9779 1823
= 9773 1
* 116 476
+ 2715 9782
+ 6829 9783
+ 64 9784
* 6464 117
* 6472 6455
= 1 9787
= 9787 1
* 6252 5901
+ 17 733
* 9791 6245
= 9792 1
+ 64 2715
+ 6829 9782
+ 9794 9795
+ 1792 2720
* 131 733
+ 6835 9798
+ 9797 9799
= 9800 1
+ 2715 9795
+ 64 9802
+ 2720 9799
+ 1792 9804
+ 1792 1
= 9805 9806
+ 2720 6840
+ 6835 2721
= 9808 9809
+ 9782 8
+ 9782 1
+ 5 9812
= 9811 9813
all 9814
spec 34 2715 1134
spec 9815 6829 9816
spec 9810 9782 9817
refl 9803
law 9819
subst 9807 9802 9784 9818 9820
+ 9797 1
+ 1792 2721
= 9822 9823
* 17 116
+ 9825 5
+ 9826 1
+ 9825 8
= 9827 9828
all 9829
spec 23 64 1134
spec 9830 2715 9831
spec 9824 9795 9832
subst 9801 9803 9785 9821 9833
* 5 5901
* 476 5901
+ 9835 9836
* 17 6245
* 733 6245
+ 9838 9839
= 9840 1
+ 9794 9836
+ 9797 9839
= 9843 9822
= 9839 1
+ 570 2647
+ 734 2666
= 9847 1
+ 6829 2647
+ 6835 2666
= 9850 6840
spec 6872 116 6873
refl 9849
law 9853
subst 9851 2647 9782 9852 9854
+ 1 2666
= 9847 9856
refl 9846
law 9858
subst 9857 570 6829 6874 9859
subst 9848 9849 9795 9855 9860
* 733 8
+ 734 736
= 9862 9863
spec 8552 1 8553
spec 9864 116 9865
subst 9845 9846 9795 9861 9866
refl 9842
law 9868
subst 9844 9836 9795 9867 9869
+ 1 9839
= 9840 9871
= 9838 1
+ 59 2715
+ 69 2720
= 9875 2722
refl 9874
law 9877
subst 9876 59 64 1798 9878
* 116 8
+ 152 314
= 9880 9881
all 9882
spec 74 5 1134
spec 9883 1 9884
spec 72 116 9885
subst 9873 9874 9794 9879 9886
refl 9837
law 9888
subst 9872 9835 9794 9887 9889
subst 9841 9842 9796 9870 9890
* 9791 1
+ 70 736
= 9892 9893
* 139 1
+ 314 59
= 9895 9896
all 9897
spec 80 5 1134
spec 9898 476 9899
spec 9894 5901 9900
subst 9793 9837 9796 9891 9901
subst 9793 9796 9785 9834 9902
* 6252 117
* 9791 6455
= 9905 9892
refl 9904
law 9907
subst 9906 117 5901 9335 9908
* 1 6455
= 9787 9910
spec 5974 5 5975
refl 9786
law 9913
subst 9911 6464 6252 9912 9914
subst 9789 9904 9790 9909 9915
subst 9789 9790 9785 9903 9916
subst 9788 9786 9785 9917 9914
+ 6829 2715
+ 64 9919
+ 9782 9920
+ 6835 2720
+ 1792 9922
+ 9798 9923
= 9924 1
+ 9782 9919
+ 64 9926
+ 9798 9922
+ 1792 9928
= 9929 9806
= 9928 1
+ 9782 2715
+ 6829 9932
+ 9798 2720
+ 6835 9934
= 9935 6840
+ 9798 1
+ 1 9798
= 9937 9938
spec 15 9782 1134
spec 9939 2715 9940
refl 9933
law 9942
subst 9936 9932 9783 9941 9943
+ 9798 6840
+ 6835 9937
= 9945 9946
* 476 2835
+ 9948 8
+ 9948 1
+ 5 9950
= 9949 9951
all 9952
spec 34 9782 1134
spec 9953 6829 9954
spec 9947 2715 9955
subst 9931 9933 9784 9944 9956
refl 9927
law 9958
subst 9930 9926 9784 9957 9959
+ 9798 9806
+ 1792 9937
= 9961 9962
spec 9953 64 9954
spec 9963 9919 9964
subst 9925 9927 9785 9960 9965
* 6464 1
+ 2715 9967
+ 9782 9968
+ 9798 9772
= 9970 9937
= 9772 1
+ 64 6829
+ 2715 9973
+ 1792 6835
+ 2720 9975
= 9976 1
+ 2715 6829
+ 64 9978
+ 2720 6835
+ 1792 9980
= 9981 9806
spec 2723 6829 2724
refl 9979
law 9984
subst 9982 9978 9919 9983 9985
+ 2720 9806
= 9987 9823
spec 9815 64 9816
spec 9988 6829 9989
subst 9977 9979 9920 9986 9990
= 9772 2721
= 9771 1
* 6252 1
* 9791 5
= 9995 1
+ 59 570
+ 69 734
= 9998 1
+ 64 570
+ 1792 734
= 10001 9806
refl 10000
law 10003
subst 10002 570 6829 6874 10004
= 9998 8521
refl 9997
law 10007
subst 10006 59 64 1798 10008
subst 9999 10000 9973 10005 10009
spec 9894 1 9900
subst 9996 9997 9973 10010 10011
= 9771 64
refl 9967
law 10014
subst 10013 6464 6252 9912 10015
subst 9993 9994 9973 10012 10016
refl 9968
law 10018
subst 9992 9967 9973 10017 10019
subst 9972 9974 9920 9991 10020
refl 9969
law 10022
subst 9971 9968 9920 10021 10023
+ 1 9772
= 9773 10025
+ 2647 9968
refl 10027
law 10028
subst 10026 2647 9782 9852 10029
subst 9781 9969 9921 10024 10030
subst 9781 9921 9785 9966 10031
subst 9781 9785 9786 9918 10032
subst 9775 117 17 9780 10033
subst 9765 6464 131 9770 10034
mp 9761 9762 10035
intro 10036
mp 9758 1134 10037
intro 10038
gen 10039
mp 120 1134 10040
intro 10041
dne 10042
mp 9754 1134 10043
intro 10044
gen 10045
mp 135 1134 10046
intro 10047
dne 10048
intro 10049
intro 10050
gen 10051
gen 10052
gen 10053
gen 10054
mp 162 9750 10055
intro 10056
+ 476 116
+ 10058 1
= 10059 137
imp 10060 83
all 10061
imp 10062 83
+ 733 131
+ 10064 1
= 10065 10058
imp 10066 83
all 10067
imp 10068 83
+ 10058 8
= 10070 137
spec 10067 8 1134
+ 10064 18
= 10073 5901
= 10073 6473
= 10073 1
+ 5 6794
+ 1 10077
+ 6464 117
+ 6472 6455
= 1 10080
= 10080 1
+ 6252 5901
+ 9791 6245
= 10084 1
+ 1 6794
+ 5 10086
spec 32 6794 9696
+ 476 5901
+ 5 10089
+ 733 6245
+ 17 10091
= 10092 25
= 10091 1
+ 1 10058
+ 5 10064
= 10096 8
spec 5974 116 5975
refl 10095
law 10099
subst 10097 10058 6794 10098 10100
+ 2835 8
+ 5 6104
= 10102 10103
all 10104
spec 34 476 1134
spec 10105 1 10106
spec 5858 116 10107
subst 10094 10095 10086 10101 10108
refl 10090
law 10110
subst 10093 10089 10086 10109 10111
+ 9791 1
+ 17 2071
= 10113 10114
spec 3892 476 3893
spec 10115 5901 10116
subst 10085 10090 10087 10112 10117
subst 10085 10087 10078 10088 10118
+ 6252 117
+ 9791 6455
= 10121 10113
refl 10120
law 10123
subst 10122 117 5901 9335 10124
+ 1 6455
= 10080 10126
refl 10079
law 10128
subst 10127 6464 6252 9912 10129
subst 10082 10120 10083 10125 10130
subst 10082 10083 10078 10119 10131
subst 10081 10079 10078 10132 10129
+ 6794 13
+ 6804 6320
= 10135 1
+ 1 6252
+ 116 10137
+ 5 9791
+ 131 10139
= 10140 1
+ 116 6252
+ 1 10142
+ 131 9791
+ 5 10144
= 10145 8
+ 131 25
= 10147 9703
spec 9345 5 9346
spec 10148 476 10149
refl 10143
law 10151
subst 10146 10142 10077 10150 10152
spec 9345 1 9346
spec 6846 6252 10154
subst 10141 10143 10078 10153 10155
+ 476 13
+ 116 10157
+ 733 6320
+ 131 10159
= 10160 132
= 10159 1
+ 1 6464
+ 5 6472
= 10164 8
refl 10163
law 10166
subst 10165 6464 6252 9912 10167
spec 5858 5 10107
subst 10162 10163 10137 10168 10169
refl 10158
law 10171
subst 10161 10157 10137 10170 10172
+ 6804 1
+ 131 2071
= 10174 10175
= 8308 9342
all 10177
spec 23 116 1134
spec 10178 476 10179
spec 10176 13 10180
subst 10136 10158 10138 10173 10181
subst 10136 10138 10078 10156 10182
+ 6794 8
+ 6804 18
= 10185 10174
refl 10184
law 10187
subst 10186 8 13 8263 10188
+ 1 18
= 10073 10190
refl 10070
law 10192
subst 10191 10058 6794 10098 10193
subst 10076 10184 10134 10189 10194
subst 10076 10134 10078 10183 10195
subst 10076 10078 10079 10133 10196
subst 10075 117 17 9780 10197
subst 10074 6464 131 9770 10198
mp 10071 10072 10199
intro 10200
mp 10069 1134 10201
intro 10202
gen 10203
mp 120 1134 10204
intro 10205
dne 10206
mp 10063 1134 10207
intro 10208
gen 10209
mp 135 1134 10210
intro 10211
dne 10212
intro 10213
intro 10214
gen 10215
gen 10216
gen 10217
gen 10218
mp 149 10057 10219
intro 10220
= 6844 17
spec 1955 8 1134
+ 476 18
= 10224 1
= 10224 13
= 1 6462
refl 6455
law 10228
subst 10227 6455 116 1134 10229
refl 116
law 10231
subst 3538 116 6455 10230 10232
+ 1 6245
+ 6462 5
= 1 10235
= 10235 1
+ 6361 5
= 10238 1
+ 5 2898
spec 32 131 9696
+ 17 6464
= 10242 25
spec 5847 1 5848
refl 6845
law 10245
subst 10243 132 2898 10244 10246
+ 17 1953
= 6362 10248
spec 3892 131 3893
spec 10249 1 10250
subst 10239 6845 10240 10247 10251
subst 10239 10240 10234 10241 10252
= 10235 13
spec 5847 5 5848
refl 6862
law 10256
subst 10254 6455 6245 10255 10257
subst 10237 9724 10234 10253 10258
subst 10236 6862 10234 10259 10257
+ 131 13
+ 476 6320
= 10262 1
+ 5 6462
= 10264 8
refl 10126
law 10266
subst 10265 6455 6245 10255 10267
spec 5859 1 5860
spec 9344 5 10269
subst 10263 10126 10234 10268 10270
= 10224 1953
refl 6844
law 10273
subst 10272 8 13 8263 10274
subst 10225 10261 10234 10271 10275
subst 10225 10234 6862 10260 10276
subst 10226 6455 116 10233 10277
subst 10225 117 17 9780 10278
mp 10222 10223 10279
intro 10280
mp 1957 1134 10281
intro 10282
gen 10283
mp 120 1134 10284
intro 10285
dne 10286
mp 6396 1134 10287
intro 10288
gen 10289
mp 120 1134 10290
intro 10291
dne 10292
intro 10293
intro 10294
gen 10295
gen 10296
gen 10297
mp 130 10221 10298
intro 10299
= 2552 1
spec 110 0 1134
= 3845 1
subst 10303 5 1 1134 3849
mp 10301 10302 10304
intro 10305
intro 10306
gen 10307
gen 10308
mp 115 10300 10309
intro 10310
= 1393 197
spec 104 51 1134
= 1 6
subst 10314 197 220 2574 9490
subst 2550 220 197 10315 2547
mp 10312 10313 10316
intro 10317
gen 10318
mp 107 10311 10319
intro 10320
spec 99 1 1134
mp 3 10322 7359
intro 10323
gen 10324
mp 102 10321 10325
intro 10326
= 1280 1
spec 94 0 1134
mp 10328 10329 2556
intro 10330
gen 10331
mp 97 10327 10332
intro 10333
* 1 0
= 10335 0
spec 89 0 1134
mul0 1
law 10338
mp 10336 10337 10339
intro 10340
gen 10341
mp 92 10334 10342
intro 10343
spec 84 51 1134
mp 53 10345 3230
intro 10346
gen 10347
mp 87 10344 10348
intro 10349
* 601 5
= 10351 1
* 1 18
* 5 601
= 10354 1
+ 1795 64
+ 2715 1792
= 10357 1
+ 70 64
+ 152 1792
= 10360 7020
spec 66 1 1134
spec 65 5 10362
refl 10359
law 10364
subst 10361 64 59 10363 10365
+ 1 1792
= 10357 10367
spec 65 17 10362
refl 10356
law 10370
subst 10368 1795 70 10369 10371
subst 10358 10359 77 10366 10372
* 5 117
+ 2715 59
= 10374 10375
spec 73 17 3237
spec 10376 5 10377
subst 10355 10356 77 10373 10378
* 601 1
* 1 601
= 10380 10381
spec 66 18 1134
spec 10382 1 10383
subst 10352 10353 77 10379 10384
gen 10385
gen 10386
gen 10387
mp 81 10350 10388
intro 10389
* 17 9513
* 17 197
+ 69 10392
= 10391 10393
imp 72 10394
all 10395
* 5 1280
+ 59 4973
= 10397 10398
ind 72
* 17 2552
= 10401 1
= 69 1
+ 59 0
+ 69 0
= 10405 255
= 1 4977
refl 4973
law 10408
subst 10407 4973 0 4982 10409
refl 10404
law 10411
subst 10406 0 4973 10410 10412
= 1 10405
add0 59
law 10415
subst 10414 10404 59 10416 10412
subst 10403 10404 10398 10413 10417
= 10401 70
refl 10397
law 10420
subst 10419 1280 1 2556 10421
subst 10402 59 10398 10418 10422
mp 10399 10400 10423
* 116 9527
= 10425 1
* 17 9
s 18
* 116 10428
= 10429 1
+ 68 17
* 116 18
+ 10432 116
= 10433 1
+ 71 17
+ 280 152
+ 10436 116
= 10437 1
+ 70 17
+ 69 10439
+ 152 116
+ 280 10441
= 10442 281
* 116 6
= 1 10444
mulS 17 1
law 10446
refl 10392
law 10448
subst 10445 10392 10439 10447 10449
refl 10440
law 10451
subst 10443 10439 10392 10450 10452
+ 10436 1
+ 280 7020
= 10454 10455
+ 7403 1
+ 502 8
= 10457 10458
all 10459
spec 23 69 1134
spec 10460 70 10461
spec 10456 17 10462
subst 10438 10440 10393 10453 10463
= 10433 5901
refl 10431
law 10466
subst 10465 68 71 1134 10467
subst 10434 10435 10393 10464 10468
mulS 17 8
law 10470
subst 10430 10431 10393 10469 10471
= 10425 314
addS 5 1
law 10474
refl 10391
law 10476
subst 10473 9513 9 10475 10477
subst 10426 10427 10393 10472 10478
intro 10479
gen 10480
mp 10396 10424 10481
gen 10482
gen 10483
mp 75 10390 10484
intro 10485
* 5 197
* 197 5
= 10487 10488
imp 65 10489
all 10490
= 10335 48
ind 65
= 4973 1
subst 2380 48 0 2379 2382
subst 10494 0 48 10495 10339
mp 10492 10493 10496
* 17 6
= 10498 1
+ 59 5
+ 69 17
= 10501 1
+ 64 5
* 6 17
= 1 10504
spec 62 1 1134
spec 61 5 10506
refl 10488
law 10508
subst 10505 10488 10503 10507 10509
= 10501 42
refl 10500
law 10512
subst 10511 59 64 1134 10513
subst 10502 10503 10488 10510 10514
mulS 5 1
law 10516
subst 10499 10500 10488 10515 10517
intro 10518
gen 10519
mp 10491 10497 10520
gen 10521
mp 67 10486 10522
intro 10523
* 6 197
+ 10487 197
= 10525 10526
imp 61 10527
all 10528
+ 10335 0
= 9113 10530
ind 61
= 9117 1
= 1 4974
add0 10335
law 10535
refl 10530
law 10537
subst 10534 10530 10335 10536 10538
= 1 4973
refl 10335
law 10541
subst 10540 10335 0 10339 10542
subst 1779 10335 10530 10539 10543
subst 10533 0 10530 10544 9121
mp 10531 10532 10545
* 172 6
= 10547 1
+ 7566 172
= 10549 1
+ 60 6
+ 69 5
+ 10552 172
= 10553 1
+ 60 5
s 10555
+ 10552 17
s 10557
= 10558 1
+ 10500 1
s 10560
+ 10501 5
s 10562
= 10563 1
+ 10500 197
+ 10501 6
= 10566 9515
= 1 10498
refl 10487
law 10569
subst 10568 10487 10500 10517 10570
refl 10565
law 10572
subst 10567 10500 10487 10571 10573
= 1 10566
addS 10500 1
law 10576
subst 10575 10565 10561 10577 10573
subst 10564 10565 10526 10574 10578
= 10558 197
+ 10552 1
+ 255 5
= 10581 10582
+ 7357 1
+ 281 5
= 10584 10585
all 10586
spec 29 59 1134
spec 10587 1 10588
spec 10583 5 10589
refl 10556
law 10591
subst 10580 10555 10560 10590 10592
subst 10559 10561 10526 10579 10593
addS 60 5
law 10595
subst 10554 10556 10526 10594 10596
= 10549 9519
subst 10598 58 60 1134 9240
subst 10550 10551 10526 10597 10599
mulS 6 1
law 10601
subst 10548 9238 10526 10600 10602
intro 10603
gen 10604
mp 10529 10546 10605
gen 10606
mp 63 10524 10607
intro 10608
* 51 197
= 10610 197
imp 56 10611
all 10612
* 51 0
= 10614 0
ind 56
mul0 51
law 10617
mp 10615 10616 10618
* 51 6
= 10620 1
+ 55 51
+ 1336 51
= 10623 1
+ 55 0
s 10625
+ 1336 0
s 10627
= 10628 1
subst 2566 55 1 1134 2569
= 10628 197
add0 55
law 10632
refl 10626
law 10634
subst 10631 10625 55 10633 10635
subst 10629 2535 197 10630 10636
addS 55 0
law 10638
subst 10624 10626 197 10637 10639
mulS 51 1
law 10641
subst 10621 10622 197 10640 10642
intro 10643
gen 10644
mp 10613 10619 10645
mp 57 10609 10646
intro 10647
= 3226 1
+ 10335 1
+ 4973 5
= 10651 1
= 10651 13
refl 10650
law 10654
subst 10653 10335 0 10339 10655
subst 10652 2 1 7359 10656
mulS 1 0
law 10658
subst 10649 10650 1 10657 10659
gen 10660
mp 54 10648 10661
intro 10662
* 0 197
= 10664 0
imp 49 10665
all 10666
= 883 0
ind 49
mp 10668 10669 3383
* 0 6
= 10671 1
+ 48 0
+ 680 0
= 10674 1
add0 48
law 10676
subst 10675 48 0 1134 10677
mulS 0 1
law 10679
subst 10672 10673 0 10678 10680
intro 10681
gen 10682
mp 10667 10670 10683
mp 50 10663 10684
intro 10685
= 117 25
imp 10687 5009
= 132 8
imp 10689 5084
all 10690
spec 40 17 1134
spec 10691 5 10692
spec 10688 1 10693
= 628 1
spec 14 5 2546
subst 10695 13 8 10696 1134
subst 6557 42 8 10697 5904
mp 36 10694 10698
intro 10699
gen 10700
gen 10701
gen 10702
mp 47 10686 10703
intro 10704
+ 17 197
= 10706 9513
imp 10707 37
imp 38 10708
all 10709
= 2552 1280
imp 10711 108
ind 38
subst 10303 1280 1 2556 1134
subst 518 2552 1 10714 6671
intro 10715
mp 10712 10713 10716
= 9579 9
inj 25 8
law 10719
+ 116 6
= 10721 1
subst 10722 9513 9 10475 1134
= 1 10721
addS 17 1
law 10725
refl 10706
law 10727
subst 10724 10706 9579 10726 10728
subst 9582 10706 9 10723 10729
mp 10718 10720 10730
mp 36 1134 10731
intro 10732
intro 10733
gen 10734
mp 10710 10717 10735
gen 10736
gen 10737
mp 41 10705 10738
intro 10739
+ 116 18
= 10741 1
+ 601 5
= 10743 1
+ 6320 1
+ 17 117
= 618 10746
spec 3892 17 3893
spec 10747 1 10748
= 10743 13
refl 19
law 10751
subst 10750 18 6320 6326 10752
subst 10744 10745 31 10749 10753
= 1 10743
+ 601 1
+ 116 25
= 10756 10757
spec 6864 5 6865
spec 10758 1 10759
subst 10755 19 20 10760 10752
subst 10742 19 31 10754 10761
gen 10762
gen 10763
gen 10764
mp 35 10740 10765
intro 10766
+ 17 13
+ 139 17
= 1 10769
spec 6864 1 6865
spec 3891 5 10771
refl 26
law 10773
subst 10770 26 10768 10772 10774
= 10741 117
refl 20
law 10777
subst 10776 8 13 8263 10778
subst 10742 10768 26 10775 10779
subst 10744 20 26 10780 10760
gen 10781
gen 10782
gen 10783
mp 30 10767 10784
intro 10785
+ 18 197
+ 17 9513
= 10787 10788
imp 21 10789
all 10790
+ 8 0
+ 5 1280
= 10792 10793
ind 21
+ 18 0
= 10796 1
= 18 25
= 1 2552
refl 1280
law 10800
subst 10799 1280 1 2556 10801
subst 10798 1 1280 10802 6673
add0 8
law 10804
subst 10797 8 10793 10803 10805
mp 10794 10795 10806
+ 601 6
= 10808 1
s 19
s 10743
= 10811 1
s 20
s 10741
= 10814 1
+ 17 9
+ 116 10428
= 10817 117
= 1 9527
subst 10819 9513 9 10475 9556
refl 10816
law 10821
subst 10818 9 9513 10820 10822
= 1 10817
addS 17 8
law 10825
subst 10824 10816 10813 10826 10822
subst 10815 10816 10788 10823 10827
= 10811 197
refl 10810
law 10830
subst 10829 19 20 1134 10831
subst 10812 10813 10788 10828 10832
addS 18 1
law 10834
subst 10809 10810 10788 10833 10835
intro 10836
gen 10837
mp 10791 10807 10838
gen 10839
gen 10840
mp 24 10786 10841
intro 10842
+ 197 5
= 9513 10844
imp 14 10845
all 10846
= 1280 2
ind 14
= 1 8298
refl 2
law 10851
subst 10850 2 1 7359 10852
subst 10301 1 2 10853 2556
mp 10848 10849 10854
= 10428 1
s 13
+ 6 17
= 1 10858
spec 11 1 1134
spec 10 5 10860
refl 10844
law 10862
subst 10859 10844 10857 10861 10863
= 10428 197
refl 9
law 10866
subst 10865 8 13 1134 10867
subst 10856 10857 10844 10864 10868
subst 9528 9 10844 10869 10475
intro 10870
gen 10871
mp 10847 10855 10872
gen 10873
mp 16 10843 10874
intro 10875
+ 6 197
s 9513
= 10877 10878
imp 10 10879
all 10880
+ 197 0
= 10882 2551
ind 10
+ 6 0
= 10885 1
subst 9468 1 1280 10802 9490
add0 197
law 10888
subst 10886 197 2551 10887 10889
mp 10883 10884 10890
+ 172 6
= 10892 1
s 7
s 9529
= 10895 1
s 9
s 10428
= 10898 197
refl 10897
law 10900
subst 10899 9 9513 10820 10901
= 10895 197
refl 10894
law 10904
subst 10903 7 9 1134 10905
subst 10896 10897 10878 10902 10906
addS 6 1
law 10908
subst 10893 10894 10878 10907 10909
intro 10910
gen 10911
mp 10881 10891 10912
gen 10913
mp 12 10876 10914
intro 10915
+ 0 197
= 10917 197
imp 3 10918
all 10919
= 3378 0
ind 3
mp 10921 10922 3380
+ 0 6
= 10924 1
s 2
s 8298
= 10927 197
refl 10926
law 10929
subst 10928 2 1 1134 10930
addS 0 1
law 10932
subst 10925 10926 197 10931 10933
intro 10934
gen 10935
mp 10920 10923 10936
mp 4 10916 10937"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))))) :=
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
