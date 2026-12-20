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
+ 1 3
= 26 5
imp 27 7
all 28
imp 29 7
imp 25 30
all 31"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 6
bot
imp 76 77
all 78
imp 79 77
all 80
v n3
+ 82 1
= 83 17
imp 84 77
all 85
imp 86 77
= 25 5
imp 88 77
all 89
imp 90 77
= 83 5
imp 92 77
all 93
imp 94 77
imp 91 95
imp 87 96
all 97
all 98
all 99
s 39
+ 101 1
= 102 5
imp 103 77
all 104
imp 105 77
+ 39 1
= 107 101
imp 108 77
all 109
imp 110 77
= 107 5
imp 112 77
all 113
imp 114 77
imp 106 115
imp 111 116
= 107 17
imp 118 77
all 119
imp 120 77
imp 91 115
imp 121 122
all 123
hyp
spec 99 39 125
spec 124 101 126
spec 117 1 127
spec 80 39 125
mp 111 128 129
= 47 17
imp 131 77
all 132
imp 133 77
= 1 39
imp 135 77
= 1 5
imp 136 137
imp 134 138
all 139
imp 140 77
imp 106 141
mp 106 125 125
intro 143
intro 144
mp 142 125 145
intro 146
dne 147
mp 106 130 148
intro 149
gen 150
intro 151
v n4
+ 153 1
= 154 17
imp 155 77
all 156
imp 157 77
v n5
+ 159 1
= 160 82
imp 161 77
all 162
imp 163 77
+ 153 8
= 165 17
spec 162 8 125
+ 159 18
= 168 1
= 1 82
+ 153 5
= 1 171
refl 83
law 173
subst 172 83 17 125 174
refl 17
law 176
subst 170 17 83 175 177
= 168 13
= 1 153
+ 159 17
= 1 181
refl 171
law 183
subst 182 171 82 125 184
refl 82
law 186
subst 180 82 171 185 187
+ 5 153
+ 1 189
+ 171 1
+ 181 5
= 1 192
= 192 1
+ 189 1
+ 17 159
+ 196 5
= 197 1
+ 1 153
+ 5 199
+ 82 8
+ 5 83
= 201 202
all 203
spec 34 5 125
spec 204 1 205
spec 32 153 206
+ 5 154
+ 159 5
+ 17 209
= 210 25
+ 1 159
= 160 212
spec 15 153 125
spec 213 1 214
refl 208
law 216
subst 211 154 199 215 217
+ 196 1
+ 17 160
= 219 220
+ 82 5
+ 222 1
= 223 201
all 224
spec 23 5 125
spec 225 153 226
spec 221 1 227
subst 198 208 200 218 228
subst 198 200 190 207 229
= 192 13
spec 213 5 214
refl 191
law 233
subst 231 171 189 232 234
subst 194 195 190 230 235
subst 193 191 190 236 234
+ 153 13
+ 5 17
+ 159 239
= 240 1
+ 1 171
+ 5 181
= 243 8
refl 242
law 245
subst 244 171 189 232 246
+ 159 8
+ 5 160
= 248 249
v n6
+ 251 8
+ 251 1
+ 5 253
= 252 254
all 255
spec 34 153 125
spec 256 1 257
spec 250 5 258
subst 241 242 190 247 259
= 168 160
+ 1 17
= 25 262
spec 15 5 125
spec 263 1 264
refl 165
law 266
subst 261 8 13 265 267
subst 169 238 190 260 268
subst 169 190 191 237 269
subst 179 171 82 188 270
subst 169 83 17 178 271
mp 166 167 272
intro 273
mp 164 125 274
intro 275
gen 276
mp 86 125 277
intro 278
dne 279
mp 158 125 280
intro 281
gen 282
mp 86 125 283
intro 284
dne 285
intro 286
intro 287
gen 288
gen 289
gen 290
mp 100 152 291
intro 292
+ 1 39
s 1
= 294 295
spec 78 39 125
+ 5 39
= 298 1
= 1 6
= 6 1
spec 15 1 125
spec 14 39 302
= 1 298
+ 1 0
s 305
+ 5 0
s 307
= 308 295
add0 1
law 310
refl 306
law 312
subst 309 305 1 311 313
addS 1 0
law 315
subst 299 306 295 314 316
refl 294
law 318
subst 304 294 295 317 319
subst 301 294 107 303 320
refl 295
law 322
subst 300 295 107 321 323
subst 299 107 295 324 303
mp 296 297 325
intro 326
gen 327
mp 81 293 328
intro 329
* 57 295
* 5 295
* 17 332
= 331 333
imp 72 334
all 335
* 47 0
* 1 0
* 5 338
= 337 339
ind 72
* 57 0
= 342 1
= 0 1
* 5 0
* 17 0
= 346 58
= 1 345
mul0 1
law 349
refl 338
law 351
subst 348 338 0 350 352
refl 345
law 354
subst 347 0 338 353 355
= 1 346
mul0 5
law 358
subst 357 345 0 359 355
subst 344 345 339 356 360
mul0 47
law 362
subst 343 0 339 361 363
mp 340 341 364
* 82 17
* 366 6
= 367 1
+ 70 57
* 366 5
+ 370 366
= 371 1
+ 71 57
* 82 57
+ 374 366
= 375 1
+ 47 5
* 17 377
+ 57 17
* 82 379
* 82 1
= 380 381
* 17 6
= 1 383
mulS 5 1
law 385
refl 332
law 387
subst 384 332 377 386 388
refl 378
law 390
subst 382 377 332 389 391
= 1 380
+ 57 1
* 82 394
+ 374 381
= 395 396
* 153 8
* 153 5
* 153 1
+ 399 400
= 398 401
all 402
spec 62 17 125
spec 403 47 404
spec 397 5 405
subst 393 378 373 406 391
subst 376 378 333 392 407
+ 1 366
= 371 409
refl 369
law 411
subst 410 70 71 125 412
subst 372 373 333 408 413
mulS 57 1
law 415
subst 368 369 333 414 416
intro 417
gen 418
mp 336 365 419
gen 420
gen 421
mp 75 330 422
intro 423
+ 82 17
* 425 5
= 426 1
* 1 18
* 5 425
= 429 1
* 1 17
+ 431 52
* 5 82
* 5 17
+ 433 434
= 435 1
+ 58 52
* 82 5
+ 438 434
+ 438 1
= 439 440
spec 54 1 125
spec 53 5 442
refl 437
law 444
subst 441 52 47 443 445
+ 1 434
= 435 447
spec 53 17 442
refl 432
law 450
subst 448 431 58 449 451
subst 436 437 65 446 452
* 5 83
+ 433 47
= 454 455
spec 62 1 125
spec 61 17 457
spec 456 5 458
subst 430 432 65 453 459
* 425 1
* 1 425
= 461 462
spec 54 18 125
spec 463 1 464
subst 427 428 65 460 465
gen 466
gen 467
gen 468
mp 69 424 469
intro 470
+ 5 295
* 17 472
* 17 295
+ 57 474
= 473 475
imp 60 476
all 477
* 5 305
+ 47 345
= 479 480
ind 60
* 17 307
= 483 1
= 57 1
+ 47 0
+ 57 0
= 487 394
refl 486
law 489
subst 488 0 345 360 490
= 1 487
add0 47
law 493
subst 492 486 47 494 490
subst 485 486 480 491 495
= 483 58
refl 479
law 498
subst 497 305 1 311 499
subst 484 47 480 496 500
mp 481 482 501
+ 17 6
* 82 503
= 504 1
* 17 9
s 18
* 82 507
= 508 1
+ 56 17
* 82 18
+ 511 82
= 512 1
+ 59 17
+ 366 438
+ 515 82
= 516 1
+ 58 17
+ 57 518
+ 438 82
+ 366 520
+ 366 1
= 521 522
* 82 6
= 1 524
mulS 17 1
law 526
refl 474
law 528
subst 525 474 518 527 529
refl 519
law 531
subst 523 518 474 530 532
+ 515 1
+ 366 440
= 534 535
* 153 82
+ 537 5
+ 538 1
+ 537 8
= 539 540
all 541
spec 23 57 125
spec 542 58 543
spec 536 17 544
subst 517 519 475 533 545
+ 1 82
= 512 547
refl 510
law 549
subst 548 56 59 125 550
subst 513 514 475 546 551
mulS 17 8
law 553
subst 509 510 475 552 554
= 504 381
addS 5 1
law 557
refl 473
law 559
subst 556 472 9 558 560
subst 505 506 475 555 561
intro 562
gen 563
mp 478 502 564
gen 565
gen 566
mp 63 471 567
intro 568
* 295 5
= 332 570
imp 53 571
all 572
= 338 36
ind 53
= 345 1
* 0 5
= 1 577
spec 37 1 125
refl 36
law 580
subst 578 36 0 579 581
subst 576 0 36 582 350
mp 574 575 583
= 383 1
= 379 1
+ 52 5
* 6 17
= 1 588
spec 50 1 125
spec 49 5 590
refl 570
law 592
subst 589 570 587 591 593
= 379 262
refl 377
law 596
subst 595 47 52 125 597
subst 586 587 570 594 598
subst 585 377 570 599 386
intro 600
gen 601
mp 573 584 602
gen 603
mp 55 569 604
intro 605
* 6 295
+ 332 295
= 607 608
imp 49 609
all 610
* 295 0
+ 338 0
= 612 613
ind 49
* 6 0
= 616 1
+ 345 0
= 1 618
add0 338
law 620
refl 613
law 622
subst 619 613 338 621 623
subst 344 338 613 624 353
mul0 295
law 626
subst 617 0 613 625 627
mp 614 615 628
s 17
* 630 6
= 631 1
+ 46 6
* 630 5
+ 634 630
= 635 1
+ 48 6
+ 57 5
+ 638 630
= 639 1
+ 48 5
s 641
+ 638 17
s 643
= 644 1
+ 377 1
s 646
+ 379 5
s 648
= 649 1
+ 377 295
+ 379 6
+ 1 6
= 652 653
refl 651
law 655
subst 654 377 332 389 656
= 1 652
addS 377 1
law 659
subst 658 651 647 660 656
subst 650 651 608 657 661
= 644 295
+ 638 1
+ 394 5
= 664 665
+ 366 5
+ 667 1
+ 522 5
= 668 669
all 670
spec 29 47 125
spec 671 1 672
spec 666 5 673
refl 642
law 675
subst 663 641 646 674 676
subst 645 647 608 662 677
addS 48 5
law 679
subst 640 642 608 678 680
+ 1 630
= 635 682
refl 633
law 684
subst 683 46 48 125 685
subst 636 637 608 681 686
mulS 6 1
law 688
subst 632 633 608 687 689
intro 690
gen 691
mp 611 629 692
gen 693
mp 51 606 694
intro 695
* 39 295
= 697 295
imp 44 698
all 699
* 39 0
= 701 0
ind 44
mul0 39
law 704
mp 702 703 705
* 39 6
= 707 1
+ 43 39
* 39 5
+ 710 39
= 711 1
+ 43 0
s 713
+ 710 0
s 715
= 716 1
s 43
s 710
= 719 295
refl 718
law 721
subst 720 43 1 125 722
= 716 295
add0 43
law 725
refl 714
law 727
subst 724 713 43 726 728
subst 717 718 295 723 729
addS 43 0
law 731
subst 712 714 295 730 732
mulS 39 1
law 734
subst 708 709 295 733 735
intro 736
gen 737
mp 700 706 738
mp 45 696 739
intro 740
* 5 39
= 742 1
+ 338 1
+ 345 5
= 745 1
spec 3 1 125
= 745 13
refl 744
law 749
subst 748 338 0 350 750
subst 746 2 1 747 751
mulS 1 0
law 753
subst 743 744 1 752 754
gen 755
mp 42 741 756
intro 757
* 0 295
= 759 0
imp 37 760
all 761
* 0 0
= 763 0
ind 37
mul0 0
law 766
mp 764 765 767
* 0 6
= 769 1
+ 36 0
+ 577 0
= 772 1
add0 36
law 774
subst 773 36 0 125 775
mulS 0 1
law 777
subst 770 771 0 776 778
intro 779
gen 780
mp 762 768 781
mp 38 758 782
intro 783
+ 82 18
= 785 1
+ 425 5
= 787 1
+ 239 1
+ 17 82
+ 790 1
+ 17 83
= 791 792
spec 225 17 226
spec 793 1 794
= 787 13
= 83 547
spec 15 17 125
spec 797 5 798
refl 19
law 800
subst 796 18 239 799 801
subst 788 789 31 795 802
= 1 787
+ 425 1
+ 82 25
= 805 806
= 191 165
all 808
spec 23 17 125
spec 809 5 810
spec 807 1 811
subst 804 19 20 812 801
subst 786 19 31 803 813
gen 814
gen 815
gen 816
mp 35 784 817
intro 818
+ 17 13
+ 222 17
= 1 821
spec 809 1 810
spec 224 5 823
refl 26
law 825
subst 822 26 820 824 826
= 785 83
refl 20
law 829
subst 828 8 13 265 830
subst 786 820 26 827 831
subst 788 20 26 832 812
gen 833
gen 834
gen 835
mp 30 819 836
intro 837
+ 18 295
+ 17 472
= 839 840
imp 21 841
all 842
+ 8 0
+ 5 305
= 844 845
ind 21
+ 18 0
= 848 1
= 18 25
= 1 307
refl 305
law 852
subst 851 305 1 311 853
refl 8
law 855
subst 850 1 305 854 856
add0 8
law 858
subst 849 8 845 857 859
mp 846 847 860
+ 425 6
= 862 1
s 19
s 787
= 865 1
s 20
s 785
= 868 1
+ 17 9
+ 82 507
= 871 83
= 1 503
refl 472
law 874
subst 873 472 9 558 875
refl 870
law 877
subst 872 9 472 876 878
= 1 871
addS 17 8
law 881
subst 880 870 867 882 878
subst 869 870 840 879 883
= 865 295
refl 864
law 886
subst 885 19 20 125 887
subst 866 867 840 884 888
addS 18 1
law 890
subst 863 864 840 889 891
intro 892
gen 893
mp 843 861 894
gen 895
gen 896
mp 24 838 897
intro 898
+ 295 5
= 472 900
imp 14 901
all 902
= 305 2
ind 14
= 307 1
+ 0 5
= 1 907
refl 2
law 909
subst 908 2 1 747 910
subst 906 1 2 911 311
mp 904 905 912
= 503 1
= 507 1
s 13
+ 6 17
= 1 917
spec 11 1 125
spec 10 5 919
refl 900
law 921
subst 918 900 916 920 922
= 507 295
refl 9
law 925
subst 924 8 13 125 926
subst 915 916 900 923 927
subst 914 9 900 928 558
intro 929
gen 930
mp 903 913 931
gen 932
mp 16 899 933
intro 934
+ 6 295
s 472
= 936 937
imp 10 938
all 939
+ 295 0
= 941 306
ind 10
+ 6 0
= 944 1
= 6 295
subst 946 1 305 854 323
add0 295
law 948
subst 945 295 306 947 949
mp 942 943 950
+ 630 6
= 952 1
s 7
+ 630 5
s 955
= 956 1
s 9
s 507
= 959 295
refl 958
law 961
subst 960 9 472 876 962
= 956 295
refl 954
law 965
subst 964 7 9 125 966
subst 957 958 937 963 967
addS 6 1
law 969
subst 953 954 937 968 970
intro 971
gen 972
mp 940 951 973
gen 974
mp 12 935 975
intro 976
+ 0 295
= 978 295
imp 3 979
all 980
+ 0 0
= 982 0
ind 3
add0 0
law 985
mp 983 984 986
+ 0 6
= 988 1
s 2
s 907
= 991 295
refl 990
law 993
subst 992 2 1 125 994
addS 0 1
law 996
subst 989 990 295 995 997
intro 998
gen 999
mp 981 987 1000
mp 4 977 1001"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
