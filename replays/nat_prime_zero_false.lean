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
= 4 0
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 0
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
= 3 0
imp 17 18
imp 15 19
all 20
imp 21 6
imp 9 22
imp 23 6
imp 24 6"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
s 51
+ 119 1
= 120 0
imp 121 89
all 122
imp 123 89
= 59 0
imp 125 89
all 126
imp 127 89
= 1 51
imp 129 89
= 1 0
imp 130 131
imp 128 132
all 133
imp 134 89
imp 124 135
imp 136 89
imp 137 89
hyp
mp 137 139 139
intro 140
intro 141
= 120 51
imp 143 89
all 144
imp 145 89
spec 117 51 139
= 2 51
imp 148 89
all 149
imp 150 89
= 120 5
imp 152 89
all 153
imp 154 89
imp 92 155
imp 124 156
= 120 17
imp 158 89
all 159
imp 160 89
imp 103 155
imp 161 162
all 163
spec 111 119 139
spec 164 0 165
spec 157 51 166
mp 124 139 139
intro 168
intro 169
mp 136 139 170
intro 171
dne 172
mp 124 167 173
spec 92 51 139
mp 151 174 175
mp 146 147 176
intro 177
mp 138 142 178
intro 179
s 1
= 181 0
nz 1
law 183
+ 5 181
+ 5 0
= 185 186
+ 1 6
+ 1 0
= 188 189
= 6 0
imp 190 191
s 17
+ 1 193
= 194 13
= 193 5
imp 195 196
all 197
spec 46 181 139
spec 198 0 199
spec 192 5 200
+ 17 6
= 202 1
+ 193 5
= 204 1
+ 17 0
= 1 206
add0 5
law 208
refl 186
law 210
subst 207 186 5 209 211
subst 205 5 186 212 139
+ 51 13
= 1 204
+ 51 5
+ 216 1
+ 51 17
+ 218 5
= 219 1
+ 51 8
+ 51 18
+ 51 1
= 222 223
= 25 42
spec 15 5 139
spec 225 1 226
refl 221
law 228
subst 224 8 13 227 229
+ 218 1
+ 51 25
= 231 232
= 217 221
all 234
spec 23 51 139
spec 235 5 236
spec 233 1 237
subst 220 221 214 230 238
= 204 13
= 193 1
+ 5 51
spec 225 51 226
+ 17 51
= 1 244
= 244 1
s 186
s 206
= 248 181
refl 247
law 250
subst 249 186 5 209 251
addS 5 0
law 253
subst 246 247 6 252 254
refl 242
law 256
subst 245 242 6 255 257
subst 241 242 216 243 258
refl 7
law 260
subst 240 6 216 259 261
subst 205 217 214 239 262
subst 215 7 214 263 261
+ 5 223
+ 17 216
= 266 1
+ 17 223
= 268 232
+ 94 8
+ 5 95
= 270 271
all 272
spec 34 5 139
spec 273 51 274
spec 269 1 275
subst 267 221 214 230 276
= 202 25
= 6 1
+ 1 51
spec 15 1 139
spec 14 51 281
= 1 242
= 242 1
s 189
= 247 181
add0 1
law 287
refl 285
law 289
subst 286 189 1 288 290
addS 1 0
law 292
subst 284 285 181 291 293
refl 280
law 295
subst 283 280 181 294 296
subst 279 280 223 282 297
refl 185
law 299
subst 278 181 223 298 300
subst 203 265 214 277 301
subst 203 214 7 264 302
subst 203 7 186 213 303
mp 187 201 304
mp 182 184 305
mp 89 139 306
intro 307
gen 308
mp 115 139 309
intro 310
dne 311
intro 312
gen 313
mp 118 180 314
intro 315
v n4
+ 317 1
= 318 17
imp 319 89
all 320
imp 321 89
v n5
+ 323 1
= 324 94
imp 325 89
all 326
imp 327 89
+ 317 8
= 329 17
spec 326 8 139
+ 323 18
= 332 1
= 1 94
+ 317 5
= 1 335
refl 95
law 337
subst 336 95 17 139 338
refl 17
law 340
subst 334 17 95 339 341
= 332 13
= 1 317
+ 323 17
= 1 345
refl 335
law 347
subst 346 335 94 139 348
refl 94
law 350
subst 344 94 335 349 351
+ 5 317
+ 1 353
+ 335 1
+ 345 5
= 1 356
= 356 1
+ 353 1
+ 17 323
+ 360 5
= 361 1
+ 1 317
+ 5 363
spec 273 1 274
spec 32 317 365
+ 5 318
+ 323 5
+ 17 368
= 369 25
+ 1 323
= 324 371
spec 15 317 139
spec 372 1 373
refl 367
law 375
subst 370 318 363 374 376
+ 360 1
+ 17 324
= 378 379
+ 94 5
+ 381 1
= 382 270
all 383
spec 23 5 139
spec 384 317 385
spec 380 1 386
subst 362 367 364 377 387
subst 362 364 354 366 388
= 356 13
spec 372 5 373
refl 355
law 392
subst 390 335 353 391 393
subst 358 359 354 389 394
subst 357 355 354 395 393
+ 317 13
+ 5 17
+ 323 398
= 399 1
+ 1 335
+ 5 345
= 402 8
refl 401
law 404
subst 403 335 353 391 405
+ 323 8
+ 5 324
= 407 408
v n6
+ 410 8
+ 410 1
+ 5 412
= 411 413
all 414
spec 34 317 139
spec 415 1 416
spec 409 5 417
subst 400 401 354 406 418
= 332 324
refl 329
law 421
subst 420 8 13 227 422
subst 333 397 354 419 423
subst 333 354 355 396 424
subst 343 335 94 352 425
subst 333 95 17 342 426
mp 330 331 427
intro 428
mp 328 139 429
intro 430
gen 431
mp 98 139 432
intro 433
dne 434
mp 322 139 435
intro 436
gen 437
mp 98 139 438
intro 439
dne 440
intro 441
intro 442
gen 443
gen 444
gen 445
mp 112 316 446
intro 447
spec 90 1 139
spec 3 1 139
mp 3 449 450
intro 451
gen 452
mp 93 448 453
intro 454
* 69 181
* 5 181
* 17 457
= 456 458
imp 84 459
all 460
* 59 0
* 1 0
* 5 463
= 462 464
ind 84
* 69 0
= 467 1
= 0 1
* 5 0
* 17 0
= 471 70
= 1 470
mul0 1
law 474
refl 463
law 476
subst 473 463 0 475 477
refl 470
law 479
subst 472 0 463 478 480
= 1 471
mul0 5
law 483
subst 482 470 0 484 480
subst 469 470 464 481 485
mul0 59
law 487
subst 468 0 464 486 488
mp 465 466 489
* 94 17
* 491 6
= 492 1
+ 82 69
* 491 5
+ 495 491
= 496 1
+ 83 69
* 94 69
+ 499 491
= 500 1
+ 59 5
* 17 502
+ 69 17
* 94 504
* 94 1
= 505 506
* 17 6
= 1 508
mulS 5 1
law 510
refl 457
law 512
subst 509 457 502 511 513
refl 503
law 515
subst 507 502 457 514 516
= 1 505
+ 69 1
* 94 519
+ 499 506
= 520 521
* 317 8
* 317 5
* 317 1
+ 524 525
= 523 526
all 527
spec 74 17 139
spec 528 59 529
spec 522 5 530
subst 518 503 498 531 516
subst 501 503 458 517 532
+ 1 491
= 496 534
refl 494
law 536
subst 535 82 83 139 537
subst 497 498 458 533 538
mulS 69 1
law 540
subst 493 494 458 539 541
intro 542
gen 543
mp 461 490 544
gen 545
gen 546
mp 87 455 547
intro 548
+ 94 17
* 550 5
= 551 1
* 1 18
* 5 550
= 554 1
* 1 17
+ 556 64
* 5 94
* 5 17
+ 558 559
= 560 1
+ 70 64
* 94 5
+ 563 559
+ 563 1
= 564 565
spec 66 1 139
spec 65 5 567
refl 562
law 569
subst 566 64 59 568 570
+ 1 559
= 560 572
spec 65 17 567
refl 557
law 575
subst 573 556 70 574 576
subst 561 562 77 571 577
* 5 95
+ 558 59
= 579 580
spec 74 1 139
spec 73 17 582
spec 581 5 583
subst 555 557 77 578 584
* 550 1
* 1 550
= 586 587
spec 66 18 139
spec 588 1 589
subst 552 553 77 585 590
gen 591
gen 592
gen 593
mp 81 549 594
intro 595
* 17 185
* 17 181
+ 69 598
= 597 599
imp 72 600
all 601
* 5 189
+ 59 470
= 603 604
ind 72
* 17 186
= 607 1
= 69 1
+ 59 0
+ 69 0
= 611 519
refl 610
law 613
subst 612 0 470 485 614
= 1 611
add0 59
law 617
subst 616 610 59 618 614
subst 609 610 604 615 619
= 607 70
refl 603
law 622
subst 621 189 1 288 623
subst 608 59 604 620 624
mp 605 606 625
* 94 202
= 627 1
* 17 9
s 18
* 94 630
= 631 1
+ 68 17
* 94 18
+ 634 94
= 635 1
+ 71 17
+ 491 563
+ 638 94
= 639 1
+ 70 17
+ 69 641
+ 563 94
+ 491 643
+ 491 1
= 644 645
* 94 6
= 1 647
mulS 17 1
law 649
refl 598
law 651
subst 648 598 641 650 652
refl 642
law 654
subst 646 641 598 653 655
+ 638 1
+ 491 565
= 657 658
* 317 94
+ 660 5
+ 661 1
+ 660 8
= 662 663
all 664
spec 23 69 139
spec 665 70 666
spec 659 17 667
subst 640 642 599 656 668
+ 1 94
= 635 670
refl 633
law 672
subst 671 68 71 139 673
subst 636 637 599 669 674
mulS 17 8
law 676
subst 632 633 599 675 677
= 627 506
addS 5 1
law 680
refl 597
law 682
subst 679 185 9 681 683
subst 628 629 599 678 684
intro 685
gen 686
mp 602 626 687
gen 688
gen 689
mp 75 596 690
intro 691
* 181 5
= 457 693
imp 65 694
all 695
= 463 48
ind 65
= 470 1
* 0 5
= 1 700
spec 49 1 139
refl 48
law 703
subst 701 48 0 702 704
subst 699 0 48 705 475
mp 697 698 706
= 508 1
= 504 1
+ 64 5
* 6 17
= 1 711
spec 62 1 139
spec 61 5 713
refl 693
law 715
subst 712 693 710 714 716
= 504 42
refl 502
law 719
subst 718 59 64 139 720
subst 709 710 693 717 721
subst 708 502 693 722 511
intro 723
gen 724
mp 696 707 725
gen 726
mp 67 692 727
intro 728
* 6 181
+ 457 181
= 730 731
imp 61 732
all 733
* 181 0
+ 463 0
= 735 736
ind 61
* 6 0
= 739 1
+ 470 0
= 1 741
add0 463
law 743
refl 736
law 745
subst 742 736 463 744 746
subst 469 463 736 747 478
mul0 181
law 749
subst 740 0 736 748 750
mp 737 738 751
* 193 6
= 753 1
+ 58 6
* 193 5
+ 756 193
= 757 1
+ 60 6
+ 69 5
+ 760 193
= 761 1
+ 60 5
s 763
+ 760 17
s 765
= 766 1
+ 502 1
s 768
+ 504 5
s 770
= 771 1
+ 502 181
+ 504 6
= 774 188
refl 773
law 776
subst 775 502 457 514 777
= 1 774
addS 502 1
law 780
subst 779 773 769 781 777
subst 772 773 731 778 782
= 766 181
+ 760 1
+ 519 5
= 785 786
+ 491 5
+ 788 1
+ 645 5
= 789 790
all 791
spec 29 59 139
spec 792 1 793
spec 787 5 794
refl 764
law 796
subst 784 763 768 795 797
subst 767 769 731 783 798
addS 60 5
law 800
subst 762 764 731 799 801
= 757 194
refl 755
law 804
subst 803 58 60 139 805
subst 758 759 731 802 806
mulS 6 1
law 808
subst 754 755 731 807 809
intro 810
gen 811
mp 734 752 812
gen 813
mp 63 729 814
intro 815
* 51 181
= 817 181
imp 56 818
all 819
* 51 0
= 821 0
ind 56
mul0 51
law 824
mp 822 823 825
* 51 6
= 827 1
+ 55 51
* 51 5
+ 830 51
= 831 1
+ 55 0
s 833
+ 830 0
s 835
= 836 1
s 55
s 830
= 839 181
refl 838
law 841
subst 840 55 1 139 842
= 836 181
add0 55
law 845
refl 834
law 847
subst 844 833 55 846 848
subst 837 838 181 843 849
addS 55 0
law 851
subst 832 834 181 850 852
mulS 51 1
law 854
subst 828 829 181 853 855
intro 856
gen 857
mp 820 826 858
mp 57 816 859
intro 860
* 5 51
= 862 1
+ 463 1
+ 470 5
= 865 1
= 865 13
refl 864
law 868
subst 867 463 0 475 869
subst 866 2 1 450 870
mulS 1 0
law 872
subst 863 864 1 871 873
gen 874
mp 54 861 875
intro 876
* 0 181
= 878 0
imp 49 879
all 880
* 0 0
= 882 0
ind 49
mul0 0
law 885
mp 883 884 886
* 0 6
= 888 1
+ 48 0
+ 700 0
= 891 1
add0 48
law 893
subst 892 48 0 139 894
mulS 0 1
law 896
subst 889 890 0 895 897
intro 898
gen 899
mp 881 887 900
mp 50 877 901
intro 902
= 95 25
= 94 17
imp 904 905
= 318 8
= 317 5
imp 907 908
all 909
spec 40 17 139
spec 910 5 911
spec 906 1 912
= 381 1
+ 5 94
= 915 1
spec 14 5 281
subst 916 13 8 917 139
= 95 670
spec 15 17 139
spec 919 1 920
subst 914 42 8 918 921
mp 36 913 922
intro 923
gen 924
gen 925
gen 926
mp 47 903 927
intro 928
+ 17 181
= 930 185
imp 931 37
imp 38 932
all 933
= 186 189
= 5 1
imp 935 936
ind 38
= 17 1
= 206 1
subst 940 189 1 288 139
subst 939 186 1 941 212
intro 942
mp 937 938 943
s 25
= 945 9
inj 25 8
law 947
s 381
= 949 1
+ 94 6
= 951 1
subst 952 185 9 681 139
= 1 951
addS 17 1
law 955
refl 930
law 957
subst 954 930 945 956 958
subst 950 930 9 953 959
mp 946 948 960
mp 36 139 961
intro 962
intro 963
gen 964
mp 934 944 965
gen 966
gen 967
mp 41 929 968
intro 969
+ 94 18
= 971 1
+ 550 5
= 973 1
+ 398 1
+ 17 94
+ 976 1
+ 17 95
= 977 978
spec 384 17 385
spec 979 1 980
= 973 13
spec 919 5 920
refl 19
law 984
subst 982 18 398 983 985
subst 974 975 31 981 986
= 1 973
+ 550 1
+ 94 25
= 989 990
= 355 329
all 992
spec 23 17 139
spec 993 5 994
spec 991 1 995
subst 988 19 20 996 985
subst 972 19 31 987 997
gen 998
gen 999
gen 1000
mp 35 970 1001
intro 1002
+ 17 13
+ 381 17
= 1 1005
spec 993 1 994
spec 383 5 1007
refl 26
law 1009
subst 1006 26 1004 1008 1010
= 971 95
refl 20
law 1013
subst 1012 8 13 227 1014
subst 972 1004 26 1011 1015
subst 974 20 26 1016 996
gen 1017
gen 1018
gen 1019
mp 30 1003 1020
intro 1021
+ 18 181
+ 17 185
= 1023 1024
imp 21 1025
all 1026
+ 8 0
+ 5 189
= 1028 1029
ind 21
+ 18 0
= 1032 1
= 18 25
= 1 186
refl 189
law 1036
subst 1035 189 1 288 1037
refl 8
law 1039
subst 1034 1 189 1038 1040
add0 8
law 1042
subst 1033 8 1029 1041 1043
mp 1030 1031 1044
+ 550 6
= 1046 1
s 19
s 973
= 1049 1
s 20
s 971
= 1052 1
+ 17 9
+ 94 630
= 1055 95
= 1 202
subst 1057 185 9 681 300
refl 1054
law 1059
subst 1056 9 185 1058 1060
= 1 1055
addS 17 8
law 1063
subst 1062 1054 1051 1064 1060
subst 1053 1054 1024 1061 1065
= 1049 181
refl 1048
law 1068
subst 1067 19 20 139 1069
subst 1050 1051 1024 1066 1070
addS 18 1
law 1072
subst 1047 1048 1024 1071 1073
intro 1074
gen 1075
mp 1027 1045 1076
gen 1077
gen 1078
mp 24 1022 1079
intro 1080
+ 181 5
= 185 1082
imp 14 1083
all 1084
= 189 2
ind 14
= 186 1
+ 0 5
= 1 1089
refl 2
law 1091
subst 1090 2 1 450 1092
subst 1088 1 2 1093 288
mp 1086 1087 1094
= 630 1
s 13
+ 6 17
= 1 1098
spec 11 1 139
spec 10 5 1100
refl 1082
law 1102
subst 1099 1082 1097 1101 1103
= 630 181
refl 9
law 1106
subst 1105 8 13 139 1107
subst 1096 1097 1082 1104 1108
subst 203 9 1082 1109 681
intro 1110
gen 1111
mp 1085 1095 1112
gen 1113
mp 16 1081 1114
intro 1115
+ 6 181
s 185
= 1117 1118
imp 10 1119
all 1120
+ 181 0
= 1122 285
ind 10
+ 6 0
= 1125 1
= 6 181
refl 181
law 1128
subst 1127 1 189 1038 1129
add0 181
law 1131
subst 1126 181 285 1130 1132
mp 1123 1124 1133
+ 193 6
= 1135 1
s 7
s 204
= 1138 1
s 9
s 630
= 1141 181
refl 1140
law 1143
subst 1142 9 185 1058 1144
= 1138 181
refl 1137
law 1147
subst 1146 7 9 139 1148
subst 1139 1140 1118 1145 1149
addS 6 1
law 1151
subst 1136 1137 1118 1150 1152
intro 1153
gen 1154
mp 1121 1134 1155
gen 1156
mp 12 1116 1157
intro 1158
+ 0 181
= 1160 181
imp 3 1161
all 1162
+ 0 0
= 1164 0
ind 3
add0 0
law 1167
mp 1165 1166 1168
+ 0 6
= 1170 1
s 2
s 1089
= 1173 181
refl 1172
law 1175
subst 1174 2 1 139 1176
addS 0 1
law 1178
subst 1171 1172 181 1177 1179
intro 1180
gen 1181
mp 1163 1169 1182
mp 4 1159 1183"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = 0)))) → False)) → False) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) → (((n0 = (Nat.succ 0)) → False) → (n0 = 0))))) → False) :=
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
