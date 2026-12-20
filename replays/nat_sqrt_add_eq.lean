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
v n0
+ 0 1
v n1
+ 3 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
* 3 3
+ 10 1
* 0 0
v n3
+ 12 13
= 11 14
imp 15 6
all 16
imp 17 6
s 14
+ 19 1
s 3
* 21 21
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 18 27
imp 28 6
= 1 3
imp 29 30
all 31
imp 9 32
all 33
all 34"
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
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 1 0
imp 163 83
s 1
= 5 165
imp 166 83
all 167
imp 168 83
imp 164 169
all 170
imp 97 83
= 8 17
imp 173 83
all 174
imp 175 83
imp 172 176
all 177
all 178
imp 93 83
= 149 5
imp 181 83
all 182
imp 183 83
imp 180 184
imp 97 185
all 186
all 187
imp 176 93
imp 97 189
all 190
all 191
= 7 17
imp 193 83
all 194
imp 195 83
imp 172 196
all 197
all 198
imp 184 83
imp 200 176
all 201
all 202
* 17 17
+ 204 1
= 205 101
imp 206 83
all 207
imp 208 83
* 5 5
+ 210 1
= 211 101
imp 212 83
all 213
imp 214 83
s 101
+ 216 1
* 6 6
= 217 218
imp 219 83
all 220
imp 221 83
imp 222 83
imp 215 223
imp 224 83
imp 225 97
imp 209 226
all 227
all 228
all 229
* 148 148
= 217 231
imp 232 83
all 233
imp 234 83
imp 235 83
imp 209 236
imp 237 83
imp 225 93
imp 238 239
all 240
all 241
all 242
+ 5 5
= 25 244
imp 245 83
all 246
imp 247 83
+ 210 17
= 211 249
imp 250 83
all 251
imp 252 83
s 249
+ 254 1
= 255 218
imp 256 83
all 257
imp 258 83
imp 259 83
imp 253 260
imp 261 83
imp 248 262
all 263
all 264
+ 204 101
= 205 266
imp 267 83
all 268
imp 269 83
s 266
+ 271 1
= 272 231
imp 273 83
all 274
imp 275 83
imp 276 83
imp 270 277
imp 278 83
= 211 266
imp 280 83
all 281
imp 282 83
= 272 218
imp 284 83
all 285
imp 286 83
imp 287 83
imp 283 288
imp 289 83
* 101 101
+ 291 116
= 205 292
imp 293 83
all 294
imp 295 83
s 292
+ 297 1
= 298 231
imp 299 83
all 300
imp 301 83
imp 302 83
imp 296 303
imp 304 83
= 211 292
imp 306 83
all 307
imp 308 83
= 298 218
imp 310 83
all 311
imp 312 83
imp 313 83
imp 309 314
imp 315 83
imp 316 93
imp 305 317
* 116 116
v n5
+ 319 320
= 205 321
imp 322 83
all 323
imp 324 83
s 321
+ 326 1
= 327 231
imp 328 83
all 329
imp 330 83
imp 331 83
imp 325 332
imp 333 83
= 211 321
imp 335 83
all 336
imp 337 83
= 327 218
imp 339 83
all 340
imp 341 83
imp 342 83
imp 338 343
imp 344 83
imp 345 93
imp 334 346
all 347
hyp
spec 242 249 349
spec 348 1 350
spec 318 5 351
mp 290 352 349
+ 17 17
= 102 354
imp 355 83
all 356
imp 357 83
= 117 244
imp 359 83
all 360
imp 361 83
+ 210 116
= 211 363
imp 364 83
all 365
imp 366 83
s 363
+ 368 1
= 369 218
imp 370 83
all 371
imp 372 83
imp 373 83
imp 367 374
imp 375 83
imp 362 376
spec 264 17 349
spec 377 5 378
mp 358 379 349
mp 279 353 380
intro 381
gen 382
intro 383
gen 384
gen 385
intro 386
* 1 1
+ 388 5
= 389 389
spec 251 5 349
refl 389
law 392
mp 390 391 393
intro 394
mp 253 349 395
= 255 254
imp 397 83
all 398
imp 399 83
= 272 271
imp 401 83
all 402
imp 403 83
= 272 5
imp 405 83
all 406
imp 407 83
imp 408 408
imp 404 409
* 165 165
= 298 17
imp 412 83
all 413
imp 414 83
= 298 5
imp 416 83
all 417
imp 418 83
imp 97 419
imp 415 420
all 421
s 389
spec 114 423 349
spec 422 423 424
spec 410 411 425
= 423 423
= 254 1
imp 428 408
spec 99 423 349
spec 429 423 430
refl 423
law 432
mp 427 431 433
mp 400 426 434
+ 210 244
s 436
+ 437 1
= 438 218
imp 439 83
all 440
imp 441 83
= 255 437
imp 443 83
all 444
imp 445 83
+ 204 354
s 447
= 272 448
imp 449 83
all 450
imp 451 83
+ 448 1
= 453 5
imp 454 83
all 455
imp 456 83
imp 457 408
imp 452 458
+ 1 1
+ 388 460
s 461
spec 422 462 424
spec 459 411 463
+ 249 1
= 465 436
imp 466 83
all 467
imp 468 83
+ 266 1
= 470 5
imp 471 83
all 472
imp 473 83
= 272 6
imp 475 83
all 476
imp 477 83
imp 474 478
spec 155 389 349
spec 479 461 480
= 211 210
imp 482 83
all 483
imp 484 83
= 205 204
imp 486 83
all 487
imp 488 83
+ 204 5
= 470 490
imp 491 83
all 492
imp 493 83
imp 110 494
imp 489 495
+ 291 1
= 497 291
imp 498 83
all 499
imp 500 83
+ 291 17
+ 502 1
+ 291 5
= 503 504
imp 505 83
all 506
imp 507 83
imp 97 508
imp 501 509
all 510
+ 319 1
= 512 101
imp 513 83
all 514
imp 515 83
+ 319 17
+ 517 1
= 518 124
imp 519 83
all 520
imp 521 83
imp 97 522
imp 516 523
all 524
all 525
spec 133 388 349
spec 526 388 527
spec 511 5 528
spec 496 460 529
spec 86 388 349
mp 485 530 531
mp 248 532 349
mp 469 481 533
mp 446 464 534
= 462 411
= 437 1
imp 537 457
spec 99 462 349
spec 538 411 539
+ 1 388
+ 1 541
+ 51 542
= 1 218
= 218 1
+ 51 1
* 546 546
+ 51 5
* 548 548
= 549 1
+ 546 541
+ 548 1
+ 51 8
= 552 553
all 554
spec 23 51 349
spec 555 1 556
spec 554 541 557
* 51 546
* 1 546
+ 559 560
* 51 548
* 5 548
+ 562 563
= 564 1
+ 546 560
+ 548 563
= 567 552
= 563 1
+ 52 388
* 5 51
+ 571 210
+ 1 210
= 572 573
spec 53 1 349
refl 570
law 576
subst 574 52 1 575 577
* 5 546
+ 571 59
= 579 580
spec 74 1 349
spec 73 51 582
spec 581 1 583
subst 569 570 541 578 584
refl 566
law 586
subst 568 560 541 585 587
+ 1 563
= 564 589
= 562 1
* 51 51
+ 592 55
* 51 5
+ 592 594
= 595 1
+ 51 55
+ 51 594
= 598 546
spec 56 1 349
refl 597
law 601
subst 599 55 1 600 602
+ 1 594
= 595 604
spec 56 51 349
refl 593
law 607
subst 605 592 51 606 608
subst 596 597 546 603 609
= 559 593
* 51 8
+ 594 55
= 612 613
all 614
spec 74 51 349
spec 615 51 616
spec 611 1 617
subst 591 593 546 610 618
refl 561
law 620
subst 590 559 546 619 621
subst 565 566 551 588 622
* 548 1
+ 55 59
= 624 625
all 626
spec 80 51 349
spec 627 1 628
spec 626 546 629
subst 550 561 551 623 630
subst 550 551 543 558 631
* 546 165
* 548 6
= 634 624
= 6 1
+ 1 51
spec 15 1 349
spec 14 51 638
+ 5 51
= 1 640
= 640 1
+ 1 0
s 643
+ 5 0
s 645
= 646 165
add0 1
law 648
refl 644
law 650
subst 647 643 1 649 651
addS 1 0
law 653
subst 642 644 165 652 654
refl 637
law 656
subst 641 637 165 655 657
subst 636 637 546 639 658
refl 633
law 660
subst 635 165 546 659 661
* 1 6
= 218 663
refl 411
law 665
subst 664 165 546 659 666
subst 545 633 547 662 667
subst 545 547 543 632 668
subst 544 411 543 669 666
+ 542 51
+ 5 210
+ 5 672
+ 673 51
= 674 1
+ 51 541
+ 1 676
+ 5 546
= 678 553
spec 34 1 349
spec 33 51 680
spec 679 541 681
+ 541 51
+ 1 683
+ 672 51
+ 5 685
= 686 8
= 685 1
+ 51 388
+ 1 689
spec 679 388 681
+ 388 51
+ 1 692
+ 210 51
+ 5 694
= 695 8
= 211 573
spec 15 388 349
spec 697 51 698
refl 693
law 700
subst 696 692 689 699 701
+ 672 1
+ 5 211
= 703 704
spec 23 1 349
spec 22 388 706
spec 705 51 707
subst 688 693 690 702 708
subst 688 690 676 691 709
refl 684
law 711
subst 687 683 676 710 712
+ 673 1
+ 5 703
= 714 715
spec 22 541 706
spec 716 51 717
subst 675 684 677 713 718
subst 675 677 543 682 719
s 542
= 1 674
+ 542 0
s 723
+ 673 0
s 725
= 726 165
add0 542
law 728
refl 724
law 730
subst 727 723 542 729 731
addS 542 0
law 733
subst 675 724 721 732 734
refl 671
law 736
subst 722 671 721 735 737
= 437 165
= 436 1
+ 388 1
+ 1 741
+ 210 5
+ 5 743
= 744 8
spec 697 1 698
refl 742
law 747
subst 745 741 541 746 748
+ 210 8
= 750 704
+ 204 8
+ 5 205
= 752 753
all 754
spec 34 388 349
spec 755 1 756
spec 751 1 757
subst 740 742 542 749 758
refl 462
law 760
subst 739 461 542 759 761
subst 537 721 671 738 762
subst 537 671 543 720 763
subst 537 543 411 670 764
mp 536 540 765
mp 442 535 766
mp 259 435 767
mp 259 396 768
intro 769
intro 770
gen 771
gen 772
mp 265 387 773
intro 774
= 8 101
imp 776 83
all 777
imp 778 83
= 17 1
imp 779 780
imp 110 781
spec 191 5 349
spec 782 1 783
= 497 116
imp 785 83
all 786
imp 787 83
= 211 116
imp 789 83
all 790
imp 791 83
s 116
+ 793 1
= 794 218
imp 795 83
all 796
imp 797 83
imp 798 83
imp 792 799
imp 800 83
imp 801 110
imp 788 802
= 205 320
imp 804 83
all 805
imp 806 83
= 211 320
imp 808 83
all 809
imp 810 83
s 320
+ 812 1
= 813 218
imp 814 83
all 815
imp 816 83
imp 817 83
imp 811 818
imp 819 83
imp 820 97
imp 807 821
all 822
spec 229 17 349
spec 823 5 824
spec 803 1 825
mp 209 349 349
intro 827
intro 828
mp 237 349 829
intro 830
dne 831
mp 209 826 832
mp 225 833 349
mp 97 784 834
= 205 116
imp 836 83
all 837
imp 838 83
imp 801 97
imp 839 840
spec 823 1 824
spec 841 5 842
mp 215 349 349
intro 844
intro 845
mp 224 349 846
intro 847
dne 848
mp 215 843 849
mp 238 850 349
mp 176 835 851
intro 852
intro 853
gen 854
gen 855
gen 856
mp 243 775 857
intro 858
imp 196 83
spec 202 1 349
spec 201 5 861
= 217 101
imp 863 83
all 864
imp 865 83
spec 161 17 349
+ 218 1
= 868 101
imp 869 83
all 870
imp 871 83
= 794 231
imp 873 83
all 874
imp 875 83
+ 231 1
= 877 5
imp 878 83
all 879
imp 880 83
= 794 5
imp 882 83
all 883
imp 884 83
imp 881 885
imp 876 886
= 813 17
imp 888 83
all 889
imp 890 83
= 813 5
imp 892 83
all 893
imp 894 83
imp 97 895
imp 891 896
all 897
spec 114 148 349
spec 898 411 899
spec 887 17 900
mp 222 349 349
intro 902
intro 903
mp 224 349 904
intro 905
dne 906
mp 222 901 907
= 868 204
imp 909 83
all 910
imp 911 83
= 877 291
imp 913 83
all 914
imp 915 83
= 497 5
imp 917 83
all 918
imp 919 83
imp 920 881
imp 916 921
* 216 216
+ 923 1
= 924 17
imp 925 83
all 926
imp 927 83
= 924 5
imp 929 83
all 930
imp 931 83
imp 97 932
imp 928 933
all 934
spec 114 411 349
spec 935 210 936
spec 922 17 937
= 149 101
imp 939 83
all 940
imp 941 83
= 877 137
imp 943 83
all 944
imp 945 83
imp 184 946
imp 942 947
= 217 116
imp 949 83
all 950
imp 951 83
* 216 17
+ 953 1
* 116 5
= 954 955
imp 956 83
all 957
imp 958 83
imp 97 959
imp 952 960
all 961
= 794 101
imp 963 83
all 964
imp 965 83
* 793 17
+ 967 1
= 968 137
imp 969 83
all 970
imp 971 83
imp 97 972
imp 966 973
all 974
all 975
spec 146 165 349
spec 976 5 977
spec 962 165 978
spec 948 5 979
mp 196 980 349
mp 196 981 349
mp 912 938 982
mp 209 983 349
mp 872 908 984
mp 866 867 985
intro 986
mp 860 862 987
intro 988
intro 989
gen 990
gen 991
gen 992
mp 230 859 993
intro 994
imp 176 83
spec 198 1 349
spec 197 5 997
mp 996 998 349
mp 184 349 999
intro 1000
dne 1001
intro 1002
gen 1003
gen 1004
mp 203 995 1005
intro 1006
= 1 5
imp 1008 83
spec 187 1 349
spec 186 5 1010
imp 110 83
imp 1012 779
spec 178 5 349
spec 1013 1 1014
mp 172 1015 349
mp 176 1011 1016
imp 780 110
spec 99 5 349
spec 1018 1 1019
refl 1
law 1021
subst 1008 1 5 349 1022
mp 93 1020 1023
mp 97 349 1024
intro 1025
mp 1009 1017 1026
intro 1027
gen 1028
gen 1029
mp 199 1007 1030
intro 1031
= 149 17
imp 1033 83
all 1034
imp 1035 83
spec 161 5 349
= 217 17
imp 1038 83
all 1039
imp 1040 83
= 217 5
imp 1042 83
all 1043
imp 1044 83
imp 97 1045
imp 1041 1046
= 794 17
imp 1048 83
all 1049
imp 1050 83
imp 97 885
imp 1051 1052
all 1053
spec 114 6 349
spec 1054 1 1055
spec 1047 5 1056
imp 780 83
imp 1058 1045
imp 110 1059
spec 187 5 349
spec 1060 1 1061
mp 97 1062 349
mp 180 1063 349
mp 184 1057 1064
mp 176 1065 349
mp 1036 1037 1066
intro 1067
dne 1068
intro 1069
intro 1070
gen 1071
gen 1072
mp 192 1032 1073
intro 1074
spec 170 1 349
mp 164 1076 349
spec 964 1 349
+ 793 5
= 1079 1
= 1 101
= 1 122
refl 124
law 1083
subst 1082 124 17 349 1084
refl 17
law 1086
subst 1081 17 124 1085 1087
= 1079 117
= 1 17
refl 5
law 1091
subst 1090 5 165 349 1092
+ 1 101
+ 51 1094
+ 101 165
+ 116 6
= 1 1097
= 1097 1
+ 101 546
+ 116 548
= 1101 1
+ 51 102
+ 116 5
+ 51 1104
= 1105 546
+ 1 116
= 117 1107
spec 15 101 349
spec 1108 1 1109
refl 1103
law 1111
subst 1106 102 1094 1110 1112
+ 116 546
+ 51 117
= 1114 1115
+ 320 8
+ 320 1
+ 5 1118
= 1117 1119
all 1120
spec 34 101 349
spec 1121 51 1122
spec 1116 1 1123
subst 1102 1103 1095 1113 1124
= 1097 117
refl 1096
law 1127
subst 1126 165 546 659 1128
subst 1099 1100 1095 1125 1129
subst 1098 1096 1095 1130 1128
+ 51 101
+ 1132 1
+ 51 116
+ 1134 5
= 1135 1
+ 1134 1
= 1137 1115
spec 555 101 556
spec 1138 1 1139
subst 1136 1103 1095 1113 1140
= 1079 13
= 793 1
+ 101 51
spec 1108 51 1109
+ 116 51
= 1 1146
= 1146 1
+ 101 0
s 1149
+ 116 0
s 1151
= 1152 165
add0 101
law 1154
refl 1150
law 1156
subst 1153 1149 101 1155 1157
addS 101 0
law 1159
subst 1148 1150 216 1158 1160
refl 1144
law 1162
subst 1147 1144 216 1161 1163
subst 1143 1144 1132 1145 1164
refl 217
law 1166
subst 1142 216 1132 1165 1167
subst 1080 1133 1095 1141 1168
subst 1080 1095 1096 1131 1169
subst 1089 165 5 1093 1170
subst 1080 124 17 1088 1171
mp 1038 1078 1172
intro 1173
mp 966 349 1174
intro 1175
gen 1176
mp 168 1077 1177
intro 1178
dne 1179
mp 1041 349 1180
intro 1181
= 101 1
= 101 102
subst 1008 1 0 349 1022
= 1 1149
+ 17 0
add0 17
law 1188
refl 1187
law 1190
subst 1186 1187 17 1189 1191
subst 1184 0 1 1185 1192
subst 1183 25 5 349 1193
mp 37 349 1194
intro 1195
dne 1196
mp 1041 349 1197
intro 1198
mp 164 1182 1199
intro 1200
dne 1201
mp 1041 349 1202
intro 1203
gen 1204
mp 96 349 1205
intro 1206
dne 1207
intro 1208
intro 1209
gen 1210
gen 1211
mp 188 1075 1212
intro 1213
= 8 148
imp 1215 83
all 1216
imp 1217 83
imp 200 1218
all 1219
imp 178 1220
all 1221
imp 91 83
= 8 0
imp 1224 83
all 1225
imp 1226 83
imp 1223 1227
all 1228
ind 178
spec 91 1 349
mp 91 349 1231
intro 1232
dne 1233
intro 1234
gen 1235
mp 1229 1230 1236
= 25 216
imp 1238 83
all 1239
imp 1240 83
= 8 793
imp 1242 83
all 1243
imp 1244 83
spec 155 1 349
spec 154 17 1246
= 117 5
imp 1248 83
all 1249
imp 1250 83
imp 1251 83
= 8 116
imp 1253 83
all 1254
imp 1255 83
imp 1252 1256
spec 1257 1 349
= 794 6
imp 1259 83
all 1260
imp 1261 83
imp 1251 1262
spec 155 17 349
spec 1263 1 1264
mp 110 1265 349
subst 885 165 5 1093 1266
mp 1041 349 1267
intro 1268
mp 1012 1258 1269
mp 779 1247 1270
subst 1245 165 5 1093 1271
mp 1241 349 1272
intro 1273
gen 1274
mp 168 1077 1275
intro 1276
dne 1277
mp 1218 349 1278
intro 1279
= 8 216
imp 1281 83
all 1282
imp 1283 83
spec 91 6 349
subst 1284 0 1 1185 1285
mp 1218 349 1286
intro 1287
mp 164 1280 1288
intro 1289
dne 1290
intro 1291
gen 1292
intro 1293
gen 1294
mp 1222 1237 1295
mp 179 1214 1296
intro 1297
= 165 0
imp 1299 83
= 6 165
imp 1301 83
all 1302
imp 1303 83
imp 1300 1304
imp 170 1305
all 1306
= 0 0
imp 1308 83
= 0 165
imp 1310 83
all 1311
imp 1312 83
imp 1309 1313
ind 170
refl 0
law 1316
mp 1308 349 1317
intro 1318
dne 1319
intro 1320
mp 1314 1315 1321
= 165 165
spec 1302 1 349
refl 165
law 1325
mp 1323 1324 1326
intro 1327
intro 1328
intro 1329
gen 1330
mp 1307 1322 1331
mp 171 1298 1332
intro 1333
nz 1
law 1335
+ 5 165
= 1337 645
+ 1 6
= 1339 643
= 6 0
imp 1340 1341
+ 1 148
= 1343 13
= 148 5
imp 1344 1345
all 1346
spec 46 165 349
spec 1347 0 1348
spec 1342 5 1349
+ 17 6
= 1351 1
+ 148 5
= 1353 1
= 1 1187
add0 5
law 1356
refl 645
law 1358
subst 1355 645 5 1357 1359
subst 1354 5 645 1360 349
+ 51 13
= 1 1353
+ 51 17
+ 1364 5
= 1365 1
+ 51 18
= 1367 546
= 25 42
spec 15 5 349
spec 1369 1 1370
refl 553
law 1372
subst 1368 8 13 1371 1373
+ 1364 1
+ 51 25
= 1375 1376
spec 555 5 556
spec 1377 1 1378
subst 1366 553 1362 1374 1379
= 1353 13
= 148 1
spec 1369 51 1370
+ 17 51
= 1 1384
= 1384 1
s 1187
= 1387 165
refl 646
law 1389
subst 1388 645 5 1357 1390
addS 5 0
law 1392
subst 1386 646 6 1391 1393
refl 640
law 1395
subst 1385 640 6 1394 1396
subst 1382 640 548 1383 1397
refl 7
law 1399
subst 1381 6 548 1398 1400
subst 1354 552 1362 1380 1401
subst 1363 7 1362 1402 1400
+ 17 548
= 1404 1
+ 17 546
= 1406 1376
+ 101 8
+ 5 102
= 1408 1409
all 1410
spec 34 5 349
spec 1411 51 1412
spec 1407 1 1413
subst 1405 553 1362 1374 1414
= 1351 25
refl 1337
law 1417
subst 1416 165 546 659 1418
subst 1352 678 1362 1415 1419
subst 1352 1362 7 1403 1420
subst 1352 7 645 1361 1421
mp 1338 1350 1422
mp 1299 1336 1423
mp 83 349 1424
intro 1425
gen 1426
mp 159 349 1427
intro 1428
dne 1429
intro 1430
gen 1431
mp 162 1334 1432
intro 1433
= 217 148
imp 1435 83
all 1436
imp 1437 83
spec 1436 1 349
+ 216 5
= 1440 165
= 1 124
refl 25
law 1443
subst 1442 25 5 349 1444
subst 1090 5 25 1445 1092
= 1440 1
+ 51 42
s 25
s 124
= 1 1450
= 1450 1
+ 42 51
+ 5 101
+ 1454 51
= 1455 1
+ 1 1364
spec 679 17 681
+ 1 1384
+ 5 1144
= 1460 8
= 102 1094
spec 15 17 349
spec 1462 51 1463
refl 1459
law 1465
subst 1461 1384 1364 1464 1466
+ 1454 1
= 1468 1409
spec 22 17 706
spec 1469 51 1470
subst 1456 1459 1457 1467 1471
subst 1456 1457 1448 1458 1472
s 42
= 1 1455
+ 42 0
s 1476
+ 1454 0
s 1478
= 1479 165
add0 42
law 1481
refl 1477
law 1483
subst 1480 1476 42 1482 1484
addS 42 0
law 1486
subst 1456 1477 1474 1485 1487
refl 1453
law 1489
subst 1475 1453 1474 1488 1490
= 1450 165
spec 1462 1 1463
refl 1449
law 1494
subst 1492 25 42 1493 1495
subst 1452 1474 1453 1491 1496
subst 1452 1453 1448 1473 1497
subst 1451 1449 1448 1498 1495
+ 1132 5
= 1500 1
+ 51 124
= 1502 546
refl 1376
law 1504
subst 1503 25 42 1493 1505
= 1133 1103
spec 555 17 556
spec 1507 1 1508
subst 1501 1376 1448 1506 1509
= 1440 13
= 216 1
= 1 1144
= 1144 1
= 1150 165
refl 1387
law 1516
subst 1515 1187 17 1189 1517
addS 17 0
law 1519
subst 1514 1387 148 1518 1520
refl 1384
law 1522
subst 1513 1384 148 1521 1523
subst 1512 1384 1364 1464 1524
refl 149
law 1526
subst 1511 148 1364 1525 1527
subst 1447 1375 1448 1510 1528
subst 1447 1448 1449 1499 1529
subst 1441 25 5 1446 1530
mp 150 1439 1531
intro 1532
mp 1438 349 1533
intro 1534
gen 1535
mp 96 349 1536
intro 1537
dne 1538
intro 1539
gen 1540
gen 1541
mp 156 1434 1542
intro 1543
* 320 101
+ 1545 1
= 1546 135
imp 1547 83
all 1548
imp 1549 83
v n6
* 1551 116
+ 1552 1
= 1553 1545
imp 1554 83
all 1555
imp 1556 83
* 5 101
* 116 1
+ 1558 1559
+ 1545 1560
= 1561 135
spec 1555 1560 349
* 17 116
+ 1564 64
+ 1552 1565
* 1 101
= 1566 1567
+ 320 5
= 1 320
+ 1551 17
= 1 1571
refl 1569
law 1573
subst 1572 1569 116 349 1574
refl 116
law 1576
subst 1570 116 1569 1575 1577
* 1571 5
+ 1564 1579
+ 1552 1580
* 1571 1
= 1581 1582
= 1 1104
refl 102
law 1585
subst 1584 102 17 349 1586
subst 1081 17 102 1587 1087
= 1581 1
* 1 320
* 101 320
+ 1558 1591
+ 1590 1592
+ 64 1593
* 1569 102
* 1571 1104
= 1 1596
= 1596 1
+ 5 320
* 1599 1094
+ 17 1551
+ 5 116
* 1601 1602
= 1603 1
+ 64 1558
+ 1590 1591
+ 1605 1606
* 5 17
+ 1608 1564
* 5 1551
* 116 1551
+ 1610 1611
+ 1609 1612
= 1613 1
+ 1558 1606
+ 64 1615
+ 1564 1612
+ 1608 1617
+ 1608 1
= 1618 1619
+ 1610 1
+ 1564 1621
+ 1564 1
+ 1610 1623
= 1622 1624
+ 1591 8
+ 1591 1
+ 5 1627
= 1626 1628
all 1629
spec 34 1558 349
spec 1630 1590 1631
spec 1625 1591 1632
refl 1616
law 1634
subst 1620 1615 1593 1633 1635
+ 1609 1
+ 1608 1623
= 1637 1638
* 17 101
+ 1640 5
+ 1641 1
+ 1640 8
= 1642 1643
all 1644
spec 23 64 349
spec 1645 1558 1646
spec 1639 1606 1647
subst 1614 1616 1594 1636 1648
* 5 1094
* 320 1094
+ 1650 1651
* 17 1602
* 1551 1602
+ 1653 1654
= 1655 1
+ 1605 1651
+ 1609 1654
= 1658 1637
= 1654 1
* 320 1
+ 1661 1545
* 1551 5
+ 1663 1552
= 1664 1
+ 1590 1545
+ 1610 1552
= 1667 1621
* 1551 1
* 1 1551
= 1669 1670
spec 66 320 349
spec 1671 101 1672
refl 1666
law 1674
subst 1668 1545 1591 1673 1675
+ 1 1552
= 1664 1677
spec 1671 1 1672
refl 1662
law 1680
subst 1678 1661 1590 1679 1681
subst 1665 1666 1606 1676 1682
* 1551 8
+ 1663 1669
= 1684 1685
v n7
* 1687 8
* 1687 5
* 1687 1
+ 1689 1690
= 1688 1691
all 1692
spec 74 320 349
spec 1693 1 1694
spec 1686 101 1695
subst 1660 1662 1606 1683 1696
refl 1657
law 1698
subst 1659 1651 1606 1697 1699
+ 1 1654
= 1655 1701
= 1653 1
+ 59 1558
+ 69 1564
+ 1 1564
= 1705 1706
* 1 17
= 70 1708
spec 66 5 349
spec 1709 1 1710
refl 1704
law 1712
subst 1707 59 64 1711 1713
* 101 8
* 101 1
+ 137 1716
= 1715 1717
all 1718
spec 74 5 349
spec 1719 1 1720
spec 72 101 1721
subst 1703 1704 1605 1714 1722
refl 1652
law 1724
subst 1702 1650 1605 1723 1725
subst 1656 1657 1607 1700 1726
* 1601 1
+ 70 1669
= 1728 1729
* 124 1
+ 1716 59
= 1731 1732
all 1733
spec 80 5 349
spec 1734 320 1735
spec 1730 1094 1736
subst 1604 1652 1607 1727 1737
subst 1604 1607 1594 1649 1738
* 1599 102
* 1601 1104
= 1741 1728
refl 1740
law 1743
subst 1742 102 1094 1110 1744
* 1 1104
= 1596 1746
+ 1551 1
+ 1 1551
= 1748 1749
spec 15 320 349
spec 1750 5 1751
refl 1595
law 1753
subst 1747 1569 1599 1752 1754
subst 1598 1740 1600 1745 1755
subst 1598 1600 1594 1739 1756
subst 1597 1595 1594 1757 1754
+ 1590 1558
+ 64 1759
+ 1591 1760
+ 1610 1564
+ 1608 1762
+ 1611 1763
= 1764 1
+ 1591 1759
+ 64 1766
+ 1611 1762
+ 1608 1768
= 1769 1619
= 1768 1
+ 1591 1558
+ 1590 1772
+ 1611 1564
+ 1610 1774
= 1775 1621
+ 1611 1
+ 1 1611
= 1777 1778
spec 15 1591 349
spec 1779 1558 1780
refl 1773
law 1782
subst 1776 1772 1592 1781 1783
+ 1611 1621
+ 1610 1777
= 1785 1786
* 320 1687
+ 1788 8
+ 1788 1
+ 5 1790
= 1789 1791
all 1792
spec 34 1591 349
spec 1793 1590 1794
spec 1787 1558 1795
subst 1771 1773 1593 1784 1796
refl 1767
law 1798
subst 1770 1766 1593 1797 1799
+ 1611 1619
+ 1608 1777
= 1801 1802
spec 1793 64 1794
spec 1803 1759 1804
subst 1765 1767 1594 1800 1805
* 1569 1
+ 1558 1807
+ 1591 1808
+ 1611 1580
= 1810 1777
= 1580 1
+ 64 1590
+ 1558 1813
+ 1608 1610
+ 1564 1815
= 1816 1
+ 1558 1590
+ 64 1818
+ 1564 1610
+ 1608 1820
= 1821 1619
= 1623 1706
spec 15 1558 349
spec 1823 1590 1824
refl 1819
law 1826
subst 1822 1818 1759 1825 1827
+ 1564 1619
= 1829 1638
spec 1630 64 1631
spec 1830 1590 1831
subst 1817 1819 1760 1828 1832
= 1580 1623
= 1579 1
* 1599 1
* 1601 5
= 1837 1
+ 59 1661
+ 69 1663
= 1840 1
+ 64 1661
+ 1608 1663
= 1843 1619
refl 1842
law 1845
subst 1844 1661 1590 1679 1846
+ 1 1663
= 1840 1848
refl 1839
law 1850
subst 1849 59 64 1711 1851
subst 1841 1842 1813 1847 1852
spec 1730 1 1736
subst 1838 1839 1813 1853 1854
= 1579 64
refl 1807
law 1857
subst 1856 1569 1599 1752 1858
subst 1835 1836 1813 1855 1859
refl 1808
law 1861
subst 1834 1807 1813 1860 1862
subst 1812 1814 1760 1833 1863
refl 1809
law 1865
subst 1811 1808 1760 1864 1866
+ 1 1580
= 1581 1868
+ 1545 1808
refl 1870
law 1871
subst 1869 1545 1591 1673 1872
subst 1589 1809 1761 1867 1873
subst 1589 1761 1594 1806 1874
subst 1589 1594 1595 1758 1875
subst 1583 102 17 1588 1876
subst 1568 1569 116 1578 1877
mp 1562 1563 1878
intro 1879
mp 1557 349 1880
intro 1881
gen 1882
mp 105 349 1883
intro 1884
dne 1885
mp 1550 349 1886
intro 1887
gen 1888
mp 120 349 1889
intro 1890
dne 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
gen 1897
mp 147 1544 1898
intro 1899
+ 320 101
+ 1901 1
= 1902 122
imp 1903 83
all 1904
imp 1905 83
+ 1551 116
+ 1907 1
= 1908 1901
imp 1909 83
all 1910
imp 1911 83
+ 1901 8
= 1913 122
spec 1910 8 349
+ 1907 18
= 1916 1094
+ 1571 1
= 1916 1918
= 1916 1
+ 101 320
+ 5 1921
+ 1 1922
+ 1569 102
+ 1571 1104
= 1 1925
= 1925 1
+ 1599 1094
+ 1601 1602
= 1929 1
+ 1 1921
+ 5 1931
spec 1411 1 1412
spec 32 1921 1933
+ 320 1094
+ 5 1935
+ 1551 1602
+ 17 1937
= 1938 25
= 1937 1
+ 1 1901
+ 5 1907
= 1942 8
spec 1750 101 1751
refl 1941
law 1945
subst 1943 1901 1921 1944 1946
+ 1551 8
+ 5 1748
= 1948 1949
+ 1687 8
+ 1687 1
+ 5 1952
= 1951 1953
all 1954
spec 34 320 349
spec 1955 1 1956
spec 1950 101 1957
subst 1940 1941 1931 1947 1958
refl 1936
law 1960
subst 1939 1935 1931 1959 1961
+ 1601 1
+ 17 1748
= 1963 1964
+ 124 1
= 1966 1408
all 1967
spec 23 5 349
spec 1968 320 1969
spec 1965 1094 1970
subst 1930 1936 1932 1962 1971
subst 1930 1932 1923 1934 1972
+ 1599 102
+ 1601 1104
= 1975 1963
refl 1974
law 1977
subst 1976 102 1094 1110 1978
+ 1 1104
= 1925 1980
refl 1924
law 1982
subst 1981 1569 1599 1752 1983
subst 1927 1974 1928 1979 1984
subst 1927 1928 1923 1973 1985
subst 1926 1924 1923 1986 1983
+ 1921 13
+ 116 1551
+ 5 17
+ 1989 1990
= 1991 1
+ 1 1599
+ 101 1993
+ 5 1601
+ 116 1995
= 1996 1
+ 101 1599
+ 1 1998
+ 116 1601
+ 5 2000
= 2001 8
+ 116 25
+ 17 117
= 2003 2004
spec 1121 5 1122
spec 2005 320 2006
refl 1999
law 2008
subst 2002 1998 1922 2007 2009
+ 116 8
+ 5 117
= 2011 2012
spec 1121 1 1122
spec 2013 1599 2014
subst 1997 1999 1923 2010 2015
+ 320 13
+ 101 2017
+ 1551 1990
+ 116 2019
= 2020 117
= 2019 1
+ 1 1569
+ 5 1571
= 2024 8
refl 2023
law 2026
subst 2025 1569 1599 1752 2027
spec 1950 5 1957
subst 2022 2023 1993 2028 2029
refl 2018
law 2031
subst 2021 2017 1993 2030 2032
+ 1989 1
+ 116 1748
= 2034 2035
+ 1569 1
= 2037 1117
all 2038
spec 23 101 349
spec 2039 320 2040
spec 2036 13 2041
subst 1992 2018 1994 2033 2042
subst 1992 1994 1923 2016 2043
+ 1921 8
+ 1989 18
= 2046 2034
refl 2045
law 2048
subst 2047 8 13 1371 2049
+ 1 18
= 1916 2051
refl 1913
law 2053
subst 2052 1901 1921 1944 2054
subst 1920 2045 1988 2050 2055
subst 1920 1988 1923 2044 2056
subst 1920 1923 1924 1987 2057
subst 1919 102 17 1588 2058
subst 1917 1569 116 1578 2059
mp 1914 1915 2060
intro 2061
mp 1912 349 2062
intro 2063
gen 2064
mp 105 349 2065
intro 2066
dne 2067
mp 1906 349 2068
intro 2069
gen 2070
mp 120 349 2071
intro 2072
dne 2073
intro 2074
intro 2075
gen 2076
gen 2077
gen 2078
gen 2079
mp 134 1900 2080
intro 2081
= 117 17
imp 2083 83
all 2084
imp 2085 83
= 1118 101
imp 2087 83
all 2088
imp 2089 83
= 2011 17
spec 2088 8 349
+ 320 18
= 2093 1
= 2093 13
= 1 116
+ 320 17
= 1 2097
refl 1104
law 2099
subst 2098 1104 101 349 2100
refl 101
law 2102
subst 2096 101 1104 2101 2103
+ 1 1602
+ 1104 1
+ 2097 5
= 1 2107
= 2107 1
+ 1602 1
+ 17 320
+ 2111 5
= 2112 1
+ 5 1107
spec 32 116 1933
+ 17 1569
= 2116 25
+ 1 320
= 1118 2118
spec 15 116 349
spec 2119 1 2120
refl 2012
law 2122
subst 2117 117 1107 2121 2123
+ 2111 1
+ 17 1118
= 2125 2126
spec 1968 116 1969
spec 2127 1 2128
subst 2113 2012 2114 2124 2129
subst 2113 2114 2105 2115 2130
= 2107 13
spec 2119 5 2120
refl 2106
law 2134
subst 2132 1104 1602 2133 2135
subst 2109 2110 2105 2131 2136
subst 2108 2106 2105 2137 2135
+ 116 13
+ 320 1990
= 2140 1
+ 5 2097
= 2142 8
refl 1980
law 2144
subst 2143 1104 1602 2133 2145
all 1950
spec 34 116 349
spec 2147 1 2148
spec 1120 5 2149
subst 2141 1980 2105 2146 2150
= 2093 1118
refl 2011
law 2153
subst 2152 8 13 1371 2154
subst 2094 2139 2105 2151 2155
subst 2094 2105 2106 2138 2156
subst 2095 1104 101 2104 2157
subst 2094 102 17 1588 2158
mp 2091 2092 2159
intro 2160
mp 2090 349 2161
intro 2162
gen 2163
mp 105 349 2164
intro 2165
dne 2166
mp 2086 349 2167
intro 2168
gen 2169
mp 105 349 2170
intro 2171
dne 2172
intro 2173
intro 2174
gen 2175
gen 2176
gen 2177
mp 115 2082 2178
intro 2179
= 645 1
spec 95 0 349
= 1187 1
subst 2183 5 1 349 1357
mp 2181 2182 2184
intro 2185
intro 2186
gen 2187
gen 2188
mp 100 2180 2189
intro 2190
spec 89 1 349
spec 3 1 349
mp 3 2192 2193
intro 2194
gen 2195
mp 92 2191 2196
intro 2197
= 643 1
spec 84 0 349
mp 2199 2200 649
intro 2201
gen 2202
mp 87 2198 2203
intro 2204
+ 101 17
* 2206 5
= 2207 1
* 1 18
* 5 2206
= 2210 1
+ 1708 64
+ 1558 1608
= 2213 1
+ 70 64
+ 137 1608
+ 137 1
= 2216 2217
spec 66 1 349
spec 65 5 2219
refl 2215
law 2221
subst 2218 64 59 2220 2222
+ 1 1608
= 2213 2224
spec 65 17 2219
refl 2212
law 2227
subst 2225 1708 70 2226 2228
subst 2214 2215 77 2223 2229
* 5 102
+ 1558 59
= 2231 2232
spec 73 17 582
spec 2233 5 2234
subst 2211 2212 77 2230 2235
* 2206 1
* 1 2206
= 2237 2238
spec 66 18 349
spec 2239 1 2240
subst 2208 2209 77 2236 2241
gen 2242
gen 2243
gen 2244
mp 81 2205 2245
intro 2246
* 17 1337
* 17 165
+ 69 2249
= 2248 2250
imp 72 2251
all 2252
* 5 643
* 5 0
+ 59 2255
= 2254 2256
ind 72
* 17 645
= 2259 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2263 2264
* 17 0
= 1 2266
mul0 5
law 2268
refl 2255
law 2270
subst 2267 2255 0 2269 2271
refl 2262
law 2273
subst 2265 0 2255 2272 2274
= 1 2263
add0 59
law 2277
subst 2276 2262 59 2278 2274
subst 2261 2262 2256 2275 2279
= 2259 70
refl 2254
law 2282
subst 2281 643 1 649 2283
subst 2260 59 2256 2280 2284
mp 2257 2258 2285
* 101 1351
= 2287 1
* 17 9
s 18
* 101 2290
= 2291 1
+ 68 17
* 101 18
+ 2294 101
= 2295 1
+ 71 17
* 101 17
+ 2298 137
+ 2299 101
= 2300 1
+ 70 17
+ 69 2302
+ 137 101
+ 2298 2304
+ 2298 1
= 2305 2306
* 101 6
= 1 2308
mulS 17 1
law 2310
refl 2249
law 2312
subst 2309 2249 2302 2311 2313
refl 2303
law 2315
subst 2307 2302 2249 2314 2316
+ 2299 1
+ 2298 2217
= 2318 2319
* 116 101
+ 2321 5
+ 2322 1
+ 2321 8
= 2323 2324
all 2325
spec 23 69 349
spec 2326 70 2327
spec 2320 17 2328
subst 2301 2303 2250 2317 2329
= 2295 1094
refl 2293
law 2332
subst 2331 68 71 349 2333
subst 2296 2297 2250 2330 2334
mulS 17 8
law 2336
subst 2292 2293 2250 2335 2337
= 2287 1716
addS 5 1
law 2340
refl 2248
law 2342
subst 2339 1337 9 2341 2343
subst 2288 2289 2250 2338 2344
intro 2345
gen 2346
mp 2253 2286 2347
gen 2348
gen 2349
mp 75 2247 2350
intro 2351
* 5 165
* 165 5
= 2353 2354
imp 65 2355
all 2356
* 1 0
= 2358 48
ind 65
= 2255 1
* 0 5
= 1 2362
spec 49 1 349
refl 48
law 2365
subst 2363 48 0 2364 2366
mul0 1
law 2368
subst 2361 0 48 2367 2369
mp 2359 2360 2370
* 17 6
= 2372 1
+ 59 5
+ 69 17
= 2375 1
+ 64 5
* 6 17
= 1 2378
spec 62 1 349
spec 61 5 2380
refl 2354
law 2382
subst 2379 2354 2377 2381 2383
= 2375 42
refl 2374
law 2386
subst 2385 59 64 349 2387
subst 2376 2377 2354 2384 2388
mulS 5 1
law 2390
subst 2373 2374 2354 2389 2391
intro 2392
gen 2393
mp 2357 2371 2394
gen 2395
mp 67 2352 2396
intro 2397
* 6 165
+ 2353 165
= 2399 2400
imp 61 2401
all 2402
* 165 0
+ 2358 0
= 2404 2405
ind 61
* 6 0
= 2408 1
= 0 1
+ 2255 0
= 1 2411
add0 2358
law 2413
refl 2405
law 2415
subst 2412 2405 2358 2414 2416
= 1 2255
refl 2358
law 2419
subst 2418 2358 0 2369 2420
subst 2410 2358 2405 2417 2421
mul0 165
law 2423
subst 2409 0 2405 2422 2424
mp 2406 2407 2425
* 148 6
= 2427 1
+ 58 6
* 148 5
+ 2430 148
= 2431 1
+ 60 6
+ 69 5
+ 2434 148
= 2435 1
+ 60 5
s 2437
+ 2434 17
s 2439
= 2440 1
+ 2374 1
s 2442
+ 2375 5
s 2444
= 2445 1
+ 2374 165
+ 2375 6
= 2448 1339
= 1 2372
refl 2353
law 2451
subst 2450 2353 2374 2391 2452
refl 2447
law 2454
subst 2449 2374 2353 2453 2455
= 1 2448
addS 2374 1
law 2458
subst 2457 2447 2443 2459 2455
subst 2446 2447 2400 2456 2460
= 2440 165
+ 2434 1
+ 2264 5
= 2463 2464
+ 2298 5
+ 2466 1
+ 2306 5
= 2467 2468
all 2469
spec 29 59 349
spec 2470 1 2471
spec 2465 5 2472
refl 2438
law 2474
subst 2462 2437 2442 2473 2475
subst 2441 2443 2400 2461 2476
addS 60 5
law 2478
subst 2436 2438 2400 2477 2479
= 2431 1343
refl 2429
law 2482
subst 2481 58 60 349 2483
subst 2432 2433 2400 2480 2484
mulS 6 1
law 2486
subst 2428 2429 2400 2485 2487
intro 2488
gen 2489
mp 2403 2426 2490
gen 2491
mp 63 2398 2492
intro 2493
* 51 165
= 2495 165
imp 56 2496
all 2497
* 51 0
= 2499 0
ind 56
mul0 51
law 2502
mp 2500 2501 2503
* 51 6
= 2505 1
+ 55 51
+ 594 51
= 2508 1
+ 55 0
s 2510
+ 594 0
s 2512
= 2513 1
s 55
s 594
= 2516 165
refl 2515
law 2518
subst 2517 55 1 349 2519
= 2513 165
add0 55
law 2522
refl 2511
law 2524
subst 2521 2510 55 2523 2525
subst 2514 2515 165 2520 2526
addS 55 0
law 2528
subst 2509 2511 165 2527 2529
mulS 51 1
law 2531
subst 2506 2507 165 2530 2532
intro 2533
gen 2534
mp 2498 2504 2535
mp 57 2494 2536
intro 2537
= 571 1
+ 2358 1
+ 2255 5
= 2541 1
= 2541 13
refl 2540
law 2544
subst 2543 2358 0 2369 2545
subst 2542 2 1 2193 2546
mulS 1 0
law 2548
subst 2539 2540 1 2547 2549
gen 2550
mp 54 2538 2551
intro 2552
* 0 165
= 2554 0
imp 49 2555
all 2556
* 0 0
= 2558 0
ind 49
mul0 0
law 2561
mp 2559 2560 2562
* 0 6
= 2564 1
+ 48 0
+ 2362 0
= 2567 1
add0 48
law 2569
subst 2568 48 0 349 2570
mulS 0 1
law 2572
subst 2565 2566 0 2571 2573
intro 2574
gen 2575
mp 2557 2563 2576
mp 50 2553 2577
intro 2578
= 102 25
= 101 17
imp 2580 2581
= 117 8
= 116 5
imp 2583 2584
all 2585
spec 40 17 349
spec 2586 5 2587
spec 2582 1 2588
= 124 1
= 1454 1
spec 14 5 638
subst 2591 13 8 2592 349
subst 2590 42 8 2593 1493
mp 36 2589 2594
intro 2595
gen 2596
gen 2597
gen 2598
mp 47 2579 2599
intro 2600
+ 17 165
= 2602 1337
imp 2603 37
imp 38 2604
all 2605
= 645 643
imp 2607 93
ind 38
subst 2183 643 1 649 349
subst 780 645 1 2610 1360
intro 2611
mp 2608 2609 2612
= 1449 9
inj 25 8
law 2615
+ 101 6
= 2617 1
subst 2618 1337 9 2341 349
= 1 2617
addS 17 1
law 2621
refl 2602
law 2623
subst 2620 2602 1449 2622 2624
subst 1452 2602 9 2619 2625
mp 2614 2616 2626
mp 36 349 2627
intro 2628
intro 2629
gen 2630
mp 2606 2613 2631
gen 2632
gen 2633
mp 41 2601 2634
intro 2635
+ 101 18
= 2637 1
+ 2206 5
= 2639 1
+ 1990 1
+ 17 101
+ 2642 1
+ 17 102
= 2643 2644
spec 1968 17 1969
spec 2645 1 2646
= 2639 13
spec 1462 5 1463
refl 19
law 2650
subst 2648 18 1990 2649 2651
subst 2640 2641 31 2647 2652
= 1 2639
+ 2206 1
+ 101 25
= 2655 2656
= 2106 2011
all 2658
spec 23 17 349
spec 2659 5 2660
spec 2657 1 2661
subst 2654 19 20 2662 2651
subst 2638 19 31 2653 2663
gen 2664
gen 2665
gen 2666
mp 35 2636 2667
intro 2668
+ 17 13
+ 124 17
= 1 2671
spec 2659 1 2660
spec 1967 5 2673
refl 26
law 2675
subst 2672 26 2670 2674 2676
= 2637 102
refl 20
law 2679
subst 2678 8 13 1371 2680
subst 2638 2670 26 2677 2681
subst 2640 20 26 2682 2662
gen 2683
gen 2684
gen 2685
mp 30 2669 2686
intro 2687
+ 18 165
+ 17 1337
= 2689 2690
imp 21 2691
all 2692
+ 8 0
+ 5 643
= 2694 2695
ind 21
+ 18 0
= 2698 1
= 18 25
= 1 645
refl 643
law 2702
subst 2701 643 1 649 2703
refl 8
law 2705
subst 2700 1 643 2704 2706
add0 8
law 2708
subst 2699 8 2695 2707 2709
mp 2696 2697 2710
+ 2206 6
= 2712 1
s 19
s 2639
= 2715 1
s 20
s 2637
= 2718 1
+ 17 9
+ 101 2290
= 2721 102
= 1 1351
subst 2723 1337 9 2341 1418
refl 2720
law 2725
subst 2722 9 1337 2724 2726
= 1 2721
addS 17 8
law 2729
subst 2728 2720 2717 2730 2726
subst 2719 2720 2690 2727 2731
= 2715 165
refl 2714
law 2734
subst 2733 19 20 349 2735
subst 2716 2717 2690 2732 2736
addS 18 1
law 2738
subst 2713 2714 2690 2737 2739
intro 2740
gen 2741
mp 2693 2711 2742
gen 2743
gen 2744
mp 24 2688 2745
intro 2746
+ 165 5
= 1337 2748
imp 14 2749
all 2750
= 643 2
ind 14
+ 0 5
= 1 2754
refl 2
law 2756
subst 2755 2 1 2193 2757
subst 2181 1 2 2758 649
mp 2752 2753 2759
= 2290 1
s 13
+ 6 17
= 1 2763
spec 11 1 349
spec 10 5 2765
refl 2748
law 2767
subst 2764 2748 2762 2766 2768
= 2290 165
refl 9
law 2771
subst 2770 8 13 349 2772
subst 2761 2762 2748 2769 2773
subst 1352 9 2748 2774 2341
intro 2775
gen 2776
mp 2751 2760 2777
gen 2778
mp 16 2747 2779
intro 2780
+ 6 165
s 1337
= 2782 2783
imp 10 2784
all 2785
+ 165 0
= 2787 644
ind 10
+ 6 0
= 2790 1
subst 1301 1 643 2704 1326
add0 165
law 2793
subst 2791 165 644 2792 2794
mp 2788 2789 2795
+ 148 6
= 2797 1
s 7
s 1353
= 2800 1
s 9
s 2290
= 2803 165
refl 2802
law 2805
subst 2804 9 1337 2724 2806
= 2800 165
refl 2799
law 2809
subst 2808 7 9 349 2810
subst 2801 2802 2783 2807 2811
addS 6 1
law 2813
subst 2798 2799 2783 2812 2814
intro 2815
gen 2816
mp 2786 2796 2817
gen 2818
mp 12 2781 2819
intro 2820
+ 0 165
= 2822 165
imp 3 2823
all 2824
+ 0 0
= 2826 0
ind 3
add0 0
law 2829
mp 2827 2828 2830
+ 0 6
= 2832 1
s 2
s 2754
= 2835 165
refl 2834
law 2837
subst 2836 2 1 349 2838
addS 0 1
law 2840
subst 2833 2834 165 2839 2841
intro 2842
gen 2843
mp 2825 2831 2844
mp 4 2821 2845"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (n1 + n1)) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = ((n1 * n1) + n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((n1 * n1) + n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (n1 + n1))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = ((n1 * n1) + n0))) ∧ (∃ n3 : Nat, (((Nat.succ ((n1 * n1) + n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n2 = n1)))))) :=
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
