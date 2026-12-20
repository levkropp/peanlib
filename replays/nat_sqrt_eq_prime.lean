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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n7
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 38
+ 72 3
s 2
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 38
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
* 5 5
+ 102 3
= 103 13
imp 104 9
all 105
imp 106 9
* 29 29
= 24 108
imp 109 9
all 110
imp 111 9
imp 112 9
imp 107 113
imp 114 9
= 3 13
imp 115 116
imp 101 117
all 118
all 119
all 120"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
* 17 17
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
* 5 5
+ 233 1
= 234 112
imp 235 89
all 236
imp 237 89
s 112
+ 239 1
* 6 6
= 240 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 238 246
imp 247 89
imp 248 108
imp 232 249
all 250
all 251
all 252
* 168 168
= 240 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 232 259
imp 260 89
imp 248 104
imp 261 262
all 263
all 264
all 265
s 233
+ 267 1
= 268 241
imp 269 89
all 270
imp 271 89
all 272
= 234 233
imp 274 89
all 275
imp 276 89
imp 272 89
imp 277 278
imp 279 89
all 280
= 234 227
imp 282 89
all 283
imp 284 89
s 227
+ 286 1
= 287 241
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
= 1 5
imp 294 295
all 296
all 297
s 127
+ 299 1
v n5
s 301
= 300 302
imp 303 89
all 304
imp 305 89
* 299 5
+ 307 112
= 308 301
* 299 1
+ 310 17
= 311 301
imp 312 204
imp 309 313
imp 306 314
all 315
all 316
all 317
all 318
all 319
all 320
= 169 239
imp 322 89
all 323
imp 324 89
* 239 1
+ 326 17
= 327 127
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
= 7 239
imp 335 89
all 336
imp 337 89
+ 326 5
= 339 127
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 346 104
imp 334 347
all 348
all 349
all 350
all 351
* 168 112
s 353
= 7 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 5
= 127 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
* 354 1
+ 368 5
= 369 127
imp 370 89
all 371
imp 372 89
imp 373 89
imp 358 374
imp 375 89
imp 367 376
all 377
all 378
all 379
all 380
* 239 127
s 382
= 169 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 17
= 301 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
= 7 383
imp 397 89
all 398
imp 399 89
+ 388 5
= 301 401
imp 402 89
all 403
imp 404 89
imp 405 89
imp 400 406
imp 407 89
imp 408 104
imp 396 409
all 410
all 411
all 412
all 413
all 414
s 51
+ 416 1
* 51 5
s 418
= 417 419
imp 420 89
all 421
imp 422 89
* 1 419
+ 424 51
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 423 430
imp 431 89
= 169 0
imp 433 89
all 434
imp 435 89
v n6
* 5 437
s 438
+ 439 1
s 168
* 441 112
s 442
= 440 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 438
= 127 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 367 456
imp 436 457
all 458
all 459
= 240 419
imp 461 89
all 462
imp 463 89
+ 424 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 89
imp 460 473
imp 474 89
imp 475 89
imp 432 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 1 51
imp 484 485
all 486
all 487
+ 51 1
= 489 6
imp 490 89
all 491
imp 492 89
all 493
= 339 17
imp 495 89
all 496
imp 497 89
imp 498 89
imp 338 499
imp 500 89
imp 501 89
all 502
imp 503 89
all 504
all 505
imp 376 367
all 507
all 508
all 509
all 510
imp 367 89
all 512
imp 513 89
all 514
all 515
all 516
s 437
= 169 518
imp 519 89
all 520
imp 521 89
v n7
* 5 523
s 524
+ 525 1
= 526 443
imp 527 89
all 528
imp 529 89
+ 448 524
= 127 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 530 536
imp 537 89
imp 367 538
imp 522 539
all 540
all 541
s 299
* 543 5
s 544
= 240 545
imp 546 89
all 547
imp 548 89
* 1 545
+ 550 112
= 17 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 549 556
imp 557 89
imp 558 89
imp 542 559
imp 560 89
imp 561 89
imp 432 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
= 169 523
imp 571 89
all 572
imp 573 89
v n8
* 5 575
s 576
+ 577 1
= 578 443
imp 579 89
all 580
imp 581 89
+ 448 576
= 127 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 582 588
imp 589 89
imp 367 590
imp 574 591
all 592
all 593
* 302 5
s 595
= 240 596
imp 597 89
all 598
imp 599 89
* 1 596
+ 601 112
= 17 602
imp 603 89
all 604
imp 605 89
imp 606 89
imp 600 607
imp 608 89
imp 609 89
imp 594 610
imp 611 89
imp 612 89
imp 432 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
* 1 112
= 5 622
imp 623 89
imp 621 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 570 629
all 630
all 631
all 632
= 300 596
imp 634 89
all 635
imp 636 89
+ 601 127
= 17 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 637 643
imp 644 89
imp 645 89
imp 594 646
imp 647 89
imp 648 89
imp 432 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 621 104
imp 657 658
all 659
all 660
all 661
all 662
= 489 17
imp 664 89
all 665
imp 666 89
= 489 5
imp 668 89
all 669
imp 670 89
= 489 69
imp 672 89
all 673
imp 674 89
imp 671 675
imp 667 676
all 677
all 678
* 112 1
= 680 17
imp 681 89
all 682
imp 683 89
= 680 69
imp 685 89
all 686
imp 687 89
imp 684 688
all 689
all 690
all 691
imp 173 108
all 693
all 694
= 25 69
imp 696 89
all 697
imp 698 89
imp 671 699
all 700
all 701
= 8 112
imp 703 89
all 704
imp 705 89
= 59 17
imp 707 89
all 708
imp 709 89
imp 706 710
imp 671 711
all 712
imp 121 89
imp 713 714
imp 715 89
imp 716 89
imp 671 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
imp 671 197
all 725
* 5 233
s 727
= 58 728
imp 729 89
all 730
imp 731 89
imp 671 732
all 733
* 112 17
* 735 59
* 148 70
= 736 737
all 738
all 739
all 740
all 741
= 489 127
imp 743 89
all 744
imp 745 89
= 8 127
imp 747 89
all 748
imp 749 89
= 59 301
imp 751 89
all 752
imp 753 89
imp 750 754
imp 671 755
all 756
= 25 112
imp 758 89
all 759
imp 760 89
* 168 301
s 762
* 763 5
* 239 301
s 765
* 766 1
s 767
= 764 768
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 219 775
imp 761 776
imp 757 777
imp 746 778
all 779
all 780
all 781
all 782
s 70
* 5 784
+ 785 1
* 17 786
s 787
s 69
* 789 784
= 788 790
all 791
all 792
all 793
= 59 112
imp 795 89
all 796
imp 797 89
imp 204 798
imp 671 799
all 800
= 7 112
imp 802 89
all 803
imp 804 89
* 6 127
s 806
* 807 1
* 383 17
s 809
= 808 810
imp 811 89
all 812
imp 813 89
imp 805 814
all 815
imp 816 89
all 817
imp 818 89
imp 801 819
imp 667 820
all 821
all 822
s 326
+ 735 5
* 824 825
+ 17 826
* 1 825
+ 828 17
* 829 239
+ 830 5
= 827 831
all 832
all 833
all 834
all 835
* 383 1
= 837 5
imp 838 89
all 839
imp 840 89
+ 301 5
= 842 389
imp 843 89
all 844
imp 845 89
imp 846 89
imp 387 847
imp 848 89
imp 841 849
imp 396 850
all 851
all 852
all 853
all 854
all 855
= 489 112
imp 857 89
all 858
imp 859 89
= 59 127
imp 861 89
all 862
imp 863 89
imp 706 864
imp 671 865
all 866
= 5 389
imp 868 89
all 869
imp 870 89
imp 871 89
imp 387 872
imp 873 89
= 169 301
imp 875 89
all 876
imp 877 89
* 168 437
s 879
= 7 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 5
= 523 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
= 112 886
imp 894 89
all 895
imp 896 89
imp 897 89
imp 884 898
imp 899 89
imp 893 900
imp 878 901
all 902
all 903
imp 904 89
imp 874 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 706 910
imp 867 911
imp 860 912
all 913
all 914
all 915
all 916
imp 367 750
all 918
all 919
all 920
all 921
= 128 5
imp 923 89
all 924
imp 925 89
* 168 127
s 927
= 7 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 5
= 112 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
imp 893 941
imp 878 942
all 943
all 944
imp 945 89
all 946
imp 947 89
imp 926 948
imp 713 949
imp 671 950
all 951
all 952
all 953
all 954
s 307
= 240 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
= 169 437
imp 970 89
all 971
imp 972 89
* 168 523
s 974
= 7 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 5
= 575 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
imp 988 367
imp 973 989
all 990
all 991
imp 992 89
imp 969 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
all 1001
all 1002
all 1003
all 1004
* 168 575
s 1006
= 7 1007
imp 1008 89
all 1009
imp 1010 89
v n9
* 1 1007
+ 1013 5
= 1012 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1011 1019
imp 1020 89
imp 1021 893
imp 878 1022
all 1023
all 1024
= 169 112
imp 1026 89
all 1027
imp 1028 89
= 301 934
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 932 1034
imp 1035 89
imp 1036 893
imp 1029 1037
imp 1025 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
imp 973 539
all 1047
all 1048
imp 969 89
imp 1049 1050
imp 1051 89
imp 1052 89
imp 432 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
* 112 301
s 1062
+ 1063 1
= 1064 545
imp 1065 89
all 1066
imp 1067 89
+ 550 1062
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 542 1077
imp 1078 89
imp 1079 89
imp 432 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1061 1088
all 1089
all 1090
all 1091
* 5 301
s 1093
+ 1094 1
= 1095 443
imp 1096 89
all 1097
imp 1098 89
+ 448 1093
= 127 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 367 1107
imp 436 1108
all 1109
all 1110
imp 432 89
imp 1111 1112
imp 1113 89
imp 1114 89
imp 432 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
all 1123
= 169 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1108
all 1129
all 1130
* 416 5
s 1132
= 240 1133
imp 1134 89
all 1135
imp 1136 89
* 1 1133
+ 1138 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1137 1144
imp 1145 89
imp 1146 89
imp 1131 1147
imp 1148 89
imp 1149 89
imp 432 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
all 1158
= 169 416
imp 1160 89
all 1161
imp 1162 89
imp 1163 1108
all 1164
all 1165
* 112 112
s 1167
+ 1168 1
s 416
* 1170 5
s 1171
= 1169 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1167
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1166 1186
imp 1187 89
imp 1188 89
imp 432 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
all 1197
= 234 1167
imp 1199 89
all 1200
imp 1201 89
= 1169 241
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1202 1207
imp 1208 89
* 127 127
= 234 1210
imp 1211 89
all 1212
imp 1213 89
s 1210
+ 1215 1
= 1216 241
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
= 1 112
imp 1223 1224
hyp
spec 297 17 1226
spec 1225 1 1227
= 228 5
imp 1229 89
all 1230
imp 1231 89
= 7 254
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1232 1237
imp 1238 89
imp 1163 539
all 1240
all 1241
* 301 301
s 1243
+ 1244 1
= 1245 1172
imp 1246 89
all 1247
imp 1248 89
+ 1177 1243
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 1242 1258
imp 1259 89
imp 1260 89
imp 432 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 300 1172
imp 1270 89
all 1271
imp 1272 89
+ 1177 127
= 17 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
imp 1281 89
imp 1242 1282
imp 1283 89
imp 1284 89
imp 432 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1163 591
all 1294
all 1295
+ 302 1
= 1297 1172
imp 1298 89
all 1299
imp 1300 89
+ 1177 301
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 1309 89
imp 1296 1310
imp 1311 89
imp 1312 89
imp 432 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
= 240 1172
imp 1322 89
all 1323
imp 1324 89
+ 1177 112
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 1296 1334
imp 1335 89
imp 1336 89
imp 432 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
= 17 1
imp 1345 1346
imp 1321 1347
* 5 1012
s 1349
+ 1350 1
= 1351 443
imp 1352 89
all 1353
imp 1354 89
+ 448 1349
= 127 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 367 1363
imp 1163 1364
all 1365
all 1366
imp 1367 1282
imp 1368 89
imp 1369 89
imp 432 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1367 1334
imp 1379 89
imp 1380 89
imp 432 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 104
imp 1378 1390
all 1391
v n10
* 5 1393
s 1394
+ 1395 1
= 1396 443
imp 1397 89
all 1398
imp 1399 89
+ 448 1394
= 127 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1400 1406
imp 1407 89
imp 367 1408
imp 574 1409
all 1410
all 1411
imp 1412 646
imp 1413 89
imp 1414 89
imp 432 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1412 610
imp 1424 89
imp 1425 89
imp 432 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 104
imp 1423 1435
all 1436
all 1437
spec 662 17 1226
spec 1438 416 1439
spec 1392 5 1440
spec 1348 227 1441
mp 1293 1442 1226
spec 1197 17 1226
mp 1269 1443 1444
subst 1239 5 227 1445 1226
mp 1209 1228 1446
intro 1447
intro 1448
gen 1449
gen 1450
gen 1451
intro 1452
imp 1128 457
all 1454
all 1455
imp 1456 1147
imp 1457 89
imp 1458 89
imp 432 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1163 457
all 1468
all 1469
* 112 127
s 1471
+ 1472 1
= 1473 1172
imp 1474 89
all 1475
imp 1476 89
+ 1177 1471
= 17 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
imp 1485 89
imp 1470 1486
imp 1487 89
imp 1488 89
imp 432 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1467 1497
spec 1091 1 1226
spec 1090 51 1499
spec 1498 1 1500
spec 1158 1 1226
mp 1158 1501 1502
gen 1503
mp 1198 1453 1504
intro 1505
spec 56 1 1226
= 1473 1133
imp 1508 89
all 1509
imp 1510 89
+ 1138 1471
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1456 1520
imp 1521 89
imp 1522 89
imp 432 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 484 1531
spec 1090 0 1499
spec 1532 51 1533
spec 1123 1 1226
mp 1123 1534 1535
subst 1467 55 1 1507 1536
gen 1537
mp 1159 1506 1538
intro 1539
= 51 425
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 423 1545
imp 1546 89
= 51 360
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 358 1552
imp 1553 89
* 5 127
s 1555
+ 1556 1
= 1557 443
imp 1558 89
all 1559
imp 1560 89
+ 448 1555
= 51 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1554 1569
imp 436 1570
all 1571
all 1572
imp 1547 89
imp 1573 1574
imp 1575 89
imp 1576 89
imp 1547 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
spec 1121 51 1226
* 51 51
s 1584
= 417 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 51
= 51 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
* 168 51
s 1599
= 7 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 5
= 51 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
* 5 112
s 1614
+ 1615 1
* 441 51
s 1617
= 1616 1618
imp 1619 89
all 1620
imp 1621 89
* 1 1618
+ 1623 1614
= 51 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1622 1629
imp 1630 89
imp 1613 1631
imp 436 1632
all 1633
all 1634
imp 1598 89
imp 1635 1636
imp 1637 89
imp 1638 89
imp 1598 1639
imp 1640 89
spec 1580 51 1226
+ 416 0
= 1643 1585
spec 1587 0 1226
= 1643 1
+ 51 51
= 1 1585
= 1585 1
= 1 1647
= 1647 1
+ 51 0
s 1652
= 1653 193
add0 51
law 1655
refl 1653
law 1657
subst 1654 1652 51 1656 1658
addS 51 0
law 1660
subst 1651 1653 416 1659 1661
refl 1647
law 1663
subst 1650 1647 416 1662 1664
= 1585 193
spec 56 51 1226
refl 1585
law 1668
subst 1666 1584 51 1667 1669
subst 1649 416 1647 1665 1670
subst 1648 1585 1647 1671 1669
+ 1647 0
add0 1647
law 1674
+ 1 0
= 1643 1676
refl 1643
law 1678
subst 1677 416 1647 1665 1679
subst 1646 1673 1647 1675 1680
subst 1646 1647 1585 1672 1681
mp 1644 1645 1682
intro 1683
mp 1589 1226 1684
* 0 1585
+ 1686 51
= 51 1687
spec 1593 0 1226
= 1 1687
= 1687 1
+ 0 51
spec 3 51 1226
+ 1 51
= 1687 1694
= 1686 1
* 0 1647
spec 49 1647 1226
= 1686 48
refl 1686
law 1700
subst 1699 1585 1647 1671 1701
subst 1696 1697 0 1698 1702
refl 1687
law 1704
subst 1695 1686 0 1703 1705
subst 1691 1692 51 1693 1706
subst 1690 1687 51 1707 1705
mp 1688 1689 1708
intro 1709
mp 1595 1685 1710
intro 1711
mp 1598 1226 1712
= 169 17
imp 1714 89
all 1715
imp 1716 89
spec 181 5 1226
= 2 17
imp 1719 89
all 1720
imp 1721 89
= 240 0
imp 1723 89
all 1724
imp 1725 89
= 240 5
imp 1727 89
all 1728
imp 1729 89
imp 97 1730
imp 1726 1731
= 300 17
imp 1733 89
all 1734
imp 1735 89
= 300 5
imp 1737 89
all 1738
imp 1739 89
imp 108 1740
imp 1736 1741
all 1742
spec 125 6 1226
spec 1743 0 1744
spec 1732 5 1745
mp 436 1746 1226
spec 97 5 1226
mp 1722 1747 1748
mp 1717 1718 1749
intro 1750
dne 1751
intro 1752
intro 1753
gen 1754
gen 1755
mp 1635 1226 1756
mp 1598 1757 1712
intro 1758
mp 1638 1713 1759
intro 1760
mp 1641 1642 1761
intro 1762
mp 1582 1583 1763
intro 1764
gen 1765
mp 1124 1540 1766
intro 1767
s 523
= 169 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 591
all 1774
all 1775
* 127 437
s 1777
+ 1778 1
s 302
* 1780 5
s 1781
= 1779 1782
imp 1783 89
all 1784
imp 1785 89
* 1 1782
+ 1787 1777
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
imp 1795 89
imp 1776 1796
imp 1797 89
imp 1798 89
imp 432 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
s 575
= 169 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 1364
all 1813
all 1814
* 301 523
s 1816
+ 1817 1
s 518
* 1819 5
s 1820
= 1818 1821
imp 1822 89
all 1823
imp 1824 89
* 1 1821
+ 1826 1816
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1825 1832
imp 1833 89
imp 1834 89
imp 1815 1835
imp 1836 89
imp 1837 89
imp 432 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 7 763
imp 1847 89
all 1848
imp 1849 89
* 1 763
+ 1851 5
= 437 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 367
imp 1812 1860
all 1861
all 1862
imp 1863 89
imp 1834 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
s 1769
* 1872 5
s 1873
= 240 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 112
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
s 1012
= 169 1888
imp 1889 89
all 1890
imp 1891 89
imp 893 367
imp 1892 1893
all 1894
all 1895
imp 1896 89
imp 1887 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
* 17 127
= 1012 981
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 979 1911
imp 1912 89
imp 1913 367
imp 973 1914
all 1915
all 1916
imp 1917 89
imp 969 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
all 1926
all 1927
spec 1004 5 1226
spec 1928 1 1929
spec 1002 239 1930
spec 1905 1906 1931
imp 1892 1409
all 1933
all 1934
* 437 575
s 1936
+ 1937 1
= 1938 1874
imp 1939 89
all 1940
imp 1941 89
+ 1879 1936
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
imp 1950 89
imp 1935 1951
imp 1952 89
imp 1953 89
imp 432 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
s 1393
= 169 1963
imp 1964 89
all 1965
imp 1966 89
v n11
* 5 1968
s 1969
+ 1970 1
= 1971 443
imp 1972 89
all 1973
imp 1974 89
+ 448 1969
= 127 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 367 1983
imp 1967 1984
all 1985
all 1986
* 523 1012
s 1988
+ 1989 1
s 1808
* 1991 5
s 1992
= 1990 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 1988
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1987 2007
imp 2008 89
imp 2009 89
imp 432 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 112 425
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 423 2023
imp 2024 89
= 301 360
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 358 2030
imp 2031 89
= 301 1401
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 1400 2037
imp 2038 89
imp 2032 2039
imp 1892 2040
all 2041
all 2042
= 112 1943
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 1942 2048
imp 2049 89
imp 2050 89
imp 2043 2051
imp 2052 89
imp 2053 89
imp 2025 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
spec 2016 5 1226
spec 2057 1 1226
* 51 112
s 2062
= 417 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 51
= 127 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
= 489 518
imp 2077 89
all 2078
imp 2079 89
= 489 1769
imp 2081 89
all 2082
imp 2083 89
* 51 127
s 2085
= 7 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 5
= 301 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
* 51 17
s 2100
= 7 2101
imp 2102 89
all 2103
imp 2104 89
* 1 2101
+ 2106 5
= 112 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2105 2112
imp 2113 89
imp 2099 2114
imp 2084 2115
spec 1862 0 1226
spec 2116 51 2117
spec 493 301 1226
mp 2080 2118 2119
mp 2076 2120 1226
mp 432 1226 2121
= 5 523
imp 2123 89
= 169 575
imp 2125 89
all 2126
imp 2127 89
* 441 301
s 2129
= 1351 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 1349
= 437 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
+ 441 1
= 2144 1808
imp 2145 89
all 2146
imp 2147 89
s 239
+ 2149 1
= 2150 1888
imp 2151 89
all 2152
imp 2153 89
* 2149 437
s 2155
= 7 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 5
= 523 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
* 2149 127
s 2170
= 7 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 5
= 301 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2169 2184
imp 2154 2185
* 1 575
imp 988 1859
imp 1967 2188
all 2189
spec 2190 6 1226
spec 2186 2187 2191
= 2150 6
imp 2193 89
all 2194
imp 2195 89
imp 1730 2196
spec 175 6 1226
spec 2197 523 2198
mp 2128 2199 1226
mp 2148 2192 2200
= 240 1012
imp 2202 89
all 2203
imp 2204 89
* 239 437
s 2206
= 7 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 5
= 523 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
= 1396 2156
imp 2221 89
all 2222
imp 2223 89
+ 2161 1394
= 523 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2220 2232
imp 2205 2233
= 169 1393
imp 2235 89
all 2236
imp 2237 89
* 441 523
s 2239
= 1971 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 1969
= 575 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 988 2253
imp 2238 2254
all 2255
spec 2256 5 1226
spec 2234 1 2257
mp 2128 2258 1226
all 2190
s 1968
= 169 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 1022
all 2266
all 2267
= 240 1888
imp 2269 89
all 2270
imp 2271 89
imp 408 2220
imp 2272 2273
imp 2268 2274
v n12
s 2276
= 169 2277
imp 2278 89
all 2279
imp 2280 89
* 168 1012
s 2282
= 7 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 5
= 1393 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 988
imp 2281 2297
all 2298
all 2299
imp 1859 988
imp 1967 2301
imp 2300 2302
all 2303
* 168 1393
s 2305
= 7 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 5
= 1968 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 1021
imp 878 2320
all 2321
all 2322
imp 893 1021
imp 1029 2324
imp 2323 2325
all 2326
all 2327
* 168 1968
s 2329
= 7 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 5
= 2276 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
= 1393 886
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 884 2348
imp 2349 89
imp 2343 2350
imp 878 2351
all 2352
all 2353
= 575 934
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 932 2359
imp 2360 89
imp 2361 2296
imp 1029 2362
imp 2354 2363
all 2364
all 2365
all 2366
* 168 2276
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
v n13
* 1 2369
+ 2375 5
= 2374 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2373 2381
imp 2382 89
imp 2383 893
imp 878 2384
all 2385
all 2386
imp 1036 2319
imp 1029 2388
imp 2387 2389
all 2390
all 2391
all 2392
all 2393
v n14
= 2395 1014
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 1011 2400
imp 2401 89
imp 2402 893
imp 878 2403
all 2404
all 2405
= 2276 886
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 884 2411
imp 2412 89
imp 1036 2413
imp 1029 2414
imp 2406 2415
all 2416
all 2417
all 2418
all 2419
all 2420
spec 1045 301 1226
spec 2421 127 2422
spec 2394 112 2423
spec 2367 17 2424
spec 2328 1769 2425
spec 2304 5 2426
spec 2275 1 2427
mp 2260 2428 1226
mp 1812 2429 1226
mp 367 2430 1226
mp 1859 2259 2431
mp 2143 2201 2432
intro 2433
= 25 575
imp 2435 89
all 2436
imp 2437 89
imp 1346 89
imp 2439 1730
imp 121 2440
spec 210 5 1226
spec 2441 523 2442
= 240 6
imp 2444 89
all 2445
imp 2446 89
imp 2447 121
spec 694 5 1226
spec 2448 523 2449
mp 1812 2450 1226
mp 2438 2443 2451
mp 2124 2452 1226
mp 2128 2434 2453
mp 1363 1226 2454
intro 2455
* 17 1393
s 2457
+ 2458 1
s 6
* 2460 127
s 2461
= 2459 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 2457
= 301 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
= 1 17
refl 5
law 2477
subst 2476 5 523 1226 2478
s 1888
* 2480 127
s 2481
= 1396 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 1394
= 301 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
* 1808 112
s 2496
= 7 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 5
= 127 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
+ 1769 1
= 2511 2497
imp 2512 89
all 2513
imp 2514 89
+ 2502 523
= 127 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2515 2521
imp 2522 89
+ 1808 1
* 1888 127
s 2525
= 2524 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 575
= 301 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
= 7 2526
imp 2540 89
all 2541
imp 2542 89
+ 2531 5
= 301 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
= 523 1
imp 2551 2552
imp 2539 2553
* 1963 301
s 2555
= 169 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 17
= 437 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
= 7 2556
imp 2570 89
all 2571
imp 2572 89
+ 2561 5
= 437 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 104
imp 2569 2582
all 2583
= 169 2207
imp 2585 89
all 2586
imp 2587 89
+ 2212 17
= 523 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2220 104
imp 2596 2597
all 2598
all 2599
= 575 389
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 387 2605
imp 2606 89
= 575 401
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 400 2612
imp 2613 89
imp 2614 104
imp 2607 2615
all 2616
all 2617
all 2618
spec 414 112 1226
spec 2619 17 2620
spec 2600 523 2621
spec 2584 437 2622
spec 2554 1 2623
* 1808 301
s 2625
= 2511 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 523
= 437 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
= 2524 1808
imp 2640 89
all 2641
imp 2642 89
+ 1888 1
= 2644 1888
imp 2645 89
all 2646
imp 2647 89
* 1888 437
s 2649
= 7 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 5
= 523 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2663 2551
imp 2648 2664
spec 2190 523 1226
spec 2665 437 2666
spec 92 1769 1226
mp 2643 2667 2668
mp 2639 2669 1226
mp 2523 2624 2670
= 169 807
imp 2672 89
all 2673
imp 2674 89
* 1 807
+ 2676 17
= 301 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
subst 2684 5 523 1226 1226
mp 2510 2671 2685
subst 2495 437 1 2686 1226
subst 2475 523 5 2479 2687
mp 1363 1226 2688
intro 2689
mp 2124 2456 2690
intro 2691
dne 2692
intro 2693
intro 2694
gen 2695
gen 2696
mp 1815 1226 2697
mp 1834 2698 1226
intro 2699
mp 1837 2122 2700
intro 2701
mp 1840 2061 2702
intro 2703
mp 2059 2060 2704
intro 2705
intro 2706
mp 1863 1226 1226
intro 2708
intro 2709
mp 1865 1226 2710
intro 2711
dne 2712
mp 1863 2707 2713
intro 2714
mp 1834 1226 1226
intro 2716
intro 2717
mp 1865 1226 2718
intro 2719
dne 2720
mp 1834 2715 2721
intro 2722
mp 1866 2723 1226
mp 2018 1226 2724
intro 2725
gen 2726
mp 1868 1226 2727
intro 2728
dne 2729
mp 1962 1226 2730
intro 2731
gen 2732
mp 1871 1932 2733
intro 2734
dne 2735
intro 2736
mp 969 1226 1226
intro 2738
intro 2739
mp 1051 1226 2740
intro 2741
dne 2742
mp 969 2737 2743
intro 2744
mp 1049 1226 1226
intro 2746
intro 2747
mp 1051 1226 2748
intro 2749
dne 2750
mp 1049 2745 2751
intro 2752
mp 1052 1226 1226
intro 2754
intro 2755
mp 1054 1226 2756
intro 2757
dne 2758
mp 1052 2753 2759
intro 2760
mp 432 1226 1226
intro 2762
intro 2763
mp 1054 1226 2764
intro 2765
dne 2766
mp 432 2761 2767
intro 2768
mp 1055 2769 1226
mp 1846 1226 2770
intro 2771
gen 2772
mp 1057 1226 2773
intro 2774
dne 2775
mp 1807 1226 2776
intro 2777
gen 2778
mp 1060 1226 2779
intro 2780
dne 2781
intro 2782
gen 2783
gen 2784
gen 2785
mp 1092 1768 2786
intro 2787
* 239 523
s 2789
= 7 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 5
= 575 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
all 2804
imp 1021 89
all 2806
imp 2807 89
= 1393 360
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 358 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
all 2818
spec 516 437 1226
spec 2819 301 2820
spec 2808 5 2821
= 169 2790
imp 2823 89
all 2824
imp 2825 89
+ 2795 17
= 575 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
* 299 575
s 2835
= 7 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 5
= 1012 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
= 169 766
imp 2850 89
all 2851
imp 2852 89
* 1 766
+ 2854 17
= 437 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
= 7 766
imp 2863 89
all 2864
imp 2865 89
+ 2854 5
= 437 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
* 299 437
s 2875
= 169 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 17
= 523 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 7 2876
imp 2890 89
all 2891
imp 2892 89
+ 2881 5
= 523 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 104
imp 2889 2902
* 302 523
s 2904
= 169 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 17
= 575 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
= 7 2905
imp 2919 89
all 2920
imp 2921 89
+ 2910 5
= 575 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 104
imp 2918 2931
all 2932
* 239 575
s 2934
= 169 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 17
= 1012 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
= 7 2935
imp 2949 89
all 2950
imp 2951 89
+ 2940 5
= 1012 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 104
imp 2948 2961
all 2962
all 2963
= 1393 389
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 387 2969
imp 2970 89
= 1393 401
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 400 2976
imp 2977 89
imp 2978 104
imp 2971 2979
all 2980
all 2981
all 2982
spec 414 301 1226
spec 2983 127 2984
spec 2964 17 2985
spec 2933 1 2986
spec 2903 5 2987
= 240 127
imp 2989 89
all 2990
imp 2991 89
= 300 301
imp 2993 89
all 2994
imp 2995 89
imp 2849 2901
imp 2996 2997
imp 973 2297
all 2999
spec 3000 17 1226
spec 2998 1 3001
mp 2992 3002 1226
mp 2803 3003 1226
mp 2874 2988 3004
mp 2862 3005 1226
subst 2849 1 5 3006 1226
mp 2834 1226 3007
intro 3008
gen 3009
mp 2805 2822 3010
intro 3011
dne 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
gen 3018
gen 3019
gen 3020
gen 3021
gen 3022
mp 1046 2788 3023
intro 3024
imp 750 710
imp 671 3026
all 3027
+ 301 17
+ 3029 1
= 3030 5
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
imp 3037 89
imp 671 3038
imp 3039 89
imp 3040 89
all 3041
+ 437 112
+ 3043 1
= 3044 5
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 713 3049
imp 3050 89
imp 3051 89
imp 671 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
spec 723 113 1226
spec 3057 5 3058
imp 1021 367
imp 574 3060
all 3061
all 3062
imp 3063 89
imp 645 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 988 941
imp 973 3073
all 3074
all 3075
imp 3076 89
all 3077
+ 301 1
= 3079 5
imp 3080 89
all 3081
imp 3082 89
= 8 301
imp 3084 89
all 3085
imp 3086 89
imp 3087 710
imp 671 3088
all 3089
+ 437 1
= 3091 5
imp 3092 89
all 3093
imp 3094 89
imp 1021 941
imp 574 3096
all 3097
all 3098
imp 3099 89
all 3100
imp 3101 89
imp 3095 3102
imp 3090 3103
imp 671 3104
+ 523 1
= 3106 5
imp 3107 89
all 3108
imp 3109 89
imp 2296 941
imp 878 3111
all 3112
all 3113
imp 3114 89
all 3115
imp 3116 89
imp 3110 3117
imp 713 3118
imp 671 3119
all 3120
+ 575 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
= 1968 886
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 884 3131
imp 3132 89
imp 3133 941
imp 878 3134
all 3135
all 3136
imp 3137 89
all 3138
imp 3139 89
imp 3126 3140
imp 713 3141
imp 671 3142
all 3143
all 3144
spec 954 127 1226
spec 3145 112 3146
spec 3121 17 3147
spec 3105 1 3148
mp 671 3149 1226
mp 3028 3150 1226
= 3079 3029
imp 3152 89
all 3153
imp 3154 89
= 3091 3043
imp 3156 89
all 3157
imp 3158 89
imp 3048 3095
imp 3159 3160
= 3106 17
imp 3162 89
all 3163
imp 3164 89
imp 108 3110
imp 3165 3166
all 3167
+ 127 5
spec 125 127 1226
spec 3168 3169 3170
spec 3161 1 3171
= 3169 3169
spec 3153 5 1226
refl 3169
law 3175
mp 3173 3174 3176
intro 3177
mp 3155 3172 3178
mp 3034 3179 1226
mp 3083 3151 3180
* 518 5
s 3182
= 1297 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 301
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
imp 2296 367
imp 2128 3197
all 3198
all 3199
imp 3200 89
imp 3196 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
* 302 112
s 3210
= 300 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 127
= 5 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
= 127 1852
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 1850 3229
imp 3230 89
= 112 1852
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 1850 3236
imp 3237 89
imp 3231 3238
imp 574 3239
all 3240
all 3241
imp 3242 89
imp 3224 3243
imp 3244 89
imp 3245 89
all 3246
imp 3087 798
imp 671 3248
all 3249
= 8 437
imp 3251 89
all 3252
imp 3253 89
imp 3254 864
imp 671 3255
all 3256
* 518 127
s 3258
= 169 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 17
= 5 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
= 301 886
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 884 3277
imp 3278 89
imp 3279 900
imp 2128 3280
all 3281
all 3282
imp 3283 89
imp 3272 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 706 3289
imp 3257 3290
imp 860 3291
imp 706 754
imp 671 3293
all 3294
= 5 2855
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 2853 3300
imp 3301 89
= 437 981
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 979 3307
imp 3308 89
= 112 981
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 979 3314
imp 3315 89
imp 3309 3316
imp 878 3317
all 3318
all 3319
imp 3320 89
imp 3302 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 750 3326
imp 3295 3327
imp 746 3328
all 3329
spec 916 1 1226
spec 915 5 3331
spec 3330 112 3332
spec 3292 17 3333
mp 667 3334 1226
mp 3250 3335 1226
= 3044 17
imp 3337 89
all 3338
imp 3339 89
= 113 3043
imp 3341 89
all 3342
imp 3343 89
+ 523 127
= 128 3345
imp 3346 89
all 3347
imp 3348 89
+ 3345 1
= 3350 5
imp 3351 89
all 3352
imp 3353 89
imp 3354 926
imp 3349 3355
= 3079 17
imp 3357 89
all 3358
imp 3359 89
imp 108 3083
imp 3360 3361
all 3362
spec 125 17 1226
spec 3363 3029 3364
spec 3356 5 3365
+ 17 301
= 3367 3029
spec 3342 301 1226
+ 1 112
= 113 3370
spec 15 17 1226
spec 3371 301 3372
mp 3368 3369 3373
intro 3374
mp 3344 3366 3375
mp 3340 3376 1226
mp 117 3336 3377
+ 518 1
* 1769 5
s 3380
= 3379 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 437
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
= 169 1012
imp 3395 89
all 3396
imp 3397 89
imp 2319 367
imp 3398 3399
all 3400
all 3401
imp 3402 89
imp 3394 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
spec 3409 1 1226
imp 1021 3238
imp 574 3413
all 3414
all 3415
imp 3416 89
imp 3224 3417
imp 3418 89
spec 3204 17 1226
mp 3224 1226 1226
= 240 575
imp 3422 89
all 3423
imp 3424 89
= 301 2213
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 2211 3430
imp 3431 89
= 127 2213
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 2211 3437
imp 3438 89
imp 3432 3439
imp 3425 3440
= 301 981
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 979 3446
imp 3447 89
imp 3309 3448
imp 3398 3449
all 3450
spec 3451 5 1226
spec 3441 1 3452
mp 574 3453 1226
* 239 1012
s 3455
= 7 3456
imp 3457 89
all 3458
imp 3459 89
* 1 3456
+ 3461 5
= 1393 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
imp 3469 3432
imp 3425 3470
imp 2319 3309
imp 3398 3472
all 3473
spec 3474 5 1226
spec 3471 1 3475
mp 574 3476 1226
mp 1021 3477 1226
mp 3231 3454 3478
intro 3479
intro 3480
gen 3481
gen 3482
mp 3416 3421 3483
intro 3484
mp 3419 3420 3485
intro 3486
mp 3206 3412 3487
intro 3488
intro 3489
mp 3242 1226 1226
intro 3491
intro 3492
mp 3244 1226 3493
intro 3494
dne 3495
mp 3242 3490 3496
intro 3497
intro 3421
intro 3499
mp 3244 1226 3500
intro 3501
dne 3502
mp 3224 3498 3503
intro 3504
mp 3245 3505 1226
mp 3411 1226 3506
intro 3507
gen 3508
mp 3247 3378 3509
intro 3510
dne 3511
mp 3209 1226 3512
intro 3513
gen 3514
mp 3078 3181 3515
intro 3516
dne 3517
intro 3518
mp 3034 1226 1226
intro 3520
intro 3521
mp 3036 1226 3522
intro 3523
dne 3524
mp 3034 3519 3525
intro 3526
mp 3028 1226 1226
intro 3528
intro 3529
mp 3036 1226 3530
intro 3531
dne 3532
mp 3028 3527 3533
intro 3534
mp 3037 1226 1226
intro 3536
intro 3537
mp 3039 1226 3538
intro 3539
dne 3540
mp 3037 3535 3541
intro 3542
mp 671 1226 1226
intro 3544
intro 3545
mp 3039 1226 3546
intro 3547
dne 3548
mp 671 3543 3549
intro 3550
mp 3040 3551 1226
mp 3072 1226 3552
intro 3553
gen 3554
mp 3042 3059 3555
intro 3556
dne 3557
gen 3558
gen 3559
gen 3560
gen 3561
mp 1005 3025 3562
intro 3563
= 169 127
imp 3565 89
all 3566
imp 3567 89
imp 988 3238
imp 3568 3569
all 3570
all 3571
imp 3572 89
all 3573
imp 3574 89
imp 706 3575
all 3576
= 25 17
imp 3578 89
all 3579
imp 3580 89
spec 3576 5 1226
spec 92 5 1226
mp 3581 3582 3583
intro 3584
= 169 299
imp 3586 89
all 3587
imp 3588 89
imp 3589 3569
all 3590
all 3591
imp 3592 89
all 3593
imp 3594 89
imp 805 3595
imp 3576 3596
all 3597
imp 436 942
all 3599
all 3600
imp 3601 89
all 3602
imp 3603 89
imp 1722 3604
ind 3576
= 0 360
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 358 3611
imp 3612 89
imp 1859 3613
imp 436 3614
all 3615
all 3616
spec 3602 0 1226
mp 3617 3618 1756
intro 3619
intro 3620
mp 3605 3606 3621
mp 706 1226 1226
= 169 302
imp 3624 89
all 3625
imp 3626 89
imp 1021 900
imp 3627 3628
all 3629
all 3630
imp 3631 89
all 3632
imp 3633 89
imp 2220 89
all 3635
imp 988 89
all 3637
imp 3638 89
= 1012 360
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 358 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
all 3649
spec 516 301 1226
spec 3650 127 3651
spec 3639 5 3652
imp 2296 3316
imp 522 3654
all 3655
all 3656
imp 3657 89
all 3658
imp 3659 89
* 299 301
s 3661
= 169 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 17
= 5 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3448 3316
imp 973 3676
all 3677
all 3678
imp 3679 89
imp 3675 3680
imp 3681 89
imp 3682 89
all 3683
= 489 301
imp 3685 89
all 3686
imp 3687 89
= 59 437
imp 3689 89
all 3690
imp 3691 89
imp 3087 3692
imp 671 3693
all 3694
* 302 437
s 3696
= 169 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 17
= 5 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
= 437 1014
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 1011 3715
imp 3716 89
= 112 1014
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 1011 3722
imp 3723 89
imp 3717 3724
imp 574 3725
all 3726
all 3727
imp 3728 89
imp 3710 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3087 3734
imp 3695 3735
imp 3688 3736
= 489 437
imp 3738 89
all 3739
imp 3740 89
= 59 523
imp 3742 89
all 3743
imp 3744 89
imp 706 3745
imp 671 3746
all 3747
= 5 2827
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 2826 3753
imp 3754 89
= 523 2289
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 2287 3760
imp 3761 89
= 112 2289
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 2287 3767
imp 3768 89
imp 3762 3769
imp 878 3770
all 3771
all 3772
imp 3773 89
imp 3755 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3254 3779
imp 3748 3780
imp 3741 3781
all 3782
= 575 886
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 884 3788
imp 3789 89
imp 3790 900
imp 878 3791
all 3792
all 3793
imp 3794 89
imp 874 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 706 3800
imp 867 3801
imp 860 3802
all 3803
all 3804
spec 916 5 1226
spec 3805 112 3806
spec 3783 17 3807
spec 3737 1 3808
mp 746 3809 1226
= 8 523
imp 3811 89
all 3812
imp 3813 89
imp 3814 3692
imp 671 3815
spec 3816 1 1226
mp 671 3817 1226
= 128 437
imp 3819 89
all 3820
imp 3821 89
= 25 301
imp 3823 89
all 3824
imp 3825 89
imp 3083 108
imp 3826 3827
spec 125 1 1226
spec 124 112 3829
spec 3828 301 3830
mp 750 3831 1226
mp 3822 3832 1226
mp 3254 3818 3833
intro 3834
intro 3835
gen 3836
mp 757 3810 3837
= 3106 127
imp 3839 89
all 3840
imp 3841 89
imp 3126 108
imp 2438 3843
spec 124 437 3829
spec 3844 112 3845
* 299 523
s 3847
= 7 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 5
= 575 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
= 8 575
imp 3862 89
all 3863
imp 3864 89
imp 3861 3865
= 8 1012
imp 3867 89
all 3868
imp 3869 89
imp 1021 3870
all 3871
= 8 1393
imp 3873 89
all 3874
imp 3875 89
imp 2815 3876
all 3877
all 3878
spec 921 437 1226
spec 3879 301 3880
spec 3872 17 3881
spec 3866 1 3882
mp 2220 3883 1226
mp 3814 3846 3884
mp 3842 3885 1226
mp 750 3838 3886
imp 2319 3724
imp 1773 3888
all 3889
all 3890
imp 3891 89
all 3892
imp 3893 89
spec 3892 1 1226
= 5 301
imp 3896 89
= 240 523
imp 3898 89
all 3899
imp 3900 89
= 437 2953
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 2952 3906
imp 3907 89
= 127 2953
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 2952 3913
imp 3914 89
imp 3908 3915
imp 3901 3916
= 301 2289
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 2287 3922
imp 3923 89
imp 3762 3924
imp 2128 3925
all 3926
spec 3927 5 1226
spec 3917 1 3928
mp 973 3929 1226
* 239 1393
s 3931
= 7 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 5
= 1968 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 3908
imp 3901 3946
imp 2343 3762
imp 2128 3948
all 3949
spec 3950 5 1226
spec 3947 1 3951
mp 973 3952 1226
mp 2296 3953 1226
mp 3448 3930 3954
intro 3955
= 25 437
imp 3957 89
all 3958
imp 3959 89
spec 2441 301 2442
spec 2448 301 2449
mp 522 3962 1226
mp 3960 3961 3963
mp 3897 3964 1226
mp 973 3956 3965
mp 3316 1226 3966
intro 3967
* 6 575
s 3969
= 169 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 17
= 127 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
subst 2476 5 301 1226 2478
* 518 1012
s 3985
= 7 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 5
= 1393 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
* 1769 575
s 4000
= 7 4001
imp 4002 89
all 4003
imp 4004 89
* 1 4001
+ 4006 5
= 127 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4005 4012
imp 4013 89
= 300 3986
imp 4015 89
all 4016
imp 4017 89
+ 3991 127
= 1393 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
* 1769 1393
s 4027
= 1297 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 301
= 1968 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
= 7 4028
imp 4042 89
all 4043
imp 4044 89
+ 4033 5
= 1968 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
= 127 1
imp 4053 4054
imp 4041 4055
* 1808 1968
s 4057
= 169 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 17
= 2276 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
= 7 4058
imp 4072 89
all 4073
imp 4074 89
+ 4063 5
= 2276 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 104
imp 4071 4084
all 4085
* 239 2276
s 4087
= 169 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 17
= 2374 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 7 4088
imp 4102 89
all 4103
imp 4104 89
+ 4093 5
= 2374 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 104
imp 4101 4114
all 4115
all 4116
= 2395 389
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 387 4122
imp 4123 89
= 2395 401
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 400 4129
imp 4130 89
imp 4131 104
imp 4124 4132
all 4133
all 4134
all 4135
spec 414 1012 1226
spec 4136 575 4137
spec 4117 301 4138
spec 4086 112 4139
spec 4056 1 4140
mp 4026 4141 1226
mp 3999 4142 1226
subst 4014 112 1 4143 1226
intro 4144
* 6 1393
s 4146
= 169 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 17
= 1968 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
= 1 437
refl 301
law 4162
subst 4161 301 5 3984 4163
subst 4160 5 301 4164 1226
mp 3999 4145 4165
subst 3983 301 5 3984 4166
mp 3316 1226 4167
intro 4168
mp 3897 3968 4169
intro 4170
dne 4171
intro 4172
intro 4173
gen 4174
gen 4175
mp 3657 3895 4176
intro 4177
intro 4178
mp 3679 1226 1226
intro 4180
intro 4181
mp 3681 1226 4182
intro 4183
dne 4184
mp 3679 4179 4185
intro 4186
mp 3675 1226 1226
intro 4188
intro 4189
mp 3681 1226 4190
intro 4191
dne 4192
mp 3675 4187 4193
intro 4194
mp 3682 4195 1226
mp 3894 1226 4196
intro 4197
gen 4198
mp 3684 3887 4199
intro 4200
dne 4201
mp 3660 1226 4202
intro 4203
gen 4204
mp 3636 3653 4205
intro 4206
dne 4207
mp 3634 1226 4208
intro 4209
gen 4210
mp 3574 3623 4211
intro 4212
dne 4213
intro 4214
= 25 168
imp 4216 89
all 4217
imp 4218 89
imp 186 108
imp 4219 4220
spec 124 193 3829
spec 4221 17 4222
spec 102 1 1226
mp 102 4223 4224
mp 805 4225 1226
mp 706 4215 4226
intro 4227
intro 4228
gen 4229
mp 3598 3622 4230
mp 3577 3585 4231
intro 4232
intro 4233
intro 4234
gen 4235
gen 4236
gen 4237
gen 4238
mp 955 3564 4239
intro 4240
mp 364 1226 1226
intro 4242
intro 4243
mp 366 1226 4244
intro 4245
dne 4246
+ 5 359
= 4248 127
spec 3824 359 1226
* 5 383
+ 17 4251
= 4252 1
= 1 301
refl 127
law 4255
subst 4254 127 360 1226 4256
= 25 42
spec 15 5 1226
spec 4258 359 4259
subst 4253 360 127 4257 4260
mp 4249 4250 4261
intro 4262
mp 3826 1226 4263
intro 4264
gen 4265
mp 363 4247 4266
intro 4267
dne 4268
intro 4269
gen 4270
gen 4271
gen 4272
gen 4273
mp 922 4241 4274
intro 4275
= 7 127
imp 4277 89
all 4278
imp 4279 89
* 6 301
s 4281
* 4282 1
* 3662 17
s 4284
= 4283 4285
imp 4286 89
all 4287
imp 4288 89
imp 4280 4289
all 4290
imp 4291 89
all 4292
imp 204 754
imp 671 4294
all 4295
* 6 437
s 4297
* 4298 1
* 2207 17
s 4300
= 4299 4301
imp 4302 89
all 4303
imp 4304 89
imp 805 4305
all 4306
imp 4307 89
all 4308
imp 4309 89
imp 4296 4310
imp 746 4311
spec 822 17 1226
spec 4312 5 4313
mp 860 4314 1226
mp 867 4315 1226
= 240 3662
imp 4317 89
all 4318
imp 4319 89
+ 3667 112
= 5 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
imp 988 3316
imp 973 4329
all 4330
all 4331
imp 4332 89
imp 4328 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
* 383 5
s 4339
* 382 301
+ 4341 17
* 4340 4342
+ 301 4343
= 4344 389
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 387 4349
imp 4350 89
* 3697 112
s 4352
* 3696 523
+ 4354 127
* 4353 4355
+ 523 4356
= 4357 886
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 884 4362
imp 4363 89
imp 893 4364
imp 878 4365
all 4366
all 4367
imp 4368 89
imp 4351 4369
imp 4370 89
s 368
* 353 127
+ 4373 5
* 4372 4374
+ 127 4375
spec 4336 4376 1226
= 25 382
imp 4378 89
all 4379
imp 4380 89
imp 121 2447
spec 175 5 1226
spec 4382 353 4383
= 128 382
imp 4385 89
all 4386
imp 4387 89
= 25 127
imp 4389 89
all 4390
imp 4391 89
= 113 301
imp 4393 89
all 4394
imp 4395 89
imp 3083 121
imp 4396 4397
= 128 17
imp 4399 89
all 4400
imp 4401 89
imp 108 926
imp 4402 4403
all 4404
spec 125 5 1226
spec 4405 112 4406
spec 4398 353 4407
mp 4392 4408 1226
+ 2085 1
= 4410 382
imp 4411 89
all 4412
imp 4413 89
= 128 2085
imp 4415 89
all 4416
imp 4417 89
* 51 301
= 3079 4419
imp 4420 89
all 4421
imp 4422 89
+ 4419 1
= 4424 5
imp 4425 89
all 4426
imp 4427 89
imp 4428 3083
imp 4423 4429
= 3091 17
imp 4431 89
all 4432
imp 4433 89
imp 108 3095
imp 4434 4435
all 4436
spec 125 112 1226
spec 4437 2062 4438
spec 4430 353 4439
= 112 2062
imp 4054 3083
spec 110 112 1226
spec 4442 2062 4443
= 1 2085
spec 56 112 1226
refl 2062
law 4447
subst 4445 2062 112 4446 4448
mp 4441 4444 4449
mp 4418 4440 4450
= 128 127
imp 4452 89
all 4453
imp 4454 89
= 489 239
imp 4456 89
all 4457
imp 4458 89
= 489 299
imp 4460 89
all 4461
imp 4462 89
= 4424 307
imp 4464 89
all 4465
imp 4466 89
imp 3083 4467
imp 4463 4468
= 489 302
imp 4470 89
all 4471
imp 4472 89
+ 2100 1
= 4474 595
imp 4475 89
all 4476
imp 4477 89
imp 108 4478
imp 4473 4479
all 4480
= 4474 148
imp 4482 89
all 4483
imp 4484 89
imp 108 4485
imp 860 4486
all 4487
all 4488
spec 157 51 1226
spec 4489 168 4490
spec 4481 112 4491
spec 4469 112 4492
spec 493 17 1226
mp 4459 4493 4494
spec 92 112 1226
mp 4455 4495 4496
mp 4414 4451 4497
mp 4388 4409 4498
mp 4381 4384 4499
mp 387 1226 4500
* 1 4374
+ 4502 127
* 4503 354
+ 4504 5
= 4376 4505
spec 4346 4503 1226
s 837
* 4508 4342
+ 301 4509
* 1 4342
+ 4511 301
* 4512 383
+ 4513 17
= 4510 4514
* 3662 1
s 4516
* 3661 437
+ 4518 5
* 4517 4519
+ 437 4520
* 1 4519
+ 4522 437
* 4523 3662
+ 4524 5
= 4521 4525
all 4526
* 3697 1
s 4528
* 3696 17
+ 4530 5
* 4529 4531
+ 17 4532
* 1 4531
+ 4534 17
* 4535 3697
+ 4536 5
= 4533 4537
all 4538
all 4539
spec 835 353 1226
spec 4540 127 4541
spec 4527 5 4542
spec 4515 1 4543
mp 4506 4507 4544
intro 4545
mp 4348 4501 4546
intro 4547
mp 4351 1226 4548
* 880 1
= 4550 4356
imp 4551 89
all 4552
imp 4553 89
* 2790 1
= 4555 5
imp 4556 89
all 4557
imp 4558 89
+ 575 5
= 4560 2827
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 2826 4565
imp 4566 89
imp 4559 4567
imp 2834 4568
+ 4518 112
* 4285 4570
= 169 2836
imp 4572 89
all 4573
imp 4574 89
+ 2841 17
= 1012 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
* 2836 1
= 4584 5
imp 4585 89
all 4586
imp 4587 89
+ 1012 5
= 4589 4576
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4575 4594
imp 4595 89
imp 4588 4596
imp 4583 4597
all 4598
= 169 3456
imp 4600 89
all 4601
imp 4602 89
+ 3461 17
= 1393 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
* 3456 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
+ 1393 5
= 4617 4604
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4603 4622
imp 4623 89
imp 4616 4624
imp 4611 4625
all 4626
all 4627
= 1968 389
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 387 4633
imp 4634 89
+ 1968 5
= 4636 389
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 387 4641
imp 4642 89
imp 841 4643
imp 4635 4644
all 4645
all 4646
all 4647
spec 855 437 1226
spec 4648 301 4649
spec 4628 5 4650
spec 4599 1 4651
spec 4569 4571 4652
mp 893 4653 1226
= 4550 4353
imp 4655 89
all 4656
imp 4657 89
* 518 523
s 4659
* 4660 127
s 4661
= 4555 4662
imp 4663 89
all 4664
imp 4665 89
* 4662 5
= 4555 4667
imp 4668 89
all 4669
imp 4670 89
imp 4666 4671
= 4584 17
imp 4673 89
all 4674
imp 4675 89
= 4584 69
imp 4677 89
all 4678
imp 4679 89
imp 4676 4680
all 4681
spec 691 4282 1226
spec 4682 4285 4683
spec 4672 4570 4684
= 7 437
imp 4686 89
all 4687
imp 4688 89
* 6 523
s 4690
* 4691 1
= 4692 4662
imp 4693 89
all 4694
imp 4695 89
imp 4689 4696
spec 4697 5 1226
mp 878 4698 1226
mp 4658 4685 4699
mp 4554 4654 4700
intro 4701
intro 4702
gen 4703
gen 4704
mp 4368 4549 4705
intro 4706
mp 4371 4377 4707
intro 4708
mp 4338 1226 4709
intro 4710
gen 4711
mp 4293 4316 4712
intro 4713
dne 4714
intro 4715
intro 4716
intro 4717
gen 4718
gen 4719
gen 4720
gen 4721
mp 917 4276 4722
intro 4723
mp 387 1226 1226
intro 4725
intro 4726
mp 395 1226 4727
intro 4728
dne 4729
mp 387 1226 4730
mp 393 1226 1226
intro 4732
intro 4733
mp 395 1226 4734
intro 4735
dne 4736
+ 437 17
= 4738 4321
imp 4739 89
all 4740
imp 4741 89
= 4516 17
imp 4743 89
all 4744
+ 523 112
+ 3702 127
= 4746 4747
imp 4748 89
all 4749
imp 4750 89
* 8 3662
+ 4752 112
= 4738 4753
spec 4749 8 1226
* 18 3697
+ 4756 127
= 3370 4757
* 5 3662
+ 4759 112
= 1 523
refl 437
law 4762
subst 4761 437 4760 1226 4763
* 17 3697
+ 4765 127
+ 4766 1
= 4767 4757
* 3697 5
= 1 4769
refl 4516
law 4771
subst 4770 4516 17 1226 4772
refl 17
law 4774
subst 1224 17 4516 4773 4775
+ 4766 4769
= 4777 1
* 127 301
* 1 4779
* 1 301
* 5 4779
+ 1093 112
+ 4782 4783
+ 5 4784
+ 4781 4785
+ 4780 4786
+ 1 4787
= 1 4757
= 4757 1
+ 4782 1093
+ 5 4791
+ 4781 4792
+ 4780 4793
+ 1 4794
+ 4795 112
* 301 437
* 5 4797
* 17 4797
* 17 437
+ 4799 4800
+ 17 4801
+ 438 4802
+ 4798 4803
+ 5 4804
+ 4805 127
= 4806 1
+ 4794 112
+ 1 4808
+ 4804 127
+ 5 4810
= 4811 8
= 4810 1
+ 4793 112
+ 4780 4814
+ 4803 127
+ 4798 4816
+ 4798 1
= 4817 4818
= 4816 1
+ 4792 112
+ 4781 4821
+ 4802 127
+ 438 4823
+ 438 1
= 4824 4825
= 4823 1
+ 4791 112
+ 5 4828
+ 4801 127
+ 17 4830
= 4831 25
+ 4801 1
+ 4800 1
+ 4799 4834
= 4833 4835
* 437 523
* 112 4837
+ 4838 5
+ 4839 1
+ 4838 8
= 4840 4841
all 4842
spec 23 4782 1226
spec 4843 1093 4844
spec 4836 112 4845
refl 4829
law 4847
subst 4832 4828 4784 4846 4848
+ 4802 1
+ 17 4833
= 4850 4851
+ 112 8
= 159 4853
all 4854
spec 23 5 1226
spec 4855 4791 4856
spec 4852 112 4857
subst 4827 4829 4785 4849 4858
refl 4822
law 4860
subst 4826 4821 4785 4859 4861
+ 4803 1
+ 438 4850
= 4863 4864
* 17 523
+ 4866 5
+ 4867 1
+ 4866 8
= 4868 4869
all 4870
spec 23 4781 1226
spec 4871 4792 4872
spec 4865 112 4873
subst 4820 4822 4786 4862 4874
refl 4815
law 4876
subst 4819 4814 4786 4875 4877
+ 4804 1
+ 4798 4863
= 4879 4880
* 17 4837
+ 4882 5
+ 4883 1
+ 4882 8
= 4884 4885
all 4886
spec 23 4780 1226
spec 4887 4793 4888
spec 4881 112 4889
subst 4813 4815 4787 4878 4890
refl 4809
law 4892
subst 4812 4808 4787 4891 4893
+ 4805 1
+ 5 4879
= 4895 4896
spec 23 1 1226
spec 22 4794 4898
spec 4897 112 4899
subst 4807 4809 4788 4894 4900
+ 1 127
= 4757 4902
= 4756 1
+ 4779 301
+ 51 4905
* 13 4906
+ 5 17
+ 4797 437
+ 51 4909
* 4908 4910
= 4911 1
+ 4780 4781
+ 1 4913
+ 4914 4792
+ 4798 438
+ 5 4916
+ 4917 4802
= 4918 1
+ 4913 4792
+ 1 4920
+ 4916 4802
+ 5 4922
= 4923 8
+ 4916 1
+ 4798 4825
= 4925 4926
spec 4887 4781 4888
spec 4927 4792 4928
refl 4921
law 4930
subst 4924 4920 4794 4929 4931
+ 4917 1
+ 5 4925
= 4933 4934
spec 22 4913 4898
spec 4935 4792 4936
subst 4919 4921 4795 4932 4937
* 1 4906
* 5 4906
+ 4939 4940
* 5 4910
* 17 4910
+ 4942 4943
= 4944 1
+ 4914 4940
+ 4917 4943
= 4947 4933
= 4943 1
* 5 51
* 5 4905
+ 4950 4951
* 17 51
* 17 4909
+ 4953 4954
= 4955 1
+ 5 4951
+ 17 4954
= 4958 25
+ 4797 1
* 17 4960
+ 4799 70
= 4961 4962
* 112 8
+ 148 680
= 4964 4965
all 4966
spec 74 5 1226
spec 4967 4779 4968
spec 4963 301 4969
refl 4957
law 4971
subst 4959 4951 4791 4970 4972
+ 1 4954
= 4955 4974
spec 53 5 1226
refl 4952
law 4977
subst 4975 4950 5 4976 4978
subst 4956 4957 4792 4973 4979
* 17 489
+ 4953 70
= 4981 4982
spec 4967 51 4968
spec 4983 4905 4984
subst 4949 4952 4792 4980 4985
refl 4946
law 4987
subst 4948 4940 4792 4986 4988
+ 1 4943
= 4944 4990
= 4942 1
* 1 4905
+ 52 4993
* 5 4909
+ 4950 4995
= 4996 1
+ 1 4993
+ 5 4995
= 4999 8
* 5 4960
+ 4798 59
= 5001 5002
spec 74 1 1226
spec 73 4779 5004
spec 5003 301 5005
refl 4998
law 5007
subst 5000 4993 4913 5006 5008
+ 1 4995
= 4996 5010
spec 53 1 1226
refl 4994
law 5013
subst 5011 52 1 5012 5014
subst 4997 4998 4914 5009 5015
* 5 489
+ 4950 59
= 5017 5018
spec 73 51 5004
spec 5019 4905 5020
subst 4992 4994 4914 5016 5021
refl 4941
law 5023
subst 4991 4939 4914 5022 5024
subst 4945 4946 4915 4989 5025
* 4908 1
+ 59 70
= 5027 5028
spec 80 1 1226
spec 79 5 5030
spec 5029 4906 5031
subst 4912 4941 4915 5026 5032
subst 4912 4915 4795 4938 5033
* 13 3662
* 4908 3697
= 5036 5027
= 3697 1
+ 4905 51
+ 4909 51
= 5040 1
+ 51 301
+ 4779 5042
+ 4797 489
+ 51 4960
= 5044 5045
+ 4837 8
+ 4837 1
+ 5 5048
= 5047 5049
all 5050
spec 34 4779 1226
spec 5051 51 5052
spec 5046 301 5053
+ 301 51
+ 4779 5055
+ 437 51
+ 4797 5057
= 5058 4960
+ 1 437
= 3091 5060
spec 15 301 1226
spec 5061 51 5062
refl 5056
law 5064
subst 5059 5055 5042 5063 5065
+ 4909 1
+ 4797 3091
= 5067 5068
+ 4837 5
+ 5070 1
= 5071 5047
all 5072
spec 23 4779 1226
spec 5073 301 5074
spec 5069 51 5075
subst 5041 5056 5043 5066 5076
subst 5041 5043 4906 5054 5077
s 4905
= 1 5040
+ 4905 0
s 5081
+ 4909 0
s 5083
= 5084 193
add0 4905
law 5086
refl 5082
law 5088
subst 5085 5081 4905 5087 5089
addS 4905 0
law 5091
subst 5041 5082 5079 5090 5092
refl 5039
law 5094
subst 5080 5039 5079 5093 5095
= 3697 193
= 3696 1
+ 51 127
* 5099 301
* 5042 437
= 5101 1
+ 301 4779
spec 5061 4779 5062
+ 4419 4779
* 51 437
+ 5106 4797
+ 1 4797
= 5107 5108
spec 56 301 1226
refl 5105
law 5111
subst 5109 4419 301 5110 5112
* 5042 1
* 301 1
+ 55 5115
= 5114 5116
+ 51 5
* 5118 1
+ 55 59
= 5119 5120
all 5121
spec 80 51 1226
spec 5122 127 5123
spec 5117 301 5124
subst 5102 5105 5103 5113 5125
subst 5102 5103 4905 5104 5126
* 1 437
= 3696 5128
= 302 1
+ 127 51
+ 1 301
= 3079 5132
spec 15 127 1226
spec 5133 51 5134
= 1 5055
= 5055 1
+ 127 0
s 5138
+ 301 0
s 5140
= 5141 193
add0 127
law 5143
refl 5139
law 5145
subst 5142 5138 127 5144 5146
addS 127 0
law 5148
subst 5137 5139 299 5147 5149
refl 5131
law 5151
subst 5136 5131 299 5150 5152
subst 5130 5131 5099 5135 5153
refl 3661
law 5155
subst 5129 299 5099 5154 5156
subst 5098 5100 4905 5127 5157
refl 3662
law 5159
subst 5097 3661 4905 5158 5160
subst 5038 5079 5039 5096 5161
subst 5038 5039 4906 5078 5162
refl 5035
law 5164
subst 5037 3662 4906 5163 5165
= 4756 3702
spec 4258 1 4259
refl 4752
law 5169
subst 5167 8 13 5168 5170
subst 4904 5035 4907 5166 5171
subst 4904 4907 4795 5034 5172
refl 4753
law 5174
subst 4903 4752 4795 5173 5175
subst 4790 4796 4788 4901 5176
subst 4789 4753 4788 5177 5175
+ 4785 4914
+ 4800 127
+ 4799 5180
+ 17 5181
+ 5182 4917
= 5183 1
+ 4781 4784
+ 4780 5185
+ 1 5186
+ 5 5187
+ 438 5181
+ 4798 5189
+ 5 5190
+ 17 5191
= 5192 1
+ 5 5186
+ 1 5194
+ 17 5190
+ 5 5196
= 5197 8
= 5196 1
+ 5 5185
+ 4780 5200
+ 17 5189
+ 4798 5202
= 5203 4818
+ 17 4825
+ 438 25
= 5205 5206
+ 5 113
= 4853 5208
all 5209
spec 34 5 1226
spec 5210 4781 5211
spec 5207 4784 5212
refl 5201
law 5214
subst 5204 5200 4786 5213 5215
+ 17 4818
+ 4798 25
= 5217 5218
spec 5210 4780 5211
spec 5219 5185 5220
subst 5199 5201 4787 5216 5221
refl 5195
law 5223
subst 5198 5194 4787 5222 5224
spec 5210 1 5211
spec 32 5186 5226
subst 5193 5195 4788 5225 5227
+ 4784 4914
+ 5 5229
+ 5181 4917
+ 17 5231
= 5232 25
= 5231 1
+ 4781 4783
+ 4780 5235
+ 1 5236
+ 4782 5237
+ 438 5180
+ 4798 5239
+ 5 5240
+ 4799 5241
= 5242 1
+ 4782 5236
+ 1 5244
+ 4799 5240
+ 5 5246
= 5247 8
= 5246 1
+ 4782 5235
+ 4780 5250
+ 4799 5239
+ 4798 5252
= 5253 4818
+ 4799 4825
+ 4799 1
+ 438 5256
= 5255 5257
+ 4838 1
+ 5 5259
= 4841 5260
all 5261
spec 34 4782 1226
spec 5262 4781 5263
spec 5258 4783 5264
refl 5251
law 5266
subst 5254 5250 5185 5265 5267
+ 4799 4818
+ 4798 5256
= 5269 5270
spec 5262 4780 5263
spec 5271 5235 5272
subst 5249 5251 5186 5268 5273
refl 5245
law 5275
subst 5248 5244 5186 5274 5276
+ 4799 8
+ 5 5256
= 5278 5279
spec 5262 1 5263
spec 5280 5236 5281
subst 5243 5245 5187 5277 5282
+ 4783 4914
+ 4782 5284
+ 5180 4917
+ 4799 5286
= 5287 5256
= 5286 1
+ 4781 112
+ 4780 5290
+ 1 5291
+ 1093 5292
+ 438 127
+ 4798 5294
+ 5 5295
+ 4800 5296
= 5297 1
+ 1093 5291
+ 1 5299
+ 4800 5295
+ 5 5301
= 5302 8
= 5301 1
+ 1093 5290
+ 4780 5305
+ 4800 5294
+ 4798 5307
= 5308 4818
+ 4800 4825
+ 438 4834
= 5310 5311
* 112 523
+ 5313 8
+ 5313 1
+ 5 5315
= 5314 5316
all 5317
spec 34 1093 1226
spec 5318 4781 5319
spec 5312 112 5320
refl 5306
law 5322
subst 5309 5305 5235 5321 5323
+ 4800 4818
+ 4798 4834
= 5325 5326
spec 5318 4780 5319
spec 5327 5290 5328
subst 5304 5306 5236 5324 5329
refl 5300
law 5331
subst 5303 5299 5236 5330 5332
+ 4800 8
+ 5 4834
= 5334 5335
spec 5318 1 5319
spec 5336 5291 5337
subst 5298 5300 5237 5333 5338
+ 112 4914
+ 1093 5340
+ 127 4917
+ 4800 5342
= 5343 4834
= 5342 1
+ 112 4913
+ 1 5346
+ 127 4916
+ 5 5348
= 5349 8
= 5348 1
+ 112 4781
+ 4780 5352
+ 127 438
+ 4798 5354
= 5355 4818
= 128 4902
spec 15 112 1226
spec 5357 4781 5358
refl 5353
law 5360
subst 5356 5352 5290 5359 5361
+ 127 4818
+ 4798 128
= 5363 5364
+ 301 8
+ 5 3079
= 5366 5367
all 5368
spec 34 112 1226
spec 5369 4780 5370
spec 5365 4781 5371
subst 5351 5353 5291 5362 5372
refl 5347
law 5374
subst 5350 5346 5291 5373 5375
+ 127 8
+ 5 128
= 5377 5378
spec 5369 1 5370
spec 5379 4913 5380
subst 5345 5347 5292 5376 5381
refl 5341
law 5383
subst 5344 5340 5292 5382 5384
+ 5180 1
+ 4800 128
= 5386 5387
+ 5313 5
+ 5389 1
= 5390 5314
all 5391
spec 23 1093 1226
spec 5392 112 5393
spec 5388 4914 5394
subst 5289 5341 5293 5385 5395
subst 5289 5293 5237 5339 5396
refl 5285
law 5398
subst 5288 5284 5237 5397 5399
+ 5181 1
+ 4799 5386
= 5401 5402
spec 4843 4783 4844
spec 5403 4914 5404
subst 5234 5285 5238 5400 5405
subst 5234 5238 5187 5283 5406
refl 5230
law 5408
subst 5233 5229 5187 5407 5409
+ 5182 1
+ 17 5401
= 5411 5412
spec 4855 4784 4856
spec 5413 4914 5414
subst 5184 5230 5188 5410 5415
subst 5184 5188 4788 5228 5416
+ 4785 4516
+ 5182 4769
= 5419 5411
= 4769 1
* 4906 1
* 4910 5
= 5423 1
* 4905 1
+ 55 5425
* 4909 5
+ 418 5427
= 5428 1
+ 1 5425
+ 5 5427
= 5431 8
= 5427 1
* 4779 1
+ 5434 5115
* 4797 5
* 437 5
+ 5436 5437
= 5438 1
+ 4780 5115
+ 4798 5437
= 5441 4818
* 437 1
= 5443 5128
spec 66 301 1226
spec 5444 1 5445
refl 5440
law 5447
subst 5442 5115 4781 5446 5448
+ 1 5437
= 5438 5450
= 5436 1
* 127 4781
* 301 438
= 5454 1
* 1 127
* 5456 301
* 1093 1
* 5 5115
= 5458 5459
spec 86 1 1226
spec 85 127 5461
spec 5460 301 5462
* 127 1
* 5464 301
* 301 5
* 5466 437
= 5467 5128
= 5115 4781
spec 66 127 1226
spec 5469 1 5470
refl 5465
law 5472
subst 5468 5464 5456 5471 5473
= 1 5467
* 5466 1
* 301 59
= 5476 5477
* 5437 1
* 437 59
= 5479 5480
all 5481
spec 86 127 1226
spec 5482 1 5483
spec 5478 301 5484
subst 5475 5465 5453 5485 5473
subst 5455 5465 5457 5474 5486
subst 5455 5457 4780 5463 5487
* 127 5115
* 301 5437
= 5490 5115
refl 5489
law 5492
subst 5491 5115 4781 5446 5493
* 4797 1
* 301 5443
= 5495 5496
spec 5482 301 5483
spec 5497 1 5498
subst 5452 5489 5453 5494 5499
subst 5452 5453 4780 5488 5500
refl 5435
law 5502
subst 5451 5434 4780 5501 5503
subst 5439 5440 4913 5449 5504
* 4909 1
+ 5495 5443
= 5506 5507
* 5070 1
* 4837 1
+ 5510 59
= 5509 5511
all 5512
spec 80 4779 1226
spec 5513 301 5514
spec 5508 1 5515
subst 5433 5435 4913 5505 5516
refl 5430
law 5518
subst 5432 5425 4913 5517 5519
+ 1 5427
= 5428 5521
refl 5426
law 5523
subst 5522 55 1 1507 5524
subst 5429 5430 4914 5520 5525
* 4910 1
+ 55 5506
= 5527 5528
spec 5122 4905 5123
spec 5529 1 5530
subst 5424 5426 4914 5526 5531
= 4769 64
subst 5533 3662 4906 5163 4772
subst 5421 5422 4914 5532 5534
refl 5418
law 5536
subst 5420 4516 4914 5535 5537
+ 1 4769
= 4777 5539
= 4766 1
= 4766 4902
= 4765 1
= 4765 70
refl 4759
law 5545
subst 5544 3662 4906 5163 5546
subst 5543 4940 4792 4986 5547
refl 4760
law 5549
subst 5542 4759 4792 5548 5550
subst 5541 4821 4785 4859 5551
+ 4760 4516
refl 5553
law 5554
subst 5540 4760 4785 5552 5555
subst 4778 5418 5179 5538 5556
subst 4778 5179 4788 5417 5557
subst 4778 4788 4753 5178 5558
subst 4768 4516 17 4776 5559
subst 4758 4760 437 4764 5560
mp 4754 4755 5561
intro 5562
mp 4751 1226 5563
intro 5564
gen 5565
mp 4745 1226 5566
intro 5567
dne 5568
mp 4742 1226 5569
intro 5570
gen 5571
mp 392 4737 5572
intro 5573
dne 5574
mp 846 4731 5575
intro 5576
intro 5577
intro 5578
gen 5579
gen 5580
gen 5581
gen 5582
gen 5583
mp 856 4724 5584
intro 5585
* 127 112
+ 5587 17
* 956 5588
+ 112 5589
= 5590 1
* 1 1614
* 17 112
* 1 5593
* 17 1167
* 1 5595
+ 17 5593
+ 5 5597
+ 5596 5598
+ 5594 5599
+ 5592 5600
+ 64 5601
* 5 5588
+ 5603 112
* 5604 299
+ 5605 17
= 1 5606
= 5606 1
+ 5596 5597
+ 5594 5609
+ 5592 5610
+ 64 5611
+ 5612 5
* 5 17
* 5 1906
* 5 1471
* 112 1210
* 5 5617
+ 112 1471
+ 5618 5619
+ 5616 5620
+ 5615 5621
+ 5614 5622
+ 5623 17
= 5624 1
+ 5611 5
+ 64 5626
+ 5622 17
+ 5614 5628
+ 5614 1
= 5629 5630
= 5628 1
+ 5610 5
+ 5592 5633
+ 5621 17
+ 5615 5635
+ 5615 1
= 5636 5637
= 5635 1
+ 5609 5
+ 5594 5640
+ 5620 17
+ 5616 5642
+ 5616 1
= 5643 5644
= 5642 1
+ 5597 5
+ 5596 5647
+ 5619 17
+ 5618 5649
+ 5618 1
= 5650 5651
= 5649 1
+ 5 5593
+ 17 5654
+ 112 25
+ 17 113
= 5656 5657
all 5379
spec 34 17 1226
spec 5659 5 5660
spec 5658 5593 5661
+ 5593 5
+ 17 5663
+ 1471 17
+ 112 5665
= 5666 113
+ 1471 1
+ 1 1471
= 5668 5669
spec 15 5593 1226
spec 5670 5 5671
refl 5664
law 5673
subst 5667 5663 5654 5672 5674
+ 5619 1
+ 112 5668
= 5676 5677
+ 3169 1
= 5679 5377
all 5680
spec 23 17 1226
spec 5681 5593 5682
spec 5678 5 5683
subst 5653 5664 5655 5675 5684
subst 5653 5655 5598 5662 5685
refl 5648
law 5687
subst 5652 5647 5598 5686 5688
+ 5620 1
+ 5618 5676
= 5690 5691
* 127 1243
* 17 5693
+ 5694 5
+ 5695 1
+ 5694 8
= 5696 5697
all 5698
spec 23 5596 1226
spec 5699 5597 5700
spec 5692 5 5701
subst 5646 5648 5599 5689 5702
refl 5641
law 5704
subst 5645 5640 5599 5703 5705
+ 5621 1
+ 5616 5690
= 5707 5708
* 17 4779
+ 5710 5
+ 5711 1
+ 5710 8
= 5712 5713
all 5714
spec 23 5594 1226
spec 5715 5609 5716
spec 5709 5 5717
subst 5639 5641 5600 5706 5718
refl 5634
law 5720
subst 5638 5633 5600 5719 5721
+ 5622 1
+ 5615 5707
= 5723 5724
* 17 1062
+ 5726 5
+ 5727 1
+ 5726 8
= 5728 5729
all 5730
spec 23 5592 1226
spec 5731 5610 5732
spec 5725 5 5733
subst 5632 5634 5601 5722 5734
refl 5627
law 5736
subst 5631 5626 5601 5735 5737
+ 5623 1
+ 5614 5723
= 5739 5740
+ 5663 1
+ 5593 8
= 5742 5743
all 5744
spec 23 64 1226
spec 5745 5611 5746
spec 5741 5 5747
subst 5625 5627 5602 5738 5748
= 5606 42
= 5605 1
+ 5594 17
+ 64 5752
+ 51 112
* 5753 5754
+ 5616 112
+ 5614 5756
* 5757 5099
= 5758 1
+ 64 5592
+ 5760 5610
+ 5614 5615
+ 5762 1
+ 5614 5637
= 5763 5764
spec 5745 5592 5746
spec 5765 5610 5766
* 64 5754
* 5752 5754
+ 5768 5769
* 5614 5099
* 5756 5099
+ 5771 5772
= 5773 1
+ 5760 5769
+ 5762 5772
= 5776 5763
= 5772 1
+ 5594 5596
+ 5779 5597
+ 5616 5618
+ 5781 1
+ 5616 5651
= 5782 5783
spec 5715 5596 5716
spec 5784 5597 5785
* 5594 5754
* 17 5754
+ 5787 5788
* 5616 5099
* 112 5099
+ 5790 5791
= 5792 1
+ 5779 5788
+ 5781 5791
= 5795 5782
= 5791 1
+ 4953 5593
* 112 51
+ 5799 1471
= 5800 5669
spec 53 17 1226
refl 5798
law 5803
subst 5801 4953 17 5802 5804
* 112 489
+ 5799 680
= 5806 5807
* 127 8
* 127 5
+ 5810 5464
= 5809 5811
all 5812
spec 74 17 1226
spec 5813 51 5814
spec 5808 112 5815
subst 5797 5798 5597 5805 5816
refl 5794
law 5818
subst 5796 5788 5597 5817 5819
+ 1 5791
= 5792 5821
= 5790 1
* 5594 51
* 5594 112
+ 5824 5825
* 5616 51
* 5616 127
+ 5827 5828
= 5829 1
+ 5594 5825
+ 5616 5828
= 5832 5644
= 5828 1
* 5593 112
* 1 5835
* 1471 127
* 5 5837
= 5838 59
* 1471 1
* 112 5464
= 5840 5841
* 5810 1
* 127 59
= 5843 5844
all 5845
spec 86 17 1226
spec 5846 112 5847
spec 5842 112 5848
refl 5836
law 5850
subst 5839 5835 5595 5849 5851
* 5616 1
* 5 5840
= 5853 5854
spec 85 5593 5461
spec 5855 112 5856
subst 5834 5836 5596 5852 5857
refl 5831
law 5859
subst 5833 5825 5596 5858 5860
+ 1 5828
= 5829 5862
spec 53 5594 1226
refl 5826
law 5865
subst 5863 5824 5594 5864 5866
subst 5830 5831 5779 5861 5867
* 5616 489
+ 5827 5853
= 5869 5870
* 5710 8
* 5710 5
* 5710 1
+ 5873 5874
= 5872 5875
all 5876
spec 74 5594 1226
spec 5877 51 5878
spec 5871 112 5879
subst 5823 5826 5779 5868 5880
refl 5789
law 5882
subst 5822 5787 5779 5881 5883
subst 5793 5794 5780 5820 5884
* 5756 1
+ 5853 680
= 5886 5887
* 5711 1
+ 5874 59
= 5889 5890
all 5891
spec 80 5594 1226
spec 5892 17 5893
spec 5888 5754 5894
subst 5778 5789 5780 5885 5895
subst 5778 5780 5610 5786 5896
refl 5775
law 5898
subst 5777 5769 5610 5897 5899
+ 1 5772
= 5773 5901
= 5771 1
* 64 51
* 64 112
+ 5904 5905
* 5614 51
* 5614 127
+ 5907 5908
= 5909 1
+ 64 5905
+ 5614 5908
= 5912 5630
* 5614 1
* 5 70
= 5914 5915
spec 85 5 5461
spec 5916 112 5917
refl 5911
law 5919
subst 5913 5905 5592 5918 5920
+ 1 5908
= 5909 5922
spec 53 64 1226
refl 5906
law 5925
subst 5923 5904 64 5924 5926
subst 5910 5911 5760 5921 5927
* 5614 489
+ 5907 5914
= 5929 5930
* 5593 8
* 5593 5
* 5593 1
+ 5933 5934
= 5932 5935
all 5936
spec 74 64 1226
spec 5937 51 5938
spec 5931 112 5939
subst 5903 5906 5760 5928 5940
refl 5770
law 5942
subst 5902 5768 5760 5941 5943
subst 5774 5775 5761 5900 5944
* 5757 1
+ 5914 5886
= 5946 5947
* 5663 1
+ 5934 59
= 5949 5950
all 5951
spec 80 64 1226
spec 5952 5752 5953
spec 5948 5754 5954
subst 5759 5770 5761 5945 5955
subst 5759 5761 5612 5767 5956
* 5753 239
* 5757 299
= 5959 5946
= 299 1
+ 112 51
spec 5357 51 5358
= 1 5131
= 5131 1
+ 112 0
s 5966
= 5139 193
add0 112
law 5969
refl 5967
law 5971
subst 5968 5966 112 5970 5972
addS 112 0
law 5974
subst 5965 5967 239 5973 5975
refl 5962
law 5977
subst 5964 5962 239 5976 5978
subst 5961 5962 5754 5963 5979
refl 5958
law 5981
subst 5960 239 5754 5980 5982
* 1 299
= 5605 5984
= 5604 1
+ 64 5594
+ 5987 17
+ 5614 5616
+ 5989 1
+ 5614 5644
= 5990 5991
spec 5745 5594 5746
spec 5992 17 5993
= 5604 3370
= 5603 1
* 1 5654
* 5 25
+ 5614 59
= 5998 5999
spec 73 5 5004
spec 6000 5593 6001
= 5603 59
= 5588 1
= 5588 42
= 5464 5456
spec 66 112 1226
spec 6006 17 6007
refl 825
law 6009
subst 6005 735 5593 6008 6010
subst 6004 5663 5654 5672 6011
refl 828
law 6013
subst 6003 825 5654 6012 6014
subst 5996 5997 5987 6002 6015
refl 829
law 6017
subst 5995 828 5987 6016 6018
subst 5986 5988 5753 5994 6019
refl 830
law 6021
subst 5985 829 5753 6020 6022
subst 5751 5958 5755 5983 6023
subst 5751 5755 5612 5957 6024
refl 831
law 6026
subst 5750 830 5612 6025 6027
subst 5608 5613 5602 5749 6028
subst 5607 831 5602 6029 6027
+ 5596 5654
+ 5594 6031
+ 5592 6032
+ 64 6033
+ 17 6034
+ 17 1471
+ 5618 6036
+ 5616 6037
+ 5615 6038
+ 5614 6039
+ 112 6040
= 6041 1
+ 17 6033
+ 64 6043
+ 112 6039
+ 5614 6045
= 6046 5630
= 6045 1
+ 17 6032
+ 5592 6049
+ 112 6038
+ 5615 6051
= 6052 5637
= 6051 1
+ 17 6031
+ 5594 6055
+ 112 6037
+ 5616 6057
= 6058 5644
= 6057 1
+ 5596 5655
+ 112 6036
+ 5618 6062
= 6063 5651
refl 6061
law 6065
subst 6064 5655 5598 5662 6066
+ 112 5651
+ 5618 113
= 6068 6069
spec 5659 5596 5660
spec 6070 5654 6071
subst 6060 6061 5599 6067 6072
refl 6056
law 6074
subst 6059 6055 5599 6073 6075
+ 112 5644
+ 5616 113
= 6077 6078
spec 5659 5594 5660
spec 6079 6031 6080
subst 6054 6056 5600 6076 6081
refl 6050
law 6083
subst 6053 6049 5600 6082 6084
+ 112 5637
+ 5615 113
= 6086 6087
spec 5659 5592 5660
spec 6088 6032 6089
subst 6048 6050 5601 6085 6090
refl 6044
law 6092
subst 6047 6043 5601 6091 6093
+ 112 5630
+ 5614 113
= 6095 6096
spec 5659 64 5660
spec 6097 6033 6098
subst 6042 6044 5602 6094 6099
= 5590 113
= 5589 1
+ 1 622
+ 51 6103
* 6104 5654
+ 5 1555
+ 51 6106
* 6107 6036
= 6108 1
+ 5592 5779
+ 64 6110
+ 5654 6111
+ 5615 5781
+ 5614 6113
+ 6036 6114
= 6115 1
+ 5596 5593
+ 5594 6117
+ 5592 6118
+ 64 6119
+ 5 6120
+ 5618 1471
+ 5616 6122
+ 5615 6123
+ 5614 6124
+ 17 6125
= 6126 1
+ 5 6119
+ 64 6128
+ 17 6124
+ 5614 6130
= 6131 5630
= 6130 1
+ 5 6118
+ 5592 6134
+ 17 6123
+ 5615 6136
= 6137 5637
= 6136 1
+ 5 6117
+ 5594 6140
+ 17 6122
+ 5616 6142
= 6143 5644
+ 17 5651
+ 5618 25
= 6145 6146
spec 5210 5596 5211
spec 6147 5593 6148
refl 6141
law 6150
subst 6144 6140 6031 6149 6151
+ 17 5644
+ 5616 25
= 6153 6154
spec 5210 5594 5211
spec 6155 6117 6156
subst 6139 6141 6032 6152 6157
refl 6135
law 6159
subst 6138 6134 6032 6158 6160
+ 17 5637
+ 5615 25
= 6162 6163
spec 5210 5592 5211
spec 6164 6118 6165
subst 6133 6135 6033 6161 6166
refl 6129
law 6168
subst 6132 6128 6033 6167 6169
+ 17 5630
+ 5614 25
= 6171 6172
spec 5210 64 5211
spec 6173 6119 6174
subst 6127 6129 6034 6170 6175
+ 5593 6111
+ 5 6177
+ 1471 6114
+ 17 6179
= 6180 25
= 6179 1
+ 5593 6110
+ 64 6183
+ 1471 6113
+ 5614 6185
= 6186 5630
= 6185 1
+ 5593 5779
+ 5592 6189
+ 1471 5781
+ 5615 6191
= 6192 5637
= 6191 1
+ 5593 5596
+ 5594 6195
+ 1471 5618
+ 5616 6197
= 6198 5644
spec 5670 5596 5671
refl 6196
law 6201
subst 6199 6195 6117 6200 6202
+ 1471 5644
+ 5616 5668
= 6204 6205
+ 4779 8
+ 4779 1
+ 5 6208
= 6207 6209
all 6210
spec 34 5593 1226
spec 6211 5594 6212
spec 6206 5596 6213
subst 6194 6196 6118 6203 6214
refl 6190
law 6216
subst 6193 6189 6118 6215 6217
+ 1471 5637
+ 5615 5668
= 6219 6220
spec 6211 5592 6212
spec 6221 5779 6222
subst 6188 6190 6119 6218 6223
refl 6184
law 6225
subst 6187 6183 6119 6224 6226
+ 1471 5630
+ 5614 5668
= 6228 6229
spec 6211 64 6212
spec 6230 6110 6231
subst 6182 6184 6120 6227 6232
refl 6178
law 6234
subst 6181 6177 6120 6233 6235
+ 6036 1
+ 17 5668
= 6237 6238
spec 4855 5593 4856
spec 6239 6111 6240
subst 6116 6178 6121 6236 6241
subst 6116 6121 6034 6176 6242
* 51 5654
* 6103 5654
+ 6244 6245
* 51 6036
* 6106 6036
+ 6247 6248
= 6249 1
+ 5654 6245
+ 6036 6248
= 6252 6237
= 6248 1
+ 5592 5596
+ 5987 6255
+ 5615 5618
+ 5989 6257
= 6258 1
+ 5594 6255
+ 64 6260
+ 5616 6257
+ 5614 6262
= 6263 5630
+ 5616 5637
+ 5615 5644
= 6265 6266
+ 5710 1
+ 5 6268
= 5713 6269
all 6270
spec 34 5594 1226
spec 6271 5592 6272
spec 6267 5596 6273
refl 6261
law 6275
subst 6264 6260 6110 6274 6276
spec 5992 6255 5993
subst 6259 6261 6111 6277 6278
* 622 5654
+ 5997 6280
* 5 6036
* 1555 6036
+ 6282 6283
= 6284 1
+ 5987 6280
+ 5989 6283
= 6287 5990
= 6283 1
* 622 5
* 622 5593
+ 6290 6291
* 1555 17
* 1555 1471
+ 6293 6294
= 6295 1
+ 5592 6291
+ 5615 6294
= 6298 5637
= 6294 1
* 112 5593
* 1 6301
* 127 1471
* 5 6303
= 6304 59
= 6303 1
* 735 112
* 5587 127
= 6308 5456
refl 6307
law 6310
subst 6309 735 5593 6008 6311
= 1 6308
* 5587 1
* 127 680
= 6314 6315
all 5478
spec 86 112 1226
spec 6317 17 6318
spec 6316 112 6319
subst 6313 6307 6301 6320 6311
subst 6306 6307 5835 6312 6321
subst 6306 5835 5595 5849 6322
refl 6302
law 6324
subst 6305 6301 5595 6323 6325
* 1555 1
* 5 5464
= 6327 6328
spec 85 112 5461
spec 6329 5593 6330
subst 6300 6302 5596 6326 6331
refl 6297
law 6333
subst 6299 6291 5596 6332 6334
+ 1 6294
= 6295 6336
= 6293 1
* 1 148
* 5 146
= 6340 59
spec 6006 5 6007
refl 6339
law 6343
subst 6341 148 1614 6342 6344
spec 6329 5 6330
subst 6338 6339 5592 6345 6346
refl 6292
law 6348
subst 6337 6290 5592 6347 6349
subst 6296 6297 6255 6335 6350
* 1555 25
+ 6293 6327
= 6352 6353
* 17 301
* 6355 8
* 6355 5
* 6355 1
+ 6357 6358
= 6356 6359
all 6360
spec 74 622 1226
spec 6361 5 6362
spec 6354 5593 6363
subst 6289 6292 6255 6351 6364
refl 6286
law 6366
subst 6288 6280 6255 6365 6367
+ 1 6283
= 6284 6369
refl 6281
law 6371
subst 6370 5997 5987 6002 6372
subst 6285 6286 6256 6368 6373
* 6106 1
+ 59 6327
= 6375 6376
spec 79 622 5030
spec 6377 5654 6378
subst 6254 6281 6256 6374 6379
subst 6254 6256 6111 6279 6380
refl 6251
law 6382
subst 6253 6245 6111 6381 6383
+ 1 6248
= 6249 6385
= 6247 1
* 51 5593
+ 418 6388
* 51 1471
+ 2100 6390
= 6391 1
+ 5 6388
+ 17 6390
= 6394 25
spec 56 5593 1226
refl 6393
law 6397
subst 6395 6388 5593 6396 6398
+ 1 6390
= 6391 6400
spec 56 5 1226
refl 6389
law 6403
subst 6401 418 5 6402 6404
subst 6392 6393 5654 6399 6405
* 51 25
+ 2100 55
= 6407 6408
* 51 8
+ 418 55
= 6410 6411
all 6412
spec 74 51 1226
spec 6413 5 6414
spec 6409 5593 6415
subst 6387 6389 5654 6406 6416
refl 6246
law 6418
subst 6386 6244 5654 6417 6419
subst 6250 6251 6112 6384 6420
* 6107 1
+ 55 6375
= 6422 6423
spec 5122 6103 5123
spec 6424 5654 6425
subst 6109 6246 6112 6421 6426
subst 6109 6112 6034 6243 6427
* 6104 825
* 6107 5588
= 6430 6422
refl 6429
law 6432
subst 6431 825 5654 6012 6433
* 1 5588
= 5589 6435
= 956 1
+ 6103 51
+ 6106 51
= 6439 1
+ 51 622
+ 1 6441
+ 5 489
+ 51 8
= 6443 6444
spec 34 1 1226
spec 33 51 6446
spec 6445 622 6447
+ 622 51
+ 1 6449
+ 1555 51
+ 5 6451
= 6452 8
+ 1555 1
+ 1 1555
= 6454 6455
spec 15 622 1226
spec 6456 51 6457
refl 6450
law 6459
subst 6453 6449 6441 6458 6460
+ 6106 1
+ 5 6454
= 6462 6463
spec 22 622 4898
spec 6464 51 6465
subst 6440 6450 6442 6461 6466
subst 6440 6442 6104 6448 6467
s 6103
= 1 6439
+ 6103 0
s 6471
+ 6106 0
s 6473
= 6474 193
add0 6103
law 6476
refl 6472
law 6478
subst 6475 6471 6103 6477 6479
addS 6103 0
law 6481
subst 6440 6472 6469 6480 6482
refl 6438
law 6484
subst 6470 6438 6469 6483 6485
= 956 193
= 307 1
* 5754 1
* 5099 5
= 6490 1
+ 55 680
+ 418 5810
= 6493 1
+ 1 680
+ 5 5810
= 6496 8
spec 6006 1 6007
refl 6495
law 6499
subst 6497 680 622 6498 6500
+ 1 5810
= 6493 6502
refl 6492
law 6504
subst 6503 55 1 1507 6505
subst 6494 6495 6103 6501 6506
* 5099 1
+ 55 5464
= 6508 6509
spec 5122 112 5123
spec 6510 1 6511
subst 6491 6492 6103 6507 6512
= 307 64
refl 326
law 6515
subst 6514 239 5754 5980 6516
subst 6488 6489 6103 6513 6517
refl 824
law 6519
subst 6487 326 6103 6518 6520
subst 6437 6469 6438 6486 6521
subst 6437 6438 6104 6468 6522
refl 826
law 6524
subst 6436 824 6104 6523 6525
subst 6102 6429 6105 6434 6526
subst 6102 6105 6034 6428 6527
refl 827
law 6529
subst 6101 826 6034 6528 6530
subst 5591 6035 5602 6100 6531
subst 5591 5602 831 6030 6532
gen 6533
gen 6534
gen 6535
gen 6536
mp 836 5586 6537
intro 6538
imp 805 4289
all 6540
imp 6541 89
all 6542
imp 6543 89
imp 204 6544
all 6545
spec 6545 1 1226
spec 92 1 1226
mp 92 6547 6548
intro 6549
imp 338 4289
all 6551
imp 6552 89
all 6553
imp 6554 89
imp 219 6555
imp 6545 6556
all 6557
= 7 0
imp 6559 89
all 6560
imp 6561 89
imp 6562 814
all 6563
imp 6564 89
all 6565
imp 6566 89
imp 97 6567
ind 6545
* 6 112
s 6570
* 6571 1
* 354 0
s 6573
= 6572 6574
imp 6575 89
all 6576
imp 6577 89
imp 6562 6578
all 6579
spec 6565 0 1226
spec 181 1 1226
imp 97 186
imp 436 6583
= 240 17
imp 6585 89
all 6586
imp 6587 89
imp 108 1730
imp 6588 6589
all 6590
spec 125 193 1226
spec 6591 0 6592
spec 6584 1 6593
mp 6562 6594 1226
spec 97 1 1226
mp 97 6595 6596
mp 180 6582 6597
intro 6598
dne 6599
intro 6600
gen 6601
mp 6580 6581 6602
intro 6603
intro 6604
mp 6568 6569 6605
spec 4221 5 4222
mp 102 6607 4224
mp 219 6608 1226
mp 204 1226 6609
= 7 299
imp 6611 89
all 6612
imp 6613 89
* 3697 17
s 6615
= 4299 6616
imp 6617 89
all 6618
imp 6619 89
imp 6614 6620
all 6621
imp 6622 89
all 6623
imp 6624 89
* 766 5
= 6626 4517
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
= 113 112
imp 6633 89
all 6634
imp 6635 89
* 880 5
= 6637 4529
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 4280 6644
imp 4455 6645
imp 3695 6646
imp 3688 6647
imp 3254 3745
imp 671 6649
all 6650
* 975 5
s 4555
= 6652 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 219 6660
imp 3826 6661
imp 6651 6662
imp 3741 6663
all 6664
= 489 523
imp 6666 89
all 6667
imp 6668 89
= 59 575
imp 6670 89
all 6671
imp 6672 89
imp 750 6673
imp 671 6674
all 6675
* 1007 5
* 2935 1
s 6678
= 6677 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 219 6686
imp 761 6687
imp 6676 6688
imp 6669 6689
all 6690
all 6691
spec 782 112 1226
spec 6692 17 6693
spec 6665 17 6694
spec 6648 5 6695
mp 746 6696 1226
mp 757 6697 1226
spec 92 17 1226
mp 6636 6698 6699
mp 1029 6700 1226
= 7 302
imp 6702 89
all 6703
imp 6704 89
* 4660 17
s 6706
= 4692 6707
imp 6708 89
all 6709
imp 6710 89
imp 6705 6711
all 6712
imp 6713 89
all 6714
imp 6715 89
= 7 518
imp 6717 89
all 6718
imp 6719 89
* 3970 1
* 4001 17
s 6722
= 6721 6723
imp 6724 89
all 6725
imp 6726 89
imp 6720 6727
all 6728
imp 6729 89
all 6730
imp 6731 89
* 127 6707
+ 6733 17
* 4660 6734
s 6735
= 4692 6736
imp 6737 89
all 6738
imp 6739 89
imp 6705 6740
all 6741
* 17 4517
+ 6743 1
spec 6730 6744 1226
* 1007 1
= 6746 5
imp 6747 89
all 6748
imp 6749 89
s 4769
* 4353 6751
* 112 6751
+ 6753 5
* 3697 6754
s 6755
= 1 6736
* 4660 1
s 6758
* 127 6759
+ 6760 1
* 4660 6761
s 6762
* 4662 6759
= 6763 6764
* 4001 1
s 6766
* 5 6767
+ 6768 1
* 4001 6769
s 6770
* 4001 5
s 6772
* 6773 6767
= 6771 6774
all 6775
spec 793 3697 1226
spec 6776 112 6777
spec 6765 5 6778
refl 6756
law 6780
subst 6757 6756 6752 6779 6781
= 1 127
imp 6783 89
* 4662 6707
= 4692 6785
imp 6786 89
all 6787
imp 6788 89
* 4001 301
s 6790
= 6746 6791
imp 6792 89
all 6793
imp 6794 89
* 6791 5
= 6746 6796
imp 6797 89
all 6798
imp 6799 89
imp 6795 6800
= 4612 17
imp 6802 89
all 6803
imp 6804 89
= 4612 69
imp 6806 89
all 6807
imp 6808 89
imp 6805 6809
all 6810
* 193 437
s 6812
spec 691 6813 1226
spec 6811 4353 6814
spec 6801 6751 6815
= 7 301
imp 6817 89
all 6818
imp 6819 89
= 6721 6791
imp 6821 89
all 6822
imp 6823 89
imp 4689 6824
spec 6825 1 1226
spec 210 1 1226
spec 209 127 6827
spec 694 1 1226
spec 693 127 6829
mp 6705 6830 1226
mp 3087 6828 6831
mp 6784 6832 1226
mp 6820 6826 6833
mp 4696 6816 6834
mp 6789 1226 6835
intro 6836
* 4001 112
s 6838
* 6791 6839
= 6721 6840
imp 6841 89
all 6842
imp 6843 89
refl 1
law 6845
subst 295 1 127 1226 6846
* 518 575
s 6848
* 6849 1
= 6850 5
imp 6851 89
all 6852
imp 6853 89
* 6751 4353
= 1 6785
* 4662 1
* 1 4662
= 6857 6858
spec 66 4353 1226
spec 6859 6751 6860
refl 6752
law 6862
subst 6856 6752 6855 6861 6863
* 2905 1
= 6865 6707
imp 6866 89
all 6867
imp 6868 89
= 6850 6839
imp 6870 89
all 6871
imp 6872 89
* 6839 5
= 6850 6874
imp 6875 89
all 6876
imp 6877 89
imp 6873 6878
* 1769 1012
s 6880
* 6881 1
= 6882 17
imp 6883 89
all 6884
imp 6885 89
= 6882 69
imp 6887 89
all 6888
imp 6889 89
imp 6886 6890
all 6891
spec 691 2876 1226
spec 6892 6751 6893
spec 6879 4353 6894
* 2876 17
= 6896 6751
spec 6867 17 1226
mp 6897 6898 1226
intro 6899
mp 6869 6895 6900
subst 6854 6855 6752 6864 6901
subst 6844 127 1 6847 6902
mp 6789 1226 6903
intro 6904
mp 6784 6837 6905
intro 6906
dne 6907
subst 6750 6752 6756 6782 6908
intro 6909
gen 6910
mp 6742 6745 6911
intro 6912
mp 6732 1226 6913
intro 6914
gen 6915
mp 6629 1226 6916
intro 6917
dne 6918
mp 6716 1226 6919
intro 6920
gen 6921
mp 6632 6701 6922
intro 6923
dne 6924
mp 6625 1226 6925
intro 6926
gen 6927
mp 6543 6610 6928
intro 6929
dne 6930
intro 6931
intro 6932
gen 6933
mp 6558 6606 6934
mp 6546 6550 6935
intro 6936
intro 6937
gen 6938
gen 6939
mp 823 6539 6940
intro 6941
s 148
* 17 6943
+ 6944 5
* 112 6945
s 6946
= 6947 1
* 5 227
* 1 6949
* 1 17
+ 6951 5614
+ 6950 6952
+ 51 6953
s 735
* 6955 6943
= 1 6956
= 6956 1
+ 51 5614
+ 51 6951
* 6959 6960
+ 51 5593
+ 51 1614
* 6962 6963
= 6964 1
+ 6950 5614
+ 6960 6966
* 5 5595
+ 6968 5593
+ 6963 6969
= 6970 1
+ 6951 6966
+ 51 6972
+ 1614 6969
+ 51 6974
= 6975 489
+ 6968 1
+ 1614 6977
+ 1614 1
+ 6968 6979
= 6978 6980
+ 1906 8
+ 1906 1
+ 5 6983
= 6982 6984
all 6985
spec 34 6951 1226
spec 6986 6950 6987
spec 6981 5614 6988
refl 6973
law 6990
subst 6976 6972 6953 6989 6991
+ 6963 1
+ 51 6979
= 6993 6994
+ 5118 1
= 6996 6444
all 6997
spec 23 51 1226
spec 6998 6951 6999
spec 6995 6966 7000
subst 6971 6973 6954 6992 7001
* 51 6960
* 5614 6960
+ 7003 7004
* 51 6963
* 5593 6963
+ 7006 7007
= 7008 1
+ 6960 7004
+ 6963 7007
= 7011 6993
= 7007 1
+ 5614 6950
+ 5593 1
+ 1 5593
= 7015 7016
spec 15 5614 1226
spec 7017 6950 7018
* 5614 6951
+ 5907 7020
* 5593 51
* 5593 1614
+ 7022 7023
= 7024 1
+ 5614 7020
+ 5593 7023
= 7027 7015
= 7023 1
* 1 227
* 5 7030
* 5 1167
* 17 7032
= 7033 1
* 64 227
spec 5916 227 5917
* 59 227
* 69 1167
* 1 1167
= 7038 7039
= 70 6951
spec 66 5 1226
spec 7041 1 7042
refl 7037
law 7044
subst 7040 59 64 7043 7045
= 1 7038
* 148 1
* 112 59
= 7048 7049
all 7050
spec 86 5 1226
spec 7051 1 7052
spec 84 227 7053
subst 7047 7037 7031 7054 7045
subst 7034 7037 7035 7046 7055
subst 7034 7035 6950 7036 7056
* 17 6951
* 5 7058
* 112 1614
* 17 7060
= 7061 70
= 7060 1
* 6951 17
* 1614 1
* 5 680
= 7065 7066
spec 85 17 5461
spec 7067 17 7068
* 70 17
* 148 112
= 7071 622
= 680 622
spec 66 17 1226
spec 7073 1 7074
refl 7070
law 7076
subst 7072 70 6951 7075 7077
= 1 7071
spec 5846 1 5847
spec 7050 17 7080
subst 7079 7070 7058 7081 7077
subst 7063 7070 7064 7078 7082
subst 7063 7064 7030 7069 7083
refl 7059
law 7085
subst 7062 7058 7030 7084 7086
* 17 680
= 5934 7088
spec 7051 17 7052
spec 7089 6951 7090
subst 7029 7059 7031 7087 7091
subst 7029 7031 6950 7057 7092
refl 7026
law 7094
subst 7028 7020 6950 7093 7095
+ 1 7023
= 7024 7097
spec 53 5614 1226
refl 7021
law 7100
subst 7098 5907 5614 7099 7101
subst 7025 7026 7014 7096 7102
* 5593 489
+ 7022 5934
= 7104 7105
* 1471 8
* 1471 5
+ 7108 5840
= 7107 7109
all 7110
spec 74 5614 1226
spec 7111 51 7112
spec 7106 6951 7113
subst 7013 7021 7014 7103 7114
subst 7013 7014 6966 7019 7115
refl 7010
law 7117
subst 7012 7004 6966 7116 7118
+ 1 7007
= 7008 7120
= 7006 1
* 51 6951
+ 1584 7123
* 51 1614
+ 1584 7125
= 7126 1
+ 51 7123
+ 51 7125
= 7129 489
spec 56 6951 1226
refl 7128
law 7132
subst 7130 7123 6951 7131 7133
+ 1 7125
= 7126 7135
refl 7124
law 7137
subst 7136 1584 51 1667 7138
subst 7127 7128 6960 7134 7139
* 51 489
+ 1584 55
= 7141 7142
spec 6413 51 6414
spec 7143 6951 7144
subst 7122 7124 6960 7140 7145
refl 7005
law 7147
subst 7121 7003 6960 7146 7148
subst 7009 7010 6967 7119 7149
* 6962 1
+ 55 5934
= 7151 7152
spec 5122 5614 5123
spec 7153 6960 7154
subst 6965 7005 6967 7150 7155
subst 6965 6967 6954 7002 7156
* 6959 784
* 6962 6943
= 7159 7151
= 6943 1
+ 6951 51
+ 1 1614
= 6979 7163
spec 15 6951 1226
spec 7164 51 7165
s 6951
+ 1614 51
= 1 7168
= 7168 1
+ 6951 0
s 7171
+ 1614 0
s 7173
= 7174 193
add0 6951
law 7176
refl 7172
law 7178
subst 7175 7171 6951 7177 7179
addS 6951 0
law 7181
subst 7170 7172 7167 7180 7182
refl 7162
law 7184
subst 7169 7162 7167 7183 7185
= 6943 193
refl 784
law 7188
subst 7187 70 6951 7075 7189
subst 7161 7167 7162 7186 7190
subst 7161 7162 6960 7166 7191
refl 7158
law 7193
subst 7160 784 6960 7192 7194
* 1 6943
= 6956 7196
= 6955 1
+ 5614 51
spec 7017 51 7018
s 5614
+ 5593 51
= 1 7202
= 7202 1
+ 5614 0
s 7205
+ 5593 0
s 7207
= 7208 193
add0 5614
law 7210
refl 7206
law 7212
subst 7209 7205 5614 7211 7213
addS 5614 0
law 7215
subst 7204 7206 7201 7214 7216
refl 7199
law 7218
subst 7203 7199 7201 7217 7219
= 6955 193
spec 7073 5 7074
refl 789
law 7223
subst 7221 69 5614 7222 7224
subst 7198 7201 7199 7220 7225
subst 7198 7199 6959 7200 7226
refl 790
law 7228
subst 7197 789 6959 7227 7229
subst 6958 7158 6961 7195 7230
subst 6958 6961 6954 7157 7231
subst 6957 790 6954 7232 7229
+ 6953 51
+ 1614 5593
+ 6968 7235
+ 7236 51
= 7237 1
+ 51 6952
+ 6950 7239
+ 6968 489
+ 51 6977
= 7241 7242
* 17 5617
+ 7244 8
+ 7244 1
+ 5 7246
= 7245 7247
all 7248
spec 34 6950 1226
spec 7249 51 7250
spec 7243 6952 7251
+ 6952 51
+ 6950 7253
+ 7235 51
+ 6968 7255
= 7256 6977
= 7255 1
+ 6951 6959
+ 1614 489
= 7260 6994
spec 6986 51 6987
spec 7261 5614 7262
+ 6951 7199
+ 1614 7202
= 7265 6979
refl 7264
law 7267
subst 7266 7199 6959 7200 7268
+ 7235 1
+ 1614 7015
= 7270 7271
+ 1906 5
+ 7273 1
= 7274 6982
all 7275
spec 23 6951 1226
spec 7276 5614 7277
spec 7272 51 7278
subst 7258 7264 7259 7269 7279
subst 7258 7259 7239 7263 7280
refl 7254
law 7282
subst 7257 7253 7239 7281 7283
+ 7236 1
+ 6968 7270
= 7285 7286
+ 7244 5
+ 7288 1
= 7289 7245
all 7290
spec 23 6950 1226
spec 7291 6952 7292
spec 7287 51 7293
subst 7238 7254 7240 7284 7294
subst 7238 7240 6954 7252 7295
s 6953
= 1 7237
+ 6953 0
s 7299
+ 7236 0
s 7301
= 7302 193
add0 6953
law 7304
refl 7300
law 7306
subst 7303 7299 6953 7305 7307
addS 6953 0
law 7309
subst 7238 7300 7297 7308 7310
refl 7234
law 7312
subst 7298 7234 7297 7311 7313
= 6947 193
= 6946 1
* 1 5614
+ 7317 5
+ 1 7318
* 17 7319
* 5 5593
+ 7321 17
+ 5 7322
* 112 7323
= 7324 1
* 17 7318
+ 70 7326
* 112 7322
+ 148 7328
= 7329 1
+ 6951 7326
+ 1614 7328
= 7332 6979
= 7328 1
* 17 7317
+ 7335 69
* 112 7321
+ 7337 735
= 7338 1
+ 6950 69
+ 6968 735
= 7341 6977
refl 7340
law 7343
subst 7342 69 5614 7222 7344
+ 1 735
= 7338 7346
= 7337 1
* 17 5614
* 1 7349
* 5 6301
= 7351 59
= 6301 1
* 5614 17
spec 7089 17 7090
* 69 17
= 6307 622
refl 7356
law 7358
subst 7357 69 5614 7222 7359
= 1 6307
* 735 1
* 112 70
= 7362 7363
spec 5846 5 5847
spec 7364 17 7365
subst 7361 7356 7349 7366 7359
subst 7353 7356 7354 7360 7367
subst 7353 7354 6949 7355 7368
refl 7350
law 7370
subst 7352 7349 6949 7369 7371
* 6951 5614
spec 7067 5614 7068
* 70 5614
* 148 5593
= 7376 5594
refl 7375
law 7378
subst 7377 70 6951 7075 7379
= 1 7376
spec 7050 5614 7080
subst 7381 7375 7335 7382 7379
subst 7348 7375 7373 7380 7383
subst 7348 7373 7350 7374 7384
subst 7348 7350 6950 7372 7385
refl 7336
law 7387
subst 7347 7335 6950 7386 7388
subst 7339 7340 6966 7345 7389
+ 7321 1
* 112 7391
+ 7337 680
= 7392 7393
spec 5813 7317 5814
spec 7394 5 7395
subst 7334 7336 6966 7390 7396
refl 7331
law 7398
subst 7333 7326 6966 7397 7399
+ 1 7328
= 7329 7401
refl 7327
law 7403
subst 7402 70 6951 7075 7404
subst 7330 7331 6972 7400 7405
spec 5813 1 5814
spec 4966 7318 7407
subst 7325 7327 6972 7406 7408
subst 7325 6972 6953 6989 7409
= 6946 680
= 6945 1
+ 7318 1
+ 7322 5
= 7414 1
+ 7317 13
+ 7321 8
+ 5 7391
= 7417 7418
* 17 1471
+ 7420 8
+ 7420 1
+ 5 7422
= 7421 7423
all 7424
spec 34 7317 1226
spec 7425 1 7426
spec 7419 5 7427
+ 7317 8
+ 7321 18
= 7430 7391
refl 7429
law 7432
subst 7431 8 13 5168 7433
+ 7322 1
+ 7321 25
= 7435 7436
+ 7420 5
+ 7438 1
= 7439 7421
all 7440
spec 23 7317 1226
spec 7441 5 7442
spec 7437 1 7443
subst 7415 7429 7416 7434 7444
subst 7415 7416 7319 7428 7445
= 6945 13
= 6944 1
* 5 6960
* 17 6963
= 7450 1
+ 5 7317
spec 4258 7317 4259
* 5 6951
+ 4950 7454
* 17 1614
+ 4953 7456
= 7457 1
+ 5 7454
+ 17 7456
= 7460 25
= 7456 1
* 64 17
spec 5916 17 5917
* 59 17
* 69 112
= 7466 622
refl 7465
law 7468
subst 7467 59 64 7043 7469
= 1 7466
spec 84 17 7053
subst 7471 7465 7454 7472 7469
subst 7462 7465 7463 7470 7473
subst 7462 7463 7317 7464 7474
refl 7459
law 7476
subst 7461 7454 7317 7475 7477
+ 1 7456
= 7457 7479
refl 7455
law 7481
subst 7480 4950 5 4976 7482
subst 7458 7459 7452 7478 7483
spec 4983 6951 4984
subst 7451 7455 7452 7484 7485
subst 7451 7452 7318 7453 7486
= 6944 70
refl 785
law 7489
subst 7488 784 6960 7192 7490
subst 7448 7449 7318 7487 7491
refl 786
law 7493
subst 7447 785 7318 7492 7494
subst 7412 7413 7319 7446 7495
refl 787
law 7497
subst 7411 786 7319 7496 7498
subst 7316 7320 6953 7410 7499
refl 788
law 7501
subst 7315 787 6953 7500 7502
subst 6948 7297 7234 7314 7503
subst 6948 7234 6954 7296 7504
subst 6948 6954 790 7233 7505
gen 7506
gen 7507
gen 7508
mp 794 6942 7509
intro 7510
* 2207 5
* 2876 1
s 7513
= 7512 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
= 58 301
imp 7522 89
all 7523
spec 3694 193 1226
spec 493 1 1226
mp 493 7525 7526
= 113 127
imp 7528 89
all 7529
imp 7530 89
imp 926 186
imp 3568 7532
spec 6591 17 6592
spec 7533 112 7534
+ 193 5
= 7536 17
spec 803 5 1226
+ 6 17
= 7539 1
+ 51 13
+ 168 5
= 1 7542
= 7542 1
+ 51 17
+ 7545 5
= 7546 1
+ 51 18
= 7548 489
refl 6444
law 7550
subst 7549 8 13 5168 7551
+ 7545 1
+ 51 25
= 7553 7554
spec 6998 5 6999
spec 7555 1 7556
subst 7547 6444 7541 7552 7557
= 7542 13
= 168 1
+ 5 51
spec 4258 51 4259
+ 17 51
= 1 7563
= 7563 1
+ 5 0
s 7566
+ 17 0
s 7568
= 7569 193
add0 5
law 7571
refl 7567
law 7573
subst 7570 7566 5 7572 7574
addS 5 0
law 7576
subst 7565 7567 6 7575 7577
refl 7561
law 7579
subst 7564 7561 6 7578 7580
subst 7560 7561 5118 7562 7581
refl 7
law 7583
subst 7559 6 5118 7582 7584
subst 7544 6996 7541 7558 7585
subst 7543 7 7541 7586 7584
+ 489 5
spec 6998 1 6999
spec 6997 5 7589
= 7539 42
= 6 1
spec 15 1 1226
spec 14 51 7593
= 1 7561
= 7561 1
s 1676
= 7567 193
add0 1
law 7599
refl 7597
law 7601
subst 7598 1676 1 7600 7602
addS 1 0
law 7604
subst 7596 7597 193 7603 7605
refl 1694
law 7607
subst 7595 1694 193 7606 7608
subst 7592 1694 489 7594 7609
refl 7536
law 7611
subst 7591 193 489 7610 7612
subst 7540 7588 7541 7590 7613
subst 7540 7541 7 7587 7614
subst 7540 7 17 1226 7615
mp 7537 7538 7616
intro 7617
mp 805 7535 7618
mp 7531 7619 1226
mp 4280 7527 7620
* 3848 5
s 6865
= 7622 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
* 2207 1
* 2206 2206
* 2206 7632
s 7633
= 7631 7634
imp 7635 89
all 7636
= 489 2206
imp 7638 89
all 7639
imp 7640 89
spec 733 762 1226
= 489 307
imp 7643 89
all 7644
imp 7645 89
imp 671 7646
imp 4463 7647
spec 678 168 1226
spec 7648 301 7649
mp 4459 7650 4494
mp 3741 7651 1226
mp 7641 7642 7652
* 302 575
s 7654
* 7655 5
s 6850
= 7656 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
* 299 17
* 299 3847
* 7665 7666
+ 7667 5
* 3848 7668
= 7669 7623
imp 7670 89
all 7671
imp 7672 89
* 239 5
* 239 2206
* 7674 7675
+ 7676 1
spec 7662 7677 1226
* 2207 7677
* 2876 7676
s 7680
= 7679 7681
spec 7671 7676 1226
= 7669 1
* 2207 7676
+ 7685 7631
* 3848 7667
+ 7687 7622
= 7688 1
+ 7685 7634
* 3847 3847
* 3847 7691
s 7692
+ 7687 7693
= 7694 1
* 879 7676
s 7696
+ 7685 7697
* 2789 7667
s 7699
+ 7687 7700
= 7701 1
+ 2207 879
* 7703 7676
s 7704
+ 3848 2789
* 7706 7667
s 7707
* 1 7667
s 7709
= 7708 7710
= 1 2905
= 2905 1
+ 239 168
* 7714 437
s 7715
+ 299 239
* 7717 523
s 7718
= 7719 1
+ 2206 879
s 7721
= 1 7706
+ 3848 1
+ 3847 1
s 7725
= 7724 7726
spec 11 2206 1226
spec 7727 879 7728
refl 7703
law 7730
subst 7723 7703 7722 7729 7731
= 7719 193
* 7717 1
+ 310 326
= 7734 7735
+ 302 5
* 7737 1
* 302 1
+ 7739 59
= 7738 7740
all 7741
spec 80 239 1226
spec 7742 168 7743
spec 7736 437 7744
refl 7716
law 7746
subst 7733 7715 7721 7745 7747
subst 7720 7722 7703 7732 7748
* 1 523
s 7750
= 2905 7751
+ 239 17
s 7753
= 1 7717
addS 239 17
law 7756
refl 7714
law 7758
subst 7755 7714 7754 7757 7759
= 302 193
+ 299 112
= 1 7762
refl 7753
law 7764
subst 7763 7753 127 1226 7765
refl 299
law 7767
subst 7761 127 7753 7766 7768
subst 5130 7754 7714 7760 7769
refl 2876
law 7771
subst 7752 299 7714 7770 7772
subst 7713 7716 7703 7749 7773
subst 7712 2876 7703 7774 7772
refl 7705
law 7776
subst 7711 7703 2876 7775 7777
+ 7685 7696
s 7779
+ 7687 7699
s 7781
= 7782 193
= 1 7707
* 7706 1
* 3848 1
* 2789 1
+ 7786 7787
= 7785 7788
+ 7655 5
* 7790 1
* 7655 1
+ 7792 59
= 7791 7793
all 7794
spec 80 2207 1226
spec 7795 879 7796
spec 7789 7676 7797
refl 7704
law 7799
subst 7784 7704 7779 7798 7800
refl 7780
law 7802
subst 7783 7779 7704 7801 7803
addS 7685 7696
law 7805
subst 7702 7780 7705 7804 7806
subst 7702 7705 7681 7778 7807
+ 7687 193
= 7694 7809
= 1 7699
= 7699 1
* 168 7674
* 437 7675
* 7813 7814
* 523 7666
* 1 7816
= 7817 7692
* 239 7665
= 1 7819
= 7819 1
* 168 5
* 239 7822
* 239 17
* 299 7824
= 7825 310
refl 7823
law 7827
subst 7826 7822 437 1226 7828
+ 7321 1614
+ 5614 7830
+ 5 7831
= 1 7825
= 7825 1
+ 5 5614
* 5754 7835
* 5099 5597
= 7837 1
+ 7835 7830
+ 5597 1
+ 17 7015
= 7840 7841
spec 4855 5614 4856
spec 7842 7830 7843
* 51 7835
* 112 7835
+ 7845 7846
* 51 5597
* 127 5597
+ 7848 7849
= 7850 1
+ 7835 7846
+ 5597 7849
= 7853 7840
= 7849 1
+ 1614 7321
+ 1 1906
= 6983 7857
spec 15 1614 1226
spec 7858 7321 7859
* 112 5614
+ 148 7861
* 127 5593
+ 146 7863
= 7864 1
+ 1614 7861
+ 1906 7863
= 7867 6983
= 7863 1
* 5 735
* 17 5587
= 7871 70
refl 7870
law 7873
subst 7872 735 5593 6008 7874
* 1614 17
* 1906 1
* 17 5464
= 7877 7878
spec 7051 112 7052
spec 7879 17 7880
* 148 17
* 146 112
= 7883 622
refl 7882
law 7885
subst 7884 148 1614 6342 7886
= 1 7883
* 146 1
* 127 70
= 7889 7890
spec 6317 5 6318
spec 7891 17 7892
subst 7888 7882 7861 7893 7886
subst 7869 7882 7876 7887 7894
subst 7869 7876 7870 7881 7895
subst 7869 7870 7321 7875 7896
refl 7866
law 7898
subst 7868 7861 7321 7897 7899
+ 1 7863
= 7864 7901
refl 7862
law 7903
subst 7902 148 1614 6342 7904
subst 7865 7866 7856 7900 7905
* 127 25
+ 146 5464
= 7907 7908
* 301 8
+ 5466 5115
= 7910 7911
all 7912
spec 74 112 1226
spec 7913 5 7914
spec 7909 5614 7915
subst 7855 7862 7856 7906 7916
subst 7855 7856 7830 7860 7917
refl 7852
law 7919
subst 7854 7846 7830 7918 7920
+ 1 7849
= 7850 7922
= 7848 1
* 51 5614
+ 418 7925
+ 2100 6388
= 7927 1
+ 5 7925
+ 17 6388
= 7930 25
spec 56 5614 1226
refl 7929
law 7933
subst 7931 7925 5614 7932 7934
+ 1 6388
= 7927 7936
refl 7926
law 7938
subst 7937 418 5 6402 7939
subst 7928 7929 7835 7935 7940
spec 6409 5614 6415
subst 7924 7926 7835 7941 7942
refl 7847
law 7944
subst 7923 7845 7835 7943 7945
subst 7851 7852 7839 7921 7946
spec 6510 7835 6511
subst 7838 7847 7839 7947 7948
subst 7838 7839 7832 7844 7949
* 5754 7822
* 5099 7824
= 7952 6508
= 7824 1
* 7545 5
* 5754 17
= 7956 1
+ 418 69
+ 2100 735
= 7959 1
+ 5 69
+ 17 735
= 7962 25
refl 7961
law 7964
subst 7963 69 5614 7222 7965
= 7959 7346
refl 7958
law 7968
subst 7967 418 5 6402 7969
subst 7960 7961 7835 7966 7970
= 6489 6492
spec 5122 17 5123
spec 7972 5 7973
subst 7957 7958 7835 7971 7974
= 7824 6951
= 239 1
spec 3371 51 3372
= 1 5962
= 5962 1
= 5967 193
add0 17
law 7982
refl 7569
law 7984
subst 7981 7568 17 7983 7985
addS 17 0
law 7987
subst 7980 7569 168 7986 7988
refl 7563
law 7990
subst 7979 7563 168 7989 7991
subst 7977 7563 7545 7978 7992
refl 7822
law 7994
subst 7976 168 7545 7993 7995
subst 7954 7955 7835 7975 7996
refl 7951
law 7998
subst 7953 7822 7835 7997 7999
* 1 7824
= 7825 8001
subst 8002 239 5754 5980 7828
subst 7834 7951 7836 8000 8003
subst 7834 7836 7832 7950 8004
subst 7833 7823 7832 8005 7828
+ 5 1614
* 7545 8007
+ 17 1906
* 5754 8009
= 8010 1
+ 5614 7321
+ 8007 8012
+ 5593 7420
+ 8009 8014
= 8015 1
+ 1614 8012
+ 5 8017
+ 1906 8014
+ 17 8019
= 8020 25
= 8019 1
+ 5614 7856
+ 1906 7420
+ 5593 8024
= 8025 7015
refl 8023
law 8027
subst 8026 7856 7830 7860 8028
+ 1906 7015
+ 5593 6983
= 8030 8031
+ 1062 8
+ 1062 1
+ 5 8034
= 8033 8035
all 8036
spec 34 1614 1226
spec 8037 5614 8038
spec 8032 7321 8039
subst 8022 8023 7831 8029 8040
refl 8018
law 8042
subst 8021 8017 7831 8041 8043
+ 8009 1
+ 17 6983
= 8045 8046
spec 4855 1614 4856
spec 8047 8012 8048
subst 8016 8018 7832 8044 8049
* 51 8007
* 17 8007
+ 8051 8052
* 51 8009
* 112 8009
+ 8054 8055
= 8056 1
+ 8007 8052
+ 8009 8055
= 8059 8045
= 8055 1
+ 69 7456
* 112 1906
+ 735 8063
= 8064 1
+ 5614 7456
+ 5593 8063
= 8067 7015
= 8063 1
* 5614 112
spec 7089 112 7090
* 735 127
= 8072 5456
refl 7466
law 8074
subst 8073 69 5614 7222 8075
= 1 8072
spec 7364 112 7365
subst 8077 7466 7456 8078 8075
subst 8069 7466 8070 8076 8079
subst 8069 8070 7321 8071 8080
refl 8066
law 8082
subst 8068 7456 7321 8081 8083
+ 1 8063
= 8064 8085
refl 8062
law 8087
subst 8086 69 5614 7222 8088
subst 8065 8066 8012 8084 8089
* 112 25
+ 735 680
= 8091 8092
spec 5813 5 5814
spec 8093 1614 8094
subst 8061 8062 8012 8090 8095
refl 8058
law 8097
subst 8060 8052 8012 8096 8098
+ 1 8055
= 8056 8100
= 8054 1
+ 418 7125
* 51 1906
+ 2100 8104
= 8105 1
+ 5 7125
+ 17 8104
= 8108 25
spec 56 1614 1226
refl 8107
law 8111
subst 8109 7125 1614 8110 8112
+ 1 8104
= 8105 8114
refl 8103
law 8116
subst 8115 418 5 6402 8117
subst 8106 8107 8007 8113 8118
spec 6409 1614 6415
subst 8102 8103 8007 8119 8120
refl 8053
law 8122
subst 8101 8051 8007 8121 8123
subst 8057 8058 8013 8099 8124
spec 7972 8007 7973
subst 8011 8053 8013 8125 8126
subst 8011 8013 7832 8050 8127
* 7545 7674
* 5754 7665
= 8130 6489
= 7665 1
* 5754 5
* 5099 17
= 8134 1
+ 418 148
+ 2100 146
= 8137 1
+ 5 148
+ 17 146
= 8140 25
refl 8139
law 8142
subst 8141 148 1614 6342 8143
+ 1 146
= 8137 8145
refl 8136
law 8147
subst 8146 418 5 6402 8148
subst 8138 8139 8007 8144 8149
spec 6510 5 6511
subst 8135 8136 8007 8150 8151
= 7665 6951
refl 7674
law 8154
subst 8153 239 5754 5980 8155
subst 8132 8133 8007 8152 8156
refl 8129
law 8158
subst 8131 7674 8007 8157 8159
* 1 7665
= 7819 8161
refl 7813
law 8163
subst 8162 168 7545 7993 8164
subst 7821 8129 8008 8160 8165
subst 7821 8008 7832 8128 8166
subst 7821 7832 7823 8006 8167
subst 7821 7823 2206 7829 8168
subst 7820 7813 2206 8169 8164
* 3847 1
= 8171 7692
= 1 7816
= 7816 1
* 437 239
* 8175 2206
* 523 299
* 8177 3847
* 1 3847
= 8178 8179
* 523 1
= 8181 7750
spec 66 437 1226
spec 8182 239 8183
refl 8176
law 8185
subst 8180 8175 2206 8184 8186
= 1 8178
* 8177 1
* 523 310
= 8189 8190
* 575 5
* 8192 1
* 575 59
= 8193 8194
all 8195
spec 86 437 1226
spec 8196 239 8197
spec 8191 2206 8198
subst 8188 8176 7814 8199 8186
subst 8174 8176 7632 8187 8200
refl 7814
law 8202
subst 8173 7814 7632 8201 8203
refl 7633
law 8205
subst 8172 7632 7814 8204 8206
subst 7818 2206 7813 8170 8207
* 7665 1
* 2789 8209
* 7819 8181
= 8210 8211
* 2835 59
* 575 1
* 307 8214
= 8213 8215
all 8216
* 302 17
* 8218 59
* 595 70
= 8219 8220
all 8221
all 8222
spec 741 168 1226
spec 8223 437 8224
spec 8217 7674 8225
spec 8212 7675 8226
subst 7812 7815 7633 8208 8227
refl 7696
law 8229
subst 7811 7696 7633 8228 8230
refl 7690
law 8232
subst 7810 7633 7696 8231 8233
subst 7695 7698 7681 7808 8234
+ 7687 1
= 7688 8236
refl 7686
law 8238
subst 8237 7631 7634 1226 8239
subst 7689 7690 7681 8235 8240
+ 7667 1
* 3848 8242
+ 7687 7786
= 8243 8244
* 7655 8
+ 7656 7792
= 8246 8247
all 8248
spec 74 2207 1226
spec 8249 7676 8250
spec 8245 1 8251
subst 7684 7686 7681 8241 8252
mp 7682 7683 8253
intro 8254
mp 7673 7678 8255
intro 8256
mp 7664 1226 8257
intro 8258
gen 8259
mp 7637 7653 8260
intro 8261
dne 8262
mp 7630 1226 8263
intro 8264
gen 8265
mp 7524 7621 8266
intro 8267
dne 8268
mp 7521 1226 8269
intro 8270
gen 8271
mp 218 1226 8272
intro 8273
dne 8274
intro 8275
intro 8276
intro 8277
intro 8278
gen 8279
gen 8280
gen 8281
gen 8282
mp 783 7511 8283
intro 8284
* 5587 69
= 8286 1
* 112 83
* 112 69
* 127 8289
= 8290 1
* 112 5915
* 146 148
= 1 8293
spec 7891 70 7892
refl 737
law 8296
subst 8294 737 8292 8295 8297
= 8290 5464
= 8289 1
* 17 148
= 1 8301
= 8301 1
= 8301 70
refl 5915
law 8305
subst 8304 70 6951 7075 8306
subst 8303 7454 7317 7475 8307
subst 8302 5915 7317 8308 8306
* 17 64
= 7861 1
* 1 69
= 7870 59
refl 8312
law 8314
subst 8313 69 5614 7222 8315
* 6951 5
spec 7067 5 7068
* 70 5
= 7882 6951
refl 8319
law 8321
subst 8320 70 6951 7075 8322
= 1 7882
spec 7050 5 7080
subst 8324 8319 8310 8325 8322
subst 8311 8319 8317 8323 8326
subst 8311 8317 8312 8318 8327
subst 8311 8312 7317 8316 8328
= 8289 680
refl 83
law 8331
subst 8330 59 64 7043 8332
subst 8300 8310 7317 8329 8333
subst 8300 7317 5915 8309 8334
refl 8288
law 8336
subst 8299 83 5915 8335 8337
subst 8291 8292 737 8298 8338
spec 6316 59 6319
subst 8287 8288 737 8339 8340
gen 8341
gen 8342
gen 8343
gen 8344
mp 742 8285 8345
intro 8346
spec 725 1 1226
mp 671 8348 1226
* 168 1
* 17 227
s 8351
= 8350 8352
imp 8353 89
all 8354
imp 8355 89
s 59
* 6 8357
= 8358 728
spec 8354 8357 1226
s 64
* 193 8361
* 1 1
* 1 8363
s 8364
= 8362 8365
subst 2476 5 193 1226 2478
* 6 5
s 8368
* 2460 8369
= 8370 1
+ 8363 8364
+ 8363 8372
+ 8363 8373
+ 1 8374
+ 1 8375
+ 1 8376
+ 51 8377
+ 51 8378
* 193 193
* 193 8380
s 8381
* 6 241
s 8383
= 1 8384
= 8384 1
+ 8378 51
+ 233 727
+ 233 8388
+ 233 8389
+ 5 8390
+ 5 8391
+ 5 8392
+ 51 8393
+ 8394 51
= 8395 1
+ 8377 51
+ 51 8397
+ 8393 51
+ 51 8399
= 8400 489
= 8399 1
+ 51 8376
+ 1 8403
spec 6445 8376 6447
+ 8376 51
+ 1 8406
+ 8392 51
+ 5 8408
= 8409 8
= 8408 1
+ 51 8375
+ 1 8412
spec 6445 8375 6447
+ 8375 51
+ 1 8415
+ 8391 51
+ 5 8417
= 8418 8
= 8417 1
+ 51 8374
+ 1 8421
spec 6445 8374 6447
+ 8374 51
+ 1 8424
+ 8390 51
+ 5 8426
= 8427 8
= 8426 1
+ 51 8373
+ 8363 8430
+ 233 489
+ 51 234
= 8432 8433
+ 227 8
+ 5 228
= 8435 8436
all 8437
spec 34 8363 1226
spec 8438 51 8439
spec 8434 8373 8440
+ 8373 51
+ 8363 8442
+ 8389 51
+ 233 8444
= 8445 234
= 8444 1
+ 51 8372
+ 8363 8448
spec 8434 8372 8440
+ 8372 51
+ 8363 8451
+ 8388 51
+ 233 8453
= 8454 234
= 8453 1
+ 51 8364
+ 8363 8457
spec 8434 8364 8440
+ 8364 51
+ 8363 8460
+ 727 51
+ 233 8462
= 8463 234
+ 727 1
+ 1 727
= 8465 8466
spec 15 8364 1226
spec 8467 51 8468
refl 8461
law 8470
subst 8464 8460 8457 8469 8471
+ 8388 1
+ 233 8465
= 8473 8474
+ 227 5
+ 8476 1
= 8477 8435
all 8478
spec 23 8363 1226
spec 8479 8364 8480
spec 8475 51 8481
subst 8456 8461 8458 8472 8482
subst 8456 8458 8448 8459 8483
refl 8452
law 8485
subst 8455 8451 8448 8484 8486
+ 8389 1
+ 233 8473
= 8488 8489
spec 8479 8372 8480
spec 8490 51 8491
subst 8447 8452 8449 8487 8492
subst 8447 8449 8430 8450 8493
refl 8443
law 8495
subst 8446 8442 8430 8494 8496
+ 8390 1
+ 233 8488
= 8498 8499
spec 8479 8373 8480
spec 8500 51 8501
subst 8429 8443 8431 8497 8502
subst 8429 8431 8421 8441 8503
refl 8425
law 8505
subst 8428 8424 8421 8504 8506
+ 8391 1
+ 5 8498
= 8508 8509
spec 22 8374 4898
spec 8510 51 8511
subst 8420 8425 8422 8507 8512
subst 8420 8422 8412 8423 8513
refl 8416
law 8515
subst 8419 8415 8412 8514 8516
+ 8392 1
+ 5 8508
= 8518 8519
spec 22 8375 4898
spec 8520 51 8521
subst 8411 8416 8413 8517 8522
subst 8411 8413 8403 8414 8523
refl 8407
law 8525
subst 8410 8406 8403 8524 8526
+ 8393 1
+ 5 8518
= 8528 8529
spec 22 8376 4898
spec 8530 51 8531
subst 8402 8407 8404 8527 8532
subst 8402 8404 8378 8405 8533
refl 8398
law 8535
subst 8401 8397 8378 8534 8536
+ 8394 1
+ 51 8528
= 8538 8539
spec 6998 8377 6999
spec 8540 51 8541
subst 8396 8398 8379 8537 8542
s 8378
= 1 8395
+ 8378 0
s 8546
+ 8394 0
s 8548
= 8549 193
add0 8378
law 8551
refl 8547
law 8553
subst 8550 8546 8378 8552 8554
addS 8378 0
law 8556
subst 8396 8547 8544 8555 8557
refl 8387
law 8559
subst 8545 8387 8544 8558 8560
= 8384 193
= 8383 1
+ 1 8363
+ 1 8564
+ 51 8565
* 489 8566
+ 5 233
+ 5 8568
+ 51 8569
* 5118 8570
= 8571 1
+ 1 8373
+ 8566 8573
+ 5 8389
+ 8570 8575
= 8576 1
+ 8565 8573
+ 51 8578
+ 8569 8575
+ 51 8580
= 8581 489
= 8580 1
+ 8564 8573
+ 1 8584
+ 8568 8575
+ 5 8586
= 8587 8
= 8586 1
+ 8363 8573
+ 1 8590
+ 233 8575
+ 5 8592
= 8593 8
+ 233 8
+ 5 234
= 8595 8596
spec 8438 1 8439
spec 8597 8373 8598
refl 8591
law 8600
subst 8594 8590 8375 8599 8601
+ 8568 1
= 8603 8596
spec 22 8363 4898
spec 8604 8573 8605
subst 8589 8591 8376 8602 8606
refl 8585
law 8608
subst 8588 8584 8376 8607 8609
+ 8569 1
+ 5 8603
= 8611 8612
spec 22 8564 4898
spec 8613 8573 8614
subst 8583 8585 8377 8610 8615
refl 8579
law 8617
subst 8582 8578 8377 8616 8618
+ 8570 1
+ 51 8611
= 8620 8621
spec 6998 8565 6999
spec 8622 8573 8623
subst 8577 8579 8378 8619 8624
* 51 8566
* 1 8566
+ 8626 8627
* 51 8570
* 5 8570
+ 8629 8630
= 8631 1
+ 8566 8627
+ 8570 8630
= 8634 8620
= 8630 1
* 1 8565
+ 52 8637
* 5 8569
+ 4950 8639
= 8640 1
+ 1 8637
+ 5 8639
= 8643 8
= 8639 1
* 1 8564
+ 8363 8646
* 5 8568
+ 233 8648
= 8649 234
* 5 8
+ 233 59
= 8651 8652
spec 73 1 5004
spec 8653 8363 8654
refl 8647
law 8656
subst 8650 8646 8372 8655 8657
spec 8653 8564 8654
subst 8645 8647 8373 8658 8659
refl 8642
law 8661
subst 8644 8637 8373 8660 8662
+ 1 8639
= 8640 8664
refl 8638
law 8666
subst 8665 52 1 5012 8667
subst 8641 8642 8573 8663 8668
spec 5019 8565 5020
subst 8636 8638 8573 8669 8670
refl 8633
law 8672
subst 8635 8627 8573 8671 8673
+ 1 8630
= 8631 8675
= 8629 1
* 51 8565
+ 1584 8678
* 51 8569
+ 1584 8680
= 8681 1
+ 51 8678
+ 51 8680
= 8684 489
= 8680 1
* 51 8564
+ 55 8687
* 51 8568
+ 418 8689
= 8690 1
+ 1 8687
+ 5 8689
= 8693 8
= 8689 1
* 51 8363
+ 55 8696
* 51 233
+ 418 8698
= 8699 1
+ 1 8696
+ 5 8698
= 8702 8
spec 56 8363 1226
refl 8701
law 8705
subst 8703 8696 8363 8704 8706
+ 1 8698
= 8699 8708
refl 8697
law 8710
subst 8709 55 1 1507 8711
subst 8700 8701 8564 8707 8712
spec 6413 1 6414
spec 6412 8363 8714
subst 8695 8697 8564 8713 8715
refl 8692
law 8717
subst 8694 8687 8564 8716 8718
+ 1 8689
= 8690 8720
refl 8688
law 8722
subst 8721 55 1 1507 8723
subst 8691 8692 8565 8719 8724
spec 6412 8564 8714
subst 8686 8688 8565 8725 8726
refl 8683
law 8728
subst 8685 8678 8565 8727 8729
+ 1 8680
= 8681 8731
refl 8679
law 8733
subst 8732 1584 51 1667 8734
subst 8682 8683 8566 8730 8735
spec 7143 8565 7144
subst 8677 8679 8566 8736 8737
refl 8628
law 8739
subst 8676 8626 8566 8738 8740
subst 8632 8633 8574 8674 8741
spec 5122 1 5123
spec 5121 8566 8743
subst 8572 8628 8574 8742 8744
subst 8572 8574 8378 8625 8745
* 489 8380
* 5118 241
= 8748 5119
= 241 1
* 489 489
* 5118 5118
= 8752 1
+ 489 8564
spec 6997 8564 7589
* 1 489
+ 7141 8756
* 51 5118
* 5 5118
+ 8758 8759
= 8760 1
+ 489 8756
+ 5118 8759
= 8763 6996
= 8759 1
+ 52 8363
+ 4950 233
+ 1 233
= 8767 8768
refl 8766
law 8770
subst 8769 52 1 5012 8771
spec 5019 1 5020
subst 8765 8766 8564 8772 8773
refl 8762
law 8775
subst 8764 8756 8564 8774 8776
+ 1 8759
= 8760 8778
= 8758 1
+ 1584 418
= 8781 1
+ 51 55
+ 51 418
= 8784 489
refl 8783
law 8786
subst 8785 55 1 1507 8787
+ 1 418
= 8781 8789
refl 7142
law 8791
subst 8790 1584 51 1667 8792
subst 8782 8783 489 8788 8793
spec 7143 1 7144
subst 8780 7142 489 8794 8795
refl 8757
law 8797
subst 8779 7141 489 8796 8798
subst 8761 8762 8754 8777 8799
spec 5121 489 8743
subst 8753 8757 8754 8800 8801
subst 8753 8754 8566 8755 8802
* 489 193
* 5118 6
= 8805 5119
refl 8804
law 8807
subst 8806 193 489 7610 8808
* 1 6
= 241 8810
refl 8380
law 8812
subst 8811 193 489 7610 8813
subst 8750 8804 8751 8809 8814
subst 8750 8751 8566 8803 8815
refl 8747
law 8817
subst 8749 8380 8566 8816 8818
* 1 241
= 8383 8820
refl 8381
law 8822
subst 8821 193 489 7610 8823
subst 8563 8747 8567 8819 8824
subst 8563 8567 8378 8746 8825
refl 8382
law 8827
subst 8562 8381 8378 8826 8828
subst 8386 8544 8387 8561 8829
subst 8386 8387 8379 8543 8830
subst 8385 8382 8379 8831 8828
+ 51 489
+ 51 8564
* 8833 8834
+ 51 5118
+ 51 8568
* 8836 8837
= 8838 1
+ 1 8573
+ 51 8840
+ 8834 8841
+ 5 8575
+ 51 8843
+ 8837 8844
= 8845 1
+ 8564 8841
+ 51 8847
+ 8568 8844
+ 51 8849
= 8850 489
= 8849 1
+ 8363 8841
+ 1 8853
+ 233 8844
+ 5 8855
= 8856 8
= 8855 1
+ 8363 8840
+ 51 8859
+ 233 8843
+ 51 8861
= 8862 489
= 8861 1
spec 8597 8573 8598
subst 8864 8591 8376 8602 8865
refl 8860
law 8867
subst 8863 8859 8376 8866 8868
spec 8434 8840 8440
subst 8858 8860 8403 8869 8870
refl 8854
law 8872
subst 8857 8853 8403 8871 8873
spec 8604 8841 8605
subst 8852 8854 8404 8874 8875
subst 8852 8404 8378 8405 8876
refl 8848
law 8878
subst 8851 8847 8378 8877 8879
+ 8837 1
+ 51 8603
= 8881 8882
spec 6998 8564 6999
spec 8883 8841 8884
subst 8846 8848 8379 8880 8885
* 51 8834
* 489 8834
+ 8887 8888
* 51 8837
* 5118 8837
+ 8890 8891
= 8892 1
+ 8834 8888
+ 8837 8891
= 8895 8881
= 8891 1
+ 1 8372
+ 8834 8898
+ 5 8388
+ 8837 8900
= 8901 1
+ 8564 8898
+ 51 8903
+ 8568 8900
+ 51 8905
= 8906 489
= 8905 1
+ 8363 8898
+ 1 8909
+ 233 8900
+ 5 8911
= 8912 8
spec 8597 8372 8598
refl 8910
law 8915
subst 8913 8909 8573 8914 8916
spec 8604 8898 8605
subst 8908 8910 8840 8917 8918
refl 8904
law 8920
subst 8907 8903 8840 8919 8921
spec 8883 8898 8884
subst 8902 8904 8841 8922 8923
* 1 8834
+ 8887 8925
* 5 8837
+ 8890 8927
= 8928 1
+ 8834 8925
+ 8837 8927
= 8931 8881
= 8927 1
+ 52 8646
+ 4950 8648
= 8935 1
+ 1 8646
+ 5 8648
= 8938 8
refl 8937
law 8940
subst 8939 8646 8372 8655 8941
+ 1 8648
= 8935 8943
refl 8934
law 8945
subst 8944 52 1 5012 8946
subst 8936 8937 8898 8942 8947
spec 5019 8564 5020
subst 8933 8934 8898 8948 8949
refl 8930
law 8951
subst 8932 8925 8898 8950 8952
+ 1 8927
= 8928 8954
= 8890 1
+ 1584 8687
+ 1584 8689
= 8958 1
+ 51 8687
+ 51 8689
= 8961 489
refl 8960
law 8963
subst 8962 8687 8564 8716 8964
= 8958 8720
refl 8957
law 8967
subst 8966 1584 51 1667 8968
subst 8959 8960 8834 8965 8969
spec 7143 8564 7144
subst 8956 8957 8834 8970 8971
refl 8926
law 8973
subst 8955 8887 8834 8972 8974
subst 8929 8930 8899 8953 8975
spec 5121 8834 8743
subst 8897 8926 8899 8976 8977
subst 8897 8899 8841 8924 8978
refl 8894
law 8980
subst 8896 8888 8841 8979 8981
+ 1 8891
= 8892 8983
refl 8889
law 8985
subst 8984 8887 8834 8972 8986
subst 8893 8894 8842 8982 8987
* 8836 1
+ 55 5119
= 8989 8990
spec 5122 489 5123
spec 8991 8834 8992
subst 8839 8889 8842 8988 8993
subst 8839 8842 8379 8886 8994
* 193 1
s 8996
* 8833 8997
* 8836 8369
= 8999 8989
= 8369 1
+ 8564 51
+ 8568 51
= 9003 1
+ 51 8363
+ 1 9005
spec 6445 8363 6447
+ 8363 51
+ 1 9008
+ 233 51
+ 5 9010
= 9011 8
= 234 8768
spec 15 8363 1226
spec 9013 51 9014
refl 9009
law 9016
subst 9012 9008 9005 9015 9017
spec 8604 51 8605
subst 9004 9009 9006 9018 9019
subst 9004 9006 8834 9007 9020
s 8564
= 1 9003
+ 8564 0
s 9024
+ 8568 0
s 9026
= 9027 193
add0 8564
law 9029
refl 9025
law 9031
subst 9028 9024 8564 9030 9032
addS 8564 0
law 9034
subst 9004 9025 9022 9033 9035
refl 9002
law 9037
subst 9023 9002 9022 9036 9038
= 8369 193
= 8368 1
* 489 1
* 5118 5
= 9043 1
+ 55 8363
+ 418 233
= 9046 8768
refl 9045
law 9048
subst 9047 55 1 1507 9049
spec 5121 1 8743
subst 9044 9045 8564 9050 9051
= 8368 64
refl 8996
law 9054
subst 9053 193 489 7610 9055
subst 9041 9042 8564 9052 9056
refl 8997
law 9058
subst 9040 8996 8564 9057 9059
subst 9001 9022 9002 9039 9060
subst 9001 9002 8834 9021 9061
refl 8998
law 9063
subst 9000 8997 8834 9062 9064
* 1 8369
= 8370 9066
s 193
= 2460 1
+ 489 51
+ 5118 51
= 9071 1
+ 51 1694
+ 51 7561
= 9074 489
refl 9073
law 9076
subst 9075 1694 489 7594 9077
spec 6997 51 7589
subst 9072 9073 8833 9078 9079
s 489
= 1 9071
+ 489 0
s 9083
+ 5118 0
s 9085
= 9086 193
add0 489
law 9088
refl 9084
law 9090
subst 9087 9083 489 9089 9091
addS 489 0
law 9093
subst 9072 9084 9081 9092 9094
refl 9070
law 9096
subst 9082 9070 9081 9095 9097
= 2460 193
refl 9068
law 9100
subst 9099 193 489 7610 9101
subst 9069 9081 9070 9098 9102
subst 9069 9070 8833 9080 9103
* 9068 8997
refl 9105
law 9106
subst 9067 9068 8833 9104 9107
subst 8371 8998 8835 9065 9108
subst 8371 8835 8379 8995 9109
subst 8371 8379 8382 8832 9110
subst 8366 193 5 8367 9111
mp 8359 8360 9112
intro 9113
mp 8356 1226 9114
intro 9115
gen 9116
mp 196 8349 9117
intro 9118
dne 9119
intro 9120
gen 9121
mp 734 8347 9122
intro 9123
spec 198 1 1226
= 0 1
imp 9126 89
imp 671 9127
spec 189 0 1226
spec 9128 1 9129
mp 671 9130 1226
subst 295 1 0 1226 6846
mp 9126 9131 9132
intro 9133
mp 192 9125 9134
intro 9135
gen 9136
mp 726 9124 9137
intro 9138
= 8 239
imp 9140 89
all 9141
imp 9142 89
imp 9143 710
imp 671 9144
all 9145
imp 9146 714
imp 9147 89
imp 9148 89
imp 671 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 722 9154
all 9155
= 8 0
imp 9157 89
all 9158
imp 9159 89
imp 9160 710
imp 671 9161
all 9162
imp 9163 200
imp 9164 89
imp 9165 89
imp 671 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
ind 722
= 59 168
imp 9173 89
all 9174
imp 9175 89
imp 9160 9176
imp 671 9177
all 9178
imp 102 89
imp 9179 9180
imp 9181 89
imp 9182 89
imp 493 9183
imp 9184 89
spec 9169 193 1226
mp 493 1226 7526
= 489 0
imp 9188 89
all 9189
imp 9190 89
spec 181 0 1226
imp 108 671
imp 667 9193
all 9194
spec 125 51 1226
spec 9195 1 9196
spec 9194 0 9197
mp 671 9198 1226
mp 9160 9199 1226
mp 9191 9192 9200
intro 9201
dne 9202
intro 9203
intro 9204
gen 9205
mp 9179 1226 9206
mp 102 9207 4224
intro 9208
mp 9182 9187 9209
intro 9210
mp 9185 9186 9211
intro 9212
mp 9171 9172 9213
= 8 299
imp 9215 89
all 9216
imp 9217 89
imp 9218 710
imp 671 9219
all 9220
imp 926 89
imp 9221 9222
imp 9223 89
imp 9224 89
imp 671 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
* 5 168
= 489 9231
imp 9232 89
all 9233
imp 9234 89
* 17 239
= 59 9236
imp 9237 89
all 9238
imp 9239 89
imp 9143 9240
imp 671 9241
all 9242
= 113 9231
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9243 9248
imp 9249 89
imp 9250 89
imp 9235 9251
imp 9252 89
spec 9228 8810 1226
= 489 168
imp 9255 89
all 9256
imp 9257 89
spec 678 1 1226
spec 677 6 9259
mp 671 9260 1226
spec 493 5 1226
mp 9258 9261 9262
mp 9235 1226 9263
= 1 168
imp 9265 89
= 70 112
imp 9267 89
all 9268
imp 9269 89
= 70 148
imp 9271 89
all 9272
imp 9273 89
imp 9270 9274
spec 691 1 1226
spec 690 5 9276
spec 9275 168 9277
imp 750 798
imp 671 9279
spec 9280 1 1226
mp 671 9281 1226
spec 693 17 6829
spec 209 168 6827
mp 9143 9284 1226
mp 9266 9285 1226
mp 338 9283 9286
mp 706 9282 9287
mp 710 9278 9288
mp 9240 1226 9289
intro 9290
= 64 9231
spec 9238 5 1226
= 6951 9236
subst 295 1 168 1226 6846
* 1 239
= 326 9296
spec 66 168 1226
spec 9297 5 9298
subst 9294 168 1 9295 9299
mp 9292 9293 9300
intro 9301
mp 9240 1226 9302
intro 9303
mp 9266 9291 9304
intro 9305
dne 9306
intro 9307
intro 9308
gen 9309
mp 9243 1226 9310
= 8 9231
imp 9312 89
all 9313
imp 9314 89
spec 3363 1 3364
spec 4404 8810 9316
mp 121 9317 1226
spec 701 1 1226
spec 700 6 9319
mp 9258 9320 9262
mp 9315 9318 9321
mp 9247 9311 9322
intro 9323
mp 9250 9264 9324
intro 9325
mp 9253 9254 9326
intro 9327
intro 9328
mp 121 1226 1226
intro 9330
intro 9331
mp 715 1226 9332
intro 9333
dne 9334
mp 121 9329 9335
intro 9336
mp 713 1226 1226
intro 9338
intro 9339
mp 715 1226 9340
intro 9341
dne 9342
mp 713 9337 9343
intro 9344
mp 716 1226 1226
intro 9346
intro 9347
mp 718 1226 9348
intro 9349
dne 9350
mp 716 9345 9351
intro 9352
mp 718 1226 3546
intro 9354
dne 9355
mp 671 9353 9356
intro 9357
mp 719 9358 1226
mp 9230 1226 9359
intro 9360
gen 9361
mp 721 1226 9362
intro 9363
dne 9364
intro 9365
gen 9366
mp 9156 9214 9367
gen 9368
mp 724 9139 9369
intro 9370
+ 4953 1
= 9372 69
imp 9373 89
all 9374
imp 9375 89
= 25 4953
imp 9377 89
all 9378
imp 9379 89
= 113 5799
imp 9381 89
all 9382
imp 9383 89
+ 5799 1
= 9385 5
imp 9386 89
all 9387
imp 9388 89
imp 9389 121
imp 9384 9390
spec 4405 4950 4406
spec 9391 59 9392
= 5 4950
imp 1346 121
spec 110 5 1226
spec 9395 4950 9396
= 1 4953
refl 4950
law 9399
subst 9398 4950 5 4976 9400
mp 9394 9397 9401
mp 9380 9393 9402
= 9385 148
imp 9404 89
all 9405
imp 9406 89
imp 671 9407
imp 6636 9408
= 147 5810
imp 9410 89
all 9411
imp 9412 89
imp 108 9413
imp 4455 9414
all 9415
= 3079 112
imp 9417 89
all 9418
imp 9419 89
* 301 17
+ 9421 1
= 9422 148
imp 9423 89
all 9424
imp 9425 89
imp 108 9426
imp 9420 9427
all 9428
all 9429
spec 157 5 1226
spec 9430 5 9431
spec 9416 51 9432
spec 9409 1 9433
mp 3581 9434 3583
mp 671 9435 1226
mp 9376 9403 9436
intro 9437
gen 9438
gen 9439
mp 702 9371 9440
intro 9441
+ 7563 1
= 9443 7561
imp 9444 89
all 9445
imp 9446 89
= 5679 18
imp 9448 89
all 9449
imp 9450 89
imp 9451 4402
all 9452
spec 166 5 1226
spec 9453 1 9454
spec 164 51 9455
= 169 7561
imp 9457 89
all 9458
imp 9459 89
= 9443 168
imp 9461 89
all 9462
imp 9463 89
+ 5962 1
= 9465 239
imp 9466 89
all 9467
imp 9468 89
= 9465 5
imp 9470 89
all 9471
imp 9472 89
imp 1730 9473
imp 9469 9474
+ 5131 1
= 9476 17
imp 9477 89
all 9478
imp 9479 89
= 9476 5
imp 9481 89
all 9482
imp 9483 89
imp 108 9484
imp 9480 9485
all 9486
spec 125 7561 1226
spec 9487 6 9488
spec 9475 1694 9489
= 7561 6
imp 7565 9473
spec 110 7561 1226
spec 9492 6 9493
refl 6
law 9495
subst 9265 6 5118 7582 9496
subst 7565 5118 6 9497 7562
mp 9491 9494 9498
mp 9464 9490 9499
= 7 7561
imp 9501 89
all 9502
imp 9503 89
= 240 168
imp 9505 89
all 9506
imp 9507 89
imp 186 1730
imp 9508 9509
spec 1743 193 1744
spec 9510 1694 9511
mp 173 9512 1226
= 193 1694
imp 7592 186
spec 110 193 1226
spec 9515 1694 9516
subst 7595 1694 489 7594 7608
subst 7592 489 1694 9518 7610
mp 9514 9517 9519
mp 9504 9513 9520
mp 9460 9500 9521
mp 9447 9456 9522
intro 9523
gen 9524
gen 9525
mp 695 9442 9526
intro 9527
= 5464 735
imp 9529 89
all 9530
imp 9531 89
* 112 64
= 9533 69
spec 9530 64 1226
* 127 5614
= 9536 1
* 680 5
* 5810 17
= 9539 6951
refl 9538
law 9541
subst 9540 680 17 1226 9542
= 1 9539
spec 6317 1 6318
spec 5845 5 9545
subst 9544 9538 9533 9546 9542
subst 9537 9538 69 9543 9547
mp 9534 9535 9548
intro 9549
mp 9532 1226 9550
intro 9551
gen 9552
mp 683 1226 9553
intro 9554
dne 9555
intro 9556
gen 9557
gen 9558
gen 9559
mp 692 9528 9560
intro 9561
+ 1584 1
= 9563 69
imp 9564 89
all 9565
imp 9566 89
= 489 1584
imp 9568 89
all 9569
imp 9570 89
= 9563 5
imp 9572 89
all 9573
imp 9574 89
imp 9575 671
imp 9571 9576
spec 9195 1584 9196
spec 9577 59 9578
= 51 1584
= 51 1
imp 9581 671
spec 110 51 1226
spec 9582 1584 9583
= 1 1584
refl 1584
law 9586
subst 9585 1584 51 1667 9587
mp 9580 9584 9588
mp 9571 9579 9589
= 9563 148
imp 9591 89
all 9592
imp 9593 89
imp 671 9594
imp 860 9595
= 4474 5810
imp 9597 89
all 9598
imp 9599 89
imp 108 9600
imp 746 9601
all 9602
spec 4489 5 4490
spec 9603 51 9604
spec 9596 1 9605
mp 667 9606 1226
mp 671 9607 1226
mp 9567 9590 9608
intro 9609
intro 9610
gen 9611
gen 9612
mp 679 9562 9613
intro 9614
= 300 1782
imp 9616 89
all 9617
imp 9618 89
+ 1787 127
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 89
imp 1776 9628
imp 9629 89
imp 9630 89
imp 432 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
= 240 1782
imp 9640 89
all 9641
imp 9642 89
+ 1787 112
= 17 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 89
imp 1776 9652
imp 9653 89
imp 9654 89
imp 432 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 104
imp 9639 9664
all 9665
all 9666
imp 661 9667
all 9668
imp 436 539
all 9670
all 9671
= 300 419
imp 9673 89
all 9674
imp 9675 89
+ 424 127
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9676 9682
imp 9683 89
imp 9684 89
imp 9672 9685
imp 9686 89
imp 9687 89
imp 432 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9672 473
imp 9697 89
imp 9698 89
imp 432 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 104
imp 9696 9708
all 9709
all 9710
ind 661
imp 436 591
all 9713
all 9714
imp 9715 473
imp 9716 89
imp 9717 89
imp 432 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 485
spec 487 17 1226
spec 9727 1 9728
mp 9707 9729 1226
subst 295 1 51 9730 6846
spec 9727 5 9728
mp 9696 9732 1226
subst 1346 51 1 9731 9733
intro 9734
intro 9735
gen 9736
gen 9737
mp 9711 9712 9738
imp 2128 1364
all 9740
all 9741
= 240 3183
imp 9743 89
all 9744
imp 9745 89
+ 3188 112
= 17 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9746 9752
imp 9753 89
imp 9754 89
imp 9742 9755
imp 9756 89
imp 9757 89
imp 432 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
= 17 5456
imp 9767 89
imp 9766 9768
imp 9769 89
imp 9770 89
all 9771
= 240 1821
imp 9773 89
all 9774
imp 9775 89
+ 1826 112
= 17 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9776 9782
imp 9783 89
imp 9784 89
imp 1815 9785
imp 9786 89
imp 9787 89
imp 432 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 3398 1409
all 9797
all 9798
= 240 3381
imp 9800 89
all 9801
imp 9802 89
+ 3386 112
= 17 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
imp 9811 89
imp 9799 9812
imp 9813 89
imp 9814 89
imp 432 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
= 5 4781
imp 9824 89
imp 9823 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9796 9830
imp 522 1409
all 9832
all 9833
imp 9834 559
imp 9835 89
imp 9836 89
imp 432 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 574 1984
all 9846
all 9847
imp 9848 610
imp 9849 89
imp 9850 89
imp 432 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
= 5 5128
imp 9860 89
imp 9859 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9845 9866
all 9867
spec 632 112 1226
spec 9868 17 9869
spec 9831 5 9870
mp 9639 9871 1226
= 17 4781
imp 9873 89
imp 9823 9874
imp 9875 89
imp 9876 89
all 9877
= 300 1821
imp 9879 89
all 9880
imp 9881 89
+ 1826 127
= 17 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9882 9888
imp 9889 89
imp 9890 89
imp 1815 9891
imp 9892 89
imp 9893 89
imp 432 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 1887 89
imp 1935 9903
imp 9904 89
imp 9905 89
imp 432 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 2238 1984
all 9915
all 9916
* 1808 5
s 9918
= 240 9919
imp 9920 89
all 9921
imp 9922 89
* 1 9919
+ 9924 112
= 17 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9923 9930
imp 9931 89
imp 9932 89
imp 9917 9933
imp 9934 89
imp 9935 89
imp 432 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 9861
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9914 9949
imp 522 1984
all 9951
all 9952
imp 9953 559
imp 9954 89
imp 9955 89
imp 432 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
* 5 2276
s 9965
+ 9966 1
= 9967 443
imp 9968 89
all 9969
imp 9970 89
+ 448 9965
= 127 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9971 9977
imp 9978 89
imp 367 9979
imp 574 9980
all 9981
all 9982
imp 9983 610
imp 9984 89
imp 9985 89
imp 432 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
= 5 7750
imp 9995 89
imp 9994 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 9964 10001
all 10002
spec 632 127 1226
spec 10003 112 10004
spec 9950 5 10005
mp 9902 10006 1226
= 112 17
= 4800 1
mp 9873 1226 1226
intro 10010
intro 10011
mp 9875 1226 10012
intro 10013
dne 10014
subst 1224 17 4781 10015 4775
= 4800 5128
= 300 3381
imp 10018 89
all 10019
imp 10020 89
+ 3386 127
= 17 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
imp 10029 89
imp 9799 10030
imp 10031 89
imp 10032 89
imp 432 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
= 1297 9919
imp 10042 89
all 10043
imp 10044 89
+ 9924 301
= 17 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10045 10051
imp 10052 89
imp 10053 89
imp 9917 10054
imp 10055 89
imp 10056 89
imp 432 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 9944 1346
imp 10065 10066
= 169 1968
imp 10068 89
all 10069
imp 10070 89
imp 10071 9980
all 10072
all 10073
* 1888 5
s 10075
= 300 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 127
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
imp 10089 89
imp 10074 10090
imp 10091 89
imp 10092 89
imp 432 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 240 10076
imp 10102 89
all 10103
imp 10104 89
+ 10081 112
= 17 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
imp 10113 89
imp 10074 10114
imp 10115 89
imp 10116 89
imp 432 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 104
imp 10101 10126
all 10127
spec 10128 5 1226
spec 10067 1 10129
= 112 1093
imp 10131 89
imp 10041 10132
mp 10041 1226 1226
intro 10134
intro 10135
mp 10133 1226 10136
intro 10137
dne 10138
mp 10041 10130 10139
mp 9823 1226 1226
intro 10141
intro 10142
mp 9875 1226 10143
intro 10144
dne 10145
mp 9823 10140 10146
refl 1093
law 10148
subst 10017 5 1 10147 10149
subst 10009 4781 17 10016 10150
mp 10131 1226 1226
intro 10152
intro 10153
mp 10133 1226 10154
intro 10155
dne 10156
subst 4054 1093 17 10151 10157
mp 10008 1226 10158
intro 10159
gen 10160
mp 9878 10007 10161
intro 10162
dne 10163
mp 37 1226 10164
intro 10165
gen 10166
mp 9772 9872 10167
intro 10168
dne 10169
intro 10170
intro 10171
gen 10172
gen 10173
intro 10174
gen 10175
mp 9669 9739 10176
gen 10177
mp 663 9615 10178
intro 10179
imp 9772 89
= 112 4781
imp 10182 89
imp 9823 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
s 8218
= 7 10189
imp 10190 89
all 10191
imp 10192 89
* 1 10189
+ 10194 5
= 112 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10193 10200
imp 10201 89
imp 10202 89
all 10203
imp 2032 89
all 10205
imp 10206 89
all 10207
spec 516 5 1226
spec 10208 1 10209
spec 514 112 10210
= 127 5128
imp 10212 89
imp 9944 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
spec 10216 1 1226
= 127 425
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 423 10224
imp 10225 89
= 437 360
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 358 10231
imp 10232 89
= 437 1356
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 1355 10238
imp 10239 89
imp 10233 10240
imp 2128 10241
all 10242
all 10243
= 169 3183
imp 10245 89
all 10246
imp 10247 89
+ 3188 17
= 127 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10256 89
imp 10244 10257
imp 10258 89
imp 10259 89
imp 10226 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
spec 9821 17 1226
= 417 2101
imp 10267 89
all 10268
imp 10269 89
+ 2106 51
= 112 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
* 441 127
s 10279
= 578 10280
imp 10281 89
all 10282
imp 10283 89
* 1 10280
+ 10285 576
= 301 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
imp 1036 10293
imp 574 10294
all 10295
all 10296
imp 10297 10203
imp 10298 89
imp 10299 89
imp 10278 10300
imp 10301 89
spec 10263 5 1226
mp 10278 1226 1226
= 240 1808
imp 10305 89
all 10306
imp 10307 89
* 2149 301
s 10309
= 1351 10310
imp 10311 89
all 10312
imp 10313 89
* 1 10310
+ 10315 1349
= 437 10316
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10314 10321
imp 10322 89
imp 2874 10323
imp 10308 10324
* 441 437
s 10326
= 1396 10327
imp 10328 89
all 10329
imp 10330 89
* 1 10327
+ 10332 1394
= 523 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10331 10338
imp 10339 89
imp 893 10340
imp 1892 10341
all 10342
spec 10343 5 1226
spec 10325 1 10344
= 3106 1769
imp 10346 89
all 10347
imp 10348 89
imp 3126 1730
imp 3425 10350
spec 1743 437 1744
spec 10351 518 10352
mp 574 10353 1226
spec 102 437 1226
mp 10349 10354 10355
mp 1773 10345 10356
mp 1036 10357 1226
intro 10358
intro 10359
gen 10360
gen 10361
mp 10297 1226 10362
mp 10202 10363 1226
intro 10364
mp 10299 10304 10365
intro 10366
mp 10302 10303 10367
intro 10368
mp 10265 10266 10369
intro 10370
mp 9823 1226 10371
* 1780 17
s 10373
= 440 10374
imp 10375 89
all 10376
imp 10377 89
* 1 10374
+ 10379 438
= 112 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 10378 10385
imp 10386 89
= 300 10374
imp 10388 89
all 10389
imp 10390 89
+ 10379 127
= 112 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10391 10397
imp 10398 89
* 1819 112
s 10400
= 1297 10401
imp 10402 89
all 10403
imp 10404 89
* 1 10401
+ 10406 301
= 127 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
= 7 10401
imp 10415 89
all 10416
imp 10417 89
+ 10406 5
= 127 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
imp 10426 4054
imp 10414 10427
* 1872 127
s 10429
= 169 10430
imp 10431 89
all 10432
imp 10433 89
* 1 10430
+ 10435 17
= 301 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10434 10441
imp 10442 89
= 7 10430
imp 10444 89
all 10445
imp 10446 89
+ 10435 5
= 301 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
imp 10455 104
imp 10443 10456
all 10457
imp 2874 104
imp 2862 10459
all 10460
all 10461
= 523 389
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 387 10467
imp 10468 89
= 523 401
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 400 10474
imp 10475 89
imp 10476 104
imp 10469 10477
all 10478
all 10479
all 10480
spec 414 17 1226
spec 10481 5 10482
spec 10462 299 10483
spec 10458 112 10484
spec 10428 4781 10485
mp 10399 10486 1226
= 1297 302
imp 10488 89
all 10489
imp 10490 89
= 3379 518
imp 10492 89
all 10493
imp 10494 89
* 518 112
s 10496
= 7 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 5
= 127 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
= 526 10401
imp 10511 89
all 10512
imp 10513 89
+ 10406 524
= 127 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10514 10520
imp 10521 89
imp 10510 10522
imp 10495 10523
imp 1773 10294
all 10525
spec 10526 127 1226
spec 10524 1 10527
spec 92 299 1226
mp 10491 10528 10529
mp 10202 10530 1226
mp 10387 10487 10531
mp 10182 10372 10532
intro 10533
mp 10185 10219 10534
intro 10535
mp 10218 1226 10536
intro 10537
gen 10538
mp 10204 10211 10539
intro 10540
dne 10541
intro 10542
mp 558 1226 1226
intro 10544
intro 10545
mp 560 1226 10546
intro 10547
dne 10548
mp 558 10543 10549
intro 10550
mp 542 1226 1226
intro 10552
intro 10553
mp 560 1226 10554
intro 10555
dne 10556
mp 542 10551 10557
intro 10558
mp 561 1226 1226
intro 10560
intro 10561
mp 563 1226 10562
intro 10563
dne 10564
mp 561 10559 10565
intro 10566
mp 563 1226 2764
intro 10568
dne 10569
mp 432 10567 10570
intro 10571
mp 564 10572 1226
mp 10188 1226 10573
intro 10574
gen 10575
mp 566 1226 10576
intro 10577
dne 10578
mp 10181 1226 10579
intro 10580
gen 10581
mp 569 1226 10582
intro 10583
dne 10584
intro 10585
gen 10586
gen 10587
gen 10588
mp 633 10180 10589
intro 10590
imp 376 89
all 10592
+ 837 5
= 10594 17
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 400 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
* 193 5
spec 505 10605 1226
spec 10604 17 10606
imp 408 89
all 10608
imp 10609 89
spec 10608 1 1226
= 10594 301
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 400 10616
imp 10617 89
imp 10618 408
* 763 1
+ 10620 5
= 10621 437
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 1850 10626
imp 10627 89
imp 10628 1859
all 10629
= 369 523
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 358 10635
imp 10636 89
= 523 360
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 358 10642
imp 10643 89
imp 10637 10644
all 10645
all 10646
spec 510 112 1226
spec 10647 17 10648
spec 10630 5 10649
spec 10619 1 10650
mp 376 10651 1226
mp 367 10611 10652
intro 10653
mp 10610 1226 10654
intro 10655
gen 10656
mp 10593 10607 10657
intro 10658
dne 10659
gen 10660
gen 10661
gen 10662
mp 517 10591 10663
intro 10664
mp 358 1226 1226
intro 10666
intro 10667
mp 375 1226 10668
intro 10669
dne 10670
mp 358 1226 10671
mp 373 1226 1226
intro 10673
intro 10674
mp 375 1226 10675
intro 10676
dne 10677
spec 391 1 1226
= 301 1
+ 4339 17
= 10681 42
= 837 388
spec 66 354 1226
spec 10683 1 10684
refl 369
law 10686
subst 10682 368 359 10685 10687
= 1 10681
subst 10689 369 127 1226 10687
subst 10680 369 360 10688 10690
mp 361 10679 10691
intro 10692
mp 393 1226 10693
intro 10694
gen 10695
mp 372 10678 10696
intro 10697
dne 10698
mp 364 10672 10699
intro 10700
intro 10701
gen 10702
gen 10703
gen 10704
gen 10705
mp 511 10665 10706
intro 10707
= 339 168
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 338 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 504 10718
all 10719
= 7 168
imp 10721 89
all 10722
imp 10723 89
+ 8350 5
= 10725 0
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10724 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
ind 504
+ 58 0
= 10737 0
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 493 10742
imp 10743 89
spec 10733 0 1226
* 193 0
+ 10746 0
= 10747 0
spec 10739 0 1226
* 6 0
+ 10750 0
= 10751 1
mul0 193
law 10753
add0 10746
law 10755
subst 10752 10746 0 10754 10756
mp 10748 10749 10757
intro 10758
mp 10741 9187 10759
intro 10760
mp 10744 10745 10761
intro 10762
mp 10735 10736 10763
+ 310 5
= 10765 239
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 6614 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
mp 498 1226 1226
intro 10776
intro 10777
mp 500 1226 10778
intro 10779
dne 10780
+ 7739 5
= 10782 299
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 6705 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 6 239
imp 10793 89
= 2144 299
imp 10795 89
all 10796
imp 10797 89
+ 310 168
= 10799 239
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
spec 10790 6 1226
imp 7560 89
= 2150 5
imp 10809 89
all 10810
imp 10811 89
imp 10808 10812
imp 1730 10813
spec 210 6 1226
spec 10814 239 10815
mp 3589 10816 1226
mp 10794 10817 1226
mp 10798 1226 10818
+ 326 6
= 10820 168
spec 10801 1 1226
+ 307 168
= 10823 1
s 339
+ 307 17
s 10826
= 10827 193
refl 10825
law 10829
subst 10828 339 17 1226 10830
addS 326 5
law 10832
subst 10824 10825 168 10831 10833
mp 10821 10822 10834
intro 10835
mp 10803 10819 10836
intro 10837
mp 10806 10807 10838
intro 10839
mp 10792 1226 10840
intro 10841
+ 310 0
= 10843 239
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 4463 10848
imp 10849 89
spec 10790 0 1226
spec 493 112 1226
mp 4463 1226 10852
* 239 193
+ 10854 0
= 10855 168
spec 10845 193 1226
* 299 6
+ 10858 0
= 10859 1
+ 326 239
+ 307 299
= 10862 1
+ 64 1
+ 64 168
= 10864 10865
= 1 299
subst 9265 6 239 1226 9496
refl 239
law 10869
subst 10867 239 6 10868 10870
+ 58 6
refl 10872
law 10873
subst 10866 6 239 10871 10874
subst 10863 10820 168 10834 10875
mulS 239 1
law 10877
add0 10854
law 10879
subst 10860 10854 10861 10878 10880
subst 10860 10861 168 10876 10881
mp 10856 10857 10882
intro 10883
mp 10847 10853 10884
intro 10885
mp 10850 10851 10886
intro 10887
mp 10792 1226 10888
intro 10889
mp 10794 10842 10890
intro 10891
dne 10892
mp 10792 1226 10893
intro 10894
gen 10895
mp 497 10781 10896
intro 10897
dne 10898
intro 10899
mp 338 1226 1226
intro 10901
intro 10902
mp 500 1226 10903
intro 10904
dne 10905
mp 338 10900 10906
mp 10775 1226 10907
intro 10908
gen 10909
mp 503 1226 10910
intro 10911
dne 10912
intro 10913
gen 10914
mp 10720 10764 10915
gen 10916
mp 506 10708 10917
intro 10918
imp 97 493
spec 175 0 1226
spec 10920 1 10921
mp 97 10922 6596
gen 10923
mp 494 10919 10924
intro 10925
= 5 51
= 17 51
= 300 2101
imp 10929 89
all 10930
imp 10931 89
+ 2106 127
= 112 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
= 112 1
imp 2114 10941
imp 10940 10942
= 169 2063
imp 10944 89
all 10945
imp 10946 89
+ 2068 17
= 127 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10947 10953
imp 10954 89
= 7 2063
imp 10956 89
all 10957
imp 10958 89
+ 2068 5
= 127 10960
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10959 10965
imp 10966 89
imp 10967 104
imp 10955 10968
all 10969
= 437 389
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 387 10975
imp 10976 89
= 437 401
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 400 10982
imp 10983 89
imp 10984 104
imp 10977 10985
all 10986
all 10987
all 10988
spec 414 5 1226
spec 10989 1 10990
spec 412 0 10991
spec 10970 17 10992
spec 10943 51 10993
mp 472 10994 1226
mp 432 10995 1226
intro 10996
mp 472 1226 1226
intro 10998
intro 10999
mp 474 1226 11000
intro 11001
dne 11002
mp 472 10997 11003
intro 11004
mp 460 1226 1226
intro 11006
intro 11007
mp 474 1226 11008
intro 11009
dne 11010
mp 460 11005 11011
intro 11012
mp 475 1226 1226
intro 11014
intro 11015
mp 477 1226 11016
intro 11017
dne 11018
mp 475 11013 11019
intro 11020
mp 477 1226 2764
intro 11022
dne 11023
mp 432 11021 11024
intro 11025
mp 478 11026 1226
mp 10928 1226 11027
intro 11028
gen 11029
mp 480 1226 11030
intro 11031
dne 11032
mp 10927 1226 11033
intro 11034
gen 11035
mp 483 1226 11036
intro 11037
dne 11038
intro 11039
gen 11040
gen 11041
mp 488 10926 11042
intro 11043
+ 837 17
= 11045 301
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 387 11050
imp 11051 89
+ 4516 112
= 11053 437
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 4320 11058
imp 11059 89
= 7 3662
imp 11061 89
all 11062
imp 11063 89
+ 4516 5
= 11065 437
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11064 11070
imp 11071 89
imp 11072 1346
imp 11060 11073
+ 4528 17
= 11075 523
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 3701 11080
imp 11081 89
= 7 3697
imp 11083 89
all 11084
imp 11085 89
+ 4528 5
= 11087 523
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11086 11092
imp 11093 89
imp 11094 104
imp 11082 11095
all 11096
= 327 575
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 325 11102
imp 11103 89
= 339 575
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 338 11109
imp 11110 89
imp 11111 104
imp 11104 11112
all 11113
all 11114
spec 351 127 1226
spec 11115 353 11116
spec 11097 5 11117
spec 11074 1 11118
+ 3667 5
= 437 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11064 11125
imp 11126 89
imp 11127 11072
+ 4550 5
= 11129 523
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 884 11134
imp 11135 89
imp 893 11136
all 11137
= 575 360
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 358 11143
imp 11144 89
= 369 575
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 358 11150
imp 11151 89
imp 11145 11152
all 11153
all 11154
spec 380 127 1226
spec 11155 112 11156
spec 11138 17 11157
spec 11128 5 11158
mp 396 11159 1226
mp 11052 11119 11160
spec 11128 1 11158
mp 408 11162 1226
mp 10618 11161 11163
intro 11164
intro 11165
gen 11166
gen 11167
gen 11168
gen 11169
gen 11170
mp 415 11044 11171
intro 11172
mp 366 1226 10668
intro 11174
dne 11175
mp 358 1226 11176
spec 11047 1 1226
= 10681 1
subst 11179 360 127 4257 10688
mp 370 11178 11180
intro 11181
mp 11049 1226 11182
intro 11183
gen 11184
mp 363 4247 11185
intro 11186
dne 11187
mp 373 11177 11188
intro 11189
intro 11190
gen 11191
gen 11192
gen 11193
gen 11194
mp 381 11173 11195
intro 11196
imp 312 89
all 11198
= 308 10826
= 4902 3370
= 127 112
imp 11201 11202
= 5132 13
= 301 5
imp 11204 11205
all 11206
spec 46 112 1226
spec 11207 17 11208
spec 11203 307 11209
+ 8218 127
= 11211 1
= 437 1
+ 7739 112
+ 8218 112
= 11214 11215
imp 706 1346
imp 121 11217
spec 214 5 1226
spec 11218 1 11219
= 240 302
imp 11221 89
all 11222
imp 11223 89
= 300 518
imp 11225 89
all 11226
imp 11227 89
+ 595 112
= 11229 437
+ 7739 127
= 11231 437
imp 11232 204
imp 11230 11233
imp 11228 11234
= 1297 1769
imp 11236 89
all 11237
imp 11238 89
+ 3182 127
= 11240 523
* 518 1
+ 11242 301
= 11243 523
imp 11244 204
imp 11241 11245
imp 11239 11246
all 11247
= 3379 1808
imp 11249 89
all 11250
imp 11251 89
+ 3380 301
= 11253 575
* 1769 1
+ 11255 17
= 11256 575
imp 11257 204
imp 11254 11258
imp 11252 11259
all 11260
all 11261
= 300 1888
imp 11263 89
all 11264
imp 11265 89
+ 9918 112
= 11267 1012
* 1808 1
+ 11269 17
= 11270 1012
imp 11271 204
imp 11268 11272
imp 11266 11273
all 11274
all 11275
all 11276
= 308 1393
= 311 1393
imp 11279 204
imp 11278 11280
imp 306 11281
all 11282
all 11283
all 11284
all 11285
spec 320 301 1226
spec 11286 127 11287
spec 11277 17 11288
spec 11262 112 11289
spec 11248 1 11290
spec 11235 5 11291
mp 11224 11292 1226
mp 312 11293 1226
mp 309 11294 1226
mp 108 11220 11295
= 1297 518
imp 11297 89
all 11298
imp 11299 89
= 11211 437
= 11214 437
imp 11302 706
imp 11301 11303
imp 11300 11304
= 3379 1769
imp 11306 89
all 11307
imp 11308 89
+ 3182 301
= 11310 523
+ 11242 127
= 11312 523
imp 11313 204
imp 11311 11314
imp 11309 11315
all 11316
= 2511 1808
imp 11318 89
all 11319
imp 11320 89
+ 3380 437
= 11322 575
imp 11323 11258
imp 11321 11324
all 11325
all 11326
spec 11277 112 11288
spec 11327 17 11328
spec 11317 5 11329
spec 11305 1 11330
mp 306 11331 1226
mp 309 11332 1226
mp 312 11333 1226
mp 204 11296 11334
subst 2476 5 1 11335 2478
subst 295 1 5 11336 6846
refl 10826
law 11338
subst 11216 5 1 11337 11339
= 1 11229
refl 311
law 11342
subst 11341 311 301 1226 11343
subst 11213 311 10826 11340 11344
subst 11212 301 10826 11345 1226
mp 11200 11210 11346
mp 10008 1226 11347
intro 11348
gen 11349
mp 11199 1226 11350
intro 11351
dne 11352
mp 37 1226 11353
intro 11354
gen 11355
mp 330 1226 11356
intro 11357
dne 11358
intro 11359
mp 343 1226 1226
intro 11361
intro 11362
mp 345 1226 11363
intro 11364
dne 11365
mp 343 11360 11366
intro 11367
mp 345 1226 10903
intro 11369
dne 11370
mp 338 11368 11371
intro 11372
mp 346 11373 1226
intro 11374
mp 331 1226 1226
intro 11376
intro 11377
mp 333 1226 11378
intro 11379
dne 11380
mp 331 11375 11381
intro 11382
mp 325 1226 1226
intro 11384
intro 11385
mp 333 1226 11386
intro 11387
dne 11388
mp 325 11383 11389
intro 11390
mp 334 11391 1226
intro 11392
intro 11393
gen 11394
gen 11395
gen 11396
gen 11397
mp 352 11197 11398
intro 11399
s 11211
+ 11401 1
= 11402 11211
imp 11403 89
all 11404
imp 11405 89
spec 181 308 1226
+ 11229 1
= 11408 11211
imp 11409 89
all 11410
imp 11411 89
= 11402 11229
imp 11413 89
all 11414
imp 11415 89
+ 10496 301
s 11417
+ 11418 1
* 518 17
+ 11420 127
= 11419 11421
imp 11422 89
all 11423
imp 11424 89
+ 11421 1
= 11426 5
imp 11427 89
all 11428
imp 11429 89
= 11419 5
imp 11431 89
all 11432
imp 11433 89
imp 11430 11434
imp 11425 11435
* 1769 127
+ 11437 437
s 11438
+ 11439 1
= 11440 17
imp 11441 89
all 11442
imp 11443 89
= 11440 5
imp 11445 89
all 11446
imp 11447 89
imp 108 11448
imp 11444 11449
all 11450
s 308
spec 125 11452 1226
spec 11451 311 11453
spec 11436 308 11454
+ 8218 302
+ 11456 1
= 11457 11229
imp 11458 89
all 11459
imp 11460 89
= 11402 11456
imp 11462 89
all 11463
imp 11464 89
+ 10496 518
= 11419 11466
imp 11467 89
all 11468
imp 11469 89
+ 11466 1
= 11471 5
imp 11472 89
all 11473
imp 11474 89
imp 11475 11434
imp 11470 11476
spec 11451 10862 11453
spec 11477 311 11478
+ 8218 299
+ 11480 1
= 11481 11456
imp 11482 89
all 11483
imp 11484 89
= 11402 11480
imp 11486 89
all 11487
imp 11488 89
+ 10496 302
= 11419 11490
imp 11491 89
all 11492
imp 11493 89
+ 11490 1
= 11495 5
imp 11496 89
all 11497
imp 11498 89
imp 11499 11434
imp 11494 11500
+ 307 239
spec 11451 11502 11453
spec 11501 10862 11503
= 11452 11502
= 11401 1
imp 11506 11434
spec 110 11452 1226
spec 11507 11502 11508
= 1 11480
addS 307 112
law 11511
refl 11502
law 11513
subst 11510 11502 11452 11512 11514
mp 11505 11509 11515
mp 11489 11504 11516
+ 8218 1
= 11518 8218
imp 11519 89
all 11520
imp 11521 89
+ 10496 1
= 11523 10496
imp 11524 89
all 11525
imp 11526 89
= 1297 5
imp 11528 89
all 11529
imp 11530 89
+ 10496 5
= 11495 11532
imp 11533 89
all 11534
imp 11535 89
imp 11531 11536
imp 11527 11537
+ 11437 1
= 11539 11437
imp 11540 89
all 11541
imp 11542 89
+ 11437 17
+ 11544 1
+ 11437 5
= 11545 11546
imp 11547 89
all 11548
imp 11549 89
imp 108 11550
imp 11543 11551
all 11552
+ 2625 1
= 11554 112
imp 11555 89
all 11556
imp 11557 89
+ 2625 17
+ 11559 1
= 11560 135
imp 11561 89
all 11562
imp 11563 89
imp 108 11564
imp 11558 11565
all 11566
all 11567
spec 144 307 1226
spec 11568 307 11569
spec 11553 239 11570
spec 11538 299 11571
spec 92 307 1226
mp 11522 11572 11573
mp 306 11574 1226
mp 11485 11517 11575
mp 11465 11479 11576
+ 595 1
= 11578 11229
imp 11579 89
all 11580
imp 11581 89
= 11457 595
imp 11583 89
all 11584
imp 11585 89
= 11471 11420
imp 11587 89
all 11588
imp 11589 89
+ 11420 1
= 11591 5
imp 11592 89
all 11593
imp 11594 89
imp 11595 11475
imp 11590 11596
+ 11437 1769
+ 11598 1
= 11599 17
imp 11600 89
all 11601
imp 11602 89
= 11599 5
imp 11604 89
all 11605
imp 11606 89
imp 108 11607
imp 11603 11608
all 11609
spec 125 10862 1226
spec 11610 310 11611
spec 11597 311 11612
* 302 168
+ 11614 1
= 11615 595
imp 11616 89
all 11617
imp 11618 89
= 11457 11614
imp 11620 89
all 11621
imp 11622 89
* 518 239
= 11471 11624
imp 11625 89
all 11626
imp 11627 89
+ 11624 1
= 11629 5
imp 11630 89
all 11631
imp 11632 89
imp 11633 11475
imp 11628 11634
spec 11610 10858 11611
spec 11635 310 11636
= 10862 10858
= 11456 1
imp 11639 11475
spec 110 10862 1226
spec 11640 10858 11641
= 1 11614
mulS 299 5
law 11644
refl 10858
law 11646
subst 11643 10858 10862 11645 11647
mp 11638 11642 11648
mp 11623 11637 11649
= 11629 3182
imp 11651 89
all 11652
imp 11653 89
imp 1730 11654
imp 10495 11655
= 2511 1769
imp 11657 89
all 11658
imp 11659 89
* 1769 17
+ 11661 1
= 11662 3380
imp 11663 89
all 11664
imp 11665 89
imp 108 11666
imp 11660 11667
all 11668
= 2524 112
imp 11670 89
all 11671
imp 11672 89
* 1808 17
+ 11674 1
= 11675 148
imp 11676 89
all 11677
imp 11678 89
imp 108 11679
imp 11673 11680
all 11681
all 11682
spec 157 299 1226
spec 11683 299 11684
spec 11669 6 11685
spec 11656 1 11686
mp 10491 11687 10529
mp 186 11688 1226
mp 11619 11650 11689
mp 11586 11613 11690
= 311 311
spec 11580 17 1226
mp 11692 11693 11343
intro 11694
mp 11582 11691 11695
mp 11461 11577 11696
mp 11416 11455 11697
= 311 308
= 11229 1
imp 11700 11430
spec 110 311 1226
spec 11701 308 11702
= 1 11211
refl 308
law 11705
subst 11704 308 301 1226 11706
subst 11700 301 308 11707 1226
mp 11699 11703 11708
mp 11412 11698 11709
mp 11406 11407 11710
intro 11711
imp 204 89
spec 221 1 1226
spec 220 5 11714
mp 11713 11715 1226
mp 186 11712 11716
intro 11717
dne 11718
intro 11719
intro 11720
intro 11721
gen 11722
gen 11723
gen 11724
gen 11725
gen 11726
gen 11727
mp 321 11400 11728
intro 11729
= 228 227
imp 11731 89
all 11732
imp 11733 89
= 287 254
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11734 11739
imp 11740 89
= 228 1167
imp 11742 89
all 11743
imp 11744 89
= 1169 254
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11745 11750
imp 11751 89
imp 1209 104
imp 11752 11753
= 228 1210
imp 11755 89
all 11756
imp 11757 89
= 1216 254
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11758 11763
imp 11764 89
imp 1223 104
imp 11765 11766
all 11767
spec 265 233 1226
spec 11768 1 11769
spec 11754 5 11770
mp 294 11771 1226
spec 280 5 1226
mp 11741 11772 11773
intro 11774
gen 11775
gen 11776
mp 298 11730 11777
intro 11778
spec 92 8363 1226
mp 277 1226 11780
spec 272 1 1226
mp 272 11781 11782
intro 11783
gen 11784
mp 281 11779 11785
intro 11786
s 8363
+ 1 1
+ 11788 11789
= 11790 8380
spec 270 11789 1226
+ 5 5
+ 267 11793
= 11794 1
= 1 241
subst 11796 8380 8566 8816 8813
+ 9005 11789
+ 51 233
+ 11799 11793
= 11800 1
+ 8363 11789
+ 51 11802
+ 233 11793
+ 51 11804
= 11805 489
= 11804 1
+ 8363 1
+ 1 11808
+ 233 5
+ 5 11810
= 11811 8
spec 9013 1 9014
refl 11809
law 11814
subst 11812 11808 8564 11813 11815
spec 8597 1 8598
subst 11807 11809 8565 11816 11817
refl 11803
law 11819
subst 11806 11802 8565 11818 11820
+ 11799 1
= 11822 8433
spec 6998 8363 6999
spec 11823 11789 11824
subst 11801 11803 8566 11821 11825
+ 1 11793
= 11794 11827
= 267 1
= 1 9010
= 9010 1
+ 8363 0
s 11832
+ 233 0
s 11834
= 11835 193
add0 8363
law 11837
refl 11833
law 11839
subst 11836 11832 8363 11838 11840
addS 8363 0
law 11842
subst 11831 11833 11788 11841 11843
refl 9008
law 11845
subst 11830 9008 11788 11844 11846
subst 11829 9008 9005 9015 11847
refl 11790
law 11849
subst 11828 11788 9005 11848 11850
subst 11795 11798 8566 11826 11851
subst 11795 8566 8380 11797 11852
mp 11791 11792 11853
intro 11854
gen 11855
mp 273 11787 11856
intro 11857
+ 1167 1
= 11859 127
imp 11860 89
all 11861
imp 11862 89
= 234 127
imp 11864 89
all 11865
imp 11866 89
= 300 241
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11867 11872
imp 11873 89
imp 11874 121
imp 11863 11875
= 228 301
imp 11877 89
all 11878
imp 11879 89
= 234 301
imp 11881 89
all 11882
imp 11883 89
= 1297 241
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11884 11889
imp 11890 89
imp 11891 108
imp 11880 11892
all 11893
spec 252 17 1226
spec 11894 5 11895
spec 11876 1 11896
mp 232 1226 1226
intro 11898
intro 11899
mp 260 1226 11900
intro 11901
dne 11902
mp 232 11897 11903
mp 248 11904 1226
mp 108 11220 11905
= 228 127
imp 11907 89
all 11908
imp 11909 89
imp 11874 108
imp 11910 11911
spec 11894 1 11895
spec 11912 5 11913
mp 238 1226 1226
intro 11915
intro 11916
mp 247 1226 11917
intro 11918
dne 11919
mp 238 11914 11920
mp 261 11921 1226
mp 204 11906 11922
intro 11923
intro 11924
gen 11925
gen 11926
gen 11927
mp 266 11858 11928
intro 11929
imp 219 89
spec 225 1 1226
spec 224 5 11932
= 240 112
imp 11934 89
all 11935
imp 11936 89
spec 181 17 1226
+ 241 1
= 11939 112
imp 11940 89
all 11941
imp 11942 89
= 300 254
imp 11944 89
all 11945
imp 11946 89
+ 254 1
= 11948 5
imp 11949 89
all 11950
imp 11951 89
imp 11952 1740
imp 11947 11953
= 1297 17
imp 11955 89
all 11956
imp 11957 89
imp 108 11531
imp 11958 11959
all 11960
spec 125 168 1226
spec 11961 8380 11962
spec 11954 17 11963
mp 245 1226 1226
intro 11965
intro 11966
mp 247 1226 11967
intro 11968
dne 11969
mp 245 11964 11970
= 11939 227
imp 11972 89
all 11973
imp 11974 89
= 11948 1167
imp 11976 89
all 11977
imp 11978 89
= 11859 5
imp 11980 89
all 11981
imp 11982 89
imp 11983 11952
imp 11979 11984
* 239 239
+ 11986 1
= 11987 17
imp 11988 89
all 11989
imp 11990 89
= 11987 5
imp 11992 89
all 11993
imp 11994 89
imp 108 11995
imp 11991 11996
all 11997
spec 125 8380 1226
spec 11998 233 11999
spec 11985 17 12000
= 11948 148
imp 12002 89
all 12003
imp 12004 89
imp 186 12005
imp 1029 12006
+ 7824 1
= 12008 5810
imp 12009 89
all 12010
imp 12011 89
imp 108 12012
imp 2992 12013
all 12014
= 300 112
imp 12016 89
all 12017
imp 12018 89
+ 7665 1
= 12020 148
imp 12021 89
all 12022
imp 12023 89
imp 108 12024
imp 12019 12025
all 12026
all 12027
spec 157 193 1226
spec 12028 5 12029
spec 12015 193 12030
spec 12007 5 12031
mp 219 12032 1226
mp 219 12033 1226
mp 11975 12001 12034
mp 232 12035 1226
mp 11943 11971 12036
mp 11937 11938 12037
intro 12038
mp 11931 11933 12039
intro 12040
intro 12041
gen 12042
gen 12043
gen 12044
mp 253 11930 12045
intro 12046
mp 186 1226 11716
intro 12048
dne 12049
intro 12050
gen 12051
gen 12052
mp 226 12047 12053
intro 12054
imp 295 89
spec 209 5 6827
imp 714 706
spec 206 5 1226
spec 12058 1 12059
mp 200 12060 1226
mp 204 12057 12061
spec 9395 1 9396
subst 295 1 5 1226 6846
mp 104 12063 12064
mp 108 1226 12065
intro 12066
mp 12056 12062 12067
intro 12068
gen 12069
gen 12070
mp 222 12055 12071
intro 12072
spec 1743 1 1744
spec 6590 5 12074
spec 2441 1 2442
mp 108 12076 1226
mp 187 12077 1226
mp 186 12075 12078
mp 204 12079 1226
mp 1717 1718 12080
intro 12081
dne 12082
intro 12083
intro 12084
gen 12085
gen 12086
mp 215 12073 12087
intro 12088
mp 192 9125 1226
spec 12017 1 1226
+ 299 5
= 12092 1
= 1 133
refl 135
law 12095
subst 12094 135 17 1226 12096
subst 1224 17 135 12097 4775
= 12092 128
+ 51 3370
+ 112 193
+ 127 6
= 1 12102
= 12102 1
+ 112 489
+ 127 5118
= 12106 1
+ 51 113
+ 51 3169
= 12109 489
spec 5357 1 5358
refl 12108
law 12112
subst 12110 113 3370 12111 12113
+ 127 489
+ 51 128
= 12115 12116
spec 5369 51 5370
spec 12117 1 12118
subst 12107 12108 12100 12114 12119
= 12102 128
refl 12101
law 12122
subst 12121 193 489 7610 12123
subst 12104 12105 12100 12120 12124
subst 12103 12101 12100 12125 12123
+ 5754 1
+ 5099 5
= 12128 1
+ 5099 1
= 12130 12116
spec 6998 112 6999
spec 12131 1 12132
subst 12129 12108 12100 12114 12133
= 12092 13
refl 240
law 12136
subst 12135 239 5754 5980 12137
subst 12093 12127 12100 12134 12138
subst 12093 12100 12101 12126 12139
subst 12099 193 5 8367 12140
subst 12093 135 17 12098 12141
mp 6585 12091 12142
intro 12143
mp 12019 1226 12144
intro 12145
gen 12146
mp 196 12090 12147
intro 12148
dne 12149
mp 6588 1226 12150
intro 12151
= 112 113
= 1 5966
refl 7568
law 12155
subst 12154 7568 17 7983 12156
subst 12153 0 1 9132 12157
subst 10941 25 5 1226 12158
mp 37 1226 12159
intro 12160
dne 12161
mp 6588 1226 12162
intro 12163
mp 192 12152 12164
intro 12165
dne 12166
mp 6588 1226 12167
intro 12168
gen 12169
mp 107 1226 12170
intro 12171
dne 12172
intro 12173
intro 12174
gen 12175
gen 12176
mp 211 12089 12177
intro 12178
= 8 168
imp 12180 89
all 12181
imp 12182 89
imp 223 12183
all 12184
imp 206 12185
all 12186
imp 97 89
imp 12188 9160
all 12189
ind 206
mp 97 1226 6596
intro 12192
dne 12193
intro 12194
gen 12195
mp 12190 12191 12196
= 25 239
imp 12198 89
all 12199
imp 12200 89
spec 175 1 1226
spec 174 17 12202
imp 9222 750
spec 12204 1 1226
= 300 6
imp 12206 89
all 12207
imp 12208 89
imp 926 12209
spec 175 17 1226
spec 12210 1 12211
mp 121 12212 1226
subst 1740 193 5 8367 12213
mp 6588 1226 12214
intro 12215
mp 714 12205 12216
mp 706 12203 12217
subst 9218 193 5 8367 12218
mp 12201 1226 12219
intro 12220
gen 12221
mp 196 12090 12222
intro 12223
dne 12224
mp 12183 1226 12225
intro 12226
spec 97 6 1226
subst 9143 0 1 9132 12228
mp 12183 1226 12229
intro 12230
mp 192 12227 12231
intro 12232
dne 12233
intro 12234
gen 12235
intro 12236
gen 12237
mp 12187 12197 12238
mp 207 12179 12239
intro 12240
= 193 0
imp 12242 89
= 6 193
imp 12244 89
all 12245
imp 12246 89
imp 12243 12247
imp 198 12248
all 12249
= 0 0
imp 12251 89
= 0 193
imp 12253 89
all 12254
imp 12255 89
imp 12252 12256
ind 198
refl 0
law 12259
mp 12251 1226 12260
intro 12261
dne 12262
intro 12263
mp 12257 12258 12264
= 193 193
spec 12245 1 1226
refl 193
law 12268
mp 12266 12267 12269
intro 12270
intro 12271
intro 12272
gen 12273
mp 12250 12265 12274
mp 199 12241 12275
intro 12276
mp 186 12075 1226
spec 110 1 1226
spec 109 5 12279
subst 2476 5 1 1226 2478
mp 295 12280 12281
mp 204 12278 12282
mp 1717 1718 12283
intro 12284
intro 12285
gen 12286
gen 12287
mp 190 12277 12288
intro 12289
nz 1
law 12291
+ 5 193
= 12293 7566
+ 1 6
= 12295 1676
= 6 0
imp 12296 12297
+ 1 168
= 12299 13
= 168 5
imp 12300 12301
all 12302
spec 46 193 1226
spec 12303 0 12304
spec 12298 5 12305
+ 17 6
= 12307 1
= 1 7568
refl 7566
law 12310
subst 12309 7566 5 7572 12311
subst 7544 5 7566 12312 1226
+ 17 5118
= 12314 1
+ 17 489
= 12316 7554
spec 5210 51 5211
spec 12317 1 12318
subst 12315 6444 7541 7552 12319
= 12307 25
refl 12293
law 12322
subst 12321 193 489 7610 12323
subst 12308 6443 7541 12320 12324
subst 12308 7541 7 7587 12325
subst 12308 7 7566 12313 12326
mp 12294 12306 12327
mp 12242 12292 12328
mp 89 1226 12329
intro 12330
gen 12331
mp 179 1226 12332
intro 12333
dne 12334
intro 12335
gen 12336
mp 182 12290 12337
intro 12338
spec 9506 1 1226
+ 239 5
= 12341 193
= 1 135
refl 25
law 12344
subst 12343 25 5 1226 12345
subst 2476 5 25 12346 2478
= 12341 1
+ 51 42
s 25
s 135
= 1 12351
= 12351 1
+ 42 51
+ 5 112
+ 12355 51
= 12356 1
+ 1 7545
spec 6445 17 6447
+ 1 7563
+ 5 5962
= 12361 8
refl 12360
law 12363
subst 12362 7563 7545 7978 12364
+ 12355 1
= 12366 5208
spec 22 17 4898
spec 12367 51 12368
subst 12357 12360 12358 12365 12369
subst 12357 12358 12349 12359 12370
s 42
= 1 12356
+ 42 0
s 12374
+ 12355 0
s 12376
= 12377 193
add0 42
law 12379
refl 12375
law 12381
subst 12378 12374 42 12380 12382
addS 42 0
law 12384
subst 12357 12375 12372 12383 12385
refl 12354
law 12387
subst 12373 12354 12372 12386 12388
= 12351 193
spec 3371 1 3372
refl 12350
law 12392
subst 12390 25 42 12391 12393
subst 12353 12372 12354 12389 12394
subst 12353 12354 12349 12371 12395
subst 12352 12350 12349 12396 12393
+ 5754 5
= 12398 1
+ 51 135
= 12400 489
refl 7554
law 12402
subst 12401 25 42 12391 12403
= 12127 12108
spec 6998 17 6999
spec 12405 1 12406
subst 12399 7554 12349 12404 12407
= 12341 13
refl 169
law 12410
subst 12409 168 7545 7993 12411
subst 12348 7553 12349 12408 12412
subst 12348 12349 12350 12397 12413
subst 12342 25 5 12347 12414
mp 170 12340 12415
intro 12416
mp 9508 1226 12417
intro 12418
gen 12419
mp 107 1226 12420
intro 12421
dne 12422
intro 12423
gen 12424
gen 12425
mp 176 12339 12426
intro 12427
spec 130 1 1226
+ 113 5
= 12430 18
= 5679 113
= 3169 112
imp 12432 12433
= 3030 8
= 3029 5
imp 12435 12436
all 12437
spec 40 113 1226
spec 12438 17 12439
spec 12434 5 12440
+ 3169 17
= 12442 1
+ 1 12355
+ 133 5
= 1 12445
= 12445 1
+ 17 127
+ 12448 5
= 12449 1
+ 5 3370
spec 32 112 5226
+ 17 3169
= 12453 25
refl 5208
law 12455
subst 12454 113 3370 12111 12456
+ 12448 1
+ 17 128
= 12458 12459
spec 4855 112 4856
spec 12460 1 12461
subst 12450 5208 12451 12457 12462
subst 12450 12451 12444 12452 12463
= 12445 13
spec 5357 5 5358
refl 159
law 12467
subst 12465 135 12355 12466 12468
subst 12447 12366 12444 12464 12469
subst 12446 159 12444 12470 12468
+ 3370 5
+ 5 127
+ 12473 17
= 12474 1
+ 1 135
+ 5 133
= 12477 8
refl 12476
law 12479
subst 12478 135 12355 12466 12480
+ 12473 1
= 12482 5378
spec 22 112 4898
spec 12483 5 12484
subst 12475 12476 12444 12481 12485
= 12442 42
refl 12430
law 12488
subst 12487 113 3370 12111 12489
subst 12443 12472 12444 12486 12490
subst 12443 12444 159 12471 12491
subst 12443 159 18 1226 12492
mp 12431 12441 12493
mp 114 12429 12494
intro 12495
mp 132 1226 12496
intro 12497
gen 12498
mp 162 1226 12499
intro 12500
dne 12501
intro 12502
gen 12503
gen 12504
gen 12505
mp 167 12428 12506
intro 12507
* 301 112
+ 12509 1
= 12510 146
imp 12511 89
all 12512
imp 12513 89
* 437 127
+ 12515 1
= 12516 12509
imp 12517 89
all 12518
imp 12519 89
+ 1614 5464
+ 12509 12521
= 12522 146
spec 12518 12521 1226
+ 1906 64
+ 12515 12525
= 12526 622
= 1 4738
refl 842
law 12529
subst 12528 842 127 1226 12530
subst 4254 127 842 12531 4256
* 4738 5
+ 1906 12533
+ 12515 12534
* 4738 1
= 12535 12536
= 1 3169
refl 113
law 12539
subst 12538 113 17 1226 12540
subst 1224 17 113 12541 4775
= 12535 1
+ 1614 1062
+ 4781 12544
+ 64 12545
* 842 113
* 4738 3169
= 1 12548
= 12548 1
+ 5 301
* 12551 3370
+ 17 437
* 12553 12473
= 12554 1
+ 64 1614
+ 4781 1062
+ 12556 12557
+ 5614 1906
+ 438 1777
+ 12559 12560
= 12561 1
+ 1614 12557
+ 64 12563
+ 1906 12560
+ 5614 12565
= 12566 5630
+ 1906 4825
+ 438 6983
= 12568 12569
spec 8037 4781 8038
spec 12570 1062 12571
refl 12564
law 12573
subst 12567 12563 12545 12572 12574
+ 12559 1
+ 5614 6983
= 12576 12577
spec 5745 1614 5746
spec 12578 12557 12579
subst 12562 12564 12546 12575 12580
* 5 3370
* 301 3370
+ 12582 12583
* 17 12473
* 437 12473
+ 12585 12586
= 12587 1
+ 12556 12583
+ 12559 12586
= 12590 12576
= 12586 1
+ 5115 12509
+ 5437 12515
= 12594 1
+ 4781 12509
+ 438 12515
= 12597 4825
spec 5444 112 5445
refl 12596
law 12600
subst 12598 12509 1062 12599 12601
+ 1 12515
= 12594 12603
refl 12593
law 12605
subst 12604 5115 4781 5446 12606
subst 12595 12596 12557 12602 12607
* 437 8
+ 5437 5443
= 12609 12610
* 523 8
* 523 5
+ 12613 8181
= 12612 12614
all 12615
spec 74 301 1226
spec 12616 1 12617
spec 12611 112 12618
subst 12592 12593 12557 12608 12619
refl 12589
law 12621
subst 12591 12583 12557 12620 12622
+ 1 12586
= 12587 12624
= 12585 1
+ 59 1614
+ 69 1906
= 12628 7857
refl 12627
law 12630
subst 12629 59 64 7043 12631
spec 4967 1 4968
spec 72 112 12633
subst 12626 12627 12556 12632 12634
refl 12584
law 12636
subst 12625 12582 12556 12635 12637
subst 12588 12589 12558 12623 12638
* 12553 1
+ 70 5443
= 12640 12641
* 135 1
+ 680 59
= 12643 12644
all 12645
spec 80 5 1226
spec 12646 301 12647
spec 12642 3370 12648
subst 12555 12584 12558 12639 12649
subst 12555 12558 12546 12581 12650
* 12551 113
* 12553 3169
= 12653 12640
refl 12652
law 12655
subst 12654 113 3370 12111 12656
* 1 3169
= 12548 12658
spec 5061 5 5062
refl 12547
law 12661
subst 12659 842 12551 12660 12662
subst 12550 12652 12552 12657 12663
subst 12550 12552 12546 12651 12664
subst 12549 12547 12546 12665 12662
+ 4781 1614
+ 64 12667
+ 1062 12668
+ 438 1906
+ 5614 12670
+ 1777 12671
= 12672 1
+ 1062 12667
+ 64 12674
+ 1777 12670
+ 5614 12676
= 12677 5630
= 12676 1
+ 1062 1614
+ 4781 12680
+ 1777 1906
+ 438 12682
= 12683 4825
+ 1777 1
+ 1 1777
= 12685 12686
spec 15 1062 1226
spec 12687 1614 12688
refl 12681
law 12690
subst 12684 12680 12544 12689 12691
+ 1777 4825
+ 438 12685
= 12693 12694
+ 1816 8
+ 1816 1
+ 5 12697
= 12696 12698
all 12699
spec 34 1062 1226
spec 12700 4781 12701
spec 12695 1614 12702
subst 12679 12681 12545 12692 12703
refl 12675
law 12705
subst 12678 12674 12545 12704 12706
+ 1777 5630
+ 5614 12685
= 12708 12709
spec 12700 64 12701
spec 12710 12667 12711
subst 12673 12675 12546 12707 12712
* 842 1
+ 1614 12714
+ 1062 12715
+ 1777 12534
= 12717 12685
= 12534 1
+ 64 4781
+ 1614 12720
+ 5614 438
+ 1906 12722
= 12723 1
+ 1614 4781
+ 64 12725
+ 1906 438
+ 5614 12727
= 12728 5630
spec 7858 4781 7859
refl 12726
law 12731
subst 12729 12725 12667 12730 12732
+ 1906 5630
= 12734 12577
spec 8037 64 8038
spec 12735 4781 12736
subst 12724 12726 12668 12733 12737
= 12534 6983
= 12533 1
* 12551 1
* 12553 5
= 12742 1
+ 59 5115
+ 69 5437
= 12745 1
+ 64 5115
+ 5614 5437
= 12748 5630
refl 12747
law 12750
subst 12749 5115 4781 5446 12751
= 12745 5450
refl 12744
law 12754
subst 12753 59 64 7043 12755
subst 12746 12747 12720 12752 12756
spec 12642 1 12648
subst 12743 12744 12720 12757 12758
= 12533 64
refl 12714
law 12761
subst 12760 842 12551 12660 12762
subst 12740 12741 12720 12759 12763
refl 12715
law 12765
subst 12739 12714 12720 12764 12766
subst 12719 12721 12668 12738 12767
refl 12716
law 12769
subst 12718 12715 12668 12768 12770
+ 1 12534
= 12535 12772
+ 12509 12715
refl 12774
law 12775
subst 12773 12509 1062 12599 12776
subst 12543 12716 12669 12771 12777
subst 12543 12669 12546 12713 12778
subst 12543 12546 12547 12666 12779
subst 12537 113 17 12542 12780
subst 12527 842 127 12532 12781
mp 12523 12524 12782
intro 12783
mp 12520 1226 12784
intro 12785
gen 12786
mp 116 1226 12787
intro 12788
dne 12789
mp 12514 1226 12790
intro 12791
gen 12792
mp 131 1226 12793
intro 12794
dne 12795
intro 12796
intro 12797
gen 12798
gen 12799
gen 12800
gen 12801
mp 158 12508 12802
intro 12803
+ 301 112
+ 12805 1
= 12806 133
imp 12807 89
all 12808
imp 12809 89
+ 437 127
+ 12811 1
= 12812 12805
imp 12813 89
all 12814
imp 12815 89
+ 12805 8
= 12817 133
spec 12814 8 1226
+ 12811 18
= 12820 3370
+ 4738 1
= 12820 12822
= 12820 1
+ 112 301
+ 5 12825
+ 1 12826
+ 842 113
+ 4738 3169
= 1 12829
= 12829 1
+ 12551 3370
+ 12553 12473
= 12833 1
+ 1 12825
+ 5 12835
spec 32 12825 5226
+ 301 3370
+ 5 12838
+ 437 12473
+ 17 12840
= 12841 25
= 12840 1
+ 1 12805
+ 5 12811
= 12845 8
spec 5061 112 5062
refl 12844
law 12848
subst 12846 12805 12825 12847 12849
+ 437 8
+ 5 3091
= 12851 12852
+ 523 8
+ 5 3106
= 12854 12855
all 12856
spec 34 301 1226
spec 12857 1 12858
spec 12853 112 12859
subst 12843 12844 12835 12850 12860
refl 12839
law 12862
subst 12842 12838 12835 12861 12863
+ 12553 1
+ 17 3091
= 12865 12866
spec 4855 301 4856
spec 12867 3370 12868
subst 12834 12839 12836 12864 12869
subst 12834 12836 12827 12837 12870
+ 12551 113
+ 12553 3169
= 12873 12865
refl 12872
law 12875
subst 12874 113 3370 12111 12876
+ 1 3169
= 12829 12878
refl 12828
law 12880
subst 12879 842 12551 12660 12881
subst 12831 12872 12832 12877 12882
subst 12831 12832 12827 12871 12883
subst 12830 12828 12827 12884 12881
+ 12825 13
+ 127 437
+ 12887 4908
= 12888 1
+ 1 12551
+ 112 12890
+ 5 12553
+ 127 12892
= 12893 1
+ 112 12551
+ 1 12895
+ 127 12553
+ 5 12897
= 12898 8
+ 127 25
= 12900 12459
spec 5369 5 5370
spec 12901 301 12902
refl 12896
law 12904
subst 12899 12895 12826 12903 12905
spec 5379 12551 5380
subst 12894 12896 12827 12906 12907
+ 301 13
+ 112 12909
+ 437 4908
+ 127 12911
= 12912 128
= 12911 1
+ 1 842
+ 5 4738
= 12916 8
refl 12915
law 12918
subst 12917 842 12551 12660 12919
spec 12853 5 12859
subst 12914 12915 12890 12920 12921
refl 12910
law 12923
subst 12913 12909 12890 12922 12924
+ 12887 1
+ 127 3091
= 12926 12927
+ 842 1
= 12929 5366
all 12930
spec 23 112 1226
spec 12931 301 12932
spec 12928 13 12933
subst 12889 12910 12891 12925 12934
subst 12889 12891 12827 12908 12935
+ 12825 8
+ 12887 18
= 12938 12926
refl 12937
law 12940
subst 12939 8 13 5168 12941
+ 1 18
= 12820 12943
refl 12817
law 12945
subst 12944 12805 12825 12847 12946
subst 12824 12937 12886 12942 12947
subst 12824 12886 12827 12936 12948
subst 12824 12827 12828 12885 12949
subst 12823 113 17 12542 12950
subst 12821 842 127 12532 12951
mp 12818 12819 12952
intro 12953
mp 12816 1226 12954
intro 12955
gen 12956
mp 116 1226 12957
intro 12958
dne 12959
mp 12810 1226 12960
intro 12961
gen 12962
mp 131 1226 12963
intro 12964
dne 12965
intro 12966
intro 12967
gen 12968
gen 12969
gen 12970
gen 12971
mp 145 12804 12972
intro 12973
= 5377 17
spec 9418 8 1226
+ 301 18
= 12977 1
= 12977 13
= 1 3029
subst 12980 3169 112 1226 3176
refl 112
law 12982
subst 6783 112 3169 12981 12983
+ 1 12473
+ 3029 5
= 1 12986
= 12986 1
+ 3367 5
= 12989 1
+ 5 4902
spec 32 127 5226
+ 17 842
= 12993 25
spec 5133 1 5134
refl 5378
law 12996
subst 12994 128 4902 12995 12997
+ 3367 1
+ 17 3079
= 12999 13000
spec 4855 127 4856
spec 13001 1 13002
subst 12990 5378 12991 12998 13003
subst 12990 12991 12985 12992 13004
= 12986 13
spec 5133 5 5134
refl 5679
law 13008
subst 13006 3169 12473 13007 13009
subst 12988 12482 12985 13005 13010
subst 12987 5679 12985 13011 13009
+ 127 13
+ 301 4908
= 13014 1
+ 5 3029
= 13016 8
refl 12878
law 13018
subst 13017 3169 12473 13007 13019
all 12853
spec 34 127 1226
spec 13021 1 13022
spec 5368 5 13023
subst 13015 12878 12985 13020 13024
= 12977 3079
refl 5377
law 13027
subst 13026 8 13 5168 13028
subst 12978 13013 12985 13025 13029
subst 12978 12985 5679 13012 13030
subst 12979 3169 112 12984 13031
subst 12978 113 17 12542 13032
mp 12975 12976 13033
intro 13034
mp 9420 1226 13035
intro 13036
gen 13037
mp 116 1226 13038
intro 13039
dne 13040
mp 4402 1226 13041
intro 13042
gen 13043
mp 116 1226 13044
intro 13045
dne 13046
intro 13047
intro 13048
gen 13049
gen 13050
gen 13051
mp 126 12974 13052
intro 13053
= 7566 1
spec 106 0 1226
= 7568 1
subst 13057 5 1 1226 7572
mp 13055 13056 13058
intro 13059
intro 13060
gen 13061
gen 13062
mp 111 13054 13063
intro 13064
= 1694 193
spec 100 51 1226
= 1 6
subst 13068 193 489 7610 12269
subst 7596 489 193 13069 7594
mp 13066 13067 13070
intro 13071
gen 13072
mp 103 13065 13073
intro 13074
spec 95 1 1226
spec 3 1 1226
mp 3 13076 13077
intro 13078
gen 13079
mp 98 13075 13080
intro 13081
= 1676 1
spec 90 0 1226
mp 13083 13084 7600
intro 13085
gen 13086
mp 93 13082 13087
intro 13088
* 69 193
* 5 193
* 17 13091
= 13090 13092
imp 84 13093
all 13094
* 59 0
* 1 0
* 5 13097
= 13096 13098
ind 84
* 69 0
= 13101 1
* 5 0
* 17 0
= 13104 70
= 1 13103
mul0 1
law 13107
refl 13097
law 13109
subst 13106 13097 0 13108 13110
refl 13103
law 13112
subst 13105 0 13097 13111 13113
= 1 13104
mul0 5
law 13116
subst 13115 13103 0 13117 13113
subst 9126 13103 13098 13114 13118
mul0 59
law 13120
subst 13102 0 13098 13119 13121
mp 13099 13100 13122
* 735 6
= 13124 1
+ 82 69
* 735 5
+ 13127 735
= 13128 1
+ 83 69
+ 8289 735
= 13131 1
+ 59 5
* 17 13133
+ 69 17
* 112 13135
= 13136 680
* 17 6
= 1 13138
mulS 5 1
law 13140
refl 13091
law 13142
subst 13139 13091 13133 13141 13143
refl 13134
law 13145
subst 13137 13133 13091 13144 13146
= 1 13136
+ 69 1
* 112 13149
+ 8289 680
= 13150 13151
spec 5813 59 5814
spec 13152 5 13153
subst 13148 13134 13130 13154 13146
subst 13132 13134 13092 13147 13155
= 13128 7346
refl 13126
law 13158
subst 13157 82 83 1226 13159
subst 13129 13130 13092 13156 13160
mulS 69 1
law 13162
subst 13125 13126 13092 13161 13163
intro 13164
gen 13165
mp 13095 13123 13166
gen 13167
gen 13168
mp 87 13089 13169
intro 13170
+ 112 17
* 13172 5
= 13173 1
* 1 18
* 5 13172
= 13176 1
+ 6951 64
+ 1614 5614
= 13179 1
+ 70 64
+ 148 5614
+ 148 1
= 13182 13183
spec 66 1 1226
spec 65 5 13185
refl 13181
law 13187
subst 13184 64 59 13186 13188
+ 1 5614
= 13179 13190
spec 65 17 13185
refl 13178
law 13193
subst 13191 6951 70 13192 13194
subst 13180 13181 77 13189 13195
* 5 113
+ 1614 59
= 13197 13198
spec 73 17 5004
spec 13199 5 13200
subst 13177 13178 77 13196 13201
* 13172 1
* 1 13172
= 13203 13204
spec 66 18 1226
spec 13205 1 13206
subst 13174 13175 77 13202 13207
gen 13208
gen 13209
gen 13210
mp 81 13171 13211
intro 13212
* 17 12293
* 17 193
+ 69 13215
= 13214 13216
imp 72 13217
all 13218
* 5 1676
+ 59 13103
= 13220 13221
ind 72
* 17 7566
= 13224 1
= 69 1
+ 59 0
+ 69 0
= 13228 13149
refl 13227
law 13230
subst 13229 0 13103 13118 13231
= 1 13228
add0 59
law 13234
subst 13233 13227 59 13235 13231
subst 13226 13227 13221 13232 13236
= 13224 70
refl 13220
law 13239
subst 13238 1676 1 7600 13240
subst 13225 59 13221 13237 13241
mp 13222 13223 13242
* 112 12307
= 13244 1
* 17 9
s 18
* 112 13247
= 13248 1
+ 68 17
* 112 18
+ 13251 112
= 13252 1
+ 71 17
+ 735 148
+ 13255 112
= 13256 1
+ 70 17
+ 69 13258
+ 148 112
+ 735 13260
+ 735 1
= 13261 13262
* 112 6
= 1 13264
mulS 17 1
law 13266
refl 13215
law 13268
subst 13265 13215 13258 13267 13269
refl 13259
law 13271
subst 13263 13258 13215 13270 13272
+ 13255 1
+ 735 13183
= 13274 13275
+ 5587 5
+ 13277 1
+ 5587 8
= 13278 13279
all 13280
spec 23 69 1226
spec 13281 70 13282
spec 13276 17 13283
subst 13257 13259 13216 13273 13284
= 13252 3370
refl 13250
law 13287
subst 13286 68 71 1226 13288
subst 13253 13254 13216 13285 13289
mulS 17 8
law 13291
subst 13249 13250 13216 13290 13292
= 13244 680
addS 5 1
law 13295
refl 13214
law 13297
subst 13294 12293 9 13296 13298
subst 13245 13246 13216 13293 13299
intro 13300
gen 13301
mp 13219 13243 13302
gen 13303
gen 13304
mp 75 13213 13305
intro 13306
= 13091 10605
imp 65 13308
all 13309
= 13097 48
ind 65
= 13103 1
* 0 5
= 1 13314
spec 49 1 1226
refl 48
law 13317
subst 13315 48 0 13316 13318
subst 13313 0 48 13319 13108
mp 13311 13312 13320
= 13138 1
= 13135 1
+ 64 5
* 6 17
= 1 13325
spec 62 1 1226
spec 61 5 13327
refl 10605
law 13329
subst 13326 10605 13324 13328 13330
= 13135 42
refl 13133
law 13333
subst 13332 59 64 1226 13334
subst 13323 13324 10605 13331 13335
subst 13322 13133 10605 13336 13141
intro 13337
gen 13338
mp 13310 13321 13339
gen 13340
mp 67 13307 13341
intro 13342
* 6 193
+ 13091 193
= 13344 13345
imp 61 13346
all 13347
+ 13097 0
= 10746 13349
ind 61
= 10750 1
+ 13103 0
= 1 13353
add0 13097
law 13355
refl 13349
law 13357
subst 13354 13349 13097 13356 13358
subst 9126 13097 13349 13359 13111
subst 13352 0 13349 13360 10754
mp 13350 13351 13361
* 168 6
= 13363 1
+ 7822 168
= 13365 1
+ 60 6
+ 69 5
+ 13368 168
= 13369 1
+ 60 5
s 13371
+ 13368 17
s 13373
= 13374 1
+ 13133 1
s 13376
+ 13135 5
s 13378
= 13379 1
+ 13133 193
+ 13135 6
= 13382 12295
refl 13381
law 13384
subst 13383 13133 13091 13144 13385
= 1 13382
addS 13133 1
law 13388
subst 13387 13381 13377 13389 13385
subst 13380 13381 13345 13386 13390
= 13374 193
+ 13368 1
+ 13149 5
= 13393 13394
+ 825 1
+ 13262 5
= 13396 13397
all 13398
spec 29 59 1226
spec 13399 1 13400
spec 13395 5 13401
refl 13372
law 13403
subst 13392 13371 13376 13402 13404
subst 13375 13377 13345 13391 13405
addS 60 5
law 13407
subst 13370 13372 13345 13406 13408
= 13365 12299
subst 13410 58 60 1226 10874
subst 13366 13367 13345 13409 13411
mulS 6 1
law 13413
subst 13364 10872 13345 13412 13414
intro 13415
gen 13416
mp 13348 13362 13417
gen 13418
mp 63 13343 13419
intro 13420
* 51 193
= 13422 193
imp 56 13423
all 13424
* 51 0
= 13426 0
ind 56
mul0 51
law 13429
mp 13427 13428 13430
* 51 6
= 13432 1
+ 55 51
+ 418 51
= 13435 1
+ 55 0
s 13437
+ 418 0
s 13439
= 13440 1
s 55
= 419 193
refl 13442
law 13444
subst 13443 55 1 1226 13445
= 13440 193
add0 55
law 13448
refl 13438
law 13450
subst 13447 13437 55 13449 13451
subst 13441 13442 193 13446 13452
addS 55 0
law 13454
subst 13436 13438 193 13453 13455
mulS 51 1
law 13457
subst 13433 13434 193 13456 13458
intro 13459
gen 13460
mp 13425 13431 13461
mp 57 13421 13462
intro 13463
= 4950 1
+ 13097 1
+ 13103 5
= 13467 1
= 13467 13
refl 13466
law 13470
subst 13469 13097 0 13108 13471
subst 13468 2 1 13077 13472
mulS 1 0
law 13474
subst 13465 13466 1 13473 13475
gen 13476
mp 54 13464 13477
intro 13478
* 0 193
= 13480 0
imp 49 13481
all 13482
* 0 0
= 13484 0
ind 49
mul0 0
law 13487
mp 13485 13486 13488
* 0 6
= 13490 1
+ 48 0
+ 13314 0
= 13493 1
add0 48
law 13495
subst 13494 48 0 1226 13496
mulS 0 1
law 13498
subst 13491 13492 0 13497 13499
intro 13500
gen 13501
mp 13483 13489 13502
mp 50 13479 13503
intro 13504
= 113 25
imp 13506 10008
= 128 8
= 127 5
imp 13508 13509
all 13510
spec 40 17 1226
spec 13511 5 13512
spec 13507 1 13513
= 135 1
= 12355 1
spec 14 5 7593
subst 13516 13 8 13517 1226
subst 13515 42 8 13518 12391
mp 36 13514 13519
intro 13520
gen 13521
gen 13522
gen 13523
mp 47 13505 13524
intro 13525
+ 17 193
= 13527 12293
imp 13528 37
imp 38 13529
all 13530
= 7566 1676
imp 13532 104
ind 38
subst 13057 1676 1 7600 1226
subst 1346 7566 1 13535 12312
intro 13536
mp 13533 13534 13537
= 12350 9
inj 25 8
law 13540
+ 112 6
= 13542 1
subst 13543 12293 9 13296 1226
= 1 13542
addS 17 1
law 13546
refl 13527
law 13548
subst 13545 13527 12350 13547 13549
subst 12353 13527 9 13544 13550
mp 13539 13541 13551
mp 36 1226 13552
intro 13553
intro 13554
gen 13555
mp 13531 13538 13556
gen 13557
gen 13558
mp 41 13526 13559
intro 13560
+ 112 18
= 13562 1
+ 13172 5
= 13564 1
+ 4908 1
+ 17 112
+ 13567 1
= 13568 5657
spec 4855 17 4856
spec 13569 1 13570
= 13564 13
spec 3371 5 3372
refl 19
law 13574
subst 13572 18 4908 13573 13575
subst 13565 13566 31 13571 13576
= 1 13564
+ 13172 1
= 13579 5656
spec 5681 5 5682
spec 13580 1 13581
subst 13578 19 20 13582 13575
subst 13563 19 31 13577 13583
gen 13584
gen 13585
gen 13586
mp 35 13561 13587
intro 13588
+ 17 13
+ 135 17
= 1 13591
spec 5681 1 5682
spec 4854 5 13593
refl 26
law 13595
subst 13592 26 13590 13594 13596
= 13562 113
refl 20
law 13599
subst 13598 8 13 5168 13600
subst 13563 13590 26 13597 13601
subst 13565 20 26 13602 13582
gen 13603
gen 13604
gen 13605
mp 30 13589 13606
intro 13607
+ 18 193
+ 17 12293
= 13609 13610
imp 21 13611
all 13612
+ 8 0
+ 5 1676
= 13614 13615
ind 21
+ 18 0
= 13618 1
= 18 25
= 1 7566
refl 1676
law 13622
subst 13621 1676 1 7600 13623
refl 8
law 13625
subst 13620 1 1676 13624 13626
add0 8
law 13628
subst 13619 8 13615 13627 13629
mp 13616 13617 13630
+ 13172 6
= 13632 1
s 19
s 13564
= 13635 1
s 20
s 13562
= 13638 1
+ 17 9
+ 112 13247
= 13641 113
= 1 12307
subst 13643 12293 9 13296 12323
refl 13640
law 13645
subst 13642 9 12293 13644 13646
= 1 13641
addS 17 8
law 13649
subst 13648 13640 13637 13650 13646
subst 13639 13640 13610 13647 13651
= 13635 193
refl 13634
law 13654
subst 13653 19 20 1226 13655
subst 13636 13637 13610 13652 13656
addS 18 1
law 13658
subst 13633 13634 13610 13657 13659
intro 13660
gen 13661
mp 13613 13631 13662
gen 13663
gen 13664
mp 24 13608 13665
intro 13666
= 12293 7536
imp 14 13668
all 13669
= 1676 2
ind 14
+ 0 5
= 1 13673
refl 2
law 13675
subst 13674 2 1 13077 13676
subst 13055 1 2 13677 7600
mp 13671 13672 13678
= 13247 1
s 13
= 1 7539
spec 11 1 1226
spec 10 5 13683
subst 13682 7536 13681 13684 7612
= 13247 193
refl 9
law 13687
subst 13686 8 13 1226 13688
subst 13680 13681 7536 13685 13689
subst 12308 9 7536 13690 13296
intro 13691
gen 13692
mp 13670 13679 13693
gen 13694
mp 16 13667 13695
intro 13696
+ 6 193
s 12293
= 13698 13699
imp 10 13700
all 13701
+ 193 0
= 13703 7597
ind 10
+ 6 0
= 13706 1
subst 12244 1 1676 13624 12269
add0 193
law 13709
subst 13707 193 7597 13708 13710
mp 13704 13705 13711
+ 168 6
= 13713 1
s 7
s 7542
= 13716 1
s 9
s 13247
= 13719 193
refl 13718
law 13721
subst 13720 9 12293 13644 13722
= 13716 193
refl 13715
law 13725
subst 13724 7 9 1226 13726
subst 13717 13718 13699 13723 13727
addS 6 1
law 13729
subst 13714 13715 13699 13728 13730
intro 13731
gen 13732
mp 13702 13712 13733
gen 13734
mp 12 13697 13735
intro 13736
+ 0 193
= 13738 193
imp 3 13739
all 13740
+ 0 0
= 13742 0
ind 3
add0 0
law 13745
mp 13743 13744 13746
+ 0 6
= 13748 1
s 2
s 13673
= 13751 193
refl 13750
law 13753
subst 13752 2 1 1226 13754
addS 0 1
law 13756
subst 13749 13750 193 13755 13757
intro 13758
gen 13759
mp 13741 13747 13760
mp 4 13737 13761"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)))))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n2 = n0)))))) :=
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
