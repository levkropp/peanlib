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
* 0 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
z
s 21
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
+ 12 2
= 41 23
imp 42 6
all 43
imp 44 6
s 25
+ 46 2
* 12 4
s 48
= 47 49
imp 50 6
all 51
imp 52 6
v n4
* 2 49
+ 55 25
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
v n6
* 25 64
s 65
+ 66 2
s 12
* 68 4
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 65
= 54 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 63 83
imp 45 84
all 85
all 86
s 23
* 88 25
s 89
= 11 90
imp 91 6
all 92
imp 93 6
* 2 90
+ 95 4
= 0 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 103 6
imp 87 104
imp 105 6
imp 106 6
imp 40 107
imp 108 6
imp 109 6
all 110
imp 111 6
imp 112 6
all 113
imp 114 6
+ 25 2
= 116 4
imp 117 6
all 118
imp 119 6
imp 115 120
imp 20 121
all 122
all 123
all 124"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
= 1 5
imp 1090 382
all 1127
all 1128
* 127 127
s 1130
+ 1131 1
= 1132 1099
imp 1133 89
all 1134
imp 1135 89
+ 1104 1130
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 357 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
= 386 1099
imp 1157 89
all 1158
imp 1159 89
+ 1104 112
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1160 1166
imp 1167 89
imp 1168 89
imp 1129 1169
imp 1170 89
imp 1171 89
imp 357 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1090 465
all 1181
all 1182
= 224 1099
imp 1184 89
all 1185
imp 1186 89
+ 1104 127
= 17 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 1195 89
imp 1183 1196
imp 1197 89
imp 1198 89
imp 357 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1183 1169
imp 1208 89
imp 1209 89
imp 357 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 104
imp 1207 1219
imp 1090 517
all 1221
all 1222
imp 1223 1196
imp 1224 89
imp 1225 89
imp 357 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1223 1169
imp 1235 89
imp 1236 89
imp 357 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 104
imp 1234 1246
all 1247
* 5 939
s 1249
+ 1250 1
= 1251 368
imp 1252 89
all 1253
imp 1254 89
+ 373 1249
= 127 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 292 1263
imp 500 1264
all 1265
all 1266
imp 1267 572
imp 1268 89
imp 1269 89
imp 357 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1267 536
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 104
imp 1278 1290
all 1291
all 1292
hyp
spec 588 5 1294
spec 1293 341 1295
spec 1248 1 1296
spec 1220 653 1297
mp 1180 1298 1294
spec 1124 5 1294
mp 1156 1299 1300
refl 1
law 1302
subst 1126 1 653 1301 1303
* 17 17
+ 1305 1
= 1306 112
imp 1307 89
all 1308
imp 1309 89
* 168 168
= 386 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
mp 1310 1294 1294
intro 1318
intro 1319
mp 1317 1294 1320
intro 1321
dne 1322
subst 677 653 1 1304 1323
intro 1324
intro 1325
gen 1326
gen 1327
gen 1328
intro 1329
imp 1055 382
all 1331
all 1332
imp 1333 1074
imp 1334 89
imp 1335 89
imp 357 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
* 112 127
s 1345
+ 1346 1
= 1347 1099
imp 1348 89
all 1349
imp 1350 89
+ 1104 1345
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 89
imp 1129 1360
imp 1361 89
imp 1362 89
imp 357 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1344 1371
spec 1018 1 1294
spec 1017 51 1373
spec 1372 1 1374
spec 1085 1 1294
mp 1085 1375 1376
gen 1377
mp 1125 1330 1378
intro 1379
spec 56 1 1294
= 1347 1060
imp 1382 89
all 1383
imp 1384 89
+ 1065 1345
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 1393 89
imp 1333 1394
imp 1395 89
imp 1396 89
imp 357 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 410 1405
spec 1017 0 1373
spec 1406 51 1407
spec 1050 1 1294
mp 1050 1408 1409
subst 1344 55 1 1381 1410
gen 1411
mp 1086 1380 1412
intro 1413
= 51 350
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 348 1419
imp 1420 89
= 51 285
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 283 1426
imp 1427 89
* 5 127
s 1429
+ 1430 1
= 1431 368
imp 1432 89
all 1433
imp 1434 89
+ 373 1429
= 51 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1428 1443
imp 361 1444
all 1445
all 1446
imp 1421 89
imp 1447 1448
imp 1449 89
imp 1450 89
imp 1421 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
spec 1048 51 1294
* 51 51
s 1458
= 342 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 51
= 51 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
* 168 51
s 1473
= 7 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 5
= 51 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
* 5 112
s 1488
+ 1489 1
* 366 51
s 1491
= 1490 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 1488
= 51 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
imp 1487 1505
imp 361 1506
all 1507
all 1508
imp 1472 89
imp 1509 1510
imp 1511 89
imp 1512 89
imp 1472 1513
imp 1514 89
spec 1454 51 1294
+ 341 0
= 1517 1459
spec 1461 0 1294
= 1517 1
+ 51 51
= 1 1459
= 1459 1
= 1 1521
= 1521 1
+ 51 0
s 1526
= 1527 193
add0 51
law 1529
refl 1527
law 1531
subst 1528 1526 51 1530 1532
addS 51 0
law 1534
subst 1525 1527 341 1533 1535
refl 1521
law 1537
subst 1524 1521 341 1536 1538
= 1459 193
spec 56 51 1294
refl 1459
law 1542
subst 1540 1458 51 1541 1543
subst 1523 341 1521 1539 1544
subst 1522 1459 1521 1545 1543
+ 1521 0
add0 1521
law 1548
+ 1 0
= 1517 1550
refl 1517
law 1552
subst 1551 341 1521 1539 1553
subst 1520 1547 1521 1549 1554
subst 1520 1521 1459 1546 1555
mp 1518 1519 1556
intro 1557
mp 1463 1294 1558
* 0 1459
+ 1560 51
= 51 1561
spec 1467 0 1294
= 1 1561
= 1561 1
+ 0 51
spec 3 51 1294
+ 1 51
= 1561 1568
= 1560 1
* 0 1521
spec 49 1521 1294
= 1560 48
refl 1560
law 1574
subst 1573 1459 1521 1545 1575
subst 1570 1571 0 1572 1576
refl 1561
law 1578
subst 1569 1560 0 1577 1579
subst 1565 1566 51 1567 1580
subst 1564 1561 51 1581 1579
mp 1562 1563 1582
intro 1583
mp 1469 1559 1584
intro 1585
mp 1472 1294 1586
= 169 17
imp 1588 89
all 1589
imp 1590 89
spec 181 5 1294
= 2 17
imp 1593 89
all 1594
imp 1595 89
= 386 0
imp 1597 89
all 1598
imp 1599 89
= 386 5
imp 1601 89
all 1602
imp 1603 89
imp 97 1604
imp 1600 1605
= 224 17
imp 1607 89
all 1608
imp 1609 89
= 224 5
imp 1611 89
all 1612
imp 1613 89
imp 108 1614
imp 1610 1615
all 1616
spec 125 6 1294
spec 1617 0 1618
spec 1606 5 1619
mp 361 1620 1294
spec 97 5 1294
mp 1596 1621 1622
mp 1591 1592 1623
intro 1624
dne 1625
intro 1626
intro 1627
gen 1628
gen 1629
mp 1509 1294 1630
mp 1472 1631 1586
intro 1632
mp 1512 1587 1633
intro 1634
mp 1515 1516 1635
intro 1636
mp 1456 1457 1637
intro 1638
gen 1639
mp 1051 1414 1640
intro 1641
s 449
= 169 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 517
all 1648
all 1649
* 127 362
s 1651
+ 1652 1
s 226
* 1654 5
s 1655
= 1653 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 1651
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1650 1670
imp 1671 89
imp 1672 89
imp 357 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
s 501
= 169 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 1264
all 1687
all 1688
* 225 449
s 1690
+ 1691 1
s 444
* 1693 5
s 1694
= 1692 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 1690
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 89
imp 1689 1709
imp 1710 89
imp 1711 89
imp 357 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 7 690
imp 1721 89
all 1722
imp 1723 89
* 1 690
+ 1725 5
= 362 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1733 292
imp 1686 1734
all 1735
all 1736
imp 1737 89
imp 1708 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
s 1643
* 1746 5
s 1747
= 386 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 112
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
s 939
= 169 1762
imp 1763 89
all 1764
imp 1765 89
imp 820 292
imp 1766 1767
all 1768
all 1769
imp 1770 89
imp 1761 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
* 17 127
= 939 908
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 906 1785
imp 1786 89
imp 1787 292
imp 900 1788
all 1789
all 1790
imp 1791 89
imp 896 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
all 1800
all 1801
spec 931 5 1294
spec 1802 1 1803
spec 929 246 1804
spec 1779 1780 1805
v n10
* 5 1807
s 1808
+ 1809 1
= 1810 368
imp 1811 89
all 1812
imp 1813 89
+ 373 1808
= 127 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 292 1822
imp 1766 1823
all 1824
all 1825
* 362 501
s 1827
+ 1828 1
= 1829 1748
imp 1830 89
all 1831
imp 1832 89
+ 1753 1827
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1826 1842
imp 1843 89
imp 1844 89
imp 357 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
s 1807
= 169 1854
imp 1855 89
all 1856
imp 1857 89
v n11
* 5 1859
s 1860
+ 1861 1
= 1862 368
imp 1863 89
all 1864
imp 1865 89
+ 373 1860
= 127 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 292 1874
imp 1858 1875
all 1876
all 1877
* 449 939
s 1879
+ 1880 1
s 1682
* 1882 5
s 1883
= 1881 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 1879
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1878 1898
imp 1899 89
imp 1900 89
imp 357 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
= 112 350
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 348 1914
imp 1915 89
= 225 285
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 283 1921
imp 1922 89
= 225 1815
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1814 1928
imp 1929 89
imp 1923 1930
imp 1766 1931
all 1932
all 1933
= 112 1834
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1833 1939
imp 1940 89
imp 1941 89
imp 1934 1942
imp 1943 89
imp 1944 89
imp 1916 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
spec 1907 5 1294
spec 1948 1 1294
* 51 112
s 1953
= 342 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 51
= 127 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
= 415 444
imp 1968 89
all 1969
imp 1970 89
= 415 1643
imp 1972 89
all 1973
imp 1974 89
* 51 127
s 1976
= 7 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 5
= 225 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
* 51 17
s 1991
= 7 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 5
= 112 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
imp 1990 2005
imp 1975 2006
spec 1736 0 1294
spec 2007 51 2008
spec 419 225 1294
mp 1971 2009 2010
mp 1967 2011 1294
mp 357 1294 2012
= 5 449
imp 2014 89
= 169 501
imp 2016 89
all 2017
imp 2018 89
* 366 225
s 2020
= 1251 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 1249
= 362 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
+ 366 1
= 2035 1682
imp 2036 89
all 2037
imp 2038 89
s 246
+ 2040 1
= 2041 1762
imp 2042 89
all 2043
imp 2044 89
* 2040 362
s 2046
= 7 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 5
= 449 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
* 2040 127
s 2061
= 7 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 5
= 225 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2060 2075
imp 2045 2076
* 1 501
imp 915 1733
imp 1858 2079
all 2080
spec 2081 6 1294
spec 2077 2078 2082
= 2041 6
imp 2084 89
all 2085
imp 2086 89
imp 1604 2087
spec 175 6 1294
spec 2088 449 2089
mp 2019 2090 1294
mp 2039 2083 2091
= 386 939
imp 2093 89
all 2094
imp 2095 89
* 246 362
s 2097
= 7 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 5
= 449 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
= 1810 2047
imp 2112 89
all 2113
imp 2114 89
+ 2052 1808
= 449 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2111 2123
imp 2096 2124
= 169 1807
imp 2126 89
all 2127
imp 2128 89
* 366 449
s 2130
= 1862 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 1860
= 501 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 915 2144
imp 2129 2145
all 2146
spec 2147 5 1294
spec 2125 1 2148
mp 2019 2149 1294
all 2081
s 1859
= 169 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 949
all 2157
all 2158
= 386 1762
imp 2160 89
all 2161
imp 2162 89
imp 333 2111
imp 2163 2164
imp 2159 2165
v n12
s 2167
= 169 2168
imp 2169 89
all 2170
imp 2171 89
* 168 939
s 2173
= 7 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 5
= 1807 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
imp 2187 915
imp 2172 2188
all 2189
all 2190
imp 1733 915
imp 1858 2192
imp 2191 2193
all 2194
* 168 1807
s 2196
= 7 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 5
= 1859 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
imp 2210 948
imp 805 2211
all 2212
all 2213
imp 820 948
imp 956 2215
imp 2214 2216
all 2217
all 2218
* 168 1859
s 2220
= 7 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 5
= 2167 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
= 1807 813
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 811 2239
imp 2240 89
imp 2234 2241
imp 805 2242
all 2243
all 2244
= 501 861
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 859 2250
imp 2251 89
imp 2252 2187
imp 956 2253
imp 2245 2254
all 2255
all 2256
all 2257
* 168 2167
s 2259
= 7 2260
imp 2261 89
all 2262
imp 2263 89
v n13
* 1 2260
+ 2266 5
= 2265 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2264 2272
imp 2273 89
imp 2274 820
imp 805 2275
all 2276
all 2277
imp 963 2210
imp 956 2279
imp 2278 2280
all 2281
all 2282
all 2283
all 2284
v n14
= 2286 941
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 938 2291
imp 2292 89
imp 2293 820
imp 805 2294
all 2295
all 2296
= 2167 813
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 811 2302
imp 2303 89
imp 963 2304
imp 956 2305
imp 2297 2306
all 2307
all 2308
all 2309
all 2310
all 2311
spec 972 225 1294
spec 2312 127 2313
spec 2285 112 2314
spec 2258 17 2315
spec 2219 1643 2316
spec 2195 5 2317
spec 2166 1 2318
mp 2151 2319 1294
mp 1686 2320 1294
mp 292 2321 1294
mp 1733 2150 2322
mp 2034 2092 2323
intro 2324
= 25 501
imp 2326 89
all 2327
imp 2328 89
= 17 1
imp 2330 89
imp 2331 1604
imp 121 2332
spec 210 5 1294
spec 2333 449 2334
= 386 6
imp 2336 89
all 2337
imp 2338 89
imp 2339 121
spec 620 5 1294
spec 2340 449 2341
mp 1686 2342 1294
mp 2329 2335 2343
mp 2015 2344 1294
mp 2019 2325 2345
mp 1263 1294 2346
intro 2347
* 17 1807
s 2349
+ 2350 1
s 6
* 2352 127
s 2353
= 2351 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 2349
= 225 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
= 1 17
refl 5
law 2369
subst 2368 5 449 1294 2370
s 1762
* 2372 127
s 2373
= 1810 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 1808
= 225 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
* 1682 112
s 2388
= 7 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 5
= 127 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
+ 1643 1
= 2403 2389
imp 2404 89
all 2405
imp 2406 89
+ 2394 449
= 127 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
+ 1682 1
* 1762 127
s 2417
= 2416 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 501
= 225 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
= 7 2418
imp 2432 89
all 2433
imp 2434 89
+ 2423 5
= 225 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
= 449 1
imp 2443 2444
imp 2431 2445
* 1854 225
s 2447
= 169 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 17
= 362 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 7 2448
imp 2462 89
all 2463
imp 2464 89
+ 2453 5
= 362 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 104
imp 2461 2474
all 2475
= 169 2098
imp 2477 89
all 2478
imp 2479 89
+ 2103 17
= 449 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2111 104
imp 2488 2489
all 2490
all 2491
= 501 314
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 312 2497
imp 2498 89
= 501 326
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 325 2504
imp 2505 89
imp 2506 104
imp 2499 2507
all 2508
all 2509
all 2510
spec 339 112 1294
spec 2511 17 2512
spec 2492 449 2513
spec 2476 362 2514
spec 2446 1 2515
* 1682 225
s 2517
= 2403 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 449
= 362 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
= 2416 1682
imp 2532 89
all 2533
imp 2534 89
+ 1762 1
= 2536 1762
imp 2537 89
all 2538
imp 2539 89
* 1762 362
s 2541
= 7 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 5
= 449 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 2443
imp 2540 2556
spec 2081 449 1294
spec 2557 362 2558
spec 92 1643 1294
mp 2535 2559 2560
mp 2531 2561 1294
mp 2415 2516 2562
= 169 734
imp 2564 89
all 2565
imp 2566 89
* 1 734
+ 2568 17
= 225 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
subst 2576 5 449 1294 1294
mp 2402 2563 2577
subst 2387 362 1 2578 1294
subst 2367 449 5 2371 2579
mp 1263 1294 2580
intro 2581
mp 2015 2348 2582
intro 2583
dne 2584
intro 2585
intro 2586
gen 2587
gen 2588
mp 1689 1294 2589
mp 1708 2590 1294
intro 2591
mp 1711 2013 2592
intro 2593
mp 1714 1952 2594
intro 2595
mp 1950 1951 2596
intro 2597
intro 2598
mp 1737 1294 1294
intro 2600
intro 2601
mp 1739 1294 2602
intro 2603
dne 2604
mp 1737 2599 2605
intro 2606
mp 1708 1294 1294
intro 2608
intro 2609
mp 1739 1294 2610
intro 2611
dne 2612
mp 1708 2607 2613
intro 2614
mp 1740 2615 1294
mp 1909 1294 2616
intro 2617
gen 2618
mp 1742 1294 2619
intro 2620
dne 2621
mp 1853 1294 2622
intro 2623
gen 2624
mp 1745 1806 2625
intro 2626
dne 2627
intro 2628
mp 896 1294 1294
intro 2630
intro 2631
mp 978 1294 2632
intro 2633
dne 2634
mp 896 2629 2635
intro 2636
mp 976 1294 1294
intro 2638
intro 2639
mp 978 1294 2640
intro 2641
dne 2642
mp 976 2637 2643
intro 2644
mp 979 1294 1294
intro 2646
intro 2647
mp 981 1294 2648
intro 2649
dne 2650
mp 979 2645 2651
intro 2652
mp 357 1294 1294
intro 2654
intro 2655
mp 981 1294 2656
intro 2657
dne 2658
mp 357 2653 2659
intro 2660
mp 982 2661 1294
mp 1720 1294 2662
intro 2663
gen 2664
mp 984 1294 2665
intro 2666
dne 2667
mp 1681 1294 2668
intro 2669
gen 2670
mp 987 1294 2671
intro 2672
dne 2673
intro 2674
gen 2675
gen 2676
gen 2677
mp 1019 1642 2678
intro 2679
* 246 449
s 2681
= 7 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 5
= 501 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 89
all 2696
imp 948 89
all 2698
imp 2699 89
= 1807 285
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 283 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
all 2710
spec 442 362 1294
spec 2711 225 2712
spec 2700 5 2713
= 169 2682
imp 2715 89
all 2716
imp 2717 89
+ 2687 17
= 501 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
* 223 501
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 939 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
= 169 693
imp 2742 89
all 2743
imp 2744 89
* 1 693
+ 2746 17
= 362 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
= 7 693
imp 2755 89
all 2756
imp 2757 89
+ 2746 5
= 362 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
* 223 362
s 2767
= 169 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 17
= 449 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
= 7 2768
imp 2782 89
all 2783
imp 2784 89
+ 2773 5
= 449 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 104
imp 2781 2794
* 226 449
s 2796
= 169 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 17
= 501 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
= 7 2797
imp 2811 89
all 2812
imp 2813 89
+ 2802 5
= 501 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 2822 104
imp 2810 2823
all 2824
* 246 501
s 2826
= 169 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 17
= 939 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
= 7 2827
imp 2841 89
all 2842
imp 2843 89
+ 2832 5
= 939 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
imp 2852 104
imp 2840 2853
all 2854
all 2855
= 1807 314
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 312 2861
imp 2862 89
= 1807 326
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 325 2868
imp 2869 89
imp 2870 104
imp 2863 2871
all 2872
all 2873
all 2874
spec 339 225 1294
spec 2875 127 2876
spec 2856 17 2877
spec 2825 1 2878
spec 2795 5 2879
= 386 127
imp 2881 89
all 2882
imp 2883 89
= 224 225
imp 2885 89
all 2886
imp 2887 89
imp 2741 2793
imp 2888 2889
imp 900 2188
all 2891
spec 2892 17 1294
spec 2890 1 2893
mp 2884 2894 1294
mp 2695 2895 1294
mp 2766 2880 2896
mp 2754 2897 1294
subst 2741 1 5 2898 1294
mp 2726 1294 2899
intro 2900
gen 2901
mp 2697 2714 2902
intro 2903
dne 2904
intro 2905
intro 2906
intro 2907
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 973 2680 2915
intro 2916
imp 677 636
imp 597 2918
all 2919
+ 225 17
+ 2921 1
= 2922 5
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 597 2930
imp 2931 89
imp 2932 89
all 2933
+ 362 112
+ 2935 1
= 2936 5
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 639 2941
imp 2942 89
imp 2943 89
imp 597 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
spec 649 113 1294
spec 2949 5 2950
imp 948 292
imp 500 2952
all 2953
all 2954
imp 2955 89
imp 571 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 915 868
imp 900 2965
all 2966
all 2967
imp 2968 89
all 2969
+ 225 1
= 2971 5
imp 2972 89
all 2973
imp 2974 89
= 8 225
imp 2976 89
all 2977
imp 2978 89
imp 2979 636
imp 597 2980
all 2981
+ 362 1
= 2983 5
imp 2984 89
all 2985
imp 2986 89
imp 948 868
imp 500 2988
all 2989
all 2990
imp 2991 89
all 2992
imp 2993 89
imp 2987 2994
imp 2982 2995
imp 597 2996
+ 449 1
= 2998 5
imp 2999 89
all 3000
imp 3001 89
imp 2187 868
imp 805 3003
all 3004
all 3005
imp 3006 89
all 3007
imp 3008 89
imp 3002 3009
imp 639 3010
imp 597 3011
all 3012
+ 501 1
= 3014 5
imp 3015 89
all 3016
imp 3017 89
= 1859 813
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 811 3023
imp 3024 89
imp 3025 868
imp 805 3026
all 3027
all 3028
imp 3029 89
all 3030
imp 3031 89
imp 3018 3032
imp 639 3033
imp 597 3034
all 3035
all 3036
spec 881 127 1294
spec 3037 112 3038
spec 3013 17 3039
spec 2997 1 3040
mp 597 3041 1294
mp 2920 3042 1294
= 2971 2921
imp 3044 89
all 3045
imp 3046 89
= 2983 2935
imp 3048 89
all 3049
imp 3050 89
imp 2940 2987
imp 3051 3052
= 2998 17
imp 3054 89
all 3055
imp 3056 89
imp 108 3002
imp 3057 3058
all 3059
+ 127 5
spec 125 127 1294
spec 3060 3061 3062
spec 3053 1 3063
= 3061 3061
spec 3045 5 1294
refl 3061
law 3067
mp 3065 3066 3068
intro 3069
mp 3047 3064 3070
mp 2926 3071 1294
mp 2975 3043 3072
+ 226 1
* 444 5
s 3075
= 3074 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 225
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 2187 292
imp 2019 3090
all 3091
all 3092
imp 3093 89
imp 3089 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
* 226 112
s 3103
= 224 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 127
= 5 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
= 127 1726
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 1724 3122
imp 3123 89
= 112 1726
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 1724 3129
imp 3130 89
imp 3124 3131
imp 500 3132
all 3133
all 3134
imp 3135 89
imp 3117 3136
imp 3137 89
imp 3138 89
all 3139
imp 2979 725
imp 597 3141
all 3142
= 8 362
imp 3144 89
all 3145
imp 3146 89
imp 3147 791
imp 597 3148
all 3149
* 444 127
s 3151
= 169 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 17
= 5 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
= 225 813
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 811 3170
imp 3171 89
imp 3172 827
imp 2019 3173
all 3174
all 3175
imp 3176 89
imp 3165 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 632 3182
imp 3150 3183
imp 787 3184
imp 632 681
imp 597 3186
all 3187
= 5 2747
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 2745 3193
imp 3194 89
= 362 908
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 906 3200
imp 3201 89
= 112 908
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 906 3207
imp 3208 89
imp 3202 3209
imp 805 3210
all 3211
all 3212
imp 3213 89
imp 3195 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 677 3219
imp 3188 3220
imp 673 3221
all 3222
spec 843 1 1294
spec 842 5 3224
spec 3223 112 3225
spec 3185 17 3226
mp 593 3227 1294
mp 3143 3228 1294
= 2936 17
imp 3230 89
all 3231
imp 3232 89
= 113 2935
imp 3234 89
all 3235
imp 3236 89
+ 449 127
= 128 3238
imp 3239 89
all 3240
imp 3241 89
+ 3238 1
= 3243 5
imp 3244 89
all 3245
imp 3246 89
imp 3247 853
imp 3242 3248
= 2971 17
imp 3250 89
all 3251
imp 3252 89
imp 108 2975
imp 3253 3254
all 3255
spec 125 17 1294
spec 3256 2921 3257
spec 3249 5 3258
+ 17 225
= 3260 2921
spec 3235 225 1294
+ 1 112
= 113 3263
spec 15 17 1294
spec 3264 225 3265
mp 3261 3262 3266
intro 3267
mp 3237 3259 3268
mp 3233 3269 1294
mp 117 3229 3270
+ 444 1
* 1643 5
s 3273
= 3272 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 362
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
= 169 939
imp 3288 89
all 3289
imp 3290 89
imp 2210 292
imp 3291 3292
all 3293
all 3294
imp 3295 89
imp 3287 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
spec 3302 1 1294
imp 948 3131
imp 500 3306
all 3307
all 3308
imp 3309 89
imp 3117 3310
imp 3311 89
spec 3097 17 1294
mp 3117 1294 1294
= 386 501
imp 3315 89
all 3316
imp 3317 89
= 225 2104
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 2102 3323
imp 3324 89
= 127 2104
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 2102 3330
imp 3331 89
imp 3325 3332
imp 3318 3333
= 225 908
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 906 3339
imp 3340 89
imp 3202 3341
imp 3291 3342
all 3343
spec 3344 5 1294
spec 3334 1 3345
mp 500 3346 1294
* 246 939
s 3348
= 7 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 5
= 1807 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
imp 3362 3325
imp 3318 3363
imp 2210 3202
imp 3291 3365
all 3366
spec 3367 5 1294
spec 3364 1 3368
mp 500 3369 1294
mp 948 3370 1294
mp 3124 3347 3371
intro 3372
intro 3373
gen 3374
gen 3375
mp 3309 3314 3376
intro 3377
mp 3312 3313 3378
intro 3379
mp 3099 3305 3380
intro 3381
intro 3382
mp 3135 1294 1294
intro 3384
intro 3385
mp 3137 1294 3386
intro 3387
dne 3388
mp 3135 3383 3389
intro 3390
intro 3314
intro 3392
mp 3137 1294 3393
intro 3394
dne 3395
mp 3117 3391 3396
intro 3397
mp 3138 3398 1294
mp 3304 1294 3399
intro 3400
gen 3401
mp 3140 3271 3402
intro 3403
dne 3404
mp 3102 1294 3405
intro 3406
gen 3407
mp 2970 3073 3408
intro 3409
dne 3410
intro 3411
mp 2926 1294 1294
intro 3413
intro 3414
mp 2928 1294 3415
intro 3416
dne 3417
mp 2926 3412 3418
intro 3419
mp 2920 1294 1294
intro 3421
intro 3422
mp 2928 1294 3423
intro 3424
dne 3425
mp 2920 3420 3426
intro 3427
mp 2929 1294 1294
intro 3429
intro 3430
mp 2931 1294 3431
intro 3432
dne 3433
mp 2929 3428 3434
intro 3435
mp 597 1294 1294
intro 3437
intro 3438
mp 2931 1294 3439
intro 3440
dne 3441
mp 597 3436 3442
intro 3443
mp 2932 3444 1294
mp 2964 1294 3445
intro 3446
gen 3447
mp 2934 2951 3448
intro 3449
dne 3450
gen 3451
gen 3452
gen 3453
gen 3454
mp 932 2917 3455
intro 3456
= 169 127
imp 3458 89
all 3459
imp 3460 89
imp 915 3131
imp 3461 3462
all 3463
all 3464
imp 3465 89
all 3466
imp 3467 89
imp 632 3468
all 3469
= 25 17
imp 3471 89
all 3472
imp 3473 89
spec 3469 5 1294
spec 92 5 1294
mp 3474 3475 3476
intro 3477
= 169 223
imp 3479 89
all 3480
imp 3481 89
imp 3482 3462
all 3483
all 3484
imp 3485 89
all 3486
imp 3487 89
imp 732 3488
imp 3469 3489
all 3490
imp 361 869
all 3492
all 3493
imp 3494 89
all 3495
imp 3496 89
imp 1596 3497
ind 3469
= 0 285
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 283 3504
imp 3505 89
imp 1733 3506
imp 361 3507
all 3508
all 3509
spec 3495 0 1294
mp 3510 3511 1630
intro 3512
intro 3513
mp 3498 3499 3514
mp 632 1294 1294
= 169 226
imp 3517 89
all 3518
imp 3519 89
imp 948 827
imp 3520 3521
all 3522
all 3523
imp 3524 89
all 3525
imp 3526 89
imp 2111 89
all 3528
imp 915 89
all 3530
imp 3531 89
= 939 285
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 283 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
all 3542
spec 442 225 1294
spec 3543 127 3544
spec 3532 5 3545
imp 2187 3209
imp 448 3547
all 3548
all 3549
imp 3550 89
all 3551
imp 3552 89
* 223 225
s 3554
= 169 3555
imp 3556 89
all 3557
imp 3558 89
* 1 3555
+ 3560 17
= 5 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3559 3566
imp 3567 89
imp 3341 3209
imp 900 3569
all 3570
all 3571
imp 3572 89
imp 3568 3573
imp 3574 89
imp 3575 89
all 3576
= 415 225
imp 3578 89
all 3579
imp 3580 89
= 59 362
imp 3582 89
all 3583
imp 3584 89
imp 2979 3585
imp 597 3586
all 3587
* 226 362
s 3589
= 169 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 17
= 5 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
= 362 941
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 938 3608
imp 3609 89
= 112 941
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 938 3615
imp 3616 89
imp 3610 3617
imp 500 3618
all 3619
all 3620
imp 3621 89
imp 3603 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 2979 3627
imp 3588 3628
imp 3581 3629
= 415 362
imp 3631 89
all 3632
imp 3633 89
= 59 449
imp 3635 89
all 3636
imp 3637 89
imp 632 3638
imp 597 3639
all 3640
= 5 2719
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 2718 3646
imp 3647 89
= 449 2180
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 2178 3653
imp 3654 89
= 112 2180
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 2178 3660
imp 3661 89
imp 3655 3662
imp 805 3663
all 3664
all 3665
imp 3666 89
imp 3648 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3147 3672
imp 3641 3673
imp 3634 3674
all 3675
= 501 813
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 811 3681
imp 3682 89
imp 3683 827
imp 805 3684
all 3685
all 3686
imp 3687 89
imp 801 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 632 3693
imp 794 3694
imp 787 3695
all 3696
all 3697
spec 843 5 1294
spec 3698 112 3699
spec 3676 17 3700
spec 3630 1 3701
mp 673 3702 1294
= 8 449
imp 3704 89
all 3705
imp 3706 89
imp 3707 3585
imp 597 3708
spec 3709 1 1294
mp 597 3710 1294
= 128 362
imp 3712 89
all 3713
imp 3714 89
= 25 225
imp 3716 89
all 3717
imp 3718 89
imp 2975 108
imp 3719 3720
spec 125 1 1294
spec 124 112 3722
spec 3721 225 3723
mp 677 3724 1294
mp 3715 3725 1294
mp 3147 3711 3726
intro 3727
intro 3728
gen 3729
mp 684 3703 3730
= 2998 127
imp 3732 89
all 3733
imp 3734 89
imp 3018 108
imp 2329 3736
spec 124 362 3722
spec 3737 112 3738
* 223 449
s 3740
= 7 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 5
= 501 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
= 8 501
imp 3755 89
all 3756
imp 3757 89
imp 3754 3758
= 8 939
imp 3760 89
all 3761
imp 3762 89
imp 948 3763
all 3764
= 8 1807
imp 3766 89
all 3767
imp 3768 89
imp 2707 3769
all 3770
all 3771
spec 848 362 1294
spec 3772 225 3773
spec 3765 17 3774
spec 3759 1 3775
mp 2111 3776 1294
mp 3707 3739 3777
mp 3735 3778 1294
mp 677 3731 3779
imp 2210 3617
imp 1647 3781
all 3782
all 3783
imp 3784 89
all 3785
imp 3786 89
spec 3785 1 1294
= 5 225
imp 3789 89
= 386 449
imp 3791 89
all 3792
imp 3793 89
= 362 2845
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 2844 3799
imp 3800 89
= 127 2845
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 2844 3806
imp 3807 89
imp 3801 3808
imp 3794 3809
= 225 2180
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 2178 3815
imp 3816 89
imp 3655 3817
imp 2019 3818
all 3819
spec 3820 5 1294
spec 3810 1 3821
mp 900 3822 1294
* 246 1807
s 3824
= 7 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 5
= 1859 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
imp 3838 3801
imp 3794 3839
imp 2234 3655
imp 2019 3841
all 3842
spec 3843 5 1294
spec 3840 1 3844
mp 900 3845 1294
mp 2187 3846 1294
mp 3341 3823 3847
intro 3848
= 25 362
imp 3850 89
all 3851
imp 3852 89
spec 2333 225 2334
spec 2340 225 2341
mp 448 3855 1294
mp 3853 3854 3856
mp 3790 3857 1294
mp 900 3849 3858
mp 3209 1294 3859
intro 3860
* 6 501
s 3862
= 169 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 17
= 127 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
subst 2368 5 225 1294 2370
* 444 939
s 3878
= 7 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 5
= 1807 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
* 1643 501
s 3893
= 7 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 5
= 127 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
= 224 3879
imp 3908 89
all 3909
imp 3910 89
+ 3884 127
= 1807 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3911 3917
imp 3918 89
* 1643 1807
s 3920
= 3074 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 225
= 1859 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
= 7 3921
imp 3935 89
all 3936
imp 3937 89
+ 3926 5
= 1859 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
= 127 1
imp 3946 3947
imp 3934 3948
* 1682 1859
s 3950
= 169 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 17
= 2167 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
= 7 3951
imp 3965 89
all 3966
imp 3967 89
+ 3956 5
= 2167 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 104
imp 3964 3977
all 3978
* 246 2167
s 3980
= 169 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 17
= 2265 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
= 7 3981
imp 3995 89
all 3996
imp 3997 89
+ 3986 5
= 2265 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 4006 104
imp 3994 4007
all 4008
all 4009
= 2286 314
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 312 4015
imp 4016 89
= 2286 326
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 325 4022
imp 4023 89
imp 4024 104
imp 4017 4025
all 4026
all 4027
all 4028
spec 339 939 1294
spec 4029 501 4030
spec 4010 225 4031
spec 3979 112 4032
spec 3949 1 4033
mp 3919 4034 1294
mp 3892 4035 1294
subst 3907 112 1 4036 1294
intro 4037
* 6 1807
s 4039
= 169 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 17
= 1859 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
= 1 362
refl 225
law 4055
subst 4054 225 5 3877 4056
subst 4053 5 225 4057 1294
mp 3892 4038 4058
subst 3876 225 5 3877 4059
mp 3209 1294 4060
intro 4061
mp 3790 3861 4062
intro 4063
dne 4064
intro 4065
intro 4066
gen 4067
gen 4068
mp 3550 3788 4069
intro 4070
intro 4071
mp 3572 1294 1294
intro 4073
intro 4074
mp 3574 1294 4075
intro 4076
dne 4077
mp 3572 4072 4078
intro 4079
mp 3568 1294 1294
intro 4081
intro 4082
mp 3574 1294 4083
intro 4084
dne 4085
mp 3568 4080 4086
intro 4087
mp 3575 4088 1294
mp 3787 1294 4089
intro 4090
gen 4091
mp 3577 3780 4092
intro 4093
dne 4094
mp 3553 1294 4095
intro 4096
gen 4097
mp 3529 3546 4098
intro 4099
dne 4100
mp 3527 1294 4101
intro 4102
gen 4103
mp 3467 3516 4104
intro 4105
dne 4106
intro 4107
= 25 168
imp 4109 89
all 4110
imp 4111 89
imp 186 108
imp 4112 4113
spec 124 193 3722
spec 4114 17 4115
spec 102 1 1294
mp 102 4116 4117
mp 732 4118 1294
mp 632 4108 4119
intro 4120
intro 4121
gen 4122
mp 3491 3515 4123
mp 3470 3478 4124
intro 4125
intro 4126
intro 4127
gen 4128
gen 4129
gen 4130
gen 4131
mp 882 3457 4132
intro 4133
mp 289 1294 1294
intro 4135
intro 4136
mp 291 1294 4137
intro 4138
dne 4139
+ 5 284
= 4141 127
spec 3717 284 1294
* 5 308
+ 17 4144
= 4145 1
= 1 225
refl 127
law 4148
subst 4147 127 285 1294 4149
= 25 42
spec 15 5 1294
spec 4151 284 4152
subst 4146 285 127 4150 4153
mp 4142 4143 4154
intro 4155
mp 3719 1294 4156
intro 4157
gen 4158
mp 288 4140 4159
intro 4160
dne 4161
intro 4162
gen 4163
gen 4164
gen 4165
gen 4166
mp 849 4134 4167
intro 4168
= 7 127
imp 4170 89
all 4171
imp 4172 89
* 6 225
s 4174
* 4175 1
* 3555 17
s 4177
= 4176 4178
imp 4179 89
all 4180
imp 4181 89
imp 4173 4182
all 4183
imp 4184 89
all 4185
imp 204 681
imp 597 4187
all 4188
* 6 362
s 4190
* 4191 1
* 2098 17
s 4193
= 4192 4194
imp 4195 89
all 4196
imp 4197 89
imp 732 4198
all 4199
imp 4200 89
all 4201
imp 4202 89
imp 4189 4203
imp 673 4204
spec 749 17 1294
spec 4205 5 4206
mp 787 4207 1294
mp 794 4208 1294
= 386 3555
imp 4210 89
all 4211
imp 4212 89
+ 3560 112
= 5 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 915 3209
imp 900 4222
all 4223
all 4224
imp 4225 89
imp 4221 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
* 308 5
s 4232
* 307 225
+ 4234 17
* 4233 4235
+ 225 4236
= 4237 314
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 312 4242
imp 4243 89
* 3590 112
s 4245
* 3589 449
+ 4247 127
* 4246 4248
+ 449 4249
= 4250 813
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 811 4255
imp 4256 89
imp 820 4257
imp 805 4258
all 4259
all 4260
imp 4261 89
imp 4244 4262
imp 4263 89
s 293
* 278 127
+ 4266 5
* 4265 4267
+ 127 4268
spec 4229 4269 1294
= 25 307
imp 4271 89
all 4272
imp 4273 89
imp 121 2339
spec 175 5 1294
spec 4275 278 4276
= 128 307
imp 4278 89
all 4279
imp 4280 89
= 25 127
imp 4282 89
all 4283
imp 4284 89
= 113 225
imp 4286 89
all 4287
imp 4288 89
imp 2975 121
imp 4289 4290
= 128 17
imp 4292 89
all 4293
imp 4294 89
imp 108 853
imp 4295 4296
all 4297
spec 125 5 1294
spec 4298 112 4299
spec 4291 278 4300
mp 4285 4301 1294
+ 1976 1
= 4303 307
imp 4304 89
all 4305
imp 4306 89
= 128 1976
imp 4308 89
all 4309
imp 4310 89
* 51 225
= 2971 4312
imp 4313 89
all 4314
imp 4315 89
+ 4312 1
= 4317 5
imp 4318 89
all 4319
imp 4320 89
imp 4321 2975
imp 4316 4322
= 2983 17
imp 4324 89
all 4325
imp 4326 89
imp 108 2987
imp 4327 4328
all 4329
spec 125 112 1294
spec 4330 1953 4331
spec 4323 278 4332
= 112 1953
imp 3947 2975
spec 110 112 1294
spec 4335 1953 4336
= 1 1976
spec 56 112 1294
refl 1953
law 4340
subst 4338 1953 112 4339 4341
mp 4334 4337 4342
mp 4311 4333 4343
= 128 127
imp 4345 89
all 4346
imp 4347 89
= 415 246
imp 4349 89
all 4350
imp 4351 89
= 415 223
imp 4353 89
all 4354
imp 4355 89
= 4317 231
imp 4357 89
all 4358
imp 4359 89
imp 2975 4360
imp 4356 4361
= 415 226
imp 4363 89
all 4364
imp 4365 89
+ 1991 1
= 4367 521
imp 4368 89
all 4369
imp 4370 89
imp 108 4371
imp 4366 4372
all 4373
= 4367 148
imp 4375 89
all 4376
imp 4377 89
imp 108 4378
imp 787 4379
all 4380
all 4381
spec 157 51 1294
spec 4382 168 4383
spec 4374 112 4384
spec 4362 112 4385
spec 419 17 1294
mp 4352 4386 4387
spec 92 112 1294
mp 4348 4388 4389
mp 4307 4344 4390
mp 4281 4302 4391
mp 4274 4277 4392
mp 312 1294 4393
* 1 4267
+ 4395 127
* 4396 279
+ 4397 5
= 4269 4398
spec 4239 4396 1294
s 764
* 4401 4235
+ 225 4402
* 1 4235
+ 4404 225
* 4405 308
+ 4406 17
= 4403 4407
* 3555 1
s 4409
* 3554 362
+ 4411 5
* 4410 4412
+ 362 4413
* 1 4412
+ 4415 362
* 4416 3555
+ 4417 5
= 4414 4418
all 4419
* 3590 1
s 4421
* 3589 17
+ 4423 5
* 4422 4424
+ 17 4425
* 1 4424
+ 4427 17
* 4428 3590
+ 4429 5
= 4426 4430
all 4431
all 4432
spec 762 278 1294
spec 4433 127 4434
spec 4420 5 4435
spec 4408 1 4436
mp 4399 4400 4437
intro 4438
mp 4241 4394 4439
intro 4440
mp 4244 1294 4441
* 807 1
= 4443 4249
imp 4444 89
all 4445
imp 4446 89
* 2682 1
= 4448 5
imp 4449 89
all 4450
imp 4451 89
+ 501 5
= 4453 2719
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 2718 4458
imp 4459 89
imp 4452 4460
imp 2726 4461
+ 4411 112
* 4178 4463
= 169 2728
imp 4465 89
all 4466
imp 4467 89
+ 2733 17
= 939 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
* 2728 1
= 4477 5
imp 4478 89
all 4479
imp 4480 89
+ 939 5
= 4482 4469
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4468 4487
imp 4488 89
imp 4481 4489
imp 4476 4490
all 4491
= 169 3349
imp 4493 89
all 4494
imp 4495 89
+ 3354 17
= 1807 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
* 3349 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
+ 1807 5
= 4510 4497
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4496 4515
imp 4516 89
imp 4509 4517
imp 4504 4518
all 4519
all 4520
= 1859 314
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 312 4526
imp 4527 89
+ 1859 5
= 4529 314
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 312 4534
imp 4535 89
imp 768 4536
imp 4528 4537
all 4538
all 4539
all 4540
spec 782 362 1294
spec 4541 225 4542
spec 4521 5 4543
spec 4492 1 4544
spec 4462 4464 4545
mp 820 4546 1294
= 4443 4246
imp 4548 89
all 4549
imp 4550 89
* 444 449
s 4552
* 4553 127
s 4554
= 4448 4555
imp 4556 89
all 4557
imp 4558 89
* 4555 5
= 4448 4560
imp 4561 89
all 4562
imp 4563 89
imp 4559 4564
= 4477 17
imp 4566 89
all 4567
imp 4568 89
= 4477 69
imp 4570 89
all 4571
imp 4572 89
imp 4569 4573
all 4574
spec 617 4175 1294
spec 4575 4178 4576
spec 4565 4463 4577
= 7 362
imp 4579 89
all 4580
imp 4581 89
* 6 449
s 4583
* 4584 1
= 4585 4555
imp 4586 89
all 4587
imp 4588 89
imp 4582 4589
spec 4590 5 1294
mp 805 4591 1294
mp 4551 4578 4592
mp 4447 4547 4593
intro 4594
intro 4595
gen 4596
gen 4597
mp 4261 4442 4598
intro 4599
mp 4264 4270 4600
intro 4601
mp 4231 1294 4602
intro 4603
gen 4604
mp 4186 4209 4605
intro 4606
dne 4607
intro 4608
intro 4609
intro 4610
gen 4611
gen 4612
gen 4613
gen 4614
mp 844 4169 4615
intro 4616
mp 312 1294 1294
intro 4618
intro 4619
mp 320 1294 4620
intro 4621
dne 4622
mp 312 1294 4623
mp 318 1294 1294
intro 4625
intro 4626
mp 320 1294 4627
intro 4628
dne 4629
+ 362 17
= 4631 4214
imp 4632 89
all 4633
imp 4634 89
= 4409 17
imp 4636 89
all 4637
+ 449 112
+ 3595 127
= 4639 4640
imp 4641 89
all 4642
imp 4643 89
* 8 3555
+ 4645 112
= 4631 4646
spec 4642 8 1294
* 18 3590
+ 4649 127
= 3263 4650
* 5 3555
+ 4652 112
= 1 449
refl 362
law 4655
subst 4654 362 4653 1294 4656
* 17 3590
+ 4658 127
+ 4659 1
= 4660 4650
= 1 112
* 3590 5
= 1 4663
refl 4409
law 4665
subst 4664 4409 17 1294 4666
refl 17
law 4668
subst 4662 17 4409 4667 4669
+ 4659 4663
= 4671 1
* 127 225
* 1 4673
* 1 225
* 5 4673
+ 1020 112
+ 4676 4677
+ 5 4678
+ 4675 4679
+ 4674 4680
+ 1 4681
= 1 4650
= 4650 1
+ 4676 1020
+ 5 4685
+ 4675 4686
+ 4674 4687
+ 1 4688
+ 4689 112
* 225 362
* 5 4691
* 17 4691
* 17 362
+ 4693 4694
+ 17 4695
+ 363 4696
+ 4692 4697
+ 5 4698
+ 4699 127
= 4700 1
+ 4688 112
+ 1 4702
+ 4698 127
+ 5 4704
= 4705 8
= 4704 1
+ 4687 112
+ 4674 4708
+ 4697 127
+ 4692 4710
+ 4692 1
= 4711 4712
= 4710 1
+ 4686 112
+ 4675 4715
+ 4696 127
+ 363 4717
+ 363 1
= 4718 4719
= 4717 1
+ 4685 112
+ 5 4722
+ 4695 127
+ 17 4724
= 4725 25
+ 4695 1
+ 4694 1
+ 4693 4728
= 4727 4729
* 362 449
* 112 4731
+ 4732 5
+ 4733 1
+ 4732 8
= 4734 4735
all 4736
spec 23 4676 1294
spec 4737 1020 4738
spec 4730 112 4739
refl 4723
law 4741
subst 4726 4722 4678 4740 4742
+ 4696 1
+ 17 4727
= 4744 4745
+ 112 8
= 159 4747
all 4748
spec 23 5 1294
spec 4749 4685 4750
spec 4746 112 4751
subst 4721 4723 4679 4743 4752
refl 4716
law 4754
subst 4720 4715 4679 4753 4755
+ 4697 1
+ 363 4744
= 4757 4758
* 17 449
+ 4760 5
+ 4761 1
+ 4760 8
= 4762 4763
all 4764
spec 23 4675 1294
spec 4765 4686 4766
spec 4759 112 4767
subst 4714 4716 4680 4756 4768
refl 4709
law 4770
subst 4713 4708 4680 4769 4771
+ 4698 1
+ 4692 4757
= 4773 4774
* 17 4731
+ 4776 5
+ 4777 1
+ 4776 8
= 4778 4779
all 4780
spec 23 4674 1294
spec 4781 4687 4782
spec 4775 112 4783
subst 4707 4709 4681 4772 4784
refl 4703
law 4786
subst 4706 4702 4681 4785 4787
+ 4699 1
+ 5 4773
= 4789 4790
spec 23 1 1294
spec 22 4688 4792
spec 4791 112 4793
subst 4701 4703 4682 4788 4794
+ 1 127
= 4650 4796
= 4649 1
+ 4673 225
+ 51 4799
* 13 4800
+ 5 17
+ 4691 362
+ 51 4803
* 4802 4804
= 4805 1
+ 4674 4675
+ 1 4807
+ 4808 4686
+ 4692 363
+ 5 4810
+ 4811 4696
= 4812 1
+ 4807 4686
+ 1 4814
+ 4810 4696
+ 5 4816
= 4817 8
+ 4810 1
+ 4692 4719
= 4819 4820
spec 4781 4675 4782
spec 4821 4686 4822
refl 4815
law 4824
subst 4818 4814 4688 4823 4825
+ 4811 1
+ 5 4819
= 4827 4828
spec 22 4807 4792
spec 4829 4686 4830
subst 4813 4815 4689 4826 4831
* 1 4800
* 5 4800
+ 4833 4834
* 5 4804
* 17 4804
+ 4836 4837
= 4838 1
+ 4808 4834
+ 4811 4837
= 4841 4827
= 4837 1
* 5 51
* 5 4799
+ 4844 4845
* 17 51
* 17 4803
+ 4847 4848
= 4849 1
+ 5 4845
+ 17 4848
= 4852 25
+ 4691 1
* 17 4854
+ 4693 70
= 4855 4856
* 112 8
+ 148 606
= 4858 4859
all 4860
spec 74 5 1294
spec 4861 4673 4862
spec 4857 225 4863
refl 4851
law 4865
subst 4853 4845 4685 4864 4866
+ 1 4848
= 4849 4868
spec 53 5 1294
refl 4846
law 4871
subst 4869 4844 5 4870 4872
subst 4850 4851 4686 4867 4873
* 17 415
+ 4847 70
= 4875 4876
spec 4861 51 4862
spec 4877 4799 4878
subst 4843 4846 4686 4874 4879
refl 4840
law 4881
subst 4842 4834 4686 4880 4882
+ 1 4837
= 4838 4884
= 4836 1
* 1 4799
+ 52 4887
* 5 4803
+ 4844 4889
= 4890 1
+ 1 4887
+ 5 4889
= 4893 8
* 5 4854
+ 4692 59
= 4895 4896
spec 74 1 1294
spec 73 4673 4898
spec 4897 225 4899
refl 4892
law 4901
subst 4894 4887 4807 4900 4902
+ 1 4889
= 4890 4904
spec 53 1 1294
refl 4888
law 4907
subst 4905 52 1 4906 4908
subst 4891 4892 4808 4903 4909
* 5 415
+ 4844 59
= 4911 4912
spec 73 51 4898
spec 4913 4799 4914
subst 4886 4888 4808 4910 4915
refl 4835
law 4917
subst 4885 4833 4808 4916 4918
subst 4839 4840 4809 4883 4919
* 4802 1
+ 59 70
= 4921 4922
spec 80 1 1294
spec 79 5 4924
spec 4923 4800 4925
subst 4806 4835 4809 4920 4926
subst 4806 4809 4689 4832 4927
* 13 3555
* 4802 3590
= 4930 4921
= 3590 1
+ 4799 51
+ 4803 51
= 4934 1
+ 51 225
+ 4673 4936
+ 4691 415
+ 51 4854
= 4938 4939
+ 4731 8
+ 4731 1
+ 5 4942
= 4941 4943
all 4944
spec 34 4673 1294
spec 4945 51 4946
spec 4940 225 4947
+ 225 51
+ 4673 4949
+ 362 51
+ 4691 4951
= 4952 4854
+ 1 362
= 2983 4954
spec 15 225 1294
spec 4955 51 4956
refl 4950
law 4958
subst 4953 4949 4936 4957 4959
+ 4803 1
+ 4691 2983
= 4961 4962
+ 4731 5
+ 4964 1
= 4965 4941
all 4966
spec 23 4673 1294
spec 4967 225 4968
spec 4963 51 4969
subst 4935 4950 4937 4960 4970
subst 4935 4937 4800 4948 4971
s 4799
= 1 4934
+ 4799 0
s 4975
+ 4803 0
s 4977
= 4978 193
add0 4799
law 4980
refl 4976
law 4982
subst 4979 4975 4799 4981 4983
addS 4799 0
law 4985
subst 4935 4976 4973 4984 4986
refl 4933
law 4988
subst 4974 4933 4973 4987 4989
= 3590 193
= 3589 1
+ 51 127
* 4993 225
* 4936 362
= 4995 1
+ 225 4673
spec 4955 4673 4956
+ 4312 4673
* 51 362
+ 5000 4691
+ 1 4691
= 5001 5002
spec 56 225 1294
refl 4999
law 5005
subst 5003 4312 225 5004 5006
* 4936 1
* 225 1
+ 55 5009
= 5008 5010
+ 51 5
* 5012 1
+ 55 59
= 5013 5014
all 5015
spec 80 51 1294
spec 5016 127 5017
spec 5011 225 5018
subst 4996 4999 4997 5007 5019
subst 4996 4997 4799 4998 5020
* 1 362
= 3589 5022
= 226 1
+ 127 51
+ 1 225
= 2971 5026
spec 15 127 1294
spec 5027 51 5028
= 1 4949
= 4949 1
+ 127 0
s 5032
+ 225 0
s 5034
= 5035 193
add0 127
law 5037
refl 5033
law 5039
subst 5036 5032 127 5038 5040
addS 127 0
law 5042
subst 5031 5033 223 5041 5043
refl 5025
law 5045
subst 5030 5025 223 5044 5046
subst 5024 5025 4993 5029 5047
refl 3554
law 5049
subst 5023 223 4993 5048 5050
subst 4992 4994 4799 5021 5051
refl 3555
law 5053
subst 4991 3554 4799 5052 5054
subst 4932 4973 4933 4990 5055
subst 4932 4933 4800 4972 5056
refl 4929
law 5058
subst 4931 3555 4800 5057 5059
= 4649 3595
spec 4151 1 4152
refl 4645
law 5063
subst 5061 8 13 5062 5064
subst 4798 4929 4801 5060 5065
subst 4798 4801 4689 4928 5066
refl 4646
law 5068
subst 4797 4645 4689 5067 5069
subst 4684 4690 4682 4795 5070
subst 4683 4646 4682 5071 5069
+ 4679 4808
+ 4694 127
+ 4693 5074
+ 17 5075
+ 5076 4811
= 5077 1
+ 4675 4678
+ 4674 5079
+ 1 5080
+ 5 5081
+ 363 5075
+ 4692 5083
+ 5 5084
+ 17 5085
= 5086 1
+ 5 5080
+ 1 5088
+ 17 5084
+ 5 5090
= 5091 8
= 5090 1
+ 5 5079
+ 4674 5094
+ 17 5083
+ 4692 5096
= 5097 4712
+ 17 4719
+ 363 25
= 5099 5100
+ 5 113
= 4747 5102
all 5103
spec 34 5 1294
spec 5104 4675 5105
spec 5101 4678 5106
refl 5095
law 5108
subst 5098 5094 4680 5107 5109
+ 17 4712
+ 4692 25
= 5111 5112
spec 5104 4674 5105
spec 5113 5079 5114
subst 5093 5095 4681 5110 5115
refl 5089
law 5117
subst 5092 5088 4681 5116 5118
spec 5104 1 5105
spec 32 5080 5120
subst 5087 5089 4682 5119 5121
+ 4678 4808
+ 5 5123
+ 5075 4811
+ 17 5125
= 5126 25
= 5125 1
+ 4675 4677
+ 4674 5129
+ 1 5130
+ 4676 5131
+ 363 5074
+ 4692 5133
+ 5 5134
+ 4693 5135
= 5136 1
+ 4676 5130
+ 1 5138
+ 4693 5134
+ 5 5140
= 5141 8
= 5140 1
+ 4676 5129
+ 4674 5144
+ 4693 5133
+ 4692 5146
= 5147 4712
+ 4693 4719
+ 4693 1
+ 363 5150
= 5149 5151
+ 4732 1
+ 5 5153
= 4735 5154
all 5155
spec 34 4676 1294
spec 5156 4675 5157
spec 5152 4677 5158
refl 5145
law 5160
subst 5148 5144 5079 5159 5161
+ 4693 4712
+ 4692 5150
= 5163 5164
spec 5156 4674 5157
spec 5165 5129 5166
subst 5143 5145 5080 5162 5167
refl 5139
law 5169
subst 5142 5138 5080 5168 5170
+ 4693 8
+ 5 5150
= 5172 5173
spec 5156 1 5157
spec 5174 5130 5175
subst 5137 5139 5081 5171 5176
+ 4677 4808
+ 4676 5178
+ 5074 4811
+ 4693 5180
= 5181 5150
= 5180 1
+ 4675 112
+ 4674 5184
+ 1 5185
+ 1020 5186
+ 363 127
+ 4692 5188
+ 5 5189
+ 4694 5190
= 5191 1
+ 1020 5185
+ 1 5193
+ 4694 5189
+ 5 5195
= 5196 8
= 5195 1
+ 1020 5184
+ 4674 5199
+ 4694 5188
+ 4692 5201
= 5202 4712
+ 4694 4719
+ 363 4728
= 5204 5205
* 112 449
+ 5207 8
+ 5207 1
+ 5 5209
= 5208 5210
all 5211
spec 34 1020 1294
spec 5212 4675 5213
spec 5206 112 5214
refl 5200
law 5216
subst 5203 5199 5129 5215 5217
+ 4694 4712
+ 4692 4728
= 5219 5220
spec 5212 4674 5213
spec 5221 5184 5222
subst 5198 5200 5130 5218 5223
refl 5194
law 5225
subst 5197 5193 5130 5224 5226
+ 4694 8
+ 5 4728
= 5228 5229
spec 5212 1 5213
spec 5230 5185 5231
subst 5192 5194 5131 5227 5232
+ 112 4808
+ 1020 5234
+ 127 4811
+ 4694 5236
= 5237 4728
= 5236 1
+ 112 4807
+ 1 5240
+ 127 4810
+ 5 5242
= 5243 8
= 5242 1
+ 112 4675
+ 4674 5246
+ 127 363
+ 4692 5248
= 5249 4712
= 128 4796
spec 15 112 1294
spec 5251 4675 5252
refl 5247
law 5254
subst 5250 5246 5184 5253 5255
+ 127 4712
+ 4692 128
= 5257 5258
+ 225 8
+ 5 2971
= 5260 5261
all 5262
spec 34 112 1294
spec 5263 4674 5264
spec 5259 4675 5265
subst 5245 5247 5185 5256 5266
refl 5241
law 5268
subst 5244 5240 5185 5267 5269
+ 127 8
+ 5 128
= 5271 5272
spec 5263 1 5264
spec 5273 4807 5274
subst 5239 5241 5186 5270 5275
refl 5235
law 5277
subst 5238 5234 5186 5276 5278
+ 5074 1
+ 4694 128
= 5280 5281
+ 5207 5
+ 5283 1
= 5284 5208
all 5285
spec 23 1020 1294
spec 5286 112 5287
spec 5282 4808 5288
subst 5183 5235 5187 5279 5289
subst 5183 5187 5131 5233 5290
refl 5179
law 5292
subst 5182 5178 5131 5291 5293
+ 5075 1
+ 4693 5280
= 5295 5296
spec 4737 4677 4738
spec 5297 4808 5298
subst 5128 5179 5132 5294 5299
subst 5128 5132 5081 5177 5300
refl 5124
law 5302
subst 5127 5123 5081 5301 5303
+ 5076 1
+ 17 5295
= 5305 5306
spec 4749 4678 4750
spec 5307 4808 5308
subst 5078 5124 5082 5304 5309
subst 5078 5082 4682 5122 5310
+ 4679 4409
+ 5076 4663
= 5313 5305
= 4663 1
* 4800 1
* 4804 5
= 5317 1
* 4799 1
+ 55 5319
* 4803 5
+ 343 5321
= 5322 1
+ 1 5319
+ 5 5321
= 5325 8
= 5321 1
* 4673 1
+ 5328 5009
* 4691 5
* 362 5
+ 5330 5331
= 5332 1
+ 4674 5009
+ 4692 5331
= 5335 4712
* 362 1
= 5337 5022
spec 66 225 1294
spec 5338 1 5339
refl 5334
law 5341
subst 5336 5009 4675 5340 5342
+ 1 5331
= 5332 5344
= 5330 1
* 127 4675
* 225 363
= 5348 1
* 1 127
* 5350 225
* 1020 1
* 5 5009
= 5352 5353
spec 86 1 1294
spec 85 127 5355
spec 5354 225 5356
* 127 1
* 5358 225
* 225 5
* 5360 362
= 5361 5022
= 5009 4675
spec 66 127 1294
spec 5363 1 5364
refl 5359
law 5366
subst 5362 5358 5350 5365 5367
= 1 5361
* 5360 1
* 225 59
= 5370 5371
* 5331 1
* 362 59
= 5373 5374
all 5375
spec 86 127 1294
spec 5376 1 5377
spec 5372 225 5378
subst 5369 5359 5347 5379 5367
subst 5349 5359 5351 5368 5380
subst 5349 5351 4674 5357 5381
* 127 5009
* 225 5331
= 5384 5009
refl 5383
law 5386
subst 5385 5009 4675 5340 5387
* 4691 1
* 225 5337
= 5389 5390
spec 5376 225 5377
spec 5391 1 5392
subst 5346 5383 5347 5388 5393
subst 5346 5347 4674 5382 5394
refl 5329
law 5396
subst 5345 5328 4674 5395 5397
subst 5333 5334 4807 5343 5398
* 4803 1
+ 5389 5337
= 5400 5401
* 4964 1
* 4731 1
+ 5404 59
= 5403 5405
all 5406
spec 80 4673 1294
spec 5407 225 5408
spec 5402 1 5409
subst 5327 5329 4807 5399 5410
refl 5324
law 5412
subst 5326 5319 4807 5411 5413
+ 1 5321
= 5322 5415
refl 5320
law 5417
subst 5416 55 1 1381 5418
subst 5323 5324 4808 5414 5419
* 4804 1
+ 55 5400
= 5421 5422
spec 5016 4799 5017
spec 5423 1 5424
subst 5318 5320 4808 5420 5425
= 4663 64
subst 5427 3555 4800 5057 4666
subst 5315 5316 4808 5426 5428
refl 5312
law 5430
subst 5314 4409 4808 5429 5431
+ 1 4663
= 4671 5433
= 4659 1
= 4659 4796
= 4658 1
= 4658 70
refl 4652
law 5439
subst 5438 3555 4800 5057 5440
subst 5437 4834 4686 4880 5441
refl 4653
law 5443
subst 5436 4652 4686 5442 5444
subst 5435 4715 4679 4753 5445
+ 4653 4409
refl 5447
law 5448
subst 5434 4653 4679 5446 5449
subst 4672 5312 5073 5432 5450
subst 4672 5073 4682 5311 5451
subst 4672 4682 4646 5072 5452
subst 4661 4409 17 4670 5453
subst 4651 4653 362 4657 5454
mp 4647 4648 5455
intro 5456
mp 4644 1294 5457
intro 5458
gen 5459
mp 4638 1294 5460
intro 5461
dne 5462
mp 4635 1294 5463
intro 5464
gen 5465
mp 317 4630 5466
intro 5467
dne 5468
mp 773 4624 5469
intro 5470
intro 5471
intro 5472
gen 5473
gen 5474
gen 5475
gen 5476
gen 5477
mp 783 4617 5478
intro 5479
* 127 112
+ 5481 17
* 883 5482
+ 112 5483
= 5484 1
* 1 1488
* 17 112
* 1 5487
* 17 1094
* 1 5489
+ 17 5487
+ 5 5491
+ 5490 5492
+ 5488 5493
+ 5486 5494
+ 64 5495
* 5 5482
+ 5497 112
* 5498 223
+ 5499 17
= 1 5500
= 5500 1
+ 5490 5491
+ 5488 5503
+ 5486 5504
+ 64 5505
+ 5506 5
* 5 17
* 5 1780
* 5 1345
* 112 1130
* 5 5511
+ 112 1345
+ 5512 5513
+ 5510 5514
+ 5509 5515
+ 5508 5516
+ 5517 17
= 5518 1
+ 5505 5
+ 64 5520
+ 5516 17
+ 5508 5522
+ 5508 1
= 5523 5524
= 5522 1
+ 5504 5
+ 5486 5527
+ 5515 17
+ 5509 5529
+ 5509 1
= 5530 5531
= 5529 1
+ 5503 5
+ 5488 5534
+ 5514 17
+ 5510 5536
+ 5510 1
= 5537 5538
= 5536 1
+ 5491 5
+ 5490 5541
+ 5513 17
+ 5512 5543
+ 5512 1
= 5544 5545
= 5543 1
+ 5 5487
+ 17 5548
+ 112 25
+ 17 113
= 5550 5551
all 5273
spec 34 17 1294
spec 5553 5 5554
spec 5552 5487 5555
+ 5487 5
+ 17 5557
+ 1345 17
+ 112 5559
= 5560 113
+ 1345 1
+ 1 1345
= 5562 5563
spec 15 5487 1294
spec 5564 5 5565
refl 5558
law 5567
subst 5561 5557 5548 5566 5568
+ 5513 1
+ 112 5562
= 5570 5571
+ 3061 1
= 5573 5271
all 5574
spec 23 17 1294
spec 5575 5487 5576
spec 5572 5 5577
subst 5547 5558 5549 5569 5578
subst 5547 5549 5492 5556 5579
refl 5542
law 5581
subst 5546 5541 5492 5580 5582
+ 5514 1
+ 5512 5570
= 5584 5585
* 225 225
* 127 5587
* 17 5588
+ 5589 5
+ 5590 1
+ 5589 8
= 5591 5592
all 5593
spec 23 5490 1294
spec 5594 5491 5595
spec 5586 5 5596
subst 5540 5542 5493 5583 5597
refl 5535
law 5599
subst 5539 5534 5493 5598 5600
+ 5515 1
+ 5510 5584
= 5602 5603
* 17 4673
+ 5605 5
+ 5606 1
+ 5605 8
= 5607 5608
all 5609
spec 23 5488 1294
spec 5610 5503 5611
spec 5604 5 5612
subst 5533 5535 5494 5601 5613
refl 5528
law 5615
subst 5532 5527 5494 5614 5616
+ 5516 1
+ 5509 5602
= 5618 5619
* 17 989
+ 5621 5
+ 5622 1
+ 5621 8
= 5623 5624
all 5625
spec 23 5486 1294
spec 5626 5504 5627
spec 5620 5 5628
subst 5526 5528 5495 5617 5629
refl 5521
law 5631
subst 5525 5520 5495 5630 5632
+ 5517 1
+ 5508 5618
= 5634 5635
+ 5557 1
+ 5487 8
= 5637 5638
all 5639
spec 23 64 1294
spec 5640 5505 5641
spec 5636 5 5642
subst 5519 5521 5496 5633 5643
= 5500 42
= 5499 1
+ 5488 17
+ 64 5647
+ 51 112
* 5648 5649
+ 5510 112
+ 5508 5651
* 5652 4993
= 5653 1
+ 64 5486
+ 5655 5504
+ 5508 5509
+ 5657 1
+ 5508 5531
= 5658 5659
spec 5640 5486 5641
spec 5660 5504 5661
* 64 5649
* 5647 5649
+ 5663 5664
* 5508 4993
* 5651 4993
+ 5666 5667
= 5668 1
+ 5655 5664
+ 5657 5667
= 5671 5658
= 5667 1
+ 5488 5490
+ 5674 5491
+ 5510 5512
+ 5676 1
+ 5510 5545
= 5677 5678
spec 5610 5490 5611
spec 5679 5491 5680
* 5488 5649
* 17 5649
+ 5682 5683
* 5510 4993
* 112 4993
+ 5685 5686
= 5687 1
+ 5674 5683
+ 5676 5686
= 5690 5677
= 5686 1
+ 4847 5487
* 112 51
+ 5694 1345
= 5695 5563
spec 53 17 1294
refl 5693
law 5698
subst 5696 4847 17 5697 5699
* 112 415
+ 5694 606
= 5701 5702
* 127 8
* 127 5
+ 5705 5358
= 5704 5706
all 5707
spec 74 17 1294
spec 5708 51 5709
spec 5703 112 5710
subst 5692 5693 5491 5700 5711
refl 5689
law 5713
subst 5691 5683 5491 5712 5714
+ 1 5686
= 5687 5716
= 5685 1
* 5488 51
* 5488 112
+ 5719 5720
* 5510 51
* 5510 127
+ 5722 5723
= 5724 1
+ 5488 5720
+ 5510 5723
= 5727 5538
= 5723 1
* 5487 112
* 1 5730
* 1345 127
* 5 5732
= 5733 59
* 1345 1
* 112 5358
= 5735 5736
* 5705 1
* 127 59
= 5738 5739
all 5740
spec 86 17 1294
spec 5741 112 5742
spec 5737 112 5743
refl 5731
law 5745
subst 5734 5730 5489 5744 5746
* 5510 1
* 5 5735
= 5748 5749
spec 85 5487 5355
spec 5750 112 5751
subst 5729 5731 5490 5747 5752
refl 5726
law 5754
subst 5728 5720 5490 5753 5755
+ 1 5723
= 5724 5757
spec 53 5488 1294
refl 5721
law 5760
subst 5758 5719 5488 5759 5761
subst 5725 5726 5674 5756 5762
* 5510 415
+ 5722 5748
= 5764 5765
* 5605 8
* 5605 5
* 5605 1
+ 5768 5769
= 5767 5770
all 5771
spec 74 5488 1294
spec 5772 51 5773
spec 5766 112 5774
subst 5718 5721 5674 5763 5775
refl 5684
law 5777
subst 5717 5682 5674 5776 5778
subst 5688 5689 5675 5715 5779
* 5651 1
+ 5748 606
= 5781 5782
* 5606 1
+ 5769 59
= 5784 5785
all 5786
spec 80 5488 1294
spec 5787 17 5788
spec 5783 5649 5789
subst 5673 5684 5675 5780 5790
subst 5673 5675 5504 5681 5791
refl 5670
law 5793
subst 5672 5664 5504 5792 5794
+ 1 5667
= 5668 5796
= 5666 1
* 64 51
* 64 112
+ 5799 5800
* 5508 51
* 5508 127
+ 5802 5803
= 5804 1
+ 64 5800
+ 5508 5803
= 5807 5524
* 5508 1
* 5 70
= 5809 5810
spec 85 5 5355
spec 5811 112 5812
refl 5806
law 5814
subst 5808 5800 5486 5813 5815
+ 1 5803
= 5804 5817
spec 53 64 1294
refl 5801
law 5820
subst 5818 5799 64 5819 5821
subst 5805 5806 5655 5816 5822
* 5508 415
+ 5802 5809
= 5824 5825
* 5487 8
* 5487 5
* 5487 1
+ 5828 5829
= 5827 5830
all 5831
spec 74 64 1294
spec 5832 51 5833
spec 5826 112 5834
subst 5798 5801 5655 5823 5835
refl 5665
law 5837
subst 5797 5663 5655 5836 5838
subst 5669 5670 5656 5795 5839
* 5652 1
+ 5809 5781
= 5841 5842
* 5557 1
+ 5829 59
= 5844 5845
all 5846
spec 80 64 1294
spec 5847 5647 5848
spec 5843 5649 5849
subst 5654 5665 5656 5840 5850
subst 5654 5656 5506 5662 5851
* 5648 246
* 5652 223
= 5854 5841
= 223 1
+ 112 51
spec 5251 51 5252
= 1 5025
= 5025 1
+ 112 0
s 5861
= 5033 193
add0 112
law 5864
refl 5862
law 5866
subst 5863 5861 112 5865 5867
addS 112 0
law 5869
subst 5860 5862 246 5868 5870
refl 5857
law 5872
subst 5859 5857 246 5871 5873
subst 5856 5857 5649 5858 5874
refl 5853
law 5876
subst 5855 246 5649 5875 5877
* 1 223
= 5499 5879
= 5498 1
+ 64 5488
+ 5882 17
+ 5508 5510
+ 5884 1
+ 5508 5538
= 5885 5886
spec 5640 5488 5641
spec 5887 17 5888
= 5498 3263
= 5497 1
* 1 5548
* 5 25
+ 5508 59
= 5893 5894
spec 73 5 4898
spec 5895 5487 5896
= 5497 59
= 5482 1
= 5482 42
= 5358 5350
spec 66 112 1294
spec 5901 17 5902
refl 752
law 5904
subst 5900 662 5487 5903 5905
subst 5899 5557 5548 5566 5906
refl 755
law 5908
subst 5898 752 5548 5907 5909
subst 5891 5892 5882 5897 5910
refl 756
law 5912
subst 5890 755 5882 5911 5913
subst 5881 5883 5648 5889 5914
refl 757
law 5916
subst 5880 756 5648 5915 5917
subst 5646 5853 5650 5878 5918
subst 5646 5650 5506 5852 5919
refl 758
law 5921
subst 5645 757 5506 5920 5922
subst 5502 5507 5496 5644 5923
subst 5501 758 5496 5924 5922
+ 5490 5548
+ 5488 5926
+ 5486 5927
+ 64 5928
+ 17 5929
+ 17 1345
+ 5512 5931
+ 5510 5932
+ 5509 5933
+ 5508 5934
+ 112 5935
= 5936 1
+ 17 5928
+ 64 5938
+ 112 5934
+ 5508 5940
= 5941 5524
= 5940 1
+ 17 5927
+ 5486 5944
+ 112 5933
+ 5509 5946
= 5947 5531
= 5946 1
+ 17 5926
+ 5488 5950
+ 112 5932
+ 5510 5952
= 5953 5538
= 5952 1
+ 5490 5549
+ 112 5931
+ 5512 5957
= 5958 5545
refl 5956
law 5960
subst 5959 5549 5492 5556 5961
+ 112 5545
+ 5512 113
= 5963 5964
spec 5553 5490 5554
spec 5965 5548 5966
subst 5955 5956 5493 5962 5967
refl 5951
law 5969
subst 5954 5950 5493 5968 5970
+ 112 5538
+ 5510 113
= 5972 5973
spec 5553 5488 5554
spec 5974 5926 5975
subst 5949 5951 5494 5971 5976
refl 5945
law 5978
subst 5948 5944 5494 5977 5979
+ 112 5531
+ 5509 113
= 5981 5982
spec 5553 5486 5554
spec 5983 5927 5984
subst 5943 5945 5495 5980 5985
refl 5939
law 5987
subst 5942 5938 5495 5986 5988
+ 112 5524
+ 5508 113
= 5990 5991
spec 5553 64 5554
spec 5992 5928 5993
subst 5937 5939 5496 5989 5994
= 5484 113
= 5483 1
+ 1 548
+ 51 5998
* 5999 5548
+ 5 1429
+ 51 6001
* 6002 5931
= 6003 1
+ 5486 5674
+ 64 6005
+ 5548 6006
+ 5509 5676
+ 5508 6008
+ 5931 6009
= 6010 1
+ 5490 5487
+ 5488 6012
+ 5486 6013
+ 64 6014
+ 5 6015
+ 5512 1345
+ 5510 6017
+ 5509 6018
+ 5508 6019
+ 17 6020
= 6021 1
+ 5 6014
+ 64 6023
+ 17 6019
+ 5508 6025
= 6026 5524
= 6025 1
+ 5 6013
+ 5486 6029
+ 17 6018
+ 5509 6031
= 6032 5531
= 6031 1
+ 5 6012
+ 5488 6035
+ 17 6017
+ 5510 6037
= 6038 5538
+ 17 5545
+ 5512 25
= 6040 6041
spec 5104 5490 5105
spec 6042 5487 6043
refl 6036
law 6045
subst 6039 6035 5926 6044 6046
+ 17 5538
+ 5510 25
= 6048 6049
spec 5104 5488 5105
spec 6050 6012 6051
subst 6034 6036 5927 6047 6052
refl 6030
law 6054
subst 6033 6029 5927 6053 6055
+ 17 5531
+ 5509 25
= 6057 6058
spec 5104 5486 5105
spec 6059 6013 6060
subst 6028 6030 5928 6056 6061
refl 6024
law 6063
subst 6027 6023 5928 6062 6064
+ 17 5524
+ 5508 25
= 6066 6067
spec 5104 64 5105
spec 6068 6014 6069
subst 6022 6024 5929 6065 6070
+ 5487 6006
+ 5 6072
+ 1345 6009
+ 17 6074
= 6075 25
= 6074 1
+ 5487 6005
+ 64 6078
+ 1345 6008
+ 5508 6080
= 6081 5524
= 6080 1
+ 5487 5674
+ 5486 6084
+ 1345 5676
+ 5509 6086
= 6087 5531
= 6086 1
+ 5487 5490
+ 5488 6090
+ 1345 5512
+ 5510 6092
= 6093 5538
spec 5564 5490 5565
refl 6091
law 6096
subst 6094 6090 6012 6095 6097
+ 1345 5538
+ 5510 5562
= 6099 6100
+ 4673 8
+ 4673 1
+ 5 6103
= 6102 6104
all 6105
spec 34 5487 1294
spec 6106 5488 6107
spec 6101 5490 6108
subst 6089 6091 6013 6098 6109
refl 6085
law 6111
subst 6088 6084 6013 6110 6112
+ 1345 5531
+ 5509 5562
= 6114 6115
spec 6106 5486 6107
spec 6116 5674 6117
subst 6083 6085 6014 6113 6118
refl 6079
law 6120
subst 6082 6078 6014 6119 6121
+ 1345 5524
+ 5508 5562
= 6123 6124
spec 6106 64 6107
spec 6125 6005 6126
subst 6077 6079 6015 6122 6127
refl 6073
law 6129
subst 6076 6072 6015 6128 6130
+ 5931 1
+ 17 5562
= 6132 6133
spec 4749 5487 4750
spec 6134 6006 6135
subst 6011 6073 6016 6131 6136
subst 6011 6016 5929 6071 6137
* 51 5548
* 5998 5548
+ 6139 6140
* 51 5931
* 6001 5931
+ 6142 6143
= 6144 1
+ 5548 6140
+ 5931 6143
= 6147 6132
= 6143 1
+ 5486 5490
+ 5882 6150
+ 5509 5512
+ 5884 6152
= 6153 1
+ 5488 6150
+ 64 6155
+ 5510 6152
+ 5508 6157
= 6158 5524
+ 5510 5531
+ 5509 5538
= 6160 6161
+ 5605 1
+ 5 6163
= 5608 6164
all 6165
spec 34 5488 1294
spec 6166 5486 6167
spec 6162 5490 6168
refl 6156
law 6170
subst 6159 6155 6005 6169 6171
spec 5887 6150 5888
subst 6154 6156 6006 6172 6173
* 548 5548
+ 5892 6175
* 5 5931
* 1429 5931
+ 6177 6178
= 6179 1
+ 5882 6175
+ 5884 6178
= 6182 5885
= 6178 1
* 548 5
* 548 5487
+ 6185 6186
* 1429 17
* 1429 1345
+ 6188 6189
= 6190 1
+ 5486 6186
+ 5509 6189
= 6193 5531
= 6189 1
* 112 5487
* 1 6196
* 127 1345
* 5 6198
= 6199 59
= 6198 1
* 662 112
* 5481 127
= 6203 5350
refl 6202
law 6205
subst 6204 662 5487 5903 6206
= 1 6203
* 5481 1
* 127 606
= 6209 6210
all 5372
spec 86 112 1294
spec 6212 17 6213
spec 6211 112 6214
subst 6208 6202 6196 6215 6206
subst 6201 6202 5730 6207 6216
subst 6201 5730 5489 5744 6217
refl 6197
law 6219
subst 6200 6196 5489 6218 6220
* 1429 1
* 5 5358
= 6222 6223
spec 85 112 5355
spec 6224 5487 6225
subst 6195 6197 5490 6221 6226
refl 6192
law 6228
subst 6194 6186 5490 6227 6229
+ 1 6189
= 6190 6231
= 6188 1
* 1 148
* 5 146
= 6235 59
spec 5901 5 5902
refl 6234
law 6238
subst 6236 148 1488 6237 6239
spec 6224 5 6225
subst 6233 6234 5486 6240 6241
refl 6187
law 6243
subst 6232 6185 5486 6242 6244
subst 6191 6192 6150 6230 6245
* 1429 25
+ 6188 6222
= 6247 6248
* 17 225
* 6250 8
* 6250 5
* 6250 1
+ 6252 6253
= 6251 6254
all 6255
spec 74 548 1294
spec 6256 5 6257
spec 6249 5487 6258
subst 6184 6187 6150 6246 6259
refl 6181
law 6261
subst 6183 6175 6150 6260 6262
+ 1 6178
= 6179 6264
refl 6176
law 6266
subst 6265 5892 5882 5897 6267
subst 6180 6181 6151 6263 6268
* 6001 1
+ 59 6222
= 6270 6271
spec 79 548 4924
spec 6272 5548 6273
subst 6149 6176 6151 6269 6274
subst 6149 6151 6006 6174 6275
refl 6146
law 6277
subst 6148 6140 6006 6276 6278
+ 1 6143
= 6144 6280
= 6142 1
* 51 5487
+ 343 6283
* 51 1345
+ 1991 6285
= 6286 1
+ 5 6283
+ 17 6285
= 6289 25
spec 56 5487 1294
refl 6288
law 6292
subst 6290 6283 5487 6291 6293
+ 1 6285
= 6286 6295
spec 56 5 1294
refl 6284
law 6298
subst 6296 343 5 6297 6299
subst 6287 6288 5548 6294 6300
* 51 25
+ 1991 55
= 6302 6303
* 51 8
+ 343 55
= 6305 6306
all 6307
spec 74 51 1294
spec 6308 5 6309
spec 6304 5487 6310
subst 6282 6284 5548 6301 6311
refl 6141
law 6313
subst 6281 6139 5548 6312 6314
subst 6145 6146 6007 6279 6315
* 6002 1
+ 55 6270
= 6317 6318
spec 5016 5998 5017
spec 6319 5548 6320
subst 6004 6141 6007 6316 6321
subst 6004 6007 5929 6138 6322
* 5999 752
* 6002 5482
= 6325 6317
refl 6324
law 6327
subst 6326 752 5548 5907 6328
* 1 5482
= 5483 6330
= 883 1
+ 5998 51
+ 6001 51
= 6334 1
+ 51 548
+ 1 6336
+ 5 415
+ 51 8
= 6338 6339
spec 34 1 1294
spec 33 51 6341
spec 6340 548 6342
+ 548 51
+ 1 6344
+ 1429 51
+ 5 6346
= 6347 8
+ 1429 1
+ 1 1429
= 6349 6350
spec 15 548 1294
spec 6351 51 6352
refl 6345
law 6354
subst 6348 6344 6336 6353 6355
+ 6001 1
+ 5 6349
= 6357 6358
spec 22 548 4792
spec 6359 51 6360
subst 6335 6345 6337 6356 6361
subst 6335 6337 5999 6343 6362
s 5998
= 1 6334
+ 5998 0
s 6366
+ 6001 0
s 6368
= 6369 193
add0 5998
law 6371
refl 6367
law 6373
subst 6370 6366 5998 6372 6374
addS 5998 0
law 6376
subst 6335 6367 6364 6375 6377
refl 6333
law 6379
subst 6365 6333 6364 6378 6380
= 883 193
= 231 1
* 5649 1
* 4993 5
= 6385 1
+ 55 606
+ 343 5705
= 6388 1
+ 1 606
+ 5 5705
= 6391 8
spec 5901 1 5902
refl 6390
law 6394
subst 6392 606 548 6393 6395
+ 1 5705
= 6388 6397
refl 6387
law 6399
subst 6398 55 1 1381 6400
subst 6389 6390 5998 6396 6401
* 4993 1
+ 55 5358
= 6403 6404
spec 5016 112 5017
spec 6405 1 6406
subst 6386 6387 5998 6402 6407
= 231 64
refl 251
law 6410
subst 6409 246 5649 5875 6411
subst 6383 6384 5998 6408 6412
refl 751
law 6414
subst 6382 251 5998 6413 6415
subst 6332 6364 6333 6381 6416
subst 6332 6333 5999 6363 6417
refl 753
law 6419
subst 6331 751 5999 6418 6420
subst 5997 6324 6000 6329 6421
subst 5997 6000 5929 6323 6422
refl 754
law 6424
subst 5996 753 5929 6423 6425
subst 5485 5930 5496 5995 6426
subst 5485 5496 758 5925 6427
gen 6428
gen 6429
gen 6430
gen 6431
mp 763 5480 6432
intro 6433
imp 732 4182
all 6435
imp 6436 89
all 6437
imp 6438 89
imp 204 6439
all 6440
spec 6440 1 1294
spec 92 1 1294
mp 92 6442 6443
intro 6444
imp 263 4182
all 6446
imp 6447 89
all 6448
imp 6449 89
imp 219 6450
imp 6440 6451
all 6452
= 7 0
imp 6454 89
all 6455
imp 6456 89
imp 6457 741
all 6458
imp 6459 89
all 6460
imp 6461 89
imp 97 6462
ind 6440
* 6 112
s 6465
* 6466 1
* 279 0
s 6468
= 6467 6469
imp 6470 89
all 6471
imp 6472 89
imp 6457 6473
all 6474
spec 6460 0 1294
spec 181 1 1294
imp 97 186
imp 361 6478
= 386 17
imp 6480 89
all 6481
imp 6482 89
imp 108 1604
imp 6483 6484
all 6485
spec 125 193 1294
spec 6486 0 6487
spec 6479 1 6488
mp 6457 6489 1294
spec 97 1 1294
mp 97 6490 6491
mp 180 6477 6492
intro 6493
dne 6494
intro 6495
gen 6496
mp 6475 6476 6497
intro 6498
intro 6499
mp 6463 6464 6500
spec 4114 5 4115
mp 102 6502 4117
mp 219 6503 1294
mp 204 1294 6504
= 7 223
imp 6506 89
all 6507
imp 6508 89
* 3590 17
s 6510
= 4192 6511
imp 6512 89
all 6513
imp 6514 89
imp 6509 6515
all 6516
imp 6517 89
all 6518
imp 6519 89
* 693 5
= 6521 4410
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
= 113 112
imp 6528 89
all 6529
imp 6530 89
* 807 5
= 6532 4422
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 4173 6539
imp 4348 6540
imp 3588 6541
imp 3581 6542
imp 3147 3638
imp 597 6544
all 6545
* 902 5
s 4448
= 6547 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 219 6555
imp 3719 6556
imp 6546 6557
imp 3634 6558
all 6559
= 415 449
imp 6561 89
all 6562
imp 6563 89
= 59 501
imp 6565 89
all 6566
imp 6567 89
imp 677 6568
imp 597 6569
all 6570
* 934 5
* 2827 1
s 6573
= 6572 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 219 6581
imp 688 6582
imp 6571 6583
imp 6564 6584
all 6585
all 6586
spec 709 112 1294
spec 6587 17 6588
spec 6560 17 6589
spec 6543 5 6590
mp 673 6591 1294
mp 684 6592 1294
spec 92 17 1294
mp 6531 6593 6594
mp 956 6595 1294
= 7 226
imp 6597 89
all 6598
imp 6599 89
* 4553 17
s 6601
= 4585 6602
imp 6603 89
all 6604
imp 6605 89
imp 6600 6606
all 6607
imp 6608 89
all 6609
imp 6610 89
= 7 444
imp 6612 89
all 6613
imp 6614 89
* 3863 1
* 3894 17
s 6617
= 6616 6618
imp 6619 89
all 6620
imp 6621 89
imp 6615 6622
all 6623
imp 6624 89
all 6625
imp 6626 89
* 127 6602
+ 6628 17
* 4553 6629
s 6630
= 4585 6631
imp 6632 89
all 6633
imp 6634 89
imp 6600 6635
all 6636
* 17 4410
+ 6638 1
spec 6625 6639 1294
* 934 1
= 6641 5
imp 6642 89
all 6643
imp 6644 89
s 4663
* 4246 6646
* 112 6646
+ 6648 5
* 3590 6649
s 6650
= 1 6631
* 4553 1
s 6653
* 127 6654
+ 6655 1
* 4553 6656
s 6657
* 4555 6654
= 6658 6659
* 3894 1
s 6661
* 5 6662
+ 6663 1
* 3894 6664
s 6665
* 3894 5
s 6667
* 6668 6662
= 6666 6669
all 6670
spec 720 3590 1294
spec 6671 112 6672
spec 6660 5 6673
refl 6651
law 6675
subst 6652 6651 6647 6674 6676
= 1 127
imp 6678 89
* 4555 6602
= 4585 6680
imp 6681 89
all 6682
imp 6683 89
* 3894 225
s 6685
= 6641 6686
imp 6687 89
all 6688
imp 6689 89
* 6686 5
= 6641 6691
imp 6692 89
all 6693
imp 6694 89
imp 6690 6695
= 4505 17
imp 6697 89
all 6698
imp 6699 89
= 4505 69
imp 6701 89
all 6702
imp 6703 89
imp 6700 6704
all 6705
* 193 362
s 6707
spec 617 6708 1294
spec 6706 4246 6709
spec 6696 6646 6710
= 7 225
imp 6712 89
all 6713
imp 6714 89
= 6616 6686
imp 6716 89
all 6717
imp 6718 89
imp 4582 6719
spec 6720 1 1294
spec 210 1 1294
spec 209 127 6722
spec 620 1 1294
spec 619 127 6724
mp 6600 6725 1294
mp 2979 6723 6726
mp 6679 6727 1294
mp 6715 6721 6728
mp 4589 6711 6729
mp 6684 1294 6730
intro 6731
* 3894 112
s 6733
* 6686 6734
= 6616 6735
imp 6736 89
all 6737
imp 6738 89
subst 1126 1 127 1294 1303
* 444 501
s 6741
* 6742 1
= 6743 5
imp 6744 89
all 6745
imp 6746 89
* 6646 4246
= 1 6680
* 4555 1
* 1 4555
= 6750 6751
spec 66 4246 1294
spec 6752 6646 6753
refl 6647
law 6755
subst 6749 6647 6748 6754 6756
* 2797 1
= 6758 6602
imp 6759 89
all 6760
imp 6761 89
= 6743 6734
imp 6763 89
all 6764
imp 6765 89
* 6734 5
= 6743 6767
imp 6768 89
all 6769
imp 6770 89
imp 6766 6771
* 1643 939
s 6773
* 6774 1
= 6775 17
imp 6776 89
all 6777
imp 6778 89
= 6775 69
imp 6780 89
all 6781
imp 6782 89
imp 6779 6783
all 6784
spec 617 2768 1294
spec 6785 6646 6786
spec 6772 4246 6787
* 2768 17
= 6789 6646
spec 6760 17 1294
mp 6790 6791 1294
intro 6792
mp 6762 6788 6793
subst 6747 6748 6647 6757 6794
subst 6739 127 1 6740 6795
mp 6684 1294 6796
intro 6797
mp 6679 6732 6798
intro 6799
dne 6800
subst 6645 6647 6651 6677 6801
intro 6802
gen 6803
mp 6637 6640 6804
intro 6805
mp 6627 1294 6806
intro 6807
gen 6808
mp 6524 1294 6809
intro 6810
dne 6811
mp 6611 1294 6812
intro 6813
gen 6814
mp 6527 6596 6815
intro 6816
dne 6817
mp 6520 1294 6818
intro 6819
gen 6820
mp 6438 6505 6821
intro 6822
dne 6823
intro 6824
intro 6825
gen 6826
mp 6453 6501 6827
mp 6441 6445 6828
intro 6829
intro 6830
gen 6831
gen 6832
mp 750 6434 6833
intro 6834
s 148
* 17 6836
+ 6837 5
* 112 6838
s 6839
= 6840 1
* 5 1305
* 1 6842
* 1 17
+ 6844 5508
+ 6843 6845
+ 51 6846
s 662
* 6848 6836
= 1 6849
= 6849 1
+ 51 5508
+ 51 6844
* 6852 6853
+ 51 5487
+ 51 1488
* 6855 6856
= 6857 1
+ 6843 5508
+ 6853 6859
* 5 5489
+ 6861 5487
+ 6856 6862
= 6863 1
+ 6844 6859
+ 51 6865
+ 1488 6862
+ 51 6867
= 6868 415
+ 6861 1
+ 1488 6870
+ 1488 1
+ 6861 6872
= 6871 6873
+ 1780 8
+ 1780 1
+ 5 6876
= 6875 6877
all 6878
spec 34 6844 1294
spec 6879 6843 6880
spec 6874 5508 6881
refl 6866
law 6883
subst 6869 6865 6846 6882 6884
+ 6856 1
+ 51 6872
= 6886 6887
+ 5012 1
= 6889 6339
all 6890
spec 23 51 1294
spec 6891 6844 6892
spec 6888 6859 6893
subst 6864 6866 6847 6885 6894
* 51 6853
* 5508 6853
+ 6896 6897
* 51 6856
* 5487 6856
+ 6899 6900
= 6901 1
+ 6853 6897
+ 6856 6900
= 6904 6886
= 6900 1
+ 5508 6843
+ 5487 1
+ 1 5487
= 6908 6909
spec 15 5508 1294
spec 6910 6843 6911
* 5508 6844
+ 5802 6913
* 5487 51
* 5487 1488
+ 6915 6916
= 6917 1
+ 5508 6913
+ 5487 6916
= 6920 6908
= 6916 1
* 1 1305
* 5 6923
* 5 1094
* 17 6925
= 6926 1
* 64 1305
spec 5811 1305 5812
* 59 1305
* 69 1094
* 1 1094
= 6931 6932
= 70 6844
spec 66 5 1294
spec 6934 1 6935
refl 6930
law 6937
subst 6933 59 64 6936 6938
= 1 6931
* 148 1
* 112 59
= 6941 6942
all 6943
spec 86 5 1294
spec 6944 1 6945
spec 84 1305 6946
subst 6940 6930 6924 6947 6938
subst 6927 6930 6928 6939 6948
subst 6927 6928 6843 6929 6949
* 17 6844
* 5 6951
* 112 1488
* 17 6953
= 6954 70
= 6953 1
* 6844 17
* 1488 1
* 5 606
= 6958 6959
spec 85 17 5355
spec 6960 17 6961
* 70 17
* 148 112
= 6964 548
= 606 548
spec 66 17 1294
spec 6966 1 6967
refl 6963
law 6969
subst 6965 70 6844 6968 6970
= 1 6964
spec 5741 1 5742
spec 6943 17 6973
subst 6972 6963 6951 6974 6970
subst 6956 6963 6957 6971 6975
subst 6956 6957 6923 6962 6976
refl 6952
law 6978
subst 6955 6951 6923 6977 6979
* 17 606
= 5829 6981
spec 6944 17 6945
spec 6982 6844 6983
subst 6922 6952 6924 6980 6984
subst 6922 6924 6843 6950 6985
refl 6919
law 6987
subst 6921 6913 6843 6986 6988
+ 1 6916
= 6917 6990
spec 53 5508 1294
refl 6914
law 6993
subst 6991 5802 5508 6992 6994
subst 6918 6919 6907 6989 6995
* 5487 415
+ 6915 5829
= 6997 6998
* 1345 8
* 1345 5
+ 7001 5735
= 7000 7002
all 7003
spec 74 5508 1294
spec 7004 51 7005
spec 6999 6844 7006
subst 6906 6914 6907 6996 7007
subst 6906 6907 6859 6912 7008
refl 6903
law 7010
subst 6905 6897 6859 7009 7011
+ 1 6900
= 6901 7013
= 6899 1
* 51 6844
+ 1458 7016
* 51 1488
+ 1458 7018
= 7019 1
+ 51 7016
+ 51 7018
= 7022 415
spec 56 6844 1294
refl 7021
law 7025
subst 7023 7016 6844 7024 7026
+ 1 7018
= 7019 7028
refl 7017
law 7030
subst 7029 1458 51 1541 7031
subst 7020 7021 6853 7027 7032
* 51 415
+ 1458 55
= 7034 7035
spec 6308 51 6309
spec 7036 6844 7037
subst 7015 7017 6853 7033 7038
refl 6898
law 7040
subst 7014 6896 6853 7039 7041
subst 6902 6903 6860 7012 7042
* 6855 1
+ 55 5829
= 7044 7045
spec 5016 5508 5017
spec 7046 6853 7047
subst 6858 6898 6860 7043 7048
subst 6858 6860 6847 6895 7049
* 6852 711
* 6855 6836
= 7052 7044
= 6836 1
+ 6844 51
+ 1 1488
= 6872 7056
spec 15 6844 1294
spec 7057 51 7058
s 6844
+ 1488 51
= 1 7061
= 7061 1
+ 6844 0
s 7064
+ 1488 0
s 7066
= 7067 193
add0 6844
law 7069
refl 7065
law 7071
subst 7068 7064 6844 7070 7072
addS 6844 0
law 7074
subst 7063 7065 7060 7073 7075
refl 7055
law 7077
subst 7062 7055 7060 7076 7078
= 6836 193
refl 711
law 7081
subst 7080 70 6844 6968 7082
subst 7054 7060 7055 7079 7083
subst 7054 7055 6853 7059 7084
refl 7051
law 7086
subst 7053 711 6853 7085 7087
* 1 6836
= 6849 7089
= 6848 1
+ 5508 51
spec 6910 51 6911
s 5508
+ 5487 51
= 1 7095
= 7095 1
+ 5508 0
s 7098
+ 5487 0
s 7100
= 7101 193
add0 5508
law 7103
refl 7099
law 7105
subst 7102 7098 5508 7104 7106
addS 5508 0
law 7108
subst 7097 7099 7094 7107 7109
refl 7092
law 7111
subst 7096 7092 7094 7110 7112
= 6848 193
spec 6966 5 6967
refl 716
law 7116
subst 7114 69 5508 7115 7117
subst 7091 7094 7092 7113 7118
subst 7091 7092 6852 7093 7119
refl 717
law 7121
subst 7090 716 6852 7120 7122
subst 6851 7051 6854 7088 7123
subst 6851 6854 6847 7050 7124
subst 6850 717 6847 7125 7122
+ 6846 51
+ 1488 5487
+ 6861 7128
+ 7129 51
= 7130 1
+ 51 6845
+ 6843 7132
+ 6861 415
+ 51 6870
= 7134 7135
* 17 5511
+ 7137 8
+ 7137 1
+ 5 7139
= 7138 7140
all 7141
spec 34 6843 1294
spec 7142 51 7143
spec 7136 6845 7144
+ 6845 51
+ 6843 7146
+ 7128 51
+ 6861 7148
= 7149 6870
= 7148 1
+ 6844 6852
+ 1488 415
= 7153 6887
spec 6879 51 6880
spec 7154 5508 7155
+ 6844 7092
+ 1488 7095
= 7158 6872
refl 7157
law 7160
subst 7159 7092 6852 7093 7161
+ 7128 1
+ 1488 6908
= 7163 7164
+ 1780 5
+ 7166 1
= 7167 6875
all 7168
spec 23 6844 1294
spec 7169 5508 7170
spec 7165 51 7171
subst 7151 7157 7152 7162 7172
subst 7151 7152 7132 7156 7173
refl 7147
law 7175
subst 7150 7146 7132 7174 7176
+ 7129 1
+ 6861 7163
= 7178 7179
+ 7137 5
+ 7181 1
= 7182 7138
all 7183
spec 23 6843 1294
spec 7184 6845 7185
spec 7180 51 7186
subst 7131 7147 7133 7177 7187
subst 7131 7133 6847 7145 7188
s 6846
= 1 7130
+ 6846 0
s 7192
+ 7129 0
s 7194
= 7195 193
add0 6846
law 7197
refl 7193
law 7199
subst 7196 7192 6846 7198 7200
addS 6846 0
law 7202
subst 7131 7193 7190 7201 7203
refl 7127
law 7205
subst 7191 7127 7190 7204 7206
= 6840 193
= 6839 1
* 1 5508
+ 7210 5
+ 1 7211
* 17 7212
* 5 5487
+ 7214 17
+ 5 7215
* 112 7216
= 7217 1
* 17 7211
+ 70 7219
* 112 7215
+ 148 7221
= 7222 1
+ 6844 7219
+ 1488 7221
= 7225 6872
= 7221 1
* 17 7210
+ 7228 69
* 112 7214
+ 7230 662
= 7231 1
+ 6843 69
+ 6861 662
= 7234 6870
refl 7233
law 7236
subst 7235 69 5508 7115 7237
+ 1 662
= 7231 7239
= 7230 1
* 17 5508
* 1 7242
* 5 6196
= 7244 59
= 6196 1
* 5508 17
spec 6982 17 6983
* 69 17
= 6202 548
refl 7249
law 7251
subst 7250 69 5508 7115 7252
= 1 6202
* 662 1
* 112 70
= 7255 7256
spec 5741 5 5742
spec 7257 17 7258
subst 7254 7249 7242 7259 7252
subst 7246 7249 7247 7253 7260
subst 7246 7247 6842 7248 7261
refl 7243
law 7263
subst 7245 7242 6842 7262 7264
* 6844 5508
spec 6960 5508 6961
* 70 5508
* 148 5487
= 7269 5488
refl 7268
law 7271
subst 7270 70 6844 6968 7272
= 1 7269
spec 6943 5508 6973
subst 7274 7268 7228 7275 7272
subst 7241 7268 7266 7273 7276
subst 7241 7266 7243 7267 7277
subst 7241 7243 6843 7265 7278
refl 7229
law 7280
subst 7240 7228 6843 7279 7281
subst 7232 7233 6859 7238 7282
+ 7214 1
* 112 7284
+ 7230 606
= 7285 7286
spec 5708 7210 5709
spec 7287 5 7288
subst 7227 7229 6859 7283 7289
refl 7224
law 7291
subst 7226 7219 6859 7290 7292
+ 1 7221
= 7222 7294
refl 7220
law 7296
subst 7295 70 6844 6968 7297
subst 7223 7224 6865 7293 7298
spec 5708 1 5709
spec 4860 7211 7300
subst 7218 7220 6865 7299 7301
subst 7218 6865 6846 6882 7302
= 6839 606
= 6838 1
+ 7211 1
+ 7215 5
= 7307 1
+ 7210 13
+ 7214 8
+ 5 7284
= 7310 7311
* 17 1345
+ 7313 8
+ 7313 1
+ 5 7315
= 7314 7316
all 7317
spec 34 7210 1294
spec 7318 1 7319
spec 7312 5 7320
+ 7210 8
+ 7214 18
= 7323 7284
refl 7322
law 7325
subst 7324 8 13 5062 7326
+ 7215 1
+ 7214 25
= 7328 7329
+ 7313 5
+ 7331 1
= 7332 7314
all 7333
spec 23 7210 1294
spec 7334 5 7335
spec 7330 1 7336
subst 7308 7322 7309 7327 7337
subst 7308 7309 7212 7321 7338
= 6838 13
= 6837 1
* 5 6853
* 17 6856
= 7343 1
+ 5 7210
spec 4151 7210 4152
* 5 6844
+ 4844 7347
* 17 1488
+ 4847 7349
= 7350 1
+ 5 7347
+ 17 7349
= 7353 25
= 7349 1
* 64 17
spec 5811 17 5812
* 59 17
* 69 112
= 7359 548
refl 7358
law 7361
subst 7360 59 64 6936 7362
= 1 7359
spec 84 17 6946
subst 7364 7358 7347 7365 7362
subst 7355 7358 7356 7363 7366
subst 7355 7356 7210 7357 7367
refl 7352
law 7369
subst 7354 7347 7210 7368 7370
+ 1 7349
= 7350 7372
refl 7348
law 7374
subst 7373 4844 5 4870 7375
subst 7351 7352 7345 7371 7376
spec 4877 6844 4878
subst 7344 7348 7345 7377 7378
subst 7344 7345 7211 7346 7379
= 6837 70
refl 712
law 7382
subst 7381 711 6853 7085 7383
subst 7341 7342 7211 7380 7384
refl 713
law 7386
subst 7340 712 7211 7385 7387
subst 7305 7306 7212 7339 7388
refl 714
law 7390
subst 7304 713 7212 7389 7391
subst 7209 7213 6846 7303 7392
refl 715
law 7394
subst 7208 714 6846 7393 7395
subst 6841 7190 7127 7207 7396
subst 6841 7127 6847 7189 7397
subst 6841 6847 717 7126 7398
gen 7399
gen 7400
gen 7401
mp 721 6835 7402
intro 7403
* 2098 5
* 2768 1
s 7406
= 7405 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
= 58 225
imp 7415 89
all 7416
spec 3587 193 1294
spec 419 1 1294
mp 419 7418 7419
= 113 127
imp 7421 89
all 7422
imp 7423 89
imp 853 186
imp 3461 7425
spec 6486 17 6487
spec 7426 112 7427
+ 193 5
= 7429 17
spec 730 5 1294
+ 6 17
= 7432 1
+ 51 13
+ 168 5
= 1 7435
= 7435 1
+ 51 17
+ 7438 5
= 7439 1
+ 51 18
= 7441 415
refl 6339
law 7443
subst 7442 8 13 5062 7444
+ 7438 1
+ 51 25
= 7446 7447
spec 6891 5 6892
spec 7448 1 7449
subst 7440 6339 7434 7445 7450
= 7435 13
= 168 1
+ 5 51
spec 4151 51 4152
+ 17 51
= 1 7456
= 7456 1
+ 5 0
s 7459
+ 17 0
s 7461
= 7462 193
add0 5
law 7464
refl 7460
law 7466
subst 7463 7459 5 7465 7467
addS 5 0
law 7469
subst 7458 7460 6 7468 7470
refl 7454
law 7472
subst 7457 7454 6 7471 7473
subst 7453 7454 5012 7455 7474
refl 7
law 7476
subst 7452 6 5012 7475 7477
subst 7437 6889 7434 7451 7478
subst 7436 7 7434 7479 7477
+ 415 5
spec 6891 1 6892
spec 6890 5 7482
= 7432 42
= 6 1
spec 15 1 1294
spec 14 51 7486
= 1 7454
= 7454 1
s 1550
= 7460 193
add0 1
law 7492
refl 7490
law 7494
subst 7491 1550 1 7493 7495
addS 1 0
law 7497
subst 7489 7490 193 7496 7498
refl 1568
law 7500
subst 7488 1568 193 7499 7501
subst 7485 1568 415 7487 7502
refl 7429
law 7504
subst 7484 193 415 7503 7505
subst 7433 7481 7434 7483 7506
subst 7433 7434 7 7480 7507
subst 7433 7 17 1294 7508
mp 7430 7431 7509
intro 7510
mp 732 7428 7511
mp 7424 7512 1294
mp 4173 7420 7513
* 3741 5
s 6758
= 7515 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
* 2098 1
* 2097 2097
* 2097 7525
s 7526
= 7524 7527
imp 7528 89
all 7529
= 415 2097
imp 7531 89
all 7532
imp 7533 89
spec 660 689 1294
= 415 231
imp 7536 89
all 7537
imp 7538 89
imp 597 7539
imp 4356 7540
spec 604 168 1294
spec 7541 225 7542
mp 4352 7543 4387
mp 3634 7544 1294
mp 7534 7535 7545
* 226 501
s 7547
* 7548 5
s 6743
= 7549 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
* 223 17
* 223 3740
* 7558 7559
+ 7560 5
* 3741 7561
= 7562 7516
imp 7563 89
all 7564
imp 7565 89
* 246 5
* 246 2097
* 7567 7568
+ 7569 1
spec 7555 7570 1294
* 2098 7570
* 2768 7569
s 7573
= 7572 7574
spec 7564 7569 1294
= 7562 1
* 2098 7569
+ 7578 7524
* 3741 7560
+ 7580 7515
= 7581 1
+ 7578 7527
* 3740 3740
* 3740 7584
s 7585
+ 7580 7586
= 7587 1
* 806 7569
s 7589
+ 7578 7590
* 2681 7560
s 7592
+ 7580 7593
= 7594 1
+ 2098 806
* 7596 7569
s 7597
+ 3741 2681
* 7599 7560
s 7600
* 1 7560
s 7602
= 7601 7603
= 1 2797
= 2797 1
+ 246 168
* 7607 362
s 7608
+ 223 246
* 7610 449
s 7611
= 7612 1
+ 2097 806
s 7614
= 1 7599
+ 3741 1
+ 3740 1
s 7618
= 7617 7619
spec 11 2097 1294
spec 7620 806 7621
refl 7596
law 7623
subst 7616 7596 7615 7622 7624
= 7612 193
* 7610 1
+ 234 251
= 7627 7628
+ 226 5
* 7630 1
* 226 1
+ 7632 59
= 7631 7633
all 7634
spec 80 246 1294
spec 7635 168 7636
spec 7629 362 7637
refl 7609
law 7639
subst 7626 7608 7614 7638 7640
subst 7613 7615 7596 7625 7641
* 1 449
s 7643
= 2797 7644
+ 246 17
s 7646
= 1 7610
addS 246 17
law 7649
refl 7607
law 7651
subst 7648 7607 7647 7650 7652
= 226 193
+ 223 112
= 1 7655
refl 7646
law 7657
subst 7656 7646 127 1294 7658
refl 223
law 7660
subst 7654 127 7646 7659 7661
subst 5024 7647 7607 7653 7662
refl 2768
law 7664
subst 7645 223 7607 7663 7665
subst 7606 7609 7596 7642 7666
subst 7605 2768 7596 7667 7665
refl 7598
law 7669
subst 7604 7596 2768 7668 7670
+ 7578 7589
s 7672
+ 7580 7592
s 7674
= 7675 193
= 1 7600
* 7599 1
* 3741 1
* 2681 1
+ 7679 7680
= 7678 7681
+ 7548 5
* 7683 1
* 7548 1
+ 7685 59
= 7684 7686
all 7687
spec 80 2098 1294
spec 7688 806 7689
spec 7682 7569 7690
refl 7597
law 7692
subst 7677 7597 7672 7691 7693
refl 7673
law 7695
subst 7676 7672 7597 7694 7696
addS 7578 7589
law 7698
subst 7595 7673 7598 7697 7699
subst 7595 7598 7574 7671 7700
+ 7580 193
= 7587 7702
= 1 7592
= 7592 1
* 168 7567
* 362 7568
* 7706 7707
* 449 7559
* 1 7709
= 7710 7585
* 246 7558
= 1 7712
= 7712 1
* 168 5
* 246 7715
* 246 17
* 223 7717
= 7718 234
refl 7716
law 7720
subst 7719 7715 362 1294 7721
+ 7214 1488
+ 5508 7723
+ 5 7724
= 1 7718
= 7718 1
+ 5 5508
* 5649 7728
* 4993 5491
= 7730 1
+ 7728 7723
+ 5491 1
+ 17 6908
= 7733 7734
spec 4749 5508 4750
spec 7735 7723 7736
* 51 7728
* 112 7728
+ 7738 7739
* 51 5491
* 127 5491
+ 7741 7742
= 7743 1
+ 7728 7739
+ 5491 7742
= 7746 7733
= 7742 1
+ 1488 7214
+ 1 1780
= 6876 7750
spec 15 1488 1294
spec 7751 7214 7752
* 112 5508
+ 148 7754
* 127 5487
+ 146 7756
= 7757 1
+ 1488 7754
+ 1780 7756
= 7760 6876
= 7756 1
* 5 662
* 17 5481
= 7764 70
refl 7763
law 7766
subst 7765 662 5487 5903 7767
* 1488 17
* 1780 1
* 17 5358
= 7770 7771
spec 6944 112 6945
spec 7772 17 7773
* 148 17
* 146 112
= 7776 548
refl 7775
law 7778
subst 7777 148 1488 6237 7779
= 1 7776
* 146 1
* 127 70
= 7782 7783
spec 6212 5 6213
spec 7784 17 7785
subst 7781 7775 7754 7786 7779
subst 7762 7775 7769 7780 7787
subst 7762 7769 7763 7774 7788
subst 7762 7763 7214 7768 7789
refl 7759
law 7791
subst 7761 7754 7214 7790 7792
+ 1 7756
= 7757 7794
refl 7755
law 7796
subst 7795 148 1488 6237 7797
subst 7758 7759 7749 7793 7798
* 127 25
+ 146 5358
= 7800 7801
* 225 8
+ 5360 5009
= 7803 7804
all 7805
spec 74 112 1294
spec 7806 5 7807
spec 7802 5508 7808
subst 7748 7755 7749 7799 7809
subst 7748 7749 7723 7753 7810
refl 7745
law 7812
subst 7747 7739 7723 7811 7813
+ 1 7742
= 7743 7815
= 7741 1
* 51 5508
+ 343 7818
+ 1991 6283
= 7820 1
+ 5 7818
+ 17 6283
= 7823 25
spec 56 5508 1294
refl 7822
law 7826
subst 7824 7818 5508 7825 7827
+ 1 6283
= 7820 7829
refl 7819
law 7831
subst 7830 343 5 6297 7832
subst 7821 7822 7728 7828 7833
spec 6304 5508 6310
subst 7817 7819 7728 7834 7835
refl 7740
law 7837
subst 7816 7738 7728 7836 7838
subst 7744 7745 7732 7814 7839
spec 6405 7728 6406
subst 7731 7740 7732 7840 7841
subst 7731 7732 7725 7737 7842
* 5649 7715
* 4993 7717
= 7845 6403
= 7717 1
* 7438 5
* 5649 17
= 7849 1
+ 343 69
+ 1991 662
= 7852 1
+ 5 69
+ 17 662
= 7855 25
refl 7854
law 7857
subst 7856 69 5508 7115 7858
= 7852 7239
refl 7851
law 7861
subst 7860 343 5 6297 7862
subst 7853 7854 7728 7859 7863
= 6384 6387
spec 5016 17 5017
spec 7865 5 7866
subst 7850 7851 7728 7864 7867
= 7717 6844
= 246 1
spec 3264 51 3265
= 1 5857
= 5857 1
= 5862 193
add0 17
law 7875
refl 7462
law 7877
subst 7874 7461 17 7876 7878
addS 17 0
law 7880
subst 7873 7462 168 7879 7881
refl 7456
law 7883
subst 7872 7456 168 7882 7884
subst 7870 7456 7438 7871 7885
refl 7715
law 7887
subst 7869 168 7438 7886 7888
subst 7847 7848 7728 7868 7889
refl 7844
law 7891
subst 7846 7715 7728 7890 7892
* 1 7717
= 7718 7894
subst 7895 246 5649 5875 7721
subst 7727 7844 7729 7893 7896
subst 7727 7729 7725 7843 7897
subst 7726 7716 7725 7898 7721
+ 5 1488
* 7438 7900
+ 17 1780
* 5649 7902
= 7903 1
+ 5508 7214
+ 7900 7905
+ 5487 7313
+ 7902 7907
= 7908 1
+ 1488 7905
+ 5 7910
+ 1780 7907
+ 17 7912
= 7913 25
= 7912 1
+ 5508 7749
+ 1780 7313
+ 5487 7917
= 7918 6908
refl 7916
law 7920
subst 7919 7749 7723 7753 7921
+ 1780 6908
+ 5487 6876
= 7923 7924
+ 989 8
+ 989 1
+ 5 7927
= 7926 7928
all 7929
spec 34 1488 1294
spec 7930 5508 7931
spec 7925 7214 7932
subst 7915 7916 7724 7922 7933
refl 7911
law 7935
subst 7914 7910 7724 7934 7936
+ 7902 1
+ 17 6876
= 7938 7939
spec 4749 1488 4750
spec 7940 7905 7941
subst 7909 7911 7725 7937 7942
* 51 7900
* 17 7900
+ 7944 7945
* 51 7902
* 112 7902
+ 7947 7948
= 7949 1
+ 7900 7945
+ 7902 7948
= 7952 7938
= 7948 1
+ 69 7349
* 112 1780
+ 662 7956
= 7957 1
+ 5508 7349
+ 5487 7956
= 7960 6908
= 7956 1
* 5508 112
spec 6982 112 6983
* 662 127
= 7965 5350
refl 7359
law 7967
subst 7966 69 5508 7115 7968
= 1 7965
spec 7257 112 7258
subst 7970 7359 7349 7971 7968
subst 7962 7359 7963 7969 7972
subst 7962 7963 7214 7964 7973
refl 7959
law 7975
subst 7961 7349 7214 7974 7976
+ 1 7956
= 7957 7978
refl 7955
law 7980
subst 7979 69 5508 7115 7981
subst 7958 7959 7905 7977 7982
* 112 25
+ 662 606
= 7984 7985
spec 5708 5 5709
spec 7986 1488 7987
subst 7954 7955 7905 7983 7988
refl 7951
law 7990
subst 7953 7945 7905 7989 7991
+ 1 7948
= 7949 7993
= 7947 1
+ 343 7018
* 51 1780
+ 1991 7997
= 7998 1
+ 5 7018
+ 17 7997
= 8001 25
spec 56 1488 1294
refl 8000
law 8004
subst 8002 7018 1488 8003 8005
+ 1 7997
= 7998 8007
refl 7996
law 8009
subst 8008 343 5 6297 8010
subst 7999 8000 7900 8006 8011
spec 6304 1488 6310
subst 7995 7996 7900 8012 8013
refl 7946
law 8015
subst 7994 7944 7900 8014 8016
subst 7950 7951 7906 7992 8017
spec 7865 7900 7866
subst 7904 7946 7906 8018 8019
subst 7904 7906 7725 7943 8020
* 7438 7567
* 5649 7558
= 8023 6384
= 7558 1
* 5649 5
* 4993 17
= 8027 1
+ 343 148
+ 1991 146
= 8030 1
+ 5 148
+ 17 146
= 8033 25
refl 8032
law 8035
subst 8034 148 1488 6237 8036
+ 1 146
= 8030 8038
refl 8029
law 8040
subst 8039 343 5 6297 8041
subst 8031 8032 7900 8037 8042
spec 6405 5 6406
subst 8028 8029 7900 8043 8044
= 7558 6844
refl 7567
law 8047
subst 8046 246 5649 5875 8048
subst 8025 8026 7900 8045 8049
refl 8022
law 8051
subst 8024 7567 7900 8050 8052
* 1 7558
= 7712 8054
refl 7706
law 8056
subst 8055 168 7438 7886 8057
subst 7714 8022 7901 8053 8058
subst 7714 7901 7725 8021 8059
subst 7714 7725 7716 7899 8060
subst 7714 7716 2097 7722 8061
subst 7713 7706 2097 8062 8057
* 3740 1
= 8064 7585
= 1 7709
= 7709 1
* 362 246
* 8068 2097
* 449 223
* 8070 3740
* 1 3740
= 8071 8072
* 449 1
= 8074 7643
spec 66 362 1294
spec 8075 246 8076
refl 8069
law 8078
subst 8073 8068 2097 8077 8079
= 1 8071
* 8070 1
* 449 234
= 8082 8083
* 501 5
* 8085 1
* 501 59
= 8086 8087
all 8088
spec 86 362 1294
spec 8089 246 8090
spec 8084 2097 8091
subst 8081 8069 7707 8092 8079
subst 8067 8069 7525 8080 8093
refl 7707
law 8095
subst 8066 7707 7525 8094 8096
refl 7526
law 8098
subst 8065 7525 7707 8097 8099
subst 7711 2097 7706 8063 8100
* 7558 1
* 2681 8102
* 7712 8074
= 8103 8104
* 2727 59
* 501 1
* 231 8107
= 8106 8108
all 8109
* 226 17
* 8111 59
* 521 70
= 8112 8113
all 8114
all 8115
spec 668 168 1294
spec 8116 362 8117
spec 8110 7567 8118
spec 8105 7568 8119
subst 7705 7708 7526 8101 8120
refl 7589
law 8122
subst 7704 7589 7526 8121 8123
refl 7583
law 8125
subst 7703 7526 7589 8124 8126
subst 7588 7591 7574 7701 8127
+ 7580 1
= 7581 8129
refl 7579
law 8131
subst 8130 7524 7527 1294 8132
subst 7582 7583 7574 8128 8133
+ 7560 1
* 3741 8135
+ 7580 7679
= 8136 8137
* 7548 8
+ 7549 7685
= 8139 8140
all 8141
spec 74 2098 1294
spec 8142 7569 8143
spec 8138 1 8144
subst 7577 7579 7574 8134 8145
mp 7575 7576 8146
intro 8147
mp 7566 7571 8148
intro 8149
mp 7557 1294 8150
intro 8151
gen 8152
mp 7530 7546 8153
intro 8154
dne 8155
mp 7523 1294 8156
intro 8157
gen 8158
mp 7417 7514 8159
intro 8160
dne 8161
mp 7414 1294 8162
intro 8163
gen 8164
mp 218 1294 8165
intro 8166
dne 8167
intro 8168
intro 8169
intro 8170
intro 8171
gen 8172
gen 8173
gen 8174
gen 8175
mp 710 7404 8176
intro 8177
* 5481 69
= 8179 1
* 112 83
* 112 69
* 127 8182
= 8183 1
* 112 5810
* 146 148
= 1 8186
spec 7784 70 7785
refl 664
law 8189
subst 8187 664 8185 8188 8190
= 8183 5358
= 8182 1
* 17 148
= 1 8194
= 8194 1
= 8194 70
refl 5810
law 8198
subst 8197 70 6844 6968 8199
subst 8196 7347 7210 7368 8200
subst 8195 5810 7210 8201 8199
* 17 64
= 7754 1
* 1 69
= 7763 59
refl 8205
law 8207
subst 8206 69 5508 7115 8208
* 6844 5
spec 6960 5 6961
* 70 5
= 7775 6844
refl 8212
law 8214
subst 8213 70 6844 6968 8215
= 1 7775
spec 6943 5 6973
subst 8217 8212 8203 8218 8215
subst 8204 8212 8210 8216 8219
subst 8204 8210 8205 8211 8220
subst 8204 8205 7210 8209 8221
= 8182 606
refl 83
law 8224
subst 8223 59 64 6936 8225
subst 8193 8203 7210 8222 8226
subst 8193 7210 5810 8202 8227
refl 8181
law 8229
subst 8192 83 5810 8228 8230
subst 8184 8185 664 8191 8231
spec 6211 59 6214
subst 8180 8181 664 8232 8233
gen 8234
gen 8235
gen 8236
gen 8237
mp 669 8178 8238
intro 8239
spec 651 1 1294
mp 597 8241 1294
* 168 1
* 17 1305
s 8244
= 8243 8245
imp 8246 89
all 8247
imp 8248 89
s 59
* 6 8250
= 8251 655
spec 8247 8250 1294
s 64
* 193 8254
* 1 1
* 1 8256
s 8257
= 8255 8258
subst 2368 5 193 1294 2370
* 6 5
s 8261
* 2352 8262
= 8263 1
+ 8256 8257
+ 8256 8265
+ 8256 8266
+ 1 8267
+ 1 8268
+ 1 8269
+ 51 8270
+ 51 8271
* 193 193
* 193 8273
s 8274
* 6 6
* 6 8276
s 8277
= 1 8278
= 8278 1
+ 8271 51
+ 653 654
+ 653 8282
+ 653 8283
+ 5 8284
+ 5 8285
+ 5 8286
+ 51 8287
+ 8288 51
= 8289 1
+ 8270 51
+ 51 8291
+ 8287 51
+ 51 8293
= 8294 415
= 8293 1
+ 51 8269
+ 1 8297
spec 6340 8269 6342
+ 8269 51
+ 1 8300
+ 8286 51
+ 5 8302
= 8303 8
= 8302 1
+ 51 8268
+ 1 8306
spec 6340 8268 6342
+ 8268 51
+ 1 8309
+ 8285 51
+ 5 8311
= 8312 8
= 8311 1
+ 51 8267
+ 1 8315
spec 6340 8267 6342
+ 8267 51
+ 1 8318
+ 8284 51
+ 5 8320
= 8321 8
= 8320 1
+ 51 8266
+ 8256 8324
+ 653 415
+ 653 1
+ 51 8327
= 8326 8328
+ 1305 8
+ 5 1306
= 8330 8331
all 8332
spec 34 8256 1294
spec 8333 51 8334
spec 8329 8266 8335
+ 8266 51
+ 8256 8337
+ 8283 51
+ 653 8339
= 8340 8327
= 8339 1
+ 51 8265
+ 8256 8343
spec 8329 8265 8335
+ 8265 51
+ 8256 8346
+ 8282 51
+ 653 8348
= 8349 8327
= 8348 1
+ 51 8257
+ 8256 8352
spec 8329 8257 8335
+ 8257 51
+ 8256 8355
+ 654 51
+ 653 8357
= 8358 8327
+ 654 1
+ 1 654
= 8360 8361
spec 15 8257 1294
spec 8362 51 8363
refl 8356
law 8365
subst 8359 8355 8352 8364 8366
+ 8282 1
+ 653 8360
= 8368 8369
+ 1305 5
+ 8371 1
= 8372 8330
all 8373
spec 23 8256 1294
spec 8374 8257 8375
spec 8370 51 8376
subst 8351 8356 8353 8367 8377
subst 8351 8353 8343 8354 8378
refl 8347
law 8380
subst 8350 8346 8343 8379 8381
+ 8283 1
+ 653 8368
= 8383 8384
spec 8374 8265 8375
spec 8385 51 8386
subst 8342 8347 8344 8382 8387
subst 8342 8344 8324 8345 8388
refl 8338
law 8390
subst 8341 8337 8324 8389 8391
+ 8284 1
+ 653 8383
= 8393 8394
spec 8374 8266 8375
spec 8395 51 8396
subst 8323 8338 8325 8392 8397
subst 8323 8325 8315 8336 8398
refl 8319
law 8400
subst 8322 8318 8315 8399 8401
+ 8285 1
+ 5 8393
= 8403 8404
spec 22 8267 4792
spec 8405 51 8406
subst 8314 8319 8316 8402 8407
subst 8314 8316 8306 8317 8408
refl 8310
law 8410
subst 8313 8309 8306 8409 8411
+ 8286 1
+ 5 8403
= 8413 8414
spec 22 8268 4792
spec 8415 51 8416
subst 8305 8310 8307 8412 8417
subst 8305 8307 8297 8308 8418
refl 8301
law 8420
subst 8304 8300 8297 8419 8421
+ 8287 1
+ 5 8413
= 8423 8424
spec 22 8269 4792
spec 8425 51 8426
subst 8296 8301 8298 8422 8427
subst 8296 8298 8271 8299 8428
refl 8292
law 8430
subst 8295 8291 8271 8429 8431
+ 8288 1
+ 51 8423
= 8433 8434
spec 6891 8270 6892
spec 8435 51 8436
subst 8290 8292 8272 8432 8437
s 8271
= 1 8289
+ 8271 0
s 8441
+ 8288 0
s 8443
= 8444 193
add0 8271
law 8446
refl 8442
law 8448
subst 8445 8441 8271 8447 8449
addS 8271 0
law 8451
subst 8290 8442 8439 8450 8452
refl 8281
law 8454
subst 8440 8281 8439 8453 8455
= 8278 193
= 8277 1
+ 1 8256
+ 1 8459
+ 51 8460
* 415 8461
+ 5 653
+ 5 8463
+ 51 8464
* 5012 8465
= 8466 1
+ 1 8266
+ 8461 8468
+ 5 8283
+ 8465 8470
= 8471 1
+ 8460 8468
+ 51 8473
+ 8464 8470
+ 51 8475
= 8476 415
= 8475 1
+ 8459 8468
+ 1 8479
+ 8463 8470
+ 5 8481
= 8482 8
= 8481 1
+ 8256 8468
+ 1 8485
+ 653 8470
+ 5 8487
= 8488 8
+ 653 8
+ 5 8327
= 8490 8491
spec 8333 1 8334
spec 8492 8266 8493
refl 8486
law 8495
subst 8489 8485 8268 8494 8496
+ 8463 1
= 8498 8491
spec 22 8256 4792
spec 8499 8468 8500
subst 8484 8486 8269 8497 8501
refl 8480
law 8503
subst 8483 8479 8269 8502 8504
+ 8464 1
+ 5 8498
= 8506 8507
spec 22 8459 4792
spec 8508 8468 8509
subst 8478 8480 8270 8505 8510
refl 8474
law 8512
subst 8477 8473 8270 8511 8513
+ 8465 1
+ 51 8506
= 8515 8516
spec 6891 8460 6892
spec 8517 8468 8518
subst 8472 8474 8271 8514 8519
* 51 8461
* 1 8461
+ 8521 8522
* 51 8465
* 5 8465
+ 8524 8525
= 8526 1
+ 8461 8522
+ 8465 8525
= 8529 8515
= 8525 1
* 1 8460
+ 52 8532
* 5 8464
+ 4844 8534
= 8535 1
+ 1 8532
+ 5 8534
= 8538 8
= 8534 1
* 1 8459
+ 8256 8541
* 5 8463
+ 653 8543
= 8544 8327
* 5 8
+ 653 59
= 8546 8547
spec 73 1 4898
spec 8548 8256 8549
refl 8542
law 8551
subst 8545 8541 8265 8550 8552
spec 8548 8459 8549
subst 8540 8542 8266 8553 8554
refl 8537
law 8556
subst 8539 8532 8266 8555 8557
+ 1 8534
= 8535 8559
refl 8533
law 8561
subst 8560 52 1 4906 8562
subst 8536 8537 8468 8558 8563
spec 4913 8460 4914
subst 8531 8533 8468 8564 8565
refl 8528
law 8567
subst 8530 8522 8468 8566 8568
+ 1 8525
= 8526 8570
= 8524 1
* 51 8460
+ 1458 8573
* 51 8464
+ 1458 8575
= 8576 1
+ 51 8573
+ 51 8575
= 8579 415
= 8575 1
* 51 8459
+ 55 8582
* 51 8463
+ 343 8584
= 8585 1
+ 1 8582
+ 5 8584
= 8588 8
= 8584 1
* 51 8256
+ 55 8591
* 51 653
+ 343 8593
= 8594 1
+ 1 8591
+ 5 8593
= 8597 8
spec 56 8256 1294
refl 8596
law 8600
subst 8598 8591 8256 8599 8601
+ 1 8593
= 8594 8603
refl 8592
law 8605
subst 8604 55 1 1381 8606
subst 8595 8596 8459 8602 8607
spec 6308 1 6309
spec 6307 8256 8609
subst 8590 8592 8459 8608 8610
refl 8587
law 8612
subst 8589 8582 8459 8611 8613
+ 1 8584
= 8585 8615
refl 8583
law 8617
subst 8616 55 1 1381 8618
subst 8586 8587 8460 8614 8619
spec 6307 8459 8609
subst 8581 8583 8460 8620 8621
refl 8578
law 8623
subst 8580 8573 8460 8622 8624
+ 1 8575
= 8576 8626
refl 8574
law 8628
subst 8627 1458 51 1541 8629
subst 8577 8578 8461 8625 8630
spec 7036 8460 7037
subst 8572 8574 8461 8631 8632
refl 8523
law 8634
subst 8571 8521 8461 8633 8635
subst 8527 8528 8469 8569 8636
spec 5016 1 5017
spec 5015 8461 8638
subst 8467 8523 8469 8637 8639
subst 8467 8469 8271 8520 8640
* 415 8273
* 5012 8276
= 8643 5013
= 8276 1
* 415 415
* 5012 5012
= 8647 1
+ 415 8459
spec 6890 8459 7482
* 1 415
+ 7034 8651
* 51 5012
* 5 5012
+ 8653 8654
= 8655 1
+ 415 8651
+ 5012 8654
= 8658 6889
= 8654 1
+ 52 8256
+ 4844 653
+ 1 653
= 8662 8663
refl 8661
law 8665
subst 8664 52 1 4906 8666
spec 4913 1 4914
subst 8660 8661 8459 8667 8668
refl 8657
law 8670
subst 8659 8651 8459 8669 8671
+ 1 8654
= 8655 8673
= 8653 1
+ 1458 343
= 8676 1
+ 51 55
+ 51 343
= 8679 415
refl 8678
law 8681
subst 8680 55 1 1381 8682
+ 1 343
= 8676 8684
refl 7035
law 8686
subst 8685 1458 51 1541 8687
subst 8677 8678 415 8683 8688
spec 7036 1 7037
subst 8675 7035 415 8689 8690
refl 8652
law 8692
subst 8674 7034 415 8691 8693
subst 8656 8657 8649 8672 8694
spec 5015 415 8638
subst 8648 8652 8649 8695 8696
subst 8648 8649 8461 8650 8697
* 415 193
* 5012 6
= 8700 5013
refl 8699
law 8702
subst 8701 193 415 7503 8703
* 1 6
= 8276 8705
refl 8273
law 8707
subst 8706 193 415 7503 8708
subst 8645 8699 8646 8704 8709
subst 8645 8646 8461 8698 8710
refl 8642
law 8712
subst 8644 8273 8461 8711 8713
* 1 8276
= 8277 8715
refl 8274
law 8717
subst 8716 193 415 7503 8718
subst 8458 8642 8462 8714 8719
subst 8458 8462 8271 8641 8720
refl 8275
law 8722
subst 8457 8274 8271 8721 8723
subst 8280 8439 8281 8456 8724
subst 8280 8281 8272 8438 8725
subst 8279 8275 8272 8726 8723
+ 51 415
+ 51 8459
* 8728 8729
+ 51 5012
+ 51 8463
* 8731 8732
= 8733 1
+ 1 8468
+ 51 8735
+ 8729 8736
+ 5 8470
+ 51 8738
+ 8732 8739
= 8740 1
+ 8459 8736
+ 51 8742
+ 8463 8739
+ 51 8744
= 8745 415
= 8744 1
+ 8256 8736
+ 1 8748
+ 653 8739
+ 5 8750
= 8751 8
= 8750 1
+ 8256 8735
+ 51 8754
+ 653 8738
+ 51 8756
= 8757 415
= 8756 1
spec 8492 8468 8493
subst 8759 8486 8269 8497 8760
refl 8755
law 8762
subst 8758 8754 8269 8761 8763
spec 8329 8735 8335
subst 8753 8755 8297 8764 8765
refl 8749
law 8767
subst 8752 8748 8297 8766 8768
spec 8499 8736 8500
subst 8747 8749 8298 8769 8770
subst 8747 8298 8271 8299 8771
refl 8743
law 8773
subst 8746 8742 8271 8772 8774
+ 8732 1
+ 51 8498
= 8776 8777
spec 6891 8459 6892
spec 8778 8736 8779
subst 8741 8743 8272 8775 8780
* 51 8729
* 415 8729
+ 8782 8783
* 51 8732
* 5012 8732
+ 8785 8786
= 8787 1
+ 8729 8783
+ 8732 8786
= 8790 8776
= 8786 1
+ 1 8265
+ 8729 8793
+ 5 8282
+ 8732 8795
= 8796 1
+ 8459 8793
+ 51 8798
+ 8463 8795
+ 51 8800
= 8801 415
= 8800 1
+ 8256 8793
+ 1 8804
+ 653 8795
+ 5 8806
= 8807 8
spec 8492 8265 8493
refl 8805
law 8810
subst 8808 8804 8468 8809 8811
spec 8499 8793 8500
subst 8803 8805 8735 8812 8813
refl 8799
law 8815
subst 8802 8798 8735 8814 8816
spec 8778 8793 8779
subst 8797 8799 8736 8817 8818
* 1 8729
+ 8782 8820
* 5 8732
+ 8785 8822
= 8823 1
+ 8729 8820
+ 8732 8822
= 8826 8776
= 8822 1
+ 52 8541
+ 4844 8543
= 8830 1
+ 1 8541
+ 5 8543
= 8833 8
refl 8832
law 8835
subst 8834 8541 8265 8550 8836
+ 1 8543
= 8830 8838
refl 8829
law 8840
subst 8839 52 1 4906 8841
subst 8831 8832 8793 8837 8842
spec 4913 8459 4914
subst 8828 8829 8793 8843 8844
refl 8825
law 8846
subst 8827 8820 8793 8845 8847
+ 1 8822
= 8823 8849
= 8785 1
+ 1458 8582
+ 1458 8584
= 8853 1
+ 51 8582
+ 51 8584
= 8856 415
refl 8855
law 8858
subst 8857 8582 8459 8611 8859
= 8853 8615
refl 8852
law 8862
subst 8861 1458 51 1541 8863
subst 8854 8855 8729 8860 8864
spec 7036 8459 7037
subst 8851 8852 8729 8865 8866
refl 8821
law 8868
subst 8850 8782 8729 8867 8869
subst 8824 8825 8794 8848 8870
spec 5015 8729 8638
subst 8792 8821 8794 8871 8872
subst 8792 8794 8736 8819 8873
refl 8789
law 8875
subst 8791 8783 8736 8874 8876
+ 1 8786
= 8787 8878
refl 8784
law 8880
subst 8879 8782 8729 8867 8881
subst 8788 8789 8737 8877 8882
* 8731 1
+ 55 5013
= 8884 8885
spec 5016 415 5017
spec 8886 8729 8887
subst 8734 8784 8737 8883 8888
subst 8734 8737 8272 8781 8889
* 193 1
s 8891
* 8728 8892
* 8731 8262
= 8894 8884
= 8262 1
+ 8459 51
+ 8463 51
= 8898 1
+ 51 8256
+ 1 8900
spec 6340 8256 6342
+ 8256 51
+ 1 8903
+ 653 51
+ 5 8905
= 8906 8
= 8327 8663
spec 15 8256 1294
spec 8908 51 8909
refl 8904
law 8911
subst 8907 8903 8900 8910 8912
spec 8499 51 8500
subst 8899 8904 8901 8913 8914
subst 8899 8901 8729 8902 8915
s 8459
= 1 8898
+ 8459 0
s 8919
+ 8463 0
s 8921
= 8922 193
add0 8459
law 8924
refl 8920
law 8926
subst 8923 8919 8459 8925 8927
addS 8459 0
law 8929
subst 8899 8920 8917 8928 8930
refl 8897
law 8932
subst 8918 8897 8917 8931 8933
= 8262 193
= 8261 1
* 415 1
* 5012 5
= 8938 1
+ 55 8256
+ 343 653
= 8941 8663
refl 8940
law 8943
subst 8942 55 1 1381 8944
spec 5015 1 8638
subst 8939 8940 8459 8945 8946
= 8261 64
refl 8891
law 8949
subst 8948 193 415 7503 8950
subst 8936 8937 8459 8947 8951
refl 8892
law 8953
subst 8935 8891 8459 8952 8954
subst 8896 8917 8897 8934 8955
subst 8896 8897 8729 8916 8956
refl 8893
law 8958
subst 8895 8892 8729 8957 8959
* 1 8262
= 8263 8961
s 193
= 2352 1
+ 415 51
+ 5012 51
= 8966 1
+ 51 1568
+ 51 7454
= 8969 415
refl 8968
law 8971
subst 8970 1568 415 7487 8972
spec 6890 51 7482
subst 8967 8968 8728 8973 8974
s 415
= 1 8966
+ 415 0
s 8978
+ 5012 0
s 8980
= 8981 193
add0 415
law 8983
refl 8979
law 8985
subst 8982 8978 415 8984 8986
addS 415 0
law 8988
subst 8967 8979 8976 8987 8989
refl 8965
law 8991
subst 8977 8965 8976 8990 8992
= 2352 193
refl 8963
law 8995
subst 8994 193 415 7503 8996
subst 8964 8976 8965 8993 8997
subst 8964 8965 8728 8975 8998
* 8963 8892
refl 9000
law 9001
subst 8962 8963 8728 8999 9002
subst 8264 8893 8730 8960 9003
subst 8264 8730 8272 8890 9004
subst 8264 8272 8275 8727 9005
subst 8259 193 5 8260 9006
mp 8252 8253 9007
intro 9008
mp 8249 1294 9009
intro 9010
gen 9011
mp 196 8242 9012
intro 9013
dne 9014
intro 9015
gen 9016
mp 661 8240 9017
intro 9018
spec 198 1 1294
= 0 1
imp 9021 89
imp 597 9022
spec 189 0 1294
spec 9023 1 9024
mp 597 9025 1294
subst 1126 1 0 1294 1303
mp 9021 9026 9027
intro 9028
mp 192 9020 9029
intro 9030
gen 9031
mp 652 9019 9032
intro 9033
= 8 246
imp 9035 89
all 9036
imp 9037 89
imp 9038 636
imp 597 9039
all 9040
imp 9041 640
imp 9042 89
imp 9043 89
imp 597 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 648 9049
all 9050
= 8 0
imp 9052 89
all 9053
imp 9054 89
imp 9055 636
imp 597 9056
all 9057
imp 9058 200
imp 9059 89
imp 9060 89
imp 597 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
ind 648
= 59 168
imp 9068 89
all 9069
imp 9070 89
imp 9055 9071
imp 597 9072
all 9073
imp 102 89
imp 9074 9075
imp 9076 89
imp 9077 89
imp 419 9078
imp 9079 89
spec 9064 193 1294
mp 419 1294 7419
= 415 0
imp 9083 89
all 9084
imp 9085 89
spec 181 0 1294
imp 108 597
imp 593 9088
all 9089
spec 125 51 1294
spec 9090 1 9091
spec 9089 0 9092
mp 597 9093 1294
mp 9055 9094 1294
mp 9086 9087 9095
intro 9096
dne 9097
intro 9098
intro 9099
gen 9100
mp 9074 1294 9101
mp 102 9102 4117
intro 9103
mp 9077 9082 9104
intro 9105
mp 9080 9081 9106
intro 9107
mp 9066 9067 9108
= 8 223
imp 9110 89
all 9111
imp 9112 89
imp 9113 636
imp 597 9114
all 9115
imp 853 89
imp 9116 9117
imp 9118 89
imp 9119 89
imp 597 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
* 5 168
= 415 9126
imp 9127 89
all 9128
imp 9129 89
* 17 246
= 59 9131
imp 9132 89
all 9133
imp 9134 89
imp 9038 9135
imp 597 9136
all 9137
= 113 9126
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9138 9143
imp 9144 89
imp 9145 89
imp 9130 9146
imp 9147 89
spec 9123 8705 1294
= 415 168
imp 9150 89
all 9151
imp 9152 89
spec 604 1 1294
spec 603 6 9154
mp 597 9155 1294
spec 419 5 1294
mp 9153 9156 9157
mp 9130 1294 9158
= 1 168
imp 9160 89
= 70 112
imp 9162 89
all 9163
imp 9164 89
= 70 148
imp 9166 89
all 9167
imp 9168 89
imp 9165 9169
spec 617 1 1294
spec 616 5 9171
spec 9170 168 9172
imp 677 725
imp 597 9174
spec 9175 1 1294
mp 597 9176 1294
spec 619 17 6724
spec 209 168 6722
mp 9038 9179 1294
mp 9161 9180 1294
mp 263 9178 9181
mp 632 9177 9182
mp 636 9173 9183
mp 9135 1294 9184
intro 9185
= 64 9126
spec 9133 5 1294
= 6844 9131
subst 1126 1 168 1294 1303
* 1 246
= 251 9191
spec 66 168 1294
spec 9192 5 9193
subst 9189 168 1 9190 9194
mp 9187 9188 9195
intro 9196
mp 9135 1294 9197
intro 9198
mp 9161 9186 9199
intro 9200
dne 9201
intro 9202
intro 9203
gen 9204
mp 9138 1294 9205
= 8 9126
imp 9207 89
all 9208
imp 9209 89
spec 3256 1 3257
spec 4297 8705 9211
mp 121 9212 1294
spec 627 1 1294
spec 626 6 9214
mp 9153 9215 9157
mp 9210 9213 9216
mp 9142 9206 9217
intro 9218
mp 9145 9159 9219
intro 9220
mp 9148 9149 9221
intro 9222
intro 9223
mp 121 1294 1294
intro 9225
intro 9226
mp 641 1294 9227
intro 9228
dne 9229
mp 121 9224 9230
intro 9231
mp 639 1294 1294
intro 9233
intro 9234
mp 641 1294 9235
intro 9236
dne 9237
mp 639 9232 9238
intro 9239
mp 642 1294 1294
intro 9241
intro 9242
mp 644 1294 9243
intro 9244
dne 9245
mp 642 9240 9246
intro 9247
mp 644 1294 3439
intro 9249
dne 9250
mp 597 9248 9251
intro 9252
mp 645 9253 1294
mp 9125 1294 9254
intro 9255
gen 9256
mp 647 1294 9257
intro 9258
dne 9259
intro 9260
gen 9261
mp 9051 9109 9262
gen 9263
mp 650 9034 9264
intro 9265
+ 4847 1
= 9267 69
imp 9268 89
all 9269
imp 9270 89
= 25 4847
imp 9272 89
all 9273
imp 9274 89
= 113 5694
imp 9276 89
all 9277
imp 9278 89
+ 5694 1
= 9280 5
imp 9281 89
all 9282
imp 9283 89
imp 9284 121
imp 9279 9285
spec 4298 4844 4299
spec 9286 59 9287
= 5 4844
imp 2330 121
spec 110 5 1294
spec 9290 4844 9291
= 1 4847
refl 4844
law 9294
subst 9293 4844 5 4870 9295
mp 9289 9292 9296
mp 9275 9288 9297
= 9280 148
imp 9299 89
all 9300
imp 9301 89
imp 597 9302
imp 6531 9303
= 147 5705
imp 9305 89
all 9306
imp 9307 89
imp 108 9308
imp 4348 9309
all 9310
= 2971 112
imp 9312 89
all 9313
imp 9314 89
* 225 17
+ 9316 1
= 9317 148
imp 9318 89
all 9319
imp 9320 89
imp 108 9321
imp 9315 9322
all 9323
all 9324
spec 157 5 1294
spec 9325 5 9326
spec 9311 51 9327
spec 9304 1 9328
mp 3474 9329 3476
mp 597 9330 1294
mp 9271 9298 9331
intro 9332
gen 9333
gen 9334
mp 628 9266 9335
intro 9336
+ 7456 1
= 9338 7454
imp 9339 89
all 9340
imp 9341 89
= 5573 18
imp 9343 89
all 9344
imp 9345 89
imp 9346 4295
all 9347
spec 166 5 1294
spec 9348 1 9349
spec 164 51 9350
= 169 7454
imp 9352 89
all 9353
imp 9354 89
= 9338 168
imp 9356 89
all 9357
imp 9358 89
+ 5857 1
= 9360 246
imp 9361 89
all 9362
imp 9363 89
= 9360 5
imp 9365 89
all 9366
imp 9367 89
imp 1604 9368
imp 9364 9369
+ 5025 1
= 9371 17
imp 9372 89
all 9373
imp 9374 89
= 9371 5
imp 9376 89
all 9377
imp 9378 89
imp 108 9379
imp 9375 9380
all 9381
spec 125 7454 1294
spec 9382 6 9383
spec 9370 1568 9384
= 7454 6
imp 7458 9368
spec 110 7454 1294
spec 9387 6 9388
refl 6
law 9390
subst 9160 6 5012 7475 9391
subst 7458 5012 6 9392 7455
mp 9386 9389 9393
mp 9359 9385 9394
= 7 7454
imp 9396 89
all 9397
imp 9398 89
= 386 168
imp 9400 89
all 9401
imp 9402 89
imp 186 1604
imp 9403 9404
spec 1617 193 1618
spec 9405 1568 9406
mp 173 9407 1294
= 193 1568
imp 7485 186
spec 110 193 1294
spec 9410 1568 9411
subst 7488 1568 415 7487 7501
subst 7485 415 1568 9413 7503
mp 9409 9412 9414
mp 9399 9408 9415
mp 9355 9395 9416
mp 9342 9351 9417
intro 9418
gen 9419
gen 9420
mp 621 9337 9421
intro 9422
= 5358 662
imp 9424 89
all 9425
imp 9426 89
* 112 64
= 9428 69
spec 9425 64 1294
* 127 5508
= 9431 1
* 606 5
* 5705 17
= 9434 6844
refl 9433
law 9436
subst 9435 606 17 1294 9437
= 1 9434
spec 6212 1 6213
spec 5740 5 9440
subst 9439 9433 9428 9441 9437
subst 9432 9433 69 9438 9442
mp 9429 9430 9443
intro 9444
mp 9427 1294 9445
intro 9446
gen 9447
mp 609 1294 9448
intro 9449
dne 9450
intro 9451
gen 9452
gen 9453
gen 9454
mp 618 9423 9455
intro 9456
+ 1458 1
= 9458 69
imp 9459 89
all 9460
imp 9461 89
= 415 1458
imp 9463 89
all 9464
imp 9465 89
= 9458 5
imp 9467 89
all 9468
imp 9469 89
imp 9470 597
imp 9466 9471
spec 9090 1458 9091
spec 9472 59 9473
= 51 1458
= 51 1
imp 9476 597
spec 110 51 1294
spec 9477 1458 9478
= 1 1458
refl 1458
law 9481
subst 9480 1458 51 1541 9482
mp 9475 9479 9483
mp 9466 9474 9484
= 9458 148
imp 9486 89
all 9487
imp 9488 89
imp 597 9489
imp 787 9490
= 4367 5705
imp 9492 89
all 9493
imp 9494 89
imp 108 9495
imp 673 9496
all 9497
spec 4382 5 4383
spec 9498 51 9499
spec 9491 1 9500
mp 593 9501 1294
mp 597 9502 1294
mp 9462 9485 9503
intro 9504
intro 9505
gen 9506
gen 9507
mp 605 9457 9508
intro 9509
= 224 1656
imp 9511 89
all 9512
imp 9513 89
+ 1661 127
= 17 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
imp 9522 89
imp 1650 9523
imp 9524 89
imp 9525 89
imp 357 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
= 386 1656
imp 9535 89
all 9536
imp 9537 89
+ 1661 112
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 1650 9547
imp 9548 89
imp 9549 89
imp 357 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 104
imp 9534 9559
all 9560
all 9561
imp 587 9562
all 9563
imp 361 465
all 9565
all 9566
= 224 344
imp 9568 89
all 9569
imp 9570 89
+ 349 127
= 17 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
imp 9567 9580
imp 9581 89
imp 9582 89
imp 357 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9567 399
imp 9592 89
imp 9593 89
imp 357 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 104
imp 9591 9603
all 9604
all 9605
ind 587
imp 361 517
all 9608
all 9609
imp 9610 399
imp 9611 89
imp 9612 89
imp 357 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 411
spec 413 17 1294
spec 9622 1 9623
mp 9602 9624 1294
subst 1126 1 51 9625 1303
spec 9622 5 9623
mp 9591 9627 1294
subst 2330 51 1 9626 9628
intro 9629
intro 9630
gen 9631
gen 9632
mp 9606 9607 9633
imp 2019 1264
all 9635
all 9636
= 386 3076
imp 9638 89
all 9639
imp 9640 89
+ 3081 112
= 17 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
imp 9649 89
imp 9637 9650
imp 9651 89
imp 9652 89
imp 357 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
= 17 5350
imp 9662 89
imp 9661 9663
imp 9664 89
imp 9665 89
all 9666
= 386 1695
imp 9668 89
all 9669
imp 9670 89
+ 1700 112
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9671 9677
imp 9678 89
imp 9679 89
imp 1689 9680
imp 9681 89
imp 9682 89
imp 357 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 3291 1823
all 9692
all 9693
= 386 3274
imp 9695 89
all 9696
imp 9697 89
+ 3279 112
= 17 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9698 9704
imp 9705 89
imp 9706 89
imp 9694 9707
imp 9708 89
imp 9709 89
imp 357 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
= 5 4675
imp 9719 89
imp 9718 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9691 9725
imp 448 1823
all 9727
all 9728
imp 9729 485
imp 9730 89
imp 9731 89
imp 357 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 500 1875
all 9741
all 9742
imp 9743 536
imp 9744 89
imp 9745 89
imp 357 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
= 5 5022
imp 9755 89
imp 9754 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9740 9761
all 9762
spec 558 112 1294
spec 9763 17 9764
spec 9726 5 9765
mp 9534 9766 1294
= 17 4675
imp 9768 89
imp 9718 9769
imp 9770 89
imp 9771 89
all 9772
= 224 1695
imp 9774 89
all 9775
imp 9776 89
+ 1700 127
= 17 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
imp 9785 89
imp 1689 9786
imp 9787 89
imp 9788 89
imp 357 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 1761 89
imp 1826 9798
imp 9799 89
imp 9800 89
imp 357 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 2129 1875
all 9810
all 9811
* 1682 5
s 9813
= 386 9814
imp 9815 89
all 9816
imp 9817 89
* 1 9814
+ 9819 112
= 17 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9818 9825
imp 9826 89
imp 9827 89
imp 9812 9828
imp 9829 89
imp 9830 89
imp 357 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 9756
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9809 9844
imp 448 1875
all 9846
all 9847
imp 9848 485
imp 9849 89
imp 9850 89
imp 357 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
* 5 2167
s 9860
+ 9861 1
= 9862 368
imp 9863 89
all 9864
imp 9865 89
+ 373 9860
= 127 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9866 9872
imp 9873 89
imp 292 9874
imp 500 9875
all 9876
all 9877
imp 9878 536
imp 9879 89
imp 9880 89
imp 357 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
= 5 7643
imp 9890 89
imp 9889 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9859 9896
all 9897
spec 558 127 1294
spec 9898 112 9899
spec 9845 5 9900
mp 9797 9901 1294
= 112 17
= 4694 1
mp 9768 1294 1294
intro 9905
intro 9906
mp 9770 1294 9907
intro 9908
dne 9909
subst 4662 17 4675 9910 4669
= 4694 5022
= 224 3274
imp 9913 89
all 9914
imp 9915 89
+ 3279 127
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
imp 9924 89
imp 9694 9925
imp 9926 89
imp 9927 89
imp 357 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
= 3074 9814
imp 9937 89
all 9938
imp 9939 89
+ 9819 225
= 17 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9940 9946
imp 9947 89
imp 9948 89
imp 9812 9949
imp 9950 89
imp 9951 89
imp 357 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9839 2330
imp 9960 9961
= 169 1859
imp 9963 89
all 9964
imp 9965 89
imp 9966 9875
all 9967
all 9968
* 1762 5
s 9970
= 224 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 127
= 17 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
imp 9984 89
imp 9969 9985
imp 9986 89
imp 9987 89
imp 357 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
= 386 9971
imp 9997 89
all 9998
imp 9999 89
+ 9976 112
= 17 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 10000 10006
imp 10007 89
imp 10008 89
imp 9969 10009
imp 10010 89
imp 10011 89
imp 357 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 104
imp 9996 10021
all 10022
spec 10023 5 1294
spec 9962 1 10024
= 112 1020
imp 10026 89
imp 9936 10027
mp 9936 1294 1294
intro 10029
intro 10030
mp 10028 1294 10031
intro 10032
dne 10033
mp 9936 10025 10034
mp 9718 1294 1294
intro 10036
intro 10037
mp 9770 1294 10038
intro 10039
dne 10040
mp 9718 10035 10041
refl 1020
law 10043
subst 9912 5 1 10042 10044
subst 9904 4675 17 9911 10045
mp 10026 1294 1294
intro 10047
intro 10048
mp 10028 1294 10049
intro 10050
dne 10051
subst 3947 1020 17 10046 10052
mp 9903 1294 10053
intro 10054
gen 10055
mp 9773 9902 10056
intro 10057
dne 10058
mp 37 1294 10059
intro 10060
gen 10061
mp 9667 9767 10062
intro 10063
dne 10064
intro 10065
intro 10066
gen 10067
gen 10068
intro 10069
gen 10070
mp 9564 9634 10071
gen 10072
mp 589 9510 10073
intro 10074
imp 9667 89
= 112 4675
imp 10077 89
imp 9718 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
s 8111
= 7 10084
imp 10085 89
all 10086
imp 10087 89
* 1 10084
+ 10089 5
= 112 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
imp 10097 89
all 10098
imp 1923 89
all 10100
imp 10101 89
all 10102
spec 442 5 1294
spec 10103 1 10104
spec 440 112 10105
= 127 5022
imp 10107 89
imp 9839 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
spec 10111 1 1294
= 127 350
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 348 10119
imp 10120 89
= 362 285
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 283 10126
imp 10127 89
= 362 1256
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 1255 10133
imp 10134 89
imp 10128 10135
imp 2019 10136
all 10137
all 10138
= 169 3076
imp 10140 89
all 10141
imp 10142 89
+ 3081 17
= 127 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 10139 10152
imp 10153 89
imp 10154 89
imp 10121 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
spec 9716 17 1294
= 342 1992
imp 10162 89
all 10163
imp 10164 89
+ 1997 51
= 112 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10165 10171
imp 10172 89
* 366 127
s 10174
= 504 10175
imp 10176 89
all 10177
imp 10178 89
* 1 10175
+ 10180 502
= 225 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
imp 963 10188
imp 500 10189
all 10190
all 10191
imp 10192 10098
imp 10193 89
imp 10194 89
imp 10173 10195
imp 10196 89
spec 10158 5 1294
mp 10173 1294 1294
= 386 1682
imp 10200 89
all 10201
imp 10202 89
* 2040 225
s 10204
= 1251 10205
imp 10206 89
all 10207
imp 10208 89
* 1 10205
+ 10210 1249
= 362 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10209 10216
imp 10217 89
imp 2766 10218
imp 10203 10219
* 366 362
s 10221
= 1810 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 1808
= 449 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 820 10235
imp 1766 10236
all 10237
spec 10238 5 1294
spec 10220 1 10239
= 2998 1643
imp 10241 89
all 10242
imp 10243 89
imp 3018 1604
imp 3318 10245
spec 1617 362 1618
spec 10246 444 10247
mp 500 10248 1294
spec 102 362 1294
mp 10244 10249 10250
mp 1647 10240 10251
mp 963 10252 1294
intro 10253
intro 10254
gen 10255
gen 10256
mp 10192 1294 10257
mp 10097 10258 1294
intro 10259
mp 10194 10199 10260
intro 10261
mp 10197 10198 10262
intro 10263
mp 10160 10161 10264
intro 10265
mp 9718 1294 10266
* 1654 17
s 10268
= 365 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 363
= 112 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
= 224 10269
imp 10283 89
all 10284
imp 10285 89
+ 10274 127
= 112 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10286 10292
imp 10293 89
* 1693 112
s 10295
= 3074 10296
imp 10297 89
all 10298
imp 10299 89
* 1 10296
+ 10301 225
= 127 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10300 10307
imp 10308 89
= 7 10296
imp 10310 89
all 10311
imp 10312 89
+ 10301 5
= 127 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
imp 10321 3947
imp 10309 10322
* 1746 127
s 10324
= 169 10325
imp 10326 89
all 10327
imp 10328 89
* 1 10325
+ 10330 17
= 225 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10329 10336
imp 10337 89
= 7 10325
imp 10339 89
all 10340
imp 10341 89
+ 10330 5
= 225 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10342 10348
imp 10349 89
imp 10350 104
imp 10338 10351
all 10352
imp 2766 104
imp 2754 10354
all 10355
all 10356
= 449 314
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 312 10362
imp 10363 89
= 449 326
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 325 10369
imp 10370 89
imp 10371 104
imp 10364 10372
all 10373
all 10374
all 10375
spec 339 17 1294
spec 10376 5 10377
spec 10357 223 10378
spec 10353 112 10379
spec 10323 4675 10380
mp 10294 10381 1294
= 3074 226
imp 10383 89
all 10384
imp 10385 89
= 3272 444
imp 10387 89
all 10388
imp 10389 89
* 444 112
s 10391
= 7 10392
imp 10393 89
all 10394
imp 10395 89
* 1 10392
+ 10397 5
= 127 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
= 452 10296
imp 10406 89
all 10407
imp 10408 89
+ 10301 450
= 127 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
imp 10405 10417
imp 10390 10418
imp 1647 10189
all 10420
spec 10421 127 1294
spec 10419 1 10422
spec 92 223 1294
mp 10386 10423 10424
mp 10097 10425 1294
mp 10282 10382 10426
mp 10077 10267 10427
intro 10428
mp 10080 10114 10429
intro 10430
mp 10113 1294 10431
intro 10432
gen 10433
mp 10099 10106 10434
intro 10435
dne 10436
intro 10437
mp 484 1294 1294
intro 10439
intro 10440
mp 486 1294 10441
intro 10442
dne 10443
mp 484 10438 10444
intro 10445
mp 468 1294 1294
intro 10447
intro 10448
mp 486 1294 10449
intro 10450
dne 10451
mp 468 10446 10452
intro 10453
mp 487 1294 1294
intro 10455
intro 10456
mp 489 1294 10457
intro 10458
dne 10459
mp 487 10454 10460
intro 10461
mp 489 1294 2656
intro 10463
dne 10464
mp 357 10462 10465
intro 10466
mp 490 10467 1294
mp 10083 1294 10468
intro 10469
gen 10470
mp 492 1294 10471
intro 10472
dne 10473
mp 10076 1294 10474
intro 10475
gen 10476
mp 495 1294 10477
intro 10478
dne 10479
intro 10480
gen 10481
gen 10482
gen 10483
mp 559 10075 10484
intro 10485
imp 301 89
all 10487
+ 764 5
= 10489 17
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 325 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
* 193 5
spec 431 10500 1294
spec 10499 17 10501
imp 333 89
all 10503
imp 10504 89
spec 10503 1 1294
= 10489 225
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 325 10511
imp 10512 89
imp 10513 333
* 690 1
+ 10515 5
= 10516 362
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 1724 10521
imp 10522 89
imp 10523 1733
all 10524
= 294 449
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 283 10530
imp 10531 89
= 449 285
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 283 10537
imp 10538 89
imp 10532 10539
all 10540
all 10541
spec 436 112 1294
spec 10542 17 10543
spec 10525 5 10544
spec 10514 1 10545
mp 301 10546 1294
mp 292 10506 10547
intro 10548
mp 10505 1294 10549
intro 10550
gen 10551
mp 10488 10502 10552
intro 10553
dne 10554
gen 10555
gen 10556
gen 10557
mp 443 10486 10558
intro 10559
mp 283 1294 1294
intro 10561
intro 10562
mp 300 1294 10563
intro 10564
dne 10565
mp 283 1294 10566
mp 298 1294 1294
intro 10568
intro 10569
mp 300 1294 10570
intro 10571
dne 10572
spec 316 1 1294
= 225 1
+ 4232 17
= 10576 42
= 764 313
spec 66 279 1294
spec 10578 1 10579
refl 294
law 10581
subst 10577 293 284 10580 10582
= 1 10576
subst 10584 294 127 1294 10582
subst 10575 294 285 10583 10585
mp 286 10574 10586
intro 10587
mp 318 1294 10588
intro 10589
gen 10590
mp 297 10573 10591
intro 10592
dne 10593
mp 289 10567 10594
intro 10595
intro 10596
gen 10597
gen 10598
gen 10599
gen 10600
mp 437 10560 10601
intro 10602
= 264 168
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 263 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 430 10613
all 10614
= 7 168
imp 10616 89
all 10617
imp 10618 89
+ 8243 5
= 10620 0
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
ind 430
+ 58 0
= 10632 0
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 419 10637
imp 10638 89
spec 10628 0 1294
* 193 0
+ 10641 0
= 10642 0
spec 10634 0 1294
* 6 0
+ 10645 0
= 10646 1
mul0 193
law 10648
add0 10641
law 10650
subst 10647 10641 0 10649 10651
mp 10643 10644 10652
intro 10653
mp 10636 9082 10654
intro 10655
mp 10639 10640 10656
intro 10657
mp 10630 10631 10658
+ 234 5
= 10660 246
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 6509 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
mp 424 1294 1294
intro 10671
intro 10672
mp 426 1294 10673
intro 10674
dne 10675
+ 7632 5
= 10677 223
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 6600 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
= 6 246
imp 10688 89
= 2035 223
imp 10690 89
all 10691
imp 10692 89
+ 234 168
= 10694 246
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10693 10699
imp 10700 89
spec 10685 6 1294
imp 7453 89
= 2041 5
imp 10704 89
all 10705
imp 10706 89
imp 10703 10707
imp 1604 10708
spec 210 6 1294
spec 10709 246 10710
mp 3482 10711 1294
mp 10689 10712 1294
mp 10693 1294 10713
+ 251 6
= 10715 168
spec 10696 1 1294
+ 231 168
= 10718 1
s 264
+ 231 17
s 10721
= 10722 193
refl 10720
law 10724
subst 10723 264 17 1294 10725
addS 251 5
law 10727
subst 10719 10720 168 10726 10728
mp 10716 10717 10729
intro 10730
mp 10698 10714 10731
intro 10732
mp 10701 10702 10733
intro 10734
mp 10687 1294 10735
intro 10736
+ 234 0
= 10738 246
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 4356 10743
imp 10744 89
spec 10685 0 1294
spec 419 112 1294
mp 4356 1294 10747
* 246 193
+ 10749 0
= 10750 168
spec 10740 193 1294
* 223 6
+ 10753 0
= 10754 1
+ 251 246
+ 231 223
= 10757 1
+ 64 1
+ 64 168
= 10759 10760
= 1 223
subst 9160 6 246 1294 9391
refl 246
law 10764
subst 10762 246 6 10763 10765
+ 58 6
refl 10767
law 10768
subst 10761 6 246 10766 10769
subst 10758 10715 168 10729 10770
mulS 246 1
law 10772
add0 10749
law 10774
subst 10755 10749 10756 10773 10775
subst 10755 10756 168 10771 10776
mp 10751 10752 10777
intro 10778
mp 10742 10748 10779
intro 10780
mp 10745 10746 10781
intro 10782
mp 10687 1294 10783
intro 10784
mp 10689 10737 10785
intro 10786
dne 10787
mp 10687 1294 10788
intro 10789
gen 10790
mp 423 10676 10791
intro 10792
dne 10793
intro 10794
mp 263 1294 1294
intro 10796
intro 10797
mp 426 1294 10798
intro 10799
dne 10800
mp 263 10795 10801
mp 10670 1294 10802
intro 10803
gen 10804
mp 429 1294 10805
intro 10806
dne 10807
intro 10808
gen 10809
mp 10615 10659 10810
gen 10811
mp 432 10603 10812
intro 10813
imp 97 419
spec 175 0 1294
spec 10815 1 10816
mp 97 10817 6491
gen 10818
mp 420 10814 10819
intro 10820
= 5 51
= 17 51
= 224 1992
imp 10824 89
all 10825
imp 10826 89
+ 1997 127
= 112 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10827 10833
imp 10834 89
= 112 1
imp 2005 10836
imp 10835 10837
= 169 1954
imp 10839 89
all 10840
imp 10841 89
+ 1959 17
= 127 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
= 7 1954
imp 10851 89
all 10852
imp 10853 89
+ 1959 5
= 127 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 10862 104
imp 10850 10863
all 10864
= 362 314
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 312 10870
imp 10871 89
= 362 326
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 325 10877
imp 10878 89
imp 10879 104
imp 10872 10880
all 10881
all 10882
all 10883
spec 339 5 1294
spec 10884 1 10885
spec 337 0 10886
spec 10865 17 10887
spec 10838 51 10888
mp 398 10889 1294
mp 357 10890 1294
intro 10891
mp 398 1294 1294
intro 10893
intro 10894
mp 400 1294 10895
intro 10896
dne 10897
mp 398 10892 10898
intro 10899
mp 385 1294 1294
intro 10901
intro 10902
mp 400 1294 10903
intro 10904
dne 10905
mp 385 10900 10906
intro 10907
mp 401 1294 1294
intro 10909
intro 10910
mp 403 1294 10911
intro 10912
dne 10913
mp 401 10908 10914
intro 10915
mp 403 1294 2656
intro 10917
dne 10918
mp 357 10916 10919
intro 10920
mp 404 10921 1294
mp 10823 1294 10922
intro 10923
gen 10924
mp 406 1294 10925
intro 10926
dne 10927
mp 10822 1294 10928
intro 10929
gen 10930
mp 409 1294 10931
intro 10932
dne 10933
intro 10934
gen 10935
gen 10936
mp 414 10821 10937
intro 10938
+ 764 17
= 10940 225
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 312 10945
imp 10946 89
+ 4409 112
= 10948 362
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 4213 10953
imp 10954 89
= 7 3555
imp 10956 89
all 10957
imp 10958 89
+ 4409 5
= 10960 362
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10959 10965
imp 10966 89
imp 10967 2330
imp 10955 10968
+ 4421 17
= 10970 449
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 3594 10975
imp 10976 89
= 7 3590
imp 10978 89
all 10979
imp 10980 89
+ 4421 5
= 10982 449
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 104
imp 10977 10990
all 10991
= 252 501
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 250 10997
imp 10998 89
= 264 501
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 263 11004
imp 11005 89
imp 11006 104
imp 10999 11007
all 11008
all 11009
spec 276 127 1294
spec 11010 278 11011
spec 10992 5 11012
spec 10969 1 11013
+ 3560 5
= 362 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 10959 11020
imp 11021 89
imp 11022 10967
+ 4443 5
= 11024 449
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 811 11029
imp 11030 89
imp 820 11031
all 11032
= 501 285
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 283 11038
imp 11039 89
= 294 501
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 283 11045
imp 11046 89
imp 11040 11047
all 11048
all 11049
spec 305 127 1294
spec 11050 112 11051
spec 11033 17 11052
spec 11023 5 11053
mp 321 11054 1294
mp 10947 11014 11055
spec 11023 1 11053
mp 333 11057 1294
mp 10513 11056 11058
intro 11059
intro 11060
gen 11061
gen 11062
gen 11063
gen 11064
gen 11065
mp 340 10939 11066
intro 11067
mp 291 1294 10563
intro 11069
dne 11070
mp 283 1294 11071
spec 10942 1 1294
= 10576 1
subst 11074 285 127 4150 10583
mp 295 11073 11075
intro 11076
mp 10944 1294 11077
intro 11078
gen 11079
mp 288 4140 11080
intro 11081
dne 11082
mp 298 11072 11083
intro 11084
intro 11085
gen 11086
gen 11087
gen 11088
gen 11089
mp 306 11068 11090
intro 11091
imp 236 89
all 11093
= 232 10721
= 4796 3263
= 127 112
imp 11096 11097
= 5026 13
= 225 5
imp 11099 11100
all 11101
spec 46 112 1294
spec 11102 17 11103
spec 11098 231 11104
+ 8111 127
= 11106 1
= 362 1
+ 7632 112
+ 8111 112
= 11109 11110
imp 632 2330
imp 121 11112
spec 214 5 1294
spec 11113 1 11114
= 386 226
imp 11116 89
all 11117
imp 11118 89
= 224 444
imp 11120 89
all 11121
imp 11122 89
+ 521 112
= 11124 362
+ 7632 127
= 11126 362
imp 11127 204
imp 11125 11128
imp 11123 11129
= 3074 1643
imp 11131 89
all 11132
imp 11133 89
+ 3075 127
= 11135 449
* 444 1
+ 11137 225
= 11138 449
imp 11139 204
imp 11136 11140
imp 11134 11141
all 11142
= 3272 1682
imp 11144 89
all 11145
imp 11146 89
+ 3273 225
= 11148 501
* 1643 1
+ 11150 17
= 11151 501
imp 11152 204
imp 11149 11153
imp 11147 11154
all 11155
all 11156
= 224 1762
imp 11158 89
all 11159
imp 11160 89
+ 9813 112
= 11162 939
* 1682 1
+ 11164 17
= 11165 939
imp 11166 204
imp 11163 11167
imp 11161 11168
all 11169
all 11170
all 11171
= 232 1807
= 235 1807
imp 11174 204
imp 11173 11175
imp 230 11176
all 11177
all 11178
all 11179
all 11180
spec 244 225 1294
spec 11181 127 11182
spec 11172 17 11183
spec 11157 112 11184
spec 11143 1 11185
spec 11130 5 11186
mp 11119 11187 1294
mp 236 11188 1294
mp 233 11189 1294
mp 108 11115 11190
= 3074 444
imp 11192 89
all 11193
imp 11194 89
= 11106 362
= 11109 362
imp 11197 632
imp 11196 11198
imp 11195 11199
= 3272 1643
imp 11201 89
all 11202
imp 11203 89
+ 3075 225
= 11205 449
+ 11137 127
= 11207 449
imp 11208 204
imp 11206 11209
imp 11204 11210
all 11211
= 2403 1682
imp 11213 89
all 11214
imp 11215 89
+ 3273 362
= 11217 501
imp 11218 11153
imp 11216 11219
all 11220
all 11221
spec 11172 112 11183
spec 11222 17 11223
spec 11212 5 11224
spec 11200 1 11225
mp 230 11226 1294
mp 233 11227 1294
mp 236 11228 1294
mp 204 11191 11229
subst 2368 5 1 11230 2370
subst 1126 1 5 11231 1303
refl 10721
law 11233
subst 11111 5 1 11232 11234
= 1 11124
refl 235
law 11237
subst 11236 235 225 1294 11238
subst 11108 235 10721 11235 11239
subst 11107 225 10721 11240 1294
mp 11095 11105 11241
mp 9903 1294 11242
intro 11243
gen 11244
mp 11094 1294 11245
intro 11246
dne 11247
mp 37 1294 11248
intro 11249
gen 11250
mp 255 1294 11251
intro 11252
dne 11253
intro 11254
mp 268 1294 1294
intro 11256
intro 11257
mp 270 1294 11258
intro 11259
dne 11260
mp 268 11255 11261
intro 11262
mp 270 1294 10798
intro 11264
dne 11265
mp 263 11263 11266
intro 11267
mp 271 11268 1294
intro 11269
mp 256 1294 1294
intro 11271
intro 11272
mp 258 1294 11273
intro 11274
dne 11275
mp 256 11270 11276
intro 11277
mp 250 1294 1294
intro 11279
intro 11280
mp 258 1294 11281
intro 11282
dne 11283
mp 250 11278 11284
intro 11285
mp 259 11286 1294
intro 11287
intro 11288
gen 11289
gen 11290
gen 11291
gen 11292
mp 277 11092 11293
intro 11294
s 11106
+ 11296 1
= 11297 11106
imp 11298 89
all 11299
imp 11300 89
spec 181 232 1294
+ 11124 1
= 11303 11106
imp 11304 89
all 11305
imp 11306 89
= 11297 11124
imp 11308 89
all 11309
imp 11310 89
+ 10391 225
s 11312
+ 11313 1
* 444 17
+ 11315 127
= 11314 11316
imp 11317 89
all 11318
imp 11319 89
+ 11316 1
= 11321 5
imp 11322 89
all 11323
imp 11324 89
= 11314 5
imp 11326 89
all 11327
imp 11328 89
imp 11325 11329
imp 11320 11330
* 1643 127
+ 11332 362
s 11333
+ 11334 1
= 11335 17
imp 11336 89
all 11337
imp 11338 89
= 11335 5
imp 11340 89
all 11341
imp 11342 89
imp 108 11343
imp 11339 11344
all 11345
s 232
spec 125 11347 1294
spec 11346 235 11348
spec 11331 232 11349
+ 8111 226
+ 11351 1
= 11352 11124
imp 11353 89
all 11354
imp 11355 89
= 11297 11351
imp 11357 89
all 11358
imp 11359 89
+ 10391 444
= 11314 11361
imp 11362 89
all 11363
imp 11364 89
+ 11361 1
= 11366 5
imp 11367 89
all 11368
imp 11369 89
imp 11370 11329
imp 11365 11371
spec 11346 10757 11348
spec 11372 235 11373
+ 8111 223
+ 11375 1
= 11376 11351
imp 11377 89
all 11378
imp 11379 89
= 11297 11375
imp 11381 89
all 11382
imp 11383 89
+ 10391 226
= 11314 11385
imp 11386 89
all 11387
imp 11388 89
+ 11385 1
= 11390 5
imp 11391 89
all 11392
imp 11393 89
imp 11394 11329
imp 11389 11395
+ 231 246
spec 11346 11397 11348
spec 11396 10757 11398
= 11347 11397
= 11296 1
imp 11401 11329
spec 110 11347 1294
spec 11402 11397 11403
= 1 11375
addS 231 112
law 11406
refl 11397
law 11408
subst 11405 11397 11347 11407 11409
mp 11400 11404 11410
mp 11384 11399 11411
+ 8111 1
= 11413 8111
imp 11414 89
all 11415
imp 11416 89
+ 10391 1
= 11418 10391
imp 11419 89
all 11420
imp 11421 89
= 3074 5
imp 11423 89
all 11424
imp 11425 89
+ 10391 5
= 11390 11427
imp 11428 89
all 11429
imp 11430 89
imp 11426 11431
imp 11422 11432
+ 11332 1
= 11434 11332
imp 11435 89
all 11436
imp 11437 89
+ 11332 17
+ 11439 1
+ 11332 5
= 11440 11441
imp 11442 89
all 11443
imp 11444 89
imp 108 11445
imp 11438 11446
all 11447
+ 2517 1
= 11449 112
imp 11450 89
all 11451
imp 11452 89
+ 2517 17
+ 11454 1
= 11455 135
imp 11456 89
all 11457
imp 11458 89
imp 108 11459
imp 11453 11460
all 11461
all 11462
spec 144 231 1294
spec 11463 231 11464
spec 11448 246 11465
spec 11433 223 11466
spec 92 231 1294
mp 11417 11467 11468
mp 230 11469 1294
mp 11380 11412 11470
mp 11360 11374 11471
+ 521 1
= 11473 11124
imp 11474 89
all 11475
imp 11476 89
= 11352 521
imp 11478 89
all 11479
imp 11480 89
= 11366 11315
imp 11482 89
all 11483
imp 11484 89
+ 11315 1
= 11486 5
imp 11487 89
all 11488
imp 11489 89
imp 11490 11370
imp 11485 11491
+ 11332 1643
+ 11493 1
= 11494 17
imp 11495 89
all 11496
imp 11497 89
= 11494 5
imp 11499 89
all 11500
imp 11501 89
imp 108 11502
imp 11498 11503
all 11504
spec 125 10757 1294
spec 11505 234 11506
spec 11492 235 11507
* 226 168
+ 11509 1
= 11510 521
imp 11511 89
all 11512
imp 11513 89
= 11352 11509
imp 11515 89
all 11516
imp 11517 89
* 444 246
= 11366 11519
imp 11520 89
all 11521
imp 11522 89
+ 11519 1
= 11524 5
imp 11525 89
all 11526
imp 11527 89
imp 11528 11370
imp 11523 11529
spec 11505 10753 11506
spec 11530 234 11531
= 10757 10753
= 11351 1
imp 11534 11370
spec 110 10757 1294
spec 11535 10753 11536
= 1 11509
mulS 223 5
law 11539
refl 10753
law 11541
subst 11538 10753 10757 11540 11542
mp 11533 11537 11543
mp 11518 11532 11544
= 11524 3075
imp 11546 89
all 11547
imp 11548 89
imp 1604 11549
imp 10390 11550
= 2403 1643
imp 11552 89
all 11553
imp 11554 89
* 1643 17
+ 11556 1
= 11557 3273
imp 11558 89
all 11559
imp 11560 89
imp 108 11561
imp 11555 11562
all 11563
= 2416 112
imp 11565 89
all 11566
imp 11567 89
* 1682 17
+ 11569 1
= 11570 148
imp 11571 89
all 11572
imp 11573 89
imp 108 11574
imp 11568 11575
all 11576
all 11577
spec 157 223 1294
spec 11578 223 11579
spec 11564 6 11580
spec 11551 1 11581
mp 10386 11582 10424
mp 186 11583 1294
mp 11514 11545 11584
mp 11481 11508 11585
= 235 235
spec 11475 17 1294
mp 11587 11588 11238
intro 11589
mp 11477 11586 11590
mp 11356 11472 11591
mp 11311 11350 11592
= 235 232
= 11124 1
imp 11595 11325
spec 110 235 1294
spec 11596 232 11597
= 1 11106
refl 232
law 11600
subst 11599 232 225 1294 11601
subst 11595 225 232 11602 1294
mp 11594 11598 11603
mp 11307 11593 11604
mp 11301 11302 11605
intro 11606
imp 204 89
spec 221 1 1294
spec 220 5 11609
mp 11608 11610 1294
mp 186 11607 11611
intro 11612
dne 11613
intro 11614
intro 11615
intro 11616
gen 11617
gen 11618
gen 11619
gen 11620
gen 11621
gen 11622
mp 245 11295 11623
intro 11624
imp 1126 89
spec 209 5 6722
imp 640 632
spec 206 5 1294
spec 11628 1 11629
mp 200 11630 1294
mp 204 11627 11631
spec 9290 1 9291
subst 1126 1 5 1294 1303
mp 104 11633 11634
mp 108 1294 11635
intro 11636
mp 11626 11632 11637
intro 11638
gen 11639
gen 11640
mp 222 11625 11641
intro 11642
spec 1617 1 1618
spec 6485 5 11644
spec 2333 1 2334
mp 108 11646 1294
mp 187 11647 1294
mp 186 11645 11648
mp 204 11649 1294
mp 1591 1592 11650
intro 11651
dne 11652
intro 11653
intro 11654
gen 11655
gen 11656
mp 215 11643 11657
intro 11658
mp 192 9020 1294
= 224 112
imp 11661 89
all 11662
imp 11663 89
spec 11662 1 1294
+ 223 5
= 11666 1
= 1 133
refl 135
law 11669
subst 11668 135 17 1294 11670
subst 4662 17 135 11671 4669
= 11666 128
+ 51 3263
+ 112 193
+ 127 6
= 1 11676
= 11676 1
+ 112 415
+ 127 5012
= 11680 1
+ 51 113
+ 51 3061
= 11683 415
spec 5251 1 5252
refl 11682
law 11686
subst 11684 113 3263 11685 11687
+ 127 415
+ 51 128
= 11689 11690
spec 5263 51 5264
spec 11691 1 11692
subst 11681 11682 11674 11688 11693
= 11676 128
refl 11675
law 11696
subst 11695 193 415 7503 11697
subst 11678 11679 11674 11694 11698
subst 11677 11675 11674 11699 11697
+ 5649 1
+ 4993 5
= 11702 1
+ 4993 1
= 11704 11690
spec 6891 112 6892
spec 11705 1 11706
subst 11703 11682 11674 11688 11707
= 11666 13
refl 386
law 11710
subst 11709 246 5649 5875 11711
subst 11667 11701 11674 11708 11712
subst 11667 11674 11675 11700 11713
subst 11673 193 5 8260 11714
subst 11667 135 17 11672 11715
mp 6480 11665 11716
intro 11717
mp 11664 1294 11718
intro 11719
gen 11720
mp 196 11660 11721
intro 11722
dne 11723
mp 6483 1294 11724
intro 11725
= 112 113
= 1 5861
refl 7461
law 11729
subst 11728 7461 17 7876 11730
subst 11727 0 1 9027 11731
subst 10836 25 5 1294 11732
mp 37 1294 11733
intro 11734
dne 11735
mp 6483 1294 11736
intro 11737
mp 192 11726 11738
intro 11739
dne 11740
mp 6483 1294 11741
intro 11742
gen 11743
mp 107 1294 11744
intro 11745
dne 11746
intro 11747
intro 11748
gen 11749
gen 11750
mp 211 11659 11751
intro 11752
imp 186 89
= 8 168
imp 11755 89
all 11756
imp 11757 89
imp 11754 11758
all 11759
imp 206 11760
all 11761
imp 97 89
imp 11763 9055
all 11764
ind 206
mp 97 1294 6491
intro 11767
dne 11768
intro 11769
gen 11770
mp 11765 11766 11771
= 25 246
imp 11773 89
all 11774
imp 11775 89
spec 175 1 1294
spec 174 17 11777
imp 9117 677
spec 11779 1 1294
= 224 6
imp 11781 89
all 11782
imp 11783 89
imp 853 11784
spec 175 17 1294
spec 11785 1 11786
mp 121 11787 1294
subst 1614 193 5 8260 11788
mp 6483 1294 11789
intro 11790
mp 640 11780 11791
mp 632 11778 11792
subst 9113 193 5 8260 11793
mp 11776 1294 11794
intro 11795
gen 11796
mp 196 11660 11797
intro 11798
dne 11799
mp 11758 1294 11800
intro 11801
spec 97 6 1294
subst 9038 0 1 9027 11803
mp 11758 1294 11804
intro 11805
mp 192 11802 11806
intro 11807
dne 11808
intro 11809
gen 11810
intro 11811
gen 11812
mp 11762 11772 11813
mp 207 11753 11814
intro 11815
= 193 0
imp 11817 89
= 6 193
imp 11819 89
all 11820
imp 11821 89
imp 11818 11822
imp 198 11823
all 11824
= 0 0
imp 11826 89
= 0 193
imp 11828 89
all 11829
imp 11830 89
imp 11827 11831
ind 198
refl 0
law 11834
mp 11826 1294 11835
intro 11836
dne 11837
intro 11838
mp 11832 11833 11839
= 193 193
spec 11820 1 1294
refl 193
law 11843
mp 11841 11842 11844
intro 11845
intro 11846
intro 11847
gen 11848
mp 11825 11840 11849
mp 199 11816 11850
intro 11851
mp 186 11645 1294
spec 110 1 1294
spec 109 5 11854
subst 2368 5 1 1294 2370
mp 1126 11855 11856
mp 204 11853 11857
mp 1591 1592 11858
intro 11859
intro 11860
gen 11861
gen 11862
mp 190 11852 11863
intro 11864
nz 1
law 11866
+ 5 193
= 11868 7459
+ 1 6
= 11870 1550
= 6 0
imp 11871 11872
+ 1 168
= 11874 13
= 168 5
imp 11875 11876
all 11877
spec 46 193 1294
spec 11878 0 11879
spec 11873 5 11880
+ 17 6
= 11882 1
= 1 7461
refl 7459
law 11885
subst 11884 7459 5 7465 11886
subst 7437 5 7459 11887 1294
+ 17 5012
= 11889 1
+ 17 415
= 11891 7447
spec 5104 51 5105
spec 11892 1 11893
subst 11890 6339 7434 7445 11894
= 11882 25
refl 11868
law 11897
subst 11896 193 415 7503 11898
subst 11883 6338 7434 11895 11899
subst 11883 7434 7 7480 11900
subst 11883 7 7459 11888 11901
mp 11869 11881 11902
mp 11817 11867 11903
mp 89 1294 11904
intro 11905
gen 11906
mp 179 1294 11907
intro 11908
dne 11909
intro 11910
gen 11911
mp 182 11865 11912
intro 11913
spec 9401 1 1294
+ 246 5
= 11916 193
= 1 135
refl 25
law 11919
subst 11918 25 5 1294 11920
subst 2368 5 25 11921 2370
= 11916 1
+ 51 42
s 25
s 135
= 1 11926
= 11926 1
+ 42 51
+ 5 112
+ 11930 51
= 11931 1
+ 1 7438
spec 6340 17 6342
+ 1 7456
+ 5 5857
= 11936 8
refl 11935
law 11938
subst 11937 7456 7438 7871 11939
+ 11930 1
= 11941 5102
spec 22 17 4792
spec 11942 51 11943
subst 11932 11935 11933 11940 11944
subst 11932 11933 11924 11934 11945
s 42
= 1 11931
+ 42 0
s 11949
+ 11930 0
s 11951
= 11952 193
add0 42
law 11954
refl 11950
law 11956
subst 11953 11949 42 11955 11957
addS 42 0
law 11959
subst 11932 11950 11947 11958 11960
refl 11929
law 11962
subst 11948 11929 11947 11961 11963
= 11926 193
spec 3264 1 3265
refl 11925
law 11967
subst 11965 25 42 11966 11968
subst 11928 11947 11929 11964 11969
subst 11928 11929 11924 11946 11970
subst 11927 11925 11924 11971 11968
+ 5649 5
= 11973 1
+ 51 135
= 11975 415
refl 7447
law 11977
subst 11976 25 42 11966 11978
= 11701 11682
spec 6891 17 6892
spec 11980 1 11981
subst 11974 7447 11924 11979 11982
= 11916 13
refl 169
law 11985
subst 11984 168 7438 7886 11986
subst 11923 7446 11924 11983 11987
subst 11923 11924 11925 11972 11988
subst 11917 25 5 11922 11989
mp 170 11915 11990
intro 11991
mp 9403 1294 11992
intro 11993
gen 11994
mp 107 1294 11995
intro 11996
dne 11997
intro 11998
gen 11999
gen 12000
mp 176 11914 12001
intro 12002
spec 130 1 1294
+ 113 5
= 12005 18
= 5573 113
= 3061 112
imp 12007 12008
= 2922 8
= 2921 5
imp 12010 12011
all 12012
spec 40 113 1294
spec 12013 17 12014
spec 12009 5 12015
+ 3061 17
= 12017 1
+ 1 11930
+ 133 5
= 1 12020
= 12020 1
+ 17 127
+ 12023 5
= 12024 1
+ 5 3263
spec 32 112 5120
+ 17 3061
= 12028 25
refl 5102
law 12030
subst 12029 113 3263 11685 12031
+ 12023 1
+ 17 128
= 12033 12034
spec 4749 112 4750
spec 12035 1 12036
subst 12025 5102 12026 12032 12037
subst 12025 12026 12019 12027 12038
= 12020 13
spec 5251 5 5252
refl 159
law 12042
subst 12040 135 11930 12041 12043
subst 12022 11941 12019 12039 12044
subst 12021 159 12019 12045 12043
+ 3263 5
+ 5 127
+ 12048 17
= 12049 1
+ 1 135
+ 5 133
= 12052 8
refl 12051
law 12054
subst 12053 135 11930 12041 12055
+ 12048 1
= 12057 5272
spec 22 112 4792
spec 12058 5 12059
subst 12050 12051 12019 12056 12060
= 12017 42
refl 12005
law 12063
subst 12062 113 3263 11685 12064
subst 12018 12047 12019 12061 12065
subst 12018 12019 159 12046 12066
subst 12018 159 18 1294 12067
mp 12006 12016 12068
mp 114 12004 12069
intro 12070
mp 132 1294 12071
intro 12072
gen 12073
mp 162 1294 12074
intro 12075
dne 12076
intro 12077
gen 12078
gen 12079
gen 12080
mp 167 12003 12081
intro 12082
* 225 112
+ 12084 1
= 12085 146
imp 12086 89
all 12087
imp 12088 89
* 362 127
+ 12090 1
= 12091 12084
imp 12092 89
all 12093
imp 12094 89
+ 1488 5358
+ 12084 12096
= 12097 146
spec 12093 12096 1294
+ 1780 64
+ 12090 12100
= 12101 548
= 1 4631
refl 769
law 12104
subst 12103 769 127 1294 12105
subst 4147 127 769 12106 4149
* 4631 5
+ 1780 12108
+ 12090 12109
* 4631 1
= 12110 12111
= 1 3061
refl 113
law 12114
subst 12113 113 17 1294 12115
subst 4662 17 113 12116 4669
= 12110 1
+ 1488 989
+ 4675 12119
+ 64 12120
* 769 113
* 4631 3061
= 1 12123
= 12123 1
+ 5 225
* 12126 3263
+ 17 362
* 12128 12048
= 12129 1
+ 64 1488
+ 4675 989
+ 12131 12132
+ 5508 1780
+ 363 1651
+ 12134 12135
= 12136 1
+ 1488 12132
+ 64 12138
+ 1780 12135
+ 5508 12140
= 12141 5524
+ 1780 4719
+ 363 6876
= 12143 12144
spec 7930 4675 7931
spec 12145 989 12146
refl 12139
law 12148
subst 12142 12138 12120 12147 12149
+ 12134 1
+ 5508 6876
= 12151 12152
spec 5640 1488 5641
spec 12153 12132 12154
subst 12137 12139 12121 12150 12155
* 5 3263
* 225 3263
+ 12157 12158
* 17 12048
* 362 12048
+ 12160 12161
= 12162 1
+ 12131 12158
+ 12134 12161
= 12165 12151
= 12161 1
+ 5009 12084
+ 5331 12090
= 12169 1
+ 4675 12084
+ 363 12090
= 12172 4719
spec 5338 112 5339
refl 12171
law 12175
subst 12173 12084 989 12174 12176
+ 1 12090
= 12169 12178
refl 12168
law 12180
subst 12179 5009 4675 5340 12181
subst 12170 12171 12132 12177 12182
* 362 8
+ 5331 5337
= 12184 12185
* 449 8
* 449 5
+ 12188 8074
= 12187 12189
all 12190
spec 74 225 1294
spec 12191 1 12192
spec 12186 112 12193
subst 12167 12168 12132 12183 12194
refl 12164
law 12196
subst 12166 12158 12132 12195 12197
+ 1 12161
= 12162 12199
= 12160 1
+ 59 1488
+ 69 1780
= 12203 7750
refl 12202
law 12205
subst 12204 59 64 6936 12206
spec 4861 1 4862
spec 72 112 12208
subst 12201 12202 12131 12207 12209
refl 12159
law 12211
subst 12200 12157 12131 12210 12212
subst 12163 12164 12133 12198 12213
* 12128 1
+ 70 5337
= 12215 12216
* 135 1
+ 606 59
= 12218 12219
all 12220
spec 80 5 1294
spec 12221 225 12222
spec 12217 3263 12223
subst 12130 12159 12133 12214 12224
subst 12130 12133 12121 12156 12225
* 12126 113
* 12128 3061
= 12228 12215
refl 12227
law 12230
subst 12229 113 3263 11685 12231
* 1 3061
= 12123 12233
spec 4955 5 4956
refl 12122
law 12236
subst 12234 769 12126 12235 12237
subst 12125 12227 12127 12232 12238
subst 12125 12127 12121 12226 12239
subst 12124 12122 12121 12240 12237
+ 4675 1488
+ 64 12242
+ 989 12243
+ 363 1780
+ 5508 12245
+ 1651 12246
= 12247 1
+ 989 12242
+ 64 12249
+ 1651 12245
+ 5508 12251
= 12252 5524
= 12251 1
+ 989 1488
+ 4675 12255
+ 1651 1780
+ 363 12257
= 12258 4719
+ 1651 1
+ 1 1651
= 12260 12261
spec 15 989 1294
spec 12262 1488 12263
refl 12256
law 12265
subst 12259 12255 12119 12264 12266
+ 1651 4719
+ 363 12260
= 12268 12269
+ 1690 8
+ 1690 1
+ 5 12272
= 12271 12273
all 12274
spec 34 989 1294
spec 12275 4675 12276
spec 12270 1488 12277
subst 12254 12256 12120 12267 12278
refl 12250
law 12280
subst 12253 12249 12120 12279 12281
+ 1651 5524
+ 5508 12260
= 12283 12284
spec 12275 64 12276
spec 12285 12242 12286
subst 12248 12250 12121 12282 12287
* 769 1
+ 1488 12289
+ 989 12290
+ 1651 12109
= 12292 12260
= 12109 1
+ 64 4675
+ 1488 12295
+ 5508 363
+ 1780 12297
= 12298 1
+ 1488 4675
+ 64 12300
+ 1780 363
+ 5508 12302
= 12303 5524
spec 7751 4675 7752
refl 12301
law 12306
subst 12304 12300 12242 12305 12307
+ 1780 5524
= 12309 12152
spec 7930 64 7931
spec 12310 4675 12311
subst 12299 12301 12243 12308 12312
= 12109 6876
= 12108 1
* 12126 1
* 12128 5
= 12317 1
+ 59 5009
+ 69 5331
= 12320 1
+ 64 5009
+ 5508 5331
= 12323 5524
refl 12322
law 12325
subst 12324 5009 4675 5340 12326
= 12320 5344
refl 12319
law 12329
subst 12328 59 64 6936 12330
subst 12321 12322 12295 12327 12331
spec 12217 1 12223
subst 12318 12319 12295 12332 12333
= 12108 64
refl 12289
law 12336
subst 12335 769 12126 12235 12337
subst 12315 12316 12295 12334 12338
refl 12290
law 12340
subst 12314 12289 12295 12339 12341
subst 12294 12296 12243 12313 12342
refl 12291
law 12344
subst 12293 12290 12243 12343 12345
+ 1 12109
= 12110 12347
+ 12084 12290
refl 12349
law 12350
subst 12348 12084 989 12174 12351
subst 12118 12291 12244 12346 12352
subst 12118 12244 12121 12288 12353
subst 12118 12121 12122 12241 12354
subst 12112 113 17 12117 12355
subst 12102 769 127 12107 12356
mp 12098 12099 12357
intro 12358
mp 12095 1294 12359
intro 12360
gen 12361
mp 116 1294 12362
intro 12363
dne 12364
mp 12089 1294 12365
intro 12366
gen 12367
mp 131 1294 12368
intro 12369
dne 12370
intro 12371
intro 12372
gen 12373
gen 12374
gen 12375
gen 12376
mp 158 12083 12377
intro 12378
+ 225 112
+ 12380 1
= 12381 133
imp 12382 89
all 12383
imp 12384 89
+ 362 127
+ 12386 1
= 12387 12380
imp 12388 89
all 12389
imp 12390 89
+ 12380 8
= 12392 133
spec 12389 8 1294
+ 12386 18
= 12395 3263
+ 4631 1
= 12395 12397
= 12395 1
+ 112 225
+ 5 12400
+ 1 12401
+ 769 113
+ 4631 3061
= 1 12404
= 12404 1
+ 12126 3263
+ 12128 12048
= 12408 1
+ 1 12400
+ 5 12410
spec 32 12400 5120
+ 225 3263
+ 5 12413
+ 362 12048
+ 17 12415
= 12416 25
= 12415 1
+ 1 12380
+ 5 12386
= 12420 8
spec 4955 112 4956
refl 12419
law 12423
subst 12421 12380 12400 12422 12424
+ 362 8
+ 5 2983
= 12426 12427
+ 449 8
+ 5 2998
= 12429 12430
all 12431
spec 34 225 1294
spec 12432 1 12433
spec 12428 112 12434
subst 12418 12419 12410 12425 12435
refl 12414
law 12437
subst 12417 12413 12410 12436 12438
+ 12128 1
+ 17 2983
= 12440 12441
spec 4749 225 4750
spec 12442 3263 12443
subst 12409 12414 12411 12439 12444
subst 12409 12411 12402 12412 12445
+ 12126 113
+ 12128 3061
= 12448 12440
refl 12447
law 12450
subst 12449 113 3263 11685 12451
+ 1 3061
= 12404 12453
refl 12403
law 12455
subst 12454 769 12126 12235 12456
subst 12406 12447 12407 12452 12457
subst 12406 12407 12402 12446 12458
subst 12405 12403 12402 12459 12456
+ 12400 13
+ 127 362
+ 12462 4802
= 12463 1
+ 1 12126
+ 112 12465
+ 5 12128
+ 127 12467
= 12468 1
+ 112 12126
+ 1 12470
+ 127 12128
+ 5 12472
= 12473 8
+ 127 25
= 12475 12034
spec 5263 5 5264
spec 12476 225 12477
refl 12471
law 12479
subst 12474 12470 12401 12478 12480
spec 5273 12126 5274
subst 12469 12471 12402 12481 12482
+ 225 13
+ 112 12484
+ 362 4802
+ 127 12486
= 12487 128
= 12486 1
+ 1 769
+ 5 4631
= 12491 8
refl 12490
law 12493
subst 12492 769 12126 12235 12494
spec 12428 5 12434
subst 12489 12490 12465 12495 12496
refl 12485
law 12498
subst 12488 12484 12465 12497 12499
+ 12462 1
+ 127 2983
= 12501 12502
+ 769 1
= 12504 5260
all 12505
spec 23 112 1294
spec 12506 225 12507
spec 12503 13 12508
subst 12464 12485 12466 12500 12509
subst 12464 12466 12402 12483 12510
+ 12400 8
+ 12462 18
= 12513 12501
refl 12512
law 12515
subst 12514 8 13 5062 12516
+ 1 18
= 12395 12518
refl 12392
law 12520
subst 12519 12380 12400 12422 12521
subst 12399 12512 12461 12517 12522
subst 12399 12461 12402 12511 12523
subst 12399 12402 12403 12460 12524
subst 12398 113 17 12117 12525
subst 12396 769 127 12107 12526
mp 12393 12394 12527
intro 12528
mp 12391 1294 12529
intro 12530
gen 12531
mp 116 1294 12532
intro 12533
dne 12534
mp 12385 1294 12535
intro 12536
gen 12537
mp 131 1294 12538
intro 12539
dne 12540
intro 12541
intro 12542
gen 12543
gen 12544
gen 12545
gen 12546
mp 145 12379 12547
intro 12548
= 5271 17
spec 9313 8 1294
+ 225 18
= 12552 1
= 12552 13
= 1 2921
subst 12555 3061 112 1294 3068
refl 112
law 12557
subst 6678 112 3061 12556 12558
+ 1 12048
+ 2921 5
= 1 12561
= 12561 1
+ 3260 5
= 12564 1
+ 5 4796
spec 32 127 5120
+ 17 769
= 12568 25
spec 5027 1 5028
refl 5272
law 12571
subst 12569 128 4796 12570 12572
+ 3260 1
+ 17 2971
= 12574 12575
spec 4749 127 4750
spec 12576 1 12577
subst 12565 5272 12566 12573 12578
subst 12565 12566 12560 12567 12579
= 12561 13
spec 5027 5 5028
refl 5573
law 12583
subst 12581 3061 12048 12582 12584
subst 12563 12057 12560 12580 12585
subst 12562 5573 12560 12586 12584
+ 127 13
+ 225 4802
= 12589 1
+ 5 2921
= 12591 8
refl 12453
law 12593
subst 12592 3061 12048 12582 12594
all 12428
spec 34 127 1294
spec 12596 1 12597
spec 5262 5 12598
subst 12590 12453 12560 12595 12599
= 12552 2971
refl 5271
law 12602
subst 12601 8 13 5062 12603
subst 12553 12588 12560 12600 12604
subst 12553 12560 5573 12587 12605
subst 12554 3061 112 12559 12606
subst 12553 113 17 12117 12607
mp 12550 12551 12608
intro 12609
mp 9315 1294 12610
intro 12611
gen 12612
mp 116 1294 12613
intro 12614
dne 12615
mp 4295 1294 12616
intro 12617
gen 12618
mp 116 1294 12619
intro 12620
dne 12621
intro 12622
intro 12623
gen 12624
gen 12625
gen 12626
mp 126 12549 12627
intro 12628
= 7459 1
spec 106 0 1294
= 7461 1
subst 12632 5 1 1294 7465
mp 12630 12631 12633
intro 12634
intro 12635
gen 12636
gen 12637
mp 111 12629 12638
intro 12639
= 1568 193
spec 100 51 1294
= 1 6
subst 12643 193 415 7503 11844
subst 7489 415 193 12644 7487
mp 12641 12642 12645
intro 12646
gen 12647
mp 103 12640 12648
intro 12649
spec 95 1 1294
spec 3 1 1294
mp 3 12651 12652
intro 12653
gen 12654
mp 98 12650 12655
intro 12656
= 1550 1
spec 90 0 1294
mp 12658 12659 7493
intro 12660
gen 12661
mp 93 12657 12662
intro 12663
* 69 193
* 5 193
* 17 12666
= 12665 12667
imp 84 12668
all 12669
* 59 0
* 1 0
* 5 12672
= 12671 12673
ind 84
* 69 0
= 12676 1
* 5 0
* 17 0
= 12679 70
= 1 12678
mul0 1
law 12682
refl 12672
law 12684
subst 12681 12672 0 12683 12685
refl 12678
law 12687
subst 12680 0 12672 12686 12688
= 1 12679
mul0 5
law 12691
subst 12690 12678 0 12692 12688
subst 9021 12678 12673 12689 12693
mul0 59
law 12695
subst 12677 0 12673 12694 12696
mp 12674 12675 12697
* 662 6
= 12699 1
+ 82 69
* 662 5
+ 12702 662
= 12703 1
+ 83 69
+ 8182 662
= 12706 1
+ 59 5
* 17 12708
+ 69 17
* 112 12710
= 12711 606
* 17 6
= 1 12713
mulS 5 1
law 12715
refl 12666
law 12717
subst 12714 12666 12708 12716 12718
refl 12709
law 12720
subst 12712 12708 12666 12719 12721
= 1 12711
+ 69 1
* 112 12724
+ 8182 606
= 12725 12726
spec 5708 59 5709
spec 12727 5 12728
subst 12723 12709 12705 12729 12721
subst 12707 12709 12667 12722 12730
= 12703 7239
refl 12701
law 12733
subst 12732 82 83 1294 12734
subst 12704 12705 12667 12731 12735
mulS 69 1
law 12737
subst 12700 12701 12667 12736 12738
intro 12739
gen 12740
mp 12670 12698 12741
gen 12742
gen 12743
mp 87 12664 12744
intro 12745
+ 112 17
* 12747 5
= 12748 1
* 1 18
* 5 12747
= 12751 1
+ 6844 64
+ 1488 5508
= 12754 1
+ 70 64
+ 148 5508
+ 148 1
= 12757 12758
spec 66 1 1294
spec 65 5 12760
refl 12756
law 12762
subst 12759 64 59 12761 12763
+ 1 5508
= 12754 12765
spec 65 17 12760
refl 12753
law 12768
subst 12766 6844 70 12767 12769
subst 12755 12756 77 12764 12770
* 5 113
+ 1488 59
= 12772 12773
spec 73 17 4898
spec 12774 5 12775
subst 12752 12753 77 12771 12776
* 12747 1
* 1 12747
= 12778 12779
spec 66 18 1294
spec 12780 1 12781
subst 12749 12750 77 12777 12782
gen 12783
gen 12784
gen 12785
mp 81 12746 12786
intro 12787
* 17 11868
* 17 193
+ 69 12790
= 12789 12791
imp 72 12792
all 12793
* 5 1550
+ 59 12678
= 12795 12796
ind 72
* 17 7459
= 12799 1
= 69 1
+ 59 0
+ 69 0
= 12803 12724
refl 12802
law 12805
subst 12804 0 12678 12693 12806
= 1 12803
add0 59
law 12809
subst 12808 12802 59 12810 12806
subst 12801 12802 12796 12807 12811
= 12799 70
refl 12795
law 12814
subst 12813 1550 1 7493 12815
subst 12800 59 12796 12812 12816
mp 12797 12798 12817
* 112 11882
= 12819 1
* 17 9
s 18
* 112 12822
= 12823 1
+ 68 17
* 112 18
+ 12826 112
= 12827 1
+ 71 17
+ 662 148
+ 12830 112
= 12831 1
+ 70 17
+ 69 12833
+ 148 112
+ 662 12835
+ 662 1
= 12836 12837
* 112 6
= 1 12839
mulS 17 1
law 12841
refl 12790
law 12843
subst 12840 12790 12833 12842 12844
refl 12834
law 12846
subst 12838 12833 12790 12845 12847
+ 12830 1
+ 662 12758
= 12849 12850
+ 5481 5
+ 12852 1
+ 5481 8
= 12853 12854
all 12855
spec 23 69 1294
spec 12856 70 12857
spec 12851 17 12858
subst 12832 12834 12791 12848 12859
= 12827 3263
refl 12825
law 12862
subst 12861 68 71 1294 12863
subst 12828 12829 12791 12860 12864
mulS 17 8
law 12866
subst 12824 12825 12791 12865 12867
= 12819 606
addS 5 1
law 12870
refl 12789
law 12872
subst 12869 11868 9 12871 12873
subst 12820 12821 12791 12868 12874
intro 12875
gen 12876
mp 12794 12818 12877
gen 12878
gen 12879
mp 75 12788 12880
intro 12881
= 12666 10500
imp 65 12883
all 12884
= 12672 48
ind 65
= 12678 1
* 0 5
= 1 12889
spec 49 1 1294
refl 48
law 12892
subst 12890 48 0 12891 12893
subst 12888 0 48 12894 12683
mp 12886 12887 12895
= 12713 1
= 12710 1
+ 64 5
* 6 17
= 1 12900
spec 62 1 1294
spec 61 5 12902
refl 10500
law 12904
subst 12901 10500 12899 12903 12905
= 12710 42
refl 12708
law 12908
subst 12907 59 64 1294 12909
subst 12898 12899 10500 12906 12910
subst 12897 12708 10500 12911 12716
intro 12912
gen 12913
mp 12885 12896 12914
gen 12915
mp 67 12882 12916
intro 12917
* 6 193
+ 12666 193
= 12919 12920
imp 61 12921
all 12922
+ 12672 0
= 10641 12924
ind 61
= 10645 1
+ 12678 0
= 1 12928
add0 12672
law 12930
refl 12924
law 12932
subst 12929 12924 12672 12931 12933
subst 9021 12672 12924 12934 12686
subst 12927 0 12924 12935 10649
mp 12925 12926 12936
* 168 6
= 12938 1
+ 7715 168
= 12940 1
+ 60 6
+ 69 5
+ 12943 168
= 12944 1
+ 60 5
s 12946
+ 12943 17
s 12948
= 12949 1
+ 12708 1
s 12951
+ 12710 5
s 12953
= 12954 1
+ 12708 193
+ 12710 6
= 12957 11870
refl 12956
law 12959
subst 12958 12708 12666 12719 12960
= 1 12957
addS 12708 1
law 12963
subst 12962 12956 12952 12964 12960
subst 12955 12956 12920 12961 12965
= 12949 193
+ 12943 1
+ 12724 5
= 12968 12969
+ 752 1
+ 12837 5
= 12971 12972
all 12973
spec 29 59 1294
spec 12974 1 12975
spec 12970 5 12976
refl 12947
law 12978
subst 12967 12946 12951 12977 12979
subst 12950 12952 12920 12966 12980
addS 60 5
law 12982
subst 12945 12947 12920 12981 12983
= 12940 11874
subst 12985 58 60 1294 10769
subst 12941 12942 12920 12984 12986
mulS 6 1
law 12988
subst 12939 10767 12920 12987 12989
intro 12990
gen 12991
mp 12923 12937 12992
gen 12993
mp 63 12918 12994
intro 12995
* 51 193
= 12997 193
imp 56 12998
all 12999
* 51 0
= 13001 0
ind 56
mul0 51
law 13004
mp 13002 13003 13005
* 51 6
= 13007 1
+ 55 51
+ 343 51
= 13010 1
+ 55 0
s 13012
+ 343 0
s 13014
= 13015 1
s 55
= 344 193
refl 13017
law 13019
subst 13018 55 1 1294 13020
= 13015 193
add0 55
law 13023
refl 13013
law 13025
subst 13022 13012 55 13024 13026
subst 13016 13017 193 13021 13027
addS 55 0
law 13029
subst 13011 13013 193 13028 13030
mulS 51 1
law 13032
subst 13008 13009 193 13031 13033
intro 13034
gen 13035
mp 13000 13006 13036
mp 57 12996 13037
intro 13038
= 4844 1
+ 12672 1
+ 12678 5
= 13042 1
= 13042 13
refl 13041
law 13045
subst 13044 12672 0 12683 13046
subst 13043 2 1 12652 13047
mulS 1 0
law 13049
subst 13040 13041 1 13048 13050
gen 13051
mp 54 13039 13052
intro 13053
* 0 193
= 13055 0
imp 49 13056
all 13057
* 0 0
= 13059 0
ind 49
mul0 0
law 13062
mp 13060 13061 13063
* 0 6
= 13065 1
+ 48 0
+ 12889 0
= 13068 1
add0 48
law 13070
subst 13069 48 0 1294 13071
mulS 0 1
law 13073
subst 13066 13067 0 13072 13074
intro 13075
gen 13076
mp 13058 13064 13077
mp 50 13054 13078
intro 13079
= 113 25
imp 13081 9903
= 128 8
= 127 5
imp 13083 13084
all 13085
spec 40 17 1294
spec 13086 5 13087
spec 13082 1 13088
= 135 1
= 11930 1
spec 14 5 7486
subst 13091 13 8 13092 1294
subst 13090 42 8 13093 11966
mp 36 13089 13094
intro 13095
gen 13096
gen 13097
gen 13098
mp 47 13080 13099
intro 13100
+ 17 193
= 13102 11868
imp 13103 37
imp 38 13104
all 13105
= 7459 1550
imp 13107 104
ind 38
subst 12632 1550 1 7493 1294
subst 2330 7459 1 13110 11887
intro 13111
mp 13108 13109 13112
= 11925 9
inj 25 8
law 13115
+ 112 6
= 13117 1
subst 13118 11868 9 12871 1294
= 1 13117
addS 17 1
law 13121
refl 13102
law 13123
subst 13120 13102 11925 13122 13124
subst 11928 13102 9 13119 13125
mp 13114 13116 13126
mp 36 1294 13127
intro 13128
intro 13129
gen 13130
mp 13106 13113 13131
gen 13132
gen 13133
mp 41 13101 13134
intro 13135
+ 112 18
= 13137 1
+ 12747 5
= 13139 1
+ 4802 1
+ 17 112
+ 13142 1
= 13143 5551
spec 4749 17 4750
spec 13144 1 13145
= 13139 13
spec 3264 5 3265
refl 19
law 13149
subst 13147 18 4802 13148 13150
subst 13140 13141 31 13146 13151
= 1 13139
+ 12747 1
= 13154 5550
spec 5575 5 5576
spec 13155 1 13156
subst 13153 19 20 13157 13150
subst 13138 19 31 13152 13158
gen 13159
gen 13160
gen 13161
mp 35 13136 13162
intro 13163
+ 17 13
+ 135 17
= 1 13166
spec 5575 1 5576
spec 4748 5 13168
refl 26
law 13170
subst 13167 26 13165 13169 13171
= 13137 113
refl 20
law 13174
subst 13173 8 13 5062 13175
subst 13138 13165 26 13172 13176
subst 13140 20 26 13177 13157
gen 13178
gen 13179
gen 13180
mp 30 13164 13181
intro 13182
+ 18 193
+ 17 11868
= 13184 13185
imp 21 13186
all 13187
+ 8 0
+ 5 1550
= 13189 13190
ind 21
+ 18 0
= 13193 1
= 18 25
= 1 7459
refl 1550
law 13197
subst 13196 1550 1 7493 13198
refl 8
law 13200
subst 13195 1 1550 13199 13201
add0 8
law 13203
subst 13194 8 13190 13202 13204
mp 13191 13192 13205
+ 12747 6
= 13207 1
s 19
s 13139
= 13210 1
s 20
s 13137
= 13213 1
+ 17 9
+ 112 12822
= 13216 113
= 1 11882
subst 13218 11868 9 12871 11898
refl 13215
law 13220
subst 13217 9 11868 13219 13221
= 1 13216
addS 17 8
law 13224
subst 13223 13215 13212 13225 13221
subst 13214 13215 13185 13222 13226
= 13210 193
refl 13209
law 13229
subst 13228 19 20 1294 13230
subst 13211 13212 13185 13227 13231
addS 18 1
law 13233
subst 13208 13209 13185 13232 13234
intro 13235
gen 13236
mp 13188 13206 13237
gen 13238
gen 13239
mp 24 13183 13240
intro 13241
= 11868 7429
imp 14 13243
all 13244
= 1550 2
ind 14
+ 0 5
= 1 13248
refl 2
law 13250
subst 13249 2 1 12652 13251
subst 12630 1 2 13252 7493
mp 13246 13247 13253
= 12822 1
s 13
= 1 7432
spec 11 1 1294
spec 10 5 13258
subst 13257 7429 13256 13259 7505
= 12822 193
refl 9
law 13262
subst 13261 8 13 1294 13263
subst 13255 13256 7429 13260 13264
subst 11883 9 7429 13265 12871
intro 13266
gen 13267
mp 13245 13254 13268
gen 13269
mp 16 13242 13270
intro 13271
+ 6 193
s 11868
= 13273 13274
imp 10 13275
all 13276
+ 193 0
= 13278 7490
ind 10
+ 6 0
= 13281 1
subst 11819 1 1550 13199 11844
add0 193
law 13284
subst 13282 193 7490 13283 13285
mp 13279 13280 13286
+ 168 6
= 13288 1
s 7
s 7435
= 13291 1
s 9
s 12822
= 13294 193
refl 13293
law 13296
subst 13295 9 11868 13219 13297
= 13291 193
refl 13290
law 13300
subst 13299 7 9 1294 13301
subst 13292 13293 13274 13298 13302
addS 6 1
law 13304
subst 13289 13290 13274 13303 13305
intro 13306
gen 13307
mp 13277 13287 13308
gen 13309
mp 12 13272 13310
intro 13311
+ 0 193
= 13313 193
imp 3 13314
all 13315
+ 0 0
= 13317 0
ind 3
add0 0
law 13320
mp 13318 13319 13321
+ 0 6
= 13323 1
s 2
s 13248
= 13326 193
refl 13325
law 13328
subst 13327 2 1 1294 13329
addS 0 1
law 13331
subst 13324 13325 193 13330 13332
intro 13333
gen 13334
mp 13316 13322 13335
mp 4 13312 13336"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n0))))))) :=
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
