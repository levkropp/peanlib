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
+ 12 2
v n2
= 21 22
imp 23 6
all 24
imp 25 6
imp 20 26
all 27
s 22
+ 29 2
= 30 1
imp 31 6
all 32
imp 33 6
imp 28 34
imp 34 28
imp 36 6
imp 35 37
imp 38 6
all 39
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
* 121 17
+ 127 1
* 106 5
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
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 102 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 102 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 98 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 102 177
all 178
all 179
imp 168 98
imp 102 181
all 182
all 183
* 0 0
+ 185 1
= 186 0
imp 187 83
all 188
imp 189 83
+ 51 1
* 51 51
= 191 192
imp 193 83
all 194
imp 195 83
imp 196 83
imp 190 197
imp 198 83
= 7 17
imp 200 83
all 201
imp 202 83
imp 164 203
all 204
all 205
imp 176 83
imp 207 168
all 208
all 209
* 5 5
s 211
+ 212 1
* 6 6
= 213 214
imp 215 83
all 216
imp 217 83
all 218
+ 211 1
= 220 211
imp 221 83
all 222
imp 223 83
imp 218 83
imp 224 225
imp 226 83
all 227
= 220 17
imp 229 83
all 230
imp 231 83
= 141 214
imp 233 83
all 234
imp 235 83
imp 236 83
imp 232 237
imp 238 83
s 106
= 220 240
imp 241 83
all 242
imp 243 83
s 240
+ 245 1
= 246 214
imp 247 83
all 248
imp 249 83
imp 250 83
imp 244 251
imp 252 83
imp 253 83
all 254
imp 255 83
imp 239 256
all 257
all 258
imp 239 83
all 260
imp 261 83
all 262
= 141 211
imp 264 83
all 265
imp 266 83
= 220 106
imp 268 83
all 269
imp 270 83
+ 240 1
= 272 214
imp 273 83
all 274
imp 275 83
imp 276 83
imp 271 277
imp 278 83
imp 279 203
all 280
imp 267 281
imp 281 267
hyp
imp 279 83
all 285
spec 262 5 284
* 17 17
= 272 288
imp 289 83
all 290
imp 291 83
+ 214 1
= 293 288
imp 294 83
all 295
imp 296 83
s 121
+ 298 1
* 140 140
= 299 300
imp 301 83
all 302
imp 303 83
+ 300 1
= 305 5
imp 306 83
all 307
imp 308 83
= 299 5
imp 310 83
all 311
imp 312 83
imp 309 313
imp 304 314
v n5
s 316
+ 317 1
= 318 17
imp 319 83
all 320
imp 321 83
= 318 5
imp 323 83
all 324
imp 325 83
imp 102 326
imp 322 327
all 328
* 157 157
spec 119 140 284
spec 329 330 331
spec 315 211 332
mp 276 284 284
intro 334
intro 335
mp 278 284 336
intro 337
dne 338
mp 276 333 339
= 141 106
imp 341 83
all 342
imp 343 83
= 305 129
imp 345 83
all 346
imp 347 83
imp 176 348
imp 344 349
= 272 121
imp 351 83
all 352
imp 353 83
* 240 17
+ 355 1
* 121 5
= 356 357
imp 358 83
all 359
imp 360 83
imp 102 361
imp 354 362
all 363
= 299 106
imp 365 83
all 366
imp 367 83
* 298 17
+ 369 1
= 370 129
imp 371 83
all 372
imp 373 83
imp 102 374
imp 368 375
all 376
all 377
spec 138 157 284
spec 378 5 379
spec 364 157 380
spec 350 5 381
= 220 121
imp 383 83
all 384
imp 385 83
= 299 214
imp 387 83
all 388
imp 389 83
imp 390 83
imp 386 391
imp 392 83
= 7 106
imp 394 83
all 395
imp 396 83
imp 393 397
spec 398 1 284
mp 279 399 284
mp 203 382 400
mp 203 401 400
mp 297 340 402
mp 292 284 403
intro 404
gen 405
mp 286 287 406
intro 407
dne 408
intro 409
mp 283 284 410
imp 115 83
imp 412 397
spec 205 5 284
spec 413 1 414
= 272 106
imp 416 83
all 417
imp 418 83
spec 153 17 284
+ 288 1
= 421 106
imp 422 83
all 423
imp 424 83
* 106 106
= 299 426
imp 427 83
all 428
imp 429 83
+ 426 1
= 431 5
imp 432 83
all 433
imp 434 83
imp 435 313
imp 430 436
spec 329 211 331
spec 437 17 438
mp 292 439 284
= 421 211
imp 441 83
all 442
imp 443 83
= 431 288
imp 445 83
all 446
imp 447 83
= 421 5
imp 449 83
all 450
imp 451 83
imp 452 435
imp 448 453
* 121 121
+ 455 1
= 456 17
imp 457 83
all 458
imp 459 83
= 456 5
imp 461 83
all 462
imp 463 83
imp 102 464
imp 460 465
all 466
* 1 1
spec 119 211 284
spec 467 468 469
spec 454 17 470
= 431 69
imp 472 83
all 473
imp 474 83
imp 115 475
imp 111 476
+ 316 1
= 478 106
imp 479 83
all 480
imp 481 83
* 316 17
+ 483 1
= 484 129
imp 485 83
all 486
imp 487 83
imp 102 488
imp 482 489
all 490
all 491
spec 138 5 284
spec 492 1 493
spec 136 5 494
spec 477 1 495
mp 102 496 284
mp 102 497 284
mp 444 471 498
mp 271 284 284
intro 500
intro 501
mp 278 284 502
intro 503
dne 504
mp 271 499 505
mp 425 440 506
mp 419 420 507
intro 508
mp 164 415 509
intro 510
gen 511
intro 512
mp 282 411 513
intro 514
gen 515
gen 516
intro 517
= 220 140
imp 519 83
all 520
imp 521 83
s 140
+ 523 1
= 524 214
imp 525 83
all 526
imp 527 83
imp 528 83
imp 522 529
imp 530 83
imp 531 83
all 532
imp 533 83
imp 262 534
all 535
= 220 0
imp 537 83
all 538
imp 539 83
= 191 214
imp 541 83
all 542
imp 543 83
imp 544 83
imp 540 545
imp 546 83
imp 547 83
all 548
imp 549 83
ind 262
spec 548 0 284
mp 199 552 284
intro 553
mp 550 551 554
= 220 298
imp 556 83
all 557
imp 558 83
s 298
+ 560 1
= 561 214
imp 562 83
all 563
imp 564 83
imp 565 83
imp 559 566
imp 567 83
imp 568 83
all 569
imp 570 83
imp 279 571
spec 258 5 284
spec 572 1 573
mp 239 574 284
mp 256 284 575
intro 576
gen 577
mp 261 284 578
intro 579
dne 580
intro 581
gen 582
mp 536 555 583
mp 263 518 584
intro 585
= 293 140
imp 587 83
all 588
imp 589 83
s 6
* 591 591
= 524 592
imp 593 83
all 594
imp 595 83
imp 596 83
imp 590 597
imp 598 83
spec 254 157 284
* 523 523
= 7 601
imp 602 83
all 603
imp 604 83
imp 605 83
imp 309 606
imp 607 83
= 8 300
imp 609 83
all 610
imp 611 83
= 214 1
imp 612 613
imp 309 614
spec 183 330 284
spec 615 6 616
= 246 5
imp 618 83
all 619
imp 620 83
imp 621 83
= 8 240
imp 623 83
all 624
imp 625 83
imp 622 626
spec 209 6 284
spec 627 330 628
mp 529 629 284
mp 590 617 630
mp 236 284 284
intro 632
intro 633
mp 238 284 634
intro 635
dne 636
mp 236 631 637
spec 227 157 284
subst 608 330 6 638 639
mp 599 600 640
intro 641
mp 256 284 642
intro 643
spec 254 1 284
= 25 140
imp 646 83
all 647
imp 648 83
imp 115 452
imp 425 650
= 431 17
imp 652 83
all 653
imp 654 83
imp 102 435
imp 655 656
all 657
spec 119 468 284
spec 658 5 659
spec 651 6 660
mp 232 284 284
intro 662
intro 663
mp 238 284 664
intro 665
dne 666
mp 232 661 667
spec 96 5 284
mp 649 668 669
mp 522 284 670
mp 528 671 284
intro 672
mp 531 645 673
intro 674
mp 256 284 675
intro 676
mp 529 644 677
intro 678
dne 679
intro 680
gen 681
gen 682
mp 259 586 683
intro 684
spec 86 468 284
mp 224 284 686
spec 218 1 284
mp 218 687 688
intro 689
gen 690
mp 228 685 691
intro 692
s 468
+ 1 1
+ 694 695
= 696 330
spec 216 695 284
+ 5 5
+ 212 699
= 700 1
+ 1 468
+ 1 702
+ 51 703
= 1 214
* 191 191
+ 51 5
* 707 707
= 708 1
+ 191 702
+ 707 1
+ 51 8
= 711 712
all 713
spec 23 51 284
spec 714 1 715
spec 713 702 716
* 51 191
* 1 191
+ 718 719
* 51 707
* 5 707
+ 721 722
= 723 1
+ 191 719
+ 707 722
= 726 711
= 722 1
+ 52 468
* 5 51
+ 730 211
+ 1 211
= 731 732
spec 53 1 284
refl 729
law 735
subst 733 52 1 734 736
* 5 191
+ 730 59
= 738 739
spec 74 1 284
spec 73 51 741
spec 740 1 742
subst 728 729 702 737 743
refl 725
law 745
subst 727 719 702 744 746
+ 1 722
= 723 748
= 721 1
+ 192 55
* 51 5
+ 192 752
= 753 1
+ 51 55
+ 51 752
= 756 191
spec 56 1 284
refl 755
law 759
subst 757 55 1 758 760
+ 1 752
= 753 762
spec 56 51 284
refl 751
law 765
subst 763 192 51 764 766
subst 754 755 191 761 767
= 718 751
* 51 8
+ 752 55
= 770 771
all 772
spec 74 51 284
spec 773 51 774
spec 769 1 775
subst 750 751 191 768 776
refl 720
law 778
subst 749 718 191 777 779
subst 724 725 710 747 780
* 707 1
+ 55 59
= 782 783
all 784
spec 80 51 284
spec 785 1 786
spec 784 191 787
subst 709 720 710 781 788
subst 709 710 704 717 789
* 191 157
* 707 6
= 792 782
= 6 1
+ 1 51
spec 15 1 284
spec 14 51 796
+ 5 51
= 1 798
= 798 1
+ 1 0
s 801
+ 5 0
s 803
= 804 157
add0 1
law 806
refl 802
law 808
subst 805 801 1 807 809
addS 1 0
law 811
subst 800 802 157 810 812
refl 795
law 814
subst 799 795 157 813 815
subst 794 795 191 797 816
refl 791
law 818
subst 793 157 191 817 819
* 1 6
= 214 821
refl 330
law 823
subst 822 157 191 817 824
subst 613 791 706 820 825
subst 613 706 704 790 826
subst 705 330 704 827 824
+ 51 468
+ 829 695
+ 51 211
+ 831 699
= 832 1
+ 468 695
+ 51 834
+ 211 699
+ 51 836
= 837 191
= 836 1
+ 468 1
+ 1 840
+ 211 5
+ 5 842
= 843 8
= 220 732
spec 15 468 284
spec 845 1 846
refl 841
law 848
subst 844 840 702 847 849
+ 211 8
+ 5 220
= 851 852
+ 288 8
+ 5 421
= 854 855
all 856
spec 34 468 284
spec 857 1 858
spec 853 1 859
subst 839 841 703 850 860
refl 835
law 862
subst 838 834 703 861 863
+ 831 1
+ 51 220
= 865 866
spec 714 468 715
spec 867 695 868
subst 833 835 704 864 869
+ 1 699
= 700 871
= 212 1
+ 468 51
spec 845 51 846
+ 211 51
= 1 876
= 876 1
+ 468 0
s 879
+ 211 0
s 881
= 882 157
add0 468
law 884
refl 880
law 886
subst 883 879 468 885 887
addS 468 0
law 889
subst 878 880 694 888 890
refl 874
law 892
subst 877 874 694 891 893
subst 873 874 829 875 894
refl 696
law 896
subst 872 694 829 895 897
subst 701 830 704 870 898
subst 701 704 330 828 899
mp 697 698 900
intro 901
gen 902
mp 219 693 903
intro 904
imp 168 83
spec 205 1 284
spec 204 5 907
mp 906 908 284
mp 176 284 909
intro 910
dne 911
intro 912
gen 913
gen 914
mp 210 905 915
intro 916
= 1 5
imp 918 83
spec 179 1 284
spec 178 5 920
= 8 106
imp 922 83
all 923
imp 924 83
imp 412 925
spec 170 5 284
spec 926 1 927
mp 164 928 284
mp 168 921 929
= 17 1
imp 931 115
spec 104 5 284
spec 932 1 933
refl 1
law 935
subst 918 1 5 284 936
mp 98 934 937
mp 102 284 938
intro 939
mp 919 930 940
intro 941
gen 942
gen 943
mp 206 917 944
intro 945
+ 185 0
= 947 0
spec 188 0 284
= 947 1
+ 0 0
add0 0
law 952
= 947 801
mul0 0
law 955
refl 947
law 957
subst 954 185 0 956 958
subst 950 951 0 953 959
mp 948 949 960
intro 961
mp 190 284 962
+ 51 0
= 964 192
spec 194 0 284
= 964 1
= 1 192
refl 192
law 969
subst 968 192 51 764 970
add0 51
law 972
subst 967 51 192 971 973
mp 965 966 974
intro 975
mp 196 963 976
intro 977
mp 199 946 978
intro 979
= 141 17
imp 981 83
all 982
imp 983 83
spec 153 5 284
= 272 17
imp 986 83
all 987
imp 988 83
= 272 5
imp 990 83
all 991
imp 992 83
imp 102 993
imp 989 994
= 299 17
imp 996 83
all 997
imp 998 83
imp 102 313
imp 999 1000
all 1001
spec 119 6 284
spec 1002 1 1003
spec 995 5 1004
imp 931 83
imp 1006 993
imp 115 1007
spec 179 5 284
spec 1008 1 1009
mp 102 1010 284
mp 172 1011 284
mp 176 1005 1012
mp 168 1013 284
mp 984 985 1014
intro 1015
dne 1016
intro 1017
intro 1018
gen 1019
gen 1020
mp 184 980 1021
intro 1022
spec 162 1 284
mp 156 1024 284
spec 366 1 284
+ 298 5
= 1027 1
+ 106 5
= 1 106
+ 121 17
= 1 1031
refl 1029
law 1033
subst 1032 1029 17 284 1034
refl 17
law 1036
subst 1030 17 1029 1035 1037
= 1027 122
= 1 17
refl 5
law 1041
subst 1040 5 157 284 1042
+ 1 106
+ 51 1044
+ 106 157
+ 121 6
= 1 1047
= 1047 1
+ 106 191
+ 121 707
= 1051 1
+ 51 107
+ 121 5
+ 51 1054
= 1055 191
+ 1 121
= 122 1057
spec 15 106 284
spec 1058 1 1059
refl 1053
law 1061
subst 1056 107 1044 1060 1062
+ 121 191
+ 51 122
= 1064 1065
+ 316 8
+ 5 478
= 1067 1068
all 1069
spec 34 106 284
spec 1070 51 1071
spec 1066 1 1072
subst 1052 1053 1045 1063 1073
= 1047 122
refl 1046
law 1076
subst 1075 157 191 817 1077
subst 1049 1050 1045 1074 1078
subst 1048 1046 1045 1079 1077
+ 51 106
+ 1081 1
+ 51 121
+ 1083 5
= 1084 1
+ 1083 1
= 1086 1065
spec 714 106 715
spec 1087 1 1088
subst 1085 1053 1045 1063 1089
= 1027 13
= 298 1
+ 106 51
spec 1058 51 1059
+ 121 51
= 1 1095
= 1095 1
+ 106 0
s 1098
+ 121 0
s 1100
= 1101 157
add0 106
law 1103
refl 1099
law 1105
subst 1102 1098 106 1104 1106
addS 106 0
law 1108
subst 1097 1099 240 1107 1109
refl 1093
law 1111
subst 1096 1093 240 1110 1112
subst 1092 1093 1081 1094 1113
refl 272
law 1115
subst 1091 240 1081 1114 1116
subst 1028 1082 1045 1090 1117
subst 1028 1045 1046 1080 1118
subst 1039 157 5 1043 1119
subst 1028 1029 17 1038 1120
mp 986 1026 1121
intro 1122
mp 368 284 1123
intro 1124
gen 1125
mp 160 1025 1126
intro 1127
dne 1128
mp 989 284 1129
intro 1130
= 106 1
= 106 107
subst 918 1 0 284 936
= 1 1098
+ 17 0
add0 17
law 1137
refl 1136
law 1139
subst 1135 1136 17 1138 1140
subst 1133 0 1 1134 1141
subst 1132 25 5 284 1142
mp 37 284 1143
intro 1144
dne 1145
mp 989 284 1146
intro 1147
mp 156 1131 1148
intro 1149
dne 1150
mp 989 284 1151
intro 1152
gen 1153
mp 101 284 1154
intro 1155
dne 1156
intro 1157
intro 1158
gen 1159
gen 1160
mp 180 1023 1161
intro 1162
= 8 140
imp 1164 83
all 1165
imp 1166 83
imp 207 1167
all 1168
imp 170 1169
all 1170
imp 91 83
= 8 0
imp 1173 83
all 1174
imp 1175 83
imp 1172 1176
all 1177
ind 170
spec 91 1 284
mp 91 284 1180
intro 1181
dne 1182
intro 1183
gen 1184
mp 1178 1179 1185
= 25 240
imp 1187 83
all 1188
imp 1189 83
= 8 298
imp 1191 83
all 1192
imp 1193 83
spec 147 1 284
spec 146 17 1195
= 122 5
imp 1197 83
all 1198
imp 1199 83
imp 1200 83
= 8 121
imp 1202 83
all 1203
imp 1204 83
imp 1201 1205
spec 1206 1 284
= 299 6
imp 1208 83
all 1209
imp 1210 83
imp 1200 1211
spec 147 17 284
spec 1212 1 1213
mp 115 1214 284
subst 313 157 5 1043 1215
mp 989 284 1216
intro 1217
mp 412 1207 1218
mp 925 1196 1219
subst 1194 157 5 1043 1220
mp 1190 284 1221
intro 1222
gen 1223
mp 160 1025 1224
intro 1225
dne 1226
mp 1167 284 1227
intro 1228
spec 91 6 284
subst 626 0 1 1134 1230
mp 1167 284 1231
intro 1232
mp 156 1229 1233
intro 1234
dne 1235
intro 1236
gen 1237
intro 1238
gen 1239
mp 1171 1186 1240
mp 171 1163 1241
intro 1242
= 157 0
imp 1244 83
= 6 157
imp 1246 83
all 1247
imp 1248 83
imp 1245 1249
imp 162 1250
all 1251
= 0 0
imp 1253 83
= 0 157
imp 1255 83
all 1256
imp 1257 83
imp 1254 1258
ind 162
refl 0
law 1261
mp 1253 284 1262
intro 1263
dne 1264
intro 1265
mp 1259 1260 1266
= 157 157
spec 1247 1 284
refl 157
law 1270
mp 1268 1269 1271
intro 1272
intro 1273
intro 1274
gen 1275
mp 1252 1267 1276
mp 163 1243 1277
intro 1278
nz 1
law 1280
+ 5 157
= 1282 803
+ 1 6
= 1284 801
= 6 0
imp 1285 1286
+ 1 140
= 1288 13
= 140 5
imp 1289 1290
all 1291
spec 46 157 284
spec 1292 0 1293
spec 1287 5 1294
+ 17 6
= 1296 1
+ 140 5
= 1298 1
= 1 1136
add0 5
law 1301
refl 803
law 1303
subst 1300 803 5 1302 1304
subst 1299 5 803 1305 284
+ 51 13
= 1 1298
+ 51 17
+ 1309 5
= 1310 1
+ 51 18
= 1312 191
= 25 42
spec 15 5 284
spec 1314 1 1315
refl 712
law 1317
subst 1313 8 13 1316 1318
+ 1309 1
+ 51 25
= 1320 1321
spec 714 5 715
spec 1322 1 1323
subst 1311 712 1307 1319 1324
= 1298 13
= 140 1
spec 1314 51 1315
+ 17 51
= 1 1329
= 1329 1
s 1136
= 1332 157
refl 804
law 1334
subst 1333 803 5 1302 1335
addS 5 0
law 1337
subst 1331 804 6 1336 1338
refl 798
law 1340
subst 1330 798 6 1339 1341
subst 1327 798 707 1328 1342
refl 7
law 1344
subst 1326 6 707 1343 1345
subst 1299 711 1307 1325 1346
subst 1308 7 1307 1347 1345
+ 5 191
+ 17 707
= 1350 1
+ 17 191
= 1352 1321
+ 106 8
+ 5 107
= 1354 1355
all 1356
spec 34 5 284
spec 1357 51 1358
spec 1353 1 1359
subst 1351 712 1307 1319 1360
= 1296 25
refl 1282
law 1363
subst 1362 157 191 817 1364
subst 1297 1349 1307 1361 1365
subst 1297 1307 7 1348 1366
subst 1297 7 803 1306 1367
mp 1283 1295 1368
mp 1244 1281 1369
mp 83 284 1370
intro 1371
gen 1372
mp 151 284 1373
intro 1374
dne 1375
intro 1376
gen 1377
mp 154 1279 1378
intro 1379
= 272 140
imp 1381 83
all 1382
imp 1383 83
spec 1382 1 284
+ 240 5
= 1386 157
= 1 1029
refl 25
law 1389
subst 1388 25 5 284 1390
subst 1040 5 25 1391 1042
= 1386 1
+ 51 42
s 25
s 1029
= 1 1396
= 1396 1
+ 42 51
+ 5 106
+ 1400 51
= 1401 1
+ 1 1309
= 1349 712
spec 34 1 284
spec 33 51 1405
spec 1404 17 1406
+ 1 1329
+ 5 1093
= 1409 8
= 107 1044
spec 15 17 284
spec 1411 51 1412
refl 1408
law 1414
subst 1410 1329 1309 1413 1415
+ 1400 1
= 1417 1355
spec 23 1 284
spec 22 17 1419
spec 1418 51 1420
subst 1402 1408 1403 1416 1421
subst 1402 1403 1394 1407 1422
s 42
= 1 1401
+ 42 0
s 1426
+ 1400 0
s 1428
= 1429 157
add0 42
law 1431
refl 1427
law 1433
subst 1430 1426 42 1432 1434
addS 42 0
law 1436
subst 1402 1427 1424 1435 1437
refl 1399
law 1439
subst 1425 1399 1424 1438 1440
= 1396 157
spec 1411 1 1412
refl 1395
law 1444
subst 1442 25 42 1443 1445
subst 1398 1424 1399 1441 1446
subst 1398 1399 1394 1423 1447
subst 1397 1395 1394 1448 1445
+ 1081 5
= 1450 1
+ 51 1029
= 1452 191
refl 1321
law 1454
subst 1453 25 42 1443 1455
= 1082 1053
spec 714 17 715
spec 1457 1 1458
subst 1451 1321 1394 1456 1459
= 1386 13
= 240 1
= 1 1093
= 1093 1
= 1099 157
refl 1332
law 1466
subst 1465 1136 17 1138 1467
addS 17 0
law 1469
subst 1464 1332 140 1468 1470
refl 1329
law 1472
subst 1463 1329 140 1471 1473
subst 1462 1329 1309 1413 1474
refl 141
law 1476
subst 1461 140 1309 1475 1477
subst 1393 1320 1394 1460 1478
subst 1393 1394 1395 1449 1479
subst 1387 25 5 1392 1480
mp 142 1385 1481
intro 1482
mp 1384 284 1483
intro 1484
gen 1485
mp 101 284 1486
intro 1487
dne 1488
intro 1489
gen 1490
gen 1491
mp 148 1380 1492
intro 1493
* 316 106
+ 1495 1
= 1496 127
imp 1497 83
all 1498
imp 1499 83
v n6
* 1501 121
+ 1502 1
= 1503 1495
imp 1504 83
all 1505
imp 1506 83
* 5 106
* 121 1
+ 1508 1509
+ 1495 1510
= 1511 127
spec 1505 1510 284
* 17 121
+ 1514 64
+ 1502 1515
* 1 106
= 1516 1517
+ 316 5
= 1 316
+ 1501 17
= 1 1521
refl 1519
law 1523
subst 1522 1519 121 284 1524
refl 121
law 1526
subst 1520 121 1519 1525 1527
* 1521 5
+ 1514 1529
+ 1502 1530
* 1521 1
= 1531 1532
= 1 1054
refl 107
law 1535
subst 1534 107 17 284 1536
subst 1030 17 107 1537 1037
= 1531 1
* 1 316
* 106 316
+ 1508 1541
+ 1540 1542
+ 64 1543
* 1519 107
* 1521 1054
= 1 1546
= 1546 1
+ 5 316
* 1549 1044
+ 17 1501
+ 5 121
* 1551 1552
= 1553 1
+ 64 1508
+ 1540 1541
+ 1555 1556
* 5 17
+ 1558 1514
* 5 1501
* 121 1501
+ 1560 1561
+ 1559 1562
= 1563 1
+ 1508 1556
+ 64 1565
+ 1514 1562
+ 1558 1567
+ 1558 1
= 1568 1569
+ 1560 1
+ 1514 1571
+ 1514 1
+ 1560 1573
= 1572 1574
+ 1541 8
+ 1541 1
+ 5 1577
= 1576 1578
all 1579
spec 34 1508 284
spec 1580 1540 1581
spec 1575 1541 1582
refl 1566
law 1584
subst 1570 1565 1543 1583 1585
+ 1559 1
+ 1558 1573
= 1587 1588
* 17 106
+ 1590 5
+ 1591 1
+ 1590 8
= 1592 1593
all 1594
spec 23 64 284
spec 1595 1508 1596
spec 1589 1556 1597
subst 1564 1566 1544 1586 1598
* 5 1044
* 316 1044
+ 1600 1601
* 17 1552
* 1501 1552
+ 1603 1604
= 1605 1
+ 1555 1601
+ 1559 1604
= 1608 1587
= 1604 1
* 316 1
+ 1611 1495
* 1501 5
+ 1613 1502
= 1614 1
+ 1540 1495
+ 1560 1502
= 1617 1571
* 1501 1
* 1 1501
= 1619 1620
spec 66 316 284
spec 1621 106 1622
refl 1616
law 1624
subst 1618 1495 1541 1623 1625
+ 1 1502
= 1614 1627
spec 1621 1 1622
refl 1612
law 1630
subst 1628 1611 1540 1629 1631
subst 1615 1616 1556 1626 1632
* 1501 8
+ 1613 1619
= 1634 1635
v n7
* 1637 8
* 1637 5
* 1637 1
+ 1639 1640
= 1638 1641
all 1642
spec 74 316 284
spec 1643 1 1644
spec 1636 106 1645
subst 1610 1612 1556 1633 1646
refl 1607
law 1648
subst 1609 1601 1556 1647 1649
+ 1 1604
= 1605 1651
= 1603 1
+ 59 1508
+ 69 1514
+ 1 1514
= 1655 1656
* 1 17
= 70 1658
spec 66 5 284
spec 1659 1 1660
refl 1654
law 1662
subst 1657 59 64 1661 1663
* 106 8
* 106 1
+ 129 1666
= 1665 1667
all 1668
spec 74 5 284
spec 1669 1 1670
spec 72 106 1671
subst 1653 1654 1555 1664 1672
refl 1602
law 1674
subst 1652 1600 1555 1673 1675
subst 1606 1607 1557 1650 1676
* 1551 1
+ 70 1619
= 1678 1679
* 1029 1
+ 1666 59
= 1681 1682
all 1683
spec 80 5 284
spec 1684 316 1685
spec 1680 1044 1686
subst 1554 1602 1557 1677 1687
subst 1554 1557 1544 1599 1688
* 1549 107
* 1551 1054
= 1691 1678
refl 1690
law 1693
subst 1692 107 1044 1060 1694
* 1 1054
= 1546 1696
+ 1501 1
+ 1 1501
= 1698 1699
spec 15 316 284
spec 1700 5 1701
refl 1545
law 1703
subst 1697 1519 1549 1702 1704
subst 1548 1690 1550 1695 1705
subst 1548 1550 1544 1689 1706
subst 1547 1545 1544 1707 1704
+ 1540 1508
+ 64 1709
+ 1541 1710
+ 1560 1514
+ 1558 1712
+ 1561 1713
= 1714 1
+ 1541 1709
+ 64 1716
+ 1561 1712
+ 1558 1718
= 1719 1569
= 1718 1
+ 1541 1508
+ 1540 1722
+ 1561 1514
+ 1560 1724
= 1725 1571
+ 1561 1
+ 1 1561
= 1727 1728
spec 15 1541 284
spec 1729 1508 1730
refl 1723
law 1732
subst 1726 1722 1542 1731 1733
+ 1561 1571
+ 1560 1727
= 1735 1736
* 316 1637
+ 1738 8
+ 1738 1
+ 5 1740
= 1739 1741
all 1742
spec 34 1541 284
spec 1743 1540 1744
spec 1737 1508 1745
subst 1721 1723 1543 1734 1746
refl 1717
law 1748
subst 1720 1716 1543 1747 1749
+ 1561 1569
+ 1558 1727
= 1751 1752
spec 1743 64 1744
spec 1753 1709 1754
subst 1715 1717 1544 1750 1755
* 1519 1
+ 1508 1757
+ 1541 1758
+ 1561 1530
= 1760 1727
= 1530 1
+ 64 1540
+ 1508 1763
+ 1558 1560
+ 1514 1765
= 1766 1
+ 1508 1540
+ 64 1768
+ 1514 1560
+ 1558 1770
= 1771 1569
= 1573 1656
spec 15 1508 284
spec 1773 1540 1774
refl 1769
law 1776
subst 1772 1768 1709 1775 1777
+ 1514 1569
= 1779 1588
spec 1580 64 1581
spec 1780 1540 1781
subst 1767 1769 1710 1778 1782
= 1530 1573
= 1529 1
* 1549 1
* 1551 5
= 1787 1
+ 59 1611
+ 69 1613
= 1790 1
+ 64 1611
+ 1558 1613
= 1793 1569
refl 1792
law 1795
subst 1794 1611 1540 1629 1796
+ 1 1613
= 1790 1798
refl 1789
law 1800
subst 1799 59 64 1661 1801
subst 1791 1792 1763 1797 1802
spec 1680 1 1686
subst 1788 1789 1763 1803 1804
= 1529 64
refl 1757
law 1807
subst 1806 1519 1549 1702 1808
subst 1785 1786 1763 1805 1809
refl 1758
law 1811
subst 1784 1757 1763 1810 1812
subst 1762 1764 1710 1783 1813
refl 1759
law 1815
subst 1761 1758 1710 1814 1816
+ 1 1530
= 1531 1818
+ 1495 1758
refl 1820
law 1821
subst 1819 1495 1541 1623 1822
subst 1539 1759 1711 1817 1823
subst 1539 1711 1544 1756 1824
subst 1539 1544 1545 1708 1825
subst 1533 107 17 1538 1826
subst 1518 1519 121 1528 1827
mp 1512 1513 1828
intro 1829
mp 1507 284 1830
intro 1831
gen 1832
mp 110 284 1833
intro 1834
dne 1835
mp 1500 284 1836
intro 1837
gen 1838
mp 125 284 1839
intro 1840
dne 1841
intro 1842
intro 1843
gen 1844
gen 1845
gen 1846
gen 1847
mp 139 1494 1848
intro 1849
= 122 17
imp 1851 83
all 1852
imp 1853 83
+ 121 8
= 1855 17
spec 480 8 284
+ 316 18
= 1858 1
= 1858 13
= 1 121
+ 316 17
= 1 1862
refl 1054
law 1864
subst 1863 1054 106 284 1865
refl 106
law 1867
subst 1861 106 1054 1866 1868
+ 1 1552
+ 1054 1
+ 1862 5
= 1 1872
= 1872 1
+ 1552 1
+ 17 316
+ 1876 5
= 1877 1
+ 5 1057
spec 1357 1 1358
spec 32 121 1880
+ 5 122
+ 17 1519
= 1883 25
+ 1 316
= 478 1885
spec 15 121 284
spec 1886 1 1887
refl 1882
law 1889
subst 1884 122 1057 1888 1890
+ 1876 1
+ 17 478
= 1892 1893
+ 1029 1
= 1895 1354
all 1896
spec 23 5 284
spec 1897 121 1898
spec 1894 1 1899
subst 1878 1882 1879 1891 1900
subst 1878 1879 1870 1881 1901
= 1872 13
spec 1886 5 1887
refl 1871
law 1905
subst 1903 1054 1552 1904 1906
subst 1874 1875 1870 1902 1907
subst 1873 1871 1870 1908 1906
+ 121 13
+ 5 17
+ 316 1911
= 1912 1
+ 1 1054
+ 5 1862
= 1915 8
refl 1914
law 1917
subst 1916 1054 1552 1904 1918
+ 1501 8
+ 5 1698
= 1920 1921
all 1922
spec 34 121 284
spec 1923 1 1924
spec 1069 5 1925
subst 1913 1914 1870 1919 1926
= 1858 478
refl 1855
law 1929
subst 1928 8 13 1316 1930
subst 1859 1910 1870 1927 1931
subst 1859 1870 1871 1909 1932
subst 1860 1054 106 1869 1933
subst 1859 107 17 1538 1934
mp 1856 1857 1935
intro 1936
mp 482 284 1937
intro 1938
gen 1939
mp 110 284 1940
intro 1941
dne 1942
mp 1854 284 1943
intro 1944
gen 1945
mp 110 284 1946
intro 1947
dne 1948
intro 1949
intro 1950
gen 1951
gen 1952
gen 1953
mp 120 1850 1954
intro 1955
= 803 1
spec 100 0 284
= 1136 1
subst 1959 5 1 284 1302
mp 1957 1958 1960
intro 1961
intro 1962
gen 1963
gen 1964
mp 105 1956 1965
intro 1966
= 795 157
spec 94 51 284
= 1 6
subst 1970 157 191 817 1271
subst 800 191 157 1971 797
mp 1968 1969 1972
intro 1973
gen 1974
mp 97 1967 1975
intro 1976
spec 89 1 284
spec 3 1 284
mp 3 1978 1979
intro 1980
gen 1981
mp 92 1977 1982
intro 1983
= 801 1
spec 84 0 284
mp 1985 1986 807
intro 1987
gen 1988
mp 87 1984 1989
intro 1990
+ 106 17
* 1992 5
= 1993 1
* 1 18
* 5 1992
= 1996 1
+ 1658 64
+ 1508 1558
= 1999 1
+ 70 64
+ 129 1558
+ 129 1
= 2002 2003
spec 66 1 284
spec 65 5 2005
refl 2001
law 2007
subst 2004 64 59 2006 2008
+ 1 1558
= 1999 2010
spec 65 17 2005
refl 1998
law 2013
subst 2011 1658 70 2012 2014
subst 2000 2001 77 2009 2015
* 5 107
+ 1508 59
= 2017 2018
spec 73 17 741
spec 2019 5 2020
subst 1997 1998 77 2016 2021
* 1992 1
* 1 1992
= 2023 2024
spec 66 18 284
spec 2025 1 2026
subst 1994 1995 77 2022 2027
gen 2028
gen 2029
gen 2030
mp 81 1991 2031
intro 2032
* 17 1282
* 17 157
+ 69 2035
= 2034 2036
imp 72 2037
all 2038
* 5 801
* 5 0
+ 59 2041
= 2040 2042
ind 72
* 17 803
= 2045 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2049 2050
* 17 0
= 1 2052
mul0 5
law 2054
refl 2041
law 2056
subst 2053 2041 0 2055 2057
refl 2048
law 2059
subst 2051 0 2041 2058 2060
= 1 2049
add0 59
law 2063
subst 2062 2048 59 2064 2060
subst 2047 2048 2042 2061 2065
= 2045 70
refl 2040
law 2068
subst 2067 801 1 807 2069
subst 2046 59 2042 2066 2070
mp 2043 2044 2071
* 106 1296
= 2073 1
* 17 9
s 18
* 106 2076
= 2077 1
+ 68 17
* 106 18
+ 2080 106
= 2081 1
+ 71 17
* 106 17
+ 2084 129
+ 2085 106
= 2086 1
+ 70 17
+ 69 2088
+ 129 106
+ 2084 2090
+ 2084 1
= 2091 2092
* 106 6
= 1 2094
mulS 17 1
law 2096
refl 2035
law 2098
subst 2095 2035 2088 2097 2099
refl 2089
law 2101
subst 2093 2088 2035 2100 2102
+ 2085 1
+ 2084 2003
= 2104 2105
* 121 106
+ 2107 5
+ 2108 1
+ 2107 8
= 2109 2110
all 2111
spec 23 69 284
spec 2112 70 2113
spec 2106 17 2114
subst 2087 2089 2036 2103 2115
= 2081 1044
refl 2079
law 2118
subst 2117 68 71 284 2119
subst 2082 2083 2036 2116 2120
mulS 17 8
law 2122
subst 2078 2079 2036 2121 2123
= 2073 1666
addS 5 1
law 2126
refl 2034
law 2128
subst 2125 1282 9 2127 2129
subst 2074 2075 2036 2124 2130
intro 2131
gen 2132
mp 2039 2072 2133
gen 2134
gen 2135
mp 75 2033 2136
intro 2137
* 5 157
* 157 5
= 2139 2140
imp 65 2141
all 2142
* 1 0
= 2144 48
ind 65
= 2041 1
* 0 5
= 1 2148
spec 49 1 284
refl 48
law 2151
subst 2149 48 0 2150 2152
mul0 1
law 2154
subst 2147 0 48 2153 2155
mp 2145 2146 2156
* 17 6
= 2158 1
+ 59 5
+ 69 17
= 2161 1
+ 64 5
* 6 17
= 1 2164
spec 62 1 284
spec 61 5 2166
refl 2140
law 2168
subst 2165 2140 2163 2167 2169
= 2161 42
refl 2160
law 2172
subst 2171 59 64 284 2173
subst 2162 2163 2140 2170 2174
mulS 5 1
law 2176
subst 2159 2160 2140 2175 2177
intro 2178
gen 2179
mp 2143 2157 2180
gen 2181
mp 67 2138 2182
intro 2183
* 6 157
+ 2139 157
= 2185 2186
imp 61 2187
all 2188
* 157 0
+ 2144 0
= 2190 2191
ind 61
* 6 0
= 2194 1
= 0 1
+ 2041 0
= 1 2197
add0 2144
law 2199
refl 2191
law 2201
subst 2198 2191 2144 2200 2202
= 1 2041
refl 2144
law 2205
subst 2204 2144 0 2155 2206
subst 2196 2144 2191 2203 2207
mul0 157
law 2209
subst 2195 0 2191 2208 2210
mp 2192 2193 2211
* 140 6
= 2213 1
+ 58 6
* 140 5
+ 2216 140
= 2217 1
+ 60 6
+ 69 5
+ 2220 140
= 2221 1
+ 60 5
s 2223
+ 2220 17
s 2225
= 2226 1
+ 2160 1
s 2228
+ 2161 5
s 2230
= 2231 1
+ 2160 157
+ 2161 6
= 2234 1284
= 1 2158
refl 2139
law 2237
subst 2236 2139 2160 2177 2238
refl 2233
law 2240
subst 2235 2160 2139 2239 2241
= 1 2234
addS 2160 1
law 2244
subst 2243 2233 2229 2245 2241
subst 2232 2233 2186 2242 2246
= 2226 157
+ 2220 1
+ 2050 5
= 2249 2250
+ 2084 5
+ 2252 1
+ 2092 5
= 2253 2254
all 2255
spec 29 59 284
spec 2256 1 2257
spec 2251 5 2258
refl 2224
law 2260
subst 2248 2223 2228 2259 2261
subst 2227 2229 2186 2247 2262
addS 60 5
law 2264
subst 2222 2224 2186 2263 2265
= 2217 1288
refl 2215
law 2268
subst 2267 58 60 284 2269
subst 2218 2219 2186 2266 2270
mulS 6 1
law 2272
subst 2214 2215 2186 2271 2273
intro 2274
gen 2275
mp 2189 2212 2276
gen 2277
mp 63 2184 2278
intro 2279
* 51 157
= 2281 157
imp 56 2282
all 2283
* 51 0
= 2285 0
ind 56
mul0 51
law 2288
mp 2286 2287 2289
* 51 6
= 2291 1
+ 55 51
+ 752 51
= 2294 1
+ 55 0
s 2296
+ 752 0
s 2298
= 2299 1
s 55
s 752
= 2302 157
refl 2301
law 2304
subst 2303 55 1 284 2305
= 2299 157
add0 55
law 2308
refl 2297
law 2310
subst 2307 2296 55 2309 2311
subst 2300 2301 157 2306 2312
addS 55 0
law 2314
subst 2295 2297 157 2313 2315
mulS 51 1
law 2317
subst 2292 2293 157 2316 2318
intro 2319
gen 2320
mp 2284 2290 2321
mp 57 2280 2322
intro 2323
= 730 1
+ 2144 1
+ 2041 5
= 2327 1
= 2327 13
refl 2326
law 2330
subst 2329 2144 0 2155 2331
subst 2328 2 1 1979 2332
mulS 1 0
law 2334
subst 2325 2326 1 2333 2335
gen 2336
mp 54 2324 2337
intro 2338
* 0 157
= 2340 0
imp 49 2341
all 2342
= 185 0
ind 49
mp 2344 2345 956
* 0 6
= 2347 1
+ 48 0
+ 2148 0
= 2350 1
add0 48
law 2352
subst 2351 48 0 284 2353
mulS 0 1
law 2355
subst 2348 2349 0 2354 2356
intro 2357
gen 2358
mp 2343 2346 2359
mp 50 2339 2360
intro 2361
= 107 25
= 106 17
imp 2363 2364
= 122 8
= 121 5
imp 2366 2367
all 2368
spec 40 17 284
spec 2369 5 2370
spec 2365 1 2371
= 1029 1
= 1400 1
spec 14 5 796
subst 2374 13 8 2375 284
subst 2373 42 8 2376 1443
mp 36 2372 2377
intro 2378
gen 2379
gen 2380
gen 2381
mp 47 2362 2382
intro 2383
+ 17 157
= 2385 1282
imp 2386 37
imp 38 2387
all 2388
= 803 801
imp 2390 98
ind 38
subst 1959 801 1 807 284
subst 931 803 1 2393 1305
intro 2394
mp 2391 2392 2395
= 1395 9
inj 25 8
law 2398
+ 106 6
= 2400 1
subst 2401 1282 9 2127 284
= 1 2400
addS 17 1
law 2404
refl 2385
law 2406
subst 2403 2385 1395 2405 2407
subst 1398 2385 9 2402 2408
mp 2397 2399 2409
mp 36 284 2410
intro 2411
intro 2412
gen 2413
mp 2389 2396 2414
gen 2415
gen 2416
mp 41 2384 2417
intro 2418
+ 106 18
= 2420 1
+ 1992 5
= 2422 1
+ 1911 1
+ 17 106
+ 2425 1
+ 17 107
= 2426 2427
spec 1897 17 1898
spec 2428 1 2429
= 2422 13
spec 1411 5 1412
refl 19
law 2433
subst 2431 18 1911 2432 2434
subst 2423 2424 31 2430 2435
= 1 2422
+ 1992 1
+ 106 25
= 2438 2439
= 1871 1855
all 2441
spec 23 17 284
spec 2442 5 2443
spec 2440 1 2444
subst 2437 19 20 2445 2434
subst 2421 19 31 2436 2446
gen 2447
gen 2448
gen 2449
mp 35 2419 2450
intro 2451
+ 17 13
+ 1029 17
= 1 2454
spec 2442 1 2443
spec 1896 5 2456
refl 26
law 2458
subst 2455 26 2453 2457 2459
= 2420 107
refl 20
law 2462
subst 2461 8 13 1316 2463
subst 2421 2453 26 2460 2464
subst 2423 20 26 2465 2445
gen 2466
gen 2467
gen 2468
mp 30 2452 2469
intro 2470
+ 18 157
+ 17 1282
= 2472 2473
imp 21 2474
all 2475
+ 8 0
+ 5 801
= 2477 2478
ind 21
+ 18 0
= 2481 1
= 18 25
= 1 803
refl 801
law 2485
subst 2484 801 1 807 2486
refl 8
law 2488
subst 2483 1 801 2487 2489
add0 8
law 2491
subst 2482 8 2478 2490 2492
mp 2479 2480 2493
+ 1992 6
= 2495 1
s 19
s 2422
= 2498 1
s 20
s 2420
= 2501 1
+ 17 9
+ 106 2076
= 2504 107
= 1 1296
subst 2506 1282 9 2127 1364
refl 2503
law 2508
subst 2505 9 1282 2507 2509
= 1 2504
addS 17 8
law 2512
subst 2511 2503 2500 2513 2509
subst 2502 2503 2473 2510 2514
= 2498 157
refl 2497
law 2517
subst 2516 19 20 284 2518
subst 2499 2500 2473 2515 2519
addS 18 1
law 2521
subst 2496 2497 2473 2520 2522
intro 2523
gen 2524
mp 2476 2494 2525
gen 2526
gen 2527
mp 24 2471 2528
intro 2529
+ 157 5
= 1282 2531
imp 14 2532
all 2533
= 801 2
ind 14
+ 0 5
= 1 2537
refl 2
law 2539
subst 2538 2 1 1979 2540
subst 1957 1 2 2541 807
mp 2535 2536 2542
= 2076 1
s 13
+ 6 17
= 1 2546
spec 11 1 284
spec 10 5 2548
refl 2531
law 2550
subst 2547 2531 2545 2549 2551
= 2076 157
refl 9
law 2554
subst 2553 8 13 284 2555
subst 2544 2545 2531 2552 2556
subst 1297 9 2531 2557 2127
intro 2558
gen 2559
mp 2534 2543 2560
gen 2561
mp 16 2530 2562
intro 2563
+ 6 157
s 1282
= 2565 2566
imp 10 2567
all 2568
+ 157 0
= 2570 802
ind 10
+ 6 0
= 2573 1
subst 1246 1 801 2487 1271
add0 157
law 2576
subst 2574 157 802 2575 2577
mp 2571 2572 2578
+ 140 6
= 2580 1
s 7
s 1298
= 2583 1
s 9
s 2076
= 2586 157
refl 2585
law 2588
subst 2587 9 1282 2507 2589
= 2583 157
refl 2582
law 2592
subst 2591 7 9 284 2593
subst 2584 2585 2566 2590 2594
addS 6 1
law 2596
subst 2581 2582 2566 2595 2597
intro 2598
gen 2599
mp 2569 2579 2600
gen 2601
mp 12 2564 2602
intro 2603
+ 0 157
= 2605 157
imp 3 2606
all 2607
= 951 0
ind 3
mp 2609 2610 953
+ 0 6
= 2612 1
s 2
s 2537
= 2615 157
refl 2614
law 2617
subst 2616 2 1 284 2618
addS 0 1
law 2620
subst 2613 2614 157 2619 2621
intro 2622
gen 2623
mp 2608 2611 2624
mp 4 2604 2625"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) :=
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
