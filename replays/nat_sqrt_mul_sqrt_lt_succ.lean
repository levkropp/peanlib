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
v n1
* 21 21
+ 22 2
= 23 4
imp 24 6
all 25
imp 26 6
s 21
* 28 28
= 11 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 27 34
imp 35 6
* 0 21
s 37
+ 38 2
z
s 40
+ 4 41
= 39 42
imp 43 6
all 44
imp 45 6
imp 36 46
imp 20 47
all 48
all 49
all 50"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 2 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 5 1
= 25 5
imp 82 76
all 83
imp 84 76
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 76
all 92
imp 93 76
= 90 5
imp 95 76
all 96
imp 97 76
imp 85 98
imp 94 99
all 100
all 101
all 102
v n4
+ 104 1
= 105 89
imp 106 76
all 107
imp 108 76
* 104 17
+ 110 1
* 89 5
= 111 112
imp 113 76
all 114
imp 115 76
imp 85 116
imp 109 117
all 118
all 119
all 120
all 121
s 17
+ 123 1
= 124 6
imp 125 76
all 126
imp 127 76
imp 85 128
all 129
all 130
= 7 5
imp 132 76
all 133
imp 134 76
imp 135 76
all 136
= 1 0
imp 138 76
s 1
= 5 140
imp 141 76
all 142
imp 143 76
imp 139 144
all 145
imp 85 76
= 8 17
imp 148 76
all 149
imp 150 76
imp 147 151
all 152
all 153
imp 81 76
= 124 5
imp 156 76
all 157
imp 158 76
imp 155 159
imp 85 160
all 161
all 162
imp 151 81
imp 85 164
all 165
all 166
= 7 17
imp 168 76
all 169
imp 170 76
imp 147 171
all 172
all 173
imp 159 76
imp 175 151
all 176
all 177
* 17 17
+ 179 1
= 180 89
imp 181 76
all 182
imp 183 76
* 5 5
+ 185 1
= 186 89
imp 187 76
all 188
imp 189 76
s 89
+ 191 1
* 6 6
= 192 193
imp 194 76
all 195
imp 196 76
imp 197 76
imp 190 198
imp 199 76
imp 200 85
imp 184 201
all 202
all 203
all 204
* 123 123
= 192 206
imp 207 76
all 208
imp 209 76
imp 210 76
imp 184 211
imp 212 76
imp 200 81
imp 213 214
all 215
all 216
all 217
s 112
+ 219 1
s 0
+ 104 221
= 220 222
imp 223 76
all 224
imp 225 76
* 89 89
+ 227 1
= 228 104
imp 229 76
all 230
imp 231 76
s 104
+ 233 1
* 191 191
= 234 235
imp 236 76
all 237
imp 238 76
imp 239 76
imp 232 240
imp 241 76
= 186 104
imp 243 76
all 244
imp 245 76
= 234 193
imp 247 76
all 248
imp 249 76
imp 250 76
imp 246 251
imp 252 76
= 17 1
imp 253 254
imp 242 255
v n5
= 180 257
imp 258 76
all 259
imp 260 76
s 257
+ 262 1
= 263 206
imp 264 76
all 265
imp 266 76
imp 267 76
imp 261 268
imp 269 76
= 186 257
imp 271 76
all 272
imp 273 76
= 263 193
imp 275 76
all 276
imp 277 76
imp 278 76
imp 274 279
imp 280 76
imp 281 81
imp 270 282
all 283
hyp
spec 217 17 285
spec 284 5 286
spec 256 1 287
mp 213 288 285
mp 200 289 285
s 179
+ 291 1
+ 89 221
= 292 293
imp 294 76
all 295
imp 296 76
= 292 291
imp 298 76
all 299
imp 300 76
s 227
+ 302 1
= 303 302
imp 304 76
all 305
imp 306 76
= 303 5
imp 308 76
all 309
imp 310 76
imp 311 311
imp 307 312
+ 17 221
* 104 104
s 315
+ 316 1
= 317 17
imp 318 76
all 319
imp 320 76
= 317 5
imp 322 76
all 323
imp 324 76
imp 85 325
imp 321 326
all 327
s 185
spec 102 329 285
spec 328 329 330
spec 313 314 331
= 329 329
= 291 1
imp 334 311
spec 87 329 285
spec 335 329 336
refl 329
law 338
mp 333 337 339
mp 301 332 340
= 192 293
imp 342 76
all 343
imp 344 76
= 292 191
imp 346 76
all 347
imp 348 76
= 303 233
imp 350 76
all 351
imp 352 76
= 234 5
imp 354 76
all 355
imp 356 76
imp 357 311
imp 353 358
spec 328 123 330
spec 359 314 360
= 228 5
imp 362 76
all 363
imp 364 76
= 303 6
imp 366 76
all 367
imp 368 76
imp 365 369
spec 130 185 285
spec 370 17 371
mp 184 285 285
intro 373
intro 374
mp 212 285 375
intro 376
dne 377
mp 184 372 378
mp 349 361 379
= 123 314
= 191 1
imp 382 357
spec 87 123 285
spec 383 314 384
+ 221 17
= 1 293
+ 1 89
= 90 388
spec 15 17 285
spec 389 221 390
refl 314
law 392
subst 387 314 386 391 393
= 293 1
+ 17 0
s 396
+ 89 0
s 398
= 399 140
add0 17
law 401
refl 397
law 403
subst 400 396 17 402 404
addS 17 0
law 406
subst 395 397 123 405 407
subst 387 314 123 408 393
subst 382 314 386 391 409
subst 382 386 314 394 410
mp 381 385 411
mp 345 380 412
mp 297 341 413
subst 226 5 1 290 414
intro 415
intro 416
gen 417
gen 418
gen 419
intro 420
= 8 89
imp 422 76
all 423
imp 424 76
imp 425 254
imp 98 426
spec 166 5 285
spec 427 1 428
imp 253 98
imp 232 430
imp 281 85
imp 261 432
all 433
spec 204 17 285
spec 434 5 435
spec 431 1 436
mp 184 437 378
mp 200 438 285
mp 85 429 439
= 180 104
imp 441 76
all 442
imp 443 76
imp 253 85
imp 444 445
spec 434 1 435
spec 446 5 447
mp 190 285 285
intro 449
intro 450
mp 199 285 451
intro 452
dne 453
mp 190 448 454
mp 213 455 285
mp 151 440 456
intro 457
intro 458
gen 459
gen 460
gen 461
mp 218 421 462
intro 463
imp 171 76
spec 177 1 285
spec 176 5 466
= 192 89
imp 468 76
all 469
imp 470 76
spec 136 17 285
+ 193 1
= 473 89
imp 474 76
all 475
imp 476 76
= 234 206
imp 478 76
all 479
imp 480 76
+ 206 1
= 482 5
imp 483 76
all 484
imp 485 76
imp 486 357
imp 481 487
= 263 17
imp 489 76
all 490
imp 491 76
= 263 5
imp 493 76
all 494
imp 495 76
imp 85 496
imp 492 497
all 498
* 140 140
spec 102 123 285
spec 499 500 501
spec 488 17 502
mp 197 285 285
intro 504
intro 505
mp 199 285 506
intro 507
dne 508
mp 197 503 509
= 473 179
imp 511 76
all 512
imp 513 76
= 482 227
imp 515 76
all 516
imp 517 76
imp 365 486
imp 518 519
+ 235 1
= 521 17
imp 522 76
all 523
imp 524 76
= 521 5
imp 526 76
all 527
imp 528 76
imp 85 529
imp 525 530
all 531
spec 102 500 285
spec 532 185 533
spec 520 17 534
= 124 89
imp 536 76
all 537
imp 538 76
= 482 112
imp 540 76
all 541
imp 542 76
imp 159 543
imp 539 544
= 192 104
imp 546 76
all 547
imp 548 76
* 191 17
+ 550 1
* 104 5
= 551 552
imp 553 76
all 554
imp 555 76
imp 85 556
imp 549 557
all 558
= 234 89
imp 560 76
all 561
imp 562 76
* 233 17
+ 564 1
= 565 112
imp 566 76
all 567
imp 568 76
imp 85 569
imp 563 570
all 571
all 572
spec 121 140 285
spec 573 5 574
spec 559 140 575
spec 545 5 576
mp 171 577 285
mp 171 578 285
mp 514 535 579
mp 184 580 285
mp 477 510 581
mp 471 472 582
intro 583
mp 465 467 584
intro 585
intro 586
gen 587
gen 588
gen 589
mp 205 464 590
intro 591
imp 151 76
spec 173 1 285
spec 172 5 594
mp 593 595 285
mp 159 285 596
intro 597
dne 598
intro 599
gen 600
gen 601
mp 178 592 602
intro 603
= 1 5
imp 605 76
spec 162 1 285
spec 161 5 607
imp 98 76
imp 609 425
spec 153 5 285
spec 610 1 611
mp 147 612 285
mp 151 608 613
imp 254 98
spec 87 5 285
spec 615 1 616
refl 1
law 618
subst 605 1 5 285 619
mp 81 617 620
mp 85 285 621
intro 622
mp 606 614 623
intro 624
gen 625
gen 626
mp 174 604 627
intro 628
= 124 17
imp 630 76
all 631
imp 632 76
spec 136 5 285
= 192 17
imp 635 76
all 636
imp 637 76
= 192 5
imp 639 76
all 640
imp 641 76
imp 85 642
imp 638 643
= 234 17
imp 645 76
all 646
imp 647 76
imp 85 357
imp 648 649
all 650
spec 102 6 285
spec 651 1 652
spec 644 5 653
imp 254 76
imp 655 642
imp 98 656
spec 162 5 285
spec 657 1 658
mp 85 659 285
mp 155 660 285
mp 159 654 661
mp 151 662 285
mp 633 634 663
intro 664
dne 665
intro 666
intro 667
gen 668
gen 669
mp 167 629 670
intro 671
spec 145 1 285
mp 139 673 285
spec 561 1 285
+ 233 5
= 676 1
+ 89 5
= 1 89
+ 104 17
= 1 680
refl 678
law 682
subst 681 678 17 285 683
refl 17
law 685
subst 679 17 678 684 686
= 676 105
= 1 17
refl 5
law 690
subst 689 5 140 285 691
+ 221 388
+ 89 140
+ 104 6
= 1 695
= 695 1
+ 221 1
+ 89 698
+ 221 5
+ 104 700
= 701 1
+ 221 90
+ 104 5
+ 221 704
= 705 698
+ 1 104
= 105 707
spec 15 89 285
spec 708 1 709
refl 703
law 711
subst 706 90 388 710 712
+ 104 698
+ 221 105
= 714 715
+ 257 8
+ 257 1
+ 5 718
= 717 719
all 720
spec 34 89 285
spec 721 221 722
spec 716 1 723
subst 702 703 693 713 724
= 695 105
= 6 1
+ 1 221
spec 15 1 285
spec 14 221 729
+ 5 221
= 1 731
= 731 1
+ 1 0
s 734
+ 5 0
s 736
= 737 140
add0 1
law 739
refl 735
law 741
subst 738 734 1 740 742
addS 1 0
law 744
subst 733 735 140 743 745
refl 728
law 747
subst 732 728 140 746 748
subst 727 728 698 730 749
refl 694
law 751
subst 726 140 698 750 752
subst 697 699 693 725 753
subst 696 694 693 754 752
+ 221 89
+ 756 1
+ 221 104
+ 758 5
= 759 1
+ 758 1
= 761 715
+ 700 1
+ 221 8
= 763 764
all 765
spec 23 221 285
spec 766 89 767
spec 762 1 768
subst 760 703 693 713 769
= 676 13
= 233 1
spec 708 221 709
= 1 222
= 222 1
+ 104 0
s 776
= 777 140
add0 89
law 779
refl 399
law 781
subst 778 398 89 780 782
addS 89 0
law 784
subst 775 399 191 783 785
refl 293
law 787
subst 774 293 191 786 788
subst 772 293 756 773 789
refl 192
law 791
subst 771 191 756 790 792
subst 677 757 693 770 793
subst 677 693 694 755 794
subst 688 140 5 692 795
subst 677 678 17 687 796
mp 635 675 797
intro 798
mp 563 285 799
intro 800
gen 801
mp 143 674 802
intro 803
dne 804
mp 638 285 805
intro 806
= 89 1
= 89 90
subst 605 1 0 285 619
= 1 398
refl 396
law 812
subst 811 396 17 402 813
subst 809 0 1 810 814
subst 808 25 5 285 815
mp 37 285 816
intro 817
dne 818
mp 638 285 819
intro 820
mp 139 807 821
intro 822
dne 823
mp 638 285 824
intro 825
gen 826
mp 84 285 827
intro 828
dne 829
intro 830
intro 831
gen 832
gen 833
mp 163 672 834
intro 835
= 8 123
imp 837 76
all 838
imp 839 76
imp 175 840
all 841
imp 153 842
all 843
imp 79 76
= 8 0
imp 846 76
all 847
imp 848 76
imp 845 849
all 850
ind 153
spec 79 1 285
mp 79 285 853
intro 854
dne 855
intro 856
gen 857
mp 851 852 858
= 25 191
imp 860 76
all 861
imp 862 76
= 8 233
imp 864 76
all 865
imp 866 76
spec 130 1 285
spec 129 17 868
= 105 5
imp 870 76
all 871
imp 872 76
imp 873 76
= 8 104
imp 875 76
all 876
imp 877 76
imp 874 878
spec 879 1 285
= 234 6
imp 881 76
all 882
imp 883 76
imp 873 884
spec 130 17 285
spec 885 1 886
mp 98 887 285
subst 357 140 5 692 888
mp 638 285 889
intro 890
mp 609 880 891
mp 425 869 892
subst 867 140 5 692 893
mp 863 285 894
intro 895
gen 896
mp 143 674 897
intro 898
dne 899
mp 840 285 900
intro 901
= 8 191
imp 903 76
all 904
imp 905 76
spec 79 6 285
subst 906 0 1 810 907
mp 840 285 908
intro 909
mp 139 902 910
intro 911
dne 912
intro 913
gen 914
intro 915
gen 916
mp 844 859 917
mp 154 836 918
intro 919
= 140 0
imp 921 76
= 6 140
imp 923 76
all 924
imp 925 76
imp 922 926
imp 145 927
all 928
= 0 0
imp 930 76
= 0 140
imp 932 76
all 933
imp 934 76
imp 931 935
ind 145
refl 0
law 938
mp 930 285 939
intro 940
dne 941
intro 942
mp 936 937 943
= 140 140
spec 924 1 285
refl 140
law 947
mp 945 946 948
intro 949
intro 950
intro 951
gen 952
mp 929 944 953
mp 146 920 954
intro 955
nz 1
law 957
+ 5 140
= 959 736
+ 1 6
= 961 734
= 6 0
imp 962 963
+ 1 123
= 965 13
= 123 5
imp 966 967
all 968
spec 46 140 285
spec 969 0 970
spec 964 5 971
+ 17 6
= 973 1
+ 123 5
= 975 1
= 1 396
add0 5
law 978
refl 736
law 980
subst 977 736 5 979 981
subst 976 5 736 982 285
+ 221 13
= 1 975
+ 386 5
= 986 1
+ 221 18
= 988 698
= 25 42
spec 15 5 285
spec 990 1 991
refl 764
law 993
subst 989 8 13 992 994
+ 386 1
+ 221 25
= 996 997
spec 766 5 767
spec 998 1 999
subst 987 764 984 995 1000
= 975 13
= 123 1
spec 990 221 991
= 1 314
= 314 1
= 397 140
refl 737
law 1008
subst 1007 736 5 979 1009
addS 5 0
law 1011
subst 1006 737 6 1010 1012
refl 731
law 1014
subst 1005 731 6 1013 1015
subst 1003 731 700 1004 1016
refl 7
law 1018
subst 1002 6 700 1017 1019
subst 976 763 984 1001 1020
subst 985 7 984 1021 1019
+ 5 698
+ 17 700
= 1024 1
+ 17 698
= 1026 997
+ 89 8
+ 5 90
= 1028 1029
all 1030
spec 34 5 285
spec 1031 221 1032
spec 1027 1 1033
subst 1025 764 984 995 1034
= 973 25
refl 959
law 1037
subst 1036 140 698 750 1038
subst 974 1023 984 1035 1039
subst 974 984 7 1022 1040
subst 974 7 736 983 1041
mp 960 972 1042
mp 921 958 1043
mp 76 285 1044
intro 1045
gen 1046
mp 134 285 1047
intro 1048
dne 1049
intro 1050
gen 1051
mp 137 956 1052
intro 1053
= 192 123
imp 1055 76
all 1056
imp 1057 76
spec 1056 1 285
+ 191 5
= 1060 140
= 1 678
refl 25
law 1063
subst 1062 25 5 285 1064
subst 689 5 25 1065 691
= 1060 1
+ 221 42
s 25
s 678
= 1 1070
= 1070 1
+ 42 221
+ 5 89
+ 1074 221
= 1075 1
+ 1 386
= 1023 764
spec 34 1 285
spec 33 221 1079
spec 1078 17 1080
+ 1 314
+ 5 293
= 1083 8
refl 1082
law 1085
subst 1084 314 386 391 1086
+ 1074 1
= 1088 1029
spec 23 1 285
spec 22 17 1090
spec 1089 221 1091
subst 1076 1082 1077 1087 1092
subst 1076 1077 1068 1081 1093
s 42
= 1 1075
+ 42 0
s 1097
+ 1074 0
s 1099
= 1100 140
add0 42
law 1102
refl 1098
law 1104
subst 1101 1097 42 1103 1105
addS 42 0
law 1107
subst 1076 1098 1095 1106 1108
refl 1073
law 1110
subst 1096 1073 1095 1109 1111
= 1070 140
spec 389 1 390
refl 1069
law 1115
subst 1113 25 42 1114 1116
subst 1072 1095 1073 1112 1117
subst 1072 1073 1068 1094 1118
subst 1071 1069 1068 1119 1116
+ 756 5
= 1121 1
+ 221 678
= 1123 698
refl 997
law 1125
subst 1124 25 42 1114 1126
= 757 703
spec 766 17 767
spec 1128 1 1129
subst 1122 997 1068 1127 1130
= 1060 13
refl 124
law 1133
subst 1132 123 386 410 1134
subst 1067 996 1068 1131 1135
subst 1067 1068 1069 1120 1136
subst 1061 25 5 1066 1137
mp 125 1059 1138
intro 1139
mp 1058 285 1140
intro 1141
gen 1142
mp 84 285 1143
intro 1144
dne 1145
intro 1146
gen 1147
gen 1148
mp 131 1054 1149
intro 1150
* 257 89
+ 1152 1
= 1153 110
imp 1154 76
all 1155
imp 1156 76
v n6
* 1158 104
+ 1159 1
= 1160 1152
imp 1161 76
all 1162
imp 1163 76
* 5 89
* 104 1
+ 1165 1166
+ 1152 1167
= 1168 110
spec 1162 1167 285
* 17 104
+ 1171 57
+ 1159 1172
* 1 89
= 1173 1174
+ 257 5
= 1 257
+ 1158 17
= 1 1178
refl 1176
law 1180
subst 1179 1176 104 285 1181
refl 104
law 1183
subst 1177 104 1176 1182 1184
* 1178 5
+ 1171 1186
+ 1159 1187
* 1178 1
= 1188 1189
= 1 704
refl 90
law 1192
subst 1191 90 17 285 1193
subst 679 17 90 1194 686
= 1188 1
* 1 257
* 89 257
+ 1165 1198
+ 1197 1199
+ 57 1200
* 1176 90
* 1178 704
= 1 1203
= 1203 1
+ 5 257
* 1206 388
+ 17 1158
+ 5 104
* 1208 1209
= 1210 1
+ 57 1165
+ 1197 1198
+ 1212 1213
* 5 17
+ 1215 1171
* 5 1158
* 104 1158
+ 1217 1218
+ 1216 1219
= 1220 1
+ 1165 1213
+ 57 1222
+ 1171 1219
+ 1215 1224
+ 1215 1
= 1225 1226
+ 1217 1
+ 1171 1228
+ 1171 1
+ 1217 1230
= 1229 1231
+ 1198 8
+ 1198 1
+ 5 1234
= 1233 1235
all 1236
spec 34 1165 285
spec 1237 1197 1238
spec 1232 1198 1239
refl 1223
law 1241
subst 1227 1222 1200 1240 1242
+ 1216 1
+ 1215 1230
= 1244 1245
* 17 89
+ 1247 5
+ 1248 1
+ 1247 8
= 1249 1250
all 1251
spec 23 57 285
spec 1252 1165 1253
spec 1246 1213 1254
subst 1221 1223 1201 1243 1255
* 5 388
* 257 388
+ 1257 1258
* 17 1209
* 1158 1209
+ 1260 1261
= 1262 1
+ 1212 1258
+ 1216 1261
= 1265 1244
= 1261 1
* 257 1
+ 1268 1152
* 1158 5
+ 1270 1159
= 1271 1
+ 1197 1152
+ 1217 1159
= 1274 1228
* 1158 1
* 1 1158
= 1276 1277
spec 59 257 285
spec 1278 89 1279
refl 1273
law 1281
subst 1275 1152 1198 1280 1282
+ 1 1159
= 1271 1284
spec 1278 1 1279
refl 1269
law 1287
subst 1285 1268 1197 1286 1288
subst 1272 1273 1213 1283 1289
* 1158 8
+ 1270 1276
= 1291 1292
v n7
* 1294 8
* 1294 5
* 1294 1
+ 1296 1297
= 1295 1298
all 1299
spec 67 257 285
spec 1300 1 1301
spec 1293 89 1302
subst 1267 1269 1213 1290 1303
refl 1264
law 1305
subst 1266 1258 1213 1304 1306
+ 1 1261
= 1262 1308
= 1260 1
+ 52 1165
+ 62 1171
+ 1 1171
= 1312 1313
* 1 17
= 63 1315
spec 59 5 285
spec 1316 1 1317
refl 1311
law 1319
subst 1314 52 57 1318 1320
* 89 8
* 89 1
+ 112 1323
= 1322 1324
all 1325
spec 67 5 285
spec 1326 1 1327
spec 65 89 1328
subst 1310 1311 1212 1321 1329
refl 1259
law 1331
subst 1309 1257 1212 1330 1332
subst 1263 1264 1214 1307 1333
* 1208 1
+ 63 1276
= 1335 1336
* 678 1
+ 1323 52
= 1338 1339
all 1340
spec 73 5 285
spec 1341 257 1342
spec 1337 388 1343
subst 1211 1259 1214 1334 1344
subst 1211 1214 1201 1256 1345
* 1206 90
* 1208 704
= 1348 1335
refl 1347
law 1350
subst 1349 90 388 710 1351
* 1 704
= 1203 1353
+ 1158 1
+ 1 1158
= 1355 1356
spec 15 257 285
spec 1357 5 1358
refl 1202
law 1360
subst 1354 1176 1206 1359 1361
subst 1205 1347 1207 1352 1362
subst 1205 1207 1201 1346 1363
subst 1204 1202 1201 1364 1361
+ 1197 1165
+ 57 1366
+ 1198 1367
+ 1217 1171
+ 1215 1369
+ 1218 1370
= 1371 1
+ 1198 1366
+ 57 1373
+ 1218 1369
+ 1215 1375
= 1376 1226
= 1375 1
+ 1198 1165
+ 1197 1379
+ 1218 1171
+ 1217 1381
= 1382 1228
+ 1218 1
+ 1 1218
= 1384 1385
spec 15 1198 285
spec 1386 1165 1387
refl 1380
law 1389
subst 1383 1379 1199 1388 1390
+ 1218 1228
+ 1217 1384
= 1392 1393
* 257 1294
+ 1395 8
+ 1395 1
+ 5 1397
= 1396 1398
all 1399
spec 34 1198 285
spec 1400 1197 1401
spec 1394 1165 1402
subst 1378 1380 1200 1391 1403
refl 1374
law 1405
subst 1377 1373 1200 1404 1406
+ 1218 1226
+ 1215 1384
= 1408 1409
spec 1400 57 1401
spec 1410 1366 1411
subst 1372 1374 1201 1407 1412
* 1176 1
+ 1165 1414
+ 1198 1415
+ 1218 1187
= 1417 1384
= 1187 1
+ 57 1197
+ 1165 1420
+ 1215 1217
+ 1171 1422
= 1423 1
+ 1165 1197
+ 57 1425
+ 1171 1217
+ 1215 1427
= 1428 1226
= 1230 1313
spec 15 1165 285
spec 1430 1197 1431
refl 1426
law 1433
subst 1429 1425 1366 1432 1434
+ 1171 1226
= 1436 1245
spec 1237 57 1238
spec 1437 1197 1438
subst 1424 1426 1367 1435 1439
= 1187 1230
= 1186 1
* 1206 1
* 1208 5
= 1444 1
+ 52 1268
+ 62 1270
= 1447 1
+ 57 1268
+ 1215 1270
= 1450 1226
refl 1449
law 1452
subst 1451 1268 1197 1286 1453
+ 1 1270
= 1447 1455
refl 1446
law 1457
subst 1456 52 57 1318 1458
subst 1448 1449 1420 1454 1459
spec 1337 1 1343
subst 1445 1446 1420 1460 1461
= 1186 57
refl 1414
law 1464
subst 1463 1176 1206 1359 1465
subst 1442 1443 1420 1462 1466
refl 1415
law 1468
subst 1441 1414 1420 1467 1469
subst 1419 1421 1367 1440 1470
refl 1416
law 1472
subst 1418 1415 1367 1471 1473
+ 1 1187
= 1188 1475
+ 1152 1415
refl 1477
law 1478
subst 1476 1152 1198 1280 1479
subst 1196 1416 1368 1474 1480
subst 1196 1368 1201 1413 1481
subst 1196 1201 1202 1365 1482
subst 1190 90 17 1195 1483
subst 1175 1176 104 1185 1484
mp 1169 1170 1485
intro 1486
mp 1164 285 1487
intro 1488
gen 1489
mp 93 285 1490
intro 1491
dne 1492
mp 1157 285 1493
intro 1494
gen 1495
mp 108 285 1496
intro 1497
dne 1498
intro 1499
intro 1500
gen 1501
gen 1502
gen 1503
gen 1504
mp 122 1151 1505
intro 1506
= 105 17
imp 1508 76
all 1509
imp 1510 76
= 718 89
imp 1512 76
all 1513
imp 1514 76
+ 104 8
= 1516 17
spec 1513 8 285
+ 257 18
= 1519 1
= 1519 13
= 1 104
+ 257 17
= 1 1523
refl 704
law 1525
subst 1524 704 89 285 1526
refl 89
law 1528
subst 1522 89 704 1527 1529
+ 1 1209
+ 704 1
+ 1523 5
= 1 1533
= 1533 1
+ 1209 1
+ 17 257
+ 1537 5
= 1538 1
+ 5 707
spec 1031 1 1032
spec 32 104 1541
+ 5 105
+ 17 1176
= 1544 25
+ 1 257
= 718 1546
spec 15 104 285
spec 1547 1 1548
refl 1543
law 1550
subst 1545 105 707 1549 1551
+ 1537 1
+ 17 718
= 1553 1554
+ 678 1
= 1556 1028
all 1557
spec 23 5 285
spec 1558 104 1559
spec 1555 1 1560
subst 1539 1543 1540 1552 1561
subst 1539 1540 1531 1542 1562
= 1533 13
spec 1547 5 1548
refl 1532
law 1566
subst 1564 704 1209 1565 1567
subst 1535 1536 1531 1563 1568
subst 1534 1532 1531 1569 1567
+ 104 13
+ 5 17
+ 257 1572
= 1573 1
+ 1 704
+ 5 1523
= 1576 8
refl 1575
law 1578
subst 1577 704 1209 1565 1579
+ 1158 8
+ 5 1355
= 1581 1582
all 1583
spec 34 104 285
spec 1584 1 1585
spec 720 5 1586
subst 1574 1575 1531 1580 1587
= 1519 718
refl 1516
law 1590
subst 1589 8 13 992 1591
subst 1520 1571 1531 1588 1592
subst 1520 1531 1532 1570 1593
subst 1521 704 89 1530 1594
subst 1520 90 17 1195 1595
mp 1517 1518 1596
intro 1597
mp 1515 285 1598
intro 1599
gen 1600
mp 93 285 1601
intro 1602
dne 1603
mp 1511 285 1604
intro 1605
gen 1606
mp 93 285 1607
intro 1608
dne 1609
intro 1610
intro 1611
gen 1612
gen 1613
gen 1614
mp 103 1507 1615
intro 1616
= 736 1
spec 83 0 285
= 396 1
subst 1620 5 1 285 979
mp 1618 1619 1621
intro 1622
intro 1623
gen 1624
gen 1625
mp 88 1617 1626
intro 1627
spec 77 1 285
spec 3 1 285
mp 3 1629 1630
intro 1631
gen 1632
mp 80 1628 1633
intro 1634
+ 89 17
* 1636 5
= 1637 1
* 1 18
* 5 1636
= 1640 1
+ 1315 57
+ 1165 1215
= 1643 1
+ 63 57
+ 112 1215
+ 112 1
= 1646 1647
spec 59 1 285
spec 58 5 1649
refl 1645
law 1651
subst 1648 57 52 1650 1652
+ 1 1215
= 1643 1654
spec 58 17 1649
refl 1642
law 1657
subst 1655 1315 63 1656 1658
subst 1644 1645 70 1653 1659
* 5 90
+ 1165 52
= 1661 1662
spec 67 1 285
spec 66 17 1664
spec 1663 5 1665
subst 1641 1642 70 1660 1666
* 1636 1
* 1 1636
= 1668 1669
spec 59 18 285
spec 1670 1 1671
subst 1638 1639 70 1667 1672
gen 1673
gen 1674
gen 1675
mp 74 1635 1676
intro 1677
* 17 959
* 17 140
+ 62 1680
= 1679 1681
imp 65 1682
all 1683
* 5 734
* 5 0
+ 52 1686
= 1685 1687
ind 65
* 17 736
= 1690 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1694 1695
* 17 0
= 1 1697
mul0 5
law 1699
refl 1686
law 1701
subst 1698 1686 0 1700 1702
refl 1693
law 1704
subst 1696 0 1686 1703 1705
= 1 1694
add0 52
law 1708
subst 1707 1693 52 1709 1705
subst 1692 1693 1687 1706 1710
= 1690 63
refl 1685
law 1713
subst 1712 734 1 740 1714
subst 1691 52 1687 1711 1715
mp 1688 1689 1716
* 89 973
= 1718 1
* 17 9
s 18
* 89 1721
= 1722 1
+ 61 17
* 89 18
+ 1725 89
= 1726 1
+ 64 17
* 89 17
+ 1729 112
+ 1730 89
= 1731 1
+ 63 17
+ 62 1733
+ 112 89
+ 1729 1735
+ 1729 1
= 1736 1737
* 89 6
= 1 1739
mulS 17 1
law 1741
refl 1680
law 1743
subst 1740 1680 1733 1742 1744
refl 1734
law 1746
subst 1738 1733 1680 1745 1747
+ 1730 1
+ 1729 1647
= 1749 1750
* 104 89
+ 1752 5
+ 1753 1
+ 1752 8
= 1754 1755
all 1756
spec 23 62 285
spec 1757 63 1758
spec 1751 17 1759
subst 1732 1734 1681 1748 1760
= 1726 388
refl 1724
law 1763
subst 1762 61 64 285 1764
subst 1727 1728 1681 1761 1765
mulS 17 8
law 1767
subst 1723 1724 1681 1766 1768
= 1718 1323
addS 5 1
law 1771
refl 1679
law 1773
subst 1770 959 9 1772 1774
subst 1719 1720 1681 1769 1775
intro 1776
gen 1777
mp 1684 1717 1778
gen 1779
gen 1780
mp 68 1678 1781
intro 1782
* 5 140
* 140 5
= 1784 1785
imp 58 1786
all 1787
* 1 0
= 1789 48
ind 58
= 1686 1
* 0 5
= 1 1793
spec 49 1 285
refl 48
law 1796
subst 1794 48 0 1795 1797
mul0 1
law 1799
subst 1792 0 48 1798 1800
mp 1790 1791 1801
* 17 6
= 1803 1
+ 52 5
+ 62 17
= 1806 1
+ 57 5
* 6 17
= 1 1809
spec 55 1 285
spec 54 5 1811
refl 1785
law 1813
subst 1810 1785 1808 1812 1814
= 1806 42
refl 1805
law 1817
subst 1816 52 57 285 1818
subst 1807 1808 1785 1815 1819
mulS 5 1
law 1821
subst 1804 1805 1785 1820 1822
intro 1823
gen 1824
mp 1788 1802 1825
gen 1826
mp 60 1783 1827
intro 1828
* 6 140
+ 1784 140
= 1830 1831
imp 54 1832
all 1833
* 140 0
+ 1789 0
= 1835 1836
ind 54
* 6 0
= 1839 1
= 0 1
+ 1686 0
= 1 1842
add0 1789
law 1844
refl 1836
law 1846
subst 1843 1836 1789 1845 1847
= 1 1686
refl 1789
law 1850
subst 1849 1789 0 1800 1851
subst 1841 1789 1836 1848 1852
mul0 140
law 1854
subst 1840 0 1836 1853 1855
mp 1837 1838 1856
* 123 6
= 1858 1
+ 51 6
* 123 5
+ 1861 123
= 1862 1
+ 53 6
+ 62 5
+ 1865 123
= 1866 1
+ 53 5
s 1868
+ 1865 17
s 1870
= 1871 1
+ 1805 1
s 1873
+ 1806 5
s 1875
= 1876 1
+ 1805 140
+ 1806 6
= 1879 961
= 1 1803
refl 1784
law 1882
subst 1881 1784 1805 1822 1883
refl 1878
law 1885
subst 1880 1805 1784 1884 1886
= 1 1879
addS 1805 1
law 1889
subst 1888 1878 1874 1890 1886
subst 1877 1878 1831 1887 1891
= 1871 140
+ 1865 1
+ 1695 5
= 1894 1895
+ 1729 5
+ 1897 1
+ 1737 5
= 1898 1899
all 1900
spec 29 52 285
spec 1901 1 1902
spec 1896 5 1903
refl 1869
law 1905
subst 1893 1868 1873 1904 1906
subst 1872 1874 1831 1892 1907
addS 53 5
law 1909
subst 1867 1869 1831 1908 1910
= 1862 965
refl 1860
law 1913
subst 1912 51 53 285 1914
subst 1863 1864 1831 1911 1915
mulS 6 1
law 1917
subst 1859 1860 1831 1916 1918
intro 1919
gen 1920
mp 1834 1857 1921
gen 1922
mp 56 1829 1923
intro 1924
* 0 140
= 1926 0
imp 49 1927
all 1928
* 0 0
= 1930 0
ind 49
mul0 0
law 1933
mp 1931 1932 1934
* 0 6
= 1936 1
+ 48 0
+ 1793 0
= 1939 1
add0 48
law 1941
subst 1940 48 0 285 1942
mulS 0 1
law 1944
subst 1937 1938 0 1943 1945
intro 1946
gen 1947
mp 1929 1935 1948
mp 50 1925 1949
intro 1950
= 90 25
= 89 17
imp 1952 1953
= 105 8
= 104 5
imp 1955 1956
all 1957
spec 40 17 285
spec 1958 5 1959
spec 1954 1 1960
= 678 1
= 1074 1
spec 14 5 729
subst 1963 13 8 1964 285
subst 1962 42 8 1965 1114
mp 36 1961 1966
intro 1967
gen 1968
gen 1969
gen 1970
mp 47 1951 1971
intro 1972
+ 17 140
= 1974 959
imp 1975 37
imp 38 1976
all 1977
= 736 734
imp 1979 81
ind 38
subst 1620 734 1 740 285
subst 254 736 1 1982 982
intro 1983
mp 1980 1981 1984
= 1069 9
inj 25 8
law 1987
+ 89 6
= 1989 1
subst 1990 959 9 1772 285
= 1 1989
addS 17 1
law 1993
refl 1974
law 1995
subst 1992 1974 1069 1994 1996
subst 1072 1974 9 1991 1997
mp 1986 1988 1998
mp 36 285 1999
intro 2000
intro 2001
gen 2002
mp 1978 1985 2003
gen 2004
gen 2005
mp 41 1973 2006
intro 2007
+ 89 18
= 2009 1
+ 1636 5
= 2011 1
+ 1572 1
+ 17 89
+ 2014 1
+ 17 90
= 2015 2016
spec 1558 17 1559
spec 2017 1 2018
= 2011 13
spec 389 5 390
refl 19
law 2022
subst 2020 18 1572 2021 2023
subst 2012 2013 31 2019 2024
= 1 2011
+ 1636 1
+ 89 25
= 2027 2028
= 1532 1516
all 2030
spec 23 17 285
spec 2031 5 2032
spec 2029 1 2033
subst 2026 19 20 2034 2023
subst 2010 19 31 2025 2035
gen 2036
gen 2037
gen 2038
mp 35 2008 2039
intro 2040
+ 17 13
+ 678 17
= 1 2043
spec 2031 1 2032
spec 1557 5 2045
refl 26
law 2047
subst 2044 26 2042 2046 2048
= 2009 90
refl 20
law 2051
subst 2050 8 13 992 2052
subst 2010 2042 26 2049 2053
subst 2012 20 26 2054 2034
gen 2055
gen 2056
gen 2057
mp 30 2041 2058
intro 2059
+ 18 140
+ 17 959
= 2061 2062
imp 21 2063
all 2064
+ 8 0
+ 5 734
= 2066 2067
ind 21
+ 18 0
= 2070 1
= 18 25
= 1 736
refl 734
law 2074
subst 2073 734 1 740 2075
refl 8
law 2077
subst 2072 1 734 2076 2078
add0 8
law 2080
subst 2071 8 2067 2079 2081
mp 2068 2069 2082
+ 1636 6
= 2084 1
s 19
s 2011
= 2087 1
s 20
s 2009
= 2090 1
+ 17 9
+ 89 1721
= 2093 90
= 1 973
subst 2095 959 9 1772 1038
refl 2092
law 2097
subst 2094 9 959 2096 2098
= 1 2093
addS 17 8
law 2101
subst 2100 2092 2089 2102 2098
subst 2091 2092 2062 2099 2103
= 2087 140
refl 2086
law 2106
subst 2105 19 20 285 2107
subst 2088 2089 2062 2104 2108
addS 18 1
law 2110
subst 2085 2086 2062 2109 2111
intro 2112
gen 2113
mp 2065 2083 2114
gen 2115
gen 2116
mp 24 2060 2117
intro 2118
+ 140 5
= 959 2120
imp 14 2121
all 2122
= 734 2
ind 14
+ 0 5
= 1 2126
refl 2
law 2128
subst 2127 2 1 1630 2129
subst 1618 1 2 2130 740
mp 2124 2125 2131
= 1721 1
s 13
+ 6 17
= 1 2135
spec 11 1 285
spec 10 5 2137
refl 2120
law 2139
subst 2136 2120 2134 2138 2140
= 1721 140
refl 9
law 2143
subst 2142 8 13 285 2144
subst 2133 2134 2120 2141 2145
subst 974 9 2120 2146 1772
intro 2147
gen 2148
mp 2123 2132 2149
gen 2150
mp 16 2119 2151
intro 2152
+ 6 140
s 959
= 2154 2155
imp 10 2156
all 2157
+ 140 0
= 2159 735
ind 10
+ 6 0
= 2162 1
subst 923 1 734 2076 948
add0 140
law 2165
subst 2163 140 735 2164 2166
mp 2160 2161 2167
+ 123 6
= 2169 1
s 7
s 975
= 2172 1
s 9
s 1721
= 2175 140
refl 2174
law 2177
subst 2176 9 959 2096 2178
= 2172 140
refl 2171
law 2181
subst 2180 7 9 285 2182
subst 2173 2174 2155 2179 2183
addS 6 1
law 2185
subst 2170 2171 2155 2184 2186
intro 2187
gen 2188
mp 2158 2168 2189
gen 2190
mp 12 2153 2191
intro 2192
+ 0 140
= 2194 140
imp 3 2195
all 2196
+ 0 0
= 2198 0
ind 3
add0 0
law 2201
mp 2199 2200 2202
+ 0 6
= 2204 1
s 2
s 2126
= 2207 140
refl 2206
law 2209
subst 2208 2 1 285 2210
addS 0 1
law 2212
subst 2205 2206 140 2211 2213
intro 2214
gen 2215
mp 2197 2203 2216
mp 4 2193 2217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n1 * n2)) + n3) = (n0 + (Nat.succ 0))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ (n1 * n2)) + n3) = (n0 + (Nat.succ 0))))))))) :=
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
