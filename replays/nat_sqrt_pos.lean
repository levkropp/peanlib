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
v n2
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
+ 22 2
= 23 0
imp 24 6
all 25
imp 26 6
imp 20 27
all 28
imp 29 27
imp 27 29
imp 31 6
imp 30 32
imp 33 6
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
= 8 211
imp 264 83
all 265
imp 266 83
all 267
imp 239 168
all 269
all 270
* 17 17
+ 272 1
= 273 106
imp 274 83
all 275
imp 276 83
= 220 106
imp 278 83
all 279
imp 280 83
+ 240 1
= 282 214
imp 283 83
all 284
imp 285 83
imp 286 83
imp 281 287
imp 288 83
imp 289 102
imp 277 290
all 291
all 292
all 293
= 191 5
imp 295 83
all 296
imp 297 83
imp 239 298
all 299
imp 298 300
imp 300 298
hyp
spec 262 1 303
= 191 17
imp 305 83
all 306
imp 307 83
imp 102 298
imp 308 309
all 310
spec 119 51 303
spec 311 1 312
spec 310 5 313
imp 289 298
spec 315 1 303
mp 239 316 303
mp 298 314 317
= 8 106
imp 319 83
all 320
imp 321 83
imp 289 322
spec 270 5 303
spec 323 1 324
mp 239 325 303
mp 168 318 326
mp 308 303 327
intro 328
gen 329
mp 261 304 330
intro 331
dne 332
intro 333
mp 302 303 334
+ 192 1
= 336 17
imp 337 83
all 338
imp 339 83
= 336 106
imp 341 83
all 342
imp 343 83
imp 344 315
= 273 121
imp 346 83
all 347
imp 348 83
= 220 121
imp 350 83
all 351
imp 352 83
s 121
+ 354 1
= 355 214
imp 356 83
all 357
imp 358 83
imp 359 83
imp 353 360
imp 361 83
imp 362 102
imp 349 363
all 364
spec 293 5 303
spec 365 51 366
spec 345 1 367
= 1 192
spec 56 51 303
refl 192
law 371
subst 369 192 51 370 372
subst 322 51 192 373 303
mp 340 368 374
mp 239 375 303
intro 376
gen 377
intro 378
mp 301 335 379
intro 380
gen 381
intro 382
imp 203 83
spec 209 1 303
spec 208 5 385
= 282 106
imp 387 83
all 388
imp 389 83
spec 153 17 303
+ 214 1
= 392 106
imp 393 83
all 394
imp 395 83
* 140 140
= 355 397
imp 398 83
all 399
imp 400 83
+ 397 1
= 402 5
imp 403 83
all 404
imp 405 83
= 355 5
imp 407 83
all 408
imp 409 83
imp 406 410
imp 401 411
v n5
s 413
+ 414 1
= 415 17
imp 416 83
all 417
imp 418 83
= 415 5
imp 420 83
all 421
imp 422 83
imp 102 423
imp 419 424
all 425
* 157 157
spec 119 140 303
spec 426 427 428
spec 412 17 429
mp 286 303 303
intro 431
intro 432
mp 288 303 433
intro 434
dne 435
mp 286 430 436
= 392 272
imp 438 83
all 439
imp 440 83
* 106 106
= 402 442
imp 443 83
all 444
imp 445 83
+ 442 1
= 447 5
imp 448 83
all 449
imp 450 83
imp 451 406
imp 446 452
* 240 240
+ 454 1
= 455 17
imp 456 83
all 457
imp 458 83
= 455 5
imp 460 83
all 461
imp 462 83
imp 102 463
imp 459 464
all 465
spec 119 427 303
spec 466 211 467
spec 453 17 468
= 141 106
imp 470 83
all 471
imp 472 83
= 402 129
imp 474 83
all 475
imp 476 83
imp 176 477
imp 473 478
= 282 121
imp 480 83
all 481
imp 482 83
* 240 17
+ 484 1
* 121 5
= 485 486
imp 487 83
all 488
imp 489 83
imp 102 490
imp 483 491
all 492
= 355 106
imp 494 83
all 495
imp 496 83
* 354 17
+ 498 1
= 499 129
imp 500 83
all 501
imp 502 83
imp 102 503
imp 497 504
all 505
all 506
spec 138 157 303
spec 507 5 508
spec 493 157 509
spec 479 5 510
mp 203 511 303
mp 203 512 303
mp 441 469 513
mp 277 514 303
mp 396 437 515
mp 390 391 516
intro 517
mp 384 386 518
intro 519
intro 520
gen 521
gen 522
gen 523
mp 294 383 524
intro 525
= 25 272
imp 527 83
all 528
imp 529 83
= 273 5
imp 531 83
all 532
imp 533 83
imp 534 102
imp 530 535
* 1 1
spec 119 1 303
spec 118 537 538
spec 536 5 539
spec 267 1 303
mp 267 540 541
mp 232 303 303
intro 543
intro 544
mp 238 303 545
intro 546
dne 547
mp 232 542 548
intro 549
gen 550
gen 551
mp 271 526 552
intro 553
* 5 51
+ 555 1
= 556 211
imp 557 83
all 558
imp 559 83
= 8 555
imp 561 83
all 562
imp 563 83
* 17 51
= 25 565
imp 566 83
all 567
imp 568 83
+ 565 1
= 570 5
imp 571 83
all 572
imp 573 83
imp 574 102
imp 569 575
spec 118 52 538
spec 576 537 577
= 1 52
spec 104 1 303
spec 103 52 580
= 1 555
spec 53 1 303
refl 52
law 584
subst 582 52 1 583 585
mp 579 581 586
mp 564 578 587
= 570 272
imp 589 83
all 590
imp 591 83
imp 534 574
imp 592 593
* 106 51
+ 595 1
= 596 17
imp 597 83
all 598
imp 599 83
= 596 5
imp 601 83
all 602
imp 603 83
imp 102 604
imp 600 605
all 606
spec 119 52 303
spec 607 537 608
spec 594 537 609
= 25 17
imp 611 83
all 612
imp 613 83
= 570 69
imp 615 83
all 616
imp 617 83
imp 298 618
imp 614 619
= 107 106
imp 621 83
all 622
imp 623 83
* 106 17
+ 625 1
= 626 129
imp 627 83
all 628
imp 629 83
imp 102 630
imp 624 631
all 632
spec 138 1 303
spec 137 1 634
spec 633 51 635
spec 620 1 636
spec 86 1 303
mp 86 637 638
= 0 1
imp 640 83
imp 641 298
imp 91 642
spec 179 0 303
spec 643 1 644
spec 91 1 303
mp 91 645 646
refl 0
law 648
subst 155 0 1 303 649
mp 155 303 650
intro 651
mp 641 647 652
mp 298 639 653
mp 560 610 654
= 537 537
= 211 1
imp 657 534
spec 104 537 303
spec 658 537 659
refl 537
law 661
mp 656 660 662
mp 224 655 663
mp 560 588 664
mp 267 303 665
intro 666
= 1 537
spec 103 537 580
= 1 5
refl 1
law 671
subst 670 1 0 303 672
= 1 185
mul0 0
law 675
refl 185
law 677
subst 674 185 0 676 678
subst 668 0 1 673 679
mp 668 669 680
mp 267 303 681
intro 682
mp 156 667 683
intro 684
dne 685
gen 686
mp 268 554 687
intro 688
= 220 140
imp 690 83
all 691
imp 692 83
s 140
+ 694 1
= 695 214
imp 696 83
all 697
imp 698 83
imp 699 83
imp 693 700
imp 701 83
imp 702 83
all 703
imp 704 83
imp 262 705
all 706
= 220 0
imp 708 83
all 709
imp 710 83
= 191 214
imp 712 83
all 713
imp 714 83
imp 715 83
imp 711 716
imp 717 83
imp 718 83
all 719
imp 720 83
ind 262
spec 719 0 303
mp 199 723 303
intro 724
mp 721 722 725
= 220 354
imp 727 83
all 728
imp 729 83
s 354
+ 731 1
= 732 214
imp 733 83
all 734
imp 735 83
imp 736 83
imp 730 737
imp 738 83
imp 739 83
all 740
imp 741 83
imp 289 742
spec 258 5 303
spec 743 1 744
mp 239 745 303
mp 256 303 746
intro 747
gen 748
mp 261 303 749
intro 750
dne 751
intro 752
gen 753
mp 707 726 754
mp 263 689 755
intro 756
= 392 140
imp 758 83
all 759
imp 760 83
s 6
* 762 762
= 695 763
imp 764 83
all 765
imp 766 83
imp 767 83
imp 761 768
imp 769 83
spec 254 157 303
* 694 694
= 7 772
imp 773 83
all 774
imp 775 83
imp 776 83
imp 406 777
imp 778 83
= 8 397
imp 780 83
all 781
imp 782 83
= 214 1
imp 783 784
imp 406 785
spec 183 427 303
spec 786 6 787
= 246 5
imp 789 83
all 790
imp 791 83
imp 792 83
= 8 240
imp 794 83
all 795
imp 796 83
imp 793 797
spec 209 6 303
spec 798 427 799
mp 700 800 303
mp 761 788 801
mp 236 303 303
intro 803
intro 804
mp 238 303 805
intro 806
dne 807
mp 236 802 808
spec 227 157 303
subst 779 427 6 809 810
mp 770 771 811
intro 812
mp 256 303 813
intro 814
spec 254 1 303
= 25 140
imp 817 83
all 818
imp 819 83
imp 115 534
imp 277 821
= 447 17
imp 823 83
all 824
imp 825 83
imp 102 451
imp 826 827
all 828
spec 119 537 303
spec 829 5 830
spec 822 6 831
mp 232 832 548
spec 96 5 303
mp 820 833 834
mp 693 303 835
mp 699 836 303
intro 837
mp 702 816 838
intro 839
mp 256 303 840
intro 841
mp 700 815 842
intro 843
dne 844
intro 845
gen 846
gen 847
mp 259 757 848
intro 849
spec 86 537 303
mp 224 303 851
spec 218 1 303
mp 218 852 853
intro 854
gen 855
mp 228 850 856
intro 857
s 537
+ 1 1
+ 859 860
= 861 427
spec 216 860 303
+ 5 5
+ 212 864
= 865 1
+ 1 537
+ 1 867
+ 51 868
= 1 214
* 191 191
+ 51 5
* 872 872
= 873 1
+ 191 867
+ 872 1
+ 51 8
= 876 877
all 878
spec 23 51 303
spec 879 1 880
spec 878 867 881
* 51 191
* 1 191
+ 883 884
* 51 872
* 5 872
+ 886 887
= 888 1
+ 191 884
+ 872 887
= 891 876
= 887 1
+ 52 537
+ 555 211
+ 1 211
= 895 896
refl 894
law 898
subst 897 52 1 583 899
* 5 191
+ 555 59
= 901 902
spec 74 1 303
spec 73 51 904
spec 903 1 905
subst 893 894 867 900 906
refl 890
law 908
subst 892 884 867 907 909
+ 1 887
= 888 911
= 886 1
+ 192 55
* 51 5
+ 192 915
= 916 1
+ 51 55
+ 51 915
= 919 191
spec 56 1 303
refl 918
law 922
subst 920 55 1 921 923
+ 1 915
= 916 925
refl 914
law 927
subst 926 192 51 370 928
subst 917 918 191 924 929
= 883 914
* 51 8
+ 915 55
= 932 933
all 934
spec 74 51 303
spec 935 51 936
spec 931 1 937
subst 913 914 191 930 938
refl 885
law 940
subst 912 883 191 939 941
subst 889 890 875 910 942
* 872 1
+ 55 59
= 944 945
all 946
spec 80 51 303
spec 947 1 948
spec 946 191 949
subst 874 885 875 943 950
subst 874 875 869 882 951
* 191 157
* 872 6
= 954 944
= 6 1
+ 1 51
spec 15 1 303
spec 14 51 958
+ 5 51
= 1 960
= 960 1
+ 1 0
s 963
+ 5 0
s 965
= 966 157
add0 1
law 968
refl 964
law 970
subst 967 963 1 969 971
addS 1 0
law 973
subst 962 964 157 972 974
refl 957
law 976
subst 961 957 157 975 977
subst 956 957 191 959 978
refl 953
law 980
subst 955 157 191 979 981
* 1 6
= 214 983
refl 427
law 985
subst 984 157 191 979 986
subst 784 953 871 982 987
subst 784 871 869 952 988
subst 870 427 869 989 986
+ 51 537
+ 991 860
+ 51 211
+ 993 864
= 994 1
+ 537 860
+ 51 996
+ 211 864
+ 51 998
= 999 191
= 998 1
+ 537 1
+ 1 1002
+ 211 5
+ 5 1004
= 1005 8
= 220 896
spec 15 537 303
spec 1007 1 1008
refl 1003
law 1010
subst 1006 1002 867 1009 1011
+ 211 8
+ 5 220
= 1013 1014
+ 272 8
+ 5 273
= 1016 1017
all 1018
spec 34 537 303
spec 1019 1 1020
spec 1015 1 1021
subst 1001 1003 868 1012 1022
refl 997
law 1024
subst 1000 996 868 1023 1025
+ 993 1
+ 51 220
= 1027 1028
spec 879 537 880
spec 1029 860 1030
subst 995 997 869 1026 1031
+ 1 864
= 865 1033
= 212 1
+ 537 51
spec 1007 51 1008
+ 211 51
= 1 1038
= 1038 1
+ 537 0
s 1041
+ 211 0
s 1043
= 1044 157
add0 537
law 1046
refl 1042
law 1048
subst 1045 1041 537 1047 1049
addS 537 0
law 1051
subst 1040 1042 859 1050 1052
refl 1036
law 1054
subst 1039 1036 859 1053 1055
subst 1035 1036 991 1037 1056
refl 861
law 1058
subst 1034 859 991 1057 1059
subst 866 992 869 1032 1060
subst 866 869 427 990 1061
mp 862 863 1062
intro 1063
gen 1064
mp 219 858 1065
intro 1066
imp 168 83
spec 205 1 303
spec 204 5 1069
mp 1068 1070 303
mp 176 303 1071
intro 1072
dne 1073
intro 1074
gen 1075
gen 1076
mp 210 1067 1077
intro 1078
imp 670 83
spec 179 1 303
spec 178 5 1081
imp 115 83
imp 1083 322
spec 170 5 303
spec 1084 1 1085
mp 164 1086 303
mp 168 1082 1087
= 17 1
imp 1089 115
spec 104 5 303
spec 1090 1 1091
subst 670 1 5 303 672
mp 98 1092 1093
mp 102 303 1094
intro 1095
mp 1080 1088 1096
intro 1097
gen 1098
gen 1099
mp 206 1079 1100
intro 1101
+ 185 0
= 1103 0
spec 188 0 303
= 1103 1
+ 0 0
add0 0
law 1108
= 1103 963
refl 1103
law 1111
subst 1110 185 0 676 1112
subst 1106 1107 0 1109 1113
mp 1104 1105 1114
intro 1115
mp 190 303 1116
+ 51 0
= 1118 192
spec 194 0 303
= 1118 1
add0 51
law 1122
subst 1121 51 192 373 1123
mp 1119 1120 1124
intro 1125
mp 196 1117 1126
intro 1127
mp 199 1102 1128
intro 1129
= 141 17
imp 1131 83
all 1132
imp 1133 83
spec 153 5 303
= 282 17
imp 1136 83
all 1137
imp 1138 83
= 282 5
imp 1140 83
all 1141
imp 1142 83
imp 102 1143
imp 1139 1144
= 355 17
imp 1146 83
all 1147
imp 1148 83
imp 102 410
imp 1149 1150
all 1151
spec 119 6 303
spec 1152 1 1153
spec 1145 5 1154
imp 1089 83
imp 1156 1143
imp 115 1157
spec 179 5 303
spec 1158 1 1159
mp 102 1160 303
mp 172 1161 303
mp 176 1155 1162
mp 168 1163 303
mp 1134 1135 1164
intro 1165
dne 1166
intro 1167
intro 1168
gen 1169
gen 1170
mp 184 1130 1171
intro 1172
spec 162 1 303
mp 156 1174 303
spec 495 1 303
+ 354 5
= 1177 1
+ 106 5
= 1 106
+ 121 17
= 1 1181
refl 1179
law 1183
subst 1182 1179 17 303 1184
refl 17
law 1186
subst 1180 17 1179 1185 1187
= 1177 122
= 1 17
refl 5
law 1191
subst 1190 5 157 303 1192
+ 1 106
+ 51 1194
+ 106 157
+ 121 6
= 1 1197
= 1197 1
+ 106 191
+ 121 872
= 1201 1
+ 51 107
+ 121 5
+ 51 1204
= 1205 191
+ 1 121
= 122 1207
spec 15 106 303
spec 1208 1 1209
refl 1203
law 1211
subst 1206 107 1194 1210 1212
+ 121 191
+ 51 122
= 1214 1215
+ 413 8
+ 413 1
+ 5 1218
= 1217 1219
all 1220
spec 34 106 303
spec 1221 51 1222
spec 1216 1 1223
subst 1202 1203 1195 1213 1224
= 1197 122
refl 1196
law 1227
subst 1226 157 191 979 1228
subst 1199 1200 1195 1225 1229
subst 1198 1196 1195 1230 1228
+ 51 106
+ 1232 1
+ 51 121
+ 1234 5
= 1235 1
+ 1234 1
= 1237 1215
spec 879 106 880
spec 1238 1 1239
subst 1236 1203 1195 1213 1240
= 1177 13
= 354 1
+ 106 51
spec 1208 51 1209
+ 121 51
= 1 1246
= 1246 1
+ 106 0
s 1249
+ 121 0
s 1251
= 1252 157
add0 106
law 1254
refl 1250
law 1256
subst 1253 1249 106 1255 1257
addS 106 0
law 1259
subst 1248 1250 240 1258 1260
refl 1244
law 1262
subst 1247 1244 240 1261 1263
subst 1243 1244 1232 1245 1264
refl 282
law 1266
subst 1242 240 1232 1265 1267
subst 1178 1233 1195 1241 1268
subst 1178 1195 1196 1231 1269
subst 1189 157 5 1193 1270
subst 1178 1179 17 1188 1271
mp 1136 1176 1272
intro 1273
mp 497 303 1274
intro 1275
gen 1276
mp 160 1175 1277
intro 1278
dne 1279
mp 1139 303 1280
intro 1281
= 106 1
= 106 107
= 1 1249
+ 17 0
add0 17
law 1287
refl 1286
law 1289
subst 1285 1286 17 1288 1290
subst 1284 0 1 673 1291
subst 1283 25 5 303 1292
mp 37 303 1293
intro 1294
dne 1295
mp 1139 303 1296
intro 1297
mp 156 1282 1298
intro 1299
dne 1300
mp 1139 303 1301
intro 1302
gen 1303
mp 101 303 1304
intro 1305
dne 1306
intro 1307
intro 1308
gen 1309
gen 1310
mp 180 1173 1311
intro 1312
= 8 140
imp 1314 83
all 1315
imp 1316 83
imp 207 1317
all 1318
imp 170 1319
all 1320
imp 91 83
= 8 0
imp 1323 83
all 1324
imp 1325 83
imp 1322 1326
all 1327
ind 170
mp 91 303 646
intro 1330
dne 1331
intro 1332
gen 1333
mp 1328 1329 1334
= 25 240
imp 1336 83
all 1337
imp 1338 83
= 8 354
imp 1340 83
all 1341
imp 1342 83
spec 147 1 303
spec 146 17 1344
= 122 5
imp 1346 83
all 1347
imp 1348 83
imp 1349 83
= 8 121
imp 1351 83
all 1352
imp 1353 83
imp 1350 1354
spec 1355 1 303
= 355 6
imp 1357 83
all 1358
imp 1359 83
imp 1349 1360
spec 147 17 303
spec 1361 1 1362
mp 115 1363 303
subst 410 157 5 1193 1364
mp 1139 303 1365
intro 1366
mp 1083 1356 1367
mp 322 1345 1368
subst 1343 157 5 1193 1369
mp 1339 303 1370
intro 1371
gen 1372
mp 160 1175 1373
intro 1374
dne 1375
mp 1317 303 1376
intro 1377
spec 91 6 303
subst 797 0 1 673 1379
mp 1317 303 1380
intro 1381
mp 156 1378 1382
intro 1383
dne 1384
intro 1385
gen 1386
intro 1387
gen 1388
mp 1321 1335 1389
mp 171 1313 1390
intro 1391
= 157 0
imp 1393 83
= 6 157
imp 1395 83
all 1396
imp 1397 83
imp 1394 1398
imp 162 1399
all 1400
= 0 0
imp 1402 83
= 0 157
imp 1404 83
all 1405
imp 1406 83
imp 1403 1407
ind 162
mp 1402 303 649
intro 1410
dne 1411
intro 1412
mp 1408 1409 1413
= 157 157
spec 1396 1 303
refl 157
law 1417
mp 1415 1416 1418
intro 1419
intro 1420
intro 1421
gen 1422
mp 1401 1414 1423
mp 163 1392 1424
intro 1425
nz 1
law 1427
+ 5 157
= 1429 965
+ 1 6
= 1431 963
= 6 0
imp 1432 1433
+ 1 140
= 1435 13
= 140 5
imp 1436 1437
all 1438
spec 46 157 303
spec 1439 0 1440
spec 1434 5 1441
+ 17 6
= 1443 1
+ 140 5
= 1445 1
= 1 1286
add0 5
law 1448
refl 965
law 1450
subst 1447 965 5 1449 1451
subst 1446 5 965 1452 303
+ 51 13
= 1 1445
+ 51 17
+ 1456 5
= 1457 1
+ 51 18
= 1459 191
= 25 42
spec 15 5 303
spec 1461 1 1462
refl 877
law 1464
subst 1460 8 13 1463 1465
+ 1456 1
+ 51 25
= 1467 1468
spec 879 5 880
spec 1469 1 1470
subst 1458 877 1454 1466 1471
= 1445 13
= 140 1
spec 1461 51 1462
+ 17 51
= 1 1476
= 1476 1
s 1286
= 1479 157
refl 966
law 1481
subst 1480 965 5 1449 1482
addS 5 0
law 1484
subst 1478 966 6 1483 1485
refl 960
law 1487
subst 1477 960 6 1486 1488
subst 1474 960 872 1475 1489
refl 7
law 1491
subst 1473 6 872 1490 1492
subst 1446 876 1454 1472 1493
subst 1455 7 1454 1494 1492
+ 5 191
+ 17 872
= 1497 1
+ 17 191
= 1499 1468
+ 106 8
+ 5 107
= 1501 1502
all 1503
spec 34 5 303
spec 1504 51 1505
spec 1500 1 1506
subst 1498 877 1454 1466 1507
= 1443 25
refl 1429
law 1510
subst 1509 157 191 979 1511
subst 1444 1496 1454 1508 1512
subst 1444 1454 7 1495 1513
subst 1444 7 965 1453 1514
mp 1430 1442 1515
mp 1393 1428 1516
mp 83 303 1517
intro 1518
gen 1519
mp 151 303 1520
intro 1521
dne 1522
intro 1523
gen 1524
mp 154 1426 1525
intro 1526
= 282 140
imp 1528 83
all 1529
imp 1530 83
spec 1529 1 303
+ 240 5
= 1533 157
= 1 1179
refl 25
law 1536
subst 1535 25 5 303 1537
subst 1190 5 25 1538 1192
= 1533 1
+ 51 42
s 25
s 1179
= 1 1543
= 1543 1
+ 42 51
+ 5 106
+ 1547 51
= 1548 1
+ 1 1456
= 1496 877
spec 34 1 303
spec 33 51 1552
spec 1551 17 1553
+ 1 1476
+ 5 1244
= 1556 8
= 107 1194
spec 15 17 303
spec 1558 51 1559
refl 1555
law 1561
subst 1557 1476 1456 1560 1562
+ 1547 1
= 1564 1502
spec 23 1 303
spec 22 17 1566
spec 1565 51 1567
subst 1549 1555 1550 1563 1568
subst 1549 1550 1541 1554 1569
s 42
= 1 1548
+ 42 0
s 1573
+ 1547 0
s 1575
= 1576 157
add0 42
law 1578
refl 1574
law 1580
subst 1577 1573 42 1579 1581
addS 42 0
law 1583
subst 1549 1574 1571 1582 1584
refl 1546
law 1586
subst 1572 1546 1571 1585 1587
= 1543 157
spec 1558 1 1559
refl 1542
law 1591
subst 1589 25 42 1590 1592
subst 1545 1571 1546 1588 1593
subst 1545 1546 1541 1570 1594
subst 1544 1542 1541 1595 1592
+ 1232 5
= 1597 1
+ 51 1179
= 1599 191
refl 1468
law 1601
subst 1600 25 42 1590 1602
= 1233 1203
spec 879 17 880
spec 1604 1 1605
subst 1598 1468 1541 1603 1606
= 1533 13
= 240 1
= 1 1244
= 1244 1
= 1250 157
refl 1479
law 1613
subst 1612 1286 17 1288 1614
addS 17 0
law 1616
subst 1611 1479 140 1615 1617
refl 1476
law 1619
subst 1610 1476 140 1618 1620
subst 1609 1476 1456 1560 1621
refl 141
law 1623
subst 1608 140 1456 1622 1624
subst 1540 1467 1541 1607 1625
subst 1540 1541 1542 1596 1626
subst 1534 25 5 1539 1627
mp 142 1532 1628
intro 1629
mp 1531 303 1630
intro 1631
gen 1632
mp 101 303 1633
intro 1634
dne 1635
intro 1636
gen 1637
gen 1638
mp 148 1527 1639
intro 1640
* 413 106
+ 1642 1
= 1643 127
imp 1644 83
all 1645
imp 1646 83
v n6
* 1648 121
+ 1649 1
= 1650 1642
imp 1651 83
all 1652
imp 1653 83
* 5 106
* 121 1
+ 1655 1656
+ 1642 1657
= 1658 127
spec 1652 1657 303
* 17 121
+ 1661 64
+ 1649 1662
* 1 106
= 1663 1664
+ 413 5
= 1 413
+ 1648 17
= 1 1668
refl 1666
law 1670
subst 1669 1666 121 303 1671
refl 121
law 1673
subst 1667 121 1666 1672 1674
* 1668 5
+ 1661 1676
+ 1649 1677
* 1668 1
= 1678 1679
= 1 1204
refl 107
law 1682
subst 1681 107 17 303 1683
subst 1180 17 107 1684 1187
= 1678 1
* 1 413
* 106 413
+ 1655 1688
+ 1687 1689
+ 64 1690
* 1666 107
* 1668 1204
= 1 1693
= 1693 1
+ 5 413
* 1696 1194
+ 17 1648
+ 5 121
* 1698 1699
= 1700 1
+ 64 1655
+ 1687 1688
+ 1702 1703
* 5 17
+ 1705 1661
* 5 1648
* 121 1648
+ 1707 1708
+ 1706 1709
= 1710 1
+ 1655 1703
+ 64 1712
+ 1661 1709
+ 1705 1714
+ 1705 1
= 1715 1716
+ 1707 1
+ 1661 1718
+ 1661 1
+ 1707 1720
= 1719 1721
+ 1688 8
+ 1688 1
+ 5 1724
= 1723 1725
all 1726
spec 34 1655 303
spec 1727 1687 1728
spec 1722 1688 1729
refl 1713
law 1731
subst 1717 1712 1690 1730 1732
+ 1706 1
+ 1705 1720
= 1734 1735
* 17 106
+ 1737 5
+ 1738 1
+ 1737 8
= 1739 1740
all 1741
spec 23 64 303
spec 1742 1655 1743
spec 1736 1703 1744
subst 1711 1713 1691 1733 1745
* 5 1194
* 413 1194
+ 1747 1748
* 17 1699
* 1648 1699
+ 1750 1751
= 1752 1
+ 1702 1748
+ 1706 1751
= 1755 1734
= 1751 1
* 413 1
+ 1758 1642
* 1648 5
+ 1760 1649
= 1761 1
+ 1687 1642
+ 1707 1649
= 1764 1718
* 1648 1
* 1 1648
= 1766 1767
spec 66 413 303
spec 1768 106 1769
refl 1763
law 1771
subst 1765 1642 1688 1770 1772
+ 1 1649
= 1761 1774
spec 1768 1 1769
refl 1759
law 1777
subst 1775 1758 1687 1776 1778
subst 1762 1763 1703 1773 1779
* 1648 8
+ 1760 1766
= 1781 1782
v n7
* 1784 8
* 1784 5
* 1784 1
+ 1786 1787
= 1785 1788
all 1789
spec 74 413 303
spec 1790 1 1791
spec 1783 106 1792
subst 1757 1759 1703 1780 1793
refl 1754
law 1795
subst 1756 1748 1703 1794 1796
+ 1 1751
= 1752 1798
= 1750 1
+ 59 1655
+ 69 1661
+ 1 1661
= 1802 1803
* 1 17
= 70 1805
spec 66 5 303
spec 1806 1 1807
refl 1801
law 1809
subst 1804 59 64 1808 1810
* 106 8
* 106 1
+ 129 1813
= 1812 1814
all 1815
spec 74 5 303
spec 1816 1 1817
spec 72 106 1818
subst 1800 1801 1702 1811 1819
refl 1749
law 1821
subst 1799 1747 1702 1820 1822
subst 1753 1754 1704 1797 1823
* 1698 1
+ 70 1766
= 1825 1826
* 1179 1
+ 1813 59
= 1828 1829
all 1830
spec 80 5 303
spec 1831 413 1832
spec 1827 1194 1833
subst 1701 1749 1704 1824 1834
subst 1701 1704 1691 1746 1835
* 1696 107
* 1698 1204
= 1838 1825
refl 1837
law 1840
subst 1839 107 1194 1210 1841
* 1 1204
= 1693 1843
+ 1648 1
+ 1 1648
= 1845 1846
spec 15 413 303
spec 1847 5 1848
refl 1692
law 1850
subst 1844 1666 1696 1849 1851
subst 1695 1837 1697 1842 1852
subst 1695 1697 1691 1836 1853
subst 1694 1692 1691 1854 1851
+ 1687 1655
+ 64 1856
+ 1688 1857
+ 1707 1661
+ 1705 1859
+ 1708 1860
= 1861 1
+ 1688 1856
+ 64 1863
+ 1708 1859
+ 1705 1865
= 1866 1716
= 1865 1
+ 1688 1655
+ 1687 1869
+ 1708 1661
+ 1707 1871
= 1872 1718
+ 1708 1
+ 1 1708
= 1874 1875
spec 15 1688 303
spec 1876 1655 1877
refl 1870
law 1879
subst 1873 1869 1689 1878 1880
+ 1708 1718
+ 1707 1874
= 1882 1883
* 413 1784
+ 1885 8
+ 1885 1
+ 5 1887
= 1886 1888
all 1889
spec 34 1688 303
spec 1890 1687 1891
spec 1884 1655 1892
subst 1868 1870 1690 1881 1893
refl 1864
law 1895
subst 1867 1863 1690 1894 1896
+ 1708 1716
+ 1705 1874
= 1898 1899
spec 1890 64 1891
spec 1900 1856 1901
subst 1862 1864 1691 1897 1902
* 1666 1
+ 1655 1904
+ 1688 1905
+ 1708 1677
= 1907 1874
= 1677 1
+ 64 1687
+ 1655 1910
+ 1705 1707
+ 1661 1912
= 1913 1
+ 1655 1687
+ 64 1915
+ 1661 1707
+ 1705 1917
= 1918 1716
= 1720 1803
spec 15 1655 303
spec 1920 1687 1921
refl 1916
law 1923
subst 1919 1915 1856 1922 1924
+ 1661 1716
= 1926 1735
spec 1727 64 1728
spec 1927 1687 1928
subst 1914 1916 1857 1925 1929
= 1677 1720
= 1676 1
* 1696 1
* 1698 5
= 1934 1
+ 59 1758
+ 69 1760
= 1937 1
+ 64 1758
+ 1705 1760
= 1940 1716
refl 1939
law 1942
subst 1941 1758 1687 1776 1943
+ 1 1760
= 1937 1945
refl 1936
law 1947
subst 1946 59 64 1808 1948
subst 1938 1939 1910 1944 1949
spec 1827 1 1833
subst 1935 1936 1910 1950 1951
= 1676 64
refl 1904
law 1954
subst 1953 1666 1696 1849 1955
subst 1932 1933 1910 1952 1956
refl 1905
law 1958
subst 1931 1904 1910 1957 1959
subst 1909 1911 1857 1930 1960
refl 1906
law 1962
subst 1908 1905 1857 1961 1963
+ 1 1677
= 1678 1965
+ 1642 1905
refl 1967
law 1968
subst 1966 1642 1688 1770 1969
subst 1686 1906 1858 1964 1970
subst 1686 1858 1691 1903 1971
subst 1686 1691 1692 1855 1972
subst 1680 107 17 1685 1973
subst 1665 1666 121 1675 1974
mp 1659 1660 1975
intro 1976
mp 1654 303 1977
intro 1978
gen 1979
mp 110 303 1980
intro 1981
dne 1982
mp 1647 303 1983
intro 1984
gen 1985
mp 125 303 1986
intro 1987
dne 1988
intro 1989
intro 1990
gen 1991
gen 1992
gen 1993
gen 1994
mp 139 1641 1995
intro 1996
= 122 17
imp 1998 83
all 1999
imp 2000 83
= 1218 106
imp 2002 83
all 2003
imp 2004 83
+ 121 8
= 2006 17
spec 2003 8 303
+ 413 18
= 2009 1
= 2009 13
= 1 121
+ 413 17
= 1 2013
refl 1204
law 2015
subst 2014 1204 106 303 2016
refl 106
law 2018
subst 2012 106 1204 2017 2019
+ 1 1699
+ 1204 1
+ 2013 5
= 1 2023
= 2023 1
+ 1699 1
+ 17 413
+ 2027 5
= 2028 1
+ 5 1207
spec 1504 1 1505
spec 32 121 2031
+ 5 122
+ 17 1666
= 2034 25
+ 1 413
= 1218 2036
spec 15 121 303
spec 2037 1 2038
refl 2033
law 2040
subst 2035 122 1207 2039 2041
+ 2027 1
+ 17 1218
= 2043 2044
+ 1179 1
= 2046 1501
all 2047
spec 23 5 303
spec 2048 121 2049
spec 2045 1 2050
subst 2029 2033 2030 2042 2051
subst 2029 2030 2021 2032 2052
= 2023 13
spec 2037 5 2038
refl 2022
law 2056
subst 2054 1204 1699 2055 2057
subst 2025 2026 2021 2053 2058
subst 2024 2022 2021 2059 2057
+ 121 13
+ 5 17
+ 413 2062
= 2063 1
+ 1 1204
+ 5 2013
= 2066 8
refl 2065
law 2068
subst 2067 1204 1699 2055 2069
+ 1648 8
+ 5 1845
= 2071 2072
all 2073
spec 34 121 303
spec 2074 1 2075
spec 1220 5 2076
subst 2064 2065 2021 2070 2077
= 2009 1218
refl 2006
law 2080
subst 2079 8 13 1463 2081
subst 2010 2061 2021 2078 2082
subst 2010 2021 2022 2060 2083
subst 2011 1204 106 2020 2084
subst 2010 107 17 1685 2085
mp 2007 2008 2086
intro 2087
mp 2005 303 2088
intro 2089
gen 2090
mp 110 303 2091
intro 2092
dne 2093
mp 2001 303 2094
intro 2095
gen 2096
mp 110 303 2097
intro 2098
dne 2099
intro 2100
intro 2101
gen 2102
gen 2103
gen 2104
mp 120 1997 2105
intro 2106
= 965 1
spec 100 0 303
= 1286 1
subst 2110 5 1 303 1449
mp 2108 2109 2111
intro 2112
intro 2113
gen 2114
gen 2115
mp 105 2107 2116
intro 2117
= 957 157
spec 94 51 303
= 1 6
subst 2121 157 191 979 1418
subst 962 191 157 2122 959
mp 2119 2120 2123
intro 2124
gen 2125
mp 97 2118 2126
intro 2127
spec 89 1 303
spec 3 1 303
mp 3 2129 2130
intro 2131
gen 2132
mp 92 2128 2133
intro 2134
= 963 1
spec 84 0 303
mp 2136 2137 969
intro 2138
gen 2139
mp 87 2135 2140
intro 2141
+ 106 17
* 2143 5
= 2144 1
* 1 18
* 5 2143
= 2147 1
+ 1805 64
+ 1655 1705
= 2150 1
+ 70 64
+ 129 1705
+ 129 1
= 2153 2154
spec 66 1 303
spec 65 5 2156
refl 2152
law 2158
subst 2155 64 59 2157 2159
+ 1 1705
= 2150 2161
spec 65 17 2156
refl 2149
law 2164
subst 2162 1805 70 2163 2165
subst 2151 2152 77 2160 2166
* 5 107
+ 1655 59
= 2168 2169
spec 73 17 904
spec 2170 5 2171
subst 2148 2149 77 2167 2172
* 2143 1
* 1 2143
= 2174 2175
spec 66 18 303
spec 2176 1 2177
subst 2145 2146 77 2173 2178
gen 2179
gen 2180
gen 2181
mp 81 2142 2182
intro 2183
* 17 1429
* 17 157
+ 69 2186
= 2185 2187
imp 72 2188
all 2189
* 5 963
* 5 0
+ 59 2192
= 2191 2193
ind 72
* 17 965
= 2196 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2200 2201
* 17 0
= 1 2203
mul0 5
law 2205
refl 2192
law 2207
subst 2204 2192 0 2206 2208
refl 2199
law 2210
subst 2202 0 2192 2209 2211
= 1 2200
add0 59
law 2214
subst 2213 2199 59 2215 2211
subst 2198 2199 2193 2212 2216
= 2196 70
refl 2191
law 2219
subst 2218 963 1 969 2220
subst 2197 59 2193 2217 2221
mp 2194 2195 2222
* 106 1443
= 2224 1
* 17 9
s 18
* 106 2227
= 2228 1
+ 68 17
* 106 18
+ 2231 106
= 2232 1
+ 71 17
+ 625 129
+ 2235 106
= 2236 1
+ 70 17
+ 69 2238
+ 129 106
+ 625 2240
= 2241 626
* 106 6
= 1 2243
mulS 17 1
law 2245
refl 2186
law 2247
subst 2244 2186 2238 2246 2248
refl 2239
law 2250
subst 2242 2238 2186 2249 2251
+ 2235 1
+ 625 2154
= 2253 2254
* 121 106
+ 2256 5
+ 2257 1
+ 2256 8
= 2258 2259
all 2260
spec 23 69 303
spec 2261 70 2262
spec 2255 17 2263
subst 2237 2239 2187 2252 2264
= 2232 1194
refl 2230
law 2267
subst 2266 68 71 303 2268
subst 2233 2234 2187 2265 2269
mulS 17 8
law 2271
subst 2229 2230 2187 2270 2272
= 2224 1813
addS 5 1
law 2275
refl 2185
law 2277
subst 2274 1429 9 2276 2278
subst 2225 2226 2187 2273 2279
intro 2280
gen 2281
mp 2190 2223 2282
gen 2283
gen 2284
mp 75 2184 2285
intro 2286
* 5 157
* 157 5
= 2288 2289
imp 65 2290
all 2291
* 1 0
= 2293 48
ind 65
= 2192 1
* 0 5
= 1 2297
spec 49 1 303
refl 48
law 2300
subst 2298 48 0 2299 2301
mul0 1
law 2303
subst 2296 0 48 2302 2304
mp 2294 2295 2305
* 17 6
= 2307 1
+ 59 5
+ 69 17
= 2310 1
+ 64 5
* 6 17
= 1 2313
spec 62 1 303
spec 61 5 2315
refl 2289
law 2317
subst 2314 2289 2312 2316 2318
= 2310 42
refl 2309
law 2321
subst 2320 59 64 303 2322
subst 2311 2312 2289 2319 2323
mulS 5 1
law 2325
subst 2308 2309 2289 2324 2326
intro 2327
gen 2328
mp 2292 2306 2329
gen 2330
mp 67 2287 2331
intro 2332
* 6 157
+ 2288 157
= 2334 2335
imp 61 2336
all 2337
* 157 0
+ 2293 0
= 2339 2340
ind 61
* 6 0
= 2343 1
+ 2192 0
= 1 2345
add0 2293
law 2347
refl 2340
law 2349
subst 2346 2340 2293 2348 2350
= 1 2192
refl 2293
law 2353
subst 2352 2293 0 2304 2354
subst 640 2293 2340 2351 2355
mul0 157
law 2357
subst 2344 0 2340 2356 2358
mp 2341 2342 2359
* 140 6
= 2361 1
+ 58 6
* 140 5
+ 2364 140
= 2365 1
+ 60 6
+ 69 5
+ 2368 140
= 2369 1
+ 60 5
s 2371
+ 2368 17
s 2373
= 2374 1
+ 2309 1
s 2376
+ 2310 5
s 2378
= 2379 1
+ 2309 157
+ 2310 6
= 2382 1431
= 1 2307
refl 2288
law 2385
subst 2384 2288 2309 2326 2386
refl 2381
law 2388
subst 2383 2309 2288 2387 2389
= 1 2382
addS 2309 1
law 2392
subst 2391 2381 2377 2393 2389
subst 2380 2381 2335 2390 2394
= 2374 157
+ 2368 1
+ 2201 5
= 2397 2398
+ 625 5
+ 2400 1
+ 626 5
= 2401 2402
all 2403
spec 29 59 303
spec 2404 1 2405
spec 2399 5 2406
refl 2372
law 2408
subst 2396 2371 2376 2407 2409
subst 2375 2377 2335 2395 2410
addS 60 5
law 2412
subst 2370 2372 2335 2411 2413
= 2365 1435
refl 2363
law 2416
subst 2415 58 60 303 2417
subst 2366 2367 2335 2414 2418
mulS 6 1
law 2420
subst 2362 2363 2335 2419 2421
intro 2422
gen 2423
mp 2338 2360 2424
gen 2425
mp 63 2333 2426
intro 2427
* 51 157
= 2429 157
imp 56 2430
all 2431
* 51 0
= 2433 0
ind 56
mul0 51
law 2436
mp 2434 2435 2437
* 51 6
= 2439 1
+ 55 51
+ 915 51
= 2442 1
+ 55 0
s 2444
+ 915 0
s 2446
= 2447 1
s 55
s 915
= 2450 157
refl 2449
law 2452
subst 2451 55 1 303 2453
= 2447 157
add0 55
law 2456
refl 2445
law 2458
subst 2455 2444 55 2457 2459
subst 2448 2449 157 2454 2460
addS 55 0
law 2462
subst 2443 2445 157 2461 2463
mulS 51 1
law 2465
subst 2440 2441 157 2464 2466
intro 2467
gen 2468
mp 2432 2438 2469
mp 57 2428 2470
intro 2471
= 555 1
+ 2293 1
+ 2192 5
= 2475 1
= 2475 13
refl 2474
law 2478
subst 2477 2293 0 2304 2479
subst 2476 2 1 2130 2480
mulS 1 0
law 2482
subst 2473 2474 1 2481 2483
gen 2484
mp 54 2472 2485
intro 2486
* 0 157
= 2488 0
imp 49 2489
all 2490
= 185 0
ind 49
mp 2492 2493 676
* 0 6
= 2495 1
+ 48 0
+ 2297 0
= 2498 1
add0 48
law 2500
subst 2499 48 0 303 2501
mulS 0 1
law 2503
subst 2496 2497 0 2502 2504
intro 2505
gen 2506
mp 2491 2494 2507
mp 50 2487 2508
intro 2509
= 107 25
= 106 17
imp 2511 2512
= 122 8
= 121 5
imp 2514 2515
all 2516
spec 40 17 303
spec 2517 5 2518
spec 2513 1 2519
= 1179 1
= 1547 1
spec 14 5 958
subst 2522 13 8 2523 303
subst 2521 42 8 2524 1590
mp 36 2520 2525
intro 2526
gen 2527
gen 2528
gen 2529
mp 47 2510 2530
intro 2531
+ 17 157
= 2533 1429
imp 2534 37
imp 38 2535
all 2536
= 965 963
imp 2538 98
ind 38
subst 2110 963 1 969 303
subst 1089 965 1 2541 1452
intro 2542
mp 2539 2540 2543
= 1542 9
inj 25 8
law 2546
+ 106 6
= 2548 1
subst 2549 1429 9 2276 303
= 1 2548
addS 17 1
law 2552
refl 2533
law 2554
subst 2551 2533 1542 2553 2555
subst 1545 2533 9 2550 2556
mp 2545 2547 2557
mp 36 303 2558
intro 2559
intro 2560
gen 2561
mp 2537 2544 2562
gen 2563
gen 2564
mp 41 2532 2565
intro 2566
+ 106 18
= 2568 1
+ 2143 5
= 2570 1
+ 2062 1
+ 17 106
+ 2573 1
+ 17 107
= 2574 2575
spec 2048 17 2049
spec 2576 1 2577
= 2570 13
spec 1558 5 1559
refl 19
law 2581
subst 2579 18 2062 2580 2582
subst 2571 2572 31 2578 2583
= 1 2570
+ 2143 1
+ 106 25
= 2586 2587
= 2022 2006
all 2589
spec 23 17 303
spec 2590 5 2591
spec 2588 1 2592
subst 2585 19 20 2593 2582
subst 2569 19 31 2584 2594
gen 2595
gen 2596
gen 2597
mp 35 2567 2598
intro 2599
+ 17 13
+ 1179 17
= 1 2602
spec 2590 1 2591
spec 2047 5 2604
refl 26
law 2606
subst 2603 26 2601 2605 2607
= 2568 107
refl 20
law 2610
subst 2609 8 13 1463 2611
subst 2569 2601 26 2608 2612
subst 2571 20 26 2613 2593
gen 2614
gen 2615
gen 2616
mp 30 2600 2617
intro 2618
+ 18 157
+ 17 1429
= 2620 2621
imp 21 2622
all 2623
+ 8 0
+ 5 963
= 2625 2626
ind 21
+ 18 0
= 2629 1
= 18 25
= 1 965
refl 963
law 2633
subst 2632 963 1 969 2634
refl 8
law 2636
subst 2631 1 963 2635 2637
add0 8
law 2639
subst 2630 8 2626 2638 2640
mp 2627 2628 2641
+ 2143 6
= 2643 1
s 19
s 2570
= 2646 1
s 20
s 2568
= 2649 1
+ 17 9
+ 106 2227
= 2652 107
= 1 1443
subst 2654 1429 9 2276 1511
refl 2651
law 2656
subst 2653 9 1429 2655 2657
= 1 2652
addS 17 8
law 2660
subst 2659 2651 2648 2661 2657
subst 2650 2651 2621 2658 2662
= 2646 157
refl 2645
law 2665
subst 2664 19 20 303 2666
subst 2647 2648 2621 2663 2667
addS 18 1
law 2669
subst 2644 2645 2621 2668 2670
intro 2671
gen 2672
mp 2624 2642 2673
gen 2674
gen 2675
mp 24 2619 2676
intro 2677
+ 157 5
= 1429 2679
imp 14 2680
all 2681
= 963 2
ind 14
+ 0 5
= 1 2685
refl 2
law 2687
subst 2686 2 1 2130 2688
subst 2108 1 2 2689 969
mp 2683 2684 2690
= 2227 1
s 13
+ 6 17
= 1 2694
spec 11 1 303
spec 10 5 2696
refl 2679
law 2698
subst 2695 2679 2693 2697 2699
= 2227 157
refl 9
law 2702
subst 2701 8 13 303 2703
subst 2692 2693 2679 2700 2704
subst 1444 9 2679 2705 2276
intro 2706
gen 2707
mp 2682 2691 2708
gen 2709
mp 16 2678 2710
intro 2711
+ 6 157
s 1429
= 2713 2714
imp 10 2715
all 2716
+ 157 0
= 2718 964
ind 10
+ 6 0
= 2721 1
subst 1395 1 963 2635 1418
add0 157
law 2724
subst 2722 157 964 2723 2725
mp 2719 2720 2726
+ 140 6
= 2728 1
s 7
s 1445
= 2731 1
s 9
s 2227
= 2734 157
refl 2733
law 2736
subst 2735 9 1429 2655 2737
= 2731 157
refl 2730
law 2740
subst 2739 7 9 303 2741
subst 2732 2733 2714 2738 2742
addS 6 1
law 2744
subst 2729 2730 2714 2743 2745
intro 2746
gen 2747
mp 2717 2727 2748
gen 2749
mp 12 2712 2750
intro 2751
+ 0 157
= 2753 157
imp 3 2754
all 2755
= 1107 0
ind 3
mp 2757 2758 1109
+ 0 6
= 2760 1
s 2
s 2685
= 2763 157
refl 2762
law 2765
subst 2764 2 1 303 2766
addS 0 1
law 2768
subst 2761 2762 157 2767 2769
intro 2770
gen 2771
mp 2756 2759 2772
mp 4 2752 2773"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) :=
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
