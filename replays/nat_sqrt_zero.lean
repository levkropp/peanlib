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
z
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
= 2 4
imp 20 21
all 22"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
s 17
+ 127 1
= 128 6
imp 129 80
all 130
imp 131 80
imp 89 132
all 133
all 134
= 7 5
imp 136 80
all 137
imp 138 80
imp 139 80
all 140
= 1 0
imp 142 80
s 1
= 5 144
imp 145 80
all 146
imp 147 80
imp 143 148
all 149
imp 89 80
= 8 17
imp 152 80
all 153
imp 154 80
imp 151 155
all 156
all 157
imp 85 80
= 128 5
imp 160 80
all 161
imp 162 80
imp 159 163
imp 89 164
all 165
all 166
imp 155 85
imp 89 168
all 169
all 170
= 7 17
imp 172 80
all 173
imp 174 80
imp 151 175
all 176
all 177
imp 163 80
imp 179 155
all 180
all 181
* 17 17
+ 183 1
= 184 93
imp 185 80
all 186
imp 187 80
* 5 5
+ 189 1
= 190 93
imp 191 80
all 192
imp 193 80
s 93
+ 195 1
* 6 6
= 196 197
imp 198 80
all 199
imp 200 80
imp 201 80
imp 194 202
imp 203 80
imp 204 89
imp 188 205
all 206
all 207
all 208
* 127 127
= 196 210
imp 211 80
all 212
imp 213 80
imp 214 80
imp 188 215
imp 216 80
imp 204 85
imp 217 218
all 219
all 220
all 221
* 0 0
+ 223 1
= 224 0
imp 225 80
all 226
imp 227 80
+ 51 1
* 51 51
= 229 230
imp 231 80
all 232
imp 233 80
imp 234 80
imp 228 235
imp 236 80
= 190 0
imp 238 80
all 239
imp 240 80
= 229 197
imp 242 80
all 243
imp 244 80
imp 245 80
imp 241 246
imp 247 80
= 184 0
imp 249 80
all 250
imp 251 80
= 229 210
imp 253 80
all 254
imp 255 80
imp 256 80
imp 252 257
imp 258 80
imp 248 85
imp 259 260
all 261
hyp
spec 221 0 263
spec 262 1 264
spec 261 0 265
mp 248 266 263
mp 237 267 263
intro 268
gen 269
intro 270
+ 223 0
= 272 0
spec 226 0 263
= 272 1
+ 0 0
add0 0
law 277
+ 1 0
= 272 279
mul0 0
law 281
refl 272
law 283
subst 280 223 0 282 284
subst 275 276 0 278 285
mp 273 274 286
intro 287
mp 228 263 288
+ 51 0
= 290 230
spec 232 0 263
= 290 1
= 1 230
spec 53 51 263
refl 230
law 296
subst 294 230 51 295 297
add0 51
law 299
subst 293 51 230 298 300
mp 291 292 301
intro 302
mp 234 289 303
intro 304
mp 237 271 305
intro 306
= 8 93
imp 308 80
all 309
imp 310 80
= 17 1
imp 311 312
imp 102 313
spec 170 5 263
spec 314 1 315
* 93 93
+ 317 1
= 318 108
imp 319 80
all 320
imp 321 80
= 190 108
imp 323 80
all 324
imp 325 80
s 108
+ 327 1
= 328 197
imp 329 80
all 330
imp 331 80
imp 332 80
imp 326 333
imp 334 80
imp 335 102
imp 322 336
v n5
= 184 338
imp 339 80
all 340
imp 341 80
= 190 338
imp 343 80
all 344
imp 345 80
s 338
+ 347 1
= 348 197
imp 349 80
all 350
imp 351 80
imp 352 80
imp 346 353
imp 354 80
imp 355 89
imp 342 356
all 357
spec 208 17 263
spec 358 5 359
spec 337 1 360
mp 188 263 263
intro 362
intro 363
mp 216 263 364
intro 365
dne 366
mp 188 361 367
mp 204 368 263
mp 89 316 369
= 184 108
imp 371 80
all 372
imp 373 80
imp 335 89
imp 374 375
spec 358 1 359
spec 376 5 377
mp 194 263 263
intro 379
intro 380
mp 203 263 381
intro 382
dne 383
mp 194 378 384
mp 217 385 263
mp 155 370 386
intro 387
intro 388
gen 389
gen 390
gen 391
mp 222 307 392
intro 393
imp 175 80
spec 181 1 263
spec 180 5 396
= 196 93
imp 398 80
all 399
imp 400 80
spec 140 17 263
+ 197 1
= 403 93
imp 404 80
all 405
imp 406 80
= 328 210
imp 408 80
all 409
imp 410 80
+ 210 1
= 412 5
imp 413 80
all 414
imp 415 80
= 328 5
imp 417 80
all 418
imp 419 80
imp 416 420
imp 411 421
= 348 17
imp 423 80
all 424
imp 425 80
= 348 5
imp 427 80
all 428
imp 429 80
imp 89 430
imp 426 431
all 432
* 144 144
spec 106 127 263
spec 433 434 435
spec 422 17 436
mp 201 263 263
intro 438
intro 439
mp 203 263 440
intro 441
dne 442
mp 201 437 443
= 403 183
imp 445 80
all 446
imp 447 80
= 412 317
imp 449 80
all 450
imp 451 80
= 318 5
imp 453 80
all 454
imp 455 80
imp 456 416
imp 452 457
* 195 195
+ 459 1
= 460 17
imp 461 80
all 462
imp 463 80
= 460 5
imp 465 80
all 466
imp 467 80
imp 89 468
imp 464 469
all 470
spec 106 434 263
spec 471 189 472
spec 458 17 473
= 128 93
imp 475 80
all 476
imp 477 80
= 412 116
imp 479 80
all 480
imp 481 80
imp 163 482
imp 478 483
= 196 108
imp 485 80
all 486
imp 487 80
* 195 17
+ 489 1
* 108 5
= 490 491
imp 492 80
all 493
imp 494 80
imp 89 495
imp 488 496
all 497
= 328 93
imp 499 80
all 500
imp 501 80
* 327 17
+ 503 1
= 504 116
imp 505 80
all 506
imp 507 80
imp 89 508
imp 502 509
all 510
all 511
spec 125 144 263
spec 512 5 513
spec 498 144 514
spec 484 5 515
mp 175 516 263
mp 175 517 263
mp 448 474 518
mp 188 519 263
mp 407 444 520
mp 401 402 521
intro 522
mp 395 397 523
intro 524
intro 525
gen 526
gen 527
gen 528
mp 209 394 529
intro 530
imp 155 80
spec 177 1 263
spec 176 5 533
mp 532 534 263
mp 163 263 535
intro 536
dne 537
intro 538
gen 539
gen 540
mp 182 531 541
intro 542
= 1 5
imp 544 80
spec 166 1 263
spec 165 5 546
imp 102 80
imp 548 311
spec 157 5 263
spec 549 1 550
mp 151 551 263
mp 155 547 552
imp 312 102
spec 91 5 263
spec 554 1 555
refl 1
law 557
subst 544 1 5 263 558
mp 85 556 559
mp 89 263 560
intro 561
mp 545 553 562
intro 563
gen 564
gen 565
mp 178 543 566
intro 567
= 128 17
imp 569 80
all 570
imp 571 80
spec 140 5 263
= 196 17
imp 574 80
all 575
imp 576 80
= 196 5
imp 578 80
all 579
imp 580 80
imp 89 581
imp 577 582
= 328 17
imp 584 80
all 585
imp 586 80
imp 89 420
imp 587 588
all 589
spec 106 6 263
spec 590 1 591
spec 583 5 592
imp 312 80
imp 594 581
imp 102 595
spec 166 5 263
spec 596 1 597
mp 89 598 263
mp 159 599 263
mp 163 593 600
mp 155 601 263
mp 572 573 602
intro 603
dne 604
intro 605
intro 606
gen 607
gen 608
mp 171 568 609
intro 610
spec 149 1 263
mp 143 612 263
spec 500 1 263
+ 327 5
= 615 1
+ 93 5
= 1 93
+ 108 17
= 1 619
refl 617
law 621
subst 620 617 17 263 622
refl 17
law 624
subst 618 17 617 623 625
= 615 109
= 1 17
refl 5
law 629
subst 628 5 144 263 630
+ 1 93
+ 51 632
+ 93 144
+ 108 6
= 1 635
= 635 1
+ 93 229
+ 51 5
+ 108 639
= 640 1
+ 51 94
+ 108 5
+ 51 643
= 644 229
+ 1 108
= 109 646
spec 15 93 263
spec 647 1 648
refl 642
law 650
subst 645 94 632 649 651
+ 108 229
+ 51 109
= 653 654
+ 338 8
+ 338 1
+ 5 657
= 656 658
all 659
spec 34 93 263
spec 660 51 661
spec 655 1 662
subst 641 642 633 652 663
= 635 109
= 6 1
+ 1 51
spec 15 1 263
spec 14 51 668
+ 5 51
= 1 670
= 670 1
s 279
+ 5 0
s 674
= 675 144
add0 1
law 677
refl 673
law 679
subst 676 279 1 678 680
addS 1 0
law 682
subst 672 673 144 681 683
refl 667
law 685
subst 671 667 144 684 686
subst 666 667 229 669 687
refl 634
law 689
subst 665 144 229 688 690
subst 637 638 633 664 691
subst 636 634 633 692 690
+ 51 93
+ 694 1
+ 51 108
+ 696 5
= 697 1
+ 696 1
= 699 654
+ 639 1
+ 51 8
= 701 702
all 703
spec 23 51 263
spec 704 93 705
spec 700 1 706
subst 698 642 633 652 707
= 615 13
= 327 1
+ 93 51
spec 647 51 648
+ 108 51
= 1 713
= 713 1
+ 93 0
s 716
+ 108 0
s 718
= 719 144
add0 93
law 721
refl 717
law 723
subst 720 716 93 722 724
addS 93 0
law 726
subst 715 717 195 725 727
refl 711
law 729
subst 714 711 195 728 730
subst 710 711 694 712 731
refl 196
law 733
subst 709 195 694 732 734
subst 616 695 633 708 735
subst 616 633 634 693 736
subst 627 144 5 631 737
subst 616 617 17 626 738
mp 574 614 739
intro 740
mp 502 263 741
intro 742
gen 743
mp 147 613 744
intro 745
dne 746
mp 577 263 747
intro 748
= 93 1
= 93 94
subst 544 1 0 263 558
= 1 716
+ 17 0
add0 17
law 755
refl 754
law 757
subst 753 754 17 756 758
subst 751 0 1 752 759
subst 750 25 5 263 760
mp 37 263 761
intro 762
dne 763
mp 577 263 764
intro 765
mp 143 749 766
intro 767
dne 768
mp 577 263 769
intro 770
gen 771
mp 88 263 772
intro 773
dne 774
intro 775
intro 776
gen 777
gen 778
mp 167 611 779
intro 780
= 8 127
imp 782 80
all 783
imp 784 80
imp 179 785
all 786
imp 157 787
all 788
imp 83 80
= 8 0
imp 791 80
all 792
imp 793 80
imp 790 794
all 795
ind 157
spec 83 1 263
mp 83 263 798
intro 799
dne 800
intro 801
gen 802
mp 796 797 803
= 25 195
imp 805 80
all 806
imp 807 80
= 8 327
imp 809 80
all 810
imp 811 80
spec 134 1 263
spec 133 17 813
= 109 5
imp 815 80
all 816
imp 817 80
imp 818 80
= 8 108
imp 820 80
all 821
imp 822 80
imp 819 823
spec 824 1 263
= 328 6
imp 826 80
all 827
imp 828 80
imp 818 829
spec 134 17 263
spec 830 1 831
mp 102 832 263
subst 420 144 5 631 833
mp 577 263 834
intro 835
mp 548 825 836
mp 311 814 837
subst 812 144 5 631 838
mp 808 263 839
intro 840
gen 841
mp 147 613 842
intro 843
dne 844
mp 785 263 845
intro 846
= 8 195
imp 848 80
all 849
imp 850 80
spec 83 6 263
subst 851 0 1 752 852
mp 785 263 853
intro 854
mp 143 847 855
intro 856
dne 857
intro 858
gen 859
intro 860
gen 861
mp 789 804 862
mp 158 781 863
intro 864
= 144 0
imp 866 80
= 6 144
imp 868 80
all 869
imp 870 80
imp 867 871
imp 149 872
all 873
= 0 0
imp 875 80
= 0 144
imp 877 80
all 878
imp 879 80
imp 876 880
ind 149
refl 0
law 883
mp 875 263 884
intro 885
dne 886
intro 887
mp 881 882 888
= 144 144
spec 869 1 263
refl 144
law 892
mp 890 891 893
intro 894
intro 895
intro 896
gen 897
mp 874 889 898
mp 150 865 899
intro 900
nz 1
law 902
+ 5 144
= 904 674
+ 1 6
= 906 279
= 6 0
imp 907 908
+ 1 127
= 910 13
= 127 5
imp 911 912
all 913
spec 46 144 263
spec 914 0 915
spec 909 5 916
+ 17 6
= 918 1
+ 127 5
= 920 1
= 1 754
add0 5
law 923
refl 674
law 925
subst 922 674 5 924 926
subst 921 5 674 927 263
+ 51 13
= 1 920
+ 51 17
+ 931 5
= 932 1
+ 51 18
= 934 229
= 25 42
spec 15 5 263
spec 936 1 937
refl 702
law 939
subst 935 8 13 938 940
+ 931 1
+ 51 25
= 942 943
spec 704 5 705
spec 944 1 945
subst 933 702 929 941 946
= 920 13
= 127 1
spec 936 51 937
+ 17 51
= 1 951
= 951 1
s 754
= 954 144
refl 675
law 956
subst 955 674 5 924 957
addS 5 0
law 959
subst 953 675 6 958 960
refl 670
law 962
subst 952 670 6 961 963
subst 949 670 639 950 964
refl 7
law 966
subst 948 6 639 965 967
subst 921 701 929 947 968
subst 930 7 929 969 967
+ 5 229
+ 17 639
= 972 1
+ 17 229
= 974 943
+ 93 8
+ 5 94
= 976 977
all 978
spec 34 5 263
spec 979 51 980
spec 975 1 981
subst 973 702 929 941 982
= 918 25
refl 904
law 985
subst 984 144 229 688 986
subst 919 971 929 983 987
subst 919 929 7 970 988
subst 919 7 674 928 989
mp 905 917 990
mp 866 903 991
mp 80 263 992
intro 993
gen 994
mp 138 263 995
intro 996
dne 997
intro 998
gen 999
mp 141 901 1000
intro 1001
= 196 127
imp 1003 80
all 1004
imp 1005 80
spec 1004 1 263
+ 195 5
= 1008 144
= 1 617
refl 25
law 1011
subst 1010 25 5 263 1012
subst 628 5 25 1013 630
= 1008 1
+ 51 42
s 25
s 617
= 1 1018
= 1018 1
+ 42 51
+ 5 93
+ 1022 51
= 1023 1
+ 1 931
= 971 702
spec 34 1 263
spec 33 51 1027
spec 1026 17 1028
+ 1 951
+ 5 711
= 1031 8
= 94 632
spec 15 17 263
spec 1033 51 1034
refl 1030
law 1036
subst 1032 951 931 1035 1037
+ 1022 1
= 1039 977
spec 23 1 263
spec 22 17 1041
spec 1040 51 1042
subst 1024 1030 1025 1038 1043
subst 1024 1025 1016 1029 1044
s 42
= 1 1023
+ 42 0
s 1048
+ 1022 0
s 1050
= 1051 144
add0 42
law 1053
refl 1049
law 1055
subst 1052 1048 42 1054 1056
addS 42 0
law 1058
subst 1024 1049 1046 1057 1059
refl 1021
law 1061
subst 1047 1021 1046 1060 1062
= 1018 144
spec 1033 1 1034
refl 1017
law 1066
subst 1064 25 42 1065 1067
subst 1020 1046 1021 1063 1068
subst 1020 1021 1016 1045 1069
subst 1019 1017 1016 1070 1067
+ 694 5
= 1072 1
+ 51 617
= 1074 229
refl 943
law 1076
subst 1075 25 42 1065 1077
= 695 642
spec 704 17 705
spec 1079 1 1080
subst 1073 943 1016 1078 1081
= 1008 13
= 195 1
= 1 711
= 711 1
= 717 144
refl 954
law 1088
subst 1087 754 17 756 1089
addS 17 0
law 1091
subst 1086 954 127 1090 1092
refl 951
law 1094
subst 1085 951 127 1093 1095
subst 1084 951 931 1035 1096
refl 128
law 1098
subst 1083 127 931 1097 1099
subst 1015 942 1016 1082 1100
subst 1015 1016 1017 1071 1101
subst 1009 25 5 1014 1102
mp 129 1007 1103
intro 1104
mp 1006 263 1105
intro 1106
gen 1107
mp 88 263 1108
intro 1109
dne 1110
intro 1111
gen 1112
gen 1113
mp 135 1002 1114
intro 1115
* 338 93
+ 1117 1
= 1118 114
imp 1119 80
all 1120
imp 1121 80
v n6
* 1123 108
+ 1124 1
= 1125 1117
imp 1126 80
all 1127
imp 1128 80
* 5 93
* 108 1
+ 1130 1131
+ 1117 1132
= 1133 114
spec 1127 1132 263
* 17 108
+ 1136 61
+ 1124 1137
* 1 93
= 1138 1139
+ 338 5
= 1 338
+ 1123 17
= 1 1143
refl 1141
law 1145
subst 1144 1141 108 263 1146
refl 108
law 1148
subst 1142 108 1141 1147 1149
* 1143 5
+ 1136 1151
+ 1124 1152
* 1143 1
= 1153 1154
= 1 643
refl 94
law 1157
subst 1156 94 17 263 1158
subst 618 17 94 1159 625
= 1153 1
* 1 338
* 93 338
+ 1130 1163
+ 1162 1164
+ 61 1165
* 1141 94
* 1143 643
= 1 1168
= 1168 1
+ 5 338
* 1171 632
+ 17 1123
+ 5 108
* 1173 1174
= 1175 1
+ 61 1130
+ 1162 1163
+ 1177 1178
* 5 17
+ 1180 1136
* 5 1123
* 108 1123
+ 1182 1183
+ 1181 1184
= 1185 1
+ 1130 1178
+ 61 1187
+ 1136 1184
+ 1180 1189
+ 1180 1
= 1190 1191
+ 1182 1
+ 1136 1193
+ 1136 1
+ 1182 1195
= 1194 1196
+ 1163 8
+ 1163 1
+ 5 1199
= 1198 1200
all 1201
spec 34 1130 263
spec 1202 1162 1203
spec 1197 1163 1204
refl 1188
law 1206
subst 1192 1187 1165 1205 1207
+ 1181 1
+ 1180 1195
= 1209 1210
* 17 93
+ 1212 5
+ 1213 1
+ 1212 8
= 1214 1215
all 1216
spec 23 61 263
spec 1217 1130 1218
spec 1211 1178 1219
subst 1186 1188 1166 1208 1220
* 5 632
* 338 632
+ 1222 1223
* 17 1174
* 1123 1174
+ 1225 1226
= 1227 1
+ 1177 1223
+ 1181 1226
= 1230 1209
= 1226 1
* 338 1
+ 1233 1117
* 1123 5
+ 1235 1124
= 1236 1
+ 1162 1117
+ 1182 1124
= 1239 1193
* 1123 1
* 1 1123
= 1241 1242
spec 63 338 263
spec 1243 93 1244
refl 1238
law 1246
subst 1240 1117 1163 1245 1247
+ 1 1124
= 1236 1249
spec 1243 1 1244
refl 1234
law 1252
subst 1250 1233 1162 1251 1253
subst 1237 1238 1178 1248 1254
* 1123 8
+ 1235 1241
= 1256 1257
v n7
* 1259 8
* 1259 5
* 1259 1
+ 1261 1262
= 1260 1263
all 1264
spec 71 338 263
spec 1265 1 1266
spec 1258 93 1267
subst 1232 1234 1178 1255 1268
refl 1229
law 1270
subst 1231 1223 1178 1269 1271
+ 1 1226
= 1227 1273
= 1225 1
+ 56 1130
+ 66 1136
+ 1 1136
= 1277 1278
* 1 17
= 67 1280
spec 63 5 263
spec 1281 1 1282
refl 1276
law 1284
subst 1279 56 61 1283 1285
* 93 8
* 93 1
+ 116 1288
= 1287 1289
all 1290
spec 71 5 263
spec 1291 1 1292
spec 69 93 1293
subst 1275 1276 1177 1286 1294
refl 1224
law 1296
subst 1274 1222 1177 1295 1297
subst 1228 1229 1179 1272 1298
* 1173 1
+ 67 1241
= 1300 1301
* 617 1
+ 1288 56
= 1303 1304
all 1305
spec 77 5 263
spec 1306 338 1307
spec 1302 632 1308
subst 1176 1224 1179 1299 1309
subst 1176 1179 1166 1221 1310
* 1171 94
* 1173 643
= 1313 1300
refl 1312
law 1315
subst 1314 94 632 649 1316
* 1 643
= 1168 1318
+ 1123 1
+ 1 1123
= 1320 1321
spec 15 338 263
spec 1322 5 1323
refl 1167
law 1325
subst 1319 1141 1171 1324 1326
subst 1170 1312 1172 1317 1327
subst 1170 1172 1166 1311 1328
subst 1169 1167 1166 1329 1326
+ 1162 1130
+ 61 1331
+ 1163 1332
+ 1182 1136
+ 1180 1334
+ 1183 1335
= 1336 1
+ 1163 1331
+ 61 1338
+ 1183 1334
+ 1180 1340
= 1341 1191
= 1340 1
+ 1163 1130
+ 1162 1344
+ 1183 1136
+ 1182 1346
= 1347 1193
+ 1183 1
+ 1 1183
= 1349 1350
spec 15 1163 263
spec 1351 1130 1352
refl 1345
law 1354
subst 1348 1344 1164 1353 1355
+ 1183 1193
+ 1182 1349
= 1357 1358
* 338 1259
+ 1360 8
+ 1360 1
+ 5 1362
= 1361 1363
all 1364
spec 34 1163 263
spec 1365 1162 1366
spec 1359 1130 1367
subst 1343 1345 1165 1356 1368
refl 1339
law 1370
subst 1342 1338 1165 1369 1371
+ 1183 1191
+ 1180 1349
= 1373 1374
spec 1365 61 1366
spec 1375 1331 1376
subst 1337 1339 1166 1372 1377
* 1141 1
+ 1130 1379
+ 1163 1380
+ 1183 1152
= 1382 1349
= 1152 1
+ 61 1162
+ 1130 1385
+ 1180 1182
+ 1136 1387
= 1388 1
+ 1130 1162
+ 61 1390
+ 1136 1182
+ 1180 1392
= 1393 1191
= 1195 1278
spec 15 1130 263
spec 1395 1162 1396
refl 1391
law 1398
subst 1394 1390 1331 1397 1399
+ 1136 1191
= 1401 1210
spec 1202 61 1203
spec 1402 1162 1403
subst 1389 1391 1332 1400 1404
= 1152 1195
= 1151 1
* 1171 1
* 1173 5
= 1409 1
+ 56 1233
+ 66 1235
= 1412 1
+ 61 1233
+ 1180 1235
= 1415 1191
refl 1414
law 1417
subst 1416 1233 1162 1251 1418
+ 1 1235
= 1412 1420
refl 1411
law 1422
subst 1421 56 61 1283 1423
subst 1413 1414 1385 1419 1424
spec 1302 1 1308
subst 1410 1411 1385 1425 1426
= 1151 61
refl 1379
law 1429
subst 1428 1141 1171 1324 1430
subst 1407 1408 1385 1427 1431
refl 1380
law 1433
subst 1406 1379 1385 1432 1434
subst 1384 1386 1332 1405 1435
refl 1381
law 1437
subst 1383 1380 1332 1436 1438
+ 1 1152
= 1153 1440
+ 1117 1380
refl 1442
law 1443
subst 1441 1117 1163 1245 1444
subst 1161 1381 1333 1439 1445
subst 1161 1333 1166 1378 1446
subst 1161 1166 1167 1330 1447
subst 1155 94 17 1160 1448
subst 1140 1141 108 1150 1449
mp 1134 1135 1450
intro 1451
mp 1129 263 1452
intro 1453
gen 1454
mp 97 263 1455
intro 1456
dne 1457
mp 1122 263 1458
intro 1459
gen 1460
mp 112 263 1461
intro 1462
dne 1463
intro 1464
intro 1465
gen 1466
gen 1467
gen 1468
gen 1469
mp 126 1116 1470
intro 1471
= 109 17
imp 1473 80
all 1474
imp 1475 80
= 657 93
imp 1477 80
all 1478
imp 1479 80
+ 108 8
= 1481 17
spec 1478 8 263
+ 338 18
= 1484 1
= 1484 13
= 1 108
+ 338 17
= 1 1488
refl 643
law 1490
subst 1489 643 93 263 1491
refl 93
law 1493
subst 1487 93 643 1492 1494
+ 1 1174
+ 643 1
+ 1488 5
= 1 1498
= 1498 1
+ 1174 1
+ 17 338
+ 1502 5
= 1503 1
+ 5 646
spec 979 1 980
spec 32 108 1506
+ 5 109
+ 17 1141
= 1509 25
+ 1 338
= 657 1511
spec 15 108 263
spec 1512 1 1513
refl 1508
law 1515
subst 1510 109 646 1514 1516
+ 1502 1
+ 17 657
= 1518 1519
+ 617 1
= 1521 976
all 1522
spec 23 5 263
spec 1523 108 1524
spec 1520 1 1525
subst 1504 1508 1505 1517 1526
subst 1504 1505 1496 1507 1527
= 1498 13
spec 1512 5 1513
refl 1497
law 1531
subst 1529 643 1174 1530 1532
subst 1500 1501 1496 1528 1533
subst 1499 1497 1496 1534 1532
+ 108 13
+ 5 17
+ 338 1537
= 1538 1
+ 1 643
+ 5 1488
= 1541 8
refl 1540
law 1543
subst 1542 643 1174 1530 1544
+ 1123 8
+ 5 1320
= 1546 1547
all 1548
spec 34 108 263
spec 1549 1 1550
spec 659 5 1551
subst 1539 1540 1496 1545 1552
= 1484 657
refl 1481
law 1555
subst 1554 8 13 938 1556
subst 1485 1536 1496 1553 1557
subst 1485 1496 1497 1535 1558
subst 1486 643 93 1495 1559
subst 1485 94 17 1160 1560
mp 1482 1483 1561
intro 1562
mp 1480 263 1563
intro 1564
gen 1565
mp 97 263 1566
intro 1567
dne 1568
mp 1476 263 1569
intro 1570
gen 1571
mp 97 263 1572
intro 1573
dne 1574
intro 1575
intro 1576
gen 1577
gen 1578
gen 1579
mp 107 1472 1580
intro 1581
= 674 1
spec 87 0 263
= 754 1
subst 1585 5 1 263 924
mp 1583 1584 1586
intro 1587
intro 1588
gen 1589
gen 1590
mp 92 1582 1591
intro 1592
spec 81 1 263
spec 3 1 263
mp 3 1594 1595
intro 1596
gen 1597
mp 84 1593 1598
intro 1599
+ 93 17
* 1601 5
= 1602 1
* 1 18
* 5 1601
= 1605 1
+ 1280 61
+ 1130 1180
= 1608 1
+ 67 61
+ 116 1180
+ 116 1
= 1611 1612
spec 63 1 263
spec 62 5 1614
refl 1610
law 1616
subst 1613 61 56 1615 1617
+ 1 1180
= 1608 1619
spec 62 17 1614
refl 1607
law 1622
subst 1620 1280 67 1621 1623
subst 1609 1610 74 1618 1624
* 5 94
+ 1130 56
= 1626 1627
spec 71 1 263
spec 70 17 1629
spec 1628 5 1630
subst 1606 1607 74 1625 1631
* 1601 1
* 1 1601
= 1633 1634
spec 63 18 263
spec 1635 1 1636
subst 1603 1604 74 1632 1637
gen 1638
gen 1639
gen 1640
mp 78 1600 1641
intro 1642
* 17 904
* 17 144
+ 66 1645
= 1644 1646
imp 69 1647
all 1648
* 5 279
* 5 0
+ 56 1651
= 1650 1652
ind 69
* 17 674
= 1655 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1659 1660
* 17 0
= 1 1662
mul0 5
law 1664
refl 1651
law 1666
subst 1663 1651 0 1665 1667
refl 1658
law 1669
subst 1661 0 1651 1668 1670
= 1 1659
add0 56
law 1673
subst 1672 1658 56 1674 1670
subst 1657 1658 1652 1671 1675
= 1655 67
refl 1650
law 1678
subst 1677 279 1 678 1679
subst 1656 56 1652 1676 1680
mp 1653 1654 1681
* 93 918
= 1683 1
* 17 9
s 18
* 93 1686
= 1687 1
+ 65 17
* 93 18
+ 1690 93
= 1691 1
+ 68 17
* 93 17
+ 1694 116
+ 1695 93
= 1696 1
+ 67 17
+ 66 1698
+ 116 93
+ 1694 1700
+ 1694 1
= 1701 1702
* 93 6
= 1 1704
mulS 17 1
law 1706
refl 1645
law 1708
subst 1705 1645 1698 1707 1709
refl 1699
law 1711
subst 1703 1698 1645 1710 1712
+ 1695 1
+ 1694 1612
= 1714 1715
* 108 93
+ 1717 5
+ 1718 1
+ 1717 8
= 1719 1720
all 1721
spec 23 66 263
spec 1722 67 1723
spec 1716 17 1724
subst 1697 1699 1646 1713 1725
= 1691 632
refl 1689
law 1728
subst 1727 65 68 263 1729
subst 1692 1693 1646 1726 1730
mulS 17 8
law 1732
subst 1688 1689 1646 1731 1733
= 1683 1288
addS 5 1
law 1736
refl 1644
law 1738
subst 1735 904 9 1737 1739
subst 1684 1685 1646 1734 1740
intro 1741
gen 1742
mp 1649 1682 1743
gen 1744
gen 1745
mp 72 1643 1746
intro 1747
* 5 144
* 144 5
= 1749 1750
imp 62 1751
all 1752
* 1 0
= 1754 48
ind 62
= 1651 1
* 0 5
= 1 1758
spec 49 1 263
refl 48
law 1761
subst 1759 48 0 1760 1762
mul0 1
law 1764
subst 1757 0 48 1763 1765
mp 1755 1756 1766
* 17 6
= 1768 1
+ 56 5
+ 66 17
= 1771 1
+ 61 5
* 6 17
= 1 1774
spec 59 1 263
spec 58 5 1776
refl 1750
law 1778
subst 1775 1750 1773 1777 1779
= 1771 42
refl 1770
law 1782
subst 1781 56 61 263 1783
subst 1772 1773 1750 1780 1784
mulS 5 1
law 1786
subst 1769 1770 1750 1785 1787
intro 1788
gen 1789
mp 1753 1767 1790
gen 1791
mp 64 1748 1792
intro 1793
* 6 144
+ 1749 144
= 1795 1796
imp 58 1797
all 1798
* 144 0
+ 1754 0
= 1800 1801
ind 58
* 6 0
= 1804 1
= 0 1
+ 1651 0
= 1 1807
add0 1754
law 1809
refl 1801
law 1811
subst 1808 1801 1754 1810 1812
= 1 1651
refl 1754
law 1815
subst 1814 1754 0 1765 1816
subst 1806 1754 1801 1813 1817
mul0 144
law 1819
subst 1805 0 1801 1818 1820
mp 1802 1803 1821
* 127 6
= 1823 1
+ 55 6
* 127 5
+ 1826 127
= 1827 1
+ 57 6
+ 66 5
+ 1830 127
= 1831 1
+ 57 5
s 1833
+ 1830 17
s 1835
= 1836 1
+ 1770 1
s 1838
+ 1771 5
s 1840
= 1841 1
+ 1770 144
+ 1771 6
= 1844 906
= 1 1768
refl 1749
law 1847
subst 1846 1749 1770 1787 1848
refl 1843
law 1850
subst 1845 1770 1749 1849 1851
= 1 1844
addS 1770 1
law 1854
subst 1853 1843 1839 1855 1851
subst 1842 1843 1796 1852 1856
= 1836 144
+ 1830 1
+ 1660 5
= 1859 1860
+ 1694 5
+ 1862 1
+ 1702 5
= 1863 1864
all 1865
spec 29 56 263
spec 1866 1 1867
spec 1861 5 1868
refl 1834
law 1870
subst 1858 1833 1838 1869 1871
subst 1837 1839 1796 1857 1872
addS 57 5
law 1874
subst 1832 1834 1796 1873 1875
= 1827 910
refl 1825
law 1878
subst 1877 55 57 263 1879
subst 1828 1829 1796 1876 1880
mulS 6 1
law 1882
subst 1824 1825 1796 1881 1883
intro 1884
gen 1885
mp 1799 1822 1886
gen 1887
mp 60 1794 1888
intro 1889
* 51 144
= 1891 144
imp 53 1892
all 1893
* 51 0
= 1895 0
ind 53
mul0 51
law 1898
mp 1896 1897 1899
* 51 6
= 1901 1
+ 52 51
* 51 5
+ 1904 51
= 1905 1
+ 52 0
s 1907
+ 1904 0
s 1909
= 1910 1
s 52
s 1904
= 1913 144
refl 1912
law 1915
subst 1914 52 1 263 1916
= 1910 144
add0 52
law 1919
refl 1908
law 1921
subst 1918 1907 52 1920 1922
subst 1911 1912 144 1917 1923
addS 52 0
law 1925
subst 1906 1908 144 1924 1926
mulS 51 1
law 1928
subst 1902 1903 144 1927 1929
intro 1930
gen 1931
mp 1894 1900 1932
mp 54 1890 1933
intro 1934
* 0 144
= 1936 0
imp 49 1937
all 1938
= 223 0
ind 49
mp 1940 1941 282
* 0 6
= 1943 1
+ 48 0
+ 1758 0
= 1946 1
add0 48
law 1948
subst 1947 48 0 263 1949
mulS 0 1
law 1951
subst 1944 1945 0 1950 1952
intro 1953
gen 1954
mp 1939 1942 1955
mp 50 1935 1956
intro 1957
= 94 25
= 93 17
imp 1959 1960
= 109 8
= 108 5
imp 1962 1963
all 1964
spec 40 17 263
spec 1965 5 1966
spec 1961 1 1967
= 617 1
= 1022 1
spec 14 5 668
subst 1970 13 8 1971 263
subst 1969 42 8 1972 1065
mp 36 1968 1973
intro 1974
gen 1975
gen 1976
gen 1977
mp 47 1958 1978
intro 1979
+ 17 144
= 1981 904
imp 1982 37
imp 38 1983
all 1984
= 674 279
imp 1986 85
ind 38
subst 1585 279 1 678 263
subst 312 674 1 1989 927
intro 1990
mp 1987 1988 1991
= 1017 9
inj 25 8
law 1994
+ 93 6
= 1996 1
subst 1997 904 9 1737 263
= 1 1996
addS 17 1
law 2000
refl 1981
law 2002
subst 1999 1981 1017 2001 2003
subst 1020 1981 9 1998 2004
mp 1993 1995 2005
mp 36 263 2006
intro 2007
intro 2008
gen 2009
mp 1985 1992 2010
gen 2011
gen 2012
mp 41 1980 2013
intro 2014
+ 93 18
= 2016 1
+ 1601 5
= 2018 1
+ 1537 1
+ 17 93
+ 2021 1
+ 17 94
= 2022 2023
spec 1523 17 1524
spec 2024 1 2025
= 2018 13
spec 1033 5 1034
refl 19
law 2029
subst 2027 18 1537 2028 2030
subst 2019 2020 31 2026 2031
= 1 2018
+ 1601 1
+ 93 25
= 2034 2035
= 1497 1481
all 2037
spec 23 17 263
spec 2038 5 2039
spec 2036 1 2040
subst 2033 19 20 2041 2030
subst 2017 19 31 2032 2042
gen 2043
gen 2044
gen 2045
mp 35 2015 2046
intro 2047
+ 17 13
+ 617 17
= 1 2050
spec 2038 1 2039
spec 1522 5 2052
refl 26
law 2054
subst 2051 26 2049 2053 2055
= 2016 94
refl 20
law 2058
subst 2057 8 13 938 2059
subst 2017 2049 26 2056 2060
subst 2019 20 26 2061 2041
gen 2062
gen 2063
gen 2064
mp 30 2048 2065
intro 2066
+ 18 144
+ 17 904
= 2068 2069
imp 21 2070
all 2071
+ 8 0
+ 5 279
= 2073 2074
ind 21
+ 18 0
= 2077 1
= 18 25
= 1 674
refl 279
law 2081
subst 2080 279 1 678 2082
refl 8
law 2084
subst 2079 1 279 2083 2085
add0 8
law 2087
subst 2078 8 2074 2086 2088
mp 2075 2076 2089
+ 1601 6
= 2091 1
s 19
s 2018
= 2094 1
s 20
s 2016
= 2097 1
+ 17 9
+ 93 1686
= 2100 94
= 1 918
subst 2102 904 9 1737 986
refl 2099
law 2104
subst 2101 9 904 2103 2105
= 1 2100
addS 17 8
law 2108
subst 2107 2099 2096 2109 2105
subst 2098 2099 2069 2106 2110
= 2094 144
refl 2093
law 2113
subst 2112 19 20 263 2114
subst 2095 2096 2069 2111 2115
addS 18 1
law 2117
subst 2092 2093 2069 2116 2118
intro 2119
gen 2120
mp 2072 2090 2121
gen 2122
gen 2123
mp 24 2067 2124
intro 2125
+ 144 5
= 904 2127
imp 14 2128
all 2129
= 279 2
ind 14
+ 0 5
= 1 2133
refl 2
law 2135
subst 2134 2 1 1595 2136
subst 1583 1 2 2137 678
mp 2131 2132 2138
= 1686 1
s 13
+ 6 17
= 1 2142
spec 11 1 263
spec 10 5 2144
refl 2127
law 2146
subst 2143 2127 2141 2145 2147
= 1686 144
refl 9
law 2150
subst 2149 8 13 263 2151
subst 2140 2141 2127 2148 2152
subst 919 9 2127 2153 1737
intro 2154
gen 2155
mp 2130 2139 2156
gen 2157
mp 16 2126 2158
intro 2159
+ 6 144
s 904
= 2161 2162
imp 10 2163
all 2164
+ 144 0
= 2166 673
ind 10
+ 6 0
= 2169 1
subst 868 1 279 2083 893
add0 144
law 2172
subst 2170 144 673 2171 2173
mp 2167 2168 2174
+ 127 6
= 2176 1
s 7
s 920
= 2179 1
s 9
s 1686
= 2182 144
refl 2181
law 2184
subst 2183 9 904 2103 2185
= 2179 144
refl 2178
law 2188
subst 2187 7 9 263 2189
subst 2180 2181 2162 2186 2190
addS 6 1
law 2192
subst 2177 2178 2162 2191 2193
intro 2194
gen 2195
mp 2165 2175 2196
gen 2197
mp 12 2160 2198
intro 2199
+ 0 144
= 2201 144
imp 3 2202
all 2203
= 276 0
ind 3
mp 2205 2206 278
+ 0 6
= 2208 1
s 2
s 2133
= 2211 144
refl 2210
law 2213
subst 2212 2 1 263 2214
addS 0 1
law 2216
subst 2209 2210 144 2215 2217
intro 2218
gen 2219
mp 2204 2207 2220
mp 4 2200 2221"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((n0 * n0) + n1) = 0) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = ((Nat.succ n0) * (Nat.succ n0))) → False)) → False) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((n0 * n0) + n1) = 0)) ∧ (∃ n1 : Nat, (((Nat.succ 0) + n1) = ((Nat.succ n0) * (Nat.succ n0))))) → (n0 = 0))) :=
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
