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
  peanis_table% "v n4
v n0
+ 0 1
v n5
z
s 4
+ 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n3
v n2
+ 12 13
+ 0 5
= 14 15
imp 11 16
+ 6 1
= 18 0
imp 19 8
all 20
imp 21 8
= 13 4
imp 22 23
imp 24 8
imp 17 25
imp 26 8
s 5
+ 28 1
v n1
* 5 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
* 1 32
+ 37 5
= 13 38
imp 39 8
all 40
imp 41 8
imp 42 8
imp 36 43
imp 44 8
s 13
+ 46 1
v n10
= 47 48
imp 49 8
all 50
imp 51 8
s 30
+ 53 1
* 46 12
s 55
= 54 56
imp 57 8
all 58
imp 59 8
* 1 56
+ 61 30
= 0 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 60 67
imp 68 8
* 46 30
s 70
+ 71 1
s 46
* 73 12
s 74
= 72 75
imp 76 8
all 77
imp 78 8
* 1 75
+ 80 70
= 0 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 79 86
imp 87 8
imp 69 88
imp 52 89
all 90
all 91
s 0
+ 93 1
v n8
s 95
* 96 30
s 97
= 94 98
imp 99 8
all 100
imp 101 8
* 1 98
+ 103 0
= 13 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 102 109
imp 110 8
imp 111 8
imp 92 112
imp 113 8
imp 114 8
imp 45 115
imp 116 8
imp 117 8
all 118
imp 119 8
imp 120 8
all 121
imp 122 8
v n7
+ 124 5
s 125
+ 126 1
v n6
= 127 128
imp 129 8
all 130
imp 131 8
= 1 4
imp 132 133
+ 128 1
= 135 125
imp 136 8
all 137
imp 138 8
v n9
+ 140 12
+ 48 5
= 141 142
v n15
+ 144 5
= 47 145
imp 146 8
all 147
imp 148 8
imp 149 89
all 150
all 151
s 3
+ 153 1
v n13
+ 155 5
s 156
* 157 30
s 158
= 154 159
imp 160 8
all 161
imp 162 8
* 1 159
+ 164 3
= 13 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 152 173
imp 174 8
imp 175 8
imp 45 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
v n14
= 47 185
imp 186 8
all 187
imp 188 8
imp 189 89
all 190
all 191
v n12
s 193
* 194 30
s 195
= 94 196
imp 197 8
all 198
imp 199 8
* 1 196
+ 201 0
= 13 202
imp 203 8
all 204
imp 205 8
imp 206 8
imp 200 207
imp 208 8
imp 209 8
imp 192 210
imp 211 8
imp 212 8
imp 45 213
imp 214 8
imp 215 8
all 216
imp 217 8
imp 218 8
all 219
imp 220 8
= 47 95
imp 222 8
all 223
imp 224 8
imp 225 89
all 226
all 227
s 12
+ 229 1
s 128
* 231 30
s 232
= 230 233
imp 234 8
all 235
imp 236 8
* 1 233
+ 238 12
= 13 239
imp 240 8
all 241
imp 242 8
imp 243 8
imp 237 244
imp 245 8
imp 246 8
imp 228 247
imp 248 8
imp 249 8
imp 45 250
imp 251 8
imp 252 8
all 253
imp 254 8
imp 255 8
all 256
imp 257 8
* 30 1
* 259 0
= 260 13
imp 261 8
imp 258 262
imp 263 8
imp 264 8
imp 221 265
imp 266 8
imp 267 8
imp 184 268
imp 269 8
imp 270 8
imp 143 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 139 285
imp 286 8
imp 134 287
imp 288 8
= 12 259
imp 290 8
imp 289 291
imp 292 8
imp 293 8
imp 123 294
imp 295 8
imp 296 8
all 297
imp 298 8
imp 299 8
all 300
imp 301 8
s 124
+ 303 1
= 304 128
imp 305 8
all 306
imp 307 8
imp 308 133
= 135 124
imp 310 8
all 311
imp 312 8
= 141 48
= 47 144
imp 315 8
all 316
imp 317 8
imp 318 89
all 319
all 320
s 155
* 322 30
s 323
= 154 324
imp 325 8
all 326
imp 327 8
* 1 324
+ 329 3
= 13 330
imp 331 8
all 332
imp 333 8
imp 334 8
imp 328 335
imp 336 8
imp 337 8
imp 321 338
imp 339 8
imp 340 8
imp 45 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
imp 349 268
imp 350 8
imp 351 8
imp 314 352
imp 353 8
imp 354 8
all 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 363 8
all 364
imp 365 8
imp 313 366
imp 367 8
imp 309 368
imp 369 8
= 13 259
imp 371 8
imp 370 372
imp 373 8
imp 374 8
imp 123 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 8
all 381
imp 382 8
* 13 30
* 15 1
= 384 385
imp 383 386
imp 302 387
imp 27 388
all 389
all 390
all 391
all 392
all 393"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 633 974
imp 2043 89
all 2044
imp 2045 89
+ 979 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 972 2055
imp 2056 89
imp 2057 89
imp 247 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1460 191
imp 1538 1618
imp 2068 89
imp 2069 89
imp 1503 2070
imp 2071 89
imp 2072 89
imp 1468 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1466 2087
imp 2088 89
imp 2067 2089
imp 2090 89
= 17 59
imp 2092 89
imp 2091 2093
imp 2094 89
imp 2095 89
imp 2066 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
all 2107
all 2108
imp 1101 191
imp 1184 1618
imp 2111 89
imp 2112 89
imp 1147 2113
imp 2114 89
imp 2115 89
imp 1110 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1108 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 127 59
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
imp 1094 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2091 2092
imp 2066 2148
imp 2147 2149
all 2150
all 2151
all 2152
all 2153
all 2154
imp 1977 191
imp 2007 1951
imp 2157 89
imp 2158 89
imp 1983 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 1982 2173
imp 2174 89
imp 2156 2175
imp 2176 89
* 369 5
* 1 168
= 2178 2179
imp 2177 2180
imp 1844 2181
all 2182
all 2183
all 2184
all 2185
= 17 0
imp 1460 2187
* 59 583
= 2189 17
imp 2190 89
imp 999 2191
imp 2192 89
imp 2193 89
imp 1538 2194
imp 2195 89
imp 2196 89
imp 1503 2197
imp 2198 89
imp 2199 89
imp 1468 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1466 2214
imp 2215 89
imp 2188 2216
imp 2217 89
imp 1572 1461
imp 1614 1544
imp 2220 89
imp 2221 89
imp 1503 2222
imp 2223 89
imp 2224 89
imp 1579 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 1577 2239
imp 2240 89
imp 2219 2241
imp 2242 89
imp 1466 1767
+ 435 1
= 2245 127
imp 2246 89
all 2247
imp 2248 89
imp 2249 191
imp 2250 89
imp 2244 2251
imp 2252 89
* 5 369
= 2254 70
imp 2253 2255
imp 2243 2256
imp 2218 2257
all 2258
all 2259
all 2260
all 2261
all 2262
+ 894 51
= 169 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 286
all 2269
all 2270
+ 761 51
s 2272
* 2273 5
s 2274
= 633 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 127
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 89
imp 2271 2289
imp 2290 89
imp 2291 89
imp 247 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
+ 583 51
= 1097 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 191
+ 2301 1
= 2307 590
imp 2308 89
all 2309
imp 2310 89
+ 794 51
+ 2312 112
= 2313 894
+ 1148 51
= 169 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 286
all 2320
all 2321
+ 1156 51
s 2323
* 2324 5
s 2325
= 633 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 127
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2322 2340
imp 2341 89
imp 2342 89
imp 247 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 1618
imp 2352 89
imp 2353 89
imp 1147 2354
imp 2355 89
imp 2356 89
imp 2314 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2311 2371
imp 2372 89
imp 2306 2373
imp 2374 89
imp 2375 2136
imp 2376 89
imp 2377 89
imp 2300 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 135 127
imp 1466 2387
imp 2249 1461
imp 2389 89
imp 2388 2390
imp 2391 89
imp 2134 2093
imp 2393 89
imp 2394 89
imp 1094 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 2092
imp 2392 2404
imp 2386 2405
all 2406
all 2407
all 2408
all 2409
all 2410
+ 127 51
s 2412
+ 2413 1
+ 112 51
= 2414 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 191
+ 2415 1
= 2421 2412
imp 2422 89
all 2423
imp 2424 89
+ 2301 112
+ 590 51
= 2426 2427
= 169 2323
imp 2429 89
all 2430
imp 2431 89
imp 2432 286
all 2433
all 2434
s 2264
* 2436 5
s 2437
= 902 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 435
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 2454 89
imp 247 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
+ 1035 51
= 169 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 286
all 2469
all 2470
s 2312
* 2472 5
s 2473
= 633 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 127
= 17 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
imp 2487 89
imp 2471 2488
imp 2489 89
imp 2490 89
imp 247 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 1618
imp 2500 89
imp 2501 89
imp 2463 2502
imp 2503 89
imp 2504 89
imp 2428 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2425 2519
imp 2520 89
imp 2420 2521
imp 2522 89
* 2415 5
+ 17 51
* 1 2525
= 2524 2526
imp 2523 2527
imp 1844 2528
all 2529
all 2530
all 2531
all 2532
= 169 2312
imp 2534 89
all 2535
imp 2536 89
imp 2537 286
all 2538
all 2539
s 2427
* 2541 5
s 2542
= 633 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 127
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 89
imp 2540 2557
imp 2558 89
imp 2559 89
imp 247 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
s 2301
+ 2569 1
+ 435 51
= 2570 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 191
+ 2571 1
= 2577 2301
imp 2578 89
all 2579
imp 2580 89
+ 2272 112
= 2582 2312
= 902 2326
imp 2584 89
all 2585
imp 2586 89
+ 2331 435
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 2322 2596
imp 2597 89
imp 2598 89
imp 247 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
+ 1119 51
= 169 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 286
all 2613
all 2614
s 2464
* 2616 5
s 2617
= 633 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2615 2632
imp 2633 89
imp 2634 89
imp 247 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 1618
imp 2644 89
imp 2645 89
imp 2607 2646
imp 2647 89
imp 2648 89
imp 2583 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2581 2663
imp 2664 89
imp 2576 2665
imp 2666 89
= 112 59
imp 2668 89
imp 2667 2669
imp 2670 89
imp 2671 89
imp 2568 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
+ 844 1
= 2681 435
imp 2682 89
all 2683
imp 2684 89
imp 2685 191
= 2245 583
imp 2687 89
all 2688
imp 2689 89
+ 761 112
= 2691 794
= 902 1159
imp 2693 89
all 2694
imp 2695 89
+ 1164 435
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 1155 2705
imp 2706 89
imp 2707 89
imp 247 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 633 1478
imp 2717 89
all 2718
imp 2719 89
+ 1483 127
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 89
imp 1475 2729
imp 2730 89
imp 2731 89
imp 247 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 1618
imp 2741 89
imp 2742 89
imp 2716 2743
imp 2744 89
imp 2745 89
imp 2692 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2690 2760
imp 2761 89
imp 2686 2762
imp 2763 89
imp 2764 2093
imp 2765 89
imp 2766 89
imp 965 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
* 2415 1
= 5 2776
imp 2775 2777
imp 2680 2778
all 2779
all 2780
all 2781
all 2782
+ 2273 1
= 2784 2427
imp 2785 89
all 2786
imp 2787 89
imp 2788 191
+ 2427 1
= 2790 2272
imp 2791 89
all 2792
imp 2793 89
+ 2264 112
= 2795 2464
v n16
+ 2797 51
= 169 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 286
all 2803
all 2804
s 2315
* 2806 5
s 2807
= 902 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 435
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 247 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
+ 1111 51
= 169 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 286
all 2839
all 2840
s 2608
* 2842 5
s 2843
= 633 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 127
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
imp 2857 89
imp 2841 2858
imp 2859 89
imp 2860 89
imp 247 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 1618
imp 2870 89
imp 2871 89
imp 2833 2872
imp 2873 89
imp 2874 89
imp 2796 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2794 2889
imp 2890 89
imp 2789 2891
imp 2892 89
imp 2893 2093
imp 2894 89
imp 2895 89
imp 2499 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
+ 2472 1
= 2907 127
imp 2908 89
all 2909
imp 2910 89
imp 2911 191
= 128 2312
imp 2913 89
all 2914
imp 2915 89
= 1467 2323
v n17
+ 2918 51
= 169 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 286
all 2924
all 2925
s 2834
* 2927 5
s 2928
= 902 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 435
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2926 2943
imp 2944 89
imp 2945 89
imp 247 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 2070
imp 2955 89
imp 2956 89
imp 2917 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2916 2971
imp 2972 89
imp 2912 2973
imp 2974 89
imp 2975 2093
imp 2976 89
imp 2977 89
imp 2066 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
hyp
spec 2108 2412 2990
spec 2989 2415 2991
* 2571 5
= 419 2993
* 127 112
= 2995 1
+ 903 1
= 2997 590
imp 2998 89
all 2999
imp 3000 89
imp 3001 191
+ 590 1
= 3003 761
imp 3004 89
all 3005
imp 3006 89
+ 894 112
= 3008 1035
= 169 2797
imp 3010 89
all 3011
imp 3012 89
imp 3013 286
all 3014
all 3015
s 1148
* 3017 5
s 3018
= 902 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 435
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3016 3033
imp 3034 89
imp 3035 89
imp 247 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 633 1122
imp 3045 89
all 3046
imp 3047 89
+ 1127 127
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3048 3054
imp 3055 89
imp 3056 89
imp 1118 3057
imp 3058 89
imp 3059 89
imp 247 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 1618
imp 3069 89
imp 3070 89
imp 3044 3071
imp 3072 89
imp 3073 89
imp 3009 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3007 3088
imp 3089 89
imp 3002 3090
imp 3091 89
imp 3092 2669
imp 3093 89
imp 3094 89
imp 1820 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 633 2438
imp 3104 89
all 3105
imp 3106 89
+ 2443 127
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 2435 3116
imp 3117 89
imp 3118 89
imp 247 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
= 2907 2272
imp 3128 89
all 3129
imp 3130 89
imp 3131 191
+ 2272 1
= 3133 2312
imp 3134 89
all 3135
imp 3136 89
+ 2464 112
= 3138 2323
= 633 2808
imp 3140 89
all 3141
imp 3142 89
+ 2813 127
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 89
imp 2805 3152
imp 3153 89
imp 3154 89
imp 247 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 1618
imp 3164 89
imp 3165 89
imp 2954 3166
imp 3167 89
imp 3168 89
imp 3139 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3137 3183
imp 3184 89
imp 3132 3185
imp 3186 89
imp 3187 2669
imp 3188 89
imp 3189 89
imp 3127 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
+ 1043 1
= 3199 761
imp 3200 89
all 3201
imp 3202 89
imp 3203 191
+ 761 1
= 3205 794
imp 3206 89
all 3207
imp 3208 89
+ 1035 112
= 3210 1156
= 169 2918
imp 3212 89
all 3213
imp 3214 89
imp 3215 286
all 3216
all 3217
s 1111
* 3219 5
s 3220
= 902 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 435
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
imp 3234 89
imp 3218 3235
imp 3236 89
imp 3237 89
imp 247 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 633 3019
imp 3247 89
all 3248
imp 3249 89
+ 3024 127
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 3258 89
imp 3016 3259
imp 3260 89
imp 3261 89
imp 247 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 1618
imp 3271 89
imp 3272 89
imp 3246 3273
imp 3274 89
imp 3275 89
imp 3211 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3209 3290
imp 3291 89
imp 3204 3292
imp 3293 89
imp 3294 2093
imp 3295 89
imp 3296 89
imp 1538 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
* 2301 1
= 5 3306
imp 3305 3307
imp 3198 3308
+ 2436 1
= 3310 2312
imp 3311 89
all 3312
imp 3313 89
imp 3314 191
+ 2312 1
= 3316 2264
imp 3317 89
all 3318
imp 3319 89
+ 2323 112
= 3321 2608
v n18
+ 3323 51
= 169 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 286
all 3329
all 3330
s 2798
* 3332 5
s 3333
= 902 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 435
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 89
imp 3331 3348
imp 3349 89
imp 3350 89
imp 247 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
= 633 2929
imp 3360 89
all 3361
imp 3362 89
+ 2934 127
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 3371 89
imp 2926 3372
imp 3373 89
imp 3374 89
imp 247 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 1618
imp 3384 89
imp 3385 89
imp 3359 3386
imp 3387 89
imp 3388 89
imp 3322 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3320 3403
imp 3404 89
imp 3315 3405
imp 3406 89
imp 3407 2669
imp 3408 89
imp 3409 89
imp 2643 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
+ 1511 1
= 3419 794
imp 3420 89
all 3421
imp 3422 89
imp 3423 191
+ 794 1
= 3425 894
imp 3426 89
all 3427
imp 3428 89
+ 1156 112
= 3430 1119
= 169 3323
imp 3432 89
all 3433
imp 3434 89
imp 3435 286
all 3436
all 3437
s 2797
* 3439 5
s 3440
= 902 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 435
= 17 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
imp 3454 89
imp 3438 3455
imp 3456 89
imp 3457 89
imp 247 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 633 3221
imp 3467 89
all 3468
imp 3469 89
+ 3226 127
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 3218 3479
imp 3480 89
imp 3481 89
imp 247 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 1618
imp 3491 89
imp 3492 89
imp 3466 3493
imp 3494 89
imp 3495 89
imp 3431 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3429 3510
imp 3511 89
imp 3424 3512
imp 3513 89
imp 3514 2093
imp 3515 89
imp 3516 89
imp 2740 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
* 2427 1
= 5 3526
imp 3525 3527
imp 3418 3528
all 3529
+ 2616 1
= 3531 2571
imp 3532 89
all 3533
imp 3534 89
imp 3535 191
= 2577 2464
imp 3537 89
all 3538
imp 3539 89
= 2582 2315
v n19
+ 3542 51
= 169 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 286
all 3548
all 3549
s 2919
* 3551 5
s 3552
= 902 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 435
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 89
imp 3550 3567
imp 3568 89
imp 3569 89
imp 247 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 2646
imp 3579 89
imp 3580 89
imp 3541 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3540 3595
imp 3596 89
imp 3536 3597
imp 3598 89
imp 3599 2669
imp 3600 89
imp 3601 89
imp 2568 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
+ 1476 1
= 3611 435
imp 3612 89
all 3613
imp 3614 89
imp 3615 191
= 2245 1035
imp 3617 89
all 3618
imp 3619 89
= 2691 1148
= 169 3542
imp 3622 89
all 3623
imp 3624 89
imp 3625 286
all 3626
all 3627
s 2918
* 3629 5
s 3630
= 902 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 435
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3628 3645
imp 3646 89
imp 3647 89
imp 247 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 2743
imp 3657 89
imp 3658 89
imp 3621 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3620 3673
imp 3674 89
imp 3616 3675
imp 3676 89
imp 3677 2093
imp 3678 89
imp 3679 89
imp 965 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
* 2272 1
= 5 3689
imp 3688 3690
imp 3610 3691
all 3692
all 3693
spec 2782 435 2990
spec 3694 127 3695
spec 3530 1 3696
spec 3309 5 3697
mp 2904 3698 2990
mp 3103 3699 2990
= 1 5
= 2784 590
imp 3702 89
all 3703
imp 3704 89
imp 3705 191
= 3003 2272
imp 3707 89
all 3708
imp 3709 89
= 3008 2464
imp 2833 3071
imp 3712 89
imp 3713 89
imp 3711 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3710 3728
imp 3729 89
imp 3706 3730
imp 3731 89
imp 3732 2136
imp 3733 89
imp 3734 89
imp 1820 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 2245 2301
imp 3744 89
all 3745
imp 3746 89
= 892 2571
imp 3747 3748
= 2307 435
imp 3750 89
all 3751
imp 3752 89
= 112 0
imp 3753 3754
imp 3755 89
imp 3749 3756
imp 3757 89
= 1104 2427
imp 3759 89
all 3760
imp 3761 89
= 1686 2301
imp 3762 3763
= 2790 583
imp 3765 89
all 3766
imp 3767 89
imp 3768 1102
imp 3769 89
imp 3764 3770
imp 3771 89
= 2907 761
imp 3773 89
all 3774
imp 3775 89
imp 3776 191
= 3205 2312
imp 3778 89
all 3779
imp 3780 89
= 3210 2323
imp 2954 3273
imp 3783 89
imp 3784 89
imp 3782 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3781 3799
imp 3800 89
imp 3777 3801
imp 3802 89
imp 3803 2093
imp 3804 89
imp 3805 89
imp 1538 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
* 127 1
= 5 3815
imp 3814 3816
imp 3772 3817
imp 3198 3818
imp 3407 2136
imp 3820 89
imp 3821 89
imp 2643 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
+ 583 5
= 3831 2427
imp 3710 3832
= 3133 590
imp 3834 89
all 3835
imp 3836 89
imp 3837 1461
imp 3838 89
imp 3833 3839
imp 3840 89
= 3310 794
imp 3842 89
all 3843
imp 3844 89
imp 3845 191
= 3425 2264
imp 3847 89
all 3848
imp 3849 89
= 3430 2608
imp 3359 3493
imp 3852 89
imp 3853 89
imp 3851 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3850 3868
imp 3869 89
imp 3846 3870
imp 3871 89
imp 3872 2093
imp 3873 89
imp 3874 89
imp 2740 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 2092
imp 3841 3884
imp 3830 3885
all 3886
= 3531 2264
imp 3888 89
all 3889
imp 3890 89
imp 3891 191
+ 2264 1
= 3893 2464
imp 3894 89
all 3895
imp 3896 89
+ 2608 112
= 3898 2315
= 633 3334
imp 3900 89
all 3901
imp 3902 89
+ 3339 127
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
imp 3911 89
imp 3331 3912
imp 3913 89
imp 3914 89
imp 247 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 1618
imp 3924 89
imp 3925 89
imp 3578 3926
imp 3927 89
imp 3928 89
imp 3899 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3897 3943
imp 3944 89
imp 3892 3945
imp 3946 89
imp 3947 2136
imp 3948 89
imp 3949 89
imp 2351 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
+ 590 5
= 3959 2272
imp 3781 3960
= 3316 761
imp 3962 89
all 3963
imp 3964 89
imp 3965 1461
imp 3966 89
imp 3961 3967
imp 3968 89
= 3531 894
imp 3970 89
all 3971
imp 3972 89
imp 3973 191
+ 894 1
= 3975 2464
imp 3976 89
all 3977
imp 3978 89
+ 1119 112
= 3980 2315
= 633 3441
imp 3982 89
all 3983
imp 3984 89
+ 3446 127
= 17 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3985 3991
imp 3992 89
imp 3993 89
imp 3438 3994
imp 3995 89
imp 3996 89
imp 247 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 1618
imp 4006 89
imp 4007 89
imp 3578 4008
imp 4009 89
imp 4010 89
imp 3981 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3979 4025
imp 4026 89
imp 3974 4027
imp 4028 89
imp 4029 2093
imp 4030 89
imp 4031 89
imp 1184 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 2092
imp 3969 4041
imp 3958 4042
all 4043
all 4044
+ 2324 1
= 4046 2301
imp 4047 89
all 4048
imp 4049 89
imp 4050 191
= 2307 2323
imp 4052 89
all 4053
imp 4054 89
= 2313 2834
v n20
+ 4057 51
= 169 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 286
all 4063
all 4064
s 3324
* 4066 5
s 4067
= 902 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 435
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 4081 89
imp 4065 4082
imp 4083 89
imp 4084 89
imp 247 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 2354
imp 4094 89
imp 4095 89
imp 4056 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4055 4110
imp 4111 89
imp 4051 4112
imp 4113 89
imp 4114 2136
imp 4115 89
imp 4116 89
imp 2300 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 128 2264
imp 4126 89
all 4127
imp 4128 89
= 135 2312
imp 4129 4130
= 3893 127
imp 4132 89
all 4133
imp 4134 89
imp 4135 1461
imp 4136 89
imp 4131 4137
imp 4138 89
= 4046 583
imp 4140 89
all 4141
imp 4142 89
imp 4143 191
= 1104 2323
imp 4145 89
all 4146
imp 4147 89
= 1109 2834
imp 4093 2113
imp 4150 89
imp 4151 89
imp 4149 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4148 4166
imp 4167 89
imp 4144 4168
imp 4169 89
imp 4170 2093
imp 4171 89
imp 4172 89
imp 1094 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 2092
imp 4139 4182
imp 4125 4183
all 4184
all 4185
all 4186
spec 2410 2571 2990
spec 4187 127 4188
spec 4045 1 4189
spec 3887 112 4190
spec 3819 17 4191
mp 2904 4192 2990
mp 3758 4193 2990
mp 3743 4194 2990
refl 1
law 4196
subst 3701 1 419 4195 4197
subst 2996 1 2993 3700 4198
mp 2994 2990 4199
intro 4200
gen 4201
mp 2906 2992 4202
intro 4203
dne 4204
intro 4205
intro 4206
intro 4207
gen 4208
gen 4209
gen 4210
gen 4211
gen 4212
intro 4213
imp 999 89
all 4215
spec 888 17 2990
* 2412 5
= 17 4218
imp 2764 89
all 4220
= 1097 17
imp 4222 89
all 4223
imp 4224 89
imp 4225 191
= 25 590
imp 4227 89
all 4228
imp 4229 89
= 1033 894
imp 1147 1735
imp 4232 89
imp 4233 89
imp 4231 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4230 4248
imp 4249 89
imp 4226 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
spec 2041 127 2990
spec 4255 112 4256
* 2571 17
= 112 4258
+ 2541 1
= 4260 2301
imp 4261 89
all 4262
imp 4263 89
imp 4264 191
= 2307 2427
imp 4266 89
all 4267
imp 4268 89
= 2313 2264
= 902 2844
imp 4271 89
all 4272
imp 4273 89
+ 2849 435
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
imp 4282 89
imp 2841 4283
imp 4284 89
imp 4285 89
imp 247 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 2354
imp 4295 89
imp 4296 89
imp 4270 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4269 4311
imp 4312 89
imp 4265 4313
imp 4314 89
imp 4315 89
all 4316
= 2784 17
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 25 2272
imp 4323 89
all 4324
imp 4325 89
= 1033 2464
imp 2833 1735
imp 4328 89
imp 4329 89
imp 4327 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4326 4344
imp 4345 89
imp 4322 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
spec 2041 2571 2990
spec 4351 2412 4352
* 2301 112
= 127 4354
= 435 1
* 634 17
* 4357 1
* 844 112
* 4359 5
= 4360 1
* 1 634
* 17 4362
* 5 844
* 112 4364
= 4365 1
* 5 2301
* 17 4367
* 2427 127
= 1 4369
* 17 2427
* 112 4371
= 3526 4372
= 1 127
imp 1101 1461
imp 1184 1544
imp 4376 89
imp 4377 89
imp 1147 4378
imp 4379 89
imp 4380 89
imp 1110 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 1108 4395
imp 4396 89
imp 4375 4397
imp 4398 89
= 435 59
imp 4400 89
imp 3294 4401
imp 4402 89
imp 4403 89
imp 1538 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 583 59
imp 4413 89
imp 3514 4414
imp 4415 89
imp 4416 89
imp 2740 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
= 2681 1045
imp 4426 89
all 4427
imp 4428 89
+ 1050 583
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 89
imp 1042 4438
imp 4439 89
imp 4440 89
imp 247 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
= 127 324
imp 3092 4450
imp 4449 4451
imp 4425 4452
= 3611 894
imp 4454 89
all 4455
imp 4456 89
imp 4457 191
= 3975 1035
imp 4459 89
all 4460
imp 4461 89
= 3980 1148
imp 3656 4008
imp 4464 89
imp 4465 89
imp 4463 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4462 4480
imp 4481 89
imp 4458 4482
imp 4483 89
= 590 59
imp 4485 89
imp 4484 4486
imp 4487 89
imp 4488 89
imp 1184 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 3294 4400
imp 1538 4498
imp 4497 4499
all 4500
+ 1157 1
= 4502 1035
imp 4503 89
all 4504
imp 4505 89
imp 4506 191
+ 1035 1
= 4508 1156
imp 4509 89
all 4510
imp 4511 89
+ 1148 112
= 4513 1111
= 169 4057
imp 4515 89
all 4516
imp 4517 89
imp 4518 286
all 4519
all 4520
s 3323
* 4522 5
s 4523
= 902 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 435
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
imp 4537 89
imp 4521 4538
imp 4539 89
imp 4540 89
imp 247 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 633 3631
imp 4550 89
all 4551
imp 4552 89
+ 3636 127
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 89
imp 3628 4562
imp 4563 89
imp 4564 89
imp 247 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 1618
imp 4574 89
imp 4575 89
imp 4549 4576
imp 4577 89
imp 4578 89
imp 4514 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4512 4593
imp 4594 89
imp 4507 4595
imp 4596 89
imp 4597 2136
imp 4598 89
imp 4599 89
imp 3068 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 3514 2092
imp 2740 4609
imp 4608 4610
all 4611
all 4612
+ 1120 1
= 4614 583
imp 4615 89
all 4616
imp 4617 89
imp 4618 191
= 1104 1119
imp 4620 89
all 4621
imp 4622 89
= 1109 2797
v n21
= 169 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 286
all 4630
all 4631
s 3542
* 4633 5
s 4634
= 902 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 435
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4632 4649
imp 4650 89
imp 4651 89
imp 247 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 2113
imp 4661 89
imp 4662 89
imp 4624 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4623 4677
imp 4678 89
imp 4619 4679
imp 4680 89
imp 4681 2136
imp 4682 89
imp 4683 89
imp 1094 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
= 3611 127
imp 4693 89
all 4694
imp 4695 89
imp 4696 191
= 128 1035
imp 4698 89
all 4699
imp 4700 89
= 1467 1148
imp 3656 2070
imp 4703 89
imp 4704 89
imp 4702 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4701 4719
imp 4720 89
imp 4697 4721
imp 4722 89
imp 4723 2092
imp 2066 4724
imp 4692 4725
all 4726
all 4727
all 4728
spec 2154 583 2990
spec 4729 435 4730
spec 4613 112 4731
spec 4501 17 4732
spec 4453 5 4733
mp 4412 4734 2990
mp 930 4735 2990
mp 4399 4736 2990
refl 112
law 4738
subst 4374 112 69 4737 4739
* 2427 419
= 4741 1
* 5 17
* 17 583
* 5 4744
+ 4743 4745
= 1 4372
= 4372 1
* 5 583
+ 5 4749
* 17 4750
* 17 590
+ 17 4752
* 112 4753
= 4754 1
* 17 4749
+ 69 4756
* 112 4752
+ 419 4758
= 4759 1
+ 4743 4756
* 17 112
+ 4762 4758
+ 4762 1
= 4763 4764
= 4758 1
* 4743 583
* 4762 1
* 17 324
= 4768 4769
* 148 1
* 112 59
= 4771 4772
all 4773
spec 86 5 2990
spec 4774 17 4775
spec 4770 583 4776
* 69 583
* 419 590
* 1 590
= 4779 4780
* 1 112
= 324 4782
spec 66 17 2990
spec 4783 5 4784
refl 4778
law 4786
subst 4781 69 4743 4785 4787
= 1 4779
* 419 1
* 112 70
= 4790 4791
* 127 5
* 4793 1
* 127 59
= 4794 4795
all 4796
spec 86 17 2990
spec 4797 5 4798
spec 4792 583 4799
subst 4789 4778 4756 4800 4787
subst 4766 4778 4767 4788 4801
subst 4766 4767 4745 4777 4802
refl 4761
law 4804
subst 4765 4756 4745 4803 4805
+ 1 4758
= 4759 4807
refl 4757
law 4809
subst 4808 69 4743 4785 4810
subst 4760 4761 4746 4806 4811
* 112 25
+ 419 324
= 4813 4814
* 127 8
+ 4793 3815
= 4816 4817
all 4818
spec 74 17 2990
spec 4819 5 4820
spec 4815 4749 4821
subst 4755 4757 4746 4812 4822
= 4372 324
= 4371 1
+ 51 583
* 5 4826
+ 51 590
* 17 4828
= 4829 1
* 5 51
+ 4831 4749
* 17 51
+ 4833 4752
+ 1 4752
= 4834 4835
spec 53 5 2990
refl 4832
law 4838
subst 4836 4831 5 4837 4839
* 17 302
+ 4833 70
= 4841 4842
* 112 8
+ 148 324
= 4844 4845
all 4846
spec 74 5 2990
spec 4847 51 4848
spec 4843 583 4849
subst 4830 4832 4750 4840 4850
= 4371 70
+ 1 590
= 3003 4853
spec 15 583 2990
spec 4854 51 4855
refl 4367
law 4857
subst 4852 2301 4826 4856 4858
subst 4825 4827 4750 4851 4859
refl 4368
law 4861
subst 4824 4367 4750 4860 4862
subst 4748 4751 4746 4823 4863
subst 4747 4368 4746 4864 4862
* 4826 4743
* 4828 4762
= 4867 1
* 51 4743
* 583 4743
+ 4869 4870
* 51 4762
* 590 4762
+ 4872 4873
= 4874 1
+ 4743 4870
+ 4762 4873
= 4877 4764
= 4873 1
* 583 17
* 5 4880
* 590 112
* 17 4882
= 4883 70
* 590 1
= 4885 4780
spec 66 583 2990
spec 4886 17 4887
refl 4881
law 4889
subst 4884 4880 4744 4888 4890
* 4749 17
* 4752 1
* 17 4885
= 4893 4894
spec 4774 583 4775
spec 4895 17 4896
* 583 5
* 4898 17
* 590 17
* 4900 112
= 4901 4782
spec 4886 5 4887
refl 4899
law 4904
subst 4902 4898 4749 4903 4905
= 1 4901
* 4900 1
* 590 70
= 4908 4909
* 761 5
* 4911 1
* 761 59
= 4912 4913
all 4914
spec 86 583 2990
spec 4915 5 4916
spec 4910 17 4917
subst 4907 4899 4870 4918 4905
subst 4879 4899 4892 4906 4919
subst 4879 4892 4881 4897 4920
subst 4879 4881 4745 4891 4921
refl 4876
law 4923
subst 4878 4870 4745 4922 4924
+ 1 4873
= 4874 4926
spec 56 4743 2990
refl 4871
law 4929
subst 4927 4869 4743 4928 4930
subst 4875 4876 4746 4925 4931
* 4828 1
+ 55 4885
= 4933 4934
+ 51 5
* 4936 1
+ 55 59
= 4937 4938
all 4939
spec 80 51 2990
spec 4940 583 4941
spec 4935 4743 4942
subst 4868 4871 4746 4932 4943
* 4826 69
* 4828 419
= 4946 4933
refl 4945
law 4948
subst 4947 69 4743 4785 4949
* 1 419
= 4741 4951
* 2301 69
refl 4953
law 4954
subst 4952 2301 4826 4856 4955
subst 4742 4945 4866 4950 4956
subst 4742 4866 4746 4944 4957
subst 4742 4746 4368 4865 4958
subst 4373 69 112 4740 4959
refl 4354
law 4961
subst 4370 4354 4368 4960 4962
= 4365 324
= 4364 1
* 1 2571
= 4367 1
* 2301 5
* 2427 17
= 4969 1
= 1 4371
subst 4971 4367 4750 4860 4858
* 4826 5
* 4828 17
= 4974 1
+ 233 4898
* 51 17
+ 4977 4900
= 4978 1
+ 5 4898
+ 17 4900
= 4981 25
refl 4980
law 4983
subst 4982 4898 4749 4903 4984
+ 1 4900
= 4978 4986
spec 56 5 2990
refl 4976
law 4989
subst 4987 233 5 4988 4990
subst 4979 4980 4750 4985 4991
spec 4935 5 4942
subst 4975 4976 4750 4992 4993
* 1 17
= 4969 4995
refl 4968
law 4997
subst 4996 2301 4826 4856 4998
subst 4970 4973 4750 4994 4999
subst 4970 4750 4367 4972 5000
= 1 4969
imp 3001 2187
imp 3068 2194
imp 5004 89
imp 5005 89
imp 3044 5006
imp 5007 89
imp 5008 89
imp 3009 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 3007 5023
imp 5024 89
imp 5003 5025
imp 5026 89
* 1 2301
= 4969 5028
imp 2893 5029
imp 5027 5030
imp 3203 1461
imp 3270 1544
imp 5033 89
imp 5034 89
imp 3246 5035
imp 5036 89
imp 5037 89
imp 3211 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 3209 5052
imp 5053 89
imp 5032 5054
imp 5055 89
* 2272 5
* 1 2427
= 5057 5058
imp 3187 5059
imp 5056 5060
all 5061
= 3419 112
imp 5063 89
all 5064
imp 5065 89
imp 5066 1461
= 113 894
imp 5068 89
all 5069
imp 5070 89
= 1771 1119
imp 3466 1823
imp 5073 89
imp 5074 89
imp 5072 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5071 5089
imp 5090 89
imp 5067 5091
imp 5092 89
= 3310 2415
imp 5094 89
all 5095
imp 5096 89
imp 5097 191
= 2421 2264
imp 5099 89
all 5100
imp 5101 89
= 2426 2608
imp 3359 2502
imp 5104 89
imp 5105 89
imp 5103 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5102 5120
imp 5121 89
imp 5098 5122
imp 5123 89
* 2312 5
= 5125 2526
imp 5124 5126
imp 5093 5127
all 5128
all 5129
spec 2532 583 2990
spec 5130 435 5131
spec 5062 5 5132
spec 5031 1 5133
mp 4399 5134 2990
mp 4315 5135 2990
subst 5002 4968 4966 5136 4998
subst 4967 4968 4367 5001 5137
* 1 435
+ 1 5139
= 1 4367
+ 51 435
* 1 5142
= 4827 1
+ 52 5139
+ 1 4749
= 4832 5146
spec 53 1 2990
refl 5145
law 5149
subst 5147 52 1 5148 5150
* 5 302
+ 4831 59
= 5152 5153
spec 74 1 2990
spec 73 51 5155
spec 5154 435 5156
subst 5144 5145 5140 5151 5157
= 4367 59
+ 1 583
= 1104 5160
spec 15 435 2990
spec 5161 51 5162
refl 4966
law 5164
subst 5159 2571 5142 5163 5165
subst 4967 5143 5140 5158 5166
subst 5141 4966 5140 5167 5165
= 4364 59
= 844 1
= 1 2301
= 2301 1
+ 435 0
s 5173
+ 583 0
s 5175
= 5176 193
add0 435
law 5178
refl 5174
law 5180
subst 5177 5173 435 5179 5181
addS 435 0
law 5183
subst 5172 5174 634 5182 5184
refl 2571
law 5186
subst 5171 2571 634 5185 5187
subst 5170 2571 5142 5163 5188
refl 4362
law 5190
subst 5169 634 5142 5189 5191
subst 4965 5143 5140 5158 5192
subst 4965 5140 4966 5168 5193
subst 4965 4966 4367 5138 5194
refl 4363
law 5196
subst 4964 4362 4367 5195 5197
subst 4366 4368 4354 4963 5198
* 17 435
* 1 5200
+ 4995 5201
= 1 4365
* 17 5140
* 112 4750
= 5205 1
* 17 5139
+ 70 5207
* 112 4749
+ 148 5209
= 5210 1
+ 4995 5207
* 5 112
+ 5213 5209
+ 5213 1
= 5214 5215
= 5209 1
* 4995 435
* 5213 1
* 5 324
= 5219 5220
spec 86 1 2990
spec 85 17 5222
spec 5221 435 5223
* 70 435
* 148 583
* 1 583
= 5226 5227
spec 4783 1 4784
refl 5225
law 5230
subst 5228 70 4995 5229 5231
= 1 5226
spec 4797 1 4798
spec 4773 435 5234
subst 5233 5225 5207 5235 5231
subst 5217 5225 5218 5232 5236
subst 5217 5218 5201 5224 5237
refl 5212
law 5239
subst 5216 5207 5201 5238 5240
+ 1 5209
= 5210 5242
refl 5208
law 5244
subst 5243 70 4995 5229 5245
subst 5211 5212 5202 5241 5246
spec 4819 1 4820
spec 4846 5139 5248
subst 5206 5208 5202 5247 5249
subst 4964 4362 5140 5193 5197
subst 4366 5204 5202 5250 5251
subst 5203 4363 5202 5252 5197
+ 17 5200
* 5254 1
* 112 583
+ 112 5256
* 5257 5
= 5258 1
* 5200 1
+ 70 5260
* 5256 5
+ 148 5262
= 5263 1
+ 4995 5260
+ 5213 5262
= 5266 5215
= 5262 1
* 435 1
* 17 5269
* 112 4898
= 5271 324
* 583 1
= 5273 5227
spec 66 435 2990
spec 5274 1 5275
refl 5270
law 5277
subst 5272 5269 5139 5276 5278
* 5256 1
* 112 5273
= 5280 5281
spec 4797 435 4798
spec 5282 1 5283
subst 5268 5270 5207 5279 5284
subst 5268 5207 5201 5238 5285
refl 5265
law 5287
subst 5267 5260 5201 5286 5288
+ 1 5262
= 5263 5290
refl 5261
law 5292
subst 5291 70 4995 5229 5293
subst 5264 5265 5202 5289 5294
* 5257 1
+ 324 5280
= 5296 5297
+ 127 5
* 5299 1
+ 3815 59
= 5300 5301
all 5302
spec 80 17 2990
spec 5303 5200 5304
spec 5298 1 5305
subst 5259 5261 5202 5295 5306
= 4360 64
= 4359 1
* 5142 17
* 4826 112
= 5311 1
* 435 17
+ 4977 5313
* 51 112
* 583 112
+ 5315 5316
= 5317 1
+ 17 5313
+ 112 5316
= 5320 113
spec 5274 17 5275
refl 5319
law 5323
subst 5321 5313 5200 5322 5324
+ 1 5316
= 5317 5326
spec 56 17 2990
refl 5314
law 5329
subst 5327 4977 17 5328 5330
subst 5318 5319 5254 5325 5331
* 4826 1
+ 55 5273
= 5333 5334
spec 4940 435 4941
spec 5335 17 5336
subst 5312 5314 5254 5332 5337
= 4359 4782
refl 4357
law 5340
subst 5339 634 5142 5189 5341
subst 5309 5310 5254 5338 5342
refl 4358
law 5344
subst 5308 4357 5254 5343 5345
subst 4361 5255 5202 5307 5346
subst 4361 5202 4363 5253 5347
subst 4361 4363 4354 5199 5348
* 903 435
s 5350
+ 5351 1
= 5352 2275
imp 5353 89
all 5354
imp 5355 89
+ 2280 5350
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 2271 5365
imp 5366 89
imp 5367 89
imp 247 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 3187 4414
imp 5377 89
imp 5378 89
imp 3127 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 3407 4486
imp 5388 89
imp 5389 89
imp 2643 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
* 1043 583
s 5399
+ 5400 1
= 5401 2474
imp 5402 89
all 5403
imp 5404 89
+ 2479 5399
= 17 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5405 5411
imp 5412 89
imp 5413 89
imp 2471 5414
imp 5415 89
imp 5416 89
imp 247 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
* 4359 1
= 435 5426
imp 2893 5427
imp 5425 5428
imp 5398 5429
= 761 59
imp 5431 89
imp 3947 5432
imp 5433 89
imp 5434 89
imp 2351 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 3187 4413
imp 3127 5444
imp 5443 5445
all 5446
= 4046 2464
imp 5448 89
all 5449
imp 5450 89
imp 5451 191
+ 2464 1
= 5453 2323
imp 5454 89
all 5455
imp 5456 89
+ 2315 112
= 5458 2834
= 633 3553
imp 5460 89
all 5461
imp 5462 89
+ 3558 127
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
imp 5471 89
imp 3550 5472
imp 5473 89
imp 5474 89
imp 247 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 1618
imp 5484 89
imp 5485 89
imp 4093 5486
imp 5487 89
imp 5488 89
imp 5459 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5457 5503
imp 5504 89
imp 5452 5505
imp 5506 89
imp 5507 2136
imp 5508 89
imp 5509 89
imp 2869 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 3407 2092
imp 2643 5519
imp 5518 5520
all 5521
all 5522
+ 2842 1
= 5524 583
imp 5525 89
all 5526
imp 5527 89
imp 5528 191
= 1104 2608
imp 5530 89
all 5531
imp 5532 89
= 1109 2798
+ 4625 51
= 169 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 286
all 5540
all 5541
s 3543
* 5543 5
s 5544
= 902 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 435
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
imp 5558 89
imp 5542 5559
imp 5560 89
imp 5561 89
imp 247 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 2113
imp 5571 89
imp 5572 89
imp 5534 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5533 5587
imp 5588 89
imp 5529 5589
imp 5590 89
imp 5591 2136
imp 5592 89
imp 5593 89
imp 1094 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
= 3531 127
imp 5603 89
all 5604
imp 5605 89
imp 5606 191
= 128 2464
imp 5608 89
all 5609
imp 5610 89
= 1467 2315
imp 3578 2070
imp 5613 89
imp 5614 89
imp 5612 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5611 5629
imp 5630 89
imp 5607 5631
imp 5632 89
imp 5633 2092
imp 2066 5634
imp 5602 5635
all 5636
all 5637
all 5638
spec 2154 2301 2990
spec 5639 2571 5640
spec 5523 127 5641
spec 5447 4357 5642
spec 5430 1 5643
mp 5387 5644 2990
imp 582 286
all 5646
all 5647
s 2178
= 5401 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 5399
= 17 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
imp 5662 89
imp 5648 5663
imp 5664 89
imp 5665 89
imp 247 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
subst 5171 2571 5142 5163 5187
subst 5170 5142 2571 5675 5189
= 736 1045
imp 5677 89
all 5678
imp 5679 89
+ 1050 112
= 17 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5688 89
imp 1042 5689
imp 5690 89
imp 5691 89
imp 247 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
* 1043 112
s 5701
+ 5702 1
= 5703 1923
imp 5704 89
all 5705
imp 5706 89
+ 1928 5701
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 1920 5716
imp 5717 89
imp 5718 89
imp 247 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5700 5727
spec 884 435 2990
spec 5728 17 5729
mp 930 5730 2990
subst 5674 634 2571 5676 5731
mp 5376 5645 5732
mp 4315 5733 2990
subst 4356 4358 4354 5349 5734
mp 4355 2990 5735
intro 5736
gen 5737
mp 4317 4353 5738
intro 5739
dne 5740
mp 4259 2990 5741
intro 5742
gen 5743
mp 4221 4257 5744
intro 5745
dne 5746
mp 4219 2990 5747
intro 5748
gen 5749
mp 4216 4217 5750
intro 5751
dne 5752
intro 5753
intro 5754
gen 5755
gen 5756
gen 5757
gen 5758
mp 2783 4214 5759
intro 5760
* 2412 17
= 5762 1
* 632 17
= 5764 1
= 2254 1
+ 1 4995
* 5 2415
= 1 5768
= 5768 1
+ 51 17
* 1 5771
+ 51 112
* 5 5773
= 5774 1
+ 52 4995
+ 4831 5213
+ 1 5213
= 5777 5778
refl 5776
law 5780
subst 5779 52 1 5148 5781
spec 5154 17 5156
subst 5775 5776 5767 5782 5783
= 5768 59
+ 1 112
= 113 5786
spec 15 17 2990
spec 5787 51 5788
refl 2526
law 5790
subst 5785 2525 5771 5789 5791
subst 5770 5772 5767 5784 5792
subst 5769 2526 5767 5793 5791
= 2254 59
= 369 1
= 1 2415
= 2415 1
+ 17 0
s 5799
+ 112 0
s 5801
= 5802 193
add0 17
law 5804
refl 5800
law 5806
subst 5803 5799 17 5805 5807
addS 17 0
law 5809
subst 5798 5800 168 5808 5810
refl 2525
law 5812
subst 5797 2525 168 5811 5813
subst 5796 2525 5771 5789 5814
refl 2179
law 5816
subst 5795 168 5771 5815 5817
subst 5766 5772 5767 5784 5818
subst 5766 5767 2526 5794 5819
imp 1648 191
imp 1685 1621
imp 5822 89
imp 5823 89
imp 1650 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 638 5838
imp 5839 89
imp 5821 5840
imp 5841 89
* 1 369
= 5764 5843
imp 5842 5844
imp 2218 5845
imp 2685 1461
imp 2740 1544
imp 5848 89
imp 5849 89
imp 2716 5850
imp 5851 89
imp 5852 89
imp 2692 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 2690 5867
imp 5868 89
imp 5847 5869
imp 5870 89
s 844
+ 5872 1
= 5873 634
imp 5874 89
all 5875
imp 5876 89
imp 5877 191
= 902 844
imp 5879 89
all 5880
imp 5881 89
+ 903 112
= 5883 1043
= 169 3017
imp 5885 89
all 5886
imp 5887 89
imp 5888 286
all 5889
all 5890
s 1157
* 5892 5
s 5893
= 902 5894
imp 5895 89
all 5896
imp 5897 89
* 1 5894
+ 5899 435
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5898 5905
imp 5906 89
imp 5907 89
imp 5891 5908
imp 5909 89
imp 5910 89
imp 247 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
= 633 1660
imp 5920 89
all 5921
imp 5922 89
+ 1665 127
= 17 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 89
imp 1657 5932
imp 5933 89
imp 5934 89
imp 247 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 1618
imp 5944 89
imp 5945 89
imp 5919 5946
imp 5947 89
imp 5948 89
imp 5884 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5882 5963
imp 5964 89
imp 5878 5965
imp 5966 89
* 1 632
= 1376 5968
imp 5967 5969
imp 5871 5970
all 5971
= 1097 112
imp 5973 89
all 5974
imp 5975 89
imp 5976 1461
= 113 590
imp 5978 89
all 5979
imp 5980 89
= 1771 894
imp 1147 1823
imp 5983 89
imp 5984 89
imp 5982 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5981 5999
imp 6000 89
imp 5977 6001
imp 6002 89
s 938
+ 6004 1
= 6005 369
imp 6006 89
all 6007
imp 6008 89
imp 6009 191
= 736 938
imp 6011 89
all 6012
imp 6013 89
= 1912 1511
= 169 3219
imp 6016 89
all 6017
imp 6018 89
imp 6019 286
all 6020
all 6021
s 1120
* 6023 5
s 6024
= 902 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 435
= 17 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
imp 6038 89
imp 6022 6039
imp 6040 89
imp 6041 89
imp 247 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 1951
imp 6051 89
imp 6052 89
imp 6015 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6014 6067
imp 6068 89
imp 6010 6069
imp 6070 89
= 973 2179
imp 6071 6072
imp 6003 6073
all 6074
all 6075
spec 2185 112 2990
spec 6076 17 6077
spec 5972 5 6078
spec 5846 1 6079
mp 1844 6080 2990
= 1644 5
imp 6082 89
all 6083
imp 6084 89
imp 6085 1461
= 8 634
imp 6087 89
all 6088
imp 6089 89
= 892 903
imp 965 1544
imp 6092 89
imp 6093 89
imp 1685 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6090 6111
imp 6112 89
imp 6086 6113
imp 6114 89
= 1 369
refl 168
law 6117
subst 6116 168 5771 5815 6118
subst 5798 5771 168 6119 5789
= 7 2412
imp 6121 89
all 6122
imp 6123 89
imp 6124 1461
+ 2412 1
= 6126 5
imp 6127 89
all 6128
imp 6129 89
+ 2427 112
= 6131 127
imp 3127 1544
imp 6133 89
imp 6134 89
imp 1258 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6130 6152
imp 6153 89
imp 6125 6154
imp 6155 89
= 2412 1
= 1 632
= 632 1
+ 1 127
= 128 6160
spec 15 112 2990
spec 6161 51 6162
= 1 2412
+ 127 0
s 6165
= 6166 193
add0 112
law 6168
refl 5802
law 6170
subst 6167 5801 112 6169 6171
addS 112 0
law 6173
subst 6157 5802 369 6172 6174
refl 2415
law 6176
subst 6164 2415 369 6175 6177
subst 6159 2415 5773 6163 6178
refl 369
law 6180
subst 6158 369 5773 6179 6181
subst 6157 5773 369 6182 6163
subst 6156 2415 369 6183 2990
subst 6115 2525 168 6120 6184
mp 2177 6081 6185
subst 5765 2179 2526 5820 6186
+ 5 5213
= 1 5764
* 5773 5
+ 51 127
* 6191 17
= 6192 1
+ 233 148
+ 4977 146
= 6195 1
+ 5 148
+ 17 146
= 6198 25
* 1 127
= 3815 6200
spec 66 112 2990
spec 6201 5 6202
refl 6197
law 6204
subst 6199 148 5213 6203 6205
+ 1 146
= 6195 6207
refl 6194
law 6209
subst 6208 233 5 4988 6210
subst 6196 6197 6188 6206 6211
* 6191 1
+ 55 3815
= 6213 6214
spec 4940 112 4941
spec 6215 5 6216
subst 6193 6194 6188 6212 6217
= 5764 4995
refl 2178
law 6220
subst 6219 369 5773 6179 6221
subst 5765 6190 6188 6218 6222
subst 6189 2178 6188 6223 6221
= 5762 4995
refl 2524
law 6226
subst 6225 2415 5773 6163 6227
subst 5763 6190 6188 6218 6228
subst 5763 6188 2178 6224 6229
subst 5763 2178 2526 6187 6230
intro 6231
intro 6232
gen 6233
gen 6234
gen 6235
gen 6236
mp 2533 5761 6237
intro 6238
= 736 940
imp 6240 89
all 6241
imp 6242 89
+ 945 112
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 937 6252
imp 6253 89
imp 6254 89
imp 247 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
spec 888 112 2990
= 112 69
imp 2134 89
all 6268
= 2997 17
imp 6270 89
all 6271
imp 6272 89
imp 6273 191
= 25 761
imp 6275 89
all 6276
imp 6277 89
= 1033 1035
imp 3044 1735
imp 6280 89
imp 6281 89
imp 6279 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6278 6296
imp 6297 89
imp 6274 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
spec 2041 435 2990
spec 6303 127 6304
= 127 419
= 2997 2427
imp 6307 89
all 6308
imp 6309 89
imp 6310 191
= 2790 761
imp 6312 89
all 6313
imp 6314 89
= 2795 1035
imp 3044 2872
imp 6317 89
imp 6318 89
imp 6316 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6315 6333
imp 6334 89
imp 6311 6335
imp 6336 89
imp 6337 89
all 6338
= 3199 17
imp 6340 89
all 6341
imp 6342 89
imp 6343 191
= 25 794
imp 6345 89
all 6346
imp 6347 89
= 1033 1156
imp 3246 1735
imp 6350 89
imp 6351 89
imp 6349 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6348 6366
imp 6367 89
imp 6344 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
spec 2041 583 2990
spec 6373 2571 6374
= 435 2995
= 583 1
* 844 17
* 6378 1
* 938 112
* 6380 5
= 6381 1
* 1 844
* 17 6383
* 5 938
* 112 6385
= 6386 1
* 5 127
* 17 6388
* 435 127
= 1 6390
* 112 5200
= 5269 6392
imp 3001 1461
imp 3068 1544
imp 6395 89
imp 6396 89
imp 3044 6397
imp 6398 89
imp 6399 89
imp 3009 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 3007 6414
imp 6415 89
imp 6394 6416
imp 6417 89
imp 3514 4401
imp 6419 89
imp 6420 89
imp 2740 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 4484 4414
imp 6430 89
imp 6431 89
imp 1184 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
= 2681 1513
imp 6441 89
all 6442
imp 6443 89
+ 1518 583
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 1510 6453
imp 6454 89
imp 6455 89
imp 247 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 3294 4450
imp 6464 6465
imp 6440 6466
imp 4597 4486
imp 6468 89
imp 6469 89
imp 3068 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 3514 4400
imp 2740 6479
imp 6478 6480
all 6481
= 4614 1156
imp 6483 89
all 6484
imp 6485 89
imp 6486 191
+ 1156 1
= 6488 1119
imp 6489 89
all 6490
imp 6491 89
+ 1111 112
= 6493 2797
= 633 4524
imp 6495 89
all 6496
imp 6497 89
+ 4529 127
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 6506 89
imp 4521 6507
imp 6508 89
imp 6509 89
imp 247 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 1618
imp 6519 89
imp 6520 89
imp 4660 6521
imp 6522 89
imp 6523 89
imp 6494 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6492 6538
imp 6539 89
imp 6487 6540
imp 6541 89
imp 6542 2136
imp 6543 89
imp 6544 89
imp 3270 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 4484 2092
imp 1184 6554
imp 6553 6555
all 6556
all 6557
+ 3017 1
= 6559 583
imp 6560 89
all 6561
imp 6562 89
imp 6563 191
= 1104 1148
imp 6565 89
all 6566
imp 6567 89
= 1109 2918
v n22
= 169 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 286
all 6575
all 6576
s 4057
* 6578 5
s 6579
= 902 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 435
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
imp 6593 89
imp 6577 6594
imp 6595 89
imp 6596 89
imp 247 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 2113
imp 6606 89
imp 6607 89
imp 6569 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6568 6622
imp 6623 89
imp 6564 6624
imp 6625 89
imp 6626 2136
imp 6627 89
imp 6628 89
imp 1094 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
= 4502 127
imp 6638 89
all 6639
imp 6640 89
imp 6641 191
= 128 1156
imp 6643 89
all 6644
imp 6645 89
= 1467 1111
imp 4549 2070
imp 6648 89
imp 6649 89
imp 6647 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6646 6664
imp 6665 89
imp 6642 6666
imp 6667 89
imp 6668 2092
imp 2066 6669
imp 6637 6670
all 6671
all 6672
all 6673
spec 2154 590 2990
spec 6674 583 6675
spec 6558 112 6676
spec 6482 17 6677
spec 6467 5 6678
mp 6429 6679 2990
mp 1070 6680 2990
mp 6418 6681 2990
subst 4374 112 69 6682 4739
* 435 419
= 6684 1
* 17 127
* 5 6686
= 1 6392
= 6392 1
* 4743 127
spec 4770 127 4776
* 69 127
* 419 435
= 6693 5139
refl 6692
law 6695
subst 6694 69 4743 4785 6696
= 1 6693
spec 4792 127 4799
subst 6698 6692 6389 6699 6696
subst 6689 6692 6690 6697 6700
subst 6689 6690 6687 6691 6701
refl 6389
law 6703
subst 6688 6389 6687 6702 6704
* 127 4743
* 435 4762
= 6707 1
* 5 146
* 435 112
* 17 6710
= 6711 70
= 5269 5139
spec 66 127 2990
spec 6713 17 6714
refl 6709
law 6716
subst 6712 146 6686 6715 6717
* 6388 17
= 5260 5270
spec 4774 127 4775
spec 6720 17 6721
* 4793 17
* 5313 112
= 6724 4782
spec 6713 5 6714
refl 6723
law 6727
subst 6725 4793 6388 6726 6728
= 1 6724
* 5313 1
* 435 70
= 6731 6732
* 4898 1
* 583 59
= 6734 6735
all 6736
spec 86 127 2990
spec 6737 5 6738
spec 6733 17 6739
subst 6730 6723 6706 6740 6728
subst 6708 6723 6719 6729 6741
subst 6708 6719 6709 6722 6742
subst 6708 6709 6687 6718 6743
= 6684 5269
* 127 69
refl 6746
law 6747
subst 6745 69 4743 4785 6748
subst 6685 6706 6687 6744 6749
subst 6685 6687 6389 6705 6750
subst 6393 69 112 6683 6751
refl 2995
law 6753
subst 6391 2995 6389 6752 6754
= 6386 324
+ 583 127
= 6757 590
imp 3007 6758
= 3205 590
imp 6760 89
all 6761
imp 6762 89
imp 6763 1102
imp 6764 89
imp 6759 6765
imp 6766 89
= 2997 938
imp 6768 89
all 6769
imp 6770 89
imp 6771 191
= 1097 761
imp 6773 89
all 6774
imp 6775 89
+ 1511 112
= 6777 1035
= 633 6025
imp 6779 89
all 6780
imp 6781 89
+ 6030 127
= 17 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6790 89
imp 6022 6791
imp 6792 89
imp 6793 89
imp 247 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 1618
imp 6803 89
imp 6804 89
imp 3044 6805
imp 6806 89
imp 6807 89
imp 6778 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6776 6822
imp 6823 89
imp 6772 6824
imp 6825 89
imp 3203 2187
imp 3270 2194
imp 6828 89
imp 6829 89
imp 3246 6830
imp 6831 89
imp 6832 89
imp 3211 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 3209 6847
imp 6848 89
imp 6827 6849
imp 6850 89
= 3199 903
imp 6852 89
all 6853
imp 6854 89
imp 6855 1461
= 2997 794
imp 6857 89
all 6858
imp 6859 89
+ 1476 112
= 6861 1156
= 169 3439
imp 6863 89
all 6864
imp 6865 89
imp 6866 286
all 6867
all 6868
s 3017
* 6870 5
s 6871
= 633 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 127
= 17 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
imp 6885 89
imp 6869 6886
imp 6887 89
imp 6888 89
imp 247 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 1544
imp 6898 89
imp 6899 89
imp 3246 6900
imp 6901 89
imp 6902 89
imp 6862 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6860 6917
imp 6918 89
imp 6856 6919
imp 6920 89
imp 3209 3004
= 3425 761
imp 6923 89
all 6924
imp 6925 89
imp 6926 191
imp 6927 89
imp 6922 6928
imp 6929 89
= 6385 70
imp 6930 6931
imp 6921 6932
imp 6851 6933
imp 3423 3754
* 59 590
= 6936 17
imp 6937 89
imp 999 6938
imp 6939 89
imp 6940 89
imp 3490 6941
imp 6942 89
imp 6943 89
imp 3466 6944
imp 6945 89
imp 6946 89
imp 3431 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 3429 6961
imp 6962 89
imp 6935 6963
imp 6964 89
= 3419 1043
imp 6966 89
all 6967
imp 6968 89
imp 6969 1461
= 3199 894
imp 6971 89
all 6972
imp 6973 89
+ 1157 112
= 6975 1119
= 169 3629
imp 6977 89
all 6978
imp 6979 89
imp 6980 286
all 6981
all 6982
s 3219
* 6984 5
s 6985
= 633 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 127
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 6999 89
imp 6983 7000
imp 7001 89
imp 7002 89
imp 247 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 1544
imp 7012 89
imp 7013 89
imp 3466 7014
imp 7015 89
imp 7016 89
imp 6976 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 6974 7031
imp 7032 89
imp 6970 7033
imp 7034 89
imp 3429 3206
= 3975 794
imp 7037 89
all 7038
imp 7039 89
imp 7040 191
imp 7041 89
imp 7036 7042
imp 7043 89
* 5 903
= 7045 324
imp 7044 7046
imp 7035 7047
imp 6965 7048
all 7049
imp 4457 2187
imp 4005 2194
imp 7052 89
imp 7053 89
imp 3656 7054
imp 7055 89
imp 7056 89
imp 4463 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 4462 7071
imp 7072 89
imp 7051 7073
imp 7074 89
= 3611 1511
imp 7076 89
all 7077
imp 7078 89
imp 7079 1461
= 3419 1035
imp 7081 89
all 7082
imp 7083 89
+ 1120 112
= 7085 1148
= 169 4522
imp 7087 89
all 7088
imp 7089 89
imp 7090 286
all 7091
all 7092
s 3439
* 7094 5
s 7095
= 633 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 127
= 17 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
imp 7109 89
imp 7093 7110
imp 7111 89
imp 7112 89
imp 247 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 1544
imp 7122 89
imp 7123 89
imp 3656 7124
imp 7125 89
imp 7126 89
imp 7086 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7084 7141
imp 7142 89
imp 7080 7143
imp 7144 89
imp 4462 3426
= 4508 894
imp 7147 89
all 7148
imp 7149 89
imp 7150 191
imp 7151 89
imp 7146 7152
imp 7153 89
* 5 1043
= 7155 70
imp 7154 7156
imp 7145 7157
imp 7075 7158
all 7159
all 7160
imp 6641 2187
imp 4549 2197
imp 7163 89
imp 7164 89
imp 6647 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 6646 7179
imp 7180 89
imp 7162 7181
imp 7182 89
= 4502 632
imp 7184 89
all 7185
imp 7186 89
imp 7187 1461
= 633 1156
imp 7189 89
all 7190
imp 7191 89
= 1578 1111
imp 4549 2222
imp 7194 89
imp 7195 89
imp 7193 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7192 7210
imp 7211 89
imp 7188 7212
imp 7213 89
= 113 1035
imp 6646 7215
= 6488 127
imp 7217 89
all 7218
imp 7219 89
imp 7220 191
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 2255
imp 7214 7225
imp 7183 7226
all 7227
all 7228
all 7229
spec 2262 590 2990
spec 7230 583 7231
spec 7161 5 7232
spec 7050 1 7233
spec 6934 127 7234
mp 6418 7235 2990
= 3199 5
imp 7237 89
all 7238
imp 7239 89
imp 7240 1461
= 8 794
imp 7242 89
all 7243
imp 7244 89
= 892 1156
imp 3246 6094
imp 7247 89
imp 7248 89
imp 7246 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7245 7263
imp 7264 89
imp 7241 7265
imp 7266 89
= 2427 1
= 1 938
= 938 1
= 1 2427
+ 590 0
s 7272
= 7273 193
add0 583
law 7275
refl 5176
law 7277
subst 7274 5175 583 7276 7278
addS 583 0
law 7280
subst 7268 5176 844 7279 7281
refl 2301
law 7283
subst 7271 2301 844 7282 7284
subst 7270 2301 4826 4856 7285
refl 844
law 7287
subst 7269 844 4826 7286 7288
subst 7268 4826 844 7289 4856
subst 7267 2301 844 7290 2990
mp 6826 7236 7291
mp 6767 7292 2990
refl 6384
law 7294
subst 6756 6383 6388 7293 7295
subst 6387 6389 2995 6755 7296
* 1 4744
+ 4995 7298
= 1 6386
+ 1 5227
* 17 7301
* 5 590
+ 5 7303
* 112 7304
= 7305 1
* 17 5227
+ 70 7307
* 112 7303
+ 148 7309
= 7310 1
+ 4995 7307
+ 5213 7309
= 7313 5215
= 7309 1
* 4995 583
spec 5221 583 5223
* 70 583
* 148 590
= 7319 4780
refl 7318
law 7321
subst 7320 70 4995 5229 7322
= 1 7319
spec 4773 583 5234
subst 7324 7318 7307 7325 7322
subst 7315 7318 7316 7323 7326
subst 7315 7316 7298 7317 7327
refl 7312
law 7329
subst 7314 7307 7298 7328 7330
+ 1 7309
= 7310 7332
refl 7308
law 7334
subst 7333 70 4995 5229 7335
subst 7311 7312 7299 7331 7336
spec 4846 5227 5248
subst 7306 7308 7299 7337 7338
= 6385 1
* 1 4826
* 5 4828
= 7342 1
+ 52 5227
+ 4831 7303
+ 1 7303
= 7345 7346
refl 7344
law 7348
subst 7347 52 1 5148 7349
spec 5154 583 5156
subst 7343 7344 7301 7350 7351
= 6385 59
refl 6383
law 7354
subst 7353 844 4826 7286 7355
subst 7340 7341 7301 7352 7356
subst 6756 6383 7301 7357 7295
subst 6387 7302 7299 7339 7358
subst 7300 6384 7299 7359 7295
+ 17 4744
* 7361 1
* 112 590
+ 112 7363
* 7364 5
= 7365 1
* 4744 1
+ 70 7367
* 7363 5
+ 148 7369
= 7370 1
+ 4995 7367
+ 5213 7369
= 7373 5215
= 7369 1
* 17 5273
* 590 5
* 112 7377
= 7378 324
spec 4886 1 4887
refl 7376
law 7381
subst 7379 5273 5227 7380 7382
* 7363 1
* 112 4885
= 7384 7385
spec 4797 583 4798
spec 7386 1 7387
subst 7375 7376 7307 7383 7388
subst 7375 7307 7298 7328 7389
refl 7372
law 7391
subst 7374 7367 7298 7390 7392
+ 1 7369
= 7370 7394
refl 7368
law 7396
subst 7395 70 4995 5229 7397
subst 7371 7372 7299 7393 7398
* 7364 1
+ 324 7384
= 7400 7401
spec 5303 4744 5304
spec 7402 1 7403
subst 7366 7368 7299 7399 7404
= 6381 64
= 6380 1
* 4826 17
* 4828 112
= 7409 1
+ 4977 4880
+ 5315 4882
= 7412 1
+ 17 4880
+ 112 4882
= 7415 113
refl 7414
law 7417
subst 7416 4880 4744 4888 7418
+ 1 4882
= 7412 7420
refl 7411
law 7422
subst 7421 4977 17 5328 7423
subst 7413 7414 7361 7419 7424
spec 4935 17 4942
subst 7410 7411 7361 7425 7426
= 6380 4782
refl 6378
law 7429
subst 7428 844 4826 7286 7430
subst 7407 7408 7361 7427 7431
refl 6379
law 7433
subst 7406 6378 7361 7432 7434
subst 6382 7362 7299 7405 7435
subst 6382 7299 6384 7360 7436
subst 6382 6384 2995 7297 7437
* 1043 435
s 7439
+ 7440 1
= 7441 2474
imp 7442 89
all 7443
imp 7444 89
+ 2479 7439
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 2471 7454
imp 7455 89
imp 7456 89
imp 247 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 3419 2312
imp 7466 89
all 7467
imp 7468 89
imp 7469 191
= 3316 894
imp 7471 89
all 7472
imp 7473 89
= 3321 1119
imp 3466 3386
imp 7476 89
imp 7477 89
imp 7475 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7474 7492
imp 7493 89
imp 7470 7494
imp 7495 89
imp 7496 4486
imp 7497 89
imp 7498 89
imp 2643 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
= 3611 2264
imp 7508 89
all 7509
imp 7510 89
imp 7511 191
= 3893 1035
imp 7513 89
all 7514
imp 7515 89
= 3898 1148
imp 3656 3926
imp 7518 89
imp 7519 89
imp 7517 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7516 7534
imp 7535 89
imp 7512 7536
imp 7537 89
imp 7538 5432
imp 7539 89
imp 7540 89
imp 2351 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
* 1511 583
s 7550
+ 7551 1
= 7552 2438
imp 7553 89
all 7554
imp 7555 89
+ 2443 7550
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
imp 2435 7565
imp 7566 89
imp 7567 89
imp 247 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 3199 2272
imp 7577 89
all 7578
imp 7579 89
imp 7580 191
= 3133 794
imp 7582 89
all 7583
imp 7584 89
= 3138 1156
imp 3246 3166
imp 7587 89
imp 7588 89
imp 7586 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7585 7603
imp 7604 89
imp 7581 7605
imp 7606 89
* 6380 1
= 583 7608
imp 7607 7609
imp 7576 7610
imp 7549 7611
= 4502 2464
imp 7613 89
all 7614
imp 7615 89
imp 7616 191
= 5453 1156
imp 7618 89
all 7619
imp 7620 89
= 5458 1111
imp 4549 5486
imp 7623 89
imp 7624 89
imp 7622 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7621 7639
imp 7640 89
imp 7617 7641
imp 7642 89
= 794 59
imp 7644 89
imp 7643 7645
imp 7646 89
imp 7647 89
imp 2869 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7496 4485
imp 2643 7657
imp 7656 7658
all 7659
= 4614 2323
imp 7661 89
all 7662
imp 7663 89
imp 7664 191
+ 2323 1
= 7666 1119
imp 7667 89
all 7668
imp 7669 89
+ 2834 112
= 7671 2797
= 633 4068
imp 7673 89
all 7674
imp 7675 89
+ 4073 127
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
imp 4065 7685
imp 7686 89
imp 7687 89
imp 247 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 1618
imp 7697 89
imp 7698 89
imp 4660 7699
imp 7700 89
imp 7701 89
imp 7672 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7670 7716
imp 7717 89
imp 7665 7718
imp 7719 89
imp 7720 2136
imp 7721 89
imp 7722 89
imp 3163 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7538 2092
imp 2351 7732
imp 7731 7733
all 7734
all 7735
spec 6674 2301 6675
spec 7736 435 7737
spec 7660 6378 7738
spec 7612 1 7739
mp 7507 7740 2990
= 7552 5649
imp 7742 89
all 7743
imp 7744 89
+ 5654 7550
= 17 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
imp 7753 89
imp 5648 7754
imp 7755 89
imp 7756 89
imp 247 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
subst 7271 2301 4826 4856 7284
subst 7270 4826 2301 7766 7286
= 736 1513
imp 7768 89
all 7769
imp 7770 89
+ 1518 112
= 17 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 89
imp 1510 7780
imp 7781 89
imp 7782 89
imp 247 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
* 1511 112
s 7792
+ 7793 1
= 7794 1589
imp 7795 89
all 7796
imp 7797 89
+ 1594 7792
= 17 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
imp 7806 89
imp 1586 7807
imp 7808 89
imp 7809 89
imp 247 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7791 7818
spec 884 583 2990
spec 7819 17 7820
mp 1070 7821 2990
subst 7765 844 2301 7767 7822
mp 7465 7741 7823
mp 6337 7824 2990
subst 6377 6379 2995 7438 7825
mp 6376 2990 7826
intro 7827
gen 7828
mp 6339 6375 7829
intro 7830
dne 7831
mp 6306 2990 7832
intro 7833
gen 7834
mp 6269 6305 7835
intro 7836
dne 7837
mp 6267 2990 7838
intro 7839
gen 7840
mp 6265 6266 7841
intro 7842
dne 7843
intro 7844
intro 7845
intro 7846
gen 7847
gen 7848
gen 7849
gen 7850
gen 7851
mp 2411 6239 7852
intro 7853
imp 1460 89
* 17 369
+ 2254 7856
+ 70 7856
= 7857 7858
* 17 632
+ 7860 1
+ 148 1
= 7861 7862
= 7860 148
imp 7863 7864
* 112 634
+ 7866 1
= 7867 8
= 7866 5
imp 7868 7869
all 7870
spec 40 2254 2990
spec 7871 70 7872
spec 7865 7856 7873
* 112 632
+ 7860 7875
= 7876 1
* 18 369
+ 112 17
* 7879 632
= 7880 1
* 193 112
+ 148 7875
= 7882 7883
= 1 435
= 1 5299
mp 2244 2990 2990
intro 7887
intro 7888
mp 2252 2990 7889
intro 7890
dne 7891
= 2681 5
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
= 8 583
imp 7898 89
all 7899
imp 7900 89
imp 7897 7901
spec 1316 127 2990
spec 7902 112 7903
mp 7855 7904 2990
mp 1466 7892 7905
refl 113
law 7907
subst 7886 113 127 7906 7908
refl 127
law 7910
subst 7885 127 113 7909 7911
s 5299
* 7913 112
= 7914 1
+ 17 4762
+ 4995 7916
= 1 7883
= 7883 1
+ 4995 7856
+ 5213 7875
= 7921 5215
= 7875 1
* 17 5773
* 112 6191
= 7925 1
+ 4833 4762
* 112 51
* 112 127
+ 7928 7929
+ 1 7929
= 7930 7931
spec 53 17 2990
refl 7927
law 7934
subst 7932 4833 17 7933 7935
* 112 302
+ 7928 324
= 7937 7938
spec 4819 51 4820
spec 7939 112 7940
subst 7926 7927 7916 7936 7941
= 7875 324
refl 7856
law 7944
subst 7943 369 5773 6179 7945
subst 7923 7924 7916 7942 7946
refl 7920
law 7948
subst 7922 7856 7916 7947 7949
+ 1 7875
= 7883 7951
refl 7858
law 7953
subst 7952 70 4995 5229 7954
subst 7919 7920 7917 7950 7955
subst 7918 7858 7917 7956 7954
+ 51 5786
* 7958 17
+ 5 127
+ 51 7960
* 7961 112
= 7962 1
+ 4995 4762
+ 17 7964
+ 112 5215
+ 5213 113
= 7966 7967
+ 127 8
+ 5 128
= 7969 7970
all 7971
spec 34 17 2990
spec 7972 4995 7973
spec 7968 4762 7974
* 5786 17
+ 4977 7976
* 7960 112
+ 5315 7978
= 7979 1
+ 17 7976
+ 112 7978
= 7982 113
= 7978 1
+ 4995 419
+ 5213 2995
= 7986 5215
spec 6201 17 6202
refl 7985
law 7989
subst 7987 419 4762 7988 7990
* 7960 1
+ 59 3815
= 7992 7993
spec 80 1 2990
spec 79 112 7995
spec 7994 17 7996
subst 7984 7985 7964 7991 7997
refl 7981
law 7999
subst 7983 7976 7964 7998 8000
+ 1 7978
= 7979 8002
refl 7977
law 8004
subst 8003 4977 17 5328 8005
subst 7980 7981 7965 8001 8006
* 7961 1
+ 55 7992
= 8008 8009
spec 4940 5786 4941
spec 8010 17 8011
subst 7963 7977 7965 8007 8012
subst 7963 7965 7917 7975 8013
= 7914 4782
s 113
= 7913 1
+ 5786 51
+ 7960 51
= 8019 1
+ 1 5773
+ 5 302
+ 51 8
= 8022 8023
spec 34 1 2990
spec 33 51 8025
spec 8024 112 8026
+ 1 2415
+ 5 2412
= 8029 8
refl 8028
law 8031
subst 8030 2415 5773 6163 8032
+ 7960 1
= 8034 7970
spec 23 1 2990
spec 22 112 8036
spec 8035 51 8037
subst 8020 8028 8021 8033 8038
subst 8020 8021 7958 8027 8039
s 5786
= 1 8019
+ 5786 0
s 8043
+ 7960 0
s 8045
= 8046 193
add0 5786
law 8048
refl 8044
law 8050
subst 8047 8043 5786 8049 8051
addS 5786 0
law 8053
subst 8020 8044 8041 8052 8054
refl 8018
law 8056
subst 8042 8018 8041 8055 8057
= 7913 193
spec 6161 1 6162
refl 8016
law 8061
subst 8059 113 5786 8060 8062
subst 8017 8041 8018 8058 8063
subst 8017 8018 7958 8040 8064
* 8016 17
refl 8066
law 8067
subst 8015 8016 7958 8065 8068
subst 7915 7959 7917 8014 8069
subst 7915 7917 7858 7957 8070
subst 7884 113 127 7912 8071
* 634 112
= 1 8073
= 18 0
imp 1648 8075
+ 583 435
* 59 8077
= 8078 17
imp 8079 89
imp 999 8080
imp 8081 89
imp 8082 89
imp 1614 8083
imp 8084 89
imp 8085 89
imp 1685 8086
imp 8087 89
imp 8088 89
imp 1650 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 638 8103
imp 8104 89
imp 8076 8105
imp 8106 89
imp 2685 3754
imp 2740 6941
imp 8109 89
imp 8110 89
imp 2716 8111
imp 8112 89
imp 8113 89
imp 2692 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 2690 8128
imp 8129 89
imp 8108 8130
imp 8131 89
= 8073 5968
imp 5967 8133
imp 8132 8134
= 6005 844
imp 8136 89
all 8137
imp 8138 89
imp 8139 191
= 2681 938
imp 8141 89
all 8142
imp 8143 89
+ 1043 112
= 8145 1511
= 633 5894
imp 8147 89
all 8148
imp 8149 89
+ 5899 127
= 17 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 89
imp 5891 8159
imp 8160 89
imp 8161 89
imp 247 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 1618
imp 8171 89
imp 8172 89
imp 6050 8173
imp 8174 89
imp 8175 89
imp 8146 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8144 8190
imp 8191 89
imp 8140 8192
imp 8193 89
= 973 4362
imp 8194 8195
imp 4399 8196
all 8197
= 2997 112
imp 8199 89
all 8200
imp 8201 89
imp 8202 1461
= 113 761
imp 8204 89
all 8205
imp 8206 89
= 1771 1035
imp 3044 1823
imp 8209 89
imp 8210 89
imp 8208 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8207 8225
imp 8226 89
imp 8203 8227
imp 8228 89
s 903
+ 8230 1
= 8231 369
imp 8232 89
all 8233
imp 8234 89
imp 8235 191
= 736 903
imp 8237 89
all 8238
imp 8239 89
= 1912 1476
= 902 6872
imp 8242 89
all 8243
imp 8244 89
+ 6877 435
= 17 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
imp 8253 89
imp 6869 8254
imp 8255 89
imp 8256 89
imp 247 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 1951
imp 8266 89
imp 8267 89
imp 8241 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8240 8282
imp 8283 89
imp 8236 8284
imp 8285 89
= 939 2179
imp 8286 8287
imp 8229 8288
all 8289
all 8290
spec 2185 127 2990
spec 8291 112 8292
spec 8198 17 8293
spec 8135 18 8294
mp 2218 8295 2990
= 2681 634
imp 8297 89
all 8298
imp 8299 89
imp 8300 191
= 902 583
imp 8302 89
all 8303
imp 8304 89
= 5883 794
imp 2716 5946
imp 8307 89
imp 8308 89
imp 8306 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8305 8323
imp 8324 89
imp 8301 8325
imp 8326 89
= 113 0
imp 5877 8328
+ 590 127
* 59 8330
= 8331 17
imp 8332 89
imp 999 8333
imp 8334 89
imp 8335 89
imp 5943 8336
imp 8337 89
imp 8338 89
imp 5919 8339
imp 8340 89
imp 8341 89
imp 5884 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 5882 8356
imp 8357 89
imp 8329 8358
imp 8359 89
imp 8327 8360
imp 8132 8361
= 1097 844
imp 8363 89
all 8364
imp 8365 89
imp 8366 191
= 2681 590
imp 8368 89
all 8369
imp 8370 89
= 8145 894
imp 1147 8173
imp 8373 89
imp 8374 89
imp 8372 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8371 8389
imp 8390 89
imp 8367 8391
imp 8392 89
imp 8139 216
imp 8170 1692
imp 8395 89
imp 8396 89
imp 6050 8397
imp 8398 89
imp 8399 89
imp 8146 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8144 8414
imp 8415 89
imp 8394 8416
imp 8417 89
imp 8393 8418
imp 4399 8419
all 8420
= 2997 369
imp 8422 89
all 8423
imp 8424 89
imp 8425 191
= 736 761
imp 8427 89
all 8428
imp 8429 89
= 1912 1035
imp 3044 1951
imp 8432 89
imp 8433 89
imp 8431 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8430 8448
imp 8449 89
imp 8426 8450
imp 8451 89
imp 8235 216
imp 8265 2010
imp 8454 89
imp 8455 89
imp 8241 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8240 8470
imp 8471 89
imp 8453 8472
imp 8473 89
imp 8452 8474
imp 8229 8475
all 8476
all 8477
spec 2036 127 2990
spec 8478 112 8479
spec 8421 17 8480
spec 8362 5 8481
mp 2218 8482 2990
mp 2243 8483 2990
mp 8107 8296 8484
refl 5764
law 8486
subst 8074 5764 7878 8485 8487
subst 7881 5764 7858 8072 8488
+ 5213 7916
+ 5 8490
= 1 7880
+ 5 17
* 8493 5773
+ 17 112
* 8495 6191
= 8496 1
+ 6188 7916
+ 17 6686
+ 8499 1
+ 6686 1
+ 17 8501
= 8500 8502
+ 112 8
= 159 8504
all 8505
spec 23 5 2990
spec 8506 5213 8507
spec 8503 7916 8508
+ 5774 7924
* 17 6191
+ 8511 7925
= 8512 1
+ 6188 7924
+ 8499 7925
= 8515 8500
refl 8514
law 8517
subst 8516 7924 7916 7942 8518
+ 1 7925
= 8512 8520
= 8511 1
+ 4833 6686
+ 1 6686
= 8523 8524
refl 5777
law 8526
subst 8525 4831 5 4837 8527
spec 4843 112 4849
subst 8522 5777 6188 8528 8529
refl 8510
law 8531
subst 8521 5774 6188 8530 8532
subst 8513 8514 8498 8519 8533
* 8495 1
+ 70 324
= 8535 8536
* 135 1
+ 324 59
= 8538 8539
all 8540
spec 80 5 2990
spec 8541 17 8542
spec 8537 5773 8543
subst 8497 8510 8498 8534 8544
subst 8497 8498 8491 8509 8545
* 8493 369
* 8495 632
= 8548 8535
refl 8547
law 8550
subst 8549 369 5773 6179 8551
= 7880 5968
spec 5787 5 5788
refl 7878
law 8555
subst 8553 18 8493 8554 8556
subst 7881 8547 8494 8552 8557
subst 7881 8494 8491 8546 8558
subst 8492 7878 8491 8559 8556
+ 6188 7856
+ 8499 7875
= 8562 8500
refl 8561
law 8564
subst 8563 7856 7916 7947 8565
= 7876 7951
= 7860 1
= 7860 70
refl 2254
law 8570
subst 8569 369 5773 6179 8571
subst 8568 5774 6188 8530 8572
refl 7857
law 8574
subst 8567 2254 6188 8573 8575
subst 7877 8561 8498 8566 8576
subst 7877 8498 8491 8509 8577
subst 7877 8491 7878 8560 8578
subst 7877 7878 7858 8489 8579
mp 7859 7874 8580
mp 2255 2990 8581
intro 8582
= 7860 64
= 1 112
imp 2764 191
imp 2685 8586
imp 4252 191
imp 4225 8588
all 8589
spec 1760 127 2990
spec 8590 112 8591
spec 8587 17 8592
mp 1460 8593 2990
mp 2218 8594 2990
refl 17
law 8596
subst 8585 17 0 8595 8597
* 0 5
= 5968 8599
= 1 17
imp 8327 191
imp 8300 8602
spec 8590 369 8591
spec 8603 5 8604
= 128 632
imp 8606 89
all 8607
imp 8608 89
= 2245 5
imp 8610 89
all 8611
imp 8612 89
imp 8613 7896
imp 2685 8614
= 1097 5
imp 8616 89
all 8617
imp 8618 89
imp 108 8619
imp 4225 8620
all 8621
spec 125 632 2990
spec 8622 112 8623
spec 8615 369 8624
mp 1460 8625 2990
spec 102 112 2990
mp 8609 8626 8627
mp 1572 8605 8628
mp 2243 8629 2990
refl 5
law 8631
subst 8601 5 0 8630 8632
* 0 632
= 8634 1
= 1 8599
spec 49 1 2990
refl 48
law 8638
subst 8636 48 0 8637 8639
* 0 5773
spec 49 5773 2990
= 8634 48
* 0 369
refl 8644
law 8645
subst 8643 369 5773 6179 8646
subst 8635 8641 0 8642 8647
subst 8635 0 48 8640 8648
subst 8600 0 5 8633 8649
subst 8584 0 17 8598 8650
mp 2255 2990 8651
intro 8652
mp 7855 8583 8653
intro 8654
dne 8655
intro 8656
intro 8657
intro 8658
gen 8659
gen 8660
gen 8661
gen 8662
gen 8663
mp 2263 7854 8664
intro 8665
imp 1765 89
= 902 5
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
= 8 435
imp 8673 89
all 8674
imp 8675 89
imp 8672 8676
spec 1316 112 2990
spec 8677 17 8678
mp 8667 8679 2990
= 5764 2254
= 736 905
imp 8682 89
all 8683
imp 8684 89
+ 910 112
= 17 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8685 8691
imp 8692 89
imp 8693 89
imp 901 8694
imp 8695 89
imp 8696 89
imp 247 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
spec 888 127 2990
= 8073 7860
* 844 127
= 8710 7866
* 938 435
* 127 844
= 8712 8713
= 69 193
imp 8715 89
all 8716
= 59 0
imp 8718 89
spec 198 59 2990
= 0 59
= 0 1
imp 8722 89
imp 315 8723
spec 189 0 2990
spec 8724 59 8725
= 302 148
imp 8727 89
all 8728
imp 8729 89
imp 315 8730
imp 564 8731
spec 322 5 2990
spec 8732 1 8733
imp 7791 315
spec 1726 583 2990
spec 8735 5 8736
mp 1820 8737 2990
mp 311 8734 8738
imp 6263 315
spec 1726 112 2990
spec 8740 1 8741
mp 999 8742 2990
mp 315 8739 8743
mp 319 8726 8744
= 1 69
refl 59
law 8747
subst 8746 59 0 2990 8748
mp 8721 8745 8749
intro 8750
mp 8719 8720 8751
* 903 583
* 435 938
= 8753 8754
* 8753 193
* 8754 193
= 8756 8757
* 1043 590
* 8759 193
* 583 903
* 8761 193
= 8760 8762
= 8759 8761
imp 8763 8764
* 1511 761
* 8766 193
= 8767 221
= 8766 5
imp 8768 8769
all 8770
spec 229 8753 2990
spec 8771 8754 8772
spec 8765 1 8773
* 8759 1
* 8761 1
= 8775 8776
* 8759 419
= 8778 1
* 903 4778
* 8754 69
* 1043 4779
= 8782 1
* 903 112
* 1043 127
= 8785 1
* 938 17
* 8787 5
* 8788 435
* 8784 17
* 8790 583
= 8791 1
* 5 5200
* 435 590
* 17 8794
* 5 8795
+ 8793 8796
* 8761 419
= 1 8798
= 8798 1
+ 435 8794
* 8801 4743
* 583 761
+ 583 8803
* 8804 4762
= 8805 1
* 435 4743
* 8794 4743
+ 8807 8808
* 583 4762
* 8803 4762
+ 8810 8811
= 8812 1
+ 8793 8808
* 17 5256
+ 8815 8811
+ 8815 1
= 8816 8817
= 8811 1
* 5 4752
* 435 8820
* 112 761
* 17 8822
* 583 8823
= 8824 1
* 435 4752
* 5 8826
* 583 8822
* 17 8828
= 8829 70
= 8828 1
* 5200 590
spec 5282 590 5283
* 5313 590
* 5316 761
* 1 761
= 8835 8836
refl 8834
law 8838
subst 8837 5313 5200 5322 8839
= 1 8835
* 5316 1
* 583 324
= 8842 8843
* 7377 1
* 590 59
= 8845 8846
all 8847
spec 86 435 2990
spec 8848 17 8849
spec 8844 590 8850
subst 8841 8834 8826 8851 8839
subst 8831 8834 8832 8840 8852
subst 8831 8832 8795 8833 8853
refl 8827
law 8855
subst 8830 8826 8795 8854 8856
* 5 435
* 8858 4752
= 7367 7376
spec 4774 435 4775
spec 8860 4752 8861
* 435 5
* 8863 4752
* 4880 8822
* 1 8822
= 8865 8866
spec 5274 5 5275
refl 8864
law 8869
subst 8867 8863 8858 8868 8870
= 1 8865
* 4880 1
* 583 70
= 8873 8874
spec 8848 5 8849
spec 8875 4752 8876
subst 8872 8864 8821 8877 8870
subst 8825 8864 8859 8871 8878
subst 8825 8859 8827 8862 8879
subst 8825 8827 8796 8857 8880
* 590 4743
* 435 8882
* 761 4762
* 583 8884
= 8885 5273
= 8884 1
* 5 4900
* 761 112
* 17 8889
= 8890 70
* 761 1
= 8892 8836
spec 66 590 2990
spec 8893 17 8894
refl 8888
law 8896
subst 8891 4900 4752 8895 8897
* 7303 17
* 17 761
* 8900 1
* 17 8892
= 8901 8902
spec 4774 590 4775
spec 8903 17 8904
* 7377 17
* 761 17
* 8907 112
= 8908 4782
spec 8893 5 8894
refl 8906
law 8911
subst 8909 7377 7303 8910 8912
= 1 8908
* 8907 1
* 761 70
= 8915 8916
* 794 5
* 8918 1
* 794 59
= 8919 8920
all 8921
spec 86 590 2990
spec 8922 5 8923
spec 8917 17 8924
subst 8914 8906 8882 8925 8912
subst 8887 8906 8899 8913 8926
subst 8887 8899 8888 8905 8927
subst 8887 8888 8820 8898 8928
refl 8883
law 8930
subst 8886 8882 8820 8929 8931
* 8803 1
* 583 8892
= 8933 8934
spec 8848 590 8849
spec 8935 4743 8936
subst 8819 8883 8821 8932 8937
subst 8819 8821 8796 8881 8938
refl 8814
law 8940
subst 8818 8808 8796 8939 8941
+ 1 8811
= 8812 8943
= 8810 1
* 5 5313
* 17 5316
= 8947 70
refl 8946
law 8949
subst 8948 5313 5200 5322 8950
* 8858 17
spec 8860 17 8861
* 8863 17
* 4880 112
= 8955 4782
refl 8954
law 8957
subst 8956 8863 8858 8868 8958
= 1 8955
spec 8875 17 8876
subst 8960 8954 8807 8961 8958
subst 8945 8954 8952 8959 8962
subst 8945 8952 8946 8953 8963
subst 8945 8946 8793 8951 8964
refl 8809
law 8966
subst 8944 8807 8793 8965 8967
subst 8813 8814 8797 8942 8968
* 8804 1
+ 5273 8933
= 8970 8971
* 3959 1
+ 4885 59
= 8973 8974
all 8975
spec 80 435 2990
spec 8976 8794 8977
spec 8972 4743 8978
subst 8806 8809 8797 8969 8979
* 8801 69
* 8804 419
= 8982 8970
refl 8981
law 8984
subst 8983 69 4743 4785 8985
= 8798 4951
= 8761 1
* 435 4828
+ 51 761
* 583 8990
= 8991 1
* 435 51
+ 8993 8794
* 583 51
+ 8995 8803
+ 1 8803
= 8996 8997
spec 53 435 2990
refl 8994
law 9000
subst 8998 8993 435 8999 9001
* 583 302
+ 8995 5273
= 9003 9004
* 590 8
+ 7377 4885
= 9006 9007
all 9008
spec 74 435 2990
spec 9009 51 9010
spec 9005 590 9011
subst 8992 8994 8801 9002 9012
= 8761 5273
= 903 1
+ 1 761
= 3205 9016
spec 15 590 2990
spec 9017 51 9018
= 1 2272
= 2272 1
+ 761 0
s 9022
= 9023 193
add0 590
law 9025
refl 7273
law 9027
subst 9024 7272 590 9026 9028
addS 590 0
law 9030
subst 9021 7273 938 9029 9031
refl 2427
law 9033
subst 9020 2427 938 9032 9034
subst 9015 2427 4828 9019 9035
refl 8754
law 9037
subst 9014 938 4828 9036 9038
subst 8988 8989 8801 9013 9039
refl 8781
law 9041
subst 8987 8754 8801 9040 9042
subst 8800 8981 8802 8986 9043
subst 8800 8802 8797 8980 9044
subst 8799 8781 8797 9045 9042
+ 4743 8820
* 9047 435
+ 4762 8823
* 9049 583
= 9050 1
* 4743 435
* 8820 435
+ 9052 9053
* 4762 583
* 8823 583
+ 9055 9056
= 9057 1
+ 8793 9053
+ 8815 9056
= 9060 8817
= 9056 1
* 4752 435
* 5 9063
* 8822 583
* 17 9065
= 9066 70
= 9065 1
* 590 435
* 17 9069
* 761 583
* 112 9071
= 9072 324
spec 8893 435 8894
refl 9070
law 9075
subst 9073 9069 8794 9074 9076
* 8822 1
* 112 8892
= 9078 9079
spec 4797 590 4798
spec 9080 435 9081
subst 9068 9070 8795 9077 9082
refl 9064
law 9084
subst 9067 9063 8795 9083 9085
* 8823 1
* 17 9078
= 9087 9088
spec 4774 4752 4775
spec 9089 435 9090
subst 9062 9064 8796 9086 9091
refl 9059
law 9093
subst 9061 9053 8796 9092 9094
+ 1 9056
= 9057 9096
spec 4770 435 4776
refl 9054
law 9099
subst 9097 9052 8793 9098 9100
subst 9058 9059 8797 9095 9101
* 9049 1
+ 4768 9087
= 9103 9104
+ 7929 5
* 9106 1
* 7929 1
+ 9108 59
= 9107 9109
all 9110
spec 80 4743 2990
spec 9111 8820 9112
spec 9105 435 9113
subst 9051 9054 8797 9102 9114
= 8791 5227
= 8790 1
* 4753 5
+ 112 8822
* 9119 17
= 9120 1
* 4752 5
+ 69 9122
* 8822 17
+ 419 9124
= 9125 1
+ 4743 9122
+ 4762 9124
= 9128 4764
= 9124 1
* 17 7303
* 112 8900
= 9132 1
* 4743 590
spec 4770 590 4776
* 69 590
* 419 761
= 9137 8836
refl 9136
law 9139
subst 9138 69 4743 4785 9140
= 1 9137
spec 4792 590 4799
subst 9142 9136 9131 9143 9140
subst 9133 9136 9134 9141 9144
subst 9133 9134 8820 9135 9145
* 17 7377
* 112 8907
= 9148 324
refl 9147
law 9150
subst 9149 7377 7303 8910 9151
spec 9080 5 9081
subst 9130 9147 9131 9152 9153
subst 9130 9131 8820 9146 9154
refl 9127
law 9156
subst 9129 9122 8820 9155 9157
+ 1 9124
= 9125 9159
refl 9123
law 9161
subst 9160 69 4743 4785 9162
subst 9126 9127 9047 9158 9163
* 9119 1
+ 324 9078
= 9165 9166
spec 5303 4752 5304
spec 9167 5 9168
subst 9121 9123 9047 9164 9169
= 8790 4995
= 8784 1
* 8990 112
= 9173 1
+ 5315 8889
= 9175 1
+ 112 8889
= 9177 113
refl 4981
law 9179
subst 9178 4900 4752 8895 9180
+ 1 8889
= 9175 9182
refl 4978
law 9184
subst 9183 4977 17 5328 9185
subst 9176 4981 4753 9181 9186
* 8990 1
+ 55 8892
= 9188 9189
spec 4940 590 4941
spec 9190 17 9191
subst 9174 4978 4753 9187 9192
= 8784 4782
refl 8787
law 9195
subst 9194 938 4828 9036 9196
subst 9172 4974 4753 9193 9197
refl 8788
law 9199
subst 9171 8787 4753 9198 9200
subst 9117 9118 9047 9170 9201
refl 8789
law 9203
subst 9116 8788 9047 9202 9204
subst 8792 9048 8797 9115 9205
subst 8792 8797 8781 9046 9206
= 1 8791
* 1511 435
s 9209
+ 9210 1
= 9211 1589
imp 9212 89
all 9213
imp 9214 89
+ 1594 9209
= 17 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 89
imp 1586 9224
imp 9225 89
imp 9226 89
imp 247 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
* 1476 583
s 9236
+ 9237 1
= 9238 1660
imp 9239 89
all 9240
imp 9241 89
+ 1665 9236
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
imp 1657 9251
imp 9252 89
imp 9253 89
imp 247 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
+ 938 127
= 9263 903
+ 1921 1
= 9265 903
imp 9266 89
all 9267
imp 9268 89
= 435 0
imp 9269 9270
= 2997 1043
imp 9272 89
all 9273
imp 9274 89
= 6861 1157
= 902 6986
imp 9277 89
all 9278
imp 9279 89
+ 6991 435
= 17 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9280 9286
imp 9287 89
imp 9288 89
imp 6983 9289
imp 9290 89
imp 9291 89
imp 247 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
* 59 794
= 9301 17
imp 9302 89
imp 999 9303
imp 9304 89
imp 9305 89
imp 6897 9306
imp 9307 89
imp 9308 89
imp 9300 9309
imp 9310 89
imp 9311 89
imp 9276 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9275 9326
imp 9327 89
imp 9271 9328
imp 9329 89
+ 1587 1
= 9331 1043
imp 9332 89
all 9333
imp 9334 89
= 583 0
imp 9335 9336
= 3199 1511
imp 9338 89
all 9339
imp 9340 89
= 6975 1120
= 902 7096
imp 9343 89
all 9344
imp 9345 89
+ 7101 435
= 17 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
imp 9354 89
imp 7093 9355
imp 9356 89
imp 9357 89
imp 247 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
* 59 894
= 9367 17
imp 9368 89
imp 999 9369
imp 9370 89
imp 9371 89
imp 7011 9372
imp 9373 89
imp 9374 89
imp 9366 9375
imp 9376 89
imp 9377 89
imp 9342 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9341 9392
imp 9393 89
imp 9337 9394
imp 9395 89
+ 903 435
= 9397 1043
* 1157 590
s 9399
+ 9400 1
= 9401 5894
imp 9402 89
all 9403
imp 9404 89
+ 5899 9399
= 17 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 9413 89
imp 5891 9414
imp 9415 89
imp 9416 89
imp 247 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
* 8784 1
* 9426 583
= 9427 8785
imp 8705 9428
imp 9262 9429
imp 9425 9430
imp 9398 9431
imp 9396 9432
+ 1658 1
= 9434 1511
imp 9435 89
all 9436
imp 9437 89
= 590 0
imp 9438 9439
= 3419 1476
imp 9441 89
all 9442
imp 9443 89
= 7085 3017
= 169 4633
imp 9446 89
all 9447
imp 9448 89
imp 9449 286
all 9450
all 9451
s 3629
* 9453 5
s 9454
= 902 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 435
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
imp 9468 89
imp 9452 9469
imp 9470 89
imp 9471 89
imp 247 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
* 59 1035
= 9481 17
imp 9482 89
imp 999 9483
imp 9484 89
imp 9485 89
imp 7121 9486
imp 9487 89
imp 9488 89
imp 9480 9489
imp 9490 89
imp 9491 89
imp 9445 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9444 9506
imp 9507 89
imp 9440 9508
imp 9509 89
+ 1043 583
= 9511 1511
* 1120 761
s 9513
+ 9514 1
= 9515 6025
imp 9516 89
all 9517
imp 9518 89
+ 6030 9513
= 17 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9519 9525
imp 9526 89
imp 9527 89
imp 6022 9528
imp 9529 89
imp 9530 89
imp 247 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
= 6936 9209
imp 5700 9540
imp 8170 9541
imp 9539 9542
imp 9512 9543
imp 9510 9544
all 9545
+ 5892 1
= 9547 1476
imp 9548 89
all 9549
imp 9550 89
= 761 0
imp 9551 9552
= 3611 1157
imp 9554 89
all 9555
imp 9556 89
+ 3017 112
= 9558 3219
= 169 6578
imp 9560 89
all 9561
imp 9562 89
imp 9563 286
all 9564
all 9565
s 4522
* 9567 5
s 9568
= 902 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 435
= 17 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
imp 9582 89
imp 9566 9583
imp 9584 89
imp 9585 89
imp 247 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
= 633 9455
imp 9595 89
all 9596
imp 9597 89
+ 9460 127
= 17 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9598 9604
imp 9605 89
imp 9606 89
imp 9452 9607
imp 9608 89
imp 9609 89
imp 247 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
* 59 1156
= 9619 17
imp 9620 89
imp 999 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 89
imp 9594 9627
imp 9628 89
imp 9629 89
imp 9559 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9557 9644
imp 9645 89
imp 9553 9646
imp 9647 89
+ 1511 590
= 9649 1476
imp 7791 1186
imp 6802 9651
imp 8265 9652
imp 9650 9653
imp 9648 9654
all 9655
all 9656
+ 6023 1
= 9658 1157
imp 9659 89
all 9660
imp 9661 89
= 794 0
imp 9662 9663
= 4502 1120
imp 9665 89
all 9666
imp 9667 89
+ 3219 112
= 9669 3439
s 4625
= 169 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 286
all 9676
all 9677
s 4633
* 9679 5
s 9680
= 902 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 435
= 17 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
imp 9694 89
imp 9678 9695
imp 9696 89
imp 9697 89
imp 247 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
= 633 9569
imp 9707 89
all 9708
imp 9709 89
+ 9574 127
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 9566 9719
imp 9720 89
imp 9721 89
imp 247 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
* 59 1119
= 9731 17
imp 9732 89
imp 999 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 9706 9739
imp 9740 89
imp 9741 89
imp 9670 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9668 9756
imp 9757 89
imp 9664 9758
imp 9759 89
imp 999 9302
imp 6897 9761
imp 9300 9762
imp 9276 9763
imp 9760 9764
all 9765
all 9766
all 9767
+ 6870 1
= 9769 1120
imp 9770 89
all 9771
imp 9772 89
imp 9773 1102
= 4614 3017
imp 9775 89
all 9776
imp 9777 89
+ 3439 112
= 9779 3629
s 6570
= 169 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 286
all 9786
all 9787
s 6578
* 9789 5
s 9790
= 902 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 435
= 17 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
imp 9804 89
imp 9788 9805
imp 9806 89
imp 9807 89
imp 247 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
= 633 9681
imp 9817 89
all 9818
imp 9819 89
+ 9686 127
= 17 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9820 9826
imp 9827 89
imp 9828 89
imp 9678 9829
imp 9830 89
imp 9831 89
imp 247 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 1190
imp 9841 89
imp 9842 89
imp 9816 9843
imp 9844 89
imp 9845 89
imp 9780 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9778 9860
imp 9861 89
imp 9774 9862
imp 9863 89
imp 7011 1443
imp 9366 9865
imp 9342 9866
imp 9864 9867
all 9868
all 9869
all 9870
all 9871
+ 6984 1
= 9873 583
imp 9874 89
all 9875
imp 9876 89
imp 9877 1102
= 1104 3219
imp 9879 89
all 9880
imp 9881 89
= 1109 4522
v n23
s 9884
= 169 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 286
all 9890
all 9891
s 9671
* 9893 5
s 9894
= 902 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 435
= 17 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
imp 9908 89
imp 9892 9909
imp 9910 89
imp 9911 89
imp 247 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 1193
imp 9921 89
imp 9922 89
imp 9883 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9882 9937
imp 9938 89
imp 9878 9939
imp 9940 89
= 1033 3017
imp 9480 1444
imp 9942 9943
imp 9941 9944
all 9945
all 9946
all 9947
all 9948
all 9949
spec 1453 903 2990
spec 9950 938 9951
spec 9872 435 9952
spec 9768 127 9953
spec 9657 8784 9954
spec 9546 8787 9955
spec 9433 5 9956
mp 9330 9957 2990
= 9397 1
s 8330
+ 761 435
s 9961
= 9962 193
refl 9960
law 9964
subst 9963 8330 761 2990 9965
+ 127 590
+ 51 9967
= 1 9962
= 9962 1
+ 9967 51
+ 435 761
+ 9972 51
= 9973 1
+ 127 4828
+ 435 302
+ 51 2245
= 9976 9977
+ 583 8
+ 5 1104
= 9979 9980
all 9981
spec 34 127 2990
spec 9982 51 9983
spec 9978 590 9984
+ 127 2427
+ 435 2272
= 9987 2245
refl 9986
law 9989
subst 9988 2427 4828 9019 9990
+ 9972 1
+ 435 3205
= 9992 9993
+ 3831 1
= 9995 9979
all 9996
spec 23 127 2990
spec 9997 590 9998
spec 9994 51 9999
subst 9974 9986 9975 9991 10000
subst 9974 9975 9968 9985 10001
s 9967
= 1 9973
+ 9967 0
s 10005
+ 9972 0
s 10007
= 10008 193
add0 9967
law 10010
refl 10006
law 10012
subst 10009 10005 9967 10011 10013
addS 9967 0
law 10015
subst 9974 10006 10003 10014 10016
refl 9971
law 10018
subst 10004 9971 10003 10017 10019
spec 9017 127 9018
subst 9963 8330 9967 10021 9965
subst 9970 10003 9971 10020 10022
subst 9970 9971 9968 10002 10023
subst 9969 9960 9968 10024 9965
+ 4828 127
+ 8990 435
= 10027 1
+ 51 8330
+ 51 9961
= 10030 302
refl 10029
law 10032
subst 10031 8330 9967 10021 10033
+ 8990 1
+ 51 3205
= 10035 10036
+ 4936 1
= 10038 8023
all 10039
spec 23 51 2990
spec 10040 590 10041
spec 10037 127 10042
subst 10028 10029 9968 10034 10043
+ 1 435
= 9397 10045
refl 9263
law 10047
subst 10046 938 4828 9036 10048
subst 9959 10026 9968 10044 10049
subst 9959 9968 9960 10025 10050
subst 9959 9960 903 9966 10051
mp 9264 9958 10052
= 2681 1478
imp 10054 89
all 10055
imp 10056 89
+ 1483 583
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10065 89
imp 1475 10066
imp 10067 89
imp 10068 89
imp 247 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
= 736 1159
imp 10078 89
all 10079
imp 10080 89
+ 1164 112
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10081 10087
imp 10088 89
imp 10089 89
imp 1155 10090
imp 10091 89
imp 10092 89
imp 247 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
* 1157 112
s 10102
+ 10103 1
= 10104 5894
imp 10105 89
all 10106
imp 10107 89
+ 5899 10102
= 17 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 10116 89
imp 5891 10117
imp 10118 89
imp 10119 89
imp 247 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10101 10128
spec 884 761 2990
spec 10129 112 10130
mp 10077 10131 2990
mp 9262 10053 10132
= 736 1478
imp 10134 89
all 10135
imp 10136 89
+ 1483 112
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 1475 10146
imp 10147 89
imp 10148 89
imp 247 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
* 1476 112
s 10158
+ 10159 1
= 10160 1660
imp 10161 89
all 10162
imp 10163 89
+ 1665 10158
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 89
imp 1657 10173
imp 10174 89
imp 10175 89
imp 247 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10157 10184
spec 884 590 2990
spec 10185 17 10186
mp 1796 10187 2990
mp 9235 10133 10188
mp 965 10189 2990
subst 9208 8789 8784 10190 9204
subst 8786 8789 8781 9207 10191
* 1043 1
= 8782 10193
= 8330 761
imp 3203 9336
imp 3270 9372
imp 10197 89
imp 10198 89
imp 3246 10199
imp 10200 89
imp 10201 89
imp 3211 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 3209 10216
imp 10217 89
imp 10196 10218
imp 10219 89
imp 3423 9439
imp 3490 9486
imp 10222 89
imp 10223 89
imp 3466 10224
imp 10225 89
imp 10226 89
imp 3431 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 3429 10241
imp 10242 89
imp 10221 10243
imp 10244 89
= 9961 794
= 1097 1159
imp 10247 89
all 10248
imp 10249 89
+ 1164 590
= 17 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
imp 10258 89
imp 1155 10259
imp 10260 89
imp 10261 89
imp 247 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
* 324 590
= 10271 127
imp 8705 10272
imp 10077 10273
imp 10270 10274
imp 10246 10275
imp 10245 10276
imp 4457 9552
imp 4005 9624
imp 10279 89
imp 10280 89
imp 3656 10281
imp 10282 89
imp 10283 89
imp 4463 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 4462 10298
imp 10299 89
imp 10278 10300
imp 10301 89
+ 794 583
= 10303 894
= 2997 1122
imp 10305 89
all 10306
imp 10307 89
+ 1127 761
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 1118 10317
imp 10318 89
imp 10319 89
imp 247 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
= 1185 435
imp 5700 10329
imp 1184 10330
imp 10328 10331
imp 10304 10332
imp 10302 10333
all 10334
imp 4506 9663
imp 4573 9736
imp 10337 89
imp 10338 89
imp 4549 10339
imp 10340 89
imp 10341 89
imp 4514 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 4512 10356
imp 10357 89
imp 10336 10358
imp 10359 89
+ 894 590
= 10361 1035
imp 7791 9302
imp 3068 10363
imp 3044 10364
imp 10362 10365
imp 10360 10366
all 10367
all 10368
= 894 0
imp 6486 10370
* 59 1148
= 10372 17
imp 10373 89
imp 999 10374
imp 10375 89
imp 10376 89
imp 6518 10377
imp 10378 89
imp 10379 89
imp 4660 10380
imp 10381 89
imp 10382 89
imp 6494 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 6492 10397
imp 10398 89
imp 10371 10399
imp 10400 89
imp 999 9368
imp 3270 10402
imp 3246 10403
imp 3211 10404
imp 10401 10405
all 10406
all 10407
all 10408
= 6559 1119
imp 10410 89
all 10411
imp 10412 89
imp 10413 1102
+ 1119 1
= 10415 1148
imp 10416 89
all 10417
imp 10418 89
+ 2797 112
= 10420 2918
= 633 4635
imp 10422 89
all 10423
imp 10424 89
+ 4640 127
= 17 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10425 10431
imp 10432 89
imp 10433 89
imp 4632 10434
imp 10435 89
imp 10436 89
imp 247 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 1190
imp 10446 89
imp 10447 89
imp 6605 10448
imp 10449 89
imp 10450 89
imp 10421 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10419 10465
imp 10466 89
imp 10414 10467
imp 10468 89
imp 3490 1443
imp 3466 10470
imp 3431 10471
imp 10469 10472
all 10473
all 10474
all 10475
all 10476
+ 3219 1
= 10478 583
imp 10479 89
all 10480
imp 10481 89
imp 10482 1102
= 1104 1111
imp 10484 89
all 10485
imp 10486 89
= 1109 3323
= 169 9884
imp 10489 89
all 10490
imp 10491 89
imp 10492 286
all 10493
all 10494
* 9671 5
s 10496
= 902 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 435
= 17 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
imp 10510 89
imp 10495 10511
imp 10512 89
imp 10513 89
imp 247 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 1193
imp 10523 89
imp 10524 89
imp 10488 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10487 10539
imp 10540 89
imp 10483 10541
imp 10542 89
= 1033 1148
imp 3656 1444
imp 10544 10545
imp 10543 10546
all 10547
all 10548
all 10549
all 10550
all 10551
spec 1453 761 2990
spec 10552 590 10553
spec 10477 583 10554
spec 10409 127 10555
spec 10369 112 10556
spec 10335 17 10557
spec 10277 5 10558
mp 10220 10559 2990
mp 10195 10560 2990
mp 10077 10561 2990
mp 1796 10562 2990
mp 965 10563 2990
refl 8780
law 10565
subst 10194 4778 112 10564 10566
subst 8783 8784 8781 10192 10567
* 17 8803
* 5 10569
+ 4745 10570
= 1 8782
* 8990 4745
+ 51 794
* 17 7363
* 10574 10575
= 10576 1
* 51 4745
* 761 4745
+ 10578 10579
* 51 10575
* 794 10575
+ 10581 10582
= 10583 1
+ 4745 10579
+ 10575 10582
+ 10575 1
= 10586 10587
= 10582 1
* 761 4744
* 5 10590
* 794 7363
* 17 10592
= 10593 70
= 10592 1
* 17 9071
* 794 590
* 112 10597
= 10598 324
* 794 1
* 1 794
= 10600 10601
spec 66 761 2990
spec 10602 583 10603
refl 10596
law 10605
subst 10599 9071 8803 10604 10606
* 8900 583
* 112 794
* 10609 1
* 112 10600
= 10610 10611
spec 4797 761 4798
spec 10612 583 10613
* 8907 583
* 794 112
* 10616 590
= 10617 4780
spec 10602 17 10603
refl 10615
law 10620
subst 10618 8907 8900 10619 10621
= 1 10617
* 10616 1
* 794 324
= 10624 10625
* 894 5
* 10627 1
* 894 59
= 10628 10629
all 10630
spec 86 761 2990
spec 10631 17 10632
spec 10626 583 10633
subst 10623 10615 10590 10634 10621
subst 10595 10615 10608 10622 10635
subst 10595 10608 10596 10614 10636
subst 10595 10596 10569 10607 10637
refl 10591
law 10639
subst 10594 10590 10569 10638 10640
* 5 761
* 10642 4744
* 17 794
* 10644 1
* 17 10600
= 10645 10646
spec 4774 761 4775
spec 10647 4744 10648
* 4911 4744
* 794 17
* 10651 7363
* 1 7363
= 10652 10653
spec 10602 5 10603
refl 10650
law 10656
subst 10654 4911 10642 10655 10657
= 1 10652
* 10651 1
* 794 70
= 10660 10661
spec 10631 5 10632
spec 10662 4744 10663
subst 10659 10650 10579 10664 10657
subst 10589 10650 10643 10658 10665
subst 10589 10643 10591 10649 10666
subst 10589 10591 10570 10641 10667
refl 10585
law 10669
subst 10588 10579 10570 10668 10670
+ 1 10582
= 10583 10672
spec 56 4745 2990
refl 10580
law 10675
subst 10673 10578 4745 10674 10676
subst 10584 10585 10571 10671 10677
* 10574 1
+ 55 10600
= 10679 10680
spec 4940 761 4941
spec 10681 4745 10682
subst 10577 10580 10571 10678 10683
* 8990 4778
* 10574 4779
= 10686 10679
= 4779 1
subst 10688 4767 4745 4777 4788
refl 10685
law 10690
subst 10687 4778 4745 10689 10691
* 1 4779
= 8782 10693
= 1043 1
+ 1 794
= 3425 10696
spec 15 761 2990
spec 10697 51 10698
= 1 2312
= 2312 1
+ 794 0
s 10702
= 10703 193
add0 761
law 10705
refl 9023
law 10707
subst 10704 9022 761 10706 10708
addS 761 0
law 10710
subst 10701 9023 903 10709 10711
refl 2272
law 10713
subst 10700 2272 903 10712 10714
subst 10695 2272 8990 10699 10715
subst 10694 903 8990 10716 10566
subst 8783 10685 10573 10692 10717
subst 8783 10573 10571 10684 10718
subst 10572 8780 10571 10719 10566
* 8804 4743
* 590 794
+ 590 10722
* 10723 4762
= 10724 1
* 8803 4743
+ 4870 10726
* 10722 4762
+ 4873 10728
= 10729 1
+ 4745 10726
+ 10575 10728
= 10732 10587
= 10728 1
* 5 8900
* 583 10735
* 17 10609
* 590 10737
= 10738 1
* 583 8900
* 5 10740
* 590 10609
* 17 10742
= 10743 70
= 10742 1
* 4744 761
spec 7386 761 7387
* 4880 761
* 4882 794
= 10749 10601
refl 10748
law 10751
subst 10750 4880 4744 4888 10752
= 1 10749
* 4882 1
* 590 324
= 10755 10756
spec 4915 17 4916
spec 10757 761 10758
subst 10754 10748 10740 10759 10752
subst 10745 10748 10746 10753 10760
subst 10745 10746 10569 10747 10761
refl 10741
law 10763
subst 10744 10740 10569 10762 10764
* 4749 8900
spec 4895 8900 4896
* 4898 8900
* 4900 10609
* 1 10609
= 10769 10770
refl 10768
law 10772
subst 10771 4898 4749 4903 10773
= 1 10769
spec 4910 8900 4917
subst 10775 10768 10736 10776 10773
subst 10739 10768 10766 10774 10777
subst 10739 10766 10741 10767 10778
subst 10739 10741 10570 10765 10779
* 761 4743
* 583 10781
* 794 4762
* 590 10783
= 10784 4885
= 10783 1
* 5 8907
* 17 10616
= 10788 70
refl 10787
law 10790
subst 10789 8907 8900 10619 10791
* 10642 17
spec 10647 17 10648
* 4911 17
* 10651 112
= 10796 4782
refl 10795
law 10798
subst 10797 4911 10642 10655 10799
= 1 10796
spec 10662 17 10663
subst 10801 10795 10781 10802 10799
subst 10786 10795 10793 10800 10803
subst 10786 10793 10787 10794 10804
subst 10786 10787 10735 10792 10805
refl 10782
law 10807
subst 10785 10781 10735 10806 10808
* 10722 1
* 590 10600
= 10810 10811
spec 4915 761 4916
spec 10812 4743 10813
subst 10734 10782 10736 10809 10814
subst 10734 10736 10570 10780 10815
refl 10731
law 10817
subst 10733 10726 10570 10816 10818
+ 1 10728
= 10729 10820
refl 10727
law 10822
subst 10821 4870 4745 4922 10823
subst 10730 10731 10571 10819 10824
* 10723 1
+ 4885 10810
= 10826 10827
+ 761 5
* 10829 1
+ 8892 59
= 10830 10831
all 10832
spec 80 583 2990
spec 10833 8803 10834
spec 10828 4743 10835
subst 10725 10727 10571 10825 10836
* 8804 69
* 10723 419
= 10839 10826
refl 10838
law 10841
subst 10840 69 4743 4785 10842
= 8778 4951
= 8759 1
* 8990 583
* 10574 590
= 10847 1
* 51 583
+ 10849 9071
* 51 590
+ 10851 10597
= 10852 1
+ 583 9071
+ 590 10597
= 10855 3003
refl 10854
law 10857
subst 10856 9071 8803 10604 10858
+ 1 10597
= 10852 10860
spec 56 583 2990
refl 10850
law 10863
subst 10861 10849 583 10862 10864
subst 10853 10854 8804 10859 10865
spec 10681 583 10682
subst 10848 10850 8804 10866 10867
= 8759 4780
refl 8753
law 10870
subst 10869 903 8990 10716 10871
subst 10845 10846 8804 10868 10872
* 8753 69
refl 10874
law 10875
subst 10844 8753 8804 10873 10876
subst 8779 10838 10721 10843 10877
subst 8779 10721 10571 10837 10878
subst 8779 10571 8780 10720 10879
subst 8779 8780 8781 10568 10880
subst 8777 69 193 2990 10881
mp 8758 8774 10882
mp 8755 2990 10883
intro 10884
gen 10885
mp 8717 8752 10886
intro 10887
dne 10888
mp 8714 2990 10889
intro 10890
gen 10891
mp 4216 4217 10892
intro 10893
dne 10894
mp 8711 2990 10895
intro 10896
gen 10897
mp 8707 8708 10898
intro 10899
dne 10900
mp 8709 2990 10901
intro 10902
gen 10903
mp 8707 8708 10904
intro 10905
dne 10906
mp 8681 2990 10907
intro 10908
gen 10909
mp 1769 8680 10910
intro 10911
dne 10912
mp 2180 2990 10913
intro 10914
= 642 2254
imp 2091 191
imp 1460 10917
= 2681 17
imp 10919 89
all 10920
imp 10921 89
imp 10922 191
= 25 583
imp 10924 89
all 10925
imp 10926 89
= 1033 794
imp 2716 1735
imp 10929 89
imp 10930 89
imp 10928 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10927 10945
imp 10946 89
imp 10923 10947
imp 10948 89
imp 10949 191
imp 10922 10950
all 10951
spec 1760 112 2990
spec 10952 17 10953
spec 10918 5 10954
mp 1765 10955 2990
mp 1844 10956 2990
subst 8601 5 0 10957 8632
* 632 0
= 10959 5843
imp 5842 191
imp 1648 10961
= 5873 17
imp 10963 89
all 10964
imp 10965 89
imp 10966 191
= 25 844
imp 10968 89
all 10969
imp 10970 89
= 1033 1043
imp 5919 1735
imp 10973 89
imp 10974 89
imp 10972 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10971 10989
imp 10990 89
imp 10967 10991
imp 10992 89
imp 10993 191
imp 10966 10994
all 10995
spec 1760 369 2990
spec 10996 168 10997
spec 10962 1 10998
= 1644 6
imp 11000 89
all 11001
imp 11002 89
imp 8671 11003
spec 175 369 2990
spec 11004 17 11005
mp 1765 11006 2990
mp 1977 10999 11007
mp 2177 11008 2990
subst 3701 1 0 11009 4197
= 10959 1
* 0 168
= 1 8644
= 8644 1
* 0 5771
spec 49 5771 2990
= 8644 48
refl 11012
law 11018
subst 11017 168 5771 5815 11019
subst 11014 11015 0 11016 11020
subst 11013 11012 0 11021 11019
* 5773 0
mul0 5773
law 11024
* 1 0
= 10959 11026
* 369 0
refl 11028
law 11029
subst 11027 369 5773 6179 11030
subst 11011 11023 0 11025 11031
subst 11011 0 11012 11022 11032
subst 10960 0 1 11010 11033
subst 10916 0 5 10958 11034
mp 2180 2990 11035
intro 11036
mp 8667 10915 11037
intro 11038
dne 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
gen 11045
mp 2186 8666 11046
intro 11047
= 64 2995
= 2681 905
imp 11050 89
all 11051
imp 11052 89
+ 910 583
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 901 11062
imp 11063 89
imp 11064 89
imp 247 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
= 17 1
imp 5700 11074
imp 1070 11075
imp 7791 104
imp 1538 11077
all 11078
spec 1441 435 2990
spec 11079 5 11080
spec 11076 112 11081
mp 1094 11082 2990
mp 11073 11083 2990
subst 8601 5 112 11084 8632
= 3815 2995
imp 1101 2187
imp 1184 2194
imp 11088 89
imp 11089 89
imp 1147 11090
imp 11091 89
imp 11092 89
imp 1110 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 1108 11107
imp 11108 89
imp 11087 11109
imp 11110 89
imp 3092 104
imp 6418 11112
imp 3294 104
imp 5056 11114
all 11115
imp 5066 191
imp 3466 1848
imp 11118 89
imp 11119 89
imp 5072 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 5071 11134
imp 11135 89
imp 11117 11136
imp 11137 89
imp 11138 104
imp 5093 11139
all 11140
all 11141
spec 1874 583 2990
spec 11142 435 11143
spec 11116 1 11144
spec 11113 17 11145
mp 2134 11146 2990
mp 11111 11147 2990
subst 3701 1 17 11148 4197
refl 419
law 11150
subst 11086 17 1 11149 11151
subst 11049 112 5 11085 11152
subst 4356 59 419 11153 2990
intro 11154
mp 2135 2990 2990
intro 11156
intro 11157
mp 2137 2990 11158
intro 11159
dne 11160
mp 2135 11155 11161
intro 11162
mp 2134 2990 2990
intro 11164
intro 11165
mp 2137 2990 11166
intro 11167
dne 11168
mp 2134 11163 11169
intro 11170
mp 2138 2990 2990
intro 11172
intro 11173
mp 2140 2990 11174
intro 11175
dne 11176
mp 2138 11171 11177
intro 11178
mp 1094 2990 2990
intro 11180
intro 11181
mp 2140 2990 11182
intro 11183
dne 11184
mp 1094 11179 11185
intro 11186
mp 2141 11187 2990
mp 6306 2990 11188
intro 11189
gen 11190
mp 2143 2990 11191
intro 11192
dne 11193
mp 6267 2990 11194
intro 11195
gen 11196
mp 2146 2990 11197
intro 11198
dne 11199
intro 11200
intro 11201
intro 11202
gen 11203
gen 11204
gen 11205
gen 11206
gen 11207
mp 2155 11048 11208
intro 11209
spec 888 1 2990
imp 2775 89
all 11212
imp 11213 89
imp 1869 89
all 11215
= 902 17
imp 11217 89
all 11218
imp 11219 89
imp 11220 191
= 25 435
imp 11222 89
all 11223
imp 11224 89
= 1033 761
imp 1503 1735
imp 11227 89
imp 11228 89
imp 11226 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11225 11243
imp 11244 89
imp 11221 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
spec 2041 17 2990
spec 11250 5 11251
imp 2403 89
all 11253
imp 11254 89
= 419 59
imp 11256 89
imp 2764 11257
imp 11258 89
imp 11259 89
imp 965 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
spec 11253 59 2990
= 902 974
imp 11270 89
all 11271
imp 11272 89
+ 979 435
= 17 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11273 11279
imp 11280 89
imp 11281 89
imp 972 11282
imp 11283 89
imp 11284 89
imp 247 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
= 69 70
imp 11294 89
imp 2091 11295
imp 11296 89
imp 11297 89
imp 11293 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
spec 11266 5 2990
= 59 59
imp 11305 89
imp 1869 11306
imp 11307 89
imp 11308 89
imp 1437 11309
imp 11310 89
spec 11301 1 2990
mp 1437 2990 2990
mp 1869 2990 2990
mp 11305 11314 8748
intro 11315
mp 11308 11313 11316
intro 11317
mp 11311 11312 11318
intro 11319
mp 11303 11304 11320
intro 11321
mp 11268 11269 11322
intro 11323
mp 11255 2990 11324
intro 11325
gen 11326
mp 11216 11252 11327
intro 11328
dne 11329
mp 11214 2990 11330
intro 11331
gen 11332
mp 887 11211 11333
intro 11334
dne 11335
gen 11336
gen 11337
mp 2109 11210 11338
intro 11339
s 369
+ 11341 1
= 11342 17
imp 11343 89
all 11344
imp 11345 89
imp 11346 191
= 25 369
imp 11348 89
all 11349
imp 11350 89
= 1033 844
= 902 1923
imp 11353 89
all 11354
imp 11355 89
+ 1928 435
= 17 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11356 11362
imp 11363 89
imp 11364 89
imp 1920 11365
imp 11366 89
imp 11367 89
imp 247 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 1735
imp 11377 89
imp 11378 89
imp 11352 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11351 11393
imp 11394 89
imp 11347 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
all 11400
imp 2041 11401
all 11402
imp 311 191
= 25 0
imp 11405 89
all 11406
imp 11407 89
= 1033 0
= 902 234
imp 11410 89
all 11411
imp 11412 89
+ 239 435
= 17 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
imp 11421 89
imp 289 11422
imp 11423 89
imp 11424 89
imp 247 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 1735
imp 11434 89
imp 11435 89
imp 11409 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11408 11450
imp 11451 89
imp 11404 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
all 11457
ind 2041
imp 315 890
imp 216 89
all 11461
imp 11462 89
= 892 0
imp 11433 1008
imp 11465 89
imp 11466 89
imp 11464 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11463 11481
imp 11482 89
imp 11460 11483
imp 11484 89
spec 11455 0 2990
imp 315 11485
spec 1031 0 2990
spec 11487 1 11488
imp 8723 315
imp 97 11490
spec 210 0 2990
spec 11491 1 11492
spec 97 1 2990
mp 97 11493 11494
refl 0
law 11496
subst 191 0 1 2990 11497
mp 191 2990 11498
intro 11499
mp 8723 11495 11500
mp 315 11489 11501
mp 11485 11486 11502
intro 11503
mp 11457 2990 11504
intro 11505
imp 315 1231
imp 11433 1880
imp 11508 89
imp 11509 89
imp 11464 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11463 11524
imp 11525 89
imp 11507 11526
imp 11527 89
spec 11455 51 2990
subst 3701 1 0 2990 4197
spec 1312 0 2990
subst 11528 0 1 11530 11531
mp 11528 11529 11532
intro 11533
mp 11457 2990 11534
intro 11535
mp 192 11506 11536
intro 11537
dne 11538
gen 11539
mp 11458 11459 11540
spec 198 1 2990
mp 192 11542 2990
= 1973 112
imp 11544 89
all 11545
imp 11546 89
imp 11547 191
= 113 632
imp 11549 89
all 11550
imp 11551 89
= 1771 938
imp 2007 1848
imp 11554 89
imp 11555 89
imp 11553 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11552 11570
imp 11571 89
imp 11548 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
= 633 17
imp 11578 89
all 11579
imp 11580 89
imp 11581 191
= 25 127
imp 11583 89
all 11584
imp 11585 89
= 1033 590
imp 1796 1735
imp 11588 89
imp 11589 89
imp 11587 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11586 11604
imp 11605 89
imp 11582 11606
imp 11607 89
imp 11608 89
all 11609
spec 11250 1 2990
= 1644 127
imp 11612 89
all 11613
imp 11614 89
imp 11615 191
= 128 634
imp 11617 89
all 11618
imp 11619 89
= 1467 903
imp 1685 2070
imp 11622 89
imp 11623 89
imp 11621 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11620 11638
imp 11639 89
imp 11616 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 902 369
imp 11646 89
all 11647
imp 11648 89
imp 11649 191
= 736 435
imp 11651 89
all 11652
imp 11653 89
= 1912 761
imp 1503 1951
imp 11656 89
imp 11657 89
imp 11655 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11654 11672
imp 11673 89
imp 11650 11674
imp 11675 89
imp 11676 89
all 11677
imp 10949 89
all 11679
imp 11680 89
spec 11681 6 2990
= 5873 435
imp 11683 89
all 11684
imp 11685 89
imp 11686 191
= 2245 844
imp 11688 89
all 11689
imp 11690 89
= 2691 1043
imp 5919 2743
imp 11693 89
imp 11694 89
imp 11692 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11691 11709
imp 11710 89
imp 11687 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11615 216
imp 1538 1692
imp 11718 89
imp 11719 89
imp 1685 11720
imp 11721 89
imp 11722 89
imp 11621 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11620 11737
imp 11738 89
imp 11717 11739
imp 11740 89
spec 11714 8 2990
= 5873 5
imp 11743 89
all 11744
imp 11745 89
imp 11746 8075
= 8 844
imp 11748 89
all 11749
imp 11750 89
= 892 1043
imp 965 8083
imp 11753 89
imp 11754 89
imp 5919 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11751 11772
imp 11773 89
imp 11747 11774
imp 11775 89
subst 4374 112 168 2990 4739
= 902 112
imp 11778 89
all 11779
imp 11780 89
imp 11781 1461
= 113 435
imp 11783 89
all 11784
imp 11785 89
= 1771 761
imp 1503 1823
imp 11788 89
imp 11789 89
imp 11787 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11786 11804
imp 11805 89
imp 11782 11806
imp 11807 89
= 2681 127
imp 11809 89
all 11810
imp 11811 89
imp 11812 2187
= 128 583
imp 11814 89
all 11815
imp 11816 89
= 1467 794
imp 2716 2197
imp 11819 89
imp 11820 89
imp 11818 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11817 11835
imp 11836 89
imp 11813 11837
imp 11838 89
= 2681 632
imp 11840 89
all 11841
imp 11842 89
imp 11843 191
= 633 583
imp 11845 89
all 11846
imp 11847 89
= 1578 794
imp 2716 1621
imp 11850 89
imp 11851 89
imp 11849 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11848 11866
imp 11867 89
imp 11844 11868
imp 11869 89
= 5873 632
imp 11871 89
all 11872
imp 11873 89
imp 11874 11405
= 633 844
imp 11876 89
all 11877
imp 11878 89
= 1578 1043
* 59 6757
= 11881 17
imp 11882 89
imp 999 11883
imp 11884 89
imp 11885 89
imp 1614 11886
imp 11887 89
imp 11888 89
imp 5919 11889
imp 11890 89
imp 11891 89
imp 11880 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11879 11906
imp 11907 89
imp 11875 11908
imp 11909 89
imp 11870 11910
imp 11839 11911
= 1097 435
imp 11913 89
all 11914
imp 11915 89
imp 11916 1461
= 2245 590
imp 11918 89
all 11919
imp 11920 89
= 2691 894
imp 1147 5850
imp 11923 89
imp 11924 89
imp 11922 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11921 11939
imp 11940 89
imp 11917 11941
imp 11942 89
= 1097 634
imp 11944 89
all 11945
imp 11946 89
imp 11947 191
= 902 590
imp 11949 89
all 11950
imp 11951 89
= 5883 894
imp 1147 5946
imp 11954 89
imp 11955 89
imp 11953 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11952 11970
imp 11971 89
imp 11948 11972
imp 11973 89
= 6005 634
imp 11975 89
all 11976
imp 11977 89
imp 11978 216
= 902 938
imp 11980 89
all 11981
imp 11982 89
= 5883 1511
imp 5943 1692
imp 11985 89
imp 11986 89
imp 6050 11987
imp 11988 89
imp 11989 89
imp 11984 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 11983 12004
imp 12005 89
imp 11979 12006
imp 12007 89
imp 11974 12008
imp 11943 12009
all 12010
spec 8478 17 8479
spec 12011 5 12012
spec 11912 1 12013
mp 11808 12014 2990
mp 11676 12015 2990
subst 11776 168 112 11777 12016
mp 11741 11742 12017
intro 12018
mp 11716 2990 12019
intro 12020
gen 12021
mp 11678 11682 12022
intro 12023
dne 12024
mp 11645 2990 12025
intro 12026
gen 12027
mp 11610 11611 12028
intro 12029
dne 12030
mp 11577 2990 12031
intro 12032
gen 12033
mp 196 11543 12034
intro 12035
dne 12036
mp 11400 2990 12037
intro 12038
+ 270 1
= 12040 5
imp 12041 89
all 12042
imp 12043 89
imp 12044 1231
= 8 168
imp 12046 89
all 12047
imp 12048 89
= 892 634
= 169 1511
imp 12051 89
all 12052
imp 12053 89
imp 12054 286
all 12055
all 12056
* 8230 5
s 12058
= 902 12059
imp 12060 89
all 12061
imp 12062 89
* 1 12059
+ 12064 435
= 17 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12063 12070
imp 12071 89
imp 12072 89
imp 12057 12073
imp 12074 89
imp 12075 89
imp 247 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 1880
imp 12085 89
imp 12086 89
imp 12050 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12049 12101
imp 12102 89
imp 12045 12103
imp 12104 89
spec 11398 51 2990
= 11342 5
imp 12107 89
all 12108
imp 12109 89
imp 12110 1231
= 8 369
imp 12112 89
all 12113
imp 12114 89
= 892 844
imp 11376 1880
imp 12117 89
imp 12118 89
imp 12116 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12115 12133
imp 12134 89
imp 12111 12135
imp 12136 89
spec 1312 6 2990
subst 12137 0 1 11530 12138
mp 12105 12106 12139
intro 12140
mp 11400 2990 12141
intro 12142
mp 192 12039 12143
intro 12144
dne 12145
gen 12146
intro 12147
gen 12148
mp 11403 11541 12149
mp 2042 11340 12150
intro 12151
= 112 17
imp 12153 89
= 17 112
imp 12155 89
= 112 1
imp 12157 89
= 633 5
imp 12159 89
all 12160
imp 12161 89
imp 12158 12162
imp 706 12163
spec 210 17 2990
spec 12164 112 12165
mp 1770 12166 8680
subst 8585 17 112 2990 8597
mp 12153 2990 12168
intro 12169
mp 12156 12167 12170
+ 632 5
= 12172 435
imp 12173 8362
+ 634 17
= 12175 583
imp 12176 8420
all 12177
+ 844 17
= 12179 590
= 8231 938
imp 12181 89
all 12182
imp 12183 89
imp 12184 216
= 1097 903
imp 12186 89
all 12187
imp 12188 89
= 6777 1476
imp 6802 1692
imp 12191 89
imp 12192 89
imp 8265 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12189 12210
imp 12211 89
imp 12185 12212
imp 12213 89
imp 6826 12214
imp 6418 12215
imp 12180 12216
all 12217
all 12218
= 1455 761
= 3199 127
imp 12221 89
all 12222
imp 12223 89
imp 12224 1461
= 128 794
imp 12226 89
all 12227
imp 12228 89
= 1467 1156
imp 3246 1547
imp 12231 89
imp 12232 89
imp 12230 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12229 12247
imp 12248 89
imp 12225 12249
imp 12250 89
= 3199 632
imp 12252 89
all 12253
imp 12254 89
imp 12255 191
= 633 794
imp 12257 89
all 12258
imp 12259 89
= 1578 1156
imp 3246 1621
imp 12262 89
imp 12263 89
imp 12261 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12260 12278
imp 12279 89
imp 12256 12280
imp 12281 89
= 9265 632
imp 12283 89
all 12284
imp 12285 89
imp 12286 216
= 633 1043
imp 12288 89
all 12289
imp 12290 89
= 1578 1157
imp 9300 1695
imp 12293 89
imp 12294 89
imp 12292 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12291 12309
imp 12310 89
imp 12287 12311
imp 12312 89
imp 12282 12313
imp 12251 12314
imp 12220 12315
all 12316
all 12317
all 12318
spec 1723 127 2990
spec 12319 112 12320
spec 12219 1 12321
spec 12178 17 12322
spec 12174 5 12323
mp 1908 12324 2990
mp 2218 12325 2990
mp 2243 12326 2990
mp 8107 2990 12327
intro 12328
gen 12329
mp 1910 12171 12330
intro 12331
dne 12332
mp 2031 2990 12333
intro 12334
= 1 18
= 13 51
= 736 112
imp 12338 89
all 12339
imp 12340 89
imp 12341 1231
= 113 112
imp 12343 89
all 12344
imp 12345 89
= 1771 583
imp 1820 1288
imp 12348 89
imp 12349 89
imp 1070 12350
imp 12351 89
imp 12352 89
imp 12347 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12346 12367
imp 12368 89
imp 12342 12369
imp 12370 89
imp 12341 1461
imp 1070 1823
imp 12373 89
imp 12374 89
imp 12347 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12346 12389
imp 12390 89
imp 12372 12391
imp 12392 89
= 633 127
imp 12394 89
all 12395
imp 12396 89
imp 12397 2187
= 128 127
imp 12399 89
all 12400
imp 12401 89
= 1467 590
imp 1796 2197
imp 12404 89
imp 12405 89
imp 12403 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12402 12420
imp 12421 89
imp 12398 12422
imp 12423 89
imp 12397 191
imp 1796 2070
imp 12426 89
imp 12427 89
imp 12403 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12402 12442
imp 12443 89
imp 12425 12444
imp 12445 89
imp 12446 11074
imp 12424 12447
= 902 435
imp 12449 89
all 12450
imp 12451 89
imp 12452 1461
= 2245 435
imp 12454 89
all 12455
imp 12456 89
= 2691 761
imp 1503 5850
imp 12459 89
imp 12460 89
imp 12458 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12457 12475
imp 12476 89
imp 12453 12477
imp 12478 89
imp 12452 191
imp 1503 2743
imp 12481 89
imp 12482 89
imp 12458 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12457 12497
imp 12498 89
imp 12480 12499
imp 12500 89
imp 12501 104
imp 12479 12502
all 12503
= 2681 112
imp 12505 89
all 12506
imp 12507 89
imp 12508 1461
= 113 583
imp 12510 89
all 12511
imp 12512 89
= 1771 794
imp 2716 1823
imp 12515 89
imp 12516 89
imp 12514 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12513 12531
imp 12532 89
imp 12509 12533
imp 12534 89
imp 12508 191
imp 2716 1848
imp 12537 89
imp 12538 89
imp 12514 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12513 12553
imp 12554 89
imp 12536 12555
imp 12556 89
imp 12557 104
imp 12535 12558
all 12559
all 12560
spec 1874 17 2990
spec 12561 17 12562
spec 12504 5 12563
spec 12448 51 12564
= 7 127
imp 12566 89
all 12567
imp 12568 89
imp 12569 2187
= 1467 127
imp 1258 2197
imp 12572 89
imp 12573 89
imp 12571 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 706 12588
imp 12589 89
imp 12570 12590
imp 12591 89
subst 12592 112 17 2990 2990
mp 12393 12565 12593
spec 1901 17 2990
mp 12371 12594 12595
subst 8601 5 51 12596 8632
= 302 51
imp 1642 191
imp 1572 12599
spec 10952 168 10953
spec 12600 1 12601
= 7 632
imp 12603 89
all 12604
imp 12605 89
subst 4374 112 17 2990 4739
spec 92 168 2990
subst 12606 17 112 12607 12608
mp 1906 12602 12609
mp 1972 12610 2990
subst 3701 1 0 12611 4197
add0 51
law 12613
subst 12598 0 1 12612 12614
subst 12337 51 5 12597 12615
refl 8
law 12617
subst 12336 8 51 12616 12618
imp 12606 1231
= 1578 127
imp 1614 1288
imp 12622 89
imp 12623 89
imp 1258 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12162 12641
imp 12642 89
imp 12620 12643
imp 12644 89
= 369 193
subst 12646 17 112 12607 6118
spec 1901 168 2990
subst 12645 168 369 12647 12648
subst 5842 51 8 12619 12649
mp 2031 2990 12650
intro 12651
mp 12154 12335 12652
intro 12653
dne 12654
mp 2031 2990 12655
intro 12656
= 13 0
= 2 0
= 113 369
imp 12660 89
all 12661
imp 12662 89
imp 706 8671
imp 1460 12664
imp 108 7896
imp 10922 12666
all 12667
spec 125 369 2990
spec 12668 17 12669
spec 12665 168 12670
mp 1765 12671 2990
spec 102 17 2990
mp 12663 12672 12673
mp 1906 12602 12674
mp 1972 12675 2990
subst 3701 1 0 12676 4197
add0 0
law 12678
subst 12659 0 1 12677 12679
subst 12658 0 5 10958 12680
subst 12336 8 0 12681 12618
imp 6085 890
imp 1685 1008
imp 12684 89
imp 12685 89
imp 6091 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 6090 12700
imp 12701 89
imp 12683 12702
imp 12703 89
imp 6085 12704
spec 1031 369 2990
spec 12705 168 12706
mp 1977 12707 11007
subst 5842 0 8 12682 12708
mp 2031 2990 12709
intro 12710
mp 8667 12657 12711
intro 12712
dne 12713
intro 12714
intro 12715
gen 12716
gen 12717
gen 12718
gen 12719
mp 2037 12152 12720
intro 12721
= 169 17
imp 12723 89
all 12724
imp 12725 89
imp 12726 1231
= 25 17
imp 12728 89
all 12729
imp 12730 89
= 1033 435
imp 1094 1288
imp 12733 89
imp 12734 89
imp 930 12735
imp 12736 89
imp 12737 89
imp 12732 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12731 12752
imp 12753 89
imp 12727 12754
imp 12755 89
* 52 51
= 12757 1
+ 5 0
= 12759 5
= 5799 17
= 1283 5
imp 12762 12371
imp 1341 12763
imp 1437 12764
imp 1437 12765
imp 12761 12766
= 5801 112
imp 12397 1231
imp 1538 1288
imp 12770 89
imp 12771 89
imp 1796 12772
imp 12773 89
imp 12774 89
imp 12403 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12402 12789
imp 12790 89
imp 12769 12791
imp 12792 89
imp 1284 12793
imp 1341 12794
imp 2066 12795
imp 11293 12796
imp 12768 12797
all 12798
= 6165 127
imp 12452 1231
imp 2740 1288
imp 12802 89
imp 12803 89
imp 1503 12804
imp 12805 89
imp 12806 89
imp 12458 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12457 12821
imp 12822 89
imp 12801 12823
imp 12824 89
imp 1284 12825
imp 1341 12826
imp 965 12827
imp 1258 12828
imp 12800 12829
all 12830
all 12831
= 2681 583
imp 12833 89
all 12834
imp 12835 89
imp 12836 1231
= 1104 583
imp 12838 89
all 12839
imp 12840 89
= 1109 794
imp 1184 1288
imp 12843 89
imp 12844 89
imp 2716 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12841 12862
imp 12863 89
imp 12837 12864
imp 12865 89
imp 1284 12866
imp 999 12867
imp 1094 12868
imp 930 12869
imp 12732 12870
all 12871
all 12872
all 12873
= 1097 590
imp 12875 89
all 12876
imp 12877 89
imp 12878 1102
= 3003 590
imp 12880 89
all 12881
imp 12882 89
= 3008 894
imp 3068 1190
imp 12885 89
imp 12886 89
imp 1147 12887
imp 12888 89
imp 12889 89
imp 12884 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12883 12904
imp 12905 89
imp 12879 12906
imp 12907 89
imp 1096 12908
imp 999 12909
imp 1820 12910
imp 1070 12911
imp 12347 12912
all 12913
all 12914
all 12915
all 12916
= 2997 583
imp 12918 89
all 12919
imp 12920 89
imp 12921 1102
= 1104 761
imp 12923 89
all 12924
imp 12925 89
= 1109 1035
imp 3044 1193
imp 12928 89
imp 12929 89
imp 12927 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12926 12944
imp 12945 89
imp 12922 12946
imp 12947 89
imp 1096 12948
imp 999 12949
imp 1094 12950
imp 1796 12951
imp 11587 12952
all 12953
all 12954
all 12955
all 12956
all 12957
spec 1225 5 2990
spec 12958 5 12959
spec 12917 51 12960
spec 12874 0 12961
spec 12832 1 12962
spec 12799 1 12963
spec 12767 51 12964
add0 5
law 12966
mp 12760 12965 12967
mp 843 12968 2990
mp 843 12969 2990
mp 301 12970 2990
* 4831 51
= 12972 1
= 12972 52
refl 12757
law 12975
subst 12974 52 1 5148 12976
subst 12973 52 1 5148 12977
mp 12758 12971 12978
mp 12756 2990 12979
intro 12980
gen 12981
mp 887 11211 12982
intro 12983
dne 12984
gen 12985
mp 1902 12722 12986
intro 12987
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 12992 12993
* 590 193
= 12995 12992
= 590 583
imp 12996 12997
* 761 193
= 12999 221
= 761 5
imp 13000 13001
all 13002
spec 229 583 2990
spec 13003 435 13004
spec 12998 1 13005
= 4885 5273
* 590 419
= 13008 1
* 435 69
= 127 1
* 69 435
* 419 583
= 13013 1
* 583 419
= 1 13015
= 13015 1
= 13015 5273
refl 13010
law 13019
subst 13018 69 4743 4785 13020
subst 13017 8807 8793 8965 13021
subst 13016 13010 8793 13022 13020
= 13013 5227
refl 13012
law 13025
subst 13024 69 4743 4785 13026
subst 13014 9052 8793 9098 13027
subst 13014 8793 13010 13023 13028
= 1 13013
imp 3203 9270
imp 3270 9306
imp 13032 89
imp 13033 89
imp 3246 13034
imp 13035 89
imp 13036 89
imp 3211 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 3209 13051
imp 13052 89
imp 13031 13053
imp 13054 89
imp 3423 9336
imp 3490 9372
imp 13057 89
imp 13058 89
imp 3466 13059
imp 13060 89
imp 13061 89
imp 3431 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 3429 13076
imp 13077 89
imp 13056 13078
imp 13079 89
* 324 583
= 13081 127
imp 8705 13082
imp 10077 13083
imp 10270 13084
imp 10246 13085
imp 13080 13086
imp 4457 9439
imp 4005 9486
imp 13089 89
imp 13090 89
imp 3656 13091
imp 13092 89
imp 13093 89
imp 4463 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 4462 13108
imp 13109 89
imp 13088 13110
imp 13111 89
= 6936 435
imp 5700 13113
imp 1184 13114
imp 10328 13115
imp 10304 13116
imp 13112 13117
all 13118
imp 4506 9552
imp 4573 9624
imp 13121 89
imp 13122 89
imp 4549 13123
imp 13124 89
imp 13125 89
imp 4514 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 4512 13140
imp 13141 89
imp 13120 13142
imp 13143 89
imp 3068 9651
imp 3044 13145
imp 10362 13146
imp 13144 13147
all 13148
all 13149
imp 6486 9663
imp 6518 9736
imp 13152 89
imp 13153 89
imp 4660 13154
imp 13155 89
imp 13156 89
imp 6494 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 6492 13171
imp 13172 89
imp 13151 13173
imp 13174 89
imp 3270 9761
imp 3246 13176
imp 3211 13177
imp 13175 13178
all 13179
all 13180
all 13181
spec 10477 435 10554
spec 13182 127 13183
spec 13150 112 13184
spec 13119 17 13185
spec 13087 5 13186
mp 13055 13187 2990
mp 10195 13188 2990
mp 10077 13189 2990
mp 1796 13190 2990
mp 965 13191 2990
subst 13030 13012 112 13192 13026
subst 13011 13012 13010 13029 13193
subst 10688 112 13010 13194 10564
subst 4789 4778 4745 10689 4787
= 13008 4885
* 583 69
refl 13198
law 13199
subst 13197 69 4743 4785 13200
subst 13009 4870 4745 4922 13201
subst 13009 4745 4778 13196 13202
subst 13009 4778 13010 13195 13203
subst 13007 69 193 2990 13204
mp 12994 13006 13205
mp 12991 2990 13206
intro 13207
gen 13208
mp 8717 8752 13209
intro 13210
dne 13211
mp 12990 2990 13212
intro 13213
gen 13214
mp 4216 4217 13215
intro 13216
dne 13217
mp 12989 2990 13218
intro 13219
gen 13220
mp 8707 8708 13221
intro 13222
dne 13223
mp 12153 2990 13224
intro 13225
gen 13226
mp 8707 8708 13227
intro 13228
dne 13229
mp 37 2990 13230
intro 13231
gen 13232
mp 1769 8680 13233
intro 13234
dne 13235
mp 104 2990 13236
intro 13237
spec 10918 1 10954
mp 1765 13239 2990
mp 1869 13240 2990
subst 3701 1 0 13241 4197
subst 11074 0 1 13242 10957
mp 104 2990 13243
intro 13244
mp 8667 13238 13245
intro 13246
dne 13247
intro 13248
intro 13249
gen 13250
gen 13251
gen 13252
gen 13253
mp 1875 12988 13254
intro 13255
mp 1732 2990 2990
intro 13257
intro 13258
mp 1755 2990 13259
intro 13260
dne 13261
mp 1731 13262 2990
intro 13263
intro 13264
gen 13265
gen 13266
gen 13267
mp 1761 13256 13268
intro 13269
imp 1368 315
all 13271
imp 1726 13272
all 13273
imp 1341 315
all 13275
ind 1726
spec 1343 1 2990
mp 1341 13278 2990
subst 3701 1 51 13279 4197
spec 306 0 2990
subst 315 51 1 13280 13281
intro 13282
gen 13283
mp 13276 13277 13284
= 169 938
imp 13286 89
all 13287
imp 13288 89
imp 13289 286
all 13290
all 13291
* 1643 5
s 13293
= 736 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 112
= 17 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
imp 13307 89
imp 13292 13308
imp 13309 89
imp 13310 89
imp 247 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
= 5 374
imp 13320 89
imp 999 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13319 13326
spec 1412 5 2990
spec 13327 1 13328
mp 1368 13329 2990
subst 8601 5 1403 2990 8632
= 302 369
imp 13332 89
all 13333
imp 13334 89
= 302 632
imp 13336 89
all 13337
imp 13338 89
= 302 639
imp 13340 89
all 13341
imp 13342 89
imp 315 13343
imp 13339 13344
spec 322 168 2990
spec 13345 1 13346
spec 306 17 2990
mp 13335 13347 13348
imp 999 315
spec 13350 1 2990
mp 1402 13351 2990
mp 315 13349 13352
subst 315 1403 5 13331 13353
intro 13354
mp 1404 2990 2990
intro 13356
intro 13357
mp 1406 2990 13358
intro 13359
dne 13360
mp 1404 13355 13361
intro 13362
mp 1402 2990 2990
intro 13364
intro 13365
mp 1406 2990 13366
intro 13367
dne 13368
mp 1402 13363 13369
intro 13370
mp 1407 13371 2990
mp 311 2990 13372
intro 13373
gen 13374
mp 1409 13330 13375
intro 13376
dne 13377
intro 13378
gen 13379
intro 13380
gen 13381
mp 13274 13285 13382
mp 1727 13270 13383
intro 13384
imp 5877 8075
imp 5943 8083
imp 13387 89
imp 13388 89
imp 5919 13389
imp 13390 89
imp 13391 89
imp 5884 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 5882 13406
imp 13407 89
imp 13386 13408
imp 13409 89
= 7879 0
imp 8139 13411
+ 590 583
* 59 13413
= 13414 17
imp 13415 89
imp 999 13416
imp 13417 89
imp 13418 89
imp 8170 13419
imp 13420 89
imp 13421 89
imp 6050 13422
imp 13423 89
imp 13424 89
imp 8146 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 8144 13439
imp 13440 89
imp 13412 13441
imp 13442 89
imp 12184 11464
+ 761 590
* 59 13445
= 13446 17
imp 13447 89
imp 999 13448
imp 13449 89
imp 13450 89
imp 6802 13451
imp 13452 89
imp 13453 89
imp 8265 13454
imp 13455 89
imp 13456 89
imp 12190 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 12189 13471
imp 13472 89
imp 13444 13473
imp 13474 89
* 634 1
* 973 13476
* 13477 892
= 13478 8787
s 8784
+ 13480 1
= 13481 12059
imp 13482 89
all 13483
imp 13484 89
+ 12064 8784
= 17 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 89
imp 12057 13494
imp 13495 89
imp 13496 89
imp 247 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
s 8785
+ 13506 1
= 13507 1923
imp 13508 89
all 13509
imp 13510 89
+ 1928 8785
= 17 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 89
imp 1920 13520
imp 13521 89
imp 13522 89
imp 247 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
+ 844 634
= 13532 938
+ 938 844
= 13534 903
= 736 1923
imp 13536 89
all 13537
imp 13538 89
+ 1928 112
= 17 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13539 13545
imp 13546 89
imp 13547 89
imp 1920 13548
imp 13549 89
imp 13550 89
imp 247 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
* 8787 1
* 13560 1686
= 13561 8784
= 1686 0
imp 9269 13563
+ 794 761
* 59 13565
= 13566 17
imp 13567 89
imp 999 13568
imp 13569 89
imp 13570 89
imp 6897 13571
imp 13572 89
imp 13573 89
imp 9300 13574
imp 13575 89
imp 13576 89
imp 9276 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 9275 13591
imp 13592 89
imp 13564 13593
imp 13594 89
imp 13562 13595
imp 13559 13596
imp 9235 13597
imp 9262 13598
imp 13535 13599
+ 903 938
= 13601 1043
= 736 1589
imp 13603 89
all 13604
imp 13605 89
+ 1594 112
= 17 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
imp 13614 89
imp 1586 13615
imp 13616 89
imp 13617 89
imp 247 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
= 8078 8785
= 8077 0
imp 9335 13628
+ 894 794
* 59 13630
= 13631 17
imp 13632 89
imp 999 13633
imp 13634 89
imp 13635 89
imp 7011 13636
imp 13637 89
imp 13638 89
imp 9366 13639
imp 13640 89
imp 13641 89
imp 9342 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 9341 13656
imp 13657 89
imp 13629 13658
imp 13659 89
imp 13627 13660
imp 13626 13661
imp 5943 13662
imp 9425 13663
imp 13602 13664
all 13665
+ 1043 903
= 13667 1511
= 736 1660
imp 13669 89
all 13670
imp 13671 89
+ 1665 112
= 17 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 89
imp 1657 13681
imp 13682 89
imp 13683 89
imp 247 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
= 13413 0
imp 9438 13693
+ 1035 894
* 59 13695
= 13696 17
imp 13697 89
imp 999 13698
imp 13699 89
imp 13700 89
imp 7121 13701
imp 13702 89
imp 13703 89
imp 9480 13704
imp 13705 89
imp 13706 89
imp 9445 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 9444 13721
imp 13722 89
imp 13694 13723
imp 13724 89
imp 13415 13725
imp 13692 13726
imp 8170 13727
imp 6050 13728
imp 13668 13729
all 13730
all 13731
= 13445 0
imp 9551 13733
+ 1156 1035
* 59 13735
= 13736 17
imp 13737 89
imp 999 13738
imp 13739 89
imp 13740 89
imp 9618 13741
imp 13742 89
imp 13743 89
imp 9594 13744
imp 13745 89
imp 13746 89
imp 9559 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 9557 13761
imp 13762 89
imp 13734 13763
imp 13764 89
imp 13447 13765
imp 999 13766
imp 6802 13767
imp 8265 13768
imp 12190 13769
all 13770
all 13771
all 13772
imp 9662 1102
imp 9730 1190
imp 13775 89
imp 13776 89
imp 9706 13777
imp 13778 89
imp 13779 89
imp 9670 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 9668 13794
imp 13795 89
imp 13774 13796
imp 13797 89
imp 1096 13798
imp 999 13799
imp 6897 13800
imp 9300 13801
imp 9276 13802
all 13803
all 13804
all 13805
all 13806
= 1033 1120
= 9769 583
imp 13809 89
all 13810
imp 13811 89
imp 13812 1102
= 1104 3017
imp 13814 89
all 13815
imp 13816 89
= 1109 3629
imp 9816 1193
imp 13819 89
imp 13820 89
imp 13818 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13817 13835
imp 13836 89
imp 13813 13837
imp 13838 89
imp 1096 13839
imp 999 13840
imp 1094 13841
imp 9366 13842
imp 13808 13843
all 13844
all 13845
all 13846
all 13847
all 13848
spec 1225 938 2990
spec 13849 844 13850
spec 13807 892 13851
spec 13773 634 13852
spec 13732 8787 13853
spec 13666 973 13854
spec 13600 13476 13855
= 13534 1
+ 844 435
s 13858
+ 938 583
s 13860
= 13861 193
refl 13859
law 13863
subst 13862 13858 590 2990 13864
+ 435 583
+ 51 13866
+ 51 13867
= 1 13861
= 13861 1
+ 13867 51
+ 583 590
+ 51 13872
+ 13873 51
= 13874 1
+ 13866 51
+ 51 13876
+ 13872 51
+ 51 13878
= 13879 302
= 13878 1
+ 435 4826
+ 583 302
+ 51 1104
= 13883 13884
+ 590 8
+ 5 3003
= 13886 13887
all 13888
spec 34 435 2990
spec 13889 51 13890
spec 13885 583 13891
+ 435 2301
+ 583 2427
= 13894 1104
refl 13893
law 13896
subst 13895 2301 4826 4856 13897
+ 13872 1
+ 583 3003
= 13899 13900
+ 3959 1
= 13902 13886
all 13903
spec 23 435 2990
spec 13904 583 13905
spec 13901 51 13906
subst 13881 13893 13882 13898 13907
subst 13881 13882 13867 13892 13908
refl 13877
law 13910
subst 13880 13876 13867 13909 13911
+ 13873 1
+ 51 13899
= 13913 13914
spec 10040 13866 10041
spec 13915 51 13916
subst 13875 13877 13868 13912 13917
s 13867
= 1 13874
+ 13867 0
s 13921
+ 13873 0
s 13923
= 13924 193
add0 13867
law 13926
refl 13922
law 13928
subst 13925 13921 13867 13927 13929
addS 13867 0
law 13931
subst 13875 13922 13919 13930 13932
refl 13871
law 13934
subst 13920 13871 13919 13933 13935
= 13860 1
+ 4826 435
+ 4828 583
= 13939 1
+ 51 8077
+ 51 13413
= 13942 302
spec 4854 435 4855
refl 13941
law 13945
subst 13943 8077 13866 13944 13946
+ 4828 1
+ 51 3003
= 13948 13949
spec 10040 583 10041
spec 13950 435 13951
subst 13940 13941 13867 13947 13952
= 13860 5160
refl 13858
law 13955
subst 13954 844 4826 7286 13956
subst 13937 13938 13867 13953 13957
subst 13862 13858 13867 13958 13864
subst 13870 13919 13871 13936 13959
subst 13870 13871 13868 13918 13960
subst 13869 13859 13868 13961 13864
+ 4826 5142
+ 4828 4826
= 13964 1
+ 583 5142
+ 51 13966
+ 590 4826
+ 51 13968
= 13969 302
= 13968 1
+ 590 302
= 13972 13949
+ 761 8
+ 5 3205
= 13974 13975
all 13976
spec 34 583 2990
spec 13977 51 13978
spec 13973 435 13979
subst 13971 13941 13867 13947 13980
refl 13967
law 13982
subst 13970 13966 13867 13981 13983
spec 13950 5142 13951
subst 13965 13967 13868 13984 13985
+ 4826 634
+ 4828 844
= 13988 13948
refl 13987
law 13990
subst 13989 634 5142 5189 13991
+ 1 844
= 13534 13993
refl 13532
law 13995
subst 13994 844 4826 7286 13996
subst 13857 13987 13963 13992 13997
subst 13857 13963 13868 13986 13998
subst 13857 13868 13859 13962 13999
subst 13857 13859 938 13865 14000
mp 13533 13856 14001
mp 9235 14002 10188
spec 7819 5 7820
mp 1820 14004 2990
mp 13531 14003 14005
spec 5728 1 5729
mp 8705 14007 2990
mp 13505 14006 14008
* 8787 973
* 14010 1686
= 14011 1
* 5 13476
* 14013 127
* 844 14014
* 973 1
* 14016 112
* 634 14017
+ 14015 14018
* 17 973
* 14020 435
* 938 14021
* 8788 127
* 844 14023
+ 14022 14024
= 14025 1
+ 6378 4357
+ 6380 4359
= 14028 7882
= 1 761
= 1 13860
subst 14031 13858 590 2990 13956
refl 590
law 14033
subst 14030 590 13858 14032 14034
= 14028 1
+ 5200 4744
+ 17 14037
+ 17 14038
* 13859 17
* 13861 112
= 1 14041
= 14041 1
* 13868 17
+ 51 13873
* 14045 112
= 14046 1
* 13867 17
+ 4977 14048
* 13873 112
+ 5315 14050
= 14051 1
+ 17 14048
+ 112 14050
= 14054 113
= 14050 1
* 13866 17
+ 4977 14057
* 13872 112
+ 5315 14059
= 14060 1
+ 17 14057
+ 112 14059
= 14063 113
= 14059 1
+ 5313 4880
+ 5316 4882
= 14067 1
+ 5200 4880
+ 5256 4882
+ 5256 1
= 14070 14071
refl 14069
law 14073
subst 14072 4880 4744 4888 14074
= 14067 7420
refl 14066
law 14077
subst 14076 5313 5200 5322 14078
subst 14068 14069 14037 14075 14079
* 13872 1
+ 5273 4885
= 14081 14082
spec 8976 583 8977
spec 14083 17 14084
subst 14065 14066 14037 14080 14085
refl 14062
law 14087
subst 14064 14057 14037 14086 14088
+ 1 14059
= 14060 14090
refl 14058
law 14092
subst 14091 4977 17 5328 14093
subst 14061 14062 14038 14089 14094
* 13873 1
+ 55 14081
= 14096 14097
spec 4940 13866 4941
spec 14098 17 14099
subst 14056 14058 14038 14095 14100
refl 14053
law 14102
subst 14055 14048 14038 14101 14103
+ 1 14050
= 14051 14105
refl 14049
law 14107
subst 14106 4977 17 5328 14108
subst 14052 14053 14039 14104 14109
* 14045 1
+ 55 14096
= 14111 14112
spec 4940 13867 4941
spec 14113 17 14114
subst 14047 14049 14039 14110 14115
= 14041 4782
refl 14040
law 14118
subst 14117 13859 13868 13961 14119
subst 14043 14044 14039 14116 14120
subst 14042 14040 14039 14121 14119
+ 7361 5254
+ 7364 5257
= 14124 1
+ 4744 5254
+ 17 14126
+ 7363 5257
+ 112 14128
= 14129 113
= 14128 1
+ 4744 5200
+ 17 14132
+ 7363 5256
+ 112 14134
= 14135 113
+ 7363 1
+ 1 7363
= 14137 14138
spec 15 4744 2990
spec 14139 5200 14140
refl 14133
law 14142
subst 14136 14132 14037 14141 14143
+ 7363 113
+ 112 14137
= 14145 14146
* 127 761
+ 14148 8
+ 14148 1
+ 5 14150
= 14149 14151
all 14152
spec 34 4744 2990
spec 14153 17 14154
spec 14147 5200 14155
subst 14131 14133 14038 14144 14156
refl 14127
law 14158
subst 14130 14126 14038 14157 14159
+ 7364 1
= 14161 14146
+ 5299 1
= 14163 7969
all 14164
spec 23 17 2990
spec 14165 4744 14166
spec 14162 5254 14167
subst 14125 14127 14039 14160 14168
+ 7361 4357
+ 7364 4359
= 14171 14161
refl 14170
law 14173
subst 14172 4357 5254 5343 14174
+ 1 4359
= 14028 14176
refl 14027
law 14178
subst 14177 6378 7361 7432 14179
subst 14036 14170 14123 14175 14180
subst 14036 14123 14039 14169 14181
subst 14036 14039 14040 14122 14182
subst 14029 13858 590 14035 14183
* 938 1
+ 14185 14024
= 14186 14028
= 1 14021
+ 583 634
= 14189 590
imp 3001 1102
imp 3044 12887
imp 14192 89
imp 14193 89
imp 3009 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 3007 14208
imp 14209 89
imp 14191 14210
imp 14211 89
+ 590 844
= 14213 761
= 5225 112
imp 13559 14215
imp 1796 14216
imp 10077 14217
imp 14214 14218
imp 13055 14219
+ 761 938
= 14221 794
= 2189 127
imp 13626 14223
imp 2740 14224
imp 10270 14225
imp 14222 14226
imp 13080 14227
all 14228
+ 794 903
= 14230 894
imp 13692 6937
imp 1184 14232
imp 1147 14233
imp 14231 14234
imp 13112 14235
all 14236
all 14237
imp 999 1186
imp 3068 14239
imp 3044 14240
imp 3009 14241
imp 13144 14242
all 14243
all 14244
all 14245
imp 6486 1102
imp 6518 1190
imp 14248 89
imp 14249 89
imp 4660 14250
imp 14251 89
imp 14252 89
imp 6494 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 6492 14267
imp 14268 89
imp 14247 14269
imp 14270 89
imp 3270 1443
imp 3246 14272
imp 3211 14273
imp 14271 14274
all 14275
all 14276
all 14277
all 14278
imp 6563 1102
imp 6605 1193
imp 14281 89
imp 14282 89
imp 6569 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 6568 14297
imp 14298 89
imp 14280 14299
imp 14300 89
= 1033 1119
imp 3466 1444
imp 14302 14303
imp 14301 14304
all 14305
all 14306
all 14307
all 14308
all 14309
spec 1453 590 2990
spec 14310 583 14311
spec 14279 127 14312
spec 14246 634 14313
spec 14238 17 14314
spec 14229 5 14315
spec 14220 13476 14316
mp 14212 14317 2990
= 14213 1
subst 14031 13858 13867 13958 13956
= 14213 3003
refl 14189
law 14322
subst 14321 634 5142 5189 14323
subst 14319 13966 13867 13981 14324
subst 14319 13867 13858 14320 14325
subst 14319 13858 590 2990 14326
mp 14190 14318 14327
mp 1796 14328 2990
mp 1820 14329 2990
mp 13505 14330 14008
refl 14014
law 14332
subst 14188 14014 17 14331 14333
* 844 1
+ 6380 14335
= 14336 14028
= 1 14023
= 13858 590
imp 6771 3754
imp 6802 6941
imp 14341 89
imp 14342 89
imp 3044 14343
imp 14344 89
imp 14345 89
imp 6778 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 6776 14360
imp 14361 89
imp 14340 14362
imp 14363 89
imp 6855 1102
imp 6897 1190
imp 14366 89
imp 14367 89
imp 3246 14368
imp 14369 89
imp 14370 89
imp 6862 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 6860 14385
imp 14386 89
imp 14365 14387
imp 14388 89
= 13860 761
* 13560 127
= 14391 112
imp 5700 14392
imp 9235 14393
imp 10077 14394
imp 14390 14395
imp 14389 14396
imp 6969 9270
imp 7011 9306
imp 14399 89
imp 14400 89
imp 3466 14401
imp 14402 89
imp 14403 89
imp 6976 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 6974 14418
imp 14419 89
imp 14398 14420
imp 14421 89
+ 903 590
= 14423 794
= 1539 127
imp 7791 14425
imp 5943 14426
imp 10270 14427
imp 14424 14428
imp 14422 14429
all 14430
imp 7079 9336
imp 7121 9372
imp 14433 89
imp 14434 89
imp 3656 14435
imp 14436 89
imp 14437 89
imp 7086 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 7084 14452
imp 14453 89
imp 14432 14454
imp 14455 89
+ 1043 761
= 14457 894
imp 10157 2190
imp 8170 14459
imp 1147 14460
imp 14458 14461
imp 14456 14462
all 14463
all 14464
= 4502 1476
imp 14466 89
all 14467
imp 14468 89
imp 14469 9439
= 3611 1156
imp 14471 89
all 14472
imp 14473 89
= 9558 1111
imp 9618 9486
imp 14476 89
imp 14477 89
imp 4549 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14474 14495
imp 14496 89
imp 14470 14497
imp 14498 89
imp 999 6937
imp 6802 14500
imp 3044 14501
imp 6778 14502
imp 14499 14503
all 14504
all 14505
all 14506
= 4614 1157
imp 14508 89
all 14509
imp 14510 89
imp 14511 1102
= 4502 1119
imp 14513 89
all 14514
imp 14515 89
= 9669 2797
imp 4660 13777
imp 14518 89
imp 14519 89
imp 14517 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14516 14534
imp 14535 89
imp 14512 14536
imp 14537 89
imp 6897 1443
imp 3246 14539
imp 6862 14540
imp 14538 14541
all 14542
all 14543
all 14544
all 14545
spec 14310 844 14311
spec 14546 112 14547
spec 14507 435 14548
spec 14465 17 14549
spec 14431 973 14550
spec 14397 1 14551
mp 14364 14552 2990
mp 14339 14553 2990
mp 1796 14554 2990
mp 13531 14555 14005
mp 8705 14556 2990
refl 14017
law 14558
subst 14338 14017 17 14557 14559
subst 14337 17 14017 14560 14179
subst 14187 17 14014 14334 14561
subst 14026 14027 8787 14184 14562
* 1 5213
* 112 435
* 5 14565
* 1 14566
* 435 583
* 112 14568
* 5 14569
* 1 14570
* 5 5256
* 1 14572
* 1 6388
* 127 435
* 5 14575
* 1 14576
* 127 14568
* 5 14578
* 1 14579
* 127 583
* 5 14581
* 1 14582
+ 14580 14583
+ 14577 14584
+ 14574 14585
+ 14573 14586
+ 14571 14587
+ 14567 14588
+ 14564 14589
= 1 14025
+ 14571 14573
+ 14567 14592
+ 14564 14593
+ 14586 14594
* 17 14568
* 5 14596
* 583 590
* 435 14598
* 17 14599
* 5 14600
+ 14601 8796
+ 14597 14602
+ 8793 14603
* 17 14581
* 5 14605
* 127 14598
* 17 14607
* 5 14608
* 127 590
* 17 14610
* 5 14611
+ 14609 14612
+ 14606 14613
+ 6687 14614
+ 14604 14615
= 14616 1
+ 14573 14585
+ 14571 14618
+ 14567 14619
+ 14564 14620
+ 14574 14621
+ 14612 14603
+ 14609 14623
+ 14606 14624
+ 6687 14625
+ 8793 14626
= 14627 1
+ 14574 14620
+ 14564 14629
+ 8793 14625
+ 6687 14631
+ 6687 1
= 14632 14633
= 14631 1
+ 14574 14619
+ 14567 14636
+ 8793 14624
+ 14606 14638
+ 14606 1
= 14639 14640
= 14638 1
+ 14574 14618
+ 14571 14643
+ 8793 14623
+ 14609 14645
+ 14609 1
= 14646 14647
+ 14612 1
+ 8793 14649
+ 8793 1
+ 14612 14651
= 14650 14652
+ 8815 8
+ 5 8817
= 14654 14655
all 14656
spec 34 14574 2990
spec 14657 14573 14658
spec 14653 14585 14659
refl 14644
law 14661
subst 14648 14643 14587 14660 14662
+ 8793 14647
+ 14609 14651
= 14664 14665
spec 14657 14571 14658
spec 14666 14618 14667
subst 14642 14644 14588 14663 14668
refl 14637
law 14670
subst 14641 14636 14588 14669 14671
+ 8793 14640
+ 14606 14651
= 14673 14674
spec 14657 14567 14658
spec 14675 14619 14676
subst 14635 14637 14589 14672 14677
refl 14630
law 14679
subst 14634 14629 14589 14678 14680
+ 8793 14633
+ 6687 14651
= 14682 14683
spec 14657 14564 14658
spec 14684 14620 14685
subst 14628 14630 14590 14681 14686
+ 14585 14594
+ 14574 14688
+ 14603 14615
+ 8793 14690
= 14691 14651
= 14690 1
+ 14573 14584
+ 14571 14694
+ 14567 14695
+ 14564 14696
+ 14577 14697
+ 14612 14602
+ 14609 14699
+ 14606 14700
+ 6687 14701
+ 14597 14702
= 14703 1
+ 14577 14696
+ 14564 14705
+ 14597 14701
+ 6687 14707
= 14708 14633
= 14707 1
+ 14577 14695
+ 14567 14711
+ 14597 14700
+ 14606 14713
= 14714 14640
= 14713 1
+ 14577 14694
+ 14571 14717
+ 14597 14699
+ 14609 14719
= 14720 14647
+ 14597 14649
+ 14597 1
+ 14612 14723
= 14722 14724
* 112 14598
* 17 14726
+ 14727 8
+ 14727 1
+ 5 14729
= 14728 14730
all 14731
spec 34 14577 2990
spec 14732 14573 14733
spec 14725 14584 14734
refl 14718
law 14736
subst 14721 14717 14618 14735 14737
+ 14597 14647
+ 14609 14723
= 14739 14740
spec 14732 14571 14733
spec 14741 14694 14742
subst 14716 14718 14619 14738 14743
refl 14712
law 14745
subst 14715 14711 14619 14744 14746
+ 14597 14640
+ 14606 14723
= 14748 14749
spec 14732 14567 14733
spec 14750 14695 14751
subst 14710 14712 14620 14747 14752
refl 14706
law 14754
subst 14709 14705 14620 14753 14755
+ 14597 14633
+ 6687 14723
= 14757 14758
spec 14732 14564 14733
spec 14759 14696 14760
subst 14704 14706 14621 14756 14761
+ 14584 14594
+ 14577 14763
+ 14602 14615
+ 14597 14765
= 14766 14723
= 14765 1
+ 14573 14583
+ 14571 14769
+ 14567 14770
+ 14564 14771
+ 14580 14772
+ 14612 8796
+ 14609 14774
+ 14606 14775
+ 6687 14776
+ 14601 14777
= 14778 1
+ 14580 14771
+ 14564 14780
+ 14601 14776
+ 6687 14782
= 14783 14633
= 14782 1
+ 14580 14770
+ 14567 14786
+ 14601 14775
+ 14606 14788
= 14789 14640
= 14788 1
+ 14580 14769
+ 14571 14792
+ 14601 14774
+ 14609 14794
= 14795 14647
+ 14601 14649
+ 14601 1
+ 14612 14798
= 14797 14799
* 590 761
* 583 14801
* 112 14802
* 17 14803
+ 14804 8
+ 14804 1
+ 5 14806
= 14805 14807
all 14808
spec 34 14580 2990
spec 14809 14573 14810
spec 14800 14583 14811
refl 14793
law 14813
subst 14796 14792 14694 14812 14814
+ 14601 14647
+ 14609 14798
= 14816 14817
spec 14809 14571 14810
spec 14818 14769 14819
subst 14791 14793 14695 14815 14820
refl 14787
law 14822
subst 14790 14786 14695 14821 14823
+ 14601 14640
+ 14606 14798
= 14825 14826
spec 14809 14567 14810
spec 14827 14770 14828
subst 14785 14787 14696 14824 14829
refl 14781
law 14831
subst 14784 14780 14696 14830 14832
+ 14601 14633
+ 6687 14798
= 14834 14835
spec 14809 14564 14810
spec 14836 14771 14837
subst 14779 14781 14697 14833 14838
+ 14583 14594
+ 14580 14840
+ 8796 14615
+ 14601 14842
= 14843 14798
= 14842 1
+ 14583 14593
+ 14564 14846
+ 8796 14614
+ 6687 14848
= 14849 14633
= 14848 1
+ 14583 14592
+ 14567 14852
+ 8796 14613
+ 14606 14854
= 14855 14640
= 14854 1
+ 14583 14573
+ 14571 14858
+ 8796 14612
+ 14609 14860
= 14861 14647
+ 8796 1
+ 1 8796
= 14863 14864
spec 15 14583 2990
spec 14865 14573 14866
refl 14859
law 14868
subst 14862 14858 14769 14867 14869
+ 8796 14647
+ 14609 14863
= 14871 14872
* 112 8803
* 17 14874
+ 14875 8
+ 14875 1
+ 5 14877
= 14876 14878
all 14879
spec 34 14583 2990
spec 14880 14571 14881
spec 14873 14573 14882
subst 14857 14859 14770 14870 14883
refl 14853
law 14885
subst 14856 14852 14770 14884 14886
+ 8796 14640
+ 14606 14863
= 14888 14889
spec 14880 14567 14881
spec 14890 14592 14891
subst 14851 14853 14771 14887 14892
refl 14847
law 14894
subst 14850 14846 14771 14893 14895
+ 8796 14633
+ 6687 14863
= 14897 14898
spec 14880 14564 14881
spec 14899 14593 14900
subst 14845 14847 14772 14896 14901
refl 14841
law 14903
subst 14844 14840 14772 14902 14904
+ 14602 1
+ 14601 14863
= 14906 14907
+ 14804 5
+ 14909 1
= 14910 14805
all 14911
spec 23 14580 2990
spec 14912 14583 14913
spec 14908 14594 14914
subst 14768 14841 14773 14905 14915
subst 14768 14773 14697 14839 14916
refl 14764
law 14918
subst 14767 14763 14697 14917 14919
+ 14603 1
+ 14597 14906
= 14921 14922
+ 14727 5
+ 14924 1
= 14925 14728
all 14926
spec 23 14577 2990
spec 14927 14584 14928
spec 14923 14594 14929
subst 14693 14764 14698 14920 14930
subst 14693 14698 14621 14762 14931
refl 14689
law 14933
subst 14692 14688 14621 14932 14934
+ 14604 1
+ 8793 14921
= 14936 14937
+ 8815 5
+ 14939 1
= 14940 14654
all 14941
spec 23 14574 2990
spec 14942 14585 14943
spec 14938 14594 14944
subst 14617 14689 14622 14935 14945
subst 14617 14622 14590 14687 14946
+ 14586 14018
+ 14604 14024
= 14949 14936
= 14024 1
+ 14564 14573
* 5142 14952
+ 6687 14612
* 4826 14954
= 14955 1
+ 14567 14571
+ 14952 14957
+ 14606 14609
+ 14954 14959
= 14960 1
+ 14573 14957
+ 14564 14962
+ 14612 14959
+ 6687 14964
= 14965 14633
= 14964 1
+ 14573 14571
+ 14567 14968
+ 14612 14609
+ 14606 14970
= 14971 14640
+ 1 14612
= 14649 14973
spec 15 14573 2990
spec 14974 14571 14975
refl 14969
law 14977
subst 14972 14968 14592 14976 14978
+ 14612 14640
+ 14606 14649
= 14980 14981
* 435 761
* 112 14983
* 17 14984
+ 14985 8
+ 14985 1
+ 5 14987
= 14986 14988
all 14989
spec 34 14573 2990
spec 14990 14567 14991
spec 14982 14571 14992
subst 14967 14969 14593 14979 14993
refl 14963
law 14995
subst 14966 14962 14593 14994 14996
+ 14954 1
+ 6687 14649
= 14998 14999
* 17 14565
+ 15001 5
+ 15002 1
+ 15001 8
= 15003 15004
all 15005
spec 23 14564 2990
spec 15006 14573 15007
spec 15000 14957 15008
subst 14961 14963 14594 14997 15009
* 51 14952
* 435 14952
+ 15011 15012
* 51 14954
* 583 14954
+ 15014 15015
= 15016 1
+ 14952 15012
+ 14954 15015
= 15019 14998
= 15015 1
* 435 14564
* 435 14573
+ 15022 15023
* 583 6687
* 583 14612
+ 15025 15026
= 15027 1
+ 14567 15023
+ 14606 15026
= 15030 14640
= 15026 1
* 435 14572
* 1 15033
* 583 14611
* 5 15035
= 15036 59
= 15035 1
* 435 5256
* 5 15039
* 583 14610
* 17 15041
= 15042 70
= 15041 1
* 14565 583
* 14581 1
* 127 5273
= 15046 15047
* 8863 1
* 435 59
= 15049 15050
all 15051
spec 86 112 2990
spec 15052 435 15053
spec 15048 583 15054
* 6710 583
* 583 127
* 15057 590
= 15058 4780
spec 5274 112 5275
refl 15056
law 15061
subst 15059 6710 14565 15060 15062
= 1 15058
* 15057 1
* 583 3815
= 15065 15066
spec 8848 112 8849
spec 15067 583 15068
subst 15064 15056 15039 15069 15062
subst 15044 15056 15045 15063 15070
subst 15044 15045 14569 15055 15071
refl 15040
law 15073
subst 15043 15039 14569 15072 15074
* 8858 5256
spec 8860 5256 8861
* 8863 5256
* 4880 14610
* 1 14610
= 15079 15080
refl 15078
law 15082
subst 15081 8863 8858 8868 15083
= 1 15079
spec 8875 5256 8876
subst 15085 15078 15033 15086 15083
subst 15038 15078 15076 15084 15087
subst 15038 15076 15040 15077 15088
subst 15038 15040 14570 15075 15089
refl 15034
law 15091
subst 15037 15033 14570 15090 15092
* 5139 14572
* 4749 1
* 5 5273
= 15095 15096
spec 85 435 5222
spec 15097 14572 15098
* 5269 14572
* 4898 14611
* 1 14611
= 15101 15102
refl 15100
law 15104
subst 15103 5269 5139 5276 15105
= 1 15101
spec 8848 1 8849
spec 6736 14572 15108
subst 15107 15100 15023 15109 15105
subst 15032 15100 15094 15106 15110
subst 15032 15094 15034 15099 15111
subst 15032 15034 14571 15093 15112
refl 15029
law 15114
subst 15031 15023 14571 15113 15115
+ 1 15026
= 15027 15117
= 15025 1
* 435 5213
* 1 15120
* 583 6686
* 5 15122
= 15123 59
= 15122 1
* 5 6710
* 17 15057
= 15127 70
refl 15126
law 15129
subst 15128 6710 14565 15060 15130
* 8858 112
spec 8860 112 8861
* 8863 112
* 4880 127
= 15135 6200
refl 15134
law 15137
subst 15136 8863 8858 8868 15138
= 1 15135
spec 8875 112 8876
subst 15140 15134 15120 15141 15138
subst 15125 15134 15132 15139 15142
subst 15125 15132 15126 15133 15143
subst 15125 15126 14566 15131 15144
refl 15121
law 15146
subst 15124 15120 14566 15145 15147
* 5139 5213
spec 15097 5213 15098
* 5269 5213
* 4898 6686
* 1 6686
= 15152 15153
refl 15151
law 15155
subst 15154 5269 5139 5276 15156
= 1 15152
spec 6736 5213 15108
subst 15158 15151 15022 15159 15156
subst 15119 15151 15149 15157 15160
subst 15119 15149 15121 15150 15161
subst 15119 15121 14567 15148 15162
refl 15024
law 15164
subst 15118 15022 14567 15163 15165
subst 15028 15029 14957 15116 15166
* 583 14633
+ 15025 5273
= 15168 15169
spec 9009 14564 9010
spec 15170 14573 15171
subst 15021 15024 14957 15167 15172
refl 15018
law 15174
subst 15020 15012 14957 15173 15175
+ 1 15015
= 15016 15177
= 15014 1
* 51 14564
* 51 14573
+ 15180 15181
* 51 6687
* 51 14612
+ 15183 15184
= 15185 1
+ 14564 15181
+ 6687 15184
= 15188 14633
spec 56 14573 2990
refl 15187
law 15191
subst 15189 15181 14573 15190 15192
+ 1 15184
= 15185 15194
spec 56 14564 2990
refl 15182
law 15197
subst 15195 15180 14564 15196 15198
subst 15186 15187 14952 15193 15199
* 51 14633
+ 15183 55
= 15201 15202
* 51 8
+ 233 55
= 15204 15205
all 15206
spec 74 51 2990
spec 15207 14564 15208
spec 15203 14573 15209
subst 15179 15182 14952 15200 15210
refl 15013
law 15212
subst 15178 15011 14952 15211 15213
subst 15017 15018 14958 15176 15214
spec 5335 14952 5336
subst 14956 15013 14958 15215 15216
subst 14956 14958 14594 15010 15217
* 5142 14017
* 4826 14023
= 15220 5333
= 14023 1
* 1 4749
+ 64 15223
* 15224 112
* 9047 127
= 15226 1
* 64 112
* 15223 112
+ 15228 15229
* 8820 127
+ 6690 15231
= 15232 1
+ 14564 15229
+ 6687 15231
= 15235 14633
= 15231 1
* 4749 112
* 1 15238
* 4752 127
* 5 15240
= 15241 59
= 15240 1
* 5 5316
* 590 127
* 17 15245
= 15246 70
spec 4886 112 4887
refl 15244
law 15249
subst 15247 5316 5256 15248 15250
spec 4895 112 4896
subst 15243 15244 14572 15251 15252
refl 15239
law 15254
subst 15242 15238 14572 15253 15255
* 8820 1
* 5 4893
= 15257 15258
spec 85 4749 5222
spec 15259 112 15260
subst 15237 15239 14573 15256 15261
refl 15234
law 15263
subst 15236 15229 14573 15262 15264
+ 1 15231
= 15232 15266
* 4743 1
* 5 70
= 15268 15269
spec 85 5 5222
spec 15270 112 15271
refl 15230
law 15273
subst 15267 15228 14564 15272 15274
subst 15233 15234 14952 15265 15275
* 9047 1
+ 15268 15257
= 15277 15278
+ 4762 5
* 15280 1
+ 4768 59
= 15281 15282
all 15283
spec 80 64 2990
spec 15284 15223 15285
spec 15279 112 15286
subst 15227 15230 14952 15276 15287
= 14023 6200
= 8788 1
* 4750 1
= 9118 1
+ 59 15095
= 9123 1
+ 64 15095
+ 4743 1
= 9127 15296
= 9122 1
* 5 5227
= 9131 1
* 64 583
spec 15270 583 15271
= 9136 4780
= 70 4995
spec 66 5 2990
spec 15304 1 15305
refl 2189
law 15307
subst 15303 59 64 15306 15308
= 1 9136
spec 4774 1 4775
spec 84 583 15311
subst 15310 2189 15299 15312 15308
subst 15300 2189 15301 15309 15313
subst 15300 15301 15223 15302 15314
= 9147 70
refl 15096
law 15317
subst 15316 5273 5227 7380 15318
spec 4895 1 4896
subst 15298 15096 15299 15319 15320
subst 15298 15299 15223 15315 15321
refl 15295
law 15323
subst 15297 15095 15223 15322 15324
+ 1 9122
= 9123 15326
refl 15293
law 15328
subst 15327 59 64 15306 15329
subst 15294 15295 15224 15325 15330
* 4753 1
+ 70 4893
= 15332 15333
spec 8541 4749 8542
spec 15334 1 15335
subst 15292 15293 15224 15331 15336
= 8788 64
= 8787 1
= 8787 4995
refl 973
law 15341
subst 15340 844 4826 7286 15342
subst 15339 4973 4750 4994 15343
refl 14016
law 15345
subst 15338 973 4750 15344 15346
subst 15290 15291 15224 15337 15347
subst 15289 14016 15224 15348 14559
subst 15222 15225 14952 15288 15349
refl 15219
law 15351
subst 15221 14017 14952 15350 15352
* 1 14023
= 14024 15354
refl 14018
law 15356
subst 15355 634 5142 5189 15357
subst 14951 15219 14953 15353 15358
subst 14951 14953 14594 15218 15359
refl 14948
law 15361
subst 14950 14018 14594 15360 15362
+ 1 14024
= 14025 15364
= 14022 1
+ 14574 14577
* 4826 15367
+ 8793 14597
* 4828 15369
= 15370 1
+ 15367 14584
+ 15369 1
+ 8793 14723
= 15373 15374
spec 14942 14577 14943
spec 15375 14584 15376
* 51 15367
* 583 15367
+ 15378 15379
* 51 15369
* 590 15369
+ 15381 15382
= 15383 1
+ 15367 15379
+ 15369 15382
= 15386 15373
= 15382 1
+ 14583 14580
spec 14865 14580 14866
* 583 14574
* 583 14577
+ 15391 15392
* 590 8793
* 590 14597
+ 15394 15395
= 15396 1
+ 14583 15392
+ 8796 15395
= 15399 14863
= 15395 1
* 583 14576
* 1 15402
* 590 14596
* 5 15404
= 15405 59
= 15404 1
* 583 14575
* 5 15408
* 590 14568
* 17 15410
= 15411 70
= 15410 1
* 583 435
* 127 15414
* 590 583
* 435 15416
= 15417 5269
spec 4886 435 4887
refl 15415
law 15420
subst 15418 15414 14568 15419 15421
* 14581 435
* 8794 1
* 435 4885
= 15424 15425
spec 6737 583 6738
spec 15426 435 15427
* 15057 435
* 9069 583
= 15430 5227
spec 4886 127 4887
refl 15429
law 15433
subst 15431 15057 14581 15432 15434
= 1 15430
* 9069 1
* 590 5269
= 15437 15438
spec 4915 127 4916
spec 15439 435 15440
subst 15436 15429 15408 15441 15434
subst 15413 15429 15423 15435 15442
subst 15413 15423 15415 15428 15443
subst 15413 15415 14578 15422 15444
refl 15409
law 15446
subst 15412 15408 14578 15445 15447
* 4749 14575
spec 4895 14575 4896
* 4898 14575
* 4900 14568
* 1 14568
= 15452 15453
refl 15451
law 15455
subst 15454 4898 4749 4903 15456
= 1 15452
spec 4910 14575 4917
subst 15458 15451 15402 15459 15456
subst 15407 15451 15449 15457 15460
subst 15407 15449 15409 15450 15461
subst 15407 15409 14579 15448 15462
refl 15403
law 15464
subst 15406 15402 14579 15463 15465
* 5227 14576
* 7303 1
* 5 4885
= 15468 15469
spec 85 583 5222
spec 15470 14576 15471
* 5273 14576
* 7377 14596
* 1 14596
= 15474 15475
refl 15473
law 15477
subst 15476 5273 5227 7380 15478
= 1 15474
spec 4915 1 4916
spec 8847 14576 15481
subst 15480 15473 15392 15482 15478
subst 15401 15473 15467 15479 15483
subst 15401 15467 15403 15472 15484
subst 15401 15403 14580 15466 15485
refl 15398
law 15487
subst 15400 15392 14580 15486 15488
+ 1 15395
= 15396 15490
= 15394 1
* 583 6388
* 1 15493
* 590 5200
* 5 15495
= 15496 59
= 15495 1
* 5 15057
= 9070 70
refl 15499
law 15501
subst 15500 15057 14581 15432 15502
* 4749 127
spec 4895 127 4896
* 4898 127
* 4900 435
= 15507 5139
refl 15506
law 15509
subst 15508 4898 4749 4903 15510
= 1 15507
spec 4910 127 4917
subst 15512 15506 15493 15513 15510
subst 15498 15506 15504 15511 15514
subst 15498 15504 15499 15505 15515
subst 15498 15499 14582 15503 15516
refl 15494
law 15518
subst 15497 15493 14582 15517 15519
* 5227 6388
spec 15470 6388 15471
* 5273 6388
* 7377 5200
= 15524 5201
refl 15523
law 15526
subst 15525 5273 5227 7380 15527
= 1 15524
spec 8847 6388 15481
subst 15529 15523 15391 15530 15527
subst 15492 15523 15521 15528 15531
subst 15492 15521 15494 15522 15532
subst 15492 15494 14583 15520 15533
refl 15393
law 15535
subst 15491 15391 14583 15534 15536
subst 15397 15398 15389 15489 15537
* 590 14651
+ 15394 4885
= 15539 15540
* 761 8
+ 4911 8892
= 15542 15543
all 15544
spec 74 583 2990
spec 15545 14574 15546
spec 15541 14577 15547
subst 15388 15393 15389 15538 15548
subst 15388 15389 14584 15390 15549
refl 15385
law 15551
subst 15387 15379 14584 15550 15552
+ 1 15382
= 15383 15554
= 15381 1
* 51 14574
* 51 14577
+ 15557 15558
* 51 8793
* 51 14597
+ 15560 15561
= 15562 1
+ 14574 15558
+ 8793 15561
= 15565 14651
spec 56 14577 2990
refl 15564
law 15568
subst 15566 15558 14577 15567 15569
+ 1 15561
= 15562 15571
spec 56 14574 2990
refl 15559
law 15574
subst 15572 15557 14574 15573 15575
subst 15563 15564 15367 15570 15576
* 51 14651
+ 15560 55
= 15578 15579
spec 15207 14574 15208
spec 15580 14577 15581
subst 15556 15559 15367 15577 15582
refl 15380
law 15584
subst 15555 15378 15367 15583 15585
subst 15384 15385 15372 15553 15586
spec 4935 15367 4942
subst 15371 15380 15372 15587 15588
subst 15371 15372 14586 15377 15589
* 4826 14014
* 4828 14021
= 15592 4933
= 14021 1
* 1 8858
+ 64 15595
* 15596 127
* 4746 435
= 15598 1
* 64 127
* 15595 127
+ 15600 15601
* 4745 435
+ 9052 15603
= 15604 1
+ 14574 15601
+ 8793 15603
= 15607 14651
= 15603 1
* 8858 127
* 1 15610
* 4744 435
* 5 15612
= 15613 59
= 15612 1
* 5 6390
* 17 15414
= 15617 70
spec 5274 127 5275
refl 15616
law 15620
subst 15618 6390 14575 15619 15621
spec 8860 127 8861
subst 15615 15616 14576 15622 15623
refl 15611
law 15625
subst 15614 15610 14576 15624 15626
* 4745 1
* 5 7367
= 15628 15629
spec 85 8858 5222
spec 15630 127 15631
subst 15609 15611 14577 15627 15632
refl 15606
law 15634
subst 15608 15601 14577 15633 15635
+ 1 15603
= 15604 15637
spec 15270 127 15271
refl 15602
law 15640
subst 15638 15600 14574 15639 15641
subst 15605 15606 15367 15636 15642
* 4746 1
+ 15268 15628
= 15644 15645
spec 15284 15595 15285
spec 15646 127 15647
subst 15599 15602 15367 15643 15648
= 14021 5139
= 14020 1
* 5 5140
= 4751 1
* 5 5139
+ 59 15654
= 4757 1
+ 64 15654
= 4761 15296
= 4756 1
* 64 435
spec 15270 435 15271
= 4778 5227
refl 1539
law 15663
subst 15662 59 64 15306 15664
= 1 4778
spec 84 435 15311
subst 15666 1539 15654 15667 15664
subst 15659 1539 15660 15665 15668
subst 15659 15660 15595 15661 15669
refl 15657
law 15671
subst 15658 15654 15595 15670 15672
+ 1 4756
= 4757 15674
refl 15655
law 15676
subst 15675 59 64 15306 15677
subst 15656 15657 15596 15673 15678
spec 4847 1 4848
spec 72 5139 15680
subst 15653 15655 15596 15679 15681
= 14020 70
= 973 1
* 5142 1
= 4973 1
+ 55 5269
= 4976 1
+ 1 5269
= 4980 8
refl 15689
law 15691
subst 15690 5269 5139 5276 15692
+ 1 4898
= 4976 15694
spec 56 1 2990
refl 15687
law 15697
subst 15695 55 1 15696 15698
subst 15688 15689 5140 15693 15699
spec 5335 1 5336
subst 15686 15687 5140 15700 15701
= 973 64
refl 13476
law 15704
subst 15703 634 5142 5189 15705
subst 15684 15685 5140 15702 15706
refl 14013
law 15708
subst 15683 13476 5140 15707 15709
subst 15651 15652 15596 15682 15710
subst 15650 14013 15596 15711 14333
subst 15594 15597 15367 15649 15712
refl 15591
law 15714
subst 15593 14014 15367 15713 15715
* 1 14021
= 14022 15717
refl 14015
law 15719
subst 15718 844 4826 7286 15720
subst 15366 15591 15368 15716 15721
subst 15366 15368 14586 15590 15722
refl 14019
law 15724
subst 15365 14015 14586 15723 15725
subst 14026 14948 14595 15363 15726
subst 14026 14595 14590 14947 15727
subst 14591 14019 14590 15728 15725
* 5 14568
* 1 15730
+ 15731 15223
+ 15595 15732
+ 64 15733
+ 112 127
* 15734 15735
* 17 14598
* 5 15737
+ 15738 8820
+ 4745 15739
+ 4743 15740
+ 127 435
* 15741 15742
= 15743 1
+ 14564 14574
+ 15745 14620
+ 6687 8793
+ 15747 14625
= 15748 1
+ 15747 1
= 15750 14683
spec 15006 14574 15007
spec 15751 14620 15752
subst 15749 14630 14590 14681 15753
* 64 15735
* 15733 15735
+ 15755 15756
* 4743 15742
* 15740 15742
+ 15758 15759
= 15760 1
+ 15745 15756
+ 15747 15759
= 15763 15750
= 15759 1
+ 14567 14577
+ 15766 14695
+ 14606 14597
+ 15768 14700
= 15769 1
+ 15768 1
= 15771 14749
* 112 8794
* 17 15773
+ 15774 5
+ 15775 1
+ 15774 8
= 15776 15777
all 15778
spec 23 14567 2990
spec 15779 14577 15780
spec 15772 14695 15781
subst 15770 14712 14620 14747 15782
* 15595 15735
* 15732 15735
+ 15784 15785
* 4745 15742
* 15739 15742
+ 15787 15788
= 15789 1
+ 15766 15785
+ 15768 15788
= 15792 15771
= 15788 1
+ 14571 14580
+ 15795 14769
+ 14609 14601
+ 15797 14774
= 15798 1
+ 15797 1
= 15800 14817
* 435 14801
* 112 15802
* 17 15803
+ 15804 5
+ 15805 1
+ 15804 8
= 15806 15807
all 15808
spec 23 14571 2990
spec 15809 14580 15810
spec 15801 14769 15811
subst 15799 14793 14695 14815 15812
* 15731 15735
* 15223 15735
+ 15814 15815
* 15738 15742
* 8820 15742
+ 15817 15818
= 15819 1
+ 15795 15815
+ 15797 15818
= 15822 15800
= 15818 1
* 15223 127
+ 15229 15825
+ 15231 9053
= 15827 1
+ 14573 15825
+ 14612 9053
= 15830 14649
= 9053 1
* 1 15504
= 9064 59
= 9063 1
subst 15835 15499 14582 15503 15505
refl 15833
law 15837
subst 15834 15504 14582 15836 15838
spec 15259 127 15260
subst 15832 15833 14583 15839 15840
refl 15829
law 15842
subst 15831 15825 14583 15841 15843
+ 1 9053
= 15827 15845
refl 15826
law 15847
subst 15846 15229 14573 15262 15848
subst 15828 15829 14769 15844 15849
* 8820 128
+ 15231 15257
= 15851 15852
* 8823 8
* 8823 5
+ 15855 9087
= 15854 15856
all 15857
spec 74 15223 2990
spec 15858 112 15859
spec 15853 127 15860
subst 15824 15826 14769 15850 15861
refl 15821
law 15863
subst 15823 15815 14769 15862 15864
+ 1 15818
= 15819 15866
= 15817 1
* 15731 112
* 15731 127
+ 15869 15870
* 15738 127
* 15738 435
+ 15872 15873
= 15874 1
+ 14571 15870
+ 14609 15873
= 15877 14647
= 15873 1
* 15730 127
* 1 15880
* 15737 435
* 5 15882
= 15883 59
= 15882 1
* 14568 127
* 5 15886
* 14598 435
* 17 15888
= 15889 70
= 15888 1
* 435 14581
* 583 8794
= 15893 1
* 14575 583
* 14568 1
* 435 5273
= 15896 15897
spec 6737 435 6738
spec 15898 583 15899
* 6390 583
* 15414 590
= 15902 4780
refl 15901
law 15904
subst 15903 6390 14575 15619 15905
= 1 15902
* 15414 1
* 583 5269
= 15908 15909
spec 8848 127 8849
spec 15910 583 15911
subst 15907 15901 15892 15912 15905
subst 15894 15901 15895 15906 15913
subst 15894 15895 14578 15900 15914
* 435 15057
* 583 9069
= 15917 5273
refl 15916
law 15919
subst 15918 15057 14581 15432 15920
* 14598 1
* 583 4885
= 15922 15923
spec 8848 583 8849
spec 15924 127 15925
subst 15891 15916 15892 15921 15926
subst 15891 15892 14578 15915 15927
refl 15887
law 15929
subst 15890 15886 14578 15928 15930
* 15737 1
* 17 15922
= 15932 15933
spec 4774 14568 4775
spec 15934 127 15935
subst 15885 15887 14579 15931 15936
refl 15881
law 15938
subst 15884 15880 14579 15937 15939
* 15738 1
* 5 15932
= 15941 15942
spec 85 15730 5222
spec 15943 127 15944
subst 15879 15881 14580 15940 15945
refl 15876
law 15947
subst 15878 15870 14580 15946 15948
+ 1 15873
= 15874 15950
= 15872 1
* 15730 112
* 1 15953
* 15737 127
* 5 15955
= 15956 59
= 15955 1
* 14568 112
* 5 15959
* 14598 127
* 17 15961
= 15962 70
= 15961 1
* 435 5316
* 583 15245
= 15966 5273
refl 15965
law 15968
subst 15967 5316 5256 15248 15969
spec 15924 112 15925
subst 15964 15965 15039 15970 15971
subst 15964 15039 14569 15072 15972
refl 15960
law 15974
subst 15963 15959 14569 15973 15975
spec 15934 112 15935
subst 15958 15960 14570 15976 15977
refl 15954
law 15979
subst 15957 15953 14570 15978 15980
spec 15943 112 15944
subst 15952 15954 14571 15981 15982
refl 15871
law 15984
subst 15951 15869 14571 15983 15985
subst 15875 15876 15795 15949 15986
* 15738 128
+ 15872 15941
= 15988 15989
* 112 14801
* 17 15991
* 15992 8
* 15992 5
* 15992 1
+ 15994 15995
= 15993 15996
all 15997
spec 74 15731 2990
spec 15998 112 15999
spec 15990 127 16000
subst 15868 15871 15795 15987 16001
refl 15816
law 16003
subst 15867 15814 15795 16002 16004
subst 15820 15821 15796 15865 16005
* 15739 1
+ 15941 15257
= 16007 16008
+ 15992 5
* 16010 1
+ 15995 59
= 16011 16012
all 16013
spec 80 15731 2990
spec 16014 15223 16015
spec 16009 15735 16016
subst 15794 15816 15796 16006 16017
subst 15794 15796 14695 15813 16018
refl 15791
law 16020
subst 15793 15785 14695 16019 16021
+ 1 15788
= 15789 16023
= 15787 1
* 15595 112
+ 16026 15601
* 4745 127
+ 16028 15603
= 16029 1
+ 14567 15601
+ 14606 15603
= 16032 14640
refl 16031
law 16034
subst 16033 15601 14577 15633 16035
= 16029 15637
= 16028 1
* 1 15132
* 4744 127
* 5 16040
= 16041 59
= 16040 1
subst 16043 15126 14566 15131 15133
refl 16039
law 16045
subst 16042 15132 14566 16044 16046
spec 15630 112 15631
subst 16038 16039 14567 16047 16048
refl 16027
law 16050
subst 16037 16026 14567 16049 16051
subst 16030 16031 15766 16036 16052
* 4745 128
+ 16028 15628
= 16054 16055
* 10575 8
* 10575 5
* 10575 1
+ 16058 16059
= 16057 16060
all 16061
spec 74 15595 2990
spec 16062 112 16063
spec 16056 127 16064
subst 16025 16027 15766 16053 16065
refl 15786
law 16067
subst 16024 15784 15766 16066 16068
subst 15790 15791 15767 16022 16069
* 15740 1
+ 15628 16007
= 16071 16072
+ 10575 5
* 16074 1
+ 16059 59
= 16075 16076
all 16077
spec 80 15595 2990
spec 16078 15732 16079
spec 16073 15735 16080
subst 15765 15786 15767 16070 16081
subst 15765 15767 14620 15783 16082
refl 15762
law 16084
subst 15764 15756 14620 16083 16085
+ 1 15759
= 15760 16087
= 15758 1
+ 15228 15600
+ 6690 9052
= 16091 1
+ 14564 15600
+ 6687 9052
= 16094 14633
refl 16093
law 16096
subst 16095 15600 14574 15639 16097
+ 1 9052
= 16091 16099
refl 16090
law 16101
subst 16100 15228 14564 15272 16102
subst 16092 16093 15745 16098 16103
* 4743 128
+ 6690 15268
= 16105 16106
* 4762 8
* 4762 5
+ 16109 4768
= 16108 16110
all 16111
spec 74 64 2990
spec 16112 112 16113
spec 16107 127 16114
subst 16089 16090 15745 16104 16115
refl 15757
law 16117
subst 16088 15755 15745 16116 16118
subst 15761 15762 15746 16086 16119
* 15741 1
+ 15268 16071
= 16121 16122
spec 15284 15733 15285
spec 16123 15735 16124
subst 15744 15757 15746 16120 16125
subst 15744 15746 14590 15754 16126
* 15734 892
* 15741 1686
= 16129 16121
= 2245 10045
spec 15 127 2990
spec 16131 112 16132
refl 16128
law 16134
subst 16130 892 15735 16133 16135
* 1 1686
= 14011 16137
= 14010 1
* 4750 5140
* 4753 4750
= 16141 1
+ 15596 15732
+ 4746 1
+ 4745 1
+ 4743 16145
= 16144 16146
+ 15280 1
+ 4762 8
= 16148 16149
all 16150
spec 23 64 2990
spec 16151 15595 16152
spec 16147 15732 16153
* 4749 5140
+ 15652 16155
* 4752 4750
+ 4751 16157
= 16158 1
+ 15596 16155
+ 4746 16157
= 16161 16144
= 16157 1
+ 15223 15731
+ 8820 1
+ 1 8820
= 16165 16166
spec 15 15223 2990
spec 16167 15731 16168
* 4749 5139
+ 15095 16170
* 4752 4749
+ 9122 16172
= 16173 1
+ 15223 16170
+ 8820 16172
= 16176 16165
= 16172 1
* 5 15453
* 5 14598
* 17 16180
= 16181 1
* 64 14568
spec 15270 14568 15271
* 59 14568
* 69 14598
* 1 14598
= 16186 16187
refl 16185
law 16189
subst 16188 59 64 15306 16190
= 1 16186
spec 84 14568 15311
subst 16192 16185 16179 16193 16190
subst 16182 16185 16183 16191 16194
subst 16182 16183 15731 16184 16195
* 583 5139
* 5 16197
* 590 4749
* 17 16199
= 16200 70
= 16199 1
* 1 15414
* 5 15416
= 16204 59
refl 16203
law 16206
subst 16205 15414 14568 15419 16207
* 5227 435
spec 15470 435 15471
* 5273 435
* 7377 583
= 16212 5227
refl 16211
law 16214
subst 16213 5273 5227 7380 16215
= 1 16212
spec 8847 435 15481
subst 16217 16211 16197 16218 16215
subst 16202 16211 16209 16216 16219
subst 16202 16209 16203 16210 16220
subst 16202 16203 15453 16208 16221
refl 16198
law 16223
subst 16201 16197 15453 16222 16224
spec 4895 5139 4896
subst 16178 16198 16179 16225 16226
subst 16178 16179 15731 16196 16227
refl 16175
law 16229
subst 16177 16170 15731 16228 16230
+ 1 16172
= 16173 16232
refl 16171
law 16234
subst 16233 15095 15223 15322 16235
subst 16174 16175 16164 16231 16236
* 4752 8
+ 9122 4893
= 16238 16239
* 8822 8
* 8822 5
+ 16242 9078
= 16241 16243
all 16244
spec 74 4749 2990
spec 16245 1 16246
spec 16240 5139 16247
subst 16163 16171 16164 16237 16248
subst 16163 16164 15732 16169 16249
refl 16160
law 16251
subst 16162 16155 15732 16250 16252
+ 1 16157
= 16158 16254
refl 16156
law 16256
subst 16255 15652 15596 15682 16257
subst 16159 16160 16143 16253 16258
spec 15334 5140 15335
subst 16142 16156 16143 16259 16260
subst 16142 16143 15734 16154 16261
* 4750 13476
* 4753 973
= 16264 15332
refl 16263
law 16266
subst 16265 13476 5140 15707 16267
* 1 973
= 14010 16269
refl 13477
law 16271
subst 16270 973 4750 15344 16272
subst 16139 16263 16140 16268 16273
subst 16139 16140 15734 16262 16274
refl 13478
law 16276
subst 16138 13477 15734 16275 16277
subst 14012 16128 15736 16136 16278
subst 14012 15736 14590 16127 16279
subst 14012 14590 14019 15729 16280
subst 14012 14019 8787 14563 16281
mp 13479 14009 16282
mp 13475 2990 16283
intro 16284
gen 16285
mp 8707 8708 16286
intro 16287
dne 16288
mp 13443 2990 16289
intro 16290
gen 16291
mp 8707 8708 16292
intro 16293
dne 16294
mp 13410 2990 16295
intro 16296
gen 16297
mp 8707 8708 16298
intro 16299
dne 16300
intro 16301
intro 16302
intro 16303
gen 16304
gen 16305
gen 16306
gen 16307
gen 16308
mp 1724 13385 16309
intro 16310
mp 1211 2990 2990
intro 16312
intro 16313
mp 1213 2990 16314
intro 16315
dne 16316
spec 1106 112 2990
mp 1034 16318 2990
intro 16319
mp 1108 16317 16320
= 13012 112
= 13013 127
* 2995 590
= 16324 435
* 6390 761
= 16326 583
* 15414 794
= 16328 1
= 1 590
= 3199 1122
imp 16331 89
all 16332
imp 16333 89
+ 1127 794
= 17 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16334 16340
imp 16341 89
imp 16342 89
imp 1118 16343
imp 16344 89
imp 16345 89
imp 247 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
= 3419 3019
imp 16355 89
all 16356
imp 16357 89
+ 3024 894
= 17 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16358 16364
imp 16365 89
imp 16366 89
imp 3016 16367
imp 16368 89
imp 16369 89
imp 247 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
= 736 3019
imp 16379 89
all 16380
imp 16381 89
+ 3024 112
= 17 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16382 16388
imp 16389 89
imp 16390 89
imp 3016 16391
imp 16392 89
imp 16393 89
imp 247 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
= 590 1
imp 16402 16403
imp 16378 16404
= 736 3221
imp 16406 89
all 16407
imp 16408 89
+ 3226 112
= 17 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16409 16415
imp 16416 89
imp 16417 89
imp 3218 16418
imp 16419 89
imp 16420 89
imp 247 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 104
imp 3490 16430
all 16431
spec 1441 894 2990
spec 16432 583 16433
spec 16405 17 16434
mp 16354 16435 2990
mp 1147 16436 2990
refl 583
law 16438
subst 16330 583 17 16437 16439
* 5139 794
= 16441 112
= 1 583
= 2997 1159
imp 16444 89
all 16445
imp 16446 89
+ 1164 761
= 17 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
imp 16455 89
imp 1155 16456
imp 16457 89
imp 16458 89
imp 247 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
= 736 1122
imp 16468 89
all 16469
imp 16470 89
+ 1127 112
= 17 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
imp 16479 89
imp 1118 16480
imp 16481 89
imp 16482 89
imp 247 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 6377
imp 16354 16492
imp 16402 104
imp 3270 16494
all 16495
spec 1441 794 2990
spec 16496 435 16497
spec 16493 5 16498
mp 16467 16499 2990
mp 1184 16500 2990
refl 435
law 16502
subst 16443 435 5 16501 16503
* 70 794
= 16505 112
= 1097 1513
imp 16507 89
all 16508
imp 16509 89
+ 1518 590
= 17 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16518 89
imp 1510 16519
imp 16520 89
imp 16521 89
imp 247 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
= 2997 1478
imp 16531 89
all 16532
imp 16533 89
+ 1483 761
= 17 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16534 16540
imp 16541 89
imp 16542 89
imp 1475 16543
imp 16544 89
imp 16545 89
imp 247 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 10157 4356
imp 16554 16555
imp 10101 104
imp 1184 16557
all 16558
spec 1441 590 2990
spec 16559 127 16560
spec 16556 1 16561
mp 16530 16562 2990
= 633 5649
imp 16564 89
all 16565
imp 16566 89
+ 5654 127
= 17 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16567 16573
imp 16574 89
imp 16575 89
imp 5648 16576
imp 16577 89
imp 16578 89
imp 247 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
+ 794 590
= 1109 16588
= 6160 9016
= 127 761
imp 16590 16591
= 10045 13
= 435 5
imp 16593 16594
all 16595
spec 46 112 2990
spec 16596 590 16597
spec 16592 794 16598
+ 894 127
= 16600 1
+ 894 761
= 1 16602
refl 16588
law 16604
subst 16603 16588 894 2990 16605
subst 16601 894 16588 16606 2990
mp 16589 16599 16607
subst 16587 112 590 16608 2990
mp 7791 16563 16609
subst 7885 127 1 16610 7911
subst 16506 1 127 16611 2990
subst 16442 5 435 16504 16612
subst 16329 17 583 16440 16613
intro 16614
mp 1186 2990 2990
intro 16616
intro 16617
mp 1188 2990 16618
intro 16619
dne 16620
mp 1186 16615 16621
intro 16622
mp 999 2990 2990
intro 16624
intro 16625
mp 1188 2990 16626
intro 16627
dne 16628
mp 999 16623 16629
intro 16630
mp 1189 2990 2990
intro 16632
intro 16633
mp 1191 2990 16634
intro 16635
dne 16636
mp 1189 16631 16637
intro 16638
mp 1184 2990 2990
intro 16640
intro 16641
mp 1191 2990 16642
intro 16643
dne 16644
mp 1184 16639 16645
intro 16646
mp 1192 2990 2990
intro 16648
intro 16649
mp 1194 2990 16650
intro 16651
dne 16652
mp 1192 16647 16653
intro 16654
mp 1147 2990 2990
intro 16656
intro 16657
mp 1194 2990 16658
intro 16659
dne 16660
mp 1147 16655 16661
intro 16662
mp 1195 2990 2990
intro 16664
intro 16665
mp 1197 2990 16666
intro 16667
dne 16668
mp 1195 16663 16669
intro 16670
mp 1110 2990 2990
intro 16672
intro 16673
mp 1197 2990 16674
intro 16675
dne 16676
mp 1110 16671 16677
intro 16678
mp 1198 16679 2990
mp 16327 2990 16680
intro 16681
gen 16682
mp 1200 2990 16683
intro 16684
dne 16685
mp 16325 2990 16686
intro 16687
gen 16688
mp 1203 2990 16689
intro 16690
dne 16691
mp 16323 2990 16692
intro 16693
gen 16694
mp 1206 2990 16695
intro 16696
dne 16697
mp 16322 2990 16698
intro 16699
gen 16700
mp 1209 16321 16701
intro 16702
dne 16703
intro 16704
intro 16705
intro 16706
intro 16707
intro 16708
gen 16709
gen 16710
gen 16711
gen 16712
gen 16713
gen 16714
gen 16715
mp 1454 16311 16716
intro 16717
= 633 13294
imp 16719 89
all 16720
imp 16721 89
+ 13299 127
= 17 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16722 16728
imp 16729 89
imp 16730 89
imp 13292 16731
imp 16732 89
imp 16733 89
imp 247 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 13319 104
imp 16742 16743
all 16744
all 16745
imp 1441 16746
all 16747
imp 1341 104
imp 1282 16749
all 16750
all 16751
ind 1441
spec 1343 5 2990
mp 1282 16754 2990
subst 11074 51 1 13280 16755
intro 16756
intro 16757
gen 16758
gen 16759
mp 16752 16753 16760
= 17 374
imp 16762 89
imp 999 16763
imp 16764 89
imp 16765 89
all 16766
= 169 903
imp 16768 89
all 16769
imp 16770 89
imp 16771 286
all 16772
all 16773
* 5872 5
s 16775
= 736 16776
imp 16777 89
all 16778
imp 16779 89
* 1 16776
+ 16781 112
= 17 16782
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 16780 16787
imp 16788 89
imp 16789 89
imp 16774 16790
imp 16791 89
imp 16792 89
imp 247 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
= 5 642
imp 16802 89
imp 6263 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16801 16808
spec 1412 17 2990
spec 16809 5 16810
mp 16742 16811 2990
= 17 642
imp 16813 89
imp 6263 16814
imp 16815 89
imp 16816 89
all 16817
= 633 16776
imp 16819 89
all 16820
imp 16821 89
+ 16781 127
= 17 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 16822 16828
imp 16829 89
imp 16830 89
imp 16774 16831
imp 16832 89
imp 16833 89
imp 247 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
= 169 1043
imp 16843 89
all 16844
imp 16845 89
imp 16846 286
all 16847
all 16848
* 6004 5
s 16850
= 736 16851
imp 16852 89
all 16853
imp 16854 89
* 1 16851
+ 16856 112
= 17 16857
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
imp 16855 16862
imp 16863 89
imp 16864 89
imp 16849 16865
imp 16866 89
imp 16867 89
imp 247 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
= 5 13476
imp 16877 89
imp 8705 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16876 16883
spec 1412 112 2990
spec 16884 5 16885
mp 16842 16886 2990
= 4357 1
mp 16813 2990 2990
intro 16889
intro 16890
mp 16815 2990 16891
intro 16892
dne 16893
subst 8585 17 642 16894 8597
= 4357 13476
imp 8705 11074
imp 930 16897
imp 5700 104
imp 1820 16899
all 16900
spec 16901 5 2990
spec 16898 1 16902
= 112 639
imp 16904 89
imp 965 16905
mp 965 2990 2990
intro 16907
intro 16908
mp 16906 2990 16909
intro 16910
dne 16911
mp 965 16903 16912
mp 6263 2990 2990
intro 16914
intro 16915
mp 16815 2990 16916
intro 16917
dne 16918
mp 6263 16913 16919
refl 639
law 16921
subst 16896 5 1 16920 16922
subst 16888 642 17 16895 16923
mp 16904 2990 2990
intro 16925
intro 16926
mp 16906 2990 16927
intro 16928
dne 16929
subst 13011 639 17 16924 16930
mp 12153 2990 16931
intro 16932
gen 16933
mp 16818 16887 16934
intro 16935
dne 16936
mp 37 2990 16937
intro 16938
gen 16939
mp 16767 16812 16940
intro 16941
dne 16942
intro 16943
intro 16944
gen 16945
gen 16946
intro 16947
gen 16948
mp 16748 16761 16949
mp 1442 16718 16950
intro 16951
imp 16767 89
= 112 642
imp 16954 89
imp 6263 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
s 4357
= 7 16961
imp 16962 89
all 16963
imp 16964 89
* 1 16961
+ 16966 5
= 112 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 16965 16972
imp 16973 89
imp 16974 89
all 16975
= 435 259
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 257 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
all 16986
spec 406 5 2990
spec 16987 1 16988
spec 404 112 16989
= 127 13476
imp 16991 89
imp 8705 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
spec 16995 1 2990
= 127 240
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 238 17003
imp 17004 89
= 583 259
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 257 17010
imp 17011 89
= 583 278
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 276 17017
imp 17018 89
imp 17012 17019
imp 969 17020
all 17021
all 17022
= 169 974
imp 17024 89
all 17025
imp 17026 89
+ 979 17
= 127 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 89
imp 17023 17036
imp 17037 89
imp 17038 89
imp 17005 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
spec 6261 17 2990
s 4977
= 232 17046
imp 17047 89
all 17048
imp 17049 89
* 1 17046
+ 17051 51
= 112 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17050 17057
imp 17058 89
* 270 127
s 17060
= 269 17061
imp 17062 89
all 17063
imp 17064 89
* 1 17061
+ 17066 267
= 435 17067
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 17065 17072
imp 17073 89
imp 818 17074
imp 1372 17075
all 17076
all 17077
imp 17078 16975
imp 17079 89
imp 17080 89
imp 17059 17081
imp 17082 89
spec 17042 5 2990
mp 17059 2990 2990
= 7 455
imp 17086 89
all 17087
imp 17088 89
* 1 455
+ 17090 5
= 583 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17089 17096
imp 17097 89
+ 5649 1
* 11341 435
s 17100
= 17099 17101
imp 17102 89
all 17103
imp 17104 89
* 1 17101
+ 17106 2178
= 583 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17105 17112
imp 17113 89
imp 17098 17114
imp 8240 17115
* 270 583
s 17117
= 269 17118
imp 17119 89
all 17120
imp 17121 89
* 1 17118
+ 17123 267
= 590 17124
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 17122 17129
imp 17130 89
imp 599 17131
imp 16846 17132
all 17133
spec 17134 5 2990
spec 17116 1 17135
= 3003 938
imp 17137 89
all 17138
imp 17139 89
= 3205 5
imp 17141 89
all 17142
imp 17143 89
= 736 5
imp 17145 89
all 17146
imp 17147 89
imp 17144 17148
imp 8430 17149
imp 108 12162
imp 11581 17151
all 17152
spec 125 6 2990
spec 17153 583 17154
spec 17150 844 17155
mp 1372 17156 2990
spec 102 583 2990
mp 17140 17157 17158
mp 13289 17136 17159
mp 818 17160 2990
intro 17161
intro 17162
gen 17163
gen 17164
mp 17078 2990 17165
mp 16974 17166 2990
intro 17167
mp 17080 17085 17168
intro 17169
mp 17083 17084 17170
intro 17171
mp 17044 17045 17172
intro 17173
mp 6263 2990 17174
+ 1377 1
* 1643 17
s 17177
= 17176 17178
imp 17179 89
all 17180
imp 17181 89
* 1 17178
+ 17183 1376
= 112 17184
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
imp 17182 17189
imp 17190 89
= 633 17178
imp 17192 89
all 17193
imp 17194 89
+ 17183 127
= 112 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
* 5872 112
s 17204
= 902 17205
imp 17206 89
all 17207
imp 17208 89
* 1 17205
+ 17210 435
= 127 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17209 17216
imp 17217 89
= 7 17205
imp 17219 89
all 17220
imp 17221 89
+ 17210 5
= 127 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 17222 17228
imp 17229 89
imp 17230 13011
imp 17218 17231
* 6004 127
s 17233
= 169 17234
imp 17235 89
all 17236
imp 17237 89
* 1 17234
+ 17239 17
= 435 17240
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 17238 17245
imp 17246 89
= 7 17234
imp 17248 89
all 17249
imp 17250 89
+ 17239 5
= 435 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17251 17257
imp 17258 89
imp 17259 104
imp 17247 17260
all 17261
= 169 455
imp 17263 89
all 17264
imp 17265 89
+ 17090 17
= 583 17267
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 17266 17272
imp 17273 89
imp 17098 104
imp 17274 17275
all 17276
all 17277
= 590 533
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 531 17283
imp 17284 89
= 590 688
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
imp 687 17290
imp 17291 89
imp 17292 104
imp 17285 17293
all 17294
all 17295
all 17296
spec 701 17 2990
spec 17297 5 17298
spec 17278 632 17299
spec 17262 112 17300
spec 17232 642 17301
mp 17203 17302 2990
= 902 634
imp 17304 89
all 17305
imp 17306 89
= 2681 844
imp 17308 89
all 17309
imp 17310 89
s 4359
= 7 17312
imp 17313 89
all 17314
imp 17315 89
* 1 17312
+ 17317 5
= 127 17318
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
imp 17316 17323
imp 17324 89
+ 974 1
= 17326 17205
imp 17327 89
all 17328
imp 17329 89
+ 17210 973
= 127 17331
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 17330 17336
imp 17337 89
imp 17325 17338
imp 17311 17339
imp 13289 17075
all 17341
spec 17342 127 2990
spec 17340 1 17343
spec 92 632 2990
mp 17307 17344 17345
mp 16974 17346 2990
mp 17191 17303 17347
mp 16954 17175 17348
intro 17349
mp 16957 16998 17350
intro 17351
mp 16997 2990 17352
intro 17353
gen 17354
mp 16976 16990 17355
intro 17356
dne 17357
intro 17358
mp 1356 2990 2990
intro 17360
intro 17361
mp 1358 2990 17362
intro 17363
dne 17364
mp 1356 17359 17365
intro 17366
mp 851 2990 2990
intro 17368
intro 17369
mp 1358 2990 17370
intro 17371
dne 17372
mp 851 17367 17373
intro 17374
mp 1359 2990 2990
intro 17376
intro 17377
mp 1361 2990 17378
intro 17379
dne 17380
mp 1359 17375 17381
intro 17382
mp 247 2990 2990
intro 17384
intro 17385
mp 1361 2990 17386
intro 17387
dne 17388
mp 247 17383 17389
intro 17390
mp 1362 17391 2990
mp 16960 2990 17392
intro 17393
gen 17394
mp 1364 2990 17395
intro 17396
dne 17397
mp 16953 2990 17398
intro 17399
gen 17400
mp 1367 2990 17401
intro 17402
dne 17403
intro 17404
gen 17405
gen 17406
mp 1413 16952 17407
intro 17408
= 5 51
= 17 51
= 633 17046
imp 17412 89
all 17413
imp 17414 89
+ 17051 127
= 112 17416
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 17415 17421
imp 17422 89
= 7 17046
imp 17424 89
all 17425
imp 17426 89
+ 17051 5
= 112 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17427 17433
imp 17434 89
imp 17435 12157
imp 17423 17436
s 5315
= 169 17438
imp 17439 89
all 17440
imp 17441 89
* 1 17438
+ 17443 17
= 127 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17442 17449
imp 17450 89
= 7 17438
imp 17452 89
all 17453
imp 17454 89
+ 17443 5
= 127 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17455 17461
imp 17462 89
imp 17463 104
imp 17451 17464
all 17465
= 583 533
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 531 17471
imp 17472 89
= 583 688
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 687 17478
imp 17479 89
imp 17480 104
imp 17473 17481
all 17482
all 17483
all 17484
spec 701 5 2990
spec 17485 1 17486
spec 699 0 17487
spec 17466 17 17488
spec 17437 51 17489
mp 1329 17490 2990
mp 247 17491 2990
intro 17492
mp 1329 2990 2990
intro 17494
intro 17495
mp 1331 2990 17496
intro 17497
dne 17498
mp 1329 17493 17499
intro 17500
mp 289 2990 2990
intro 17502
intro 17503
mp 1331 2990 17504
intro 17505
dne 17506
mp 289 17501 17507
intro 17508
mp 1332 2990 2990
intro 17510
intro 17511
mp 1334 2990 17512
intro 17513
dne 17514
mp 1332 17509 17515
intro 17516
mp 1334 2990 17386
intro 17518
dne 17519
mp 247 17517 17520
intro 17521
mp 1335 17522 2990
mp 17411 2990 17523
intro 17524
gen 17525
mp 1337 2990 17526
intro 17527
dne 17528
mp 17410 2990 17529
intro 17530
gen 17531
mp 1340 2990 17532
intro 17533
dne 17534
intro 17535
gen 17536
mp 1344 17409 17537
intro 17538
imp 204 89
spec 630 1 2990
spec 629 5 17541
mp 17540 17542 2990
mp 186 2990 17543
intro 17544
dne 17545
intro 17546
gen 17547
gen 17548
mp 1317 17539 17549
intro 17550
imp 251 1231
= 2 17
imp 17553 89
all 17554
imp 17555 89
= 1233 435
imp 930 1291
imp 17558 89
imp 17559 89
imp 17557 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17556 17574
imp 17575 89
imp 17552 17576
imp 17577 89
* 55 51
= 17579 1
+ 0 5
= 17581 5
+ 0 17
= 17583 17
= 17579 5
= 736 0
imp 17586 89
all 17587
imp 17588 89
imp 17589 1231
= 2 112
imp 17591 89
all 17592
imp 17593 89
= 1233 583
imp 1070 1291
imp 17596 89
imp 17597 89
imp 17595 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17594 17612
imp 17613 89
imp 17590 17614
imp 17615 89
imp 17585 17616
imp 1402 17617
imp 301 17618
imp 1437 17619
imp 17584 17620
= 1233 112
= 633 0
imp 17623 89
all 17624
imp 17625 89
imp 17626 1231
= 2 127
imp 17628 89
all 17629
imp 17630 89
= 1233 590
imp 1796 1291
imp 17633 89
imp 17634 89
imp 17632 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17631 17649
imp 17650 89
imp 17627 17651
imp 17652 89
imp 1284 17653
imp 999 17654
imp 1282 17655
imp 11293 17656
imp 17622 17657
all 17658
+ 0 127
= 17660 127
= 902 0
imp 17662 89
all 17663
imp 17664 89
imp 17665 1231
= 2 435
imp 17667 89
all 17668
imp 17669 89
= 1233 761
imp 1503 1291
imp 17672 89
imp 17673 89
imp 17671 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17670 17688
imp 17689 89
imp 17666 17690
imp 17691 89
imp 1284 17692
imp 6263 17693
imp 1282 17694
imp 1258 17695
imp 17661 17696
all 17697
all 17698
= 2681 0
imp 17700 89
all 17701
imp 17702 89
imp 17703 1231
= 2 583
imp 17705 89
all 17706
imp 17707 89
= 1233 794
imp 2716 1291
imp 17710 89
imp 17711 89
imp 17709 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 17708 17726
imp 17727 89
imp 17704 17728
imp 17729 89
imp 1284 17730
imp 999 17731
imp 1282 17732
imp 930 17733
imp 17557 17734
all 17735
all 17736
all 17737
= 1097 0
imp 17739 89
all 17740
imp 17741 89
imp 17742 1102
= 2 590
imp 17744 89
all 17745
imp 17746 89
= 1233 894
imp 1282 1190
imp 17749 89
imp 17750 89
imp 1147 17751
imp 17752 89
imp 17753 89
imp 17748 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17747 17768
imp 17769 89
imp 17743 17770
imp 17771 89
imp 1096 17772
imp 999 17773
imp 1282 17774
imp 1070 17775
imp 17595 17776
all 17777
all 17778
all 17779
all 17780
spec 12958 0 12959
spec 17781 51 17782
spec 17738 5 17783
spec 17699 1 17784
spec 17659 51 17785
spec 17621 1 17786
spec 3 5 2990
mp 17582 17787 17788
mp 843 17789 2990
mp 301 17790 2990
mp 843 17791 2990
* 233 51
= 17793 1
= 17793 52
refl 17579
law 17796
subst 17795 55 1 15696 17797
subst 17794 52 1 5148 17798
mp 17580 17792 17799
mp 17578 2990 17800
intro 17801
gen 17802
mp 887 11211 17803
intro 17804
dne 17805
gen 17806
mp 1313 17551 17807
intro 17808
spec 181 583 2990
= 3003 5
imp 17811 89
all 17812
imp 17813 89
= 2997 5
imp 17815 89
all 17816
imp 17817 89
imp 17814 17818
imp 3001 17819
imp 108 7240
imp 6343 17821
all 17822
spec 125 844 2990
spec 17823 435 17824
spec 17820 583 17825
mp 1101 17826 2990
mp 1108 17827 16320
mp 12878 17810 17828
intro 17829
dne 17830
intro 17831
mp 1103 2990 17832
+ 761 583
= 17834 794
imp 5700 6938
imp 17836 89
imp 17837 89
imp 2740 17838
imp 17839 89
imp 17840 89
imp 2716 17841
imp 17842 89
imp 17843 89
imp 17835 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
spec 1208 112 2990
+ 590 435
= 17857 761
= 1097 1478
imp 17859 89
all 17860
imp 17861 89
+ 1483 590
= 17 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17862 17868
imp 17869 89
imp 17870 89
imp 1475 17871
imp 17872 89
imp 17873 89
imp 247 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 14223 89
imp 8705 17883
imp 17884 89
imp 17885 89
imp 1538 17886
imp 17887 89
imp 17888 89
imp 17882 17889
imp 17890 89
imp 17891 89
imp 17858 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
spec 17853 17 2990
imp 14215 89
imp 6263 17902
imp 17903 89
imp 17904 89
imp 1070 17905
imp 17906 89
imp 17907 89
imp 6464 17908
imp 17909 89
imp 17910 89
imp 6758 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
spec 17898 5 2990
spec 17914 1 2990
mp 1034 2990 2990
mp 1070 2990 2990
mp 1096 16624 2990
intro 17921
mp 1617 11180 17922
intro 17923
mp 1734 17920 17924
intro 17925
mp 1737 17919 17926
intro 17927
mp 1740 17918 17928
intro 17929
mp 17916 17917 17930
intro 17931
mp 17900 17901 17932
intro 17933
mp 17855 17856 17934
intro 17935
intro 17936
mp 1211 17833 17937
intro 17938
intro 17939
intro 17940
intro 17941
intro 17942
intro 17943
gen 17944
gen 17945
gen 17946
gen 17947
gen 17948
gen 17949
gen 17950
mp 1226 17809 17951
intro 17952
intro 11497
mp 891 2990 17954
spec 181 5 2990
imp 108 17148
imp 1731 17957
spec 17153 1 17154
spec 17958 5 17959
mp 186 17960 2990
mp 204 17961 2990
mp 12726 17956 17962
intro 17963
dne 17964
intro 17965
mp 1026 17955 17966
intro 17967
intro 17968
gen 17969
gen 17970
mp 1032 17953 17971
intro 17972
imp 1368 89
all 17974
imp 17975 89
imp 888 17976
all 17977
imp 1341 89
all 17979
imp 17980 89
ind 888
spec 17979 51 2990
mp 301 17983 2990
intro 17984
mp 17981 17982 17985
imp 13319 89
all 17987
imp 17988 89
spec 17987 58 2990
s 8073
+ 17991 1
= 17992 13294
imp 17993 89
all 17994
imp 17995 89
+ 13299 8073
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 13292 18005
imp 18006 89
imp 18007 89
imp 247 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 1402 18016
spec 884 5 2990
spec 18017 1 18018
mp 843 18019 2990
mp 882 17990 18020
intro 18021
mp 17989 2990 18022
intro 18023
gen 18024
mp 887 2990 18025
intro 18026
dne 18027
intro 18028
gen 18029
mp 17978 17986 18030
mp 889 17973 18031
intro 18032
* 634 127
s 18034
+ 18035 1
= 18036 13294
imp 18037 89
all 18038
imp 18039 89
+ 13299 18034
= 17 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 18040 18046
imp 18047 89
imp 18048 89
imp 13292 18049
imp 18050 89
imp 18051 89
imp 247 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
* 844 435
s 18061
+ 18062 1
= 18063 16776
imp 18064 89
all 18065
imp 18066 89
+ 16781 18061
= 17 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18067 18073
imp 18074 89
imp 18075 89
imp 16774 18076
imp 18077 89
imp 18078 89
imp 247 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
= 7 452
imp 18088 89
all 18089
imp 18090 89
* 1 452
+ 18092 5
= 583 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 18091 18098
imp 18099 89
imp 18100 266
imp 16771 18101
all 18102
all 18103
imp 18104 89
imp 18075 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 599 266
imp 16846 18113
all 18114
all 18115
imp 18116 89
imp 16864 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
* 369 17
= 794 763
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 760 18131
imp 18132 89
imp 18133 266
imp 754 18134
all 18135
all 18136
imp 18137 89
imp 750 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
all 18146
all 18147
spec 786 5 2990
spec 18148 1 18149
spec 784 369 18150
spec 18125 18126 18151
* 938 583
s 18153
+ 18154 1
= 18155 16851
imp 18156 89
all 18157
imp 18158 89
+ 16856 18153
= 17 18160
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 18159 18165
imp 18166 89
imp 18167 89
imp 16849 18168
imp 18169 89
imp 18170 89
imp 247 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
* 903 590
s 18180
+ 18181 1
= 18182 12059
imp 18183 89
all 18184
imp 18185 89
+ 12064 18180
= 17 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18186 18192
imp 18193 89
imp 18194 89
imp 12057 18195
imp 18196 89
imp 18197 89
imp 247 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
= 112 240
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 238 18211
imp 18212 89
= 435 278
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 276 18218
imp 18219 89
imp 16983 18220
imp 16846 18221
all 18222
all 18223
= 112 18160
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 18159 18229
imp 18230 89
imp 18231 89
imp 18224 18232
imp 18233 89
imp 18234 89
imp 18213 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
spec 18204 5 2990
spec 18238 1 2990
= 232 17438
imp 18243 89
all 18244
imp 18245 89
+ 17443 51
= 127 18247
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
imp 18246 18252
imp 18253 89
= 302 844
imp 18255 89
all 18256
imp 18257 89
= 302 938
imp 18259 89
all 18260
imp 18261 89
* 51 127
s 18263
= 7 18264
imp 18265 89
all 18266
imp 18267 89
* 1 18264
+ 18269 5
= 435 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18268 18275
imp 18276 89
imp 18277 17435
imp 18262 18278
spec 18103 0 2990
spec 18279 51 18280
spec 306 435 2990
mp 18258 18281 18282
mp 18254 18283 2990
mp 247 2990 18284
= 5 590
imp 18286 89
* 270 435
s 18288
= 269 18289
imp 18290 89
all 18291
imp 18292 89
* 1 18289
+ 18294 267
= 583 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 18293 18300
imp 18301 89
= 12040 903
imp 18303 89
all 18304
imp 18305 89
= 11342 1043
imp 18307 89
all 18308
imp 18309 89
* 11341 583
s 18311
= 7 18312
imp 18313 89
all 18314
imp 18315 89
* 1 18312
+ 18317 5
= 590 18318
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
imp 18316 18323
imp 18324 89
* 11341 127
s 18326
= 7 18327
imp 18328 89
all 18329
imp 18330 89
* 1 18327
+ 18332 5
= 435 18333
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 18331 18338
imp 18339 89
imp 18325 18340
imp 18310 18341
imp 770 18100
imp 12054 18343
all 18344
spec 18345 6 2990
spec 18342 58 18346
= 11342 6
imp 18348 89
all 18349
imp 18350 89
imp 17148 18351
spec 175 6 2990
spec 18352 590 18353
mp 969 18354 2990
mp 18306 18347 18355
= 736 794
imp 18357 89
all 18358
imp 18359 89
* 369 583
s 18361
= 7 18362
imp 18363 89
all 18364
imp 18365 89
* 1 18362
+ 18367 5
= 590 18368
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 18366 18373
imp 18374 89
= 17099 18312
imp 18376 89
all 18377
imp 18378 89
+ 18317 2178
= 590 18380
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 18379 18385
imp 18386 89
imp 18375 18387
imp 18360 18388
* 270 590
s 18390
= 269 18391
imp 18392 89
all 18393
imp 18394 89
* 1 18391
+ 18396 267
= 761 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 18395 18402
imp 18403 89
imp 770 18404
imp 898 18405
all 18406
spec 18407 5 2990
spec 18389 1 18408
mp 969 18409 2990
all 18345
imp 1917 804
all 18412
all 18413
= 736 1043
imp 18415 89
all 18416
imp 18417 89
imp 695 18375
imp 18418 18419
imp 18414 18420
* 168 794
s 18422
= 7 18423
imp 18424 89
all 18425
imp 18426 89
* 1 18423
+ 18428 5
= 894 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 18427 18434
imp 18435 89
imp 18436 770
imp 1583 18437
all 18438
all 18439
imp 18100 770
imp 12054 18441
imp 18440 18442
all 18443
* 168 894
s 18445
= 7 18446
imp 18447 89
all 18448
imp 18449 89
* 1 18446
+ 18451 5
= 1035 18452
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
imp 18450 18457
imp 18458 89
imp 18459 803
imp 582 18460
all 18461
all 18462
imp 599 803
imp 811 18464
imp 18463 18465
all 18466
all 18467
* 168 1035
s 18469
= 7 18470
imp 18471 89
all 18472
imp 18473 89
* 1 18470
+ 18475 5
= 1156 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18474 18481
imp 18482 89
= 894 592
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
imp 589 18488
imp 18489 89
imp 18483 18490
imp 582 18491
all 18492
all 18493
= 761 714
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 712 18499
imp 18500 89
imp 18501 18436
imp 811 18502
imp 18494 18503
all 18504
all 18505
all 18506
* 168 1156
s 18508
= 7 18509
imp 18510 89
all 18511
imp 18512 89
* 1 18509
+ 18514 5
= 1119 18515
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
imp 18513 18520
imp 18521 89
imp 18522 599
imp 582 18523
all 18524
all 18525
imp 818 18459
imp 811 18527
imp 18526 18528
all 18529
all 18530
all 18531
all 18532
= 1148 796
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 793 18538
imp 18539 89
imp 18540 599
imp 582 18541
all 18542
all 18543
= 1156 592
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
imp 589 18549
imp 18550 89
imp 818 18551
imp 811 18552
imp 18544 18553
all 18554
all 18555
all 18556
all 18557
all 18558
spec 827 435 2990
spec 18559 127 18560
spec 18533 112 18561
spec 18507 17 18562
spec 18468 938 18563
spec 18444 5 18564
spec 18421 1 18565
mp 18411 18566 2990
mp 16771 18567 2990
mp 266 18568 2990
mp 18100 18410 18569
mp 18302 18356 18570
intro 18571
imp 11074 89
imp 18573 17148
imp 121 18574
spec 210 5 2990
spec 18575 590 18576
= 736 6
imp 18578 89
all 18579
imp 18580 89
imp 18581 121
spec 338 5 2990
spec 18582 590 18583
mp 16771 18584 2990
mp 6278 18577 18585
mp 18287 18586 2990
mp 969 18572 18587
mp 285 2990 18588
intro 18589
* 6 17
s 18591
+ 18592 1
s 6
* 18594 127
s 18595
= 18593 18596
imp 18597 89
all 18598
imp 18599 89
* 1 18596
+ 18601 18591
= 435 18602
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
imp 18600 18607
imp 18608 89
subst 8601 5 590 2990 8632
+ 1045 1
* 1921 127
s 18612
= 18611 18613
imp 18614 89
all 18615
imp 18616 89
* 1 18613
+ 18618 1044
= 435 18619
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 18617 18624
imp 18625 89
= 7 13480
imp 18627 89
all 18628
imp 18629 89
* 1 13480
+ 18631 5
= 127 18632
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 18630 18637
imp 18638 89
= 1097 13480
imp 18640 89
all 18641
imp 18642 89
+ 18631 590
= 127 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18643 18649
imp 18650 89
= 2997 13506
imp 18652 89
all 18653
imp 18654 89
* 1 13506
+ 18656 761
= 435 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 18655 18662
imp 18663 89
= 7 13506
imp 18665 89
all 18666
imp 18667 89
+ 18656 5
= 435 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18668 18674
imp 18675 89
imp 18676 16403
imp 18664 18677
= 169 9210
imp 18679 89
all 18680
imp 18681 89
* 1 9210
+ 18683 17
= 583 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 18682 18689
imp 18690 89
= 7 9210
imp 18692 89
all 18693
imp 18694 89
+ 18683 5
= 583 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18695 18701
imp 18702 89
imp 18703 104
imp 18691 18704
all 18705
= 169 18362
imp 18707 89
all 18708
imp 18709 89
+ 18367 17
= 590 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18710 18716
imp 18717 89
imp 18375 104
imp 18718 18719
all 18720
all 18721
= 761 533
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 531 18727
imp 18728 89
= 761 688
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 687 18734
imp 18735 89
imp 18736 104
imp 18729 18737
all 18738
all 18739
all 18740
spec 701 112 2990
spec 18741 17 18742
spec 18722 590 18743
spec 18706 583 18744
spec 18678 1 18745
= 1097 5351
imp 18747 89
all 18748
imp 18749 89
* 1 5351
+ 18751 590
= 583 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18750 18757
imp 18758 89
= 2997 903
imp 18760 89
all 18761
imp 18762 89
= 3199 1043
imp 18764 89
all 18765
imp 18766 89
= 7 5400
imp 18768 89
all 18769
imp 18770 89
* 1 5400
+ 18772 5
= 590 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 18771 18778
imp 18779 89
imp 18780 18676
imp 18767 18781
spec 18345 590 2990
spec 18782 583 18783
spec 92 938 2990
mp 18763 18784 18785
mp 18759 18786 2990
mp 18651 18746 18787
= 169 496
imp 18789 89
all 18790
imp 18791 89
* 1 496
+ 18793 17
= 435 18794
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 18792 18799
imp 18800 89
subst 18801 5 590 2990 2990
mp 18639 18788 18802
subst 18626 583 1 18803 2990
subst 18609 590 5 18610 18804
mp 285 2990 18805
intro 18806
mp 18287 18590 18807
intro 18808
dne 18809
intro 18810
intro 18811
gen 18812
gen 18813
mp 16774 2990 18814
mp 18075 18815 2990
intro 18816
mp 18078 18285 18817
intro 18818
mp 18081 18242 18819
intro 18820
mp 18240 18241 18821
intro 18822
intro 18823
mp 18104 2990 2990
intro 18825
intro 18826
mp 18106 2990 18827
intro 18828
dne 18829
mp 18104 18824 18830
intro 18831
mp 18075 2990 2990
intro 18833
intro 18834
mp 18106 2990 18835
intro 18836
dne 18837
mp 18075 18832 18838
intro 18839
mp 18107 18840 2990
mp 18206 2990 18841
intro 18842
gen 18843
mp 18109 2990 18844
intro 18845
dne 18846
mp 18179 2990 18847
intro 18848
gen 18849
mp 18112 18152 18850
intro 18851
dne 18852
intro 18853
mp 750 2990 2990
intro 18855
intro 18856
mp 833 2990 18857
intro 18858
dne 18859
mp 750 18854 18860
intro 18861
mp 831 2990 2990
intro 18863
intro 18864
mp 833 2990 18865
intro 18866
dne 18867
mp 831 18862 18868
intro 18869
mp 834 2990 2990
intro 18871
intro 18872
mp 836 2990 18873
intro 18874
dne 18875
mp 834 18870 18876
intro 18877
mp 836 2990 17386
intro 18879
dne 18880
mp 247 18878 18881
intro 18882
mp 837 18883 2990
mp 18087 2990 18884
intro 18885
gen 18886
mp 839 2990 18887
intro 18888
dne 18889
mp 18060 2990 18890
intro 18891
gen 18892
mp 842 2990 18893
intro 18894
dne 18895
intro 18896
gen 18897
gen 18898
mp 885 18033 18899
intro 18900
* 369 590
s 18902
= 7 18903
imp 18904 89
all 18905
imp 18906 89
* 1 18903
+ 18908 5
= 761 18909
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 18907 18914
imp 18915 89
imp 18916 89
all 18917
imp 803 89
all 18919
imp 18920 89
= 894 259
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 257 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
all 18931
spec 406 583 2990
spec 18932 435 18933
spec 18921 5 18934
= 169 18903
imp 18936 89
all 18937
imp 18938 89
+ 18908 17
= 761 18940
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
imp 18939 18945
imp 18946 89
* 632 761
s 18948
= 7 18949
imp 18950 89
all 18951
imp 18952 89
* 1 18949
+ 18954 5
= 794 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 18953 18960
imp 18961 89
* 632 583
s 18963
= 169 18964
imp 18965 89
all 18966
imp 18967 89
* 1 18964
+ 18969 17
= 590 18970
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
imp 18968 18975
imp 18976 89
= 7 18964
imp 18978 89
all 18979
imp 18980 89
+ 18969 5
= 590 18982
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 18981 18987
imp 18988 89
imp 18989 104
imp 18977 18990
* 634 590
s 18992
= 169 18993
imp 18994 89
all 18995
imp 18996 89
* 1 18993
+ 18998 17
= 761 18999
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
imp 18997 19004
imp 19005 89
= 7 18993
imp 19007 89
all 19008
imp 19009 89
+ 18998 5
= 761 19011
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
imp 19010 19016
imp 19017 89
imp 19018 104
imp 19006 19019
all 19020
* 369 761
s 19022
= 169 19023
imp 19024 89
all 19025
imp 19026 89
* 1 19023
+ 19028 17
= 794 19029
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
imp 19027 19034
imp 19035 89
= 7 19023
imp 19037 89
all 19038
imp 19039 89
+ 19028 5
= 794 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 19040 19046
imp 19047 89
imp 19048 104
imp 19036 19049
all 19050
all 19051
= 894 533
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 531 19057
imp 19058 89
= 894 688
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 687 19064
imp 19065 89
imp 19066 104
imp 19059 19067
all 19068
all 19069
all 19070
spec 701 435 2990
spec 19071 127 19072
spec 19052 17 19073
spec 19021 1 19074
spec 18991 5 19075
imp 18962 18989
imp 1577 19077
imp 754 18437
all 19079
spec 19080 17 2990
spec 19078 1 19081
mp 1911 19082 2990
mp 18916 19083 2990
mp 17098 19076 19084
mp 17274 19085 2990
subst 18962 1 5 19086 2990
mp 18947 2990 19087
intro 19088
gen 19089
mp 18918 18935 19090
intro 19091
dne 19092
intro 19093
intro 19094
intro 19095
gen 19096
gen 19097
gen 19098
gen 19099
gen 19100
gen 19101
gen 19102
mp 828 18901 19103
intro 19104
imp 434 354
imp 315 19106
all 19107
+ 435 17
+ 19109 1
= 19110 5
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19108 19115
imp 19116 89
imp 19117 89
imp 315 19118
imp 19119 89
imp 19120 89
all 19121
+ 1771 1
= 19123 5
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 357 19128
imp 19129 89
imp 19130 89
imp 315 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
spec 367 113 2990
spec 19136 5 19137
imp 803 266
imp 1372 19139
all 19140
all 19141
imp 19142 89
imp 1425 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 770 721
imp 754 19152
all 19153
all 19154
imp 19155 89
all 19156
imp 8676 354
imp 315 19158
all 19159
= 1104 5
imp 19161 89
all 19162
imp 19163 89
imp 803 721
imp 1372 19165
all 19166
all 19167
imp 19168 89
all 19169
imp 19170 89
imp 19164 19171
imp 19160 19172
imp 315 19173
imp 18436 721
imp 582 19175
all 19176
all 19177
imp 19178 89
all 19179
imp 19180 89
imp 17814 19181
imp 357 19182
imp 315 19183
all 19184
= 1035 592
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
imp 589 19190
imp 19191 89
imp 19192 721
imp 582 19193
all 19194
all 19195
imp 19196 89
all 19197
imp 19198 89
imp 17144 19199
imp 357 19200
imp 315 19201
all 19202
all 19203
spec 734 127 2990
spec 19204 112 19205
spec 19185 17 19206
spec 19174 1 19207
mp 315 19208 2990
mp 19108 19209 2990
= 2245 19109
imp 19211 89
all 19212
imp 19213 89
= 1104 1771
imp 19215 89
all 19216
imp 19217 89
imp 19127 19164
imp 19218 19219
= 3003 17
imp 19221 89
all 19222
imp 19223 89
imp 108 17814
imp 19224 19225
all 19226
spec 125 127 2990
spec 19227 5299 19228
spec 19220 1 19229
= 5299 5299
spec 19212 5 2990
refl 5299
law 19233
mp 19231 19232 19234
intro 19235
mp 19214 19230 19236
mp 19114 19237 2990
mp 8613 19210 19238
imp 18436 266
imp 969 19240
all 19241
all 19242
imp 19243 89
imp 11281 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
= 633 17991
imp 19253 89
all 19254
imp 19255 89
* 1 17991
+ 19257 127
= 5 19258
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 19256 19263
imp 19264 89
= 127 18093
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 18091 19270
imp 19271 89
= 112 18093
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 18091 19277
imp 19278 89
imp 19272 19279
imp 1372 19280
all 19281
all 19282
imp 19283 89
imp 19265 19284
imp 19285 89
imp 19286 89
all 19287
imp 8676 487
imp 315 19289
all 19290
imp 7901 568
imp 315 19292
all 19293
s 8710
= 169 19295
imp 19296 89
all 19297
imp 19298 89
* 1 19295
+ 19300 17
= 5 19301
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
imp 19299 19306
imp 19307 89
= 435 592
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 589 19313
imp 19314 89
imp 19315 606
imp 969 19316
all 19317
all 19318
imp 19319 89
imp 19308 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 350 19325
imp 19294 19326
imp 564 19327
imp 350 439
imp 315 19329
all 19330
= 5 17267
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
imp 17266 19336
imp 19337 89
= 583 763
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 760 19343
imp 19344 89
= 112 763
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 760 19350
imp 19351 89
imp 19345 19352
imp 582 19353
all 19354
all 19355
imp 19356 89
imp 19338 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 434 19362
imp 19331 19363
imp 430 19364
all 19365
spec 622 1 2990
spec 621 5 19367
spec 19366 112 19368
spec 19328 17 19369
mp 311 19370 2990
mp 19291 19371 2990
= 19123 17
imp 19373 89
all 19374
imp 19375 89
= 113 1771
imp 19377 89
all 19378
imp 19379 89
= 128 8330
imp 19381 89
all 19382
imp 19383 89
+ 8330 1
= 19385 5
imp 19386 89
all 19387
imp 19388 89
imp 19389 706
imp 19384 19390
= 2245 17
imp 19392 89
all 19393
imp 19394 89
imp 108 8613
imp 19395 19396
all 19397
spec 125 17 2990
spec 19398 19109 19399
spec 19391 5 19400
+ 17 435
= 19402 19109
spec 19378 435 2990
spec 5787 435 5788
mp 19403 19404 19405
intro 19406
mp 19380 19401 19407
mp 19376 19408 2990
mp 117 19372 19409
= 2681 940
imp 19411 89
all 19412
imp 19413 89
+ 945 583
= 17 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19414 19420
imp 19421 89
imp 18459 266
imp 934 19423
all 19424
all 19425
imp 19426 89
imp 19422 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
spec 19433 1 2990
imp 803 19279
imp 1372 19437
all 19438
all 19439
imp 19440 89
imp 19265 19441
imp 19442 89
spec 19247 17 2990
mp 19265 2990 2990
= 435 18368
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
imp 18366 19450
imp 19451 89
= 127 18368
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
imp 18366 19457
imp 19458 89
imp 19452 19459
imp 8430 19460
= 435 763
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 760 19466
imp 19467 89
imp 19345 19468
imp 934 19469
all 19470
spec 19471 5 2990
spec 19461 1 19472
mp 1372 19473 2990
* 369 794
s 19475
= 7 19476
imp 19477 89
all 19478
imp 19479 89
* 1 19476
+ 19481 5
= 894 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19480 19487
imp 19488 89
imp 19489 19452
imp 8430 19490
imp 18459 19345
imp 934 19492
all 19493
spec 19494 5 2990
spec 19491 1 19495
mp 1372 19496 2990
mp 803 19497 2990
mp 19272 19474 19498
intro 19499
intro 19500
gen 19501
gen 19502
mp 19440 19445 19503
intro 19504
mp 19443 19444 19505
intro 19506
mp 19249 19436 19507
intro 19508
intro 19509
mp 19283 2990 2990
intro 19511
intro 19512
mp 19285 2990 19513
intro 19514
dne 19515
mp 19283 19510 19516
intro 19517
intro 19445
intro 19519
mp 19285 2990 19520
intro 19521
dne 19522
mp 19265 19518 19523
intro 19524
mp 19286 19525 2990
mp 19435 2990 19526
intro 19527
gen 19528
mp 19288 19410 19529
intro 19530
dne 19531
mp 19252 2990 19532
intro 19533
gen 19534
mp 19157 19239 19535
intro 19536
dne 19537
intro 19538
mp 19114 2990 2990
intro 19540
intro 19541
mp 19116 2990 19542
intro 19543
dne 19544
mp 19114 19539 19545
intro 19546
mp 19108 2990 2990
intro 19548
intro 19549
mp 19116 2990 19550
intro 19551
dne 19552
mp 19108 19547 19553
intro 19554
mp 19117 2990 2990
intro 19556
intro 19557
mp 19119 2990 19558
intro 19559
dne 19560
mp 19117 19555 19561
intro 19562
mp 315 2990 2990
intro 19564
intro 19565
mp 19119 2990 19566
intro 19567
dne 19568
mp 315 19563 19569
intro 19570
mp 19120 19571 2990
mp 19151 2990 19572
intro 19573
gen 19574
mp 19122 19138 19575
intro 19576
dne 19577
gen 19578
gen 19579
gen 19580
gen 19581
mp 787 19105 19582
intro 19583
= 169 127
imp 19585 89
all 19586
imp 19587 89
imp 770 19279
imp 19588 19589
all 19590
all 19591
imp 19592 89
all 19593
imp 19594 89
imp 350 19595
all 19596
spec 19596 5 2990
spec 92 5 2990
mp 12731 19598 19599
intro 19600
= 169 632
imp 19602 89
all 19603
imp 19604 89
imp 19605 19589
all 19606
all 19607
imp 19608 89
all 19609
imp 19610 89
imp 494 19611
imp 19596 19612
all 19613
imp 251 722
all 19615
all 19616
imp 19617 89
all 19618
imp 19619 89
imp 17556 19620
ind 19596
= 0 259
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
imp 257 19627
imp 19628 89
imp 18100 19629
imp 251 19630
all 19631
all 19632
spec 19618 0 2990
imp 97 17148
imp 17589 19635
spec 17153 0 17154
spec 19636 5 19637
mp 251 19638 2990
spec 97 5 2990
mp 17556 19639 19640
mp 12726 17956 19641
intro 19642
dne 19643
intro 19644
intro 19645
gen 19646
gen 19647
mp 19633 19634 19648
intro 19649
intro 19650
mp 19621 19622 19651
mp 350 2990 2990
= 169 634
imp 19654 89
all 19655
imp 19656 89
imp 803 606
imp 19657 19658
all 19659
all 19660
imp 19661 89
all 19662
imp 19663 89
imp 18375 89
all 19665
imp 770 89
all 19667
imp 19668 89
= 794 259
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 257 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
all 19679
spec 406 435 2990
spec 19680 127 19681
spec 19669 5 19682
imp 18436 19352
imp 848 19684
all 19685
all 19686
imp 19687 89
all 19688
imp 19689 89
* 632 435
s 19691
= 169 19692
imp 19693 89
all 19694
imp 19695 89
* 1 19692
+ 19697 17
= 5 19698
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 19696 19703
imp 19704 89
imp 19468 19352
imp 754 19706
all 19707
all 19708
imp 19709 89
imp 19705 19710
imp 19711 89
imp 19712 89
all 19713
= 302 435
imp 19715 89
all 19716
imp 19717 89
= 59 583
imp 19719 89
all 19720
imp 19721 89
imp 8676 19722
imp 315 19723
all 19724
* 634 583
s 19726
= 169 19727
imp 19728 89
all 19729
imp 19730 89
* 1 19727
+ 19732 17
= 5 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19731 19738
imp 19739 89
= 583 796
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 793 19745
imp 19746 89
= 112 796
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 793 19752
imp 19753 89
imp 19747 19754
imp 1372 19755
all 19756
all 19757
imp 19758 89
imp 19740 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 8676 19764
imp 19725 19765
imp 19718 19766
= 302 583
imp 19768 89
all 19769
imp 19770 89
= 59 590
imp 19772 89
all 19773
imp 19774 89
imp 350 19775
imp 315 19776
all 19777
= 5 18940
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 18939 19783
imp 19784 89
= 590 18429
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
imp 18427 19790
imp 19791 89
= 112 18429
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 18427 19797
imp 19798 89
imp 19792 19799
imp 582 19800
all 19801
all 19802
imp 19803 89
imp 19785 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 7901 19809
imp 19778 19810
imp 19771 19811
all 19812
= 761 592
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 589 19818
imp 19819 89
imp 19820 606
imp 582 19821
all 19822
all 19823
imp 19824 89
imp 578 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 350 19830
imp 571 19831
imp 564 19832
all 19833
all 19834
spec 622 5 2990
spec 19835 112 19836
spec 19813 17 19837
spec 19767 1 19838
mp 430 19839 2990
= 8 590
imp 19841 89
all 19842
imp 19843 89
imp 19844 19722
imp 315 19845
spec 19846 1 2990
mp 315 19847 2990
imp 8613 108
imp 11225 19849
spec 125 1 2990
spec 124 112 19851
spec 19850 435 19852
mp 434 19853 2990
mp 11817 19854 2990
mp 7901 19848 19855
intro 19856
intro 19857
gen 19858
mp 442 19840 19859
= 3003 127
imp 19861 89
all 19862
imp 19863 89
imp 17144 108
imp 6278 19865
spec 124 583 19851
spec 19866 112 19867
* 632 590
s 19869
= 7 19870
imp 19871 89
all 19872
imp 19873 89
* 1 19870
+ 19875 5
= 761 19876
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 19874 19881
imp 19882 89
= 8 761
imp 19884 89
all 19885
imp 19886 89
imp 19883 19887
imp 803 7245
all 19889
= 8 894
imp 19891 89
all 19892
imp 19893 89
imp 18928 19894
all 19895
all 19896
spec 627 583 2990
spec 19897 435 19898
spec 19890 17 19899
spec 19888 1 19900
mp 18375 19901 2990
mp 19844 19868 19902
mp 19864 19903 2990
mp 434 19860 19904
imp 18459 19754
imp 13289 19906
all 19907
all 19908
imp 19909 89
all 19910
imp 19911 89
spec 19910 1 2990
= 5 435
imp 19914 89
= 736 590
imp 19916 89
all 19917
imp 19918 89
= 583 19041
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 19040 19924
imp 19925 89
= 127 19041
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
imp 19040 19931
imp 19932 89
imp 19926 19933
imp 19919 19934
= 435 18429
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
imp 18427 19940
imp 19941 89
imp 19792 19942
imp 969 19943
all 19944
spec 19945 5 2990
spec 19935 1 19946
mp 754 19947 2990
* 369 894
s 19949
= 7 19950
imp 19951 89
all 19952
imp 19953 89
* 1 19950
+ 19955 5
= 1035 19956
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 19954 19961
imp 19962 89
imp 19963 19926
imp 19919 19964
imp 18483 19792
imp 969 19966
all 19967
spec 19968 5 2990
spec 19965 1 19969
mp 754 19970 2990
mp 18436 19971 2990
mp 19468 19948 19972
intro 19973
spec 18575 435 18576
spec 18582 435 18583
mp 848 19976 2990
mp 10927 19975 19977
mp 19915 19978 2990
mp 754 19974 19979
mp 19352 2990 19980
intro 19981
* 6 761
s 19983
= 169 19984
imp 19985 89
all 19986
imp 19987 89
* 1 19984
+ 19989 17
= 127 19990
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 19988 19995
imp 19996 89
subst 8601 5 435 2990 8632
* 844 794
s 19999
= 7 20000
imp 20001 89
all 20002
imp 20003 89
* 1 20000
+ 20005 5
= 894 20006
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
imp 20004 20011
imp 20012 89
* 938 761
s 20014
= 7 20015
imp 20016 89
all 20017
imp 20018 89
* 1 20015
+ 20020 5
= 127 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20019 20026
imp 20027 89
= 633 20000
imp 20029 89
all 20030
imp 20031 89
+ 20005 127
= 894 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 20032 20038
imp 20039 89
* 938 894
s 20041
= 902 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 435
= 1035 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
= 7 20042
imp 20056 89
all 20057
imp 20058 89
+ 20047 5
= 1035 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 13011
imp 20055 20068
* 903 1035
s 20070
= 169 20071
imp 20072 89
all 20073
imp 20074 89
* 1 20071
+ 20076 17
= 1156 20077
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 20075 20082
imp 20083 89
= 7 20071
imp 20085 89
all 20086
imp 20087 89
+ 20076 5
= 1156 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 20088 20094
imp 20095 89
imp 20096 104
imp 20084 20097
all 20098
* 369 1156
s 20100
= 169 20101
imp 20102 89
all 20103
imp 20104 89
* 1 20101
+ 20106 17
= 1119 20107
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 20105 20112
imp 20113 89
= 7 20101
imp 20115 89
all 20116
imp 20117 89
+ 20106 5
= 1119 20119
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
imp 20118 20124
imp 20125 89
imp 20126 104
imp 20114 20127
all 20128
all 20129
= 1148 533
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
imp 531 20135
imp 20136 89
= 1148 688
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 687 20142
imp 20143 89
imp 20144 104
imp 20137 20145
all 20146
all 20147
all 20148
spec 701 794 2990
spec 20149 761 20150
spec 20130 435 20151
spec 20099 112 20152
spec 20069 1 20153
mp 20040 20154 2990
mp 20013 20155 2990
subst 20028 112 1 20156 2990
intro 20157
* 6 894
s 20159
= 169 20160
imp 20161 89
all 20162
imp 20163 89
* 1 20160
+ 20165 17
= 1035 20166
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 20164 20171
imp 20172 89
subst 16443 435 5 19998 16503
subst 20173 5 435 20174 2990
mp 20013 20158 20175
subst 19997 435 5 19998 20176
mp 19352 2990 20177
intro 20178
mp 19915 19982 20179
intro 20180
dne 20181
intro 20182
intro 20183
gen 20184
gen 20185
mp 19687 19913 20186
intro 20187
intro 20188
mp 19709 2990 2990
intro 20190
intro 20191
mp 19711 2990 20192
intro 20193
dne 20194
mp 19709 20189 20195
intro 20196
mp 19705 2990 2990
intro 20198
intro 20199
mp 19711 2990 20200
intro 20201
dne 20202
mp 19705 20197 20203
intro 20204
mp 19712 20205 2990
mp 19912 2990 20206
intro 20207
gen 20208
mp 19714 19905 20209
intro 20210
dne 20211
mp 19690 2990 20212
intro 20213
gen 20214
mp 19666 19683 20215
intro 20216
dne 20217
mp 19664 2990 20218
intro 20219
gen 20220
mp 19594 19653 20221
intro 20222
dne 20223
intro 20224
= 25 168
imp 20226 89
all 20227
imp 20228 89
imp 186 108
imp 20229 20230
spec 124 193 19851
spec 20231 17 20232
spec 102 1 2990
mp 102 20233 20234
mp 494 20235 2990
mp 350 20225 20236
intro 20237
intro 20238
gen 20239
mp 19614 19652 20240
mp 19597 19601 20241
intro 20242
intro 20243
intro 20244
gen 20245
gen 20246
gen 20247
gen 20248
mp 735 19584 20249
intro 20250
+ 541 5
= 20252 435
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
imp 687 20257
imp 20258 89
+ 541 17
= 20260 435
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 531 20265
imp 20266 89
= 736 19692
imp 20268 89
all 20269
imp 20270 89
* 19692 1
+ 20272 112
= 20273 583
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 20271 20278
imp 20279 89
= 7 19692
imp 20281 89
all 20282
imp 20283 89
+ 20272 5
= 20285 583
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
imp 20284 20290
imp 20291 89
imp 20292 11074
imp 20280 20293
* 19727 1
+ 20295 17
= 20296 590
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 19731 20301
imp 20302 89
= 7 19727
imp 20304 89
all 20305
imp 20306 89
+ 20295 5
= 20308 590
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
imp 20307 20313
imp 20314 89
imp 20315 104
imp 20303 20316
all 20317
= 658 761
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 657 20323
imp 20324 89
= 375 761
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 373 20330
imp 20331 89
imp 20332 104
imp 20325 20333
all 20334
all 20335
spec 677 127 2990
spec 20336 252 20337
spec 20318 5 20338
spec 20294 1 20339
+ 19697 5
= 583 20341
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 20284 20346
imp 20347 89
imp 20348 20292
* 585 1
+ 20350 5
= 20351 590
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 589 20356
imp 20357 89
imp 599 20358
all 20359
= 761 259
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
imp 257 20365
imp 20366 89
= 389 761
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
imp 257 20372
imp 20373 89
imp 20367 20374
all 20375
all 20376
spec 682 127 2990
spec 20377 112 20378
spec 20360 17 20379
spec 20349 5 20380
mp 540 20381 2990
mp 20267 20340 20382
spec 20349 1 20380
mp 695 20384 2990
mp 20259 20383 20385
intro 20386
intro 20387
gen 20388
gen 20389
gen 20390
gen 20391
gen 20392
mp 702 20251 20393
intro 20394
mp 257 2990 2990
intro 20396
intro 20397
mp 265 2990 20398
intro 20399
dne 20400
mp 257 2990 20401
mp 263 2990 2990
intro 20403
intro 20404
mp 265 2990 20405
intro 20406
dne 20407
spec 20262 1 2990
* 499 5
+ 20410 17
= 20411 1
subst 7885 127 259 2990 7911
= 20411 42
= 541 532
spec 66 253 2990
spec 20415 1 20416
refl 389
law 20418
subst 20414 388 258 20417 20419
subst 20412 259 127 20413 20420
mp 390 20409 20421
intro 20422
mp 20264 2990 20423
intro 20424
gen 20425
mp 262 20408 20426
intro 20427
dne 20428
mp 393 20402 20429
intro 20430
intro 20431
gen 20432
gen 20433
gen 20434
gen 20435
mp 683 20395 20436
intro 20437
imp 644 89
all 20439
+ 639 17
= 640 20441
= 6160 5786
imp 20443 12989
spec 16596 17 16597
spec 20444 639 20445
+ 4357 127
= 20447 1
+ 13476 112
+ 4357 112
= 20449 20450
imp 350 11074
imp 121 20452
spec 214 5 2990
spec 20453 1 20454
= 736 634
imp 20456 89
all 20457
imp 20458 89
+ 1376 112
= 20460 583
+ 13476 127
= 20462 583
imp 20463 204
imp 20461 20464
imp 11879 20465
+ 973 127
= 20467 590
+ 14335 435
= 20469 590
imp 20470 204
imp 20468 20471
imp 11983 20472
all 20473
= 2681 903
imp 20475 89
all 20476
imp 20477 89
+ 939 435
= 20479 761
+ 14185 17
= 20481 761
imp 20482 204
imp 20480 20483
imp 20478 20484
all 20485
all 20486
+ 904 112
= 20488 794
* 903 1
+ 20490 17
= 20491 794
imp 20492 204
imp 20489 20493
imp 12291 20494
all 20495
all 20496
all 20497
= 640 894
= 643 894
imp 20500 204
imp 20499 20501
imp 638 20502
all 20503
all 20504
all 20505
all 20506
spec 652 435 2990
spec 20507 127 20508
spec 20498 17 20509
spec 20487 112 20510
spec 20474 1 20511
spec 20466 5 20512
mp 20459 20513 2990
mp 644 20514 2990
mp 641 20515 2990
mp 108 20455 20516
= 20447 583
= 20449 583
imp 20519 350
imp 20518 20520
imp 5882 20521
+ 973 435
= 20523 590
+ 14335 127
= 20525 590
imp 20526 204
imp 20524 20527
imp 8144 20528
all 20529
+ 939 583
= 20531 761
imp 20532 20483
imp 12189 20533
all 20534
all 20535
spec 20498 112 20509
spec 20536 17 20537
spec 20530 5 20538
spec 20522 1 20539
mp 638 20540 2990
mp 641 20541 2990
mp 644 20542 2990
mp 204 20517 20543
subst 8601 5 1 20544 8632
subst 3701 1 5 20545 4197
refl 20441
law 20547
subst 20451 5 1 20546 20548
= 1 20460
refl 643
law 20551
subst 20550 643 435 2990 20552
subst 6377 643 20441 20549 20553
subst 20448 435 20441 20554 2990
mp 20442 20446 20555
mp 12153 2990 20556
intro 20557
gen 20558
mp 20440 2990 20559
intro 20560
dne 20561
mp 37 2990 20562
intro 20563
gen 20564
mp 661 2990 20565
intro 20566
dne 20567
intro 20568
mp 669 2990 2990
intro 20570
intro 20571
mp 671 2990 20572
intro 20573
dne 20574
mp 669 20569 20575
intro 20576
mp 373 2990 2990
intro 20578
intro 20579
mp 671 2990 20580
intro 20581
dne 20582
mp 373 20577 20583
intro 20584
mp 672 20585 2990
intro 20586
mp 662 2990 2990
intro 20588
intro 20589
mp 664 2990 20590
intro 20591
dne 20592
mp 662 20587 20593
intro 20594
mp 657 2990 2990
intro 20596
intro 20597
mp 664 2990 20598
intro 20599
dne 20600
mp 657 20595 20601
intro 20602
mp 665 20603 2990
intro 20604
intro 20605
gen 20606
gen 20607
gen 20608
gen 20609
mp 678 20438 20610
intro 20611
s 20447
+ 20613 1
= 20614 20447
imp 20615 89
all 20616
imp 20617 89
spec 181 640 2990
+ 20460 1
= 20620 20447
imp 20621 89
all 20622
imp 20623 89
= 20614 20460
imp 20625 89
all 20626
imp 20627 89
+ 4359 435
s 20629
+ 20630 1
+ 6378 127
= 20631 20632
imp 20633 89
all 20634
imp 20635 89
+ 20632 1
= 20637 5
imp 20638 89
all 20639
imp 20640 89
= 20631 5
imp 20642 89
all 20643
imp 20644 89
imp 20641 20645
imp 20636 20646
* 938 127
+ 20648 583
s 20649
+ 20650 1
= 20651 17
imp 20652 89
all 20653
imp 20654 89
= 20651 5
imp 20656 89
all 20657
imp 20658 89
imp 108 20659
imp 20655 20660
all 20661
s 640
spec 125 20663 2990
spec 20662 643 20664
spec 20647 640 20665
+ 4357 634
+ 20667 1
= 20668 20460
imp 20669 89
all 20670
imp 20671 89
= 20614 20667
imp 20673 89
all 20674
imp 20675 89
+ 4359 844
= 20631 20677
imp 20678 89
all 20679
imp 20680 89
+ 20677 1
= 20682 5
imp 20683 89
all 20684
imp 20685 89
imp 20686 20645
imp 20681 20687
+ 639 632
spec 20662 20689 20664
spec 20688 643 20690
+ 4357 632
+ 20692 1
= 20693 20667
imp 20694 89
all 20695
imp 20696 89
= 20614 20692
imp 20698 89
all 20699
imp 20700 89
+ 4359 634
= 20631 20702
imp 20703 89
all 20704
imp 20705 89
+ 20702 1
= 20707 5
imp 20708 89
all 20709
imp 20710 89
imp 20711 20645
imp 20706 20712
+ 639 369
spec 20662 20714 20664
spec 20713 20689 20715
= 20663 20714
= 20613 1
imp 20718 20645
spec 110 20663 2990
spec 20719 20714 20720
= 1 20692
addS 639 112
law 20723
refl 20714
law 20725
subst 20722 20714 20663 20724 20726
mp 20717 20721 20727
mp 20701 20716 20728
+ 4357 1
= 20730 4357
imp 20731 89
all 20732
imp 20733 89
+ 4359 1
= 20735 4359
imp 20736 89
all 20737
imp 20738 89
+ 4359 5
= 20707 20740
imp 20741 89
all 20742
imp 20743 89
imp 8671 20744
imp 20739 20745
+ 20648 1
= 20747 20648
imp 20748 89
all 20749
imp 20750 89
+ 20648 17
+ 20752 1
+ 20648 5
= 20753 20754
imp 20755 89
all 20756
imp 20757 89
imp 108 20758
imp 20751 20759
all 20760
+ 5350 1
= 20762 112
imp 20763 89
all 20764
imp 20765 89
+ 5350 17
+ 20767 1
= 20768 135
imp 20769 89
all 20770
imp 20771 89
imp 108 20772
imp 20766 20773
all 20774
all 20775
spec 144 639 2990
spec 20776 639 20777
spec 20761 369 20778
spec 20746 632 20779
spec 92 639 2990
mp 20734 20780 20781
mp 638 20782 2990
mp 20697 20729 20783
mp 20676 20691 20784
+ 1376 1
= 20786 20460
imp 20787 89
all 20788
imp 20789 89
= 20668 1376
imp 20791 89
all 20792
imp 20793 89
= 20682 6378
imp 20795 89
all 20796
imp 20797 89
+ 6378 1
= 20799 5
imp 20800 89
all 20801
imp 20802 89
imp 20803 20686
imp 20798 20804
+ 20648 938
+ 20806 1
= 20807 17
imp 20808 89
all 20809
imp 20810 89
= 20807 5
imp 20812 89
all 20813
imp 20814 89
imp 108 20815
imp 20811 20816
all 20817
spec 125 20689 2990
spec 20818 642 20819
spec 20805 643 20820
* 634 168
+ 20822 1
= 20823 1376
imp 20824 89
all 20825
imp 20826 89
= 20668 20822
imp 20828 89
all 20829
imp 20830 89
* 844 369
= 20682 20832
imp 20833 89
all 20834
imp 20835 89
+ 20832 1
= 20837 5
imp 20838 89
all 20839
imp 20840 89
imp 20841 20686
imp 20836 20842
* 632 6
spec 20818 20844 20819
spec 20843 642 20845
= 20689 20844
= 20667 1
imp 20848 20686
spec 110 20689 2990
spec 20849 20844 20850
= 1 20822
mulS 632 5
law 20853
refl 20844
law 20855
subst 20852 20844 20689 20854 20856
mp 20847 20851 20857
mp 20831 20846 20858
= 20837 973
imp 20860 89
all 20861
imp 20862 89
imp 17148 20863
imp 17311 20864
= 1097 938
imp 20866 89
all 20867
imp 20868 89
+ 8787 1
= 20870 939
imp 20871 89
all 20872
imp 20873 89
imp 108 20874
imp 20869 20875
all 20876
* 903 17
+ 20878 1
= 20879 148
imp 20880 89
all 20881
imp 20882 89
imp 108 20883
imp 8202 20884
all 20885
all 20886
spec 157 632 2990
spec 20887 632 20888
spec 20877 6 20889
spec 20865 1 20890
mp 17307 20891 17345
mp 186 20892 2990
mp 20827 20859 20893
mp 20794 20821 20894
= 643 643
spec 20788 17 2990
mp 20896 20897 20552
intro 20898
mp 20790 20895 20899
mp 20672 20785 20900
mp 20628 20666 20901
= 643 640
= 20460 1
imp 20904 20641
spec 110 643 2990
spec 20905 640 20906
= 1 20447
refl 640
law 20909
subst 20908 640 435 2990 20910
subst 20904 435 640 20911 2990
mp 20903 20907 20912
mp 20624 20902 20913
mp 20618 20619 20914
intro 20915
mp 186 20916 17543
intro 20917
dne 20918
intro 20919
intro 20920
intro 20921
gen 20922
gen 20923
gen 20924
gen 20925
gen 20926
gen 20927
mp 653 20612 20928
intro 20929
imp 3701 89
spec 210 1 2990
spec 209 5 20932
imp 358 350
spec 206 5 2990
spec 20934 1 20935
mp 200 20936 2990
mp 204 20933 20937
imp 11074 121
spec 110 5 2990
spec 20939 1 20940
subst 3701 1 5 2990 4197
mp 104 20941 20942
mp 108 2990 20943
intro 20944
mp 20931 20938 20945
intro 20946
gen 20947
gen 20948
mp 631 20930 20949
intro 20950
+ 5 258
= 20952 127
spec 11223 258 2990
* 5 499
+ 17 20955
= 20956 1
= 25 42
spec 15 5 2990
spec 20958 258 20959
subst 20957 259 127 20413 20960
mp 20953 20954 20961
intro 20962
mp 11225 2990 20963
intro 20964
gen 20965
mp 262 20408 20966
intro 20967
dne 20968
intro 20969
gen 20970
gen 20971
gen 20972
gen 20973
mp 628 20951 20974
intro 20975
* 6 435
s 20977
* 20978 1
* 19692 17
s 20980
= 20979 20981
imp 20982 89
all 20983
imp 20984 89
imp 12569 20985
all 20986
imp 20987 89
all 20988
imp 204 439
imp 315 20990
all 20991
* 6 583
s 20993
* 20994 1
* 18362 17
s 20996
= 20995 20997
imp 20998 89
all 20999
imp 21000 89
imp 494 21001
all 21002
imp 21003 89
all 21004
imp 21005 89
imp 20992 21006
imp 430 21007
spec 513 17 2990
spec 21008 5 21009
mp 564 21010 2990
mp 571 21011 2990
+ 19697 112
= 5 21013
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 20271 21018
imp 21019 89
imp 770 19352
imp 754 21021
all 21022
all 21023
imp 21024 89
imp 21020 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
s 20410
* 498 435
+ 21032 17
* 21031 21033
+ 435 21034
= 21035 533
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 531 21040
imp 21041 89
* 19727 112
s 21043
* 19726 590
+ 21045 127
* 21044 21046
+ 590 21047
= 21048 592
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 589 21053
imp 21054 89
imp 599 21055
imp 582 21056
all 21057
all 21058
imp 21059 89
imp 21042 21060
imp 21061 89
s 388
* 252 127
+ 21064 5
* 21063 21065
+ 127 21066
spec 21028 21067 2990
= 25 498
imp 21069 89
all 21070
imp 21071 89
imp 121 18581
spec 175 5 2990
spec 21073 252 21074
= 128 498
imp 21076 89
all 21077
imp 21078 89
imp 8613 121
imp 11786 21080
= 128 17
imp 21082 89
all 21083
imp 21084 89
imp 108 706
imp 21085 21086
all 21087
spec 125 5 2990
spec 21088 112 21089
spec 21081 252 21090
mp 11586 21091 2990
+ 18263 1
= 21093 498
imp 21094 89
all 21095
imp 21096 89
= 128 18263
imp 21098 89
all 21099
imp 21100 89
* 51 435
= 2245 21102
imp 21103 89
all 21104
imp 21105 89
+ 21102 1
= 21107 5
imp 21108 89
all 21109
imp 21110 89
imp 21111 8613
imp 21106 21112
= 1104 17
imp 21114 89
all 21115
imp 21116 89
imp 108 19164
imp 21117 21118
all 21119
spec 125 112 2990
spec 21120 5315 21121
spec 21113 252 21122
= 112 5315
imp 13011 8613
spec 110 112 2990
spec 21125 5315 21126
= 1 18263
spec 56 112 2990
refl 5315
law 21130
subst 21128 5315 112 21129 21131
mp 21124 21127 21132
mp 21101 21123 21133
= 21107 639
imp 21135 89
all 21136
imp 21137 89
imp 8613 21138
imp 13339 21139
= 302 634
imp 21141 89
all 21142
imp 21143 89
+ 4977 1
= 21145 1376
imp 21146 89
all 21147
imp 21148 89
imp 108 21149
imp 21144 21150
all 21151
= 21145 148
imp 21153 89
all 21154
imp 21155 89
imp 108 21156
imp 564 21157
all 21158
all 21159
spec 157 51 2990
spec 21160 168 21161
spec 21152 112 21162
spec 21140 112 21163
mp 13335 21164 13348
spec 92 112 2990
mp 12402 21165 21166
mp 21097 21134 21167
mp 21079 21092 21168
mp 21072 21075 21169
mp 531 2990 21170
* 1 21065
+ 21172 127
* 21173 253
+ 21174 5
= 21067 21175
spec 21037 21173 2990
s 541
* 21178 21033
+ 435 21179
* 1 21033
+ 21181 435
* 21182 499
+ 21183 17
= 21180 21184
s 20272
* 19691 583
+ 21187 5
* 21186 21188
+ 583 21189
* 1 21188
+ 21191 583
* 21192 19692
+ 21193 5
= 21190 21194
all 21195
s 20295
* 19726 17
+ 21198 5
* 21197 21199
+ 17 21200
* 1 21199
+ 21202 17
* 21203 19727
+ 21204 5
= 21201 21205
all 21206
all 21207
spec 526 252 2990
spec 21208 127 21209
spec 21196 5 21210
spec 21185 1 21211
mp 21176 21177 21212
intro 21213
mp 21039 21171 21214
intro 21215
mp 21042 2990 21216
= 20350 21047
imp 21218 89
all 21219
imp 21220 89
* 18903 1
= 21222 5
imp 21223 89
all 21224
imp 21225 89
= 10829 18940
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 18939 21231
imp 21232 89
imp 21226 21233
imp 18947 21234
+ 21187 112
* 20981 21236
= 169 18949
imp 21238 89
all 21239
imp 21240 89
+ 18954 17
= 794 21242
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 21241 21247
imp 21248 89
* 18949 1
= 21250 5
imp 21251 89
all 21252
imp 21253 89
+ 794 5
= 21255 21242
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
imp 21241 21260
imp 21261 89
imp 21254 21262
imp 21249 21263
all 21264
= 169 19476
imp 21266 89
all 21267
imp 21268 89
+ 19481 17
= 894 21270
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
imp 21269 21275
imp 21276 89
* 19476 1
= 21278 5
imp 21279 89
all 21280
imp 21281 89
+ 894 5
= 21283 21270
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 21269 21288
imp 21289 89
imp 21282 21290
imp 21277 21291
all 21292
all 21293
= 1035 533
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 531 21299
imp 21300 89
+ 1035 5
= 21302 533
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 531 21307
imp 21308 89
imp 545 21309
imp 21301 21310
all 21311
all 21312
all 21313
spec 559 583 2990
spec 21314 435 21315
spec 21294 5 21316
spec 21265 1 21317
spec 21235 21237 21318
mp 599 21319 2990
= 20350 21044
imp 21321 89
all 21322
imp 21323 89
* 844 590
s 21325
* 21326 127
s 21327
= 21222 21328
imp 21329 89
all 21330
imp 21331 89
* 21328 5
= 21222 21333
imp 21334 89
all 21335
imp 21336 89
imp 21332 21337
= 21250 17
imp 21339 89
all 21340
imp 21341 89
= 21250 69
imp 21343 89
all 21344
imp 21345 89
imp 21342 21346
all 21347
spec 335 20978 2990
spec 21348 20981 21349
spec 21338 21236 21350
= 7 583
imp 21352 89
all 21353
imp 21354 89
* 6 590
s 21356
* 21357 1
= 21358 21328
imp 21359 89
all 21360
imp 21361 89
imp 21355 21362
spec 21363 5 2990
mp 582 21364 2990
mp 21324 21351 21365
mp 21221 21320 21366
intro 21367
intro 21368
gen 21369
gen 21370
mp 21059 21217 21371
intro 21372
mp 21062 21068 21373
intro 21374
mp 21030 2990 21375
intro 21376
gen 21377
mp 20989 21012 21378
intro 21379
dne 21380
intro 21381
intro 21382
intro 21383
gen 21384
gen 21385
gen 21386
gen 21387
mp 623 20976 21388
intro 21389
mp 531 2990 2990
intro 21391
intro 21392
mp 539 2990 21393
intro 21394
dne 21395
mp 531 2990 21396
mp 537 2990 2990
intro 21398
intro 21399
mp 539 2990 21400
intro 21401
dne 21402
+ 583 17
= 21404 21013
imp 21405 89
all 21406
imp 21407 89
= 20272 17
imp 21409 89
all 21410
+ 19732 127
= 1467 21412
imp 21413 89
all 21414
imp 21415 89
* 8 19692
+ 21417 112
= 21404 21418
spec 21414 8 2990
* 18 19727
+ 21421 127
= 5786 21422
* 5 19692
+ 21424 112
subst 16330 583 21425 2990 16439
* 17 19727
+ 21427 127
+ 21428 1
= 21429 21422
* 19727 5
= 1 21431
refl 20272
law 21433
subst 21432 20272 17 2990 21434
subst 8585 17 20272 21435 8597
+ 21428 21431
= 21437 1
* 1 14575
+ 8858 112
+ 14576 21440
+ 5 21441
+ 5139 21442
+ 21439 21443
+ 1 21444
= 1 21422
= 21422 1
+ 14576 8858
+ 5 21448
+ 5139 21449
+ 21439 21450
+ 1 21451
+ 21452 112
+ 14596 4744
+ 17 21454
+ 4749 21455
+ 15730 21456
+ 5 21457
+ 21458 127
= 21459 1
+ 21451 112
+ 1 21461
+ 21457 127
+ 5 21463
= 21464 8
= 21463 1
+ 21450 112
+ 21439 21467
+ 21456 127
+ 15730 21469
+ 15730 1
= 21470 21471
= 21469 1
+ 21449 112
+ 5139 21474
+ 21455 127
+ 4749 21476
+ 4749 1
= 21477 21478
= 21476 1
+ 21448 112
+ 5 21481
+ 21454 127
+ 17 21483
= 21484 25
+ 21454 1
+ 4744 1
+ 14596 21487
= 21486 21488
+ 14726 5
+ 21490 1
+ 14726 8
= 21491 21492
all 21493
spec 23 14576 2990
spec 21494 8858 21495
spec 21489 112 21496
refl 21482
law 21498
subst 21485 21481 21441 21497 21499
+ 21455 1
+ 17 21486
= 21501 21502
spec 8506 21448 8507
spec 21503 112 21504
subst 21480 21482 21442 21500 21505
refl 21475
law 21507
subst 21479 21474 21442 21506 21508
+ 21456 1
+ 4749 21501
= 21510 21511
+ 4752 5
+ 21513 1
+ 4752 8
= 21514 21515
all 21516
spec 23 5139 2990
spec 21517 21449 21518
spec 21512 112 21519
subst 21473 21475 21443 21509 21520
refl 21468
law 21522
subst 21472 21467 21443 21521 21523
+ 21457 1
+ 15730 21510
= 21525 21526
+ 15737 5
+ 21528 1
+ 15737 8
= 21529 21530
all 21531
spec 23 21439 2990
spec 21532 21450 21533
spec 21527 112 21534
subst 21466 21468 21444 21524 21535
refl 21462
law 21537
subst 21465 21461 21444 21536 21538
+ 21458 1
+ 5 21525
= 21540 21541
spec 22 21451 8036
spec 21542 112 21543
subst 21460 21462 21445 21539 21544
= 21422 6160
= 21421 1
+ 14575 435
+ 51 21548
* 13 21549
+ 14568 583
+ 51 21551
* 8493 21552
= 21553 1
+ 21439 5139
+ 1 21555
+ 21556 21449
+ 15730 4749
+ 5 21558
+ 21559 21455
= 21560 1
+ 21555 21449
+ 1 21562
+ 21558 21455
+ 5 21564
= 21565 8
+ 21558 1
+ 15730 21478
= 21567 21568
spec 21532 5139 21533
spec 21569 21449 21570
refl 21563
law 21572
subst 21566 21562 21451 21571 21573
+ 21559 1
+ 5 21567
= 21575 21576
spec 22 21555 8036
spec 21577 21449 21578
subst 21561 21563 21452 21574 21579
* 1 21549
* 5 21549
+ 21581 21582
* 5 21552
* 17 21552
+ 21584 21585
= 21586 1
+ 21556 21582
+ 21559 21585
= 21589 21575
= 21585 1
* 5 21548
+ 4831 21592
* 17 21551
+ 4833 21594
= 21595 1
+ 5 21592
+ 17 21594
= 21598 25
+ 14568 1
* 17 21600
+ 14596 70
= 21601 21602
spec 4847 14575 4848
spec 21603 435 21604
refl 21597
law 21606
subst 21599 21592 21448 21605 21607
+ 1 21594
= 21595 21609
refl 21593
law 21611
subst 21610 4831 5 4837 21612
subst 21596 21597 21449 21608 21613
spec 4843 21548 4849
subst 21591 21593 21449 21614 21615
refl 21588
law 21617
subst 21590 21582 21449 21616 21618
+ 1 21585
= 21586 21620
= 21584 1
* 1 21548
+ 52 21623
* 5 21551
+ 4831 21625
= 21626 1
+ 1 21623
+ 5 21625
= 21629 8
* 5 21600
+ 15730 59
= 21631 21632
spec 73 14575 5155
spec 21633 435 21634
refl 21628
law 21636
subst 21630 21623 21555 21635 21637
+ 1 21625
= 21626 21639
refl 21624
law 21641
subst 21640 52 1 5148 21642
subst 21627 21628 21556 21638 21643
spec 5154 21548 5156
subst 21622 21624 21556 21644 21645
refl 21583
law 21647
subst 21621 21581 21556 21646 21648
subst 21587 21588 21557 21619 21649
* 8493 1
+ 59 70
= 21651 21652
spec 79 5 7995
spec 21653 21549 21654
subst 21554 21583 21557 21650 21655
subst 21554 21557 21452 21580 21656
* 13 19692
* 8493 19727
= 21659 21651
= 19727 1
+ 21548 51
+ 21551 51
= 21663 1
+ 14575 5142
+ 14568 302
+ 51 21600
= 21666 21667
+ 14598 8
+ 14598 1
+ 5 21670
= 21669 21671
all 21672
spec 34 14575 2990
spec 21673 51 21674
spec 21668 435 21675
+ 14575 2571
+ 14568 2301
= 21678 21600
refl 21677
law 21680
subst 21679 2571 5142 5163 21681
+ 21551 1
+ 14568 1104
= 21683 21684
+ 14598 5
+ 21686 1
= 21687 21669
all 21688
spec 23 14575 2990
spec 21689 435 21690
spec 21685 51 21691
subst 21664 21677 21665 21682 21692
subst 21664 21665 21549 21676 21693
s 21548
= 1 21663
+ 21548 0
s 21697
+ 21551 0
s 21699
= 21700 193
add0 21548
law 21702
refl 21698
law 21704
subst 21701 21697 21548 21703 21705
addS 21548 0
law 21707
subst 21664 21698 21695 21706 21708
refl 21662
law 21710
subst 21696 21662 21695 21709 21711
= 19727 193
= 19726 1
* 6191 435
* 5142 583
= 21716 1
+ 435 14575
spec 5161 14575 5162
+ 21102 14575
+ 10849 14568
+ 1 14568
= 21721 21722
spec 56 435 2990
refl 21720
law 21725
subst 21723 21102 435 21724 21726
= 15685 15687
spec 4940 127 4941
spec 21728 435 21729
subst 21717 21720 21718 21727 21730
subst 21717 21718 21548 21719 21731
= 19726 5227
= 634 1
spec 16131 51 16132
= 1 2571
= 2571 1
= 5174 193
add0 127
law 21739
refl 6166
law 21741
subst 21738 6165 127 21740 21742
addS 127 0
law 21744
subst 21737 6166 632 21743 21745
refl 2412
law 21747
subst 21736 2412 632 21746 21748
subst 21734 2412 6191 21735 21749
refl 19691
law 21751
subst 21733 632 6191 21750 21752
subst 21714 21715 21548 21732 21753
refl 19692
law 21755
subst 21713 19691 21548 21754 21756
subst 21661 21695 21662 21712 21757
subst 21661 21662 21549 21694 21758
refl 21658
law 21760
subst 21660 19692 21549 21759 21761
= 21421 19732
spec 20958 1 20959
refl 21417
law 21765
subst 21763 8 13 21764 21766
subst 21547 21658 21550 21762 21767
subst 21547 21550 21452 21657 21768
refl 21418
law 21770
subst 21546 21417 21452 21769 21771
subst 21447 21453 21445 21545 21772
subst 21446 21418 21445 21773 21771
+ 21442 21556
+ 4744 127
+ 14596 21776
+ 17 21777
+ 21778 21559
= 21779 1
+ 5139 21441
+ 21439 21781
+ 1 21782
+ 5 21783
+ 4749 21777
+ 15730 21785
+ 5 21786
+ 17 21787
= 21788 1
+ 5 21782
+ 1 21790
+ 17 21786
+ 5 21792
= 21793 8
= 21792 1
+ 5 21781
+ 21439 21796
+ 17 21785
+ 15730 21798
= 21799 21471
+ 17 21478
+ 4749 25
= 21801 21802
+ 5 113
= 8504 21804
all 21805
spec 34 5 2990
spec 21806 5139 21807
spec 21803 21441 21808
refl 21797
law 21810
subst 21800 21796 21443 21809 21811
+ 17 21471
+ 15730 25
= 21813 21814
spec 21806 21439 21807
spec 21815 21781 21816
subst 21795 21797 21444 21812 21817
refl 21791
law 21819
subst 21794 21790 21444 21818 21820
spec 21806 1 21807
spec 32 21782 21822
subst 21789 21791 21445 21821 21823
+ 21441 21556
+ 5 21825
+ 21777 21559
+ 17 21827
= 21828 25
= 21827 1
+ 5139 21440
+ 21439 21831
+ 1 21832
+ 14576 21833
+ 4749 21776
+ 15730 21835
+ 5 21836
+ 14596 21837
= 21838 1
+ 14576 21832
+ 1 21840
+ 14596 21836
+ 5 21842
= 21843 8
= 21842 1
+ 14576 21831
+ 21439 21846
+ 14596 21835
+ 15730 21848
= 21849 21471
+ 14596 21478
+ 14596 1
+ 4749 21852
= 21851 21853
+ 14726 1
+ 5 21855
= 21492 21856
all 21857
spec 34 14576 2990
spec 21858 5139 21859
spec 21854 21440 21860
refl 21847
law 21862
subst 21850 21846 21781 21861 21863
+ 14596 21471
+ 15730 21852
= 21865 21866
spec 21858 21439 21859
spec 21867 21831 21868
subst 21845 21847 21782 21864 21869
refl 21841
law 21871
subst 21844 21840 21782 21870 21872
+ 14596 8
+ 5 21852
= 21874 21875
spec 21858 1 21859
spec 21876 21832 21877
subst 21839 21841 21783 21873 21878
+ 21440 21556
+ 14576 21880
+ 21776 21559
+ 14596 21882
= 21883 21852
= 21882 1
+ 5139 112
+ 21439 21886
+ 1 21887
+ 8858 21888
+ 4749 127
+ 15730 21890
+ 5 21891
+ 4744 21892
= 21893 1
+ 8858 21887
+ 1 21895
+ 4744 21891
+ 5 21897
= 21898 8
= 21897 1
+ 8858 21886
+ 21439 21901
+ 4744 21890
+ 15730 21903
= 21904 21471
+ 4744 21478
+ 4749 21487
= 21906 21907
+ 7363 8
+ 5 14137
= 21909 21910
all 21911
spec 34 8858 2990
spec 21912 5139 21913
spec 21908 112 21914
refl 21902
law 21916
subst 21905 21901 21831 21915 21917
+ 4744 21471
+ 15730 21487
= 21919 21920
spec 21912 21439 21913
spec 21921 21886 21922
subst 21900 21902 21832 21918 21923
refl 21896
law 21925
subst 21899 21895 21832 21924 21926
+ 4744 8
+ 5 21487
= 21928 21929
spec 21912 1 21913
spec 21930 21887 21931
subst 21894 21896 21833 21927 21932
+ 112 21556
+ 8858 21934
+ 127 21559
+ 4744 21936
= 21937 21487
= 21936 1
+ 112 21555
+ 1 21940
+ 127 21558
+ 5 21942
= 21943 8
= 21942 1
+ 112 5139
+ 21439 21946
+ 127 4749
+ 15730 21948
= 21949 21471
spec 6161 5139 6162
refl 21947
law 21952
subst 21950 21946 21886 21951 21953
+ 127 21471
+ 15730 128
= 21955 21956
+ 435 8
+ 5 2245
= 21958 21959
all 21960
spec 34 112 2990
spec 21961 21439 21962
spec 21957 5139 21963
subst 21945 21947 21887 21954 21964
refl 21941
law 21966
subst 21944 21940 21887 21965 21967
spec 21961 1 21962
spec 7971 21555 21969
subst 21939 21941 21888 21968 21970
refl 21935
law 21972
subst 21938 21934 21888 21971 21973
+ 21776 1
+ 4744 128
= 21975 21976
+ 7363 5
+ 21978 1
= 21979 21909
all 21980
spec 23 8858 2990
spec 21981 112 21982
spec 21977 21556 21983
subst 21885 21935 21889 21974 21984
subst 21885 21889 21833 21933 21985
refl 21881
law 21987
subst 21884 21880 21833 21986 21988
+ 21777 1
+ 14596 21975
= 21990 21991
spec 21494 21440 21495
spec 21992 21556 21993
subst 21830 21881 21834 21989 21994
subst 21830 21834 21783 21879 21995
refl 21826
law 21997
subst 21829 21825 21783 21996 21998
+ 21778 1
+ 17 21990
= 22000 22001
spec 8506 21441 8507
spec 22002 21556 22003
subst 21780 21826 21784 21999 22004
subst 21780 21784 21445 21824 22005
+ 21442 20272
+ 21778 21431
= 22008 22000
= 21431 1
* 21549 1
* 21552 5
= 22012 1
* 21548 1
+ 55 22014
* 21551 5
+ 233 22016
= 22017 1
+ 1 22014
+ 5 22016
= 22020 8
= 22016 1
* 14575 1
+ 22023 5269
* 14568 5
+ 22025 4898
= 22026 1
+ 21439 5269
+ 15730 4898
= 22029 21471
refl 22028
law 22031
subst 22030 5269 5139 5276 22032
= 22026 15694
= 22025 1
* 127 5139
* 435 4749
= 22037 1
* 6200 435
* 8858 1
* 5 5269
= 22040 22041
spec 85 127 5222
spec 22042 435 22043
* 3815 435
* 8863 583
= 22046 5227
spec 6713 1 6714
refl 22045
law 22049
subst 22047 3815 6200 22048 22050
= 1 22046
spec 6737 1 6738
spec 15051 435 22053
subst 22052 22045 22036 22054 22050
subst 22038 22045 22039 22051 22055
subst 22038 22039 21439 22044 22056
* 127 5269
* 435 4898
= 22059 5269
refl 22058
law 22061
subst 22060 5269 5139 5276 22062
spec 15898 1 15899
subst 22035 22058 22036 22063 22064
subst 22035 22036 21439 22057 22065
refl 22024
law 22067
subst 22034 22023 21439 22066 22068
subst 22027 22028 21555 22033 22069
* 21551 1
+ 15896 5273
= 22071 22072
* 21686 1
+ 15922 59
= 22074 22075
all 22076
spec 80 14575 2990
spec 22077 435 22078
spec 22073 1 22079
subst 22022 22024 21555 22070 22080
refl 22019
law 22082
subst 22021 22014 21555 22081 22083
+ 1 22016
= 22017 22085
refl 22015
law 22087
subst 22086 55 1 15696 22088
subst 22018 22019 21556 22084 22089
* 21552 1
+ 55 22071
= 22091 22092
spec 4940 21548 4941
spec 22093 1 22094
subst 22013 22015 21556 22090 22095
= 21431 64
subst 22097 19692 21549 21759 21434
subst 22010 22011 21556 22096 22098
refl 22007
law 22100
subst 22009 20272 21556 22099 22101
+ 1 21431
= 21437 22103
= 21428 1
= 21428 6160
= 21427 1
= 21427 70
refl 21424
law 22109
subst 22108 19692 21549 21759 22110
subst 22107 21582 21449 21616 22111
refl 21425
law 22113
subst 22106 21424 21449 22112 22114
subst 22105 21474 21442 21506 22115
+ 21425 20272
refl 22117
law 22118
subst 22104 21425 21442 22116 22119
subst 21438 22007 21775 22102 22120
subst 21438 21775 21445 22006 22121
subst 21438 21445 21418 21774 22122
subst 21430 20272 17 21436 22123
subst 21423 21425 583 21426 22124
mp 21419 21420 22125
intro 22126
mp 21416 2990 22127
intro 22128
gen 22129
mp 21411 2990 22130
intro 22131
dne 22132
mp 21408 2990 22133
intro 22134
gen 22135
mp 536 21403 22136
intro 22137
dne 22138
mp 550 21397 22139
intro 22140
intro 22141
intro 22142
gen 22143
gen 22144
gen 22145
gen 22146
gen 22147
mp 560 21390 22148
intro 22149
+ 2995 17
* 737 22151
+ 112 22152
= 22153 1
* 1 4762
* 112 112
* 17 22156
* 1 22157
+ 5 7916
+ 22158 22159
+ 22155 22160
+ 14564 22161
+ 64 22162
* 5 22151
+ 22164 112
* 22165 632
+ 22166 17
= 1 22167
= 22167 1
+ 22158 7916
+ 22155 22170
+ 14564 22171
+ 64 22172
+ 22173 5
* 5 7929
* 127 127
* 112 22176
* 5 22177
+ 112 7929
+ 22178 22179
+ 22175 22180
+ 6687 22181
+ 4743 22182
+ 22183 17
= 22184 1
+ 22172 5
+ 64 22186
+ 22182 17
+ 4743 22188
= 22189 15296
= 22188 1
+ 22171 5
+ 14564 22192
+ 22181 17
+ 6687 22194
= 22195 14633
= 22194 1
+ 22170 5
+ 22155 22198
+ 22180 17
+ 22175 22200
+ 22175 1
= 22201 22202
= 22200 1
+ 7916 5
+ 22158 22205
+ 22179 17
+ 22178 22207
+ 22178 1
= 22208 22209
= 22207 1
+ 5 4762
+ 17 22212
+ 112 25
+ 17 113
= 22214 22215
spec 7972 5 7973
spec 22216 4762 22217
+ 17 15280
+ 7929 17
+ 112 22220
= 22221 113
+ 7929 1
= 22223 7931
spec 15 4762 2990
spec 22224 5 22225
refl 22219
law 22227
subst 22222 15280 22212 22226 22228
+ 22179 1
+ 112 22223
= 22230 22231
spec 14165 4762 14166
spec 22232 5 22233
subst 22211 22219 22213 22229 22234
subst 22211 22213 22159 22218 22235
refl 22206
law 22237
subst 22210 22205 22159 22236 22238
+ 22180 1
+ 22178 22230
= 22240 22241
* 435 435
* 127 22243
* 17 22244
+ 22245 5
+ 22246 1
+ 22245 8
= 22247 22248
all 22249
spec 23 22158 2990
spec 22250 7916 22251
spec 22242 5 22252
subst 22204 22206 22160 22239 22253
refl 22199
law 22255
subst 22203 22198 22160 22254 22256
+ 22181 1
+ 22175 22240
= 22258 22259
* 17 14575
+ 22261 5
+ 22262 1
+ 22261 8
= 22263 22264
all 22265
spec 23 22155 2990
spec 22266 22170 22267
spec 22260 5 22268
subst 22197 22199 22161 22257 22269
refl 22193
law 22271
subst 22196 22192 22161 22270 22272
+ 22182 1
+ 6687 22258
= 22274 22275
spec 15006 22171 15007
spec 22276 5 22277
subst 22191 22193 22162 22273 22278
refl 22187
law 22280
subst 22190 22186 22162 22279 22281
+ 22183 1
+ 4743 22274
= 22283 22284
spec 16151 22172 16152
spec 22285 5 22286
subst 22185 22187 22163 22282 22287
= 22167 42
= 22166 1
+ 22155 17
+ 64 22291
* 22292 5773
+ 22175 112
+ 4743 22294
* 22295 6191
= 22296 1
+ 64 14564
+ 22298 22171
+ 4743 6687
+ 22300 1
+ 4743 14633
= 22301 22302
spec 16151 14564 16152
spec 22303 22171 22304
* 64 5773
* 22291 5773
+ 22306 22307
* 4743 6191
* 22294 6191
+ 22309 22310
= 22311 1
+ 22298 22307
+ 22300 22310
= 22314 22301
= 22310 1
+ 22155 22158
+ 22317 7916
+ 22175 22178
+ 22319 1
+ 22175 22209
= 22320 22321
spec 22266 22158 22267
spec 22322 7916 22323
* 22155 5773
+ 22325 7924
* 22175 6191
+ 22327 7925
= 22328 1
+ 22317 7924
+ 22319 7925
= 22331 22320
refl 22330
law 22333
subst 22332 7924 7916 7942 22334
= 22328 8520
= 22327 1
* 22155 51
* 22155 112
+ 22338 22339
* 22175 51
* 22175 127
+ 22341 22342
= 22343 1
+ 22155 22339
+ 22175 22342
= 22346 22202
= 22342 1
* 4762 112
* 1 22349
* 7929 127
* 5 22351
= 22352 59
* 112 3815
= 9108 22354
spec 4797 112 4798
spec 22355 112 22356
refl 22350
law 22358
subst 22353 22349 22157 22357 22359
* 22175 1
* 5 9108
= 22361 22362
spec 85 4762 5222
spec 22363 112 22364
subst 22348 22350 22158 22360 22365
refl 22345
law 22367
subst 22347 22339 22158 22366 22368
+ 1 22342
= 22343 22370
spec 53 22155 2990
refl 22340
law 22373
subst 22371 22338 22155 22372 22374
subst 22344 22345 22317 22369 22375
* 22175 302
+ 22341 22361
= 22377 22378
* 22261 8
* 22261 5
* 22261 1
+ 22381 22382
= 22380 22383
all 22384
spec 74 22155 2990
spec 22385 51 22386
spec 22379 112 22387
subst 22337 22340 22317 22376 22388
refl 22326
law 22390
subst 22336 22325 22317 22389 22391
subst 22329 22330 22318 22335 22392
* 22294 1
+ 22361 324
= 22394 22395
* 22262 1
+ 22382 59
= 22397 22398
all 22399
spec 80 22155 2990
spec 22400 17 22401
spec 22396 5773 22402
subst 22316 22326 22318 22393 22403
subst 22316 22318 22171 22324 22404
refl 22313
law 22406
subst 22315 22307 22171 22405 22407
+ 1 22310
= 22311 22409
= 22309 1
* 64 51
+ 22412 15228
* 4743 51
+ 22414 6690
= 22415 1
+ 64 15228
+ 4743 6690
= 22418 15296
refl 22417
law 22420
subst 22419 15228 14564 15272 22421
+ 1 6690
= 22415 22423
spec 53 64 2990
refl 22413
law 22426
subst 22424 22412 64 22425 22427
subst 22416 22417 22298 22422 22428
* 4743 302
+ 22414 15268
= 22430 22431
spec 16112 51 16113
spec 22432 112 22433
subst 22411 22413 22298 22429 22434
refl 22308
law 22436
subst 22410 22306 22298 22435 22437
subst 22312 22313 22299 22408 22438
* 22295 1
+ 15268 22394
= 22440 22441
spec 15284 22291 15285
spec 22442 5773 22443
subst 22297 22308 22299 22439 22444
subst 22297 22299 22173 22305 22445
* 22292 369
* 22295 632
= 22448 22440
refl 22447
law 22450
subst 22449 369 5773 6179 22451
= 22166 5968
= 22165 1
+ 64 22155
+ 22455 17
+ 4743 22175
+ 22457 1
+ 4743 22202
= 22458 22459
spec 16151 22155 16152
spec 22460 17 22461
= 22165 5786
= 22164 1
* 1 22212
* 5 25
+ 4743 59
= 22466 22467
spec 73 5 5155
spec 22468 4762 22469
= 22164 59
= 22151 1
= 22151 42
refl 516
law 22474
subst 22473 419 4762 7988 22475
subst 22472 15280 22212 22226 22476
refl 519
law 22478
subst 22471 516 22212 22477 22479
subst 22464 22465 22455 22470 22480
refl 520
law 22482
subst 22463 519 22455 22481 22483
subst 22454 22456 22292 22462 22484
refl 521
law 22486
subst 22453 520 22292 22485 22487
subst 22290 22447 22293 22452 22488
subst 22290 22293 22173 22446 22489
refl 522
law 22491
subst 22289 521 22173 22490 22492
subst 22169 22174 22163 22288 22493
subst 22168 522 22163 22494 22492
+ 22158 22212
+ 22155 22496
+ 14564 22497
+ 64 22498
+ 17 22499
+ 17 7929
+ 22178 22501
+ 22175 22502
+ 6687 22503
+ 4743 22504
+ 112 22505
= 22506 1
+ 17 22498
+ 64 22508
+ 112 22504
+ 4743 22510
= 22511 15296
= 22510 1
+ 17 22497
+ 14564 22514
+ 112 22503
+ 6687 22516
= 22517 14633
= 22516 1
+ 17 22496
+ 22155 22520
+ 112 22502
+ 22175 22522
= 22523 22202
= 22522 1
+ 22158 22213
+ 112 22501
+ 22178 22527
= 22528 22209
refl 22526
law 22530
subst 22529 22213 22159 22218 22531
+ 112 22209
+ 22178 113
= 22533 22534
spec 7972 22158 7973
spec 22535 22212 22536
subst 22525 22526 22160 22532 22537
refl 22521
law 22539
subst 22524 22520 22160 22538 22540
+ 112 22202
+ 22175 113
= 22542 22543
spec 7972 22155 7973
spec 22544 22496 22545
subst 22519 22521 22161 22541 22546
refl 22515
law 22548
subst 22518 22514 22161 22547 22549
+ 112 14633
+ 6687 113
= 22551 22552
spec 7972 14564 7973
spec 22553 22497 22554
subst 22513 22515 22162 22550 22555
refl 22509
law 22557
subst 22512 22508 22162 22556 22558
+ 112 15296
+ 4743 113
= 22560 22561
spec 7972 64 7973
spec 22562 22498 22563
subst 22507 22509 22163 22559 22564
= 22153 113
= 22152 1
+ 1 4782
+ 51 22568
* 22569 22212
+ 5 6388
+ 51 22571
* 22572 22501
= 22573 1
+ 14564 22317
+ 64 22575
+ 22212 22576
+ 6687 22319
+ 4743 22578
+ 22501 22579
= 22580 1
+ 22158 4762
+ 22155 22582
+ 14564 22583
+ 64 22584
+ 5 22585
+ 22178 7929
+ 22175 22587
+ 6687 22588
+ 4743 22589
+ 17 22590
= 22591 1
+ 5 22584
+ 64 22593
+ 17 22589
+ 4743 22595
= 22596 15296
= 22595 1
+ 5 22583
+ 14564 22599
+ 17 22588
+ 6687 22601
= 22602 14633
= 22601 1
+ 5 22582
+ 22155 22605
+ 17 22587
+ 22175 22607
= 22608 22202
+ 17 22209
+ 22178 25
= 22610 22611
spec 21806 22158 21807
spec 22612 4762 22613
refl 22606
law 22615
subst 22609 22605 22496 22614 22616
+ 17 22202
+ 22175 25
= 22618 22619
spec 21806 22155 21807
spec 22620 22582 22621
subst 22604 22606 22497 22617 22622
refl 22600
law 22624
subst 22603 22599 22497 22623 22625
+ 17 14633
+ 6687 25
= 22627 22628
spec 21806 14564 21807
spec 22629 22583 22630
subst 22598 22600 22498 22626 22631
refl 22594
law 22633
subst 22597 22593 22498 22632 22634
+ 17 15296
+ 4743 25
= 22636 22637
spec 21806 64 21807
spec 22638 22584 22639
subst 22592 22594 22499 22635 22640
+ 4762 22576
+ 5 22642
+ 7929 22579
+ 17 22644
= 22645 25
= 22644 1
+ 4762 22575
+ 64 22648
+ 7929 22578
+ 4743 22650
= 22651 15296
= 22650 1
+ 4762 22317
+ 14564 22654
+ 7929 22319
+ 6687 22656
= 22657 14633
= 22656 1
+ 4762 22158
+ 22155 22660
+ 7929 22178
+ 22175 22662
= 22663 22202
spec 22224 22158 22225
refl 22661
law 22666
subst 22664 22660 22582 22665 22667
+ 7929 22202
+ 22175 22223
= 22669 22670
+ 14575 8
+ 14575 1
+ 5 22673
= 22672 22674
all 22675
spec 34 4762 2990
spec 22676 22155 22677
spec 22671 22158 22678
subst 22659 22661 22583 22668 22679
refl 22655
law 22681
subst 22658 22654 22583 22680 22682
+ 7929 14633
+ 6687 22223
= 22684 22685
spec 22676 14564 22677
spec 22686 22317 22687
subst 22653 22655 22584 22683 22688
refl 22649
law 22690
subst 22652 22648 22584 22689 22691
+ 7929 15296
+ 4743 22223
= 22693 22694
spec 22676 64 22677
spec 22695 22575 22696
subst 22647 22649 22585 22692 22697
refl 22643
law 22699
subst 22646 22642 22585 22698 22700
+ 22501 1
+ 17 22223
= 22702 22703
spec 8506 4762 8507
spec 22704 22576 22705
subst 22581 22643 22586 22701 22706
subst 22581 22586 22499 22641 22707
* 51 22212
* 22568 22212
+ 22709 22710
* 51 22501
* 22571 22501
+ 22712 22713
= 22714 1
+ 22212 22710
+ 22501 22713
= 22717 22702
= 22713 1
+ 14564 22158
+ 22455 22720
+ 6687 22178
+ 22457 22722
= 22723 1
+ 22155 22720
+ 64 22725
+ 22175 22722
+ 4743 22727
= 22728 15296
+ 22175 14633
+ 6687 22202
= 22730 22731
+ 22261 1
+ 5 22733
= 22264 22734
all 22735
spec 34 22155 2990
spec 22736 14564 22737
spec 22732 22158 22738
refl 22726
law 22740
subst 22729 22725 22575 22739 22741
spec 22460 22720 22461
subst 22724 22726 22576 22742 22743
* 4782 22212
+ 22465 22745
* 5 22501
* 6388 22501
+ 22747 22748
= 22749 1
+ 22455 22745
+ 22457 22748
= 22752 22458
= 22748 1
* 4782 5
* 4782 4762
+ 22755 22756
* 6388 7929
+ 6719 22758
= 22759 1
+ 14564 22756
+ 6687 22758
= 22762 14633
= 22758 1
* 112 4762
* 1 22765
* 127 7929
* 5 22767
= 22768 59
= 22767 1
* 419 112
* 2995 127
= 22772 6200
refl 22771
law 22774
subst 22773 419 4762 7988 22775
= 1 22772
* 2995 1
* 127 324
= 22778 22779
spec 15052 17 15053
spec 22780 112 22781
subst 22777 22771 22765 22782 22775
subst 22770 22771 22349 22776 22783
subst 22770 22349 22157 22357 22784
refl 22766
law 22786
subst 22769 22765 22157 22785 22787
* 6388 1
* 5 3815
= 22789 22790
spec 85 112 5222
spec 22791 4762 22792
subst 22764 22766 22158 22788 22793
refl 22761
law 22795
subst 22763 22756 22158 22794 22796
+ 1 22758
= 22759 22798
= 6719 1
* 1 148
= 6709 59
refl 22801
law 22803
subst 22802 148 5213 6203 22804
spec 22791 5 22792
subst 22800 22801 14564 22805 22806
refl 22757
law 22808
subst 22799 22755 14564 22807 22809
subst 22760 22761 22720 22797 22810
* 6388 25
+ 6719 22789
= 22812 22813
* 5200 8
* 5200 5
+ 22816 5260
= 22815 22817
all 22818
spec 74 4782 2990
spec 22819 5 22820
spec 22814 4762 22821
subst 22754 22757 22720 22811 22822
refl 22751
law 22824
subst 22753 22745 22720 22823 22825
+ 1 22748
= 22749 22827
refl 22746
law 22829
subst 22828 22465 22455 22470 22830
subst 22750 22751 22721 22826 22831
* 22571 1
+ 59 22789
= 22833 22834
spec 79 4782 7995
spec 22835 22212 22836
subst 22719 22746 22721 22832 22837
subst 22719 22721 22576 22744 22838
refl 22716
law 22840
subst 22718 22710 22576 22839 22841
+ 1 22713
= 22714 22843
= 22712 1
+ 233 4872
* 51 7929
+ 4977 22847
= 22848 1
+ 5 4872
+ 17 22847
= 22851 25
spec 56 4762 2990
refl 22850
law 22854
subst 22852 4872 4762 22853 22855
+ 1 22847
= 22848 22857
refl 22846
law 22859
subst 22858 233 5 4988 22860
subst 22849 22850 22212 22856 22861
* 51 25
+ 4977 55
= 22863 22864
spec 15207 5 15208
spec 22865 4762 22866
subst 22845 22846 22212 22862 22867
refl 22711
law 22869
subst 22844 22709 22212 22868 22870
subst 22715 22716 22577 22842 22871
* 22572 1
+ 55 22833
= 22873 22874
spec 4940 22568 4941
spec 22875 22212 22876
subst 22574 22711 22577 22872 22877
subst 22574 22577 22499 22708 22878
* 22569 516
* 22572 22151
= 22881 22873
refl 22880
law 22883
subst 22882 516 22212 22477 22884
* 1 22151
= 22152 22886
= 737 1
+ 22568 51
+ 22571 51
= 22890 1
+ 51 4782
+ 1 22892
spec 8024 4782 8026
+ 4782 51
+ 1 22895
+ 6388 51
+ 5 22897
= 22898 8
+ 6388 1
+ 1 6388
= 22900 22901
spec 15 4782 2990
spec 22902 51 22903
refl 22896
law 22905
subst 22899 22895 22892 22904 22906
+ 22571 1
+ 5 22900
= 22908 22909
spec 22 4782 8036
spec 22910 51 22911
subst 22891 22896 22893 22907 22912
subst 22891 22893 22569 22894 22913
s 22568
= 1 22890
+ 22568 0
s 22917
+ 22571 0
s 22919
= 22920 193
add0 22568
law 22922
refl 22918
law 22924
subst 22921 22917 22568 22923 22925
addS 22568 0
law 22927
subst 22891 22918 22915 22926 22928
refl 22889
law 22930
subst 22916 22889 22915 22929 22931
= 737 193
= 639 1
* 5773 1
* 6191 5
= 22936 1
+ 55 324
+ 233 4793
= 22939 1
+ 1 324
+ 5 4793
= 22942 8
spec 6201 1 6202
refl 22941
law 22945
subst 22943 324 4782 22944 22946
+ 1 4793
= 22939 22948
refl 22938
law 22950
subst 22949 55 1 15696 22951
subst 22940 22941 22568 22947 22952
spec 6215 1 6216
subst 22937 22938 22568 22953 22954
= 639 64
refl 374
law 22957
subst 22956 369 5773 6179 22958
subst 22934 22935 22568 22955 22959
refl 515
law 22961
subst 22933 374 22568 22960 22962
subst 22888 22915 22889 22932 22963
subst 22888 22889 22569 22914 22964
refl 517
law 22966
subst 22887 515 22569 22965 22967
subst 22567 22880 22570 22885 22968
subst 22567 22570 22499 22879 22969
refl 518
law 22971
subst 22566 517 22499 22970 22972
subst 22154 22500 22163 22565 22973
subst 22154 22163 522 22495 22974
gen 22975
gen 22976
gen 22977
gen 22978
mp 527 22150 22979
intro 22980
imp 494 20985
all 22982
imp 22983 89
all 22984
imp 22985 89
imp 204 22986
all 22987
spec 22987 1 2990
spec 92 1 2990
mp 92 22989 22990
intro 22991
imp 373 20985
all 22993
imp 22994 89
all 22995
imp 22996 89
imp 450 22997
imp 22987 22998
all 22999
imp 1230 505
all 23001
imp 23002 89
all 23003
imp 23004 89
imp 97 23005
ind 22987
* 6 112
s 23008
* 23009 1
* 253 0
s 23011
= 23010 23012
imp 23013 89
all 23014
imp 23015 89
imp 1230 23016
all 23017
spec 23003 0 2990
spec 181 1 2990
imp 97 186
imp 251 23021
all 17958
spec 125 193 2990
spec 23023 0 23024
spec 23022 1 23025
mp 1230 23026 2990
mp 97 23027 11494
mp 180 23020 23028
intro 23029
dne 23030
intro 23031
gen 23032
mp 23018 23019 23033
intro 23034
intro 23035
mp 23006 23007 23036
spec 20231 5 20232
mp 102 23038 20234
mp 450 23039 2990
mp 204 2990 23040
* 19727 17
s 23042
= 20995 23043
imp 23044 89
all 23045
imp 23046 89
imp 12606 23047
all 23048
imp 23049 89
all 23050
imp 23051 89
* 455 5
= 23053 21186
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
all 23058
* 585 5
= 23060 21197
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 12569 23067
imp 12402 23068
imp 19725 23069
imp 19718 23070
imp 7901 19775
imp 315 23072
all 23073
* 756 5
s 21222
= 23075 23076
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 450 23083
imp 11225 23084
imp 23074 23085
imp 19771 23086
all 23087
= 302 590
imp 23089 89
all 23090
imp 23091 89
= 59 761
imp 23093 89
all 23094
imp 23095 89
imp 434 23096
imp 315 23097
all 23098
* 789 5
* 19023 1
s 23101
= 23100 23102
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 450 23109
imp 446 23110
imp 23099 23111
imp 23092 23112
all 23113
all 23114
spec 471 112 2990
spec 23115 17 23116
spec 23088 17 23117
spec 23071 5 23118
mp 430 23119 2990
mp 442 23120 2990
spec 92 17 2990
mp 12346 23121 23122
mp 811 23123 2990
= 7 634
imp 23125 89
all 23126
imp 23127 89
* 21326 17
s 23129
= 21358 23130
imp 23131 89
all 23132
imp 23133 89
imp 23128 23134
all 23135
imp 23136 89
all 23137
imp 23138 89
= 7 844
imp 23140 89
all 23141
imp 23142 89
* 19984 1
* 20015 17
s 23145
= 23144 23146
imp 23147 89
all 23148
imp 23149 89
imp 23143 23150
all 23151
imp 23152 89
all 23153
imp 23154 89
* 127 23130
+ 23156 17
* 21326 23157
s 23158
= 21358 23159
imp 23160 89
all 23161
imp 23162 89
imp 23128 23163
all 23164
* 17 21186
+ 23166 1
spec 23153 23167 2990
* 789 1
= 23169 5
imp 23170 89
all 23171
imp 23172 89
s 21431
* 21044 23174
* 112 23174
+ 23176 5
* 19727 23177
s 23178
= 1 23159
* 21326 1
s 23181
* 127 23182
+ 23183 1
* 21326 23184
s 23185
* 21328 23182
= 23186 23187
* 20015 1
s 23189
* 5 23190
+ 23191 1
* 20015 23192
s 23193
* 20015 5
s 23195
* 23196 23190
= 23194 23197
all 23198
spec 482 19727 2990
spec 23199 112 23200
spec 23188 5 23201
refl 23179
law 23203
subst 23180 23179 23175 23202 23204
imp 4374 89
* 21328 23130
= 21358 23207
imp 23208 89
all 23209
imp 23210 89
* 20015 435
s 23212
= 23169 23213
imp 23214 89
all 23215
imp 23216 89
* 23213 5
= 23169 23218
imp 23219 89
all 23220
imp 23221 89
imp 23217 23222
= 21278 17
imp 23224 89
all 23225
imp 23226 89
= 21278 69
imp 23228 89
all 23229
imp 23230 89
imp 23227 23231
all 23232
* 193 583
s 23234
spec 335 23235 2990
spec 23233 21044 23236
spec 23223 23174 23237
= 7 435
imp 23239 89
all 23240
imp 23241 89
= 23144 23213
imp 23243 89
all 23244
imp 23245 89
imp 21355 23246
spec 23247 1 2990
spec 209 127 20932
spec 338 1 2990
spec 337 127 23250
mp 23128 23251 2990
mp 8676 23249 23252
mp 23206 23253 2990
mp 23242 23248 23254
mp 21362 23238 23255
mp 23211 2990 23256
intro 23257
* 20015 112
s 23259
* 23213 23260
= 23144 23261
imp 23262 89
all 23263
imp 23264 89
subst 3701 1 127 2990 4197
* 844 761
s 23267
* 23268 1
= 23269 5
imp 23270 89
all 23271
imp 23272 89
* 23174 21044
= 1 23207
* 21328 1
* 1 21328
= 23276 23277
spec 66 21044 2990
spec 23278 23174 23279
refl 23175
law 23281
subst 23275 23175 23274 23280 23282
* 18993 1
= 23284 23130
imp 23285 89
all 23286
imp 23287 89
= 23269 23260
imp 23289 89
all 23290
imp 23291 89
* 23260 5
= 23269 23293
imp 23294 89
all 23295
imp 23296 89
imp 23292 23297
* 938 794
s 23299
* 23300 1
= 23301 17
imp 23302 89
all 23303
imp 23304 89
= 23301 69
imp 23306 89
all 23307
imp 23308 89
imp 23305 23309
all 23310
spec 335 18964 2990
spec 23311 23174 23312
spec 23298 21044 23313
* 18964 17
= 23315 23174
spec 23286 17 2990
mp 23316 23317 2990
intro 23318
mp 23288 23314 23319
subst 23273 23274 23175 23283 23320
subst 23265 127 1 23266 23321
mp 23211 2990 23322
intro 23323
mp 23206 23258 23324
intro 23325
dne 23326
subst 23173 23175 23179 23205 23327
intro 23328
gen 23329
mp 23165 23168 23330
intro 23331
mp 23155 2990 23332
intro 23333
gen 23334
mp 23056 2990 23335
intro 23336
dne 23337
mp 23139 2990 23338
intro 23339
gen 23340
mp 23059 23124 23341
intro 23342
dne 23343
mp 23052 2990 23344
intro 23345
gen 23346
mp 22985 23041 23347
intro 23348
dne 23349
intro 23350
intro 23351
gen 23352
mp 23000 23037 23353
mp 22988 22992 23354
intro 23355
intro 23356
gen 23357
gen 23358
mp 514 22981 23359
intro 23360
s 148
* 17 23362
+ 23363 5
* 112 23364
s 23365
= 23366 1
* 17 17
* 5 23368
* 1 23369
+ 4995 4743
+ 23370 23371
+ 51 23372
s 419
* 23374 23362
= 1 23375
= 23375 1
+ 51 4743
+ 51 4995
* 23378 23379
+ 51 4762
+ 51 5213
* 23381 23382
= 23383 1
+ 23370 4743
+ 23379 23385
* 5 22157
+ 23387 4762
+ 23382 23388
= 23389 1
+ 4995 23385
+ 51 23391
+ 5213 23388
+ 51 23393
= 23394 302
+ 23387 1
+ 5213 23396
+ 23387 5215
= 23397 23398
+ 6686 8
+ 5 8501
= 23400 23401
all 23402
spec 34 4995 2990
spec 23403 23370 23404
spec 23399 4743 23405
refl 23392
law 23407
subst 23395 23391 23372 23406 23408
+ 23382 1
+ 51 5215
= 23410 23411
spec 10040 4995 10041
spec 23412 23385 23413
subst 23390 23392 23373 23409 23414
* 51 23379
* 4743 23379
+ 23416 23417
* 51 23382
* 4762 23382
+ 23419 23420
= 23421 1
+ 23379 23417
+ 23382 23420
= 23424 23410
= 23420 1
+ 4743 23370
+ 1 4762
= 4764 23428
spec 15 4743 2990
spec 23429 23370 23430
* 4743 4995
+ 22414 23432
* 4762 51
* 4762 5213
+ 23434 23435
= 23436 1
+ 4743 23432
+ 4762 23435
= 23439 4764
= 23435 1
* 1 23368
* 5 23442
* 5 22156
* 17 23444
= 23445 1
* 64 23368
spec 15270 23368 15271
* 59 23368
* 69 22156
* 1 22156
= 23450 23451
refl 23449
law 23453
subst 23452 59 64 15306 23454
= 1 23450
spec 84 23368 15311
subst 23456 23449 23443 23457 23454
subst 23446 23449 23447 23455 23458
subst 23446 23447 23370 23448 23459
* 17 4995
* 5 23461
* 112 5213
* 17 23463
= 23464 70
= 23463 1
* 4995 17
spec 5221 17 5223
* 70 17
* 148 112
= 23470 4782
refl 23469
law 23472
subst 23471 70 4995 5229 23473
= 1 23470
spec 4773 17 5234
subst 23475 23469 23461 23476 23473
subst 23466 23469 23467 23474 23477
subst 23466 23467 23442 23468 23478
refl 23462
law 23480
subst 23465 23461 23442 23479 23481
spec 4770 4995 4776
subst 23441 23462 23443 23482 23483
subst 23441 23443 23370 23460 23484
refl 23438
law 23486
subst 23440 23432 23370 23485 23487
+ 1 23435
= 23436 23489
spec 53 4743 2990
refl 23433
law 23492
subst 23490 22414 4743 23491 23493
subst 23437 23438 23427 23488 23494
* 4762 302
+ 23434 4768
= 23496 23497
* 7929 8
* 7929 5
+ 23500 9108
= 23499 23501
all 23502
spec 74 4743 2990
spec 23503 51 23504
spec 23498 4995 23505
subst 23426 23433 23427 23495 23506
subst 23426 23427 23385 23431 23507
refl 23423
law 23509
subst 23425 23417 23385 23508 23510
+ 1 23420
= 23421 23512
= 23419 1
* 51 51
* 51 4995
+ 23515 23516
* 51 5213
+ 23515 23518
= 23519 1
+ 51 23516
+ 51 23518
= 23522 302
spec 56 4995 2990
refl 23521
law 23525
subst 23523 23516 4995 23524 23526
+ 1 23518
= 23519 23528
spec 56 51 2990
refl 23517
law 23531
subst 23529 23515 51 23530 23532
subst 23520 23521 23379 23527 23533
* 51 302
+ 23515 55
= 23535 23536
spec 15207 51 15208
spec 23537 4995 23538
subst 23514 23517 23379 23534 23539
refl 23418
law 23541
subst 23513 23416 23379 23540 23542
subst 23422 23423 23386 23511 23543
* 23381 1
+ 55 4768
= 23545 23546
spec 4940 4743 4941
spec 23547 23379 23548
subst 23384 23418 23386 23544 23549
subst 23384 23386 23373 23415 23550
* 23378 473
* 23381 23362
= 23553 23545
= 23362 1
+ 4995 51
= 5215 5778
spec 15 4995 2990
spec 23557 51 23558
s 4995
+ 5213 51
= 1 23561
= 23561 1
+ 4995 0
s 23564
+ 5213 0
s 23566
= 23567 193
add0 4995
law 23569
refl 23565
law 23571
subst 23568 23564 4995 23570 23572
addS 4995 0
law 23574
subst 23563 23565 23560 23573 23575
refl 23556
law 23577
subst 23562 23556 23560 23576 23578
= 23362 193
refl 473
law 23581
subst 23580 70 4995 5229 23582
subst 23555 23560 23556 23579 23583
subst 23555 23556 23379 23559 23584
refl 23552
law 23586
subst 23554 473 23379 23585 23587
* 1 23362
= 23375 23589
= 23374 1
+ 4743 51
spec 23429 51 23430
s 4743
+ 4762 51
= 1 23595
= 23595 1
+ 4743 0
s 23598
+ 4762 0
s 23600
= 23601 193
add0 4743
law 23603
refl 23599
law 23605
subst 23602 23598 4743 23604 23606
addS 4743 0
law 23608
subst 23597 23599 23594 23607 23609
refl 23592
law 23611
subst 23596 23592 23594 23610 23612
= 23374 193
refl 478
law 23615
subst 23614 69 4743 4785 23616
subst 23591 23594 23592 23613 23617
subst 23591 23592 23378 23593 23618
refl 479
law 23620
subst 23590 478 23378 23619 23621
subst 23377 23552 23380 23588 23622
subst 23377 23380 23373 23551 23623
subst 23376 479 23373 23624 23621
+ 23372 51
+ 5213 4762
+ 23387 23627
+ 23628 51
= 23629 1
+ 51 23371
+ 23370 23631
+ 23387 302
+ 51 23396
= 23633 23634
* 17 22177
+ 23636 8
+ 23636 1
+ 5 23638
= 23637 23639
all 23640
spec 34 23370 2990
spec 23641 51 23642
spec 23635 23371 23643
+ 23371 51
+ 23370 23645
+ 23627 51
+ 23387 23647
= 23648 23396
= 23647 1
+ 4995 23378
+ 5213 302
= 23652 23411
spec 23403 51 23404
spec 23653 4743 23654
+ 4995 23592
+ 5213 23595
= 23657 5215
refl 23656
law 23659
subst 23658 23592 23378 23593 23660
+ 23627 1
+ 5213 4764
= 23662 23663
+ 6686 5
+ 23665 1
= 23666 23400
all 23667
spec 23 4995 2990
spec 23668 4743 23669
spec 23664 51 23670
subst 23650 23656 23651 23661 23671
subst 23650 23651 23631 23655 23672
refl 23646
law 23674
subst 23649 23645 23631 23673 23675
+ 23628 1
+ 23387 23662
= 23677 23678
+ 23636 5
+ 23680 1
= 23681 23637
all 23682
spec 23 23370 2990
spec 23683 23371 23684
spec 23679 51 23685
subst 23630 23646 23632 23676 23686
subst 23630 23632 23373 23644 23687
s 23372
= 1 23629
+ 23372 0
s 23691
+ 23628 0
s 23693
= 23694 193
add0 23372
law 23696
refl 23692
law 23698
subst 23695 23691 23372 23697 23699
addS 23372 0
law 23701
subst 23630 23692 23689 23700 23702
refl 23626
law 23704
subst 23690 23626 23689 23703 23705
= 23366 193
= 23365 1
* 1 4743
+ 23709 5
+ 1 23710
* 17 23711
* 5 4762
+ 23713 17
+ 5 23714
* 112 23715
= 23716 1
* 17 23710
+ 70 23718
* 112 23714
+ 148 23720
= 23721 1
+ 4995 23718
+ 5213 23720
= 23724 5215
= 23720 1
* 17 23709
+ 23727 69
* 112 23713
+ 23729 419
= 23730 1
+ 23370 69
+ 23387 419
= 23733 23396
refl 23732
law 23735
subst 23734 69 4743 4785 23736
+ 1 419
= 23730 23738
= 23729 1
* 17 4743
* 1 23741
* 5 22765
= 23743 59
= 22765 1
* 4743 17
spec 4770 17 4776
* 69 17
= 22771 4782
refl 23748
law 23750
subst 23749 69 4743 4785 23751
= 1 22771
spec 4792 17 4799
subst 23753 23748 23741 23754 23751
subst 23745 23748 23746 23752 23755
subst 23745 23746 23369 23747 23756
refl 23742
law 23758
subst 23744 23741 23369 23757 23759
* 4995 4743
spec 5221 4743 5223
* 70 4743
* 148 4762
= 23764 22155
refl 23763
law 23766
subst 23765 70 4995 5229 23767
= 1 23764
spec 4773 4743 5234
subst 23769 23763 23727 23770 23767
subst 23740 23763 23761 23768 23771
subst 23740 23761 23742 23762 23772
subst 23740 23742 23370 23760 23773
refl 23728
law 23775
subst 23739 23727 23370 23774 23776
subst 23731 23732 23385 23737 23777
+ 23713 1
* 112 23779
+ 23729 324
= 23780 23781
spec 4819 23709 4820
spec 23782 5 23783
subst 23726 23728 23385 23778 23784
refl 23723
law 23786
subst 23725 23718 23385 23785 23787
+ 1 23720
= 23721 23789
refl 23719
law 23791
subst 23790 70 4995 5229 23792
subst 23722 23723 23391 23788 23793
spec 4846 23710 5248
subst 23717 23719 23391 23794 23795
subst 23717 23391 23372 23406 23796
= 23365 324
= 23364 1
+ 23710 1
+ 23714 5
= 23801 1
+ 23709 13
+ 23713 8
+ 5 23779
= 23804 23805
* 17 7929
+ 23807 8
+ 23807 1
+ 5 23809
= 23808 23810
all 23811
spec 34 23709 2990
spec 23812 1 23813
spec 23806 5 23814
+ 23709 8
+ 23713 18
= 23817 23779
refl 23816
law 23819
subst 23818 8 13 21764 23820
+ 23714 1
+ 23713 25
= 23822 23823
+ 23807 5
+ 23825 1
= 23826 23808
all 23827
spec 23 23709 2990
spec 23828 5 23829
spec 23824 1 23830
subst 23802 23816 23803 23821 23831
subst 23802 23803 23711 23815 23832
= 23364 13
= 23363 1
* 5 23379
* 17 23382
= 23837 1
+ 5 23709
spec 20958 23709 20959
* 5 4995
+ 4831 23841
* 17 5213
+ 4833 23843
= 23844 1
+ 5 23841
+ 17 23843
= 23847 25
= 23843 1
* 64 17
spec 15270 17 15271
* 59 17
* 69 112
= 23853 4782
refl 23852
law 23855
subst 23854 59 64 15306 23856
= 1 23853
spec 84 17 15311
subst 23858 23852 23841 23859 23856
subst 23849 23852 23850 23857 23860
subst 23849 23850 23709 23851 23861
refl 23846
law 23863
subst 23848 23841 23709 23862 23864
+ 1 23843
= 23844 23866
refl 23842
law 23868
subst 23867 4831 5 4837 23869
subst 23845 23846 23839 23865 23870
spec 4843 4995 4849
subst 23838 23842 23839 23871 23872
subst 23838 23839 23710 23840 23873
= 23363 70
refl 474
law 23876
subst 23875 473 23379 23585 23877
subst 23835 23836 23710 23874 23878
refl 475
law 23880
subst 23834 474 23710 23879 23881
subst 23799 23800 23711 23833 23882
refl 476
law 23884
subst 23798 475 23711 23883 23885
subst 23708 23712 23372 23797 23886
refl 477
law 23888
subst 23707 476 23372 23887 23889
subst 23367 23689 23626 23706 23890
subst 23367 23626 23373 23688 23891
subst 23367 23373 479 23625 23892
gen 23893
gen 23894
gen 23895
mp 483 23361 23896
intro 23897
* 18362 5
* 18964 1
s 23900
= 23899 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
all 23906
imp 23907 89
= 58 435
imp 23909 89
all 23910
spec 19724 193 2990
spec 306 1 2990
mp 306 23912 23913
imp 706 186
imp 19588 23915
spec 23023 17 23024
spec 23916 112 23917
+ 193 5
= 23919 17
spec 492 5 2990
+ 6 17
= 23922 1
+ 51 13
+ 168 5
= 1 23925
= 23925 1
+ 5771 5
= 23928 1
+ 51 18
= 23930 302
refl 8023
law 23932
subst 23931 8 13 21764 23933
+ 5771 1
+ 51 25
= 23935 23936
spec 10040 5 10041
spec 23937 1 23938
subst 23929 8023 23924 23934 23939
= 23925 13
= 168 1
+ 5 51
spec 20958 51 20959
= 1 2525
= 2525 1
s 12759
= 5800 193
refl 23947
law 23949
subst 23948 12759 5 12967 23950
addS 5 0
law 23952
subst 23946 23947 6 23951 23953
refl 23943
law 23955
subst 23945 23943 6 23954 23956
subst 23942 23943 4936 23944 23957
refl 7
law 23959
subst 23941 6 4936 23958 23960
subst 23927 10038 23924 23940 23961
subst 23926 7 23924 23962 23960
+ 302 5
spec 10040 1 10041
spec 10039 5 23965
= 23922 42
= 6 1
+ 1 51
spec 15 1 2990
spec 14 51 23970
= 1 23943
= 23943 1
+ 1 0
s 23974
= 23947 193
add0 1
law 23977
refl 23975
law 23979
subst 23976 23974 1 23978 23980
addS 1 0
law 23982
subst 23973 23975 193 23981 23983
refl 23969
law 23985
subst 23972 23969 193 23984 23986
subst 23968 23969 302 23971 23987
refl 23919
law 23989
subst 23967 193 302 23988 23990
subst 23923 23964 23924 23966 23991
subst 23923 23924 7 23963 23992
subst 23923 7 17 2990 23993
mp 23920 23921 23994
intro 23995
mp 494 23918 23996
mp 1770 23997 2990
mp 12569 23914 23998
* 19870 5
s 23284
= 24000 24001
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
* 18362 1
* 18361 18361
* 18361 24010
s 24011
= 24009 24012
imp 24013 89
all 24014
= 302 18361
imp 24016 89
all 24017
imp 24018 89
spec 417 451 2990
spec 13345 435 13346
mp 13335 24021 13348
mp 19771 24022 2990
mp 24019 24020 24023
* 634 761
s 24025
* 24026 5
s 23269
= 24027 24028
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
all 24033
imp 24034 89
* 632 19869
* 5764 24036
+ 24037 5
* 19870 24038
= 24039 24001
imp 24040 89
all 24041
imp 24042 89
* 369 18361
* 2178 24044
+ 24045 1
spec 24033 24046 2990
* 18362 24046
* 18964 24045
s 24049
= 24048 24050
spec 24041 24045 2990
= 24039 1
* 18362 24045
+ 24054 24009
* 19870 24037
+ 24056 24000
= 24057 1
+ 24054 24012
* 19869 19869
* 19869 24060
s 24061
+ 24056 24062
= 24063 1
* 584 24045
s 24065
+ 24054 24066
* 18902 24037
s 24068
+ 24056 24069
= 24070 1
+ 18362 584
* 24072 24045
s 24073
+ 19870 18902
* 24075 24037
s 24076
* 1 24037
s 24078
= 24077 24079
= 1 18993
= 18993 1
+ 369 168
* 24083 583
s 24084
+ 632 369
* 24086 590
s 24087
= 24088 1
+ 18361 584
s 24090
= 1 24075
+ 19870 1
+ 19869 1
s 24094
= 24093 24095
spec 11 18361 2990
spec 24096 584 24097
refl 24072
law 24099
subst 24092 24072 24091 24098 24100
= 24088 193
* 24086 1
+ 642 374
= 24103 24104
+ 634 5
* 24106 1
+ 13476 59
= 24107 24108
all 24109
spec 80 369 2990
spec 24110 168 24111
spec 24105 583 24112
refl 24085
law 24114
subst 24102 24084 24090 24113 24115
subst 24089 24091 24072 24101 24116
s 4780
= 18993 24118
s 1455
= 1 24086
addS 369 17
law 24122
refl 24083
law 24124
subst 24121 24083 24120 24123 24125
= 634 193
+ 632 112
= 1 24128
refl 1455
law 24130
subst 24129 1455 127 2990 24131
refl 632
law 24133
subst 24127 127 1455 24132 24134
subst 21734 24120 24083 24126 24135
refl 18964
law 24137
subst 24119 632 24083 24136 24138
subst 24082 24085 24072 24117 24139
subst 24081 18964 24072 24140 24138
refl 24074
law 24142
subst 24080 24072 18964 24141 24143
+ 24054 24065
s 24145
+ 24056 24068
s 24147
= 24148 193
= 1 24076
* 24075 1
* 19870 1
* 18902 1
+ 24152 24153
= 24151 24154
+ 24026 5
* 24156 1
* 24026 1
+ 24158 59
= 24157 24159
all 24160
spec 80 18362 2990
spec 24161 584 24162
spec 24155 24045 24163
refl 24073
law 24165
subst 24150 24073 24145 24164 24166
refl 24146
law 24168
subst 24149 24145 24073 24167 24169
addS 24054 24065
law 24171
subst 24071 24146 24074 24170 24172
subst 24071 24074 24050 24144 24173
+ 24056 193
= 24063 24175
= 1 24068
= 24068 1
* 168 2178
* 583 24044
* 24179 24180
* 590 24036
* 1 24182
= 24183 24061
* 369 5764
= 1 24185
= 24185 1
* 369 267
* 632 18126
= 24189 642
refl 24188
law 24191
subst 24190 267 583 2990 24192
+ 23713 5213
+ 4743 24194
+ 5 24195
= 1 24189
= 24189 1
+ 5 4743
* 5773 24199
* 6191 7916
= 24201 1
+ 24199 24194
+ 7916 1
+ 17 4764
= 24204 24205
spec 8506 4743 8507
spec 24206 24194 24207
* 51 24199
* 112 24199
+ 24209 24210
* 51 7916
* 127 7916
+ 24212 24213
= 24214 1
+ 24199 24210
+ 7916 24213
= 24217 24204
= 24213 1
+ 5213 23713
= 8501 8524
spec 15 5213 2990
spec 24221 23713 24222
* 112 4743
+ 148 24224
* 127 4762
+ 146 24226
= 24227 1
+ 5213 24224
+ 6686 24226
= 24230 8501
= 24226 1
* 5 419
* 17 2995
= 24234 70
refl 24233
law 24236
subst 24235 419 4762 7988 24237
* 5213 17
* 6686 1
* 17 3815
= 24240 24241
spec 4774 112 4775
spec 24242 17 24243
* 148 17
* 146 112
= 24246 4782
refl 24245
law 24248
subst 24247 148 5213 6203 24249
= 1 24246
* 146 1
* 127 70
= 24252 24253
spec 15052 5 15053
spec 24254 17 24255
subst 24251 24245 24224 24256 24249
subst 24232 24245 24239 24250 24257
subst 24232 24239 24233 24244 24258
subst 24232 24233 23713 24238 24259
refl 24229
law 24261
subst 24231 24224 23713 24260 24262
+ 1 24226
= 24227 24264
refl 24225
law 24266
subst 24265 148 5213 6203 24267
subst 24228 24229 24220 24263 24268
* 127 25
+ 146 3815
= 24270 24271
* 435 8
+ 8863 5269
= 24273 24274
all 24275
spec 74 112 2990
spec 24276 5 24277
spec 24272 4743 24278
subst 24219 24225 24220 24269 24279
subst 24219 24220 24194 24223 24280
refl 24216
law 24282
subst 24218 24210 24194 24281 24283
+ 1 24213
= 24214 24285
= 24212 1
+ 233 4869
+ 4977 4872
= 24289 1
+ 5 4869
+ 17 4872
= 24292 25
refl 24291
law 24294
subst 24293 4869 4743 4928 24295
+ 1 4872
= 24289 24297
refl 24288
law 24299
subst 24298 233 5 4988 24300
subst 24290 24291 24199 24296 24301
spec 22865 4743 22866
subst 24287 24288 24199 24302 24303
refl 24211
law 24305
subst 24286 24209 24199 24304 24306
subst 24215 24216 24203 24284 24307
spec 6215 24199 6216
subst 24202 24211 24203 24308 24309
subst 24202 24203 24196 24208 24310
* 5773 267
* 6191 18126
= 24313 6213
= 18126 1
* 5771 5
* 5773 17
= 24317 1
+ 233 69
+ 4977 419
= 24320 1
+ 5 69
+ 17 419
= 24323 25
refl 24322
law 24325
subst 24324 69 4743 4785 24326
= 24320 23738
refl 24319
law 24329
subst 24328 233 5 4988 24330
subst 24321 24322 24199 24327 24331
= 22935 22938
spec 4940 17 4941
spec 24333 5 24334
subst 24318 24319 24199 24332 24335
= 18126 4995
refl 267
law 24338
subst 24337 168 5771 5815 24339
subst 24315 24316 24199 24336 24340
refl 24312
law 24342
subst 24314 267 24199 24341 24343
* 1 18126
= 24189 24345
subst 24346 369 5773 6179 24192
subst 24198 24312 24200 24344 24347
subst 24198 24200 24196 24311 24348
subst 24197 24188 24196 24349 24192
* 5771 6188
* 5773 8499
= 24352 1
+ 4743 23713
+ 6188 24354
+ 4762 23807
+ 8499 24356
= 24357 1
+ 5213 24354
+ 5 24359
+ 6686 24356
+ 17 24361
= 24362 25
= 24361 1
+ 4743 24220
+ 6686 23807
+ 4762 24366
= 24367 4764
refl 24365
law 24369
subst 24368 24220 24194 24223 24370
+ 6686 4764
+ 4762 8501
= 24372 24373
+ 14565 8
+ 14565 1
+ 5 24376
= 24375 24377
all 24378
spec 34 5213 2990
spec 24379 4743 24380
spec 24374 23713 24381
subst 24364 24365 24195 24371 24382
refl 24360
law 24384
subst 24363 24359 24195 24383 24385
spec 8503 24354 8508
subst 24358 24360 24196 24386 24387
* 51 6188
* 17 6188
+ 24389 24390
* 51 8499
* 112 8499
+ 24392 24393
= 24394 1
+ 6188 24390
+ 8499 24393
= 24397 8500
= 24393 1
+ 69 23843
* 112 6686
+ 419 24401
= 24402 1
+ 4743 23843
+ 4762 24401
= 24405 4764
= 24401 1
* 4743 112
spec 4770 112 4776
* 419 127
= 24410 6200
refl 23853
law 24412
subst 24411 69 4743 4785 24413
= 1 24410
spec 4792 112 4799
subst 24415 23853 23843 24416 24413
subst 24407 23853 24408 24414 24417
subst 24407 24408 23713 24409 24418
refl 24404
law 24420
subst 24406 23843 23713 24419 24421
+ 1 24401
= 24402 24423
refl 24400
law 24425
subst 24424 69 4743 4785 24426
subst 24403 24404 24354 24422 24427
spec 4815 5213 4821
subst 24399 24400 24354 24428 24429
refl 24396
law 24431
subst 24398 24390 24354 24430 24432
+ 1 24393
= 24394 24434
= 24392 1
+ 233 23518
* 51 6686
+ 4977 24438
= 24439 1
+ 5 23518
+ 17 24438
= 24442 25
spec 56 5213 2990
refl 24441
law 24445
subst 24443 23518 5213 24444 24446
+ 1 24438
= 24439 24448
refl 24437
law 24450
subst 24449 233 5 4988 24451
subst 24440 24441 6188 24447 24452
spec 22865 5213 22866
subst 24436 24437 6188 24453 24454
refl 24391
law 24456
subst 24435 24389 6188 24455 24457
subst 24395 24396 24355 24433 24458
spec 24333 6188 24334
subst 24353 24391 24355 24459 24460
subst 24353 24355 24196 24388 24461
* 5771 2178
* 5773 5764
= 24464 22935
refl 24463
law 24466
subst 24465 2178 6188 6223 24467
* 1 5764
= 24185 24469
refl 24179
law 24471
subst 24470 168 5771 5815 24472
subst 24187 24463 24351 24468 24473
subst 24187 24351 24196 24462 24474
subst 24187 24196 24188 24350 24475
subst 24187 24188 18361 24193 24476
subst 24186 24179 18361 24477 24472
* 19869 1
= 24479 24061
= 1 24182
= 24182 1
* 583 369
* 24483 18361
* 590 632
* 24485 19869
* 1 19869
= 24486 24487
spec 4886 369 4887
refl 24484
law 24490
subst 24488 24483 18361 24489 24491
= 1 24486
* 24485 1
* 590 642
= 24494 24495
spec 4915 369 4916
spec 24496 18361 24497
subst 24493 24484 24180 24498 24491
subst 24482 24484 24010 24492 24499
refl 24180
law 24501
subst 24481 24180 24010 24500 24502
refl 24011
law 24504
subst 24480 24010 24180 24503 24505
subst 24184 18361 24179 24478 24506
* 5764 1
* 18902 24508
* 24185 4885
= 24509 24510
* 18948 59
* 639 8892
= 24512 24513
all 24514
* 4357 59
* 1376 70
= 24516 24517
all 24518
all 24519
spec 425 168 2990
spec 24520 583 24521
spec 24515 2178 24522
spec 24511 24044 24523
subst 24178 24181 24011 24507 24524
refl 24065
law 24526
subst 24177 24065 24011 24525 24527
refl 24059
law 24529
subst 24176 24011 24065 24528 24530
subst 24064 24067 24050 24174 24531
+ 24056 1
= 24057 24533
refl 24055
law 24535
subst 24534 24009 24012 2990 24536
subst 24058 24059 24050 24532 24537
+ 24037 1
* 19870 24539
+ 24056 24152
= 24540 24541
* 24026 8
+ 24027 24158
= 24543 24544
all 24545
spec 74 18362 2990
spec 24546 24045 24547
spec 24542 1 24548
subst 24053 24055 24050 24538 24549
mp 24051 24052 24550
intro 24551
mp 24043 24047 24552
intro 24553
mp 24035 2990 24554
intro 24555
gen 24556
mp 24015 24024 24557
intro 24558
dne 24559
mp 24008 2990 24560
intro 24561
gen 24562
mp 23911 23999 24563
intro 24564
dne 24565
mp 23908 2990 24566
intro 24567
gen 24568
mp 449 2990 24569
intro 24570
dne 24571
intro 24572
intro 24573
intro 24574
intro 24575
gen 24576
gen 24577
gen 24578
gen 24579
mp 472 23898 24580
intro 24581
* 2995 69
= 24583 1
* 112 83
* 112 69
* 127 24586
= 24587 1
* 112 15269
* 146 148
= 1 24590
spec 24254 70 24255
refl 421
law 24593
subst 24591 421 24589 24592 24594
= 24587 3815
= 24586 1
* 17 148
= 1 24598
= 24598 1
= 24598 70
refl 15269
law 24602
subst 24601 70 4995 5229 24603
subst 24600 23841 23709 23862 24604
subst 24599 15269 23709 24605 24603
* 17 64
= 24224 1
* 1 69
= 24233 59
refl 24609
law 24611
subst 24610 69 4743 4785 24612
* 4995 5
spec 5221 5 5223
* 70 5
= 24245 4995
refl 24616
law 24618
subst 24617 70 4995 5229 24619
= 1 24245
spec 4773 5 5234
subst 24621 24616 24607 24622 24619
subst 24608 24616 24614 24620 24623
subst 24608 24614 24609 24615 24624
subst 24608 24609 23709 24613 24625
= 24586 324
refl 83
law 24628
subst 24627 59 64 15306 24629
subst 24597 24607 23709 24626 24630
subst 24597 23709 15269 24606 24631
refl 24585
law 24633
subst 24596 83 15269 24632 24634
subst 24588 24589 421 24595 24635
spec 22780 59 22781
subst 24584 24585 421 24636 24637
gen 24638
gen 24639
gen 24640
gen 24641
mp 426 24582 24642
intro 24643
spec 408 1 2990
mp 315 24645 2990
* 17 23368
s 24647
= 1403 24648
imp 24649 89
all 24650
imp 24651 89
s 59
* 6 24653
= 24654 412
spec 24650 24653 2990
s 64
* 193 24657
* 1 1
* 1 24659
s 24660
= 24658 24661
subst 8601 5 193 2990 8632
* 6 5
s 24664
* 18594 24665
= 24666 1
+ 24659 24660
+ 24659 24668
+ 24659 24669
+ 1 24670
+ 1 24671
+ 1 24672
+ 51 24673
+ 51 24674
* 193 193
* 193 24676
s 24677
* 6 6
* 6 24679
s 24680
= 1 24681
= 24681 1
+ 24674 51
+ 410 411
+ 410 24685
+ 410 24686
+ 5 24687
+ 5 24688
+ 5 24689
+ 51 24690
+ 24691 51
= 24692 1
+ 24673 51
+ 51 24694
+ 24690 51
+ 51 24696
= 24697 302
= 24696 1
+ 51 24672
+ 1 24700
spec 8024 24672 8026
+ 24672 51
+ 1 24703
+ 24689 51
+ 5 24705
= 24706 8
= 24705 1
+ 51 24671
+ 1 24709
spec 8024 24671 8026
+ 24671 51
+ 1 24712
+ 24688 51
+ 5 24714
= 24715 8
= 24714 1
+ 51 24670
+ 1 24718
spec 8024 24670 8026
+ 24670 51
+ 1 24721
+ 24687 51
+ 5 24723
= 24724 8
= 24723 1
+ 51 24669
+ 24659 24727
+ 410 302
+ 410 1
+ 51 24730
= 24729 24731
+ 23368 8
+ 23368 1
+ 5 24734
= 24733 24735
all 24736
spec 34 24659 2990
spec 24737 51 24738
spec 24732 24669 24739
+ 24669 51
+ 24659 24741
+ 24686 51
+ 410 24743
= 24744 24730
= 24743 1
+ 51 24668
+ 24659 24747
spec 24732 24668 24739
+ 24668 51
+ 24659 24750
+ 24685 51
+ 410 24752
= 24753 24730
= 24752 1
+ 51 24660
+ 24659 24756
spec 24732 24660 24739
+ 24660 51
+ 24659 24759
+ 411 51
+ 410 24761
= 24762 24730
+ 411 1
+ 1 411
= 24764 24765
spec 15 24660 2990
spec 24766 51 24767
refl 24760
law 24769
subst 24763 24759 24756 24768 24770
+ 24685 1
+ 410 24764
= 24772 24773
+ 23368 5
+ 24775 1
= 24776 24733
all 24777
spec 23 24659 2990
spec 24778 24660 24779
spec 24774 51 24780
subst 24755 24760 24757 24771 24781
subst 24755 24757 24747 24758 24782
refl 24751
law 24784
subst 24754 24750 24747 24783 24785
+ 24686 1
+ 410 24772
= 24787 24788
spec 24778 24668 24779
spec 24789 51 24790
subst 24746 24751 24748 24786 24791
subst 24746 24748 24727 24749 24792
refl 24742
law 24794
subst 24745 24741 24727 24793 24795
+ 24687 1
+ 410 24787
= 24797 24798
spec 24778 24669 24779
spec 24799 51 24800
subst 24726 24742 24728 24796 24801
subst 24726 24728 24718 24740 24802
refl 24722
law 24804
subst 24725 24721 24718 24803 24805
+ 24688 1
+ 5 24797
= 24807 24808
spec 22 24670 8036
spec 24809 51 24810
subst 24717 24722 24719 24806 24811
subst 24717 24719 24709 24720 24812
refl 24713
law 24814
subst 24716 24712 24709 24813 24815
+ 24689 1
+ 5 24807
= 24817 24818
spec 22 24671 8036
spec 24819 51 24820
subst 24708 24713 24710 24816 24821
subst 24708 24710 24700 24711 24822
refl 24704
law 24824
subst 24707 24703 24700 24823 24825
+ 24690 1
+ 5 24817
= 24827 24828
spec 22 24672 8036
spec 24829 51 24830
subst 24699 24704 24701 24826 24831
subst 24699 24701 24674 24702 24832
refl 24695
law 24834
subst 24698 24694 24674 24833 24835
+ 24691 1
+ 51 24827
= 24837 24838
spec 10040 24673 10041
spec 24839 51 24840
subst 24693 24695 24675 24836 24841
s 24674
= 1 24692
+ 24674 0
s 24845
+ 24691 0
s 24847
= 24848 193
add0 24674
law 24850
refl 24846
law 24852
subst 24849 24845 24674 24851 24853
addS 24674 0
law 24855
subst 24693 24846 24843 24854 24856
refl 24684
law 24858
subst 24844 24684 24843 24857 24859
= 24681 193
= 24680 1
+ 1 24659
+ 1 24863
+ 51 24864
* 302 24865
+ 5 410
+ 5 24867
+ 51 24868
* 4936 24869
= 24870 1
+ 1 24669
+ 24865 24872
+ 5 24686
+ 24869 24874
= 24875 1
+ 24864 24872
+ 51 24877
+ 24868 24874
+ 51 24879
= 24880 302
= 24879 1
+ 24863 24872
+ 1 24883
+ 24867 24874
+ 5 24885
= 24886 8
= 24885 1
+ 24659 24872
+ 1 24889
+ 410 24874
+ 5 24891
= 24892 8
+ 410 8
+ 5 24730
= 24894 24895
spec 24737 1 24738
spec 24896 24669 24897
refl 24890
law 24899
subst 24893 24889 24671 24898 24900
+ 24867 1
= 24902 24895
spec 22 24659 8036
spec 24903 24872 24904
subst 24888 24890 24672 24901 24905
refl 24884
law 24907
subst 24887 24883 24672 24906 24908
+ 24868 1
+ 5 24902
= 24910 24911
spec 22 24863 8036
spec 24912 24872 24913
subst 24882 24884 24673 24909 24914
refl 24878
law 24916
subst 24881 24877 24673 24915 24917
+ 24869 1
+ 51 24910
= 24919 24920
spec 10040 24864 10041
spec 24921 24872 24922
subst 24876 24878 24674 24918 24923
* 51 24865
* 1 24865
+ 24925 24926
* 51 24869
* 5 24869
+ 24928 24929
= 24930 1
+ 24865 24926
+ 24869 24929
= 24933 24919
= 24929 1
* 1 24864
+ 52 24936
* 5 24868
+ 4831 24938
= 24939 1
+ 1 24936
+ 5 24938
= 24942 8
= 24938 1
* 1 24863
+ 24659 24945
* 5 24867
+ 410 24947
= 24948 24730
* 5 8
+ 410 59
= 24950 24951
spec 73 1 5155
spec 24952 24659 24953
refl 24946
law 24955
subst 24949 24945 24668 24954 24956
spec 24952 24863 24953
subst 24944 24946 24669 24957 24958
refl 24941
law 24960
subst 24943 24936 24669 24959 24961
+ 1 24938
= 24939 24963
refl 24937
law 24965
subst 24964 52 1 5148 24966
subst 24940 24941 24872 24962 24967
spec 5154 24864 5156
subst 24935 24937 24872 24968 24969
refl 24932
law 24971
subst 24934 24926 24872 24970 24972
+ 1 24929
= 24930 24974
= 24928 1
* 51 24864
+ 23515 24977
* 51 24868
+ 23515 24979
= 24980 1
+ 51 24977
+ 51 24979
= 24983 302
= 24979 1
* 51 24863
+ 55 24986
* 51 24867
+ 233 24988
= 24989 1
+ 1 24986
+ 5 24988
= 24992 8
= 24988 1
* 51 24659
+ 55 24995
* 51 410
+ 233 24997
= 24998 1
+ 1 24995
+ 5 24997
= 25001 8
spec 56 24659 2990
refl 25000
law 25004
subst 25002 24995 24659 25003 25005
+ 1 24997
= 24998 25007
refl 24996
law 25009
subst 25008 55 1 15696 25010
subst 24999 25000 24863 25006 25011
spec 15207 1 15208
spec 15206 24659 25013
subst 24994 24996 24863 25012 25014
refl 24991
law 25016
subst 24993 24986 24863 25015 25017
+ 1 24988
= 24989 25019
refl 24987
law 25021
subst 25020 55 1 15696 25022
subst 24990 24991 24864 25018 25023
spec 15206 24863 25013
subst 24985 24987 24864 25024 25025
refl 24982
law 25027
subst 24984 24977 24864 25026 25028
+ 1 24979
= 24980 25030
refl 24978
law 25032
subst 25031 23515 51 23530 25033
subst 24981 24982 24865 25029 25034
spec 23537 24864 23538
subst 24976 24978 24865 25035 25036
refl 24927
law 25038
subst 24975 24925 24865 25037 25039
subst 24931 24932 24873 24973 25040
spec 4940 1 4941
spec 4939 24865 25042
subst 24871 24927 24873 25041 25043
subst 24871 24873 24674 24924 25044
* 302 24676
* 4936 24679
= 25047 4937
= 24679 1
* 302 302
* 4936 4936
= 25051 1
+ 302 24863
spec 10039 24863 23965
* 1 302
+ 23535 25055
* 51 4936
* 5 4936
+ 25057 25058
= 25059 1
+ 302 25055
+ 4936 25058
= 25062 10038
= 25058 1
+ 52 24659
+ 4831 410
+ 1 410
= 25066 25067
refl 25065
law 25069
subst 25068 52 1 5148 25070
spec 5154 1 5156
subst 25064 25065 24863 25071 25072
refl 25061
law 25074
subst 25063 25055 24863 25073 25075
+ 1 25058
= 25059 25077
= 25057 1
+ 23515 233
= 25080 1
+ 51 55
+ 51 233
= 25083 302
refl 25082
law 25085
subst 25084 55 1 15696 25086
+ 1 233
= 25080 25088
refl 23536
law 25090
subst 25089 23515 51 23530 25091
subst 25081 25082 302 25087 25092
spec 23537 1 23538
subst 25079 23536 302 25093 25094
refl 25056
law 25096
subst 25078 23535 302 25095 25097
subst 25060 25061 25053 25076 25098
spec 4939 302 25042
subst 25052 25056 25053 25099 25100
subst 25052 25053 24865 25054 25101
* 302 193
* 4936 6
= 25104 4937
refl 25103
law 25106
subst 25105 193 302 23988 25107
* 1 6
= 24679 25109
refl 24676
law 25111
subst 25110 193 302 23988 25112
subst 25049 25103 25050 25108 25113
subst 25049 25050 24865 25102 25114
refl 25046
law 25116
subst 25048 24676 24865 25115 25117
* 1 24679
= 24680 25119
refl 24677
law 25121
subst 25120 193 302 23988 25122
subst 24862 25046 24866 25118 25123
subst 24862 24866 24674 25045 25124
refl 24678
law 25126
subst 24861 24677 24674 25125 25127
subst 24683 24843 24684 24860 25128
subst 24683 24684 24675 24842 25129
subst 24682 24678 24675 25130 25127
+ 51 302
+ 51 24863
* 25132 25133
+ 51 4936
+ 51 24867
* 25135 25136
= 25137 1
+ 1 24872
+ 51 25139
+ 25133 25140
+ 5 24874
+ 51 25142
+ 25136 25143
= 25144 1
+ 24863 25140
+ 51 25146
+ 24867 25143
+ 51 25148
= 25149 302
= 25148 1
+ 24659 25140
+ 1 25152
+ 410 25143
+ 5 25154
= 25155 8
= 25154 1
+ 24659 25139
+ 51 25158
+ 410 25142
+ 51 25160
= 25161 302
= 25160 1
spec 24896 24872 24897
subst 25163 24890 24672 24901 25164
refl 25159
law 25166
subst 25162 25158 24672 25165 25167
spec 24732 25139 24739
subst 25157 25159 24700 25168 25169
refl 25153
law 25171
subst 25156 25152 24700 25170 25172
spec 24903 25140 24904
subst 25151 25153 24701 25173 25174
subst 25151 24701 24674 24702 25175
refl 25147
law 25177
subst 25150 25146 24674 25176 25178
+ 25136 1
+ 51 24902
= 25180 25181
spec 10040 24863 10041
spec 25182 25140 25183
subst 25145 25147 24675 25179 25184
* 51 25133
* 302 25133
+ 25186 25187
* 51 25136
* 4936 25136
+ 25189 25190
= 25191 1
+ 25133 25187
+ 25136 25190
= 25194 25180
= 25190 1
+ 1 24668
+ 25133 25197
+ 5 24685
+ 25136 25199
= 25200 1
+ 24863 25197
+ 51 25202
+ 24867 25199
+ 51 25204
= 25205 302
= 25204 1
+ 24659 25197
+ 1 25208
+ 410 25199
+ 5 25210
= 25211 8
spec 24896 24668 24897
refl 25209
law 25214
subst 25212 25208 24872 25213 25215
spec 24903 25197 24904
subst 25207 25209 25139 25216 25217
refl 25203
law 25219
subst 25206 25202 25139 25218 25220
spec 25182 25197 25183
subst 25201 25203 25140 25221 25222
* 1 25133
+ 25186 25224
* 5 25136
+ 25189 25226
= 25227 1
+ 25133 25224
+ 25136 25226
= 25230 25180
= 25226 1
+ 52 24945
+ 4831 24947
= 25234 1
+ 1 24945
+ 5 24947
= 25237 8
refl 25236
law 25239
subst 25238 24945 24668 24954 25240
+ 1 24947
= 25234 25242
refl 25233
law 25244
subst 25243 52 1 5148 25245
subst 25235 25236 25197 25241 25246
spec 5154 24863 5156
subst 25232 25233 25197 25247 25248
refl 25229
law 25250
subst 25231 25224 25197 25249 25251
+ 1 25226
= 25227 25253
= 25189 1
+ 23515 24986
+ 23515 24988
= 25257 1
+ 51 24986
+ 51 24988
= 25260 302
refl 25259
law 25262
subst 25261 24986 24863 25015 25263
= 25257 25019
refl 25256
law 25266
subst 25265 23515 51 23530 25267
subst 25258 25259 25133 25264 25268
spec 23537 24863 23538
subst 25255 25256 25133 25269 25270
refl 25225
law 25272
subst 25254 25186 25133 25271 25273
subst 25228 25229 25198 25252 25274
spec 4939 25133 25042
subst 25196 25225 25198 25275 25276
subst 25196 25198 25140 25223 25277
refl 25193
law 25279
subst 25195 25187 25140 25278 25280
+ 1 25190
= 25191 25282
refl 25188
law 25284
subst 25283 25186 25133 25271 25285
subst 25192 25193 25141 25281 25286
* 25135 1
+ 55 4937
= 25288 25289
spec 4940 302 4941
spec 25290 25133 25291
subst 25138 25188 25141 25287 25292
subst 25138 25141 24675 25185 25293
* 193 1
s 25295
* 25132 25296
* 25135 24665
= 25298 25288
= 24665 1
+ 24863 51
+ 24867 51
= 25302 1
+ 51 24659
+ 1 25304
spec 8024 24659 8026
+ 24659 51
+ 1 25307
+ 410 51
+ 5 25309
= 25310 8
= 24730 25067
spec 15 24659 2990
spec 25312 51 25313
refl 25308
law 25315
subst 25311 25307 25304 25314 25316
spec 24903 51 24904
subst 25303 25308 25305 25317 25318
subst 25303 25305 25133 25306 25319
s 24863
= 1 25302
+ 24863 0
s 25323
+ 24867 0
s 25325
= 25326 193
add0 24863
law 25328
refl 25324
law 25330
subst 25327 25323 24863 25329 25331
addS 24863 0
law 25333
subst 25303 25324 25321 25332 25334
refl 25301
law 25336
subst 25322 25301 25321 25335 25337
= 24665 193
= 24664 1
* 302 1
* 4936 5
= 25342 1
+ 55 24659
+ 233 410
= 25345 25067
refl 25344
law 25347
subst 25346 55 1 15696 25348
spec 4939 1 25042
subst 25343 25344 24863 25349 25350
= 24664 64
refl 25295
law 25353
subst 25352 193 302 23988 25354
subst 25340 25341 24863 25351 25355
refl 25296
law 25357
subst 25339 25295 24863 25356 25358
subst 25300 25321 25301 25338 25359
subst 25300 25301 25133 25320 25360
refl 25297
law 25362
subst 25299 25296 25133 25361 25363
* 1 24665
= 24666 25365
s 193
= 18594 1
+ 302 51
+ 4936 51
= 25370 1
+ 51 23969
+ 51 23943
= 25373 302
refl 25372
law 25375
subst 25374 23969 302 23971 25376
spec 10039 51 23965
subst 25371 25372 25132 25377 25378
s 302
= 1 25370
+ 302 0
s 25382
+ 4936 0
s 25384
= 25385 193
add0 302
law 25387
refl 25383
law 25389
subst 25386 25382 302 25388 25390
addS 302 0
law 25392
subst 25371 25383 25380 25391 25393
refl 25369
law 25395
subst 25381 25369 25380 25394 25396
= 18594 193
refl 25367
law 25399
subst 25398 193 302 23988 25400
subst 25368 25380 25369 25397 25401
subst 25368 25369 25132 25379 25402
* 25367 25296
refl 25404
law 25405
subst 25366 25367 25132 25403 25406
subst 24667 25297 25134 25364 25407
subst 24667 25134 24675 25294 25408
subst 24667 24675 24678 25131 25409
subst 24662 193 5 24663 25410
mp 24655 24656 25411
intro 25412
mp 24652 2990 25413
intro 25414
gen 25415
mp 196 24646 25416
intro 25417
dne 25418
intro 25419
gen 25420
mp 418 24644 25421
intro 25422
spec 8724 1 8725
mp 315 25424 2990
mp 8722 25425 11530
intro 25426
mp 192 11542 25427
intro 25428
gen 25429
mp 409 25423 25430
intro 25431
imp 396 89
all 25433
= 20252 17
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 687 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
* 193 5
spec 386 25445 2990
spec 25444 17 25446
imp 695 89
all 25448
imp 25449 89
spec 25448 1 2990
imp 20259 695
* 452 1
+ 25453 5
= 25454 583
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
imp 18091 25459
imp 25460 89
imp 25461 18100
all 25462
= 389 590
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 257 25468
imp 25469 89
= 590 259
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
imp 257 25475
imp 25476 89
imp 25470 25477
all 25478
all 25479
spec 400 112 2990
spec 25480 17 25481
spec 25463 5 25482
spec 25452 1 25483
mp 396 25484 2990
mp 266 25451 25485
intro 25486
mp 25450 2990 25487
intro 25488
gen 25489
mp 25434 25447 25490
intro 25491
dne 25492
gen 25493
gen 25494
gen 25495
mp 407 25432 25496
intro 25497
mp 395 2990 20398
intro 25499
dne 25500
mp 257 2990 25501
mp 393 2990 2990
intro 25503
intro 25504
mp 395 2990 25505
intro 25506
dne 25507
spec 535 1 2990
= 1 20411
subst 25510 389 127 2990 20419
subst 4356 389 259 20420 25511
mp 260 25509 25512
intro 25513
mp 537 2990 25514
intro 25515
gen 25516
mp 392 25508 25517
intro 25518
dne 25519
mp 263 25502 25520
intro 25521
intro 25522
gen 25523
gen 25524
gen 25525
gen 25526
mp 401 25498 25527
intro 25528
= 375 168
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 373 25534
imp 25535 89
imp 25536 89
all 25537
imp 25538 89
imp 385 25539
all 25540
= 7 168
imp 25542 89
all 25543
imp 25544 89
+ 1403 5
= 25546 0
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 25545 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
ind 385
+ 58 0
= 25558 0
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
imp 306 25563
imp 25564 89
spec 25554 0 2990
mp 306 2990 23913
* 193 0
+ 25568 0
= 25569 0
spec 25560 0 2990
* 6 0
+ 25572 0
= 25573 1
mul0 193
law 25575
add0 25568
law 25577
subst 25574 25568 0 25576 25578
mp 25570 25571 25579
intro 25580
mp 25562 25567 25581
intro 25582
mp 25565 25566 25583
intro 25584
mp 25556 25557 25585
+ 642 5
= 25587 369
imp 25588 89
all 25589
imp 25590 89
imp 25591 89
imp 12606 25592
imp 25593 89
imp 25594 89
all 25595
imp 25596 89
mp 379 2990 2990
intro 25598
intro 25599
mp 381 2990 25600
intro 25601
dne 25602
+ 13476 5
= 25604 632
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
imp 23128 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
= 6 369
imp 25615 89
= 12040 632
imp 25617 89
all 25618
imp 25619 89
+ 642 168
= 25621 369
imp 25622 89
all 25623
imp 25624 89
imp 25625 89
imp 25620 25626
imp 25627 89
spec 25612 6 2990
imp 23942 89
imp 25630 12110
imp 17148 25631
spec 210 6 2990
spec 25632 369 25633
mp 19605 25634 2990
mp 25616 25635 2990
mp 25620 2990 25636
+ 374 6
= 25638 168
spec 25623 1 2990
+ 639 168
= 25641 1
s 375
s 20441
= 25644 193
refl 25643
law 25646
subst 25645 375 17 2990 25647
addS 374 5
law 25649
subst 25642 25643 168 25648 25650
mp 25639 25640 25651
intro 25652
mp 25625 25637 25653
intro 25654
mp 25628 25629 25655
intro 25656
mp 25614 2990 25657
intro 25658
+ 642 0
= 25660 369
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 13339 25665
imp 25666 89
spec 25612 0 2990
spec 306 112 2990
mp 13339 2990 25669
* 369 193
+ 25671 0
= 25672 168
spec 25662 193 2990
+ 20844 0
= 25675 1
+ 374 369
= 20689 1
+ 64 1
+ 64 168
= 25679 25680
= 1 168
refl 6
law 25683
subst 25682 6 369 2990 25684
subst 6158 369 6 25685 6181
+ 58 6
refl 25687
law 25688
subst 25681 6 369 25686 25689
subst 25678 25638 168 25651 25690
mulS 369 1
law 25692
add0 25671
law 25694
subst 25676 25671 25677 25693 25695
subst 25676 25677 168 25691 25696
mp 25673 25674 25697
intro 25698
mp 25664 25670 25699
intro 25700
mp 25667 25668 25701
intro 25702
mp 25614 2990 25703
intro 25704
mp 25616 25659 25705
intro 25706
dne 25707
mp 25614 2990 25708
intro 25709
gen 25710
mp 378 25603 25711
intro 25712
dne 25713
intro 25714
mp 381 2990 20580
intro 25716
dne 25717
mp 373 25715 25718
mp 25597 2990 25719
intro 25720
gen 25721
mp 384 2990 25722
intro 25723
dne 25724
intro 25725
gen 25726
mp 25541 25586 25727
gen 25728
mp 387 25529 25729
intro 25730
imp 12115 354
imp 315 25732
all 25733
imp 25734 358
imp 25735 89
imp 25736 89
imp 315 25737
imp 25738 89
imp 25739 89
all 25740
imp 25741 89
imp 366 25742
all 25743
imp 11463 354
imp 315 25745
all 25746
imp 25747 200
imp 25748 89
imp 25749 89
imp 315 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
ind 366
= 59 168
imp 25757 89
all 25758
imp 25759 89
imp 11463 25760
imp 315 25761
all 25762
imp 102 89
imp 25763 25764
imp 25765 89
imp 25766 89
imp 306 25767
imp 25768 89
spec 25753 193 2990
= 302 0
imp 25771 89
all 25772
imp 25773 89
spec 181 0 2990
imp 108 315
imp 311 25776
all 25777
spec 125 51 2990
spec 25778 1 25779
spec 25777 0 25780
mp 315 25781 2990
mp 11463 25782 2990
mp 25774 25775 25783
intro 25784
dne 25785
intro 25786
intro 25787
gen 25788
mp 25763 2990 25789
mp 102 25790 20234
intro 25791
mp 25766 25567 25792
intro 25793
mp 25769 25770 25794
intro 25795
mp 25755 25756 25796
= 8 632
imp 25798 89
all 25799
imp 25800 89
imp 25801 354
imp 315 25802
all 25803
imp 706 89
imp 25804 25805
imp 25806 89
imp 25807 89
imp 315 25808
imp 25809 89
imp 25810 89
all 25811
imp 25812 89
* 5 168
= 302 25814
imp 25815 89
all 25816
imp 25817 89
= 59 7856
imp 25819 89
all 25820
imp 25821 89
imp 12115 25822
imp 315 25823
all 25824
= 113 25814
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
imp 25825 25830
imp 25831 89
imp 25832 89
imp 25818 25833
imp 25834 89
spec 25811 25109 2990
= 302 168
imp 25837 89
all 25838
imp 25839 89
spec 322 1 2990
spec 321 6 25841
mp 315 25842 2990
spec 306 5 2990
mp 25840 25843 25844
mp 25818 2990 25845
imp 25682 89
= 70 112
imp 25848 89
all 25849
imp 25850 89
= 70 148
imp 25852 89
all 25853
imp 25854 89
imp 25851 25855
spec 335 1 2990
spec 334 5 25857
spec 25856 168 25858
imp 434 487
imp 315 25860
spec 25861 1 2990
mp 315 25862 2990
spec 337 17 23250
spec 209 168 20932
mp 12115 25865 2990
mp 25847 25866 2990
mp 373 25864 25867
mp 350 25863 25868
mp 354 25859 25869
mp 25822 2990 25870
intro 25871
= 64 25814
spec 25820 5 2990
= 4995 7856
subst 3701 1 168 2990 4197
= 374 5843
spec 66 168 2990
spec 25877 5 25878
subst 25875 168 1 25876 25879
mp 25873 25874 25880
intro 25881
mp 25822 2990 25882
intro 25883
mp 25847 25872 25884
intro 25885
dne 25886
intro 25887
intro 25888
gen 25889
mp 25825 2990 25890
= 8 25814
imp 25892 89
all 25893
imp 25894 89
spec 19398 1 19399
spec 21087 25109 25896
mp 121 25897 2990
spec 345 1 2990
spec 344 6 25899
mp 25840 25900 25844
mp 25895 25898 25901
mp 25829 25891 25902
intro 25903
mp 25832 25846 25904
intro 25905
mp 25835 25836 25906
intro 25907
intro 25908
mp 121 2990 2990
intro 25910
intro 25911
mp 359 2990 25912
intro 25913
dne 25914
mp 121 25909 25915
intro 25916
mp 357 2990 2990
intro 25918
intro 25919
mp 359 2990 25920
intro 25921
dne 25922
mp 357 25917 25923
intro 25924
mp 360 2990 2990
intro 25926
intro 25927
mp 362 2990 25928
intro 25929
dne 25930
mp 360 25925 25931
intro 25932
mp 362 2990 19566
intro 25934
dne 25935
mp 315 25933 25936
intro 25937
mp 363 25938 2990
mp 25813 2990 25939
intro 25940
gen 25941
mp 365 2990 25942
intro 25943
dne 25944
intro 25945
gen 25946
mp 25744 25797 25947
gen 25948
mp 368 25731 25949
intro 25950
+ 4833 1
= 25952 69
imp 25953 89
all 25954
imp 25955 89
= 25 4833
imp 25957 89
all 25958
imp 25959 89
= 113 7928
imp 25961 89
all 25962
imp 25963 89
+ 7928 1
= 25965 5
imp 25966 89
all 25967
imp 25968 89
imp 25969 121
imp 25964 25970
spec 21088 4831 21089
spec 25971 59 25972
= 5 4831
spec 20939 4831 20940
= 1 4833
refl 4831
law 25977
subst 25976 4831 5 4837 25978
mp 25974 25975 25979
mp 25960 25973 25980
= 25965 148
imp 25982 89
all 25983
imp 25984 89
imp 315 25985
imp 12346 25986
= 147 4793
imp 25988 89
all 25989
imp 25990 89
imp 108 25991
imp 12402 25992
all 25993
= 2245 112
imp 25995 89
all 25996
imp 25997 89
+ 5313 1
= 25999 148
imp 26000 89
all 26001
imp 26002 89
imp 108 26003
imp 25998 26004
all 26005
all 26006
spec 157 5 2990
spec 26007 5 26008
spec 25994 51 26009
spec 25987 1 26010
mp 12731 26011 19599
mp 315 26012 2990
mp 25956 25981 26013
intro 26014
gen 26015
gen 26016
mp 346 25951 26017
intro 26018
+ 2525 1
= 26020 23943
imp 26021 89
all 26022
imp 26023 89
= 14163 18
imp 26025 89
all 26026
imp 26027 89
imp 26028 21085
all 26029
spec 166 5 2990
spec 26030 1 26031
spec 164 51 26032
= 169 23943
imp 26034 89
all 26035
imp 26036 89
= 26020 168
imp 26038 89
all 26039
imp 26040 89
= 2421 369
imp 26042 89
all 26043
imp 26044 89
= 2421 5
imp 26046 89
all 26047
imp 26048 89
imp 17148 26049
imp 26045 26050
= 6126 17
imp 26052 89
all 26053
imp 26054 89
imp 108 6130
imp 26055 26056
all 26057
spec 125 23943 2990
spec 26058 6 26059
spec 26051 23969 26060
= 23943 6
imp 23946 26049
spec 110 23943 2990
spec 26063 6 26064
subst 25682 6 4936 23958 25684
subst 23946 4936 6 26066 23944
mp 26062 26065 26067
mp 26041 26061 26068
= 7 23943
imp 26070 89
all 26071
imp 26072 89
= 736 168
imp 26074 89
all 26075
imp 26076 89
imp 186 17148
imp 26077 26078
spec 17153 193 17154
spec 26079 23969 26080
mp 173 26081 2990
= 193 23969
imp 23968 186
spec 110 193 2990
spec 26084 23969 26085
subst 23972 23969 302 23971 23986
subst 23968 302 23969 26087 23988
mp 26083 26086 26088
mp 26073 26082 26089
mp 26037 26069 26090
mp 26024 26033 26091
intro 26092
gen 26093
gen 26094
mp 339 26019 26095
intro 26096
= 3815 419
imp 26098 89
all 26099
imp 26100 89
* 112 64
= 26102 69
spec 26099 64 2990
= 6706 1
* 324 5
= 6723 4995
refl 26106
law 26108
subst 26107 324 17 2990 26109
= 1 6723
spec 15052 1 15053
spec 4796 5 26112
subst 26111 26106 26102 26113 26109
subst 26105 26106 69 26110 26114
mp 26103 26104 26115
intro 26116
mp 26101 2990 26117
intro 26118
gen 26119
mp 327 2990 26120
intro 26121
dne 26122
intro 26123
gen 26124
gen 26125
gen 26126
mp 336 26097 26127
intro 26128
+ 23515 1
= 26130 69
imp 26131 89
all 26132
imp 26133 89
= 302 23515
imp 26135 89
all 26136
imp 26137 89
= 26130 5
imp 26139 89
all 26140
imp 26141 89
imp 26142 315
imp 26138 26143
spec 25778 23515 25779
spec 26144 59 26145
= 51 23515
= 51 1
imp 26148 315
spec 110 51 2990
spec 26149 23515 26150
= 1 23515
refl 23515
law 26153
subst 26152 23515 51 23530 26154
mp 26147 26151 26155
mp 26138 26146 26156
= 26130 148
imp 26158 89
all 26159
imp 26160 89
imp 315 26161
imp 564 26162
= 21145 4793
imp 26164 89
all 26165
imp 26166 89
imp 108 26167
imp 430 26168
all 26169
spec 21160 5 21161
spec 26170 51 26171
spec 26163 1 26172
mp 311 26173 2990
mp 315 26174 2990
mp 26134 26157 26175
intro 26176
intro 26177
gen 26178
gen 26179
mp 323 26129 26180
intro 26181
imp 97 306
spec 175 0 2990
spec 26183 1 26184
mp 97 26185 11494
gen 26186
mp 307 26182 26187
intro 26188
= 51 240
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
imp 238 26194
imp 26195 89
= 51 259
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 257 26201
imp 26202 89
= 51 278
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
imp 276 26208
imp 26209 89
imp 26203 26210
imp 251 26211
all 26212
all 26213
imp 26196 89
imp 26214 26215
imp 26216 89
imp 26217 89
imp 26196 26218
imp 26219 89
imp 26220 89
all 26221
imp 26222 89
spec 299 51 2990
s 23515
= 232 26225
imp 26226 89
all 26227
imp 26228 89
* 1 26225
+ 26230 51
= 51 26231
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
imp 26229 26236
imp 26237 89
* 168 51
s 26239
= 7 26240
imp 26241 89
all 26242
imp 26243 89
* 1 26240
+ 26245 5
= 51 26246
imp 26247 89
all 26248
imp 26249 89
imp 26250 89
imp 26244 26251
imp 26252 89
* 270 51
s 26254
= 269 26255
imp 26256 89
all 26257
imp 26258 89
* 1 26255
+ 26260 267
= 51 26261
imp 26262 89
all 26263
imp 26264 89
imp 26265 89
imp 26259 26266
imp 26267 89
imp 26253 26268
imp 251 26269
all 26270
all 26271
imp 26238 89
imp 26272 26273
imp 26274 89
imp 26275 89
imp 26238 26276
imp 26277 89
spec 26221 51 2990
+ 231 0
= 26280 26225
spec 26227 0 2990
= 26280 1
+ 51 51
= 1 26225
= 26225 1
= 1 26284
= 26284 1
+ 51 0
s 26289
= 26290 193
refl 26290
law 26292
subst 26291 26289 51 12614 26293
addS 51 0
law 26295
subst 26288 26290 231 26294 26296
refl 26284
law 26298
subst 26287 26284 231 26297 26299
= 26225 193
refl 26225
law 26302
subst 26301 23515 51 23530 26303
subst 26286 231 26284 26300 26304
subst 26285 26225 26284 26305 26303
+ 26284 0
add0 26284
law 26308
= 26280 23974
refl 26280
law 26311
subst 26310 231 26284 26300 26312
subst 26283 26307 26284 26309 26313
subst 26283 26284 26225 26306 26314
mp 26281 26282 26315
intro 26316
mp 26229 2990 26317
* 0 26225
+ 26319 51
= 51 26320
spec 26233 0 2990
= 1 26320
= 26320 1
+ 0 51
spec 3 51 2990
= 26320 23969
= 26319 1
* 0 26284
spec 49 26284 2990
= 26319 48
refl 26319
law 26332
subst 26331 26225 26284 26305 26333
subst 26328 26329 0 26330 26334
refl 26320
law 26336
subst 26327 26319 0 26335 26337
subst 26324 26325 51 26326 26338
subst 26323 26320 51 26339 26337
mp 26321 26322 26340
intro 26341
mp 26235 26318 26342
intro 26343
mp 26238 2990 26344
mp 26272 2990 19648
mp 26238 26346 26344
intro 26347
mp 26275 26345 26348
intro 26349
mp 26278 26279 26350
intro 26351
mp 26223 26224 26352
intro 26353
mp 301 26189 26354
intro 26355
imp 117 89
= 221 220
* 112 193
= 220 26359
imp 26360 12155
imp 1770 26361
= 26359 221
= 112 5
imp 26363 26364
imp 21085 26365
all 26366
spec 226 5 2990
spec 26367 17 26368
spec 26362 1 26369
imp 25805 434
spec 206 17 2990
spec 26371 5 26372
mp 26357 26373 2990
mp 446 26370 26374
* 112 6
= 1 26376
refl 220
law 26378
subst 26377 220 221 2990 26379
mp 26358 26375 26380
subst 8601 5 17 26381 8632
mp 37 2990 26382
intro 26383
= 26359 220
imp 26385 12153
imp 132 26386
* 127 193
= 26388 221
= 127 5
imp 26389 26390
imp 19395 26391
all 26392
spec 226 17 2990
spec 26393 5 26394
spec 26387 1 26395
mp 117 26396 2990
mp 222 26397 2990
mp 37 2990 26398
intro 26399
mp 26357 26384 26400
intro 26401
dne 26402
intro 26403
gen 26404
gen 26405
gen 26406
mp 230 26356 26407
intro 26408
= 25109 0
= 127 128
= 1 6165
refl 5801
law 26413
subst 26412 5801 112 6169 26414
subst 26411 0 1 11530 26415
subst 13011 113 17 2990 26416
intro 26417
= 25679 0
= 15296 0
imp 26420 191
spec 218 64 2990
spec 26421 1 26422
+ 4743 5
= 26424 1
= 1 25814
mulS 1 5
law 26427
refl 25109
law 26429
subst 26426 25109 25679 26428 26430
subst 26425 25109 0 2990 26431
mp 26419 26423 26432
mp 191 26418 26433
intro 26434
+ 26376 25109
+ 26376 0
= 26436 26437
+ 1 25814
= 26439 23974
= 25814 0
imp 26440 26441
+ 1 7856
= 26443 13
= 7856 5
imp 26444 26445
all 26446
spec 46 25109 2990
spec 26447 0 26448
spec 26442 26376 26449
* 127 168
+ 26451 25814
= 26452 1
* 113 6
* 5299 168
= 26455 1
* 17 6
* 112 168
= 26458 1
+ 26451 0
= 1 26460
add0 26376
law 26462
refl 26437
law 26464
subst 26461 26437 26376 26463 26465
= 1 26451
refl 26376
law 26468
subst 26467 26376 26457 2990 26469
subst 26459 26376 26437 26466 26470
= 26455 2179
refl 26454
law 26473
subst 26472 113 17 2990 26474
subst 26456 26457 26437 26471 26475
+ 5213 112
+ 64 26477
+ 1 26478
= 1 26455
* 5786 4936
* 7960 5771
= 26482 1
+ 1 64
+ 26484 26477
+ 24199 1
+ 5 15296
= 26486 26487
spec 22 64 8036
spec 26488 26477 26489
* 1 4936
* 112 4936
+ 26491 26492
* 5 5771
* 127 5771
+ 26494 26495
= 26496 1
+ 26484 26492
+ 24199 26495
= 26499 26486
= 26495 1
+ 112 5213
spec 6161 5213 6162
+ 7928 148
* 127 51
+ 26505 146
= 26506 1
+ 112 148
+ 127 146
= 26509 128
refl 26508
law 26511
subst 26510 148 5213 6203 26512
= 26506 6207
spec 53 112 2990
refl 26504
law 26516
subst 26514 7928 112 26515 26517
subst 26507 26508 26502 26513 26518
* 127 302
+ 26505 3815
= 26520 26521
spec 24276 51 24277
spec 26522 5 26523
subst 26501 26504 26502 26519 26524
subst 26501 26502 26477 26503 26525
refl 26498
law 26527
subst 26500 26492 26477 26526 26528
+ 1 26495
= 26496 26530
= 26494 1
+ 52 64
+ 4831 4743
+ 1 4743
= 26534 26535
refl 26533
law 26537
subst 26536 52 1 5148 26538
spec 5154 5 5156
subst 26532 26533 26484 26539 26540
refl 26493
law 26542
subst 26531 26491 26484 26541 26543
subst 26497 26498 26485 26529 26544
spec 7994 4936 7996
subst 26483 26493 26485 26545 26546
subst 26483 26485 26479 26490 26547
* 5786 6
* 7960 168
= 26550 7992
refl 26549
law 26552
subst 26551 6 4936 23958 26553
subst 26472 113 5786 8060 26474
subst 26456 26549 26481 26554 26555
subst 26456 26481 26479 26548 26556
subst 26480 26454 26479 26557 26474
+ 26477 26484
+ 6686 127
+ 26560 24199
= 26561 1
+ 64 112
+ 1 26563
+ 5213 26564
+ 4743 127
+ 5 26566
+ 6686 26567
= 26568 1
+ 5213 26563
+ 1 26570
+ 6686 26566
+ 5 26572
= 26573 8
+ 6686 15296
+ 4743 8501
= 26575 26576
spec 24379 64 24380
spec 26577 112 26578
refl 26571
law 26580
subst 26574 26570 26478 26579 26581
spec 24379 1 24380
spec 23402 26563 26583
subst 26569 26571 26479 26582 26584
+ 112 26484
+ 5213 26586
+ 127 24199
+ 6686 26588
= 26589 8501
= 26588 1
+ 112 64
+ 1 26592
+ 127 4743
+ 5 26594
= 26595 8
spec 6161 64 6162
refl 26593
law 26598
subst 26596 26592 26563 26597 26599
spec 7971 64 21969
subst 26591 26593 26564 26600 26601
refl 26587
law 26603
subst 26590 26586 26564 26602 26604
+ 26560 1
+ 6686 128
= 26606 26607
+ 14565 5
+ 26609 1
= 26610 24375
all 26611
spec 23 5213 2990
spec 26612 112 26613
spec 26608 26484 26614
subst 26562 26587 26565 26605 26615
subst 26562 26565 26479 26585 26616
+ 26477 25109
+ 26560 25814
= 26619 26606
= 25814 1
= 25814 59
subst 26622 6 4936 23958 26430
subst 26621 26491 26484 26541 26623
refl 26618
law 26625
subst 26620 25109 26484 26624 26626
= 26452 26439
= 26451 1
= 26451 3815
subst 26630 6 4936 23958 26469
subst 26629 26492 26477 26526 26631
refl 26436
law 26633
subst 26628 26376 26477 26632 26634
subst 26453 26618 26559 26627 26635
subst 26453 26559 26479 26617 26636
subst 26453 26479 26454 26558 26637
subst 26453 26454 26437 26476 26638
mp 26438 26450 26639
mp 26410 26435 26640
mp 12153 2990 26641
intro 26642
gen 26643
mp 116 2990 26644
intro 26645
dne 26646
intro 26647
intro 26648
gen 26649
gen 26650
gen 26651
mp 227 26409 26652
intro 26653
+ 5 193
= 26655 0
= 193 0
imp 26656 26657
imp 217 26658
all 26659
= 23974 0
imp 26661 890
ind 217
mp 26662 26663 17954
= 9 0
nz 8
law 26666
s 18
= 26668 1
+ 17 6
= 1 26670
addS 5 1
law 26672
refl 26655
law 26674
subst 26671 26655 9 26673 26675
subst 26669 26655 0 2990 26676
mp 26665 26667 26677
intro 26678
dne 26679
intro 26680
intro 26681
gen 26682
mp 26660 26664 26683
gen 26684
mp 219 26654 26685
intro 26686
spec 18575 1 18576
mp 108 26688 2990
mp 187 26689 2990
mp 186 17960 26690
mp 204 26691 2990
mp 12726 17956 26692
intro 26693
dne 26694
intro 26695
intro 26696
gen 26697
gen 26698
mp 215 26687 26699
intro 26700
spec 1763 1 2990
= 12172 1
= 1 133
refl 135
law 26705
subst 26704 135 17 2990 26706
subst 8585 17 135 26707 8597
= 12172 128
+ 112 193
+ 127 6
= 1 26711
= 26711 1
+ 112 302
+ 127 4936
= 26715 1
+ 51 113
+ 51 5299
= 26718 302
refl 26717
law 26720
subst 26719 113 5786 8060 26721
+ 127 302
+ 51 128
= 26723 26724
spec 21961 51 21962
spec 26725 1 26726
subst 26716 26717 7958 26722 26727
= 26711 128
refl 26710
law 26730
subst 26729 193 302 23988 26731
subst 26713 26714 7958 26728 26732
subst 26712 26710 7958 26733 26731
+ 5773 1
+ 6191 5
= 26736 1
+ 6191 1
= 26738 26724
spec 10040 112 10041
spec 26739 1 26740
subst 26737 26717 7958 26722 26741
= 12172 13
refl 736
law 26744
subst 26743 369 5773 6179 26745
subst 26703 26735 7958 26742 26746
subst 26703 7958 26710 26734 26747
subst 26709 193 5 24663 26748
subst 26703 135 17 26708 26749
mp 1728 26702 26750
intro 26751
mp 1765 2990 26752
intro 26753
gen 26754
mp 196 11543 26755
intro 26756
dne 26757
mp 1731 2990 26758
intro 26759
= 112 113
= 1 5801
refl 5799
law 26763
subst 26762 5799 17 5805 26764
subst 26761 0 1 11530 26765
subst 12157 25 5 2990 26766
mp 37 2990 26767
intro 26768
dne 26769
mp 1731 2990 26770
intro 26771
mp 192 26760 26772
intro 26773
dne 26774
mp 1731 2990 26775
intro 26776
gen 26777
mp 107 2990 26778
intro 26779
dne 26780
intro 26781
intro 26782
gen 26783
gen 26784
mp 211 26701 26785
intro 26786
imp 1314 12049
all 26788
imp 206 26789
all 26790
imp 97 89
imp 26792 11463
all 26793
ind 206
mp 97 2990 11494
intro 26796
dne 26797
intro 26798
gen 26799
mp 26794 26795 26800
spec 175 1 2990
spec 174 17 26802
spec 26371 1 2990
= 633 6
imp 26805 89
all 26806
imp 26807 89
imp 706 26808
spec 175 17 2990
spec 26809 1 26810
mp 121 26811 2990
subst 12162 193 5 24663 26812
mp 1731 2990 26813
intro 26814
mp 358 26804 26815
mp 350 26803 26816
subst 25801 193 5 24663 26817
mp 11351 2990 26818
intro 26819
gen 26820
mp 196 11543 26821
intro 26822
dne 26823
mp 12049 2990 26824
intro 26825
spec 97 6 2990
subst 12115 0 1 11530 26827
mp 12049 2990 26828
intro 26829
mp 192 26826 26830
intro 26831
dne 26832
intro 26833
gen 26834
intro 26835
gen 26836
mp 26791 26801 26837
mp 207 26787 26838
intro 26839
imp 26657 89
= 6 193
imp 26842 89
all 26843
imp 26844 89
imp 26841 26845
imp 198 26846
all 26847
imp 890 89
= 0 193
imp 26850 89
all 26851
imp 26852 89
imp 26849 26853
ind 198
mp 890 2990 11497
intro 26856
dne 26857
intro 26858
mp 26854 26855 26859
= 193 193
spec 26843 1 2990
refl 193
law 26863
mp 26861 26862 26864
intro 26865
intro 26866
intro 26867
gen 26868
mp 26848 26860 26869
mp 199 26840 26870
intro 26871
spec 110 1 2990
spec 109 5 26873
subst 8601 5 1 2990 8632
mp 3701 26874 26875
mp 204 17961 26876
mp 12726 17956 26877
intro 26878
intro 26879
gen 26880
gen 26881
mp 190 26872 26882
intro 26883
nz 1
law 26885
= 26655 12759
+ 1 6
= 26888 23974
= 6 0
imp 26889 26890
+ 1 168
= 26892 13
= 168 5
imp 26893 26894
all 26895
spec 46 193 2990
spec 26896 0 26897
spec 26891 5 26898
= 26670 1
= 1 5799
refl 12759
law 26902
subst 26901 12759 5 12967 26903
subst 23927 5 12759 26904 2990
+ 17 4936
= 26906 1
+ 17 302
= 26908 23936
spec 21806 51 21807
spec 26909 1 26910
subst 26907 8023 23924 23934 26911
= 26670 25
subst 26913 193 302 23988 26675
subst 26900 8022 23924 26912 26914
subst 26900 23924 7 23963 26915
subst 26900 7 12759 26905 26916
mp 26887 26899 26917
mp 26657 26886 26918
mp 89 2990 26919
intro 26920
gen 26921
mp 179 2990 26922
intro 26923
dne 26924
intro 26925
gen 26926
mp 182 26884 26927
intro 26928
spec 26075 1 2990
+ 369 5
= 26931 193
= 1 135
refl 25
law 26934
subst 26933 25 5 2990 26935
subst 8601 5 25 26936 8632
= 26931 1
+ 51 42
s 25
s 135
= 1 26941
= 26941 1
+ 42 51
+ 5 112
+ 26945 51
= 26946 1
+ 1 5771
spec 8024 17 8026
+ 1 2525
+ 5 2415
= 26951 8
refl 26950
law 26953
subst 26952 2525 5771 5789 26954
+ 26945 1
= 26956 21804
spec 22 17 8036
spec 26957 51 26958
subst 26947 26950 26948 26955 26959
subst 26947 26948 26939 26949 26960
s 42
= 1 26946
+ 42 0
s 26964
+ 26945 0
s 26966
= 26967 193
add0 42
law 26969
refl 26965
law 26971
subst 26968 26964 42 26970 26972
addS 42 0
law 26974
subst 26947 26965 26962 26973 26975
refl 26944
law 26977
subst 26963 26944 26962 26976 26978
= 26941 193
spec 5787 1 5788
refl 26940
law 26982
subst 26980 25 42 26981 26983
subst 26943 26962 26944 26979 26984
subst 26943 26944 26939 26961 26985
subst 26942 26940 26939 26986 26983
+ 5773 5
= 26988 1
+ 51 135
= 26990 302
refl 23936
law 26992
subst 26991 25 42 26981 26993
= 26735 26717
spec 10040 17 10041
spec 26995 1 26996
subst 26989 23936 26939 26994 26997
= 26931 13
refl 169
law 27000
subst 26999 168 5771 5815 27001
subst 26938 23935 26939 26998 27002
subst 26938 26939 26940 26987 27003
subst 26932 25 5 26937 27004
mp 170 26930 27005
intro 27006
mp 26077 2990 27007
intro 27008
gen 27009
mp 107 2990 27010
intro 27011
dne 27012
intro 27013
gen 27014
gen 27015
mp 176 26929 27016
intro 27017
spec 130 1 2990
+ 113 5
= 27020 18
= 14163 113
= 5299 112
imp 27022 27023
= 19110 8
= 19109 5
imp 27025 27026
all 27027
spec 40 113 2990
spec 27028 17 27029
spec 27024 5 27030
+ 5299 17
= 27032 1
+ 1 26945
+ 133 5
= 1 27035
= 27035 1
+ 17 127
+ 27038 5
= 27039 1
+ 5 5786
spec 32 112 21822
+ 17 5299
= 27043 25
refl 21804
law 27045
subst 27044 113 5786 8060 27046
+ 27038 1
+ 17 128
= 27048 27049
spec 8506 112 8507
spec 27050 1 27051
subst 27040 21804 27041 27047 27052
subst 27040 27041 27034 27042 27053
= 27035 13
spec 6161 5 6162
refl 159
law 27057
subst 27055 135 26945 27056 27058
subst 27037 26956 27034 27054 27059
subst 27036 159 27034 27060 27058
+ 5786 5
+ 7960 17
= 27063 1
+ 1 135
+ 5 133
= 27066 8
refl 27065
law 27068
subst 27067 135 26945 27056 27069
spec 8035 5 8037
subst 27064 27065 27034 27070 27071
= 27032 42
refl 27020
law 27074
subst 27073 113 5786 8060 27075
subst 27033 27062 27034 27072 27076
subst 27033 27034 159 27061 27077
subst 27033 159 18 2990 27078
mp 27021 27031 27079
mp 114 27019 27080
intro 27081
mp 132 2990 27082
intro 27083
gen 27084
mp 162 2990 27085
intro 27086
dne 27087
intro 27088
gen 27089
gen 27090
gen 27091
mp 167 27018 27092
intro 27093
+ 6710 1
= 27095 146
imp 27096 89
all 27097
imp 27098 89
+ 15057 1
= 27100 6710
imp 27101 89
all 27102
imp 27103 89
+ 5213 3815
+ 6710 27105
= 27106 146
spec 27102 27105 2990
+ 6686 64
+ 15057 27109
= 27110 4782
= 1 21404
refl 546
law 27113
subst 27112 546 127 2990 27114
subst 7885 127 546 27115 7911
* 21404 5
+ 6686 27117
+ 15057 27118
* 21404 1
= 27119 27120
subst 7886 113 17 2990 7908
subst 8585 17 113 27122 8597
= 27119 1
+ 5213 14565
+ 5139 27125
+ 64 27126
* 546 113
* 21404 5299
= 1 27129
= 27129 1
+ 5 435
* 27132 5786
+ 17 583
* 27134 7960
= 27135 1
+ 64 5213
+ 5139 14565
+ 27137 27138
+ 4743 6686
+ 4749 14581
+ 27140 27141
= 27142 1
+ 5213 27138
+ 64 27144
+ 6686 27141
+ 4743 27146
= 27147 15296
+ 6686 21478
+ 4749 8501
= 27149 27150
spec 24379 5139 24380
spec 27151 14565 27152
refl 27145
law 27154
subst 27148 27144 27126 27153 27155
+ 27140 1
= 27157 26576
spec 16151 5213 16152
spec 27158 27138 27159
subst 27143 27145 27127 27156 27160
* 5 5786
* 435 5786
+ 27162 27163
* 17 7960
* 583 7960
+ 27165 27166
= 27167 1
+ 27137 27163
+ 27140 27166
= 27170 27157
= 27166 1
+ 5269 6710
+ 4898 15057
= 27174 1
+ 5139 6710
+ 4749 15057
= 27177 21478
refl 27176
law 27179
subst 27178 6710 14565 15060 27180
+ 1 15057
= 27174 27182
refl 27173
law 27184
subst 27183 5269 5139 5276 27185
subst 27175 27176 27138 27181 27186
* 583 8
+ 4898 5273
= 27188 27189
spec 9009 1 9010
spec 27190 112 27191
subst 27172 27173 27138 27187 27192
refl 27169
law 27194
subst 27171 27163 27138 27193 27195
+ 1 27166
= 27167 27197
= 27165 1
+ 59 5213
+ 69 6686
= 27201 8524
refl 27200
law 27203
subst 27202 59 64 15306 27204
spec 72 112 15680
subst 27199 27200 27137 27205 27206
refl 27164
law 27208
subst 27198 27162 27137 27207 27209
subst 27168 27169 27139 27196 27210
* 27134 1
+ 70 5273
= 27212 27213
spec 8541 435 8542
spec 27214 5786 27215
subst 27136 27164 27139 27211 27216
subst 27136 27139 27127 27161 27217
* 27132 113
* 27134 5299
= 27220 27212
refl 27219
law 27222
subst 27221 113 5786 8060 27223
* 1 5299
= 27129 27225
spec 5161 5 5162
refl 27128
law 27228
subst 27226 546 27132 27227 27229
subst 27131 27219 27133 27224 27230
subst 27131 27133 27127 27218 27231
subst 27130 27128 27127 27232 27229
+ 5139 5213
+ 64 27234
+ 14565 27235
+ 4749 6686
+ 4743 27237
+ 14581 27238
= 27239 1
+ 14565 27234
+ 64 27241
+ 14581 27237
+ 4743 27243
= 27244 15296
= 27243 1
+ 14565 5213
+ 5139 27247
+ 14581 6686
+ 4749 27249
= 27250 21478
+ 14581 1
+ 1 14581
= 27252 27253
spec 15 14565 2990
spec 27254 5213 27255
refl 27248
law 27257
subst 27251 27247 27125 27256 27258
+ 14581 21478
+ 4749 27252
= 27260 27261
+ 8794 8
+ 8794 1
+ 5 27264
= 27263 27265
all 27266
spec 34 14565 2990
spec 27267 5139 27268
spec 27262 5213 27269
subst 27246 27248 27126 27259 27270
refl 27242
law 27272
subst 27245 27241 27126 27271 27273
+ 14581 15296
+ 4743 27252
= 27275 27276
spec 27267 64 27268
spec 27277 27234 27278
subst 27240 27242 27127 27274 27279
* 546 1
+ 5213 27281
+ 14565 27282
+ 14581 27118
= 27284 27252
= 27118 1
+ 64 5139
+ 5213 27287
+ 4743 4749
+ 6686 27289
= 27290 1
+ 5213 5139
+ 64 27292
+ 6686 4749
+ 4743 27294
= 27295 15296
spec 24221 5139 24222
refl 27293
law 27298
subst 27296 27292 27234 27297 27299
spec 26577 5139 26578
subst 27291 27293 27235 27300 27301
= 27118 8501
= 27117 1
* 27132 1
* 27134 5
= 27306 1
+ 59 5269
+ 69 4898
= 27309 1
+ 64 5269
+ 4743 4898
= 27312 15296
refl 27311
law 27314
subst 27313 5269 5139 5276 27315
= 27309 15694
refl 27308
law 27318
subst 27317 59 64 15306 27319
subst 27310 27311 27287 27316 27320
spec 27214 1 27215
subst 27307 27308 27287 27321 27322
= 27117 64
refl 27281
law 27325
subst 27324 546 27132 27227 27326
subst 27304 27305 27287 27323 27327
refl 27282
law 27329
subst 27303 27281 27287 27328 27330
subst 27286 27288 27235 27302 27331
refl 27283
law 27333
subst 27285 27282 27235 27332 27334
+ 1 27118
= 27119 27336
+ 6710 27282
refl 27338
law 27339
subst 27337 6710 14565 15060 27340
subst 27124 27283 27236 27335 27341
subst 27124 27236 27127 27280 27342
subst 27124 27127 27128 27233 27343
subst 27121 113 17 27123 27344
subst 27111 546 127 27116 27345
mp 27107 27108 27346
intro 27347
mp 27104 2990 27348
intro 27349
gen 27350
mp 116 2990 27351
intro 27352
dne 27353
mp 27099 2990 27354
intro 27355
gen 27356
mp 131 2990 27357
intro 27358
dne 27359
intro 27360
intro 27361
gen 27362
gen 27363
gen 27364
gen 27365
mp 158 27094 27366
intro 27367
+ 1033 1
= 27369 133
imp 27370 89
all 27371
imp 27372 89
+ 6757 1
= 27374 1033
imp 27375 89
all 27376
imp 27377 89
+ 1033 8
= 27379 133
spec 27376 8 2990
+ 6757 18
= 27382 5786
+ 21404 1
= 27382 27384
= 27382 1
+ 112 435
+ 5 27387
+ 1 27388
+ 546 113
+ 21404 5299
= 1 27391
= 27391 1
+ 27132 5786
+ 27134 7960
= 27395 1
+ 1 27387
+ 5 27397
spec 32 27387 21822
+ 435 5786
+ 5 27400
+ 583 7960
+ 17 27402
= 27403 25
= 27402 1
+ 1 1033
+ 5 6757
= 27407 8
spec 5161 112 5162
refl 27406
law 27410
subst 27408 1033 27387 27409 27411
spec 13889 1 13890
spec 9981 112 27413
subst 27405 27406 27397 27412 27414
refl 27401
law 27416
subst 27404 27400 27397 27415 27417
+ 27134 1
+ 17 1104
= 27419 27420
spec 8506 435 8507
spec 27421 5786 27422
subst 27396 27401 27398 27418 27423
subst 27396 27398 27389 27399 27424
+ 27132 113
+ 27134 5299
= 27427 27419
refl 27426
law 27429
subst 27428 113 5786 8060 27430
+ 1 5299
= 27391 27432
refl 27390
law 27434
subst 27433 546 27132 27227 27435
subst 27393 27426 27394 27431 27436
subst 27393 27394 27389 27425 27437
subst 27392 27390 27389 27438 27435
+ 27387 13
+ 127 583
+ 27441 8493
= 27442 1
+ 1 27132
+ 112 27444
+ 5 27134
+ 127 27446
= 27447 1
+ 112 27132
+ 1 27449
+ 127 27134
+ 5 27451
= 27452 8
+ 127 25
= 27454 27049
spec 21961 5 21962
spec 27455 435 27456
refl 27450
law 27458
subst 27453 27449 27388 27457 27459
spec 7971 27132 21969
subst 27448 27450 27389 27460 27461
+ 435 13
+ 112 27463
+ 583 8493
+ 127 27465
= 27466 128
= 27465 1
+ 1 546
+ 5 21404
= 27470 8
refl 27469
law 27472
subst 27471 546 27132 27227 27473
spec 9981 5 27413
subst 27468 27469 27444 27474 27475
refl 27464
law 27477
subst 27467 27463 27444 27476 27478
+ 27441 1
+ 127 1104
= 27480 27481
+ 546 1
= 27483 21958
all 27484
spec 23 112 2990
spec 27485 435 27486
spec 27482 13 27487
subst 27443 27464 27445 27479 27488
subst 27443 27445 27389 27462 27489
+ 27387 8
+ 27441 18
= 27492 27480
refl 27491
law 27494
subst 27493 8 13 21764 27495
+ 1 18
= 27382 27497
refl 27379
law 27499
subst 27498 1033 27387 27409 27500
subst 27386 27491 27440 27496 27501
subst 27386 27440 27389 27490 27502
subst 27386 27389 27390 27439 27503
subst 27385 113 17 27123 27504
subst 27383 546 127 27116 27505
mp 27380 27381 27506
intro 27507
mp 27378 2990 27508
intro 27509
gen 27510
mp 116 2990 27511
intro 27512
dne 27513
mp 27373 2990 27514
intro 27515
gen 27516
mp 131 2990 27517
intro 27518
dne 27519
intro 27520
intro 27521
gen 27522
gen 27523
gen 27524
gen 27525
mp 145 27368 27526
intro 27527
= 7969 17
spec 25996 8 2990
+ 435 18
= 27531 1
= 27531 13
= 1 19109
subst 27534 5299 112 2990 19234
subst 4374 112 5299 27535 4739
+ 1 7960
+ 19109 5
= 1 27538
= 27538 1
+ 19402 5
= 27541 1
+ 5 6160
spec 32 127 21822
+ 17 546
= 27545 25
spec 16131 1 16132
refl 7970
law 27548
subst 27546 128 6160 27547 27549
+ 19402 1
+ 17 2245
= 27551 27552
spec 8506 127 8507
spec 27553 1 27554
subst 27542 7970 27543 27550 27555
subst 27542 27543 27537 27544 27556
= 27538 13
spec 16131 5 16132
refl 14163
law 27560
subst 27558 5299 7960 27559 27561
subst 27540 8034 27537 27557 27562
subst 27539 14163 27537 27563 27561
+ 127 13
+ 435 8493
= 27566 1
+ 5 19109
= 27568 8
refl 27432
law 27570
subst 27569 5299 7960 27559 27571
spec 9982 1 9983
spec 21960 5 27573
subst 27567 27432 27537 27572 27574
= 27531 2245
refl 7969
law 27577
subst 27576 8 13 21764 27578
subst 27532 27565 27537 27575 27579
subst 27532 27537 14163 27564 27580
subst 27533 5299 112 27536 27581
subst 27532 113 17 27123 27582
mp 27529 27530 27583
intro 27584
mp 25998 2990 27585
intro 27586
gen 27587
mp 116 2990 27588
intro 27589
dne 27590
mp 21085 2990 27591
intro 27592
gen 27593
mp 116 2990 27594
intro 27595
dne 27596
intro 27597
intro 27598
gen 27599
gen 27600
gen 27601
mp 126 27528 27602
intro 27603
= 12759 1
spec 106 0 2990
= 5799 1
subst 27607 5 1 2990 12967
mp 27605 27606 27608
intro 27609
intro 27610
gen 27611
gen 27612
mp 111 27604 27613
intro 27614
= 23969 193
spec 100 51 2990
= 1 6
subst 27618 193 302 23988 26864
subst 23973 302 193 27619 23971
mp 27616 27617 27620
intro 27621
gen 27622
mp 103 27615 27623
intro 27624
spec 95 1 2990
spec 3 1 2990
mp 3 27626 27627
intro 27628
gen 27629
mp 98 27625 27630
intro 27631
= 23974 1
spec 90 0 2990
mp 27633 27634 23978
intro 27635
gen 27636
mp 93 27632 27637
intro 27638
* 69 193
* 17 221
= 27640 27641
imp 84 27642
all 27643
* 5 11026
= 1000 27645
ind 84
* 69 0
= 27648 1
* 5 0
* 17 0
= 27651 70
= 1 27650
mul0 1
law 27654
refl 11026
law 27656
subst 27653 11026 0 27655 27657
refl 27650
law 27659
subst 27652 0 11026 27658 27660
= 1 27651
mul0 5
law 27663
subst 27662 27650 0 27664 27660
subst 8722 27650 27645 27661 27665
mul0 59
law 27667
subst 27649 0 27645 27666 27668
mp 27646 27647 27669
* 419 6
= 27671 1
+ 82 69
* 419 5
+ 27674 419
= 27675 1
+ 83 69
+ 24586 419
= 27678 1
+ 59 5
* 17 27680
+ 69 17
* 112 27682
= 27683 324
= 1 26457
mulS 5 1
law 27686
refl 221
law 27688
subst 27685 221 27680 27687 27689
refl 27681
law 27691
subst 27684 27680 221 27690 27692
= 1 27683
+ 69 1
* 112 27695
+ 24586 324
= 27696 27697
spec 4819 59 4820
spec 27698 5 27699
subst 27694 27681 27677 27700 27692
subst 27679 27681 27641 27693 27701
= 27675 23738
refl 27673
law 27704
subst 27703 82 83 2990 27705
subst 27676 27677 27641 27702 27706
mulS 69 1
law 27708
subst 27672 27673 27641 27707 27709
intro 27710
gen 27711
mp 27644 27670 27712
gen 27713
gen 27714
mp 87 27639 27715
intro 27716
* 7879 5
= 27718 1
* 1 18
* 5 7879
= 27721 1
+ 4995 64
+ 5213 4743
= 27724 1
+ 70 64
+ 148 4743
= 27727 7862
spec 66 1 2990
spec 65 5 27729
refl 27726
law 27731
subst 27728 64 59 27730 27732
= 27724 26535
spec 65 17 27729
refl 27723
law 27736
subst 27734 4995 70 27735 27737
subst 27725 27726 77 27733 27738
* 5 113
+ 5213 59
= 27740 27741
spec 73 17 5155
spec 27742 5 27743
subst 27722 27723 77 27739 27744
* 7879 1
* 1 7879
= 27746 27747
spec 66 18 2990
spec 27748 1 27749
subst 27719 27720 77 27745 27750
gen 27751
gen 27752
gen 27753
mp 81 27717 27754
intro 27755
* 17 26655
+ 69 220
= 27757 27758
imp 72 27759
all 27760
* 5 23974
+ 59 27650
= 27762 27763
ind 72
* 17 12759
= 27766 1
= 69 1
+ 59 0
+ 69 0
= 27770 27695
refl 27769
law 27772
subst 27771 0 27650 27665 27773
= 1 27770
add0 59
law 27776
subst 27775 27769 59 27777 27773
subst 27768 27769 27763 27774 27778
= 27766 70
refl 27762
law 27781
subst 27780 23974 1 23978 27782
subst 27767 59 27763 27779 27783
mp 27764 27765 27784
* 112 26670
= 27786 1
* 17 9
* 112 26668
= 27789 1
+ 68 17
* 112 18
+ 27792 112
= 27793 1
+ 71 17
+ 419 148
+ 27796 112
= 27797 1
+ 70 17
+ 69 27799
+ 148 112
+ 419 27801
+ 419 1
= 27802 27803
mulS 17 1
law 27805
subst 26377 220 27799 27806 26379
refl 27800
law 27808
subst 27804 27799 220 27807 27809
+ 27796 1
+ 419 7862
= 27811 27812
+ 2995 5
+ 27814 1
+ 2995 8
= 27815 27816
all 27817
spec 23 69 2990
spec 27818 70 27819
spec 27813 17 27820
subst 27798 27800 27758 27810 27821
= 27793 5786
refl 27791
law 27824
subst 27823 68 71 2990 27825
subst 27794 27795 27758 27822 27826
mulS 17 8
law 27828
subst 27790 27791 27758 27827 27829
= 27786 324
refl 27757
law 27832
subst 27831 26655 9 26673 27833
subst 27787 27788 27758 27830 27834
intro 27835
gen 27836
mp 27761 27785 27837
gen 27838
gen 27839
mp 75 27756 27840
intro 27841
= 221 25445
imp 65 27843
all 27844
= 11026 48
ind 65
= 27650 1
subst 27848 0 48 8640 27655
mp 27846 27847 27849
= 26457 1
= 27682 1
+ 64 5
= 1 18591
spec 62 1 2990
spec 61 5 27855
refl 25445
law 27857
subst 27854 25445 27853 27856 27858
= 27682 42
refl 27680
law 27861
subst 27860 59 64 2990 27862
subst 27852 27853 25445 27859 27863
subst 27851 27680 25445 27864 27687
intro 27865
gen 27866
mp 27845 27850 27867
gen 27868
mp 67 27842 27869
intro 27870
* 6 193
+ 221 193
= 27872 27873
imp 61 27874
all 27875
+ 11026 0
= 25568 27877
ind 61
= 25572 1
+ 27650 0
= 1 27881
add0 11026
law 27883
refl 27877
law 27885
subst 27882 27877 11026 27884 27886
subst 8722 11026 27877 27887 27658
subst 27880 0 27877 27888 25576
mp 27878 27879 27889
* 168 6
= 27891 1
+ 267 168
= 27893 1
+ 60 6
+ 69 5
+ 27896 168
= 27897 1
+ 60 5
s 27899
+ 27896 17
s 27901
= 27902 1
+ 27680 1
s 27904
+ 27682 5
s 27906
= 27907 1
+ 27680 193
+ 27682 6
= 27910 26888
refl 27909
law 27912
subst 27911 27680 221 27690 27913
= 1 27910
addS 27680 1
law 27916
subst 27915 27909 27905 27917 27913
subst 27908 27909 27873 27914 27918
= 27902 193
+ 27896 1
+ 27695 5
= 27921 27922
+ 516 1
+ 27803 5
= 27924 27925
all 27926
spec 29 59 2990
spec 27927 1 27928
spec 27923 5 27929
refl 27900
law 27931
subst 27920 27899 27904 27930 27932
subst 27903 27905 27873 27919 27933
addS 60 5
law 27935
subst 27898 27900 27873 27934 27936
= 27893 26892
subst 27938 58 60 2990 25689
subst 27894 27895 27873 27937 27939
mulS 6 1
law 27941
subst 27892 25687 27873 27940 27942
intro 27943
gen 27944
mp 27876 27890 27945
gen 27946
mp 63 27871 27947
intro 27948
* 51 193
= 27950 193
imp 56 27951
all 27952
* 51 0
= 27954 0
ind 56
mul0 51
law 27957
mp 27955 27956 27958
* 51 6
= 27960 1
+ 55 51
+ 233 51
= 27963 1
+ 55 0
s 27965
+ 233 0
s 27967
= 27968 1
s 55
= 234 193
refl 27970
law 27972
subst 27971 55 1 2990 27973
= 27968 193
add0 55
law 27976
refl 27966
law 27978
subst 27975 27965 55 27977 27979
subst 27969 27970 193 27974 27980
addS 55 0
law 27982
subst 27964 27966 193 27981 27983
mulS 51 1
law 27985
subst 27961 27962 193 27984 27986
intro 27987
gen 27988
mp 27953 27959 27989
mp 57 27949 27990
intro 27991
= 4831 1
+ 11026 1
+ 27650 5
= 27995 1
= 27995 13
refl 27994
law 27998
subst 27997 11026 0 27655 27999
subst 27996 2 1 27627 28000
mulS 1 0
law 28002
subst 27993 27994 1 28001 28003
gen 28004
mp 54 27992 28005
intro 28006
* 0 193
= 28008 0
imp 49 28009
all 28010
* 0 0
= 28012 0
ind 49
mul0 0
law 28015
mp 28013 28014 28016
* 0 6
= 28018 1
+ 48 0
+ 8599 0
= 28021 1
add0 48
law 28023
subst 28022 48 0 2990 28024
mulS 0 1
law 28026
subst 28019 28020 0 28025 28027
intro 28028
gen 28029
mp 28011 28017 28030
mp 50 28007 28031
intro 28032
= 113 25
imp 28034 12153
= 128 8
imp 28036 26390
all 28037
spec 40 17 2990
spec 28038 5 28039
spec 28035 1 28040
= 135 1
= 26945 1
spec 14 5 23970
subst 28043 13 8 28044 2990
subst 28042 42 8 28045 26981
mp 36 28041 28046
intro 28047
gen 28048
gen 28049
gen 28050
mp 47 28033 28051
intro 28052
+ 17 193
= 28054 26655
imp 28055 37
imp 38 28056
all 28057
= 12759 23974
imp 28059 104
ind 38
subst 27607 23974 1 23978 2990
subst 11074 12759 1 28062 26904
intro 28063
mp 28060 28061 28064
= 26940 9
inj 25 8
law 28067
+ 112 6
= 28069 1
subst 28070 26655 9 26673 2990
= 1 28069
addS 17 1
law 28073
refl 28054
law 28075
subst 28072 28054 26940 28074 28076
subst 26943 28054 9 28071 28077
mp 28066 28068 28078
mp 36 2990 28079
intro 28080
intro 28081
gen 28082
mp 28058 28065 28083
gen 28084
gen 28085
mp 41 28053 28086
intro 28087
+ 112 18
= 28089 1
+ 7879 5
= 28091 1
+ 8493 1
+ 8495 1
= 28094 22215
spec 8506 17 8507
spec 28095 1 28096
= 28091 13
refl 19
law 28099
subst 28098 18 8493 8554 28100
subst 28092 28093 31 28097 28101
= 1 28091
+ 7879 1
= 28104 22214
spec 14165 5 14166
spec 28105 1 28106
subst 28103 19 20 28107 28100
subst 28090 19 31 28102 28108
gen 28109
gen 28110
gen 28111
mp 35 28088 28112
intro 28113
+ 17 13
+ 135 17
= 1 28116
spec 14165 1 14166
spec 8505 5 28118
refl 26
law 28120
subst 28117 26 28115 28119 28121
= 28089 113
refl 20
law 28124
subst 28123 8 13 21764 28125
subst 28090 28115 26 28122 28126
subst 28092 20 26 28127 28107
gen 28128
gen 28129
gen 28130
mp 30 28114 28131
intro 28132
+ 18 193
+ 17 26655
= 28134 28135
imp 21 28136
all 28137
+ 8 0
+ 5 23974
= 28139 28140
ind 21
+ 18 0
= 28143 1
= 18 25
= 1 12759
refl 23974
law 28147
subst 28146 23974 1 23978 28148
subst 28145 1 23974 28149 12618
add0 8
law 28151
subst 28144 8 28140 28150 28152
mp 28141 28142 28153
+ 7879 6
= 28155 1
s 19
s 28091
= 28158 1
s 20
s 28089
= 28161 1
+ 17 9
+ 112 26668
= 28164 113
refl 28163
law 28166
subst 28165 9 26655 26676 28167
= 1 28164
addS 17 8
law 28170
subst 28169 28163 28160 28171 28167
subst 28162 28163 28135 28168 28172
= 28158 193
refl 28157
law 28175
subst 28174 19 20 2990 28176
subst 28159 28160 28135 28173 28177
addS 18 1
law 28179
subst 28156 28157 28135 28178 28180
intro 28181
gen 28182
mp 28138 28154 28183
gen 28184
gen 28185
mp 24 28133 28186
intro 28187
= 26655 23919
imp 14 28189
all 28190
= 23974 2
ind 14
= 1 17581
refl 2
law 28195
subst 28194 2 1 27627 28196
subst 27605 1 2 28197 23978
mp 28192 28193 28198
s 13
= 1 23922
spec 11 1 2990
spec 10 5 28202
subst 28201 23919 28200 28203 23990
= 26668 193
refl 9
law 28206
subst 28205 8 13 2990 28207
subst 26669 28200 23919 28204 28208
subst 26900 9 23919 28209 26673
intro 28210
gen 28211
mp 28191 28199 28212
gen 28213
mp 16 28188 28214
intro 28215
+ 6 193
s 26655
= 28217 28218
imp 10 28219
all 28220
+ 193 0
= 28222 23975
ind 10
+ 6 0
= 28225 1
subst 26842 1 23974 28149 26864
add0 193
law 28228
subst 28226 193 23975 28227 28229
mp 28223 28224 28230
+ 168 6
= 28232 1
s 7
s 23925
= 28235 1
s 9
s 26668
= 28238 193
refl 28237
law 28240
subst 28239 9 26655 26676 28241
= 28235 193
refl 28234
law 28244
subst 28243 7 9 2990 28245
subst 28236 28237 28218 28242 28246
addS 6 1
law 28248
subst 28233 28234 28218 28247 28249
intro 28250
gen 28251
mp 28221 28231 28252
gen 28253
mp 12 28216 28254
intro 28255
+ 0 193
= 28257 193
imp 3 28258
all 28259
+ 0 0
= 28261 0
ind 3
mp 28262 28263 12679
+ 0 6
= 28265 1
s 2
s 17581
= 28268 193
refl 28267
law 28270
subst 28269 2 1 2990 28271
addS 0 1
law 28273
subst 28266 28267 193 28272 28274
intro 28275
gen 28276
mp 28260 28264 28277
mp 4 28256 28278"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = (n0 + (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n3) = ((n0 + (Nat.succ 0)) * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (n0 + (Nat.succ 0)))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = (n0 + (Nat.succ 0))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n0 + (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → ((n2 * n3) = ((n0 + (Nat.succ 0)) * n4)))))))))) :=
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
