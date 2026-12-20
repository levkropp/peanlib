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
+ 64 22
* 25 65
s 66
+ 67 2
s 12
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 54 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 63 84
imp 45 85
all 86
all 87
s 23
* 89 25
s 90
= 11 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 4
= 0 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 88 105
imp 106 6
imp 107 6
imp 40 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
+ 4 22
+ 117 2
= 118 25
imp 119 6
all 120
imp 121 6
imp 116 122
imp 20 123
all 124
all 125
all 126"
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
+ 127 51
+ 1126 1
= 1127 5
imp 1128 89
all 1129
imp 1130 89
+ 5 51
* 1132 1132
= 1 5
+ 362 51
* 5 1135
s 1136
+ 1137 1
= 1138 368
imp 1139 89
all 1140
imp 1141 89
+ 373 1136
= 127 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 292 1150
imp 1090 1151
all 1152
all 1153
* 1126 1126
s 1155
+ 1156 1
= 1157 1099
imp 1158 89
all 1159
imp 1160 89
+ 1104 1155
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 1154 1170
imp 1171 89
imp 1172 89
imp 357 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 386 1099
imp 1182 89
all 1183
imp 1184 89
+ 1104 112
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
imp 1193 89
imp 1154 1194
imp 1195 89
imp 1196 89
imp 357 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 449 51
* 5 1206
s 1207
+ 1208 1
= 1209 368
imp 1210 89
all 1211
imp 1212 89
+ 373 1207
= 127 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
imp 292 1221
imp 1090 1222
all 1223
all 1224
= 224 1099
imp 1226 89
all 1227
imp 1228 89
+ 1104 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1237 89
imp 1225 1238
imp 1239 89
imp 1240 89
imp 357 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1225 1194
imp 1250 89
imp 1251 89
imp 357 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 104
imp 1249 1261
+ 501 51
* 5 1263
s 1264
+ 1265 1
= 1266 368
imp 1267 89
all 1268
imp 1269 89
+ 373 1264
= 127 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 292 1278
imp 1090 1279
all 1280
all 1281
imp 1282 1238
imp 1283 89
imp 1284 89
imp 357 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1282 1194
imp 1294 89
imp 1295 89
imp 357 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 104
imp 1293 1305
all 1306
+ 939 51
* 5 1308
s 1309
+ 1310 1
= 1311 368
imp 1312 89
all 1313
imp 1314 89
+ 373 1309
= 127 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 292 1323
imp 500 1324
all 1325
all 1326
imp 1327 572
imp 1328 89
imp 1329 89
imp 357 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1327 536
imp 1339 89
imp 1340 89
imp 357 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 104
imp 1338 1350
all 1351
all 1352
hyp
spec 588 1132 1354
spec 1353 341 1355
spec 1307 1 1356
spec 1262 1133 1357
mp 1205 1358 1354
spec 1124 1132 1354
mp 1181 1359 1360
refl 1
law 1362
subst 1134 1 1133 1361 1363
+ 17 51
* 1365 1365
= 386 1366
imp 1367 89
all 1368
imp 1369 89
+ 112 51
+ 1371 1
= 1372 246
imp 1373 89
all 1374
imp 1375 89
= 1127 223
imp 1377 89
all 1378
imp 1379 89
= 224 5
imp 1381 89
all 1382
imp 1383 89
imp 1384 1131
imp 1380 1385
+ 225 51
+ 1387 1
= 1388 17
imp 1389 89
all 1390
imp 1391 89
= 1388 5
imp 1393 89
all 1394
imp 1395 89
imp 108 1396
imp 1392 1397
all 1398
spec 125 1365 1354
spec 1399 168 1400
spec 1386 1133 1401
= 1365 168
= 1371 1
imp 1404 1131
spec 110 1365 1354
spec 1405 168 1406
+ 51 17
= 1 246
= 246 1
+ 1 112
= 113 1411
spec 15 17 1354
spec 1412 51 1413
= 1 1371
+ 17 0
s 1416
+ 112 0
s 1418
= 1419 193
add0 17
law 1421
refl 1417
law 1423
subst 1420 1416 17 1422 1424
addS 17 0
law 1426
subst 1404 1417 168 1425 1427
refl 1365
law 1429
subst 1415 1365 168 1428 1430
subst 1410 1365 1408 1414 1431
refl 168
law 1433
subst 1409 168 1408 1432 1434
subst 1404 1408 168 1435 1414
mp 1403 1407 1436
mp 1376 1402 1437
* 168 168
+ 1439 1
= 1440 1366
imp 1441 89
all 1442
imp 1443 89
= 386 1439
imp 1445 89
all 1446
imp 1447 89
* 246 246
= 224 1449
imp 1450 89
all 1451
imp 1452 89
+ 1449 1
= 1454 5
imp 1455 89
all 1456
imp 1457 89
imp 1458 1384
imp 1453 1459
+ 226 1
= 1461 17
imp 1462 89
all 1463
imp 1464 89
= 1461 5
imp 1466 89
all 1467
imp 1468 89
imp 108 1469
imp 1465 1470
all 1471
* 6 6
spec 125 168 1354
spec 1472 1473 1474
spec 1460 1133 1475
* 17 17
+ 1477 1
= 1478 112
imp 1479 89
all 1480
imp 1481 89
imp 1448 89
imp 1482 1483
mp 1448 1354 1354
intro 1485
intro 1486
mp 1484 1354 1487
intro 1488
dne 1489
mp 1448 1476 1490
= 1473 1133
= 1439 1
imp 1493 1458
spec 110 1473 1354
spec 1494 1133 1495
+ 5 653
+ 5 1497
+ 51 1498
= 1 1366
= 1366 1
+ 51 5
* 1502 1502
* 1408 1408
= 1504 1
+ 1502 1497
+ 1408 1
+ 51 25
= 1507 1508
+ 1502 1
+ 51 8
= 1510 1511
all 1512
spec 23 51 1354
spec 1513 5 1514
spec 1509 1497 1515
* 51 1502
* 5 1502
+ 1517 1518
* 51 1408
* 17 1408
+ 1520 1521
= 1522 1
+ 1502 1518
+ 1408 1521
= 1525 1507
= 1521 1
* 5 51
+ 1528 653
* 17 51
+ 1530 1477
+ 1 1477
= 1531 1532
spec 53 5 1354
refl 1529
law 1535
subst 1533 1528 5 1534 1536
* 17 415
+ 1530 70
= 1538 1539
* 112 8
+ 148 606
= 1541 1542
all 1543
spec 74 5 1354
spec 1544 51 1545
spec 1540 5 1546
subst 1527 1529 1497 1537 1547
refl 1524
law 1549
subst 1526 1518 1497 1548 1550
+ 1 1521
= 1522 1552
= 1520 1
* 51 51
+ 1555 343
* 51 17
+ 1555 1557
= 1558 1
+ 51 343
+ 51 1557
= 1561 415
spec 56 5 1354
refl 1560
law 1564
subst 1562 343 5 1563 1565
+ 1 1557
= 1558 1567
spec 56 51 1354
refl 1556
law 1570
subst 1568 1555 51 1569 1571
subst 1559 1560 1502 1566 1572
* 51 415
+ 1555 55
= 1574 1575
* 51 8
+ 343 55
= 1577 1578
all 1579
spec 74 51 1354
spec 1580 51 1581
spec 1576 5 1582
subst 1554 1556 1502 1573 1583
refl 1519
law 1585
subst 1553 1517 1502 1584 1586
subst 1523 1524 1506 1551 1587
* 1408 1
+ 55 70
= 1589 1590
* 1502 1
+ 55 59
= 1592 1593
all 1594
spec 80 51 1354
spec 1595 5 1596
spec 1591 1502 1597
subst 1505 1519 1506 1588 1598
subst 1505 1506 1499 1516 1599
* 1502 1132
* 1408 1365
= 1602 1589
= 25 42
spec 15 5 1354
spec 1604 51 1605
refl 1601
law 1607
subst 1603 1132 1502 1606 1608
* 1 1365
= 1366 1610
refl 1133
law 1612
subst 1611 1132 1502 1606 1613
subst 1501 1601 1503 1609 1614
subst 1501 1503 1499 1600 1615
subst 1500 1133 1499 1616 1613
* 1502 6
* 1408 168
= 1619 1589
= 168 1
= 1 1365
= 1365 1
+ 5 0
s 1624
= 1417 193
add0 5
law 1627
refl 1625
law 1629
subst 1626 1624 5 1628 1630
addS 5 0
law 1632
subst 1623 1625 6 1631 1633
refl 1132
law 1635
subst 1622 1132 6 1634 1636
subst 1621 1132 1502 1606 1637
refl 1618
law 1639
subst 1620 6 1502 1638 1640
* 1 168
= 1439 1642
refl 1473
law 1644
subst 1643 6 1502 1638 1645
subst 1493 1618 1503 1641 1646
subst 1493 1503 1499 1600 1647
subst 1493 1499 1133 1617 1648
mp 1492 1496 1649
mp 1444 1491 1650
mp 1370 1438 1651
subst 1131 1133 1 1364 1652
intro 1653
intro 1654
gen 1655
gen 1656
gen 1657
intro 1658
imp 1055 382
all 1660
all 1661
imp 1662 1074
imp 1663 89
imp 1664 89
imp 357 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1090 382
all 1674
all 1675
* 112 127
s 1677
+ 1678 1
= 1679 1099
imp 1680 89
all 1681
imp 1682 89
+ 1104 1677
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 1676 1692
imp 1693 89
imp 1694 89
imp 357 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1673 1703
spec 1018 1 1354
spec 1017 51 1705
spec 1704 1 1706
spec 1085 1 1354
mp 1085 1707 1708
gen 1709
mp 1125 1659 1710
intro 1711
spec 56 1 1354
= 1679 1060
imp 1714 89
all 1715
imp 1716 89
+ 1065 1677
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 1662 1726
imp 1727 89
imp 1728 89
imp 357 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 410 1737
spec 1017 0 1705
spec 1738 51 1739
spec 1050 1 1354
mp 1050 1740 1741
subst 1673 55 1 1713 1742
gen 1743
mp 1086 1712 1744
intro 1745
= 51 350
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 348 1751
imp 1752 89
= 51 285
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 283 1758
imp 1759 89
* 5 127
s 1761
+ 1762 1
= 1763 368
imp 1764 89
all 1765
imp 1766 89
+ 373 1761
= 51 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1767 1773
imp 1774 89
imp 1760 1775
imp 361 1776
all 1777
all 1778
imp 1753 89
imp 1779 1780
imp 1781 89
imp 1782 89
imp 1753 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
spec 1048 51 1354
s 1555
= 342 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 51
= 51 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
* 168 51
s 1804
= 7 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 5
= 51 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
* 5 112
s 1819
+ 1820 1
* 366 51
s 1822
= 1821 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 1819
= 51 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1818 1836
imp 361 1837
all 1838
all 1839
imp 1803 89
imp 1840 1841
imp 1842 89
imp 1843 89
imp 1803 1844
imp 1845 89
spec 1786 51 1354
+ 341 0
= 1848 1790
spec 1792 0 1354
= 1848 1
+ 51 51
= 1 1790
= 1790 1
= 1 1852
= 1852 1
+ 51 0
s 1857
= 1858 193
add0 51
law 1860
refl 1858
law 1862
subst 1859 1857 51 1861 1863
addS 51 0
law 1865
subst 1856 1858 341 1864 1866
refl 1852
law 1868
subst 1855 1852 341 1867 1869
= 1790 193
refl 1790
law 1872
subst 1871 1555 51 1569 1873
subst 1854 341 1852 1870 1874
subst 1853 1790 1852 1875 1873
+ 1852 0
add0 1852
law 1878
+ 1 0
= 1848 1880
refl 1848
law 1882
subst 1881 341 1852 1870 1883
subst 1851 1877 1852 1879 1884
subst 1851 1852 1790 1876 1885
mp 1849 1850 1886
intro 1887
mp 1794 1354 1888
* 0 1790
+ 1890 51
= 51 1891
spec 1798 0 1354
= 1 1891
= 1891 1
+ 0 51
spec 3 51 1354
+ 1 51
= 1891 1898
= 1890 1
* 0 1852
spec 49 1852 1354
= 1890 48
refl 1890
law 1904
subst 1903 1790 1852 1875 1905
subst 1900 1901 0 1902 1906
refl 1891
law 1908
subst 1899 1890 0 1907 1909
subst 1895 1896 51 1897 1910
subst 1894 1891 51 1911 1909
mp 1892 1893 1912
intro 1913
mp 1800 1889 1914
intro 1915
mp 1803 1354 1916
= 169 17
imp 1918 89
all 1919
imp 1920 89
spec 181 5 1354
= 2 17
imp 1923 89
all 1924
imp 1925 89
= 386 0
imp 1927 89
all 1928
imp 1929 89
= 386 5
imp 1931 89
all 1932
imp 1933 89
imp 97 1934
imp 1930 1935
= 224 17
imp 1937 89
all 1938
imp 1939 89
imp 108 1384
imp 1940 1941
all 1942
spec 125 6 1354
spec 1943 0 1944
spec 1936 5 1945
mp 361 1946 1354
spec 97 5 1354
mp 1926 1947 1948
mp 1921 1922 1949
intro 1950
dne 1951
intro 1952
intro 1953
gen 1954
gen 1955
mp 1840 1354 1956
mp 1803 1957 1916
intro 1958
mp 1843 1917 1959
intro 1960
mp 1846 1847 1961
intro 1962
mp 1788 1789 1963
intro 1964
gen 1965
mp 1051 1746 1966
intro 1967
s 449
= 169 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 517
all 1974
all 1975
* 127 362
s 1977
+ 1978 1
s 226
* 1980 5
s 1981
= 1979 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 1977
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1976 1996
imp 1997 89
imp 1998 89
imp 357 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
s 501
= 169 2008
imp 2009 89
all 2010
imp 2011 89
* 5 939
s 2013
+ 2014 1
= 2015 368
imp 2016 89
all 2017
imp 2018 89
+ 373 2013
= 127 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 292 2027
imp 2012 2028
all 2029
all 2030
* 225 449
s 2032
+ 2033 1
s 444
* 2035 5
s 2036
= 2034 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 2032
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2031 2051
imp 2052 89
imp 2053 89
imp 357 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 7 690
imp 2063 89
all 2064
imp 2065 89
* 1 690
+ 2067 5
= 362 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 292
imp 2012 2076
all 2077
all 2078
imp 2079 89
imp 2050 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
s 1969
* 2088 5
s 2089
= 386 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 112
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
s 939
= 169 2104
imp 2105 89
all 2106
imp 2107 89
imp 820 292
imp 2108 2109
all 2110
all 2111
imp 2112 89
imp 2103 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
* 17 127
= 939 908
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 906 2127
imp 2128 89
imp 2129 292
imp 900 2130
all 2131
all 2132
imp 2133 89
imp 896 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
all 2142
all 2143
spec 931 5 1354
spec 2144 1 2145
spec 929 246 2146
spec 2121 2122 2147
v n10
* 5 2149
s 2150
+ 2151 1
= 2152 368
imp 2153 89
all 2154
imp 2155 89
+ 373 2150
= 127 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 292 2164
imp 2108 2165
all 2166
all 2167
* 362 501
s 2169
+ 2170 1
= 2171 2090
imp 2172 89
all 2173
imp 2174 89
+ 2095 2169
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2168 2184
imp 2185 89
imp 2186 89
imp 357 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
s 2149
= 169 2196
imp 2197 89
all 2198
imp 2199 89
v n11
* 5 2201
s 2202
+ 2203 1
= 2204 368
imp 2205 89
all 2206
imp 2207 89
+ 373 2202
= 127 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 292 2216
imp 2200 2217
all 2218
all 2219
* 449 939
s 2221
+ 2222 1
s 2008
* 2224 5
s 2225
= 2223 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 2221
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2220 2240
imp 2241 89
imp 2242 89
imp 357 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 112 350
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 348 2256
imp 2257 89
= 225 285
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 283 2263
imp 2264 89
= 225 2157
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2156 2270
imp 2271 89
imp 2265 2272
imp 2108 2273
all 2274
all 2275
= 112 2176
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2175 2281
imp 2282 89
imp 2283 89
imp 2276 2284
imp 2285 89
imp 2286 89
imp 2258 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
spec 2249 5 1354
spec 2290 1 1354
* 51 112
s 2295
= 342 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 51
= 127 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
= 415 444
imp 2310 89
all 2311
imp 2312 89
= 415 1969
imp 2314 89
all 2315
imp 2316 89
* 51 127
s 2318
= 7 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 5
= 225 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
s 1557
= 7 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 5
= 112 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2332 2346
imp 2317 2347
spec 2078 0 1354
spec 2348 51 2349
spec 419 225 1354
mp 2313 2350 2351
mp 2309 2352 1354
mp 357 1354 2353
= 5 449
imp 2355 89
= 169 501
imp 2357 89
all 2358
imp 2359 89
* 366 225
s 2361
= 2015 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 2013
= 362 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
+ 366 1
= 2376 2008
imp 2377 89
all 2378
imp 2379 89
s 246
+ 2381 1
= 2382 2104
imp 2383 89
all 2384
imp 2385 89
* 2381 362
s 2387
= 7 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 5
= 449 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
* 2381 127
s 2402
= 7 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 5
= 225 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2401 2416
imp 2386 2417
* 1 501
imp 915 2075
imp 2200 2420
all 2421
spec 2422 6 1354
spec 2418 2419 2423
= 2382 6
imp 2425 89
all 2426
imp 2427 89
imp 1934 2428
spec 175 6 1354
spec 2429 449 2430
mp 2360 2431 1354
mp 2380 2424 2432
= 386 939
imp 2434 89
all 2435
imp 2436 89
* 246 362
s 2438
= 7 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 5
= 449 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
= 2152 2388
imp 2453 89
all 2454
imp 2455 89
+ 2393 2150
= 449 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2452 2464
imp 2437 2465
= 169 2149
imp 2467 89
all 2468
imp 2469 89
* 366 449
s 2471
= 2204 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 2202
= 501 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 915 2485
imp 2470 2486
all 2487
spec 2488 5 1354
spec 2466 1 2489
mp 2360 2490 1354
all 2422
s 2201
= 169 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 949
all 2498
all 2499
= 386 2104
imp 2501 89
all 2502
imp 2503 89
imp 333 2452
imp 2504 2505
imp 2500 2506
v n12
s 2508
= 169 2509
imp 2510 89
all 2511
imp 2512 89
* 168 939
s 2514
= 7 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 5
= 2149 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 915
imp 2513 2529
all 2530
all 2531
imp 2075 915
imp 2200 2533
imp 2532 2534
all 2535
* 168 2149
s 2537
= 7 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 5
= 2201 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
imp 2551 948
imp 805 2552
all 2553
all 2554
imp 820 948
imp 956 2556
imp 2555 2557
all 2558
all 2559
* 168 2201
s 2561
= 7 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 5
= 2508 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
= 2149 813
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 811 2580
imp 2581 89
imp 2575 2582
imp 805 2583
all 2584
all 2585
= 501 861
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 859 2591
imp 2592 89
imp 2593 2528
imp 956 2594
imp 2586 2595
all 2596
all 2597
all 2598
* 168 2508
s 2600
= 7 2601
imp 2602 89
all 2603
imp 2604 89
v n13
* 1 2601
+ 2607 5
= 2606 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2605 2613
imp 2614 89
imp 2615 820
imp 805 2616
all 2617
all 2618
imp 963 2551
imp 956 2620
imp 2619 2621
all 2622
all 2623
all 2624
all 2625
v n14
= 2627 941
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 938 2632
imp 2633 89
imp 2634 820
imp 805 2635
all 2636
all 2637
= 2508 813
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 811 2643
imp 2644 89
imp 963 2645
imp 956 2646
imp 2638 2647
all 2648
all 2649
all 2650
all 2651
all 2652
spec 972 225 1354
spec 2653 127 2654
spec 2626 112 2655
spec 2599 17 2656
spec 2560 1969 2657
spec 2536 5 2658
spec 2507 1 2659
mp 2492 2660 1354
mp 2012 2661 1354
mp 292 2662 1354
mp 2075 2491 2663
mp 2375 2433 2664
intro 2665
= 25 501
imp 2667 89
all 2668
imp 2669 89
= 17 1
imp 2671 89
imp 2672 1934
imp 121 2673
spec 210 5 1354
spec 2674 449 2675
= 386 6
imp 2677 89
all 2678
imp 2679 89
imp 2680 121
spec 620 5 1354
spec 2681 449 2682
mp 2012 2683 1354
mp 2670 2676 2684
mp 2356 2685 1354
mp 2360 2666 2686
mp 2027 1354 2687
intro 2688
* 17 2149
s 2690
+ 2691 1
s 6
* 2693 127
s 2694
= 2692 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 2690
= 225 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
= 1 17
refl 5
law 2710
subst 2709 5 449 1354 2711
s 2104
* 2713 127
s 2714
= 2152 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 2150
= 225 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
* 2008 112
s 2729
= 7 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 5
= 127 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
+ 1969 1
= 2744 2730
imp 2745 89
all 2746
imp 2747 89
+ 2735 449
= 127 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
+ 2008 1
* 2104 127
s 2758
= 2757 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 501
= 225 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
= 7 2759
imp 2773 89
all 2774
imp 2775 89
+ 2764 5
= 225 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
= 449 1
imp 2784 2785
imp 2772 2786
* 2196 225
s 2788
= 169 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 17
= 362 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
= 7 2789
imp 2803 89
all 2804
imp 2805 89
+ 2794 5
= 362 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 2814 104
imp 2802 2815
all 2816
= 169 2439
imp 2818 89
all 2819
imp 2820 89
+ 2444 17
= 449 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2452 104
imp 2829 2830
all 2831
all 2832
= 501 314
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 312 2838
imp 2839 89
= 501 326
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 325 2845
imp 2846 89
imp 2847 104
imp 2840 2848
all 2849
all 2850
all 2851
spec 339 112 1354
spec 2852 17 2853
spec 2833 449 2854
spec 2817 362 2855
spec 2787 1 2856
* 2008 225
s 2858
= 2744 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 449
= 362 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
= 2757 2008
imp 2873 89
all 2874
imp 2875 89
+ 2104 1
= 2877 2104
imp 2878 89
all 2879
imp 2880 89
* 2104 362
s 2882
= 7 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 5
= 449 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
imp 2896 2784
imp 2881 2897
spec 2422 449 1354
spec 2898 362 2899
spec 92 1969 1354
mp 2876 2900 2901
mp 2872 2902 1354
mp 2756 2857 2903
= 169 734
imp 2905 89
all 2906
imp 2907 89
* 1 734
+ 2909 17
= 225 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
subst 2917 5 449 1354 1354
mp 2743 2904 2918
subst 2728 362 1 2919 1354
subst 2708 449 5 2712 2920
mp 2027 1354 2921
intro 2922
mp 2356 2689 2923
intro 2924
dne 2925
intro 2926
intro 2927
gen 2928
gen 2929
mp 2031 1354 2930
mp 2050 2931 1354
intro 2932
mp 2053 2354 2933
intro 2934
mp 2056 2294 2935
intro 2936
mp 2292 2293 2937
intro 2938
intro 2939
mp 2079 1354 1354
intro 2941
intro 2942
mp 2081 1354 2943
intro 2944
dne 2945
mp 2079 2940 2946
intro 2947
mp 2050 1354 1354
intro 2949
intro 2950
mp 2081 1354 2951
intro 2952
dne 2953
mp 2050 2948 2954
intro 2955
mp 2082 2956 1354
mp 2251 1354 2957
intro 2958
gen 2959
mp 2084 1354 2960
intro 2961
dne 2962
mp 2195 1354 2963
intro 2964
gen 2965
mp 2087 2148 2966
intro 2967
dne 2968
intro 2969
mp 896 1354 1354
intro 2971
intro 2972
mp 978 1354 2973
intro 2974
dne 2975
mp 896 2970 2976
intro 2977
mp 976 1354 1354
intro 2979
intro 2980
mp 978 1354 2981
intro 2982
dne 2983
mp 976 2978 2984
intro 2985
mp 979 1354 1354
intro 2987
intro 2988
mp 981 1354 2989
intro 2990
dne 2991
mp 979 2986 2992
intro 2993
mp 357 1354 1354
intro 2995
intro 2996
mp 981 1354 2997
intro 2998
dne 2999
mp 357 2994 3000
intro 3001
mp 982 3002 1354
mp 2062 1354 3003
intro 3004
gen 3005
mp 984 1354 3006
intro 3007
dne 3008
mp 2007 1354 3009
intro 3010
gen 3011
mp 987 1354 3012
intro 3013
dne 3014
intro 3015
gen 3016
gen 3017
gen 3018
mp 1019 1968 3019
intro 3020
* 246 449
s 3022
= 7 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 5
= 501 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
all 3037
imp 948 89
all 3039
imp 3040 89
= 2149 285
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 283 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
all 3051
spec 442 362 1354
spec 3052 225 3053
spec 3041 5 3054
= 169 3023
imp 3056 89
all 3057
imp 3058 89
+ 3028 17
= 501 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
* 223 501
s 3068
= 7 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 5
= 939 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 169 693
imp 3083 89
all 3084
imp 3085 89
* 1 693
+ 3087 17
= 362 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
= 7 693
imp 3096 89
all 3097
imp 3098 89
+ 3087 5
= 362 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
* 223 362
s 3108
= 169 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 17
= 449 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
= 7 3109
imp 3123 89
all 3124
imp 3125 89
+ 3114 5
= 449 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 104
imp 3122 3135
* 226 449
s 3137
= 169 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 17
= 501 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
= 7 3138
imp 3152 89
all 3153
imp 3154 89
+ 3143 5
= 501 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3155 3161
imp 3162 89
imp 3163 104
imp 3151 3164
all 3165
* 246 501
s 3167
= 169 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 17
= 939 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
= 7 3168
imp 3182 89
all 3183
imp 3184 89
+ 3173 5
= 939 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 104
imp 3181 3194
all 3195
all 3196
= 2149 314
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 312 3202
imp 3203 89
= 2149 326
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 325 3209
imp 3210 89
imp 3211 104
imp 3204 3212
all 3213
all 3214
all 3215
spec 339 225 1354
spec 3216 127 3217
spec 3197 17 3218
spec 3166 1 3219
spec 3136 5 3220
= 386 127
imp 3222 89
all 3223
imp 3224 89
= 224 225
imp 3226 89
all 3227
imp 3228 89
imp 3082 3134
imp 3229 3230
imp 900 2529
all 3232
spec 3233 17 1354
spec 3231 1 3234
mp 3225 3235 1354
mp 3036 3236 1354
mp 3107 3221 3237
mp 3095 3238 1354
subst 3082 1 5 3239 1354
mp 3067 1354 3240
intro 3241
gen 3242
mp 3038 3055 3243
intro 3244
dne 3245
intro 3246
intro 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
mp 973 3021 3256
intro 3257
imp 677 636
imp 597 3259
all 3260
+ 225 17
+ 3262 1
= 3263 5
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 597 3271
imp 3272 89
imp 3273 89
all 3274
+ 362 112
+ 3276 1
= 3277 5
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 639 3282
imp 3283 89
imp 3284 89
imp 597 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
spec 649 113 1354
spec 3290 5 3291
imp 948 292
imp 500 3293
all 3294
all 3295
imp 3296 89
imp 571 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 915 868
imp 900 3306
all 3307
all 3308
imp 3309 89
all 3310
+ 225 1
= 3312 5
imp 3313 89
all 3314
imp 3315 89
= 8 225
imp 3317 89
all 3318
imp 3319 89
imp 3320 636
imp 597 3321
all 3322
+ 362 1
= 3324 5
imp 3325 89
all 3326
imp 3327 89
imp 948 868
imp 500 3329
all 3330
all 3331
imp 3332 89
all 3333
imp 3334 89
imp 3328 3335
imp 3323 3336
imp 597 3337
+ 449 1
= 3339 5
imp 3340 89
all 3341
imp 3342 89
imp 2528 868
imp 805 3344
all 3345
all 3346
imp 3347 89
all 3348
imp 3349 89
imp 3343 3350
imp 639 3351
imp 597 3352
all 3353
+ 501 1
= 3355 5
imp 3356 89
all 3357
imp 3358 89
= 2201 813
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 811 3364
imp 3365 89
imp 3366 868
imp 805 3367
all 3368
all 3369
imp 3370 89
all 3371
imp 3372 89
imp 3359 3373
imp 639 3374
imp 597 3375
all 3376
all 3377
spec 881 127 1354
spec 3378 112 3379
spec 3354 17 3380
spec 3338 1 3381
mp 597 3382 1354
mp 3261 3383 1354
= 3312 3262
imp 3385 89
all 3386
imp 3387 89
= 3324 3276
imp 3389 89
all 3390
imp 3391 89
imp 3281 3328
imp 3392 3393
= 3339 17
imp 3395 89
all 3396
imp 3397 89
imp 108 3343
imp 3398 3399
all 3400
+ 127 5
spec 125 127 1354
spec 3401 3402 3403
spec 3394 1 3404
= 3402 3402
spec 3386 5 1354
refl 3402
law 3408
mp 3406 3407 3409
intro 3410
mp 3388 3405 3411
mp 3267 3412 1354
mp 3316 3384 3413
* 444 5
s 3415
= 1461 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 225
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 2528 292
imp 2360 3430
all 3431
all 3432
imp 3433 89
imp 3429 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
* 226 112
s 3443
= 224 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 127
= 5 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
= 127 2068
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 2066 3462
imp 3463 89
= 112 2068
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 2066 3469
imp 3470 89
imp 3464 3471
imp 500 3472
all 3473
all 3474
imp 3475 89
imp 3457 3476
imp 3477 89
imp 3478 89
all 3479
imp 3320 725
imp 597 3481
all 3482
= 8 362
imp 3484 89
all 3485
imp 3486 89
imp 3487 791
imp 597 3488
all 3489
* 444 127
s 3491
= 169 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 17
= 5 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
= 225 813
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 811 3510
imp 3511 89
imp 3512 827
imp 2360 3513
all 3514
all 3515
imp 3516 89
imp 3505 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 632 3522
imp 3490 3523
imp 787 3524
imp 632 681
imp 597 3526
all 3527
= 5 3088
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3086 3533
imp 3534 89
= 362 908
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 906 3540
imp 3541 89
= 112 908
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 906 3547
imp 3548 89
imp 3542 3549
imp 805 3550
all 3551
all 3552
imp 3553 89
imp 3535 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 677 3559
imp 3528 3560
imp 673 3561
all 3562
spec 843 1 1354
spec 842 5 3564
spec 3563 112 3565
spec 3525 17 3566
mp 593 3567 1354
mp 3483 3568 1354
= 3277 17
imp 3570 89
all 3571
imp 3572 89
= 113 3276
imp 3574 89
all 3575
imp 3576 89
+ 449 127
= 128 3578
imp 3579 89
all 3580
imp 3581 89
+ 3578 1
= 3583 5
imp 3584 89
all 3585
imp 3586 89
imp 3587 853
imp 3582 3588
= 3312 17
imp 3590 89
all 3591
imp 3592 89
imp 108 3316
imp 3593 3594
all 3595
spec 125 17 1354
spec 3596 3262 3597
spec 3589 5 3598
+ 17 225
= 3600 3262
spec 3575 225 1354
spec 1412 225 1413
mp 3601 3602 3603
intro 3604
mp 3577 3599 3605
mp 3573 3606 1354
mp 117 3569 3607
+ 444 1
* 1969 5
s 3610
= 3609 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 362
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
= 169 939
imp 3625 89
all 3626
imp 3627 89
imp 2551 292
imp 3628 3629
all 3630
all 3631
imp 3632 89
imp 3624 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
spec 3639 1 1354
imp 948 3471
imp 500 3643
all 3644
all 3645
imp 3646 89
imp 3457 3647
imp 3648 89
spec 3437 17 1354
mp 3457 1354 1354
= 386 501
imp 3652 89
all 3653
imp 3654 89
= 225 2445
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 2443 3660
imp 3661 89
= 127 2445
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 2443 3667
imp 3668 89
imp 3662 3669
imp 3655 3670
= 225 908
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 906 3676
imp 3677 89
imp 3542 3678
imp 3628 3679
all 3680
spec 3681 5 1354
spec 3671 1 3682
mp 500 3683 1354
* 246 939
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 2149 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 3662
imp 3655 3700
imp 2551 3542
imp 3628 3702
all 3703
spec 3704 5 1354
spec 3701 1 3705
mp 500 3706 1354
mp 948 3707 1354
mp 3464 3684 3708
intro 3709
intro 3710
gen 3711
gen 3712
mp 3646 3651 3713
intro 3714
mp 3649 3650 3715
intro 3716
mp 3439 3642 3717
intro 3718
intro 3719
mp 3475 1354 1354
intro 3721
intro 3722
mp 3477 1354 3723
intro 3724
dne 3725
mp 3475 3720 3726
intro 3727
intro 3651
intro 3729
mp 3477 1354 3730
intro 3731
dne 3732
mp 3457 3728 3733
intro 3734
mp 3478 3735 1354
mp 3641 1354 3736
intro 3737
gen 3738
mp 3480 3608 3739
intro 3740
dne 3741
mp 3442 1354 3742
intro 3743
gen 3744
mp 3311 3414 3745
intro 3746
dne 3747
intro 3748
mp 3267 1354 1354
intro 3750
intro 3751
mp 3269 1354 3752
intro 3753
dne 3754
mp 3267 3749 3755
intro 3756
mp 3261 1354 1354
intro 3758
intro 3759
mp 3269 1354 3760
intro 3761
dne 3762
mp 3261 3757 3763
intro 3764
mp 3270 1354 1354
intro 3766
intro 3767
mp 3272 1354 3768
intro 3769
dne 3770
mp 3270 3765 3771
intro 3772
mp 597 1354 1354
intro 3774
intro 3775
mp 3272 1354 3776
intro 3777
dne 3778
mp 597 3773 3779
intro 3780
mp 3273 3781 1354
mp 3305 1354 3782
intro 3783
gen 3784
mp 3275 3292 3785
intro 3786
dne 3787
gen 3788
gen 3789
gen 3790
gen 3791
mp 932 3258 3792
intro 3793
= 169 127
imp 3795 89
all 3796
imp 3797 89
imp 915 3471
imp 3798 3799
all 3800
all 3801
imp 3802 89
all 3803
imp 3804 89
imp 632 3805
all 3806
= 25 17
imp 3808 89
all 3809
imp 3810 89
spec 3806 5 1354
spec 92 5 1354
mp 3811 3812 3813
intro 3814
= 169 223
imp 3816 89
all 3817
imp 3818 89
imp 3819 3799
all 3820
all 3821
imp 3822 89
all 3823
imp 3824 89
imp 732 3825
imp 3806 3826
all 3827
imp 361 869
all 3829
all 3830
imp 3831 89
all 3832
imp 3833 89
imp 1926 3834
ind 3806
= 0 285
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 283 3841
imp 3842 89
imp 2075 3843
imp 361 3844
all 3845
all 3846
spec 3832 0 1354
mp 3847 3848 1956
intro 3849
intro 3850
mp 3835 3836 3851
mp 632 1354 1354
= 169 226
imp 3854 89
all 3855
imp 3856 89
imp 948 827
imp 3857 3858
all 3859
all 3860
imp 3861 89
all 3862
imp 3863 89
imp 2452 89
all 3865
imp 915 89
all 3867
imp 3868 89
= 939 285
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 283 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
all 3879
spec 442 225 1354
spec 3880 127 3881
spec 3869 5 3882
imp 2528 3549
imp 448 3884
all 3885
all 3886
imp 3887 89
all 3888
imp 3889 89
* 223 225
s 3891
= 169 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 17
= 5 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3678 3549
imp 900 3906
all 3907
all 3908
imp 3909 89
imp 3905 3910
imp 3911 89
imp 3912 89
all 3913
= 415 225
imp 3915 89
all 3916
imp 3917 89
= 59 362
imp 3919 89
all 3920
imp 3921 89
imp 3320 3922
imp 597 3923
all 3924
* 226 362
s 3926
= 169 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 17
= 5 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
= 362 941
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 938 3945
imp 3946 89
= 112 941
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 938 3952
imp 3953 89
imp 3947 3954
imp 500 3955
all 3956
all 3957
imp 3958 89
imp 3940 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3320 3964
imp 3925 3965
imp 3918 3966
= 415 362
imp 3968 89
all 3969
imp 3970 89
= 59 449
imp 3972 89
all 3973
imp 3974 89
imp 632 3975
imp 597 3976
all 3977
= 5 3060
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3059 3983
imp 3984 89
= 449 2521
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 2519 3990
imp 3991 89
= 112 2521
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 2519 3997
imp 3998 89
imp 3992 3999
imp 805 4000
all 4001
all 4002
imp 4003 89
imp 3985 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3487 4009
imp 3978 4010
imp 3971 4011
all 4012
= 501 813
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 811 4018
imp 4019 89
imp 4020 827
imp 805 4021
all 4022
all 4023
imp 4024 89
imp 801 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 632 4030
imp 794 4031
imp 787 4032
all 4033
all 4034
spec 843 5 1354
spec 4035 112 4036
spec 4013 17 4037
spec 3967 1 4038
mp 673 4039 1354
= 8 449
imp 4041 89
all 4042
imp 4043 89
imp 4044 3922
imp 597 4045
spec 4046 1 1354
mp 597 4047 1354
= 128 362
imp 4049 89
all 4050
imp 4051 89
= 25 225
imp 4053 89
all 4054
imp 4055 89
imp 3316 108
imp 4056 4057
spec 125 1 1354
spec 124 112 4059
spec 4058 225 4060
mp 677 4061 1354
mp 4052 4062 1354
mp 3487 4048 4063
intro 4064
intro 4065
gen 4066
mp 684 4040 4067
= 3339 127
imp 4069 89
all 4070
imp 4071 89
imp 3359 108
imp 2670 4073
spec 124 362 4059
spec 4074 112 4075
* 223 449
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 501 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 8 501
imp 4092 89
all 4093
imp 4094 89
imp 4091 4095
= 8 939
imp 4097 89
all 4098
imp 4099 89
imp 948 4100
all 4101
= 8 2149
imp 4103 89
all 4104
imp 4105 89
imp 3048 4106
all 4107
all 4108
spec 848 362 1354
spec 4109 225 4110
spec 4102 17 4111
spec 4096 1 4112
mp 2452 4113 1354
mp 4044 4076 4114
mp 4072 4115 1354
mp 677 4068 4116
imp 2551 3954
imp 1973 4118
all 4119
all 4120
imp 4121 89
all 4122
imp 4123 89
spec 4122 1 1354
= 5 225
imp 4126 89
= 386 449
imp 4128 89
all 4129
imp 4130 89
= 362 3186
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 3185 4136
imp 4137 89
= 127 3186
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 3185 4143
imp 4144 89
imp 4138 4145
imp 4131 4146
= 225 2521
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 2519 4152
imp 4153 89
imp 3992 4154
imp 2360 4155
all 4156
spec 4157 5 1354
spec 4147 1 4158
mp 900 4159 1354
* 246 2149
s 4161
= 7 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 5
= 2201 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
imp 4175 4138
imp 4131 4176
imp 2575 3992
imp 2360 4178
all 4179
spec 4180 5 1354
spec 4177 1 4181
mp 900 4182 1354
mp 2528 4183 1354
mp 3678 4160 4184
intro 4185
= 25 362
imp 4187 89
all 4188
imp 4189 89
spec 2674 225 2675
spec 2681 225 2682
mp 448 4192 1354
mp 4190 4191 4193
mp 4127 4194 1354
mp 900 4186 4195
mp 3549 1354 4196
intro 4197
* 6 501
s 4199
= 169 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 17
= 127 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
subst 2709 5 225 1354 2711
* 444 939
s 4215
= 7 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 5
= 2149 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
* 1969 501
s 4230
= 7 4231
imp 4232 89
all 4233
imp 4234 89
* 1 4231
+ 4236 5
= 127 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4235 4242
imp 4243 89
= 224 4216
imp 4245 89
all 4246
imp 4247 89
+ 4221 127
= 2149 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
* 1969 2149
s 4257
= 1461 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 225
= 2201 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
= 7 4258
imp 4272 89
all 4273
imp 4274 89
+ 4263 5
= 2201 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
= 127 1
imp 4283 4284
imp 4271 4285
* 2008 2201
s 4287
= 169 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 17
= 2508 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
= 7 4288
imp 4302 89
all 4303
imp 4304 89
+ 4293 5
= 2508 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4305 4311
imp 4312 89
imp 4313 104
imp 4301 4314
all 4315
* 246 2508
s 4317
= 169 4318
imp 4319 89
all 4320
imp 4321 89
* 1 4318
+ 4323 17
= 2606 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4322 4329
imp 4330 89
= 7 4318
imp 4332 89
all 4333
imp 4334 89
+ 4323 5
= 2606 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4335 4341
imp 4342 89
imp 4343 104
imp 4331 4344
all 4345
all 4346
= 2627 314
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 312 4352
imp 4353 89
= 2627 326
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 325 4359
imp 4360 89
imp 4361 104
imp 4354 4362
all 4363
all 4364
all 4365
spec 339 939 1354
spec 4366 501 4367
spec 4347 225 4368
spec 4316 112 4369
spec 4286 1 4370
mp 4256 4371 1354
mp 4229 4372 1354
subst 4244 112 1 4373 1354
intro 4374
* 6 2149
s 4376
= 169 4377
imp 4378 89
all 4379
imp 4380 89
* 1 4377
+ 4382 17
= 2201 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4381 4388
imp 4389 89
= 1 362
refl 225
law 4392
subst 4391 225 5 4214 4393
subst 4390 5 225 4394 1354
mp 4229 4375 4395
subst 4213 225 5 4214 4396
mp 3549 1354 4397
intro 4398
mp 4127 4198 4399
intro 4400
dne 4401
intro 4402
intro 4403
gen 4404
gen 4405
mp 3887 4125 4406
intro 4407
intro 4408
mp 3909 1354 1354
intro 4410
intro 4411
mp 3911 1354 4412
intro 4413
dne 4414
mp 3909 4409 4415
intro 4416
mp 3905 1354 1354
intro 4418
intro 4419
mp 3911 1354 4420
intro 4421
dne 4422
mp 3905 4417 4423
intro 4424
mp 3912 4425 1354
mp 4124 1354 4426
intro 4427
gen 4428
mp 3914 4117 4429
intro 4430
dne 4431
mp 3890 1354 4432
intro 4433
gen 4434
mp 3866 3883 4435
intro 4436
dne 4437
mp 3864 1354 4438
intro 4439
gen 4440
mp 3804 3853 4441
intro 4442
dne 4443
intro 4444
= 25 168
imp 4446 89
all 4447
imp 4448 89
imp 186 108
imp 4449 4450
spec 124 193 4059
spec 4451 17 4452
spec 102 1 1354
mp 102 4453 4454
mp 732 4455 1354
mp 632 4445 4456
intro 4457
intro 4458
gen 4459
mp 3828 3852 4460
mp 3807 3815 4461
intro 4462
intro 4463
intro 4464
gen 4465
gen 4466
gen 4467
gen 4468
mp 882 3794 4469
intro 4470
mp 289 1354 1354
intro 4472
intro 4473
mp 291 1354 4474
intro 4475
dne 4476
+ 5 284
= 4478 127
spec 4054 284 1354
* 5 308
+ 17 4481
= 4482 1
= 1 225
refl 127
law 4485
subst 4484 127 285 1354 4486
spec 1604 284 1605
subst 4483 285 127 4487 4488
mp 4479 4480 4489
intro 4490
mp 4056 1354 4491
intro 4492
gen 4493
mp 288 4477 4494
intro 4495
dne 4496
intro 4497
gen 4498
gen 4499
gen 4500
gen 4501
mp 849 4471 4502
intro 4503
= 7 127
imp 4505 89
all 4506
imp 4507 89
* 6 225
s 4509
* 4510 1
* 3892 17
s 4512
= 4511 4513
imp 4514 89
all 4515
imp 4516 89
imp 4508 4517
all 4518
imp 4519 89
all 4520
imp 204 681
imp 597 4522
all 4523
* 6 362
s 4525
* 4526 1
* 2439 17
s 4528
= 4527 4529
imp 4530 89
all 4531
imp 4532 89
imp 732 4533
all 4534
imp 4535 89
all 4536
imp 4537 89
imp 4524 4538
imp 673 4539
spec 749 17 1354
spec 4540 5 4541
mp 787 4542 1354
mp 794 4543 1354
= 386 3892
imp 4545 89
all 4546
imp 4547 89
+ 3897 112
= 5 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 915 3549
imp 900 4557
all 4558
all 4559
imp 4560 89
imp 4556 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
* 308 5
s 4567
* 307 225
+ 4569 17
* 4568 4570
+ 225 4571
= 4572 314
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 312 4577
imp 4578 89
* 3927 112
s 4580
* 3926 449
+ 4582 127
* 4581 4583
+ 449 4584
= 4585 813
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 811 4590
imp 4591 89
imp 820 4592
imp 805 4593
all 4594
all 4595
imp 4596 89
imp 4579 4597
imp 4598 89
s 293
* 278 127
+ 4601 5
* 4600 4602
+ 127 4603
spec 4564 4604 1354
= 25 307
imp 4606 89
all 4607
imp 4608 89
imp 121 2680
spec 175 5 1354
spec 4610 278 4611
= 128 307
imp 4613 89
all 4614
imp 4615 89
= 25 127
imp 4617 89
all 4618
imp 4619 89
= 113 225
imp 4621 89
all 4622
imp 4623 89
imp 3316 121
imp 4624 4625
= 128 17
imp 4627 89
all 4628
imp 4629 89
imp 108 853
imp 4630 4631
all 4632
spec 125 5 1354
spec 4633 112 4634
spec 4626 278 4635
mp 4620 4636 1354
+ 2318 1
= 4638 307
imp 4639 89
all 4640
imp 4641 89
= 128 2318
imp 4643 89
all 4644
imp 4645 89
* 51 225
= 3312 4647
imp 4648 89
all 4649
imp 4650 89
+ 4647 1
= 4652 5
imp 4653 89
all 4654
imp 4655 89
imp 4656 3316
imp 4651 4657
= 3324 17
imp 4659 89
all 4660
imp 4661 89
imp 108 3328
imp 4662 4663
all 4664
spec 125 112 1354
spec 4665 2295 4666
spec 4658 278 4667
= 112 2295
imp 4284 3316
spec 110 112 1354
spec 4670 2295 4671
= 1 2318
spec 56 112 1354
refl 2295
law 4675
subst 4673 2295 112 4674 4676
mp 4669 4672 4677
mp 4646 4668 4678
= 128 127
imp 4680 89
all 4681
imp 4682 89
= 415 246
imp 4684 89
all 4685
imp 4686 89
= 415 223
imp 4688 89
all 4689
imp 4690 89
= 4652 231
imp 4692 89
all 4693
imp 4694 89
imp 3316 4695
imp 4691 4696
= 415 226
imp 4698 89
all 4699
imp 4700 89
+ 1557 1
= 4702 521
imp 4703 89
all 4704
imp 4705 89
imp 108 4706
imp 4701 4707
all 4708
= 4702 148
imp 4710 89
all 4711
imp 4712 89
imp 108 4713
imp 787 4714
all 4715
all 4716
spec 157 51 1354
spec 4717 168 4718
spec 4709 112 4719
spec 4697 112 4720
spec 419 17 1354
mp 4687 4721 4722
spec 92 112 1354
mp 4683 4723 4724
mp 4642 4679 4725
mp 4616 4637 4726
mp 4609 4612 4727
mp 312 1354 4728
* 1 4602
+ 4730 127
* 4731 279
+ 4732 5
= 4604 4733
spec 4574 4731 1354
s 764
* 4736 4570
+ 225 4737
* 1 4570
+ 4739 225
* 4740 308
+ 4741 17
= 4738 4742
* 3892 1
s 4744
* 3891 362
+ 4746 5
* 4745 4747
+ 362 4748
* 1 4747
+ 4750 362
* 4751 3892
+ 4752 5
= 4749 4753
all 4754
* 3927 1
s 4756
* 3926 17
+ 4758 5
* 4757 4759
+ 17 4760
* 1 4759
+ 4762 17
* 4763 3927
+ 4764 5
= 4761 4765
all 4766
all 4767
spec 762 278 1354
spec 4768 127 4769
spec 4755 5 4770
spec 4743 1 4771
mp 4734 4735 4772
intro 4773
mp 4576 4729 4774
intro 4775
mp 4579 1354 4776
* 807 1
= 4778 4584
imp 4779 89
all 4780
imp 4781 89
* 3023 1
= 4783 5
imp 4784 89
all 4785
imp 4786 89
+ 501 5
= 4788 3060
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 3059 4793
imp 4794 89
imp 4787 4795
imp 3067 4796
+ 4746 112
* 4513 4798
= 169 3069
imp 4800 89
all 4801
imp 4802 89
+ 3074 17
= 939 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
* 3069 1
= 4812 5
imp 4813 89
all 4814
imp 4815 89
+ 939 5
= 4817 4804
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4803 4822
imp 4823 89
imp 4816 4824
imp 4811 4825
all 4826
= 169 3686
imp 4828 89
all 4829
imp 4830 89
+ 3691 17
= 2149 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
* 3686 1
= 4840 5
imp 4841 89
all 4842
imp 4843 89
+ 2149 5
= 4845 4832
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4831 4850
imp 4851 89
imp 4844 4852
imp 4839 4853
all 4854
all 4855
= 2201 314
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 312 4861
imp 4862 89
+ 2201 5
= 4864 314
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 312 4869
imp 4870 89
imp 768 4871
imp 4863 4872
all 4873
all 4874
all 4875
spec 782 362 1354
spec 4876 225 4877
spec 4856 5 4878
spec 4827 1 4879
spec 4797 4799 4880
mp 820 4881 1354
= 4778 4581
imp 4883 89
all 4884
imp 4885 89
* 444 449
s 4887
* 4888 127
s 4889
= 4783 4890
imp 4891 89
all 4892
imp 4893 89
* 4890 5
= 4783 4895
imp 4896 89
all 4897
imp 4898 89
imp 4894 4899
= 4812 17
imp 4901 89
all 4902
imp 4903 89
= 4812 69
imp 4905 89
all 4906
imp 4907 89
imp 4904 4908
all 4909
spec 617 4510 1354
spec 4910 4513 4911
spec 4900 4798 4912
= 7 362
imp 4914 89
all 4915
imp 4916 89
* 6 449
s 4918
* 4919 1
= 4920 4890
imp 4921 89
all 4922
imp 4923 89
imp 4917 4924
spec 4925 5 1354
mp 805 4926 1354
mp 4886 4913 4927
mp 4782 4882 4928
intro 4929
intro 4930
gen 4931
gen 4932
mp 4596 4777 4933
intro 4934
mp 4599 4605 4935
intro 4936
mp 4566 1354 4937
intro 4938
gen 4939
mp 4521 4544 4940
intro 4941
dne 4942
intro 4943
intro 4944
intro 4945
gen 4946
gen 4947
gen 4948
gen 4949
mp 844 4504 4950
intro 4951
mp 312 1354 1354
intro 4953
intro 4954
mp 320 1354 4955
intro 4956
dne 4957
mp 312 1354 4958
mp 318 1354 1354
intro 4960
intro 4961
mp 320 1354 4962
intro 4963
dne 4964
+ 362 17
= 4966 4549
imp 4967 89
all 4968
imp 4969 89
= 4744 17
imp 4971 89
all 4972
+ 449 112
+ 3932 127
= 4974 4975
imp 4976 89
all 4977
imp 4978 89
* 8 3892
+ 4980 112
= 4966 4981
spec 4977 8 1354
* 18 3927
+ 4984 127
= 1411 4985
* 5 3892
+ 4987 112
= 1 449
refl 362
law 4990
subst 4989 362 4988 1354 4991
* 17 3927
+ 4993 127
+ 4994 1
= 4995 4985
= 1 112
* 3927 5
= 1 4998
refl 4744
law 5000
subst 4999 4744 17 1354 5001
refl 17
law 5003
subst 4997 17 4744 5002 5004
+ 4994 4998
= 5006 1
* 127 225
* 1 5008
* 1 225
* 5 5008
+ 1020 112
+ 5011 5012
+ 5 5013
+ 5010 5014
+ 5009 5015
+ 1 5016
= 1 4985
= 4985 1
+ 5011 1020
+ 5 5020
+ 5010 5021
+ 5009 5022
+ 1 5023
+ 5024 112
* 225 362
* 5 5026
* 17 5026
* 17 362
+ 5028 5029
+ 17 5030
+ 363 5031
+ 5027 5032
+ 5 5033
+ 5034 127
= 5035 1
+ 5023 112
+ 1 5037
+ 5033 127
+ 5 5039
= 5040 8
= 5039 1
+ 5022 112
+ 5009 5043
+ 5032 127
+ 5027 5045
+ 5027 1
= 5046 5047
= 5045 1
+ 5021 112
+ 5010 5050
+ 5031 127
+ 363 5052
+ 363 1
= 5053 5054
= 5052 1
+ 5020 112
+ 5 5057
+ 5030 127
+ 17 5059
= 5060 25
+ 5030 1
+ 5029 1
+ 5028 5063
= 5062 5064
* 362 449
* 112 5066
+ 5067 5
+ 5068 1
+ 5067 8
= 5069 5070
all 5071
spec 23 5011 1354
spec 5072 1020 5073
spec 5065 112 5074
refl 5058
law 5076
subst 5061 5057 5013 5075 5077
+ 5031 1
+ 17 5062
= 5079 5080
+ 112 8
= 159 5082
all 5083
spec 23 5 1354
spec 5084 5020 5085
spec 5081 112 5086
subst 5056 5058 5014 5078 5087
refl 5051
law 5089
subst 5055 5050 5014 5088 5090
+ 5032 1
+ 363 5079
= 5092 5093
* 17 449
+ 5095 5
+ 5096 1
+ 5095 8
= 5097 5098
all 5099
spec 23 5010 1354
spec 5100 5021 5101
spec 5094 112 5102
subst 5049 5051 5015 5091 5103
refl 5044
law 5105
subst 5048 5043 5015 5104 5106
+ 5033 1
+ 5027 5092
= 5108 5109
* 17 5066
+ 5111 5
+ 5112 1
+ 5111 8
= 5113 5114
all 5115
spec 23 5009 1354
spec 5116 5022 5117
spec 5110 112 5118
subst 5042 5044 5016 5107 5119
refl 5038
law 5121
subst 5041 5037 5016 5120 5122
+ 5034 1
+ 5 5108
= 5124 5125
spec 23 1 1354
spec 22 5023 5127
spec 5126 112 5128
subst 5036 5038 5017 5123 5129
+ 1 127
= 4985 5131
= 4984 1
+ 5008 225
+ 51 5134
* 13 5135
+ 5 17
+ 5026 362
+ 51 5138
* 5137 5139
= 5140 1
+ 5009 5010
+ 1 5142
+ 5143 5021
+ 5027 363
+ 5 5145
+ 5146 5031
= 5147 1
+ 5142 5021
+ 1 5149
+ 5145 5031
+ 5 5151
= 5152 8
+ 5145 1
+ 5027 5054
= 5154 5155
spec 5116 5010 5117
spec 5156 5021 5157
refl 5150
law 5159
subst 5153 5149 5023 5158 5160
+ 5146 1
+ 5 5154
= 5162 5163
spec 22 5142 5127
spec 5164 5021 5165
subst 5148 5150 5024 5161 5166
* 1 5135
* 5 5135
+ 5168 5169
* 5 5139
* 17 5139
+ 5171 5172
= 5173 1
+ 5143 5169
+ 5146 5172
= 5176 5162
= 5172 1
* 5 5134
+ 1528 5179
* 17 5138
+ 1530 5181
= 5182 1
+ 5 5179
+ 17 5181
= 5185 25
+ 5026 1
* 17 5187
+ 5028 70
= 5188 5189
spec 1544 5008 1545
spec 5190 225 5191
refl 5184
law 5193
subst 5186 5179 5020 5192 5194
+ 1 5181
= 5182 5196
refl 5180
law 5198
subst 5197 1528 5 1534 5199
subst 5183 5184 5021 5195 5200
spec 1540 5134 1546
subst 5178 5180 5021 5201 5202
refl 5175
law 5204
subst 5177 5169 5021 5203 5205
+ 1 5172
= 5173 5207
= 5171 1
* 1 5134
+ 52 5210
* 5 5138
+ 1528 5212
= 5213 1
+ 1 5210
+ 5 5212
= 5216 8
* 5 5187
+ 5027 59
= 5218 5219
spec 74 1 1354
spec 73 5008 5221
spec 5220 225 5222
refl 5215
law 5224
subst 5217 5210 5142 5223 5225
+ 1 5212
= 5213 5227
spec 53 1 1354
refl 5211
law 5230
subst 5228 52 1 5229 5231
subst 5214 5215 5143 5226 5232
* 5 415
+ 1528 59
= 5234 5235
spec 73 51 5221
spec 5236 5134 5237
subst 5209 5211 5143 5233 5238
refl 5170
law 5240
subst 5208 5168 5143 5239 5241
subst 5174 5175 5144 5206 5242
* 5137 1
+ 59 70
= 5244 5245
spec 80 1 1354
spec 79 5 5247
spec 5246 5135 5248
subst 5141 5170 5144 5243 5249
subst 5141 5144 5024 5167 5250
* 13 3892
* 5137 3927
= 5253 5244
= 3927 1
+ 5134 51
+ 5138 51
= 5257 1
+ 51 225
+ 5008 5259
+ 5026 415
+ 51 5187
= 5261 5262
+ 5066 8
+ 5066 1
+ 5 5265
= 5264 5266
all 5267
spec 34 5008 1354
spec 5268 51 5269
spec 5263 225 5270
+ 5008 1387
+ 5026 1135
= 5273 5187
+ 1 362
= 3324 5275
spec 15 225 1354
spec 5276 51 5277
refl 5272
law 5279
subst 5274 1387 5259 5278 5280
+ 5138 1
+ 5026 3324
= 5282 5283
+ 5066 5
+ 5285 1
= 5286 5264
all 5287
spec 23 5008 1354
spec 5288 225 5289
spec 5284 51 5290
subst 5258 5272 5260 5281 5291
subst 5258 5260 5135 5271 5292
s 5134
= 1 5257
+ 5134 0
s 5296
+ 5138 0
s 5298
= 5299 193
add0 5134
law 5301
refl 5297
law 5303
subst 5300 5296 5134 5302 5304
addS 5134 0
law 5306
subst 5258 5297 5294 5305 5307
refl 5256
law 5309
subst 5295 5256 5294 5308 5310
= 3927 193
= 3926 1
+ 51 127
* 5314 225
* 5259 362
= 5316 1
+ 225 5008
spec 5276 5008 5277
+ 4647 5008
* 51 362
+ 5321 5026
+ 1 5026
= 5322 5323
spec 56 225 1354
refl 5320
law 5326
subst 5324 4647 225 5325 5327
* 5259 1
* 225 1
+ 55 5330
= 5329 5331
spec 1595 127 1596
spec 5332 225 5333
subst 5317 5320 5318 5328 5334
subst 5317 5318 5134 5319 5335
* 1 362
= 3926 5337
= 226 1
+ 1 225
= 3312 5340
spec 15 127 1354
spec 5341 51 5342
= 1 1387
= 1387 1
+ 127 0
s 5346
+ 225 0
s 5348
= 5349 193
add0 127
law 5351
refl 5347
law 5353
subst 5350 5346 127 5352 5354
addS 127 0
law 5356
subst 5345 5347 223 5355 5357
refl 1126
law 5359
subst 5344 1126 223 5358 5360
subst 5339 1126 5314 5343 5361
refl 3891
law 5363
subst 5338 223 5314 5362 5364
subst 5313 5315 5134 5336 5365
refl 3892
law 5367
subst 5312 3891 5134 5366 5368
subst 5255 5294 5256 5311 5369
subst 5255 5256 5135 5293 5370
refl 5252
law 5372
subst 5254 3892 5135 5371 5373
= 4984 3932
spec 1604 1 1605
refl 4980
law 5377
subst 5375 8 13 5376 5378
subst 5133 5252 5136 5374 5379
subst 5133 5136 5024 5251 5380
refl 4981
law 5382
subst 5132 4980 5024 5381 5383
subst 5019 5025 5017 5130 5384
subst 5018 4981 5017 5385 5383
+ 5014 5143
+ 5029 127
+ 5028 5388
+ 17 5389
+ 5390 5146
= 5391 1
+ 5010 5013
+ 5009 5393
+ 1 5394
+ 5 5395
+ 363 5389
+ 5027 5397
+ 5 5398
+ 17 5399
= 5400 1
+ 5 5394
+ 1 5402
+ 17 5398
+ 5 5404
= 5405 8
= 5404 1
+ 5 5393
+ 5009 5408
+ 17 5397
+ 5027 5410
= 5411 5047
+ 17 5054
+ 363 25
= 5413 5414
+ 5 113
= 5082 5416
all 5417
spec 34 5 1354
spec 5418 5010 5419
spec 5415 5013 5420
refl 5409
law 5422
subst 5412 5408 5015 5421 5423
+ 17 5047
+ 5027 25
= 5425 5426
spec 5418 5009 5419
spec 5427 5393 5428
subst 5407 5409 5016 5424 5429
refl 5403
law 5431
subst 5406 5402 5016 5430 5432
spec 5418 1 5419
spec 32 5394 5434
subst 5401 5403 5017 5433 5435
+ 5013 5143
+ 5 5437
+ 5389 5146
+ 17 5439
= 5440 25
= 5439 1
+ 5010 5012
+ 5009 5443
+ 1 5444
+ 5011 5445
+ 363 5388
+ 5027 5447
+ 5 5448
+ 5028 5449
= 5450 1
+ 5011 5444
+ 1 5452
+ 5028 5448
+ 5 5454
= 5455 8
= 5454 1
+ 5011 5443
+ 5009 5458
+ 5028 5447
+ 5027 5460
= 5461 5047
+ 5028 5054
+ 5028 1
+ 363 5464
= 5463 5465
+ 5067 1
+ 5 5467
= 5070 5468
all 5469
spec 34 5011 1354
spec 5470 5010 5471
spec 5466 5012 5472
refl 5459
law 5474
subst 5462 5458 5393 5473 5475
+ 5028 5047
+ 5027 5464
= 5477 5478
spec 5470 5009 5471
spec 5479 5443 5480
subst 5457 5459 5394 5476 5481
refl 5453
law 5483
subst 5456 5452 5394 5482 5484
+ 5028 8
+ 5 5464
= 5486 5487
spec 5470 1 5471
spec 5488 5444 5489
subst 5451 5453 5395 5485 5490
+ 5012 5143
+ 5011 5492
+ 5388 5146
+ 5028 5494
= 5495 5464
= 5494 1
+ 5010 112
+ 5009 5498
+ 1 5499
+ 1020 5500
+ 363 127
+ 5027 5502
+ 5 5503
+ 5029 5504
= 5505 1
+ 1020 5499
+ 1 5507
+ 5029 5503
+ 5 5509
= 5510 8
= 5509 1
+ 1020 5498
+ 5009 5513
+ 5029 5502
+ 5027 5515
= 5516 5047
+ 5029 5054
+ 363 5063
= 5518 5519
* 112 449
+ 5521 8
+ 5521 1
+ 5 5523
= 5522 5524
all 5525
spec 34 1020 1354
spec 5526 5010 5527
spec 5520 112 5528
refl 5514
law 5530
subst 5517 5513 5443 5529 5531
+ 5029 5047
+ 5027 5063
= 5533 5534
spec 5526 5009 5527
spec 5535 5498 5536
subst 5512 5514 5444 5532 5537
refl 5508
law 5539
subst 5511 5507 5444 5538 5540
+ 5029 8
+ 5 5063
= 5542 5543
spec 5526 1 5527
spec 5544 5499 5545
subst 5506 5508 5445 5541 5546
+ 112 5143
+ 1020 5548
+ 127 5146
+ 5029 5550
= 5551 5063
= 5550 1
+ 112 5142
+ 1 5554
+ 127 5145
+ 5 5556
= 5557 8
= 5556 1
+ 112 5010
+ 5009 5560
+ 127 363
+ 5027 5562
= 5563 5047
= 128 5131
spec 15 112 1354
spec 5565 5010 5566
refl 5561
law 5568
subst 5564 5560 5498 5567 5569
+ 127 5047
+ 5027 128
= 5571 5572
+ 225 8
+ 5 3312
= 5574 5575
all 5576
spec 34 112 1354
spec 5577 5009 5578
spec 5573 5010 5579
subst 5559 5561 5499 5570 5580
refl 5555
law 5582
subst 5558 5554 5499 5581 5583
+ 127 8
+ 5 128
= 5585 5586
spec 5577 1 5578
spec 5587 5142 5588
subst 5553 5555 5500 5584 5589
refl 5549
law 5591
subst 5552 5548 5500 5590 5592
+ 5388 1
+ 5029 128
= 5594 5595
+ 5521 5
+ 5597 1
= 5598 5522
all 5599
spec 23 1020 1354
spec 5600 112 5601
spec 5596 5143 5602
subst 5497 5549 5501 5593 5603
subst 5497 5501 5445 5547 5604
refl 5493
law 5606
subst 5496 5492 5445 5605 5607
+ 5389 1
+ 5028 5594
= 5609 5610
spec 5072 5012 5073
spec 5611 5143 5612
subst 5442 5493 5446 5608 5613
subst 5442 5446 5395 5491 5614
refl 5438
law 5616
subst 5441 5437 5395 5615 5617
+ 5390 1
+ 17 5609
= 5619 5620
spec 5084 5013 5085
spec 5621 5143 5622
subst 5392 5438 5396 5618 5623
subst 5392 5396 5017 5436 5624
+ 5014 4744
+ 5390 4998
= 5627 5619
= 4998 1
* 5135 1
* 5139 5
= 5631 1
* 5134 1
+ 55 5633
* 5138 5
+ 343 5635
= 5636 1
+ 1 5633
+ 5 5635
= 5639 8
= 5635 1
* 5008 1
+ 5642 5330
* 5026 5
* 362 5
+ 5644 5645
= 5646 1
+ 5009 5330
+ 5027 5645
= 5649 5047
* 362 1
= 5651 5337
spec 66 225 1354
spec 5652 1 5653
refl 5648
law 5655
subst 5650 5330 5010 5654 5656
+ 1 5645
= 5646 5658
= 5644 1
* 127 5010
* 225 363
= 5662 1
* 1 127
* 5664 225
* 1020 1
* 5 5330
= 5666 5667
spec 86 1 1354
spec 85 127 5669
spec 5668 225 5670
* 127 1
* 5672 225
* 225 5
* 5674 362
= 5675 5337
= 5330 5010
spec 66 127 1354
spec 5677 1 5678
refl 5673
law 5680
subst 5676 5672 5664 5679 5681
= 1 5675
* 5674 1
* 225 59
= 5684 5685
* 5645 1
* 362 59
= 5687 5688
all 5689
spec 86 127 1354
spec 5690 1 5691
spec 5686 225 5692
subst 5683 5673 5661 5693 5681
subst 5663 5673 5665 5682 5694
subst 5663 5665 5009 5671 5695
* 127 5330
* 225 5645
= 5698 5330
refl 5697
law 5700
subst 5699 5330 5010 5654 5701
* 5026 1
* 225 5651
= 5703 5704
spec 5690 225 5691
spec 5705 1 5706
subst 5660 5697 5661 5702 5707
subst 5660 5661 5009 5696 5708
refl 5643
law 5710
subst 5659 5642 5009 5709 5711
subst 5647 5648 5142 5657 5712
* 5138 1
+ 5703 5651
= 5714 5715
* 5285 1
* 5066 1
+ 5718 59
= 5717 5719
all 5720
spec 80 5008 1354
spec 5721 225 5722
spec 5716 1 5723
subst 5641 5643 5142 5713 5724
refl 5638
law 5726
subst 5640 5633 5142 5725 5727
+ 1 5635
= 5636 5729
refl 5634
law 5731
subst 5730 55 1 1713 5732
subst 5637 5638 5143 5728 5733
* 5139 1
+ 55 5714
= 5735 5736
spec 1595 5134 1596
spec 5737 1 5738
subst 5632 5634 5143 5734 5739
= 4998 64
subst 5741 3892 5135 5371 5001
subst 5629 5630 5143 5740 5742
refl 5626
law 5744
subst 5628 4744 5143 5743 5745
+ 1 4998
= 5006 5747
= 4994 1
= 4994 5131
= 4993 1
= 4993 70
refl 4987
law 5753
subst 5752 3892 5135 5371 5754
subst 5751 5169 5021 5203 5755
refl 4988
law 5757
subst 5750 4987 5021 5756 5758
subst 5749 5050 5014 5088 5759
+ 4988 4744
refl 5761
law 5762
subst 5748 4988 5014 5760 5763
subst 5007 5626 5387 5746 5764
subst 5007 5387 5017 5625 5765
subst 5007 5017 4981 5386 5766
subst 4996 4744 17 5005 5767
subst 4986 4988 362 4992 5768
mp 4982 4983 5769
intro 5770
mp 4979 1354 5771
intro 5772
gen 5773
mp 4973 1354 5774
intro 5775
dne 5776
mp 4970 1354 5777
intro 5778
gen 5779
mp 317 4965 5780
intro 5781
dne 5782
mp 773 4959 5783
intro 5784
intro 5785
intro 5786
gen 5787
gen 5788
gen 5789
gen 5790
gen 5791
mp 783 4952 5792
intro 5793
* 127 112
+ 5795 17
* 883 5796
+ 112 5797
= 5798 1
* 1 1819
* 17 112
* 1 5801
* 17 1094
* 1 5803
+ 17 5801
+ 5 5805
+ 5804 5806
+ 5802 5807
+ 5800 5808
+ 64 5809
* 5 5796
+ 5811 112
* 5812 223
+ 5813 17
= 1 5814
= 5814 1
+ 5804 5805
+ 5802 5817
+ 5800 5818
+ 64 5819
+ 5820 5
* 5 17
* 5 2122
* 5 1677
* 127 127
* 112 5825
* 5 5826
+ 112 1677
+ 5827 5828
+ 5824 5829
+ 5823 5830
+ 5822 5831
+ 5832 17
= 5833 1
+ 5819 5
+ 64 5835
+ 5831 17
+ 5822 5837
+ 5822 1
= 5838 5839
= 5837 1
+ 5818 5
+ 5800 5842
+ 5830 17
+ 5823 5844
+ 5823 1
= 5845 5846
= 5844 1
+ 5817 5
+ 5802 5849
+ 5829 17
+ 5824 5851
+ 5824 1
= 5852 5853
= 5851 1
+ 5805 5
+ 5804 5856
+ 5828 17
+ 5827 5858
+ 5827 1
= 5859 5860
= 5858 1
+ 5 5801
+ 17 5863
+ 112 25
+ 17 113
= 5865 5866
all 5587
spec 34 17 1354
spec 5868 5 5869
spec 5867 5801 5870
+ 5801 5
+ 17 5872
+ 1677 17
+ 112 5874
= 5875 113
+ 1677 1
+ 1 1677
= 5877 5878
spec 15 5801 1354
spec 5879 5 5880
refl 5873
law 5882
subst 5876 5872 5863 5881 5883
+ 5828 1
+ 112 5877
= 5885 5886
+ 3402 1
= 5888 5585
all 5889
spec 23 17 1354
spec 5890 5801 5891
spec 5887 5 5892
subst 5862 5873 5864 5884 5893
subst 5862 5864 5806 5871 5894
refl 5857
law 5896
subst 5861 5856 5806 5895 5897
+ 5829 1
+ 5827 5885
= 5899 5900
* 225 225
* 127 5902
* 17 5903
+ 5904 5
+ 5905 1
+ 5904 8
= 5906 5907
all 5908
spec 23 5804 1354
spec 5909 5805 5910
spec 5901 5 5911
subst 5855 5857 5807 5898 5912
refl 5850
law 5914
subst 5854 5849 5807 5913 5915
+ 5830 1
+ 5824 5899
= 5917 5918
* 17 5008
+ 5920 5
+ 5921 1
+ 5920 8
= 5922 5923
all 5924
spec 23 5802 1354
spec 5925 5817 5926
spec 5919 5 5927
subst 5848 5850 5808 5916 5928
refl 5843
law 5930
subst 5847 5842 5808 5929 5931
+ 5831 1
+ 5823 5917
= 5933 5934
* 17 989
+ 5936 5
+ 5937 1
+ 5936 8
= 5938 5939
all 5940
spec 23 5800 1354
spec 5941 5818 5942
spec 5935 5 5943
subst 5841 5843 5809 5932 5944
refl 5836
law 5946
subst 5840 5835 5809 5945 5947
+ 5832 1
+ 5822 5933
= 5949 5950
+ 5872 1
+ 5801 8
= 5952 5953
all 5954
spec 23 64 1354
spec 5955 5819 5956
spec 5951 5 5957
subst 5834 5836 5810 5948 5958
= 5814 42
= 5813 1
+ 5802 17
+ 64 5962
+ 51 112
* 5963 5964
+ 5824 112
+ 5822 5966
* 5967 5314
= 5968 1
+ 64 5800
+ 5970 5818
+ 5822 5823
+ 5972 1
+ 5822 5846
= 5973 5974
spec 5955 5800 5956
spec 5975 5818 5976
* 64 5964
* 5962 5964
+ 5978 5979
* 5822 5314
* 5966 5314
+ 5981 5982
= 5983 1
+ 5970 5979
+ 5972 5982
= 5986 5973
= 5982 1
+ 5802 5804
+ 5989 5805
+ 5824 5827
+ 5991 1
+ 5824 5860
= 5992 5993
spec 5925 5804 5926
spec 5994 5805 5995
* 5802 5964
* 17 5964
+ 5997 5998
* 5824 5314
* 112 5314
+ 6000 6001
= 6002 1
+ 5989 5998
+ 5991 6001
= 6005 5992
= 6001 1
+ 1530 5801
* 112 51
+ 6009 1677
= 6010 5878
spec 53 17 1354
refl 6008
law 6013
subst 6011 1530 17 6012 6014
* 112 415
+ 6009 606
= 6016 6017
* 127 8
* 127 5
+ 6020 5672
= 6019 6021
all 6022
spec 74 17 1354
spec 6023 51 6024
spec 6018 112 6025
subst 6007 6008 5805 6015 6026
refl 6004
law 6028
subst 6006 5998 5805 6027 6029
+ 1 6001
= 6002 6031
= 6000 1
* 5802 51
* 5802 112
+ 6034 6035
* 5824 51
* 5824 127
+ 6037 6038
= 6039 1
+ 5802 6035
+ 5824 6038
= 6042 5853
= 6038 1
* 5801 112
* 1 6045
* 1677 127
* 5 6047
= 6048 59
* 1677 1
* 112 5672
= 6050 6051
* 6020 1
* 127 59
= 6053 6054
all 6055
spec 86 17 1354
spec 6056 112 6057
spec 6052 112 6058
refl 6046
law 6060
subst 6049 6045 5803 6059 6061
* 5824 1
* 5 6050
= 6063 6064
spec 85 5801 5669
spec 6065 112 6066
subst 6044 6046 5804 6062 6067
refl 6041
law 6069
subst 6043 6035 5804 6068 6070
+ 1 6038
= 6039 6072
spec 53 5802 1354
refl 6036
law 6075
subst 6073 6034 5802 6074 6076
subst 6040 6041 5989 6071 6077
* 5824 415
+ 6037 6063
= 6079 6080
* 5920 8
* 5920 5
* 5920 1
+ 6083 6084
= 6082 6085
all 6086
spec 74 5802 1354
spec 6087 51 6088
spec 6081 112 6089
subst 6033 6036 5989 6078 6090
refl 5999
law 6092
subst 6032 5997 5989 6091 6093
subst 6003 6004 5990 6030 6094
* 5966 1
+ 6063 606
= 6096 6097
* 5921 1
+ 6084 59
= 6099 6100
all 6101
spec 80 5802 1354
spec 6102 17 6103
spec 6098 5964 6104
subst 5988 5999 5990 6095 6105
subst 5988 5990 5818 5996 6106
refl 5985
law 6108
subst 5987 5979 5818 6107 6109
+ 1 5982
= 5983 6111
= 5981 1
* 64 51
* 64 112
+ 6114 6115
* 5822 51
* 5822 127
+ 6117 6118
= 6119 1
+ 64 6115
+ 5822 6118
= 6122 5839
* 5822 1
* 5 70
= 6124 6125
spec 85 5 5669
spec 6126 112 6127
refl 6121
law 6129
subst 6123 6115 5800 6128 6130
+ 1 6118
= 6119 6132
spec 53 64 1354
refl 6116
law 6135
subst 6133 6114 64 6134 6136
subst 6120 6121 5970 6131 6137
* 5822 415
+ 6117 6124
= 6139 6140
* 5801 8
* 5801 5
* 5801 1
+ 6143 6144
= 6142 6145
all 6146
spec 74 64 1354
spec 6147 51 6148
spec 6141 112 6149
subst 6113 6116 5970 6138 6150
refl 5980
law 6152
subst 6112 5978 5970 6151 6153
subst 5984 5985 5971 6110 6154
* 5967 1
+ 6124 6096
= 6156 6157
* 5872 1
+ 6144 59
= 6159 6160
all 6161
spec 80 64 1354
spec 6162 5962 6163
spec 6158 5964 6164
subst 5969 5980 5971 6155 6165
subst 5969 5971 5820 5977 6166
* 5963 246
* 5967 223
= 6169 6156
= 223 1
spec 5565 51 5566
= 1 1126
= 1126 1
= 5347 193
add0 112
law 6176
refl 1419
law 6178
subst 6175 1418 112 6177 6179
addS 112 0
law 6181
subst 6174 1419 246 6180 6182
refl 1371
law 6184
subst 6173 1371 246 6183 6185
subst 6171 1371 5964 6172 6186
refl 6168
law 6188
subst 6170 246 5964 6187 6189
* 1 223
= 5813 6191
= 5812 1
+ 64 5802
+ 6194 17
+ 5822 5824
+ 6196 1
+ 5822 5853
= 6197 6198
spec 5955 5802 5956
spec 6199 17 6200
= 5812 1411
= 5811 1
* 1 5863
* 5 25
+ 5822 59
= 6205 6206
spec 73 5 5221
spec 6207 5801 6208
= 5811 59
= 5796 1
= 5796 42
= 5672 5664
spec 66 112 1354
spec 6213 17 6214
refl 752
law 6216
subst 6212 662 5801 6215 6217
subst 6211 5872 5863 5881 6218
refl 755
law 6220
subst 6210 752 5863 6219 6221
subst 6203 6204 6194 6209 6222
refl 756
law 6224
subst 6202 755 6194 6223 6225
subst 6193 6195 5963 6201 6226
refl 757
law 6228
subst 6192 756 5963 6227 6229
subst 5961 6168 5965 6190 6230
subst 5961 5965 5820 6167 6231
refl 758
law 6233
subst 5960 757 5820 6232 6234
subst 5816 5821 5810 5959 6235
subst 5815 758 5810 6236 6234
+ 5804 5863
+ 5802 6238
+ 5800 6239
+ 64 6240
+ 17 6241
+ 17 1677
+ 5827 6243
+ 5824 6244
+ 5823 6245
+ 5822 6246
+ 112 6247
= 6248 1
+ 17 6240
+ 64 6250
+ 112 6246
+ 5822 6252
= 6253 5839
= 6252 1
+ 17 6239
+ 5800 6256
+ 112 6245
+ 5823 6258
= 6259 5846
= 6258 1
+ 17 6238
+ 5802 6262
+ 112 6244
+ 5824 6264
= 6265 5853
= 6264 1
+ 5804 5864
+ 112 6243
+ 5827 6269
= 6270 5860
refl 6268
law 6272
subst 6271 5864 5806 5871 6273
+ 112 5860
+ 5827 113
= 6275 6276
spec 5868 5804 5869
spec 6277 5863 6278
subst 6267 6268 5807 6274 6279
refl 6263
law 6281
subst 6266 6262 5807 6280 6282
+ 112 5853
+ 5824 113
= 6284 6285
spec 5868 5802 5869
spec 6286 6238 6287
subst 6261 6263 5808 6283 6288
refl 6257
law 6290
subst 6260 6256 5808 6289 6291
+ 112 5846
+ 5823 113
= 6293 6294
spec 5868 5800 5869
spec 6295 6239 6296
subst 6255 6257 5809 6292 6297
refl 6251
law 6299
subst 6254 6250 5809 6298 6300
+ 112 5839
+ 5822 113
= 6302 6303
spec 5868 64 5869
spec 6304 6240 6305
subst 6249 6251 5810 6301 6306
= 5798 113
= 5797 1
+ 1 548
+ 51 6310
* 6311 5863
+ 5 1761
+ 51 6313
* 6314 6243
= 6315 1
+ 5800 5989
+ 64 6317
+ 5863 6318
+ 5823 5991
+ 5822 6320
+ 6243 6321
= 6322 1
+ 5804 5801
+ 5802 6324
+ 5800 6325
+ 64 6326
+ 5 6327
+ 5827 1677
+ 5824 6329
+ 5823 6330
+ 5822 6331
+ 17 6332
= 6333 1
+ 5 6326
+ 64 6335
+ 17 6331
+ 5822 6337
= 6338 5839
= 6337 1
+ 5 6325
+ 5800 6341
+ 17 6330
+ 5823 6343
= 6344 5846
= 6343 1
+ 5 6324
+ 5802 6347
+ 17 6329
+ 5824 6349
= 6350 5853
+ 17 5860
+ 5827 25
= 6352 6353
spec 5418 5804 5419
spec 6354 5801 6355
refl 6348
law 6357
subst 6351 6347 6238 6356 6358
+ 17 5853
+ 5824 25
= 6360 6361
spec 5418 5802 5419
spec 6362 6324 6363
subst 6346 6348 6239 6359 6364
refl 6342
law 6366
subst 6345 6341 6239 6365 6367
+ 17 5846
+ 5823 25
= 6369 6370
spec 5418 5800 5419
spec 6371 6325 6372
subst 6340 6342 6240 6368 6373
refl 6336
law 6375
subst 6339 6335 6240 6374 6376
+ 17 5839
+ 5822 25
= 6378 6379
spec 5418 64 5419
spec 6380 6326 6381
subst 6334 6336 6241 6377 6382
+ 5801 6318
+ 5 6384
+ 1677 6321
+ 17 6386
= 6387 25
= 6386 1
+ 5801 6317
+ 64 6390
+ 1677 6320
+ 5822 6392
= 6393 5839
= 6392 1
+ 5801 5989
+ 5800 6396
+ 1677 5991
+ 5823 6398
= 6399 5846
= 6398 1
+ 5801 5804
+ 5802 6402
+ 1677 5827
+ 5824 6404
= 6405 5853
spec 5879 5804 5880
refl 6403
law 6408
subst 6406 6402 6324 6407 6409
+ 1677 5853
+ 5824 5877
= 6411 6412
+ 5008 8
+ 5008 1
+ 5 6415
= 6414 6416
all 6417
spec 34 5801 1354
spec 6418 5802 6419
spec 6413 5804 6420
subst 6401 6403 6325 6410 6421
refl 6397
law 6423
subst 6400 6396 6325 6422 6424
+ 1677 5846
+ 5823 5877
= 6426 6427
spec 6418 5800 6419
spec 6428 5989 6429
subst 6395 6397 6326 6425 6430
refl 6391
law 6432
subst 6394 6390 6326 6431 6433
+ 1677 5839
+ 5822 5877
= 6435 6436
spec 6418 64 6419
spec 6437 6317 6438
subst 6389 6391 6327 6434 6439
refl 6385
law 6441
subst 6388 6384 6327 6440 6442
+ 6243 1
+ 17 5877
= 6444 6445
spec 5084 5801 5085
spec 6446 6318 6447
subst 6323 6385 6328 6443 6448
subst 6323 6328 6241 6383 6449
* 51 5863
* 6310 5863
+ 6451 6452
* 51 6243
* 6313 6243
+ 6454 6455
= 6456 1
+ 5863 6452
+ 6243 6455
= 6459 6444
= 6455 1
+ 5800 5804
+ 6194 6462
+ 5823 5827
+ 6196 6464
= 6465 1
+ 5802 6462
+ 64 6467
+ 5824 6464
+ 5822 6469
= 6470 5839
+ 5824 5846
+ 5823 5853
= 6472 6473
+ 5920 1
+ 5 6475
= 5923 6476
all 6477
spec 34 5802 1354
spec 6478 5800 6479
spec 6474 5804 6480
refl 6468
law 6482
subst 6471 6467 6317 6481 6483
spec 6199 6462 6200
subst 6466 6468 6318 6484 6485
* 548 5863
+ 6204 6487
* 5 6243
* 1761 6243
+ 6489 6490
= 6491 1
+ 6194 6487
+ 6196 6490
= 6494 6197
= 6490 1
* 548 5
* 548 5801
+ 6497 6498
* 1761 17
* 1761 1677
+ 6500 6501
= 6502 1
+ 5800 6498
+ 5823 6501
= 6505 5846
= 6501 1
* 112 5801
* 1 6508
* 127 1677
* 5 6510
= 6511 59
= 6510 1
* 662 112
* 5795 127
= 6515 5664
refl 6514
law 6517
subst 6516 662 5801 6215 6518
= 1 6515
* 5795 1
* 127 606
= 6521 6522
all 5686
spec 86 112 1354
spec 6524 17 6525
spec 6523 112 6526
subst 6520 6514 6508 6527 6518
subst 6513 6514 6045 6519 6528
subst 6513 6045 5803 6059 6529
refl 6509
law 6531
subst 6512 6508 5803 6530 6532
* 1761 1
* 5 5672
= 6534 6535
spec 85 112 5669
spec 6536 5801 6537
subst 6507 6509 5804 6533 6538
refl 6504
law 6540
subst 6506 6498 5804 6539 6541
+ 1 6501
= 6502 6543
= 6500 1
* 1 148
* 5 146
= 6547 59
spec 6213 5 6214
refl 6546
law 6550
subst 6548 148 1819 6549 6551
spec 6536 5 6537
subst 6545 6546 5800 6552 6553
refl 6499
law 6555
subst 6544 6497 5800 6554 6556
subst 6503 6504 6462 6542 6557
* 1761 25
+ 6500 6534
= 6559 6560
* 17 225
* 6562 8
* 6562 5
* 6562 1
+ 6564 6565
= 6563 6566
all 6567
spec 74 548 1354
spec 6568 5 6569
spec 6561 5801 6570
subst 6496 6499 6462 6558 6571
refl 6493
law 6573
subst 6495 6487 6462 6572 6574
+ 1 6490
= 6491 6576
refl 6488
law 6578
subst 6577 6204 6194 6209 6579
subst 6492 6493 6463 6575 6580
* 6313 1
+ 59 6534
= 6582 6583
spec 79 548 5247
spec 6584 5863 6585
subst 6461 6488 6463 6581 6586
subst 6461 6463 6318 6486 6587
refl 6458
law 6589
subst 6460 6452 6318 6588 6590
+ 1 6455
= 6456 6592
= 6454 1
* 51 5801
+ 343 6595
* 51 1677
+ 1557 6597
= 6598 1
+ 5 6595
+ 17 6597
= 6601 25
spec 56 5801 1354
refl 6600
law 6604
subst 6602 6595 5801 6603 6605
+ 1 6597
= 6598 6607
refl 6596
law 6609
subst 6608 343 5 1563 6610
subst 6599 6600 5863 6606 6611
* 51 25
+ 1557 55
= 6613 6614
spec 1580 5 1581
spec 6615 5801 6616
subst 6594 6596 5863 6612 6617
refl 6453
law 6619
subst 6593 6451 5863 6618 6620
subst 6457 6458 6319 6591 6621
* 6314 1
+ 55 6582
= 6623 6624
spec 1595 6310 1596
spec 6625 5863 6626
subst 6316 6453 6319 6622 6627
subst 6316 6319 6241 6450 6628
* 6311 752
* 6314 5796
= 6631 6623
refl 6630
law 6633
subst 6632 752 5863 6219 6634
* 1 5796
= 5797 6636
= 883 1
+ 6310 51
+ 6313 51
= 6640 1
+ 51 548
+ 1 6642
+ 5 415
= 6644 1511
spec 34 1 1354
spec 33 51 6646
spec 6645 548 6647
+ 548 51
+ 1 6649
+ 1761 51
+ 5 6651
= 6652 8
+ 1761 1
+ 1 1761
= 6654 6655
spec 15 548 1354
spec 6656 51 6657
refl 6650
law 6659
subst 6653 6649 6642 6658 6660
+ 6313 1
+ 5 6654
= 6662 6663
spec 22 548 5127
spec 6664 51 6665
subst 6641 6650 6643 6661 6666
subst 6641 6643 6311 6648 6667
s 6310
= 1 6640
+ 6310 0
s 6671
+ 6313 0
s 6673
= 6674 193
add0 6310
law 6676
refl 6672
law 6678
subst 6675 6671 6310 6677 6679
addS 6310 0
law 6681
subst 6641 6672 6669 6680 6682
refl 6639
law 6684
subst 6670 6639 6669 6683 6685
= 883 193
= 231 1
* 5964 1
* 5314 5
= 6690 1
+ 55 606
+ 343 6020
= 6693 1
+ 1 606
+ 5 6020
= 6696 8
spec 6213 1 6214
refl 6695
law 6699
subst 6697 606 548 6698 6700
+ 1 6020
= 6693 6702
refl 6692
law 6704
subst 6703 55 1 1713 6705
subst 6694 6695 6310 6701 6706
* 5314 1
+ 55 5672
= 6708 6709
spec 1595 112 1596
spec 6710 1 6711
subst 6691 6692 6310 6707 6712
= 231 64
refl 251
law 6715
subst 6714 246 5964 6187 6716
subst 6688 6689 6310 6713 6717
refl 751
law 6719
subst 6687 251 6310 6718 6720
subst 6638 6669 6639 6686 6721
subst 6638 6639 6311 6668 6722
refl 753
law 6724
subst 6637 751 6311 6723 6725
subst 6309 6630 6312 6635 6726
subst 6309 6312 6241 6629 6727
refl 754
law 6729
subst 6308 753 6241 6728 6730
subst 5799 6242 5810 6307 6731
subst 5799 5810 758 6237 6732
gen 6733
gen 6734
gen 6735
gen 6736
mp 763 5794 6737
intro 6738
imp 732 4517
all 6740
imp 6741 89
all 6742
imp 6743 89
imp 204 6744
all 6745
spec 6745 1 1354
spec 92 1 1354
mp 92 6747 6748
intro 6749
imp 263 4517
all 6751
imp 6752 89
all 6753
imp 6754 89
imp 219 6755
imp 6745 6756
all 6757
= 7 0
imp 6759 89
all 6760
imp 6761 89
imp 6762 741
all 6763
imp 6764 89
all 6765
imp 6766 89
imp 97 6767
ind 6745
* 6 112
s 6770
* 6771 1
* 279 0
s 6773
= 6772 6774
imp 6775 89
all 6776
imp 6777 89
imp 6762 6778
all 6779
spec 6765 0 1354
spec 181 1 1354
imp 97 186
imp 361 6783
= 386 17
imp 6785 89
all 6786
imp 6787 89
imp 108 1934
imp 6788 6789
all 6790
spec 125 193 1354
spec 6791 0 6792
spec 6784 1 6793
mp 6762 6794 1354
spec 97 1 1354
mp 97 6795 6796
mp 180 6782 6797
intro 6798
dne 6799
intro 6800
gen 6801
mp 6780 6781 6802
intro 6803
intro 6804
mp 6768 6769 6805
spec 4451 5 4452
mp 102 6807 4454
mp 219 6808 1354
mp 204 1354 6809
= 7 223
imp 6811 89
all 6812
imp 6813 89
* 3927 17
s 6815
= 4527 6816
imp 6817 89
all 6818
imp 6819 89
imp 6814 6820
all 6821
imp 6822 89
all 6823
imp 6824 89
* 693 5
= 6826 4745
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
= 113 112
imp 6833 89
all 6834
imp 6835 89
* 807 5
= 6837 4757
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 4508 6844
imp 4683 6845
imp 3925 6846
imp 3918 6847
imp 3487 3975
imp 597 6849
all 6850
* 902 5
s 4783
= 6852 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 219 6860
imp 4056 6861
imp 6851 6862
imp 3971 6863
all 6864
= 415 449
imp 6866 89
all 6867
imp 6868 89
= 59 501
imp 6870 89
all 6871
imp 6872 89
imp 677 6873
imp 597 6874
all 6875
* 934 5
* 3168 1
s 6878
= 6877 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 219 6886
imp 688 6887
imp 6876 6888
imp 6869 6889
all 6890
all 6891
spec 709 112 1354
spec 6892 17 6893
spec 6865 17 6894
spec 6848 5 6895
mp 673 6896 1354
mp 684 6897 1354
spec 92 17 1354
mp 6836 6898 6899
mp 956 6900 1354
= 7 226
imp 6902 89
all 6903
imp 6904 89
* 4888 17
s 6906
= 4920 6907
imp 6908 89
all 6909
imp 6910 89
imp 6905 6911
all 6912
imp 6913 89
all 6914
imp 6915 89
= 7 444
imp 6917 89
all 6918
imp 6919 89
* 4200 1
* 4231 17
s 6922
= 6921 6923
imp 6924 89
all 6925
imp 6926 89
imp 6920 6927
all 6928
imp 6929 89
all 6930
imp 6931 89
* 127 6907
+ 6933 17
* 4888 6934
s 6935
= 4920 6936
imp 6937 89
all 6938
imp 6939 89
imp 6905 6940
all 6941
* 17 4745
+ 6943 1
spec 6930 6944 1354
* 934 1
= 6946 5
imp 6947 89
all 6948
imp 6949 89
s 4998
* 4581 6951
* 112 6951
+ 6953 5
* 3927 6954
s 6955
= 1 6936
* 4888 1
s 6958
* 127 6959
+ 6960 1
* 4888 6961
s 6962
* 4890 6959
= 6963 6964
* 4231 1
s 6966
* 5 6967
+ 6968 1
* 4231 6969
s 6970
* 4231 5
s 6972
* 6973 6967
= 6971 6974
all 6975
spec 720 3927 1354
spec 6976 112 6977
spec 6965 5 6978
refl 6956
law 6980
subst 6957 6956 6952 6979 6981
= 1 127
imp 6983 89
* 4890 6907
= 4920 6985
imp 6986 89
all 6987
imp 6988 89
* 4231 225
s 6990
= 6946 6991
imp 6992 89
all 6993
imp 6994 89
* 6991 5
= 6946 6996
imp 6997 89
all 6998
imp 6999 89
imp 6995 7000
= 4840 17
imp 7002 89
all 7003
imp 7004 89
= 4840 69
imp 7006 89
all 7007
imp 7008 89
imp 7005 7009
all 7010
* 193 362
s 7012
spec 617 7013 1354
spec 7011 4581 7014
spec 7001 6951 7015
= 7 225
imp 7017 89
all 7018
imp 7019 89
= 6921 6991
imp 7021 89
all 7022
imp 7023 89
imp 4917 7024
spec 7025 1 1354
spec 210 1 1354
spec 209 127 7027
spec 620 1 1354
spec 619 127 7029
mp 6905 7030 1354
mp 3320 7028 7031
mp 6984 7032 1354
mp 7020 7026 7033
mp 4924 7016 7034
mp 6989 1354 7035
intro 7036
* 4231 112
s 7038
* 6991 7039
= 6921 7040
imp 7041 89
all 7042
imp 7043 89
subst 1134 1 127 1354 1363
* 444 501
s 7046
* 7047 1
= 7048 5
imp 7049 89
all 7050
imp 7051 89
* 6951 4581
= 1 6985
* 4890 1
* 1 4890
= 7055 7056
spec 66 4581 1354
spec 7057 6951 7058
refl 6952
law 7060
subst 7054 6952 7053 7059 7061
* 3138 1
= 7063 6907
imp 7064 89
all 7065
imp 7066 89
= 7048 7039
imp 7068 89
all 7069
imp 7070 89
* 7039 5
= 7048 7072
imp 7073 89
all 7074
imp 7075 89
imp 7071 7076
* 1969 939
s 7078
* 7079 1
= 7080 17
imp 7081 89
all 7082
imp 7083 89
= 7080 69
imp 7085 89
all 7086
imp 7087 89
imp 7084 7088
all 7089
spec 617 3109 1354
spec 7090 6951 7091
spec 7077 4581 7092
* 3109 17
= 7094 6951
spec 7065 17 1354
mp 7095 7096 1354
intro 7097
mp 7067 7093 7098
subst 7052 7053 6952 7062 7099
subst 7044 127 1 7045 7100
mp 6989 1354 7101
intro 7102
mp 6984 7037 7103
intro 7104
dne 7105
subst 6950 6952 6956 6982 7106
intro 7107
gen 7108
mp 6942 6945 7109
intro 7110
mp 6932 1354 7111
intro 7112
gen 7113
mp 6829 1354 7114
intro 7115
dne 7116
mp 6916 1354 7117
intro 7118
gen 7119
mp 6832 6901 7120
intro 7121
dne 7122
mp 6825 1354 7123
intro 7124
gen 7125
mp 6743 6810 7126
intro 7127
dne 7128
intro 7129
intro 7130
gen 7131
mp 6758 6806 7132
mp 6746 6750 7133
intro 7134
intro 7135
gen 7136
gen 7137
mp 750 6739 7138
intro 7139
s 148
* 17 7141
+ 7142 5
* 112 7143
s 7144
= 7145 1
* 5 1477
* 1 7147
* 1 17
+ 7149 5822
+ 7148 7150
+ 51 7151
s 662
* 7153 7141
= 1 7154
= 7154 1
+ 51 5822
+ 51 7149
* 7157 7158
+ 51 5801
+ 51 1819
* 7160 7161
= 7162 1
+ 7148 5822
+ 7158 7164
* 5 5803
+ 7166 5801
+ 7161 7167
= 7168 1
+ 7149 7164
+ 51 7170
+ 1819 7167
+ 51 7172
= 7173 415
+ 7166 1
+ 1819 7175
+ 1819 1
+ 7166 7177
= 7176 7178
+ 2122 8
+ 2122 1
+ 5 7181
= 7180 7182
all 7183
spec 34 7149 1354
spec 7184 7148 7185
spec 7179 5822 7186
refl 7171
law 7188
subst 7174 7170 7151 7187 7189
+ 7161 1
+ 51 7177
= 7191 7192
spec 1513 7149 1514
spec 7193 7164 7194
subst 7169 7171 7152 7190 7195
* 51 7158
* 5822 7158
+ 7197 7198
* 51 7161
* 5801 7161
+ 7200 7201
= 7202 1
+ 7158 7198
+ 7161 7201
= 7205 7191
= 7201 1
+ 5822 7148
+ 5801 1
+ 1 5801
= 7209 7210
spec 15 5822 1354
spec 7211 7148 7212
* 5822 7149
+ 6117 7214
* 5801 51
* 5801 1819
+ 7216 7217
= 7218 1
+ 5822 7214
+ 5801 7217
= 7221 7209
= 7217 1
* 1 1477
* 5 7224
* 5 1094
* 17 7226
= 7227 1
* 64 1477
spec 6126 1477 6127
* 59 1477
* 69 1094
* 1 1094
= 7232 7233
= 70 7149
spec 66 5 1354
spec 7235 1 7236
refl 7231
law 7238
subst 7234 59 64 7237 7239
= 1 7232
* 148 1
* 112 59
= 7242 7243
all 7244
spec 86 5 1354
spec 7245 1 7246
spec 84 1477 7247
subst 7241 7231 7225 7248 7239
subst 7228 7231 7229 7240 7249
subst 7228 7229 7148 7230 7250
* 17 7149
* 5 7252
* 112 1819
* 17 7254
= 7255 70
= 7254 1
* 7149 17
* 1819 1
* 5 606
= 7259 7260
spec 85 17 5669
spec 7261 17 7262
* 70 17
* 148 112
= 7265 548
= 606 548
spec 66 17 1354
spec 7267 1 7268
refl 7264
law 7270
subst 7266 70 7149 7269 7271
= 1 7265
spec 6056 1 6057
spec 7244 17 7274
subst 7273 7264 7252 7275 7271
subst 7257 7264 7258 7272 7276
subst 7257 7258 7224 7263 7277
refl 7253
law 7279
subst 7256 7252 7224 7278 7280
* 17 606
= 6144 7282
spec 7245 17 7246
spec 7283 7149 7284
subst 7223 7253 7225 7281 7285
subst 7223 7225 7148 7251 7286
refl 7220
law 7288
subst 7222 7214 7148 7287 7289
+ 1 7217
= 7218 7291
spec 53 5822 1354
refl 7215
law 7294
subst 7292 6117 5822 7293 7295
subst 7219 7220 7208 7290 7296
* 5801 415
+ 7216 6144
= 7298 7299
* 1677 8
* 1677 5
+ 7302 6050
= 7301 7303
all 7304
spec 74 5822 1354
spec 7305 51 7306
spec 7300 7149 7307
subst 7207 7215 7208 7297 7308
subst 7207 7208 7164 7213 7309
refl 7204
law 7311
subst 7206 7198 7164 7310 7312
+ 1 7201
= 7202 7314
= 7200 1
* 51 7149
+ 1555 7317
* 51 1819
+ 1555 7319
= 7320 1
+ 51 7317
+ 51 7319
= 7323 415
spec 56 7149 1354
refl 7322
law 7326
subst 7324 7317 7149 7325 7327
+ 1 7319
= 7320 7329
refl 7318
law 7331
subst 7330 1555 51 1569 7332
subst 7321 7322 7158 7328 7333
spec 1576 7149 1582
subst 7316 7318 7158 7334 7335
refl 7199
law 7337
subst 7315 7197 7158 7336 7338
subst 7203 7204 7165 7313 7339
* 7160 1
+ 55 6144
= 7341 7342
spec 1595 5822 1596
spec 7343 7158 7344
subst 7163 7199 7165 7340 7345
subst 7163 7165 7152 7196 7346
* 7157 711
* 7160 7141
= 7349 7341
= 7141 1
+ 7149 51
+ 1 1819
= 7177 7353
spec 15 7149 1354
spec 7354 51 7355
s 7149
+ 1819 51
= 1 7358
= 7358 1
+ 7149 0
s 7361
+ 1819 0
s 7363
= 7364 193
add0 7149
law 7366
refl 7362
law 7368
subst 7365 7361 7149 7367 7369
addS 7149 0
law 7371
subst 7360 7362 7357 7370 7372
refl 7352
law 7374
subst 7359 7352 7357 7373 7375
= 7141 193
refl 711
law 7378
subst 7377 70 7149 7269 7379
subst 7351 7357 7352 7376 7380
subst 7351 7352 7158 7356 7381
refl 7348
law 7383
subst 7350 711 7158 7382 7384
* 1 7141
= 7154 7386
= 7153 1
+ 5822 51
spec 7211 51 7212
s 5822
+ 5801 51
= 1 7392
= 7392 1
+ 5822 0
s 7395
+ 5801 0
s 7397
= 7398 193
add0 5822
law 7400
refl 7396
law 7402
subst 7399 7395 5822 7401 7403
addS 5822 0
law 7405
subst 7394 7396 7391 7404 7406
refl 7389
law 7408
subst 7393 7389 7391 7407 7409
= 7153 193
spec 7267 5 7268
refl 716
law 7413
subst 7411 69 5822 7412 7414
subst 7388 7391 7389 7410 7415
subst 7388 7389 7157 7390 7416
refl 717
law 7418
subst 7387 716 7157 7417 7419
subst 7156 7348 7159 7385 7420
subst 7156 7159 7152 7347 7421
subst 7155 717 7152 7422 7419
+ 7151 51
+ 1819 5801
+ 7166 7425
+ 7426 51
= 7427 1
+ 51 7150
+ 7148 7429
+ 7166 415
+ 51 7175
= 7431 7432
* 17 5826
+ 7434 8
+ 7434 1
+ 5 7436
= 7435 7437
all 7438
spec 34 7148 1354
spec 7439 51 7440
spec 7433 7150 7441
+ 7150 51
+ 7148 7443
+ 7425 51
+ 7166 7445
= 7446 7175
= 7445 1
+ 7149 7157
+ 1819 415
= 7450 7192
spec 7184 51 7185
spec 7451 5822 7452
+ 7149 7389
+ 1819 7392
= 7455 7177
refl 7454
law 7457
subst 7456 7389 7157 7390 7458
+ 7425 1
+ 1819 7209
= 7460 7461
+ 2122 5
+ 7463 1
= 7464 7180
all 7465
spec 23 7149 1354
spec 7466 5822 7467
spec 7462 51 7468
subst 7448 7454 7449 7459 7469
subst 7448 7449 7429 7453 7470
refl 7444
law 7472
subst 7447 7443 7429 7471 7473
+ 7426 1
+ 7166 7460
= 7475 7476
+ 7434 5
+ 7478 1
= 7479 7435
all 7480
spec 23 7148 1354
spec 7481 7150 7482
spec 7477 51 7483
subst 7428 7444 7430 7474 7484
subst 7428 7430 7152 7442 7485
s 7151
= 1 7427
+ 7151 0
s 7489
+ 7426 0
s 7491
= 7492 193
add0 7151
law 7494
refl 7490
law 7496
subst 7493 7489 7151 7495 7497
addS 7151 0
law 7499
subst 7428 7490 7487 7498 7500
refl 7424
law 7502
subst 7488 7424 7487 7501 7503
= 7145 193
= 7144 1
* 1 5822
+ 7507 5
+ 1 7508
* 17 7509
* 5 5801
+ 7511 17
+ 5 7512
* 112 7513
= 7514 1
* 17 7508
+ 70 7516
* 112 7512
+ 148 7518
= 7519 1
+ 7149 7516
+ 1819 7518
= 7522 7177
= 7518 1
* 17 7507
+ 7525 69
* 112 7511
+ 7527 662
= 7528 1
+ 7148 69
+ 7166 662
= 7531 7175
refl 7530
law 7533
subst 7532 69 5822 7412 7534
+ 1 662
= 7528 7536
= 7527 1
* 17 5822
* 1 7539
* 5 6508
= 7541 59
= 6508 1
* 5822 17
spec 7283 17 7284
* 69 17
= 6514 548
refl 7546
law 7548
subst 7547 69 5822 7412 7549
= 1 6514
* 662 1
* 112 70
= 7552 7553
spec 6056 5 6057
spec 7554 17 7555
subst 7551 7546 7539 7556 7549
subst 7543 7546 7544 7550 7557
subst 7543 7544 7147 7545 7558
refl 7540
law 7560
subst 7542 7539 7147 7559 7561
* 7149 5822
spec 7261 5822 7262
* 70 5822
* 148 5801
= 7566 5802
refl 7565
law 7568
subst 7567 70 7149 7269 7569
= 1 7566
spec 7244 5822 7274
subst 7571 7565 7525 7572 7569
subst 7538 7565 7563 7570 7573
subst 7538 7563 7540 7564 7574
subst 7538 7540 7148 7562 7575
refl 7526
law 7577
subst 7537 7525 7148 7576 7578
subst 7529 7530 7164 7535 7579
+ 7511 1
* 112 7581
+ 7527 606
= 7582 7583
spec 6023 7507 6024
spec 7584 5 7585
subst 7524 7526 7164 7580 7586
refl 7521
law 7588
subst 7523 7516 7164 7587 7589
+ 1 7518
= 7519 7591
refl 7517
law 7593
subst 7592 70 7149 7269 7594
subst 7520 7521 7170 7590 7595
spec 6023 1 6024
spec 1543 7508 7597
subst 7515 7517 7170 7596 7598
subst 7515 7170 7151 7187 7599
= 7144 606
= 7143 1
+ 7508 1
+ 7512 5
= 7604 1
+ 7507 13
+ 7511 8
+ 5 7581
= 7607 7608
* 17 1677
+ 7610 8
+ 7610 1
+ 5 7612
= 7611 7613
all 7614
spec 34 7507 1354
spec 7615 1 7616
spec 7609 5 7617
+ 7507 8
+ 7511 18
= 7620 7581
refl 7619
law 7622
subst 7621 8 13 5376 7623
+ 7512 1
+ 7511 25
= 7625 7626
+ 7610 5
+ 7628 1
= 7629 7611
all 7630
spec 23 7507 1354
spec 7631 5 7632
spec 7627 1 7633
subst 7605 7619 7606 7624 7634
subst 7605 7606 7509 7618 7635
= 7143 13
= 7142 1
* 5 7158
* 17 7161
= 7640 1
+ 5 7507
spec 1604 7507 1605
* 5 7149
+ 1528 7644
* 17 1819
+ 1530 7646
= 7647 1
+ 5 7644
+ 17 7646
= 7650 25
= 7646 1
* 64 17
spec 6126 17 6127
* 59 17
* 69 112
= 7656 548
refl 7655
law 7658
subst 7657 59 64 7237 7659
= 1 7656
spec 84 17 7247
subst 7661 7655 7644 7662 7659
subst 7652 7655 7653 7660 7663
subst 7652 7653 7507 7654 7664
refl 7649
law 7666
subst 7651 7644 7507 7665 7667
+ 1 7646
= 7647 7669
refl 7645
law 7671
subst 7670 1528 5 1534 7672
subst 7648 7649 7642 7668 7673
spec 1540 7149 1546
subst 7641 7645 7642 7674 7675
subst 7641 7642 7508 7643 7676
= 7142 70
refl 712
law 7679
subst 7678 711 7158 7382 7680
subst 7638 7639 7508 7677 7681
refl 713
law 7683
subst 7637 712 7508 7682 7684
subst 7602 7603 7509 7636 7685
refl 714
law 7687
subst 7601 713 7509 7686 7688
subst 7506 7510 7151 7600 7689
refl 715
law 7691
subst 7505 714 7151 7690 7692
subst 7146 7487 7424 7504 7693
subst 7146 7424 7152 7486 7694
subst 7146 7152 717 7423 7695
gen 7696
gen 7697
gen 7698
mp 721 7140 7699
intro 7700
* 2439 5
* 3109 1
s 7703
= 7702 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
= 58 225
imp 7712 89
all 7713
spec 3924 193 1354
spec 419 1 1354
mp 419 7715 7716
= 113 127
imp 7718 89
all 7719
imp 7720 89
imp 853 186
imp 3798 7722
spec 6791 17 6792
spec 7723 112 7724
+ 193 5
= 7726 17
spec 730 5 1354
+ 6 17
= 7729 1
+ 51 13
+ 168 5
= 1 7732
= 7732 1
+ 1408 5
= 7735 1
+ 51 18
= 7737 415
refl 1511
law 7739
subst 7738 8 13 5376 7740
spec 1509 1 1515
subst 7736 1511 7731 7741 7742
= 7732 13
refl 7
law 7745
subst 7744 6 1502 1638 7746
subst 7734 1510 7731 7743 7747
subst 7733 7 7731 7748 7746
+ 415 5
spec 1513 1 1514
spec 1512 5 7751
= 7729 42
= 6 1
spec 15 1 1354
spec 14 51 7755
= 1 1132
= 1132 1
s 1880
= 1625 193
add0 1
law 7761
refl 7759
law 7763
subst 7760 1880 1 7762 7764
addS 1 0
law 7766
subst 7758 7759 193 7765 7767
refl 1898
law 7769
subst 7757 1898 193 7768 7770
subst 7754 1898 415 7756 7771
refl 7726
law 7773
subst 7753 193 415 7772 7774
subst 7730 7750 7731 7752 7775
subst 7730 7731 7 7749 7776
subst 7730 7 17 1354 7777
mp 7727 7728 7778
intro 7779
mp 732 7725 7780
mp 7721 7781 1354
mp 4508 7717 7782
* 4078 5
s 7063
= 7784 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
* 2439 1
* 2438 2438
* 2438 7794
s 7795
= 7793 7796
imp 7797 89
all 7798
= 415 2438
imp 7800 89
all 7801
imp 7802 89
spec 660 689 1354
= 415 231
imp 7805 89
all 7806
imp 7807 89
imp 597 7808
imp 4691 7809
spec 604 168 1354
spec 7810 225 7811
mp 4687 7812 4722
mp 3971 7813 1354
mp 7803 7804 7814
* 226 501
s 7816
* 7817 5
s 7048
= 7818 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
* 223 17
* 223 4077
* 7827 7828
+ 7829 5
* 4078 7830
= 7831 7785
imp 7832 89
all 7833
imp 7834 89
* 246 5
* 246 2438
* 7836 7837
+ 7838 1
spec 7824 7839 1354
* 2439 7839
* 3109 7838
s 7842
= 7841 7843
spec 7833 7838 1354
= 7831 1
* 2439 7838
+ 7847 7793
* 4078 7829
+ 7849 7784
= 7850 1
+ 7847 7796
* 4077 4077
* 4077 7853
s 7854
+ 7849 7855
= 7856 1
* 806 7838
s 7858
+ 7847 7859
* 3022 7829
s 7861
+ 7849 7862
= 7863 1
+ 2439 806
* 7865 7838
s 7866
+ 4078 3022
* 7868 7829
s 7869
* 1 7829
s 7871
= 7870 7872
= 1 3138
= 3138 1
+ 246 168
* 7876 362
s 7877
+ 223 246
* 7879 449
s 7880
= 7881 1
+ 2438 806
s 7883
= 1 7868
+ 4078 1
+ 4077 1
s 7887
= 7886 7888
spec 11 2438 1354
spec 7889 806 7890
refl 7865
law 7892
subst 7885 7865 7884 7891 7893
= 7881 193
* 7879 1
+ 234 251
= 7896 7897
+ 226 5
* 7899 1
* 226 1
+ 7901 59
= 7900 7902
all 7903
spec 80 246 1354
spec 7904 168 7905
spec 7898 362 7906
refl 7878
law 7908
subst 7895 7877 7883 7907 7909
subst 7882 7884 7865 7894 7910
* 1 449
s 7912
= 3138 7913
+ 246 17
s 7915
= 1 7879
addS 246 17
law 7918
refl 7876
law 7920
subst 7917 7876 7916 7919 7921
= 226 193
+ 223 112
= 1 7924
refl 7915
law 7926
subst 7925 7915 127 1354 7927
refl 223
law 7929
subst 7923 127 7915 7928 7930
subst 5339 7916 7876 7922 7931
refl 3109
law 7933
subst 7914 223 7876 7932 7934
subst 7875 7878 7865 7911 7935
subst 7874 3109 7865 7936 7934
refl 7867
law 7938
subst 7873 7865 3109 7937 7939
+ 7847 7858
s 7941
+ 7849 7861
s 7943
= 7944 193
= 1 7869
* 7868 1
* 4078 1
* 3022 1
+ 7948 7949
= 7947 7950
+ 7817 5
* 7952 1
* 7817 1
+ 7954 59
= 7953 7955
all 7956
spec 80 2439 1354
spec 7957 806 7958
spec 7951 7838 7959
refl 7866
law 7961
subst 7946 7866 7941 7960 7962
refl 7942
law 7964
subst 7945 7941 7866 7963 7965
addS 7847 7858
law 7967
subst 7864 7942 7867 7966 7968
subst 7864 7867 7843 7940 7969
+ 7849 193
= 7856 7971
= 1 7861
= 7861 1
* 168 7836
* 362 7837
* 7975 7976
* 449 7828
* 1 7978
= 7979 7854
* 246 7827
= 1 7981
= 7981 1
* 168 5
* 246 7984
* 246 17
* 223 7986
= 7987 234
refl 7985
law 7989
subst 7988 7984 362 1354 7990
+ 7511 1819
+ 5822 7992
+ 5 7993
= 1 7987
= 7987 1
+ 5 5822
* 5964 7997
* 5314 5805
= 7999 1
+ 7997 7992
+ 5805 1
+ 17 7209
= 8002 8003
spec 5084 5822 5085
spec 8004 7992 8005
* 51 7997
* 112 7997
+ 8007 8008
* 51 5805
* 127 5805
+ 8010 8011
= 8012 1
+ 7997 8008
+ 5805 8011
= 8015 8002
= 8011 1
+ 1819 7511
+ 1 2122
= 7181 8019
spec 15 1819 1354
spec 8020 7511 8021
* 112 5822
+ 148 8023
* 127 5801
+ 146 8025
= 8026 1
+ 1819 8023
+ 2122 8025
= 8029 7181
= 8025 1
* 5 662
* 17 5795
= 8033 70
refl 8032
law 8035
subst 8034 662 5801 6215 8036
* 1819 17
* 2122 1
* 17 5672
= 8039 8040
spec 7245 112 7246
spec 8041 17 8042
* 148 17
* 146 112
= 8045 548
refl 8044
law 8047
subst 8046 148 1819 6549 8048
= 1 8045
* 146 1
* 127 70
= 8051 8052
spec 6524 5 6525
spec 8053 17 8054
subst 8050 8044 8023 8055 8048
subst 8031 8044 8038 8049 8056
subst 8031 8038 8032 8043 8057
subst 8031 8032 7511 8037 8058
refl 8028
law 8060
subst 8030 8023 7511 8059 8061
+ 1 8025
= 8026 8063
refl 8024
law 8065
subst 8064 148 1819 6549 8066
subst 8027 8028 8018 8062 8067
* 127 25
+ 146 5672
= 8069 8070
* 225 8
+ 5674 5330
= 8072 8073
all 8074
spec 74 112 1354
spec 8075 5 8076
spec 8071 5822 8077
subst 8017 8024 8018 8068 8078
subst 8017 8018 7992 8022 8079
refl 8014
law 8081
subst 8016 8008 7992 8080 8082
+ 1 8011
= 8012 8084
= 8010 1
* 51 5822
+ 343 8087
+ 1557 6595
= 8089 1
+ 5 8087
+ 17 6595
= 8092 25
spec 56 5822 1354
refl 8091
law 8095
subst 8093 8087 5822 8094 8096
+ 1 6595
= 8089 8098
refl 8088
law 8100
subst 8099 343 5 1563 8101
subst 8090 8091 7997 8097 8102
spec 6615 5822 6616
subst 8086 8088 7997 8103 8104
refl 8009
law 8106
subst 8085 8007 7997 8105 8107
subst 8013 8014 8001 8083 8108
spec 6710 7997 6711
subst 8000 8009 8001 8109 8110
subst 8000 8001 7994 8006 8111
* 5964 7984
* 5314 7986
= 8114 6708
= 7986 1
* 1408 5
* 5964 17
= 8118 1
+ 343 69
+ 1557 662
= 8121 1
+ 5 69
+ 17 662
= 8124 25
refl 8123
law 8126
subst 8125 69 5822 7412 8127
= 8121 7536
refl 8120
law 8130
subst 8129 343 5 1563 8131
subst 8122 8123 7997 8128 8132
= 6689 6692
spec 1595 17 1596
spec 8134 5 8135
subst 8119 8120 7997 8133 8136
= 7986 7149
refl 7984
law 8139
subst 8138 168 1408 1432 8140
subst 8116 8117 7997 8137 8141
refl 8113
law 8143
subst 8115 7984 7997 8142 8144
* 1 7986
= 7987 8146
subst 8147 246 5964 6187 7990
subst 7996 8113 7998 8145 8148
subst 7996 7998 7994 8112 8149
subst 7995 7985 7994 8150 7990
+ 5 1819
* 1408 8152
+ 17 2122
* 5964 8154
= 8155 1
+ 5822 7511
+ 8152 8157
+ 5801 7610
+ 8154 8159
= 8160 1
+ 1819 8157
+ 5 8162
+ 2122 8159
+ 17 8164
= 8165 25
= 8164 1
+ 5822 8018
+ 2122 7610
+ 5801 8169
= 8170 7209
refl 8168
law 8172
subst 8171 8018 7992 8022 8173
+ 2122 7209
+ 5801 7181
= 8175 8176
+ 989 8
+ 989 1
+ 5 8179
= 8178 8180
all 8181
spec 34 1819 1354
spec 8182 5822 8183
spec 8177 7511 8184
subst 8167 8168 7993 8174 8185
refl 8163
law 8187
subst 8166 8162 7993 8186 8188
+ 8154 1
+ 17 7181
= 8190 8191
spec 5084 1819 5085
spec 8192 8157 8193
subst 8161 8163 7994 8189 8194
* 51 8152
* 17 8152
+ 8196 8197
* 51 8154
* 112 8154
+ 8199 8200
= 8201 1
+ 8152 8197
+ 8154 8200
= 8204 8190
= 8200 1
+ 69 7646
* 112 2122
+ 662 8208
= 8209 1
+ 5822 7646
+ 5801 8208
= 8212 7209
= 8208 1
* 5822 112
spec 7283 112 7284
* 662 127
= 8217 5664
refl 7656
law 8219
subst 8218 69 5822 7412 8220
= 1 8217
spec 7554 112 7555
subst 8222 7656 7646 8223 8220
subst 8214 7656 8215 8221 8224
subst 8214 8215 7511 8216 8225
refl 8211
law 8227
subst 8213 7646 7511 8226 8228
+ 1 8208
= 8209 8230
refl 8207
law 8232
subst 8231 69 5822 7412 8233
subst 8210 8211 8157 8229 8234
* 112 25
+ 662 606
= 8236 8237
spec 6023 5 6024
spec 8238 1819 8239
subst 8206 8207 8157 8235 8240
refl 8203
law 8242
subst 8205 8197 8157 8241 8243
+ 1 8200
= 8201 8245
= 8199 1
+ 343 7319
* 51 2122
+ 1557 8249
= 8250 1
+ 5 7319
+ 17 8249
= 8253 25
spec 56 1819 1354
refl 8252
law 8256
subst 8254 7319 1819 8255 8257
+ 1 8249
= 8250 8259
refl 8248
law 8261
subst 8260 343 5 1563 8262
subst 8251 8252 8152 8258 8263
spec 6615 1819 6616
subst 8247 8248 8152 8264 8265
refl 8198
law 8267
subst 8246 8196 8152 8266 8268
subst 8202 8203 8158 8244 8269
spec 8134 8152 8135
subst 8156 8198 8158 8270 8271
subst 8156 8158 7994 8195 8272
* 1408 7836
* 5964 7827
= 8275 6689
= 7827 1
* 5964 5
* 5314 17
= 8279 1
+ 343 148
+ 1557 146
= 8282 1
+ 5 148
+ 17 146
= 8285 25
refl 8284
law 8287
subst 8286 148 1819 6549 8288
+ 1 146
= 8282 8290
refl 8281
law 8292
subst 8291 343 5 1563 8293
subst 8283 8284 8152 8289 8294
spec 6710 5 6711
subst 8280 8281 8152 8295 8296
= 7827 7149
refl 7836
law 8299
subst 8298 246 5964 6187 8300
subst 8277 8278 8152 8297 8301
refl 8274
law 8303
subst 8276 7836 8152 8302 8304
* 1 7827
= 7981 8306
refl 7975
law 8308
subst 8307 168 1408 1432 8309
subst 7983 8274 8153 8305 8310
subst 7983 8153 7994 8273 8311
subst 7983 7994 7985 8151 8312
subst 7983 7985 2438 7991 8313
subst 7982 7975 2438 8314 8309
* 4077 1
= 8316 7854
= 1 7978
= 7978 1
* 362 246
* 8320 2438
* 449 223
* 8322 4077
* 1 4077
= 8323 8324
* 449 1
= 8326 7912
spec 66 362 1354
spec 8327 246 8328
refl 8321
law 8330
subst 8325 8320 2438 8329 8331
= 1 8323
* 8322 1
* 449 234
= 8334 8335
* 501 5
* 8337 1
* 501 59
= 8338 8339
all 8340
spec 86 362 1354
spec 8341 246 8342
spec 8336 2438 8343
subst 8333 8321 7976 8344 8331
subst 8319 8321 7794 8332 8345
refl 7976
law 8347
subst 8318 7976 7794 8346 8348
refl 7795
law 8350
subst 8317 7794 7976 8349 8351
subst 7980 2438 7975 8315 8352
* 7827 1
* 3022 8354
* 7981 8326
= 8355 8356
* 3068 59
* 501 1
* 231 8359
= 8358 8360
all 8361
* 226 17
* 8363 59
* 521 70
= 8364 8365
all 8366
all 8367
spec 668 168 1354
spec 8368 362 8369
spec 8362 7836 8370
spec 8357 7837 8371
subst 7974 7977 7795 8353 8372
refl 7858
law 8374
subst 7973 7858 7795 8373 8375
refl 7852
law 8377
subst 7972 7795 7858 8376 8378
subst 7857 7860 7843 7970 8379
+ 7849 1
= 7850 8381
refl 7848
law 8383
subst 8382 7793 7796 1354 8384
subst 7851 7852 7843 8380 8385
+ 7829 1
* 4078 8387
+ 7849 7948
= 8388 8389
* 7817 8
+ 7818 7954
= 8391 8392
all 8393
spec 74 2439 1354
spec 8394 7838 8395
spec 8390 1 8396
subst 7846 7848 7843 8386 8397
mp 7844 7845 8398
intro 8399
mp 7835 7840 8400
intro 8401
mp 7826 1354 8402
intro 8403
gen 8404
mp 7799 7815 8405
intro 8406
dne 8407
mp 7792 1354 8408
intro 8409
gen 8410
mp 7714 7783 8411
intro 8412
dne 8413
mp 7711 1354 8414
intro 8415
gen 8416
mp 218 1354 8417
intro 8418
dne 8419
intro 8420
intro 8421
intro 8422
intro 8423
gen 8424
gen 8425
gen 8426
gen 8427
mp 710 7701 8428
intro 8429
* 5795 69
= 8431 1
* 112 83
* 112 69
* 127 8434
= 8435 1
* 112 6125
* 146 148
= 1 8438
spec 8053 70 8054
refl 664
law 8441
subst 8439 664 8437 8440 8442
= 8435 5672
= 8434 1
* 17 148
= 1 8446
= 8446 1
= 8446 70
refl 6125
law 8450
subst 8449 70 7149 7269 8451
subst 8448 7644 7507 7665 8452
subst 8447 6125 7507 8453 8451
* 17 64
= 8023 1
* 1 69
= 8032 59
refl 8457
law 8459
subst 8458 69 5822 7412 8460
* 7149 5
spec 7261 5 7262
* 70 5
= 8044 7149
refl 8464
law 8466
subst 8465 70 7149 7269 8467
= 1 8044
spec 7244 5 7274
subst 8469 8464 8455 8470 8467
subst 8456 8464 8462 8468 8471
subst 8456 8462 8457 8463 8472
subst 8456 8457 7507 8461 8473
= 8434 606
refl 83
law 8476
subst 8475 59 64 7237 8477
subst 8445 8455 7507 8474 8478
subst 8445 7507 6125 8454 8479
refl 8433
law 8481
subst 8444 83 6125 8480 8482
subst 8436 8437 664 8443 8483
spec 6523 59 6526
subst 8432 8433 664 8484 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 669 8430 8490
intro 8491
spec 651 1 1354
mp 597 8493 1354
* 168 1
* 17 1477
s 8496
= 8495 8497
imp 8498 89
all 8499
imp 8500 89
s 59
* 6 8502
= 8503 655
spec 8499 8502 1354
s 64
* 193 8506
* 1 1
* 1 8508
s 8509
= 8507 8510
subst 2709 5 193 1354 2711
* 6 5
s 8513
* 2693 8514
= 8515 1
+ 8508 8509
+ 8508 8517
+ 8508 8518
+ 1 8519
+ 1 8520
+ 1 8521
+ 51 8522
+ 51 8523
* 193 193
* 193 8525
s 8526
* 6 1473
s 8528
= 1 8529
= 8529 1
+ 8523 51
+ 653 654
+ 653 8533
+ 653 8534
+ 5 8535
+ 5 8536
+ 5 8537
+ 51 8538
+ 8539 51
= 8540 1
+ 8522 51
+ 51 8542
+ 8538 51
+ 51 8544
= 8545 415
= 8544 1
+ 51 8521
+ 1 8548
spec 6645 8521 6647
+ 8521 51
+ 1 8551
+ 8537 51
+ 5 8553
= 8554 8
= 8553 1
+ 51 8520
+ 1 8557
spec 6645 8520 6647
+ 8520 51
+ 1 8560
+ 8536 51
+ 5 8562
= 8563 8
= 8562 1
+ 51 8519
+ 1 8566
spec 6645 8519 6647
+ 8519 51
+ 1 8569
+ 8535 51
+ 5 8571
= 8572 8
= 8571 1
+ 51 8518
+ 8508 8575
+ 653 415
+ 653 1
+ 51 8578
= 8577 8579
+ 1477 8
+ 5 1478
= 8581 8582
all 8583
spec 34 8508 1354
spec 8584 51 8585
spec 8580 8518 8586
+ 8518 51
+ 8508 8588
+ 8534 51
+ 653 8590
= 8591 8578
= 8590 1
+ 51 8517
+ 8508 8594
spec 8580 8517 8586
+ 8517 51
+ 8508 8597
+ 8533 51
+ 653 8599
= 8600 8578
= 8599 1
+ 51 8509
+ 8508 8603
spec 8580 8509 8586
+ 8509 51
+ 8508 8606
+ 654 51
+ 653 8608
= 8609 8578
+ 654 1
+ 1 654
= 8611 8612
spec 15 8509 1354
spec 8613 51 8614
refl 8607
law 8616
subst 8610 8606 8603 8615 8617
+ 8533 1
+ 653 8611
= 8619 8620
+ 1477 5
+ 8622 1
= 8623 8581
all 8624
spec 23 8508 1354
spec 8625 8509 8626
spec 8621 51 8627
subst 8602 8607 8604 8618 8628
subst 8602 8604 8594 8605 8629
refl 8598
law 8631
subst 8601 8597 8594 8630 8632
+ 8534 1
+ 653 8619
= 8634 8635
spec 8625 8517 8626
spec 8636 51 8637
subst 8593 8598 8595 8633 8638
subst 8593 8595 8575 8596 8639
refl 8589
law 8641
subst 8592 8588 8575 8640 8642
+ 8535 1
+ 653 8634
= 8644 8645
spec 8625 8518 8626
spec 8646 51 8647
subst 8574 8589 8576 8643 8648
subst 8574 8576 8566 8587 8649
refl 8570
law 8651
subst 8573 8569 8566 8650 8652
+ 8536 1
+ 5 8644
= 8654 8655
spec 22 8519 5127
spec 8656 51 8657
subst 8565 8570 8567 8653 8658
subst 8565 8567 8557 8568 8659
refl 8561
law 8661
subst 8564 8560 8557 8660 8662
+ 8537 1
+ 5 8654
= 8664 8665
spec 22 8520 5127
spec 8666 51 8667
subst 8556 8561 8558 8663 8668
subst 8556 8558 8548 8559 8669
refl 8552
law 8671
subst 8555 8551 8548 8670 8672
+ 8538 1
+ 5 8664
= 8674 8675
spec 22 8521 5127
spec 8676 51 8677
subst 8547 8552 8549 8673 8678
subst 8547 8549 8523 8550 8679
refl 8543
law 8681
subst 8546 8542 8523 8680 8682
+ 8539 1
+ 51 8674
= 8684 8685
spec 1513 8522 1514
spec 8686 51 8687
subst 8541 8543 8524 8683 8688
s 8523
= 1 8540
+ 8523 0
s 8692
+ 8539 0
s 8694
= 8695 193
add0 8523
law 8697
refl 8693
law 8699
subst 8696 8692 8523 8698 8700
addS 8523 0
law 8702
subst 8541 8693 8690 8701 8703
refl 8532
law 8705
subst 8691 8532 8690 8704 8706
= 8529 193
= 8528 1
+ 1 8508
+ 1 8710
+ 51 8711
* 415 8712
* 1502 1499
= 8714 1
+ 1 8518
+ 8712 8716
+ 5 8534
+ 1499 8718
= 8719 1
+ 8711 8716
+ 51 8721
+ 1498 8718
+ 51 8723
= 8724 415
= 8723 1
+ 8710 8716
+ 1 8727
+ 1497 8718
+ 5 8729
= 8730 8
= 8729 1
+ 8508 8716
+ 1 8733
+ 653 8718
+ 5 8735
= 8736 8
+ 653 8
+ 5 8578
= 8738 8739
spec 8584 1 8585
spec 8740 8518 8741
refl 8734
law 8743
subst 8737 8733 8520 8742 8744
+ 1497 1
= 8746 8739
spec 22 8508 5127
spec 8747 8716 8748
subst 8732 8734 8521 8745 8749
refl 8728
law 8751
subst 8731 8727 8521 8750 8752
+ 1498 1
+ 5 8746
= 8754 8755
spec 22 8710 5127
spec 8756 8716 8757
subst 8726 8728 8522 8753 8758
refl 8722
law 8760
subst 8725 8721 8522 8759 8761
+ 1499 1
+ 51 8754
= 8763 8764
spec 1513 8711 1514
spec 8765 8716 8766
subst 8720 8722 8523 8762 8767
* 51 8712
* 1 8712
+ 8769 8770
* 51 1499
* 5 1499
+ 8772 8773
= 8774 1
+ 8712 8770
+ 1499 8773
= 8777 8763
= 8773 1
* 1 8711
+ 52 8780
* 5 1498
+ 1528 8782
= 8783 1
+ 1 8780
+ 5 8782
= 8786 8
= 8782 1
* 1 8710
+ 8508 8789
* 5 1497
+ 653 8791
= 8792 8578
* 5 8
+ 653 59
= 8794 8795
spec 73 1 5221
spec 8796 8508 8797
refl 8790
law 8799
subst 8793 8789 8517 8798 8800
spec 8796 8710 8797
subst 8788 8790 8518 8801 8802
refl 8785
law 8804
subst 8787 8780 8518 8803 8805
+ 1 8782
= 8783 8807
refl 8781
law 8809
subst 8808 52 1 5229 8810
subst 8784 8785 8716 8806 8811
spec 5236 8711 5237
subst 8779 8781 8716 8812 8813
refl 8776
law 8815
subst 8778 8770 8716 8814 8816
+ 1 8773
= 8774 8818
= 8772 1
* 51 8711
+ 1555 8821
* 51 1498
+ 1555 8823
= 8824 1
+ 51 8821
+ 51 8823
= 8827 415
= 8823 1
* 51 8710
+ 55 8830
* 51 1497
+ 343 8832
= 8833 1
+ 1 8830
+ 5 8832
= 8836 8
= 8832 1
* 51 8508
+ 55 8839
* 51 653
+ 343 8841
= 8842 1
+ 1 8839
+ 5 8841
= 8845 8
spec 56 8508 1354
refl 8844
law 8848
subst 8846 8839 8508 8847 8849
+ 1 8841
= 8842 8851
refl 8840
law 8853
subst 8852 55 1 1713 8854
subst 8843 8844 8710 8850 8855
spec 1580 1 1581
spec 1579 8508 8857
subst 8838 8840 8710 8856 8858
refl 8835
law 8860
subst 8837 8830 8710 8859 8861
+ 1 8832
= 8833 8863
refl 8831
law 8865
subst 8864 55 1 1713 8866
subst 8834 8835 8711 8862 8867
spec 1579 8710 8857
subst 8829 8831 8711 8868 8869
refl 8826
law 8871
subst 8828 8821 8711 8870 8872
+ 1 8823
= 8824 8874
refl 8822
law 8876
subst 8875 1555 51 1569 8877
subst 8825 8826 8712 8873 8878
spec 1576 8711 1582
subst 8820 8822 8712 8879 8880
refl 8771
law 8882
subst 8819 8769 8712 8881 8883
subst 8775 8776 8717 8817 8884
spec 1595 1 1596
spec 1594 8712 8886
subst 8715 8771 8717 8885 8887
subst 8715 8717 8523 8768 8888
* 415 8525
* 1502 1473
= 8891 1592
= 1473 1
* 415 415
= 1503 1
+ 415 8710
spec 1512 8710 7751
* 1 415
+ 1574 8898
= 1519 1
+ 415 8898
= 1524 1510
= 1518 1
+ 52 8508
+ 1 653
= 1529 8905
refl 8904
law 8907
subst 8906 52 1 5229 8908
spec 5236 1 5237
subst 8903 8904 8710 8909 8910
refl 8901
law 8912
subst 8902 8898 8710 8911 8913
+ 1 1518
= 1519 8915
= 1517 1
= 1556 1
+ 51 55
= 1560 415
refl 8919
law 8921
subst 8920 55 1 1713 8922
+ 1 343
= 1556 8924
refl 1575
law 8926
subst 8925 1555 51 1569 8927
subst 8918 8919 415 8923 8928
spec 1576 1 1582
subst 8917 1575 415 8929 8930
refl 8899
law 8932
subst 8916 1574 415 8931 8933
subst 8900 8901 8896 8914 8934
spec 1594 415 8886
subst 8895 8899 8896 8935 8936
subst 8895 8896 8712 8897 8937
* 415 193
= 1618 1592
refl 8939
law 8941
subst 8940 193 415 7772 8942
* 1 6
= 1473 8944
refl 8525
law 8946
subst 8945 193 415 7772 8947
subst 8893 8939 8894 8943 8948
subst 8893 8894 8712 8938 8949
refl 8890
law 8951
subst 8892 8525 8712 8950 8952
* 1 1473
= 8528 8954
refl 8526
law 8956
subst 8955 193 415 7772 8957
subst 8709 8890 8713 8953 8958
subst 8709 8713 8523 8889 8959
refl 8527
law 8961
subst 8708 8526 8523 8960 8962
subst 8531 8690 8532 8707 8963
subst 8531 8532 8524 8689 8964
subst 8530 8527 8524 8965 8962
+ 51 415
+ 51 8710
* 8967 8968
+ 51 1502
+ 51 1497
* 8970 8971
= 8972 1
+ 1 8716
+ 51 8974
+ 8968 8975
+ 5 8718
+ 51 8977
+ 8971 8978
= 8979 1
+ 8710 8975
+ 51 8981
+ 1497 8978
+ 51 8983
= 8984 415
= 8983 1
+ 8508 8975
+ 1 8987
+ 653 8978
+ 5 8989
= 8990 8
= 8989 1
+ 8508 8974
+ 51 8993
+ 653 8977
+ 51 8995
= 8996 415
= 8995 1
spec 8740 8716 8741
subst 8998 8734 8521 8745 8999
refl 8994
law 9001
subst 8997 8993 8521 9000 9002
spec 8580 8974 8586
subst 8992 8994 8548 9003 9004
refl 8988
law 9006
subst 8991 8987 8548 9005 9007
spec 8747 8975 8748
subst 8986 8988 8549 9008 9009
subst 8986 8549 8523 8550 9010
refl 8982
law 9012
subst 8985 8981 8523 9011 9013
+ 8971 1
+ 51 8746
= 9015 9016
spec 1513 8710 1514
spec 9017 8975 9018
subst 8980 8982 8524 9014 9019
* 51 8968
* 415 8968
+ 9021 9022
* 51 8971
* 1502 8971
+ 9024 9025
= 9026 1
+ 8968 9022
+ 8971 9025
= 9029 9015
= 9025 1
+ 1 8517
+ 8968 9032
+ 5 8533
+ 8971 9034
= 9035 1
+ 8710 9032
+ 51 9037
+ 1497 9034
+ 51 9039
= 9040 415
= 9039 1
+ 8508 9032
+ 1 9043
+ 653 9034
+ 5 9045
= 9046 8
spec 8740 8517 8741
refl 9044
law 9049
subst 9047 9043 8716 9048 9050
spec 8747 9032 8748
subst 9042 9044 8974 9051 9052
refl 9038
law 9054
subst 9041 9037 8974 9053 9055
spec 9017 9032 9018
subst 9036 9038 8975 9056 9057
* 1 8968
+ 9021 9059
* 5 8971
+ 9024 9061
= 9062 1
+ 8968 9059
+ 8971 9061
= 9065 9015
= 9061 1
+ 52 8789
+ 1528 8791
= 9069 1
+ 1 8789
+ 5 8791
= 9072 8
refl 9071
law 9074
subst 9073 8789 8517 8798 9075
+ 1 8791
= 9069 9077
refl 9068
law 9079
subst 9078 52 1 5229 9080
subst 9070 9071 9032 9076 9081
spec 5236 8710 5237
subst 9067 9068 9032 9082 9083
refl 9064
law 9085
subst 9066 9059 9032 9084 9086
+ 1 9061
= 9062 9088
= 9024 1
+ 1555 8830
+ 1555 8832
= 9092 1
+ 51 8830
+ 51 8832
= 9095 415
refl 9094
law 9097
subst 9096 8830 8710 8859 9098
= 9092 8863
refl 9091
law 9101
subst 9100 1555 51 1569 9102
subst 9093 9094 8968 9099 9103
spec 1576 8710 1582
subst 9090 9091 8968 9104 9105
refl 9060
law 9107
subst 9089 9021 8968 9106 9108
subst 9063 9064 9033 9087 9109
spec 1594 8968 8886
subst 9031 9060 9033 9110 9111
subst 9031 9033 8975 9058 9112
refl 9028
law 9114
subst 9030 9022 8975 9113 9115
+ 1 9025
= 9026 9117
refl 9023
law 9119
subst 9118 9021 8968 9106 9120
subst 9027 9028 8976 9116 9121
* 8970 1
+ 55 1592
= 9123 9124
spec 1595 415 1596
spec 9125 8968 9126
subst 8973 9023 8976 9122 9127
subst 8973 8976 8524 9020 9128
* 193 1
s 9130
* 8967 9131
* 8970 8514
= 9133 9123
= 8514 1
+ 8710 51
+ 1497 51
= 9137 1
+ 51 8508
+ 1 9139
spec 6645 8508 6647
+ 8508 51
+ 1 9142
+ 653 51
+ 5 9144
= 9145 8
= 8578 8905
spec 15 8508 1354
spec 9147 51 9148
refl 9143
law 9150
subst 9146 9142 9139 9149 9151
spec 8747 51 8748
subst 9138 9143 9140 9152 9153
subst 9138 9140 8968 9141 9154
s 8710
= 1 9137
+ 8710 0
s 9158
+ 1497 0
s 9160
= 9161 193
add0 8710
law 9163
refl 9159
law 9165
subst 9162 9158 8710 9164 9166
addS 8710 0
law 9168
subst 9138 9159 9156 9167 9169
refl 9136
law 9171
subst 9157 9136 9156 9170 9172
= 8514 193
= 8513 1
* 415 1
* 1502 5
= 9177 1
+ 55 8508
+ 343 653
= 9180 8905
refl 9179
law 9182
subst 9181 55 1 1713 9183
spec 1594 1 8886
subst 9178 9179 8710 9184 9185
= 8513 64
refl 9130
law 9188
subst 9187 193 415 7772 9189
subst 9175 9176 8710 9186 9190
refl 9131
law 9192
subst 9174 9130 8710 9191 9193
subst 9135 9156 9136 9173 9194
subst 9135 9136 8968 9155 9195
refl 9132
law 9197
subst 9134 9131 8968 9196 9198
* 1 8514
= 8515 9200
s 193
= 2693 1
+ 415 51
+ 1502 51
= 9205 1
+ 51 1898
+ 51 1132
= 9208 415
refl 9207
law 9210
subst 9209 1898 415 7756 9211
spec 1512 51 7751
subst 9206 9207 8967 9212 9213
s 415
= 1 9205
+ 415 0
s 9217
+ 1502 0
s 9219
= 9220 193
add0 415
law 9222
refl 9218
law 9224
subst 9221 9217 415 9223 9225
addS 415 0
law 9227
subst 9206 9218 9215 9226 9228
refl 9204
law 9230
subst 9216 9204 9215 9229 9231
= 2693 193
refl 9202
law 9234
subst 9233 193 415 7772 9235
subst 9203 9215 9204 9232 9236
subst 9203 9204 8967 9214 9237
* 9202 9131
refl 9239
law 9240
subst 9201 9202 8967 9238 9241
subst 8516 9132 8969 9199 9242
subst 8516 8969 8524 9129 9243
subst 8516 8524 8527 8966 9244
subst 8511 193 5 8512 9245
mp 8504 8505 9246
intro 9247
mp 8501 1354 9248
intro 9249
gen 9250
mp 196 8494 9251
intro 9252
dne 9253
intro 9254
gen 9255
mp 661 8492 9256
intro 9257
spec 198 1 1354
= 0 1
imp 9260 89
imp 597 9261
spec 189 0 1354
spec 9262 1 9263
mp 597 9264 1354
subst 1134 1 0 1354 1363
mp 9260 9265 9266
intro 9267
mp 192 9259 9268
intro 9269
gen 9270
mp 652 9258 9271
intro 9272
= 8 246
imp 9274 89
all 9275
imp 9276 89
imp 9277 636
imp 597 9278
all 9279
imp 9280 640
imp 9281 89
imp 9282 89
imp 597 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 648 9288
all 9289
= 8 0
imp 9291 89
all 9292
imp 9293 89
imp 9294 636
imp 597 9295
all 9296
imp 9297 200
imp 9298 89
imp 9299 89
imp 597 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
ind 648
= 59 168
imp 9307 89
all 9308
imp 9309 89
imp 9294 9310
imp 597 9311
all 9312
imp 102 89
imp 9313 9314
imp 9315 89
imp 9316 89
imp 419 9317
imp 9318 89
spec 9303 193 1354
mp 419 1354 7716
= 415 0
imp 9322 89
all 9323
imp 9324 89
spec 181 0 1354
imp 108 597
imp 593 9327
all 9328
spec 125 51 1354
spec 9329 1 9330
spec 9328 0 9331
mp 597 9332 1354
mp 9294 9333 1354
mp 9325 9326 9334
intro 9335
dne 9336
intro 9337
intro 9338
gen 9339
mp 9313 1354 9340
mp 102 9341 4454
intro 9342
mp 9316 9321 9343
intro 9344
mp 9319 9320 9345
intro 9346
mp 9305 9306 9347
= 8 223
imp 9349 89
all 9350
imp 9351 89
imp 9352 636
imp 597 9353
all 9354
imp 853 89
imp 9355 9356
imp 9357 89
imp 9358 89
imp 597 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
* 5 168
= 415 9365
imp 9366 89
all 9367
imp 9368 89
* 17 246
= 59 9370
imp 9371 89
all 9372
imp 9373 89
imp 9277 9374
imp 597 9375
all 9376
= 113 9365
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9377 9382
imp 9383 89
imp 9384 89
imp 9369 9385
imp 9386 89
spec 9362 8944 1354
= 415 168
imp 9389 89
all 9390
imp 9391 89
spec 604 1 1354
spec 603 6 9393
mp 597 9394 1354
spec 419 5 1354
mp 9392 9395 9396
mp 9369 1354 9397
= 1 168
imp 9399 89
= 70 112
imp 9401 89
all 9402
imp 9403 89
= 70 148
imp 9405 89
all 9406
imp 9407 89
imp 9404 9408
spec 617 1 1354
spec 616 5 9410
spec 9409 168 9411
imp 677 725
imp 597 9413
spec 9414 1 1354
mp 597 9415 1354
spec 619 17 7029
spec 209 168 7027
mp 9277 9418 1354
mp 9400 9419 1354
mp 263 9417 9420
mp 632 9416 9421
mp 636 9412 9422
mp 9374 1354 9423
intro 9424
= 64 9365
spec 9372 5 1354
= 7149 9370
subst 1134 1 168 1354 1363
* 1 246
= 251 9430
spec 66 168 1354
spec 9431 5 9432
subst 9428 168 1 9429 9433
mp 9426 9427 9434
intro 9435
mp 9374 1354 9436
intro 9437
mp 9400 9425 9438
intro 9439
dne 9440
intro 9441
intro 9442
gen 9443
mp 9377 1354 9444
= 8 9365
imp 9446 89
all 9447
imp 9448 89
spec 3596 1 3597
spec 4632 8944 9450
mp 121 9451 1354
spec 627 1 1354
spec 626 6 9453
mp 9392 9454 9396
mp 9449 9452 9455
mp 9381 9445 9456
intro 9457
mp 9384 9398 9458
intro 9459
mp 9387 9388 9460
intro 9461
intro 9462
mp 121 1354 1354
intro 9464
intro 9465
mp 641 1354 9466
intro 9467
dne 9468
mp 121 9463 9469
intro 9470
mp 639 1354 1354
intro 9472
intro 9473
mp 641 1354 9474
intro 9475
dne 9476
mp 639 9471 9477
intro 9478
mp 642 1354 1354
intro 9480
intro 9481
mp 644 1354 9482
intro 9483
dne 9484
mp 642 9479 9485
intro 9486
mp 644 1354 3776
intro 9488
dne 9489
mp 597 9487 9490
intro 9491
mp 645 9492 1354
mp 9364 1354 9493
intro 9494
gen 9495
mp 647 1354 9496
intro 9497
dne 9498
intro 9499
gen 9500
mp 9290 9348 9501
gen 9502
mp 650 9273 9503
intro 9504
+ 1530 1
= 9506 69
imp 9507 89
all 9508
imp 9509 89
= 25 1530
imp 9511 89
all 9512
imp 9513 89
= 113 6009
imp 9515 89
all 9516
imp 9517 89
+ 6009 1
= 9519 5
imp 9520 89
all 9521
imp 9522 89
imp 9523 121
imp 9518 9524
spec 4633 1528 4634
spec 9525 59 9526
= 5 1528
imp 2671 121
spec 110 5 1354
spec 9529 1528 9530
= 1 1530
refl 1528
law 9533
subst 9532 1528 5 1534 9534
mp 9528 9531 9535
mp 9514 9527 9536
= 9519 148
imp 9538 89
all 9539
imp 9540 89
imp 597 9541
imp 6836 9542
= 147 6020
imp 9544 89
all 9545
imp 9546 89
imp 108 9547
imp 4683 9548
all 9549
= 3312 112
imp 9551 89
all 9552
imp 9553 89
* 225 17
+ 9555 1
= 9556 148
imp 9557 89
all 9558
imp 9559 89
imp 108 9560
imp 9554 9561
all 9562
all 9563
spec 157 5 1354
spec 9564 5 9565
spec 9550 51 9566
spec 9543 1 9567
mp 3811 9568 3813
mp 597 9569 1354
mp 9510 9537 9570
intro 9571
gen 9572
gen 9573
mp 628 9505 9574
intro 9575
+ 1365 1
= 9577 1132
imp 9578 89
all 9579
imp 9580 89
= 5888 18
imp 9582 89
all 9583
imp 9584 89
imp 9585 4630
all 9586
spec 166 5 1354
spec 9587 1 9588
spec 164 51 9589
= 169 1132
imp 9591 89
all 9592
imp 9593 89
= 9577 168
imp 9595 89
all 9596
imp 9597 89
= 1372 5
imp 9599 89
all 9600
imp 9601 89
imp 1934 9602
imp 1376 9603
= 1127 17
imp 9605 89
all 9606
imp 9607 89
imp 108 1131
imp 9608 9609
all 9610
spec 125 1132 1354
spec 9611 6 9612
spec 9604 1898 9613
= 1132 6
imp 1623 9602
spec 110 1132 1354
spec 9616 6 9617
refl 6
law 9619
subst 9399 6 1502 1638 9620
subst 1623 1502 6 9621 1606
mp 9615 9618 9622
mp 9598 9614 9623
= 7 1132
imp 9625 89
all 9626
imp 9627 89
= 386 168
imp 9629 89
all 9630
imp 9631 89
imp 186 1934
imp 9632 9633
spec 1943 193 1944
spec 9634 1898 9635
mp 173 9636 1354
= 193 1898
imp 7754 186
spec 110 193 1354
spec 9639 1898 9640
subst 7757 1898 415 7756 7770
subst 7754 415 1898 9642 7772
mp 9638 9641 9643
mp 9628 9637 9644
mp 9594 9624 9645
mp 9581 9590 9646
intro 9647
gen 9648
gen 9649
mp 621 9576 9650
intro 9651
= 5672 662
imp 9653 89
all 9654
imp 9655 89
* 112 64
= 9657 69
spec 9654 64 1354
* 127 5822
= 9660 1
* 606 5
* 6020 17
= 9663 7149
refl 9662
law 9665
subst 9664 606 17 1354 9666
= 1 9663
spec 6524 1 6525
spec 6055 5 9669
subst 9668 9662 9657 9670 9666
subst 9661 9662 69 9667 9671
mp 9658 9659 9672
intro 9673
mp 9656 1354 9674
intro 9675
gen 9676
mp 609 1354 9677
intro 9678
dne 9679
intro 9680
gen 9681
gen 9682
gen 9683
mp 618 9652 9684
intro 9685
+ 1555 1
= 9687 69
imp 9688 89
all 9689
imp 9690 89
= 415 1555
imp 9692 89
all 9693
imp 9694 89
= 9687 5
imp 9696 89
all 9697
imp 9698 89
imp 9699 597
imp 9695 9700
spec 9329 1555 9330
spec 9701 59 9702
= 51 1555
= 51 1
imp 9705 597
spec 110 51 1354
spec 9706 1555 9707
= 1 1555
refl 1555
law 9710
subst 9709 1555 51 1569 9711
mp 9704 9708 9712
mp 9695 9703 9713
= 9687 148
imp 9715 89
all 9716
imp 9717 89
imp 597 9718
imp 787 9719
= 4702 6020
imp 9721 89
all 9722
imp 9723 89
imp 108 9724
imp 673 9725
all 9726
spec 4717 5 4718
spec 9727 51 9728
spec 9720 1 9729
mp 593 9730 1354
mp 597 9731 1354
mp 9691 9714 9732
intro 9733
intro 9734
gen 9735
gen 9736
mp 605 9686 9737
intro 9738
= 224 1982
imp 9740 89
all 9741
imp 9742 89
+ 1987 127
= 17 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 1976 9752
imp 9753 89
imp 9754 89
imp 357 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
= 386 1982
imp 9764 89
all 9765
imp 9766 89
+ 1987 112
= 17 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
imp 9775 89
imp 1976 9776
imp 9777 89
imp 9778 89
imp 357 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 104
imp 9763 9788
all 9789
all 9790
imp 587 9791
all 9792
imp 361 465
all 9794
all 9795
= 224 344
imp 9797 89
all 9798
imp 9799 89
+ 349 127
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 89
imp 9796 9809
imp 9810 89
imp 9811 89
imp 357 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9796 399
imp 9821 89
imp 9822 89
imp 357 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 104
imp 9820 9832
all 9833
all 9834
ind 587
imp 361 517
all 9837
all 9838
imp 9839 399
imp 9840 89
imp 9841 89
imp 357 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 411
spec 413 17 1354
spec 9851 1 9852
mp 9831 9853 1354
subst 1134 1 51 9854 1363
spec 9851 5 9852
mp 9820 9856 1354
subst 2671 51 1 9855 9857
intro 9858
intro 9859
gen 9860
gen 9861
mp 9835 9836 9862
imp 2360 2028
all 9864
all 9865
= 386 3416
imp 9867 89
all 9868
imp 9869 89
+ 3421 112
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 9866 9879
imp 9880 89
imp 9881 89
imp 357 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 17 5664
imp 9891 89
imp 9890 9892
imp 9893 89
imp 9894 89
all 9895
= 386 2037
imp 9897 89
all 9898
imp 9899 89
+ 2042 112
= 17 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9900 9906
imp 9907 89
imp 9908 89
imp 2031 9909
imp 9910 89
imp 9911 89
imp 357 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 3628 2165
all 9921
all 9922
= 386 3611
imp 9924 89
all 9925
imp 9926 89
+ 3616 112
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 9923 9936
imp 9937 89
imp 9938 89
imp 357 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
= 5 5010
imp 9948 89
imp 9947 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9920 9954
imp 448 2165
all 9956
all 9957
imp 9958 485
imp 9959 89
imp 9960 89
imp 357 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 500 2217
all 9970
all 9971
imp 9972 536
imp 9973 89
imp 9974 89
imp 357 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
= 5 5337
imp 9984 89
imp 9983 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9969 9990
all 9991
spec 558 112 1354
spec 9992 17 9993
spec 9955 5 9994
mp 9763 9995 1354
= 17 5010
imp 9997 89
imp 9947 9998
imp 9999 89
imp 10000 89
all 10001
= 224 2037
imp 10003 89
all 10004
imp 10005 89
+ 2042 127
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 2031 10015
imp 10016 89
imp 10017 89
imp 357 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 2103 89
imp 2168 10027
imp 10028 89
imp 10029 89
imp 357 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 2470 2217
all 10039
all 10040
* 2008 5
s 10042
= 386 10043
imp 10044 89
all 10045
imp 10046 89
* 1 10043
+ 10048 112
= 17 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10047 10054
imp 10055 89
imp 10056 89
imp 10041 10057
imp 10058 89
imp 10059 89
imp 357 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 9985
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10038 10073
imp 448 2217
all 10075
all 10076
imp 10077 485
imp 10078 89
imp 10079 89
imp 357 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
* 5 2508
s 10089
+ 10090 1
= 10091 368
imp 10092 89
all 10093
imp 10094 89
+ 373 10089
= 127 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10095 10101
imp 10102 89
imp 292 10103
imp 500 10104
all 10105
all 10106
imp 10107 536
imp 10108 89
imp 10109 89
imp 357 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
= 5 7912
imp 10119 89
imp 10118 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10088 10125
all 10126
spec 558 127 1354
spec 10127 112 10128
spec 10074 5 10129
mp 10026 10130 1354
= 112 17
= 5029 1
mp 9997 1354 1354
intro 10134
intro 10135
mp 9999 1354 10136
intro 10137
dne 10138
subst 4997 17 5010 10139 5004
= 5029 5337
= 224 3611
imp 10142 89
all 10143
imp 10144 89
+ 3616 127
= 17 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10145 10151
imp 10152 89
imp 10153 89
imp 9923 10154
imp 10155 89
imp 10156 89
imp 357 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
= 1461 10043
imp 10166 89
all 10167
imp 10168 89
+ 10048 225
= 17 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 10169 10175
imp 10176 89
imp 10177 89
imp 10041 10178
imp 10179 89
imp 10180 89
imp 357 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10068 2671
imp 10189 10190
= 169 2201
imp 10192 89
all 10193
imp 10194 89
imp 10195 10104
all 10196
all 10197
* 2104 5
s 10199
= 224 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 127
= 17 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10213 89
imp 10198 10214
imp 10215 89
imp 10216 89
imp 357 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
= 386 10200
imp 10226 89
all 10227
imp 10228 89
+ 10205 112
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10229 10235
imp 10236 89
imp 10237 89
imp 10198 10238
imp 10239 89
imp 10240 89
imp 357 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 104
imp 10225 10250
all 10251
spec 10252 5 1354
spec 10191 1 10253
= 112 1020
imp 10255 89
imp 10165 10256
mp 10165 1354 1354
intro 10258
intro 10259
mp 10257 1354 10260
intro 10261
dne 10262
mp 10165 10254 10263
mp 9947 1354 1354
intro 10265
intro 10266
mp 9999 1354 10267
intro 10268
dne 10269
mp 9947 10264 10270
refl 1020
law 10272
subst 10141 5 1 10271 10273
subst 10133 5010 17 10140 10274
mp 10255 1354 1354
intro 10276
intro 10277
mp 10257 1354 10278
intro 10279
dne 10280
subst 4284 1020 17 10275 10281
mp 10132 1354 10282
intro 10283
gen 10284
mp 10002 10131 10285
intro 10286
dne 10287
mp 37 1354 10288
intro 10289
gen 10290
mp 9896 9996 10291
intro 10292
dne 10293
intro 10294
intro 10295
gen 10296
gen 10297
intro 10298
gen 10299
mp 9793 9863 10300
gen 10301
mp 589 9739 10302
intro 10303
imp 9896 89
= 112 5010
imp 10306 89
imp 9947 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
s 8363
= 7 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 5
= 112 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
imp 10326 89
all 10327
imp 2265 89
all 10329
imp 10330 89
all 10331
spec 442 5 1354
spec 10332 1 10333
spec 440 112 10334
= 127 5337
imp 10336 89
imp 10068 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
spec 10340 1 1354
= 127 350
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 348 10348
imp 10349 89
= 362 285
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 283 10355
imp 10356 89
= 362 2020
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 2019 10362
imp 10363 89
imp 10357 10364
imp 2360 10365
all 10366
all 10367
= 169 3416
imp 10369 89
all 10370
imp 10371 89
+ 3421 17
= 127 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 89
imp 10368 10381
imp 10382 89
imp 10383 89
imp 10350 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
spec 9945 17 1354
= 342 2333
imp 10391 89
all 10392
imp 10393 89
+ 2338 51
= 112 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
* 366 127
s 10403
= 504 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 502
= 225 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
imp 963 10417
imp 500 10418
all 10419
all 10420
imp 10421 10327
imp 10422 89
imp 10423 89
imp 10402 10424
imp 10425 89
spec 10387 5 1354
mp 10402 1354 1354
= 386 2008
imp 10429 89
all 10430
imp 10431 89
* 2381 225
s 10433
= 2015 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 2013
= 362 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
imp 3107 10447
imp 10432 10448
* 366 362
s 10450
= 2152 10451
imp 10452 89
all 10453
imp 10454 89
* 1 10451
+ 10456 2150
= 449 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10455 10462
imp 10463 89
imp 820 10464
imp 2108 10465
all 10466
spec 10467 5 1354
spec 10449 1 10468
= 3339 1969
imp 10470 89
all 10471
imp 10472 89
imp 3359 1934
imp 3655 10474
spec 1943 362 1944
spec 10475 444 10476
mp 500 10477 1354
spec 102 362 1354
mp 10473 10478 10479
mp 1973 10469 10480
mp 963 10481 1354
intro 10482
intro 10483
gen 10484
gen 10485
mp 10421 1354 10486
mp 10326 10487 1354
intro 10488
mp 10423 10428 10489
intro 10490
mp 10426 10427 10491
intro 10492
mp 10389 10390 10493
intro 10494
mp 9947 1354 10495
* 1980 17
s 10497
= 365 10498
imp 10499 89
all 10500
imp 10501 89
* 1 10498
+ 10503 363
= 112 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10502 10509
imp 10510 89
= 224 10498
imp 10512 89
all 10513
imp 10514 89
+ 10503 127
= 112 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
* 2035 112
s 10524
= 1461 10525
imp 10526 89
all 10527
imp 10528 89
* 1 10525
+ 10530 225
= 127 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10529 10536
imp 10537 89
= 7 10525
imp 10539 89
all 10540
imp 10541 89
+ 10530 5
= 127 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10542 10548
imp 10549 89
imp 10550 4284
imp 10538 10551
* 2088 127
s 10553
= 169 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 17
= 225 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
= 7 10554
imp 10568 89
all 10569
imp 10570 89
+ 10559 5
= 225 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10571 10577
imp 10578 89
imp 10579 104
imp 10567 10580
all 10581
imp 3107 104
imp 3095 10583
all 10584
all 10585
= 449 314
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 312 10591
imp 10592 89
= 449 326
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 325 10598
imp 10599 89
imp 10600 104
imp 10593 10601
all 10602
all 10603
all 10604
spec 339 17 1354
spec 10605 5 10606
spec 10586 223 10607
spec 10582 112 10608
spec 10552 5010 10609
mp 10523 10610 1354
= 1461 226
imp 10612 89
all 10613
imp 10614 89
= 3609 444
imp 10616 89
all 10617
imp 10618 89
* 444 112
s 10620
= 7 10621
imp 10622 89
all 10623
imp 10624 89
* 1 10621
+ 10626 5
= 127 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10625 10632
imp 10633 89
= 452 10525
imp 10635 89
all 10636
imp 10637 89
+ 10530 450
= 127 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10638 10644
imp 10645 89
imp 10634 10646
imp 10619 10647
imp 1973 10418
all 10649
spec 10650 127 1354
spec 10648 1 10651
spec 92 223 1354
mp 10615 10652 10653
mp 10326 10654 1354
mp 10511 10611 10655
mp 10306 10496 10656
intro 10657
mp 10309 10343 10658
intro 10659
mp 10342 1354 10660
intro 10661
gen 10662
mp 10328 10335 10663
intro 10664
dne 10665
intro 10666
mp 484 1354 1354
intro 10668
intro 10669
mp 486 1354 10670
intro 10671
dne 10672
mp 484 10667 10673
intro 10674
mp 468 1354 1354
intro 10676
intro 10677
mp 486 1354 10678
intro 10679
dne 10680
mp 468 10675 10681
intro 10682
mp 487 1354 1354
intro 10684
intro 10685
mp 489 1354 10686
intro 10687
dne 10688
mp 487 10683 10689
intro 10690
mp 489 1354 2997
intro 10692
dne 10693
mp 357 10691 10694
intro 10695
mp 490 10696 1354
mp 10312 1354 10697
intro 10698
gen 10699
mp 492 1354 10700
intro 10701
dne 10702
mp 10305 1354 10703
intro 10704
gen 10705
mp 495 1354 10706
intro 10707
dne 10708
intro 10709
gen 10710
gen 10711
gen 10712
mp 559 10304 10713
intro 10714
imp 301 89
all 10716
+ 764 5
= 10718 17
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 325 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
* 193 5
spec 431 10729 1354
spec 10728 17 10730
imp 333 89
all 10732
imp 10733 89
spec 10732 1 1354
= 10718 225
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 325 10740
imp 10741 89
imp 10742 333
* 690 1
+ 10744 5
= 10745 362
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 2066 10750
imp 10751 89
imp 10752 2075
all 10753
= 294 449
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 283 10759
imp 10760 89
= 449 285
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 283 10766
imp 10767 89
imp 10761 10768
all 10769
all 10770
spec 436 112 1354
spec 10771 17 10772
spec 10754 5 10773
spec 10743 1 10774
mp 301 10775 1354
mp 292 10735 10776
intro 10777
mp 10734 1354 10778
intro 10779
gen 10780
mp 10717 10731 10781
intro 10782
dne 10783
gen 10784
gen 10785
gen 10786
mp 443 10715 10787
intro 10788
mp 283 1354 1354
intro 10790
intro 10791
mp 300 1354 10792
intro 10793
dne 10794
mp 283 1354 10795
mp 298 1354 1354
intro 10797
intro 10798
mp 300 1354 10799
intro 10800
dne 10801
spec 316 1 1354
= 225 1
+ 4567 17
= 10805 42
= 764 313
spec 66 279 1354
spec 10807 1 10808
refl 294
law 10810
subst 10806 293 284 10809 10811
= 1 10805
subst 10813 294 127 1354 10811
subst 10804 294 285 10812 10814
mp 286 10803 10815
intro 10816
mp 318 1354 10817
intro 10818
gen 10819
mp 297 10802 10820
intro 10821
dne 10822
mp 289 10796 10823
intro 10824
intro 10825
gen 10826
gen 10827
gen 10828
gen 10829
mp 437 10789 10830
intro 10831
= 264 168
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 263 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 430 10842
all 10843
= 7 168
imp 10845 89
all 10846
imp 10847 89
+ 8495 5
= 10849 0
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
ind 430
+ 58 0
= 10861 0
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 419 10866
imp 10867 89
spec 10857 0 1354
* 193 0
+ 10870 0
= 10871 0
spec 10863 0 1354
* 6 0
+ 10874 0
= 10875 1
mul0 193
law 10877
add0 10870
law 10879
subst 10876 10870 0 10878 10880
mp 10872 10873 10881
intro 10882
mp 10865 9321 10883
intro 10884
mp 10868 10869 10885
intro 10886
mp 10859 10860 10887
+ 234 5
= 10889 246
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 6814 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
mp 424 1354 1354
intro 10900
intro 10901
mp 426 1354 10902
intro 10903
dne 10904
+ 7901 5
= 10906 223
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 6905 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
= 6 246
imp 10917 89
= 2376 223
imp 10919 89
all 10920
imp 10921 89
+ 234 168
= 10923 246
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
spec 10914 6 1354
imp 1621 89
= 2382 5
imp 10933 89
all 10934
imp 10935 89
imp 10932 10936
imp 1934 10937
spec 210 6 1354
spec 10938 246 10939
mp 3819 10940 1354
mp 10918 10941 1354
mp 10922 1354 10942
+ 251 6
= 10944 168
spec 10925 1 1354
+ 231 168
= 10947 1
s 264
+ 231 17
s 10950
= 10951 193
refl 10949
law 10953
subst 10952 264 17 1354 10954
addS 251 5
law 10956
subst 10948 10949 168 10955 10957
mp 10945 10946 10958
intro 10959
mp 10927 10943 10960
intro 10961
mp 10930 10931 10962
intro 10963
mp 10916 1354 10964
intro 10965
+ 234 0
= 10967 246
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 4691 10972
imp 10973 89
spec 10914 0 1354
spec 419 112 1354
mp 4691 1354 10976
* 246 193
+ 10978 0
= 10979 168
spec 10969 193 1354
* 223 6
+ 10982 0
= 10983 1
+ 251 246
+ 231 223
= 10986 1
+ 64 1
+ 64 168
= 10988 10989
= 1 223
subst 9399 6 246 1354 9620
refl 246
law 10993
subst 10991 246 6 10992 10994
+ 58 6
refl 10996
law 10997
subst 10990 6 246 10995 10998
subst 10987 10944 168 10958 10999
mulS 246 1
law 11001
add0 10978
law 11003
subst 10984 10978 10985 11002 11004
subst 10984 10985 168 11000 11005
mp 10980 10981 11006
intro 11007
mp 10971 10977 11008
intro 11009
mp 10974 10975 11010
intro 11011
mp 10916 1354 11012
intro 11013
mp 10918 10966 11014
intro 11015
dne 11016
mp 10916 1354 11017
intro 11018
gen 11019
mp 423 10905 11020
intro 11021
dne 11022
intro 11023
mp 263 1354 1354
intro 11025
intro 11026
mp 426 1354 11027
intro 11028
dne 11029
mp 263 11024 11030
mp 10899 1354 11031
intro 11032
gen 11033
mp 429 1354 11034
intro 11035
dne 11036
intro 11037
gen 11038
mp 10844 10888 11039
gen 11040
mp 432 10832 11041
intro 11042
imp 97 419
spec 175 0 1354
spec 11044 1 11045
mp 97 11046 6796
gen 11047
mp 420 11043 11048
intro 11049
= 5 51
= 17 51
= 224 2333
imp 11053 89
all 11054
imp 11055 89
+ 2338 127
= 112 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11056 11062
imp 11063 89
= 112 1
imp 2346 11065
imp 11064 11066
= 169 2296
imp 11068 89
all 11069
imp 11070 89
+ 2301 17
= 127 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
= 7 2296
imp 11080 89
all 11081
imp 11082 89
+ 2301 5
= 127 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11083 11089
imp 11090 89
imp 11091 104
imp 11079 11092
all 11093
= 362 314
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 312 11099
imp 11100 89
= 362 326
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 325 11106
imp 11107 89
imp 11108 104
imp 11101 11109
all 11110
all 11111
all 11112
spec 339 5 1354
spec 11113 1 11114
spec 337 0 11115
spec 11094 17 11116
spec 11067 51 11117
mp 398 11118 1354
mp 357 11119 1354
intro 11120
mp 398 1354 1354
intro 11122
intro 11123
mp 400 1354 11124
intro 11125
dne 11126
mp 398 11121 11127
intro 11128
mp 385 1354 1354
intro 11130
intro 11131
mp 400 1354 11132
intro 11133
dne 11134
mp 385 11129 11135
intro 11136
mp 401 1354 1354
intro 11138
intro 11139
mp 403 1354 11140
intro 11141
dne 11142
mp 401 11137 11143
intro 11144
mp 403 1354 2997
intro 11146
dne 11147
mp 357 11145 11148
intro 11149
mp 404 11150 1354
mp 11052 1354 11151
intro 11152
gen 11153
mp 406 1354 11154
intro 11155
dne 11156
mp 11051 1354 11157
intro 11158
gen 11159
mp 409 1354 11160
intro 11161
dne 11162
intro 11163
gen 11164
gen 11165
mp 414 11050 11166
intro 11167
+ 764 17
= 11169 225
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 312 11174
imp 11175 89
+ 4744 112
= 11177 362
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 4548 11182
imp 11183 89
= 7 3892
imp 11185 89
all 11186
imp 11187 89
+ 4744 5
= 11189 362
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 11188 11194
imp 11195 89
imp 11196 2671
imp 11184 11197
+ 4756 17
= 11199 449
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 3931 11204
imp 11205 89
= 7 3927
imp 11207 89
all 11208
imp 11209 89
+ 4756 5
= 11211 449
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 104
imp 11206 11219
all 11220
= 252 501
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 250 11226
imp 11227 89
= 264 501
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 263 11233
imp 11234 89
imp 11235 104
imp 11228 11236
all 11237
all 11238
spec 276 127 1354
spec 11239 278 11240
spec 11221 5 11241
spec 11198 1 11242
+ 3897 5
= 362 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11188 11249
imp 11250 89
imp 11251 11196
+ 4778 5
= 11253 449
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 811 11258
imp 11259 89
imp 820 11260
all 11261
= 501 285
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 283 11267
imp 11268 89
= 294 501
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 283 11274
imp 11275 89
imp 11269 11276
all 11277
all 11278
spec 305 127 1354
spec 11279 112 11280
spec 11262 17 11281
spec 11252 5 11282
mp 321 11283 1354
mp 11176 11243 11284
spec 11252 1 11282
mp 333 11286 1354
mp 10742 11285 11287
intro 11288
intro 11289
gen 11290
gen 11291
gen 11292
gen 11293
gen 11294
mp 340 11168 11295
intro 11296
mp 291 1354 10792
intro 11298
dne 11299
mp 283 1354 11300
spec 11171 1 1354
= 10805 1
subst 11303 285 127 4487 10812
mp 295 11302 11304
intro 11305
mp 11173 1354 11306
intro 11307
gen 11308
mp 288 4477 11309
intro 11310
dne 11311
mp 298 11301 11312
intro 11313
intro 11314
gen 11315
gen 11316
gen 11317
gen 11318
mp 306 11297 11319
intro 11320
imp 236 89
all 11322
= 232 10950
= 5131 1411
= 127 112
imp 11325 11326
= 5340 13
= 225 5
imp 11328 11329
all 11330
spec 46 112 1354
spec 11331 17 11332
spec 11327 231 11333
+ 8363 127
= 11335 1
= 362 1
+ 7901 112
+ 8363 112
= 11338 11339
imp 632 2671
imp 121 11341
spec 214 5 1354
spec 11342 1 11343
= 386 226
imp 11345 89
all 11346
imp 11347 89
= 224 444
imp 11349 89
all 11350
imp 11351 89
+ 521 112
= 11353 362
+ 7901 127
= 11355 362
imp 11356 204
imp 11354 11357
imp 11352 11358
= 1461 1969
imp 11360 89
all 11361
imp 11362 89
+ 3415 127
= 11364 449
* 444 1
+ 11366 225
= 11367 449
imp 11368 204
imp 11365 11369
imp 11363 11370
all 11371
= 3609 2008
imp 11373 89
all 11374
imp 11375 89
+ 3610 225
= 11377 501
* 1969 1
+ 11379 17
= 11380 501
imp 11381 204
imp 11378 11382
imp 11376 11383
all 11384
all 11385
= 224 2104
imp 11387 89
all 11388
imp 11389 89
+ 10042 112
= 11391 939
* 2008 1
+ 11393 17
= 11394 939
imp 11395 204
imp 11392 11396
imp 11390 11397
all 11398
all 11399
all 11400
= 232 2149
= 235 2149
imp 11403 204
imp 11402 11404
imp 230 11405
all 11406
all 11407
all 11408
all 11409
spec 244 225 1354
spec 11410 127 11411
spec 11401 17 11412
spec 11386 112 11413
spec 11372 1 11414
spec 11359 5 11415
mp 11348 11416 1354
mp 236 11417 1354
mp 233 11418 1354
mp 108 11344 11419
= 1461 444
imp 11421 89
all 11422
imp 11423 89
= 11335 362
= 11338 362
imp 11426 632
imp 11425 11427
imp 11424 11428
= 3609 1969
imp 11430 89
all 11431
imp 11432 89
+ 3415 225
= 11434 449
+ 11366 127
= 11436 449
imp 11437 204
imp 11435 11438
imp 11433 11439
all 11440
= 2744 2008
imp 11442 89
all 11443
imp 11444 89
+ 3610 362
= 11446 501
imp 11447 11382
imp 11445 11448
all 11449
all 11450
spec 11401 112 11412
spec 11451 17 11452
spec 11441 5 11453
spec 11429 1 11454
mp 230 11455 1354
mp 233 11456 1354
mp 236 11457 1354
mp 204 11420 11458
subst 2709 5 1 11459 2711
subst 1134 1 5 11460 1363
refl 10950
law 11462
subst 11340 5 1 11461 11463
= 1 11353
refl 235
law 11466
subst 11465 235 225 1354 11467
subst 11337 235 10950 11464 11468
subst 11336 225 10950 11469 1354
mp 11324 11334 11470
mp 10132 1354 11471
intro 11472
gen 11473
mp 11323 1354 11474
intro 11475
dne 11476
mp 37 1354 11477
intro 11478
gen 11479
mp 255 1354 11480
intro 11481
dne 11482
intro 11483
mp 268 1354 1354
intro 11485
intro 11486
mp 270 1354 11487
intro 11488
dne 11489
mp 268 11484 11490
intro 11491
mp 270 1354 11027
intro 11493
dne 11494
mp 263 11492 11495
intro 11496
mp 271 11497 1354
intro 11498
mp 256 1354 1354
intro 11500
intro 11501
mp 258 1354 11502
intro 11503
dne 11504
mp 256 11499 11505
intro 11506
mp 250 1354 1354
intro 11508
intro 11509
mp 258 1354 11510
intro 11511
dne 11512
mp 250 11507 11513
intro 11514
mp 259 11515 1354
intro 11516
intro 11517
gen 11518
gen 11519
gen 11520
gen 11521
mp 277 11321 11522
intro 11523
s 11335
+ 11525 1
= 11526 11335
imp 11527 89
all 11528
imp 11529 89
spec 181 232 1354
+ 11353 1
= 11532 11335
imp 11533 89
all 11534
imp 11535 89
= 11526 11353
imp 11537 89
all 11538
imp 11539 89
+ 10620 225
s 11541
+ 11542 1
* 444 17
+ 11544 127
= 11543 11545
imp 11546 89
all 11547
imp 11548 89
+ 11545 1
= 11550 5
imp 11551 89
all 11552
imp 11553 89
= 11543 5
imp 11555 89
all 11556
imp 11557 89
imp 11554 11558
imp 11549 11559
* 1969 127
+ 11561 362
s 11562
+ 11563 1
= 11564 17
imp 11565 89
all 11566
imp 11567 89
= 11564 5
imp 11569 89
all 11570
imp 11571 89
imp 108 11572
imp 11568 11573
all 11574
s 232
spec 125 11576 1354
spec 11575 235 11577
spec 11560 232 11578
+ 8363 226
+ 11580 1
= 11581 11353
imp 11582 89
all 11583
imp 11584 89
= 11526 11580
imp 11586 89
all 11587
imp 11588 89
+ 10620 444
= 11543 11590
imp 11591 89
all 11592
imp 11593 89
+ 11590 1
= 11595 5
imp 11596 89
all 11597
imp 11598 89
imp 11599 11558
imp 11594 11600
spec 11575 10986 11577
spec 11601 235 11602
+ 8363 223
+ 11604 1
= 11605 11580
imp 11606 89
all 11607
imp 11608 89
= 11526 11604
imp 11610 89
all 11611
imp 11612 89
+ 10620 226
= 11543 11614
imp 11615 89
all 11616
imp 11617 89
+ 11614 1
= 11619 5
imp 11620 89
all 11621
imp 11622 89
imp 11623 11558
imp 11618 11624
+ 231 246
spec 11575 11626 11577
spec 11625 10986 11627
= 11576 11626
= 11525 1
imp 11630 11558
spec 110 11576 1354
spec 11631 11626 11632
= 1 11604
addS 231 112
law 11635
refl 11626
law 11637
subst 11634 11626 11576 11636 11638
mp 11629 11633 11639
mp 11613 11628 11640
+ 8363 1
= 11642 8363
imp 11643 89
all 11644
imp 11645 89
+ 10620 1
= 11647 10620
imp 11648 89
all 11649
imp 11650 89
+ 10620 5
= 11619 11652
imp 11653 89
all 11654
imp 11655 89
imp 1469 11656
imp 11651 11657
+ 11561 1
= 11659 11561
imp 11660 89
all 11661
imp 11662 89
+ 11561 17
+ 11664 1
+ 11561 5
= 11665 11666
imp 11667 89
all 11668
imp 11669 89
imp 108 11670
imp 11663 11671
all 11672
+ 2858 1
= 11674 112
imp 11675 89
all 11676
imp 11677 89
+ 2858 17
+ 11679 1
= 11680 135
imp 11681 89
all 11682
imp 11683 89
imp 108 11684
imp 11678 11685
all 11686
all 11687
spec 144 231 1354
spec 11688 231 11689
spec 11673 246 11690
spec 11658 223 11691
spec 92 231 1354
mp 11646 11692 11693
mp 230 11694 1354
mp 11609 11641 11695
mp 11589 11603 11696
+ 521 1
= 11698 11353
imp 11699 89
all 11700
imp 11701 89
= 11581 521
imp 11703 89
all 11704
imp 11705 89
= 11595 11544
imp 11707 89
all 11708
imp 11709 89
+ 11544 1
= 11711 5
imp 11712 89
all 11713
imp 11714 89
imp 11715 11599
imp 11710 11716
+ 11561 1969
+ 11718 1
= 11719 17
imp 11720 89
all 11721
imp 11722 89
= 11719 5
imp 11724 89
all 11725
imp 11726 89
imp 108 11727
imp 11723 11728
all 11729
spec 125 10986 1354
spec 11730 234 11731
spec 11717 235 11732
* 226 168
+ 11734 1
= 11735 521
imp 11736 89
all 11737
imp 11738 89
= 11581 11734
imp 11740 89
all 11741
imp 11742 89
* 444 246
= 11595 11744
imp 11745 89
all 11746
imp 11747 89
+ 11744 1
= 11749 5
imp 11750 89
all 11751
imp 11752 89
imp 11753 11599
imp 11748 11754
spec 11730 10982 11731
spec 11755 234 11756
= 10986 10982
= 11580 1
imp 11759 11599
spec 110 10986 1354
spec 11760 10982 11761
= 1 11734
mulS 223 5
law 11764
refl 10982
law 11766
subst 11763 10982 10986 11765 11767
mp 11758 11762 11768
mp 11743 11757 11769
= 11749 3415
imp 11771 89
all 11772
imp 11773 89
imp 1934 11774
imp 10619 11775
= 2744 1969
imp 11777 89
all 11778
imp 11779 89
* 1969 17
+ 11781 1
= 11782 3610
imp 11783 89
all 11784
imp 11785 89
imp 108 11786
imp 11780 11787
all 11788
= 2757 112
imp 11790 89
all 11791
imp 11792 89
* 2008 17
+ 11794 1
= 11795 148
imp 11796 89
all 11797
imp 11798 89
imp 108 11799
imp 11793 11800
all 11801
all 11802
spec 157 223 1354
spec 11803 223 11804
spec 11789 6 11805
spec 11776 1 11806
mp 10615 11807 10653
mp 186 11808 1354
mp 11739 11770 11809
mp 11706 11733 11810
= 235 235
spec 11700 17 1354
mp 11812 11813 11467
intro 11814
mp 11702 11811 11815
mp 11585 11697 11816
mp 11540 11579 11817
= 235 232
= 11353 1
imp 11820 11554
spec 110 235 1354
spec 11821 232 11822
= 1 11335
refl 232
law 11825
subst 11824 232 225 1354 11826
subst 11820 225 232 11827 1354
mp 11819 11823 11828
mp 11536 11818 11829
mp 11530 11531 11830
intro 11831
imp 204 89
spec 221 1 1354
spec 220 5 11834
mp 11833 11835 1354
mp 186 11832 11836
intro 11837
dne 11838
intro 11839
intro 11840
intro 11841
gen 11842
gen 11843
gen 11844
gen 11845
gen 11846
gen 11847
mp 245 11524 11848
intro 11849
imp 1134 89
spec 209 5 7027
imp 640 632
spec 206 5 1354
spec 11853 1 11854
mp 200 11855 1354
mp 204 11852 11856
spec 9529 1 9530
subst 1134 1 5 1354 1363
mp 104 11858 11859
mp 108 1354 11860
intro 11861
mp 11851 11857 11862
intro 11863
gen 11864
gen 11865
mp 222 11850 11866
intro 11867
spec 1943 1 1944
spec 6790 5 11869
spec 2674 1 2675
mp 108 11871 1354
mp 187 11872 1354
mp 186 11870 11873
mp 204 11874 1354
mp 1921 1922 11875
intro 11876
dne 11877
intro 11878
intro 11879
gen 11880
gen 11881
mp 215 11868 11882
intro 11883
mp 192 9259 1354
= 224 112
imp 11886 89
all 11887
imp 11888 89
spec 11887 1 1354
+ 223 5
= 11891 1
= 1 133
refl 135
law 11894
subst 11893 135 17 1354 11895
subst 4997 17 135 11896 5004
= 11891 128
+ 51 1411
+ 112 193
+ 127 6
= 1 11901
= 11901 1
+ 112 415
+ 127 1502
= 11905 1
+ 51 113
+ 51 3402
= 11908 415
spec 5565 1 5566
refl 11907
law 11911
subst 11909 113 1411 11910 11912
+ 127 415
+ 51 128
= 11914 11915
spec 5577 51 5578
spec 11916 1 11917
subst 11906 11907 11899 11913 11918
= 11901 128
refl 11900
law 11921
subst 11920 193 415 7772 11922
subst 11903 11904 11899 11919 11923
subst 11902 11900 11899 11924 11922
+ 5964 1
+ 5314 5
= 11927 1
+ 5314 1
= 11929 11915
spec 1513 112 1514
spec 11930 1 11931
subst 11928 11907 11899 11913 11932
= 11891 13
refl 386
law 11935
subst 11934 246 5964 6187 11936
subst 11892 11926 11899 11933 11937
subst 11892 11899 11900 11925 11938
subst 11898 193 5 8512 11939
subst 11892 135 17 11897 11940
mp 6785 11890 11941
intro 11942
mp 11889 1354 11943
intro 11944
gen 11945
mp 196 11885 11946
intro 11947
dne 11948
mp 6788 1354 11949
intro 11950
= 112 113
= 1 1418
refl 1416
law 11954
subst 11953 1416 17 1422 11955
subst 11952 0 1 9266 11956
subst 11065 25 5 1354 11957
mp 37 1354 11958
intro 11959
dne 11960
mp 6788 1354 11961
intro 11962
mp 192 11951 11963
intro 11964
dne 11965
mp 6788 1354 11966
intro 11967
gen 11968
mp 107 1354 11969
intro 11970
dne 11971
intro 11972
intro 11973
gen 11974
gen 11975
mp 211 11884 11976
intro 11977
imp 186 89
= 8 168
imp 11980 89
all 11981
imp 11982 89
imp 11979 11983
all 11984
imp 206 11985
all 11986
imp 97 89
imp 11988 9294
all 11989
ind 206
mp 97 1354 6796
intro 11992
dne 11993
intro 11994
gen 11995
mp 11990 11991 11996
= 25 246
imp 11998 89
all 11999
imp 12000 89
spec 175 1 1354
spec 174 17 12002
imp 9356 677
spec 12004 1 1354
= 224 6
imp 12006 89
all 12007
imp 12008 89
imp 853 12009
spec 175 17 1354
spec 12010 1 12011
mp 121 12012 1354
subst 1384 193 5 8512 12013
mp 6788 1354 12014
intro 12015
mp 640 12005 12016
mp 632 12003 12017
subst 9352 193 5 8512 12018
mp 12001 1354 12019
intro 12020
gen 12021
mp 196 11885 12022
intro 12023
dne 12024
mp 11983 1354 12025
intro 12026
spec 97 6 1354
subst 9277 0 1 9266 12028
mp 11983 1354 12029
intro 12030
mp 192 12027 12031
intro 12032
dne 12033
intro 12034
gen 12035
intro 12036
gen 12037
mp 11987 11997 12038
mp 207 11978 12039
intro 12040
= 193 0
imp 12042 89
= 6 193
imp 12044 89
all 12045
imp 12046 89
imp 12043 12047
imp 198 12048
all 12049
= 0 0
imp 12051 89
= 0 193
imp 12053 89
all 12054
imp 12055 89
imp 12052 12056
ind 198
refl 0
law 12059
mp 12051 1354 12060
intro 12061
dne 12062
intro 12063
mp 12057 12058 12064
= 193 193
spec 12045 1 1354
refl 193
law 12068
mp 12066 12067 12069
intro 12070
intro 12071
intro 12072
gen 12073
mp 12050 12065 12074
mp 199 12041 12075
intro 12076
mp 186 11870 1354
spec 110 1 1354
spec 109 5 12079
subst 2709 5 1 1354 2711
mp 1134 12080 12081
mp 204 12078 12082
mp 1921 1922 12083
intro 12084
intro 12085
gen 12086
gen 12087
mp 190 12077 12088
intro 12089
nz 1
law 12091
+ 5 193
= 12093 1624
+ 1 6
= 12095 1880
= 6 0
imp 12096 12097
+ 1 168
= 12099 13
= 168 5
imp 12100 12101
all 12102
spec 46 193 1354
spec 12103 0 12104
spec 12098 5 12105
+ 17 6
= 12107 1
= 1 1416
refl 1624
law 12110
subst 12109 1624 5 1628 12111
subst 7734 5 1624 12112 1354
+ 17 1502
= 12114 1
+ 17 415
= 12116 1508
spec 5418 51 5419
spec 12117 1 12118
subst 12115 1511 7731 7741 12119
= 12107 25
refl 12093
law 12122
subst 12121 193 415 7772 12123
subst 12108 6644 7731 12120 12124
subst 12108 7731 7 7749 12125
subst 12108 7 1624 12113 12126
mp 12094 12106 12127
mp 12042 12092 12128
mp 89 1354 12129
intro 12130
gen 12131
mp 179 1354 12132
intro 12133
dne 12134
intro 12135
gen 12136
mp 182 12090 12137
intro 12138
spec 9630 1 1354
+ 246 5
= 12141 193
= 1 135
refl 25
law 12144
subst 12143 25 5 1354 12145
subst 2709 5 25 12146 2711
= 12141 1
+ 51 42
s 25
s 135
= 1 12151
= 12151 1
+ 42 51
+ 5 112
+ 12155 51
= 12156 1
+ 1 1408
spec 6645 17 6647
+ 1 1365
+ 5 1371
= 12161 8
refl 12160
law 12163
subst 12162 1365 1408 1414 12164
+ 12155 1
= 12166 5416
spec 22 17 5127
spec 12167 51 12168
subst 12157 12160 12158 12165 12169
subst 12157 12158 12149 12159 12170
s 42
= 1 12156
+ 42 0
s 12174
+ 12155 0
s 12176
= 12177 193
add0 42
law 12179
refl 12175
law 12181
subst 12178 12174 42 12180 12182
addS 42 0
law 12184
subst 12157 12175 12172 12183 12185
refl 12154
law 12187
subst 12173 12154 12172 12186 12188
= 12151 193
spec 1412 1 1413
refl 12150
law 12192
subst 12190 25 42 12191 12193
subst 12153 12172 12154 12189 12194
subst 12153 12154 12149 12171 12195
subst 12152 12150 12149 12196 12193
+ 5964 5
= 12198 1
+ 51 135
= 12200 415
refl 1508
law 12202
subst 12201 25 42 12191 12203
= 11926 11907
spec 1513 17 1514
spec 12205 1 12206
subst 12199 1508 12149 12204 12207
= 12141 13
refl 169
law 12210
subst 12209 168 1408 1432 12211
subst 12148 1507 12149 12208 12212
subst 12148 12149 12150 12197 12213
subst 12142 25 5 12147 12214
mp 170 12140 12215
intro 12216
mp 9632 1354 12217
intro 12218
gen 12219
mp 107 1354 12220
intro 12221
dne 12222
intro 12223
gen 12224
gen 12225
mp 176 12139 12226
intro 12227
spec 130 1 1354
+ 113 5
= 12230 18
= 5888 113
= 3402 112
imp 12232 12233
= 3263 8
= 3262 5
imp 12235 12236
all 12237
spec 40 113 1354
spec 12238 17 12239
spec 12234 5 12240
+ 3402 17
= 12242 1
+ 1 12155
+ 133 5
= 1 12245
= 12245 1
+ 17 127
+ 12248 5
= 12249 1
+ 5 1411
spec 32 112 5434
+ 17 3402
= 12253 25
refl 5416
law 12255
subst 12254 113 1411 11910 12256
+ 12248 1
+ 17 128
= 12258 12259
spec 5084 112 5085
spec 12260 1 12261
subst 12250 5416 12251 12257 12262
subst 12250 12251 12244 12252 12263
= 12245 13
spec 5565 5 5566
refl 159
law 12267
subst 12265 135 12155 12266 12268
subst 12247 12166 12244 12264 12269
subst 12246 159 12244 12270 12268
+ 1411 5
+ 5 127
+ 12273 17
= 12274 1
+ 1 135
+ 5 133
= 12277 8
refl 12276
law 12279
subst 12278 135 12155 12266 12280
+ 12273 1
= 12282 5586
spec 22 112 5127
spec 12283 5 12284
subst 12275 12276 12244 12281 12285
= 12242 42
refl 12230
law 12288
subst 12287 113 1411 11910 12289
subst 12243 12272 12244 12286 12290
subst 12243 12244 159 12271 12291
subst 12243 159 18 1354 12292
mp 12231 12241 12293
mp 114 12229 12294
intro 12295
mp 132 1354 12296
intro 12297
gen 12298
mp 162 1354 12299
intro 12300
dne 12301
intro 12302
gen 12303
gen 12304
gen 12305
mp 167 12228 12306
intro 12307
* 225 112
+ 12309 1
= 12310 146
imp 12311 89
all 12312
imp 12313 89
* 362 127
+ 12315 1
= 12316 12309
imp 12317 89
all 12318
imp 12319 89
+ 1819 5672
+ 12309 12321
= 12322 146
spec 12318 12321 1354
+ 2122 64
+ 12315 12325
= 12326 548
= 1 4966
refl 769
law 12329
subst 12328 769 127 1354 12330
subst 4484 127 769 12331 4486
* 4966 5
+ 2122 12333
+ 12315 12334
* 4966 1
= 12335 12336
= 1 3402
refl 113
law 12339
subst 12338 113 17 1354 12340
subst 4997 17 113 12341 5004
= 12335 1
+ 1819 989
+ 5010 12344
+ 64 12345
* 769 113
* 4966 3402
= 1 12348
= 12348 1
+ 5 225
* 12351 1411
+ 17 362
* 12353 12273
= 12354 1
+ 64 1819
+ 5010 989
+ 12356 12357
+ 5822 2122
+ 363 1977
+ 12359 12360
= 12361 1
+ 1819 12357
+ 64 12363
+ 2122 12360
+ 5822 12365
= 12366 5839
+ 2122 5054
+ 363 7181
= 12368 12369
spec 8182 5010 8183
spec 12370 989 12371
refl 12364
law 12373
subst 12367 12363 12345 12372 12374
+ 12359 1
+ 5822 7181
= 12376 12377
spec 5955 1819 5956
spec 12378 12357 12379
subst 12362 12364 12346 12375 12380
* 5 1411
* 225 1411
+ 12382 12383
* 17 12273
* 362 12273
+ 12385 12386
= 12387 1
+ 12356 12383
+ 12359 12386
= 12390 12376
= 12386 1
+ 5330 12309
+ 5645 12315
= 12394 1
+ 5010 12309
+ 363 12315
= 12397 5054
spec 5652 112 5653
refl 12396
law 12400
subst 12398 12309 989 12399 12401
+ 1 12315
= 12394 12403
refl 12393
law 12405
subst 12404 5330 5010 5654 12406
subst 12395 12396 12357 12402 12407
* 362 8
+ 5645 5651
= 12409 12410
* 449 8
* 449 5
+ 12413 8326
= 12412 12414
all 12415
spec 74 225 1354
spec 12416 1 12417
spec 12411 112 12418
subst 12392 12393 12357 12408 12419
refl 12389
law 12421
subst 12391 12383 12357 12420 12422
+ 1 12386
= 12387 12424
= 12385 1
+ 59 1819
+ 69 2122
= 12428 8019
refl 12427
law 12430
subst 12429 59 64 7237 12431
spec 1544 1 1545
spec 72 112 12433
subst 12426 12427 12356 12432 12434
refl 12384
law 12436
subst 12425 12382 12356 12435 12437
subst 12388 12389 12358 12423 12438
* 12353 1
+ 70 5651
= 12440 12441
* 135 1
+ 606 59
= 12443 12444
all 12445
spec 80 5 1354
spec 12446 225 12447
spec 12442 1411 12448
subst 12355 12384 12358 12439 12449
subst 12355 12358 12346 12381 12450
* 12351 113
* 12353 3402
= 12453 12440
refl 12452
law 12455
subst 12454 113 1411 11910 12456
* 1 3402
= 12348 12458
spec 5276 5 5277
refl 12347
law 12461
subst 12459 769 12351 12460 12462
subst 12350 12452 12352 12457 12463
subst 12350 12352 12346 12451 12464
subst 12349 12347 12346 12465 12462
+ 5010 1819
+ 64 12467
+ 989 12468
+ 363 2122
+ 5822 12470
+ 1977 12471
= 12472 1
+ 989 12467
+ 64 12474
+ 1977 12470
+ 5822 12476
= 12477 5839
= 12476 1
+ 989 1819
+ 5010 12480
+ 1977 2122
+ 363 12482
= 12483 5054
+ 1977 1
+ 1 1977
= 12485 12486
spec 15 989 1354
spec 12487 1819 12488
refl 12481
law 12490
subst 12484 12480 12344 12489 12491
+ 1977 5054
+ 363 12485
= 12493 12494
+ 2032 8
+ 2032 1
+ 5 12497
= 12496 12498
all 12499
spec 34 989 1354
spec 12500 5010 12501
spec 12495 1819 12502
subst 12479 12481 12345 12492 12503
refl 12475
law 12505
subst 12478 12474 12345 12504 12506
+ 1977 5839
+ 5822 12485
= 12508 12509
spec 12500 64 12501
spec 12510 12467 12511
subst 12473 12475 12346 12507 12512
* 769 1
+ 1819 12514
+ 989 12515
+ 1977 12334
= 12517 12485
= 12334 1
+ 64 5010
+ 1819 12520
+ 5822 363
+ 2122 12522
= 12523 1
+ 1819 5010
+ 64 12525
+ 2122 363
+ 5822 12527
= 12528 5839
spec 8020 5010 8021
refl 12526
law 12531
subst 12529 12525 12467 12530 12532
+ 2122 5839
= 12534 12377
spec 8182 64 8183
spec 12535 5010 12536
subst 12524 12526 12468 12533 12537
= 12334 7181
= 12333 1
* 12351 1
* 12353 5
= 12542 1
+ 59 5330
+ 69 5645
= 12545 1
+ 64 5330
+ 5822 5645
= 12548 5839
refl 12547
law 12550
subst 12549 5330 5010 5654 12551
= 12545 5658
refl 12544
law 12554
subst 12553 59 64 7237 12555
subst 12546 12547 12520 12552 12556
spec 12442 1 12448
subst 12543 12544 12520 12557 12558
= 12333 64
refl 12514
law 12561
subst 12560 769 12351 12460 12562
subst 12540 12541 12520 12559 12563
refl 12515
law 12565
subst 12539 12514 12520 12564 12566
subst 12519 12521 12468 12538 12567
refl 12516
law 12569
subst 12518 12515 12468 12568 12570
+ 1 12334
= 12335 12572
+ 12309 12515
refl 12574
law 12575
subst 12573 12309 989 12399 12576
subst 12343 12516 12469 12571 12577
subst 12343 12469 12346 12513 12578
subst 12343 12346 12347 12466 12579
subst 12337 113 17 12342 12580
subst 12327 769 127 12332 12581
mp 12323 12324 12582
intro 12583
mp 12320 1354 12584
intro 12585
gen 12586
mp 116 1354 12587
intro 12588
dne 12589
mp 12314 1354 12590
intro 12591
gen 12592
mp 131 1354 12593
intro 12594
dne 12595
intro 12596
intro 12597
gen 12598
gen 12599
gen 12600
gen 12601
mp 158 12308 12602
intro 12603
+ 225 112
+ 12605 1
= 12606 133
imp 12607 89
all 12608
imp 12609 89
+ 362 127
+ 12611 1
= 12612 12605
imp 12613 89
all 12614
imp 12615 89
+ 12605 8
= 12617 133
spec 12614 8 1354
+ 12611 18
= 12620 1411
+ 4966 1
= 12620 12622
= 12620 1
+ 112 225
+ 5 12625
+ 1 12626
+ 769 113
+ 4966 3402
= 1 12629
= 12629 1
+ 12351 1411
+ 12353 12273
= 12633 1
+ 1 12625
+ 5 12635
spec 32 12625 5434
+ 225 1411
+ 5 12638
+ 362 12273
+ 17 12640
= 12641 25
= 12640 1
+ 1 12605
+ 5 12611
= 12645 8
spec 5276 112 5277
refl 12644
law 12648
subst 12646 12605 12625 12647 12649
+ 362 8
+ 5 3324
= 12651 12652
+ 449 8
+ 5 3339
= 12654 12655
all 12656
spec 34 225 1354
spec 12657 1 12658
spec 12653 112 12659
subst 12643 12644 12635 12650 12660
refl 12639
law 12662
subst 12642 12638 12635 12661 12663
+ 12353 1
+ 17 3324
= 12665 12666
spec 5084 225 5085
spec 12667 1411 12668
subst 12634 12639 12636 12664 12669
subst 12634 12636 12627 12637 12670
+ 12351 113
+ 12353 3402
= 12673 12665
refl 12672
law 12675
subst 12674 113 1411 11910 12676
+ 1 3402
= 12629 12678
refl 12628
law 12680
subst 12679 769 12351 12460 12681
subst 12631 12672 12632 12677 12682
subst 12631 12632 12627 12671 12683
subst 12630 12628 12627 12684 12681
+ 12625 13
+ 127 362
+ 12687 5137
= 12688 1
+ 1 12351
+ 112 12690
+ 5 12353
+ 127 12692
= 12693 1
+ 112 12351
+ 1 12695
+ 127 12353
+ 5 12697
= 12698 8
+ 127 25
= 12700 12259
spec 5577 5 5578
spec 12701 225 12702
refl 12696
law 12704
subst 12699 12695 12626 12703 12705
spec 5587 12351 5588
subst 12694 12696 12627 12706 12707
+ 225 13
+ 112 12709
+ 362 5137
+ 127 12711
= 12712 128
= 12711 1
+ 1 769
+ 5 4966
= 12716 8
refl 12715
law 12718
subst 12717 769 12351 12460 12719
spec 12653 5 12659
subst 12714 12715 12690 12720 12721
refl 12710
law 12723
subst 12713 12709 12690 12722 12724
+ 12687 1
+ 127 3324
= 12726 12727
+ 769 1
= 12729 5574
all 12730
spec 23 112 1354
spec 12731 225 12732
spec 12728 13 12733
subst 12689 12710 12691 12725 12734
subst 12689 12691 12627 12708 12735
+ 12625 8
+ 12687 18
= 12738 12726
refl 12737
law 12740
subst 12739 8 13 5376 12741
+ 1 18
= 12620 12743
refl 12617
law 12745
subst 12744 12605 12625 12647 12746
subst 12624 12737 12686 12742 12747
subst 12624 12686 12627 12736 12748
subst 12624 12627 12628 12685 12749
subst 12623 113 17 12342 12750
subst 12621 769 127 12332 12751
mp 12618 12619 12752
intro 12753
mp 12616 1354 12754
intro 12755
gen 12756
mp 116 1354 12757
intro 12758
dne 12759
mp 12610 1354 12760
intro 12761
gen 12762
mp 131 1354 12763
intro 12764
dne 12765
intro 12766
intro 12767
gen 12768
gen 12769
gen 12770
gen 12771
mp 145 12604 12772
intro 12773
= 5585 17
spec 9552 8 1354
+ 225 18
= 12777 1
= 12777 13
= 1 3262
subst 12780 3402 112 1354 3409
refl 112
law 12782
subst 6983 112 3402 12781 12783
+ 1 12273
+ 3262 5
= 1 12786
= 12786 1
+ 3600 5
= 12789 1
+ 5 5131
spec 32 127 5434
+ 17 769
= 12793 25
spec 5341 1 5342
refl 5586
law 12796
subst 12794 128 5131 12795 12797
+ 3600 1
+ 17 3312
= 12799 12800
spec 5084 127 5085
spec 12801 1 12802
subst 12790 5586 12791 12798 12803
subst 12790 12791 12785 12792 12804
= 12786 13
spec 5341 5 5342
refl 5888
law 12808
subst 12806 3402 12273 12807 12809
subst 12788 12282 12785 12805 12810
subst 12787 5888 12785 12811 12809
+ 127 13
+ 225 5137
= 12814 1
+ 5 3262
= 12816 8
refl 12678
law 12818
subst 12817 3402 12273 12807 12819
all 12653
spec 34 127 1354
spec 12821 1 12822
spec 5576 5 12823
subst 12815 12678 12785 12820 12824
= 12777 3312
refl 5585
law 12827
subst 12826 8 13 5376 12828
subst 12778 12813 12785 12825 12829
subst 12778 12785 5888 12812 12830
subst 12779 3402 112 12784 12831
subst 12778 113 17 12342 12832
mp 12775 12776 12833
intro 12834
mp 9554 1354 12835
intro 12836
gen 12837
mp 116 1354 12838
intro 12839
dne 12840
mp 4630 1354 12841
intro 12842
gen 12843
mp 116 1354 12844
intro 12845
dne 12846
intro 12847
intro 12848
gen 12849
gen 12850
gen 12851
mp 126 12774 12852
intro 12853
= 1624 1
spec 106 0 1354
= 1416 1
subst 12857 5 1 1354 1628
mp 12855 12856 12858
intro 12859
intro 12860
gen 12861
gen 12862
mp 111 12854 12863
intro 12864
= 1898 193
spec 100 51 1354
= 1 6
subst 12868 193 415 7772 12069
subst 7758 415 193 12869 7756
mp 12866 12867 12870
intro 12871
gen 12872
mp 103 12865 12873
intro 12874
spec 95 1 1354
spec 3 1 1354
mp 3 12876 12877
intro 12878
gen 12879
mp 98 12875 12880
intro 12881
= 1880 1
spec 90 0 1354
mp 12883 12884 7762
intro 12885
gen 12886
mp 93 12882 12887
intro 12888
* 69 193
* 5 193
* 17 12891
= 12890 12892
imp 84 12893
all 12894
* 59 0
* 1 0
* 5 12897
= 12896 12898
ind 84
* 69 0
= 12901 1
* 5 0
* 17 0
= 12904 70
= 1 12903
mul0 1
law 12907
refl 12897
law 12909
subst 12906 12897 0 12908 12910
refl 12903
law 12912
subst 12905 0 12897 12911 12913
= 1 12904
mul0 5
law 12916
subst 12915 12903 0 12917 12913
subst 9260 12903 12898 12914 12918
mul0 59
law 12920
subst 12902 0 12898 12919 12921
mp 12899 12900 12922
* 662 6
= 12924 1
+ 82 69
* 662 5
+ 12927 662
= 12928 1
+ 83 69
+ 8434 662
= 12931 1
+ 59 5
* 17 12933
+ 69 17
* 112 12935
= 12936 606
* 17 6
= 1 12938
mulS 5 1
law 12940
refl 12891
law 12942
subst 12939 12891 12933 12941 12943
refl 12934
law 12945
subst 12937 12933 12891 12944 12946
= 1 12936
+ 69 1
* 112 12949
+ 8434 606
= 12950 12951
spec 6023 59 6024
spec 12952 5 12953
subst 12948 12934 12930 12954 12946
subst 12932 12934 12892 12947 12955
= 12928 7536
refl 12926
law 12958
subst 12957 82 83 1354 12959
subst 12929 12930 12892 12956 12960
mulS 69 1
law 12962
subst 12925 12926 12892 12961 12963
intro 12964
gen 12965
mp 12895 12923 12966
gen 12967
gen 12968
mp 87 12889 12969
intro 12970
+ 112 17
* 12972 5
= 12973 1
* 1 18
* 5 12972
= 12976 1
+ 7149 64
+ 1819 5822
= 12979 1
+ 70 64
+ 148 5822
+ 148 1
= 12982 12983
spec 66 1 1354
spec 65 5 12985
refl 12981
law 12987
subst 12984 64 59 12986 12988
+ 1 5822
= 12979 12990
spec 65 17 12985
refl 12978
law 12993
subst 12991 7149 70 12992 12994
subst 12980 12981 77 12989 12995
* 5 113
+ 1819 59
= 12997 12998
spec 73 17 5221
spec 12999 5 13000
subst 12977 12978 77 12996 13001
* 12972 1
* 1 12972
= 13003 13004
spec 66 18 1354
spec 13005 1 13006
subst 12974 12975 77 13002 13007
gen 13008
gen 13009
gen 13010
mp 81 12971 13011
intro 13012
* 17 12093
* 17 193
+ 69 13015
= 13014 13016
imp 72 13017
all 13018
* 5 1880
+ 59 12903
= 13020 13021
ind 72
* 17 1624
= 13024 1
= 69 1
+ 59 0
+ 69 0
= 13028 12949
refl 13027
law 13030
subst 13029 0 12903 12918 13031
= 1 13028
add0 59
law 13034
subst 13033 13027 59 13035 13031
subst 13026 13027 13021 13032 13036
= 13024 70
refl 13020
law 13039
subst 13038 1880 1 7762 13040
subst 13025 59 13021 13037 13041
mp 13022 13023 13042
* 112 12107
= 13044 1
* 17 9
s 18
* 112 13047
= 13048 1
+ 68 17
* 112 18
+ 13051 112
= 13052 1
+ 71 17
+ 662 148
+ 13055 112
= 13056 1
+ 70 17
+ 69 13058
+ 148 112
+ 662 13060
+ 662 1
= 13061 13062
* 112 6
= 1 13064
mulS 17 1
law 13066
refl 13015
law 13068
subst 13065 13015 13058 13067 13069
refl 13059
law 13071
subst 13063 13058 13015 13070 13072
+ 13055 1
+ 662 12983
= 13074 13075
+ 5795 5
+ 13077 1
+ 5795 8
= 13078 13079
all 13080
spec 23 69 1354
spec 13081 70 13082
spec 13076 17 13083
subst 13057 13059 13016 13073 13084
= 13052 1411
refl 13050
law 13087
subst 13086 68 71 1354 13088
subst 13053 13054 13016 13085 13089
mulS 17 8
law 13091
subst 13049 13050 13016 13090 13092
= 13044 606
addS 5 1
law 13095
refl 13014
law 13097
subst 13094 12093 9 13096 13098
subst 13045 13046 13016 13093 13099
intro 13100
gen 13101
mp 13019 13043 13102
gen 13103
gen 13104
mp 75 13013 13105
intro 13106
= 12891 10729
imp 65 13108
all 13109
= 12897 48
ind 65
= 12903 1
* 0 5
= 1 13114
spec 49 1 1354
refl 48
law 13117
subst 13115 48 0 13116 13118
subst 13113 0 48 13119 12908
mp 13111 13112 13120
= 12938 1
= 12935 1
+ 64 5
* 6 17
= 1 13125
spec 62 1 1354
spec 61 5 13127
refl 10729
law 13129
subst 13126 10729 13124 13128 13130
= 12935 42
refl 12933
law 13133
subst 13132 59 64 1354 13134
subst 13123 13124 10729 13131 13135
subst 13122 12933 10729 13136 12941
intro 13137
gen 13138
mp 13110 13121 13139
gen 13140
mp 67 13107 13141
intro 13142
* 6 193
+ 12891 193
= 13144 13145
imp 61 13146
all 13147
+ 12897 0
= 10870 13149
ind 61
= 10874 1
+ 12903 0
= 1 13153
add0 12897
law 13155
refl 13149
law 13157
subst 13154 13149 12897 13156 13158
subst 9260 12897 13149 13159 12911
subst 13152 0 13149 13160 10878
mp 13150 13151 13161
* 168 6
= 13163 1
+ 7984 168
= 13165 1
+ 60 6
+ 69 5
+ 13168 168
= 13169 1
+ 60 5
s 13171
+ 13168 17
s 13173
= 13174 1
+ 12933 1
s 13176
+ 12935 5
s 13178
= 13179 1
+ 12933 193
+ 12935 6
= 13182 12095
refl 13181
law 13184
subst 13183 12933 12891 12944 13185
= 1 13182
addS 12933 1
law 13188
subst 13187 13181 13177 13189 13185
subst 13180 13181 13145 13186 13190
= 13174 193
+ 13168 1
+ 12949 5
= 13193 13194
+ 752 1
+ 13062 5
= 13196 13197
all 13198
spec 29 59 1354
spec 13199 1 13200
spec 13195 5 13201
refl 13172
law 13203
subst 13192 13171 13176 13202 13204
subst 13175 13177 13145 13191 13205
addS 60 5
law 13207
subst 13170 13172 13145 13206 13208
= 13165 12099
subst 13210 58 60 1354 10998
subst 13166 13167 13145 13209 13211
mulS 6 1
law 13213
subst 13164 10996 13145 13212 13214
intro 13215
gen 13216
mp 13148 13162 13217
gen 13218
mp 63 13143 13219
intro 13220
* 51 193
= 13222 193
imp 56 13223
all 13224
* 51 0
= 13226 0
ind 56
mul0 51
law 13229
mp 13227 13228 13230
* 51 6
= 13232 1
+ 55 51
+ 343 51
= 13235 1
+ 55 0
s 13237
+ 343 0
s 13239
= 13240 1
s 55
= 344 193
refl 13242
law 13244
subst 13243 55 1 1354 13245
= 13240 193
add0 55
law 13248
refl 13238
law 13250
subst 13247 13237 55 13249 13251
subst 13241 13242 193 13246 13252
addS 55 0
law 13254
subst 13236 13238 193 13253 13255
mulS 51 1
law 13257
subst 13233 13234 193 13256 13258
intro 13259
gen 13260
mp 13225 13231 13261
mp 57 13221 13262
intro 13263
= 1528 1
+ 12897 1
+ 12903 5
= 13267 1
= 13267 13
refl 13266
law 13270
subst 13269 12897 0 12908 13271
subst 13268 2 1 12877 13272
mulS 1 0
law 13274
subst 13265 13266 1 13273 13275
gen 13276
mp 54 13264 13277
intro 13278
* 0 193
= 13280 0
imp 49 13281
all 13282
* 0 0
= 13284 0
ind 49
mul0 0
law 13287
mp 13285 13286 13288
* 0 6
= 13290 1
+ 48 0
+ 13114 0
= 13293 1
add0 48
law 13295
subst 13294 48 0 1354 13296
mulS 0 1
law 13298
subst 13291 13292 0 13297 13299
intro 13300
gen 13301
mp 13283 13289 13302
mp 50 13279 13303
intro 13304
= 113 25
imp 13306 10132
= 128 8
= 127 5
imp 13308 13309
all 13310
spec 40 17 1354
spec 13311 5 13312
spec 13307 1 13313
= 135 1
= 12155 1
spec 14 5 7755
subst 13316 13 8 13317 1354
subst 13315 42 8 13318 12191
mp 36 13314 13319
intro 13320
gen 13321
gen 13322
gen 13323
mp 47 13305 13324
intro 13325
+ 17 193
= 13327 12093
imp 13328 37
imp 38 13329
all 13330
= 1624 1880
imp 13332 104
ind 38
subst 12857 1880 1 7762 1354
subst 2671 1624 1 13335 12112
intro 13336
mp 13333 13334 13337
= 12150 9
inj 25 8
law 13340
+ 112 6
= 13342 1
subst 13343 12093 9 13096 1354
= 1 13342
addS 17 1
law 13346
refl 13327
law 13348
subst 13345 13327 12150 13347 13349
subst 12153 13327 9 13344 13350
mp 13339 13341 13351
mp 36 1354 13352
intro 13353
intro 13354
gen 13355
mp 13331 13338 13356
gen 13357
gen 13358
mp 41 13326 13359
intro 13360
+ 112 18
= 13362 1
+ 12972 5
= 13364 1
+ 5137 1
+ 17 112
+ 13367 1
= 13368 5866
spec 5084 17 5085
spec 13369 1 13370
= 13364 13
spec 1412 5 1413
refl 19
law 13374
subst 13372 18 5137 13373 13375
subst 13365 13366 31 13371 13376
= 1 13364
+ 12972 1
= 13379 5865
spec 5890 5 5891
spec 13380 1 13381
subst 13378 19 20 13382 13375
subst 13363 19 31 13377 13383
gen 13384
gen 13385
gen 13386
mp 35 13361 13387
intro 13388
+ 17 13
+ 135 17
= 1 13391
spec 5890 1 5891
spec 5083 5 13393
refl 26
law 13395
subst 13392 26 13390 13394 13396
= 13362 113
refl 20
law 13399
subst 13398 8 13 5376 13400
subst 13363 13390 26 13397 13401
subst 13365 20 26 13402 13382
gen 13403
gen 13404
gen 13405
mp 30 13389 13406
intro 13407
+ 18 193
+ 17 12093
= 13409 13410
imp 21 13411
all 13412
+ 8 0
+ 5 1880
= 13414 13415
ind 21
+ 18 0
= 13418 1
= 18 25
= 1 1624
refl 1880
law 13422
subst 13421 1880 1 7762 13423
refl 8
law 13425
subst 13420 1 1880 13424 13426
add0 8
law 13428
subst 13419 8 13415 13427 13429
mp 13416 13417 13430
+ 12972 6
= 13432 1
s 19
s 13364
= 13435 1
s 20
s 13362
= 13438 1
+ 17 9
+ 112 13047
= 13441 113
= 1 12107
subst 13443 12093 9 13096 12123
refl 13440
law 13445
subst 13442 9 12093 13444 13446
= 1 13441
addS 17 8
law 13449
subst 13448 13440 13437 13450 13446
subst 13439 13440 13410 13447 13451
= 13435 193
refl 13434
law 13454
subst 13453 19 20 1354 13455
subst 13436 13437 13410 13452 13456
addS 18 1
law 13458
subst 13433 13434 13410 13457 13459
intro 13460
gen 13461
mp 13413 13431 13462
gen 13463
gen 13464
mp 24 13408 13465
intro 13466
= 12093 7726
imp 14 13468
all 13469
= 1880 2
ind 14
+ 0 5
= 1 13473
refl 2
law 13475
subst 13474 2 1 12877 13476
subst 12855 1 2 13477 7762
mp 13471 13472 13478
= 13047 1
s 13
= 1 7729
spec 11 1 1354
spec 10 5 13483
subst 13482 7726 13481 13484 7774
= 13047 193
refl 9
law 13487
subst 13486 8 13 1354 13488
subst 13480 13481 7726 13485 13489
subst 12108 9 7726 13490 13096
intro 13491
gen 13492
mp 13470 13479 13493
gen 13494
mp 16 13467 13495
intro 13496
+ 6 193
s 12093
= 13498 13499
imp 10 13500
all 13501
+ 193 0
= 13503 7759
ind 10
+ 6 0
= 13506 1
subst 12044 1 1880 13424 12069
add0 193
law 13509
subst 13507 193 7759 13508 13510
mp 13504 13505 13511
+ 168 6
= 13513 1
s 7
s 7732
= 13516 1
s 9
s 13047
= 13519 193
refl 13518
law 13521
subst 13520 9 12093 13444 13522
= 13516 193
refl 13515
law 13525
subst 13524 7 9 1354 13526
subst 13517 13518 13499 13523 13527
addS 6 1
law 13529
subst 13514 13515 13499 13528 13530
intro 13531
gen 13532
mp 13502 13512 13533
gen 13534
mp 12 13497 13535
intro 13536
+ 0 193
= 13538 193
imp 3 13539
all 13540
+ 0 0
= 13542 0
ind 3
add0 0
law 13545
mp 13543 13544 13546
+ 0 6
= 13548 1
s 2
s 13473
= 13551 193
refl 13550
law 13553
subst 13552 2 1 1354 13554
addS 0 1
law 13556
subst 13549 13550 193 13555 13557
intro 13558
gen 13559
mp 13541 13547 13560
mp 4 13537 13561"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = n2))))))) :=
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
