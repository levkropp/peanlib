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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n8
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n9
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 38
+ 102 2
v n6
s 104
* 105 4
s 106
= 103 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 38
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 120 8
imp 101 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
v n7
= 23 133
imp 134 8
all 135
imp 136 8
= 48 24
imp 138 8
all 139
imp 140 8
imp 141 59
all 142
imp 143 79
imp 143 8
imp 145 93
imp 146 8
imp 144 147
imp 148 8
imp 47 149
imp 137 150
all 151
all 152
s 31
+ 154 2
v n5
s 156
* 157 4
s 158
= 155 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 31
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 153 173
imp 174 8
imp 175 8
imp 21 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
= 48 12
imp 185 8
all 186
imp 187 8
imp 188 58
imp 57 189
all 190
imp 184 191
imp 132 192
all 193
all 194
= 4 1
imp 196 8
s 1
= 4 198
imp 197 199
imp 200 8
imp 58 8
= 2 198
imp 202 203
imp 201 204
imp 195 205
imp 205 195
imp 207 8
imp 206 208
imp 209 8
all 210
all 211"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 479 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
+ 1 1
= 5 976
imp 977 89
all 978
imp 979 89
s 51
* 981 1
= 982 5
imp 983 89
all 984
imp 985 89
imp 980 986
imp 986 980
imp 988 89
imp 987 989
imp 990 89
all 991
+ 69 1
= 993 127
imp 994 89
imp 534 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 359 1003
all 1004
all 1005
= 17 0
= 5 0
imp 1007 1008
= 7 142
imp 1010 89
all 1011
imp 1012 89
+ 463 1
= 1014 142
imp 1015 89
imp 1013 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 604 1021
imp 1022 89
imp 1009 1023
imp 1024 89
imp 997 1025
all 1026
all 1027
all 1028
all 1029
imp 1008 206
imp 355 1000
imp 1032 89
imp 1031 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
all 1039
= 1 127
imp 1007 1041
+ 368 5
= 1043 142
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 534 1048
imp 1049 89
imp 604 1050
imp 1051 89
imp 1042 1052
imp 1053 89
imp 997 1054
all 1055
all 1056
all 1057
all 1058
= 1 17
imp 1008 1060
+ 70 5
= 1062 127
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 494 1067
imp 1068 89
imp 355 1069
imp 1070 89
imp 1061 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
all 1076
all 1077
= 981 0
= 1 5
imp 1079 1080
= 246 981
imp 1082 89
all 1083
imp 1084 89
= 7 981
imp 1086 89
all 1087
imp 1088 89
+ 982 5
= 1090 17
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1085 1097
imp 1098 89
imp 1081 1099
imp 1100 89
imp 207 290
imp 1101 1102
all 1103
all 1104
imp 231 89
all 1106
imp 1107 89
imp 1108 206
all 1109
= 368 18
imp 1111 89
all 1112
imp 1113 89
= 368 5
imp 1115 89
all 1116
imp 1117 89
imp 1114 1118
imp 372 1119
all 1120
all 1121
all 1122
imp 1114 372
imp 1118 1124
all 1125
all 1126
all 1127
+ 17 163
+ 0 368
= 1129 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
= 70 5
imp 1138 89
all 1139
imp 1140 89
imp 1137 1141
all 1142
all 1143
* 142 5
+ 127 1145
* 142 1
+ 17 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 17 1145
+ 127 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1155 1164
all 1165
all 1166
all 1167
= 775 479
imp 1169 89
all 1170
imp 1171 89
* 142 127
+ 1173 17
= 1174 479
imp 1175 89
imp 1172 1176
imp 1177 89
= 7 479
imp 1179 89
all 1180
imp 1181 89
+ 1145 1
= 1183 479
imp 1184 89
imp 1182 1185
imp 1186 89
= 127 5
= 17 1
imp 1189 89
imp 1188 1190
imp 1191 89
imp 1187 1192
imp 1178 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
imp 1054 997
imp 1025 1201
imp 604 1202
all 1203
all 1204
all 1205
all 1206
imp 1054 994
imp 1025 1208
all 1209
all 1210
all 1211
all 1212
+ 142 368
= 1129 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1073 1221
all 1222
all 1223
all 1224
imp 207 123
imp 1141 1226
all 1227
all 1228
+ 17 142
* 479 5
+ 1230 1231
+ 17 127
* 479 1
+ 1233 1234
= 1232 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
+ 142 1231
+ 127 1234
= 1243 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1242 1251
all 1252
all 1253
all 1254
all 1255
imp 1251 1242
all 1257
all 1258
all 1259
all 1260
imp 1141 1137
all 1262
all 1263
+ 127 17
+ 1265 1147
= 1146 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 1118
imp 1118 1273
imp 1275 89
imp 1274 1276
imp 1277 89
all 1278
all 1279
all 1280
+ 1233 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 201 1286
imp 1155 1287
all 1288
all 1289
all 1290
+ 5 127
= 184 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 123
imp 1155 1297
all 1298
all 1299
all 1300
imp 534 119
imp 850 1302
imp 1155 1303
all 1304
all 1305
all 1306
+ 127 1231
+ 17 1234
= 1308 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
= 1243 1309
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1316 1323
imp 1251 1324
all 1325
all 1326
all 1327
all 1328
+ 17 368
= 1129 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
all 1337
all 1338
* 0 5
+ 127 1340
+ 17 48
= 1341 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 119
imp 119 1349
imp 1351 89
imp 1350 1352
imp 1353 89
all 1354
all 1355
= 142 0
= 5 127
imp 1357 1358
= 246 479
imp 1360 89
all 1361
imp 1362 89
+ 1234 17
= 1364 142
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 622 1369
imp 1370 89
imp 1363 1371
imp 1372 89
imp 1359 1373
imp 1374 89
imp 1357 1060
+ 1234 5
= 1377 127
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1182 1382
imp 1383 89
imp 1363 1384
imp 1385 89
imp 1376 1386
imp 1387 89
* 281 5
+ 479 1389
* 281 1
+ 142 1391
= 1390 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 119
imp 119 1399
imp 1401 89
imp 1400 1402
imp 1403 89
imp 1388 1404
imp 1375 1405
all 1406
all 1407
all 1408
all 1409
all 1410
imp 1007 1358
+ 368 17
= 1413 142
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 850 1418
imp 1419 89
imp 604 1420
imp 1421 89
imp 1412 1422
imp 1423 89
imp 1054 119
imp 1424 1425
all 1426
all 1427
all 1428
all 1429
= 1062 0
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 494 1435
imp 1436 89
imp 355 1437
imp 1438 89
imp 1031 1439
imp 1440 89
imp 1441 206
all 1442
all 1443
= 70 127
imp 1445 89
all 1446
imp 1447 89
imp 206 1448
imp 1448 206
imp 1450 89
imp 1449 1451
imp 1452 89
imp 1073 1453
all 1454
all 1455
all 1456
+ 142 69
+ 127 70
= 1458 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1008 1041
= 1062 142
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 494 1472
imp 1473 89
imp 355 1474
imp 1475 89
imp 1467 1476
imp 1477 89
imp 1478 1060
all 1479
imp 201 1480
imp 1466 1481
all 1482
all 1483
all 1484
imp 1101 206
all 1486
imp 980 1487
imp 1487 980
imp 1489 89
imp 1488 1490
imp 1491 89
all 1492
imp 980 89
imp 1101 290
all 1495
imp 1494 1496
imp 1496 1494
imp 1498 89
imp 1497 1499
imp 1500 89
all 1501
* 981 5
+ 1503 51
= 982 1504
imp 1505 89
all 1506
all 1507
imp 1507 89
imp 1509 89
all 1510
= 1504 976
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
+ 982 51
= 5 1518
imp 1519 89
all 1520
imp 1521 89
imp 1494 1522
imp 1522 1494
imp 1524 89
imp 1523 1525
imp 1526 89
all 1527
imp 1522 89
imp 1529 980
imp 980 1529
imp 1531 89
imp 1530 1532
imp 1533 89
all 1534
imp 201 89
imp 1536 219
all 1537
all 1538
+ 981 1
= 1540 5
imp 1541 89
all 1542
imp 1543 89
imp 290 89
imp 1545 1080
imp 398 1546
all 1547
imp 1548 89
imp 1544 1549
imp 1550 89
imp 1551 89
imp 1080 89
imp 1553 89
imp 1545 1554
imp 1555 89
imp 1556 89
imp 398 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1552 1562
imp 1544 1563
all 1564
= 48 5
imp 1566 89
all 1567
imp 1568 89
imp 1569 206
all 1570
imp 1008 89
imp 207 1572
imp 1141 1573
all 1574
all 1575
imp 494 89
imp 1544 1577
imp 1578 89
imp 1579 89
imp 398 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1552 1585
imp 1544 1586
all 1587
imp 1141 1118
imp 372 1589
all 1590
all 1591
all 1592
* 0 0
+ 1594 1
= 1595 0
imp 1596 89
all 1597
imp 1598 89
* 51 51
= 246 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
s 454
+ 1608 1
* 6 6
= 1609 1610
imp 1611 89
all 1612
imp 1613 89
all 1614
+ 454 1
= 1616 454
imp 1617 89
all 1618
imp 1619 89
imp 1614 89
imp 1620 1621
imp 1622 89
all 1623
= 1616 17
imp 1625 89
all 1626
imp 1627 89
= 184 1610
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1628 1633
imp 1634 89
= 1616 413
imp 1636 89
all 1637
imp 1638 89
= 941 1610
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1639 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1635 1649
all 1650
all 1651
imp 1635 89
all 1653
imp 1654 89
all 1655
= 5 51
imp 1657 89
imp 202 1552
imp 1658 1659
imp 1141 1660
all 1661
all 1662
= 1540 17
imp 1664 89
all 1665
imp 1666 89
imp 201 1552
imp 1667 1668
imp 1141 1669
all 1670
all 1671
= 672 127
imp 1673 89
all 1674
imp 1675 89
s 161
+ 1677 1
= 1678 163
imp 1679 89
all 1680
imp 1681 89
imp 123 1682
imp 355 1683
imp 1676 1684
all 1685
all 1686
all 1687
all 1688
= 7 454
imp 1690 89
all 1691
imp 1692 89
imp 1544 1693
all 1694
imp 1635 494
imp 1667 1696
all 1697
all 1698
all 1696
imp 1544 1700
all 1701
* 17 17
+ 1703 1
= 1704 127
imp 1705 89
all 1706
imp 1707 89
= 1616 127
imp 1709 89
all 1710
imp 1711 89
= 775 1610
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1712 1717
imp 1718 89
imp 1719 123
imp 1708 1720
all 1721
all 1722
all 1723
all 1720
imp 398 89
imp 1725 1726
imp 1544 1727
all 1728
imp 1729 89
imp 1544 1730
imp 1731 89
imp 1551 1732
imp 1732 1551
imp 1734 89
imp 1733 1735
imp 1736 89
all 1737
imp 289 89
imp 219 1739
imp 1544 1740
all 1741
imp 1545 1060
imp 289 1743
all 1744
imp 1745 89
imp 1667 1746
imp 1747 89
imp 1742 1748
imp 1632 1749
imp 1667 1750
all 1751
all 1752
= 1540 981
imp 1754 89
all 1755
imp 1756 89
= 59 981
imp 1758 89
all 1759
imp 1760 89
= 1 981
imp 1545 1762
imp 1761 1763
all 1764
imp 1765 89
imp 1757 1766
imp 1767 89
imp 1551 1726
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1545 1773
all 1774
imp 986 89
imp 1522 1776
all 1777
= 17 1518
imp 1779 89
all 1780
imp 1781 89
imp 1141 1782
imp 1522 1783
all 1784
all 1785
imp 1762 89
imp 1787 1522
imp 1551 1788
all 1789
s 981
+ 1791 1
= 1792 5
imp 1793 89
all 1794
imp 1795 89
s 1791
* 1797 1
= 1798 5
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 398 1529
imp 1804 89
imp 1805 89
imp 1551 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1803 1811
imp 1796 1812
all 1813
imp 490 216
imp 132 206
imp 1816 89
imp 1815 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
all 1822
all 1823
+ 127 1503
+ 17 982
= 1825 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 17 976
imp 1834 89
all 1835
imp 1836 89
imp 1837 980
imp 980 1837
imp 1839 89
imp 1838 1840
imp 1841 89
imp 1833 1842
imp 1842 1833
imp 1844 89
imp 1843 1845
imp 1846 89
all 1847
all 1848
= 1147 5
imp 1850 89
all 1851
imp 1852 89
imp 1251 1853
imp 1853 1251
imp 1855 89
imp 1854 1856
imp 1857 89
imp 120 1858
all 1859
all 1860
all 1861
all 1862
imp 1819 980
all 1864
imp 1865 1842
imp 1842 1865
imp 1867 89
imp 1866 1868
imp 1869 89
imp 219 1870
all 1871
all 1872
imp 1782 1522
imp 1522 1782
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1865 1878
imp 1878 1865
imp 1880 89
imp 1879 1881
imp 1882 89
imp 219 1883
all 1884
all 1885
imp 1522 1865
imp 1782 1887
all 1888
all 1889
imp 355 356
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 980
all 1900
imp 1787 1901
imp 1551 1902
all 1903
= 5 981
imp 1905 89
imp 1141 1906
imp 1522 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1748 1915
all 1916
all 1917
= 59 629
imp 1919 89
all 1920
imp 1921 89
imp 1922 291
all 1923
imp 1924 311
imp 1924 89
imp 1926 325
imp 1927 89
imp 1925 1928
imp 1929 89
imp 280 1930
imp 265 1931
all 1932
all 1933
= 775 248
imp 1935 89
all 1936
imp 1937 89
+ 253 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 261 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 206
all 1959
all 1960
= 184 629
imp 1962 89
all 1963
imp 1964 89
= 59 833
imp 1966 89
all 1967
imp 1968 89
imp 1969 291
all 1970
imp 1971 311
imp 1971 89
imp 1973 325
imp 1974 89
imp 1972 1975
imp 1976 89
imp 280 1977
imp 1965 1978
all 1979
all 1980
* 673 5
s 1982
= 775 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 261 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 608 290
imp 483 2009
all 2010
imp 2011 209
imp 2011 89
imp 2013 119
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 2008 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 934 2023
all 2024
all 2025
all 2026
= 672 1983
imp 2028 89
all 2029
imp 2030 89
+ 1988 142
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1981 2040
imp 2041 89
imp 2042 89
imp 261 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2008 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
s 629
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 673
* 2066 5
s 2067
= 775 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 261 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1080
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 398 290
imp 289 2106
all 2107
imp 608 2106
all 2109
imp 2108 2110
imp 372 2111
all 2112
all 2113
all 2114
imp 398 291
all 2116
imp 2108 2117
all 2118
all 2119
imp 398 398
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 289 398
imp 608 2131
all 2132
imp 2133 89
imp 398 2134
imp 2135 89
imp 2136 89
imp 289 2137
imp 2138 89
imp 608 398
imp 289 2140
all 2141
imp 2142 89
imp 289 2143
imp 2144 89
imp 2145 89
imp 398 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1147 127
imp 2153 89
all 2154
imp 2155 89
imp 1155 1316
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 483 398
imp 608 2163
all 2164
imp 2165 89
imp 608 2166
imp 2167 89
imp 2168 89
imp 289 2169
imp 2170 89
imp 289 2163
all 2172
imp 2173 89
imp 608 2174
imp 2175 89
imp 2176 89
imp 398 2177
imp 2178 89
imp 2171 2179
imp 1251 2180
all 2181
all 2182
all 2183
all 2184
= 127 0
= 5 17
imp 2186 2187
= 184 142
imp 2189 89
all 2190
imp 2191 89
+ 1147 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 474 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 483 2140
all 2205
imp 2206 89
imp 289 2207
imp 2208 89
imp 2209 89
imp 608 2210
imp 2211 89
imp 2179 2212
imp 2204 2213
all 2214
all 2215
all 2216
all 2217
imp 2139 89
all 2219
imp 2220 89
imp 490 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 463 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1141 2232
all 2233
all 2234
all 2235
imp 1007 89
imp 2232 1141
imp 2237 2238
all 2239
all 2240
all 2241
= 368 479
imp 2243 89
all 2244
imp 2245 89
= 368 142
imp 2247 89
all 2248
imp 2249 89
imp 483 608
imp 285 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 479
= 59 2260
imp 2261 89
all 2262
imp 2263 89
* 17 142
= 59 2265
imp 2266 89
all 2267
imp 2268 89
* 17 127
= 59 2270
imp 2271 89
all 2272
imp 2273 89
imp 2269 2274
imp 2264 2275
imp 2259 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 119 1141
all 2283
all 2284
= 55 17
imp 2286 89
all 2287
imp 2288 89
= 59 51
imp 2290 89
all 2291
imp 2292 89
imp 398 2293
imp 289 2294
all 2295
imp 2296 89
imp 97 2297
imp 2298 89
imp 2299 89
imp 2289 2300
imp 2301 89
imp 2108 2302
all 2303
all 2304
= 59 463
imp 2306 89
all 2307
imp 2308 89
imp 2309 289
imp 289 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 398 2009
all 2319
imp 2309 398
imp 398 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1173
imp 2330 89
all 2331
imp 2332 89
imp 2333 2106
all 2334
imp 2108 89
imp 2110 2336
imp 2337 89
imp 2335 2338
imp 2338 2335
imp 2340 89
imp 2339 2341
imp 2342 89
all 2343
all 2344
all 2345
= 1540 127
imp 2347 89
all 2348
imp 2349 89
imp 1545 1041
imp 608 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 372 89
* 833 629
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 833
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 291
all 2369
imp 2370 311
imp 2370 89
imp 2372 325
imp 2373 89
imp 2371 2374
imp 2375 89
imp 280 2376
imp 2362 2377
all 2378
all 2379
* 629 479
s 2381
* 2382 5
s 2383
= 672 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 142
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 261 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2362 1978
all 2410
all 2411
+ 142 127
s 2413
+ 2414 1
= 2415 2384
imp 2416 89
all 2417
imp 2418 89
+ 2389 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 261 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2008 2439
imp 2409 2440
all 2441
all 2442
s 2358
= 184 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 2377
all 2449
all 2450
s 2382
* 2452 5
s 2453
= 672 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2451 2468
imp 2469 89
imp 2470 89
imp 261 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2448 1978
all 2480
all 2481
= 2415 2454
imp 2483 89
all 2484
imp 2485 89
+ 2459 2413
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2482 2495
imp 2496 89
imp 2497 89
imp 261 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2093 2506
imp 2479 2507
all 2508
all 2509
imp 2443 2510
imp 2357 2511
imp 2356 2512
all 2513
all 2514
all 2515
imp 483 291
all 2517
= 184 800
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 291
all 2529
imp 2530 311
imp 2530 89
imp 2532 325
imp 2533 89
imp 2531 2534
imp 2535 89
imp 280 2536
imp 2522 2537
all 2538
all 2539
* 899 5
s 2541
= 672 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 261 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 59 2363
imp 2568 89
all 2569
imp 2570 89
imp 2571 291
all 2572
imp 2573 311
imp 2573 89
imp 2575 325
imp 2576 89
imp 2574 2577
imp 2578 89
imp 280 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 261 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2522 2580
all 2595
all 2596
= 2415 2542
imp 2598 89
all 2599
imp 2600 89
+ 2547 2413
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 261 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2594 2621
imp 2567 2622
all 2623
all 2624
s 800
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 899
* 2634 5
s 2635
= 672 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 142
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 261 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2630 2580
all 2662
all 2663
= 2415 2636
imp 2665 89
all 2666
imp 2667 89
+ 2641 2413
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2679 89
imp 261 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2594 2688
imp 2661 2689
all 2690
all 2691
imp 2625 2692
imp 2518 2693
all 2694
all 2695
all 2696
all 2697
* 2363 800
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 800 281
+ 2708 673
s 2709
* 2710 5
s 2711
= 672 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 142
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2707 2726
imp 2727 89
imp 2728 89
imp 261 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 775 2636
imp 2738 89
all 2739
imp 2740 89
+ 2641 127
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2664 2750
imp 2751 89
imp 2752 89
imp 261 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2704 2580
all 2762
all 2763
= 2415 2712
imp 2765 89
all 2766
imp 2767 89
+ 2717 2413
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 261 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2761 2788
imp 2737 2789
all 2790
all 2791
imp 1013 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1141 89
all 2443
imp 2801 2802
imp 1748 2803
all 2804
all 2805
imp 1118 1114
imp 372 2807
all 2808
all 2809
all 2810
= 59 1265
imp 2812 89
all 2813
imp 2814 89
imp 2815 290
imp 289 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 793 1931
all 2826
all 2827
imp 2828 884
imp 2829 89
imp 2830 89
imp 261 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 793 1978
all 2840
all 2841
imp 2842 884
imp 2843 89
imp 2844 89
imp 261 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 800 281
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 479 127
s 2862
+ 2863 1
+ 281 142
s 2865
* 2866 5
s 2867
= 2864 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2862
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2861 2882
imp 2883 89
imp 2884 89
imp 261 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2853 2893
all 2894
all 2895
imp 2839 2896
all 2897
all 2898
* 479 629
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 880
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 479
s 2911
* 2912 5
s 2913
= 2910 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2908
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2930 89
imp 261 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
all 2939
imp 2839 2940
all 2941
all 2942
= 1540 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1545 2948
imp 483 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 880
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 261 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 800 629
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 833 800
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 291
all 2980
imp 2981 311
imp 2981 89
imp 2983 325
imp 2984 89
imp 2982 2985
imp 2986 89
imp 280 2987
imp 2974 2988
all 2989
all 2990
* 281 479
s 2992
* 2993 5
s 2994
= 775 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 127
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2991 3009
imp 3010 89
imp 3011 89
imp 261 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 13 163
imp 3020 3021
imp 2969 3022
imp 2955 3023
imp 2954 3024
all 3025
all 3026
all 3027
all 3028
= 208 127
= 2910 2995
imp 3031 89
all 3032
imp 3033 89
+ 3000 2908
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2991 3043
imp 3044 89
imp 3045 89
imp 261 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 3054
imp 2969 3055
imp 2955 3056
imp 2954 3057
all 3058
all 3059
all 3060
all 3061
imp 793 2988
all 3063
all 3064
imp 3065 884
imp 3066 89
imp 3067 89
imp 261 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 895 3076
all 3077
all 3078
imp 1141 3079
all 3080
all 3081
imp 102 291
all 3083
imp 3084 311
imp 3084 89
imp 3086 325
imp 3087 89
imp 3085 3088
imp 3089 89
imp 280 3090
imp 265 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 261 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1141
imp 2969 3108
all 3109
all 3110
all 3111
all 3112
imp 2522 1978
all 3114
all 3115
imp 3116 2556
imp 3117 89
imp 3118 89
imp 261 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2958 1997
imp 3128 89
imp 3129 89
imp 261 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1141
imp 3127 3139
all 3140
all 3141
imp 1141 3142
all 3143
all 3144
imp 398 119
imp 1141 3146
all 3147
all 3148
imp 2293 290
all 3150
imp 2293 89
imp 1551 3152
all 3153
imp 2293 2106
all 3155
imp 89 89
imp 3156 3157
imp 3157 3156
imp 3159 89
imp 3158 3160
imp 3161 89
all 3162
imp 398 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 980
all 3172
imp 1796 3173
all 3174
= 0 1518
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 981
imp 3181 89
all 3182
imp 3183 89
imp 1761 291
all 3185
imp 3186 311
imp 3186 89
imp 3188 325
imp 3189 89
imp 3187 3190
imp 3191 89
imp 280 3192
imp 3184 3193
all 3194
all 3195
* 1791 5
s 3197
= 775 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3196 3212
imp 3213 89
imp 3214 89
imp 261 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 290
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 291
all 3230
imp 3231 311
imp 3231 89
imp 3233 325
imp 3234 89
imp 3232 3235
imp 3236 89
imp 280 3237
imp 3229 3238
all 3239
all 3240
s 1503
= 775 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3241 3256
imp 3257 89
imp 3258 89
imp 261 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 290
all 3268
imp 1658 1905
imp 2839 290
imp 3270 3271
all 3272
all 3273
imp 2839 1522
all 3275
imp 3276 1763
imp 1763 3276
imp 3278 89
imp 3277 3279
imp 3280 89
all 3281
imp 3270 89
imp 3283 1763
imp 3138 2108
imp 3127 3285
all 3286
all 3287
imp 3284 3288
imp 3288 3284
hyp
imp 3138 89
all 3292
imp 2853 89
all 3294
imp 3295 89
spec 974 5 3291
spec 3296 5 3297
= 981 51
= 51 981
= 51 1
imp 3301 89
imp 1544 3302
spec 204 51 3291
spec 3303 981 3304
spec 107 981 3291
mp 1757 3305 3306
refl 981
law 3308
subst 1762 981 51 3291 3309
mp 3300 3307 3310
intro 3311
= 982 17
imp 3313 89
all 3314
imp 3315 89
= 184 833
imp 3317 89
all 3318
imp 3319 89
imp 3320 2580
all 3321
all 3322
+ 673 1
* 2058 5
s 3325
= 3324 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 479
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3323 3340
imp 3341 89
imp 3342 89
imp 261 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 775 2542
imp 3352 89
all 3353
imp 3354 89
+ 2547 127
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 3116 3364
imp 3365 89
imp 3366 89
imp 261 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 2110
imp 3351 3376
= 184 2363
imp 3378 89
all 3379
imp 3380 89
= 59 2523
imp 3382 89
all 3383
imp 3384 89
imp 3385 291
all 3386
imp 3387 311
imp 3387 89
imp 3389 325
imp 3390 89
imp 3388 3391
imp 3392 89
imp 280 3393
imp 3381 3394
all 3395
all 3396
* 2626 5
s 3398
= 672 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 142
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3397 3413
imp 3414 89
imp 3415 89
imp 261 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 775 3326
imp 3425 89
all 3426
imp 3427 89
+ 3331 127
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 89
imp 3323 3437
imp 3438 89
imp 3439 89
imp 261 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 2108
imp 3424 3449
all 3450
spec 3451 5 3291
spec 3377 1 3452
mp 3127 3453 3291
mp 3138 3454 3291
spec 2107 981 3455
imp 1837 3316
imp 3316 1837
imp 3458 89
imp 3457 3459
spec 991 5 3291
mp 3457 3291 3291
intro 3462
intro 3463
mp 3460 3461 3464
intro 3465
dne 3466
imp 1782 89
imp 3468 1837
imp 1837 3468
imp 3470 89
imp 3469 3471
spec 1534 5 3291
mp 3469 3291 3291
intro 3474
intro 3475
mp 3472 3473 3476
intro 3477
dne 3478
= 127 51
imp 3480 89
= 127 981
imp 3481 3482
imp 3448 1522
all 3484
imp 3485 3483
imp 3483 3485
imp 3487 89
imp 3486 3488
spec 3281 127 3291
mp 3486 3291 3291
intro 3491
intro 3492
mp 3489 3490 3493
intro 3494
dne 3495
+ 899 1
= 3497 3399
imp 3498 89
all 3499
imp 3500 89
+ 3404 281
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
imp 3509 89
imp 3397 3510
imp 3511 89
imp 3512 89
imp 261 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 775 3399
imp 3522 89
all 3523
imp 3524 89
+ 3404 127
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 89
imp 3397 3534
imp 3535 89
imp 3536 89
imp 261 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
= 127 1
imp 3545 3546
imp 3521 3547
= 184 2523
imp 3549 89
all 3550
imp 3551 89
v n12
= 59 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 291
all 3558
imp 3559 311
imp 3559 89
imp 3561 325
imp 3562 89
imp 3560 3563
imp 3564 89
imp 280 3565
imp 3552 3566
all 3567
all 3568
s 833
* 3570 5
s 3571
= 672 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 142
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
imp 3569 3586
imp 3587 89
imp 3588 89
imp 261 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 775 3572
imp 3598 89
all 3599
imp 3600 89
+ 3577 127
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3601 3607
imp 3608 89
imp 3609 89
imp 3569 3610
imp 3611 89
imp 3612 89
imp 261 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 119
imp 3597 3622
all 3623
v n13
= 59 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 291
all 3630
imp 3631 311
imp 3631 89
imp 3633 325
imp 3634 89
imp 3632 3635
imp 3636 89
imp 280 3637
imp 1965 3638
all 3639
all 3640
imp 3641 2040
imp 3642 89
imp 3643 89
imp 261 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3641 1997
imp 3653 89
imp 3654 89
imp 261 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 119
imp 3652 3664
all 3665
all 3666
spec 2056 142 3291
spec 3667 142 3668
spec 3624 17 3669
spec 3548 1 3670
mp 3351 3671 3291
mp 3448 3672 3291
subst 1522 17 1 3673 3291
intro 3674
gen 3675
mp 3485 3496 3676
mp 3483 3291 3677
intro 3678
mp 3468 3479 3679
mp 1837 3467 3680
mp 3316 3456 3681
spec 991 1 3291
mp 987 3291 3291
intro 3684
intro 3685
mp 990 3683 3686
intro 3687
dne 3688
spec 1534 1 3291
mp 1530 3291 3291
intro 3691
intro 3692
mp 1533 3690 3693
intro 3694
dne 3695
= 17 51
imp 3697 89
= 17 981
imp 3698 3699
imp 3375 1522
all 3701
imp 3702 3700
imp 3700 3702
imp 3704 89
imp 3703 3705
spec 3281 17 3291
mp 3703 3291 3291
intro 3708
intro 3709
mp 3706 3707 3710
intro 3711
dne 3712
imp 3448 1189
imp 3351 3714
imp 3545 119
imp 3424 3716
all 3717
imp 1965 3566
all 3719
all 3720
imp 3721 2040
imp 3722 89
imp 3723 89
imp 261 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3721 1997
imp 3733 89
imp 3734 89
imp 261 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 119
imp 3732 3744
all 3745
all 3746
spec 2056 127 3291
spec 3747 127 3748
spec 3718 5 3749
spec 3715 1 3750
mp 3127 3751 3291
mp 3375 3752 3291
subst 1522 5 1 3753 3291
intro 3754
gen 3755
mp 3702 3713 3756
mp 3700 3291 3757
intro 3758
mp 1529 3696 3759
mp 980 3689 3760
mp 986 3682 3761
mp 3299 3312 3762
mp 89 3291 3763
intro 3764
gen 3765
mp 3293 3298 3766
intro 3767
dne 3768
mp 89 3291 3769
intro 3770
gen 3771
mp 3293 3298 3772
intro 3773
dne 3774
intro 3775
dne 3776
intro 3777
intro 3778
mp 3290 3291 3779
imp 3483 89
imp 3375 290
imp 3483 3782
spec 3273 17 3291
spec 3783 1 3784
mp 3781 3291 3291
mp 3700 3785 3786
mp 3138 3787 3291
refl 1
law 3789
subst 1080 1 51 3788 3790
imp 289 3150
all 3792
imp 3793 3157
imp 3157 3793
imp 3795 89
imp 3794 3796
spec 3170 5 3291
mp 3795 3291 3291
intro 3799
intro 3800
mp 3797 3798 3801
intro 3802
dne 3803
intro 3291
mp 3157 3804 3805
subst 2110 51 1 3791 3806
mp 2108 3291 3807
intro 3808
= 142 51
imp 3810 89
= 142 981
imp 3811 3812
imp 3448 290
imp 3813 3814
spec 3273 127 3291
spec 3815 5 3816
mp 3483 3817 3291
mp 3127 3818 3291
refl 5
law 3820
subst 1060 5 51 3819 3821
spec 3162 1 3291
mp 3159 3291 3291
intro 3824
intro 3825
mp 3161 3823 3826
intro 3827
dne 3828
mp 3157 3829 3805
subst 2117 51 5 3822 3830
mp 2108 3291 3831
intro 3832
mp 3781 3809 3833
intro 3834
dne 3835
intro 3836
intro 3837
gen 3838
gen 3839
intro 3840
mp 3289 3780 3841
intro 3842
gen 3843
gen 3844
intro 3845
= 8 981
imp 3847 89
all 3848
imp 3849 89
spec 229 1 3291
spec 228 981 3851
imp 1796 89
imp 3853 3850
spec 1538 981 3291
spec 3854 1 3855
imp 2839 89
all 3857
spec 974 1 3291
spec 973 1 3859
spec 1527 1 3291
mp 1524 3291 3291
intro 3862
intro 3863
mp 1526 3861 3864
intro 3865
dne 3866
imp 3138 1522
spec 3868 1 3291
mp 2839 3869 3291
mp 1522 3867 3870
imp 3138 980
= 1792 17
imp 3873 89
all 3874
imp 3875 89
spec 3174 5 3291
mp 3876 3877 3291
spec 3872 1 3878
mp 2839 3879 3291
mp 980 3871 3880
mp 89 3291 3881
intro 3882
gen 3883
mp 3858 3860 3884
intro 3885
dne 3886
intro 3887
mp 3853 3856 3888
mp 3850 3852 3889
imp 3302 1544
imp 359 3891
spec 225 51 3291
spec 3892 1 3893
= 0 1
imp 3895 89
imp 3896 359
imp 112 3897
spec 225 0 3291
spec 3898 1 3899
spec 112 1 3291
mp 112 3900 3901
imp 622 330
all 3903
all 3904
* 413 5
s 3906
= 246 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 0
= 17 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
imp 3920 89
imp 3905 3921
imp 3922 89
imp 3923 89
imp 261 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
spec 3275 0 3291
subst 1080 1 0 3291 3790
spec 345 0 3291
subst 3932 0 1 3934 3935
mp 3932 3933 3936
mp 3179 3291 3937
intro 3938
refl 0
law 3940
subst 206 0 1 3291 3941
mp 206 3939 3942
intro 3943
mp 3896 3902 3944
mp 359 3894 3945
refl 51
law 3947
subst 290 51 1 3291 3948
mp 290 3291 3949
intro 3950
mp 3302 3946 3951
mp 1544 3890 3952
intro 3953
intro 3954
mp 3277 3291 3955
imp 3138 290
imp 3700 3957
spec 3273 5 3291
spec 3958 1 3959
mp 3270 3960 3291
mp 2839 3961 3291
subst 1080 1 51 3962 3790
* 981 0
+ 3964 51
= 51 3965
= 51 1518
imp 3967 89
spec 3968 0 3291
= 1 3965
= 3965 1
+ 0 51
spec 3 51 3291
+ 1 51
= 3965 3974
= 3964 1
+ 51 51
* 3977 0
mul0 3977
law 3979
* 1 0
= 3964 3981
= 1 3977
= 3977 1
+ 51 0
s 3985
= 3986 208
add0 51
law 3988
refl 3986
law 3990
subst 3987 3985 51 3989 3991
addS 51 0
law 3993
subst 3984 3986 981 3992 3994
refl 3977
law 3996
subst 3983 3977 981 3995 3997
refl 3964
law 3999
subst 3982 981 3977 3998 4000
subst 3976 3978 0 3980 4001
refl 3965
law 4003
subst 3975 3964 0 4002 4004
subst 3971 3972 51 3973 4005
subst 3970 3965 51 4006 4004
mp 3966 3969 4007
intro 4008
subst 1522 51 1 3963 4009
intro 4010
gen 4011
intro 4012
mp 3278 3956 4013
intro 4014
gen 4015
mp 3282 3846 4016
intro 4017
spec 3224 1 3291
= 672 3907
imp 4020 89
all 4021
imp 4022 89
+ 3912 142
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 3905 4032
imp 4033 89
imp 4034 89
imp 261 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
mp 1658 3291 3291
subst 4043 5 981 4044 3291
mp 3223 4019 4045
mp 290 3291 4046
intro 4047
spec 3268 1 3291
subst 4043 5 51 3291 3291
mp 3267 4049 4050
mp 290 3291 4051
intro 4052
mp 1658 4048 4053
intro 4054
dne 4055
intro 4056
intro 4057
gen 4058
gen 4059
mp 3274 4018 4060
intro 4061
= 1540 3242
imp 4063 89
all 4064
imp 4065 89
+ 3247 51
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 3241 4075
imp 4076 89
imp 4077 89
imp 261 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
= 672 3242
imp 4087 89
all 4088
imp 4089 89
+ 3247 142
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 3241 4099
imp 4100 89
imp 4101 89
imp 261 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3267 119
imp 4110 4111
all 4112
imp 1965 3238
all 4114
all 4115
imp 4116 2040
imp 4117 89
imp 4118 89
imp 261 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4116 1997
imp 4128 89
imp 4129 89
imp 261 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 119
imp 4127 4139
all 4140
all 4141
spec 2056 51 3291
spec 4142 51 4143
spec 4113 1 4144
spec 4112 51 4145
mp 3267 4146 3291
imp 102 290
imp 2293 4148
all 4149
imp 265 3238
all 4151
all 4152
imp 4153 334
imp 4154 89
imp 4155 89
imp 261 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4153 1947
imp 4165 89
imp 4166 89
imp 261 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 941 3242
imp 4176 89
all 4177
imp 4178 89
+ 3247 413
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 3241 4188
imp 4189 89
imp 4190 89
imp 261 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4150 4199
imp 4175 4200
imp 793 3238
all 4202
all 4203
imp 4204 884
imp 4205 89
imp 4206 89
imp 261 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 903 3238
all 4216
all 4217
imp 4218 954
imp 4219 89
imp 4220 89
imp 261 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 3231 4229
imp 4215 4230
all 4231
spec 969 51 3291
spec 4232 0 4233
spec 4201 0 4234
spec 345 51 3291
mp 4164 4235 4236
imp 4150 3157
imp 3157 4150
imp 4239 89
imp 4238 4240
spec 3162 0 3291
mp 4239 3291 3291
intro 4243
intro 4244
mp 4241 4242 4245
intro 4246
dne 4247
mp 3157 4248 3805
mp 4150 4237 4249
mp 4086 4147 4250
intro 4251
gen 4252
mp 3269 4062 4253
intro 4254
= 1540 3198
imp 4256 89
all 4257
imp 4258 89
+ 3203 51
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 3196 4268
imp 4269 89
imp 4270 89
imp 261 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
= 672 3198
imp 4280 89
all 4281
imp 4282 89
+ 3203 142
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 89
imp 3196 4292
imp 4293 89
imp 4294 89
imp 261 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 3223 119
imp 4303 4304
all 4305
imp 1965 3193
all 4307
all 4308
imp 4309 2040
imp 4310 89
imp 4311 89
imp 261 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4309 1997
imp 4321 89
imp 4322 89
imp 261 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 119
imp 4320 4332
all 4333
all 4334
spec 2056 981 3291
spec 4335 981 4336
spec 4306 1 4337
spec 4305 51 4338
mp 3223 4339 3291
imp 1761 3150
all 4341
imp 3229 3193
all 4343
all 4344
= 246 3242
imp 4346 89
all 4347
imp 4348 89
+ 3247 0
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 4345 4358
imp 4359 89
imp 4360 89
imp 261 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4345 3256
imp 4370 89
imp 4371 89
imp 261 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 941 3198
imp 4381 89
all 4382
imp 4383 89
+ 3203 413
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 3196 4393
imp 4394 89
imp 4395 89
imp 261 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4342 4404
imp 4380 4405
imp 793 3193
all 4407
all 4408
imp 4409 884
imp 4410 89
imp 4411 89
imp 261 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 903 3193
all 4421
all 4422
imp 4423 954
imp 4424 89
imp 4425 89
imp 261 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 3186 4434
imp 4420 4435
all 4436
spec 969 981 3291
spec 4437 51 4438
spec 4406 0 4439
imp 1761 4148
all 4441
imp 4442 89
imp 265 3193
all 4444
all 4445
imp 4446 334
imp 4447 89
imp 4448 89
imp 261 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4446 1947
imp 4458 89
imp 4459 89
imp 261 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4443 4380
imp 4468 4469
imp 4423 923
imp 4471 89
imp 4472 89
imp 261 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 3188 4481
imp 4420 4482
all 4483
spec 938 981 3291
spec 4484 0 4485
spec 4470 0 4486
spec 345 981 3291
mp 4457 4487 4488
= 982 0
imp 4490 89
all 4491
imp 4492 89
= 982 981
imp 4494 89
all 4495
imp 4496 89
spec 4441 981 3291
spec 92 981 3291
mp 4497 4498 4499
spec 102 981 3291
mp 4493 4500 4501
mp 3299 3312 4502
intro 4503
mp 4443 4489 4504
mp 4369 4440 4505
imp 4342 3157
imp 3157 4342
imp 4508 89
imp 4507 4509
spec 3170 981 3291
mp 4508 3291 3291
intro 4512
intro 4513
mp 4510 4511 4514
intro 4515
dne 4516
mp 3157 4517 3805
mp 4342 4506 4518
mp 4279 4340 4519
intro 4520
gen 4521
mp 3225 4255 4522
intro 4523
= 0 976
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4529 3179
imp 3179 4529
imp 4531 89
imp 4530 4532
spec 1527 0 3291
mp 4531 3291 3291
intro 4535
intro 4536
mp 4533 4534 4537
intro 4538
dne 4539
mp 3179 4540 3291
+ 0 0
= 0 4542
spec 4526 0 3291
= 1 4542
add0 0
law 4546
refl 4542
law 4548
subst 4545 4542 0 4547 4549
mp 4543 4544 4550
intro 4551
mp 4528 4541 4552
intro 4553
mp 3180 4524 4554
intro 4555
= 1798 17
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 289 1529
imp 4562 89
imp 4563 89
imp 1551 4564
imp 4565 89
imp 4566 89
all 4567
spec 1813 5 3291
mp 3876 4569 3291
mp 4561 4570 3291
imp 1899 89
all 4572
spec 1823 1 3291
spec 1822 51 4574
= 127 976
imp 4576 89
all 4577
imp 4578 89
= 982 127
imp 4580 89
all 4581
imp 4582 89
imp 4579 4583
imp 4583 4579
imp 4585 89
imp 4584 4586
spec 991 17 3291
mp 4585 3291 3291
intro 4589
intro 4590
mp 4587 4588 4591
intro 4592
dne 4593
imp 1141 986
imp 3316 4595
all 4596
spec 1592 981 3291
spec 4597 1 4598
spec 4596 17 4599
imp 604 352
= 128 51
imp 4602 89
all 4603
imp 4604 89
imp 4605 206
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 980
spec 1903 5 3291
mp 1748 4611 3291
= 70 17
imp 4613 89
all 4614
imp 4615 89
imp 3699 89
imp 1118 4617
imp 1522 4618
spec 1909 5 3291
spec 4619 5 4620
mp 1782 4621 3291
spec 92 5 3291
mp 4616 4622 4623
mp 1906 4612 4624
spec 4610 1 4625
mp 1899 4626 3291
mp 980 3689 4627
mp 986 4600 4628
= 3324 2542
imp 4630 89
all 4631
imp 4632 89
+ 2547 479
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 89
imp 3116 4642
imp 4643 89
imp 4644 89
imp 261 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 3448 1141
imp 2969 4654
imp 3545 1141
imp 3127 4656
all 4657
= 70 142
imp 4659 89
all 4660
imp 4661 89
= 672 3326
imp 4663 89
all 4664
imp 4665 89
+ 3331 142
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
imp 3323 4675
imp 4676 89
imp 4677 89
imp 261 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 3139
all 4687
all 4688
imp 1118 4689
spec 3144 5 3291
spec 4690 127 4691
mp 4662 4692 3291
spec 4658 1 4693
spec 4655 17 4694
* 5 51
spec 53 5 3291
* 629 51
= 184 4698
imp 4699 89
all 4700
imp 4701 89
* 800 51
= 59 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 291
all 4708
imp 4709 311
imp 4709 89
imp 4711 325
imp 4712 89
imp 4710 4713
imp 4714 89
imp 280 4715
imp 4702 4716
all 4717
all 4718
* 479 51
s 4720
* 4721 5
s 4722
= 775 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 127
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4719 4737
imp 4738 89
imp 4739 89
imp 261 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
spec 53 1 3291
= 208 5
= 70 51
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
= 368 51
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
= 208 17
* 127 51
s 4762
+ 4763 1
= 4764 4723
imp 4765 89
all 4766
imp 4767 89
+ 4728 4762
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4768 4774
imp 4775 89
imp 4776 89
imp 4719 4777
imp 4778 89
imp 4779 89
imp 261 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4761 4788
imp 4086 4789
imp 4760 4790
imp 2356 4791
= 1147 51
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
= 184 4703
imp 4798 89
all 4799
imp 4800 89
* 833 51
= 59 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 291
all 4807
imp 4808 311
imp 4808 89
imp 4810 325
imp 4811 89
imp 4809 4812
imp 4813 89
imp 280 4814
imp 4801 4815
all 4816
all 4817
* 281 51
s 4819
* 4820 5
s 4821
= 2910 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 2908
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
imp 4835 89
imp 4818 4836
imp 4837 89
imp 4838 89
imp 261 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 3030 4847
imp 4110 4848
imp 4797 4849
imp 2954 4850
all 4851
= 1540 479
imp 4853 89
all 4854
imp 4855 89
= 1 479
imp 1545 4857
imp 285 4858
all 4859
imp 4860 89
imp 4856 4861
imp 4862 89
= 1234 127
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
= 208 142
= 59 2699
imp 4870 89
all 4871
imp 4872 89
imp 4873 291
all 4874
imp 4875 311
imp 4875 89
imp 4877 325
imp 4878 89
imp 4876 4879
imp 4880 89
imp 280 4881
imp 2362 4882
all 4883
all 4884
= 2910 2384
imp 4886 89
all 4887
imp 4888 89
+ 2389 2908
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 89
imp 4885 4898
imp 4899 89
imp 4900 89
imp 261 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4869 4909
imp 2969 4910
imp 4868 4911
imp 4863 4912
all 4913
all 4914
spec 3061 5 3291
spec 4915 51 4916
spec 4852 51 4917
spec 4792 1 4918
mp 1748 4919 3291
spec 3153 5 3291
mp 1748 4921 3291
mp 4755 4920 4922
mp 4086 4923 4250
= 6 1
mp 1891 3291 3291
intro 4926
intro 4927
mp 1898 3291 4928
intro 4929
dne 4930
imp 1544 359
imp 1085 4932
imp 123 359
imp 355 4934
all 4935
spec 140 51 3291
spec 4936 981 4937
spec 4933 5 4938
spec 117 51 3291
mp 1085 4939 4940
mp 1667 3291 3291
intro 4942
intro 4943
mp 1747 3291 4944
intro 4945
dne 4946
mp 1667 4941 4947
mp 355 4931 4948
spec 15 1 3291
spec 14 51 4950
+ 5 51
= 1 4952
= 4952 1
+ 1 0
s 4955
+ 5 0
s 4957
= 4958 208
add0 1
law 4960
refl 4956
law 4962
subst 4959 4955 1 4961 4963
addS 1 0
law 4965
subst 4954 4956 208 4964 4966
refl 3974
law 4968
subst 4953 3974 208 4967 4969
subst 4925 3974 246 4951 4970
subst 4925 246 5 4949 4971
mp 4750 4924 4972
subst 4748 52 1 4749 4973
subst 4043 4696 5 4697 4974
mp 2839 4695 4975
mp 4653 4976 3291
mp 289 4629 4977
mp 4583 4594 4978
mp 4579 3291 4979
intro 4980
gen 4981
mp 4573 4575 4982
intro 4983
dne 4984
intro 4985
mp 1522 3291 3291
intro 4987
intro 4988
mp 4562 3291 4989
intro 4990
dne 4991
mp 1522 4986 4992
intro 4993
mp 289 3291 3291
intro 4995
intro 4996
mp 4562 3291 4997
intro 4998
dne 4999
mp 289 4994 5000
intro 5001
mp 4563 3291 3291
intro 5003
intro 5004
mp 4565 3291 5005
intro 5006
dne 5007
mp 4563 5002 5008
intro 5009
mp 1551 3291 3291
intro 5011
intro 5012
mp 4565 3291 5013
intro 5014
dne 5015
mp 1551 5010 5016
intro 5017
mp 4566 5018 3291
mp 1837 3291 5019
intro 5020
gen 5021
mp 4568 4571 5022
intro 5023
dne 5024
mp 980 3291 5025
intro 5026
mp 988 3291 3291
intro 5028
intro 5029
mp 990 3683 5030
intro 5031
dne 5032
= 184 1797
imp 5034 89
all 5035
imp 5036 89
= 59 1797
imp 5038 89
all 5039
imp 5040 89
imp 5041 291
all 5042
imp 5043 311
imp 5043 89
imp 5045 325
imp 5046 89
imp 5044 5047
imp 5048 89
imp 280 5049
imp 5037 5050
all 5051
all 5052
s 1797
* 5054 5
s 5055
= 1792 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 981
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5053 5070
imp 5071 89
imp 5072 89
imp 261 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 3138 986
imp 5081 5082
= 672 5056
imp 5084 89
all 5085
imp 5086 89
+ 5061 142
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 89
imp 5053 5096
imp 5097 89
imp 5098 89
imp 261 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 3375 1141
imp 5107 5108
all 5109
imp 5107 3139
all 5111
all 5112
imp 1802 5113
spec 3144 1797 3291
spec 5114 5 5115
mp 4560 5116 3291
spec 5110 981 5117
spec 5083 1 5118
= 1792 3907
imp 5120 89
all 5121
imp 5122 89
+ 3912 981
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 3905 5132
imp 5133 89
imp 5134 89
imp 261 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
* 981 981
= 5144 1
+ 51 3977
+ 51 5146
= 1 1797
= 1797 1
+ 5146 51
= 5150 1
+ 3977 51
+ 51 5152
= 5153 246
+ 3977 1
+ 51 246
= 5155 5156
+ 51 5
+ 5158 1
+ 51 8
= 5159 5160
all 5161
spec 23 51 3291
spec 5162 51 5163
spec 5157 51 5164
refl 5153
law 5166
subst 5154 5152 5146 5165 5167
+ 5146 1
+ 51 5155
= 5169 5170
spec 5162 3977 5163
spec 5171 51 5172
subst 5151 5153 5147 5168 5173
s 5146
= 1 5150
+ 5146 0
s 5177
= 5178 208
add0 5146
law 5180
refl 5178
law 5182
subst 5179 5177 5146 5181 5183
addS 5146 0
law 5185
subst 5151 5178 5175 5184 5186
refl 5150
law 5188
subst 5176 5150 5175 5187 5189
= 1797 208
= 1791 1
s 3977
= 1 5152
= 5152 1
+ 3977 0
s 5196
= 5197 208
add0 3977
law 5199
refl 5197
law 5201
subst 5198 5196 3977 5200 5202
addS 3977 0
law 5204
subst 5195 5197 5193 5203 5205
refl 5152
law 5207
subst 5194 5152 5193 5206 5208
= 1791 208
refl 1791
law 5211
subst 5210 981 3977 3998 5212
subst 5192 5193 5152 5209 5213
subst 5192 5152 5146 5165 5214
refl 1797
law 5216
subst 5191 1791 5146 5215 5217
subst 5149 5175 5150 5190 5218
subst 5149 5150 5147 5174 5219
subst 5148 1797 5147 5220 5217
* 3977 3977
= 5222 1
+ 3977 3977
spec 5157 3977 5164
* 51 3977
+ 5226 5226
= 5227 1
+ 3977 5226
= 5229 5155
= 5226 1
+ 1600 1600
= 5232 1
+ 51 1600
= 5234 246
spec 56 51 3291
refl 5234
law 5237
subst 5235 1600 51 5236 5238
+ 1 1600
= 5232 5240
refl 5232
law 5242
subst 5241 1600 51 5236 5243
subst 5233 5234 3977 5239 5244
* 51 246
+ 1600 55
= 5246 5247
* 51 8
+ 247 55
= 5249 5250
all 5251
spec 74 51 3291
spec 5252 51 5253
spec 5248 51 5254
subst 5231 5232 3977 5245 5255
refl 5229
law 5257
subst 5230 5226 3977 5256 5258
+ 1 5226
= 5227 5260
refl 5227
law 5262
subst 5261 5226 3977 5256 5263
subst 5228 5229 5224 5259 5264
* 3977 1
+ 55 55
= 5266 5267
* 5158 1
+ 55 59
= 5269 5270
all 5271
spec 80 51 3291
spec 5272 51 5273
spec 5268 3977 5274
subst 5223 5227 5224 5265 5275
subst 5223 5224 5147 5225 5276
* 3977 981
= 5278 5266
refl 5278
law 5280
subst 5279 981 3977 3998 5281
* 1 981
= 5144 5283
refl 5144
law 5285
subst 5284 981 3977 3998 5286
subst 5145 5278 5222 5282 5287
subst 5145 5222 5147 5277 5288
subst 5145 5147 1797 5221 5289
= 184 5144
imp 5291 89
all 5292
imp 5293 89
= 59 5144
imp 5295 89
all 5296
imp 5297 89
imp 5298 291
all 5299
imp 5300 311
imp 5300 89
imp 5302 325
imp 5303 89
imp 5301 5304
imp 5305 89
imp 280 5306
imp 5294 5307
all 5308
all 5309
s 5144
* 5311 5
s 5312
= 775 5313
imp 5314 89
all 5315
imp 5316 89
* 1 5313
+ 5318 127
= 17 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5317 5324
imp 5325 89
imp 5326 89
imp 5310 5327
imp 5328 89
imp 5329 89
imp 261 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
* 981 51
= 5339 1
subst 1762 981 3977 3998 3309
* 3977 51
= 5342 1
spec 5268 51 5274
subst 5343 5232 3977 5245 5344
= 5339 52
refl 5339
law 5347
subst 5346 981 3977 3998 5348
subst 5340 5342 3977 5345 5349
subst 5340 3977 981 5341 5350
imp 5294 3193
all 5352
all 5353
s 5339
+ 5355 1
= 5356 5313
imp 5357 89
all 5358
imp 5359 89
+ 5318 5339
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 5354 5369
imp 5370 89
imp 5371 89
imp 261 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5354 5327
imp 5381 89
imp 5382 89
imp 261 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 5338
imp 793 5307
all 5393
all 5394
imp 5395 884
imp 5396 89
imp 5397 89
imp 261 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 4420 5406
all 5407
* 981 800
= 59 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 291
all 5414
imp 5415 311
imp 5415 89
imp 5417 325
imp 5418 89
imp 5416 5419
imp 5420 89
imp 280 5421
imp 793 5422
all 5423
all 5424
imp 5425 884
imp 5426 89
imp 5427 89
imp 261 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 895 5436
all 5437
all 5438
imp 986 5439
spec 3081 981 3291
spec 5440 981 5441
mp 4497 5442 4499
spec 5408 5144 5443
spec 5392 5339 5444
* 479 981
= 184 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 3193
all 5451
all 5452
* 127 981
s 5454
* 5455 5
s 5456
= 4764 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 4762
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
imp 5470 89
imp 5453 5471
imp 5472 89
imp 5473 89
imp 261 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
= 2910 5457
imp 5483 89
all 5484
imp 5485 89
+ 5462 2908
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 5453 5495
imp 5496 89
imp 5497 89
imp 261 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
all 5506
imp 3223 5507
spec 2942 981 3291
spec 5508 51 5509
mp 4279 5510 4519
spec 5482 981 5511
mp 5380 5445 5512
subst 5338 5339 981 5351 5513
subst 5143 5144 1797 5290 5514
mp 5081 5119 5515
mp 2839 5516 3291
mp 986 5033 5517
mp 980 3291 5518
intro 5519
mp 4561 5027 5520
intro 5521
dne 5522
intro 5523
gen 5524
intro 5525
gen 5526
mp 3175 4556 5527
intro 5528
intro 3805
mp 3166 3291 5530
spec 3150 1 3291
mp 2293 5532 3291
intro 5533
intro 5534
gen 5535
intro 5536
mp 3167 5531 5537
intro 5538
gen 5539
mp 3171 5529 5540
intro 5541
mp 3158 3291 5530
mp 3159 5543 5537
intro 5544
gen 5545
mp 3163 5542 5546
intro 5547
spec 3303 1 3304
mp 1544 3291 3291
intro 5550
intro 5551
mp 1550 3291 5552
intro 5553
dne 5554
mp 1544 5549 5555
subst 1080 1 51 3291 3790
mp 3301 5556 5557
intro 5558
mp 290 5559 5533
intro 5560
intro 5561
gen 5562
mp 3154 5548 5563
intro 5564
spec 3148 1 3291
spec 3147 51 5566
mp 2293 5567 3291
spec 97 1 3291
mp 97 5568 5569
intro 5570
gen 5571
mp 3151 5565 5572
intro 5573
imp 394 1189
imp 136 5575
spec 229 5 3291
spec 5576 1 5577
imp 207 136
imp 1118 5579
spec 1228 5 3291
spec 5580 1 5581
mp 1141 5582 3291
mp 207 5583 3291
mp 123 5578 5584
spec 1228 1 3291
spec 1227 5 5586
mp 398 5587 3291
mp 1572 5588 3291
mp 219 5585 5589
mp 119 3291 5590
intro 5591
subst 1060 5 0 3291 3821
subst 119 0 5 5593 3291
intro 5594
= 48 17
imp 5596 89
all 5597
imp 5598 89
spec 1570 5 3291
subst 289 1 0 3291 3291
mp 5599 5600 5601
mp 1008 5595 5602
subst 1080 1 5 5603 3790
mp 119 3291 5604
intro 5605
mp 207 5592 5606
intro 5607
dne 5608
mp 119 3291 5609
intro 5610
subst 1189 0 1 3934 3291
intro 5612
spec 1570 1 3291
subst 398 5 0 3291 3291
mp 1569 5614 5615
mp 206 5613 5616
mp 119 3291 5617
intro 5618
mp 1572 5611 5619
intro 5620
dne 5621
intro 5622
intro 5623
gen 5624
gen 5625
mp 3149 5574 5626
intro 5627
* 479 833
= 184 5629
imp 5630 89
all 5631
imp 5632 89
* 281 2363
= 59 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 291
all 5639
imp 5640 311
imp 5640 89
imp 5642 325
imp 5643 89
imp 5641 5644
imp 5645 89
imp 280 5646
imp 5633 5647
all 5648
all 5649
* 127 629
s 5651
* 5652 5
s 5653
= 672 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 142
= 17 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
imp 5667 89
imp 5650 5668
imp 5669 89
imp 5670 89
imp 261 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 184 5634
imp 5680 89
all 5681
imp 5682 89
* 629 2523
= 59 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 291
all 5689
imp 5690 311
imp 5690 89
imp 5692 325
imp 5693 89
imp 5691 5694
imp 5695 89
imp 280 5696
imp 5683 5697
all 5698
all 5699
* 142 800
s 5701
* 5702 5
s 5703
= 775 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 127
= 17 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
imp 5717 89
imp 5700 5718
imp 5719 89
imp 5720 89
imp 261 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 1853
imp 3521 5730
= 184 5684
imp 5732 89
all 5733
imp 5734 89
* 800 3553
= 59 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 291
all 5741
imp 5742 311
imp 5742 89
imp 5744 325
imp 5745 89
imp 5743 5746
imp 5747 89
imp 280 5748
imp 5735 5749
all 5750
all 5751
s 5629
* 5753 5
s 5754
= 775 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 127
= 17 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5768 89
imp 5752 5769
imp 5770 89
imp 5771 89
imp 261 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 1141
imp 3597 5781
all 5782
spec 3112 1 3291
spec 3111 142 5784
spec 5783 17 5785
spec 5731 5 5786
mp 3351 5787 3291
= 3324 3907
imp 5789 89
all 5790
imp 5791 89
+ 3912 479
= 17 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
imp 5800 89
imp 3905 5801
imp 5802 89
imp 5803 89
imp 261 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
* 1 142
= 142 1
* 1 479
= 1234 5815
spec 66 142 3291
spec 5816 1 5817
= 1 1231
refl 1147
law 5820
subst 5819 1147 127 3291 5821
subst 5814 1147 5813 5818 5822
subst 5812 127 5813 5823 3291
mp 5679 5788 5824
mp 372 3291 5825
intro 5826
gen 5827
mp 2155 3291 5828
intro 5829
dne 5830
intro 5831
intro 5832
gen 5833
gen 5834
intro 5835
gen 5836
gen 5837
mp 3145 5628 5838
intro 5839
imp 494 3112
all 5841
all 5842
= 7 6
imp 5844 89
all 5845
imp 5846 89
= 7 183
imp 5848 89
all 5849
imp 5850 89
imp 5851 3112
spec 5842 208 3291
spec 5852 1 5853
spec 107 208 3291
mp 5847 5854 5855
gen 5856
intro 5857
all 5852
imp 5842 5859
all 5860
= 7 0
imp 5862 89
all 5863
imp 5864 89
imp 5865 3112
all 5866
ind 5842
spec 196 1 3291
imp 112 201
imp 265 5870
= 775 17
imp 5872 89
all 5873
imp 5874 89
= 775 5
imp 5876 89
all 5877
imp 5878 89
imp 123 5879
imp 5875 5880
all 5881
spec 140 208 3291
spec 5882 0 5883
spec 5871 1 5884
mp 5865 5885 3291
mp 112 5886 3901
mp 195 5869 5887
intro 5888
dne 5889
intro 5890
gen 5891
mp 5867 5868 5892
spec 1774 1 3291
mp 1545 5894 3291
= 775 2384
imp 5896 89
all 5897
imp 5898 89
+ 2389 127
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 4885 5908
imp 5909 89
imp 5910 89
imp 261 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 1141
imp 2969 5920
all 5921
all 5922
all 5923
* 2363 629
= 184 5925
imp 5926 89
all 5927
imp 5928 89
* 2523 800
= 59 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 291
all 5935
imp 5936 311
imp 5936 89
imp 5938 325
imp 5939 89
imp 5937 5940
imp 5941 89
imp 280 5942
imp 5929 5943
all 5944
all 5945
* 800 479
s 5947
* 5948 5
s 5949
= 775 5950
imp 5951 89
all 5952
imp 5953 89
* 1 5950
+ 5955 127
= 17 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5954 5961
imp 5962 89
imp 5963 89
imp 5946 5964
imp 5965 89
imp 5966 89
imp 261 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 1141
imp 2969 5976
all 5977
all 5978
all 5979
= 184 2975
imp 5981 89
all 5982
imp 5983 89
imp 5984 2377
all 5985
all 5986
* 629 281
s 5988
* 5989 5
s 5990
= 775 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 127
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
imp 6004 89
imp 5987 6005
imp 6006 89
imp 6007 89
imp 261 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 793 2537
all 6019
all 6020
imp 6021 884
imp 6022 89
imp 6023 89
imp 261 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
spec 974 463 3291
spec 6035 463 6036
* 479 142
= 1391 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
= 281 208
imp 6044 89
all 6045
= 479 0
imp 6047 89
spec 213 479 3291
= 0 479
= 246 281
imp 6051 89
all 6052
imp 6053 89
imp 359 3896
spec 204 0 3291
spec 6055 479 6056
= 1540 281
imp 6058 89
all 6059
imp 6060 89
spec 4933 479 4938
mp 1085 6062 4940
= 1 281
imp 1545 6064
imp 1922 6065
all 6066
imp 6067 89
imp 6061 6068
mp 6061 3291 3291
intro 6070
intro 6071
mp 6069 3291 6072
intro 6073
dne 6074
mp 6061 6063 6075
mp 6054 6057 6076
refl 479
law 6078
subst 6064 479 0 3291 6079
mp 6050 6077 6080
intro 6081
mp 6048 6049 6082
= 1234 5
imp 6084 89
all 6085
imp 6086 89
* 2523 2364
= 184 6088
imp 6089 89
all 6090
imp 6091 89
* 3553 2524
= 59 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 291
all 6098
imp 6099 311
imp 6099 89
imp 6101 325
imp 6102 89
imp 6100 6103
imp 6104 89
imp 280 6105
imp 6092 6106
all 6107
all 6108
* 833 2970
s 6110
* 6111 5
s 6112
= 3324 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 479
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
imp 6109 6127
imp 6128 89
imp 6129 89
imp 261 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
= 2910 6113
imp 6139 89
all 6140
imp 6141 89
+ 6118 2908
= 17 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 89
imp 6109 6151
imp 6152 89
imp 6153 89
imp 261 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
= 184 6093
imp 6163 89
all 6164
imp 6165 89
* 3553 2523
* 3625 6167
= 59 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 291
all 6173
imp 6174 311
imp 6174 89
imp 6176 325
imp 6177 89
imp 6175 6178
imp 6179 89
imp 280 6180
imp 6166 6181
all 6182
all 6183
* 142 479
s 6185
+ 6186 1
* 2363 2975
s 6188
* 6189 5
s 6190
= 6187 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 6185
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
imp 6204 89
imp 6184 6205
imp 6206 89
imp 6207 89
imp 261 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
= 775 6191
imp 6217 89
all 6218
imp 6219 89
+ 6196 127
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 89
imp 6184 6229
imp 6230 89
imp 6231 89
imp 261 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
* 5 17
= 6241 1
imp 6240 6242
imp 6216 6243
= 184 6168
imp 6245 89
all 6246
imp 6247 89
v n14
* 3625 3553
* 6249 6250
= 59 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 291
all 6256
imp 6257 311
imp 6257 89
imp 6259 325
imp 6260 89
imp 6258 6261
imp 6262 89
imp 280 6263
imp 6248 6264
all 6265
all 6266
s 6088
* 6268 5
s 6269
= 672 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 142
= 17 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
imp 6283 89
imp 6267 6284
imp 6285 89
imp 6286 89
imp 261 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
= 775 6270
imp 6296 89
all 6297
imp 6298 89
+ 6275 127
= 17 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
imp 6307 89
imp 6267 6308
imp 6309 89
imp 6310 89
imp 261 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 119
imp 6295 6320
all 6321
v n15
* 6249 3625
* 6323 6324
= 59 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 291
all 6330
imp 6331 311
imp 6331 89
imp 6333 325
imp 6334 89
imp 6332 6335
imp 6336 89
imp 280 6337
imp 1965 6338
all 6339
all 6340
imp 6341 2040
imp 6342 89
imp 6343 89
imp 261 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6341 1997
imp 6353 89
imp 6354 89
imp 261 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 119
imp 6352 6364
all 6365
all 6366
* 281 6038
spec 2056 6368 3291
spec 6367 6368 6369
spec 6322 64 6370
spec 6244 17 6371
= 208 281
= 184 2364
imp 6374 89
all 6375
imp 6376 89
imp 6377 2537
all 6378
all 6379
s 2970
* 6381 5
s 6382
= 672 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 142
= 17 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 89
imp 6380 6397
imp 6398 89
imp 6399 89
imp 261 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
* 629 1
= 6409 2992
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
= 1540 629
imp 6415 89
all 6416
imp 6417 89
= 1 629
imp 1545 6419
imp 871 6420
all 6421
imp 6422 89
imp 6418 6423
imp 6424 89
= 1540 800
imp 6426 89
all 6427
imp 6428 89
= 1 800
imp 1545 6430
imp 1969 6431
all 6432
imp 6433 89
imp 6429 6434
imp 6435 89
* 800 1
= 6437 5988
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
= 184 2524
imp 6443 89
all 6444
imp 6445 89
= 59 6167
imp 6447 89
all 6448
imp 6449 89
imp 6450 291
all 6451
imp 6452 311
imp 6452 89
imp 6454 325
imp 6455 89
imp 6453 6456
imp 6457 89
imp 280 6458
imp 6446 6459
all 6460
all 6461
s 2975
* 6463 5
s 6464
= 3324 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 479
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
imp 6478 89
imp 6462 6479
imp 6480 89
imp 6481 89
imp 261 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
= 208 629
+ 2912 1
= 6492 6191
imp 6493 89
all 6494
imp 6495 89
+ 6196 2911
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 89
imp 6184 6505
imp 6506 89
imp 6507 89
imp 261 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6491 6516
imp 6490 6517
imp 6442 6518
imp 6436 6519
= 1540 833
imp 6521 89
all 6522
imp 6523 89
= 1 833
imp 1545 6525
imp 2571 6526
all 6527
imp 6528 89
imp 6524 6529
imp 6530 89
* 833 1
= 6532 2970
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
= 184 6167
imp 6538 89
all 6539
imp 6540 89
= 59 6250
imp 6542 89
all 6543
imp 6544 89
imp 6545 291
all 6546
imp 6547 311
imp 6547 89
imp 6549 325
imp 6550 89
imp 6548 6551
imp 6552 89
imp 280 6553
imp 6541 6554
all 6555
all 6556
s 2364
* 6558 5
s 6559
= 672 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 142
= 17 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
imp 6573 89
imp 6557 6574
imp 6575 89
imp 6576 89
imp 261 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
= 208 800
= 2910 6270
imp 6587 89
all 6588
imp 6589 89
+ 6275 2908
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 89
imp 6267 6599
imp 6600 89
imp 6601 89
imp 261 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6586 6610
imp 6585 6611
imp 6537 6612
imp 6531 6613
all 6614
= 1540 2363
imp 6616 89
all 6617
imp 6618 89
= 1 2363
imp 1545 6620
imp 3385 6621
all 6622
imp 6623 89
imp 6619 6624
imp 6625 89
* 2363 1
= 6627 127
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
= 208 833
* 6249 629
= 184 6634
imp 6635 89
all 6636
imp 6637 89
* 6323 800
= 59 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 291
all 6644
imp 6645 311
imp 6645 89
imp 6647 325
imp 6648 89
imp 6646 6649
imp 6650 89
imp 280 6651
imp 6638 6652
all 6653
all 6654
* 3553 479
s 6656
* 6657 5
s 6658
= 2910 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 2908
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 89
imp 6655 6673
imp 6674 89
imp 6675 89
imp 261 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6633 6684
imp 2969 6685
imp 6632 6686
imp 6626 6687
all 6688
all 6689
spec 3061 281 3291
spec 6690 6038 6691
spec 6615 5 6692
spec 6520 1 6693
mp 6425 6694 3291
mp 6414 6695 3291
mp 6408 6696 3291
refl 281
law 6698
subst 6419 281 208 3291 6699
mp 6373 6697 6700
mp 6162 6372 6701
= 3497 3907
imp 6703 89
all 6704
imp 6705 89
+ 3912 281
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 3905 6715
imp 6716 89
imp 6717 89
imp 261 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
* 2992 142
* 5988 479
= 6728 1
* 479 281
* 142 6730
* 629 2992
= 1 6732
= 6732 1
* 281 6185
* 629 6730
= 6736 1
* 142 2992
* 479 5988
= 6739 1234
* 1 629
= 6409 6741
spec 66 281 3291
spec 6742 479 6743
refl 6738
law 6745
subst 6740 2992 6730 6744 6746
* 142 281
* 6748 479
* 2900 1
* 479 6409
= 6750 6751
* 1389 1
* 281 59
= 6753 6754
all 6755
spec 86 142 3291
spec 6756 281 6757
spec 6752 479 6758
* 281 142
* 6760 479
* 2381 281
* 1 281
= 6762 6763
spec 6742 142 6743
refl 6761
law 6766
subst 6764 6760 6748 6765 6767
= 1 6762
* 2381 1
* 629 1234
= 6770 6771
* 800 5
* 6773 1
* 800 59
= 6774 6775
all 6776
spec 86 281 3291
spec 6777 142 6778
spec 6772 479 6779
subst 6769 6761 6735 6780 6767
subst 6737 6761 6749 6768 6781
subst 6737 6749 6738 6759 6782
subst 6737 6738 6731 6747 6783
= 6732 6409
= 1391 6763
spec 66 479 3291
spec 6786 142 6787
refl 6368
law 6789
subst 6785 6038 6185 6788 6790
subst 6734 6735 6731 6784 6791
subst 6733 6368 6731 6792 6790
* 6730 142
* 281 629
* 6795 479
= 6796 1
* 479 6748
* 281 2900
= 6799 1
* 6185 281
* 6730 1
* 479 1391
= 6802 6803
spec 6756 479 6757
spec 6804 281 6805
* 6038 281
* 2992 629
= 6808 6741
refl 6807
law 6810
subst 6809 6038 6185 6788 6811
= 1 6808
* 2992 1
* 281 1234
= 6814 6815
* 629 5
* 6817 1
* 629 59
= 6818 6819
all 6820
spec 86 479 3291
spec 6821 142 6822
spec 6816 281 6823
subst 6813 6807 6798 6824 6811
subst 6800 6807 6801 6812 6825
subst 6800 6801 6731 6806 6826
* 479 6760
* 281 2381
= 6829 1391
refl 6828
law 6831
subst 6830 6760 6748 6765 6832
* 6795 1
* 281 6409
= 6834 6835
spec 6821 281 6822
spec 6836 142 6837
subst 6797 6828 6798 6833 6838
subst 6797 6798 6731 6827 6839
= 6728 5815
refl 6727
law 6842
subst 6841 2992 6730 6744 6843
subst 6729 6794 6731 6840 6844
subst 6729 6731 6368 6793 6845
subst 6726 6727 6368 6846 3291
mp 6138 6702 6847
* 1 17
= 70 6849
spec 66 5 3291
spec 6850 1 6851
= 1147 17
imp 6853 89
all 6854
imp 6855 89
= 1234 163
imp 6857 89
all 6858
imp 6859 89
imp 4867 6860
= 1391 17
imp 6862 89
all 6863
imp 6864 89
= 1391 69
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
all 6870
spec 379 127 3291
spec 6871 5 6872
spec 6861 1 6873
= 3497 3326
imp 6875 89
all 6876
imp 6877 89
+ 3331 281
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 3323 6887
imp 6888 89
imp 6889 89
imp 261 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
+ 2058 1
= 6899 3399
imp 6900 89
all 6901
imp 6902 89
+ 3404 629
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 3397 6912
imp 6913 89
imp 6914 89
imp 261 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 775 6465
imp 6924 89
all 6925
imp 6926 89
+ 6470 127
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 6462 6936
imp 6937 89
imp 6938 89
imp 261 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 6087
imp 6923 6948
= 775 6560
imp 6950 89
all 6951
imp 6952 89
+ 6565 127
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 6557 6962
imp 6963 89
imp 6964 89
imp 261 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 1141
imp 3597 6974
all 6975
* 3625 629
= 184 6977
imp 6978 89
all 6979
imp 6980 89
* 6249 800
= 59 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 291
all 6987
imp 6988 311
imp 6988 89
imp 6990 325
imp 6991 89
imp 6989 6992
imp 6993 89
imp 280 6994
imp 6981 6995
all 6996
all 6997
* 2523 479
s 6999
* 7000 5
s 7001
= 775 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 127
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
imp 7015 89
imp 6998 7016
imp 7017 89
imp 7018 89
imp 261 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 1141
imp 2969 7028
all 7029
all 7030
spec 7031 142 3291
spec 6976 127 7032
spec 6949 5 7033
mp 6898 7034 3291
mp 6408 7035 3291
mp 6856 6874 7036
subst 6087 59 64 6852 7037
subst 6087 64 17 6848 7038
mp 2156 3291 7039
intro 7040
gen 7041
mp 6046 6083 7042
intro 7043
dne 7044
mp 372 3291 7045
intro 7046
= 184 6188
imp 7048 89
all 7049
imp 7050 89
= 59 6088
imp 7052 89
all 7053
imp 7054 89
imp 7055 291
all 7056
imp 7057 311
imp 7057 89
imp 7059 325
imp 7060 89
imp 7058 7061
imp 7062 89
imp 280 7063
imp 7051 7064
all 7065
all 7066
* 800 5988
s 7068
* 7069 5
s 7070
= 672 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 142
= 17 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
imp 7084 89
imp 7067 7085
imp 7086 89
imp 7087 89
imp 261 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
* 800 127
s 7097
+ 7098 1
= 7099 7071
imp 7100 89
all 7101
imp 7102 89
+ 7076 7097
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 89
imp 7067 7112
imp 7113 89
imp 7114 89
imp 261 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
* 833 142
s 7124
+ 7125 1
= 7126 6113
imp 7127 89
all 7128
imp 7129 89
+ 6118 7124
= 17 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7130 7136
imp 7137 89
imp 7138 89
imp 6109 7139
imp 7140 89
imp 7141 89
imp 261 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
= 775 6113
imp 7151 89
all 7152
imp 7153 89
+ 6118 127
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7154 7160
imp 7161 89
imp 7162 89
imp 6109 7163
imp 7164 89
imp 7165 89
imp 261 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
= 1389 1
imp 7174 7175
imp 7150 7176
= 672 6191
imp 7178 89
all 7179
imp 7180 89
+ 6196 142
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7181 7187
imp 7188 89
imp 7189 89
imp 6184 7190
imp 7191 89
imp 7192 89
imp 261 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 6240 119
imp 7201 7202
all 7203
imp 1965 6264
all 7205
all 7206
imp 7207 2040
imp 7208 89
imp 7209 89
imp 261 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7207 1997
imp 7219 89
imp 7220 89
imp 261 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 119
imp 7218 7230
all 7231
all 7232
* 479 1173
spec 2056 7234 3291
spec 7233 7234 7235
spec 7204 1234 7236
spec 7177 5 7237
imp 7051 2377
all 7239
all 7240
imp 7241 7112
imp 7242 89
imp 7243 89
imp 261 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 6092 2537
all 7253
all 7254
imp 7255 7163
imp 7256 89
imp 7257 89
imp 261 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 7174
imp 793 6459
all 7268
all 7269
imp 7270 884
imp 7271 89
imp 7272 89
imp 261 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 793 6181
all 7282
all 7283
imp 7284 884
imp 7285 89
imp 7286 89
imp 261 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7281 7295
all 7296
= 6409 5
imp 7298 89
all 7299
imp 7300 89
imp 793 6995
all 7302
all 7303
imp 7304 884
imp 7305 89
imp 7306 89
imp 261 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 895 7315
all 7316
all 7317
imp 7301 7318
spec 3081 479 3291
spec 7319 1173 7320
mp 6042 7321 3291
spec 7297 7234 7322
spec 7267 1234 7323
* 479 2364
= 184 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 2537
all 7330
all 7331
* 127 2970
s 7333
* 7334 5
s 7335
= 2910 7336
imp 7337 89
all 7338
imp 7339 89
* 1 7336
+ 7341 2908
= 17 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7340 7347
imp 7348 89
imp 7349 89
imp 7332 7350
imp 7351 89
imp 7352 89
imp 261 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
= 775 6383
imp 7362 89
all 7363
imp 7364 89
+ 6388 127
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 6380 7374
imp 7375 89
imp 7376 89
imp 261 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
* 479 2524
= 184 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 6459
all 7391
all 7392
* 127 2975
s 7394
* 7395 5
s 7396
= 2910 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 2908
= 17 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
imp 7410 89
imp 7393 7411
imp 7412 89
imp 7413 89
imp 261 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
all 7422
imp 7385 7423
spec 2942 1173 3291
spec 7424 1 7425
mp 6016 7426 3291
spec 7361 479 7427
mp 7252 7324 7428
mp 7123 7238 7429
* 6038 127
= 6727 1
* 127 6185
= 1 6368
= 6368 1
* 479 2908
= 6735 1
* 127 6038
= 6738 1147
refl 7438
law 7440
subst 7439 6038 6185 6788 7441
* 2911 142
* 6748 1
* 142 1391
= 7444 7445
* 1231 1
* 479 59
= 7447 7448
all 7449
spec 86 127 3291
spec 7450 479 7451
spec 7446 142 7452
* 479 127
* 7454 142
= 6761 5815
spec 6786 127 6787
refl 7455
law 7458
subst 7456 7454 2911 7457 7459
= 1 6761
* 6760 1
* 281 1147
= 7462 7463
spec 6821 127 6822
spec 7464 142 7465
subst 7461 7455 7436 7466 7459
subst 7437 7455 7443 7460 7467
subst 7437 7443 7438 7453 7468
subst 7437 7438 7433 7442 7469
= 6368 1391
spec 5816 127 5817
refl 7234
law 7473
subst 7471 1173 2908 7472 7474
subst 7435 7436 7433 7470 7475
subst 7434 7234 7433 7476 7474
* 6185 127
= 6794 1
* 142 2911
= 6798 1
* 2908 479
* 6185 1
* 142 1234
= 7483 7484
spec 7450 142 7451
spec 7485 479 7486
* 1173 479
= 6807 6763
refl 7488
law 7490
subst 7489 1173 2908 7472 7491
= 1 6807
* 6038 1
* 479 1147
= 7494 7495
spec 6756 127 6757
spec 7496 479 7497
subst 7493 7488 7480 7498 7491
subst 7481 7488 7482 7492 7499
subst 7481 7482 7433 7487 7500
* 142 7454
= 6828 1234
refl 7502
law 7504
subst 7503 7454 2911 7457 7505
spec 6804 127 6805
subst 7479 7502 7480 7506 7507
subst 7479 7480 7433 7501 7508
= 6727 5813
refl 7431
law 7511
subst 7510 6038 6185 6788 7512
subst 7432 7478 7433 7509 7513
subst 7432 7433 7234 7477 7514
subst 5812 7431 7234 7515 3291
mp 7096 7430 7516
= 1 1389
spec 6786 1 6787
refl 1234
law 7520
subst 7518 1234 5815 7519 7521
= 1147 69
imp 7523 89
all 7524
imp 7525 89
imp 6856 7526
= 1234 17
imp 7528 89
all 7529
imp 7530 89
= 1234 69
imp 7532 89
all 7533
imp 7534 89
imp 7531 7535
all 7536
spec 379 17 3291
spec 7537 1 7538
spec 7527 479 7539
imp 7385 1853
imp 6898 7541
imp 6947 1141
imp 3424 7543
all 7544
* 3553 629
= 184 7546
imp 7547 89
all 7548
imp 7549 89
* 3625 800
= 59 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 291
all 7556
imp 7557 311
imp 7557 89
imp 7559 325
imp 7560 89
imp 7558 7561
imp 7562 89
imp 280 7563
imp 7550 7564
all 7565
all 7566
* 2363 479
s 7568
* 7569 5
s 7570
= 775 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 127
= 17 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 7584 89
imp 7567 7585
imp 7586 89
imp 7587 89
imp 261 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 1141
imp 2969 7597
all 7598
all 7599
spec 7600 127 3291
spec 7545 17 7601
spec 7542 1 7602
mp 4653 7603 3291
mp 6016 7604 3291
mp 1118 7540 7605
subst 1853 5815 1234 7522 7606
subst 1853 1234 5 7517 7607
mp 372 3291 7608
intro 7609
mp 6043 7047 7610
intro 7611
dne 7612
mp 372 3291 7613
intro 7614
gen 7615
mp 6018 6037 7616
intro 7617
dne 7618
intro 7619
intro 7620
gen 7621
gen 7622
gen 7623
subst 3112 59 17 3291 7624
intro 7625
imp 1013 3112
spec 7627 1 3291
= 7 163
imp 7629 89
all 7630
imp 7631 89
imp 207 7632
imp 2356 7633
spec 1917 5 3291
spec 7634 1 7635
mp 1748 7636 3291
mp 207 7637 3291
subst 201 59 17 3291 7638
mp 534 7628 7639
mp 3112 7626 7640
intro 7641
spec 1575 1 3291
spec 1574 17 7643
= 64 17
spec 287 5 3291
= 1 69
refl 59
law 7648
subst 7647 59 64 6852 7649
subst 6242 59 17 3291 7650
mp 7645 7646 7651
intro 7652
mp 289 7644 7653
mp 2237 7654 3291
mp 207 7642 7655
mp 5980 3291 7656
intro 7657
gen 7658
mp 397 3291 7659
intro 7660
dne 7661
intro 7662
mp 398 3291 3291
intro 7664
intro 7665
mp 1769 3291 7666
intro 7667
dne 7668
mp 398 7663 7669
intro 7670
mp 1769 3291 5013
intro 7672
dne 7673
mp 1551 7671 7674
intro 7675
mp 1770 7676 3291
mp 5924 3291 7677
intro 7678
gen 7679
mp 1772 5895 7680
intro 7681
dne 7682
mp 3112 3291 7683
intro 7684
imp 3375 1189
imp 4653 7686
imp 3448 119
imp 4686 7688
all 7689
imp 1965 3394
all 7691
all 7692
imp 7693 2040
imp 7694 89
imp 7695 89
imp 261 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7693 1997
imp 7705 89
imp 7706 89
imp 261 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 119
imp 7704 7716
all 7717
all 7718
spec 2056 17 3291
spec 7719 17 7720
spec 7690 5 7721
spec 7687 1 7722
mp 2969 7723 3291
* 51 17
spec 56 17 3291
subst 4043 7725 17 7726 3291
mp 3138 7724 7727
subst 1118 5 1 7728 4623
intro 7729
intro 7730
gen 7731
gen 7732
gen 7733
subst 3112 51 1 5557 7734
mp 3112 3291 7735
intro 7736
mp 1545 7685 7737
intro 7738
dne 7739
mp 3112 3291 7740
intro 7741
spec 3106 1 3291
* 0 17
spec 49 17 3291
subst 4043 7744 0 7745 3291
mp 3105 7743 7746
subst 1080 1 0 7747 3790
spec 102 5 3291
subst 1118 0 1 7748 7749
intro 7750
intro 7751
gen 7752
gen 7753
gen 7754
subst 3112 0 1 3934 7755
mp 3112 3291 7756
intro 7757
mp 207 7742 7758
intro 7759
dne 7760
intro 7761
imp 136 201
imp 850 7763
spec 5882 5 5883
spec 7764 17 7765
mp 494 7766 3291
= 775 6
imp 7768 89
all 7769
imp 7770 89
imp 7771 136
spec 382 5 3291
spec 7772 17 7773
mp 696 7774 3291
mp 490 7767 7775
mp 534 7628 7776
intro 7777
gen 7778
mp 5842 7762 7779
intro 7780
gen 7781
intro 7782
gen 7783
mp 5861 5893 7784
mp 5843 5858 7785
mp 3113 5840 7786
intro 7787
imp 3094 334
imp 7789 89
imp 7790 89
imp 261 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
= 672 248
imp 7800 89
all 7801
imp 7802 89
+ 253 142
= 17 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7811 89
imp 3094 7812
imp 7813 89
imp 7814 89
imp 261 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 3105 119
imp 7823 7824
all 7825
imp 1965 3091
all 7827
all 7828
imp 7829 2040
imp 7830 89
imp 7831 89
imp 261 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7829 1997
imp 7841 89
imp 7842 89
imp 261 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 119
imp 7840 7852
all 7853
all 7854
spec 2056 0 3291
spec 7855 0 7856
spec 7826 1 7857
spec 7825 0 7858
mp 3105 7859 3291
mp 7799 7860 3935
intro 7861
gen 7862
mp 3107 7788 7863
intro 7864
imp 903 2988
all 7866
all 7867
imp 7868 923
imp 7869 89
imp 7870 89
imp 261 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 934 7879
all 7880
imp 3078 7881
all 7882
= 59 2970
imp 7884 89
all 7885
imp 7886 89
imp 7887 291
all 7888
imp 7889 311
imp 7889 89
imp 7891 325
imp 7892 89
imp 7890 7893
imp 7894 89
imp 280 7895
imp 265 7896
all 7897
all 7898
imp 7899 1947
imp 7900 89
imp 7901 89
imp 261 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 1958 7910
all 7911
ind 3078
imp 265 2988
all 7914
all 7915
imp 7916 1947
imp 7917 89
imp 7918 89
imp 261 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 1934 334
imp 7928 89
imp 7929 89
imp 261 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 265 880
all 7939
all 7940
imp 7941 334
imp 7942 89
imp 7943 89
imp 261 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7941 1947
imp 7953 89
imp 7954 89
imp 261 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 3895
imp 7952 7964
imp 265 1978
all 7966
all 7967
imp 7968 7812
imp 7969 89
imp 7970 89
imp 261 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7968 1947
imp 7980 89
imp 7981 89
imp 261 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 119
imp 7979 7991
all 7992
imp 2583 2040
imp 7994 89
imp 7995 89
imp 261 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 2594 119
imp 8004 8005
all 8006
all 8007
spec 2056 5 3291
spec 8008 0 8009
spec 7993 0 8010
spec 7965 1 8011
spec 345 5 3291
mp 7938 8012 8013
mp 1958 8014 3291
spec 345 69 3291
subst 7927 0 1 8015 8016
intro 8017
gen 8018
mp 7912 7913 8019
imp 2008 89
all 8021
imp 793 2580
all 8023
all 8024
imp 8025 884
imp 8026 89
imp 8027 89
imp 261 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
spec 974 17 3291
spec 8039 5 8040
imp 2062 2377
all 8042
all 8043
= 672 2068
imp 8045 89
all 8046
imp 8047 89
+ 2073 142
= 17 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 8056 89
imp 8044 8057
imp 8058 89
imp 8059 89
imp 261 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 1965 2377
all 8069
all 8070
imp 8071 1997
imp 8072 89
imp 8073 89
imp 261 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 2633 2750
imp 8083 89
imp 8084 89
imp 261 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 2065 8057
imp 8094 89
imp 8095 89
imp 261 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 2597 2556
imp 8105 89
imp 8106 89
imp 261 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 483 290
imp 285 8116
all 8117
imp 8118 2094
imp 8118 89
imp 8120 1080
imp 8121 89
imp 8119 8122
imp 8123 89
imp 2761 8124
imp 8115 8125
imp 3320 3394
all 8127
all 8128
imp 8129 4675
imp 8130 89
imp 8131 89
imp 261 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
= 184 3570
imp 8141 89
all 8142
imp 8143 89
imp 8144 3394
all 8145
all 8146
s 2058
* 8148 5
s 8149
= 775 8150
imp 8151 89
all 8152
imp 8153 89
* 1 8150
+ 8155 127
= 17 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
imp 8163 89
imp 8147 8164
imp 8165 89
imp 8166 89
imp 261 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 285 290
imp 1922 8176
all 8177
imp 8178 2094
imp 8178 89
imp 8180 1080
imp 8181 89
imp 8179 8182
imp 8183 89
imp 8175 8184
imp 8140 8185
all 8186
imp 2062 3566
all 8188
all 8189
imp 8190 2082
imp 8191 89
imp 8192 89
imp 261 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 871 2009
all 8202
imp 8203 2094
imp 8203 89
imp 8205 1080
imp 8206 89
imp 8204 8207
imp 8208 89
imp 8201 8209
imp 3732 8210
all 8211
all 8212
spec 2104 127 3291
spec 8213 17 8214
spec 8187 1 8215
spec 8126 5 8216
mp 2008 8217 3291
mp 8104 8218 3291
mp 2014 3291 3291
intro 8220
intro 8221
mp 2016 8219 8222
intro 8223
dne 8224
mp 2013 8225 3291
subst 1060 5 1 8226 3821
= 59 2992
imp 8228 89
all 8229
imp 8230 89
imp 8231 2009
all 8232
imp 8233 89
imp 2540 3364
imp 8235 89
imp 8236 89
imp 261 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
= 59 5988
imp 8246 89
all 8247
imp 8248 89
imp 8249 8116
all 8250
imp 8251 89
imp 8252 8093
imp 8245 8253
imp 903 6459
all 8255
all 8256
imp 8257 923
imp 8258 89
imp 8259 89
imp 261 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 7891 8268
imp 7281 8269
all 8270
spec 938 1173 3291
spec 8271 17 8272
spec 8254 1 8273
mp 8082 8274 3291
= 1147 6038
imp 8276 89
all 8277
imp 8278 89
= 1234 2992
imp 8280 89
all 8281
imp 8282 89
imp 8249 2106
all 8284
imp 285 2106
all 8286
imp 8285 8287
imp 8283 8288
imp 1922 2106
all 8290
imp 2108 8291
imp 6865 8292
all 8293
spec 2114 127 3291
spec 8294 1173 8295
spec 8289 17 8296
= 2908 1173
spec 8277 142 3291
= 1 6038
refl 1173
law 8301
subst 8300 1173 2908 7472 8302
mp 8298 8299 8303
intro 8304
mp 8279 8297 8305
mp 8233 8306 3291
mp 2011 3291 8307
intro 8308
mp 8234 8275 8309
subst 8093 1 5 8227 8310
mp 8068 3291 8311
intro 8312
mp 2012 3291 3291
intro 8314
intro 8315
mp 2016 8219 8316
intro 8317
dne 8318
mp 2011 8319 3291
subst 1060 5 208 8320 3821
= 941 2636
imp 8322 89
all 8323
imp 8324 89
+ 2641 413
= 17 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8325 8331
imp 8332 89
imp 8333 89
imp 2633 8334
imp 8335 89
imp 8336 89
imp 261 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8251 8345
imp 8245 8346
imp 8257 954
imp 8348 89
imp 8349 89
imp 261 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 7889 8358
imp 7281 8359
all 8360
spec 969 1173 3291
spec 8361 17 8362
spec 8347 1 8363
mp 8082 8364 3291
imp 285 2009
all 8366
imp 8367 2013
imp 8368 89
imp 8233 8369
imp 8369 8233
imp 8371 89
imp 8370 8372
imp 8287 89
imp 8291 8374
imp 8375 89
imp 8285 8376
imp 8376 8285
imp 8378 89
imp 8377 8379
imp 8380 89
= 59 7097
imp 8382 89
all 8383
imp 8384 89
imp 8385 2106
all 8386
imp 871 2106
all 8388
imp 8389 2336
imp 8390 89
imp 8387 8391
imp 8391 8387
imp 8393 89
imp 8392 8394
imp 8395 89
all 8396
spec 2345 142 3291
spec 8397 127 8398
spec 8381 17 8399
mp 8371 3291 3291
intro 8401
intro 8402
mp 8373 8400 8403
intro 8404
dne 8405
= 1234 142
imp 8407 89
all 8408
imp 8409 89
= 1391 479
imp 8411 89
all 8412
imp 8413 89
imp 8287 8291
imp 8414 8415
= 6409 17
imp 8417 89
all 8418
imp 8419 89
imp 2108 8389
imp 8420 8421
all 8422
spec 2114 142 3291
spec 8423 127 8424
spec 8416 17 8425
mp 8410 8426 3291
mp 2011 8427 3291
mp 8367 3291 8428
mp 2011 8429 3291
intro 8430
mp 8369 8406 8431
mp 8233 8365 8432
subst 8093 208 5 8321 8433
mp 8068 3291 8434
intro 8435
mp 2013 8313 8436
intro 8437
dne 8438
intro 8439
imp 2597 3364
imp 8441 89
imp 8442 89
imp 261 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 8245
spec 8452 1 3291
mp 2008 8453 3291
mp 8082 8440 8454
mp 8068 3291 8455
intro 8456
gen 8457
mp 8022 8041 8458
intro 8459
dne 8460
intro 8461
gen 8462
intro 8463
gen 8464
mp 7883 8020 8465
intro 8466
gen 8467
gen 8468
mp 3082 7865 8469
intro 8470
= 6187 5991
imp 8472 89
all 8473
imp 8474 89
+ 5996 6185
= 17 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8475 8481
imp 8482 89
imp 8483 89
imp 5987 8484
imp 8485 89
imp 8486 89
imp 261 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
+ 6241 17
= 42 8496
+ 2270 1
= 8 8498
= 5 2270
imp 8499 8500
spec 40 1 3291
spec 39 6241 8502
spec 8501 17 8503
= 1292 1
* 1 127
+ 2270 127
= 8506 8507
= 1 183
refl 6
law 8510
subst 8509 6 142 3291 8511
refl 142
law 8513
subst 4857 142 6 8512 8514
= 266 1
* 5158 17
+ 51 17
* 8518 127
= 8519 1
+ 17 6241
+ 1 127
= 128 8522
spec 15 17 3291
spec 8523 6241 8524
+ 7725 6241
* 51 127
+ 8527 2270
+ 1 2270
= 8528 8529
refl 8526
law 8531
subst 8530 7725 17 7726 8532
* 8518 1
+ 55 70
= 8534 8535
spec 5272 5 5273
spec 8536 17 8537
subst 8520 8526 8521 8533 8538
subst 8520 8521 8496 8525 8539
= 266 8506
= 183 1
= 25 42
spec 15 5 3291
spec 8543 51 8544
+ 17 51
= 1 8546
= 8546 1
+ 17 0
s 8549
= 8550 208
add0 5
law 8552
refl 4958
law 8554
subst 8551 4957 5 8553 8555
addS 5 0
law 8557
subst 8548 4958 6 8556 8558
refl 4952
law 8560
subst 8547 4952 6 8559 8561
subst 8542 4952 5158 8545 8562
* 6 17
refl 8564
law 8565
subst 8541 6 5158 8563 8566
subst 8516 8517 8496 8540 8567
subst 8508 6 142 8515 8568
imp 8410 89
imp 6069 89
imp 8414 89
= 8522 7454
imp 7385 8573
imp 6898 8574
imp 8572 8575
imp 8571 8576
= 6409 281
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
= 13 1389
imp 6947 8583
imp 3424 8584
imp 8582 8585
imp 6425 8586
all 8587
= 6437 127
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
= 13 6817
imp 7596 8594
imp 2969 8595
imp 8593 8596
imp 6436 8597
all 8598
all 8599
spec 3028 142 3291
spec 8600 127 8601
spec 8588 17 8602
spec 8577 1 8603
mp 4863 8604 3291
mp 8570 8605 3291
mp 4653 8606 3291
mp 6016 8607 3291
subst 8505 161 8496 8569 8608
mp 8497 8504 8609
subst 7385 1 6241 8610 3291
mp 8495 3291 8611
intro 8612
gen 8613
mp 6018 6037 8614
intro 8615
dne 8616
intro 8617
intro 8618
intro 8619
intro 8620
gen 8621
gen 8622
gen 8623
gen 8624
mp 3062 8471 8625
intro 8626
imp 2974 880
all 8628
all 8629
s 6760
+ 8631 1
= 8632 2995
imp 8633 89
all 8634
imp 8635 89
+ 3000 6760
= 17 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
imp 8644 89
imp 8630 8645
imp 8646 89
imp 8647 89
imp 261 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
+ 127 142
s 8657
+ 8658 1
= 8659 2995
imp 8660 89
all 8661
imp 8662 89
+ 3000 8657
= 17 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
imp 8671 89
imp 8630 8672
imp 8673 89
imp 8674 89
imp 261 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 5984 1978
all 8684
all 8685
+ 142 479
s 8687
+ 8688 1
= 8689 5991
imp 8690 89
all 8691
imp 8692 89
+ 5996 8687
= 17 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
imp 8701 89
imp 8686 8702
imp 8703 89
imp 8704 89
imp 261 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8686 6005
imp 8714 89
imp 8715 89
imp 261 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
+ 5 17
= 8725 1
imp 8724 8726
imp 8713 8727
imp 6377 2580
all 8729
all 8730
imp 8731 6397
imp 8732 89
imp 8733 89
imp 261 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8731 7374
imp 8743 89
imp 8744 89
imp 261 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 119
imp 8742 8754
all 8755
spec 7719 463 7720
spec 8756 13 8757
spec 8728 163 8758
= 672 5991
imp 8760 89
all 8761
imp 8762 89
+ 5996 142
= 17 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8763 8769
imp 8770 89
imp 8771 89
imp 5987 8772
imp 8773 89
imp 8774 89
imp 261 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
= 2415 5991
imp 8784 89
all 8785
imp 8786 89
+ 5996 2413
= 17 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
imp 8795 89
imp 8686 8796
imp 8797 89
imp 8798 89
imp 261 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 3375 8807
imp 8783 8808
= 2415 6383
imp 8810 89
all 8811
imp 8812 89
+ 6388 2413
= 17 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8813 8819
imp 8820 89
imp 8821 89
imp 8731 8822
imp 8823 89
imp 8824 89
imp 261 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 3448 8833
imp 6408 8834
all 8835
* 2523 629
= 184 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 6459
all 8842
all 8843
* 833 479
s 8845
* 8846 5
s 8847
= 672 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 142
= 17 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8852 8859
imp 8860 89
imp 8861 89
imp 8844 8862
imp 8863 89
imp 8864 89
imp 261 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8841 3394
all 8874
all 8875
= 2415 8848
imp 8877 89
all 8878
imp 8879 89
+ 8853 2413
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 89
imp 8876 8889
imp 8890 89
imp 8891 89
imp 261 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 7715 8900
imp 8873 8901
all 8902
all 8903
imp 6087 89
* 3625 833
= 59 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 291
all 8911
imp 8912 311
imp 8912 89
imp 8914 325
imp 8915 89
imp 8913 8916
imp 8917 89
imp 280 8918
imp 7550 8919
all 8920
all 8921
= 672 7571
imp 8923 89
all 8924
imp 8925 89
+ 7576 142
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
imp 8934 89
imp 8922 8935
imp 8936 89
imp 8937 89
imp 261 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 7550 1978
all 8947
all 8948
= 2415 7571
imp 8950 89
all 8951
imp 8952 89
+ 7576 2413
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 89
imp 8949 8962
imp 8963 89
imp 8964 89
imp 261 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 2008 8973
imp 8946 8974
all 8975
all 8976
all 8977
imp 8905 8978
imp 4863 8979
spec 2805 127 3291
spec 8980 17 8981
mp 2954 8982 3291
mp 2955 8983 3291
spec 8904 17 8984
spec 8836 1 8985
spec 8809 5 8986
mp 3020 8987 3291
mp 2969 8988 3291
mp 8683 8759 8989
* 479 800
= 184 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 1978
all 8996
all 8997
* 127 281
s 8999
* 9000 5
s 9001
= 6492 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 2911
= 17 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
imp 9015 89
imp 8998 9016
imp 9017 89
imp 9018 89
imp 261 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 5633 2580
all 9028
all 9029
= 2910 5654
imp 9031 89
all 9032
imp 9033 89
+ 5659 2908
= 17 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 9042 89
imp 9030 9043
imp 9044 89
imp 9045 89
imp 261 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
all 9054
imp 3375 9055
spec 2942 17 3291
spec 9056 5 9057
mp 2969 9058 3291
spec 9027 127 9059
mp 8656 8990 9060
intro 9061
intro 9062
intro 9063
intro 9064
gen 9065
gen 9066
gen 9067
gen 9068
mp 3029 8627 9069
intro 9070
* 673 629
= 184 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 880
all 9077
all 9078
+ 539 1
* 499 5
s 9081
= 9080 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 538
= 17 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
imp 9095 89
imp 9079 9096
imp 9097 89
imp 9098 89
imp 261 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 2939 9107
all 9108
* 0 281
= 184 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 1931
all 9115
all 9116
* 0 127
s 9118
+ 9119 1
* 0 142
s 9121
* 9122 5
s 9123
= 9120 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 9118
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9117 9138
imp 9139 89
imp 9140 89
imp 261 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
ind 2939
imp 622 880
all 9151
all 9152
+ 9122 1
= 9154 3907
imp 9155 89
all 9156
imp 9157 89
+ 3912 9121
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9158 9164
imp 9165 89
imp 9166 89
imp 9153 9167
imp 9168 89
imp 9169 89
imp 261 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
= 1 7744
spec 49 5 3291
refl 1340
law 9181
subst 9179 1340 0 9180 9182
= 1 1340
spec 49 1 3291
refl 48
law 9186
subst 9184 48 0 9185 9187
subst 7963 0 48 9188 8013
subst 9178 0 1340 9183 9189
mp 9149 9150 9190
imp 622 1978
all 9192
all 9193
* 671 479
s 9195
+ 9196 1
= 9197 3907
imp 9198 89
all 9199
imp 9200 89
+ 3912 9195
= 17 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9201 9207
imp 9208 89
imp 9209 89
imp 9194 9210
imp 9211 89
imp 9212 89
imp 261 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
+ 17 6849
* 208 17
* 5 127
+ 127 9224
= 9225 1
+ 6849 17
* 6 127
= 1 9228
= 9228 1
* 246 17
* 5158 127
= 9232 1
spec 8523 6849 8524
+ 7725 6849
+ 8527 9224
+ 1 9224
= 9236 9237
refl 9235
law 9239
subst 9238 7725 17 7726 9240
spec 5272 1 5273
spec 5271 17 9242
subst 9233 9235 9222 9241 9243
subst 9233 9222 9227 9234 9244
= 9228 8506
refl 9223
law 9247
subst 9246 208 246 4971 9248
subst 9230 9231 9227 9245 9249
subst 9229 9223 9227 9250 9248
subst 9226 9227 9223 9251 9234
* 281 800
+ 800 9253
= 184 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 1978
all 9259
all 9260
+ 281 6748
s 9262
* 9263 5
s 9264
= 775 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 127
= 17 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 89
imp 9261 9279
imp 9280 89
imp 9281 89
imp 261 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
+ 5 64
* 208 5
= 8521 1
+ 64 5
= 1 8564
= 8564 1
* 246 5
= 8517 1
spec 8543 64 8544
+ 247 64
+ 1 6241
= 8526 9301
spec 56 5 3291
refl 9300
law 9304
subst 9302 247 5 9303 9305
spec 5271 5 9242
subst 9298 9300 9291 9306 9307
subst 9298 9291 9294 9299 9308
= 8564 6849
refl 9292
law 9311
subst 9310 208 246 4971 9312
subst 9296 9297 9294 9309 9313
subst 9295 9292 9294 9314 9312
subst 9293 9294 9292 9315 9299
= 184 9253
imp 9317 89
all 9318
imp 9319 89
imp 9320 1978
all 9321
all 9322
s 6748
* 9324 5
s 9325
= 775 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 127
= 17 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
imp 9339 89
imp 9323 9340
imp 9341 89
imp 9342 89
imp 261 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
= 2864 9265
imp 9352 89
all 9353
imp 9354 89
+ 9270 2862
= 17 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
imp 9363 89
imp 9261 9364
imp 9365 89
imp 9366 89
imp 261 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9351 9375
+ 833 281
= 184 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 2580
all 9382
all 9383
+ 281 127
s 9385
+ 9386 1
+ 629 142
s 9388
* 9389 5
s 9390
= 9387 9391
imp 9392 89
all 9393
imp 9394 89
* 1 9391
+ 9396 9385
= 17 9397
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 9395 9402
imp 9403 89
imp 9404 89
imp 9384 9405
imp 9406 89
imp 9407 89
imp 261 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 8036 9416
all 9417
imp 793 3394
all 9419
all 9420
imp 9421 884
imp 9422 89
imp 9423 89
imp 261 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
+ 2363 281
= 184 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 3394
all 9438
all 9439
+ 800 142
s 9441
* 9442 5
s 9443
= 2864 9444
imp 9445 89
all 9446
imp 9447 89
* 1 9444
+ 9449 2862
= 17 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9448 9455
imp 9456 89
imp 9457 89
imp 9440 9458
imp 9459 89
imp 9460 89
imp 261 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9432 9469
all 9470
all 9471
imp 3375 9472
spec 2898 17 3291
spec 9473 5 9474
mp 2969 9475 3291
spec 9418 6849 9476
spec 9376 64 9477
mp 2939 9478 3291
subst 9290 9291 9292 9316 9479
subst 9221 9222 9223 9252 9480
intro 9481
gen 9482
mp 9109 9191 9483
intro 9484
gen 9485
gen 9486
mp 2943 9071 9487
intro 9488
imp 903 1978
all 9490
all 9491
imp 9492 923
imp 9493 89
imp 9494 89
imp 261 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
+ 800 899
= 184 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 1978
all 9509
all 9510
+ 281 671
s 9512
* 9513 5
s 9514
= 2864 9515
imp 9516 89
all 9517
imp 9518 89
* 1 9515
+ 9520 2862
= 17 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9519 9526
imp 9527 89
imp 9528 89
imp 9511 9529
imp 9530 89
imp 9531 89
imp 261 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9503 9540
all 9541
imp 2895 9542
all 9543
+ 629 0
= 184 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 880
all 9550
all 9551
+ 479 0
s 9553
* 9554 5
s 9555
= 2415 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 2413
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
imp 9569 89
imp 9552 9570
imp 9571 89
imp 9572 89
imp 261 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 7963 9581
all 9582
ind 2895
+ 800 0
= 184 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 1978
all 9590
all 9591
+ 281 0
s 9593
* 9594 5
s 9595
= 2864 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 2862
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
imp 9609 89
imp 9592 9610
imp 9611 89
imp 9612 89
imp 261 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 7968 334
imp 9622 89
imp 9623 89
imp 261 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 7990 3895
imp 9632 9633
imp 265 2580
all 9635
all 9636
imp 9637 7812
imp 9638 89
imp 9639 89
imp 261 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9637 1947
imp 9649 89
imp 9650 89
imp 261 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 119
imp 9648 9660
all 9661
spec 7719 0 7720
spec 9662 0 9663
spec 9634 1 9664
spec 345 17 3291
mp 7952 9665 9666
mp 7963 9667 3291
+ 9554 1
= 9669 3907
imp 9670 89
all 9671
imp 9672 89
+ 3912 9553
= 17 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
imp 9681 89
imp 9194 9682
imp 9683 89
imp 9684 89
imp 261 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
+ 127 0
= 1 9694
add0 17
law 9696
refl 8549
law 9698
subst 9695 8549 17 9697 9699
= 1 8549
refl 4957
law 9702
subst 9701 4957 5 8553 9703
subst 3375 5 4957 9704 3291
subst 9693 17 8549 9700 9705
subst 9621 0 1 9668 9706
intro 9707
gen 9708
mp 9583 9584 9709
imp 2594 89
all 9711
imp 9432 89
all 9713
imp 9714 89
spec 974 127 3291
spec 9715 5 9716
+ 833 2058
= 184 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 2580
all 9723
all 9724
+ 2866 1
+ 629 673
s 9727
* 9728 5
s 9729
= 9726 9730
imp 9731 89
all 9732
imp 9733 89
* 1 9730
+ 9735 2865
= 17 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9734 9741
imp 9742 89
imp 9743 89
imp 9725 9744
imp 9745 89
imp 9746 89
imp 261 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
+ 833 629
= 184 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 2580
all 9761
all 9762
+ 629 479
s 9764
* 9765 5
s 9766
= 9387 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 9385
= 17 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
imp 9780 89
imp 9763 9781
imp 9782 89
imp 9783 89
imp 261 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 8367 89
+ 2363 2626
= 184 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 3394
all 9799
all 9800
+ 629 127
s 9802
+ 9803 1
s 9504
* 9805 5
s 9806
= 9804 9807
imp 9808 89
all 9809
imp 9810 89
* 1 9807
+ 9812 9802
= 17 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9811 9818
imp 9819 89
imp 9820 89
imp 9801 9821
imp 9822 89
imp 9823 89
imp 261 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 8367 209
imp 9793 119
imp 9834 89
imp 9833 9835
imp 2062 2580
all 9837
all 9838
imp 9839 8057
imp 9840 89
imp 9841 89
imp 261 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 2522 3394
all 9851
all 9852
imp 9853 2556
imp 9854 89
imp 9855 89
imp 261 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 2630 3394
all 9865
all 9866
imp 9867 2750
imp 9868 89
imp 9869 89
imp 261 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 1922 8116
all 9879
imp 9880 2094
imp 9880 89
imp 9882 1080
imp 9883 89
imp 9881 9884
imp 9885 89
imp 9878 9886
imp 9864 9887
imp 3320 3566
all 9889
all 9890
imp 9891 4675
imp 9892 89
imp 9893 89
imp 261 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 8144 3566
all 9903
all 9904
imp 9905 8164
imp 9906 89
imp 9907 89
imp 261 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 871 8176
all 9917
imp 9918 2094
imp 9918 89
imp 9920 1080
imp 9921 89
imp 9919 9922
imp 9923 89
imp 9916 9924
imp 9902 9925
all 9926
imp 2062 3638
all 9928
all 9929
imp 9930 2082
imp 9931 89
imp 9932 89
imp 261 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 1969 2009
all 9942
imp 9943 2094
imp 9943 89
imp 9945 1080
imp 9946 89
imp 9944 9947
imp 9948 89
imp 9941 9949
imp 3652 9950
all 9951
all 9952
spec 2104 142 3291
spec 9953 17 9954
spec 9927 1 9955
spec 9888 5 9956
mp 2594 9957 3291
mp 9850 9958 3291
mp 9834 3291 3291
intro 9960
intro 9961
mp 9836 9959 9962
intro 9963
dne 9964
mp 9793 9965 3291
subst 1060 5 1 9966 3821
imp 622 3394
all 9968
all 9969
+ 9389 1
= 9971 3907
imp 9972 89
all 9973
imp 9974 89
+ 3912 9388
= 17 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9975 9981
imp 9982 89
imp 9983 89
imp 9970 9984
imp 9985 89
imp 9986 89
imp 261 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
s 148
+ 142 183
= 2863 1
+ 51 1230
+ 479 413
= 1 10000
= 10000 1
+ 142 8518
+ 51 127
+ 479 10004
= 10005 1
+ 51 148
+ 51 2862
= 10008 246
+ 479 1
+ 1 479
= 10010 10011
spec 15 142 3291
spec 10012 17 10013
refl 10007
law 10015
subst 10009 148 1230 10014 10016
+ 479 246
+ 51 10010
= 10018 10019
+ 281 8
+ 281 1
+ 5 10022
= 10021 10023
all 10024
spec 34 142 3291
spec 10025 51 10026
spec 10020 17 10027
subst 10006 10007 9999 10017 10028
= 10000 10010
= 413 1
spec 8523 51 8524
+ 127 51
= 1 10033
= 10033 1
s 9694
= 10036 208
refl 8550
law 10038
subst 10037 8549 17 9697 10039
addS 17 0
law 10041
subst 10035 8550 183 10040 10042
refl 8546
law 10044
subst 10034 8546 183 10043 10045
subst 10031 8546 8518 10032 10046
refl 9997
law 10048
subst 10030 183 8518 10047 10049
subst 10002 10003 9999 10029 10050
subst 10001 9997 9999 10051 10049
+ 1230 51
+ 127 479
+ 10054 51
= 10055 1
+ 51 142
+ 17 10057
+ 127 246
+ 51 128
= 10059 10060
+ 142 8
+ 5 143
= 10062 10063
all 10064
spec 34 17 3291
spec 10065 51 10066
spec 10061 142 10067
+ 142 51
+ 17 10069
+ 479 51
+ 127 10071
= 10072 128
spec 10012 51 10013
refl 10070
law 10075
subst 10073 10069 10057 10074 10076
+ 10054 1
+ 127 10010
= 10078 10079
+ 142 5
+ 10081 1
= 10082 10062
all 10083
spec 23 17 3291
spec 10084 142 10085
spec 10080 51 10086
subst 10056 10070 10058 10077 10087
subst 10056 10058 9999 10068 10088
s 1230
= 1 10055
+ 1230 0
s 10092
+ 10054 0
s 10094
= 10095 208
add0 1230
law 10097
refl 10093
law 10099
subst 10096 10092 1230 10098 10100
addS 1230 0
law 10102
subst 10056 10093 10090 10101 10103
refl 10053
law 10105
subst 10091 10053 10090 10104 10106
= 2863 208
refl 9996
law 10109
subst 10108 148 1230 10014 10110
subst 9998 10090 10053 10107 10111
subst 9998 10053 9999 10089 10112
subst 9998 9999 9997 10052 10113
+ 2363 800
s 10115
= 184 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 3394
all 10121
all 10122
s 2854
s 10124
* 10125 5
s 10126
= 775 10127
imp 10128 89
all 10129
imp 10130 89
* 1 10127
+ 10132 127
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10131 10138
imp 10139 89
imp 10140 89
imp 10123 10141
imp 10142 89
imp 10143 89
imp 261 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
refl 128
law 10153
= 59 2865
imp 10155 89
all 10156
imp 10157 89
imp 10158 290
imp 285 10159
all 10160
imp 10161 89
= 184 10115
imp 10163 89
all 10164
imp 10165 89
imp 10166 3394
all 10167
all 10168
* 10124 5
s 10170
= 775 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 127
= 17 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
imp 10184 89
imp 10169 10185
imp 10186 89
imp 10187 89
imp 261 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
= 59 9764
imp 10197 89
all 10198
imp 10199 89
imp 10200 290
imp 1922 10201
all 10202
imp 10203 89
imp 10204 10152
imp 10196 10205
imp 793 3566
all 10207
all 10208
imp 10209 884
imp 10210 89
imp 10211 89
imp 261 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 903 3566
all 10221
all 10222
imp 10223 923
imp 10224 89
imp 10225 89
imp 261 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 875 10234
imp 10220 10235
all 10236
spec 938 142 3291
spec 10237 148 10238
spec 10206 128 10239
mp 9792 10240 3291
imp 10161 8367
imp 8367 10161
imp 10243 89
imp 10242 10244
+ 629 17
= 59 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 290
imp 1922 10251
all 10252
imp 10253 8291
imp 8291 10253
imp 10255 89
imp 10254 10256
imp 10257 89
spec 2824 142 3291
spec 10258 17 10259
mp 10242 3291 3291
intro 10261
intro 10262
mp 10245 10260 10263
intro 10264
dne 10265
mp 10161 10266 3291
mp 8367 3291 10267
intro 10268
mp 10162 10241 10269
subst 10152 128 128 10154 10270
subst 9995 9996 9997 10114 10271
subst 9832 1 5 9967 10272
mp 9755 3291 10273
intro 10274
mp 9833 3291 3291
intro 10276
intro 10277
mp 9836 9959 10278
intro 10279
dne 10280
mp 8367 10281 3291
subst 1060 5 208 10282 3821
+ 629 671
s 10284
+ 10285 1
= 10286 3907
imp 10287 89
all 10288
imp 10289 89
+ 3912 10284
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 9970 10299
imp 10300 89
imp 10301 89
imp 261 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
s 128
+ 127 208
s 10081
= 10313 1
+ 51 8522
+ 142 6
= 1 10316
= 10316 1
+ 142 5158
= 10319 1
+ 51 10081
= 10321 246
+ 1 142
= 143 10323
spec 15 127 3291
spec 10324 1 10325
refl 10060
law 10327
subst 10322 128 8522 10326 10328
+ 142 246
+ 51 143
= 10330 10331
+ 479 8
+ 5 10010
= 10333 10334
all 10335
spec 34 127 3291
spec 10336 51 10337
spec 10332 1 10338
subst 10320 10060 10315 10329 10339
= 10316 143
refl 10312
law 10342
subst 10341 208 246 4971 10343
subst 10318 10059 10315 10340 10344
subst 10317 10312 10315 10345 10343
+ 8522 51
+ 5 142
+ 10348 51
= 10349 1
+ 1 10004
+ 5 246
= 10352 5160
spec 34 1 3291
spec 33 51 10354
spec 10353 127 10355
+ 1 10033
+ 5 10069
= 10358 8
spec 10324 51 10325
refl 10357
law 10361
subst 10359 10033 10004 10360 10362
+ 10348 1
= 10364 10063
spec 23 1 3291
spec 22 127 10366
spec 10365 51 10367
subst 10350 10357 10351 10363 10368
subst 10350 10351 10315 10356 10369
s 8522
= 1 10349
+ 8522 0
s 10373
+ 10348 0
s 10375
= 10376 208
add0 8522
law 10378
refl 10374
law 10380
subst 10377 10373 8522 10379 10381
addS 8522 0
law 10383
subst 10350 10374 10371 10382 10384
refl 10347
law 10386
subst 10372 10347 10371 10385 10387
= 10313 208
refl 10311
law 10390
subst 10389 128 8522 10326 10391
subst 10314 10371 10347 10388 10392
subst 10314 10347 10315 10370 10393
subst 10314 10315 10312 10346 10394
= 941 10127
imp 10396 89
all 10397
imp 10398 89
+ 10132 413
= 17 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10399 10405
imp 10406 89
imp 10407 89
imp 10123 10408
imp 10409 89
imp 10410 89
imp 261 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10203 10419
imp 10196 10420
imp 10223 954
imp 10422 89
imp 10423 89
imp 261 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 873 10432
imp 10220 10433
all 10434
spec 969 142 3291
spec 10435 148 10436
spec 10421 128 10437
mp 9792 10438 3291
mp 10243 3291 3291
intro 10440
intro 10441
mp 10245 10260 10442
intro 10443
dne 10444
mp 8367 10445 3291
mp 10161 10439 10446
subst 10152 10311 10312 10395 10447
subst 10310 9996 9997 10114 10448
subst 9832 208 5 10283 10449
mp 9755 3291 10450
intro 10451
mp 9793 10275 10452
intro 10453
dne 10454
intro 10455
imp 9853 3364
imp 10457 89
imp 10458 89
imp 261 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
= 9804 10171
imp 10468 89
all 10469
imp 10470 89
+ 10176 9802
= 17 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
imp 10479 89
imp 10169 10480
imp 10481 89
imp 10482 89
imp 261 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10467 10491
spec 10492 1 3291
mp 2594 10493 3291
mp 9792 10456 10494
mp 9755 3291 10495
intro 10496
gen 10497
mp 9712 9717 10498
intro 10499
dne 10500
intro 10501
gen 10502
intro 10503
gen 10504
mp 9544 9710 10505
intro 10506
gen 10507
gen 10508
mp 2899 9489 10509
intro 10510
= 59 2413
imp 10512 89
all 10513
imp 10514 89
imp 10515 290
imp 608 10516
spec 10517 1 3291
mp 289 10518 3291
= 70 10081
imp 10520 89
all 10521
imp 10522 89
imp 1141 10523
imp 4662 10524
spec 2810 1 3291
spec 2809 17 10526
spec 10525 5 10527
mp 289 10528 3291
mp 398 10529 3291
mp 2815 10519 10530
intro 10531
intro 10532
gen 10533
intro 10534
mp 2819 3291 10535
spec 896 1 3291
mp 289 10537 3291
imp 10523 1141
imp 4662 10539
spec 1122 1 3291
spec 1121 17 10541
spec 10540 5 10542
mp 289 10543 3291
mp 2815 10544 3291
mp 398 10538 10545
intro 10546
intro 10547
gen 10548
intro 10549
mp 2820 10536 10550
intro 10551
gen 10552
gen 10553
mp 2825 10511 10554
intro 10555
= 1147 1265
imp 10557 89
all 10558
imp 10559 89
= 1234 2413
imp 10561 89
all 10562
imp 10563 89
* 142 8
= 10565 1265
spec 10562 8 3291
* 479 18
= 10568 1
+ 1145 1147
* 479 17
+ 10571 1231
= 10572 1
= 1243 143
refl 1157
law 10575
subst 10574 1147 17 3291 10576
+ 1 1231
= 10572 10578
refl 10570
law 10580
subst 10579 1145 127 3291 10581
subst 10573 1157 1265 10577 10582
* 479 25
+ 10571 1234
= 10584 10585
* 281 8
+ 1389 1391
= 10587 10588
all 10589
spec 74 142 3291
spec 10590 5 10591
spec 10586 1 10592
subst 10569 10570 1265 10583 10593
mp 10566 10567 10594
intro 10595
mp 10564 3291 10596
intro 10597
gen 10598
mp 6855 3291 10599
intro 10600
dne 10601
mp 10560 3291 10602
intro 10603
gen 10604
mp 371 3291 10605
intro 10606
dne 10607
intro 10608
intro 10609
gen 10610
gen 10611
gen 10612
mp 2811 10556 10613
intro 10614
* 833 2058
= 184 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 2377
all 10621
all 10622
* 629 673
s 10624
* 10625 5
s 10626
= 672 10627
imp 10628 89
all 10629
imp 10630 89
* 1 10627
+ 10632 142
= 17 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10631 10638
imp 10639 89
imp 10640 89
imp 10623 10641
imp 10642 89
imp 10643 89
imp 261 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10620 1978
all 10653
all 10654
= 2415 10627
imp 10656 89
all 10657
imp 10658 89
+ 10632 2413
= 17 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10659 10665
imp 10666 89
imp 10667 89
imp 10655 10668
imp 10669 89
imp 10670 89
imp 261 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 2093 10679
imp 10652 10680
all 10681
all 10682
imp 2443 10683
all 10684
* 800 0
= 184 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 2988
all 10691
all 10692
* 281 0
s 10694
* 10695 5
s 10696
= 672 10697
imp 10698 89
all 10699
imp 10700 89
* 1 10697
+ 10702 142
= 17 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10701 10708
imp 10709 89
imp 10710 89
imp 10693 10711
imp 10712 89
imp 10713 89
imp 261 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10690 880
all 10723
all 10724
= 2415 10697
imp 10726 89
all 10727
imp 10728 89
+ 10702 2413
= 17 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
imp 10737 89
imp 10725 10738
imp 10739 89
imp 10740 89
imp 261 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 7963 10749
imp 10722 10750
all 10751
all 10752
ind 2443
imp 8071 2040
imp 10755 89
imp 10756 89
imp 261 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
= 2415 1983
imp 10766 89
all 10767
imp 10768 89
+ 1988 2413
= 17 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 1981 10778
imp 10779 89
imp 10780 89
imp 261 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 7990 10789
imp 10765 10790
all 10791
all 10792
* 5 0
* 17 0
= 1 10795
mul0 5
law 10797
refl 10794
law 10799
subst 10796 10794 0 10798 10800
= 1 18
= 13 5
imp 7916 7812
imp 10804 89
imp 10805 89
imp 261 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 265 2377
all 10815
all 10816
imp 10817 1947
imp 10818 89
imp 10819 89
imp 261 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 206
spec 1960 463 3291
spec 10829 5 10830
mp 10814 10831 3291
subst 1060 5 0 10832 3821
spec 3 1 3291
subst 10803 0 5 10833 10834
refl 8
law 10836
subst 10802 8 1 10835 10837
subst 7990 1 8 10838 3291
intro 10839
intro 10840
gen 10841
gen 10842
subst 10793 0 10794 10801 10843
mp 10753 10754 10844
= 127 208
imp 10846 89
all 10847
spec 213 17 3291
= 0 17
spec 6055 17 6056
spec 4933 17 4938
mp 1085 10852 4940
mp 2350 3291 3291
intro 10854
intro 10855
mp 2355 3291 10856
intro 10857
dne 10858
mp 2350 10853 10859
mp 604 10851 10860
refl 17
law 10862
subst 1041 17 0 3291 10863
mp 10850 10861 10864
intro 10865
mp 2237 10849 10866
* 2363 2626
= 184 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 2537
all 10873
all 10874
* 800 899
s 10876
* 10877 5
s 10878
= 672 10879
imp 10880 89
all 10881
imp 10882 89
* 1 10879
+ 10884 142
= 17 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10883 10890
imp 10891 89
imp 10892 89
imp 10875 10893
imp 10894 89
imp 10895 89
imp 261 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10872 2580
all 10905
all 10906
= 2415 10879
imp 10908 89
all 10909
imp 10910 89
+ 10884 2413
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 89
imp 10907 10920
imp 10921 89
imp 10922 89
imp 261 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 2761 10931
imp 10904 10932
all 10933
all 10934
imp 1965 6459
all 10936
all 10937
imp 10938 2040
imp 10939 89
imp 10940 89
imp 261 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 7693 10778
imp 10950 89
imp 10951 89
imp 261 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 8175 10960
imp 10949 10961
all 10962
all 10963
+ 163 208
* 127 6
+ 6849 6
* 1 183
= 10967 10968
refl 127
law 10970
subst 2948 127 208 3291 10971
+ 8564 6
= 10973 1
+ 1 9294
+ 51 10975
* 208 6
* 6 183
= 1 10978
= 10978 1
* 246 5158
* 5158 8518
= 10982 1
+ 1 64
+ 5158 10984
+ 5 6241
+ 8518 10986
= 10987 1
+ 5 10984
+ 51 10989
+ 17 10986
+ 51 10991
= 10992 246
= 10991 1
+ 1 9291
+ 5 8521
= 10996 8
refl 10995
law 10998
subst 10997 9291 9294 9299 10999
+ 127 8
+ 5 128
= 11001 11002
all 11003
spec 34 5 3291
spec 11004 1 11005
spec 32 64 11006
subst 10994 10995 10975 11000 11007
refl 10990
law 11009
subst 10993 10989 10975 11008 11010
+ 8518 1
+ 51 25
= 11012 11013
spec 5162 5 5163
spec 11014 10984 11015
subst 10988 10990 10976 11011 11016
* 51 5158
* 1 5158
+ 11018 11019
* 51 8518
* 5 8518
+ 11021 11022
= 11023 1
+ 5158 11019
+ 8518 11022
= 11026 11012
= 11022 1
+ 52 64
+ 4696 6241
= 11030 9301
refl 11029
law 11032
subst 11031 52 1 4749 11033
* 5 246
+ 4696 59
= 11035 11036
spec 74 1 3291
spec 73 51 11038
spec 11037 5 11039
subst 11028 11029 10984 11034 11040
refl 11025
law 11042
subst 11027 11019 10984 11041 11043
+ 1 11022
= 11023 11045
= 11021 1
+ 1600 247
+ 1600 7725
= 11049 1
+ 51 247
+ 51 7725
= 11052 246
refl 11051
law 11054
subst 11053 247 5 9303 11055
+ 1 7725
= 11049 11057
refl 11048
law 11059
subst 11058 1600 51 5236 11060
subst 11050 11051 5158 11056 11061
spec 5248 5 5254
subst 11047 11048 5158 11062 11063
refl 11020
law 11065
subst 11046 11018 5158 11064 11066
subst 11024 11025 10985 11044 11067
spec 5271 5158 9242
subst 10983 11020 10985 11068 11069
subst 10983 10985 10976 11017 11070
* 246 6
* 5158 183
= 11073 5269
refl 11072
law 11075
subst 11074 6 5158 8563 11076
= 10978 10968
refl 10977
law 11079
subst 11078 208 246 4971 11080
subst 10980 11072 10981 11077 11081
subst 10980 10981 10976 11071 11082
subst 10979 10977 10976 11083 11080
+ 9294 246
+ 8496 5158
= 11086 1
+ 51 13
+ 64 11088
+ 51 8725
+ 6241 11090
= 11091 1
+ 64 13
+ 51 11093
+ 6241 8725
+ 51 11095
= 11096 246
+ 6241 8
+ 6241 1
+ 5 11099
= 11098 11100
+ 2270 8
+ 5 8498
= 11102 11103
all 11104
spec 34 64 3291
spec 11105 1 11106
spec 11101 5 11107
refl 11094
law 11109
subst 11097 11093 10975 11108 11110
+ 6241 246
+ 51 11099
= 11112 11113
spec 11105 51 11106
spec 11114 13 11115
subst 11092 11094 10976 11111 11116
+ 64 10352
+ 17 5158
+ 6241 11119
= 11120 11099
= 11119 1
+ 51 18
= 11123 246
spec 8543 1 8544
refl 5160
law 11126
subst 11124 8 13 11125 11127
+ 17 246
= 11129 11013
spec 11004 51 11005
spec 11130 1 11131
subst 11122 5160 11088 11128 11132
refl 11118
law 11134
subst 11121 10352 11088 11133 11135
+ 8496 1
+ 6241 25
= 11137 11138
+ 2270 5
+ 11140 1
= 11141 11102
all 11142
spec 23 64 3291
spec 11143 5 11144
spec 11139 246 11145
subst 11087 11118 11089 11136 11146
subst 11087 11089 10976 11117 11147
+ 9294 208
+ 8496 6
= 11150 11137
refl 11149
law 11152
subst 11151 208 246 4971 11153
+ 1 6
= 10973 11155
+ 9292 208
refl 11157
law 11158
subst 11156 9292 9294 9314 11159
subst 10974 11149 11085 11154 11160
subst 10974 11085 10976 11148 11161
subst 10974 10976 10977 11084 11162
subst 10969 208 127 10972 11163
* 2523 833
+ 11165 2058
= 184 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 6459
all 11171
all 11172
+ 2358 673
s 11174
* 11175 5
s 11176
= 672 11177
imp 11178 89
all 11179
imp 11180 89
* 1 11177
+ 11182 142
= 17 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11181 11188
imp 11189 89
imp 11190 89
imp 11173 11191
imp 11192 89
imp 11193 89
imp 261 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11170 3394
all 11203
all 11204
= 2415 11177
imp 11206 89
all 11207
imp 11208 89
+ 11182 2413
= 17 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11209 11215
imp 11216 89
imp 11217 89
imp 11205 11218
imp 11219 89
imp 11220 89
imp 261 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 8175 11229
imp 11202 11230
all 11231
all 11232
imp 1182 11233
= 184 2699
imp 11235 89
all 11236
imp 11237 89
imp 11238 2537
all 11239
all 11240
s 2708
* 11242 5
s 11243
= 672 11244
imp 11245 89
all 11246
imp 11247 89
* 1 11244
+ 11249 142
= 17 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11248 11255
imp 11256 89
imp 11257 89
imp 11241 11258
imp 11259 89
imp 11260 89
imp 261 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11238 2580
all 11270
all 11271
= 2415 11244
imp 11273 89
all 11274
imp 11275 89
+ 11249 2413
= 17 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11276 11282
imp 11283 89
imp 11284 89
imp 11272 11285
imp 11286 89
imp 11287 89
imp 261 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 8451 11296
imp 11269 11297
all 11298
all 11299
= 7 281
imp 11301 89
all 11302
imp 11303 89
* 3553 800
+ 11305 2058
= 184 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 6554
all 11311
all 11312
* 2363 281
+ 11314 673
s 11315
* 11316 5
s 11317
= 672 11318
imp 11319 89
all 11320
imp 11321 89
* 1 11318
+ 11323 142
= 17 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11322 11329
imp 11330 89
imp 11331 89
imp 11313 11332
imp 11333 89
imp 11334 89
imp 261 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 2630 3566
all 11344
all 11345
imp 11346 2750
imp 11347 89
imp 11348 89
imp 261 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11310 3566
all 11358
all 11359
= 2415 11318
imp 11361 89
all 11362
imp 11363 89
+ 11323 2413
= 17 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11364 11370
imp 11371 89
imp 11372 89
imp 11360 11373
imp 11374 89
imp 11375 89
imp 261 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11357 11384
imp 11343 11385
all 11386
all 11387
imp 11304 11388
all 11389
imp 8904 11390
imp 8570 11391
imp 4863 11392
imp 6865 89
= 7 629
imp 11395 89
all 11396
imp 11397 89
+ 7551 2058
= 184 11399
imp 11400 89
all 11401
imp 11402 89
* 6249 2363
= 59 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 291
all 11409
imp 11410 311
imp 11410 89
imp 11412 325
imp 11413 89
imp 11411 11414
imp 11415 89
imp 280 11416
imp 11403 11417
all 11418
all 11419
* 2523 281
+ 11421 673
s 11422
* 11423 5
s 11424
= 672 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 142
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
imp 11438 89
imp 11420 11439
imp 11440 89
imp 11441 89
imp 261 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11403 2580
all 11451
all 11452
= 2415 11425
imp 11454 89
all 11455
imp 11456 89
+ 11430 2413
= 17 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 11457 11463
imp 11464 89
imp 11465 89
imp 11453 11466
imp 11467 89
imp 11468 89
imp 261 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 2761 11477
imp 11450 11478
all 11479
all 11480
imp 11398 11481
all 11482
imp 8977 11483
imp 11394 11484
imp 8571 11485
all 11486
spec 2799 127 3291
spec 11487 17 11488
spec 11393 5 11489
mp 2954 11490 3291
mp 2955 11491 3291
mp 11300 11492 3291
spec 11234 1 11493
imp 4925 201
spec 125 208 3291
spec 11495 127 11496
mp 3030 11497 10972
mp 1013 11494 11498
subst 10964 10965 10966 11164 11499
mp 10935 3291 11500
intro 11501
gen 11502
mp 10848 10867 11503
intro 11504
dne 11505
intro 11506
gen 11507
mp 10685 10845 11508
intro 11509
intro 11510
gen 11511
gen 11512
mp 2806 10615 11513
intro 11514
= 295 142
imp 11516 89
all 11517
imp 11518 89
+ 2699 8148
= 184 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 2537
all 11525
all 11526
+ 2708 2066
s 11528
* 11529 5
s 11530
= 672 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 142
= 17 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
imp 11544 89
imp 11527 11545
imp 11546 89
imp 11547 89
imp 261 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11524 2580
all 11557
all 11558
= 2415 11531
imp 11560 89
all 11561
imp 11562 89
+ 11536 2413
= 17 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11563 11569
imp 11570 89
imp 11571 89
imp 11559 11572
imp 11573 89
imp 11574 89
imp 261 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 2761 11583
imp 11556 11584
all 11585
all 11586
imp 11519 11587
imp 2793 11588
all 11589
+ 2358 51
= 184 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 2377
all 11596
all 11597
+ 2381 51
s 11599
* 11600 5
s 11601
= 672 11602
imp 11603 89
all 11604
imp 11605 89
* 1 11602
+ 11607 142
= 17 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11606 11613
imp 11614 89
imp 11615 89
imp 11598 11616
imp 11617 89
imp 11618 89
imp 261 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11595 1978
all 11628
all 11629
= 2415 11602
imp 11631 89
all 11632
imp 11633 89
+ 11607 2413
= 17 11635
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11634 11640
imp 11641 89
imp 11642 89
imp 11630 11643
imp 11644 89
imp 11645 89
imp 261 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 2093 11654
imp 11627 11655
all 11656
all 11657
imp 604 11658
ind 2793
imp 1965 2537
all 11661
all 11662
imp 11663 2040
imp 11664 89
imp 11665 89
imp 261 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 2583 10778
imp 11675 89
imp 11676 89
imp 261 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 2761 11685
imp 11674 11686
all 11687
all 11688
+ 70 51
s 163
= 11691 1
+ 51 6849
+ 163 51
= 1 11694
= 11694 1
+ 6849 51
+ 9224 1
= 11698 9237
spec 15 6849 3291
spec 11699 51 11700
= 11694 3974
= 368 8506
spec 66 17 3291
spec 11703 1 11704
refl 11690
law 11706
subst 11702 70 6849 11705 11707
subst 11696 11697 11693 11701 11708
subst 11695 11690 11693 11709 11707
s 6849
+ 9224 51
= 1 11712
= 11712 1
+ 6849 0
s 11715
+ 9224 0
s 11717
= 11718 208
add0 6849
law 11720
refl 11716
law 11722
subst 11719 11715 6849 11721 11723
addS 6849 0
law 11725
subst 11714 11716 11711 11724 11726
refl 11697
law 11728
subst 11713 11697 11711 11727 11729
= 11691 208
refl 517
law 11732
subst 11731 70 6849 11705 11733
subst 11692 11711 11697 11730 11734
subst 11692 11697 11693 11701 11735
subst 11692 11693 11690 11710 11736
imp 5929 2537
all 11738
all 11739
= 672 5950
imp 11741 89
all 11742
imp 11743 89
+ 5955 142
= 17 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11744 11750
imp 11751 89
imp 11752 89
imp 11740 11753
imp 11754 89
imp 11755 89
imp 261 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 5929 2580
all 11765
all 11766
= 2415 5950
imp 11768 89
all 11769
imp 11770 89
+ 5955 2413
= 17 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11771 11777
imp 11778 89
imp 11779 89
imp 11767 11780
imp 11781 89
imp 11782 89
imp 261 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 2594 11791
imp 11764 11792
all 11793
all 11794
s 5925
= 184 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 2537
all 11801
all 11802
s 5948
* 11804 5
s 11805
= 672 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 142
= 17 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 11819 89
imp 11803 11820
imp 11821 89
imp 11822 89
imp 261 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 9839 2082
imp 11832 89
imp 11833 89
imp 261 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11800 2580
all 11843
all 11844
= 2415 11806
imp 11846 89
all 11847
imp 11848 89
+ 11811 2413
= 17 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11849 11855
imp 11856 89
imp 11857 89
imp 11845 11858
imp 11859 89
imp 11860 89
imp 261 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11842 11869
imp 11831 11870
all 11871
all 11872
imp 11795 11873
imp 2955 11874
imp 2954 11875
imp 7531 89
* 3553 833
= 59 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 291
all 11883
imp 11884 311
imp 11884 89
imp 11886 325
imp 11887 89
imp 11885 11888
imp 11889 89
imp 280 11890
imp 8841 11891
all 11892
all 11893
imp 11894 8862
imp 11895 89
imp 11896 89
imp 261 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 8841 1978
all 11906
all 11907
imp 11908 8889
imp 11909 89
imp 11910 89
imp 261 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 2008 11919
imp 11905 11920
all 11921
all 11922
s 8837
= 184 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 11891
all 11929
all 11930
s 8846
* 11932 5
s 11933
= 672 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 142
= 17 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
imp 11947 89
imp 11931 11948
imp 11949 89
imp 11950 89
imp 261 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11928 1978
all 11960
all 11961
= 2415 11934
imp 11963 89
all 11964
imp 11965 89
+ 11939 2413
= 17 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11966 11972
imp 11973 89
imp 11974 89
imp 11962 11975
imp 11976 89
imp 11977 89
imp 261 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 2093 11986
imp 11959 11987
all 11988
all 11989
imp 11923 11990
imp 11877 11991
imp 4863 11992
all 11993
spec 2515 17 3291
spec 11994 5 11995
spec 11876 1 11996
mp 2356 11997 3291
mp 2357 11998 3291
mp 2443 11999 3291
subst 11689 517 11690 11737 12000
intro 12001
mp 11659 11660 12002
s 10965
s 208
+ 163 12005
+ 161 6
s 12007
= 12008 1
+ 51 9237
+ 51 12010
+ 161 294
= 1 12012
= 12012 1
+ 9224 5156
+ 51 5158
+ 2265 12016
= 12017 1
+ 9224 246
+ 51 12019
+ 2265 5158
+ 51 12021
= 12022 246
= 12021 1
+ 51 11698
+ 2265 5
+ 51 12026
= 12027 246
+ 2265 1
+ 1 2265
= 12029 12030
spec 15 9224 3291
spec 12031 1 12032
refl 12025
law 12034
subst 12028 11698 9237 12033 12035
+ 2265 246
+ 51 12029
= 12037 12038
+ 2911 8
+ 2911 1
+ 5 12041
= 12040 12042
all 12043
spec 34 9224 3291
spec 12044 51 12045
spec 12039 1 12046
subst 12024 12025 12010 12036 12047
refl 12020
law 12049
subst 12023 12019 12010 12048 12050
spec 12039 246 12046
subst 12018 12020 12011 12051 12052
+ 9224 12005
+ 2265 294
= 12055 12029
= 294 1
+ 246 51
+ 5158 51
= 12059 1
+ 51 3974
+ 51 4952
= 12062 246
refl 12061
law 12064
subst 12063 3974 246 4951 12065
spec 5162 1 5163
spec 5161 51 12067
subst 12060 12061 5156 12066 12068
s 246
= 1 12059
+ 246 0
s 12072
+ 5158 0
s 12074
= 12075 208
add0 246
law 12077
refl 12073
law 12079
subst 12076 12072 246 12078 12080
addS 246 0
law 12082
subst 12060 12073 12070 12081 12083
refl 12058
law 12085
subst 12071 12058 12070 12084 12086
= 294 208
refl 12005
law 12089
subst 12088 208 246 4971 12090
subst 12057 12070 12058 12087 12091
subst 12057 12058 5156 12069 12092
refl 12054
law 12094
subst 12056 12005 5156 12093 12095
+ 1 294
= 12012 12097
= 1147 5813
spec 66 127 3291
spec 12099 5 12100
refl 12006
law 12102
subst 12098 163 9224 12101 12103
subst 12014 12054 12015 12096 12104
subst 12014 12015 12011 12053 12105
subst 12013 12006 12011 12106 12103
+ 12010 51
+ 5 2265
+ 51 12109
+ 12110 51
= 12111 1
+ 9237 51
+ 51 12113
+ 12109 51
+ 51 12115
= 12116 246
= 12115 1
+ 51 9224
+ 1 12119
spec 10353 9224 10355
+ 1 11712
+ 2265 51
+ 5 12123
= 12124 8
spec 12031 51 12032
refl 12122
law 12127
subst 12125 11712 12119 12126 12128
+ 12109 1
+ 5 12029
= 12130 12131
spec 22 9224 10366
spec 12132 51 12133
subst 12118 12122 12120 12129 12134
subst 12118 12120 12010 12121 12135
refl 12114
law 12137
subst 12117 12113 12010 12136 12138
+ 12110 1
+ 51 12130
= 12140 12141
spec 5162 9237 5163
spec 12142 51 12143
subst 12112 12114 12011 12139 12144
s 12010
= 1 12111
+ 12010 0
s 12148
+ 12110 0
s 12150
= 12151 208
add0 12010
law 12153
refl 12149
law 12155
subst 12152 12148 12010 12154 12156
addS 12010 0
law 12158
subst 12112 12149 12146 12157 12159
refl 12108
law 12161
subst 12147 12108 12146 12160 12162
= 12008 208
= 12007 1
+ 9224 208
+ 2265 6
= 12167 12029
refl 12166
law 12169
subst 12168 208 246 4971 12170
= 12007 11155
refl 10965
law 12173
subst 12172 163 9224 12101 12174
subst 12165 12166 12019 12171 12175
subst 12165 12019 12010 12048 12176
refl 12004
law 12178
subst 12164 10965 12010 12177 12179
subst 12009 12146 12108 12163 12180
subst 12009 12108 12011 12145 12181
subst 12009 12011 12006 12107 12182
+ 7454 183
= 59 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 290
imp 483 12189
all 12190
+ 6760 413
= 59 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 290
imp 285 12197
all 12198
+ 11165 2626
= 184 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 6459
all 12205
all 12206
+ 2358 899
s 12208
* 12209 5
s 12210
= 672 12211
imp 12212 89
all 12213
imp 12214 89
* 1 12211
+ 12216 142
= 17 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
imp 12224 89
imp 12207 12225
imp 12226 89
imp 12227 89
imp 261 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12204 3394
all 12237
all 12238
= 2415 12211
imp 12240 89
all 12241
imp 12242 89
+ 12216 2413
= 17 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12243 12249
imp 12250 89
imp 12251 89
imp 12239 12252
imp 12253 89
imp 12254 89
imp 261 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 7715 12263
imp 12236 12264
all 12265
all 12266
s 12200
= 184 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 6459
all 12273
all 12274
s 12209
* 12276 5
s 12277
= 672 12278
imp 12279 89
all 12280
imp 12281 89
* 1 12278
+ 12283 142
= 17 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12282 12289
imp 12290 89
imp 12291 89
imp 12275 12292
imp 12293 89
imp 12294 89
imp 261 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12272 3394
all 12304
all 12305
= 2415 12278
imp 12307 89
all 12308
imp 12309 89
+ 12283 2413
= 17 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 12310 12316
imp 12317 89
imp 12318 89
imp 12306 12319
imp 12320 89
imp 12321 89
imp 261 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 7715 12330
imp 12303 12331
all 12332
all 12333
imp 12267 12334
imp 12199 12335
imp 2522 6554
all 12337
all 12338
imp 12339 2556
imp 12340 89
imp 12341 89
imp 261 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 2522 3566
all 12351
all 12352
imp 12353 2610
imp 12354 89
imp 12355 89
imp 261 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 3743 12364
imp 12350 12365
all 12366
all 12367
imp 2630 6554
all 12369
all 12370
imp 12371 2650
imp 12372 89
imp 12373 89
imp 261 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 11346 2677
imp 12383 89
imp 12384 89
imp 261 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 3743 12393
imp 12382 12394
all 12395
all 12396
imp 12368 12397
imp 1924 12398
all 12399
imp 2522 11417
all 12401
all 12402
imp 12403 2556
imp 12404 89
imp 12405 89
imp 261 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 2622
all 12415
all 12416
imp 2630 11417
all 12418
all 12419
imp 12420 2650
imp 12421 89
imp 12422 89
imp 261 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 2689
all 12432
all 12433
imp 12417 12434
imp 873 12435
all 12436
all 12437
spec 2697 127 3291
spec 12438 17 12439
spec 12400 10965 12440
spec 12336 6 12441
= 1234 12184
imp 12443 89
all 12444
imp 12445 89
+ 296 1
= 12447 183
imp 12448 89
all 12449
imp 12450 89
spec 196 6 3291
= 10010 183
imp 12453 89
all 12454
imp 12455 89
= 12447 479
imp 12457 89
all 12458
imp 12459 89
= 941 281
imp 12461 89
all 12462
imp 12463 89
= 10022 5
imp 12465 89
all 12466
imp 12467 89
= 941 5
imp 12469 89
all 12470
imp 12471 89
imp 12468 12472
imp 12464 12473
+ 907 1
= 12475 17
imp 12476 89
all 12477
imp 12478 89
= 12475 5
imp 12480 89
all 12481
imp 12482 89
imp 123 12483
imp 12479 12484
all 12485
spec 140 294 3291
spec 12486 142 12487
spec 12474 6 12488
mp 12460 12489 3291
= 6 0
imp 12491 89
= 1234 183
imp 12493 89
all 12494
imp 12495 89
= 1391 5
imp 12497 89
all 12498
imp 12499 89
imp 207 12468
imp 12500 12501
spec 1228 142 3291
spec 12502 6 12503
= 1234 7454
imp 12505 89
all 12506
imp 12507 89
= 1391 6760
imp 12509 89
all 12510
imp 12511 89
+ 6760 5
= 1391 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 12500
imp 12512 12518
= 6409 18
imp 12520 89
all 12521
imp 12522 89
imp 12523 7301
imp 8420 12524
all 12525
spec 1122 142 3291
spec 12526 161 12527
spec 12519 6 12528
= 161 161
spec 12506 17 3291
refl 161
law 12532
mp 12530 12531 12533
intro 12534
mp 12508 12529 12535
mp 12446 12536 3291
mp 12496 12504 12537
nz 5
law 12539
mp 12492 12538 12540
mp 12456 12490 12541
mp 12451 12452 12542
intro 12543
mp 4860 3291 3291
intro 12545
intro 12546
mp 4862 3291 12547
intro 12548
dne 12549
spec 4859 1 12550
mp 483 12551 3291
mp 1545 12552 3291
subst 12196 1 142 12553 3291
mp 12446 12544 12554
intro 12555
dne 12556
intro 12557
intro 12558
gen 12559
mp 12191 12442 12560
= 7 294
imp 12562 89
all 12563
imp 12564 89
= 184 296
imp 12566 89
all 12567
imp 12568 89
= 12447 5
imp 12570 89
all 12571
imp 12572 89
imp 12573 201
imp 12569 12574
spec 5882 12005 5883
spec 12575 127 12576
spec 190 1 3291
spec 189 208 12578
spec 117 1 3291
mp 117 12579 12580
mp 12565 12577 12581
mp 11519 12582 3291
mp 1013 3291 12583
mp 2792 12561 12584
subst 10964 12004 12006 12183 12585
intro 12586
intro 12587
gen 12588
mp 11590 12003 12589
intro 12590
intro 12591
intro 12592
gen 12593
gen 12594
gen 12595
mp 2800 11515 12596
intro 12597
imp 3320 6459
all 12599
all 12600
imp 12601 3437
imp 12602 89
imp 12603 89
imp 261 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 793 6554
all 12615
all 12616
imp 12617 884
imp 12618 89
imp 12619 89
imp 261 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
spec 974 6038 3291
spec 12631 127 12632
+ 479 142
s 12634
+ 12635 1
= 12636 8150
imp 12637 89
all 12638
imp 12639 89
+ 8155 12634
= 17 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12640 12646
imp 12647 89
imp 12648 89
imp 8147 12649
imp 12650 89
imp 12651 89
imp 261 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
= 8659 3326
imp 12661 89
all 12662
imp 12663 89
+ 3331 8657
= 17 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12664 12670
imp 12671 89
imp 12672 89
imp 8129 12673
imp 12674 89
imp 12675 89
imp 261 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
s 2363
= 184 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 3566
all 12690
all 12691
s 2626
* 12693 5
s 12694
= 775 12695
imp 12696 89
all 12697
imp 12698 89
* 1 12695
+ 12700 127
= 17 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12699 12706
imp 12707 89
imp 12708 89
imp 12692 12709
imp 12710 89
imp 12711 89
imp 261 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
= 8725 42
imp 7887 8176
all 12722
imp 12723 89
= 17 208
imp 12723 12725
imp 12724 1189
imp 12727 89
imp 12726 12728
imp 8144 6459
all 12730
all 12731
= 3324 8150
imp 12733 89
all 12734
imp 12735 89
+ 8155 479
= 17 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
imp 12744 89
imp 12732 12745
imp 12746 89
imp 12747 89
imp 261 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 3381 6554
all 12757
all 12758
imp 12759 3413
imp 12760 89
imp 12761 89
imp 261 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12689 6554
all 12771
all 12772
imp 12773 12709
imp 12774 89
imp 12775 89
imp 261 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 1922 290
imp 2979 12785
all 12786
imp 12787 2094
imp 12787 89
imp 12789 1080
imp 12790 89
imp 12788 12791
imp 12792 89
imp 12784 12793
imp 12770 12794
= 59 6324
imp 12796 89
all 12797
imp 12798 89
imp 12799 291
all 12800
imp 12801 311
imp 12801 89
imp 12803 325
imp 12804 89
imp 12802 12805
imp 12806 89
imp 280 12807
imp 3552 12808
all 12809
all 12810
imp 12811 3586
imp 12812 89
imp 12813 89
imp 261 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
s 2523
= 184 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 12808
all 12828
all 12829
s 3570
* 12831 5
s 12832
= 775 12833
imp 12834 89
all 12835
imp 12836 89
* 1 12833
+ 12838 127
= 17 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12837 12844
imp 12845 89
imp 12846 89
imp 12830 12847
imp 12848 89
imp 12849 89
imp 261 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 871 290
imp 2368 12859
all 12860
imp 12861 2094
imp 12861 89
imp 12863 1080
imp 12864 89
imp 12862 12865
imp 12866 89
imp 12858 12867
imp 12822 12868
all 12869
* 6323 6249
= 59 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 291
all 12876
imp 12877 311
imp 12877 89
imp 12879 325
imp 12880 89
imp 12878 12881
imp 12882 89
imp 280 12883
imp 1965 12884
all 12885
all 12886
imp 12887 2040
imp 12888 89
imp 12889 89
imp 261 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 2062 12884
all 12899
all 12900
imp 12901 2082
imp 12902 89
imp 12903 89
imp 261 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 2528 2009
all 12913
imp 12914 2094
imp 12914 89
imp 12916 1080
imp 12917 89
imp 12915 12918
imp 12919 89
imp 12912 12920
imp 12898 12921
all 12922
all 12923
spec 2104 2992 3291
spec 12924 142 12925
spec 12870 1 12926
spec 12795 17 12927
mp 12612 12928 3291
mp 12756 12929 3291
mp 12727 3291 3291
intro 12931
intro 12932
mp 12729 12930 12933
intro 12934
dne 12935
= 1391 5988
imp 12937 89
all 12938
imp 12939 89
= 6409 2970
imp 12941 89
all 12942
imp 12943 89
imp 2979 2106
all 12945
imp 12946 8389
imp 12944 12947
= 6437 17
imp 12949 89
all 12950
imp 12951 89
imp 1969 2106
all 12953
imp 2108 12954
imp 12952 12955
all 12956
spec 2114 479 3291
spec 12957 2992 12958
spec 12948 142 12959
= 6730 2992
spec 12938 281 3291
= 1 5988
refl 2992
law 12964
subst 12963 2992 6730 6744 12965
mp 12961 12962 12966
intro 12967
mp 12940 12960 12968
mp 12723 12969 3291
mp 8178 3291 12970
intro 12971
mp 12724 12936 12972
subst 1041 17 1 12973 10863
refl 13
law 12975
subst 12721 1 17 12974 12976
imp 3381 3566
all 12978
all 12979
imp 12980 3534
imp 12981 89
imp 12982 89
imp 261 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 871 12785
all 12992
imp 12993 89
imp 12994 12720
imp 12991 12995
imp 793 3638
all 12997
all 12998
imp 12999 884
imp 13000 89
imp 13001 89
imp 261 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 903 3638
all 13011
all 13012
imp 13013 923
imp 13014 89
imp 13015 89
imp 261 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 1973 13024
imp 13010 13025
all 13026
spec 938 479 3291
spec 13027 142 13028
spec 12996 13 13029
mp 12684 13030 3291
mp 8180 13031 3291
subst 12720 13 18 12977 13032
mp 12660 3291 13033
intro 13034
s 13
s 8725
= 13037 42
mp 12726 3291 3291
intro 13039
intro 13040
mp 12729 12930 13041
intro 13042
dne 13043
imp 9918 8180
imp 13045 89
imp 12723 13046
imp 13046 12723
imp 13048 89
imp 13047 13049
imp 8389 89
imp 12954 13051
imp 13052 89
imp 12946 13053
imp 13053 12946
imp 13055 89
imp 13054 13056
imp 13057 89
* 2363 127
= 59 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 2106
all 13064
imp 2571 2106
all 13066
imp 13067 2336
imp 13068 89
imp 13065 13069
imp 13069 13065
imp 13071 89
imp 13070 13072
imp 13073 89
all 13074
spec 2345 281 3291
spec 13075 479 13076
spec 13058 142 13077
mp 13048 3291 3291
intro 13079
intro 13080
mp 13050 13078 13081
intro 13082
dne 13083
mp 9918 3291 3291
mp 8178 13085 3291
intro 13086
mp 13046 13084 13087
mp 12723 13044 13088
subst 1041 17 208 13089 10863
= 13037 1
+ 208 5
+ 6 17
= 1 13093
= 13093 1
+ 246 5
spec 5161 5 12067
= 13093 42
refl 13092
law 13099
subst 13098 208 246 4971 13100
subst 13095 13096 11088 13097 13101
subst 13094 13092 11088 13102 13100
+ 13 51
+ 8725 51
= 13105 1
+ 1 5158
spec 10353 5 10355
+ 1 4952
+ 5 8546
= 13110 8
refl 13109
law 13112
subst 13111 4952 5158 8545 13113
+ 8725 1
= 13115 31
spec 22 5 10366
spec 13116 51 13117
subst 13106 13109 13107 13114 13118
subst 13106 13107 11088 13108 13119
= 1 13105
+ 13 0
s 13122
+ 8725 0
s 13124
= 13125 208
add0 13
law 13127
refl 13123
law 13129
subst 13126 13122 13 13128 13130
addS 13 0
law 13132
subst 13106 13123 13036 13131 13133
refl 13104
law 13135
subst 13121 13104 13036 13134 13136
subst 13091 13104 11088 13120 13137
subst 13091 11088 13092 13103 13138
subst 13038 208 17 13090 13139
= 941 12695
imp 13141 89
all 13142
imp 13143 89
+ 12700 413
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 12692 13153
imp 13154 89
imp 13155 89
imp 261 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 12993 13164
imp 12991 13165
imp 13013 954
imp 13167 89
imp 13168 89
imp 261 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 1971 13177
imp 13010 13178
all 13179
spec 969 479 3291
spec 13180 142 13181
spec 13166 13 13182
mp 12684 13183 3291
mp 8178 13184 3291
subst 12720 13036 18 13140 13185
mp 12660 3291 13186
intro 13187
mp 8180 13035 13188
intro 13189
dne 13190
intro 13191
imp 9891 3437
imp 13193 89
imp 13194 89
imp 261 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
= 2415 3399
imp 13204 89
all 13205
imp 13206 89
+ 3404 2413
= 17 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 13215 89
imp 12980 13216
imp 13217 89
imp 13218 89
imp 261 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13203 13227
imp 12770 13228
imp 3381 3638
all 13230
all 13231
imp 13232 3534
imp 13233 89
imp 13234 89
imp 261 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 3552 3638
all 13244
all 13245
= 2415 3572
imp 13247 89
all 13248
imp 13249 89
+ 3577 2413
= 17 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13250 13256
imp 13257 89
imp 13258 89
imp 13246 13259
imp 13260 89
imp 13261 89
imp 261 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13243 13270
imp 12822 13271
all 13272
spec 13273 1 3291
spec 13229 5 13274
mp 12612 13275 3291
mp 9864 13276 3291
mp 12684 13192 13277
mp 12660 3291 13278
intro 13279
gen 13280
mp 12614 12633 13281
intro 13282
dne 13283
intro 13284
intro 13285
gen 13286
gen 13287
intro 13288
intro 13289
gen 13290
gen 13291
gen 13292
gen 13293
mp 2698 12598 13294
intro 13295
= 775 11244
imp 13297 89
all 13298
imp 13299 89
+ 11249 127
= 17 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13300 13306
imp 13307 89
imp 13308 89
imp 11241 13309
imp 13310 89
imp 13311 89
imp 261 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 7281 89
all 13323
imp 13324 89
spec 974 1173 3291
spec 13325 161 13326
s 2699
= 184 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 2580
all 13333
all 13334
s 11242
* 13336 5
s 13337
= 12636 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 12634
= 17 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
imp 13351 89
imp 13335 13352
imp 13353 89
imp 13354 89
imp 261 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 8129 3437
imp 13364 89
imp 13365 89
imp 261 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 10220 89
all 13377
imp 13378 89
spec 974 142 3291
spec 13379 127 13380
s 11165
= 184 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 3394
all 13387
all 13388
+ 281 479
s 13390
+ 13391 1
s 2444
* 13393 5
s 13394
= 13392 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 13390
= 17 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
imp 13408 89
imp 13389 13409
imp 13410 89
imp 13411 89
imp 261 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 184 11165
imp 13421 89
all 13422
imp 13423 89
imp 13424 3394
all 13425
all 13426
* 2444 5
s 13428
= 2415 13429
imp 13430 89
all 13431
imp 13432 89
* 1 13429
+ 13434 2413
= 17 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13433 13440
imp 13441 89
imp 13442 89
imp 13427 13443
imp 13444 89
imp 13445 89
imp 261 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
* 3553 2363
s 13455
= 184 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 3566
all 13461
all 13462
s 13328
* 13464 5
s 13465
= 775 13466
imp 13467 89
all 13468
imp 13469 89
* 1 13466
+ 13471 127
= 17 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13470 13477
imp 13478 89
imp 13479 89
imp 13463 13480
imp 13481 89
imp 13482 89
imp 261 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
= 18 8522
= 59 2708
imp 13493 89
all 13494
imp 13495 89
imp 13496 290
imp 7887 13497
all 13498
imp 13499 89
= 127 6
imp 13499 13501
imp 13500 1188
imp 13503 89
imp 13502 13504
imp 13386 6459
all 13506
all 13507
= 3497 13395
imp 13509 89
all 13510
imp 13511 89
+ 13400 281
= 17 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13512 13518
imp 13519 89
imp 13520 89
imp 13508 13521
imp 13522 89
imp 13523 89
imp 261 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13424 6459
all 13533
all 13534
= 672 13429
imp 13536 89
all 13537
imp 13538 89
+ 13434 142
= 17 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13539 13545
imp 13546 89
imp 13547 89
imp 13535 13548
imp 13549 89
imp 13550 89
imp 261 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
= 184 13455
imp 13560 89
all 13561
imp 13562 89
imp 13563 6554
all 13564
all 13565
* 13328 5
s 13567
= 3324 13568
imp 13569 89
all 13570
imp 13571 89
* 1 13568
+ 13573 479
= 17 13574
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 13572 13579
imp 13580 89
imp 13581 89
imp 13566 13582
imp 13583 89
imp 13584 89
imp 261 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13460 6554
all 13594
all 13595
imp 13596 13480
imp 13597 89
imp 13598 89
imp 261 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
= 59 2358
imp 13608 89
all 13609
imp 13610 89
imp 13611 290
imp 2979 13612
all 13613
imp 13614 8509
imp 13614 89
imp 13616 1060
imp 13617 89
imp 13615 13618
imp 13619 89
imp 13607 13620
imp 13593 13621
* 3625 2523
= 184 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 12808
all 13628
all 13629
* 13382 5
s 13631
= 672 13632
imp 13633 89
all 13634
imp 13635 89
* 1 13632
+ 13637 142
= 17 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13636 13643
imp 13644 89
imp 13645 89
imp 13630 13646
imp 13647 89
imp 13648 89
imp 261 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
s 13623
= 184 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 12808
all 13663
all 13664
s 13382
* 13666 5
s 13667
= 775 13668
imp 13669 89
all 13670
imp 13671 89
* 1 13668
+ 13673 127
= 17 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13672 13679
imp 13680 89
imp 13681 89
imp 13665 13682
imp 13683 89
imp 13684 89
imp 261 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 4873 290
imp 2368 13694
all 13695
imp 13696 2094
imp 13696 89
imp 13698 1080
imp 13699 89
imp 13697 13700
imp 13701 89
imp 13693 13702
imp 13657 13703
all 13704
spec 12924 6760 12925
spec 13705 5 13706
spec 13622 127 13707
mp 13559 13708 3291
mp 13532 13709 3291
mp 13503 3291 3291
intro 13711
intro 13712
mp 13505 13710 13713
intro 13714
dne 13715
= 6409 2381
imp 13717 89
all 13718
imp 13719 89
= 281 51
= 51 281
spec 3303 281 3304
mp 6418 3291 3291
intro 13724
intro 13725
mp 6424 3291 13726
intro 13727
dne 13728
mp 6418 13723 13729
subst 6419 281 51 3291 6699
mp 13722 13730 13731
intro 13732
= 6409 629
imp 13734 89
all 13735
imp 13736 89
imp 871 13497
= 6409 5988
imp 13739 89
all 13740
imp 13741 89
= 6437 2970
imp 13743 89
all 13744
imp 13745 89
imp 12946 12954
imp 13746 13747
= 6532 17
imp 13749 89
all 13750
imp 13751 89
imp 2108 13067
imp 13752 13753
all 13754
spec 2114 281 3291
spec 13755 2992 13756
spec 13748 6760 13757
= 2992 2992
spec 13740 479 3291
mp 13759 13760 12965
intro 13761
mp 13742 13758 13762
mp 13499 13763 3291
spec 13738 281 13764
spec 92 281 3291
mp 13737 13765 13766
mp 13720 13767 3291
mp 13721 13733 13768
intro 13769
= 6760 6760
spec 13718 142 3291
refl 6760
law 13773
mp 13771 13772 13774
intro 13775
mp 13720 13770 13776
intro 13777
mp 13500 13716 13778
subst 2948 127 5 13779 10971
= 18 25
imp 8178 12725
imp 8180 1189
imp 13783 89
imp 13782 13784
imp 8147 12745
imp 13786 89
imp 13787 89
imp 261 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 12980 3413
imp 13797 89
imp 13798 89
imp 261 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 12993 2094
imp 12994 1080
imp 13809 89
imp 13808 13810
imp 13811 89
imp 12720 13812
imp 13807 13813
imp 13246 3586
imp 13815 89
imp 13816 89
imp 261 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 12827 3638
all 13826
all 13827
imp 13828 12847
imp 13829 89
imp 13830 89
imp 261 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 1969 12859
all 13840
imp 13841 2094
imp 13841 89
imp 13843 1080
imp 13844 89
imp 13842 13845
imp 13846 89
imp 13839 13847
imp 13825 13848
all 13849
= 59 6249
imp 13851 89
all 13852
imp 13853 89
imp 13854 291
all 13855
imp 13856 311
imp 13856 89
imp 13858 325
imp 13859 89
imp 13857 13860
imp 13861 89
imp 280 13862
imp 1965 13863
all 13864
all 13865
imp 13866 2040
imp 13867 89
imp 13868 89
imp 261 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 2062 13863
all 13878
all 13879
imp 13880 2082
imp 13881 89
imp 13882 89
imp 261 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 2571 2009
all 13892
imp 13893 2094
imp 13893 89
imp 13895 1080
imp 13896 89
imp 13894 13897
imp 13898 89
imp 13891 13899
imp 13877 13900
all 13901
all 13902
spec 2104 479 3291
spec 13903 142 13904
spec 13850 1 13905
spec 13814 17 13906
mp 13374 13907 3291
mp 13796 13908 3291
mp 13783 3291 3291
intro 13910
intro 13911
mp 13785 13909 13912
intro 13913
dne 13914
mp 8180 13915 3291
subst 1041 17 1 13916 10863
subst 13781 1 17 13917 10837
subst 13492 5 127 13780 13918
imp 1922 13497
all 13920
imp 13921 89
imp 13563 3566
all 13923
all 13924
= 775 13568
imp 13926 89
all 13927
imp 13928 89
+ 13573 127
= 17 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
imp 13937 89
imp 13925 13938
imp 13939 89
imp 13940 89
imp 261 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 871 13612
all 13950
imp 13951 89
imp 13952 13491
imp 13949 13953
spec 13027 6760 13028
spec 13954 8 13955
mp 13454 13956 3291
imp 285 12785
all 13958
imp 398 12785
all 13960
imp 8291 13961
spec 2119 142 3291
spec 13962 479 13963
imp 13496 12785
all 13965
= 1234 2381
imp 13967 89
all 13968
imp 13969 89
= 1391 2708
imp 13971 89
all 13972
imp 13973 89
imp 13611 2106
all 13975
imp 13976 8291
imp 13974 13977
spec 8423 6760 8424
spec 13978 479 13979
= 6748 6760
spec 13968 281 3291
= 1 2381
subst 13983 6760 6748 6765 13774
mp 13981 13982 13984
intro 13985
mp 13970 13980 13986
imp 398 12859
all 13988
imp 8389 13989
spec 2119 479 3291
spec 13990 6760 13991
mp 13921 13992 3291
mp 13966 13987 13993
mp 13959 13964 13994
mp 8178 3291 13995
intro 13996
mp 13922 13957 13997
subst 13491 8 1265 13919 13998
mp 13420 3291 13999
intro 14000
s 18
= 14002 8522
= 14002 25
mp 13782 3291 3291
intro 14005
intro 14006
mp 13785 13909 14007
intro 14008
dne 14009
mp 8178 14010 3291
subst 1041 17 208 14011 10863
= 14002 1
+ 5 208
+ 17 6
= 1 14015
= 14015 1
= 14015 25
refl 14014
law 14019
subst 14018 208 246 4971 14020
subst 14017 10352 11088 11133 14021
subst 14016 14014 11088 14022 14020
= 14002 208
refl 9
law 14025
subst 14024 8 13 11125 14026
subst 14013 13036 13104 13137 14027
subst 14013 13104 11088 13120 14028
subst 14013 11088 14014 14023 14029
subst 14004 208 17 14012 14030
subst 14003 5 127 13780 14031
= 941 13466
imp 14033 89
all 14034
imp 14035 89
+ 13471 413
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 13463 14045
imp 14046 89
imp 14047 89
imp 261 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 13951 14056
imp 13949 14057
spec 13180 6760 13181
spec 14058 8 14059
mp 13454 14060 3291
imp 398 13612
all 14062
imp 13976 14063
spec 2119 6760 3291
spec 14064 479 14065
imp 13959 89
imp 12993 14067
imp 14068 89
imp 13966 14069
imp 14069 13966
imp 14071 89
imp 14070 14072
imp 8291 89
imp 12954 14074
imp 14075 89
imp 13976 14076
imp 14076 13976
imp 14078 89
imp 14077 14079
imp 14080 89
spec 13075 142 13076
spec 14081 479 14082
mp 14071 3291 3291
intro 14084
intro 14085
mp 14073 14083 14086
intro 14087
dne 14088
= 6437 629
imp 14090 89
all 14091
imp 14092 89
mp 6433 3291 3291
intro 14094
intro 14095
mp 6435 3291 14096
intro 14097
dne 14098
spec 6432 1 14099
mp 871 14100 3291
mp 1545 14101 3291
subst 871 1 629 14102 3291
mp 14093 3291 14103
intro 14104
dne 14105
intro 14106
intro 14107
gen 14108
mp 12993 3291 14109
spec 13990 142 13991
mp 8178 14111 3291
mp 13959 14110 14112
intro 14113
mp 14069 14089 14114
mp 13966 14066 14115
mp 13921 14061 14116
subst 13491 9 1265 14032 14117
mp 13420 3291 14118
intro 14119
mp 8180 14001 14120
intro 14121
dne 14122
intro 14123
= 2864 13568
imp 14125 89
all 14126
imp 14127 89
+ 13573 2862
= 17 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14128 14134
imp 14135 89
imp 14136 89
imp 13925 14137
imp 14138 89
imp 14139 89
imp 261 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 12991 14148
imp 13593 14149
imp 13246 3610
imp 14151 89
imp 14152 89
imp 261 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 13627 3638
all 14162
all 14163
= 2415 13632
imp 14165 89
all 14166
imp 14167 89
+ 13637 2413
= 17 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14168 14174
imp 14175 89
imp 14176 89
imp 14164 14177
imp 14178 89
imp 14179 89
imp 261 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14161 14188
imp 13657 14189
all 14190
spec 14191 5 3291
spec 14150 1 14192
mp 13559 14193 3291
mp 13374 14194 3291
mp 13454 14124 14195
mp 13420 3291 14196
intro 14197
gen 14198
mp 13376 13381 14199
intro 14200
dne 14201
mp 13363 3291 14202
intro 14203
gen 14204
mp 13322 13327 14205
intro 14206
dne 14207
intro 14208
intro 14209
gen 14210
gen 14211
intro 14212
intro 14213
intro 14214
gen 14215
gen 14216
gen 14217
mp 2516 13296 14218
intro 14219
= 368 463
imp 14221 89
all 14222
imp 14223 89
= 1147 1173
imp 14225 89
all 14226
imp 14227 89
= 59 6038
imp 14229 89
all 14230
imp 14231 89
imp 14232 2106
all 14233
imp 483 2106
all 14235
imp 14234 14236
imp 14228 14237
imp 2108 8287
imp 7531 14239
all 14240
spec 2114 17 3291
spec 14241 69 14242
spec 14238 1 14243
= 69 69
spec 14222 5 3291
refl 69
law 14247
mp 14245 14246 14248
intro 14249
mp 14224 14244 14250
mp 2335 14251 3291
mp 2110 3291 14252
= 70 463
imp 14254 89
all 14255
imp 14256 89
= 368 1173
imp 14258 89
all 14259
imp 14260 89
imp 14234 2110
imp 14261 14262
imp 2108 14236
imp 6856 14264
all 14265
spec 2114 5 3291
spec 14266 69 14267
spec 14263 1 14268
= 6241 69
spec 14255 17 3291
= 1 463
spec 11703 5 11704
subst 14272 69 6241 14273 14248
mp 14270 14271 14274
intro 14275
mp 14257 14269 14276
mp 2335 14277 3291
mp 2108 14253 14278
intro 14279
intro 14280
mp 2339 3291 14281
imp 2333 289
imp 289 2333
imp 14284 89
imp 14283 14285
imp 398 8116
all 14287
imp 398 8176
all 14289
imp 14232 608
imp 608 14232
imp 14292 89
imp 14291 14293
imp 14294 89
imp 14290 14295
* 281 17
= 59 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 398
imp 398 14301
imp 14303 89
imp 14302 14304
imp 14305 89
imp 13961 14306
all 14307
spec 2328 127 3291
spec 14308 17 14309
spec 14296 1 14310
imp 289 8116
all 14312
imp 2110 2108
imp 1448 14314
spec 2114 1 3291
spec 2113 5 14316
spec 14315 127 14317
mp 398 14318 3291
imp 8287 14290
spec 2119 127 3291
spec 14320 5 14321
mp 2518 14322 3291
mp 14313 14319 14323
mp 14288 14311 14324
mp 14283 3291 3291
intro 14326
intro 14327
mp 14286 14325 14328
intro 14329
dne 14330
mp 2333 14331 3291
mp 289 10537 14332
mp 398 14333 3291
intro 14334
intro 14335
gen 14336
intro 14337
mp 2108 3291 3291
intro 14339
intro 14340
mp 2337 3291 14341
intro 14342
dne 14343
mp 2108 14338 14344
intro 14345
mp 2110 3291 3291
intro 14347
intro 14348
mp 2337 3291 14349
intro 14350
dne 14351
mp 2110 14346 14352
intro 14353
mp 2338 14354 3291
intro 14355
mp 2340 14282 14356
intro 14357
gen 14358
gen 14359
gen 14360
mp 2346 14220 14361
intro 14362
imp 2274 398
imp 398 2274
imp 14365 89
imp 14364 14366
= 59 2908
imp 14368 89
all 14369
imp 14370 89
imp 14371 289
imp 289 14371
imp 14373 89
imp 14372 14374
imp 14375 89
imp 14288 14376
= 59 161
imp 14378 89
all 14379
imp 14380 89
imp 14381 608
imp 608 14381
imp 14383 89
imp 14382 14384
imp 14385 89
imp 2117 14386
all 14387
spec 2317 5 3291
spec 14388 17 14389
spec 14377 1 14390
mp 2320 14391 3291
mp 14364 3291 3291
intro 14393
intro 14394
mp 14367 14392 14395
intro 14396
dne 14397
subst 1141 69 6241 14273 3291
mp 2274 14398 14399
intro 14400
mp 2321 3291 14401
= 70 163
imp 14403 89
all 14404
imp 14405 89
imp 1448 14406
spec 379 1 3291
spec 378 5 14408
spec 14407 17 14409
mp 398 14410 3291
subst 1141 6241 69 14274 14411
intro 14412
mp 2322 14402 14413
intro 14414
intro 14415
gen 14416
gen 14417
gen 14418
mp 2329 14363 14419
intro 14420
* 17 51
spec 53 17 3291
= 59 163
imp 14424 89
all 14425
imp 14426 89
imp 289 2293
imp 398 14428
all 14429
imp 14430 89
imp 2289 14431
imp 14432 89
imp 14433 89
imp 97 14434
imp 14435 89
= 55 127
imp 14437 89
all 14438
imp 14439 89
imp 608 2293
imp 289 14441
all 14442
imp 14443 89
imp 14440 14444
imp 14445 89
imp 14446 89
imp 2289 14447
imp 14448 89
* 142 51
= 59 14450
imp 14451 89
all 14452
imp 14453 89
imp 2333 14454
imp 14381 14455
imp 14449 14456
= 55 142
imp 14458 89
all 14459
imp 14460 89
imp 483 2293
imp 608 14462
all 14463
imp 14464 89
imp 14461 14465
imp 14466 89
imp 14467 89
imp 14440 14468
imp 14469 89
= 59 14422
imp 14471 89
all 14472
imp 14473 89
imp 2269 14474
imp 2274 14475
imp 14470 14476
all 14477
imp 285 608
imp 483 14479
all 14480
imp 14481 89
imp 2246 14482
imp 14483 89
imp 14484 89
imp 2250 14485
imp 14486 89
imp 2264 2274
imp 2269 14488
imp 14487 14489
all 14490
all 14491
spec 2281 1 3291
spec 2280 5 14493
spec 14492 51 14494
spec 14478 17 14495
spec 14457 1 14496
spec 2304 1 3291
spec 2303 5 14498
mp 2117 14499 3291
mp 14436 14497 14500
= 6849 70
spec 14425 17 3291
= 1 163
refl 70
law 14505
subst 14504 70 6849 11705 14506
mp 14502 14503 14507
intro 14508
mp 14427 14501 14509
mp 2309 14510 3291
subst 1141 14422 17 14423 14511
intro 14512
mp 2310 3291 14513
= 70 1145
imp 14515 89
all 14516
imp 14517 89
imp 4662 14518
spec 378 17 14408
spec 14519 5 14520
mp 289 14521 3291
intro 14522
mp 2311 14514 14523
intro 14524
intro 14525
gen 14526
gen 14527
gen 14528
mp 2318 14421 14529
intro 14530
spec 97 5 3291
mp 2289 3291 14532
mp 97 3291 5569
spec 2284 1 3291
spec 2283 51 14535
mp 398 10538 3291
mp 290 14536 14537
intro 14538
intro 14539
gen 14540
mp 2296 14534 14541
intro 14542
mp 2299 14533 14543
intro 14544
intro 14545
gen 14546
gen 14547
mp 2305 14531 14548
intro 14549
subst 1118 5 1 3291 4623
intro 14551
gen 14552
gen 14553
mp 2285 14550 14554
intro 14555
= 59 8999
imp 14557 89
all 14558
imp 14559 89
= 59 2911
imp 14561 89
all 14562
imp 14563 89
* 142 629
= 59 14565
imp 14566 89
all 14567
imp 14568 89
= 59 6748
imp 14570 89
all 14571
imp 14572 89
imp 14573 398
imp 14569 14574
all 14575
imp 14576 89
imp 14564 14577
imp 14578 89
imp 14579 89
imp 14560 14580
imp 14581 89
imp 14582 89
all 14583
= 59 8991
imp 14585 89
all 14586
imp 14587 89
imp 14588 2131
all 14589
imp 14590 89
imp 398 14591
imp 14592 89
imp 14593 89
imp 14569 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
* 5 142
spec 2226 14600 3291
spec 14599 9224 14601
= 70 2908
imp 14603 89
all 14604
imp 14605 89
= 368 2911
imp 14607 89
all 14608
imp 14609 89
= 368 8999
imp 14611 89
all 14612
imp 14613 89
mp 14579 3291 3291
intro 14615
intro 14616
mp 14581 3291 14617
intro 14618
dne 14619
mp 14576 3291 3291
intro 14621
intro 14622
mp 14578 14620 14623
intro 14624
dne 14625
spec 14575 17 14626
= 2260 2260
spec 14612 479 3291
refl 2260
law 14630
mp 14628 14629 14631
intro 14632
mp 14614 14627 14633
= 2265 2265
spec 14608 142 3291
refl 2265
law 14637
mp 14635 14636 14638
intro 14639
mp 14610 14634 14640
= 368 6185
imp 14642 89
all 14643
imp 14644 89
= 70 6185
imp 14646 89
all 14647
imp 14648 89
imp 1118 1853
imp 2156 14650
imp 1141 6087
imp 7531 14652
all 14653
spec 1592 17 3291
spec 14654 5 14655
spec 14651 2908 14656
= 368 6748
imp 14658 89
all 14659
imp 14660 89
= 368 14565
imp 14662 89
all 14663
imp 14664 89
= 59 2900
imp 14666 89
all 14667
imp 14668 89
imp 14669 289
imp 14588 14670
= 70 6748
imp 14672 89
all 14673
imp 14674 89
all 14671
imp 14676 89
imp 14675 14677
= 70 14565
imp 14679 89
all 14680
imp 14681 89
imp 14678 89
imp 14683 89
imp 14682 14684
mp 14683 3291 3291
intro 14686
intro 14687
mp 14685 3291 14688
intro 14689
dne 14690
mp 14676 3291 3291
intro 14692
intro 14693
mp 14678 14691 14694
intro 14695
dne 14696
spec 14671 17 14697
mp 14665 14698 3291
mp 14661 14699 3291
mp 372 14657 14700
= 59 6730
imp 14702 89
all 14703
imp 14704 89
* 10571 1
= 14706 1231
imp 14707 89
all 14708
imp 14709 89
imp 1141 14710
* 14297 1
= 14712 1389
imp 14713 89
all 14714
imp 14715 89
imp 1141 14716
all 14717
spec 2235 127 3291
spec 14718 1 14719
spec 14711 142 14720
imp 1922 285
imp 871 14722
= 1234 281
imp 14724 89
all 14725
imp 14726 89
all 14723
imp 14728 89
imp 14727 14729
= 1234 629
imp 14731 89
all 14732
imp 14733 89
imp 14730 89
imp 14735 89
imp 14734 14736
mp 14735 3291 3291
intro 14738
intro 14739
mp 14737 3291 14740
intro 14741
dne 14742
mp 14728 3291 3291
intro 14744
intro 14745
mp 14730 14743 14746
intro 14747
dne 14748
spec 14723 1 14749
* 1145 1
= 14751 14565
imp 14752 89
all 14753
imp 14754 89
imp 2186 89
imp 1357 89
imp 14710 1141
imp 14757 14758
imp 14716 1141
imp 6048 14760
all 14761
spec 2241 127 3291
spec 14762 1 14763
spec 14759 281 14764
mp 14756 14765 3291
= 1 1145
refl 368
law 14768
subst 14767 368 5 3291 14769
mp 14682 3291 3291
intro 14771
intro 14772
mp 14685 3291 14773
intro 14774
dne 14775
subst 14588 5 368 14770 14776
mp 14755 14766 14777
mp 1922 14750 14778
= 14751 6748
imp 14780 89
all 14781
imp 14782 89
spec 14759 479 14764
mp 14756 14784 3291
mp 14675 3291 3291
intro 14786
intro 14787
mp 14678 14691 14788
intro 14789
dne 14790
subst 14669 5 368 14770 14791
mp 14783 14785 14792
mp 285 14779 14793
mp 483 14721 14794
subst 14705 368 5 3291 14795
mp 14649 14701 14796
mp 14645 3291 14797
intro 14798
gen 14799
mp 1117 14641 14800
intro 14801
dne 14802
mp 14606 3291 14803
intro 14804
gen 14805
mp 14584 14602 14806
intro 14807
dne 14808
mp 2274 3291 14809
intro 14810
= 1 2270
= 8506 0
subst 14813 0 5 5593 7745
refl 6241
law 14815
subst 14812 6241 0 14814 14816
spec 102 1 3291
subst 1141 0 6241 14817 14818
mp 2274 3291 14819
intro 14820
mp 1572 14811 14821
intro 14822
dne 14823
intro 14824
intro 14825
intro 14826
gen 14827
gen 14828
gen 14829
gen 14830
gen 14831
mp 2282 14556 14832
intro 14833
spec 370 1 3291
= 142 208
imp 14836 89
all 14837
spec 213 127 3291
mp 14756 14839 3291
= 163 17
* 163 208
= 14842 235
* 161 208
* 127 208
= 14844 14845
= 161 127
imp 14846 14847
* 7454 208
= 14849 236
= 7454 5
imp 14850 14851
all 14852
spec 244 163 3291
spec 14853 17 14854
spec 14848 1 14855
* 161 1
= 14857 368
* 161 479
= 14859 1
* 1173 5
* 6038 17
= 14862 1
spec 5816 17 5817
subst 14863 161 2265 14864 3291
* 5 2908
= 1 14862
* 2908 5
* 6185 17
= 14869 1
* 127 14600
* 142 2260
= 14872 1
* 9224 142
* 2265 1
* 17 1147
= 14875 14876
* 163 1
* 127 59
= 14878 14879
all 14880
spec 86 5 3291
spec 14881 127 14882
spec 14877 142 14883
* 163 142
= 14859 5815
refl 14885
law 14887
subst 14886 163 9224 12101 14888
= 1 14859
* 142 70
= 14857 14891
spec 7450 5 7451
spec 14892 142 14893
subst 14890 14885 14871 14894 14888
subst 14873 14885 14874 14889 14895
subst 14873 14874 14866 14884 14896
* 127 1145
* 142 10571
= 14899 1147
spec 5816 5 5817
refl 14898
law 14902
subst 14900 1145 14600 14901 14903
spec 7485 5 7486
subst 14870 14898 14871 14904 14905
subst 14870 14871 14866 14897 14906
= 14862 6849
refl 14861
law 14909
subst 14908 1173 2908 7472 14910
subst 14863 14868 14866 14907 14911
subst 14867 14861 14866 14912 14910
subst 14860 14874 14866 14884 14889
subst 14860 14866 14861 14913 14914
subst 14860 14861 2265 14865 14915
subst 14858 142 208 3291 14916
mp 14843 14856 14917
mp 14841 3291 14918
intro 14919
gen 14920
mp 14838 14840 14921
intro 14922
dne 14923
mp 1138 14835 14924
intro 14925
mp 372 3291 14926
intro 14927
gen 14928
mp 2231 3291 14929
intro 14930
dne 14931
intro 14932
intro 14933
gen 14934
gen 14935
gen 14936
mp 2242 14834 14937
intro 14938
* 1173 1
= 14940 161
imp 14941 89
all 14942
imp 14943 89
spec 14942 1 3291
= 14861 1
* 127 70
* 142 163
= 14948 1147
refl 14947
law 14950
subst 14949 70 5 3291 14951
* 1 2270
= 1 14948
= 14948 1
* 127 6849
* 142 9224
= 14957 1
* 1 463
* 5 1173
= 14960 59
spec 12099 17 12100
refl 14959
law 14963
subst 14961 463 2270 14962 14964
* 8506 17
* 14600 1
* 5 1147
= 14967 14968
spec 86 1 3291
spec 85 127 14970
spec 14969 17 14971
* 368 17
* 1145 127
= 14974 8506
spec 12099 1 12100
refl 14973
law 14977
subst 14975 368 8506 14976 14978
= 1 14974
* 142 59
= 14751 14981
spec 7450 1 7451
spec 14982 17 14983
subst 14980 14973 14956 14984 14978
subst 14958 14973 14966 14979 14985
subst 14958 14966 14959 14972 14986
subst 14958 14959 14953 14965 14987
subst 14949 70 6849 11705 14951
subst 14955 14956 14953 14988 14989
subst 14954 14947 14953 14990 14951
* 2270 1
= 14868 1
* 17 8506
= 14871 1
* 6849 127
* 9224 1
* 5 368
= 14997 14998
spec 85 17 14970
spec 14999 127 15000
* 70 127
= 14885 5813
refl 15002
law 15004
subst 15003 70 6849 11705 15005
= 1 14885
all 14982
spec 86 17 3291
spec 15008 1 15009
spec 14880 127 15010
subst 15007 15002 14994 15011 15005
subst 14995 15002 14996 15006 15012
subst 14995 14996 14953 15001 15013
* 17 368
= 14898 368
refl 15015
law 15017
subst 15016 368 8506 14976 15018
* 2908 1
* 127 1147
= 15020 15021
spec 15008 127 15009
spec 15022 1 15023
subst 14993 15015 14994 15019 15024
subst 14993 14994 14953 15014 15025
= 14861 64
refl 2228
law 15028
subst 15027 463 2270 14962 15029
subst 14946 14992 14953 15026 15030
subst 14946 14953 14947 14991 15031
subst 14946 14947 163 14952 15032
mp 2229 14945 15033
intro 15034
mp 14944 3291 15035
intro 15036
gen 15037
mp 1140 3291 15038
intro 15039
dne 15040
intro 15041
gen 15042
gen 15043
gen 15044
mp 2236 14939 15045
intro 15046
= 25 17
imp 15048 89
all 15049
imp 15050 89
= 128 127
imp 15052 89
all 15053
imp 15054 89
imp 483 2131
all 15056
imp 15057 89
imp 398 15058
imp 15059 89
imp 15060 89
imp 608 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15055 15066
= 25 142
imp 15068 89
all 15069
imp 15070 89
imp 15071 2221
all 15072
spec 2224 5 3291
spec 15073 5 15074
spec 15067 1 15075
spec 107 5 3291
mp 15051 15076 15077
gen 15078
gen 15079
mp 2227 15047 15080
intro 15081
= 25 413
imp 15083 89
all 15084
imp 15085 89
imp 15086 2221
all 15087
all 15088
imp 2224 15089
all 15090
= 25 0
imp 15092 89
all 15093
imp 15094 89
imp 15095 2221
all 15096
all 15097
ind 2224
imp 289 2121
all 15100
imp 15101 89
imp 92 15102
imp 15103 89
imp 15104 89
imp 398 15105
imp 15106 89
spec 2219 1 3291
imp 289 289
imp 398 15109
all 15110
imp 15111 89
imp 4616 15112
imp 15113 89
imp 15114 89
imp 1141 15115
imp 15116 89
spec 1109 5 3291
mp 15095 15118 3291
subst 1060 5 0 15119 3821
spec 2129 1 3291
subst 15117 0 5 15120 15121
mp 15107 15108 15122
intro 15123
intro 15124
gen 15125
gen 15126
mp 15098 15099 15127
imp 1007 1080
= 1043 17
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 534 15134
imp 15135 89
imp 604 15136
imp 15137 89
imp 15129 15138
imp 15139 89
imp 15140 89
all 15141
spec 1077 1 3291
spec 1076 5 15143
imp 2212 89
all 15145
imp 15146 89
imp 2179 89
all 15148
= 25 479
imp 15150 89
all 15151
imp 15152 89
imp 15153 2221
= 25 281
imp 15155 89
all 15156
imp 15157 89
imp 15158 2221
all 15159
spec 15160 1 3291
spec 15154 17 15161
= 7 671
imp 15163 89
all 15164
imp 15165 89
spec 382 1 3291
spec 381 127 15167
= 128 671
imp 15169 89
all 15170
imp 15171 89
imp 745 201
imp 2192 15173
spec 5882 17 5883
spec 15174 413 15175
mp 15137 3291 3291
intro 15177
intro 15178
mp 15139 3291 15179
intro 15180
dne 15181
imp 10850 89
= 2 127
imp 15184 89
all 15185
imp 15186 89
spec 3898 17 3899
spec 112 17 3291
mp 15187 15188 15189
subst 206 0 17 3291 3941
mp 1007 3291 15191
intro 15192
mp 15183 15190 15193
mp 604 15182 15194
mp 534 3291 3291
intro 15196
intro 15197
mp 15135 15195 15198
intro 15199
dne 15200
mp 534 15176 15201
mp 15172 15202 3291
mp 15166 15168 15203
mp 478 15162 15204
imp 285 2163
all 15206
imp 15207 89
imp 608 15208
imp 15209 89
imp 15210 89
imp 483 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
spec 15214 1 3291
= 17 127
imp 1357 15218
+ 1234 127
= 15220 142
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 1172 15225
imp 15226 89
imp 1363 15227
imp 15228 89
imp 15219 15229
imp 15230 89
imp 285 398
imp 608 15232
all 15233
imp 15234 89
imp 483 15235
imp 15236 89
imp 15237 89
imp 289 15238
imp 15239 89
imp 15240 15213
imp 15231 15241
= 5 142
imp 6047 15243
+ 1391 17
= 15245 479
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 793 15250
imp 15251 89
imp 6054 15252
imp 15253 89
imp 15244 15254
imp 15255 89
imp 1922 398
imp 289 15257
all 15258
imp 15259 89
imp 285 15260
imp 15261 89
imp 15262 89
imp 398 15263
imp 15264 89
imp 1922 15232
all 15266
imp 15267 89
imp 483 15268
imp 15269 89
imp 15270 89
imp 285 15271
imp 15272 89
imp 15265 15273
imp 15256 15274
all 15275
= 281 0
imp 15277 2187
= 246 629
imp 15279 89
all 15280
imp 15281 89
+ 6409 17
= 15283 127
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 1965 15288
imp 15289 89
imp 15282 15290
imp 15291 89
imp 15278 15292
imp 15293 89
imp 871 398
imp 289 15295
all 15296
imp 15297 89
imp 1922 15298
imp 15299 89
imp 15300 89
imp 398 15301
imp 15302 89
imp 871 2140
all 15304
imp 15305 89
imp 289 15306
imp 15307 89
imp 15308 89
imp 1922 15309
imp 15310 89
imp 15303 15311
imp 15294 15312
all 15313
all 15314
spec 2217 127 3291
spec 15315 17 15316
spec 15276 5 15317
spec 15242 1 15318
mp 2204 15319 3291
mp 2179 15320 3291
mp 2212 15217 15321
intro 15322
mp 15216 3291 15323
intro 15324
gen 15325
mp 15149 15205 15326
intro 15327
dne 15328
mp 15147 3291 15329
intro 15330
gen 15331
mp 15142 15144 15332
intro 15333
dne 15334
mp 2221 3291 15335
intro 15336
subst 15117 0 5 5593 15121
mp 15107 15108 15338
intro 15339
mp 2221 3291 15340
intro 15341
mp 1572 15337 15342
intro 15343
dne 15344
intro 15345
gen 15346
gen 15347
intro 15348
gen 15349
mp 15091 15128 15350
mp 2225 15082 15351
intro 15352
imp 483 15232
all 15354
imp 15355 89
imp 483 15356
imp 15357 89
imp 15358 89
imp 608 15359
imp 15360 89
imp 15361 15213
imp 285 2131
all 15363
imp 15364 89
imp 398 15365
imp 15366 89
imp 15367 89
imp 483 15368
imp 15369 89
imp 289 15232
all 15371
imp 15372 89
imp 483 15373
imp 15374 89
imp 15375 89
imp 398 15376
imp 15377 89
imp 15370 15378
all 15379
spec 2151 17 3291
spec 15380 127 15381
spec 15362 1 15382
+ 142 1234
= 1308 15384
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
+ 142 1389
+ 479 1391
= 15392 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15240 15361
imp 15400 15401
+ 479 6817
+ 127 6409
= 15403 15404
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 483 15257
all 15412
imp 15413 89
imp 285 15414
imp 15415 89
imp 15416 89
imp 608 15417
imp 15418 89
imp 15419 15265
imp 15411 15420
all 15421
+ 142 6773
+ 127 6437
= 15423 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 608 15295
all 15432
imp 15433 89
imp 1922 15434
imp 15435 89
imp 15436 89
imp 289 15437
imp 15438 89
imp 15439 15303
imp 15431 15440
all 15441
all 15442
spec 2184 127 3291
spec 15443 5 15444
spec 15422 17 15445
spec 15402 1 15446
imp 1357 1041
= 1377 142
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 1182 15453
imp 15454 89
imp 1363 15455
imp 15456 89
imp 15448 15457
imp 15458 89
+ 17 1389
= 15460 15393
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15459 15467
imp 1008 2948
= 1062 479
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 494 15474
imp 15475 89
imp 355 15476
imp 15477 89
imp 15469 15478
imp 15479 89
+ 281 368
= 1129 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15480 15488
all 15489
spec 1224 17 3291
spec 15490 127 15491
spec 15468 5 15492
mp 2204 15493 3291
mp 15391 15447 15494
mp 2179 15495 3291
mp 2171 15383 15496
intro 15497
intro 15498
gen 15499
gen 15500
gen 15501
gen 15502
mp 2218 15353 15503
intro 15504
+ 127 69
+ 0 70
= 15506 15507
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
spec 1143 1 3291
spec 1142 5 15515
= 1458 15507
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
+ 142 70
= 15506 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
+ 142 163
+ 479 368
= 15532 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
+ 479 163
= 15541 1330
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
= 15532 1330
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15548 15555
imp 15540 15556
+ 479 1145
= 15558 1157
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
= 15558 1148
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 1155 15572
imp 15565 15573
all 15574
spec 1328 1 3291
spec 1327 5 15576
spec 15575 17 15577
spec 15557 0 15578
= 1129 15533
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15548 15586
spec 1167 1 3291
spec 1166 17 15588
spec 15587 5 15589
= 70 479
imp 15591 89
all 15592
imp 15593 89
+ 17 1391
= 1390 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 15548
imp 15594 15603
= 368 281
imp 15605 89
all 15606
imp 15607 89
+ 127 6817
+ 17 6409
= 15609 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 1155
imp 15608 15618
all 15619
spec 2161 1 3291
spec 2160 127 15621
spec 15620 17 15622
spec 15604 5 15623
mp 2168 3291 3291
intro 15625
intro 15626
mp 2170 3291 15627
intro 15628
dne 15629
mp 608 3291 3291
intro 15631
intro 15632
mp 2167 15630 15633
intro 15634
dne 15635
mp 608 15624 15636
mp 1251 15637 3291
mp 1466 15590 15638
mp 15531 15579 15639
spec 1263 1 3291
spec 1262 17 15641
mp 2170 3291 4997
intro 15643
dne 15644
mp 289 15642 15645
mp 15523 15640 15646
mp 15514 15516 15647
mp 398 3291 15648
mp 608 3291 15636
imp 285 289
imp 483 15651
all 15652
imp 15653 89
imp 15594 15654
imp 15655 89
imp 15656 89
imp 4662 15657
mp 15656 3291 3291
intro 15659
intro 15660
mp 15658 3291 15661
intro 15662
dne 15663
mp 15653 3291 3291
intro 15665
intro 15666
mp 15655 15664 15667
intro 15668
dne 15669
spec 15652 1 15670
+ 479 69
= 15672 15507
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
spec 1142 127 15515
= 15672 15524
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
+ 281 163
= 15688 15533
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
all 15693
imp 15694 89
= 15688 1330
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15548 15702
imp 15695 15703
+ 629 1145
= 15705 1157
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
= 15705 1148
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 1155 15719
imp 15712 15720
all 15721
spec 1327 127 15576
spec 15722 17 15723
spec 15704 0 15724
+ 479 70
= 1458 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
spec 15587 127 15589
= 70 281
imp 15735 89
all 15736
imp 15737 89
= 15403 15610
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 15548
imp 15738 15746
= 368 629
imp 15748 89
all 15749
imp 15750 89
+ 127 6773
+ 17 6437
= 15752 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 1155
imp 15751 15761
all 15762
spec 2160 142 15621
spec 15763 17 15764
spec 15747 127 15765
mp 483 15766 3291
+ 281 6817
= 15768 15610
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
+ 17 6817
+ 281 6409
= 15776 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15775 15784
+ 17 6773
= 15786 15424
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15760 15793
all 15794
spec 1167 142 3291
spec 15795 127 15796
spec 15785 17 15797
mp 1399 15798 3291
mp 15400 15767 15799
mp 15733 15734 15800
mp 15687 15725 15801
mp 289 15642 3291
mp 15523 15802 15803
mp 15679 15680 15804
mp 608 15671 15805
mp 483 15806 3291
intro 15807
intro 15808
gen 15809
mp 2173 15650 15810
intro 15811
mp 2176 15649 15812
intro 15813
intro 15814
intro 15815
gen 15816
gen 15817
gen 15818
gen 15819
mp 2185 15505 15820
intro 15821
+ 127 1391
= 15392 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
+ 142 6409
= 15403 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
+ 281 6773
+ 479 6437
= 15839 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
* 629 463
+ 479 15848
= 15849 15831
imp 15850 89
all 15851
imp 15852 89
spec 15845 69 3291
* 281 69
+ 142 15855
* 281 70
+ 127 15857
= 15856 15858
spec 15851 70 3291
= 15849 1
* 14297 5
+ 142 15862
* 629 127
* 15864 17
+ 479 15865
= 15866 1
+ 479 14297
= 15868 1
= 15392 1
+ 127 14712
* 15864 5
+ 142 15872
= 15873 1
* 17 281
* 1 15875
+ 15876 127
* 629 163
+ 142 15878
= 1 15879
= 15879 1
+ 127 15876
spec 10324 15876 10325
= 15879 143
= 15878 1
* 281 6849
* 629 9224
= 15887 1
* 1 14297
* 5 15864
= 15890 59
spec 6742 17 6743
refl 15889
law 15893
subst 15891 14297 15875 15892 15894
* 6763 17
* 5 629
* 15897 1
* 5 6409
= 15898 15899
spec 85 281 14970
spec 15900 17 15901
* 1391 17
* 6817 127
= 15904 8506
spec 6742 1 6743
refl 15903
law 15907
subst 15905 1391 6763 15906 15908
= 1 15904
spec 6777 1 6778
spec 6820 17 15911
subst 15910 15903 15886 15912 15908
subst 15888 15903 15896 15909 15913
subst 15888 15896 15889 15902 15914
subst 15888 15889 15876 15895 15915
= 15878 6409
refl 15857
law 15918
subst 15917 70 6849 11705 15919
subst 15885 15886 15876 15916 15920
refl 15858
law 15922
subst 15884 15857 15876 15921 15923
subst 15881 15882 15877 15883 15924
subst 15880 15858 15877 15925 15923
= 15873 143
= 15872 1
* 15875 1
* 5651 5
= 15930 1
* 17 6763
* 127 15897
= 15933 1
* 6849 281
spec 14999 281 15000
* 70 281
* 163 629
= 15938 6741
refl 15937
law 15940
subst 15939 70 6849 11705 15941
= 1 15938
spec 14880 281 15010
subst 15943 15937 15932 15944 15941
subst 15934 15937 15935 15942 15945
subst 15934 15935 15876 15936 15946
* 17 1391
* 127 6817
= 15949 368
refl 15948
law 15951
subst 15950 1391 6763 15906 15952
* 5651 1
* 127 6409
= 15954 15955
spec 15008 281 15009
spec 15956 1 15957
subst 15931 15948 15932 15953 15958
subst 15931 15932 15876 15947 15959
= 15872 64
refl 14712
law 15962
subst 15961 14297 15875 15892 15963
subst 15928 15929 15876 15960 15964
refl 15871
law 15966
subst 15927 14712 15876 15965 15967
subst 15874 15882 15877 15883 15968
subst 15874 15877 15858 15926 15969
+ 142 64
= 15392 15971
= 1 15864
refl 14297
law 15974
subst 15973 14297 479 3291 15975
refl 1244
law 15977
subst 15972 479 14297 15976 15978
subst 15870 15871 15858 15970 15979
subst 15869 1244 15858 15980 3291
+ 479 6849
= 15866 15982
refl 15863
law 15984
subst 15983 14297 479 3291 15985
subst 15867 1243 15858 15981 15986
* 5 15875
+ 15988 142
= 1 15866
+ 142 15988
spec 10012 15988 10013
= 15866 10010
= 15865 1
* 15875 5
* 5651 17
= 15996 1
* 5 281
* 17 15998
* 17 629
* 127 16000
= 16001 1
* 6241 281
= 14992 15015
spec 14881 17 14882
spec 16004 281 16005
* 69 281
* 463 629
= 16008 6741
refl 16007
law 16010
subst 16009 69 6241 14273 16011
= 1 16008
= 2228 14947
spec 15008 5 15009
spec 16014 281 16015
subst 16013 16007 15999 16016 16011
subst 16002 16007 16003 16012 16017
subst 16002 16003 15988 16006 16018
* 17 1389
* 629 17
* 127 16021
= 16022 368
spec 6742 5 6743
refl 16020
law 16025
subst 16023 1389 15998 16024 16026
spec 15956 5 15957
subst 15997 16020 15999 16027 16028
subst 15997 15999 15988 16019 16029
= 15865 6849
refl 15862
law 16032
subst 16031 14297 15875 15892 16033
subst 15994 15995 15988 16030 16034
subst 15993 15862 15988 16035 15985
subst 15867 15991 15989 15992 16036
subst 15990 15863 15989 16037 15985
= 15849 10010
= 15848 1
* 281 6241
* 629 2270
= 16042 1
* 5 14297
* 17 15864
= 16045 70
refl 16044
law 16047
subst 16046 14297 15875 15892 16048
* 15998 17
* 16000 1
* 17 6409
= 16051 16052
spec 14881 281 14882
spec 16053 17 16054
* 1389 17
* 16021 127
= 16057 8506
refl 16056
law 16059
subst 16058 1389 15998 16024 16060
= 1 16057
* 16021 1
* 629 70
= 16063 16064
spec 6777 5 6778
spec 16065 17 16066
subst 16062 16056 16041 16067 16060
subst 16043 16056 16050 16061 16068
subst 16043 16050 16044 16055 16069
subst 16043 16044 15988 16049 16070
= 15848 6409
refl 15855
law 16073
subst 16072 69 6241 14273 16074
subst 16040 16041 15988 16071 16075
refl 15856
law 16077
subst 16039 15855 15988 16076 16078
subst 15861 15991 15989 15992 16079
subst 15861 15989 15863 16038 16080
subst 15861 15863 15858 15987 16081
mp 15859 15860 16082
intro 16083
mp 15853 15854 16084
intro 16085
mp 15847 3291 16086
intro 16087
gen 16088
mp 1247 3291 16089
intro 16090
dne 16091
mp 15838 3291 16092
intro 16093
gen 16094
mp 1250 3291 16095
intro 16096
dne 16097
mp 15830 3291 16098
intro 16099
gen 16100
mp 2155 3291 16101
intro 16102
dne 16103
intro 16104
intro 16105
gen 16106
gen 16107
gen 16108
gen 16109
mp 2162 15822 16110
intro 16111
mp 2136 3291 3291
intro 16113
intro 16114
mp 2138 3291 16115
intro 16116
dne 16117
mp 2135 16118 7666
intro 16119
dne 16120
mp 398 3291 16121
mp 2138 3291 4997
intro 16123
dne 16124
mp 289 3291 16125
imp 608 289
imp 483 16127
all 16128
imp 16129 89
imp 1448 16130
imp 16131 89
imp 16132 89
imp 4662 16133
mp 16132 3291 3291
intro 16135
intro 16136
mp 16134 3291 16137
intro 16138
dne 16139
mp 16129 3291 3291
intro 16141
intro 16142
mp 16131 16140 16143
intro 16144
dne 16145
spec 16128 1 16146
mp 608 16147 3291
mp 289 16148 3291
intro 16149
intro 16150
gen 16151
mp 2142 16126 16152
intro 16153
mp 2145 16122 16154
intro 16155
intro 16156
gen 16157
gen 16158
gen 16159
mp 2152 16112 16160
intro 16161
mp 102 3291 14818
spec 92 1 3291
mp 92 3291 16164
gen 5530
mp 2123 16165 16166
intro 16167
mp 2126 16163 16168
intro 16169
gen 16170
mp 2130 16162 16171
intro 16172
intro 14537
intro 16174
gen 16175
intro 16176
gen 16177
gen 16178
mp 2120 16173 16179
intro 16180
imp 6087 1141
imp 15594 16182
spec 1592 1 3291
spec 1591 127 16184
spec 16183 17 16185
mp 608 16186 3291
mp 2156 16187 3291
mp 289 10537 16188
mp 398 16189 3291
intro 16190
intro 16191
gen 16192
intro 16193
intro 16194
gen 16195
gen 16196
gen 16197
mp 2115 16181 16198
intro 16199
= 12475 2068
imp 16201 89
all 16202
imp 16203 89
+ 2073 671
= 17 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16204 16210
imp 16211 89
imp 16212 89
imp 2065 16213
imp 16214 89
imp 16215 89
imp 261 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 2664 2650
imp 16225 89
imp 16226 89
imp 261 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 2761 119
imp 16235 16236
= 672 8150
imp 16238 89
all 16239
imp 16240 89
+ 8155 142
= 17 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16241 16247
imp 16248 89
imp 16249 89
imp 8147 16250
imp 16251 89
imp 16252 89
imp 261 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 8175 119
imp 16261 16262
all 16263
spec 3747 183 3748
spec 16264 1 16265
spec 16237 6 16266
mp 2093 16267 3291
imp 2664 8334
imp 16269 89
imp 16270 89
imp 261 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 8118 16279
imp 8451 16280
imp 903 3394
all 16282
all 16283
imp 16284 954
imp 16285 89
imp 16286 89
imp 261 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 1924 16295
imp 9432 16296
all 16297
spec 969 127 3291
spec 16298 17 16299
spec 16281 5 16300
mp 2051 16301 3291
mp 2011 16302 3291
mp 16224 16268 16303
intro 16304
mp 2095 3291 16305
spec 16237 5 16266
mp 2093 16307 3291
imp 8120 2761
imp 8451 16309
imp 16284 923
imp 16311 89
imp 16312 89
imp 261 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 1926 16321
imp 9432 16322
all 16323
spec 938 127 3291
spec 16324 17 16325
spec 16310 5 16326
mp 2051 16327 3291
mp 2013 16328 3291
mp 8104 16308 16329
intro 16330
mp 2096 16306 16331
intro 16332
intro 16333
intro 16334
gen 16335
gen 16336
gen 16337
gen 16338
mp 2105 16200 16339
intro 16340
imp 2093 119
imp 8104 16342
all 16343
all 16344
imp 2055 16345
all 16346
imp 7941 7812
imp 16348 89
imp 16349 89
imp 261 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 7963 119
imp 16358 16359
all 16360
all 16361
ind 2055
imp 7990 206
spec 1960 17 3291
spec 16364 1 16365
mp 7963 16366 3291
subst 1080 1 0 16367 3790
spec 16364 5 16365
mp 16358 16369 3291
subst 1189 0 1 16368 16370
intro 16371
intro 16372
gen 16373
gen 16374
mp 16362 16363 16375
imp 8118 12725
imp 8120 1189
imp 16378 89
imp 16377 16379
imp 16380 89
imp 16381 89
imp 8451 16382
imp 16383 89
imp 16384 89
all 16385
imp 8178 209
imp 8180 119
imp 16388 89
imp 16387 16389
imp 16390 89
imp 16391 89
imp 13374 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 2761 16397
imp 8203 209
imp 8205 119
imp 16400 89
imp 16399 16401
imp 16402 89
imp 16403 89
imp 3743 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16321 16409
all 16410
spec 2026 127 3291
spec 16411 17 16412
spec 16398 5 16413
mp 8104 16414 3291
imp 13785 89
imp 16416 89
imp 13374 16417
imp 16418 89
imp 16419 89
all 16420
imp 12993 209
imp 12994 119
imp 16423 89
imp 16422 16424
imp 16425 89
imp 16426 89
imp 12991 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 8175 16432
imp 9943 209
imp 9945 119
imp 16435 89
imp 16434 16436
imp 16437 89
imp 16438 89
imp 3663 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 10234 16444
all 16445
spec 2026 142 3291
spec 16446 127 16447
spec 16433 5 16448
mp 16235 16449 3291
= 127 17
mp 13785 3291 13912
intro 16452
dne 16453
mp 8180 16454 3291
subst 1041 17 1 16455 10863
= 3324 3399
imp 16457 89
all 16458
imp 16459 89
+ 3404 479
= 17 16461
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 16460 16466
imp 16467 89
imp 16468 89
imp 12980 16469
imp 16470 89
imp 16471 89
imp 261 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 12991 1189
imp 16480 16481
imp 14161 119
imp 13825 16483
all 16484
spec 16485 5 3291
spec 16482 1 16486
mp 8140 16487 3291
mp 13374 16488 3291
subst 1189 1 17 16456 16489
imp 8178 13501
imp 8180 1188
imp 16492 89
imp 16491 16493
mp 16492 3291 3291
intro 16495
intro 16496
mp 16494 3291 16497
intro 16498
dne 16499
mp 8180 16500 3291
subst 5814 5 17 16490 16501
mp 16451 3291 16502
intro 16503
mp 13785 3291 14007
intro 16505
dne 16506
mp 8178 16507 3291
subst 1041 17 208 16508 10863
= 183 208
subst 16510 5 1 16489 8511
subst 8542 208 17 16509 16511
mp 16491 3291 3291
intro 16513
intro 16514
mp 16494 3291 16515
intro 16516
dne 16517
mp 8178 16518 3291
subst 5814 6 17 16512 16519
mp 16451 3291 16520
intro 16521
mp 8180 16504 16522
intro 16523
dne 16524
intro 16525
mp 16416 3291 3291
intro 16527
intro 16528
mp 16418 3291 16529
intro 16530
dne 16531
mp 16416 16526 16532
intro 16533
mp 13374 3291 3291
intro 16535
intro 16536
mp 16418 3291 16537
intro 16538
dne 16539
mp 13374 16534 16540
intro 16541
mp 16419 16542 3291
mp 16451 3291 16543
intro 16544
gen 16545
mp 16421 16450 16546
intro 16547
dne 16548
intro 16549
mp 16381 3291 3291
intro 16551
intro 16552
mp 16383 3291 16553
intro 16554
dne 16555
mp 16381 16550 16556
intro 16557
mp 8451 3291 3291
intro 16559
intro 16560
mp 16383 3291 16561
intro 16562
dne 16563
mp 8451 16558 16564
intro 16565
mp 16384 16566 3291
mp 37 3291 16567
intro 16568
gen 16569
mp 16386 16415 16570
intro 16571
dne 16572
intro 16573
intro 16574
gen 16575
gen 16576
intro 16577
gen 16578
mp 16347 16376 16579
gen 16580
mp 2057 16341 16581
intro 16582
imp 16386 89
imp 8178 10846
imp 8180 3546
imp 16586 89
imp 16585 16587
imp 16588 89
imp 16589 89
imp 13374 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
* 673 17
s 16596
= 7 16597
imp 16598 89
all 16599
imp 16600 89
* 1 16597
+ 16602 5
= 127 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16601 16608
imp 16609 89
imp 16610 89
all 16611
= 479 273
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 271 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
all 16622
spec 450 5 3291
spec 16623 1 16624
spec 448 127 16625
imp 12993 14836
imp 12994 5814
imp 16628 89
imp 16627 16629
imp 16630 89
imp 16631 89
imp 12991 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
spec 16635 1 3291
= 142 254
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 252 16643
imp 16644 89
= 281 273
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 271 16650
imp 16651 89
= 281 304
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 302 16657
imp 16658 89
imp 2573 16659
= 281 318
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 317 16665
imp 16666 89
imp 2575 16667
imp 16668 89
imp 16660 16669
imp 16670 89
imp 16652 16671
imp 2522 16672
all 16673
all 16674
= 184 2542
imp 16676 89
all 16677
imp 16678 89
+ 2547 17
= 142 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 16679 16685
imp 16686 89
imp 16687 89
imp 16675 16688
imp 16689 89
imp 16690 89
imp 16645 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
spec 13372 17 3291
s 7725
= 246 16698
imp 16699 89
all 16700
imp 16701 89
* 1 16698
+ 16703 0
= 127 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16702 16709
imp 16710 89
* 296 142
s 16712
= 295 16713
imp 16714 89
all 16715
imp 16716 89
* 1 16713
+ 16718 6
= 479 16719
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 16717 16724
imp 16725 89
imp 1971 16726
= 7 16713
imp 16728 89
all 16729
imp 16730 89
+ 16718 5
= 479 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16731 16737
imp 16738 89
imp 1973 16739
imp 16740 89
imp 16727 16741
imp 16742 89
imp 857 16743
imp 1965 16744
all 16745
all 16746
imp 16747 16611
imp 16748 89
imp 16749 89
imp 16711 16750
imp 16751 89
spec 16694 5 3291
mp 16711 3291 3291
= 775 2626
imp 16755 89
all 16756
imp 16757 89
= 7 499
imp 16759 89
all 16760
imp 16761 89
* 1 499
+ 16763 5
= 281 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16762 16769
imp 16770 89
* 940 479
s 16772
= 295 16773
imp 16774 89
all 16775
imp 16776 89
* 1 16773
+ 16778 6
= 281 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
imp 16777 16784
imp 16785 89
imp 13893 16786
= 7 16773
imp 16788 89
all 16789
imp 16790 89
+ 16778 5
= 281 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
imp 13895 16799
imp 16800 89
imp 16787 16801
imp 16802 89
imp 16771 16803
imp 16758 16804
* 296 281
s 16806
= 295 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 6
= 629 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 3387 16820
= 7 16807
imp 16822 89
all 16823
imp 16824 89
+ 16812 5
= 629 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16825 16831
imp 16832 89
imp 3389 16833
imp 16834 89
imp 16821 16835
imp 16836 89
imp 638 16837
imp 8144 16838
all 16839
spec 16840 5 3291
spec 16805 1 16841
+ 629 1
= 16843 2058
imp 16844 89
all 16845
imp 16846 89
= 775 800
imp 16848 89
all 16849
imp 16850 89
+ 800 1
= 16852 5
imp 16853 89
all 16854
imp 16855 89
imp 16856 5879
imp 16851 16857
= 672 17
imp 16859 89
all 16860
imp 16861 89
= 672 5
imp 16863 89
all 16864
imp 16865 89
imp 123 16866
imp 16862 16867
all 16868
spec 140 6 3291
spec 16869 281 16870
spec 16858 899 16871
mp 1965 16872 3291
spec 117 281 3291
mp 16847 16873 16874
mp 2062 16842 16875
mp 857 16876 3291
intro 16877
intro 16878
gen 16879
gen 16880
mp 16747 3291 16881
mp 16610 16882 3291
intro 16883
mp 16749 16754 16884
intro 16885
mp 16752 16753 16886
intro 16887
mp 16696 16697 16888
intro 16889
mp 13374 3291 16890
* 2066 17
s 16892
= 295 16893
imp 16894 89
all 16895
imp 16896 89
* 1 16893
+ 16898 6
= 127 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16897 16904
imp 16905 89
= 672 16893
imp 16907 89
all 16908
imp 16909 89
+ 16898 142
= 127 16911
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 16910 16916
imp 16917 89
* 2634 127
s 16919
= 3324 16920
imp 16921 89
all 16922
imp 16923 89
* 1 16920
+ 16925 479
= 142 16926
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 16924 16931
imp 16932 89
= 7 16920
imp 16934 89
all 16935
imp 16936 89
+ 16925 5
= 142 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16937 16943
imp 16944 89
imp 16945 5814
imp 16933 16946
* 8148 142
s 16948
= 184 16949
imp 16950 89
all 16951
imp 16952 89
* 1 16949
+ 16954 17
= 479 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
imp 16953 16960
imp 16961 89
= 7 16949
imp 16963 89
all 16964
imp 16965 89
+ 16954 5
= 479 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 16966 16972
imp 16973 89
imp 16974 119
imp 16962 16975
all 16976
= 184 499
imp 16978 89
all 16979
imp 16980 89
+ 16763 17
= 281 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16981 16987
imp 16988 89
imp 16771 119
imp 16989 16990
all 16991
all 16992
= 629 573
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 571 16998
imp 16999 89
= 629 727
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 726 17005
imp 17006 89
imp 17007 119
imp 17000 17008
all 17009
all 17010
all 17011
spec 740 17 3291
spec 17012 5 17013
spec 16993 671 17014
spec 16977 127 17015
spec 16947 208 17016
mp 16918 17017 3291
imp 8178 16906
= 7 16893
imp 17020 89
all 17021
imp 17022 89
+ 16898 5
= 127 17024
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 17023 17029
imp 17030 89
imp 8180 17031
imp 17032 89
imp 17019 17033
= 3324 673
imp 17035 89
all 17036
imp 17037 89
= 3497 899
imp 17039 89
all 17040
imp 17041 89
* 899 127
s 17043
= 7 17044
imp 17045 89
all 17046
imp 17047 89
* 1 17044
+ 17049 5
= 142 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17048 17055
imp 17056 89
= 295 16920
imp 17058 89
all 17059
imp 17060 89
+ 16925 6
= 142 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17061 17067
imp 17068 89
imp 12993 17069
imp 12994 16945
imp 17071 89
imp 17070 17072
imp 17073 89
imp 17057 17074
imp 17042 17075
imp 2062 16744
all 17077
spec 17078 142 3291
spec 17076 1 17079
spec 107 671 3291
mp 17038 17080 17081
mp 16610 17082 3291
mp 17019 3291 3291
intro 17084
intro 17085
mp 17034 17083 17086
intro 17087
dne 17088
mp 8178 17089 3291
mp 16906 17018 17090
intro 17091
mp 16585 3291 17092
spec 16947 1 17016
mp 16918 17094 3291
mp 17032 3291 3291
intro 17096
intro 17097
mp 17034 17083 17098
intro 17099
dne 17100
mp 8180 17101 3291
mp 17031 17095 17102
intro 17103
mp 16586 17093 17104
intro 17105
mp 16589 16891 17106
intro 17107
mp 16592 16638 17108
intro 17109
mp 16637 3291 17110
intro 17111
gen 17112
mp 16612 16626 17113
intro 17114
dne 17115
intro 17116
mp 922 3291 3291
intro 17118
intro 17119
mp 924 3291 17120
intro 17121
dne 17122
mp 922 17117 17123
intro 17124
mp 906 3291 3291
intro 17126
intro 17127
mp 924 3291 17128
intro 17129
dne 17130
mp 906 17125 17131
intro 17132
mp 925 3291 3291
intro 17134
intro 17135
mp 927 3291 17136
intro 17137
dne 17138
mp 925 17133 17139
intro 17140
mp 261 3291 3291
intro 17142
intro 17143
mp 927 3291 17144
intro 17145
dne 17146
mp 261 17141 17147
intro 17148
mp 928 17149 3291
mp 16595 3291 17150
intro 17151
gen 17152
mp 930 3291 17153
intro 17154
dne 17155
mp 16584 3291 17156
intro 17157
gen 17158
mp 933 3291 17159
intro 17160
dne 17161
intro 17162
gen 17163
gen 17164
gen 17165
mp 2027 16583 17166
intro 17167
= 672 16698
imp 17169 89
all 17170
imp 17171 89
+ 16703 142
= 127 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17172 17178
imp 17179 89
= 7 16698
imp 17181 89
all 17182
imp 17183 89
+ 16703 5
= 127 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 3546
imp 17180 17193
s 8527
= 184 17195
imp 17196 89
all 17197
imp 17198 89
* 1 17195
+ 17200 17
= 142 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17199 17206
imp 17207 89
= 7 17195
imp 17209 89
all 17210
imp 17211 89
+ 17200 5
= 142 17213
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
imp 17212 17218
imp 17219 89
imp 17220 119
imp 17208 17221
all 17222
= 281 573
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 571 17228
imp 17229 89
= 281 727
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 726 17235
imp 17236 89
imp 17237 119
imp 17230 17238
all 17239
all 17240
all 17241
spec 740 5 3291
spec 17242 1 17243
spec 738 0 17244
spec 17223 17 17245
spec 17194 0 17246
mp 1946 17247 3291
mp 261 17248 3291
intro 17249
mp 1946 3291 3291
intro 17251
intro 17252
mp 1948 3291 17253
intro 17254
dne 17255
mp 1946 17250 17256
intro 17257
mp 1934 3291 3291
intro 17259
intro 17260
mp 1948 3291 17261
intro 17262
dne 17263
mp 1934 17258 17264
intro 17265
mp 1949 3291 3291
intro 17267
intro 17268
mp 1951 3291 17269
intro 17270
dne 17271
mp 1949 17266 17272
intro 17273
mp 1951 3291 17144
intro 17275
dne 17276
mp 261 17274 17277
intro 17278
mp 1952 17279 3291
mp 1007 3291 17280
intro 17281
gen 17282
mp 1954 3291 17283
intro 17284
dne 17285
mp 1008 3291 17286
intro 17287
gen 17288
mp 1957 3291 17289
intro 17290
dne 17291
intro 17292
gen 17293
gen 17294
mp 1961 17168 17295
intro 17296
+ 248 1
= 17298 69
imp 17299 89
all 17300
imp 17301 89
= 7 248
imp 17303 89
all 17304
imp 17305 89
= 184 16698
imp 17307 89
all 17308
imp 17309 89
+ 16698 1
= 17311 5
imp 17312 89
all 17313
imp 17314 89
imp 17315 201
imp 17310 17316
s 55
spec 5882 17318 5883
spec 17317 59 17319
= 208 17318
spec 11495 17318 11496
= 1 248
= 248 1
= 248 208
spec 56 1 3291
refl 17318
law 17327
subst 17325 55 1 17326 17328
subst 17324 208 3974 4970 17329
subst 17324 3974 246 4951 17330
subst 17323 17318 246 17331 17328
subst 4925 246 17318 17332 4971
mp 17321 17322 17333
mp 17306 17320 17334
= 993 69
imp 17336 89
all 17337
imp 17338 89
= 17311 463
imp 17340 89
all 17341
imp 17342 89
= 1014 5
imp 17344 89
all 17345
imp 17346 89
imp 17347 17315
imp 17343 17348
+ 17195 1
= 17350 17
imp 17351 89
all 17352
imp 17353 89
= 17350 5
imp 17355 89
all 17356
imp 17357 89
imp 123 17358
imp 17354 17359
all 17360
spec 140 17318 3291
spec 17361 59 17362
spec 17349 59 17363
= 17311 163
imp 17365 89
all 17366
imp 17367 89
imp 123 17368
imp 355 17369
imp 2350 17370
= 17311 1145
imp 17372 89
all 17373
imp 17374 89
imp 123 17375
imp 355 17376
imp 2947 17377
all 17378
all 17371
all 17380
spec 1688 51 3291
spec 17381 5 17382
spec 17379 1 17383
spec 17371 1 17384
mp 1667 17385 4947
mp 206 3291 3942
intro 17387
mp 3896 3902 17388
mp 359 17386 17389
spec 107 1 3291
mp 107 17390 17391
mp 17302 17364 17392
= 59 59
= 69 1
imp 17395 17347
spec 125 59 3291
spec 17396 59 17397
mp 17394 17398 7649
mp 17339 17393 17399
mp 17302 17335 17400
intro 17401
intro 17402
gen 17403
gen 17404
mp 1918 17297 17405
intro 17406
spec 1777 1 3291
mp 1522 17408 3291
subst 398 5 981 3291 3291
mp 986 17409 17410
intro 17411
intro 17412
intro 17413
gen 17414
gen 17415
mp 1910 17407 17416
intro 17417
all 3968
imp 17419 89
spec 1889 1 3291
spec 1888 51 17421
mp 1523 3291 3291
intro 17423
intro 17424
mp 1526 3861 17425
intro 17426
dne 17427
imp 3299 89
mp 1548 3291 3291
intro 17430
intro 17431
mp 1550 3291 17432
intro 17433
dne 17434
spec 1547 981 17435
mp 980 3689 3291
mp 986 17436 17437
mp 1757 3291 3291
intro 17439
intro 17440
mp 1767 3291 17441
intro 17442
dne 17443
mp 1757 3305 17444
mp 3300 17445 3310
intro 17446
mp 17429 17438 17447
subst 1762 981 1 17448 3309
mp 1762 3291 17449
intro 17450
mp 1494 17428 17451
mp 1522 17422 17452
mp 17420 17453 4009
intro 17454
intro 17455
gen 17456
mp 1904 17418 17457
intro 17458
imp 490 89
mp 1816 3291 3291
intro 17461
intro 17462
mp 1818 3291 17463
intro 17464
dne 17465
imp 402 394
spec 221 5 3291
spec 17467 17 17468
mp 17460 17469 3291
mp 132 17466 17470
subst 1080 1 0 17471 3790
subst 980 0 1 17472 4552
mp 980 3291 17473
intro 17474
= 128 142
imp 17476 89
all 17477
imp 17478 89
imp 17479 487
imp 147 206
imp 17481 89
imp 17480 17482
imp 17483 89
imp 17484 980
= 127 1518
imp 17486 89
all 17487
imp 17488 89
imp 17489 1782
imp 1782 17489
imp 17491 89
imp 17490 17492
imp 17493 89
all 17485
imp 17495 17494
imp 17494 17495
imp 17497 89
imp 17496 17498
imp 15153 475
= 10010 17
imp 17501 89
all 17502
imp 17503 89
imp 17504 206
imp 17505 89
imp 17500 17506
imp 17507 89
imp 17508 980
all 17509
= 142 1518
imp 17511 89
all 17512
imp 17513 89
imp 17514 1522
imp 1522 17514
imp 17516 89
imp 17515 17517
imp 17518 89
imp 17510 17519
imp 17519 17510
imp 17521 89
imp 17520 17522
imp 17523 89
imp 478 17524
spec 1885 17 3291
spec 17525 5 17526
mp 490 17527 3291
mp 17497 3291 3291
intro 17529
intro 17530
mp 17499 17528 17531
intro 17532
dne 17533
mp 17490 3291 3805
mp 17491 17535 3805
intro 17536
mp 17494 17534 17537
spec 17485 1 17538
mp 1819 17539 3291
mp 980 3291 17540
intro 17541
mp 17460 17475 17542
intro 17543
dne 17544
intro 17545
gen 17546
intro 17547
intro 17548
gen 17549
gen 17550
mp 1890 17459 17551
intro 17552
imp 1837 89
imp 17554 1782
imp 1782 17554
imp 17556 89
imp 17555 17557
spec 1527 5 3291
mp 17556 3291 3291
intro 17560
intro 17561
mp 17558 17559 17562
intro 17563
dne 17564
mp 1782 17565 3291
imp 15071 391
= 143 17
imp 17568 89
all 17569
imp 17570 89
imp 17571 206
imp 17572 89
imp 17567 17573
imp 17574 89
imp 17575 980
all 17576
imp 4579 980
imp 980 4579
imp 17579 89
imp 17578 17580
imp 17581 89
imp 17577 17582
imp 17582 17577
imp 17584 89
imp 17583 17585
imp 17586 89
imp 394 17587
spec 1872 5 3291
spec 17588 1 17589
mp 219 17590 3291
mp 1866 3291 3291
intro 17592
intro 17593
mp 1869 17591 17594
intro 17595
dne 17596
mp 1865 17597 3291
mp 1839 3291 3291
intro 17599
intro 17600
mp 1841 17598 17601
intro 17602
dne 17603
mp 980 17604 3291
mp 1837 17566 17605
intro 17606
mp 1494 17428 17607
intro 17608
mp 1874 3291 17609
mp 17555 3291 3291
intro 17611
intro 17612
mp 17558 17559 17613
intro 17614
dne 17615
mp 1522 3867 3291
mp 1838 3291 3291
intro 17618
intro 17619
mp 1841 17598 17620
intro 17621
dne 17622
mp 1837 17623 3291
mp 980 17617 17624
intro 17625
mp 17554 17616 17626
intro 17627
mp 1875 17610 17628
intro 17629
intro 17630
mp 1879 3291 17631
mp 1867 3291 3291
intro 17633
intro 17634
mp 1869 17591 17635
intro 17636
dne 17637
mp 1837 17566 3291
intro 17639
mp 1875 3291 3291
intro 17641
intro 17642
mp 1877 3291 17643
intro 17644
dne 17645
mp 1522 17646 3291
mp 1782 17640 17647
intro 17648
mp 1529 3696 17649
intro 17650
mp 1838 3291 17651
mp 980 17617 3291
intro 17653
mp 1874 3291 3291
intro 17655
intro 17656
mp 1877 3291 17657
intro 17658
dne 17659
mp 1782 17660 3291
mp 1522 17654 17661
intro 17662
mp 3468 3479 17663
intro 17664
mp 1839 17652 17665
intro 17666
mp 1842 17638 17667
intro 17668
mp 1880 17632 17669
intro 17670
intro 17671
gen 17672
gen 17673
mp 1886 17553 17674
intro 17675
imp 17575 89
all 17677
imp 17678 89
spec 1823 5 3291
spec 17679 1 17680
imp 4579 1837
imp 1837 4579
imp 17683 89
imp 17682 17684
imp 17685 89
+ 142 1503
+ 127 982
= 17687 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 17686
imp 17686 17695
imp 17697 89
imp 17696 17698
+ 479 1503
= 17700 1826
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
= 142 976
imp 17708 89
all 17709
imp 17710 89
imp 17711 980
imp 980 17711
imp 17713 89
imp 17712 17714
imp 17715 89
imp 17707 17716
imp 17716 17707
imp 17718 89
imp 17717 17719
imp 17720 89
spec 1848 17 3291
spec 17721 5 17722
mp 17696 3291 3291
intro 17724
intro 17725
mp 17699 17723 17726
intro 17727
dne 17728
+ 142 982
= 1825 17730
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
= 17687 1826
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
+ 17 1503
= 17745 17730
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17744 17752
= 17745 17688
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 1833 17760
all 17761
spec 1167 981 3291
spec 17762 5 17763
spec 17753 17 17764
imp 17737 986
imp 986 17737
imp 17767 89
imp 17766 17768
+ 479 982
= 17687 17770
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 986
imp 986 17777
imp 17779 89
imp 17778 17780
imp 17781 89
imp 487 17782
= 17700 17688
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17790 986
imp 986 17790
imp 17792 89
imp 17791 17793
imp 17794 89
imp 133 17795
all 17796
imp 17695 986
imp 986 17695
imp 17799 89
imp 17798 17800
imp 17801 89
imp 120 17802
all 17803
all 17804
spec 1862 981 3291
spec 17805 5 17806
spec 17797 17 17807
spec 17783 1 17808
mp 1815 3291 3291
intro 17810
intro 17811
mp 1818 3291 17812
intro 17813
dne 17814
mp 490 17815 3291
mp 216 17809 17816
mp 17767 3291 3291
intro 17818
intro 17819
mp 17769 17817 17820
intro 17821
dne 17822
spec 17485 1 3291
mp 1819 17824 3291
mp 980 3689 17825
mp 986 17823 17826
mp 17737 17765 17827
mp 17695 17729 17828
mp 17686 3291 17829
intro 17830
gen 17831
mp 1821 17681 17832
intro 17833
dne 17834
intro 17835
mp 1866 3291 17836
mp 17766 3291 3291
intro 17838
intro 17839
mp 17769 17817 17840
intro 17841
dne 17842
= 17745 17770
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17707 17850
spec 17762 17 17763
spec 17851 5 17852
mp 17697 3291 3291
intro 17854
intro 17855
mp 17699 17723 17856
intro 17857
dne 17858
mp 17686 17859 3291
mp 17695 17853 17860
mp 17737 17843 17861
mp 986 5033 17862
intro 17863
gen 17864
intro 17865
mp 1867 17837 17866
intro 17867
intro 17868
gen 17869
gen 17870
mp 1873 17676 17871
intro 17872
+ 148 1234
= 1243 17874
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 1853
imp 1853 17881
imp 17883 89
imp 17882 17884
+ 479 17
+ 17886 1391
= 1390 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 6087
imp 6087 17894
imp 17896 89
imp 17895 17897
imp 17898 89
+ 1265 6409
= 15609 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 12500
imp 12500 17907
imp 17909 89
imp 17908 17910
imp 17911 89
all 17912
spec 1280 127 3291
spec 17913 17 17914
spec 17899 1 17915
mp 17882 3291 3291
intro 17917
intro 17918
mp 17885 17916 17919
intro 17920
dne 17921
= 1 150
refl 25
law 17924
subst 17923 25 5 3291 17925
subst 15602 5 25 17926 3291
mp 17881 17922 17927
intro 17928
mp 1854 3291 17929
mp 17883 3291 3291
intro 17931
intro 17932
mp 17885 17916 17933
intro 17934
dne 17935
mp 1853 17936 3291
subst 15602 25 5 3291 17937
intro 17938
mp 1855 17930 17939
intro 17940
intro 17941
gen 17942
gen 17943
gen 17944
gen 17945
mp 1863 17873 17946
intro 17947
+ 0 982
= 17745 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 986
spec 1143 981 3291
spec 17957 1 17958
= 1825 17949
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17744 1833
imp 17737 17967
imp 1833 17744
imp 17695 17969
all 17970
all 17971
spec 1328 981 3291
spec 17972 1 17973
spec 17971 5 17974
spec 17968 0 17975
spec 17753 1 17764
mp 1833 17977 3291
mp 17760 17976 17978
imp 986 17956
spec 1263 981 3291
spec 17980 5 17981
mp 1837 3467 3291
mp 3316 17982 17983
mp 17966 17979 17984
mp 17956 17959 17985
mp 986 5033 17986
intro 17987
mp 1838 3291 17988
mp 3458 3291 3291
intro 17990
intro 17991
mp 3460 3461 17992
intro 17993
dne 17994
spec 17957 5 17958
imp 1833 17707
imp 17790 17997
all 17998
spec 17972 5 17973
spec 17999 1 18000
spec 17970 0 18001
spec 17762 1 17763
spec 17761 5 18003
mp 17760 18004 17978
mp 1833 18002 18005
spec 17980 1 17981
mp 986 18007 17437
mp 17956 18006 18008
mp 17966 17996 18009
mp 3316 17995 18010
intro 18011
mp 1839 17989 18012
intro 18013
intro 18014
mp 1843 3291 18015
+ 51 1503
= 18017 1826
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
+ 51 982
= 1825 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
= 17687 18025
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18024 17744
imp 18039 18040
spec 17999 51 18000
spec 18041 1 18042
imp 1079 1060
= 1090 127
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 1089 18049
imp 18050 89
imp 1085 18051
imp 18052 89
imp 18044 18053
imp 18054 89
imp 18055 89
all 18056
imp 1478 89
all 18058
imp 18059 89
spec 1077 5 3291
spec 18060 981 18061
imp 1079 1041
= 1090 142
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 1089 18068
imp 18069 89
imp 1085 18070
imp 18071 89
imp 18063 18072
imp 18073 89
imp 18074 290
imp 4579 89
all 18075
imp 18076 18077
imp 18077 18076
imp 18079 89
imp 18078 18080
spec 1501 17 3291
mp 18078 3291 3291
intro 18083
intro 18084
mp 18081 18082 18085
intro 18086
dne 18087
mp 18076 18088 3291
spec 18075 1 18089
mp 18055 18090 3291
spec 17761 17 18003
imp 18074 17850
spec 15490 981 15491
spec 18093 1 18094
mp 18055 18095 3291
mp 17752 18092 18096
subst 17707 1 51 18091 18097
mp 18039 3291 18098
intro 18099
gen 18100
mp 18057 18062 18101
intro 18102
dne 18103
mp 18032 18043 18104
= 17745 18025
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
spec 17761 51 18003
imp 1101 89
all 18114
spec 1076 981 15143
imp 18055 290
all 18117
imp 17554 18118
imp 18118 17554
imp 18120 89
imp 18119 18121
spec 1501 5 3291
mp 18119 3291 3291
intro 18124
intro 18125
mp 18122 18123 18126
intro 18127
dne 18128
mp 17683 3291 3291
intro 18130
intro 18131
mp 17685 3291 18132
intro 18133
dne 18134
mp 1837 18135 3291
mp 4579 3291 18136
intro 18137
mp 17554 18129 18138
spec 18117 1 18139
mp 1101 18140 3291
imp 18055 17752
imp 1478 15586
all 18143
spec 1224 5 3291
spec 18144 981 18145
spec 18142 1 18146
mp 1101 18147 3291
mp 17760 18004 18148
subst 17744 1 51 18141 18149
mp 18032 3291 18150
intro 18151
gen 18152
mp 18115 18116 18153
intro 18154
dne 18155
mp 18112 18113 18156
mp 18024 18105 18157
mp 1833 3291 18158
intro 18159
+ 0 1503
= 18161 1826
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
= 17687 17949
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18168 17744
imp 18175 18176
spec 17999 0 18000
spec 18177 1 18178
mp 17966 18179 17984
spec 17761 0 18003
mp 1841 3291 17620
intro 18182
dne 18183
mp 1837 18184 3291
mp 980 3689 18185
mp 986 18007 18186
mp 17956 18181 18187
mp 18168 18180 18188
mp 1833 3291 18189
intro 18190
mp 17554 18160 18191
intro 18192
dne 18193
intro 18194
mp 1844 18016 18195
intro 18196
gen 18197
gen 18198
mp 1849 17948 18199
intro 18200
spec 17467 1 17468
mp 215 18202 3291
imp 17484 89
all 18204
imp 18205 89
spec 18204 1 3291
mp 1815 3291 3805
mp 132 3291 3291
intro 18209
dne 18210
intro 18211
mp 1816 18208 18212
intro 18213
mp 1819 18207 18214
intro 18215
mp 18206 3291 18216
intro 18217
gen 18218
mp 218 18203 18219
intro 18220
dne 18221
mp 1822 3291 18222
intro 18223
= 4955 5
imp 219 18225
= 0 0
imp 123 18227
imp 18228 89
imp 18226 18229
imp 18230 89
spec 1820 0 3291
= 4957 1
spec 228 5 3851
mp 219 18234 3291
mp 123 18235 3291
subst 18233 1 5 18236 4961
intro 18237
mp 18226 3291 18238
intro 3941
mp 18228 18239 18240
intro 18241
mp 18231 18232 18242
intro 18243
mp 1822 3291 18244
intro 18245
mp 215 18224 18246
intro 18247
dne 18248
gen 18249
gen 18250
mp 1824 18201 18251
intro 18252
= 1540 1791
imp 18254 89
all 18255
imp 18256 89
imp 1796 1544
imp 18257 18258
imp 123 1544
imp 1667 18260
all 18261
spec 140 981 3291
spec 18262 1791 18263
spec 18259 1 18264
= 1540 6
imp 18266 89
all 18267
imp 18268 89
imp 359 18269
spec 190 51 3291
spec 18270 981 18271
mp 1085 18272 4940
mp 18257 18265 18273
mp 1796 18274 3291
mp 1544 5549 18275
mp 3301 18276 5557
intro 18277
mp 1545 5894 18278
imp 4568 89
spec 4567 1 3291
spec 1785 1 3291
spec 1784 5 18282
mp 3316 3291 17983
intro 18284
mp 17554 17616 18285
mp 1782 18283 18286
mp 398 18287 3291
mp 1522 7664 18288
intro 18289
mp 1805 5011 18290
intro 18291
mp 1808 18281 18292
intro 18293
intro 18294
mp 398 18295 7669
intro 18296
mp 1551 18297 7674
intro 18298
mp 1770 18299 3291
mp 18280 3291 18300
intro 18301
gen 18302
mp 1772 18279 18303
intro 18304
dne 18305
mp 1811 3291 18306
intro 18307
= 981 5
= 981 1
imp 18310 89
imp 1796 18311
spec 204 981 3291
spec 18312 5 18313
mp 3876 18314 3291
= 1 1503
subst 4494 51 1 5557 5351
refl 982
law 18318
subst 18316 982 981 18317 18319
subst 18310 982 5 3291 18320
mp 18309 18315 18321
intro 18322
mp 1545 5894 18323
imp 608 1529
imp 18325 89
imp 18326 89
imp 1551 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
spec 18330 1 3291
imp 1118 1141
imp 1448 18334
spec 1591 5 16184
spec 18335 17 18336
mp 398 18337 3291
* 5 981
= 18339 17
spec 1446 981 3291
* 17 981
= 18342 1
+ 5 5
* 981 17
= 1 18345
= 18345 1
* 3977 5
* 3977 17
= 18349 1
+ 247 247
+ 7725 7725
= 18352 1
+ 5 247
+ 17 7725
= 18355 25
refl 18354
law 18357
subst 18356 247 5 9303 18358
= 18352 11057
refl 18351
law 18361
subst 18360 247 5 9303 18362
subst 18353 18354 18344 18359 18363
spec 5268 5 5274
subst 18350 18351 18344 18364 18365
= 18345 6849
refl 1503
law 18368
subst 18367 981 3977 3998 18369
subst 18347 18348 18344 18366 18370
subst 18346 1503 18344 18371 18369
* 5 3977
* 17 3977
= 18374 1
+ 4696 4696
+ 14422 14422
= 18377 1
+ 5 4696
+ 17 14422
= 18380 25
refl 18379
law 18382
subst 18381 4696 5 4697 18383
+ 1 14422
= 18377 18385
refl 18376
law 18387
subst 18386 4696 5 4697 18388
subst 18378 18379 18344 18384 18389
* 17 246
+ 14422 70
= 18391 18392
* 127 8
+ 163 368
= 18394 18395
all 18396
spec 74 5 3291
spec 18397 51 18398
spec 18393 51 18399
subst 18375 18376 18344 18390 18400
= 18342 70
refl 18339
law 18403
subst 18402 981 3977 3998 18404
subst 18343 18373 18344 18401 18405
subst 18343 18344 1503 18372 18406
subst 18343 1503 17 3291 18407
mp 18340 18341 18408
intro 18409
mp 1448 18338 18410
mp 289 3291 18411
spec 1789 1 3291
mp 1551 18413 3291
= 1798 127
imp 18415 89
all 18416
imp 18417 89
= 1798 142
imp 18419 89
all 18420
imp 18421 89
spec 18420 1 3291
* 1797 5
= 18424 1
* 981 59
* 981 69
= 18427 1
= 18427 982
refl 18426
law 18430
subst 18429 59 17 3291 18431
subst 18428 18345 127 3291 18432
= 1 18427
* 981 64
= 18435 18424
subst 1060 5 981 3291 3821
* 981 1503
= 18438 1
+ 1 976
+ 1 18440
= 1 18424
* 5147 1
* 5147 5
= 18444 1
* 5146 1
+ 55 18446
* 5146 5
+ 247 18448
= 18449 1
+ 1 18446
+ 5 18448
= 18452 8
= 18448 1
+ 55 5266
+ 247 18348
= 18456 1
+ 1 5266
+ 5 18348
= 18459 8
= 18348 1
= 18351 1
+ 1 55
= 18354 8
refl 18463
law 18465
subst 18464 55 1 17326 18466
+ 1 247
= 18351 18468
refl 5267
law 18470
subst 18469 55 1 17326 18471
subst 18462 18463 976 18467 18472
spec 5268 1 5274
subst 18461 5267 976 18473 18474
refl 18458
law 18476
subst 18460 5266 976 18475 18477
+ 1 18348
= 18456 18479
refl 18455
law 18481
subst 18480 55 1 17326 18482
subst 18457 18458 18440 18478 18483
= 18446 18455
spec 5272 3977 5273
spec 18485 1 18486
subst 18454 18455 18440 18484 18487
refl 18451
law 18489
subst 18453 18446 18440 18488 18490
+ 1 18448
= 18449 18492
refl 18447
law 18494
subst 18493 55 1 17326 18495
subst 18450 18451 18441 18491 18496
= 18443 18447
spec 5272 5146 5273
spec 18498 1 18499
subst 18445 18447 18441 18497 18500
= 18424 64
refl 1798
law 18503
subst 18502 1797 5147 5220 18504
subst 18425 18443 18441 18501 18505
subst 18442 1798 18441 18506 18504
* 3977 976
* 3977 18344
= 18509 1
+ 976 976
+ 18344 1
+ 5 8
= 18512 18513
spec 22 1 10366
spec 18514 976 18515
* 51 976
+ 18517 18517
* 51 18344
+ 18519 18519
= 18520 1
+ 976 18517
+ 18344 18519
= 18523 18512
= 18519 1
spec 5252 1 5253
spec 5251 1 18526
subst 18525 5267 976 18473 18527
refl 18522
law 18529
subst 18524 18517 976 18528 18530
+ 1 18519
= 18520 18532
refl 18518
law 18534
subst 18533 18517 976 18528 18535
subst 18521 18522 18511 18531 18536
spec 5268 976 5274
subst 18510 18518 18511 18537 18538
subst 18510 18511 18441 18516 18539
* 3977 982
* 3977 1503
= 18542 5266
= 1503 1
= 1503 64
subst 18545 981 3977 3998 18319
subst 18544 5266 976 18475 18546
refl 18541
law 18548
subst 18543 982 976 18547 18549
* 1 1503
= 18438 18551
* 981 982
refl 18553
law 18554
subst 18552 981 3977 3998 18555
subst 18439 18541 18508 18550 18556
subst 18439 18508 18441 18540 18557
subst 18439 18441 1798 18507 18558
subst 18436 981 5 18437 18559
subst 18434 18426 1798 18560 18431
subst 18425 18426 127 18433 18561
mp 18415 18423 18562
intro 18563
mp 18422 3291 18564
intro 18565
gen 18566
mp 397 3291 18567
intro 18568
dne 18569
mp 18418 3291 18570
intro 18571
mp 1787 18414 18572
mp 1522 18412 18573
intro 18574
mp 4563 5011 18575
intro 18576
mp 4566 18333 18577
intro 18578
intro 18579
mp 398 18580 7669
intro 18581
mp 1551 18582 7674
intro 18583
mp 1770 18584 3291
mp 18332 3291 18585
intro 18586
gen 18587
mp 1772 18324 18588
intro 18589
dne 18590
mp 18280 3291 18591
intro 18592
gen 18593
mp 985 3291 18594
intro 18595
dne 18596
mp 1811 3291 18597
intro 18598
mp 1776 18308 18599
intro 18600
dne 18601
intro 18602
intro 18603
gen 18604
mp 1814 18253 18605
intro 18606
intro 17452
intro 18608
gen 18609
mp 1790 18607 18610
intro 18611
imp 1118 986
imp 4583 18613
spec 4597 5 4598
spec 18614 1 18615
mp 3316 18616 17983
mp 1141 18617 3291
mp 986 17409 18618
intro 18619
mp 17554 17616 18620
intro 18621
intro 18622
gen 18623
gen 18624
mp 1786 18612 18625
intro 18626
mp 986 5033 3291
mp 980 17617 18628
intro 18629
intro 18630
gen 18631
mp 1778 18627 18632
intro 18633
imp 494 1774
all 18635
all 18636
imp 5851 1774
spec 18636 208 3291
spec 18638 1 18639
mp 5847 18640 5855
gen 18641
intro 18642
all 18638
imp 18636 18644
all 18645
imp 5865 1774
all 18647
ind 18636
mp 18648 18649 5892
spec 1587 1 3291
mp 359 3894 17389
mp 3302 18652 3951
mp 1544 18651 18653
mp 1552 18654 3291
imp 1551 1739
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 534 1774
spec 18661 1 3291
mp 494 18662 3291
mp 1544 5549 3291
mp 3301 18664 5557
intro 18665
mp 1545 18663 18666
imp 608 89
imp 1551 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
spec 18671 1 3291
mp 1448 18338 3291
mp 289 5011 18675
intro 18676
mp 18657 18674 18677
intro 18678
intro 18679
mp 398 18680 7669
intro 18681
mp 1551 18682 7674
intro 18683
mp 1770 18684 3291
mp 18673 3291 18685
intro 18686
gen 18687
mp 1772 18667 18688
intro 18689
dne 18690
intro 18691
mp 494 3291 3291
intro 18693
intro 18694
mp 1578 3291 18695
intro 18696
dne 18697
mp 494 18692 18698
intro 18699
mp 1578 3291 5552
intro 18701
dne 18702
mp 1544 18700 18703
intro 18704
mp 1579 3291 3291
intro 18706
intro 18707
mp 1581 3291 18708
intro 18709
dne 18710
mp 1579 18705 18711
intro 18712
mp 1581 3291 7666
intro 18714
dne 18715
mp 398 18713 18716
intro 18717
mp 1582 18718 3291
mp 18660 3291 18719
intro 18720
gen 18721
mp 1584 18655 18722
intro 18723
dne 18724
mp 1773 3291 18725
intro 18726
imp 92 89
imp 1551 18728
imp 18729 89
spec 1771 1 3291
mp 92 5011 16164
intro 18732
mp 18730 18731 18733
intro 18734
mp 1773 3291 18735
intro 18736
mp 1552 18727 18737
intro 18738
dne 18739
mp 1773 3291 18740
intro 18741
imp 1768 1776
imp 18743 89
spec 1771 981 3291
mp 1768 3291 3291
subst 986 0 1 3934 4501
mp 986 18746 18747
intro 18748
mp 18744 18745 18749
intro 18750
mp 1773 3291 18751
intro 18752
mp 207 18742 18753
intro 18754
dne 18755
intro 18756
intro 18757
imp 1013 1774
spec 18759 1 3291
mp 534 18760 7776
intro 18761
gen 18762
mp 18636 18758 18763
intro 18764
gen 18765
intro 18766
gen 18767
mp 18646 18650 18768
mp 18637 18643 18769
mp 1775 18634 18770
intro 18771
= 8 51
imp 18773 89
all 18774
imp 18775 89
imp 1761 89
imp 18776 18777
imp 1544 18778
all 18779
= 1792 5144
imp 18781 89
all 18782
imp 18783 89
= 1792 1610
imp 18785 89
all 18786
imp 18787 89
imp 219 18777
imp 1544 18789
all 18790
imp 18791 1768
imp 18788 18792
imp 1757 18793
spec 1752 981 3291
spec 18794 51 18795
+ 981 0
= 18797 981
spec 1755 0 3291
= 18797 1
= 18797 4955
refl 18797
law 18802
subst 18801 981 3977 3998 18803
subst 18800 5196 3977 5200 18804
subst 18800 3977 981 5341 18805
mp 18798 18799 18806
intro 18807
mp 1757 18796 18808
+ 1791 51
= 18810 5144
spec 18782 51 3291
= 18810 1
= 1 5144
subst 18814 5144 5147 5289 5286
= 18810 3974
refl 18810
law 18817
subst 18816 1791 5146 5215 18818
subst 18813 5150 5147 5174 18819
subst 18813 5147 5144 18815 18820
mp 18811 18812 18821
intro 18822
mp 18784 18809 18823
= 1540 51
imp 18825 89
all 18826
imp 18827 89
spec 196 51 3291
spec 18262 1 18263
spec 18261 51 18830
mp 1544 18831 3291
mp 18776 18832 3291
mp 18828 18829 18833
intro 18834
intro 18835
intro 18836
gen 18837
mp 18780 18824 18838
mp 1768 18772 18839
intro 18840
= 1616 142
imp 18842 89
all 18843
imp 18844 89
= 672 1610
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 18845 18850
imp 18851 89
imp 18852 123
all 18853
imp 18854 1739
imp 1544 18855
all 18856
imp 18857 89
imp 1667 18858
imp 18859 89
imp 1748 18860
imp 18860 1748
imp 18862 89
imp 18861 18863
spec 1737 5 3291
mp 18862 3291 3291
intro 18866
intro 18867
mp 18864 18865 18868
intro 18869
dne 18870
imp 394 18668
imp 1544 18872
spec 18873 1 3291
mp 1544 18874 3291
imp 5879 89
imp 18876 394
spec 1538 5 3291
spec 18877 1 18878
imp 18852 89
all 18880
spec 1655 17 3291
= 672 142
imp 18883 89
all 18884
imp 18885 89
spec 196 127 3291
* 413 413
+ 18888 1
= 18889 142
imp 18890 89
all 18891
imp 18892 89
= 672 18888
imp 18894 89
all 18895
imp 18896 89
* 671 671
= 3324 18898
imp 18899 89
all 18900
imp 18901 89
+ 18898 1
= 18903 5
imp 18904 89
all 18905
imp 18906 89
= 3324 5
imp 18908 89
all 18909
imp 18910 89
imp 18907 18911
imp 18902 18912
= 3497 17
imp 18914 89
all 18915
imp 18916 89
= 3497 5
imp 18918 89
all 18919
imp 18920 89
imp 123 18921
imp 18917 18922
all 18923
* 183 183
spec 140 413 3291
spec 18924 18925 18926
spec 18913 127 18927
mp 18897 18928 3291
= 18889 454
imp 18930 89
all 18931
imp 18932 89
= 18903 1703
imp 18934 89
all 18935
imp 18936 89
= 1704 5
imp 18938 89
all 18939
imp 18940 89
imp 18941 18907
imp 18937 18942
* 673 673
+ 18944 1
= 18945 17
imp 18946 89
all 18947
imp 18948 89
= 18945 5
imp 18950 89
all 18951
imp 18952 89
imp 123 18953
imp 18949 18954
all 18955
* 1 1
spec 140 18925 3291
spec 18956 18957 18958
spec 18943 127 18959
= 18903 69
imp 18961 89
all 18962
imp 18963 89
imp 16866 18964
imp 16862 18965
= 3324 127
imp 18967 89
all 18968
imp 18969 89
+ 16596 1
= 18971 163
imp 18972 89
all 18973
imp 18974 89
imp 123 18975
imp 18970 18976
all 18977
= 3497 127
imp 18979 89
all 18980
imp 18981 89
* 899 17
+ 18983 1
= 18984 163
imp 18985 89
all 18986
imp 18987 89
imp 123 18988
imp 18982 18989
all 18990
all 18991
spec 172 183 3291
spec 18992 1 18993
spec 18978 183 18994
spec 18966 1 18995
imp 136 16866
imp 1676 18997
= 3324 17
imp 18999 89
all 19000
imp 19001 89
imp 123 18911
imp 19002 19003
all 19004
spec 140 183 3291
spec 19005 5 19006
spec 18998 1 19007
mp 5875 19008 3291
= 1616 479
imp 19010 89
all 19011
imp 19012 89
= 3324 1610
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
imp 19013 19018
imp 19019 89
imp 19020 136
spec 19021 1 3291
mp 18852 19022 3291
mp 123 19009 19023
mp 5879 18996 19024
mp 5879 19025 19024
mp 18933 18960 19026
mp 18845 3291 3291
intro 19028
intro 19029
mp 18851 3291 19030
intro 19031
dne 19032
mp 18845 19027 19033
mp 18893 18929 19034
mp 18886 18887 19035
mp 89 3291 19036
intro 19037
gen 19038
mp 18881 18882 19039
intro 19040
dne 19041
intro 19042
mp 1536 18879 19043
mp 219 18875 19044
mp 289 19045 3291
intro 19046
intro 19047
intro 19048
gen 19049
mp 18857 4942 19050
intro 19051
mp 18860 18871 19052
intro 19053
intro 19054
intro 19055
gen 19056
gen 19057
mp 1753 18841 19058
intro 19059
mp 1544 3291 5555
imp 1719 89
all 19062
spec 1655 5 3291
imp 5879 1552
imp 2350 19065
imp 1118 19066
spec 1671 5 3291
spec 19067 17 19068
mp 1448 19069 3291
mp 1667 19070 3291
= 775 183
imp 19072 89
all 19073
imp 19074 89
imp 201 5879
imp 19075 19076
spec 16869 208 16870
spec 19077 17 19078
imp 136 7771
spec 190 5 3291
spec 19080 1 19081
imp 18852 136
spec 19083 1 3291
mp 1719 19084 3291
mp 123 19082 19085
mp 188 19079 19086
imp 18852 1013
spec 1701 17 3291
mp 2350 19089 10859
spec 19088 1 19090
mp 1719 19091 3291
mp 534 19087 19092
mp 850 19071 19093
mp 2356 19094 3291
mp 89 3291 19095
intro 19096
gen 19097
mp 19063 19064 19098
intro 19099
dne 19100
intro 19101
intro 19102
intro 19103
gen 19104
mp 1729 19061 19105
intro 19106
intro 19107
mp 1733 3291 19108
mp 1544 18651 3291
mp 1552 19110 3291
imp 19020 123
all 19112
imp 19113 18668
imp 1544 19114
spec 19115 1 3291
mp 2350 10853 3291
mp 604 10851 19117
mp 10850 19118 10864
intro 19119
mp 2237 7654 19120
mp 206 19121 3942
intro 19122
mp 3896 3902 19123
mp 359 3894 19124
imp 5879 1190
spec 204 5 3291
spec 19126 17 19127
mp 850 19128 3291
subst 4613 51 1 5557 4697
subst 7647 59 5 19130 7649
subst 1189 59 17 3291 19131
mp 2187 19129 19132
intro 19133
mp 290 19134 3949
intro 19135
mp 3302 19125 19136
mp 1544 19116 19137
= 1704 142
imp 19139 89
all 19140
imp 19141 89
* 127 127
+ 19143 1
= 19144 479
imp 19145 89
all 19146
imp 19147 89
imp 19148 19021
= 1704 281
imp 19150 89
all 19151
imp 19152 89
= 1616 281
imp 19154 89
all 19155
imp 19156 89
= 3497 1610
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 19157 19162
imp 19163 89
imp 19164 123
imp 19153 19165
all 19166
spec 1723 127 3291
spec 19167 5 19168
spec 19149 1 19169
all 1016
imp 19171 89
= 1704 463
imp 19173 89
all 19174
imp 19175 89
= 19144 1173
imp 19177 89
all 19178
imp 19179 89
+ 1173 1
= 19181 5
imp 19182 89
all 19183
imp 19184 89
= 19144 5
imp 19186 89
all 19187
imp 19188 89
imp 19185 19189
imp 19180 19190
* 142 142
+ 19192 1
= 19193 17
imp 19194 89
all 19195
imp 19196 89
= 19193 5
imp 19198 89
all 19199
imp 19200 89
imp 123 19201
imp 19197 19202
all 19203
spec 140 454 3291
spec 19204 69 19205
spec 19191 127 19206
= 19144 1145
imp 19208 89
all 19209
imp 19210 89
imp 136 19211
imp 17479 19212
= 143 479
imp 19214 89
all 19215
imp 19216 89
= 162 1231
imp 19218 89
all 19219
imp 19220 89
imp 123 19221
imp 19217 19222
all 19223
= 10010 127
imp 19225 89
all 19226
imp 19227 89
+ 10571 1
= 19229 163
imp 19230 89
all 19231
imp 19232 89
imp 123 19233
imp 19228 19234
all 19235
all 19236
spec 172 5 3291
spec 19237 17 19238
spec 19224 5 19239
spec 19213 5 19240
imp 132 89
imp 745 89
imp 19243 478
spec 221 17 3291
spec 19244 5 19245
mp 19242 19246 3291
mp 490 19241 19247
mp 15051 19248 15077
mp 19176 19207 19249
= 69 127
= 463 1
imp 19252 19185
spec 125 69 3291
spec 19253 127 19254
mp 19251 19255 3291
mp 19172 19250 19256
mp 19142 19170 19257
mp 18852 19258 3291
intro 19259
gen 19260
mp 18854 19138 19261
mp 289 19262 7653
mp 89 3291 19263
intro 19264
all 19083
spec 19115 5 3291
mp 1667 19267 3291
= 19144 142
imp 19269 89
all 19270
imp 19271 89
= 19193 479
imp 19273 89
all 19274
imp 19275 89
imp 19020 745
imp 19276 19277
spec 19167 17 19168
spec 19278 1 19279
= 19144 463
imp 19281 89
all 19282
imp 19283 89
= 19193 1173
imp 19285 89
all 19286
imp 19287 89
imp 19185 19201
imp 19288 19289
* 479 479
+ 19291 1
= 19292 17
imp 19293 89
all 19294
imp 19295 89
= 19292 5
imp 19297 89
all 19298
imp 19299 89
imp 123 19300
imp 19296 19301
all 19302
spec 140 1703 3291
spec 19303 69 19304
spec 19290 127 19305
= 143 142
imp 19307 89
all 19308
imp 19309 89
= 19193 1145
imp 19311 89
all 19312
imp 19313 89
imp 745 19314
imp 19310 19315
= 10010 479
imp 19317 89
all 19318
imp 19319 89
= 19229 1231
imp 19321 89
all 19322
imp 19323 89
imp 123 19324
imp 19320 19325
all 19326
= 10022 127
imp 19328 89
all 19329
imp 19330 89
+ 14297 1
= 19332 163
imp 19333 89
all 19334
imp 19335 89
imp 123 19336
imp 19331 19337
all 19338
all 19339
spec 172 17 3291
spec 19340 17 19341
spec 19327 17 19342
spec 19316 5 19343
spec 107 17 3291
mp 15055 19344 19345
mp 132 19346 3291
mp 19284 19306 19347
mp 19172 19348 19256
mp 19272 19280 19349
mp 18852 19350 3291
intro 19351
gen 19352
mp 19266 19268 19353
mp 1448 19354 3291
mp 89 3291 19355
intro 19356
mp 215 19265 19357
intro 19358
dne 19359
mp 89 3291 19360
intro 19361
gen 19362
mp 397 3291 19363
intro 19364
dne 19365
intro 19366
mp 494 19367 18698
intro 19368
mp 1544 19369 18703
intro 19370
mp 1579 19371 18711
intro 19372
mp 398 19373 18716
intro 19374
mp 1582 19375 3291
mp 89 3291 19376
intro 19377
gen 19378
mp 1584 19111 19379
intro 19380
dne 19381
intro 19382
dne 19383
intro 19384
mp 1729 3291 3291
intro 19386
intro 19387
mp 1731 3291 19388
intro 19389
dne 19390
mp 1729 19385 19391
intro 19392
mp 1731 3291 5552
intro 19394
dne 19395
mp 1544 19393 19396
intro 19397
mp 1732 19398 3291
intro 19399
mp 1734 19109 19400
intro 19401
gen 19402
mp 1738 19060 19403
intro 19404
spec 1538 1 3291
spec 1537 5 19406
= 775 127
imp 19408 89
all 19409
imp 19410 89
spec 196 17 3291
+ 1610 1
= 19413 127
imp 19414 89
all 19415
imp 19416 89
= 672 18925
imp 19418 89
all 19419
imp 19420 89
+ 18925 1
= 19422 5
imp 19423 89
all 19424
imp 19425 89
imp 19426 16866
imp 19421 19427
* 208 208
spec 19005 19429 19006
spec 19428 17 19430
mp 1716 3291 3291
intro 19432
intro 19433
mp 1718 3291 19434
intro 19435
dne 19436
mp 1716 19431 19437
= 19413 1703
imp 19439 89
all 19440
imp 19441 89
= 19422 19143
imp 19443 89
all 19444
imp 19445 89
imp 19189 19426
imp 19446 19447
= 18889 17
imp 19449 89
all 19450
imp 19451 89
= 18889 5
imp 19453 89
all 19454
imp 19455 89
imp 123 19456
imp 19452 19457
all 19458
spec 140 19429 3291
spec 19459 454 19460
spec 19448 17 19461
= 19422 163
imp 19463 89
all 19464
imp 19465 89
imp 201 19466
imp 850 19467
= 775 142
imp 19469 89
all 19470
imp 19471 89
* 413 17
+ 19473 1
= 19474 1145
imp 19475 89
all 19476
imp 19477 89
imp 123 19478
imp 19472 19479
all 19480
* 671 17
+ 19482 1
= 19483 163
imp 19484 89
all 19485
imp 19486 89
imp 123 19487
imp 1676 19488
all 19489
all 19490
spec 172 208 3291
spec 19491 5 19492
spec 19481 208 19493
spec 19468 5 19494
mp 494 19495 3291
mp 494 19496 3291
mp 19442 19462 19497
mp 1708 19498 3291
mp 19417 19438 19499
mp 19411 19412 19500
intro 19501
mp 1577 19407 19502
intro 19503
intro 19504
gen 19505
gen 19506
gen 19507
mp 1724 19405 19508
intro 19509
imp 1719 534
imp 2350 19511
spec 1698 5 3291
spec 19512 1 19513
mp 1667 19514 3291
mp 1635 19515 3291
intro 19516
gen 19517
intro 19518
gen 19519
mp 1702 19510 19520
intro 19521
imp 402 534
spec 669 5 3291
spec 19523 1 19524
= 184 17
imp 19526 89
all 19527
imp 19528 89
spec 196 5 3291
= 1704 17
imp 19531 89
all 19532
imp 19533 89
= 184 1703
imp 19535 89
all 19536
imp 19537 89
= 775 19143
imp 19539 89
all 19540
imp 19541 89
imp 19189 5879
imp 19542 19543
spec 16869 454 16870
spec 19544 5 19545
spec 1694 5 3291
mp 1667 19547 3291
mp 19538 19546 19548
= 1704 454
imp 19550 89
all 19551
imp 19552 89
= 19144 1703
imp 19554 89
all 19555
imp 19556 89
imp 18941 19189
imp 19557 19558
spec 19204 18957 19205
spec 19559 5 19560
= 19144 69
imp 19562 89
all 19563
imp 19564 89
imp 136 19565
imp 132 19566
spec 19237 1 19238
spec 170 5 19568
spec 19567 1 19569
mp 123 19570 3291
mp 123 19571 3291
mp 19553 19561 19572
mp 1628 3291 3291
intro 19574
intro 19575
mp 1634 3291 19576
intro 19577
dne 19578
mp 1628 19573 19579
mp 19534 19549 19580
mp 19529 19530 19581
intro 19582
mp 215 19525 19583
intro 19584
intro 19585
gen 19586
gen 19587
mp 1699 19522 19588
intro 19589
= 17298 454
imp 19591 89
all 19592
imp 19593 89
spec 17317 18957 17319
mp 17306 19595 17334
= 17311 1703
imp 19597 89
all 19598
imp 19599 89
imp 18941 17315
imp 19600 19601
spec 17361 18957 17362
spec 19602 18957 19603
= 17311 69
imp 19605 89
all 19606
imp 19607 89
imp 123 19608
imp 355 19609
imp 1667 19610
spec 17381 1 17382
spec 17380 1 19612
spec 19611 1 19613
mp 1544 19614 3291
spec 4933 1 4938
mp 1085 19616 4940
mp 1544 19617 3291
mp 359 19615 19618
mp 107 19619 17391
mp 19594 19604 19620
= 18957 18957
= 454 1
imp 19623 18941
spec 125 18957 3291
spec 19624 18957 19625
refl 18957
law 19627
mp 19622 19626 19628
mp 1620 19621 19629
mp 19594 19596 19630
intro 19631
gen 19632
mp 1695 19590 19633
intro 19634
= 1678 19482
imp 19636 89
all 19637
imp 19638 89
s 7454
+ 19640 1
* 673 127
= 19641 19642
imp 19643 89
all 19644
imp 19645 89
+ 19642 1
= 19647 5
imp 19648 89
all 19649
imp 19650 89
= 19641 5
imp 19652 89
all 19653
imp 19654 89
imp 19651 19655
imp 19646 19656
= 8632 17
imp 19658 89
all 19659
imp 19660 89
= 8632 5
imp 19662 89
all 19663
imp 19664 89
imp 123 19665
imp 19661 19666
all 19667
spec 140 11691 3291
spec 19668 3906 19669
spec 19657 70 19670
+ 161 51
+ 19672 1
= 19673 19482
imp 19674 89
all 19675
imp 19676 89
= 1678 19672
imp 19678 89
all 19679
imp 19680 89
+ 7454 51
= 19641 19682
imp 19683 89
all 19684
imp 19685 89
+ 19682 1
= 19687 5
imp 19688 89
all 19689
imp 19690 89
imp 19691 19655
imp 19686 19692
spec 19668 11694 19669
spec 19693 3906 19694
= 11691 11694
= 1677 1
imp 19697 19655
spec 125 11691 3291
spec 19698 11694 19699
= 1 19672
= 19672 1
= 19672 3974
refl 11694
law 19704
subst 19703 163 9224 12101 19705
subst 19702 11712 12119 12126 19706
subst 19701 11694 12119 19707 19705
s 9224
= 1 12123
= 12123 1
+ 2265 0
s 19712
= 19713 208
add0 9224
law 19715
refl 11718
law 19717
subst 19714 11717 9224 19716 19718
addS 9224 0
law 19720
subst 19711 11718 19709 19719 19721
refl 11712
law 19723
subst 19710 11712 19709 19722 19724
= 1677 208
refl 11691
law 19727
subst 19726 163 9224 12101 19728
subst 19697 19709 11712 19725 19729
subst 19697 11712 12119 12126 19730
subst 19697 12119 11694 19708 19731
mp 19696 19700 19732
mp 19681 19695 19733
+ 161 17
+ 19735 1
= 19736 19482
imp 19737 89
all 19738
imp 19739 89
= 19673 19735
imp 19741 89
all 19742
imp 19743 89
+ 7454 127
= 19687 19745
imp 19746 89
all 19747
imp 19748 89
+ 19745 1
= 19750 5
imp 19751 89
all 19752
imp 19753 89
imp 19754 19691
imp 19749 19755
+ 6760 51
+ 19757 1
= 19758 17
imp 19759 89
all 19760
imp 19761 89
= 19758 5
imp 19763 89
all 19764
imp 19765 89
imp 123 19766
imp 19762 19767
all 19768
+ 163 5
spec 140 11694 3291
spec 19769 19770 19771
spec 19756 3906 19772
= 162 161
imp 19774 89
all 19775
imp 19776 89
+ 7454 1
= 19778 7454
imp 19779 89
all 19780
imp 19781 89
+ 7454 5
= 19687 19783
imp 19784 89
all 19785
imp 19786 89
imp 359 19787
imp 19782 19788
+ 6760 1
= 19790 6760
imp 19791 89
all 19792
imp 19793 89
+ 6760 17
+ 19795 1
= 19796 12513
imp 19797 89
all 19798
imp 19799 89
imp 123 19800
imp 19794 19801
all 19802
+ 2381 1
= 19804 127
imp 19805 89
all 19806
imp 19807 89
+ 2381 17
+ 19809 1
= 19810 150
imp 19811 89
all 19812
imp 19813 89
imp 123 19814
imp 19808 19815
all 19816
all 19817
spec 159 163 3291
spec 19818 163 19819
spec 19803 51 19820
spec 19789 5 19821
spec 107 163 3291
mp 19777 19822 19823
mp 355 19824 3291
mp 19744 19773 19825
= 19770 3906
= 19735 1
imp 19828 19754
spec 125 19770 3291
spec 19829 3906 19830
+ 5 9224
= 1 19482
= 19482 1
* 10004 5
* 10057 17
= 19836 1
+ 247 163
+ 7725 161
= 19839 1
+ 5 163
+ 17 161
= 19842 25
refl 19841
law 19844
subst 19843 163 9224 12101 19845
+ 1 161
= 19839 19847
refl 19838
law 19849
subst 19848 247 5 9303 19850
subst 19840 19841 19832 19846 19851
* 10057 1
+ 55 1147
= 19853 19854
spec 5272 127 5273
spec 19855 5 19856
subst 19837 19838 19832 19852 19857
= 19482 6849
= 671 1
= 1 10069
= 10069 1
+ 142 0
s 19863
= 19864 208
add0 127
law 19866
refl 10036
law 19868
subst 19865 9694 127 19867 19869
addS 127 0
law 19871
subst 19862 10036 413 19870 19872
refl 10033
law 19874
subst 19861 10033 413 19873 19875
subst 19860 10033 10004 10360 19876
refl 3906
law 19878
subst 19859 413 10004 19877 19879
subst 19834 19835 19832 19858 19880
subst 19833 3906 19832 19881 19879
+ 9224 5
spec 12031 5 12032
= 19735 42
refl 19770
law 19886
subst 19885 163 9224 12101 19887
subst 19828 19883 19832 19884 19888
subst 19828 19832 3906 19882 19889
mp 19827 19831 19890
mp 19740 19826 19891
mp 19677 19734 19892
mp 19639 19671 19893
= 3324 142
imp 19895 89
all 19896
imp 19897 89
= 19647 1145
imp 19899 89
all 19900
imp 19901 89
imp 136 19902
imp 19898 19903
= 3497 479
imp 19905 89
all 19906
imp 19907 89
= 18984 1231
imp 19909 89
all 19910
imp 19911 89
imp 123 19912
imp 19908 19913
all 19914
= 6899 127
imp 19916 89
all 19917
imp 19918 89
* 2058 17
+ 19920 1
= 19921 163
imp 19922 89
all 19923
imp 19924 89
imp 123 19925
imp 19919 19926
all 19927
all 19928
spec 172 413 3291
spec 19929 17 19930
spec 19915 5 19931
spec 19904 1 19932
mp 1676 19933 3291
mp 123 19934 3291
mp 19487 19894 19935
intro 19936
intro 19937
intro 19938
gen 19939
gen 19940
gen 19941
gen 19942
mp 1689 19635 19943
intro 19944
imp 1190 1552
imp 3698 19946
imp 1118 19947
spec 1662 5 3291
spec 19948 1 19949
mp 1141 19950 3291
= 51 5
spec 3303 5 3304
mp 1667 19953 3291
subst 1060 5 51 3291 3821
mp 19952 19954 19955
intro 19956
mp 1658 19951 19957
spec 19126 1 19127
mp 201 19959 3291
mp 202 19958 19960
intro 19961
intro 19962
intro 19963
gen 19964
gen 19965
mp 1672 19945 19966
intro 19967
spec 1547 5 17435
mp 1141 19969 3291
mp 1658 19970 3291
mp 119 3291 19971
intro 19972
intro 19973
intro 19974
intro 19975
gen 19976
gen 19977
mp 1663 19968 19978
intro 19979
= 1616 183
imp 19981 89
all 19982
imp 19983 89
= 12447 1610
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
imp 19984 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 1655 19994
all 19995
= 1616 0
imp 19997 89
all 19998
imp 19999 89
= 246 1610
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 20000 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
ind 1655
spec 20008 0 3291
mp 1607 20012 3291
intro 20013
mp 20010 20011 20014
= 1616 671
imp 20016 89
all 20017
imp 20018 89
= 12475 1610
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20019 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 1719 20029
spec 1651 5 3291
spec 20030 1 20031
mp 1635 20032 3291
mp 1649 3291 20033
intro 20034
gen 20035
mp 1654 3291 20036
intro 20037
dne 20038
intro 20039
gen 20040
mp 19996 20015 20041
mp 1656 19980 20042
intro 20043
= 19413 183
imp 20045 89
all 20046
imp 20047 89
* 294 294
= 12447 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
spec 1647 208 3291
* 296 296
= 7 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 19426 20063
imp 20064 89
= 8 18925
imp 20066 89
all 20067
imp 20068 89
= 1610 1
imp 20069 20070
imp 19426 20071
spec 229 19429 3291
spec 20072 6 20073
imp 12472 89
= 8 413
imp 20076 89
all 20077
imp 20078 89
imp 20075 20079
spec 1538 6 3291
spec 20080 19429 20081
mp 19989 20082 3291
mp 20048 20074 20083
mp 1632 3291 3291
intro 20085
intro 20086
mp 1634 3291 20087
intro 20088
dne 20089
mp 1632 20084 20090
spec 1623 208 3291
subst 20065 19429 6 20091 20092
mp 20056 20057 20093
intro 20094
mp 1649 3291 20095
intro 20096
spec 1647 1 3291
= 25 183
imp 20099 89
all 20100
imp 20101 89
imp 136 18941
imp 1708 20103
= 19144 17
imp 20105 89
all 20106
imp 20107 89
imp 123 19189
imp 20108 20109
all 20110
spec 140 18957 3291
spec 20111 5 20112
spec 20104 6 20113
mp 1628 20114 19579
spec 117 5 3291
mp 20102 20115 20116
mp 19984 3291 20117
mp 19988 20118 3291
intro 20119
mp 19991 20098 20120
intro 20121
mp 1649 3291 20122
intro 20123
mp 19989 20097 20124
intro 20125
dne 20126
intro 20127
gen 20128
gen 20129
mp 1652 20044 20130
intro 20131
spec 107 18957 3291
mp 1620 3291 20133
spec 1614 1 3291
mp 1614 20134 20135
intro 20136
gen 20137
mp 1624 20132 20138
intro 20139
s 18957
+ 20141 976
= 20142 19429
spec 1612 976 3291
+ 1608 18344
= 20145 1
+ 1 18957
+ 1 20147
+ 51 20148
= 1 1610
* 246 246
* 5158 5158
= 20152 1
+ 246 20147
spec 5161 20147 12067
* 1 246
+ 5246 20156
* 5 5158
+ 11018 20158
= 20159 1
+ 246 20156
+ 5158 20158
= 20162 5159
= 20158 1
+ 52 18957
+ 4696 454
+ 1 454
= 20166 20167
refl 20165
law 20169
subst 20168 52 1 4749 20170
spec 11037 1 11039
subst 20164 20165 20147 20171 20172
refl 20161
law 20174
subst 20163 20156 20147 20173 20175
+ 1 20158
= 20159 20177
= 11018 1
= 11048 1
+ 51 55
= 11051 246
refl 20181
law 20183
subst 20182 55 1 17326 20184
= 11048 18468
refl 5247
law 20187
subst 20186 1600 51 5236 20188
subst 20180 20181 246 20185 20189
spec 5248 1 5254
subst 20179 5247 246 20190 20191
refl 20157
law 20193
subst 20178 5246 246 20192 20194
subst 20160 20161 20154 20176 20195
spec 5271 246 9242
subst 20153 20157 20154 20196 20197
subst 20153 20154 20149 20155 20198
* 246 208
* 5158 6
= 20201 5269
refl 20200
law 20203
subst 20202 208 246 4971 20204
* 1 6
= 1610 20206
refl 19429
law 20208
subst 20207 208 246 4971 20209
subst 20070 20200 20151 20205 20210
subst 20070 20151 20149 20199 20211
subst 20150 19429 20149 20212 20209
+ 51 18957
+ 20214 976
+ 51 454
+ 20216 18344
= 20217 1
+ 18957 976
+ 51 20219
+ 454 18344
+ 51 20221
= 20222 246
= 20221 1
+ 18957 1
+ 1 20225
+ 454 5
+ 5 20227
= 20228 8
= 1616 20167
spec 15 18957 3291
spec 20230 1 20231
refl 20226
law 20233
subst 20229 20225 20147 20232 20234
+ 454 8
+ 5 1616
= 20236 20237
+ 1703 8
+ 5 1704
= 20239 20240
all 20241
spec 34 18957 3291
spec 20242 1 20243
spec 20238 1 20244
subst 20224 20226 20148 20235 20245
refl 20220
law 20247
subst 20223 20219 20148 20246 20248
+ 20216 1
+ 51 1616
= 20250 20251
spec 5162 18957 5163
spec 20252 976 20253
subst 20218 20220 20149 20249 20254
+ 1 18344
= 20145 20256
= 1608 1
+ 18957 51
spec 20230 51 20231
+ 454 51
= 1 20261
= 20261 1
+ 18957 0
s 20264
+ 454 0
s 20266
= 20267 208
add0 18957
law 20269
refl 20265
law 20271
subst 20268 20264 18957 20270 20272
addS 18957 0
law 20274
subst 20263 20265 20141 20273 20275
refl 20259
law 20277
subst 20262 20259 20141 20276 20278
subst 20258 20259 20214 20260 20279
refl 20142
law 20281
subst 20257 20141 20214 20280 20282
subst 20146 20215 20149 20255 20283
subst 20146 20149 19429 20213 20284
mp 20143 20144 20285
intro 20286
gen 20287
mp 1615 20140 20288
intro 20289
+ 1594 0
= 20291 0
spec 1597 0 3291
= 20291 1
= 20291 4955
mul0 0
law 20296
refl 20291
law 20298
subst 20295 1594 0 20297 20299
subst 20294 4542 0 4547 20300
mp 20292 20293 20301
intro 20302
mp 1599 3291 20303
= 3985 1600
spec 1602 0 3291
= 3985 1
= 1 1600
refl 1600
law 20309
subst 20308 1600 51 5236 20310
subst 20307 51 1600 20311 3989
mp 20305 20306 20312
intro 20313
mp 1604 20304 20314
intro 20315
mp 1607 20290 20316
intro 20317
= 14981 17
spec 4865 59 3291
* 479 69
= 20321 1
* 10571 5
= 20323 1
= 20323 64
refl 14751
law 20326
subst 20325 1145 127 3291 20327
subst 20324 368 17 3291 20328
= 1 20323
* 479 70
= 14706 20331
spec 6756 5 6757
spec 20332 1 20333
subst 20330 14751 14981 20334 20327
subst 20322 14751 17 20329 20335
mp 20319 20320 20336
intro 20337
mp 4867 3291 20338
intro 20339
gen 20340
mp 371 3291 20341
intro 20342
dne 20343
mp 6856 3291 20344
intro 20345
gen 20346
mp 371 3291 20347
intro 20348
dne 20349
intro 20350
intro 20351
gen 20352
gen 20353
gen 20354
mp 1593 20318 20355
intro 20356
spec 1564 1 3291
mp 1544 20358 3291
mp 1552 20359 3291
imp 534 89
imp 1544 20361
imp 20362 89
imp 20363 89
imp 289 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
spec 20367 1 3291
spec 1574 5 7643
mp 398 20371 3291
= 0 5
spec 6055 5 6056
mp 1667 4941 3291
mp 355 20374 20375
mp 20373 20376 5593
intro 20377
mp 1572 20372 20378
mp 206 20379 3942
intro 20380
mp 3896 3902 20381
mp 359 3894 20382
mp 3302 20383 3951
mp 1544 3291 20384
spec 225 1 3291
spec 224 5 20386
mp 1572 5588 20378
mp 219 20387 20388
mp 1553 20389 3291
mp 494 20385 20390
intro 20391
mp 1579 7664 20392
intro 20393
mp 1582 20370 20394
intro 20395
intro 20396
mp 1553 3291 3291
intro 20398
intro 20399
mp 1555 3291 20400
intro 20401
dne 20402
mp 1553 20397 20403
intro 20404
mp 1545 3291 3291
intro 20406
intro 20407
mp 1555 3291 20408
intro 20409
dne 20410
mp 1545 20405 20411
intro 20412
mp 1556 3291 3291
intro 20414
intro 20415
mp 1558 3291 20416
intro 20417
dne 20418
mp 1556 20413 20419
intro 20420
mp 1558 3291 7666
intro 20422
dne 20423
mp 398 20421 20424
intro 20425
mp 1559 20426 3291
mp 20369 3291 20427
intro 20428
gen 20429
mp 1561 20360 20430
intro 20431
dne 20432
intro 20433
intro 20434
gen 20435
mp 1588 20357 20436
intro 20437
mp 206 3291 5616
intro 20439
intro 20440
intro 20441
gen 20442
gen 20443
mp 1576 20438 20444
intro 20445
subst 9184 48 5 3291 9187
subst 1189 48 0 9185 20447
mp 1008 3291 20448
intro 20449
gen 20450
mp 1568 3291 20451
intro 20452
dne 20453
intro 20454
gen 20455
mp 1571 20446 20456
intro 20457
imp 1060 89
imp 20459 89
imp 1545 20460
imp 20461 89
imp 20462 89
imp 289 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
spec 20466 1 3291
mp 1553 20406 3291
intro 20470
mp 1556 7664 20471
intro 20472
mp 1559 20469 20473
intro 20474
mp 20468 3291 20475
intro 20476
dne 20477
intro 20478
intro 20479
gen 20480
mp 1548 5550 20481
intro 20482
mp 1551 3291 20483
intro 20484
dne 20485
intro 20486
intro 20487
gen 20488
mp 1565 20458 20489
intro 20490
imp 219 89
spec 669 1 3291
spec 668 5 20493
mp 20492 20494 3291
mp 201 3291 20495
intro 20496
dne 20497
intro 20498
gen 20499
gen 20500
mp 1539 20491 20501
intro 20502
mp 1494 17428 3291
mp 1522 3291 20504
intro 20505
dne 20506
intro 20507
mp 1530 3291 20508
intro 17654
mp 1531 20509 20510
intro 20511
gen 20512
mp 1535 20503 20513
intro 20514
imp 1079 206
+ 1503 1
= 20517 17
imp 20518 89
imp 1089 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 1085 20524
imp 20525 89
imp 20516 20526
imp 20527 89
imp 20528 89
all 20529
spec 1039 1 3291
spec 1038 981 20531
= 17 1504
spec 17487 5 3291
+ 18345 51
= 1 20535
= 20535 1
imp 1079 1008
+ 18345 1
= 20539 127
imp 20540 89
imp 1089 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 1085 20546
imp 20547 89
imp 20538 20548
imp 20549 89
imp 1079 1007
* 981 127
+ 20552 1
= 20553 142
imp 20554 89
imp 1089 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 1085 20560
imp 20561 89
imp 20551 20562
imp 20563 89
imp 18074 20540
imp 20564 20565
= 20539 479
imp 20567 89
imp 1089 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 1085 20573
imp 20574 89
imp 20538 20575
imp 20576 89
imp 1079 2948
= 1090 479
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
imp 1089 20583
imp 20584 89
imp 1085 20585
imp 20586 89
imp 20578 20587
imp 20588 89
= 20517 142
imp 20589 20590
imp 20577 20591
all 20592
= 1014 281
imp 20594 89
imp 1013 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 604 20600
imp 20601 89
imp 1009 20602
imp 20603 89
imp 1007 4857
= 1043 281
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
imp 534 20610
imp 20611 89
imp 604 20612
imp 20613 89
imp 20605 20614
imp 20615 89
= 993 479
imp 20616 20617
imp 20604 20618
all 20619
all 20620
spec 1212 17 3291
spec 20621 981 20622
spec 20593 5 20623
spec 20566 1 20624
mp 20550 20625 3291
mp 18055 20626 3291
= 20535 20539
subst 1080 1 51 18091 3790
refl 1504
law 20630
subst 20628 51 1 20629 20631
subst 20537 20517 17 20627 20632
subst 20536 1504 17 20633 20631
mp 20533 20534 20634
intro 20635
mp 17489 3291 20636
intro 20637
gen 20638
mp 18057 18062 20639
intro 20640
dne 20641
mp 1782 3291 20642
intro 20643
gen 20644
mp 20530 20532 20645
intro 20646
dne 20647
intro 20648
mp 1523 3291 20649
subst 1060 5 1518 3291 3821
spec 1516 1 3291
subst 1494 1518 5 20651 20652
mp 17554 3291 20653
intro 20654
gen 20655
mp 1521 3291 20656
intro 20657
dne 20658
intro 20659
mp 1524 20650 20660
intro 20661
gen 20662
mp 1528 20515 20663
intro 20664
spec 1510 1 3291
imp 1515 1509
imp 1509 1515
imp 20668 89
imp 20667 20669
spec 991 1518 3291
mp 20667 3291 3291
intro 20672
intro 20673
mp 20670 20671 20674
intro 20675
dne 20676
mp 1515 20677 3291
mp 1509 20666 20678
intro 20679
gen 20680
mp 1517 20665 20681
intro 20682
= 982 20535
imp 20684 89
spec 1507 5 3291
spec 20685 1 20686
mp 1505 20687 3291
mp 89 3291 20688
intro 20689
gen 20690
mp 1507 3291 20691
intro 20692
dne 20693
intro 20694
gen 20695
mp 1511 20683 20696
intro 20697
s 20535
+ 20699 1
= 20700 20535
imp 20701 89
all 20702
imp 20703 89
spec 196 1504 3291
+ 20535 1
= 20706 20535
imp 20707 89
all 20708
imp 20709 89
+ 20552 51
s 20711
+ 20712 1
= 20713 20711
imp 20714 89
all 20715
imp 20716 89
+ 20711 1
= 20718 5
imp 20719 89
all 20720
imp 20721 89
= 20713 5
imp 20723 89
all 20724
imp 20725 89
imp 20722 20726
imp 20717 20727
* 981 142
+ 20729 51
s 20730
+ 20731 1
= 20732 17
imp 20733 89
all 20734
imp 20735 89
= 20732 5
imp 20737 89
all 20738
imp 20739 89
imp 123 20740
imp 20736 20741
all 20742
s 1504
spec 140 20744 3291
spec 20743 1504 20745
spec 20728 1504 20746
* 981 183
+ 20748 1
= 20749 20535
imp 20750 89
all 20751
imp 20752 89
= 20700 20748
imp 20754 89
all 20755
imp 20756 89
* 981 413
= 20713 20758
imp 20759 89
all 20760
imp 20761 89
+ 20758 1
= 20763 5
imp 20764 89
all 20765
imp 20766 89
imp 20767 20726
imp 20762 20768
* 981 6
spec 20743 20770 20745
spec 20769 1504 20771
= 20744 20770
= 20699 1
imp 20774 20726
spec 125 20744 3291
spec 20775 20770 20776
+ 51 18344
+ 51 20778
= 1 20748
= 20748 1
* 3977 5158
* 3977 8518
= 20783 1
+ 5158 5158
+ 8518 8518
= 20786 1
+ 5 5158
+ 51 20788
+ 17 8518
+ 51 20790
= 20791 246
spec 11130 5 11131
refl 20789
law 20794
subst 20792 20788 20778 20793 20795
spec 11014 5158 11015
subst 20787 20789 20779 20796 20797
+ 11018 11018
+ 11021 11021
= 20800 1
+ 5158 11018
+ 8518 11021
= 20803 11012
refl 20802
law 20805
subst 20804 11018 5158 11064 20806
+ 1 11021
= 20800 20808
refl 20799
law 20810
subst 20809 11018 5158 11064 20811
subst 20801 20802 20785 20807 20812
spec 5268 5158 5274
subst 20784 20799 20785 20813 20814
subst 20784 20785 20779 20798 20815
* 3977 6
* 3977 183
= 20818 5266
refl 20817
law 20820
subst 20819 6 5158 8563 20821
= 20748 10968
refl 20770
law 20824
subst 20823 981 3977 3998 20825
subst 20781 20817 20782 20822 20826
subst 20781 20782 20779 20816 20827
subst 20780 20770 20779 20828 20825
+ 20778 51
+ 17 17
+ 51 20831
+ 20832 51
= 20833 1
+ 18344 51
+ 51 20835
+ 20831 51
+ 51 20837
= 20838 246
= 20837 1
+ 5 4952
+ 17 8546
= 20842 25
refl 20841
law 20844
subst 20843 4952 5158 8545 20845
+ 20831 1
+ 17 25
= 20847 20848
= 174 11001
all 20850
spec 23 5 3291
spec 20851 5 20852
spec 20849 51 20853
subst 20840 20841 20788 20846 20854
subst 20840 20788 20778 20793 20855
refl 20836
law 20857
subst 20839 20835 20778 20856 20858
+ 20832 1
+ 51 20847
= 20860 20861
spec 5162 18344 5163
spec 20862 51 20863
subst 20834 20836 20779 20859 20864
s 20778
= 1 20833
+ 20778 0
s 20868
+ 20832 0
s 20870
= 20871 208
add0 20778
law 20873
refl 20869
law 20875
subst 20872 20868 20778 20874 20876
addS 20778 0
law 20878
subst 20834 20869 20866 20877 20879
refl 20830
law 20881
subst 20867 20830 20866 20880 20882
= 20699 208
= 20535 3974
subst 20885 1503 18344 18371 20631
subst 20537 20835 20778 20856 20886
refl 20744
law 20888
subst 20884 1504 20778 20887 20889
subst 20774 20866 20830 20883 20890
subst 20774 20830 20779 20865 20891
subst 20774 20779 20770 20829 20892
mp 20773 20777 20893
mp 20757 20772 20894
= 20517 20535
imp 20896 89
all 20897
imp 20898 89
= 20749 1503
imp 20900 89
all 20901
imp 20902 89
= 20763 18345
imp 20904 89
all 20905
imp 20906 89
= 20539 5
imp 20908 89
all 20909
imp 20910 89
imp 20911 20767
imp 20907 20912
* 981 671
+ 20914 1
= 20915 17
imp 20916 89
all 20917
imp 20918 89
= 20915 5
imp 20920 89
all 20921
imp 20922 89
imp 123 20923
imp 20919 20924
all 20925
spec 140 20770 3291
spec 20926 982 20927
spec 20913 1504 20928
= 20763 1503
imp 20930 89
all 20931
imp 20932 89
imp 5879 20933
imp 1757 20934
= 20539 1503
imp 20936 89
all 20937
imp 20938 89
imp 123 20939
imp 1757 20940
all 20941
= 20539 163
imp 20943 89
all 20944
imp 20945 89
imp 123 20946
imp 2350 20947
all 20948
all 20949
spec 172 981 3291
spec 20950 981 20951
spec 20942 6 20952
spec 20935 1 20953
mp 1757 20954 3306
mp 201 20955 20495
mp 20903 20929 20956
imp 18544 20911
spec 125 982 3291
spec 20958 1504 20959
mp 1505 20960 3291
mp 20899 20957 20961
mp 20753 20895 20962
mp 20704 20747 20963
spec 107 1504 3291
mp 20710 20964 20965
mp 20704 20705 20966
mp 89 3291 20967
intro 20968
s 18345
+ 20970 1
= 20971 18345
imp 20972 89
all 20973
imp 20974 89
spec 196 1503 3291
= 20539 18345
imp 20977 89
all 20978
imp 20979 89
s 20552
+ 20981 1
= 20982 20552
imp 20983 89
all 20984
imp 20985 89
= 20553 5
imp 20987 89
all 20988
imp 20989 89
= 20982 5
imp 20991 89
all 20992
imp 20993 89
imp 20990 20994
imp 20986 20995
s 20729
+ 20997 1
= 20998 17
imp 20999 89
all 21000
imp 21001 89
= 20998 5
imp 21003 89
all 21004
imp 21005 89
imp 123 21006
imp 21002 21007
all 21008
spec 140 3242 3291
spec 21009 1503 21010
spec 20996 1503 21011
= 20517 18345
imp 21013 89
all 21014
imp 21015 89
= 20971 1503
imp 21017 89
all 21018
imp 21019 89
= 20982 18345
imp 21021 89
all 21022
imp 21023 89
imp 20911 20994
imp 21024 21025
spec 21009 982 21010
spec 21026 1503 21027
= 3242 982
= 20970 1
imp 21030 20994
spec 125 3242 3291
spec 21031 982 21032
subst 18316 982 1504 3291 18319
subst 20536 1504 20778 20887 20631
s 18344
= 1 20837
+ 18344 0
s 21038
+ 20831 0
s 21040
= 21041 208
add0 18344
law 21043
refl 21039
law 21045
subst 21042 21038 18344 21044 21046
addS 18344 0
law 21048
subst 20840 21039 21036 21047 21049
refl 20835
law 21051
subst 21037 20835 21036 21050 21052
= 20970 208
refl 3242
law 21055
subst 21054 1503 18344 18371 21056
subst 21030 21036 20835 21053 21057
subst 21030 20835 20778 20856 21058
subst 21030 20778 1504 21035 21059
subst 21030 1504 982 21034 21060
mp 21029 21033 21061
mp 21020 21028 21062
spec 20942 1 20952
spec 20941 5 21064
mp 1757 21065 3306
mp 219 21066 3291
mp 21016 21063 21067
mp 20975 21012 21068
spec 107 1503 3291
mp 20980 21069 21070
mp 20975 20976 21071
mp 89 3291 21072
intro 21073
mp 20492 20969 21074
intro 21075
dne 21076
intro 21077
gen 21078
gen 21079
mp 1508 20698 21080
intro 21081
imp 18055 1102
spec 1104 5 3291
spec 21083 1 21084
mp 1101 21085 3291
imp 206 3316
imp 3316 206
imp 21088 89
imp 21087 21089
imp 206 4583
imp 4583 206
imp 21092 89
imp 21091 21093
imp 21094 89
imp 18055 21095
imp 206 4662
imp 4662 206
imp 21098 89
imp 21097 21099
imp 21100 89
imp 1478 21101
all 21102
spec 1456 5 3291
spec 21103 981 21104
spec 21096 1 21105
mp 1101 21106 3291
mp 21087 3291 3291
intro 21108
intro 21109
mp 21090 21107 21110
intro 21111
dne 21112
mp 206 21113 3291
mp 3316 17995 21114
mp 1837 3291 21115
intro 21116
mp 207 21086 21117
intro 21118
gen 21119
intro 21120
mp 1497 3291 21121
= 0 51
= 246 51
imp 21124 89
all 21125
imp 21126 89
spec 6055 51 6056
spec 350 0 3291
mp 21127 21128 21129
spec 18117 1 3291
mp 1101 21131 3291
imp 18055 206
all 21133
imp 1837 21134
imp 21134 1837
imp 21136 89
imp 21135 21137
spec 1492 5 3291
mp 21135 3291 3291
intro 21140
intro 21141
mp 21138 21139 21142
intro 21143
dne 21144
mp 1837 21145 3291
spec 21133 1 21146
mp 1101 21147 3291
subst 1080 1 0 21148 3790
subst 3895 1 51 21132 21149
mp 21123 21130 21150
mp 89 3291 21151
intro 21152
gen 21153
mp 18115 18116 21154
intro 21155
dne 21156
intro 21157
intro 21158
mp 1498 21122 21159
intro 21160
gen 21161
mp 1502 21082 21162
intro 21163
imp 1073 206
all 21165
imp 359 21166
imp 15514 21167
spec 1484 1 3291
spec 1483 0 21169
spec 21168 981 21170
mp 17956 21171 18008
= 3977 981
spec 1083 51 3291
mp 21173 21174 5341
intro 21175
mp 1085 21172 21176
intro 21177
mp 1488 3291 21178
spec 21133 1 3291
mp 1101 21180 3291
subst 17744 1 0 21181 18149
mp 17966 3291 21182
intro 21183
gen 21184
mp 18115 18116 21185
intro 21186
dne 21187
mp 17956 17959 21188
mp 986 5033 21189
intro 21190
mp 1489 21179 21191
intro 21192
gen 21193
mp 1493 21164 21194
intro 21195
imp 1013 119
imp 2192 21197
imp 1316 21198
all 21199
spec 1306 5 3291
spec 21200 1 21201
spec 1304 17 21202
= 15541 1214
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
+ 281 1147
= 1146 21211
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
+ 281 1145
= 21219 1148
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 1155
imp 21218 21227
+ 127 1389
= 21229 15595
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
= 15392 15595
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21236 21243
imp 15830 21244
all 21245
all 21246
spec 1328 5 3291
spec 21247 1 21248
spec 1326 127 21249
spec 21228 17 21250
imp 1007 2948
= 1043 479
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
imp 534 21257
imp 21258 89
imp 604 21259
imp 21260 89
imp 21252 21261
imp 21262 89
= 1156 21211
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21263 21270
imp 1008 4857
= 1062 281
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
imp 494 21277
imp 21278 89
imp 355 21279
imp 21280 89
imp 21272 21281
imp 21282 89
+ 629 368
= 1129 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21283 21291
all 21292
spec 1224 127 3291
spec 21293 5 21294
spec 21271 1 21295
mp 1478 21296 3291
mp 15586 21251 21297
mp 21210 21298 3291
mp 1221 21203 21299
mp 1475 3291 3291
intro 21301
intro 21302
mp 1477 3291 21303
intro 21304
dne 21305
= 246 413
imp 21307 89
all 21308
imp 21309 89
= 246 671
imp 21311 89
all 21312
imp 21313 89
imp 16866 359
imp 21314 21315
spec 4936 183 4937
spec 21316 5 21317
imp 112 350
spec 190 0 3291
spec 21319 17 21320
mp 15187 21321 15189
mp 21310 21318 21322
mp 5875 21323 3291
mp 355 21306 21324
mp 1473 21325 18695
intro 21326
dne 21327
mp 494 21300 21328
mp 5875 21329 3291
intro 21330
gen 21331
intro 21332
intro 21333
gen 21334
gen 21335
gen 21336
mp 1485 21196 21337
intro 21338
= 15532 1130
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
+ 0 1147
= 1156 21347
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 1118
spec 1143 5 3291
spec 21355 17 21356
+ 17 1231
= 21358 1244
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
imp 1316 21365
all 21366
spec 1167 5 3291
spec 21367 1 21368
spec 1165 17 21369
+ 479 1147
= 1156 21371
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 1054 21378
spec 15490 5 15491
spec 21379 1 21380
mp 1073 21381 3291
mp 1221 21370 21382
subst 15572 1 0 3291 21383
mp 21346 21357 21384
intro 21385
mp 1449 3291 21386
imp 1007 206
= 1043 0
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
imp 534 21393
imp 21394 89
imp 604 21395
imp 21396 89
imp 21388 21397
imp 21398 89
imp 21399 89
all 21400
imp 1441 89
all 21402
imp 21403 89
spec 1077 0 3291
spec 21404 5 21405
imp 2186 206
+ 1147 5
= 21408 0
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 1013 21413
imp 21414 89
imp 474 21415
imp 21416 89
imp 21407 21417
imp 21418 89
imp 21419 206
spec 1443 17 3291
spec 21420 1 21421
mp 21399 21422 3291
= 15558 21347
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21430 119
imp 119 21430
imp 21432 89
imp 21431 21433
= 17 142
imp 2186 21435
+ 1147 127
= 21437 479
imp 21438 89
all 21439
imp 21440 89
imp 21441 89
imp 19472 21442
imp 21443 89
imp 474 21444
imp 21445 89
imp 21436 21446
imp 21447 89
+ 281 1231
+ 0 1234
= 21449 21450
imp 21451 89
all 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 21457 1189
imp 1189 21457
imp 21459 89
imp 21458 21460
imp 21461 89
imp 21419 21462
imp 21448 21463
= 5 479
imp 1357 21465
= 1364 281
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 622 21471
imp 21472 89
imp 1363 21473
imp 21474 89
imp 21466 21475
imp 21476 89
imp 1357 206
= 1377 0
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 1182 21483
imp 21484 89
imp 1363 21485
imp 21486 89
imp 21478 21487
imp 21488 89
+ 629 1389
+ 0 1391
= 21490 21491
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 119
imp 119 21498
imp 21500 89
imp 21499 21501
imp 21502 89
imp 21489 21503
imp 21477 21504
all 21505
= 5 281
imp 6047 21507
= 15245 629
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 793 21513
imp 21514 89
imp 6054 21515
imp 21516 89
imp 21508 21517
imp 21518 89
imp 6047 1060
+ 1391 5
= 21521 127
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 11304 21526
imp 21527 89
imp 6054 21528
imp 21529 89
imp 21520 21530
imp 21531 89
+ 800 6817
= 21533 15831
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 119
imp 119 21540
imp 21542 89
imp 21541 21543
imp 21544 89
imp 21532 21545
imp 21519 21546
all 21547
all 21548
imp 15277 1358
= 15283 142
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 1965 21555
imp 21556 89
imp 15282 21557
imp 21558 89
imp 21550 21559
imp 21560 89
imp 15277 1060
+ 6409 5
= 21563 127
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 11398 21568
imp 21569 89
imp 15282 21570
imp 21571 89
imp 21562 21572
imp 21573 89
+ 479 6773
+ 142 6437
= 21575 21576
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 119
imp 119 21583
imp 21585 89
imp 21584 21586
imp 21587 89
imp 21574 21588
imp 21561 21589
all 21590
all 21591
all 21592
spec 1410 17 3291
spec 21593 127 21594
spec 21549 0 21595
spec 21506 5 21596
spec 21464 1 21597
mp 1424 21598 3291
mp 21399 21599 3291
mp 21431 3291 3291
intro 21601
intro 21602
mp 21434 21600 21603
intro 21604
dne 21605
= 21358 21450
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 1853 21613
spec 1263 17 3291
spec 21614 127 21615
mp 2250 21616 3291
mp 21430 21606 21617
subst 1189 1 0 21423 21618
mp 1008 3291 21619
intro 21620
gen 21621
mp 21401 21406 21622
intro 21623
dne 21624
intro 21625
mp 1450 21387 21626
intro 21627
intro 21628
gen 21629
gen 21630
gen 21631
mp 1457 21339 21632
intro 21633
imp 1008 18227
+ 70 0
= 21636 0
imp 21637 89
all 21638
imp 21639 89
imp 21640 89
imp 355 21641
imp 21642 89
imp 355 21643
imp 21644 89
imp 21635 21645
imp 21646 89
= 1413 0
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 850 21652
imp 21653 89
imp 604 21654
imp 21655 89
imp 1009 21656
imp 21657 89
imp 21399 119
imp 21658 21659
imp 2186 1008
= 2193 0
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
imp 2192 21666
imp 21667 89
imp 474 21668
imp 21669 89
imp 21661 21670
imp 21671 89
imp 21419 119
imp 21672 21673
all 21674
all 21660
all 21676
spec 1429 0 3291
spec 21677 5 21678
spec 21675 1 21679
spec 21660 0 21680
mp 1441 21681 3291
mp 21635 3291 18240
mp 355 3291 3291
+ 10794 0
= 21685 0
spec 21638 0 3291
+ 10795 0
= 21688 1
= 21688 4955
refl 21685
law 21691
subst 21690 10794 0 10798 21692
subst 21689 4542 0 4547 21693
mp 21686 21687 21694
intro 21695
mp 21640 21684 21696
intro 21697
intro 21698
mp 21644 21683 21699
intro 21700
mp 21647 21682 21701
intro 21702
gen 21703
gen 21704
mp 1444 21634 21705
intro 21706
imp 19472 1415
imp 21708 89
= 2193 479
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
imp 2192 21714
imp 21715 89
imp 1172 21711
imp 21717 89
imp 16451 89
imp 119 21719
= 672 479
imp 21721 89
all 21722
imp 21723 89
+ 1145 127
= 21725 479
imp 21726 89
imp 21724 21727
imp 21728 89
= 3324 281
imp 21730 89
all 21731
imp 21732 89
+ 10571 142
= 21734 281
imp 21735 89
imp 21733 21736
imp 21737 89
+ 1231 1
= 21739 281
imp 21740 89
imp 11304 21741
imp 21742 89
imp 5814 89
imp 37 21744
imp 21745 89
imp 21743 21746
imp 21738 21747
= 3497 629
imp 21749 89
all 21750
imp 21751 89
* 281 127
+ 21753 479
= 21754 629
imp 21755 89
imp 21752 21756
imp 21757 89
+ 1389 1
= 21759 629
imp 21760 89
imp 11398 21761
imp 21762 89
= 479 1
imp 21764 89
imp 1188 21765
imp 21766 89
imp 21763 21767
imp 21758 21768
all 21769
* 629 142
+ 21771 17
= 21772 800
imp 21773 89
imp 16851 21774
imp 21775 89
= 7 800
imp 21777 89
all 21778
imp 21779 89
+ 6817 1
= 21781 800
imp 21782 89
imp 21780 21783
imp 21784 89
= 142 5
imp 21786 1190
imp 21787 89
imp 21785 21788
imp 21776 21789
all 21790
all 21791
= 775 833
imp 21793 89
all 21794
imp 21795 89
+ 7097 17
= 21797 833
imp 21798 89
imp 21796 21799
imp 21800 89
= 7 833
imp 21802 89
all 21803
imp 21804 89
+ 6773 1
= 21806 833
imp 21807 89
imp 21805 21808
imp 21809 89
imp 21810 1192
imp 21801 21811
all 21812
all 21813
all 21814
= 1174 2363
imp 21816 89
imp 1172 21817
imp 21818 89
= 1183 2363
imp 21820 89
imp 1182 21821
imp 21822 89
imp 21823 1192
imp 21819 21824
all 21825
all 21826
all 21827
all 21828
spec 1199 479 3291
spec 21829 142 21830
spec 21815 5 21831
spec 21792 127 21832
spec 21770 1 21833
spec 21748 17 21834
mp 21729 21835 3291
mp 21718 21836 3291
mp 16451 3291 3291
intro 21838
intro 21839
mp 21720 21837 21840
intro 21841
dne 21842
intro 21843
mp 1172 3291 3291
mp 21710 21845 3291
intro 21846
mp 21718 21844 21847
mp 16451 3291 21848
intro 21849
gen 21850
mp 21712 3291 21851
intro 21852
dne 21853
intro 21854
mp 21713 3291 3291
intro 21856
intro 21857
mp 21715 3291 21858
intro 21859
dne 21860
mp 21713 21855 21861
intro 21862
mp 2192 3291 3291
intro 21864
intro 21865
mp 21715 3291 21866
intro 21867
dne 21868
mp 2192 21863 21869
intro 21870
imp 2186 15243
imp 474 21716
imp 21873 89
imp 21872 21874
mp 21873 3291 3291
intro 21876
intro 21877
mp 21875 3291 21878
intro 21879
dne 21880
= 0 127
imp 21882 89
= 2 142
imp 21884 89
all 21885
imp 21886 89
spec 3898 127 3899
spec 112 127 3291
mp 21887 21888 21889
subst 206 0 127 3291 3941
mp 2186 3291 21891
intro 21892
mp 21883 21890 21893
mp 474 21881 21894
mp 21716 21871 21895
intro 21896
mp 19472 3291 3291
mp 1414 21898 3291
intro 21899
mp 21709 21897 21900
mp 37 3291 21901
intro 21902
gen 21903
mp 1416 3291 21904
intro 21905
dne 21906
intro 21907
mp 1417 3291 3291
intro 21909
intro 21910
mp 1419 3291 21911
intro 21912
dne 21913
mp 1417 21908 21914
intro 21915
mp 850 3291 3291
intro 21917
intro 21918
mp 1419 3291 21919
intro 21920
dne 21921
mp 850 21916 21922
intro 21923
mp 1421 3291 3291
intro 21925
intro 21926
mp 1423 3291 21927
intro 21928
dne 21929
mp 604 21930 15194
mp 1420 21924 21931
mp 119 3291 21932
intro 21933
mp 1042 3291 3291
intro 21935
intro 21936
mp 1053 3291 21937
intro 21938
dne 21939
mp 1007 21940 3291
subst 1080 1 127 21941 3790
mp 1412 3291 3291
intro 21943
intro 21944
mp 1423 3291 21945
intro 21946
dne 21947
mp 1007 21948 3291
subst 1189 127 1 21942 21949
mp 119 3291 21950
intro 21951
mp 2237 21934 21952
intro 21953
dne 21954
intro 21955
intro 21956
gen 21957
gen 21958
gen 21959
gen 21960
mp 1430 21707 21961
intro 21962
+ 142 6817
= 21964 15610
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
= 775 281
imp 21972 89
all 21973
imp 21974 89
imp 11304 1189
imp 21975 21976
imp 21971 21977
imp 11398 119
imp 1965 21979
imp 15760 21980
all 21981
spec 1306 142 3291
spec 21982 5 21983
spec 21978 1 21984
= 21229 15393
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
= 21964 15777
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 15775 21971
imp 21999 22000
= 21575 15424
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
= 21575 15753
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 15760 22015
imp 22008 22016
all 22017
* 833 5
+ 142 22019
+ 127 6532
= 22020 22021
imp 22022 89
all 22023
imp 22024 89
imp 22025 89
all 22026
imp 22027 89
+ 127 22019
+ 17 6532
= 22029 22030
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
= 22020 22030
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22037 22044
imp 22028 22045
all 22046
all 22047
spec 1328 142 3291
spec 22048 5 22049
spec 22018 127 22050
spec 22001 1 22051
imp 6047 2948
= 21521 479
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
imp 11304 22058
imp 22059 89
imp 6054 22060
imp 22061 89
imp 22053 22062
imp 22063 89
imp 22064 15784
spec 21293 142 21294
spec 22065 5 22066
mp 1375 22067 3291
mp 21992 22052 22068
+ 479 6409
= 15768 22070
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 15745 15775
imp 22077 22078
+ 629 6773
= 22080 15424
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
= 22080 15753
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
all 22092
imp 22093 89
imp 15760 22094
imp 22087 22095
all 22096
spec 22048 127 22049
spec 22097 17 22098
spec 22079 1 22099
mp 1399 22100 3291
= 15460 1392
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
= 15776 15404
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 15617 22115
spec 15795 1 15796
spec 22116 17 22117
imp 6047 1041
= 21521 142
imp 22120 89
all 22121
imp 22122 89
imp 22123 89
imp 11304 22124
imp 22125 89
imp 6054 22126
imp 22127 89
imp 22119 22128
imp 22129 89
= 15776 22070
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 22130 22137
spec 15490 142 15491
spec 22138 1 22139
mp 1388 22140 3291
mp 22108 22118 22141
mp 21243 22101 22142
mp 15602 22069 22143
mp 21236 21985 22144
mp 1372 3291 3291
intro 22146
intro 22147
mp 1374 3291 22148
intro 22149
dne 22150
= 0 142
imp 22152 89
= 2 479
imp 22154 89
all 22155
imp 22156 89
spec 3898 142 3899
spec 112 142 3291
mp 22157 22158 22159
subst 206 0 142 3291 3941
mp 1357 3291 22161
intro 22162
mp 22153 22160 22163
mp 1363 22151 22164
mp 622 3291 3291
intro 22166
intro 22167
mp 1370 22165 22168
intro 22169
dne 22170
mp 622 22145 22171
mp 1385 3291 3291
intro 22173
intro 22174
mp 1387 3291 22175
intro 22176
dne 22177
mp 1363 22178 22164
mp 1182 3291 3291
intro 22180
intro 22181
mp 1383 22179 22182
intro 22183
dne 22184
mp 1182 22172 22185
mp 119 3291 22186
intro 22187
mp 1376 3291 3291
intro 22189
intro 22190
mp 1387 3291 22191
intro 22192
dne 22193
mp 1357 22194 3291
subst 1080 1 17 22195 3790
+ 479 1340
+ 142 48
= 22197 22198
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 16451
imp 16451 22205
imp 22207 89
imp 22206 22208
+ 281 1340
= 22210 1342
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 22217 5814
imp 5814 22217
imp 22219 89
imp 22218 22220
imp 22221 89
spec 1355 127 3291
spec 22222 17 22223
mp 22206 3291 3291
intro 22225
intro 22226
mp 22209 22224 22227
intro 22228
dne 22229
+ 281 69
= 22231 15726
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
subst 22238 142 0 3291 3291
mp 22205 22230 22239
subst 5814 17 1 22196 22240
mp 1359 3291 3291
intro 22242
intro 22243
mp 1374 3291 22244
intro 22245
dne 22246
mp 1357 22247 3291
subst 1189 127 1 22241 22248
mp 119 3291 22249
intro 22250
mp 14757 22188 22251
intro 22252
dne 22253
intro 22254
mp 1400 3291 22255
= 21229 1392
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
= 1390 15823
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
= 15768 15831
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
all 22275
imp 22276 89
imp 21971 15775
imp 22277 22278
spec 22097 5 22098
spec 22279 17 22280
= 15776 15831
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
all 22286
imp 22287 89
imp 21971 22288
spec 15795 5 15796
spec 22289 127 22290
mp 21992 22291 22068
mp 22270 22281 22292
subst 1060 5 1 3291 3821
subst 22137 1 5 22294 22141
mp 22263 22293 22295
intro 22296
mp 1401 22256 22297
intro 22298
intro 22299
intro 22300
gen 22301
gen 22302
gen 22303
gen 22304
gen 22305
mp 1411 21963 22306
intro 22307
+ 142 7744
= 22309 1
= 1341 1
= 1341 128
refl 1342
law 22313
subst 22312 48 0 9185 22314
subst 22311 8549 17 9697 22315
subst 22310 1342 17 22316 3291
= 1 22309
= 22309 143
refl 1341
law 22320
subst 22319 1340 0 9180 22321
subst 22310 9694 127 19867 22322
subst 22318 1341 127 22323 22321
subst 5814 1341 17 22317 22324
mp 16451 3291 22325
intro 22326
gen 22327
mp 1345 3291 22328
intro 22329
dne 22330
mp 37 3291 22331
intro 22332
gen 22333
mp 1348 3291 22334
intro 22335
dne 22336
intro 22337
mp 1350 3291 22338
+ 142 1340
= 22340 1342
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
+ 17 1340
= 22348 1342
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
all 22353
imp 22354 89
spec 1338 0 3291
spec 22355 5 22356
subst 22347 5 1 3291 22357
intro 22358
mp 1351 22339 22359
intro 22360
gen 22361
gen 22362
mp 1356 22308 22363
intro 22364
+ 5 10795
+ 5 70
= 22366 22367
imp 22368 89
all 22369
imp 22370 89
spec 1335 0 3291
+ 1 10794
= 22373 22373
spec 22369 0 3291
refl 22373
law 22376
mp 22374 22375 22377
intro 22378
mp 22371 22372 22379
intro 22380
gen 22381
gen 22382
mp 1339 22365 22383
intro 22384
= 22080 15840
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
+ 800 22019
+ 281 6532
= 22393 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
* 800 148
+ 629 22402
= 22403 15840
imp 22404 89
all 22405
imp 22406 89
spec 22399 150 3291
* 629 150
+ 281 22409
* 629 25
+ 142 22411
= 22410 22412
spec 22405 25 3291
= 22403 1
+ 281 15864
+ 22416 6817
* 800 142
+ 629 22418
* 800 17
+ 22419 22420
= 22421 1
+ 479 16021
+ 22423 6817
+ 281 7097
+ 22425 22420
= 22426 1
+ 15403 16021
+ 281 22420
+ 22429 7097
= 22430 1
+ 15831 16021
+ 21575 7097
= 22433 1
+ 16000 142
+ 6741 22435
* 800 150
+ 479 22437
= 1 22438
= 22438 1
+ 6741 16000
+ 142 22441
* 5 800
* 127 800
+ 22443 22444
+ 479 22445
= 22446 1
+ 142 16000
+ 6741 22448
+ 479 22444
+ 22443 22450
+ 22443 1
= 22451 22452
spec 10012 16000 10013
refl 22449
law 22455
subst 22453 22448 22435 22454 22456
+ 479 22452
+ 22443 10010
= 22458 22459
spec 10025 6741 10026
spec 22460 16000 22461
subst 22447 22449 22436 22457 22462
= 22438 10010
= 22437 1
* 629 42
* 800 1292
= 22467 1
+ 6409 16021
+ 6773 7097
= 22470 1
+ 6741 16021
+ 22443 7097
= 22473 22452
* 1 800
= 6437 22475
spec 66 629 3291
spec 22476 17 22477
refl 22472
law 22479
subst 22474 16021 16000 22478 22480
+ 1 7097
= 22470 22482
spec 22476 1 22477
refl 22469
law 22485
subst 22483 6409 6741 22484 22486
subst 22471 22472 22441 22481 22487
* 800 8
+ 6773 6437
= 22489 22490
* 833 8
+ 22019 6532
= 22492 22493
all 22494
spec 74 629 3291
spec 22495 1 22496
spec 22491 17 22497
subst 22468 22469 22441 22488 22498
= 22437 6437
spec 8523 1 8524
refl 22411
law 22502
subst 22500 25 42 22501 22503
subst 22465 22466 22441 22499 22504
refl 22412
law 22506
subst 22464 22411 22441 22505 22507
subst 22440 22442 22436 22463 22508
subst 22439 22412 22436 22509 22507
+ 6741 142
+ 22511 16000
+ 22443 479
+ 22513 22444
= 22514 1
+ 22513 1
= 22516 22459
* 17 833
+ 22518 5
+ 22519 1
+ 22518 8
= 22520 22521
all 22522
spec 23 6741 3291
spec 22523 142 22524
spec 22517 16000 22525
subst 22515 22449 22436 22457 22526
+ 22511 16021
+ 22513 7097
= 22529 22516
refl 22528
law 22531
subst 22530 16021 16000 22478 22532
= 22433 22482
= 21575 1
+ 142 6741
spec 10012 6741 10013
= 21575 10010
refl 15831
law 22539
subst 22538 6409 6741 22484 22540
subst 22535 22536 22511 22537 22541
refl 22432
law 22543
subst 22534 15831 22511 22542 22544
subst 22434 22528 22512 22533 22545
subst 22434 22512 22436 22527 22546
subst 22434 22436 22412 22510 22547
= 22430 22482
refl 22428
law 22550
subst 22549 15403 15831 3291 22551
subst 22431 22432 22412 22548 22552
+ 16000 479
+ 15897 22554
= 1 22430
+ 15897 479
+ 22557 16000
* 17 800
+ 22559 281
+ 22560 22444
= 22561 1
+ 479 16000
+ 15897 22563
+ 281 22444
+ 22559 22565
+ 22559 1
= 22566 22567
+ 1 281
= 10022 22569
spec 15 479 3291
spec 22570 16000 22571
refl 22564
law 22573
subst 22568 22563 22554 22572 22574
+ 22560 1
+ 22559 10022
= 22576 22577
* 127 833
+ 22579 5
+ 22580 1
+ 22579 8
= 22581 22582
all 22583
spec 23 15897 3291
spec 22584 479 22585
spec 22578 16000 22586
subst 22562 22564 22555 22575 22587
+ 22557 16021
+ 22560 7097
= 22590 22576
refl 22589
law 22592
subst 22591 16021 16000 22478 22593
= 22429 1
+ 479 15897
spec 22570 15897 22571
= 22429 10022
spec 22476 5 22477
refl 15403
law 22600
subst 22598 6817 15897 22599 22601
subst 22595 22596 22557 22597 22602
subst 22549 15403 22557 22603 22551
subst 22431 22589 22558 22594 22604
subst 22431 22558 22555 22588 22605
subst 22556 22428 22555 22606 22551
+ 22554 15897
+ 22444 281
+ 22609 22559
= 22610 1
+ 16000 22557
+ 22444 22567
+ 22444 1
+ 22559 22614
= 22613 22615
* 142 833
+ 22617 8
+ 22617 1
+ 5 22619
= 22618 22620
all 22621
spec 34 16000 3291
spec 22622 15897 22623
spec 22616 479 22624
+ 16000 22596
+ 281 22559
+ 22444 22627
= 22628 22614
refl 22626
law 22630
subst 22629 22596 22557 22597 22631
+ 22609 1
+ 22444 10022
= 22633 22634
+ 22617 5
+ 22636 1
= 22637 22618
all 22638
spec 23 16000 3291
spec 22639 479 22640
spec 22635 15897 22641
subst 22611 22626 22612 22632 22642
subst 22611 22612 22555 22625 22643
+ 22554 6817
+ 22609 22420
= 22646 22633
refl 22645
law 22648
subst 22647 6817 15897 22599 22649
+ 1 22420
= 22426 22651
= 22425 1
= 22425 10022
refl 22423
law 22655
subst 22654 16021 16000 22478 22656
subst 22653 22563 22554 22572 22657
refl 22424
law 22659
subst 22652 22423 22554 22658 22660
subst 22427 22645 22608 22650 22661
subst 22427 22608 22555 22644 22662
subst 22427 22555 22428 22607 22663
subst 22427 22428 22412 22553 22664
= 22421 22651
refl 22417
law 22667
subst 22666 22416 22423 3291 22668
subst 22422 22424 22412 22665 22669
+ 5651 281
+ 15897 22671
= 1 22421
+ 22671 15897
+ 5701 629
+ 22675 22559
= 22676 1
+ 15897 281
+ 5651 22678
+ 5701 22567
+ 5701 1
+ 22559 22681
= 22680 22682
+ 5629 8
+ 5629 1
+ 5 22685
= 22684 22686
all 22687
spec 34 5651 3291
spec 22688 15897 22689
spec 22683 281 22690
+ 281 15897
+ 5651 22692
+ 629 22559
+ 5701 22694
= 22695 22681
+ 1 629
= 16843 22697
spec 15 281 3291
spec 22698 15897 22699
refl 22693
law 22701
subst 22696 22692 22678 22700 22702
+ 22675 1
+ 5701 16843
= 22704 22705
+ 5629 5
+ 22707 1
= 22708 22684
all 22709
spec 23 5651 3291
spec 22710 281 22711
spec 22706 15897 22712
subst 22677 22693 22679 22703 22713
subst 22677 22679 22672 22691 22714
+ 22671 6817
+ 22675 22420
= 22717 22704
refl 22716
law 22719
subst 22718 6817 15897 22599 22720
= 22419 1
+ 281 5651
spec 22698 5651 22699
= 22419 16843
spec 22476 127 22477
refl 22416
law 22727
subst 22725 15864 5651 22726 22728
subst 22722 22723 22671 22724 22729
subst 22666 22416 22671 22730 22668
subst 22422 22716 22674 22721 22731
subst 22422 22674 22672 22715 22732
subst 22673 22417 22672 22733 22668
+ 15897 5651
+ 281 22735
+ 22559 5701
+ 629 22737
= 22738 1
+ 15897 22723
+ 629 5701
+ 22559 22741
= 22742 22567
refl 22740
law 22744
subst 22743 22723 22671 22724 22745
+ 629 22567
+ 22559 16843
= 22747 22748
+ 800 8
+ 5 16852
= 22750 22751
all 22752
spec 34 281 3291
spec 22753 15897 22754
spec 22749 5651 22755
subst 22739 22740 22672 22746 22756
= 22403 16843
= 22402 1
* 629 1292
* 800 1230
= 22761 1
+ 6817 15864
+ 22420 22418
= 22764 1
+ 15897 15864
+ 22559 22418
= 22767 22567
refl 22766
law 22769
subst 22768 15864 5651 22726 22770
+ 1 22418
= 22764 22772
refl 22763
law 22774
subst 22773 6817 15897 22599 22775
subst 22765 22766 22735 22771 22776
* 800 25
+ 22420 6437
= 22778 22779
spec 22495 5 22496
spec 22780 127 22781
subst 22762 22763 22735 22777 22782
= 22402 6437
spec 10324 5 10325
refl 22409
law 22786
subst 22784 150 1292 22785 22787
subst 22759 22760 22735 22783 22788
refl 22410
law 22790
subst 22758 22409 22735 22789 22791
subst 22415 22736 22672 22757 22792
subst 22415 22672 22417 22734 22793
subst 22415 22417 22412 22670 22794
mp 22413 22414 22795
intro 22796
mp 22407 22408 22797
intro 22798
mp 22401 3291 22799
intro 22800
gen 22801
mp 15834 3291 22802
intro 22803
dne 22804
mp 22392 3291 22805
intro 22806
gen 22807
mp 15837 3291 22808
intro 22809
dne 22810
mp 22277 3291 22811
intro 22812
gen 22813
mp 1247 3291 22814
intro 22815
dne 22816
mp 22270 3291 22817
intro 22818
gen 22819
mp 1250 3291 22820
intro 22821
dne 22822
intro 22823
intro 22824
gen 22825
gen 22826
gen 22827
gen 22828
mp 1329 22385 22829
intro 22830
= 775 10348
imp 22832 89
all 22833
imp 22834 89
imp 22835 136
imp 1323 22836
+ 5 479
= 184 22838
imp 22839 89
all 22840
imp 22841 89
imp 22842 123
imp 21236 22843
all 22844
spec 1300 17 3291
spec 22845 5 22846
spec 22837 1 22847
mp 1155 22848 3291
= 128 1292
imp 22850 89
all 22851
imp 22852 89
imp 745 5879
imp 19472 22854
spec 16869 17 16870
spec 22855 42 22856
mp 850 22857 3291
spec 22851 1 3291
mp 8543 22859 22501
intro 22860
mp 22853 22858 22861
mp 1296 22849 22862
mp 123 5578 22863
= 7 1233
imp 22865 89
all 22866
imp 22867 89
= 184 10348
imp 22869 89
all 22870
imp 22871 89
imp 22872 123
imp 1316 22873
spec 22845 1 22846
spec 22874 5 22875
= 21358 15384
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 1323 22883
= 15460 15823
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 21236 22891
all 22892
spec 1167 17 3291
spec 22893 5 22894
spec 22884 1 22895
mp 1155 22896 3291
mp 1164 22876 22897
= 128 1233
imp 22899 89
all 22900
imp 22901 89
spec 15174 8725 15175
mp 534 22903 3291
= 18 8725
spec 22900 5 3291
spec 8523 5 8524
mp 22905 22906 22907
intro 22908
mp 22902 22904 22909
mp 22868 22898 22910
mp 219 22864 22911
intro 22912
intro 22913
intro 22914
gen 22915
gen 22916
gen 22917
mp 1307 22831 22918
intro 22919
+ 1292 1
= 22921 17
imp 22922 89
all 22923
imp 22924 89
= 775 1230
imp 22926 89
all 22927
imp 22928 89
+ 1230 1
= 22930 5
imp 22931 89
all 22932
imp 22933 89
imp 22934 5879
imp 22929 22935
spec 16869 42 16870
spec 22936 5 22937
mp 1296 22938 3291
imp 201 22934
imp 1316 22940
+ 17 479
+ 22942 1
= 22943 5
imp 22944 89
all 22945
imp 22946 89
imp 201 22947
imp 21236 22948
all 22949
spec 1290 17 3291
spec 22950 1 22951
spec 22941 5 22952
mp 1164 22953 22897
mp 215 19525 3291
mp 494 22954 22955
mp 22925 22939 22956
mp 19529 19530 22957
intro 22958
dne 22959
intro 22960
intro 22961
gen 22962
gen 22963
gen 22964
mp 1301 22920 22965
intro 22966
= 128 413
imp 22968 89
all 22969
imp 22970 89
imp 5879 136
imp 22971 22972
imp 123 745
imp 17571 22974
all 22975
spec 140 5 3291
spec 22976 6 22977
spec 22973 1 22978
mp 20102 22979 20116
mp 201 22980 3291
+ 8657 1
= 22982 17
imp 22983 89
all 22984
imp 22985 89
= 174 17
imp 22987 89
all 22988
imp 22989 89
= 22982 150
imp 22991 89
all 22992
imp 22993 89
+ 8687 1
= 22995 148
imp 22996 89
all 22997
imp 22998 89
= 149 5
imp 23000 89
all 23001
imp 23002 89
= 22995 5
imp 23004 89
all 23005
imp 23006 89
imp 23003 23007
imp 22999 23008
+ 479 281
+ 23010 1
= 23011 17
imp 23012 89
all 23013
imp 23014 89
= 23011 5
imp 23016 89
all 23017
imp 23018 89
imp 123 23019
imp 23015 23020
all 23021
spec 140 1233 3291
spec 23022 25 23023
spec 23009 5 23024
= 10010 5
imp 23026 89
all 23027
imp 23028 89
= 22995 10081
imp 23030 89
all 23031
imp 23032 89
imp 23029 23033
imp 19310 23034
+ 17886 1
= 23036 586
imp 23037 89
all 23038
imp 23039 89
imp 123 23040
imp 19320 23041
all 23042
+ 281 17
+ 23044 1
= 23045 150
imp 23046 89
all 23047
imp 23048 89
imp 123 23049
imp 19331 23050
all 23051
all 23052
spec 159 17 3291
spec 23053 17 23054
spec 23043 127 23055
spec 23035 1 23056
mp 15055 23057 19345
imp 207 23029
imp 6087 23059
spec 1228 127 3291
spec 23060 1 23061
mp 1853 23062 17928
mp 207 23063 3291
mp 745 23058 23064
mp 22994 23025 23065
= 150 1
imp 23067 23003
spec 125 25 3291
spec 23068 5 23069
mp 120 23070 3291
mp 22990 23066 23071
intro 23072
imp 3546 89
imp 16866 23074
spec 204 17 3291
spec 23075 5 23076
mp 5875 23077 3291
= 9694 1
= 9694 128
subst 23080 0 1 3934 9699
subst 23079 25 5 3291 23081
subst 3546 8549 5 23082 9700
mp 37 23078 23083
intro 23084
mp 207 23073 23085
mp 22986 3291 23086
intro 23087
gen 23088
mp 122 22981 23089
intro 23090
dne 23091
intro 23092
intro 23093
gen 23094
gen 23095
gen 23096
mp 1291 22967 23097
intro 23098
imp 21613 1853
spec 1143 17 3291
spec 23100 1 23101
+ 1265 1145
+ 9694 1147
= 23103 23104
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
+ 1233 1231
+ 8549 1234
= 23112 23113
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
= 1308 21450
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23120 23127
+ 1230 1389
+ 1233 1391
= 23129 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23137 15830
all 23138
+ 1230 6817
+ 1233 6409
= 23140 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
= 21964 15404
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
imp 23148 23155
all 23156
all 23157
spec 1255 17 3291
spec 23158 1 23159
spec 23139 0 23160
spec 23128 5 23161
+ 2413 1231
= 23163 1309
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
spec 22884 8 22895
mp 1273 23171 3291
subst 22883 8 8 10837 23172
subst 23170 5 4957 9704 23173
mp 23111 23162 23174
mp 21354 23102 23175
intro 23176
mp 1274 3291 23177
= 23103 1157
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
+ 2413 1234
= 21358 23186
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23170 23193
spec 22893 8 22894
spec 23194 5 23195
+ 19863 1234
= 21358 23197
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 23127 23120
imp 15830 23137
all 23206
imp 23155 23148
all 23208
all 23209
spec 1260 17 3291
spec 23210 1 23211
spec 23207 0 23212
spec 23205 5 23213
spec 21614 1 21615
mp 1118 23215 3291
mp 21354 23214 23216
subst 23204 8 8 10837 23217
subst 23170 4957 5 8553 23218
mp 23185 23196 23219
intro 23220
mp 1275 23178 23221
intro 23222
gen 23223
gen 23224
gen 23225
mp 1281 23099 23226
intro 23227
= 1146 21347
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
* 127 0
+ 17 23236
= 23237 1130
imp 23238 89
all 23239
imp 23240 89
spec 23233 0 3291
= 22366 15507
spec 23239 1 3291
= 23237 1
= 163 1
+ 0 163
= 1 23247
= 23247 1
+ 0 6849
spec 3 6849 3291
= 23247 2
refl 15507
law 23253
subst 23252 70 6849 11705 23254
subst 23249 23250 6849 23251 23255
subst 23248 15507 6849 23256 23254
subst 23246 6849 15507 23257 11705
subst 14504 70 5 3291 14506
subst 1189 70 15507 23258 23259
= 23237 25
mul0 17
law 23262
refl 22366
law 23264
subst 23261 10795 0 23263 23265
subst 23245 4957 5 8553 23266
subst 23245 5 15507 23260 23267
mp 23243 23244 23268
intro 23269
mp 23241 23242 23270
intro 23271
mp 23235 3291 23272
intro 23273
gen 23274
mp 1140 3291 23275
intro 23276
dne 23277
intro 23278
gen 23279
gen 23280
mp 1264 23228 23281
intro 23282
+ 10054 1389
+ 8657 1391
= 23284 23285
imp 23286 89
all 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
+ 142 281
+ 23293 6817
+ 8687 6409
= 23294 23295
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
+ 10054 14297
= 23303 23285
imp 23304 89
all 23305
imp 23306 89
spec 23300 5 3291
spec 23305 1 3291
= 23303 1
+ 17 1243
+ 127 15868
= 23312 1
+ 17 1244
+ 127 15392
= 23315 1
+ 5815 1233
+ 8657 1389
= 1 23318
= 23318 1
+ 1233 5815
+ 8657 15998
= 23322 1
+ 5815 127
+ 17 23324
+ 15998 1
+ 127 23326
+ 15998 128
= 23327 23328
spec 10065 5815 10066
spec 23329 127 23330
+ 127 5815
+ 17 23332
+ 142 15998
+ 127 23334
= 23335 128
spec 10324 5815 10325
refl 23333
law 23338
subst 23336 23332 23324 23337 23339
+ 127 143
= 22982 23341
spec 10084 127 10085
spec 23342 5815 23343
subst 23323 23333 23325 23340 23344
subst 23323 23325 23317 23331 23345
= 23318 22982
refl 1235
law 23348
subst 23347 1234 5815 7519 23349
subst 23320 23321 23317 23346 23350
subst 23319 1235 23317 23351 23349
= 23315 128
= 15392 143
subst 23354 1234 5815 7519 15978
subst 15870 23332 23324 23337 23355
refl 23314
law 23357
subst 23353 1244 23324 23356 23358
subst 23316 23325 23317 23331 23359
subst 23316 23317 1235 23352 23360
= 23312 128
refl 23311
law 23363
subst 23362 1243 1244 3291 23364
subst 23313 23314 1235 23361 23365
* 5 479
+ 23367 1230
= 1 23312
+ 23367 142
+ 17 23370
+ 15875 1
+ 127 23372
+ 15875 128
= 23373 23374
spec 10065 23367 10066
spec 23375 142 23376
+ 142 23367
spec 10012 23367 10013
= 15868 10010
spec 6786 5 6787
refl 1243
law 23382
subst 23380 1231 23367 23381 23383
subst 15869 23378 23370 23379 23384
subst 23362 1243 23370 23385 23364
subst 23313 23371 23368 23377 23386
subst 23369 23311 23368 23387 23364
+ 1230 23367
+ 10054 15875
= 23390 1
+ 17 23378
+ 479 15875
+ 127 23393
= 23394 128
refl 23392
law 23396
subst 23395 23378 23370 23379 23397
spec 10080 23367 10086
subst 23391 23392 23371 23398 23399
subst 23391 23371 23368 23377 23400
= 23303 10078
refl 1232
law 23403
subst 23402 1231 23367 23381 23404
subst 23310 23389 23368 23401 23405
subst 23310 23368 23311 23388 23406
subst 23310 23311 1235 23366 23407
mp 1236 23309 23408
intro 23409
mp 23307 23308 23410
intro 23411
mp 23302 3291 23412
intro 23413
gen 23414
mp 1247 3291 23415
intro 23416
dne 23417
mp 23292 3291 23418
intro 23419
gen 23420
mp 1250 3291 23421
intro 23422
dne 23423
intro 23424
gen 23425
gen 23426
gen 23427
gen 23428
mp 1261 23283 23429
intro 23430
= 15868 1392
imp 23432 89
all 23433
imp 23434 89
spec 22075 5 3291
spec 23433 1 3291
= 23311 23314
+ 1 15868
+ 1 15392
= 23439 23440
= 15868 15392
imp 23441 23442
+ 1 22416
= 23444 13
= 22416 5
imp 23445 23446
all 23447
spec 46 1243 3291
spec 23448 1244 23449
spec 23443 17 23450
= 1 23315
subst 23452 23314 23317 23360 23358
subst 23320 23317 23314 23453 23351
subst 23310 1235 23314 23454 3291
= 1 23303
subst 23456 1232 23368 23406 23404
subst 23313 23368 1232 23457 23387
subst 23313 1232 23314 23455 23458
mp 23438 23451 23459
mp 1245 23437 23460
intro 23461
mp 23435 23436 23462
intro 23463
mp 22077 3291 23464
intro 23465
gen 23466
mp 1238 3291 23467
intro 23468
dne 23469
mp 1399 3291 23470
intro 23471
gen 23472
mp 1241 3291 23473
intro 23474
dne 23475
intro 23476
gen 23477
gen 23478
gen 23479
gen 23480
mp 1256 23431 23481
intro 23482
+ 163 1
= 23484 17
imp 23485 89
all 23486
imp 23487 89
= 128 163
imp 23489 89
all 23490
imp 23491 89
= 143 161
imp 23493 89
all 23494
imp 23495 89
= 162 5
imp 23497 89
all 23498
imp 23499 89
imp 23500 745
imp 23496 23501
imp 123 23029
imp 17504 23503
all 23504
spec 140 17 3291
spec 23505 70 23506
spec 23502 5 23507
= 143 1145
imp 23509 89
all 23510
imp 23511 89
imp 359 23512
spec 389 17 3291
spec 23513 1 23514
mp 359 23515 17389
mp 23492 23508 23516
imp 23246 23500
spec 125 70 3291
spec 23518 5 23519
mp 1138 23520 3291
mp 23488 23517 23521
intro 23522
= 163 368
subst 23524 1 0 3291 14506
subst 23246 10795 0 23263 23525
subst 1189 70 0 23526 23259
mp 1008 3291 23527
intro 23528
mp 207 23523 23529
mp 132 3291 23530
intro 23531
gen 23532
mp 1140 3291 23533
intro 23534
dne 23535
intro 23536
intro 23537
gen 23538
gen 23539
mp 1229 23483 23540
intro 23541
= 23484 142
imp 23543 89
imp 1013 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 604 23549
imp 23550 89
imp 21388 23551
imp 23552 89
imp 23553 89
all 23554
imp 20617 89
imp 534 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 355 23561
imp 23562 89
imp 1031 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
spec 1039 17 3291
spec 23568 5 23569
= 1146 21371
imp 23571 89
all 23572
imp 23573 89
imp 23574 89
all 23575
imp 23576 89
spec 23575 1 3291
+ 127 10795
= 22367 23579
spec 1216 0 3291
= 1129 1
+ 163 17
= 23583 1
+ 142 23236
= 1 23585
= 23585 1
= 23585 143
refl 23579
law 23589
subst 23588 10795 0 23263 23590
subst 23587 9694 127 19867 23591
subst 23586 23579 127 23592 23590
= 162 479
imp 23594 89
imp 1182 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 474 23600
imp 23601 89
imp 21661 23602
imp 23603 89
imp 2186 2948
= 21408 479
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 1013 23610
imp 23611 89
imp 474 23612
imp 23613 89
imp 23605 23614
imp 23615 89
imp 23616 23543
imp 23604 23617
imp 1357 1008
= 19229 281
imp 23620 89
imp 11304 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 1363 23626
imp 23627 89
imp 23619 23628
imp 23629 89
imp 1357 4857
= 1377 281
imp 23632 89
all 23633
imp 23634 89
imp 23635 89
imp 1182 23636
imp 23637 89
imp 1363 23638
imp 23639 89
imp 23631 23640
imp 23641 89
imp 23642 1184
imp 23630 23643
all 23644
= 1014 629
imp 23646 89
imp 1013 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 604 23652
imp 23653 89
imp 1009 23654
imp 23655 89
imp 1007 6064
= 1043 629
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 534 23662
imp 23663 89
imp 604 23664
imp 23665 89
imp 23657 23666
imp 23667 89
= 993 281
imp 23668 23669
imp 23656 23670
all 23671
all 23672
spec 1212 127 3291
spec 23673 17 23674
spec 23645 1 23675
spec 23618 5 23676
mp 23553 23677 3291
mp 1424 23678 3291
subst 23584 127 23579 23593 23679
+ 6849 5
= 1 23583
= 23583 42
refl 1062
law 23684
subst 23683 70 6849 11705 23685
subst 23682 1062 23681 23686 23685
+ 5 6849
spec 8543 6849 8544
= 1129 25
refl 22367
law 23691
subst 23690 70 6849 11705 23692
subst 23582 23688 23681 23689 23693
subst 23582 23681 1062 23687 23694
subst 23582 1062 23579 23680 23695
mp 23580 23581 23696
intro 23697
mp 1218 23578 23698
intro 23699
mp 23577 3291 23700
intro 23701
gen 23702
mp 23555 23570 23703
intro 23704
dne 23705
intro 23706
gen 23707
gen 23708
gen 23709
mp 1225 23542 23710
intro 23711
imp 2186 1007
= 19181 479
imp 23714 89
imp 1182 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 474 23720
imp 23721 89
imp 23713 23722
imp 23723 89
imp 23616 1018
imp 23724 23725
imp 474 23726
imp 23642 1187
imp 23630 23728
imp 1363 23729
all 23730
imp 23669 89
imp 534 23732
imp 23733 89
imp 23668 23734
imp 23656 23735
imp 604 23736
all 23737
all 23738
spec 1206 127 3291
spec 23739 17 23740
spec 23731 5 23741
spec 23727 1 23742
mp 604 23743 15194
mp 1025 23744 3291
mp 1054 23745 3291
mp 994 3291 3291
intro 23747
intro 23748
mp 996 23746 23749
intro 23750
dne 23751
mp 994 3291 23752
intro 23753
= 556 1
= 556 13
= 463 6849
subst 23757 17 0 3291 14248
subst 19252 1340 0 9180 23758
refl 993
law 23760
subst 23756 69 0 23759 23761
subst 23755 2 1 10834 23762
subst 23755 1 127 21941 23763
mp 994 3291 23764
intro 23765
mp 2237 23754 23766
intro 23767
dne 23768
intro 23769
intro 23770
gen 23771
gen 23772
gen 23773
gen 23774
mp 1213 23712 23775
intro 23776
mp 1022 3291 3291
intro 23778
intro 23779
mp 1024 3291 23780
intro 23781
dne 23782
mp 604 23783 3291
= 556 142
imp 23785 89
imp 2192 23786
imp 23787 89
+ 6038 1
= 23789 281
imp 23790 89
imp 11304 23791
imp 23792 89
imp 2187 89
imp 3546 23794
+ 1173 5
= 23796 479
imp 23797 89
imp 622 23798
imp 23799 89
+ 6038 17
= 23801 281
imp 23802 89
imp 21975 23803
imp 23804 89
imp 21743 21788
imp 23805 23806
= 672 629
imp 23808 89
all 23809
imp 23810 89
+ 2992 127
= 23812 629
imp 23813 89
imp 23811 23814
imp 23815 89
= 479 5
imp 23817 23074
imp 23818 89
imp 21763 23819
imp 23816 23820
all 23821
+ 5988 17
= 23823 800
imp 23824 89
imp 16851 23825
imp 23826 89
= 281 5
imp 23828 1190
imp 23829 89
imp 21785 23830
imp 23827 23831
all 23832
all 23833
spec 21815 127 21831
spec 23834 5 23835
spec 23822 1 23836
spec 23807 17 23837
mp 23800 23838 3291
mp 21718 23839 3291
mp 2187 3291 3291
intro 23841
intro 23842
mp 23795 23840 23843
intro 23844
dne 23845
subst 23793 5 17 23846 3291
intro 23847
mp 21718 23848 21847
mp 1178 3291 23849
intro 23850
gen 23851
mp 21712 3291 23852
intro 23853
dne 23854
intro 23855
mp 21713 23856 21861
intro 23857
mp 2192 23858 21869
intro 23859
mp 474 21881 3291
mp 21716 23860 23861
intro 23862
mp 1015 3291 3291
intro 23864
intro 23865
mp 1017 3291 23866
intro 23867
dne 23868
mp 1015 23863 23869
intro 23870
mp 1013 3291 3291
intro 23872
intro 23873
mp 1017 3291 23874
intro 23875
dne 23876
mp 1013 23871 23877
intro 23878
mp 1018 23879 3291
mp 23788 3291 23880
intro 23881
gen 23882
mp 1020 23784 23883
intro 23884
dne 23885
intro 23886
intro 23887
intro 23888
gen 23889
gen 23890
gen 23891
gen 23892
mp 1207 23777 23893
intro 23894
= 479 208
imp 23896 89
all 23897
spec 452 142 3291
spec 21316 142 21317
mp 21310 23900 21322
intro 21845
intro 23902
mp 1177 3291 23903
intro 23904
dne 23905
mp 1172 23901 23906
mp 1363 23899 23907
= 142 17
imp 1188 89
imp 23909 23910
imp 23911 89
= 672 6
imp 23913 89
all 23914
imp 23915 89
* 208 142
+ 23917 127
= 23918 281
imp 23919 89
imp 23916 23920
imp 23921 89
+ 9223 5
= 23923 281
imp 23924 89
imp 188 23925
imp 23926 89
= 128 479
imp 23928 89
all 23929
imp 23930 89
= 8 281
imp 23932 89
all 23933
imp 23934 89
imp 23935 21764
imp 12468 23936
spec 229 142 3291
spec 23937 17 23938
+ 9228 17
= 23940 629
+ 58 142
= 23942 629
imp 23943 478
imp 23941 23944
imp 19075 23945
= 672 413
imp 23947 89
all 23948
imp 23949 89
* 183 5
+ 23951 127
= 23952 800
* 183 1
+ 23954 479
= 23955 800
imp 23956 219
imp 23953 23957
imp 23950 23958
all 23959
= 3324 671
imp 23961 89
all 23962
imp 23963 89
+ 3906 142
= 23965 833
= 697 833
imp 23967 219
imp 23966 23968
imp 23964 23969
all 23970
all 23971
= 679 2363
= 682 2363
imp 23974 219
imp 23973 23975
imp 677 23976
all 23977
all 23978
all 23979
= 679 2523
= 682 2523
imp 23982 219
imp 23981 23983
imp 677 23984
all 23985
all 23986
all 23987
all 23988
spec 691 281 3291
spec 23989 1 23990
spec 23980 5 23991
spec 23972 127 23992
spec 23960 17 23993
spec 23946 142 23994
mp 188 23995 3291
mp 23924 23996 3291
mp 23919 23997 3291
mp 19228 23939 23998
= 3324 183
imp 24000 89
all 24001
imp 24002 89
* 6 479
+ 24004 142
= 24005 629
+ 58 17
= 24007 629
imp 24008 23935
imp 24006 24009
imp 24003 24010
= 3497 413
imp 24012 89
all 24013
imp 24014 89
+ 23951 479
= 24016 800
+ 23954 127
= 24018 800
imp 24019 219
imp 24017 24020
imp 24015 24021
all 24022
= 6899 671
imp 24024 89
all 24025
imp 24026 89
+ 3906 281
= 24028 833
imp 24029 23968
imp 24027 24030
all 24031
all 24032
spec 23980 127 23991
spec 24033 5 24034
spec 24023 142 24035
spec 24011 17 24036
mp 23916 24037 3291
mp 23919 24038 3291
mp 23924 24039 3291
mp 23931 23999 24040
mp 23909 3291 24041
+ 23917 5
= 23918 24043
= 10323 42
imp 24045 23909
= 10011 13
imp 24047 23817
all 24048
spec 46 127 3291
spec 24049 5 24050
spec 24046 23917 24051
= 24005 1
= 629 1
= 23940 24007
subst 4857 142 17 24041 8514
refl 23923
law 24057
subst 24055 17 142 24056 24058
= 1 23940
subst 24060 23923 281 3291 24058
subst 24054 23923 24043 24059 24061
subst 24053 281 24043 24062 3291
mp 24044 24052 24063
mp 1188 24042 24064
intro 24065
intro 24066
mp 23924 3291 3291
intro 24068
intro 24069
mp 23926 3291 24070
intro 24071
dne 24072
mp 23924 24067 24073
intro 24074
mp 188 3291 3291
intro 24076
intro 24077
mp 23926 3291 24078
intro 24079
dne 24080
mp 188 24075 24081
intro 24082
+ 8506 17
= 24084 629
imp 24085 89
imp 5879 24086
imp 24087 89
subst 24088 479 208 3291 3291
mp 23927 24083 24089
intro 24090
mp 23919 3291 3291
intro 24092
intro 24093
mp 23921 3291 24094
intro 24095
dne 24096
mp 23919 24091 24097
intro 24098
mp 23916 3291 3291
intro 24100
intro 24101
mp 23921 3291 24102
intro 24103
dne 24104
mp 23916 24099 24105
intro 24106
+ 5815 142
= 24108 629
imp 24109 89
imp 18911 24110
imp 24111 89
subst 24112 479 208 3291 3291
mp 23922 24107 24113
mp 23912 3291 24114
intro 24115
gen 24116
mp 23898 23908 24117
intro 24118
dne 24119
intro 24120
intro 24121
gen 24122
gen 24123
gen 24124
gen 24125
gen 24126
gen 24127
mp 1200 23895 24128
intro 24129
spec 15398 1 3291
= 1148 1146
spec 15386 5 3291
+ 142 10571
= 1 24134
refl 1146
law 24136
subst 24135 1146 1148 3291 24137
mp 24132 24133 24138
intro 24139
mp 15388 24131 24140
intro 24141
mp 15400 3291 24142
intro 24143
gen 24144
mp 1151 3291 24145
intro 24146
dne 24147
mp 15391 3291 24148
intro 24149
gen 24150
mp 1154 3291 24151
intro 24152
dne 24153
intro 24154
gen 24155
gen 24156
gen 24157
mp 1168 24130 24158
intro 24159
+ 127 161
= 1147 24161
imp 24162 89
all 24163
imp 24164 89
= 1147 161
imp 24166 89
all 24167
imp 24168 89
= 1234 10081
imp 24170 89
all 24171
imp 24172 89
imp 24173 8410
imp 6087 24174
= 1391 18
imp 24176 89
all 24177
imp 24178 89
imp 24179 6865
imp 12500 24180
all 24181
spec 1127 127 3291
spec 24182 17 24183
spec 24175 163 24184
= 163 163
spec 24167 5 3291
refl 163
law 24188
mp 24186 24187 24189
intro 24190
mp 24169 24185 24191
= 368 1129
spec 24163 1 3291
= 1145 1
= 1 24161
refl 1129
law 24197
subst 24196 1129 1130 3291 24198
+ 0 1145
= 1 24200
= 24200 1
+ 0 8506
spec 3 8506 3291
= 24200 2
refl 1130
law 24206
subst 24205 368 8506 14976 24207
subst 24202 24203 8506 24204 24208
subst 24201 1130 8506 24209 24207
subst 24195 8506 1130 24210 14976
subst 24195 1130 1129 24199 24211
mp 24193 24194 24212
intro 24213
mp 24165 24192 24214
mp 2156 3291 24215
intro 24216
gen 24217
mp 1133 3291 24218
intro 24219
dne 24220
mp 372 3291 24221
intro 24222
gen 24223
mp 1136 3291 24224
intro 24225
dne 24226
intro 24227
gen 24228
gen 24229
mp 1144 24160 24230
intro 24231
= 368 8725
imp 24233 89
all 24234
imp 24235 89
= 1147 18
imp 24237 89
all 24238
imp 24239 89
imp 24240 1853
imp 6856 24241
= 1234 18
imp 24243 89
all 24244
imp 24245 89
imp 24246 6087
imp 7531 24247
all 24248
spec 1122 17 3291
spec 24249 1 24250
spec 24242 5 24251
mp 1118 24252 3291
subst 1853 8 13 11125 3291
mp 24236 24253 24254
intro 24255
intro 24256
gen 24257
gen 24258
gen 24259
mp 1128 24232 24260
intro 24261
+ 2413 1
= 24263 142
imp 24264 89
all 24265
imp 24266 89
spec 102 142 3291
subst 12500 0 17 10864 24268
intro 24269
= 128 0
imp 24271 89
all 24272
imp 24273 89
spec 1109 17 3291
+ 0 142
= 22982 24276
imp 24277 89
all 24278
imp 24279 89
+ 0 5
= 10082 24281
imp 24282 89
all 24283
imp 24284 89
= 143 0
imp 24286 89
all 24287
imp 24288 89
imp 24285 24289
+ 586 1
= 24291 18
imp 24292 89
all 24293
imp 24294 89
imp 24295 17504
all 24296
spec 181 17 3291
spec 24297 0 24298
spec 24290 127 24299
= 24263 24276
imp 24301 89
all 24302
imp 24303 89
= 22982 2413
imp 24305 89
all 24306
imp 24307 89
= 22995 12634
imp 24309 89
all 24310
imp 24311 89
+ 12634 1
= 24313 5
imp 24314 89
all 24315
imp 24316 89
imp 24317 23007
imp 24312 24318
+ 0 127
spec 23022 1265 23023
spec 24319 24320 24321
= 1233 1265
= 8657 1
imp 24324 23007
spec 125 1233 3291
spec 24325 1265 24326
= 1 2413
spec 10324 17 10325
refl 1265
law 24330
subst 24328 1265 1233 24329 24331
mp 24323 24327 24332
mp 24308 24322 24333
= 143 24276
imp 24335 89
all 24336
imp 24337 89
= 24313 479
imp 24339 89
all 24340
imp 24341 89
imp 23029 24317
imp 24342 24343
+ 13390 1
= 24345 17
imp 24346 89
all 24347
imp 24348 89
= 24345 5
imp 24350 89
all 24351
imp 24352 89
imp 123 24353
imp 24349 24354
all 24355
spec 140 1265 3291
spec 24356 127 24357
spec 24344 24320 24358
mp 24267 24359 3291
= 127 24320
imp 5814 23029
spec 125 127 3291
spec 24362 24320 24363
= 1 24276
spec 3 127 3291
refl 24320
law 24367
subst 24365 24320 127 24366 24368
mp 24361 24364 24369
mp 24338 24360 24370
mp 24304 24334 24371
mp 24280 24300 24372
mp 24274 24275 24373
mp 1007 24270 24374
intro 24375
= 21739 142
imp 24377 89
all 24378
imp 24379 89
= 24263 1231
imp 24381 89
all 24382
imp 24383 89
= 24313 14297
imp 24385 89
all 24386
imp 24387 89
= 19332 5
imp 24389 89
all 24390
imp 24391 89
imp 24392 24317
imp 24388 24393
spec 24356 1147 24357
spec 24394 127 24395
= 1265 1147
= 2413 1
imp 24398 24317
spec 125 1265 3291
spec 24399 1147 24400
subst 5819 1147 1265 3291 5821
mp 24397 24401 24402
mp 24384 24396 24403
= 19229 142
imp 24405 89
all 24406
imp 24407 89
= 21739 10571
imp 24409 89
all 24410
imp 24411 89
= 19332 21753
imp 24413 89
all 24414
imp 24415 89
+ 21753 1
= 24417 5
imp 24418 89
all 24419
imp 24420 89
imp 24421 24392
imp 24416 24422
+ 15864 1
= 24424 17
imp 24425 89
all 24426
imp 24427 89
= 24424 5
imp 24429 89
all 24430
imp 24431 89
imp 123 24432
imp 24428 24433
all 24434
spec 140 1147 3291
spec 24435 1145 24436
spec 24423 127 24437
= 10022 281
imp 24439 89
all 24440
imp 24441 89
= 19332 1389
imp 24443 89
all 24444
imp 24445 89
imp 123 24446
imp 24442 24447
= 16843 629
imp 24449 89
all 24450
imp 24451 89
+ 16021 1
= 24453 6817
imp 24454 89
all 24455
imp 24456 89
imp 123 24457
imp 24452 24458
all 24459
= 16852 127
imp 24461 89
all 24462
imp 24463 89
+ 22420 1
= 24465 163
imp 24466 89
all 24467
imp 24468 89
imp 123 24469
imp 24464 24470
all 24471
all 24472
spec 172 142 3291
spec 24473 142 24474
spec 24460 1 24475
spec 24448 5 24476
spec 107 142 3291
mp 19320 24477 24478
mp 219 24479 18203
mp 24412 24438 24480
= 1145 127
= 10571 1
imp 24483 24421
spec 125 1145 3291
spec 24484 127 24485
mp 24482 24486 3291
mp 24408 24481 24487
mp 24380 24404 24488
mp 24267 24376 24489
mp 4867 3291 24490
intro 24491
= 1391 142
imp 24493 89
all 24494
imp 24495 89
spec 24494 1 3291
= 15384 2413
+ 1 1389
= 24499 10323
= 1389 142
imp 24500 24501
+ 1 16021
= 24503 13
= 16021 5
imp 24504 24505
all 24506
spec 46 1234 3291
spec 24507 127 24508
spec 24502 142 24509
= 1390 1
+ 21753 1389
= 24512 1
* 281 150
= 24514 1
= 24514 1391
refl 10584
law 24517
subst 24516 25 5 3291 24518
subst 24515 1231 2413 3291 24519
= 1 24514
* 281 128
+ 21753 1391
= 24522 24523
* 629 8
+ 6817 6409
= 24525 24526
all 24527
spec 74 479 3291
spec 24528 17 24529
spec 24524 1 24530
subst 24521 10584 10585 24531 24518
subst 24513 10584 2413 24520 24532
= 1390 24499
= 1 21753
refl 10571
law 24536
subst 24535 10571 142 3291 24537
refl 15384
law 24539
subst 24534 142 10571 24538 24540
subst 24511 10585 2413 24533 24541
mp 24498 24510 24542
mp 4864 24497 24543
intro 24544
mp 24496 3291 24545
intro 24546
gen 24547
mp 122 3291 24548
intro 24549
dne 24550
mp 4867 3291 24551
intro 24552
mp 215 24492 24553
intro 24554
dne 24555
mp 4867 3291 24556
intro 24557
gen 24558
mp 10559 3291 24559
intro 24560
dne 24561
mp 6856 3291 24562
intro 24563
gen 24564
mp 371 3291 24565
intro 24566
dne 24567
intro 24568
intro 24569
gen 24570
gen 24571
gen 24572
mp 1123 24262 24573
intro 24574
spec 228 0 3851
mp 1108 24576 3291
mp 112 24577 3901
intro 24578
gen 24579
mp 1110 24575 24580
intro 24581
spec 228 51 3851
spec 381 51 15167
mp 1098 3291 3291
intro 24585
intro 24586
mp 1100 3291 24587
intro 24588
dne 24589
spec 350 51 3291
mp 1085 24590 24591
mp 1089 3291 3291
intro 24593
intro 24594
mp 1096 24592 24595
intro 24596
dne 24597
mp 1089 24584 24598
mp 18776 24583 24599
mp 359 24600 17389
intro 24601
intro 24602
gen 24603
gen 24604
mp 1105 24582 24605
intro 24606
= 993 142
imp 24608 89
imp 534 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 359 24617
spec 1005 5 3291
spec 24618 1 24619
mp 359 24620 17389
imp 1054 89
all 24622
imp 24623 89
imp 23616 89
all 24625
imp 24626 89
spec 24625 1 3291
imp 1018 23616
imp 1187 23642
all 24630
imp 23734 23668
all 24632
all 24633
spec 1058 127 3291
spec 24634 17 24635
spec 24631 5 24636
spec 24629 1 24637
mp 997 24638 3291
mp 1054 24628 24639
intro 24640
mp 24627 3291 24641
intro 24642
gen 24643
mp 999 3291 24644
intro 24645
dne 24646
mp 24624 3291 24647
intro 24648
gen 24649
mp 1002 24621 24650
intro 24651
dne 24652
mp 1076 3291 24653
intro 24654
= 5 5
imp 206 24656
+ 59 17
= 24658 17
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
imp 201 24663
imp 24664 89
imp 359 24665
imp 24666 89
imp 24657 24667
imp 24668 89
spec 1074 5 3291
intro 3821
mp 24657 3291 24671
spec 6055 1 6056
mp 359 24673 3291
mp 3895 24674 3934
intro 24675
dne 24676
intro 24677
mp 24666 24672 24678
intro 24679
mp 24669 24670 24680
intro 24681
mp 1076 3291 24682
intro 24683
mp 207 24655 24684
intro 24685
dne 24686
gen 24687
gen 24688
mp 1078 24607 24689
intro 24690
= 246 183
imp 24692 89
all 24693
imp 24694 89
imp 201 359
imp 24695 24696
spec 4936 208 4937
spec 24697 17 24698
spec 21319 1 21320
mp 112 24700 3901
mp 350 24699 24701
mp 996 3291 15198
intro 24703
dne 24704
mp 534 24702 24705
mp 604 10851 24706
mp 10850 24707 10864
intro 24708
dne 24709
intro 24710
mp 1042 3291 24711
mp 534 3291 24705
spec 1045 5 3291
mp 996 3291 23749
intro 24715
dne 24716
mp 994 24714 24717
intro 24718
mp 1047 24713 24719
intro 24720
intro 24721
mp 1051 24712 24722
intro 24723
intro 24724
gen 24725
gen 24726
gen 24727
gen 24728
mp 1059 24691 24729
intro 24730
imp 23555 89
imp 1187 89
all 24733
imp 24734 89
imp 474 24735
imp 24736 89
imp 21407 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
spec 24740 5 3291
imp 1018 23724
imp 1187 23630
all 24745
imp 23734 23656
all 24747
all 24748
spec 1029 127 3291
spec 24749 17 24750
spec 24746 5 24751
spec 24744 1 24752
mp 997 24753 3291
mp 1025 24743 24754
intro 24755
mp 24742 3291 24756
intro 24757
gen 24758
mp 999 3291 24759
intro 24760
dne 24761
mp 24732 3291 24762
intro 24763
gen 24764
mp 1002 24621 24765
intro 24766
dne 24767
mp 1038 3291 24768
intro 24769
imp 206 18227
+ 10794 1
= 24772 17
imp 24773 89
imp 494 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 359 24779
imp 24780 89
imp 24771 24781
imp 24782 89
spec 1036 0 3291
mp 24771 3291 18240
mp 24780 24785 24678
intro 24786
mp 24783 24784 24787
intro 24788
mp 1038 3291 24789
intro 24790
mp 207 24770 24791
intro 24792
dne 24793
gen 24794
gen 24795
mp 1040 24731 24796
intro 24797
mp 1009 3291 24711
spec 1019 1 3291
mp 997 24800 3291
intro 24801
intro 24802
mp 1022 24799 24803
intro 24804
intro 24805
gen 24806
gen 24807
gen 24808
gen 24809
mp 1030 24798 24810
intro 24811
spec 452 1 3291
mp 359 24813 3291
imp 23549 89
all 24815
imp 24816 89
imp 23561 89
all 24818
imp 24819 89
subst 1060 5 208 3291 3821
+ 23954 5
= 24822 142
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
imp 5851 24827
imp 24828 89
imp 24829 89
all 24830
spec 430 1 3291
spec 429 17 24832
+ 3906 1
= 24834 479
imp 24835 89
imp 15166 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
= 7 673
imp 24845 89
all 24846
imp 24847 89
+ 678 1
= 24849 281
imp 24850 89
imp 24848 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
spec 24857 1 3291
imp 696 24824
imp 24861 89
spec 24839 5 3291
mp 696 3291 3291
mp 24823 24864 3291
intro 24865
mp 24862 24863 24866
intro 24867
mp 24841 24860 24868
intro 24869
mp 24859 3291 24870
intro 24871
gen 24872
mp 24825 3291 24873
intro 24874
dne 24875
intro 24876
mp 24826 3291 3291
intro 24878
intro 24879
mp 24828 3291 24880
intro 24881
dne 24882
mp 24826 24877 24883
intro 24884
mp 5851 3291 3291
intro 24886
intro 24887
mp 24828 3291 24888
intro 24889
dne 24890
mp 5851 24885 24891
intro 24892
mp 24829 24893 3291
mp 24844 3291 24894
intro 24895
gen 24896
mp 24831 24833 24897
intro 24898
dne 24899
subst 24820 208 5 24821 24900
mp 24817 3291 24901
intro 24902
gen 24903
mp 211 24814 24904
intro 24905
dne 24906
intro 24907
gen 24908
gen 24909
mp 1006 24812 24910
intro 24911
spec 3314 1 3291
subst 1060 5 976 3291 3821
subst 18544 976 5 24914 18547
mp 983 24913 24915
intro 24916
mp 3316 3291 24917
intro 24918
gen 24919
mp 979 3291 24920
intro 24921
dne 24922
intro 24923
mp 987 3291 24924
spec 1835 1 3291
subst 18316 982 5 3291 18319
subst 1189 982 976 18547 24927
mp 977 24926 24928
intro 24929
mp 1837 3291 24930
intro 24931
gen 24932
mp 985 3291 24933
intro 24934
dne 24935
intro 24936
mp 988 24925 24937
intro 24938
gen 24939
mp 992 24912 24940
intro 24941
imp 934 89
all 24943
imp 24944 89
imp 973 24945
all 24946
imp 1958 89
all 24948
imp 24949 89
ind 973
spec 24948 0 3291
spec 345 1 3291
mp 345 24952 24953
intro 24954
mp 24950 24951 24955
imp 2093 89
all 24957
imp 24958 89
spec 24957 1 3291
imp 2013 2093
imp 2008 24961
imp 903 2580
all 24963
all 24964
imp 24965 923
imp 24966 89
imp 24967 89
imp 261 24968
imp 24969 89
imp 24970 89
all 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
imp 313 24976
imp 8036 24977
all 24978
spec 938 17 3291
spec 24979 5 24980
spec 24962 1 24981
mp 895 24982 3291
mp 898 24983 3291
mp 934 24960 24984
intro 24985
mp 24959 3291 24986
intro 24987
spec 24957 208 3291
= 941 2068
imp 24990 89
all 24991
imp 24992 89
+ 2073 413
= 17 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24993 24999
imp 25000 89
imp 25001 89
imp 2065 25002
imp 25003 89
imp 25004 89
imp 261 25005
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 2011 25013
imp 2008 25014
imp 24965 954
imp 25016 89
imp 25017 89
imp 261 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 293 25026
imp 8036 25027
all 25028
spec 969 17 3291
spec 25029 5 25030
spec 25015 1 25031
mp 895 25032 3291
mp 897 25033 3291
mp 965 24989 25034
intro 25035
mp 24959 3291 25036
intro 25037
mp 898 24988 25038
intro 25039
dne 25040
mp 24959 3291 25041
intro 25042
gen 25043
mp 972 3291 25044
intro 25045
dne 25046
intro 25047
gen 25048
mp 24947 24956 25049
gen 25050
mp 975 24942 25051
intro 25052
+ 2066 1
= 25054 2636
imp 25055 89
all 25056
imp 25057 89
+ 2641 673
= 17 25059
imp 25060 89
all 25061
imp 25062 89
imp 25063 89
imp 25058 25064
imp 25065 89
imp 25066 89
imp 2664 25067
imp 25068 89
imp 25069 89
imp 261 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
= 7 496
imp 25079 89
all 25080
imp 25081 89
* 1 496
+ 25083 5
= 281 25084
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 25082 25089
imp 25090 89
imp 25091 280
imp 2630 25092
all 25093
all 25094
imp 25095 89
imp 25066 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
all 25102
imp 638 280
imp 8144 25104
all 25105
all 25106
imp 25107 89
imp 8163 25108
imp 25109 89
imp 25110 89
all 25111
imp 25112 89
imp 25113 89
all 25114
imp 25115 89
= 833 802
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
imp 799 25121
imp 25122 89
imp 25123 280
imp 793 25124
all 25125
all 25126
imp 25127 89
imp 789 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
all 25136
all 25137
spec 825 5 3291
spec 25138 1 25139
spec 823 413 25140
spec 25116 183 25141
+ 2634 1
= 25143 8150
imp 25144 89
all 25145
imp 25146 89
+ 8155 899
= 17 25148
imp 25149 89
all 25150
imp 25151 89
imp 25152 89
imp 25147 25153
imp 25154 89
imp 25155 89
imp 8147 25156
imp 25157 89
imp 25158 89
imp 261 25159
imp 25160 89
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
+ 8148 1
= 25168 12695
imp 25169 89
all 25170
imp 25171 89
+ 12700 2058
= 17 25173
imp 25174 89
all 25175
imp 25176 89
imp 25177 89
imp 25172 25178
imp 25179 89
imp 25180 89
imp 12692 25181
imp 25182 89
imp 25183 89
imp 261 25184
imp 25185 89
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
imp 12993 25066
= 3324 2636
imp 25194 89
all 25195
imp 25196 89
+ 2641 479
= 17 25198
imp 25199 89
all 25200
imp 25201 89
imp 25202 89
imp 25197 25203
imp 25204 89
imp 12994 25205
imp 25206 89
imp 25193 25207
imp 25208 89
= 127 254
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
imp 252 25214
imp 25215 89
= 479 304
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 302 25221
imp 25222 89
imp 3387 25223
= 479 318
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 317 25229
imp 25230 89
imp 3389 25231
imp 25232 89
imp 25224 25233
imp 25234 89
imp 16619 25235
imp 8144 25236
all 25237
all 25238
= 127 25148
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 25147 25244
imp 25245 89
imp 25246 89
imp 25239 25247
imp 25248 89
imp 25249 89
imp 25216 25250
imp 25251 89
imp 25252 89
all 25253
imp 25254 89
spec 25190 5 3291
spec 25253 1 3291
= 246 17195
imp 25258 89
all 25259
imp 25260 89
+ 17200 0
= 142 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25261 25267
imp 25268 89
= 246 899
imp 25270 89
all 25271
imp 25272 89
= 246 2058
imp 25274 89
all 25275
imp 25276 89
* 51 142
s 25278
= 7 25279
imp 25280 89
all 25281
imp 25282 89
* 1 25279
+ 25284 5
= 479 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
imp 25283 25290
imp 25291 89
imp 25292 17192
imp 25277 25293
spec 25094 0 3291
spec 25294 0 25295
spec 350 479 3291
mp 25273 25296 25297
mp 25269 25298 3291
mp 261 3291 25299
= 5 629
imp 25301 89
* 296 479
s 25303
= 295 25304
imp 25305 89
all 25306
imp 25307 89
* 1 25304
+ 25309 6
= 281 25310
imp 25311 89
all 25312
imp 25313 89
imp 25314 89
imp 25308 25315
imp 25316 89
= 12447 2626
imp 25318 89
all 25319
imp 25320 89
= 941 3570
imp 25322 89
all 25323
imp 25324 89
* 940 281
s 25326
= 7 25327
imp 25328 89
all 25329
imp 25330 89
* 1 25327
+ 25332 5
= 629 25333
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 25331 25338
imp 25339 89
* 940 142
s 25341
= 7 25342
imp 25343 89
all 25344
imp 25345 89
* 1 25342
+ 25347 5
= 479 25348
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
imp 25346 25353
imp 25354 89
imp 25340 25355
imp 25325 25356
imp 809 25091
imp 12689 25358
all 25359
spec 25360 6 3291
spec 25357 208 25361
= 941 6
imp 25363 89
all 25364
imp 25365 89
imp 5879 25366
spec 190 6 3291
spec 25367 629 25368
mp 2522 25369 3291
mp 25321 25362 25370
imp 2573 25317
= 7 25304
imp 25373 89
all 25374
imp 25375 89
+ 25309 5
= 281 25377
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
imp 25376 25382
imp 25383 89
imp 2575 25384
imp 25385 89
imp 25372 25386
* 413 281
s 25388
= 7 25389
imp 25390 89
all 25391
imp 25392 89
* 1 25389
+ 25394 5
= 629 25395
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
imp 25393 25400
imp 25401 89
imp 3385 2009
all 25403
= 295 25327
imp 25405 89
all 25406
imp 25407 89
+ 25332 6
= 629 25409
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
imp 25408 25414
imp 25415 89
imp 25404 25416
imp 25404 89
imp 25418 25340
imp 25419 89
imp 25417 25420
imp 25421 89
imp 25402 25422
imp 21796 25423
* 296 629
s 25425
= 295 25426
imp 25427 89
all 25428
imp 25429 89
* 1 25426
+ 25431 6
= 800 25432
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
imp 25430 25437
imp 25438 89
imp 3559 25439
= 7 25426
imp 25441 89
all 25442
imp 25443 89
+ 25431 5
= 800 25445
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
imp 25444 25450
imp 25451 89
imp 3561 25452
imp 25453 89
imp 25440 25454
imp 25455 89
imp 809 25456
imp 3381 25457
all 25458
spec 25459 5 3291
spec 25424 1 25460
mp 2522 25461 3291
all 25360
imp 12827 843
all 25464
all 25465
= 775 3570
imp 25467 89
all 25468
imp 25469 89
imp 734 25402
imp 25470 25471
imp 25466 25472
s 3553
= 184 25474
imp 25475 89
all 25476
imp 25477 89
* 183 833
s 25479
= 7 25480
imp 25481 89
all 25482
imp 25483 89
* 1 25480
+ 25485 5
= 2363 25486
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
imp 25484 25491
imp 25492 89
imp 25493 809
imp 25478 25494
all 25495
all 25496
imp 25091 809
imp 12689 25498
imp 25497 25499
all 25500
* 183 2363
s 25502
= 7 25503
imp 25504 89
all 25505
imp 25506 89
* 1 25503
+ 25508 5
= 2523 25509
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 25507 25514
imp 25515 89
imp 25516 842
imp 622 25517
all 25518
all 25519
imp 638 842
imp 850 25521
imp 25520 25522
all 25523
all 25524
* 183 2523
s 25526
= 7 25527
imp 25528 89
all 25529
imp 25530 89
* 1 25527
+ 25532 5
= 3553 25533
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
imp 25531 25538
imp 25539 89
= 2363 631
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 628 25545
imp 25546 89
imp 25540 25547
imp 622 25548
all 25549
all 25550
= 800 753
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
imp 751 25556
imp 25557 89
imp 25558 25493
imp 850 25559
imp 25551 25560
all 25561
all 25562
all 25563
* 183 3553
s 25565
= 7 25566
imp 25567 89
all 25568
imp 25569 89
* 1 25566
+ 25571 5
= 3625 25572
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
imp 25570 25577
imp 25578 89
imp 25579 638
imp 622 25580
all 25581
all 25582
imp 857 25516
imp 850 25584
imp 25583 25585
all 25586
all 25587
all 25588
all 25589
= 6249 835
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 832 25595
imp 25596 89
imp 25597 638
imp 622 25598
all 25599
all 25600
= 3553 631
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
imp 628 25606
imp 25607 89
imp 857 25608
imp 850 25609
imp 25601 25610
all 25611
all 25612
all 25613
all 25614
all 25615
spec 866 479 3291
spec 25616 142 25617
spec 25590 127 25618
spec 25564 17 25619
spec 25525 2058 25620
spec 25501 5 25621
spec 25473 1 25622
mp 25463 25623 3291
mp 2630 25624 3291
mp 280 25625 3291
mp 25091 25462 25626
mp 25372 3291 3291
intro 25628
intro 25629
mp 25387 25627 25630
intro 25631
dne 25632
mp 2573 25633 3291
mp 25317 25371 25634
intro 25635
mp 2574 3291 25636
spec 25357 1 25361
mp 25321 25638 25370
mp 25385 3291 3291
intro 25640
intro 25641
mp 25387 25627 25642
intro 25643
dne 25644
mp 2575 25645 3291
mp 25384 25639 25646
intro 25647
mp 2576 25637 25648
intro 25649
intro 25650
= 25 800
imp 25652 89
all 25653
imp 25654 89
imp 1190 5879
imp 136 25656
spec 225 5 3291
spec 25657 629 25658
spec 7772 629 7773
mp 2630 25660 3291
mp 25655 25659 25661
mp 25302 25662 3291
mp 2522 25651 25663
mp 2579 3291 25664
intro 25665
imp 3385 2106
all 25667
* 294 142
s 25669
= 12447 25670
imp 25671 89
all 25672
imp 25673 89
* 1 25670
+ 25675 183
= 479 25676
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 25674 25681
imp 25682 89
imp 25668 25683
imp 25668 89
= 184 25670
imp 25686 89
all 25687
imp 25688 89
+ 25675 17
= 479 25690
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
imp 25689 25695
imp 25696 89
imp 25685 25697
imp 25698 89
imp 25684 25699
imp 25700 89
subst 1060 5 629 3291 3821
imp 2571 290
imp 3385 25703
all 25704
* 12831 142
s 25706
= 295 25707
imp 25708 89
all 25709
imp 25710 89
* 1 25707
+ 25712 6
= 479 25713
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
imp 25711 25718
imp 25719 89
imp 25705 25720
imp 25705 89
= 7 25707
imp 25723 89
all 25724
imp 25725 89
+ 25712 5
= 479 25727
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
imp 25726 25732
imp 25733 89
imp 25722 25734
imp 25735 89
imp 25721 25736
imp 25737 89
* 2626 127
s 25739
= 7 25740
imp 25741 89
all 25742
imp 25743 89
* 1 25740
+ 25745 5
= 142 25746
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
imp 25744 25751
imp 25752 89
= 6899 25740
imp 25754 89
all 25755
imp 25756 89
+ 25745 629
= 142 25758
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
imp 25757 25763
imp 25764 89
+ 2626 1
* 3570 142
s 25767
= 25766 25768
imp 25769 89
all 25770
imp 25771 89
* 1 25768
+ 25773 800
= 479 25774
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
imp 25772 25779
imp 25780 89
= 7 25768
imp 25782 89
all 25783
imp 25784 89
+ 25773 5
= 479 25786
imp 25787 89
all 25788
imp 25789 89
imp 25790 89
imp 25785 25791
imp 25792 89
imp 25793 24054
imp 25781 25794
* 12685 479
s 25796
= 184 25797
imp 25798 89
all 25799
imp 25800 89
* 1 25797
+ 25802 17
= 281 25803
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
imp 25801 25808
imp 25809 89
= 7 25797
imp 25811 89
all 25812
imp 25813 89
+ 25802 5
= 281 25815
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
imp 25814 25820
imp 25821 89
imp 25822 119
imp 25810 25823
all 25824
= 184 25389
imp 25826 89
all 25827
imp 25828 89
+ 25394 17
= 629 25830
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
imp 25829 25835
imp 25836 89
imp 25402 119
imp 25837 25838
all 25839
all 25840
= 800 573
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 571 25846
imp 25847 89
= 800 727
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
imp 726 25853
imp 25854 89
imp 25855 119
imp 25848 25856
all 25857
all 25858
all 25859
spec 740 127 3291
spec 25860 17 25861
spec 25841 629 25862
spec 25825 281 25863
spec 25795 1 25864
* 2626 479
s 25866
= 6899 25867
imp 25868 89
all 25869
imp 25870 89
* 1 25867
+ 25872 629
= 281 25873
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
imp 25871 25878
imp 25879 89
= 25766 2626
imp 25881 89
all 25882
imp 25883 89
+ 3570 1
= 25885 3570
imp 25886 89
all 25887
imp 25888 89
* 3570 281
s 25890
= 7 25891
imp 25892 89
all 25893
imp 25894 89
* 1 25891
+ 25896 5
= 629 25897
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 25895 25902
imp 25903 89
imp 25904 25793
imp 25889 25905
spec 25360 629 3291
spec 25906 281 25907
spec 107 2058 3291
mp 25884 25908 25909
mp 25880 25910 3291
mp 25765 25865 25911
= 184 536
imp 25913 89
all 25914
imp 25915 89
* 1 536
+ 25917 17
= 479 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
imp 25916 25923
imp 25924 89
subst 25925 5 629 3291 3291
mp 25753 25912 25926
subst 25738 281 1 25927 3291
subst 25701 629 5 25702 25928
mp 2579 3291 25929
intro 25930
mp 25302 25666 25931
intro 25932
dne 25933
intro 25934
intro 25935
gen 25936
gen 25937
mp 2664 3291 25938
mp 25066 25939 3291
intro 25940
mp 25069 25300 25941
intro 25942
mp 25072 25257 25943
intro 25944
mp 25255 25256 25945
intro 25946
intro 25947
mp 25193 3291 3805
mp 12993 3291 3291
intro 25950
dne 25951
intro 25952
mp 25206 25949 25953
intro 25954
mp 25209 25948 25955
intro 25956
mp 25095 3291 3291
intro 25958
intro 25959
mp 25097 3291 25960
intro 25961
dne 25962
mp 25095 25957 25963
intro 25964
mp 25066 3291 3291
intro 25966
intro 25967
mp 25097 3291 25968
intro 25969
dne 25970
mp 25066 25965 25971
intro 25972
mp 25098 25973 3291
mp 25192 3291 25974
intro 25975
gen 25976
mp 25100 3291 25977
intro 25978
dne 25979
mp 25167 3291 25980
intro 25981
gen 25982
mp 25103 25142 25983
intro 25984
dne 25985
intro 25986
mp 789 3291 3291
intro 25988
intro 25989
mp 885 3291 25990
intro 25991
dne 25992
mp 789 25987 25993
intro 25994
mp 883 3291 3291
intro 25996
intro 25997
mp 885 3291 25998
intro 25999
dne 26000
mp 883 25995 26001
intro 26002
mp 886 3291 3291
intro 26004
intro 26005
mp 888 3291 26006
intro 26007
dne 26008
mp 886 26003 26009
intro 26010
mp 888 3291 17144
intro 26012
dne 26013
mp 261 26011 26014
intro 26015
mp 889 26016 3291
mp 25078 3291 26017
intro 26018
gen 26019
mp 891 3291 26020
intro 26021
dne 26022
mp 16224 3291 26023
intro 26024
gen 26025
mp 894 3291 26026
intro 26027
dne 26028
intro 26029
intro 26030
gen 26031
gen 26032
gen 26033
mp 970 25053 26034
intro 26035
imp 25205 89
imp 2664 26037
imp 26038 89
imp 26039 89
imp 261 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 26045 89
all 26046
imp 26047 89
imp 25205 25096
imp 26049 89
imp 26050 89
all 26051
imp 26052 89
imp 26053 89
all 26054
spec 25116 17 25141
= 3497 8150
imp 26057 89
all 26058
imp 26059 89
+ 8155 281
= 17 26061
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
imp 26060 26066
imp 26067 89
imp 26068 89
imp 8147 26069
imp 26070 89
imp 26071 89
imp 261 26072
imp 26073 89
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
all 26078
imp 26079 89
= 6899 12695
imp 26081 89
all 26082
imp 26083 89
+ 12700 629
= 17 26085
imp 26086 89
all 26087
imp 26088 89
imp 26089 89
imp 26084 26090
imp 26091 89
imp 26092 89
imp 12692 26093
imp 26094 89
imp 26095 89
imp 261 26096
imp 26097 89
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
all 26102
imp 26103 89
= 127 26061
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 26060 26109
imp 26110 89
imp 26111 89
imp 25239 26112
imp 26113 89
imp 26114 89
imp 25216 26115
imp 26116 89
imp 26117 89
all 26118
imp 26119 89
spec 26102 5 3291
spec 26118 1 3291
mp 25205 25939 3291
intro 26123
mp 26039 25300 26124
intro 26125
mp 26042 26122 26126
intro 26127
mp 26120 26121 26128
intro 26129
intro 26130
mp 25193 3291 25953
mp 25206 26132 3805
intro 26133
mp 25209 26131 26134
intro 26135
mp 26049 3291 25960
intro 26137
dne 26138
mp 25095 26136 26139
intro 26140
mp 25205 3291 3291
intro 26142
intro 26143
mp 26049 3291 26144
intro 26145
dne 26146
mp 25205 26141 26147
intro 26148
mp 26050 26149 3291
mp 26104 3291 26150
intro 26151
gen 26152
mp 26052 3291 26153
intro 26154
dne 26155
mp 26080 3291 26156
intro 26157
gen 26158
mp 26055 26056 26159
intro 26160
dne 26161
intro 26162
mp 789 26163 25993
intro 26164
mp 883 26165 26001
intro 26166
mp 886 26167 26009
intro 26168
mp 261 26169 26014
intro 26170
mp 889 26171 3291
mp 26048 3291 26172
intro 26173
gen 26174
mp 891 3291 26175
intro 26176
dne 26177
mp 8104 3291 26178
intro 26179
gen 26180
mp 894 3291 26181
intro 26182
dne 26183
intro 26184
intro 26185
gen 26186
gen 26187
gen 26188
mp 939 26036 26189
intro 26190
* 413 629
s 26192
= 7 26193
imp 26194 89
all 26195
imp 26196 89
* 1 26193
+ 26198 5
= 800 26199
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
imp 26197 26204
imp 26205 89
imp 26206 89
all 26207
imp 842 89
all 26209
imp 26210 89
= 2363 273
imp 26212 89
all 26213
imp 26214 89
imp 26215 89
imp 271 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
all 26221
spec 450 281 3291
spec 26222 479 26223
spec 26211 5 26224
= 184 26193
imp 26226 89
all 26227
imp 26228 89
+ 26198 17
= 800 26230
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
imp 26229 26235
imp 26236 89
* 671 800
s 26238
= 7 26239
imp 26240 89
all 26241
imp 26242 89
* 1 26239
+ 26244 5
= 833 26245
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
imp 26243 26250
imp 26251 89
* 671 281
s 26253
= 184 26254
imp 26255 89
all 26256
imp 26257 89
* 1 26254
+ 26259 17
= 629 26260
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
imp 26258 26265
imp 26266 89
= 7 26254
imp 26268 89
all 26269
imp 26270 89
+ 26259 5
= 629 26272
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 26271 26277
imp 26278 89
imp 26279 119
imp 26267 26280
s 9072
= 184 26282
imp 26283 89
all 26284
imp 26285 89
* 1 26282
+ 26287 17
= 800 26288
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 26286 26293
imp 26294 89
= 7 26282
imp 26296 89
all 26297
imp 26298 89
+ 26287 5
= 800 26300
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
imp 26299 26305
imp 26306 89
imp 26307 119
imp 26295 26308
all 26309
* 413 800
s 26311
= 184 26312
imp 26313 89
all 26314
imp 26315 89
* 1 26312
+ 26317 17
= 833 26318
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
imp 26316 26323
imp 26324 89
= 7 26312
imp 26326 89
all 26327
imp 26328 89
+ 26317 5
= 833 26330
imp 26331 89
all 26332
imp 26333 89
imp 26334 89
imp 26329 26335
imp 26336 89
imp 26337 119
imp 26325 26338
all 26339
all 26340
= 2363 573
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
imp 571 26346
imp 26347 89
= 2363 727
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
imp 726 26353
imp 26354 89
imp 26355 119
imp 26348 26356
all 26357
all 26358
all 26359
spec 740 479 3291
spec 26360 142 26361
spec 26341 17 26362
spec 26310 1 26363
spec 26281 5 26364
imp 26252 26279
imp 21724 26366
imp 793 25494
all 26368
spec 26369 17 3291
spec 26367 1 26370
mp 19472 26371 3291
mp 26206 26372 3291
mp 16771 26365 26373
mp 16989 26374 3291
subst 26252 1 5 26375 3291
mp 26237 3291 26376
intro 26377
gen 26378
mp 26208 26225 26379
intro 26380
dne 26381
intro 26382
intro 26383
intro 26384
gen 26385
gen 26386
gen 26387
gen 26388
gen 26389
gen 26390
gen 26391
mp 867 26191 26392
intro 26393
imp 478 398
imp 359 26395
all 26396
= 23036 5
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
imp 26397 26402
imp 26403 89
imp 26404 89
imp 359 26405
imp 26406 89
imp 26407 89
all 26408
+ 9385 1
= 26410 5
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 401 26415
imp 26416 89
imp 26417 89
imp 359 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
spec 411 128 3291
spec 26423 5 26424
imp 842 280
imp 1965 26426
all 26427
all 26428
imp 26429 89
imp 2039 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
all 26436
imp 26437 89
imp 809 760
imp 793 26439
all 26440
all 26441
imp 26442 89
all 26443
= 8 479
imp 26445 89
all 26446
imp 26447 89
imp 26448 398
imp 359 26449
all 26450
imp 842 760
imp 1965 26452
all 26453
all 26454
imp 26455 89
all 26456
imp 26457 89
imp 12468 26458
imp 26451 26459
imp 359 26460
= 16843 5
imp 26462 89
all 26463
imp 26464 89
imp 25493 760
imp 622 26466
all 26467
all 26468
imp 26469 89
all 26470
imp 26471 89
imp 26465 26472
imp 401 26473
imp 359 26474
all 26475
= 2523 631
imp 26477 89
all 26478
imp 26479 89
imp 26480 89
imp 628 26481
imp 26482 89
imp 26483 760
imp 622 26484
all 26485
all 26486
imp 26487 89
all 26488
imp 26489 89
imp 16856 26490
imp 401 26491
imp 359 26492
all 26493
all 26494
spec 773 142 3291
spec 26495 127 26496
spec 26476 17 26497
spec 26461 1 26498
mp 359 26499 3291
mp 26397 26500 3291
= 10010 17886
imp 26502 89
all 26503
imp 26504 89
= 10022 9385
imp 26506 89
all 26507
imp 26508 89
imp 26414 12468
imp 26509 26510
= 16843 17
imp 26512 89
all 26513
imp 26514 89
imp 123 26465
imp 26515 26516
all 26517
spec 140 142 3291
spec 26518 10081 26519
spec 26511 1 26520
= 10081 10081
spec 26503 5 3291
refl 10081
law 26524
mp 26522 26523 26525
intro 26526
mp 26505 26521 26527
mp 26401 26528 3291
mp 23029 26501 26529
imp 25493 280
imp 2522 26531
all 26532
all 26533
imp 26534 89
imp 4641 26535
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
s 19642
= 672 26544
imp 26545 89
all 26546
imp 26547 89
* 1 26544
+ 26549 142
= 5 26550
imp 26551 89
all 26552
imp 26553 89
imp 26554 89
imp 26548 26555
imp 26556 89
= 142 25084
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
imp 25082 26562
imp 26563 89
= 127 25084
imp 26565 89
all 26566
imp 26567 89
imp 26568 89
imp 25082 26569
imp 26570 89
imp 26564 26571
imp 1965 26572
all 26573
all 26574
imp 26575 89
imp 26557 26576
imp 26577 89
imp 26578 89
all 26579
imp 26448 289
imp 359 26581
all 26582
imp 23935 608
imp 359 26584
all 26585
* 899 142
s 26587
= 184 26588
imp 26589 89
all 26590
imp 26591 89
* 1 26588
+ 26593 17
= 5 26594
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
imp 26592 26599
imp 26600 89
= 479 631
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 628 26606
imp 26607 89
imp 26608 645
imp 2522 26609
all 26610
all 26611
imp 26612 89
imp 26601 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 394 26618
imp 26586 26619
imp 604 26620
imp 394 483
imp 359 26622
all 26623
= 5 16982
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
imp 16981 26629
imp 26630 89
= 281 802
imp 26632 89
all 26633
imp 26634 89
imp 26635 89
imp 799 26636
imp 26637 89
= 127 802
imp 26639 89
all 26640
imp 26641 89
imp 26642 89
imp 799 26643
imp 26644 89
imp 26638 26645
imp 622 26646
all 26647
all 26648
imp 26649 89
imp 26631 26650
imp 26651 89
imp 26652 89
all 26653
imp 26654 89
imp 478 26655
imp 26624 26656
imp 474 26657
all 26658
spec 661 1 3291
spec 660 5 26660
spec 26659 127 26661
spec 26621 17 26662
mp 355 26663 3291
mp 26583 26664 3291
= 26410 17
imp 26666 89
all 26667
imp 26668 89
= 128 9385
imp 26670 89
all 26671
imp 26672 89
= 143 9388
imp 26674 89
all 26675
imp 26676 89
+ 9388 1
= 26678 5
imp 26679 89
all 26680
imp 26681 89
imp 26682 745
imp 26677 26683
spec 23505 17886 23506
spec 26684 5 26685
= 22942 17886
spec 26671 479 3291
spec 8523 479 8524
mp 26687 26688 26689
intro 26690
mp 26673 26686 26691
mp 26669 26692 3291
mp 132 26665 26693
imp 25516 280
imp 3320 26695
all 26696
all 26697
imp 26698 89
imp 6886 26699
imp 26700 89
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
all 26705
imp 26706 89
spec 26705 1 3291
imp 842 26571
imp 1965 26709
all 26710
all 26711
imp 26712 89
imp 26557 26713
imp 26714 89
spec 26538 17 3291
mp 26557 3291 3291
= 479 25395
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 25393 26722
imp 26723 89
= 142 25395
imp 26725 89
all 26726
imp 26727 89
imp 26728 89
imp 25393 26729
imp 26730 89
imp 26724 26731
imp 16851 26732
= 479 802
imp 26734 89
all 26735
imp 26736 89
imp 26737 89
imp 799 26738
imp 26739 89
imp 26638 26740
imp 3320 26741
all 26742
spec 26743 5 3291
spec 26733 1 26744
mp 1965 26745 3291
* 413 833
s 26747
= 7 26748
imp 26749 89
all 26750
imp 26751 89
* 1 26748
+ 26753 5
= 2363 26754
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
imp 26752 26759
imp 26760 89
imp 26761 26724
imp 16851 26762
imp 25516 26638
imp 3320 26764
all 26765
spec 26766 5 3291
spec 26763 1 26767
mp 1965 26768 3291
mp 842 26769 3291
mp 26564 26746 26770
intro 26771
intro 26772
gen 26773
gen 26774
mp 26712 26717 26775
intro 26776
mp 26715 26716 26777
intro 26778
mp 26540 26708 26779
intro 26780
intro 26781
mp 26575 3291 3291
intro 26783
intro 26784
mp 26577 3291 26785
intro 26786
dne 26787
mp 26575 26782 26788
intro 26789
intro 26717
intro 26791
mp 26577 3291 26792
intro 26793
dne 26794
mp 26557 26790 26795
intro 26796
mp 26578 26797 3291
mp 26707 3291 26798
intro 26799
gen 26800
mp 26580 26694 26801
intro 26802
dne 26803
mp 26543 3291 26804
intro 26805
gen 26806
mp 26444 26530 26807
intro 26808
dne 26809
intro 26810
mp 26401 3291 3291
intro 26812
intro 26813
mp 26403 3291 26814
intro 26815
dne 26816
mp 26401 26811 26817
intro 26818
mp 26397 3291 3291
intro 26820
intro 26821
mp 26403 3291 26822
intro 26823
dne 26824
mp 26397 26819 26825
intro 26826
mp 26404 3291 3291
intro 26828
intro 26829
mp 26406 3291 26830
intro 26831
dne 26832
mp 26404 26827 26833
intro 26834
mp 359 3291 3291
intro 26836
intro 26837
mp 26406 3291 26838
intro 26839
dne 26840
mp 359 26835 26841
intro 26842
mp 26407 26843 3291
mp 26438 3291 26844
intro 26845
gen 26846
mp 26409 26425 26847
intro 26848
dne 26849
gen 26850
gen 26851
gen 26852
gen 26853
mp 826 26394 26854
intro 26855
imp 809 26571
imp 2192 26857
all 26858
all 26859
imp 26860 89
all 26861
imp 26862 89
imp 394 26863
all 26864
spec 26864 5 3291
mp 15051 26866 15077
intro 26867
= 184 671
imp 26869 89
all 26870
imp 26871 89
imp 26872 26857
all 26873
all 26874
imp 26875 89
all 26876
imp 26877 89
imp 534 26878
imp 26864 26879
all 26880
= 2 17
imp 26882 89
all 26883
imp 26884 89
imp 265 761
all 26886
all 26887
imp 26888 89
all 26889
imp 26890 89
imp 26885 26891
ind 26864
= 0 273
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
imp 271 26898
imp 26899 89
imp 25091 26900
imp 265 26901
all 26902
all 26903
spec 26889 0 3291
= 775 0
imp 26906 89
all 26907
imp 26908 89
imp 112 5879
imp 26909 26910
spec 16869 0 16870
spec 26911 5 26912
mp 265 26913 3291
spec 112 5 3291
mp 26885 26914 26915
mp 19529 19530 26916
intro 26917
dne 26918
intro 26919
intro 26920
gen 26921
gen 26922
mp 26904 26905 26923
intro 26924
intro 26925
mp 26892 26893 26926
mp 394 3291 3291
= 184 673
imp 26929 89
all 26930
imp 26931 89
imp 842 645
imp 26932 26933
all 26934
all 26935
imp 26936 89
all 26937
imp 26938 89
imp 25402 89
all 26940
imp 809 89
all 26942
imp 26943 89
= 833 273
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
imp 271 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
all 26954
spec 450 479 3291
spec 26955 142 26956
spec 26944 5 26957
imp 25493 26645
imp 903 26959
all 26960
all 26961
imp 26962 89
all 26963
imp 26964 89
= 184 9196
imp 26966 89
all 26967
imp 26968 89
* 1 9196
+ 26970 17
= 5 26971
imp 26972 89
all 26973
imp 26974 89
imp 26975 89
imp 26969 26976
imp 26977 89
imp 26740 26645
imp 793 26979
all 26980
all 26981
imp 26982 89
imp 26978 26983
imp 26984 89
imp 26985 89
all 26986
imp 26448 285
imp 359 26988
all 26989
* 673 281
s 26991
= 184 26992
imp 26993 89
all 26994
imp 26995 89
* 1 26992
+ 26997 17
= 5 26998
imp 26999 89
all 27000
imp 27001 89
imp 27002 89
imp 26996 27003
imp 27004 89
= 281 835
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 832 27010
imp 27011 89
= 127 835
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 832 27017
imp 27018 89
imp 27012 27019
imp 1965 27020
all 27021
all 27022
imp 27023 89
imp 27005 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
imp 26448 27029
imp 26990 27030
imp 1363 27031
imp 394 1922
imp 359 27033
all 27034
= 5 26230
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 26229 27040
imp 27041 89
= 629 25486
imp 27043 89
all 27044
imp 27045 89
imp 27046 89
imp 25484 27047
imp 27048 89
= 127 25486
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 25484 27054
imp 27055 89
imp 27049 27056
imp 622 27057
all 27058
all 27059
imp 27060 89
imp 27042 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 23935 27066
imp 27035 27067
imp 6054 27068
all 27069
= 800 631
imp 27071 89
all 27072
imp 27073 89
imp 27074 89
imp 628 27075
imp 27076 89
imp 27077 645
imp 622 27078
all 27079
all 27080
imp 27081 89
imp 618 27082
imp 27083 89
imp 27084 89
all 27085
imp 27086 89
imp 394 27087
imp 611 27088
imp 604 27089
all 27090
all 27091
spec 661 5 3291
spec 27092 127 27093
spec 27070 17 27094
spec 27032 1 27095
mp 474 27096 3291
= 8 629
imp 27098 89
all 27099
imp 27100 89
imp 27101 285
imp 359 27102
spec 27103 1 3291
mp 359 27104 3291
= 143 281
imp 27106 89
all 27107
imp 27108 89
imp 23029 123
imp 15153 27110
spec 140 1 3291
spec 139 127 27112
spec 27111 479 27113
mp 478 27114 3291
mp 27109 27115 3291
mp 23935 27105 27116
intro 27117
intro 27118
gen 27119
mp 486 27097 27120
= 16843 142
imp 27122 89
all 27123
imp 27124 89
imp 16856 123
imp 25655 27126
spec 139 281 27112
spec 27127 127 27128
* 671 629
s 27130
= 7 27131
imp 27132 89
all 27133
imp 27134 89
* 1 27131
+ 27136 5
= 800 27137
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
imp 27135 27142
imp 27143 89
= 8 800
imp 27145 89
all 27146
imp 27147 89
imp 27144 27148
= 8 833
imp 27150 89
all 27151
imp 27152 89
imp 842 27153
all 27154
= 8 2363
imp 27156 89
all 27157
imp 27158 89
imp 26218 27159
all 27160
all 27161
spec 666 281 3291
spec 27162 479 27163
spec 27155 17 27164
spec 27149 1 27165
mp 25402 27166 3291
mp 27101 27129 27167
mp 27125 27168 3291
mp 478 27121 27169
imp 25516 27019
imp 2062 27171
all 27172
all 27173
imp 27174 89
all 27175
imp 27176 89
spec 27175 1 3291
imp 21465 89
= 775 629
imp 27180 89
all 27181
imp 27182 89
= 281 26330
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
imp 26329 27188
imp 27189 89
= 142 26330
imp 27191 89
all 27192
imp 27193 89
imp 27194 89
imp 26329 27195
imp 27196 89
imp 27190 27197
imp 27183 27198
= 479 25486
imp 27200 89
all 27201
imp 27202 89
imp 27203 89
imp 25484 27204
imp 27205 89
imp 27049 27206
imp 2522 27207
all 27208
spec 27209 5 3291
spec 27199 1 27210
mp 793 27211 3291
* 413 2363
s 27213
= 7 27214
imp 27215 89
all 27216
imp 27217 89
* 1 27214
+ 27219 5
= 2523 27220
imp 27221 89
all 27222
imp 27223 89
imp 27224 89
imp 27218 27225
imp 27226 89
imp 27227 27190
imp 27183 27228
imp 25540 27049
imp 2522 27230
all 27231
spec 27232 5 3291
spec 27229 1 27233
mp 793 27234 3291
mp 25493 27235 3291
mp 26740 27212 27236
intro 27237
spec 25657 479 25658
spec 7772 479 7773
mp 903 27240 3291
mp 15158 27239 27241
mp 27179 27242 3291
mp 793 27238 27243
mp 26645 3291 27244
intro 27245
* 6 800
s 27247
= 184 27248
imp 27249 89
all 27250
imp 27251 89
* 1 27248
+ 27253 17
= 142 27254
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 27252 27259
imp 27260 89
subst 1060 5 479 3291 3821
* 899 833
s 27263
= 7 27264
imp 27265 89
all 27266
imp 27267 89
* 1 27264
+ 27269 5
= 2363 27270
imp 27271 89
all 27272
imp 27273 89
imp 27274 89
imp 27268 27275
imp 27276 89
* 2058 800
s 27278
= 7 27279
imp 27280 89
all 27281
imp 27282 89
* 1 27279
+ 27284 5
= 142 27285
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
imp 27283 27290
imp 27291 89
= 672 27264
imp 27293 89
all 27294
imp 27295 89
+ 27269 142
= 2363 27297
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
imp 27296 27302
imp 27303 89
* 2058 2363
s 27305
= 3324 27306
imp 27307 89
all 27308
imp 27309 89
* 1 27306
+ 27311 479
= 2523 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27310 27317
imp 27318 89
= 7 27306
imp 27320 89
all 27321
imp 27322 89
+ 27311 5
= 2523 27324
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 27323 27329
imp 27330 89
imp 27331 5814
imp 27319 27332
* 2626 2523
s 27334
= 184 27335
imp 27336 89
all 27337
imp 27338 89
* 1 27335
+ 27340 17
= 3553 27341
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
imp 27339 27346
imp 27347 89
= 7 27335
imp 27349 89
all 27350
imp 27351 89
+ 27340 5
= 3553 27353
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 27352 27358
imp 27359 89
imp 27360 119
imp 27348 27361
all 27362
* 413 3553
s 27364
= 184 27365
imp 27366 89
all 27367
imp 27368 89
* 1 27365
+ 27370 17
= 3625 27371
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 27369 27376
imp 27377 89
= 7 27365
imp 27379 89
all 27380
imp 27381 89
+ 27370 5
= 3625 27383
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
imp 27382 27388
imp 27389 89
imp 27390 119
imp 27378 27391
all 27392
all 27393
= 6249 573
imp 27395 89
all 27396
imp 27397 89
imp 27398 89
imp 571 27399
imp 27400 89
= 6249 727
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
imp 726 27406
imp 27407 89
imp 27408 119
imp 27401 27409
all 27410
all 27411
all 27412
spec 740 833 3291
spec 27413 800 27414
spec 27394 479 27415
spec 27363 127 27416
spec 27333 1 27417
mp 27304 27418 3291
mp 27277 27419 3291
subst 27292 127 1 27420 3291
intro 27421
* 6 2363
s 27423
= 184 27424
imp 27425 89
all 27426
imp 27427 89
* 1 27424
+ 27429 17
= 2523 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27428 27435
imp 27436 89
subst 6064 479 5 27262 6079
subst 27437 5 479 27438 3291
mp 27277 27422 27439
subst 27261 479 5 27262 27440
mp 26645 3291 27441
intro 27442
mp 27179 27246 27443
intro 27444
dne 27445
intro 27446
intro 27447
gen 27448
gen 27449
mp 26962 27178 27450
intro 27451
intro 27452
mp 26982 3291 3291
intro 27454
intro 27455
mp 26984 3291 27456
intro 27457
dne 27458
mp 26982 27453 27459
intro 27460
mp 26978 3291 3291
intro 27462
intro 27463
mp 26984 3291 27464
intro 27465
dne 27466
mp 26978 27461 27467
intro 27468
mp 26985 27469 3291
mp 27177 3291 27470
intro 27471
gen 27472
mp 26987 27170 27473
intro 27474
dne 27475
mp 26965 3291 27476
intro 27477
gen 27478
mp 26941 26958 27479
intro 27480
dne 27481
mp 26939 3291 27482
intro 27483
gen 27484
mp 26862 26928 27485
intro 27486
dne 27487
intro 27488
imp 201 123
imp 20102 27490
spec 139 208 27112
spec 27491 17 27492
mp 117 27493 12580
mp 534 27494 3291
mp 394 27489 27495
intro 27496
intro 27497
gen 27498
mp 26881 26927 27499
mp 26865 26868 27500
intro 27501
intro 27502
intro 27503
gen 27504
gen 27505
gen 27506
gen 27507
mp 774 26856 27508
intro 27509
+ 581 5
= 27511 479
imp 27512 89
all 27513
imp 27514 89
imp 27515 89
imp 726 27516
imp 27517 89
+ 581 17
= 27519 479
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
imp 571 27524
imp 27525 89
= 775 9196
imp 27527 89
all 27528
imp 27529 89
* 9196 1
+ 27531 127
= 27532 281
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
imp 27530 27537
imp 27538 89
= 7 9196
imp 27540 89
all 27541
imp 27542 89
+ 27531 5
= 27544 281
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 27543 27549
imp 27550 89
imp 27551 1189
imp 27539 27552
* 26992 1
+ 27554 17
= 27555 629
imp 27556 89
all 27557
imp 27558 89
imp 27559 89
imp 26996 27560
imp 27561 89
= 7 26992
imp 27563 89
all 27564
imp 27565 89
+ 27554 5
= 27567 629
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
imp 27566 27572
imp 27573 89
imp 27574 119
imp 27562 27575
all 27576
= 697 800
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
imp 696 27582
imp 27583 89
= 419 800
imp 27585 89
all 27586
imp 27587 89
imp 27588 89
imp 417 27589
imp 27590 89
imp 27591 119
imp 27584 27592
all 27593
all 27594
spec 716 142 3291
spec 27595 266 27596
spec 27577 5 27597
spec 27553 1 27598
+ 26970 5
= 281 27600
imp 27601 89
all 27602
imp 27603 89
imp 27604 89
imp 27543 27605
imp 27606 89
imp 27607 27551
* 624 1
+ 27609 5
= 27610 629
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
imp 628 27615
imp 27616 89
imp 638 27617
all 27618
= 800 273
imp 27620 89
all 27621
imp 27622 89
imp 27623 89
imp 271 27624
imp 27625 89
= 433 800
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
imp 271 27631
imp 27632 89
imp 27626 27633
all 27634
all 27635
spec 721 142 3291
spec 27636 127 27637
spec 27619 17 27638
spec 27608 5 27639
mp 580 27640 3291
mp 27526 27599 27641
spec 27608 1 27639
mp 734 27643 3291
mp 27518 27642 27644
intro 27645
intro 27646
gen 27647
gen 27648
gen 27649
gen 27650
gen 27651
mp 741 27510 27652
intro 27653
mp 271 3291 3291
intro 27655
intro 27656
mp 279 3291 27657
intro 27658
dne 27659
mp 271 3291 27660
mp 277 3291 3291
intro 27662
intro 27663
mp 279 3291 27664
intro 27665
dne 27666
spec 27521 1 3291
* 539 5
+ 27669 17
= 27670 1
subst 4857 142 273 3291 8514
= 27670 42
= 581 572
spec 66 267 3291
spec 27674 1 27675
refl 433
law 27677
subst 27673 432 272 27676 27678
subst 27671 273 142 27672 27679
mp 434 27668 27680
intro 27681
mp 27523 3291 27682
intro 27683
gen 27684
mp 276 27667 27685
intro 27686
dne 27687
mp 437 27661 27688
intro 27689
intro 27690
gen 27691
gen 27692
gen 27693
gen 27694
mp 722 27654 27695
intro 27696
imp 683 89
all 27698
+ 678 17
= 679 27700
= 10323 8522
= 142 127
imp 27702 27703
spec 24049 17 24050
spec 27704 678 27705
+ 16596 142
= 27707 1
= 281 1
* 673 1
+ 27710 127
+ 16596 127
= 27711 27712
= 775 673
imp 27714 89
all 27715
imp 27716 89
= 672 899
imp 27718 89
all 27719
imp 27720 89
+ 1982 127
= 27722 281
+ 27710 142
= 27724 281
imp 27725 219
imp 27723 27726
imp 27721 27727
= 3324 2058
imp 27729 89
all 27730
imp 27731 89
+ 2541 142
= 27733 629
* 899 1
+ 27735 479
= 27736 629
imp 27737 219
imp 27734 27738
imp 27732 27739
all 27740
= 3497 2626
imp 27742 89
all 27743
imp 27744 89
+ 3325 479
= 27746 800
* 2058 1
+ 27748 17
= 27749 800
imp 27750 219
imp 27747 27751
imp 27745 27752
all 27753
all 27754
= 672 3570
imp 27756 89
all 27757
imp 27758 89
+ 3398 127
= 27760 833
* 2626 1
+ 27762 17
= 27763 833
imp 27764 219
imp 27761 27765
imp 27759 27766
all 27767
all 27768
all 27769
all 23980
spec 691 479 3291
spec 27771 142 27772
spec 27770 17 27773
spec 27755 127 27774
spec 27741 1 27775
spec 27728 5 27776
mp 27717 27777 3291
mp 683 27778 3291
mp 680 27779 3291
mp 123 5578 27780
= 3324 899
imp 27782 89
all 27783
imp 27784 89
= 27707 281
= 27711 281
imp 27787 394
imp 27786 27788
imp 27785 27789
= 3497 2058
imp 27791 89
all 27792
imp 27793 89
+ 2541 479
= 27795 629
+ 27735 142
= 27797 629
imp 27798 219
imp 27796 27799
imp 27794 27800
all 27801
= 6899 2626
imp 27803 89
all 27804
imp 27805 89
+ 3325 281
= 27807 800
imp 27808 27751
imp 27806 27809
all 27810
all 27811
spec 27770 127 27773
spec 27812 17 27813
spec 27802 5 27814
spec 27790 1 27815
mp 677 27816 3291
mp 680 27817 3291
mp 683 27818 3291
mp 219 27781 27819
subst 1060 5 1 27820 3821
subst 1080 1 5 27821 3790
refl 27700
law 27823
subst 27713 5 1 27822 27824
= 1 27722
refl 682
law 27827
subst 27826 682 479 3291 27828
subst 27709 682 27700 27825 27829
subst 27708 479 27700 27830 3291
mp 27701 27706 27831
mp 16451 3291 27832
intro 27833
gen 27834
mp 27699 3291 27835
intro 27836
dne 27837
mp 37 3291 27838
intro 27839
gen 27840
mp 700 3291 27841
intro 27842
dne 27843
intro 27844
mp 708 3291 3291
intro 27846
intro 27847
mp 710 3291 27848
intro 27849
dne 27850
mp 708 27845 27851
intro 27852
mp 417 3291 3291
intro 27854
intro 27855
mp 710 3291 27856
intro 27857
dne 27858
mp 417 27853 27859
intro 27860
mp 711 27861 3291
intro 27862
mp 701 3291 3291
intro 27864
intro 27865
mp 703 3291 27866
intro 27867
dne 27868
mp 701 27863 27869
intro 27870
intro 24864
intro 27872
mp 703 3291 27873
intro 27874
dne 27875
mp 696 27871 27876
intro 27877
mp 704 27878 3291
intro 27879
intro 27880
gen 27881
gen 27882
gen 27883
gen 27884
mp 717 27697 27885
intro 27886
s 27707
+ 27888 1
= 27889 27707
imp 27890 89
all 27891
imp 27892 89
spec 196 679 3291
+ 27722 1
= 27895 27707
imp 27896 89
all 27897
imp 27898 89
= 27889 27722
imp 27900 89
all 27901
imp 27902 89
+ 17043 479
s 27904
+ 27905 1
+ 18983 142
= 27906 27907
imp 27908 89
all 27909
imp 27910 89
+ 27907 1
= 27912 5
imp 27913 89
all 27914
imp 27915 89
= 27906 5
imp 27917 89
all 27918
imp 27919 89
imp 27916 27920
imp 27911 27921
* 2058 142
+ 27923 281
s 27924
+ 27925 1
= 27926 17
imp 27927 89
all 27928
imp 27929 89
= 27926 5
imp 27931 89
all 27932
imp 27933 89
imp 123 27934
imp 27930 27935
all 27936
s 679
spec 140 27938 3291
spec 27937 682 27939
spec 27922 679 27940
+ 16596 673
+ 27942 1
= 27943 27722
imp 27944 89
all 27945
imp 27946 89
= 27889 27942
imp 27948 89
all 27949
imp 27950 89
+ 17043 899
= 27906 27952
imp 27953 89
all 27954
imp 27955 89
+ 27952 1
= 27957 5
imp 27958 89
all 27959
imp 27960 89
imp 27961 27920
imp 27956 27962
+ 678 671
spec 27937 27964 27939
spec 27963 682 27965
+ 16596 671
+ 27967 1
= 27968 27942
imp 27969 89
all 27970
imp 27971 89
= 27889 27967
imp 27973 89
all 27974
imp 27975 89
+ 17043 673
= 27906 27977
imp 27978 89
all 27979
imp 27980 89
+ 27977 1
= 27982 5
imp 27983 89
all 27984
imp 27985 89
imp 27986 27920
imp 27981 27987
+ 678 413
spec 27937 27989 27939
spec 27988 27964 27990
= 27938 27989
= 27888 1
imp 27993 27920
spec 125 27938 3291
spec 27994 27989 27995
= 1 27967
addS 678 127
law 27998
refl 27989
law 28000
subst 27997 27989 27938 27999 28001
mp 27992 27996 28002
mp 27976 27991 28003
= 18971 16596
imp 28005 89
all 28006
imp 28007 89
+ 17043 1
= 28009 17043
imp 28010 89
all 28011
imp 28012 89
+ 17043 5
= 27982 28014
imp 28015 89
all 28016
imp 28017 89
imp 18911 28018
imp 28013 28019
+ 27923 1
= 28021 27923
imp 28022 89
all 28023
imp 28024 89
+ 27923 17
+ 28026 1
+ 27923 5
= 28027 28028
imp 28029 89
all 28030
imp 28031 89
imp 123 28032
imp 28025 28033
all 28034
+ 25866 1
= 28036 127
imp 28037 89
all 28038
imp 28039 89
+ 25866 17
+ 28041 1
= 28042 150
imp 28043 89
all 28044
imp 28045 89
imp 123 28046
imp 28040 28047
all 28048
all 28049
spec 159 678 3291
spec 28050 678 28051
spec 28035 413 28052
spec 28020 671 28053
spec 107 678 3291
mp 28008 28054 28055
mp 677 28056 3291
mp 27972 28004 28057
mp 27951 27966 28058
+ 1982 1
= 28060 27722
imp 28061 89
all 28062
imp 28063 89
= 27943 1982
imp 28065 89
all 28066
imp 28067 89
= 27957 18983
imp 28069 89
all 28070
imp 28071 89
= 18984 5
imp 28073 89
all 28074
imp 28075 89
imp 28076 27961
imp 28072 28077
+ 27923 2058
+ 28079 1
= 28080 17
imp 28081 89
all 28082
imp 28083 89
= 28080 5
imp 28085 89
all 28086
imp 28087 89
imp 123 28088
imp 28084 28089
all 28090
spec 140 27964 3291
spec 28091 681 28092
spec 28078 682 28093
* 673 183
+ 28095 1
= 28096 1982
imp 28097 89
all 28098
imp 28099 89
= 27943 28095
imp 28101 89
all 28102
imp 28103 89
* 899 413
= 27957 28105
imp 28106 89
all 28107
imp 28108 89
+ 28105 1
= 28110 5
imp 28111 89
all 28112
imp 28113 89
imp 28114 27961
imp 28109 28115
* 671 6
spec 28091 28117 28092
spec 28116 681 28118
= 27964 28117
= 27942 1
imp 28121 27961
spec 125 27964 3291
spec 28122 28117 28123
= 1 28095
mulS 671 5
law 28126
refl 28117
law 28128
subst 28125 28117 27964 28127 28129
mp 28120 28124 28130
mp 28104 28119 28131
= 28110 2541
imp 28133 89
all 28134
imp 28135 89
imp 5879 28136
imp 17042 28137
= 6899 2058
imp 28139 89
all 28140
imp 28141 89
= 19921 3325
imp 28143 89
all 28144
imp 28145 89
imp 123 28146
imp 28142 28147
all 28148
= 25766 127
imp 28150 89
all 28151
imp 28152 89
* 2626 17
+ 28154 1
= 28155 163
imp 28156 89
all 28157
imp 28158 89
imp 123 28159
imp 28153 28160
all 28161
all 28162
spec 172 671 3291
spec 28163 671 28164
spec 28149 6 28165
spec 28138 1 28166
mp 17038 28167 17081
mp 201 28168 3291
mp 28100 28132 28169
mp 28068 28094 28170
= 682 682
spec 28062 17 3291
mp 28172 28173 27828
intro 28174
mp 28064 28171 28175
mp 27947 28059 28176
mp 27903 27941 28177
= 682 679
= 27722 1
imp 28180 27916
spec 125 682 3291
spec 28181 679 28182
= 1 27707
refl 679
law 28185
subst 28184 679 479 3291 28186
subst 28180 479 679 28187 3291
mp 28179 28183 28188
mp 27899 28178 28189
mp 27893 27894 28190
intro 28191
mp 201 28192 20495
intro 28193
dne 28194
intro 28195
intro 28196
intro 28197
gen 28198
gen 28199
gen 28200
gen 28201
gen 28202
gen 28203
mp 692 27887 28204
intro 28205
mp 219 20387 18203
imp 1189 136
spec 125 5 3291
spec 28208 1 28209
subst 1080 1 5 3291 3790
mp 119 28210 28211
mp 123 3291 28212
intro 28213
mp 1553 28207 28214
intro 28215
gen 28216
gen 28217
mp 670 28206 28218
intro 28219
+ 5 272
= 28221 142
spec 15151 272 3291
* 5 539
+ 17 28224
= 28225 1
spec 8543 272 8544
subst 28226 273 142 27672 28227
mp 28222 28223 28228
intro 28229
mp 15153 3291 28230
intro 28231
gen 28232
mp 276 27667 28233
intro 28234
dne 28235
intro 28236
gen 28237
gen 28238
gen 28239
gen 28240
mp 667 28220 28241
intro 28242
s 24004
* 28244 1
* 9196 17
s 28246
= 28245 28247
imp 28248 89
all 28249
imp 28250 89
imp 1013 28251
all 28252
imp 28253 89
all 28254
imp 219 483
imp 359 28256
all 28257
* 6 281
s 28259
* 28260 1
* 25389 17
s 28262
= 28261 28263
imp 28264 89
all 28265
imp 28266 89
imp 534 28267
all 28268
imp 28269 89
all 28270
imp 28271 89
imp 28258 28272
imp 474 28273
spec 553 17 3291
spec 28274 5 28275
mp 604 28276 3291
mp 611 28277 3291
+ 26970 127
= 5 28279
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
imp 27530 28284
imp 28285 89
imp 809 26645
imp 793 28287
all 28288
all 28289
imp 28290 89
imp 28286 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
s 27669
* 538 479
+ 28298 17
* 28297 28299
+ 479 28300
= 28301 573
imp 28302 89
all 28303
imp 28304 89
imp 28305 89
imp 571 28306
imp 28307 89
* 26992 127
s 28309
* 26991 629
+ 28311 142
* 28310 28312
+ 629 28313
= 28314 631
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
imp 628 28319
imp 28320 89
imp 638 28321
imp 622 28322
all 28323
all 28324
imp 28325 89
imp 28308 28326
imp 28327 89
s 432
* 266 142
+ 28330 5
* 28329 28331
+ 142 28332
spec 28294 28333 3291
= 25 538
imp 28335 89
all 28336
imp 28337 89
spec 19080 266 19081
= 143 538
imp 28340 89
all 28341
imp 28342 89
imp 23029 136
imp 23931 28344
spec 22976 127 22977
spec 28345 266 28346
mp 15071 28347 3291
+ 25278 1
= 28349 538
imp 28350 89
all 28351
imp 28352 89
= 143 25278
imp 28354 89
all 28355
imp 28356 89
* 51 479
= 10010 28358
imp 28359 89
all 28360
imp 28361 89
+ 28358 1
= 28363 5
imp 28364 89
all 28365
imp 28366 89
imp 28367 23029
imp 28362 28368
= 10022 17
imp 28370 89
all 28371
imp 28372 89
imp 123 12468
imp 28373 28374
all 28375
spec 140 127 3291
spec 28376 8527 28377
spec 28369 266 28378
= 127 8527
spec 24362 8527 24363
= 1 25278
spec 56 127 3291
refl 8527
law 28384
subst 28382 8527 127 28383 28385
mp 28380 28381 28386
mp 28357 28379 28387
= 28363 678
imp 28389 89
all 28390
imp 28391 89
imp 23029 28392
imp 21314 28393
= 246 673
imp 28395 89
all 28396
imp 28397 89
+ 7725 1
= 28399 1982
imp 28400 89
all 28401
imp 28402 89
imp 123 28403
imp 28398 28404
all 28405
= 28399 163
imp 28407 89
all 28408
imp 28409 89
imp 123 28410
imp 604 28411
all 28412
all 28413
spec 172 51 3291
spec 28414 183 28415
spec 28406 127 28416
spec 28394 127 28417
spec 350 17 3291
mp 21310 28418 28419
spec 107 127 3291
mp 19310 28420 28421
mp 28353 28388 28422
mp 28343 28348 28423
mp 28338 28339 28424
mp 571 3291 28425
* 1 28331
+ 28427 142
* 28428 267
+ 28429 5
= 28333 28430
spec 28303 28428 3291
s 581
* 28433 28299
+ 479 28434
* 1 28299
+ 28436 479
* 28437 539
+ 28438 17
= 28435 28439
s 27531
* 9195 281
+ 28442 5
* 28441 28443
+ 281 28444
* 1 28443
+ 28446 281
* 28447 9196
+ 28448 5
= 28445 28449
all 28450
s 27554
* 26991 17
+ 28453 5
* 28452 28454
+ 17 28455
* 1 28454
+ 28457 17
* 28458 26992
+ 28459 5
= 28456 28460
all 28461
all 28462
spec 566 266 3291
spec 28463 142 28464
spec 28451 5 28465
spec 28440 1 28466
mp 28431 28432 28467
intro 28468
mp 28305 28426 28469
intro 28470
mp 28308 3291 28471
= 27609 28313
imp 28473 89
all 28474
imp 28475 89
* 26193 1
= 28477 5
imp 28478 89
all 28479
imp 28480 89
+ 800 5
= 28482 26230
imp 28483 89
all 28484
imp 28485 89
imp 28486 89
imp 26229 28487
imp 28488 89
imp 28481 28489
imp 26237 28490
+ 28442 127
* 28247 28492
= 184 26239
imp 28494 89
all 28495
imp 28496 89
+ 26244 17
= 833 28498
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
imp 28497 28503
imp 28504 89
* 26239 1
= 28506 5
imp 28507 89
all 28508
imp 28509 89
+ 833 5
= 28511 28498
imp 28512 89
all 28513
imp 28514 89
imp 28515 89
imp 28497 28516
imp 28517 89
imp 28510 28518
imp 28505 28519
all 28520
= 184 26748
imp 28522 89
all 28523
imp 28524 89
+ 26753 17
= 2363 28526
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
imp 28525 28531
imp 28532 89
* 26748 1
= 28534 5
imp 28535 89
all 28536
imp 28537 89
+ 2363 5
= 28539 28526
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
imp 28525 28544
imp 28545 89
imp 28538 28546
imp 28533 28547
all 28548
all 28549
= 2523 573
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
imp 571 28555
imp 28556 89
+ 2523 5
= 28558 573
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
imp 571 28563
imp 28564 89
imp 585 28565
imp 28557 28566
all 28567
all 28568
all 28569
spec 599 281 3291
spec 28570 479 28571
spec 28550 5 28572
spec 28521 1 28573
spec 28491 28493 28574
mp 638 28575 3291
= 27609 28310
imp 28577 89
all 28578
imp 28579 89
* 899 629
s 28581
* 28582 142
s 28583
= 28477 28584
imp 28585 89
all 28586
imp 28587 89
* 28584 5
= 28477 28589
imp 28590 89
all 28591
imp 28592 89
imp 28588 28593
= 28506 17
imp 28595 89
all 28596
imp 28597 89
= 28506 69
imp 28599 89
all 28600
imp 28601 89
imp 28598 28602
all 28603
spec 379 28244 3291
spec 28604 28247 28605
spec 28594 28492 28606
* 6 629
s 28608
* 28609 1
= 28610 28584
imp 28611 89
all 28612
imp 28613 89
imp 11304 28614
spec 28615 5 3291
mp 622 28616 3291
mp 28580 28607 28617
mp 28476 28576 28618
intro 28619
intro 28620
gen 28621
gen 28622
mp 28325 28472 28623
intro 28624
mp 28328 28334 28625
intro 28626
mp 28296 3291 28627
intro 28628
gen 28629
mp 28255 28278 28630
intro 28631
dne 28632
intro 28633
intro 28634
intro 28635
gen 28636
gen 28637
gen 28638
gen 28639
mp 662 28243 28640
intro 28641
mp 571 3291 3291
intro 28643
intro 28644
mp 579 3291 28645
intro 28646
dne 28647
mp 571 3291 28648
mp 577 3291 3291
intro 28650
intro 28651
mp 579 3291 28652
intro 28653
dne 28654
= 23044 28279
imp 28656 89
all 28657
imp 28658 89
= 27531 17
imp 28660 89
all 28661
+ 26997 142
= 9802 28663
imp 28664 89
all 28665
imp 28666 89
* 8 9196
+ 28668 127
= 23044 28669
spec 28665 8 3291
* 18 26992
+ 28672 142
= 8522 28673
* 5 9196
+ 28675 127
subst 6419 281 28676 3291 6699
* 17 26992
+ 28678 142
+ 28679 1
= 28680 28673
* 26992 5
= 1 28682
refl 27531
law 28684
subst 28683 27531 17 3291 28685
subst 1041 17 27531 28686 10863
+ 28679 28682
= 28688 1
* 1 6185
* 5 6185
+ 23367 127
+ 28691 28692
+ 5 28693
+ 5815 28694
+ 28690 28695
+ 1 28696
= 1 28673
= 28673 1
+ 28691 23367
+ 5 28700
+ 5815 28701
+ 28690 28702
+ 1 28703
+ 28704 127
* 5 6730
* 17 6730
+ 28707 15875
+ 17 28708
+ 15998 28709
+ 28706 28710
+ 5 28711
+ 28712 142
= 28713 1
+ 28703 127
+ 1 28715
+ 28711 142
+ 5 28717
= 28718 8
= 28717 1
+ 28702 127
+ 28690 28721
+ 28710 142
+ 28706 28723
+ 28706 1
= 28724 28725
= 28723 1
+ 28701 127
+ 5815 28728
+ 28709 142
+ 15998 28730
= 28731 23326
= 28730 1
+ 28700 127
+ 5 28734
+ 28708 142
+ 17 28736
= 28737 25
+ 28708 1
+ 28707 23372
= 28739 28740
* 127 6795
+ 28742 5
+ 28743 1
+ 28742 8
= 28744 28745
all 28746
spec 23 28691 3291
spec 28747 23367 28748
spec 28741 127 28749
refl 28735
law 28751
subst 28738 28734 28693 28750 28752
+ 28709 1
+ 17 28739
= 28754 28755
spec 20851 28700 20852
spec 28756 127 28757
subst 28733 28735 28694 28753 28758
refl 28729
law 28760
subst 28732 28728 28694 28759 28761
+ 28710 1
+ 15998 28754
= 28763 28764
+ 16000 5
+ 28766 1
+ 16000 8
= 28767 28768
all 28769
spec 23 5815 3291
spec 28770 28701 28771
spec 28765 127 28772
subst 28727 28729 28695 28762 28773
refl 28722
law 28775
subst 28726 28721 28695 28774 28776
+ 28711 1
+ 28706 28763
= 28778 28779
* 17 6795
+ 28781 5
+ 28782 1
+ 28781 8
= 28783 28784
all 28785
spec 23 28690 3291
spec 28786 28702 28787
spec 28780 127 28788
subst 28720 28722 28696 28777 28789
refl 28716
law 28791
subst 28719 28715 28696 28790 28792
+ 28712 1
+ 5 28778
= 28794 28795
spec 22 28703 10366
spec 28796 127 28797
subst 28714 28716 28697 28793 28798
= 28673 10323
= 28672 1
+ 6185 479
+ 51 28802
* 13 28803
+ 6730 281
+ 51 28805
* 8725 28806
= 28807 1
+ 28690 5815
+ 1 28809
+ 28810 28701
+ 28706 15998
+ 5 28812
+ 28813 28709
= 28814 1
+ 28809 28701
+ 1 28816
+ 28812 28709
+ 5 28818
= 28819 8
+ 28812 1
+ 28706 23326
= 28821 28822
spec 28786 5815 28787
spec 28823 28701 28824
refl 28817
law 28826
subst 28820 28816 28703 28825 28827
+ 28813 1
+ 5 28821
= 28829 28830
spec 22 28809 10366
spec 28831 28701 28832
subst 28815 28817 28704 28828 28833
* 1 28803
* 5 28803
+ 28835 28836
* 5 28806
* 17 28806
+ 28838 28839
= 28840 1
+ 28810 28836
+ 28813 28839
= 28843 28829
= 28839 1
* 5 28802
+ 4696 28846
* 17 28805
+ 14422 28848
= 28849 1
+ 5 28846
+ 17 28848
= 28852 25
+ 6730 1
* 17 28854
+ 28707 70
= 28855 28856
spec 18397 6185 18398
spec 28857 479 28858
refl 28851
law 28860
subst 28853 28846 28700 28859 28861
+ 1 28848
= 28849 28863
refl 28847
law 28865
subst 28864 4696 5 4697 28866
subst 28850 28851 28701 28862 28867
spec 18393 28802 18399
subst 28845 28847 28701 28868 28869
refl 28842
law 28871
subst 28844 28836 28701 28870 28872
+ 1 28839
= 28840 28874
= 28838 1
* 1 28802
+ 52 28877
* 5 28805
+ 4696 28879
= 28880 1
+ 1 28877
+ 5 28879
= 28883 8
* 5 28854
+ 28706 59
= 28885 28886
spec 73 6185 11038
spec 28887 479 28888
refl 28882
law 28890
subst 28884 28877 28809 28889 28891
+ 1 28879
= 28880 28893
refl 28878
law 28895
subst 28894 52 1 4749 28896
subst 28881 28882 28810 28892 28897
spec 11037 28802 11039
subst 28876 28878 28810 28898 28899
refl 28837
law 28901
subst 28875 28835 28810 28900 28902
subst 28841 28842 28811 28873 28903
* 8725 1
+ 59 70
= 28905 28906
spec 80 1 3291
spec 79 5 28908
spec 28907 28803 28909
subst 28808 28837 28811 28904 28910
subst 28808 28811 28704 28834 28911
* 13 9196
* 8725 26992
= 28914 28905
= 26992 1
+ 28802 51
+ 28805 51
= 28918 1
+ 51 479
+ 6185 28920
+ 6730 246
+ 51 28854
= 28922 28923
+ 6795 8
+ 6795 1
+ 5 28926
= 28925 28927
all 28928
spec 34 6185 3291
spec 28929 51 28930
spec 28924 479 28931
+ 6185 10071
+ 281 51
+ 6730 28934
= 28935 28854
spec 22570 51 22571
refl 28933
law 28938
subst 28936 10071 28920 28937 28939
+ 28805 1
+ 6730 10022
= 28941 28942
+ 6795 5
+ 28944 1
= 28945 28925
all 28946
spec 23 6185 3291
spec 28947 479 28948
spec 28943 51 28949
subst 28919 28933 28921 28940 28950
subst 28919 28921 28803 28932 28951
s 28802
= 1 28918
+ 28802 0
s 28955
+ 28805 0
s 28957
= 28958 208
add0 28802
law 28960
refl 28956
law 28962
subst 28959 28955 28802 28961 28963
addS 28802 0
law 28965
subst 28919 28956 28953 28964 28966
refl 28917
law 28968
subst 28954 28917 28953 28967 28969
= 26992 208
= 26991 1
* 10057 479
* 28920 281
= 28974 1
+ 479 6185
spec 22570 6185 22571
+ 28358 6185
* 51 281
+ 28979 6730
+ 1 6730
= 28980 28981
spec 56 479 3291
refl 28978
law 28984
subst 28982 28358 479 28983 28985
* 28920 1
+ 55 1234
= 28987 28988
spec 5272 142 5273
spec 28989 479 28990
subst 28975 28978 28976 28986 28991
subst 28975 28976 28802 28977 28992
= 26991 6763
= 673 1
= 1 10071
= 10071 1
= 9554 208
add0 142
law 28999
refl 19864
law 29001
subst 28998 19863 142 29000 29002
addS 142 0
law 29004
subst 28997 19864 671 29003 29005
refl 10069
law 29007
subst 28996 10069 671 29006 29008
subst 28995 10069 10057 10074 29009
refl 9195
law 29011
subst 28994 671 10057 29010 29012
subst 28972 28973 28802 28993 29013
refl 9196
law 29015
subst 28971 9195 28802 29014 29016
subst 28916 28953 28917 28970 29017
subst 28916 28917 28803 28952 29018
refl 28913
law 29020
subst 28915 9196 28803 29019 29021
= 28672 26997
refl 28668
law 29024
subst 29023 8 13 11125 29025
subst 28801 28913 28804 29022 29026
subst 28801 28804 28704 28912 29027
refl 28669
law 29029
subst 28800 28668 28704 29028 29030
subst 28699 28705 28697 28799 29031
subst 28698 28669 28697 29032 29030
+ 28694 28810
+ 15875 142
+ 28707 29035
+ 17 29036
+ 29037 28813
= 29038 1
+ 5815 28693
+ 28690 29040
+ 1 29041
+ 5 29042
+ 15998 29036
+ 28706 29044
+ 5 29045
+ 17 29046
= 29047 1
+ 5 29041
+ 1 29049
+ 17 29045
+ 5 29051
= 29052 8
= 29051 1
+ 5 29040
+ 28690 29055
+ 17 29044
+ 28706 29057
= 29058 28725
+ 17 23326
+ 15998 25
= 29060 29061
spec 11004 5815 11005
spec 29062 28693 29063
refl 29056
law 29065
subst 29059 29055 28695 29064 29066
+ 17 28725
+ 28706 25
= 29068 29069
spec 11004 28690 11005
spec 29070 29040 29071
subst 29054 29056 28696 29067 29072
refl 29050
law 29074
subst 29053 29049 28696 29073 29075
spec 32 29041 11006
subst 29048 29050 28697 29076 29077
+ 28693 28810
+ 5 29079
+ 29036 28813
+ 17 29081
= 29082 25
= 29081 1
+ 5815 28692
+ 28690 29085
+ 1 29086
+ 28691 29087
+ 15998 29035
+ 28706 29089
+ 5 29090
+ 28707 29091
= 29092 1
+ 28691 29086
+ 1 29094
+ 28707 29090
+ 5 29096
= 29097 8
= 29096 1
+ 28691 29085
+ 28690 29100
+ 28707 29089
+ 28706 29102
= 29103 28725
+ 28707 23326
+ 28707 1
+ 15998 29106
= 29105 29107
+ 28742 1
+ 5 29109
= 28745 29110
all 29111
spec 34 28691 3291
spec 29112 5815 29113
spec 29108 28692 29114
refl 29101
law 29116
subst 29104 29100 29040 29115 29117
+ 28707 28725
+ 28706 29106
= 29119 29120
spec 29112 28690 29113
spec 29121 29085 29122
subst 29099 29101 29041 29118 29123
refl 29095
law 29125
subst 29098 29094 29041 29124 29126
+ 28707 8
+ 5 29106
= 29128 29129
spec 29112 1 29113
spec 29130 29086 29131
subst 29093 29095 29042 29127 29132
+ 28692 28810
+ 28691 29134
+ 29035 28813
+ 28707 29136
= 29137 29106
= 29136 1
+ 28690 23324
+ 1 29140
+ 23367 29141
+ 15998 142
+ 28706 29143
+ 5 29144
+ 15875 29145
= 29146 1
+ 23367 29140
+ 1 29148
+ 15875 29144
+ 5 29150
= 29151 8
= 29150 1
+ 23367 23324
+ 28690 29154
+ 15875 29143
+ 28706 29156
= 29157 28725
+ 15875 23326
+ 15998 23372
= 29159 29160
+ 5651 8
+ 5651 1
+ 5 29163
= 29162 29164
all 29165
spec 34 23367 3291
spec 29166 5815 29167
spec 29161 127 29168
refl 29155
law 29170
subst 29158 29154 29085 29169 29171
+ 15875 28725
+ 28706 23372
= 29173 29174
spec 29166 28690 29167
spec 29175 23324 29176
subst 29153 29155 29086 29172 29177
refl 29149
law 29179
subst 29152 29148 29086 29178 29180
+ 15875 8
+ 5 23372
= 29182 29183
spec 29166 1 29167
spec 29184 29140 29185
subst 29147 29149 29087 29181 29186
+ 127 28810
+ 23367 29188
+ 142 28813
+ 15875 29190
= 29191 23372
= 29190 1
+ 127 28809
+ 1 29194
+ 142 28812
+ 5 29196
= 29197 8
= 29196 1
+ 28690 23332
+ 28706 23334
= 29201 28725
refl 29200
law 29203
subst 29202 23332 23324 23337 29204
+ 142 28725
+ 28706 143
= 29206 29207
spec 10336 28690 10337
spec 29208 5815 29209
subst 29199 29200 29140 29205 29210
refl 29195
law 29212
subst 29198 29194 29140 29211 29213
spec 10336 1 10337
spec 10064 28809 29215
subst 29193 29195 29141 29214 29216
refl 29189
law 29218
subst 29192 29188 29141 29217 29219
+ 29035 1
+ 15875 143
= 29221 29222
+ 5651 5
+ 29224 1
= 29225 29162
all 29226
spec 23 23367 3291
spec 29227 127 29228
spec 29223 28810 29229
subst 29139 29189 29142 29220 29230
subst 29139 29142 29087 29187 29231
refl 29135
law 29233
subst 29138 29134 29087 29232 29234
+ 29036 1
+ 28707 29221
= 29236 29237
spec 28747 28692 28748
spec 29238 28810 29239
subst 29084 29135 29088 29235 29240
subst 29084 29088 29042 29133 29241
refl 29080
law 29243
subst 29083 29079 29042 29242 29244
+ 29037 1
+ 17 29236
= 29246 29247
spec 20851 28693 20852
spec 29248 28810 29249
subst 29039 29080 29043 29245 29250
subst 29039 29043 28697 29078 29251
+ 28694 27531
+ 29037 28682
= 29254 29246
= 28682 1
* 28803 1
* 28806 5
= 29258 1
* 28802 1
+ 55 29260
* 28805 5
+ 247 29262
= 29263 1
+ 1 29260
+ 5 29262
= 29266 8
= 29262 1
+ 7483 1234
* 6730 5
+ 29270 1389
= 29271 1
+ 28690 1234
+ 28706 1389
= 29274 28725
refl 29273
law 29276
subst 29275 1234 5815 7519 29277
= 29271 24499
= 29270 1
* 142 5815
* 479 15998
= 29282 1
* 5813 479
* 23367 1
* 5 1234
= 29285 29286
spec 85 142 14970
spec 29287 479 29288
* 1147 479
* 1231 281
= 29291 6763
refl 29290
law 29293
subst 29292 1147 5813 5818 29294
= 1 29291
spec 6756 1 6757
spec 7449 479 29297
subst 29296 29290 29281 29298 29294
subst 29283 29290 29284 29295 29299
subst 29283 29284 28690 29289 29300
* 479 1389
= 29302 1234
refl 7484
law 29304
subst 29303 1234 5815 7519 29305
spec 6804 1 6805
subst 29280 7484 29281 29306 29307
subst 29280 29281 28690 29301 29308
refl 29269
law 29310
subst 29279 7483 28690 29309 29311
subst 29272 29273 28809 29278 29312
* 28805 1
+ 6802 1391
= 29314 29315
* 28944 1
+ 6834 59
= 29317 29318
all 29319
spec 80 6185 3291
spec 29320 479 29321
spec 29316 1 29322
subst 29268 29269 28809 29313 29323
refl 29265
law 29325
subst 29267 29260 28809 29324 29326
+ 1 29262
= 29263 29328
refl 29261
law 29330
subst 29329 55 1 17326 29331
subst 29264 29265 28810 29327 29332
* 28806 1
+ 55 29314
= 29334 29335
spec 5272 28802 5273
spec 29336 1 29337
subst 29259 29261 28810 29333 29338
= 28682 64
subst 29340 9196 28803 29019 28685
subst 29256 29257 28810 29339 29341
refl 29253
law 29343
subst 29255 27531 28810 29342 29344
+ 1 28682
= 28688 29346
= 28679 1
= 28679 10323
= 28678 1
= 28678 70
refl 28675
law 29352
subst 29351 9196 28803 29019 29353
subst 29350 28836 28701 28870 29354
refl 28676
law 29356
subst 29349 28675 28701 29355 29357
subst 29348 28728 28694 28759 29358
+ 28676 27531
refl 29360
law 29361
subst 29347 28676 28694 29359 29362
subst 28689 29253 29034 29345 29363
subst 28689 29034 28697 29252 29364
subst 28689 28697 28669 29033 29365
subst 28681 27531 17 28687 29366
subst 28674 28676 281 28677 29367
mp 28670 28671 29368
intro 29369
mp 28667 3291 29370
intro 29371
gen 29372
mp 28662 3291 29373
intro 29374
dne 29375
mp 28659 3291 29376
intro 29377
gen 29378
mp 576 28655 29379
intro 29380
dne 29381
mp 590 28649 29382
intro 29383
intro 29384
intro 29385
gen 29386
gen 29387
gen 29388
gen 29389
gen 29390
mp 600 28642 29391
intro 29392
* 776 1174
+ 127 29394
= 29395 1
* 1 9224
* 17 19143
* 1 29398
+ 17 2270
+ 5 29400
+ 29399 29401
+ 14953 29402
+ 29397 29403
+ 64 29404
* 5 1174
+ 29406 127
* 29407 671
+ 29408 17
= 1 29409
= 29409 1
+ 29399 29400
+ 14953 29412
+ 29397 29413
+ 64 29414
+ 29415 5
* 5 2265
* 127 19192
* 5 29418
+ 127 2908
+ 29419 29420
+ 14866 29421
+ 29417 29422
+ 6241 29423
+ 29424 17
= 29425 1
+ 29414 5
+ 64 29427
+ 29423 17
+ 6241 29429
= 29430 11099
= 29429 1
+ 29413 5
+ 29397 29433
+ 29422 17
+ 29417 29435
+ 29417 1
= 29436 29437
= 29435 1
+ 29412 5
+ 14953 29440
+ 29421 17
+ 14866 29442
+ 14866 1
= 29443 29444
= 29442 1
+ 29400 5
+ 29399 29447
+ 29420 17
+ 29419 29449
+ 29419 1
= 29450 29451
= 29449 1
+ 5 2270
+ 17 29454
+ 127 25
+ 17 128
= 29456 29457
spec 10065 5 10066
spec 29458 2270 29459
+ 17 11140
+ 2908 17
+ 127 29462
= 29463 128
+ 2908 1
+ 1 2908
= 29465 29466
spec 15 2270 3291
spec 29467 5 29468
refl 29461
law 29470
subst 29464 11140 29454 29469 29471
+ 29420 1
+ 127 29465
= 29473 29474
spec 10084 2270 10085
spec 29475 5 29476
subst 29453 29461 29455 29472 29477
subst 29453 29455 29401 29460 29478
refl 29448
law 29480
subst 29452 29447 29401 29479 29481
+ 29421 1
+ 29419 29473
= 29483 29484
* 142 19291
* 17 29486
+ 29487 5
+ 29488 1
+ 29487 8
= 29489 29490
all 29491
spec 23 29399 3291
spec 29492 29400 29493
spec 29485 5 29494
subst 29446 29448 29402 29482 29495
refl 29441
law 29497
subst 29445 29440 29402 29496 29498
+ 29422 1
+ 14866 29483
= 29500 29501
* 17 6185
+ 29503 5
+ 29504 1
+ 29503 8
= 29505 29506
all 29507
spec 23 14953 3291
spec 29508 29412 29509
spec 29502 5 29510
subst 29439 29441 29403 29499 29511
refl 29434
law 29513
subst 29438 29433 29403 29512 29514
+ 29423 1
+ 29417 29500
= 29516 29517
* 17 2911
+ 29519 5
+ 29520 1
+ 29519 8
= 29521 29522
all 29523
spec 23 29397 3291
spec 29524 29413 29525
spec 29518 5 29526
subst 29432 29434 29404 29515 29527
refl 29428
law 29529
subst 29431 29427 29404 29528 29530
+ 29424 1
+ 6241 29516
= 29532 29533
spec 11143 29414 11144
spec 29534 5 29535
subst 29426 29428 29405 29531 29536
= 29409 42
= 29408 1
+ 14953 17
+ 64 29540
* 29541 10004
+ 14866 127
+ 6241 29543
* 29544 10057
= 29545 1
+ 64 29397
+ 29547 29413
+ 6241 29417
+ 29549 1
+ 6241 29437
= 29550 29551
spec 11143 29397 11144
spec 29552 29413 29553
* 64 10004
* 29540 10004
+ 29555 29556
* 6241 10057
* 29543 10057
+ 29558 29559
= 29560 1
+ 29547 29556
+ 29549 29559
= 29563 29550
= 29559 1
+ 14953 29399
+ 29566 29400
+ 14866 29419
+ 29568 1
+ 14866 29451
= 29569 29570
spec 29508 29399 29509
spec 29571 29400 29572
* 14953 10004
* 17 10004
+ 29574 29575
* 14866 10057
* 127 10057
+ 29577 29578
= 29579 1
+ 29566 29575
+ 29568 29578
= 29582 29569
= 29578 1
+ 14422 2270
+ 4762 2908
= 29586 29466
refl 29585
law 29588
subst 29587 14422 17 14423 29589
* 127 246
+ 4762 368
= 29591 29592
= 10565 10570
all 29594
spec 74 17 3291
spec 29595 51 29596
spec 29593 127 29597
subst 29584 29585 29400 29590 29598
refl 29581
law 29600
subst 29583 29575 29400 29599 29601
+ 1 29578
= 29579 29603
= 29577 1
* 14953 51
* 14953 127
+ 29606 29607
* 14866 51
* 14866 142
+ 29609 29610
= 29611 1
+ 14953 29607
+ 14866 29610
= 29614 29444
= 29610 1
* 2270 127
* 1 29617
* 2908 142
* 5 29619
= 29620 59
spec 15022 127 15023
refl 29618
law 29623
subst 29621 29617 29398 29622 29624
* 14866 1
* 5 15020
= 29626 29627
spec 85 2270 14970
spec 29628 127 29629
subst 29616 29618 29399 29625 29630
refl 29613
law 29632
subst 29615 29607 29399 29631 29633
+ 1 29610
= 29611 29635
spec 53 14953 3291
refl 29608
law 29638
subst 29636 29606 14953 29637 29639
subst 29612 29613 29566 29634 29640
* 14866 246
+ 29609 29626
= 29642 29643
* 29503 8
* 29503 5
* 29503 1
+ 29646 29647
= 29645 29648
all 29649
spec 74 14953 3291
spec 29650 51 29651
spec 29644 127 29652
subst 29605 29608 29566 29641 29653
refl 29576
law 29655
subst 29604 29574 29566 29654 29656
subst 29580 29581 29567 29602 29657
* 29543 1
+ 29626 368
= 29659 29660
* 29504 1
+ 29647 59
= 29662 29663
all 29664
spec 80 14953 3291
spec 29665 17 29666
spec 29661 10004 29667
subst 29565 29576 29567 29658 29668
subst 29565 29567 29413 29573 29669
refl 29562
law 29671
subst 29564 29556 29413 29670 29672
+ 1 29559
= 29560 29674
= 29558 1
* 64 51
* 64 127
+ 29677 29678
* 6241 51
* 6241 142
+ 29680 29681
= 29682 1
+ 64 29678
+ 6241 29681
= 29685 11099
* 6241 1
* 5 70
= 29687 29688
spec 85 5 14970
spec 29689 127 29690
refl 29684
law 29692
subst 29686 29678 29397 29691 29693
+ 1 29681
= 29682 29695
spec 53 64 3291
refl 29679
law 29698
subst 29696 29677 64 29697 29699
subst 29683 29684 29547 29694 29700
* 6241 246
+ 29680 29687
= 29702 29703
* 2270 8
* 2270 5
+ 29706 14992
= 29705 29707
all 29708
spec 74 64 3291
spec 29709 51 29710
spec 29704 127 29711
subst 29676 29679 29547 29701 29712
refl 29557
law 29714
subst 29675 29555 29547 29713 29715
subst 29561 29562 29548 29673 29716
* 29544 1
+ 29687 29659
= 29718 29719
* 11140 1
+ 14992 59
= 29721 29722
all 29723
spec 80 64 3291
spec 29724 29540 29725
spec 29720 10004 29726
subst 29546 29557 29548 29717 29727
subst 29546 29548 29415 29554 29728
* 29541 413
* 29544 671
= 29731 29718
refl 29730
law 29733
subst 29732 413 10004 19877 29734
* 1 671
= 29408 29736
= 29407 1
+ 64 14953
+ 29739 17
+ 6241 14866
+ 29741 1
+ 6241 29444
= 29742 29743
spec 11143 14953 11144
spec 29744 17 29745
= 29407 8522
= 29406 1
* 1 29454
* 5 25
+ 6241 59
= 29750 29751
spec 73 5 11038
spec 29752 2270 29753
= 29406 59
= 1174 1
= 1174 42
refl 556
law 29758
subst 29757 463 2270 14962 29759
subst 29756 11140 29454 29469 29760
refl 559
law 29762
subst 29755 556 29454 29761 29763
subst 29748 29749 29739 29754 29764
refl 560
law 29766
subst 29747 559 29739 29765 29767
subst 29738 29740 29541 29746 29768
refl 561
law 29770
subst 29737 560 29541 29769 29771
subst 29539 29730 29542 29735 29772
subst 29539 29542 29415 29729 29773
refl 562
law 29775
subst 29538 561 29415 29774 29776
subst 29411 29416 29405 29537 29777
subst 29410 562 29405 29778 29776
+ 29399 29454
+ 14953 29780
+ 29397 29781
+ 64 29782
+ 17 29783
+ 17 2908
+ 29419 29785
+ 14866 29786
+ 29417 29787
+ 6241 29788
+ 127 29789
= 29790 1
+ 17 29782
+ 64 29792
+ 127 29788
+ 6241 29794
= 29795 11099
= 29794 1
+ 17 29781
+ 29397 29798
+ 127 29787
+ 29417 29800
= 29801 29437
= 29800 1
+ 17 29780
+ 14953 29804
+ 127 29786
+ 14866 29806
= 29807 29444
= 29806 1
+ 29399 29455
+ 127 29785
+ 29419 29811
= 29812 29451
refl 29810
law 29814
subst 29813 29455 29401 29460 29815
+ 127 29451
+ 29419 128
= 29817 29818
spec 10065 29399 10066
spec 29819 29454 29820
subst 29809 29810 29402 29816 29821
refl 29805
law 29823
subst 29808 29804 29402 29822 29824
+ 127 29444
+ 14866 128
= 29826 29827
spec 10065 14953 10066
spec 29828 29780 29829
subst 29803 29805 29403 29825 29830
refl 29799
law 29832
subst 29802 29798 29403 29831 29833
+ 127 29437
+ 29417 128
= 29835 29836
spec 10065 29397 10066
spec 29837 29781 29838
subst 29797 29799 29404 29834 29839
refl 29793
law 29841
subst 29796 29792 29404 29840 29842
+ 127 11099
+ 6241 128
= 29844 29845
spec 10065 64 10066
spec 29846 29782 29847
subst 29791 29793 29405 29843 29848
= 29395 128
= 29394 1
+ 1 8506
+ 51 29852
* 29853 29454
+ 5 14600
+ 51 29855
* 29856 29785
= 29857 1
+ 29397 29566
+ 64 29859
+ 29454 29860
+ 29417 29568
+ 6241 29862
+ 29785 29863
= 29864 1
+ 29399 2270
+ 14953 29866
+ 29397 29867
+ 64 29868
+ 5 29869
+ 29419 2908
+ 14866 29871
+ 29417 29872
+ 6241 29873
+ 17 29874
= 29875 1
+ 5 29868
+ 64 29877
+ 17 29873
+ 6241 29879
= 29880 11099
= 29879 1
+ 5 29867
+ 29397 29883
+ 17 29872
+ 29417 29885
= 29886 29437
= 29885 1
+ 5 29866
+ 14953 29889
+ 17 29871
+ 14866 29891
= 29892 29444
+ 17 29451
+ 29419 25
= 29894 29895
spec 11004 29399 11005
spec 29896 2270 29897
refl 29890
law 29899
subst 29893 29889 29780 29898 29900
+ 17 29444
+ 14866 25
= 29902 29903
spec 11004 14953 11005
spec 29904 29866 29905
subst 29888 29890 29781 29901 29906
refl 29884
law 29908
subst 29887 29883 29781 29907 29909
+ 17 29437
+ 29417 25
= 29911 29912
spec 11004 29397 11005
spec 29913 29867 29914
subst 29882 29884 29782 29910 29915
refl 29878
law 29917
subst 29881 29877 29782 29916 29918
+ 17 11099
= 29920 11138
spec 11004 64 11005
spec 29921 29868 29922
subst 29876 29878 29783 29919 29923
+ 2270 29860
+ 5 29925
+ 2908 29863
+ 17 29927
= 29928 25
= 29927 1
+ 2270 29859
+ 64 29931
+ 2908 29862
+ 6241 29933
= 29934 11099
= 29933 1
+ 2270 29566
+ 29397 29937
+ 2908 29568
+ 29417 29939
= 29940 29437
= 29939 1
+ 2270 29399
+ 14953 29943
+ 2908 29419
+ 14866 29945
= 29946 29444
spec 29467 29399 29468
refl 29944
law 29949
subst 29947 29943 29866 29948 29950
+ 2908 29444
+ 14866 29465
= 29952 29953
+ 6185 8
+ 6185 1
+ 5 29956
= 29955 29957
all 29958
spec 34 2270 3291
spec 29959 14953 29960
spec 29954 29399 29961
subst 29942 29944 29867 29951 29962
refl 29938
law 29964
subst 29941 29937 29867 29963 29965
+ 2908 29437
+ 29417 29465
= 29967 29968
spec 29959 29397 29960
spec 29969 29566 29970
subst 29936 29938 29868 29966 29971
refl 29932
law 29973
subst 29935 29931 29868 29972 29974
+ 2908 11099
+ 6241 29465
= 29976 29977
spec 29959 64 29960
spec 29978 29859 29979
subst 29930 29932 29869 29975 29980
refl 29926
law 29982
subst 29929 29925 29869 29981 29983
+ 29785 1
+ 17 29465
= 29985 29986
spec 20851 2270 20852
spec 29987 29860 29988
subst 29865 29926 29870 29984 29989
subst 29865 29870 29783 29924 29990
* 51 29454
* 29852 29454
+ 29992 29993
* 51 29785
* 29855 29785
+ 29995 29996
= 29997 1
+ 29454 29993
+ 29785 29996
= 30000 29985
= 29996 1
+ 29397 29399
+ 29739 30003
+ 29417 29419
+ 29741 30005
= 30006 1
+ 14953 30003
+ 64 30008
+ 14866 30005
+ 6241 30010
= 30011 11099
+ 14866 29437
+ 29417 29444
= 30013 30014
+ 29503 1
+ 5 30016
= 29506 30017
all 30018
spec 34 14953 3291
spec 30019 29397 30020
spec 30015 29399 30021
refl 30009
law 30023
subst 30012 30008 29859 30022 30024
spec 29744 30003 29745
subst 30007 30009 29860 30025 30026
* 8506 29454
+ 29749 30028
* 5 29785
* 14600 29785
+ 30030 30031
= 30032 1
+ 29739 30028
+ 29741 30031
= 30035 29742
= 30031 1
* 8506 5
* 8506 2270
+ 30038 30039
* 14600 17
* 14600 2908
+ 30041 30042
= 30043 1
+ 29397 30039
+ 29417 30042
= 30046 29437
= 30042 1
* 127 2270
* 1 30049
* 142 2908
* 5 30051
= 30052 59
= 30051 1
* 463 127
* 1173 142
= 30056 5813
refl 30055
law 30058
subst 30057 463 2270 14962 30059
= 1 30056
* 142 368
= 14940 30062
spec 7450 17 7451
spec 30063 127 30064
subst 30061 30055 30049 30065 30059
subst 30054 30055 29617 30060 30066
subst 30054 29617 29398 29622 30067
refl 30050
law 30069
subst 30053 30049 29398 30068 30070
spec 14969 2270 14971
subst 30048 30050 29399 30071 30072
refl 30045
law 30074
subst 30047 30039 29399 30073 30075
+ 1 30042
= 30043 30077
= 30041 1
* 1 163
* 5 161
= 30081 59
refl 30080
law 30083
subst 30082 163 9224 12101 30084
spec 14969 5 14971
subst 30079 30080 29397 30085 30086
refl 30040
law 30088
subst 30078 30038 29397 30087 30089
subst 30044 30045 30003 30076 30090
* 14600 25
+ 30041 14967
= 30092 30093
* 2260 8
* 2260 5
* 2260 1
+ 30096 30097
= 30095 30098
all 30099
spec 74 8506 3291
spec 30100 5 30101
spec 30094 2270 30102
subst 30037 30040 30003 30091 30103
refl 30034
law 30105
subst 30036 30028 30003 30104 30106
+ 1 30031
= 30032 30108
refl 30029
law 30110
subst 30109 29749 29739 29754 30111
subst 30033 30034 30004 30107 30112
* 29855 1
+ 59 14967
= 30114 30115
spec 79 8506 28908
spec 30116 29454 30117
subst 30002 30029 30004 30113 30118
subst 30002 30004 29860 30027 30119
refl 29999
law 30121
subst 30001 29993 29860 30120 30122
+ 1 29996
= 29997 30124
= 29995 1
* 51 2270
+ 247 30127
* 51 2908
+ 7725 30129
= 30130 1
+ 5 30127
+ 17 30129
= 30133 25
spec 56 2270 3291
refl 30132
law 30136
subst 30134 30127 2270 30135 30137
+ 1 30129
= 30130 30139
refl 30128
law 30141
subst 30140 247 5 9303 30142
subst 30131 30132 29454 30138 30143
* 51 25
+ 7725 55
= 30145 30146
spec 5252 5 5253
spec 30147 2270 30148
subst 30126 30128 29454 30144 30149
refl 29994
law 30151
subst 30125 29992 29454 30150 30152
subst 29998 29999 29861 30123 30153
* 29856 1
+ 55 30114
= 30155 30156
spec 5272 29852 5273
spec 30157 29454 30158
subst 29858 29994 29861 30154 30159
subst 29858 29861 29783 29991 30160
* 29853 556
* 29856 1174
= 30163 30155
refl 30162
law 30165
subst 30164 556 29454 29761 30166
* 1 1174
= 29394 30168
= 776 1
+ 29852 51
+ 29855 51
= 30172 1
+ 51 8506
+ 1 30174
spec 10353 8506 10355
+ 8506 51
+ 1 30177
+ 14600 51
+ 5 30179
= 30180 8
+ 14600 1
+ 1 14600
= 30182 30183
spec 15 8506 3291
spec 30184 51 30185
refl 30178
law 30187
subst 30181 30177 30174 30186 30188
+ 29855 1
+ 5 30182
= 30190 30191
spec 22 8506 10366
spec 30192 51 30193
subst 30173 30178 30175 30189 30194
subst 30173 30175 29853 30176 30195
s 29852
= 1 30172
+ 29852 0
s 30199
+ 29855 0
s 30201
= 30202 208
add0 29852
law 30204
refl 30200
law 30206
subst 30203 30199 29852 30205 30207
addS 29852 0
law 30209
subst 30173 30200 30197 30208 30210
refl 30171
law 30212
subst 30198 30171 30197 30211 30213
= 776 208
= 678 1
* 10004 1
* 10057 5
= 30218 1
+ 55 368
+ 247 1145
= 30221 1
+ 1 368
+ 5 1145
= 30224 8
refl 30223
law 30226
subst 30225 368 8506 14976 30227
+ 1 1145
= 30221 30229
refl 30220
law 30231
subst 30230 55 1 17326 30232
subst 30222 30223 29852 30228 30233
spec 19855 1 19856
subst 30219 30220 29852 30234 30235
= 678 64
refl 418
law 30238
subst 30237 413 10004 19877 30239
subst 30216 30217 29852 30236 30240
refl 555
law 30242
subst 30215 418 29852 30241 30243
subst 30170 30197 30171 30214 30244
subst 30170 30171 29853 30196 30245
refl 557
law 30247
subst 30169 555 29853 30246 30248
subst 29851 30162 29854 30167 30249
subst 29851 29854 29783 30161 30250
refl 558
law 30252
subst 29850 557 29783 30251 30253
subst 29396 29784 29405 29849 30254
subst 29396 29405 562 29779 30255
gen 30256
gen 30257
gen 30258
gen 30259
mp 567 29393 30260
intro 30261
imp 534 28251
all 30263
imp 30264 89
all 30265
imp 30266 89
imp 219 30267
all 30268
spec 30268 1 3291
mp 107 30270 17391
intro 30271
imp 417 28251
all 30273
imp 30274 89
all 30275
imp 30276 89
imp 494 30277
imp 30268 30278
all 30279
imp 5865 545
all 30281
imp 30282 89
all 30283
imp 30284 89
imp 112 30285
ind 30268
s 9228
* 30288 1
* 267 0
s 30290
= 30289 30291
imp 30292 89
all 30293
imp 30294 89
imp 5865 30295
all 30296
spec 30283 0 3291
mp 30297 30298 5892
intro 30299
intro 30300
mp 30286 30287 30301
spec 27491 5 27492
mp 117 30303 12580
mp 494 30304 3291
mp 219 3291 30305
* 26992 17
s 30307
= 28261 30308
imp 30309 89
all 30310
imp 30311 89
imp 15166 30312
all 30313
imp 30314 89
all 30315
imp 30316 89
= 9081 28441
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
all 30322
* 624 5
= 30324 28452
imp 30325 89
all 30326
imp 30327 89
imp 30328 89
all 30329
imp 30330 89
imp 1013 30331
imp 19310 30332
imp 26990 30333
imp 1363 30334
imp 23935 1922
imp 359 30336
all 30337
* 795 5
s 28477
= 30339 30340
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
all 30345
imp 30346 89
imp 494 30347
imp 15153 30348
imp 30338 30349
imp 6054 30350
all 30351
imp 478 871
imp 359 30353
all 30354
* 828 5
* 26312 1
s 30357
= 30356 30358
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
all 30363
imp 30364 89
imp 494 30365
imp 490 30366
imp 30355 30367
imp 15282 30368
all 30369
all 30370
spec 515 127 3291
spec 30371 17 30372
spec 30352 17 30373
spec 30335 5 30374
mp 474 30375 3291
mp 486 30376 3291
mp 15055 30377 19345
mp 850 30378 3291
* 28582 17
s 30380
= 28610 30381
imp 30382 89
all 30383
imp 30384 89
imp 24848 30385
all 30386
imp 30387 89
all 30388
imp 30389 89
= 7 899
imp 30391 89
all 30392
imp 30393 89
* 27248 1
* 27279 17
s 30396
= 30395 30397
imp 30398 89
all 30399
imp 30400 89
imp 30394 30401
all 30402
imp 30403 89
all 30404
imp 30405 89
* 142 30381
+ 30407 17
* 28582 30408
s 30409
= 28610 30410
imp 30411 89
all 30412
imp 30413 89
imp 24848 30414
all 30415
* 17 28441
+ 30417 1
spec 30404 30418 3291
* 828 1
= 30420 5
imp 30421 89
all 30422
imp 30423 89
s 28682
* 28310 30425
* 127 30425
+ 30427 5
* 26992 30428
s 30429
= 1 30410
* 28582 1
s 30432
* 142 30433
+ 30434 1
* 28582 30435
s 30436
* 28584 30433
= 30437 30438
* 27279 1
s 30440
* 5 30441
+ 30442 1
* 27279 30443
s 30444
* 27279 5
s 30446
* 30447 30441
= 30445 30448
all 30449
spec 526 26992 3291
spec 30450 127 30451
spec 30439 5 30452
refl 30430
law 30454
subst 30431 30430 30426 30453 30455
imp 2948 89
* 28584 30381
= 28610 30458
imp 30459 89
all 30460
imp 30461 89
* 27279 479
s 30463
= 30420 30464
imp 30465 89
all 30466
imp 30467 89
* 30464 5
= 30420 30469
imp 30470 89
all 30471
imp 30472 89
imp 30468 30473
= 28534 17
imp 30475 89
all 30476
imp 30477 89
= 28534 69
imp 30479 89
all 30480
imp 30481 89
imp 30478 30482
all 30483
* 208 281
s 30485
spec 379 30486 3291
spec 30484 28310 30487
spec 30474 30425 30488
= 30395 30464
imp 30490 89
all 30491
imp 30492 89
imp 11304 30493
spec 30494 1 3291
spec 224 142 20386
spec 381 142 15167
mp 24848 30497 3291
mp 26448 30496 30498
mp 30457 30499 3291
mp 1182 30495 30500
mp 28614 30489 30501
mp 30462 3291 30502
intro 30503
* 27279 127
s 30505
* 30464 30506
= 30395 30507
imp 30508 89
all 30509
imp 30510 89
subst 1080 1 142 3291 3790
* 899 800
s 30513
* 30514 1
= 30515 5
imp 30516 89
all 30517
imp 30518 89
* 30425 28310
= 1 30458
* 28584 1
* 1 28584
= 30522 30523
spec 66 28310 3291
spec 30524 30425 30525
refl 30426
law 30527
subst 30521 30426 30520 30526 30528
* 26282 1
= 30530 30381
imp 30531 89
all 30532
imp 30533 89
= 30515 30506
imp 30535 89
all 30536
imp 30537 89
* 30506 5
= 30515 30539
imp 30540 89
all 30541
imp 30542 89
imp 30538 30543
* 2058 833
s 30545
* 30546 1
= 30547 17
imp 30548 89
all 30549
imp 30550 89
= 30547 69
imp 30552 89
all 30553
imp 30554 89
imp 30551 30555
all 30556
spec 379 26254 3291
spec 30557 30425 30558
spec 30544 28310 30559
* 26254 17
= 30561 30425
spec 30532 17 3291
mp 30562 30563 3291
intro 30564
mp 30534 30560 30565
subst 30519 30520 30426 30529 30566
subst 30511 142 1 30512 30567
mp 30462 3291 30568
intro 30569
mp 30457 30504 30570
intro 30571
dne 30572
subst 30424 30426 30430 30456 30573
intro 30574
gen 30575
mp 30416 30419 30576
intro 30577
mp 30406 3291 30578
intro 30579
gen 30580
mp 30320 3291 30581
intro 30582
dne 30583
mp 30390 3291 30584
intro 30585
gen 30586
mp 30323 30379 30587
intro 30588
dne 30589
mp 30317 3291 30590
intro 30591
gen 30592
mp 30266 30306 30593
intro 30594
dne 30595
intro 30596
intro 30597
gen 30598
mp 30280 30302 30599
mp 30269 30272 30600
intro 30601
intro 30602
gen 30603
gen 30604
mp 554 30262 30605
intro 30606
* 17 11691
+ 30608 5
* 127 30609
s 30610
= 30611 1
* 5 1703
* 1 30613
+ 6849 6241
+ 30614 30615
+ 51 30616
s 463
* 30618 11691
= 1 30619
= 30619 1
+ 51 6241
* 30622 11693
+ 51 2270
* 30624 12119
= 30625 1
+ 30614 6241
+ 11693 30627
* 5 29398
+ 30629 2270
+ 12119 30630
= 30631 1
+ 6849 30627
+ 51 30633
+ 9224 30630
+ 51 30635
= 30636 246
+ 30629 1
+ 9224 30638
+ 30629 11698
= 30639 30640
+ 2265 8
= 30642 12131
all 30643
spec 34 6849 3291
spec 30644 30614 30645
spec 30641 6241 30646
refl 30634
law 30648
subst 30637 30633 30616 30647 30649
+ 12119 1
= 30651 12025
spec 5162 6849 5163
spec 30652 30627 30653
subst 30632 30634 30617 30650 30654
* 51 11693
* 6241 11693
+ 30656 30657
* 51 12119
* 2270 12119
+ 30659 30660
= 30661 1
+ 11693 30657
+ 12119 30660
= 30664 30651
= 30660 1
+ 6241 30614
= 8498 8529
spec 15 6241 3291
spec 30668 30614 30669
* 6241 6849
+ 29680 30671
* 2270 51
* 2270 9224
+ 30673 30674
= 30675 1
+ 6241 30671
+ 2270 30674
= 30678 8498
= 30674 1
* 1 1703
* 5 30681
* 5 19143
* 17 30683
= 30684 1
* 64 1703
spec 29689 1703 29690
* 59 1703
* 69 19143
* 1 19143
= 30689 30690
refl 30688
law 30692
subst 30691 59 64 6852 30693
= 1 30689
spec 14881 1 14882
spec 84 1703 30696
subst 30695 30688 30682 30697 30693
subst 30685 30688 30686 30694 30698
subst 30685 30686 30614 30687 30699
* 17 6849
* 5 30701
* 127 9224
* 17 30703
= 30704 70
= 30703 1
* 6849 17
spec 14999 17 15000
* 70 17
* 163 127
= 30710 8506
refl 30709
law 30712
subst 30711 70 6849 11705 30713
= 1 30710
spec 14880 17 15010
subst 30715 30709 30701 30716 30713
subst 30706 30709 30707 30714 30717
subst 30706 30707 30681 30708 30718
refl 30702
law 30720
subst 30705 30701 30681 30719 30721
spec 16004 6849 16005
subst 30680 30702 30682 30722 30723
subst 30680 30682 30614 30700 30724
refl 30677
law 30726
subst 30679 30671 30614 30725 30727
+ 1 30674
= 30675 30729
spec 53 6241 3291
refl 30672
law 30732
subst 30730 29680 6241 30731 30733
subst 30676 30677 30667 30728 30734
* 2270 246
+ 30673 14992
= 30736 30737
* 2908 8
+ 14868 15020
= 30739 30740
all 30741
spec 74 6241 3291
spec 30742 51 30743
spec 30738 6849 30744
subst 30666 30672 30667 30735 30745
subst 30666 30667 30627 30670 30746
refl 30663
law 30748
subst 30665 30657 30627 30747 30749
+ 1 30660
= 30661 30751
= 30659 1
* 51 6849
+ 1600 30754
* 51 9224
+ 1600 30756
= 30757 1
+ 51 30754
+ 51 30756
= 30760 246
spec 56 6849 3291
refl 30759
law 30763
subst 30761 30754 6849 30762 30764
+ 1 30756
= 30757 30766
refl 30755
law 30768
subst 30767 1600 51 5236 30769
subst 30758 30759 11693 30765 30770
spec 5248 6849 5254
subst 30753 30755 11693 30771 30772
refl 30658
law 30774
subst 30752 30656 11693 30773 30775
subst 30662 30663 30628 30750 30776
* 30624 1
+ 55 14992
= 30778 30779
spec 5272 6241 5273
spec 30780 11693 30781
subst 30626 30658 30628 30777 30782
subst 30626 30628 30617 30655 30783
* 30622 517
* 30624 11691
= 30786 30778
refl 30785
law 30788
subst 30787 517 11693 11736 30789
* 1 11691
= 30619 30791
= 30618 1
+ 6241 51
spec 30668 51 30669
s 6241
+ 2270 51
= 1 30797
= 30797 1
+ 6241 0
s 30800
+ 2270 0
s 30802
= 30803 208
add0 6241
law 30805
refl 30801
law 30807
subst 30804 30800 6241 30806 30808
addS 6241 0
law 30810
subst 30799 30801 30796 30809 30811
refl 30794
law 30813
subst 30798 30794 30796 30812 30814
= 30618 208
refl 522
law 30817
subst 30816 69 6241 14273 30818
subst 30793 30796 30794 30815 30819
subst 30793 30794 30622 30795 30820
refl 523
law 30822
subst 30792 522 30622 30821 30823
subst 30621 30785 30623 30790 30824
subst 30621 30623 30617 30784 30825
subst 30620 523 30617 30826 30823
+ 30616 51
+ 9224 2270
+ 30629 30829
+ 30830 51
= 30831 1
+ 51 30615
+ 30614 30833
+ 30629 246
+ 51 30638
= 30835 30836
* 17 29418
+ 30838 8
+ 30838 1
+ 5 30840
= 30839 30841
all 30842
spec 34 30614 3291
spec 30843 51 30844
spec 30837 30615 30845
+ 30615 51
+ 30614 30847
+ 30829 51
+ 30629 30849
= 30850 30638
= 30849 1
+ 6849 30622
= 12019 12025
spec 30644 51 30645
spec 30854 6241 30855
+ 6849 30794
+ 9224 30797
= 30858 11698
refl 30857
law 30860
subst 30859 30794 30622 30795 30861
+ 30829 1
+ 9224 8498
= 30863 30864
+ 12026 1
= 30866 30642
all 30867
spec 23 6849 3291
spec 30868 6241 30869
spec 30865 51 30870
subst 30852 30857 30853 30862 30871
subst 30852 30853 30833 30856 30872
refl 30848
law 30874
subst 30851 30847 30833 30873 30875
+ 30830 1
+ 30629 30863
= 30877 30878
+ 30838 5
+ 30880 1
= 30881 30839
all 30882
spec 23 30614 3291
spec 30883 30615 30884
spec 30879 51 30885
subst 30832 30848 30834 30876 30886
subst 30832 30834 30617 30846 30887
s 30616
= 1 30831
+ 30616 0
s 30891
+ 30830 0
s 30893
= 30894 208
add0 30616
law 30896
refl 30892
law 30898
subst 30895 30891 30616 30897 30899
addS 30616 0
law 30901
subst 30832 30892 30889 30900 30902
refl 30828
law 30904
subst 30890 30828 30889 30903 30905
= 30611 208
= 30610 1
* 1 6241
+ 30909 5
+ 1 30910
* 17 30911
* 5 2270
+ 30913 17
+ 5 30914
* 127 30915
= 30916 1
* 17 30910
+ 70 30918
* 127 30914
+ 163 30920
= 30921 1
+ 6849 30918
+ 9224 30920
= 30924 11698
= 30920 1
* 17 30909
+ 30927 69
* 127 30913
+ 30929 463
= 30930 1
+ 30614 69
+ 30629 463
= 30933 30638
refl 30932
law 30935
subst 30934 69 6241 14273 30936
+ 1 463
= 30930 30938
= 30929 1
* 17 6241
* 1 30941
* 5 30049
= 30943 59
= 30049 1
* 6241 17
spec 16004 17 16005
* 69 17
= 30055 8506
refl 30948
law 30950
subst 30949 69 6241 14273 30951
= 1 30055
spec 16014 17 16015
subst 30953 30948 30941 30954 30951
subst 30945 30948 30946 30952 30955
subst 30945 30946 30613 30947 30956
refl 30942
law 30958
subst 30944 30941 30613 30957 30959
* 6849 6241
spec 14999 6241 15000
* 70 6241
* 163 2270
= 30964 14953
refl 30963
law 30966
subst 30965 70 6849 11705 30967
= 1 30964
spec 14880 6241 15010
subst 30969 30963 30927 30970 30967
subst 30940 30963 30961 30968 30971
subst 30940 30961 30942 30962 30972
subst 30940 30942 30614 30960 30973
refl 30928
law 30975
subst 30939 30927 30614 30974 30976
subst 30931 30932 30627 30937 30977
+ 30913 1
* 127 30979
+ 30929 368
= 30980 30981
spec 29595 30909 29596
spec 30982 5 30983
subst 30926 30928 30627 30978 30984
refl 30923
law 30986
subst 30925 30918 30627 30985 30987
+ 1 30920
= 30921 30989
refl 30919
law 30991
subst 30990 70 6849 11705 30992
subst 30922 30923 30633 30988 30993
spec 29595 1 29596
spec 18396 30910 30995
subst 30917 30919 30633 30994 30996
subst 30917 30633 30616 30647 30997
= 30610 368
= 30609 1
+ 30910 1
+ 30914 5
= 31002 1
+ 30909 13
+ 30913 8
+ 5 30979
= 31005 31006
* 17 2908
+ 31008 8
+ 31008 1
+ 5 31010
= 31009 31011
all 31012
spec 34 30909 3291
spec 31013 1 31014
spec 31007 5 31015
+ 30909 8
+ 30913 18
= 31018 30979
refl 31017
law 31020
subst 31019 8 13 11125 31021
+ 30914 1
+ 30913 25
= 31023 31024
+ 31008 5
+ 31026 1
= 31027 31009
all 31028
spec 23 30909 3291
spec 31029 5 31030
spec 31025 1 31031
subst 31003 31017 31004 31022 31032
subst 31003 31004 30911 31016 31033
= 30609 13
= 30608 1
* 5 11693
* 17 12119
= 31038 1
+ 5 30909
spec 8543 30909 8544
* 5 6849
+ 4696 31042
* 17 9224
+ 14422 31044
= 31045 1
+ 5 31042
+ 17 31044
= 31048 25
= 31044 1
* 64 17
spec 29689 17 29690
* 59 17
* 69 127
= 31054 8506
refl 31053
law 31056
subst 31055 59 64 6852 31057
= 1 31054
spec 84 17 30696
subst 31059 31053 31042 31060 31057
subst 31050 31053 31051 31058 31061
subst 31050 31051 30909 31052 31062
refl 31047
law 31064
subst 31049 31042 30909 31063 31065
+ 1 31044
= 31045 31067
refl 31043
law 31069
subst 31068 4696 5 4697 31070
subst 31046 31047 31040 31066 31071
spec 18393 6849 18399
subst 31039 31043 31040 31072 31073
subst 31039 31040 30910 31041 31074
= 30608 70
refl 518
law 31077
subst 31076 517 11693 11736 31078
subst 31036 31037 30910 31075 31079
refl 519
law 31081
subst 31035 518 30910 31080 31082
subst 31000 31001 30911 31034 31083
refl 520
law 31085
subst 30999 519 30911 31084 31086
subst 30908 30912 30616 30998 31087
refl 521
law 31089
subst 30907 520 30616 31088 31090
subst 30612 30889 30828 30906 31091
subst 30612 30828 30617 30888 31092
subst 30612 30617 523 30827 31093
gen 31094
gen 31095
gen 31096
mp 527 30607 31097
intro 31098
* 25389 5
* 26254 1
s 31101
= 31100 31102
imp 31103 89
all 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
= 58 479
imp 31110 89
all 31111
spec 26989 208 3291
spec 350 1 3291
mp 350 31113 31114
spec 15174 127 15175
= 13092 17
spec 532 5 3291
+ 183 5
= 1 31119
= 31119 1
+ 8518 5
= 31122 1
spec 11014 1 11015
subst 31123 5160 11088 11128 31124
= 31119 13
refl 7
law 31127
subst 31126 6 5158 8563 31128
subst 31121 5159 11088 31125 31129
subst 31120 7 11088 31130 31128
subst 13095 11088 7 31131 13102
subst 13095 7 17 3291 31132
mp 31117 31118 31133
intro 31134
mp 534 31116 31135
mp 17479 31136 3291
mp 1013 31115 31137
* 27131 5
s 30530
= 31139 31140
imp 31141 89
all 31142
imp 31143 89
imp 31144 89
all 31145
imp 31146 89
* 25389 1
* 25388 25388
* 25388 31149
s 31150
= 31148 31151
imp 31152 89
all 31153
= 246 25388
imp 31155 89
all 31156
imp 31157 89
spec 461 495 3291
= 246 678
imp 31160 89
all 31161
imp 31162 89
imp 359 31163
imp 21314 31164
spec 366 183 3291
spec 31165 479 31166
mp 21310 31167 28419
mp 6054 31168 3291
mp 31158 31159 31169
* 673 800
s 31171
* 31172 5
s 30515
= 31173 31174
imp 31175 89
all 31176
imp 31177 89
imp 31178 89
all 31179
imp 31180 89
* 671 27130
* 19482 31182
+ 31183 5
* 27131 31184
= 31185 31140
imp 31186 89
all 31187
imp 31188 89
* 413 25388
* 3906 31190
+ 31191 1
spec 31179 31192 3291
* 25389 31192
* 26254 31191
s 31195
= 31194 31196
spec 31187 31191 3291
= 31185 1
* 25389 31191
+ 31200 31148
* 27131 31183
+ 31202 31139
= 31203 1
+ 31200 31151
* 27130 27130
* 27130 31206
s 31207
+ 31202 31208
= 31209 1
* 623 31191
s 31211
+ 31200 31212
* 26192 31183
s 31214
+ 31202 31215
= 31216 1
+ 25389 623
* 31218 31191
s 31219
+ 27131 26192
* 31221 31183
s 31222
* 1 31183
s 31224
= 31223 31225
= 1 26282
= 26282 1
+ 413 183
* 31229 281
s 31230
+ 671 413
* 31232 629
s 31233
= 31234 1
+ 25388 623
s 31236
= 1 31221
+ 27131 1
+ 27130 1
s 31240
= 31239 31241
spec 11 25388 3291
spec 31242 623 31243
refl 31218
law 31245
subst 31238 31218 31237 31244 31246
= 31234 208
* 31232 1
+ 681 418
= 31249 31250
+ 673 5
* 31252 1
+ 27710 59
= 31253 31254
all 31255
spec 80 413 3291
spec 31256 183 31257
spec 31251 281 31258
refl 31231
law 31260
subst 31248 31230 31236 31259 31261
subst 31235 31237 31218 31247 31262
s 6741
= 26282 31264
+ 413 17
s 31266
= 1 31232
addS 413 17
law 31269
refl 31229
law 31271
subst 31268 31229 31267 31270 31272
= 673 208
+ 671 127
= 1 31275
refl 31266
law 31277
subst 31276 31266 142 3291 31278
refl 671
law 31280
subst 31274 142 31266 31279 31281
subst 28995 31267 31229 31273 31282
refl 26254
law 31284
subst 31265 671 31229 31283 31285
subst 31228 31231 31218 31263 31286
subst 31227 26254 31218 31287 31285
refl 31220
law 31289
subst 31226 31218 26254 31288 31290
+ 31200 31211
s 31292
+ 31202 31214
s 31294
= 31295 208
= 1 31222
* 31221 1
* 27131 1
* 26192 1
+ 31299 31300
= 31298 31301
+ 31172 5
* 31303 1
* 31172 1
+ 31305 59
= 31304 31306
all 31307
spec 80 25389 3291
spec 31308 623 31309
spec 31302 31191 31310
refl 31219
law 31312
subst 31297 31219 31292 31311 31313
refl 31293
law 31315
subst 31296 31292 31219 31314 31316
addS 31200 31211
law 31318
subst 31217 31293 31220 31317 31319
subst 31217 31220 31196 31291 31320
+ 31202 208
= 31209 31322
= 1 31214
= 31214 1
* 183 3906
* 281 31190
* 31326 31327
* 629 31182
* 1 31329
= 31330 31207
* 413 19482
= 1 31332
= 31332 1
* 413 23951
* 671 19473
= 31336 681
refl 31335
law 31338
subst 31337 23951 281 3291 31339
+ 30913 9224
+ 6241 31341
+ 5 31342
= 1 31336
= 31336 1
* 10004 10986
* 10057 29400
= 31347 1
+ 10986 31341
+ 29400 1
+ 17 8498
= 31350 31351
spec 20851 6241 20852
spec 31352 31341 31353
* 51 10986
* 127 10986
+ 31355 31356
* 51 29400
* 142 29400
+ 31358 31359
= 31360 1
+ 10986 31356
+ 29400 31359
= 31363 31350
= 31359 1
+ 9224 30913
spec 12031 30913 12032
* 127 6241
+ 163 31368
* 142 2270
+ 161 31370
= 31371 1
+ 9224 31368
+ 2265 31370
= 31374 12029
= 31370 1
* 5 463
* 17 1173
= 31378 70
refl 31377
law 31380
subst 31379 463 2270 14962 31381
* 9224 17
spec 14877 17 14883
* 163 17
* 161 127
= 31386 8506
refl 31385
law 31388
subst 31387 163 9224 12101 31389
= 1 31386
spec 14892 17 14893
subst 31391 31385 31368 31392 31389
subst 31376 31385 31383 31390 31393
subst 31376 31383 31377 31384 31394
subst 31376 31377 30913 31382 31395
refl 31373
law 31397
subst 31375 31368 30913 31396 31398
+ 1 31370
= 31371 31400
refl 31369
law 31402
subst 31401 163 9224 12101 31403
subst 31372 31373 31366 31399 31404
* 142 25
+ 161 1147
= 31406 31407
* 479 8
+ 1231 1234
= 31409 31410
all 31411
spec 74 127 3291
spec 31412 5 31413
spec 31408 6241 31414
subst 31365 31369 31366 31405 31415
subst 31365 31366 31341 31367 31416
refl 31362
law 31418
subst 31364 31356 31341 31417 31419
+ 1 31359
= 31360 31421
= 31358 1
* 51 6241
+ 247 31424
+ 7725 30127
= 31426 1
+ 5 31424
+ 17 30127
= 31429 25
spec 56 6241 3291
refl 31428
law 31432
subst 31430 31424 6241 31431 31433
+ 1 30127
= 31426 31435
refl 31425
law 31437
subst 31436 247 5 9303 31438
subst 31427 31428 10986 31434 31439
spec 30147 6241 30148
subst 31423 31425 10986 31440 31441
refl 31357
law 31443
subst 31422 31355 10986 31442 31444
subst 31361 31362 31349 31420 31445
spec 19855 10986 19856
subst 31348 31357 31349 31446 31447
subst 31348 31349 31343 31354 31448
* 10004 23951
* 10057 19473
= 31451 19853
= 19473 1
* 8518 5
* 10004 17
= 31455 1
+ 247 69
+ 7725 463
= 31458 1
+ 5 69
+ 17 463
= 31461 25
refl 31460
law 31463
subst 31462 69 6241 14273 31464
= 31458 30938
refl 31457
law 31467
subst 31466 247 5 9303 31468
subst 31459 31460 10986 31465 31469
= 30217 30220
spec 5272 17 5273
spec 31471 5 31472
subst 31456 31457 10986 31470 31473
= 19473 6849
refl 23951
law 31476
subst 31475 183 8518 10047 31477
subst 31453 31454 10986 31474 31478
refl 31450
law 31480
subst 31452 23951 10986 31479 31481
* 1 19473
= 31336 31483
subst 31484 413 10004 19877 31339
subst 31345 31450 31346 31482 31485
subst 31345 31346 31343 31449 31486
subst 31344 31335 31343 31487 31339
* 8518 19832
+ 17 2265
* 10004 31490
= 31491 1
+ 6241 30913
+ 19832 31493
+ 2270 31008
+ 31490 31495
= 31496 1
+ 9224 31493
+ 5 31498
+ 2265 31495
+ 17 31500
= 31501 25
= 31500 1
+ 6241 31366
+ 2265 31008
+ 2270 31505
= 31506 8498
refl 31504
law 31508
subst 31507 31366 31341 31367 31509
+ 2265 8498
+ 2270 12029
= 31511 31512
spec 12044 6241 12045
spec 31513 30913 31514
subst 31503 31504 31342 31510 31515
refl 31499
law 31517
subst 31502 31498 31342 31516 31518
+ 31490 1
+ 17 12029
= 31520 31521
spec 20851 9224 20852
spec 31522 31493 31523
subst 31497 31499 31343 31519 31524
* 51 19832
* 17 19832
+ 31526 31527
* 51 31490
* 127 31490
+ 31529 31530
= 31531 1
+ 19832 31527
+ 31490 31530
= 31534 31520
= 31530 1
+ 69 31044
* 127 2265
+ 463 31538
= 31539 1
+ 6241 31044
+ 2270 31538
= 31542 8498
= 31538 1
* 6241 127
spec 16004 127 16005
* 463 142
= 31547 5813
refl 31054
law 31549
subst 31548 69 6241 14273 31550
= 1 31547
spec 16014 127 16015
subst 31552 31054 31044 31553 31550
subst 31544 31054 31545 31551 31554
subst 31544 31545 30913 31546 31555
refl 31541
law 31557
subst 31543 31044 30913 31556 31558
+ 1 31538
= 31539 31560
refl 31537
law 31562
subst 31561 69 6241 14273 31563
subst 31540 31541 31493 31559 31564
* 127 25
+ 463 368
= 31566 31567
spec 29595 5 29596
spec 31568 9224 31569
subst 31536 31537 31493 31565 31570
refl 31533
law 31572
subst 31535 31527 31493 31571 31573
+ 1 31530
= 31531 31575
= 31529 1
+ 247 30756
* 51 2265
+ 7725 31579
= 31580 1
+ 5 30756
+ 17 31579
= 31583 25
spec 56 9224 3291
refl 31582
law 31586
subst 31584 30756 9224 31585 31587
+ 1 31579
= 31580 31589
refl 31578
law 31591
subst 31590 247 5 9303 31592
subst 31581 31582 19832 31588 31593
spec 30147 9224 30148
subst 31577 31578 19832 31594 31595
refl 31528
law 31597
subst 31576 31526 19832 31596 31598
subst 31532 31533 31494 31574 31599
spec 31471 19832 31472
subst 31492 31528 31494 31600 31601
subst 31492 31494 31343 31525 31602
* 8518 3906
* 10004 19482
= 31605 30217
refl 31604
law 31607
subst 31606 3906 19832 19881 31608
* 1 19482
= 31332 31610
refl 31326
law 31612
subst 31611 183 8518 10047 31613
subst 31334 31604 31489 31609 31614
subst 31334 31489 31343 31603 31615
subst 31334 31343 31335 31488 31616
subst 31334 31335 25388 31340 31617
subst 31333 31326 25388 31618 31613
* 27130 1
= 31620 31207
= 1 31329
= 31329 1
* 281 413
* 31624 25388
* 629 671
* 31626 27130
* 1 27130
= 31627 31628
spec 6742 413 6743
refl 31625
law 31631
subst 31629 31624 25388 31630 31632
= 1 31627
* 31626 1
* 629 681
= 31635 31636
spec 6777 413 6778
spec 31637 25388 31638
subst 31634 31625 31327 31639 31632
subst 31623 31625 31149 31633 31640
refl 31327
law 31642
subst 31622 31327 31149 31641 31643
refl 31150
law 31645
subst 31621 31149 31327 31644 31646
subst 31331 25388 31326 31619 31647
* 19482 1
* 26192 31649
* 31332 6409
= 31650 31651
* 26238 59
* 678 6437
= 31653 31654
all 31655
* 16596 59
* 1982 70
= 31657 31658
all 31659
all 31660
spec 469 183 3291
spec 31661 281 31662
spec 31656 3906 31663
spec 31652 31190 31664
subst 31325 31328 31150 31648 31665
refl 31211
law 31667
subst 31324 31211 31150 31666 31668
refl 31205
law 31670
subst 31323 31150 31211 31669 31671
subst 31210 31213 31196 31321 31672
+ 31202 1
= 31203 31674
refl 31201
law 31676
subst 31675 31148 31151 3291 31677
subst 31204 31205 31196 31673 31678
+ 31183 1
* 27131 31680
+ 31202 31299
= 31681 31682
* 31172 8
+ 31173 31305
= 31684 31685
all 31686
spec 74 25389 3291
spec 31687 31191 31688
spec 31683 1 31689
subst 31199 31201 31196 31679 31690
mp 31197 31198 31691
intro 31692
mp 31189 31193 31693
intro 31694
mp 31181 3291 31695
intro 31696
gen 31697
mp 31154 31170 31698
intro 31699
dne 31700
mp 31147 3291 31701
intro 31702
gen 31703
mp 31112 31138 31704
intro 31705
dne 31706
mp 31109 3291 31707
intro 31708
gen 31709
mp 493 3291 31710
intro 31711
dne 31712
intro 31713
intro 31714
intro 31715
intro 31716
gen 31717
gen 31718
gen 31719
gen 31720
mp 516 31099 31721
intro 31722
* 1173 69
= 31724 1
* 127 83
* 127 69
* 142 31727
= 31728 1
* 127 29688
* 161 163
= 1 31731
spec 14892 70 14893
refl 465
law 31734
subst 31732 465 31730 31733 31735
= 31728 1147
= 31727 1
* 17 163
= 1 31739
= 31739 1
= 31739 70
refl 29688
law 31743
subst 31742 70 6849 11705 31744
subst 31741 31042 30909 31063 31745
subst 31740 29688 30909 31746 31744
* 17 64
= 31368 1
* 1 69
= 31377 59
refl 31750
law 31752
subst 31751 69 6241 14273 31753
* 6849 5
spec 14999 5 15000
* 70 5
= 31385 6849
refl 31757
law 31759
subst 31758 70 6849 11705 31760
= 1 31385
spec 14880 5 15010
subst 31762 31757 31748 31763 31760
subst 31749 31757 31755 31761 31764
subst 31749 31755 31750 31756 31765
subst 31749 31750 30909 31754 31766
= 31727 368
refl 83
law 31769
subst 31768 59 64 6852 31770
subst 31738 31748 30909 31767 31771
subst 31738 30909 29688 31747 31772
refl 31726
law 31774
subst 31737 83 29688 31773 31775
subst 31729 31730 465 31736 31776
spec 30063 59 30064
subst 31725 31726 465 31777 31778
gen 31779
gen 31780
gen 31781
gen 31782
mp 470 31723 31783
intro 31784
* 17 1703
s 31786
= 23954 31787
imp 31788 89
all 31789
imp 31790 89
s 59
* 6 31792
= 31793 456
spec 31789 31792 3291
s 64
* 208 31796
* 1 18957
s 31798
= 31797 31799
* 6 5
s 31801
* 294 31802
= 31803 1
+ 18957 31798
+ 18957 31805
+ 18957 31806
+ 1 31807
+ 1 31808
+ 1 31809
+ 51 31810
+ 51 31811
* 208 19429
s 31813
* 6 1610
s 31815
= 1 31816
= 31816 1
+ 31811 51
+ 454 455
+ 454 31820
+ 454 31821
+ 5 31822
+ 5 31823
+ 5 31824
+ 51 31825
+ 31826 51
= 31827 1
+ 31810 51
+ 51 31829
+ 31825 51
+ 51 31831
= 31832 246
= 31831 1
+ 51 31809
+ 1 31835
spec 10353 31809 10355
+ 31809 51
+ 1 31838
+ 31824 51
+ 5 31840
= 31841 8
= 31840 1
+ 51 31808
+ 1 31844
spec 10353 31808 10355
+ 31808 51
+ 1 31847
+ 31823 51
+ 5 31849
= 31850 8
= 31849 1
+ 51 31807
+ 1 31853
spec 10353 31807 10355
+ 31807 51
+ 1 31856
+ 31822 51
+ 5 31858
= 31859 8
= 31858 1
+ 51 31806
+ 18957 31862
+ 454 246
= 31864 20251
spec 20242 51 20243
spec 31865 31806 31866
+ 31806 51
+ 18957 31868
+ 31821 51
+ 454 31870
= 31871 1616
= 31870 1
+ 51 31805
+ 18957 31874
spec 31865 31805 31866
+ 31805 51
+ 18957 31877
+ 31820 51
+ 454 31879
= 31880 1616
= 31879 1
+ 51 31798
+ 18957 31883
spec 31865 31798 31866
+ 31798 51
+ 18957 31886
+ 455 51
+ 454 31888
= 31889 1616
+ 455 1
+ 1 455
= 31891 31892
spec 15 31798 3291
spec 31893 51 31894
refl 31887
law 31896
subst 31890 31886 31883 31895 31897
+ 31820 1
+ 454 31891
= 31899 31900
+ 1703 5
+ 31902 1
= 31903 20239
all 31904
spec 23 18957 3291
spec 31905 31798 31906
spec 31901 51 31907
subst 31882 31887 31884 31898 31908
subst 31882 31884 31874 31885 31909
refl 31878
law 31911
subst 31881 31877 31874 31910 31912
+ 31821 1
+ 454 31899
= 31914 31915
spec 31905 31805 31906
spec 31916 51 31917
subst 31873 31878 31875 31913 31918
subst 31873 31875 31862 31876 31919
refl 31869
law 31921
subst 31872 31868 31862 31920 31922
+ 31822 1
+ 454 31914
= 31924 31925
spec 31905 31806 31906
spec 31926 51 31927
subst 31861 31869 31863 31923 31928
subst 31861 31863 31853 31867 31929
refl 31857
law 31931
subst 31860 31856 31853 31930 31932
+ 31823 1
+ 5 31924
= 31934 31935
spec 22 31807 10366
spec 31936 51 31937
subst 31852 31857 31854 31933 31938
subst 31852 31854 31844 31855 31939
refl 31848
law 31941
subst 31851 31847 31844 31940 31942
+ 31824 1
+ 5 31934
= 31944 31945
spec 22 31808 10366
spec 31946 51 31947
subst 31843 31848 31845 31943 31948
subst 31843 31845 31835 31846 31949
refl 31839
law 31951
subst 31842 31838 31835 31950 31952
+ 31825 1
+ 5 31944
= 31954 31955
spec 22 31809 10366
spec 31956 51 31957
subst 31834 31839 31836 31953 31958
subst 31834 31836 31811 31837 31959
refl 31830
law 31961
subst 31833 31829 31811 31960 31962
+ 31826 1
+ 51 31954
= 31964 31965
spec 5162 31810 5163
spec 31966 51 31967
subst 31828 31830 31812 31963 31968
s 31811
= 1 31827
+ 31811 0
s 31972
+ 31826 0
s 31974
= 31975 208
add0 31811
law 31977
refl 31973
law 31979
subst 31976 31972 31811 31978 31980
addS 31811 0
law 31982
subst 31828 31973 31970 31981 31983
refl 31819
law 31985
subst 31971 31819 31970 31984 31986
= 31816 208
= 31815 1
* 246 20149
+ 5 454
+ 5 31991
+ 51 31992
* 5158 31993
= 31994 1
+ 1 31806
+ 20149 31996
+ 5 31821
+ 31993 31998
= 31999 1
+ 20148 31996
+ 51 32001
+ 31992 31998
+ 51 32003
= 32004 246
= 32003 1
+ 20147 31996
+ 1 32007
+ 31991 31998
+ 5 32009
= 32010 8
= 32009 1
+ 18957 31996
+ 1 32013
+ 454 31998
+ 5 32015
= 32016 8
spec 20238 31806 20244
refl 32014
law 32019
subst 32017 32013 31808 32018 32020
+ 31991 1
= 32022 20237
spec 22 18957 10366
spec 32023 31996 32024
subst 32012 32014 31809 32021 32025
refl 32008
law 32027
subst 32011 32007 31809 32026 32028
+ 31992 1
+ 5 32022
= 32030 32031
spec 22 20147 10366
spec 32032 31996 32033
subst 32006 32008 31810 32029 32034
refl 32002
law 32036
subst 32005 32001 31810 32035 32037
+ 31993 1
+ 51 32030
= 32039 32040
spec 5162 20148 5163
spec 32041 31996 32042
subst 32000 32002 31811 32038 32043
* 51 20149
* 1 20149
+ 32045 32046
* 51 31993
* 5 31993
+ 32048 32049
= 32050 1
+ 20149 32046
+ 31993 32049
= 32053 32039
= 32049 1
* 1 20148
+ 52 32056
* 5 31992
+ 4696 32058
= 32059 1
+ 1 32056
+ 5 32058
= 32062 8
= 32058 1
* 1 20147
+ 18957 32065
* 5 31991
+ 454 32067
= 32068 1616
* 5 8
+ 454 59
= 32070 32071
spec 73 1 11038
spec 32072 18957 32073
refl 32066
law 32075
subst 32069 32065 31805 32074 32076
spec 32072 20147 32073
subst 32064 32066 31806 32077 32078
refl 32061
law 32080
subst 32063 32056 31806 32079 32081
+ 1 32058
= 32059 32083
refl 32057
law 32085
subst 32084 52 1 4749 32086
subst 32060 32061 31996 32082 32087
spec 11037 20148 11039
subst 32055 32057 31996 32088 32089
refl 32052
law 32091
subst 32054 32046 31996 32090 32092
+ 1 32049
= 32050 32094
= 32048 1
* 51 20148
+ 1600 32097
* 51 31992
+ 1600 32099
= 32100 1
+ 51 32097
+ 51 32099
= 32103 246
= 32099 1
* 51 20147
+ 55 32106
* 51 31991
+ 247 32108
= 32109 1
+ 1 32106
+ 5 32108
= 32112 8
= 32108 1
* 51 18957
+ 55 32115
* 51 454
+ 247 32117
= 32118 1
+ 1 32115
+ 5 32117
= 32121 8
spec 56 18957 3291
refl 32120
law 32124
subst 32122 32115 18957 32123 32125
+ 1 32117
= 32118 32127
refl 32116
law 32129
subst 32128 55 1 17326 32130
subst 32119 32120 20147 32126 32131
spec 5251 18957 18526
subst 32114 32116 20147 32132 32133
refl 32111
law 32135
subst 32113 32106 20147 32134 32136
+ 1 32108
= 32109 32138
refl 32107
law 32140
subst 32139 55 1 17326 32141
subst 32110 32111 20148 32137 32142
spec 5251 20147 18526
subst 32105 32107 20148 32143 32144
refl 32102
law 32146
subst 32104 32097 20148 32145 32147
+ 1 32099
= 32100 32149
refl 32098
law 32151
subst 32150 1600 51 5236 32152
subst 32101 32102 20149 32148 32153
spec 5248 20148 5254
subst 32096 32098 20149 32154 32155
refl 32047
law 32157
subst 32095 32045 20149 32156 32158
subst 32051 32052 31997 32093 32159
spec 5271 20149 9242
subst 31995 32047 31997 32160 32161
subst 31995 31997 31811 32044 32162
* 246 19429
* 5158 1610
= 32165 5269
refl 32164
law 32167
subst 32166 19429 20149 20212 32168
* 1 1610
= 31815 32170
refl 31813
law 32172
subst 32171 208 246 4971 32173
subst 31989 32164 31990 32169 32174
subst 31989 31990 31811 32163 32175
refl 31814
law 32177
subst 31988 31813 31811 32176 32178
subst 31818 31970 31819 31987 32179
subst 31818 31819 31812 31969 32180
subst 31817 31814 31812 32181 32178
+ 51 20147
* 5156 32183
+ 51 31991
* 12016 32185
= 32186 1
+ 1 31996
+ 51 32188
+ 32183 32189
+ 5 31998
+ 51 32191
+ 32185 32192
= 32193 1
+ 20147 32189
+ 51 32195
+ 31991 32192
+ 51 32197
= 32198 246
= 32197 1
+ 18957 32189
+ 1 32201
+ 454 32192
+ 5 32203
= 32204 8
= 32203 1
+ 18957 32188
+ 51 32207
+ 454 32191
+ 51 32209
= 32210 246
= 32209 1
spec 20238 31996 20244
subst 32212 32014 31809 32021 32213
refl 32208
law 32215
subst 32211 32207 31809 32214 32216
spec 31865 32188 31866
subst 32206 32208 31835 32217 32218
refl 32202
law 32220
subst 32205 32201 31835 32219 32221
spec 32023 32189 32024
subst 32200 32202 31836 32222 32223
subst 32200 31836 31811 31837 32224
refl 32196
law 32226
subst 32199 32195 31811 32225 32227
+ 32185 1
+ 51 32022
= 32229 32230
spec 5162 20147 5163
spec 32231 32189 32232
subst 32194 32196 31812 32228 32233
* 51 32183
* 246 32183
+ 32235 32236
* 51 32185
* 5158 32185
+ 32238 32239
= 32240 1
+ 32183 32236
+ 32185 32239
= 32243 32229
= 32239 1
+ 1 31805
+ 32183 32246
+ 5 31820
+ 32185 32248
= 32249 1
+ 20147 32246
+ 51 32251
+ 31991 32248
+ 51 32253
= 32254 246
= 32253 1
+ 18957 32246
+ 1 32257
+ 454 32248
+ 5 32259
= 32260 8
spec 20238 31805 20244
refl 32258
law 32263
subst 32261 32257 31996 32262 32264
spec 32023 32246 32024
subst 32256 32258 32188 32265 32266
refl 32252
law 32268
subst 32255 32251 32188 32267 32269
spec 32231 32246 32232
subst 32250 32252 32189 32270 32271
* 1 32183
+ 32235 32273
* 5 32185
+ 32238 32275
= 32276 1
+ 32183 32273
+ 32185 32275
= 32279 32229
= 32275 1
+ 52 32065
+ 4696 32067
= 32283 1
+ 1 32065
+ 5 32067
= 32286 8
refl 32285
law 32288
subst 32287 32065 31805 32074 32289
+ 1 32067
= 32283 32291
refl 32282
law 32293
subst 32292 52 1 4749 32294
subst 32284 32285 32246 32290 32295
spec 11037 20147 11039
subst 32281 32282 32246 32296 32297
refl 32278
law 32299
subst 32280 32273 32246 32298 32300
+ 1 32275
= 32276 32302
= 32238 1
+ 1600 32106
+ 1600 32108
= 32306 1
+ 51 32106
+ 51 32108
= 32309 246
refl 32308
law 32311
subst 32310 32106 20147 32134 32312
= 32306 32138
refl 32305
law 32315
subst 32314 1600 51 5236 32316
subst 32307 32308 32183 32313 32317
spec 5248 20147 5254
subst 32304 32305 32183 32318 32319
refl 32274
law 32321
subst 32303 32235 32183 32320 32322
subst 32277 32278 32247 32301 32323
spec 5271 32183 9242
subst 32245 32274 32247 32324 32325
subst 32245 32247 32189 32272 32326
refl 32242
law 32328
subst 32244 32236 32189 32327 32329
+ 1 32239
= 32240 32331
refl 32237
law 32333
subst 32332 32235 32183 32320 32334
subst 32241 32242 32190 32330 32335
* 12016 1
+ 55 5269
= 32337 32338
spec 5272 246 5273
spec 32339 32183 32340
subst 32187 32237 32190 32336 32341
subst 32187 32190 31812 32234 32342
* 208 1
s 32344
* 5156 32345
* 12016 31802
= 32347 32337
= 31802 1
+ 20147 51
+ 31991 51
= 32351 1
+ 1 20214
spec 10353 18957 10355
+ 1 20259
+ 5 20261
= 32356 8
refl 32355
law 32358
subst 32357 20259 20214 20260 32359
spec 32023 51 32024
subst 32352 32355 32353 32360 32361
subst 32352 32353 32183 32354 32362
s 20147
= 1 32351
+ 20147 0
s 32366
+ 31991 0
s 32368
= 32369 208
add0 20147
law 32371
refl 32367
law 32373
subst 32370 32366 20147 32372 32374
addS 20147 0
law 32376
subst 32352 32367 32364 32375 32377
refl 32350
law 32379
subst 32365 32350 32364 32378 32380
= 31802 208
= 31801 1
* 246 1
* 5158 5
= 32385 1
+ 55 18957
+ 247 454
= 32388 20167
refl 32387
law 32390
subst 32389 55 1 17326 32391
spec 5271 1 9242
subst 32386 32387 20147 32392 32393
= 31801 64
refl 32344
law 32396
subst 32395 208 246 4971 32397
subst 32383 32384 20147 32394 32398
refl 32345
law 32400
subst 32382 32344 20147 32399 32401
subst 32349 32364 32350 32381 32402
subst 32349 32350 32183 32363 32403
refl 32346
law 32405
subst 32348 32345 32183 32404 32406
* 1 31802
= 31803 32408
* 12005 32345
refl 32410
law 32411
subst 32409 12005 5156 12093 32412
subst 31804 32346 32184 32407 32413
subst 31804 32184 31812 32343 32414
subst 31804 31812 31814 32182 32415
subst 31800 208 5 24821 32416
mp 31794 31795 32417
intro 32418
mp 31791 3291 32419
intro 32420
gen 32421
mp 211 24814 32422
intro 32423
dne 32424
intro 32425
gen 32426
mp 462 31785 32427
intro 32428
spec 213 1 3291
mp 207 32430 24676
intro 32431
gen 32432
mp 453 32429 32433
intro 32434
imp 440 89
all 32436
= 27511 17
imp 32438 89
all 32439
imp 32440 89
imp 32441 89
imp 726 32442
imp 32443 89
imp 32444 89
all 32445
imp 32446 89
spec 430 9292 3291
spec 32447 17 32448
imp 734 89
all 32450
imp 32451 89
spec 32450 1 3291
imp 27518 734
* 496 1
+ 32455 5
= 32456 281
imp 32457 89
all 32458
imp 32459 89
imp 32460 89
imp 25082 32461
imp 32462 89
imp 32463 25091
all 32464
= 433 629
imp 32466 89
all 32467
imp 32468 89
imp 32469 89
imp 271 32470
imp 32471 89
= 629 273
imp 32473 89
all 32474
imp 32475 89
imp 32476 89
imp 271 32477
imp 32478 89
imp 32472 32479
all 32480
all 32481
spec 444 127 3291
spec 32482 17 32483
spec 32465 5 32484
spec 32454 1 32485
mp 440 32486 3291
mp 280 32453 32487
intro 32488
mp 32452 3291 32489
intro 32490
gen 32491
mp 32437 32449 32492
intro 32493
dne 32494
gen 32495
gen 32496
gen 32497
mp 451 32435 32498
intro 32499
mp 439 3291 27657
intro 32501
dne 32502
mp 271 3291 32503
mp 437 3291 3291
intro 32505
intro 32506
mp 439 3291 32507
intro 32508
dne 32509
spec 575 1 3291
= 1 27670
subst 32512 433 142 3291 27678
subst 21764 433 273 27679 32513
mp 274 32511 32514
intro 32515
mp 577 3291 32516
intro 32517
gen 32518
mp 436 32510 32519
intro 32520
dne 32521
mp 277 32504 32522
intro 32523
intro 32524
gen 32525
gen 32526
gen 32527
gen 32528
mp 445 32500 32529
intro 32530
= 419 183
imp 32532 89
all 32533
imp 32534 89
imp 32535 89
imp 417 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
imp 429 32541
all 32542
= 24822 0
imp 32544 89
all 32545
imp 32546 89
imp 32547 89
imp 5851 32548
imp 32549 89
imp 32550 89
all 32551
imp 32552 89
ind 429
+ 58 0
= 32555 0
imp 32556 89
all 32557
imp 32558 89
imp 32559 89
imp 350 32560
imp 32561 89
spec 32551 0 3291
mp 350 3291 31114
* 208 0
+ 32565 0
= 32566 0
spec 32557 0 3291
* 6 0
+ 32569 0
= 32570 1
mul0 208
law 32572
add0 32565
law 32574
subst 32571 32565 0 32573 32575
mp 32567 32568 32576
intro 32577
mp 32559 32564 32578
intro 32579
mp 32562 32563 32580
intro 32581
mp 32553 32554 32582
+ 681 5
= 32584 413
imp 32585 89
all 32586
imp 32587 89
imp 32588 89
imp 15166 32589
imp 32590 89
imp 32591 89
all 32592
imp 32593 89
mp 423 3291 3291
intro 32595
intro 32596
mp 425 3291 32597
intro 32598
dne 32599
+ 27710 5
= 32601 671
imp 32602 89
all 32603
imp 32604 89
imp 32605 89
imp 24848 32606
imp 32607 89
imp 32608 89
all 32609
imp 32610 89
= 6 413
imp 32612 89
= 12447 671
imp 32614 89
all 32615
imp 32616 89
+ 681 183
= 32618 413
imp 32619 89
all 32620
imp 32621 89
imp 32622 89
imp 32617 32623
imp 32624 89
spec 32609 6 3291
imp 8542 89
imp 32627 12472
imp 5879 32628
spec 225 6 3291
spec 32629 413 32630
mp 26872 32631 3291
mp 32613 32632 3291
mp 32617 3291 32633
+ 418 6
= 32635 183
spec 32620 1 3291
+ 678 183
= 32638 1
s 419
s 27700
= 32641 208
refl 32640
law 32643
subst 32642 419 17 3291 32644
addS 418 5
law 32646
subst 32639 32640 183 32645 32647
mp 32636 32637 32648
intro 32649
mp 32622 32634 32650
intro 32651
mp 32625 32626 32652
intro 32653
mp 32611 3291 32654
intro 32655
+ 681 0
= 32657 413
imp 32658 89
all 32659
imp 32660 89
imp 32661 89
imp 21314 32662
imp 32663 89
spec 32609 0 3291
spec 350 127 3291
mp 21314 3291 32666
* 413 208
+ 32668 0
= 32669 183
spec 32659 208 3291
+ 28117 0
= 32672 1
+ 418 413
= 27964 1
+ 64 1
+ 64 183
= 32676 32677
= 1 671
subst 8509 6 413 3291 8511
refl 413
law 32681
subst 32679 413 6 32680 32682
+ 58 6
refl 32684
law 32685
subst 32678 6 413 32683 32686
subst 32675 32635 183 32648 32687
mulS 413 1
law 32689
add0 32668
law 32691
subst 32673 32668 32674 32690 32692
subst 32673 32674 183 32688 32693
mp 32670 32671 32694
intro 32695
mp 32661 32667 32696
intro 32697
mp 32664 32665 32698
intro 32699
mp 32611 3291 32700
intro 32701
mp 32613 32656 32702
intro 32703
dne 32704
mp 32611 3291 32705
intro 32706
gen 32707
mp 422 32600 32708
intro 32709
dne 32710
intro 32711
mp 425 3291 27856
intro 32713
dne 32714
mp 417 32712 32715
mp 32594 3291 32716
intro 32717
gen 32718
mp 428 3291 32719
intro 32720
dne 32721
intro 32722
gen 32723
mp 32543 32583 32724
gen 32725
mp 431 32531 32726
intro 32727
imp 20079 398
imp 359 32729
all 32730
imp 32731 402
imp 32732 89
imp 32733 89
imp 359 32734
imp 32735 89
imp 32736 89
all 32737
imp 32738 89
imp 410 32739
all 32740
imp 1108 398
imp 359 32742
all 32743
imp 32744 215
imp 32745 89
imp 32746 89
imp 359 32747
imp 32748 89
imp 32749 89
all 32750
imp 32751 89
ind 410
= 59 183
imp 32754 89
all 32755
imp 32756 89
imp 1108 32757
imp 359 32758
all 32759
imp 117 89
imp 32760 32761
imp 32762 89
imp 32763 89
imp 350 32764
imp 32765 89
spec 32750 208 3291
= 246 0
imp 32768 89
all 32769
imp 32770 89
spec 196 0 3291
spec 4936 1 4937
spec 4935 0 32773
mp 359 32774 3291
mp 1108 32775 3291
mp 32771 32772 32776
intro 32777
dne 32778
intro 32779
intro 32780
gen 32781
mp 32760 3291 32782
mp 117 32783 12580
intro 32784
mp 32763 32564 32785
intro 32786
mp 32766 32767 32787
intro 32788
mp 32752 32753 32789
= 8 671
imp 32791 89
all 32792
imp 32793 89
imp 32794 398
imp 359 32795
all 32796
imp 32797 19243
imp 32798 89
imp 32799 89
imp 359 32800
imp 32801 89
imp 32802 89
all 32803
imp 32804 89
* 5 183
= 246 32806
imp 32807 89
all 32808
imp 32809 89
* 17 413
= 59 32811
imp 32812 89
all 32813
imp 32814 89
imp 20079 32815
imp 359 32816
all 32817
= 128 32806
imp 32819 89
all 32820
imp 32821 89
imp 32822 89
imp 32818 32823
imp 32824 89
imp 32825 89
imp 32810 32826
imp 32827 89
spec 32803 20206 3291
spec 366 1 3291
spec 365 6 32830
mp 359 32831 3291
spec 350 5 3291
mp 24695 32832 32833
mp 32810 3291 32834
imp 8509 89
spec 14407 183 14409
imp 478 289
imp 359 32838
spec 32839 1 3291
mp 359 32840 3291
spec 381 17 15167
spec 224 183 20386
mp 20079 32843 3291
mp 32836 32844 3291
mp 417 32842 32845
mp 394 32841 32846
mp 398 32837 32847
mp 32815 3291 32848
intro 32849
= 64 32806
spec 32813 5 3291
= 6849 32811
subst 1080 1 183 3291 3790
* 1 413
= 418 32855
spec 66 183 3291
spec 32856 5 32857
subst 32853 183 1 32854 32858
mp 32851 32852 32859
intro 32860
mp 32815 3291 32861
intro 32862
mp 32836 32850 32863
intro 32864
dne 32865
intro 32866
intro 32867
gen 32868
mp 32818 3291 32869
= 8 32806
imp 32871 89
all 32872
imp 32873 89
spec 23505 1 23506
spec 22975 20206 32875
mp 136 32876 3291
spec 389 1 3291
spec 388 6 32878
mp 24695 32879 32833
mp 32874 32877 32880
mp 32822 32870 32881
intro 32882
mp 32825 32835 32883
intro 32884
mp 32828 32829 32885
intro 32886
intro 32887
mp 136 3291 3291
intro 32889
intro 32890
mp 403 3291 32891
intro 32892
dne 32893
mp 136 32888 32894
intro 32895
mp 401 3291 3291
intro 32897
intro 32898
mp 403 3291 32899
intro 32900
dne 32901
mp 401 32896 32902
intro 32903
mp 404 3291 3291
intro 32905
intro 32906
mp 406 3291 32907
intro 32908
dne 32909
mp 404 32904 32910
intro 32911
mp 406 3291 26838
intro 32913
dne 32914
mp 359 32912 32915
intro 32916
mp 407 32917 3291
mp 32805 3291 32918
intro 32919
gen 32920
mp 409 3291 32921
intro 32922
dne 32923
intro 32924
gen 32925
mp 32741 32790 32926
gen 32927
mp 412 32728 32928
intro 32929
+ 14422 1
= 32931 69
imp 32932 89
all 32933
imp 32934 89
= 25 14422
imp 32936 89
all 32937
imp 32938 89
= 128 4762
imp 32940 89
all 32941
imp 32942 89
+ 4762 1
= 32944 5
imp 32945 89
all 32946
imp 32947 89
imp 32948 136
imp 32943 32949
spec 22976 4696 22977
spec 32950 59 32951
= 5 4696
spec 28208 4696 28209
= 1 14422
refl 4696
law 32956
subst 32955 4696 5 4697 32957
mp 32953 32954 32958
mp 32939 32952 32959
= 32944 163
imp 32961 89
all 32962
imp 32963 89
imp 359 32964
imp 15055 32965
= 162 1145
imp 32967 89
all 32968
imp 32969 89
imp 123 32970
imp 19310 32971
all 32972
spec 19237 5 19238
spec 32973 51 32974
spec 32966 1 32975
mp 15051 32976 15077
mp 359 32977 3291
mp 32935 32960 32978
intro 32979
gen 32980
gen 32981
mp 390 32930 32982
intro 32983
+ 8546 1
= 32985 4952
imp 32986 89
all 32987
imp 32988 89
= 10082 18
imp 32990 89
all 32991
imp 32992 89
imp 32993 17571
all 32994
spec 181 5 3291
spec 32995 1 32996
spec 179 51 32997
= 184 4952
imp 32999 89
all 33000
imp 33001 89
= 32985 183
imp 33003 89
all 33004
imp 33005 89
+ 10033 1
= 33007 413
imp 33008 89
all 33009
imp 33010 89
= 33007 5
imp 33012 89
all 33013
imp 33014 89
imp 5879 33015
imp 33011 33016
+ 10069 1
= 33018 17
imp 33019 89
all 33020
imp 33021 89
= 33018 5
imp 33023 89
all 33024
imp 33025 89
imp 123 33026
imp 33022 33027
all 33028
spec 140 4952 3291
spec 33029 6 33030
spec 33017 3974 33031
= 4952 6
imp 8548 33015
spec 125 4952 3291
spec 33034 6 33035
subst 8509 6 5158 8563 8511
subst 8548 5158 6 33037 8545
mp 33033 33036 33038
mp 33006 33032 33039
= 7 4952
imp 33041 89
all 33042
imp 33043 89
spec 19077 3974 19078
mp 188 33045 3291
= 208 3974
spec 11495 3974 11496
subst 4953 3974 246 4951 4969
subst 4925 246 3974 33049 4971
mp 33047 33048 33050
mp 33044 33046 33051
mp 33002 33040 33052
mp 32989 32998 33053
intro 33054
gen 33055
gen 33056
mp 383 32984 33057
intro 33058
= 1147 463
imp 33060 89
all 33061
imp 33062 89
* 127 64
= 33064 69
spec 33061 64 3291
* 142 6241
= 33067 1
* 368 5
* 1145 17
= 33070 6849
refl 33069
law 33072
subst 33071 368 17 3291 33073
= 1 33070
spec 14982 5 14983
subst 33075 33069 33064 33076 33073
subst 33068 33069 69 33074 33077
mp 33065 33066 33078
intro 33079
mp 33063 3291 33080
intro 33081
gen 33082
mp 371 3291 33083
intro 33084
dne 33085
intro 33086
gen 33087
gen 33088
gen 33089
mp 380 33059 33090
intro 33091
+ 1600 1
= 33093 69
imp 33094 89
all 33095
imp 33096 89
= 33093 5
imp 33098 89
all 33099
imp 33100 89
imp 33101 359
imp 1604 33102
spec 4936 1600 4937
spec 33103 59 33104
= 51 1600
imp 3301 359
spec 125 51 3291
spec 33107 1600 33108
mp 33106 33109 20311
mp 1604 33105 33110
= 33093 163
imp 33112 89
all 33113
imp 33114 89
imp 359 33115
imp 604 33116
= 28399 1145
imp 33118 89
all 33119
imp 33120 89
imp 123 33121
imp 474 33122
all 33123
spec 28414 5 28415
spec 33124 51 33125
spec 33117 1 33126
mp 355 33127 3291
mp 359 33128 3291
mp 33097 33111 33129
intro 33130
intro 33131
gen 33132
gen 33133
mp 367 33092 33134
intro 33135
gen 24701
mp 351 33136 33137
intro 33138
= 0 254
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
imp 252 33144
imp 33145 89
= 0 304
imp 33147 89
all 33148
imp 33149 89
imp 33150 89
imp 302 33151
imp 33152 89
imp 2518 33153
imp 2518 89
= 0 318
imp 33156 89
all 33157
imp 33158 89
imp 33159 89
imp 317 33160
imp 33161 89
imp 33155 33162
imp 33163 89
imp 33154 33164
imp 33165 89
imp 26900 33166
imp 265 33167
all 33168
all 33169
imp 33146 89
imp 33170 33171
imp 33172 89
imp 33173 89
imp 33146 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
spec 343 0 3291
* 51 0
s 33181
= 246 33182
imp 33183 89
all 33184
imp 33185 89
* 1 33182
+ 33187 0
= 0 33188
imp 33189 89
all 33190
imp 33191 89
imp 33192 89
imp 33186 33193
imp 33194 89
* 183 0
s 33196
= 7 33197
imp 33198 89
all 33199
imp 33200 89
* 1 33197
+ 33202 5
= 0 33203
imp 33204 89
all 33205
imp 33206 89
imp 33207 89
imp 33201 33208
imp 33209 89
* 296 0
s 33211
= 295 33212
imp 33213 89
all 33214
imp 33215 89
* 1 33212
+ 33217 6
= 0 33218
imp 33219 89
all 33220
imp 33221 89
imp 33222 89
imp 33216 33223
imp 33224 89
imp 897 33225
= 7 33212
imp 33227 89
all 33228
imp 33229 89
+ 33217 5
= 0 33231
imp 33232 89
all 33233
imp 33234 89
imp 33235 89
imp 33230 33236
imp 33237 89
imp 898 33238
imp 33239 89
imp 33226 33240
imp 33241 89
imp 33210 33242
imp 265 33243
all 33244
all 33245
imp 33195 89
imp 33246 33247
imp 33248 89
imp 33249 89
imp 33195 33250
imp 33251 89
spec 33177 0 3291
= 3985 33182
spec 33184 0 3291
= 1 33182
= 33182 208
mul0 51
law 33258
refl 33182
law 33260
subst 33257 33181 0 33259 33261
subst 33256 33182 51 33262 33261
subst 20307 51 33182 33263 3989
mp 33254 33255 33264
intro 33265
mp 33186 3291 33266
* 0 33182
+ 33268 0
= 0 33269
spec 33190 0 3291
= 1 33269
= 33269 1
= 33269 4955
= 33268 1
* 0 51
spec 49 51 3291
= 33268 48
refl 33268
law 33279
subst 33278 33182 51 33262 33280
subst 33275 33276 0 33277 33281
refl 33269
law 33283
subst 33274 33268 0 33282 33284
subst 33273 4542 0 4547 33285
subst 33272 33269 0 33286 33284
mp 33270 33271 33287
intro 33288
mp 33192 33267 33289
intro 33290
mp 33195 3291 33291
mp 33246 3291 26923
mp 33195 33293 33291
intro 33294
mp 33249 33292 33295
intro 33296
mp 33252 33253 33297
intro 33298
mp 33179 33180 33299
intro 33300
gen 33301
mp 346 33139 33302
intro 33303
= 236 235
= 235 14845
imp 33306 15218
imp 17479 33307
= 14845 236
imp 33309 1188
imp 17571 33310
all 33311
spec 241 5 3291
spec 33312 17 33313
spec 33308 1 33314
mp 490 33315 19247
= 1 10966
refl 235
law 33318
subst 33317 235 236 3291 33319
mp 33305 33316 33320
subst 1060 5 17 33321 3821
mp 37 3291 33322
intro 33323
= 14845 235
imp 33325 16451
imp 147 33326
* 142 208
= 33328 236
imp 33329 21786
imp 17504 33330
all 33331
spec 241 17 3291
spec 33332 5 33333
spec 33327 1 33334
mp 132 33335 3291
mp 237 33336 3291
mp 37 3291 33337
intro 33338
mp 19242 33324 33339
intro 33340
dne 33341
intro 33342
gen 33343
gen 33344
gen 33345
mp 245 33304 33346
intro 33347
= 20206 0
= 142 143
= 1 19863
refl 9694
law 33352
subst 33351 9694 127 19867 33353
subst 33350 0 1 3934 33354
subst 5814 128 17 3291 33355
intro 33356
= 32676 0
= 11099 0
imp 33359 206
spec 233 64 3291
spec 33360 1 33361
+ 6241 5
= 33363 1
= 1 32806
mulS 1 5
law 33366
refl 20206
law 33368
subst 33365 20206 32676 33367 33369
subst 33364 20206 0 3291 33370
mp 33358 33362 33371
mp 206 33357 33372
intro 33373
+ 10966 20206
+ 10966 0
= 33375 33376
+ 1 32806
= 33378 4955
= 32806 0
imp 33379 33380
+ 1 32811
= 33382 13
= 32811 5
imp 33383 33384
all 33385
spec 46 20206 3291
spec 33386 0 33387
spec 33381 10966 33388
* 142 183
+ 33390 32806
= 33391 1
* 128 6
* 10081 183
= 33394 1
* 17 6
* 127 183
= 33397 1
+ 33390 0
= 1 33399
add0 10966
law 33401
refl 33376
law 33403
subst 33400 33376 10966 33402 33404
= 1 33390
refl 10966
law 33407
subst 33406 10966 33396 3291 33408
subst 33398 10966 33376 33405 33409
= 33394 10968
refl 33393
law 33412
subst 33411 128 17 3291 33413
subst 33395 33396 33376 33410 33414
+ 9224 127
+ 64 33416
+ 1 33417
= 1 33394
* 8522 5158
* 10348 8518
= 33421 1
+ 10984 33416
+ 10986 1
= 33424 11100
spec 22 64 10366
spec 33425 33416 33426
* 127 5158
+ 11019 33428
* 142 8518
+ 11022 33430
= 33431 1
+ 10984 33428
+ 10986 33430
= 33434 33424
= 33430 1
spec 10324 9224 10325
+ 4762 163
+ 14450 161
= 33439 1
+ 127 163
+ 142 161
= 33442 143
refl 33441
law 33444
subst 33443 163 9224 12101 33445
= 33439 19847
spec 53 127 3291
refl 33438
law 33449
subst 33447 4762 127 33448 33450
subst 33440 33441 9225 33446 33451
* 142 246
+ 14450 1147
= 33453 33454
spec 31412 51 31413
spec 33455 5 33456
subst 33436 33438 9225 33452 33457
subst 33436 9225 33416 33437 33458
refl 33433
law 33460
subst 33435 33428 33416 33459 33461
+ 1 33430
= 33431 33463
refl 33429
law 33465
subst 33464 11019 10984 11041 33466
subst 33432 33433 33423 33462 33467
* 10348 1
+ 59 1147
= 33469 33470
spec 79 127 28908
spec 33471 5158 33472
subst 33422 33429 33423 33468 33473
subst 33422 33423 33418 33427 33474
* 8522 6
* 10348 183
= 33477 33469
refl 33476
law 33479
subst 33478 6 5158 8563 33480
subst 33411 128 8522 10326 33413
subst 33395 33476 33420 33481 33482
subst 33395 33420 33418 33475 33483
subst 33419 33393 33418 33484 33413
+ 33416 10984
+ 2265 142
+ 33487 10986
= 33488 1
+ 64 127
+ 1 33490
+ 9224 33491
+ 6241 142
+ 5 33493
+ 2265 33494
= 33495 1
+ 9224 33490
+ 1 33497
+ 2265 33493
+ 5 33499
= 33500 8
+ 2265 11099
+ 6241 12029
= 33502 33503
spec 12044 64 12045
spec 33504 127 33505
refl 33498
law 33507
subst 33501 33497 33417 33506 33508
spec 12044 1 12045
spec 30643 33490 33510
subst 33496 33498 33418 33509 33511
+ 127 10984
+ 9224 33513
+ 142 10986
+ 2265 33515
= 33516 12029
= 33515 1
+ 127 64
+ 1 33519
+ 142 6241
+ 5 33521
= 33522 8
spec 10324 64 10325
refl 33520
law 33525
subst 33523 33519 33490 33524 33526
spec 10064 64 29215
subst 33518 33520 33491 33527 33528
refl 33514
law 33530
subst 33517 33513 33491 33529 33531
+ 33487 1
+ 2265 143
= 33533 33534
+ 2911 5
+ 33536 1
= 33537 12040
all 33538
spec 23 9224 3291
spec 33539 127 33540
spec 33535 10984 33541
subst 33489 33514 33492 33532 33542
subst 33489 33492 33418 33512 33543
+ 33416 20206
+ 33487 32806
= 33546 33533
= 32806 1
= 32806 59
subst 33549 6 5158 8563 33369
subst 33548 11019 10984 11041 33550
refl 33545
law 33552
subst 33547 20206 10984 33551 33553
= 33391 33378
= 33390 1
= 33390 1147
subst 33557 6 5158 8563 33408
subst 33556 33428 33416 33459 33558
refl 33375
law 33560
subst 33555 10966 33416 33559 33561
subst 33392 33545 33486 33554 33562
subst 33392 33486 33418 33544 33563
subst 33392 33418 33393 33485 33564
subst 33392 33393 33376 33415 33565
mp 33377 33389 33566
mp 33349 33374 33567
mp 16451 3291 33568
intro 33569
gen 33570
mp 131 3291 33571
intro 33572
dne 33573
intro 33574
intro 33575
gen 33576
gen 33577
gen 33578
mp 242 33348 33579
intro 33580
= 14014 0
= 208 0
imp 33582 33583
imp 232 33584
all 33585
= 4955 0
imp 33587 18227
ind 232
mp 33588 33589 18240
= 9 0
nz 8
law 33592
addS 5 1
law 33594
subst 14016 14014 9 33595 14020
subst 14013 14014 0 3291 33596
mp 33591 33593 33597
intro 33598
dne 33599
intro 33600
intro 33601
gen 33602
mp 33586 33590 33603
gen 33604
mp 234 33581 33605
intro 33606
spec 16869 1 16870
spec 5881 5 33608
spec 25657 1 25658
mp 123 33610 3291
mp 202 33611 3291
mp 201 33609 33612
mp 219 33613 3291
mp 19529 19530 33614
intro 33615
dne 33616
intro 33617
intro 33618
gen 33619
gen 33620
mp 230 33607 33621
intro 33622
mp 207 32430 3291
spec 1674 1 3291
+ 671 5
= 33626 1
= 1 148
refl 150
law 33629
subst 33628 150 17 3291 33630
subst 1041 17 150 33631 10863
= 33626 143
+ 10004 1
+ 10057 5
= 33635 1
+ 10057 1
= 33637 10331
spec 5162 127 5163
spec 33638 1 33639
subst 33636 10060 10315 10329 33640
= 33626 13
refl 775
law 33643
subst 33642 413 10004 19877 33644
subst 33627 33634 10315 33641 33645
subst 33627 10315 10312 10346 33646
subst 33633 208 5 24821 33647
subst 33627 150 17 33632 33648
mp 5872 33625 33649
intro 33650
mp 1676 3291 33651
intro 33652
gen 33653
mp 211 33624 33654
intro 33655
dne 33656
mp 5875 3291 33657
intro 33658
= 127 128
subst 33660 0 1 3934 9700
subst 3546 25 5 3291 33661
mp 37 3291 33662
intro 33663
dne 33664
mp 5875 3291 33665
intro 33666
mp 207 33659 33667
intro 33668
dne 33669
mp 5875 3291 33670
intro 33671
gen 33672
mp 122 3291 33673
intro 33674
dne 33675
intro 33676
intro 33677
gen 33678
gen 33679
mp 226 33623 33680
intro 33681
= 8 183
imp 33683 89
all 33684
imp 33685 89
imp 1536 33686
all 33687
imp 221 33688
all 33689
imp 112 89
imp 33691 1108
all 33692
ind 221
mp 112 3291 3901
intro 33695
dne 33696
intro 33697
gen 33698
mp 33693 33694 33699
spec 189 17 12578
spec 19244 1 3291
imp 745 23916
spec 190 17 3291
spec 33703 1 33704
mp 136 33705 3291
subst 16866 208 5 24821 33706
mp 5875 3291 33707
intro 33708
mp 402 33702 33709
mp 394 33701 33710
subst 32794 208 5 24821 33711
mp 15086 3291 33712
intro 33713
gen 33714
mp 211 33624 33715
intro 33716
dne 33717
mp 33686 3291 33718
intro 33719
spec 112 6 3291
subst 20079 0 1 3934 33721
mp 33686 3291 33722
intro 33723
mp 207 33720 33724
intro 33725
dne 33726
intro 33727
gen 33728
intro 33729
gen 33730
mp 33690 33700 33731
mp 222 33682 33732
intro 33733
imp 33583 89
= 6 208
imp 33736 89
all 33737
imp 33738 89
imp 33735 33739
imp 213 33740
all 33741
imp 18227 89
= 0 208
imp 33744 89
all 33745
imp 33746 89
imp 33743 33747
ind 213
mp 18227 3291 3941
intro 33750
dne 33751
intro 33752
mp 33748 33749 33753
= 208 208
spec 33737 1 3291
refl 208
law 33757
mp 33755 33756 33758
intro 33759
intro 33760
intro 33761
gen 33762
mp 33742 33754 33763
mp 214 33734 33764
intro 33765
mp 201 33609 3291
spec 125 1 3291
spec 124 5 33768
mp 1080 33769 22294
mp 219 33767 33770
mp 19529 19530 33771
intro 33772
intro 33773
gen 33774
gen 33775
mp 205 33766 33776
intro 33777
nz 1
law 33779
= 14014 4957
= 11155 4955
imp 33782 12491
+ 1 183
= 33784 13
= 183 5
imp 33785 33786
all 33787
spec 46 208 3291
spec 33788 0 33789
spec 33783 5 33790
subst 31121 5 4957 9704 3291
subst 14017 11088 7 31131 14022
subst 14017 7 4957 33792 33793
mp 33781 33791 33794
mp 33583 33780 33795
mp 89 3291 33796
intro 33797
gen 33798
mp 194 3291 33799
intro 33800
dne 33801
intro 33802
gen 33803
mp 197 33778 33804
intro 33805
spec 19073 1 3291
+ 413 5
= 33808 208
subst 1060 5 25 17926 3821
= 33808 1
+ 51 42
s 25
s 150
= 1 33814
= 33814 1
+ 42 51
+ 1292 51
= 33818 1
+ 1 8518
spec 10353 17 10355
+ 1 8546
+ 5 10033
= 33823 8
refl 33822
law 33825
subst 33824 8546 8518 10032 33826
= 22921 11002
spec 22 17 10366
spec 33828 51 33829
subst 33819 33822 33820 33827 33830
subst 33819 33820 33812 33821 33831
s 42
= 1 33818
+ 42 0
s 33835
+ 1292 0
s 33837
= 33838 208
add0 42
law 33840
refl 33836
law 33842
subst 33839 33835 42 33841 33843
addS 42 0
law 33845
subst 33819 33836 33833 33844 33846
refl 33817
law 33848
subst 33834 33817 33833 33847 33849
= 33814 208
refl 33813
law 33852
subst 33851 25 42 22501 33853
subst 33816 33833 33817 33850 33854
subst 33816 33817 33812 33832 33855
subst 33815 33813 33812 33856 33853
+ 10004 5
= 33858 1
+ 51 150
= 33860 246
refl 11013
law 33862
subst 33861 25 42 22501 33863
= 33634 10060
spec 5162 17 5163
spec 33865 1 33866
subst 33859 11013 33812 33864 33867
= 33808 13
refl 184
law 33870
subst 33869 183 8518 10047 33871
subst 33811 11012 33812 33868 33872
subst 33811 33812 33813 33857 33873
subst 33809 25 5 33810 33874
mp 185 33807 33875
intro 33876
mp 19075 3291 33877
intro 33878
gen 33879
mp 122 3291 33880
intro 33881
dne 33882
intro 33883
gen 33884
gen 33885
mp 191 33806 33886
intro 33887
spec 145 1 3291
+ 128 5
= 33890 18
= 10082 128
= 10081 127
imp 33892 33893
= 23036 8
= 17886 5
imp 33895 33896
all 33897
spec 40 128 3291
spec 33898 17 33899
spec 33894 5 33900
+ 10081 17
= 33902 1
+ 1 1292
+ 148 5
= 1 33905
= 33905 1
+ 1230 5
= 33908 1
+ 5 8522
spec 32 127 11006
+ 17 10081
= 33912 25
refl 11002
law 33914
subst 33913 128 8522 10326 33915
+ 17 143
= 22930 33917
spec 20851 127 20852
spec 33918 1 33919
subst 33909 11002 33910 33916 33920
subst 33909 33910 33904 33911 33921
= 33905 13
refl 174
law 33924
subst 33923 150 1292 22785 33925
subst 33907 22921 33904 33922 33926
subst 33906 174 33904 33927 33925
+ 8522 5
+ 10348 17
= 33930 1
+ 1 150
+ 5 148
= 33933 8
refl 33932
law 33935
subst 33934 150 1292 22785 33936
spec 10365 5 10367
subst 33931 33932 33904 33937 33938
= 33902 42
refl 33890
law 33941
subst 33940 128 8522 10326 33942
subst 33903 33929 33904 33939 33943
subst 33903 33904 174 33928 33944
subst 33903 174 18 3291 33945
mp 33891 33901 33946
mp 129 33889 33947
intro 33948
mp 147 3291 33949
intro 33950
gen 33951
mp 177 3291 33952
intro 33953
dne 33954
intro 33955
gen 33956
gen 33957
gen 33958
mp 182 33888 33959
intro 33960
= 19778 161
imp 33962 89
all 33963
imp 33964 89
= 19790 7454
imp 33966 89
all 33967
imp 33968 89
+ 9224 1147
+ 7454 33970
= 33971 161
spec 33967 33970 3291
+ 2265 64
+ 6760 33974
= 33975 8506
= 1 23044
refl 586
law 33978
subst 33977 586 142 3291 33979
subst 4857 142 586 33980 8514
* 23044 5
+ 2265 33982
+ 6760 33983
* 23044 1
= 33984 33985
= 1 10081
subst 33987 128 17 3291 10154
subst 1041 17 128 33988 10863
= 33984 1
+ 9224 2911
+ 5815 33991
+ 64 33992
* 586 128
* 23044 10081
= 1 33995
= 33995 1
* 22838 8522
+ 17 281
* 33999 10348
= 34000 1
+ 64 9224
+ 5815 2911
+ 34002 34003
+ 6241 2265
+ 15998 6748
+ 34005 34006
= 34007 1
+ 9224 34003
+ 64 34009
+ 2265 34006
+ 6241 34011
= 34012 11099
+ 2265 23326
+ 15998 12029
= 34014 34015
spec 12044 5815 12045
spec 34016 2911 34017
refl 34010
law 34019
subst 34013 34009 33992 34018 34020
+ 34005 1
= 34022 33503
spec 11143 9224 11144
spec 34023 34003 34024
subst 34008 34010 33993 34021 34025
* 5 8522
* 479 8522
+ 34027 34028
* 17 10348
* 281 10348
+ 34030 34031
= 34032 1
+ 34002 34028
+ 34005 34031
= 34035 34022
= 34031 1
+ 1234 7454
+ 1389 6760
= 34039 1
+ 5815 7454
+ 15998 6760
= 34042 23326
refl 34041
law 34044
subst 34043 7454 2911 7457 34045
+ 1 6760
= 34039 34047
refl 34038
law 34049
subst 34048 1234 5815 7519 34050
subst 34040 34041 34003 34046 34051
spec 24528 1 24529
spec 10589 127 34053
subst 34037 34038 34003 34052 34054
refl 34034
law 34056
subst 34036 34028 34003 34055 34057
+ 1 34031
= 34032 34059
= 34030 1
+ 59 9224
+ 69 2265
= 34063 12030
refl 34062
law 34065
subst 34064 59 64 6852 34066
spec 18397 1 18398
spec 72 127 34068
subst 34061 34062 34002 34067 34069
refl 34029
law 34071
subst 34060 34027 34002 34070 34072
subst 34033 34034 34004 34058 34073
* 33999 1
+ 70 1391
= 34075 34076
* 150 1
+ 368 59
= 34078 34079
all 34080
spec 80 5 3291
spec 34081 479 34082
spec 34077 8522 34083
subst 34001 34029 34004 34074 34084
subst 34001 34004 33993 34026 34085
* 22838 128
* 33999 10081
= 34088 34075
refl 34087
law 34090
subst 34089 128 8522 10326 34091
* 1 10081
= 33995 34093
spec 22570 5 22571
refl 33994
law 34096
subst 34094 586 22838 34095 34097
subst 33997 34087 33998 34092 34098
subst 33997 33998 33993 34086 34099
subst 33996 33994 33993 34100 34097
+ 5815 9224
+ 64 34102
+ 2911 34103
+ 15998 2265
+ 6241 34105
+ 6748 34106
= 34107 1
+ 2911 34102
+ 64 34109
+ 6748 34105
+ 6241 34111
= 34112 11099
= 34111 1
+ 2911 9224
+ 5815 34115
+ 6748 2265
+ 15998 34117
= 34118 23326
+ 6748 1
+ 1 6748
= 34120 34121
spec 15 2911 3291
spec 34122 9224 34123
refl 34116
law 34125
subst 34119 34115 33991 34124 34126
+ 6748 23326
+ 15998 34120
= 34128 34129
+ 2900 8
+ 2900 1
+ 5 34132
= 34131 34133
all 34134
spec 34 2911 3291
spec 34135 5815 34136
spec 34130 9224 34137
subst 34114 34116 33992 34127 34138
refl 34110
law 34140
subst 34113 34109 33992 34139 34141
+ 6748 11099
+ 6241 34120
= 34143 34144
spec 34135 64 34136
spec 34145 34102 34146
subst 34108 34110 33993 34142 34147
* 586 1
+ 9224 34149
+ 2911 34150
+ 6748 33983
= 34152 34120
= 33983 1
+ 64 5815
+ 9224 34155
+ 6241 15998
+ 2265 34157
= 34158 1
+ 9224 5815
+ 64 34160
+ 2265 15998
+ 6241 34162
= 34163 11099
spec 12031 5815 12032
refl 34161
law 34166
subst 34164 34160 34102 34165 34167
spec 33504 5815 33505
subst 34159 34161 34103 34168 34169
= 33983 12029
= 33982 1
* 22838 1
* 33999 5
= 34174 1
+ 59 1234
+ 69 1389
= 34177 1
+ 64 1234
+ 6241 1389
= 34180 11099
refl 34179
law 34182
subst 34181 1234 5815 7519 34183
= 34177 24499
refl 34176
law 34186
subst 34185 59 64 6852 34187
subst 34178 34179 34155 34184 34188
spec 34077 1 34083
subst 34175 34176 34155 34189 34190
= 33982 64
refl 34149
law 34193
subst 34192 586 22838 34095 34194
subst 34172 34173 34155 34191 34195
refl 34150
law 34197
subst 34171 34149 34155 34196 34198
subst 34154 34156 34103 34170 34199
refl 34151
law 34201
subst 34153 34150 34103 34200 34202
+ 1 33983
= 33984 34204
+ 7454 34150
refl 34206
law 34207
subst 34205 7454 2911 7457 34208
subst 33990 34151 34104 34203 34209
subst 33990 34104 33993 34148 34210
subst 33990 33993 33994 34101 34211
subst 33986 128 17 33989 34212
subst 33976 586 142 33981 34213
mp 33972 33973 34214
intro 34215
mp 33969 3291 34216
intro 34217
gen 34218
mp 131 3291 34219
intro 34220
dne 34221
mp 33965 3291 34222
intro 34223
gen 34224
mp 146 3291 34225
intro 34226
dne 34227
intro 34228
intro 34229
gen 34230
gen 34231
gen 34232
gen 34233
mp 173 33961 34234
intro 34235
+ 2862 1
= 34237 148
imp 34238 89
all 34239
imp 34240 89
+ 2865 1
= 34242 2862
imp 34243 89
all 34244
imp 34245 89
+ 2862 8
= 34247 148
spec 34244 8 3291
+ 2865 18
= 34250 8522
= 34250 23045
= 34250 1
+ 5 10054
+ 1 34254
+ 586 128
+ 23044 10081
= 1 34257
= 34257 1
+ 22838 8522
+ 33999 10348
= 34261 1
+ 1 10054
+ 5 34263
spec 32 10054 11006
+ 479 8522
+ 5 34266
+ 281 10348
+ 17 34268
= 34269 25
= 34268 1
+ 1 2862
+ 5 2865
= 34273 8
spec 22570 127 22571
refl 34272
law 34276
subst 34274 2862 10054 34275 34277
+ 629 8
+ 5 16843
= 34279 34280
all 34281
spec 34 479 3291
spec 34282 1 34283
spec 10024 127 34284
subst 34271 34272 34263 34278 34285
refl 34267
law 34287
subst 34270 34266 34263 34286 34288
+ 33999 1
+ 17 10022
= 34290 34291
spec 20851 479 20852
spec 34292 8522 34293
subst 34262 34267 34264 34289 34294
subst 34262 34264 34255 34265 34295
+ 22838 128
+ 33999 10081
= 34298 34290
refl 34297
law 34300
subst 34299 128 8522 10326 34301
+ 1 10081
= 34257 34303
refl 34256
law 34305
subst 34304 586 22838 34095 34306
subst 34259 34297 34260 34302 34307
subst 34259 34260 34255 34296 34308
subst 34258 34256 34255 34309 34306
+ 10054 13
+ 23293 8725
= 34312 1
+ 1 22838
+ 127 34314
+ 5 33999
+ 142 34316
= 34317 1
+ 127 22838
+ 1 34319
+ 142 33999
+ 5 34321
= 34322 8
+ 142 25
= 34324 33917
spec 10336 5 10337
spec 34325 479 34326
refl 34320
law 34328
subst 34323 34319 34254 34327 34329
spec 10064 22838 29215
subst 34318 34320 34255 34330 34331
+ 479 13
+ 127 34333
+ 281 8725
+ 142 34335
= 34336 143
= 34335 1
+ 1 586
+ 5 23044
= 34340 8
refl 34339
law 34342
subst 34341 586 22838 34095 34343
spec 10024 5 34284
subst 34338 34339 34314 34344 34345
refl 34334
law 34347
subst 34337 34333 34314 34346 34348
+ 23293 1
+ 142 10022
= 34350 34351
= 24291 10333
all 34353
spec 23 127 3291
spec 34354 479 34355
spec 34352 13 34356
subst 34313 34334 34315 34349 34357
subst 34313 34315 34255 34332 34358
+ 10054 8
+ 23293 18
= 34361 34350
refl 34360
law 34363
subst 34362 8 13 11125 34364
+ 1 18
= 34250 34366
refl 34247
law 34368
subst 34367 2862 10054 34275 34369
subst 34253 34360 34311 34365 34370
subst 34253 34311 34255 34359 34371
subst 34253 34255 34256 34310 34372
subst 34252 128 17 33989 34373
subst 34251 586 142 33981 34374
mp 34248 34249 34375
intro 34376
mp 34246 3291 34377
intro 34378
gen 34379
mp 131 3291 34380
intro 34381
dne 34382
mp 34241 3291 34383
intro 34384
gen 34385
mp 146 3291 34386
intro 34387
dne 34388
intro 34389
intro 34390
gen 34391
gen 34392
gen 34393
gen 34394
mp 160 34236 34395
intro 34396
= 10062 17
spec 19226 8 3291
+ 479 18
= 34400 1
= 34400 13
= 1 17886
subst 34403 10081 127 3291 26525
subst 2948 127 10081 34404 10971
+ 1 10348
+ 17886 5
= 1 34407
= 34407 1
+ 22942 5
= 34410 1
+ 5 10323
spec 32 142 11006
+ 17 586
= 34414 25
spec 10012 1 10013
refl 10063
law 34417
subst 34415 143 10323 34416 34418
+ 17 10010
= 22943 34420
spec 20851 142 20852
spec 34421 1 34422
subst 34411 10063 34412 34419 34423
subst 34411 34412 34406 34413 34424
= 34407 13
spec 10012 5 10013
refl 10082
law 34428
subst 34426 10081 10348 34427 34429
subst 34409 10364 34406 34425 34430
subst 34408 10082 34406 34431 34429
+ 142 13
+ 479 8725
= 34434 1
+ 5 17886
= 34436 8
refl 34303
law 34438
subst 34437 10081 10348 34427 34439
spec 10025 1 10026
spec 10335 5 34441
subst 34435 34303 34406 34440 34442
= 34400 10010
refl 10062
law 34445
subst 34444 8 13 11125 34446
subst 34401 34433 34406 34443 34447
subst 34401 34406 10082 34432 34448
subst 34402 10081 127 34405 34449
subst 34401 128 17 33989 34450
mp 34398 34399 34451
intro 34452
mp 19228 3291 34453
intro 34454
gen 34455
mp 131 3291 34456
intro 34457
dne 34458
mp 17571 3291 34459
intro 34460
gen 34461
mp 131 3291 34462
intro 34463
dne 34464
intro 34465
intro 34466
gen 34467
gen 34468
gen 34469
mp 141 34397 34470
intro 34471
spec 121 0 3291
= 8549 1
subst 34474 5 1 3291 8553
mp 18233 34473 34475
intro 34476
intro 34477
gen 34478
gen 34479
mp 126 34472 34480
intro 34481
= 3974 208
spec 115 51 3291
subst 2094 208 246 4971 33758
subst 4954 246 208 34485 4951
mp 34483 34484 34486
intro 34487
gen 34488
mp 118 34482 34489
intro 34490
spec 110 1 3291
mp 3 34492 10834
intro 34493
gen 34494
mp 113 34491 34495
intro 34496
= 4955 1
spec 105 0 3291
mp 34498 34499 4961
intro 34500
gen 34501
mp 108 34497 34502
intro 34503
= 3981 0
spec 100 0 3291
mul0 1
law 34507
mp 34505 34506 34508
intro 34509
gen 34510
mp 103 34504 34511
intro 34512
spec 95 1 3291
mp 56 34514 17326
intro 34515
gen 34516
mp 98 34513 34517
intro 34518
spec 90 51 3291
mp 53 34520 4749
intro 34521
gen 34522
mp 93 34519 34523
intro 34524
* 69 208
* 17 236
= 34526 34527
imp 84 34528
all 34529
* 59 0
* 5 3981
= 34531 34532
ind 84
* 69 0
= 34535 1
= 10795 70
= 1 10794
refl 3981
law 34539
subst 34538 3981 0 34508 34540
subst 34537 0 3981 34541 10800
subst 3895 10794 34532 34542 10801
mul0 59
law 34544
subst 34536 0 34532 34543 34545
mp 34533 34534 34546
* 463 6
= 34548 1
+ 82 69
* 463 5
+ 34551 463
= 34552 1
+ 83 69
+ 31727 463
= 34555 1
+ 59 5
* 17 34557
+ 69 17
* 127 34559
= 34560 368
= 1 33396
mulS 5 1
law 34563
refl 236
law 34565
subst 34562 236 34557 34564 34566
refl 34558
law 34568
subst 34561 34557 236 34567 34569
= 1 34560
* 127 993
+ 31727 368
= 34572 34573
spec 29595 59 29596
spec 34574 5 34575
subst 34571 34558 34554 34576 34569
subst 34556 34558 34527 34570 34577
= 34552 30938
refl 34550
law 34580
subst 34579 82 83 3291 34581
subst 34553 34554 34527 34578 34582
mulS 69 1
law 34584
subst 34549 34550 34527 34583 34585
intro 34586
gen 34587
mp 34530 34547 34588
gen 34589
gen 34590
mp 87 34525 34591
intro 34592
* 1265 5
= 34594 1
* 1 18
* 5 1265
= 34597 1
+ 6849 64
+ 9224 6241
= 34600 1
+ 70 64
+ 163 6241
= 34603 23484
spec 66 1 3291
spec 65 5 34605
refl 34602
law 34607
subst 34604 64 59 34606 34608
= 34600 9301
spec 65 17 34605
refl 34599
law 34612
subst 34610 6849 70 34611 34613
subst 34601 34602 77 34609 34614
* 5 128
+ 9224 59
= 34616 34617
spec 73 17 11038
spec 34618 5 34619
subst 34598 34599 77 34615 34620
* 1265 1
* 1 1265
= 34622 34623
spec 66 18 3291
spec 34624 1 34625
subst 34595 34596 77 34621 34626
gen 34627
gen 34628
gen 34629
mp 81 34593 34630
intro 34631
* 17 14014
+ 69 235
= 34633 34634
imp 72 34635
all 34636
* 5 4955
+ 59 10794
= 34638 34639
ind 72
* 17 4957
= 34642 1
+ 59 0
+ 69 0
= 34645 993
refl 34644
law 34647
subst 34646 0 10794 10801 34648
= 1 34645
add0 59
law 34651
subst 34650 34644 59 34652 34648
subst 17395 34644 34639 34649 34653
= 34642 70
refl 34638
law 34656
subst 34655 4955 1 4961 34657
subst 34643 59 34639 34654 34658
mp 34640 34641 34659
* 127 14015
= 34661 1
* 17 9
* 127 14002
= 34664 1
+ 68 17
* 127 18
+ 34667 127
= 34668 1
+ 71 17
+ 463 163
+ 34671 127
= 34672 1
+ 70 17
+ 69 34674
+ 163 127
+ 463 34676
= 34677 1014
mulS 17 1
law 34679
subst 33317 235 34674 34680 33319
refl 34675
law 34682
subst 34678 34674 235 34681 34683
+ 34671 1
+ 463 23484
= 34685 34686
+ 23796 1
+ 1173 8
= 34688 34689
all 34690
spec 23 69 3291
spec 34691 70 34692
spec 34687 17 34693
subst 34673 34675 34634 34684 34694
= 34668 8522
refl 34666
law 34697
subst 34696 68 71 3291 34698
subst 34669 34670 34634 34695 34699
mulS 17 8
law 34701
subst 34665 34666 34634 34700 34702
= 34661 368
refl 34633
law 34705
subst 34704 14014 9 33595 34706
subst 34662 34663 34634 34703 34707
intro 34708
gen 34709
mp 34637 34660 34710
gen 34711
gen 34712
mp 75 34632 34713
intro 34714
= 236 9292
imp 65 34716
all 34717
= 3981 48
ind 65
= 10794 1
subst 34721 0 48 9188 34508
mp 34719 34720 34722
= 33396 1
= 34559 1
spec 62 1 3291
spec 61 5 34726
subst 9295 9292 9294 34727 9312
= 34559 42
refl 34557
law 34730
subst 34729 59 64 3291 34731
subst 34725 9294 9292 34728 34732
subst 34724 34557 9292 34733 34564
intro 34734
gen 34735
mp 34718 34723 34736
gen 34737
mp 67 34715 34738
intro 34739
* 6 208
+ 236 208
= 34741 34742
imp 61 34743
all 34744
+ 3981 0
= 32565 34746
ind 61
= 32569 1
= 1 21685
add0 3981
law 34751
refl 34746
law 34753
subst 34750 34746 3981 34752 34754
subst 3895 3981 34746 34755 34541
subst 34749 0 34746 34756 32573
mp 34747 34748 34757
* 183 6
= 34759 1
+ 23951 183
= 34761 1
+ 60 6
+ 69 5
+ 34764 183
= 34765 1
+ 60 5
s 34767
+ 34764 17
s 34769
= 34770 1
+ 34557 1
s 34772
+ 34559 5
s 34774
= 34775 1
+ 34557 208
+ 34559 6
= 34778 11155
refl 34777
law 34780
subst 34779 34557 236 34567 34781
= 1 34778
addS 34557 1
law 34784
subst 34783 34777 34773 34785 34781
subst 34776 34777 34742 34782 34786
= 34770 208
+ 34764 1
+ 993 5
= 34789 34790
+ 556 1
+ 1014 5
= 34792 34793
all 34794
spec 29 59 3291
spec 34795 1 34796
spec 34791 5 34797
refl 34768
law 34799
subst 34788 34767 34772 34798 34800
subst 34771 34773 34742 34787 34801
addS 60 5
law 34803
subst 34766 34768 34742 34802 34804
= 34761 33784
subst 34806 58 60 3291 32686
subst 34762 34763 34742 34805 34807
mulS 6 1
law 34809
subst 34760 32684 34742 34808 34810
intro 34811
gen 34812
mp 34745 34758 34813
gen 34814
mp 63 34740 34815
intro 34816
* 51 208
= 34818 208
imp 56 34819
all 34820
= 33181 0
ind 56
mp 34822 34823 33259
* 51 6
= 34825 1
+ 55 51
+ 247 51
= 34828 1
+ 55 0
s 34830
+ 247 0
s 34832
= 34833 1
subst 17325 55 1 3291 17328
= 34833 208
add0 55
law 34837
refl 34831
law 34839
subst 34836 34830 55 34838 34840
subst 34834 17318 208 34835 34841
addS 55 0
law 34843
subst 34829 34831 208 34842 34844
mulS 51 1
law 34846
subst 34826 34827 208 34845 34847
intro 34848
gen 34849
mp 34821 34824 34850
mp 57 34817 34851
intro 34852
= 4696 1
+ 3981 1
+ 10794 5
= 34856 1
= 34856 13
refl 34855
law 34859
subst 34858 3981 0 34508 34860
subst 34857 2 1 10834 34861
mulS 1 0
law 34863
subst 34854 34855 1 34862 34864
gen 34865
mp 54 34853 34866
intro 34867
* 0 208
= 34869 0
imp 49 34870
all 34871
= 1594 0
ind 49
mp 34873 34874 20297
* 0 6
= 34876 1
+ 48 0
+ 1340 0
= 34879 1
add0 48
law 34881
subst 34880 48 0 3291 34882
mulS 0 1
law 34884
subst 34877 34878 0 34883 34885
intro 34886
gen 34887
mp 34872 34875 34888
mp 50 34868 34889
intro 34890
= 128 25
imp 34892 16451
= 143 8
imp 34894 21786
all 34895
spec 40 17 3291
spec 34896 5 34897
spec 34893 1 34898
spec 14 5 4950
subst 8505 13 8 34900 3291
subst 23067 42 8 34901 22501
mp 36 34899 34902
intro 34903
gen 34904
gen 34905
gen 34906
mp 47 34891 34907
intro 34908
+ 17 208
= 34910 14014
imp 34911 37
imp 38 34912
all 34913
= 4957 4955
imp 34915 119
ind 38
subst 34474 4955 1 4961 3291
subst 1189 4957 1 34918 9704
intro 34919
mp 34916 34917 34920
= 33813 9
inj 25 8
law 34923
+ 127 6
= 34925 1
subst 34926 14014 9 33595 3291
= 1 34925
addS 17 1
law 34929
refl 34910
law 34931
subst 34928 34910 33813 34930 34932
subst 33816 34910 9 34927 34933
mp 34922 34924 34934
mp 36 3291 34935
intro 34936
intro 34937
gen 34938
mp 34914 34921 34939
gen 34940
gen 34941
mp 41 34909 34942
intro 34943
+ 127 18
= 34945 1
+ 1265 5
= 34947 1
= 1282 29457
spec 20851 17 20852
spec 34949 1 34950
= 34947 13
refl 19
law 34953
subst 34952 18 8725 22907 34954
subst 34948 13115 31 34951 34955
= 1 34947
+ 1265 1
= 34958 29456
spec 10084 5 10085
spec 34959 1 34960
subst 34957 19 20 34961 34954
subst 34946 19 31 34956 34962
gen 34963
gen 34964
gen 34965
mp 35 34944 34966
intro 34967
+ 17 13
+ 150 17
= 1 34970
spec 10084 1 10085
spec 20850 5 34972
refl 26
law 34974
subst 34971 26 34969 34973 34975
= 34945 128
refl 20
law 34978
subst 34977 8 13 11125 34979
subst 34946 34969 26 34976 34980
subst 34948 20 26 34981 34961
gen 34982
gen 34983
gen 34984
mp 30 34968 34985
intro 34986
+ 18 208
+ 17 14014
= 34988 34989
imp 21 34990
all 34991
+ 8 0
+ 5 4955
= 34993 34994
ind 21
+ 18 0
= 34997 1
= 1 4957
refl 4955
law 35000
subst 34999 4955 1 4961 35001
subst 13781 1 4955 35002 10837
add0 8
law 35004
subst 34998 8 34994 35003 35005
mp 34995 34996 35006
+ 1265 6
= 35008 1
s 19
s 34947
= 35011 1
s 20
s 34945
= 35014 1
+ 17 9
+ 127 14002
= 35017 128
refl 35016
law 35019
subst 35018 9 14014 33596 35020
= 1 35017
addS 17 8
law 35023
subst 35022 35016 35013 35024 35020
subst 35015 35016 34989 35021 35025
= 35011 208
refl 35010
law 35028
subst 35027 19 20 3291 35029
subst 35012 35013 34989 35026 35030
addS 18 1
law 35032
subst 35009 35010 34989 35031 35033
intro 35034
gen 35035
mp 34992 35007 35036
gen 35037
gen 35038
mp 24 34987 35039
intro 35040
= 14014 13092
imp 14 35042
all 35043
= 4955 2
ind 14
= 1 24281
refl 2
law 35048
subst 35047 2 1 10834 35049
subst 18233 1 2 35050 4961
mp 35045 35046 35051
spec 11 1 3291
spec 10 5 35053
subst 13094 13092 13036 35054 13100
subst 14024 8 13 3291 14026
subst 14013 13036 13092 35055 35056
subst 14017 9 13092 35057 33595
intro 35058
gen 35059
mp 35044 35052 35060
gen 35061
mp 16 35041 35062
intro 35063
+ 6 208
s 14014
= 35065 35066
imp 10 35067
all 35068
+ 208 0
= 35070 4956
ind 10
+ 6 0
= 35073 1
subst 33736 1 4955 35002 33758
add0 208
law 35076
subst 35074 208 4956 35075 35077
mp 35071 35072 35078
+ 183 6
= 35080 1
s 7
s 31119
= 35083 1
s 9
s 14002
= 35086 208
refl 35085
law 35088
subst 35087 9 14014 33596 35089
= 35083 208
refl 35082
law 35092
subst 35091 7 9 3291 35093
subst 35084 35085 35066 35090 35094
addS 6 1
law 35096
subst 35081 35082 35066 35095 35097
intro 35098
gen 35099
mp 35069 35079 35100
gen 35101
mp 12 35064 35102
intro 35103
+ 0 208
= 35105 208
imp 3 35106
all 35107
= 4542 0
ind 3
mp 35109 35110 4547
+ 0 6
= 35112 1
s 2
s 24281
= 35115 208
refl 35114
law 35117
subst 35116 2 1 3291 35118
addS 0 1
law 35120
subst 35113 35114 208 35119 35121
intro 35122
gen 35123
mp 35108 35111 35124
mp 4 35104 35125"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 16
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 11
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 5
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 6
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 7
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 6
theorem result24 : part24.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part24.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 16 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 11 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 5 result21
    (link Peanis.Theory.pa target part21.rest 6 result22
    (link Peanis.Theory.pa target part22.rest 7 result23
    (link Peanis.Theory.pa target part23.rest 6 result24 bodyOk)))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))))))) → (((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ (Nat.succ 0)))))) → (((((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0)))))))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))))) → (((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ (Nat.succ 0)))))) ∧ ((((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))))))))) :=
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
