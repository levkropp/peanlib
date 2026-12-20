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
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 1 4
s 10
= 3 11
imp 12 6
all 13
imp 14 6
v n2
* 2 11
+ 17 0
= 16 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 15 23
imp 24 6
s 16
+ 26 2
v n7
= 27 28
imp 29 6
all 30
imp 31 6
s 4
+ 33 2
v n3
* 26 35
s 36
= 34 37
imp 38 6
all 39
imp 40 6
v n4
* 2 37
+ 43 4
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
* 4 2
v n8
= 52 53
imp 54 6
all 55
imp 56 6
= 52 35
imp 58 6
all 59
imp 60 6
= 2 1
imp 61 62
imp 57 63
all 64
s 33
+ 66 2
s 26
* 68 35
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 33
= 42 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 65 83
imp 65 6
= 34 70
imp 86 6
all 87
imp 88 6
+ 75 4
= 42 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 89 95
imp 96 6
imp 85 97
imp 98 6
imp 84 99
imp 100 6
imp 51 101
imp 32 102
all 103
all 104
s 42
+ 106 2
v n5
s 108
* 109 4
s 110
= 107 111
imp 112 6
all 113
imp 114 6
* 2 111
+ 116 42
= 16 117
imp 118 6
all 119
imp 120 6
imp 121 6
imp 115 122
imp 123 6
imp 124 6
imp 105 125
imp 126 6
imp 127 6
imp 25 128
imp 129 6
imp 130 6
all 131
imp 132 6
imp 133 6
all 134
imp 135 6
= 3 35
imp 137 6
all 138
imp 139 6
= 3 16
imp 140 141
+ 35 2
= 143 1
imp 144 6
all 145
imp 146 6
= 2 0
imp 147 148
imp 149 6
imp 142 150
imp 151 6
= 4 2
imp 152 153
imp 136 154
all 155
all 156
s 1
+ 158 2
= 159 4
imp 160 6
all 161
imp 162 6
= 52 16
imp 164 6
all 165
imp 166 6
imp 62 6
= 2 4
imp 168 169
imp 167 170
all 171
imp 172 6
imp 163 173
imp 174 6
imp 157 175
imp 175 157
imp 177 6
imp 176 178
imp 179 6
imp 9 180
all 181"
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
imp 490 216
imp 132 206
imp 977 89
imp 976 978
imp 979 89
imp 980 89
all 981
imp 982 89
all 983
all 984
= 59 629
imp 986 89
all 987
imp 988 89
imp 989 291
all 990
imp 991 311
imp 991 89
imp 993 325
imp 994 89
imp 992 995
imp 996 89
imp 280 997
imp 265 998
all 999
all 1000
= 775 248
imp 1002 89
all 1003
imp 1004 89
+ 253 127
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 1001 1014
imp 1015 89
imp 1016 89
imp 261 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 206
all 1026
all 1027
= 184 629
imp 1029 89
all 1030
imp 1031 89
= 59 833
imp 1033 89
all 1034
imp 1035 89
imp 1036 291
all 1037
imp 1038 311
imp 1038 89
imp 1040 325
imp 1041 89
imp 1039 1042
imp 1043 89
imp 280 1044
imp 1032 1045
all 1046
all 1047
* 673 5
s 1049
= 775 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 261 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 608 290
imp 483 1076
all 1077
imp 1078 209
imp 1078 89
imp 1080 119
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
imp 1075 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 934 1090
all 1091
all 1092
all 1093
= 672 1050
imp 1095 89
all 1096
imp 1097 89
+ 1055 142
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 1106 89
imp 1048 1107
imp 1108 89
imp 1109 89
imp 261 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1075 119
imp 1118 1119
all 1120
all 1121
all 1122
all 1123
s 629
= 184 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 1045
all 1130
all 1131
s 673
* 1133 5
s 1134
= 775 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 127
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 1132 1149
imp 1150 89
imp 1151 89
imp 261 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
= 1 6
imp 1078 1161
= 1 5
imp 1080 1163
imp 1164 89
imp 1162 1165
imp 1166 89
imp 1160 1167
imp 1118 1168
all 1169
all 1170
all 1171
all 1172
+ 800 281
= 184 1174
imp 1175 89
all 1176
imp 1177 89
v n10
= 59 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 291
all 1184
imp 1185 311
imp 1185 89
imp 1187 325
imp 1188 89
imp 1186 1189
imp 1190 89
imp 280 1191
imp 1178 1192
all 1193
all 1194
+ 281 142
s 1196
* 1197 5
s 1198
= 775 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 127
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 89
imp 1195 1213
imp 1214 89
imp 1215 89
imp 261 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
+ 127 17
= 8 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 136 1230
imp 1231 89
imp 1224 1232
all 1233
all 1234
imp 895 1235
all 1236
all 1237
all 1238
= 184 800
imp 1240 89
all 1241
imp 1242 89
imp 1243 1192
all 1244
all 1245
* 899 5
s 1247
= 672 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 142
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1246 1262
imp 1263 89
imp 1264 89
imp 261 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1032 1192
all 1274
all 1275
imp 1276 1064
imp 1277 89
imp 1278 89
imp 261 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 123
imp 1273 1288
imp 147 1289
all 1290
all 1291
all 1292
all 1293
all 1294
= 70 5
imp 1296 89
all 1297
imp 1298 89
imp 207 123
imp 1299 1300
all 1301
all 1302
= 48 5
imp 1304 89
all 1305
imp 1306 89
imp 1307 206
all 1308
imp 398 119
imp 1299 1310
all 1311
all 1312
= 59 51
imp 1314 89
all 1315
imp 1316 89
imp 1317 290
all 1318
imp 398 1318
all 1320
imp 89 89
imp 1321 1322
imp 1322 1321
imp 1324 89
imp 1323 1325
imp 1326 89
all 1327
imp 398 290
imp 1317 1329
all 1330
imp 1331 1322
imp 1322 1331
imp 1333 89
imp 1332 1334
imp 1335 89
all 1336
= 184 51
imp 1338 89
all 1339
imp 1340 89
imp 1317 291
all 1342
imp 1343 311
imp 1343 89
imp 1345 325
imp 1346 89
imp 1344 1347
imp 1348 89
imp 280 1349
imp 1341 1350
all 1351
all 1352
s 51
* 1354 5
s 1355
= 775 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 127
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1353 1370
imp 1371 89
imp 1372 89
imp 261 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 290
all 1382
imp 793 998
all 1384
all 1385
imp 1386 884
imp 1387 89
imp 1388 89
imp 261 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 359
imp 355 1398
all 1399
all 1400
+ 1354 1
= 1402 5
imp 1403 89
all 1404
imp 1405 89
imp 290 89
imp 1407 1163
imp 398 1408
all 1409
imp 1410 89
imp 1406 1411
imp 1412 89
imp 1413 89
imp 1163 89
imp 1415 89
imp 1407 1416
imp 1417 89
imp 1418 89
imp 398 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1414 1424
imp 1406 1425
all 1426
= 5 0
imp 1428 89
imp 207 1429
imp 1299 1430
all 1431
all 1432
imp 494 89
imp 1406 1434
imp 1435 89
imp 1436 89
imp 398 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1414 1442
imp 1406 1443
all 1444
= 368 5
imp 1446 89
all 1447
imp 1448 89
imp 1299 1449
imp 372 1450
all 1451
all 1452
all 1453
imp 289 1329
all 1455
imp 608 1329
all 1457
imp 1456 1458
imp 372 1459
all 1460
all 1461
all 1462
* 833 800
= 59 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 291
all 1469
imp 1470 311
imp 1470 89
imp 1472 325
imp 1473 89
imp 1471 1474
imp 1475 89
imp 280 1476
imp 793 1477
all 1478
all 1479
imp 1480 884
imp 1481 89
imp 1482 89
imp 261 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1075 123
all 1492
imp 1491 1493
all 1494
all 1495
all 1496
all 1497
= 368 18
imp 1499 89
all 1500
imp 1501 89
imp 1449 1502
imp 372 1503
all 1504
all 1505
all 1506
imp 231 89
all 1508
imp 1509 89
imp 1510 206
all 1511
imp 1502 1449
imp 372 1513
all 1514
all 1515
all 1516
= 59 1225
imp 1518 89
all 1519
imp 1520 89
imp 1521 290
imp 289 1522
all 1523
imp 1524 1456
imp 1456 1524
imp 1526 89
imp 1525 1527
imp 1528 89
all 1529
all 1530
imp 793 1045
all 1532
all 1533
imp 1534 884
imp 1535 89
imp 1536 89
imp 261 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1178 1045
all 1546
all 1547
+ 479 127
s 1549
+ 1550 1
= 1551 1199
imp 1552 89
all 1553
imp 1554 89
+ 1204 1549
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1548 1564
imp 1565 89
imp 1566 89
imp 261 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1545 1575
all 1576
all 1577
imp 1397 1578
all 1579
all 1580
* 479 629
= 184 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 880
all 1587
all 1588
* 127 142
s 1590
+ 1591 1
* 127 479
s 1593
* 1594 5
s 1595
= 1592 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 1590
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1589 1610
imp 1611 89
imp 1612 89
imp 261 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
all 1621
imp 1397 1622
all 1623
all 1624
imp 1032 880
all 1626
all 1627
imp 1628 1107
imp 1629 89
imp 1630 89
imp 261 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
* 800 629
= 184 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 1477
all 1645
all 1646
* 281 479
s 1648
* 1649 5
s 1650
= 775 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1647 1665
imp 1666 89
imp 1667 89
imp 261 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
= 8 161
imp 1677 89
all 1678
imp 1679 89
imp 1676 1680
imp 1639 1681
all 1682
all 1683
all 1684
all 1685
imp 1397 494
all 1687
imp 1406 1688
all 1689
= 208 5
= 1402 17
imp 1692 89
all 1693
imp 1694 89
= 1 17
imp 1407 1696
imp 289 1697
all 1698
imp 1699 89
imp 1695 1700
imp 1701 89
imp 1691 1702
imp 1397 1703
imp 355 1704
all 1705
all 1706
imp 398 291
all 1708
imp 1456 1709
all 1710
all 1711
imp 398 398
imp 102 1713
all 1714
imp 1715 89
imp 92 1716
imp 1717 89
imp 1718 89
imp 102 1719
imp 1720 89
all 1721
+ 69 1
= 1723 127
imp 1724 89
imp 534 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 359 1733
all 1734
all 1735
= 17 0
= 1 127
imp 1737 1738
+ 368 5
= 1740 142
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 534 1745
imp 1746 89
imp 604 1747
imp 1748 89
imp 1739 1749
imp 1750 89
imp 1727 1751
all 1752
all 1753
all 1754
all 1755
imp 1428 1696
+ 70 5
= 1758 127
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 494 1763
imp 1764 89
imp 355 1765
imp 1766 89
imp 1757 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
all 1772
all 1773
imp 289 398
imp 608 1775
all 1776
imp 1777 89
imp 398 1778
imp 1779 89
imp 1780 89
imp 289 1781
imp 1782 89
imp 608 398
imp 289 1784
all 1785
imp 1786 89
imp 289 1787
imp 1788 89
imp 1789 89
imp 398 1790
imp 1791 89
imp 1783 1792
all 1793
all 1794
all 1795
imp 1502 372
imp 1449 1797
all 1798
all 1799
all 1800
+ 17 163
+ 0 368
= 1802 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 1299
all 1811
all 1812
* 479 5
+ 142 1814
* 479 1
+ 127 1816
= 1815 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
+ 127 1814
+ 17 1816
= 1825 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 1815 1826
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1833 1840
imp 1824 1841
all 1842
all 1843
all 1844
all 1845
* 142 5
+ 127 1847
* 142 1
+ 17 1849
= 1848 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
+ 17 1847
+ 127 1849
= 1858 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1857 1866
all 1867
all 1868
all 1869
= 1849 127
imp 1871 89
all 1872
imp 1873 89
imp 1857 1833
imp 1874 1875
all 1876
all 1877
all 1878
all 1879
imp 1299 1810
all 1881
all 1882
imp 483 398
imp 608 1884
all 1885
imp 1886 89
imp 608 1887
imp 1888 89
imp 1889 89
imp 289 1890
imp 1891 89
imp 289 1884
all 1893
imp 1894 89
imp 608 1895
imp 1896 89
imp 1897 89
imp 398 1898
imp 1899 89
imp 1892 1900
imp 1824 1901
all 1902
all 1903
all 1904
all 1905
imp 1737 1428
= 7 142
imp 1908 89
all 1909
imp 1910 89
+ 463 1
= 1912 142
imp 1913 89
imp 1911 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 604 1919
imp 1920 89
imp 1907 1921
imp 1922 89
imp 1727 1923
all 1924
all 1925
all 1926
all 1927
imp 1428 206
imp 355 1730
imp 1930 89
imp 1929 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
all 1936
all 1937
= 775 479
imp 1939 89
all 1940
imp 1941 89
* 142 127
+ 1943 17
= 1944 479
imp 1945 89
imp 1942 1946
imp 1947 89
= 7 479
imp 1949 89
all 1950
imp 1951 89
+ 1847 1
= 1953 479
imp 1954 89
imp 1952 1955
imp 1956 89
= 127 5
= 17 1
imp 1959 89
imp 1958 1960
imp 1961 89
imp 1957 1962
imp 1948 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
imp 1751 1727
imp 1923 1971
imp 604 1972
all 1973
all 1974
all 1975
all 1976
imp 1751 1724
imp 1923 1978
all 1979
all 1980
all 1981
all 1982
+ 142 368
= 1802 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1769 1991
all 1992
all 1993
all 1994
= 127 0
= 5 17
imp 1996 1997
= 184 142
imp 1999 89
all 2000
imp 2001 89
+ 1849 17
= 2003 127
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 474 2010
imp 2011 89
imp 1998 2012
imp 2013 89
imp 483 1784
all 2015
imp 2016 89
imp 289 2017
imp 2018 89
imp 2019 89
imp 608 2020
imp 2021 89
imp 1900 2022
imp 2014 2023
all 2024
all 2025
all 2026
all 2027
imp 1783 89
all 2029
imp 2030 89
imp 490 2031
all 2032
all 2033
all 2034
all 2031
all 2036
* 463 1
= 2038 163
imp 2039 89
all 2040
imp 2041 89
imp 1299 2042
all 2043
all 2044
all 2045
imp 1737 89
imp 2042 1299
imp 2047 2048
all 2049
all 2050
all 2051
= 368 479
imp 2053 89
all 2054
imp 2055 89
= 368 142
imp 2057 89
all 2058
imp 2059 89
imp 483 608
imp 285 2061
all 2062
imp 2063 89
imp 2060 2064
imp 2065 89
imp 2066 89
imp 2056 2067
imp 2068 89
* 17 479
= 59 2070
imp 2071 89
all 2072
imp 2073 89
* 17 142
= 59 2075
imp 2076 89
all 2077
imp 2078 89
* 17 127
= 59 2080
imp 2081 89
all 2082
imp 2083 89
imp 2079 2084
imp 2074 2085
imp 2069 2086
all 2087
all 2088
all 2089
all 2090
all 2091
imp 119 1299
all 2093
all 2094
= 55 17
imp 2096 89
all 2097
imp 2098 89
imp 398 1317
imp 289 2100
all 2101
imp 2102 89
imp 97 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 1456 2108
all 2109
all 2110
= 59 463
imp 2112 89
all 2113
imp 2114 89
imp 2115 289
imp 289 2115
imp 2117 89
imp 2116 2118
imp 2119 89
imp 1709 2120
all 2121
all 2122
all 2123
imp 398 1076
all 2125
imp 2115 398
imp 398 2115
imp 2128 89
imp 2127 2129
imp 2130 89
imp 2126 2131
all 2132
all 2133
all 2134
= 59 1943
imp 2136 89
all 2137
imp 2138 89
imp 2139 1329
all 2140
imp 1456 89
imp 1458 2142
imp 2143 89
imp 2141 2144
imp 2144 2141
imp 2146 89
imp 2145 2147
imp 2148 89
all 2149
all 2150
all 2151
= 1402 127
imp 2153 89
all 2154
imp 2155 89
imp 1407 1738
imp 608 2157
all 2158
imp 2159 89
imp 2156 2160
imp 2161 89
imp 372 89
* 833 629
= 184 2164
imp 2165 89
all 2166
imp 2167 89
* 1179 833
= 59 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 291
all 2174
imp 2175 311
imp 2175 89
imp 2177 325
imp 2178 89
imp 2176 2179
imp 2180 89
imp 280 2181
imp 2168 2182
all 2183
all 2184
* 629 479
s 2186
* 2187 5
s 2188
= 672 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 142
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2185 2203
imp 2204 89
imp 2205 89
imp 261 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2168 1045
all 2215
all 2216
+ 142 127
s 2218
+ 2219 1
= 2220 2189
imp 2221 89
all 2222
imp 2223 89
+ 2194 2218
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 261 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 1075 2244
imp 2214 2245
all 2246
all 2247
s 2164
= 184 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 2182
all 2254
all 2255
s 2187
* 2257 5
s 2258
= 672 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 142
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
imp 2272 89
imp 2256 2273
imp 2274 89
imp 2275 89
imp 261 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2253 1045
all 2285
all 2286
= 2220 2259
imp 2288 89
all 2289
imp 2290 89
+ 2264 2218
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 2287 2300
imp 2301 89
imp 2302 89
imp 261 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 1160 2311
imp 2284 2312
all 2313
all 2314
imp 2248 2315
imp 2163 2316
imp 2162 2317
all 2318
all 2319
all 2320
imp 483 291
all 2322
v n11
* 2324 1179
= 59 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 291
all 2330
imp 2331 311
imp 2331 89
imp 2333 325
imp 2334 89
imp 2332 2335
imp 2336 89
imp 280 2337
imp 1243 2338
all 2339
all 2340
imp 2341 1262
imp 2342 89
imp 2343 89
imp 261 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 2220 1248
imp 2353 89
all 2354
imp 2355 89
+ 1253 2218
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 1246 2365
imp 2366 89
imp 2367 89
imp 261 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 1287 2376
imp 2352 2377
all 2378
all 2379
s 800
= 184 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 2338
all 2386
all 2387
s 899
* 2389 5
s 2390
= 672 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 142
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2388 2405
imp 2406 89
imp 2407 89
imp 261 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2385 1192
all 2417
all 2418
= 2220 2391
imp 2420 89
all 2421
imp 2422 89
+ 2396 2218
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 89
imp 2419 2432
imp 2433 89
imp 2434 89
imp 261 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 1287 2443
imp 2416 2444
all 2445
all 2446
imp 2380 2447
imp 2323 2448
all 2449
all 2450
all 2451
all 2452
* 1179 800
+ 2454 1125
= 184 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 2338
all 2460
all 2461
* 800 281
+ 2463 673
s 2464
* 2465 5
s 2466
= 672 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 142
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2462 2481
imp 2482 89
imp 2483 89
imp 261 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 775 2391
imp 2493 89
all 2494
imp 2495 89
+ 2396 127
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 89
imp 2419 2505
imp 2506 89
imp 2507 89
imp 261 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2459 1192
all 2517
all 2518
= 2220 2467
imp 2520 89
all 2521
imp 2522 89
+ 2472 2218
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2519 2532
imp 2533 89
imp 2534 89
imp 261 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2516 2543
imp 2492 2544
all 2545
all 2546
imp 1911 2547
all 2548
imp 2248 2549
imp 2163 2550
imp 2162 2551
all 2552
all 2553
all 2554
imp 1299 89
all 2248
imp 2556 2557
imp 1702 2558
all 2559
all 2560
= 1402 142
imp 2562 89
all 2563
imp 2564 89
= 1 142
imp 1407 2566
imp 483 2567
all 2568
imp 2569 89
imp 2565 2570
imp 2571 89
imp 1874 89
= 13 163
imp 1676 2574
imp 1639 2575
imp 2573 2576
imp 2572 2577
all 2578
all 2579
all 2580
all 2581
= 208 127
= 1592 1651
imp 2584 89
all 2585
imp 2586 89
+ 1656 1590
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 1647 2596
imp 2597 89
imp 2598 89
imp 261 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2583 2607
imp 1639 2608
imp 2573 2609
imp 2572 2610
all 2611
all 2612
all 2613
all 2614
imp 1317 89
imp 1413 2616
all 2617
imp 604 352
= 128 51
imp 2620 89
all 2621
imp 2622 89
imp 2623 206
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 119
imp 1639 2628
all 2629
all 2630
imp 1413 2631
all 2632
imp 2631 1413
hyp
imp 1397 89
all 2636
spec 974 1 2635
spec 973 1 2638
imp 2627 89
all 2640
= 25 142
imp 2642 89
all 2643
imp 2644 89
imp 2645 391
= 143 17
imp 2647 89
all 2648
imp 2649 89
imp 2650 206
imp 2651 89
imp 2646 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
spec 984 5 2635
spec 2657 51 2658
= 6 17
imp 1243 1045
all 2661
all 2662
= 775 1248
imp 2664 89
all 2665
imp 2666 89
+ 1253 127
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2675 89
imp 2663 2676
imp 2677 89
imp 2678 89
imp 261 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2583 2572
imp 2687 2688
imp 474 2689
spec 1706 17 2635
spec 2690 5 2691
mp 604 2692 2635
mp 1639 2693 2635
= 183 1
= 6 1
mp 2619 2635 2635
intro 2697
intro 2698
mp 2626 2635 2699
intro 2700
dne 2701
mp 604 2702 2635
+ 1 51
spec 15 1 2635
spec 14 51 2705
+ 5 51
= 1 2707
= 2707 1
+ 1 0
s 2710
+ 5 0
s 2712
= 2713 208
add0 1
law 2715
refl 2711
law 2717
subst 2714 2710 1 2716 2718
addS 1 0
law 2720
subst 2709 2711 208 2719 2721
refl 2704
law 2723
subst 2708 2704 208 2722 2724
subst 2696 2704 246 2706 2725
subst 2696 246 17 2703 2726
= 183 208
+ 673 1
= 2729 1248
imp 2730 89
all 2731
imp 2732 89
+ 1253 479
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 89
imp 2663 2742
imp 2743 89
imp 2744 89
imp 261 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 474 601
= 143 51
imp 2755 89
all 2756
imp 2757 89
imp 2758 206
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 1959
imp 2753 2763
= 184 833
imp 2765 89
all 2766
imp 2767 89
imp 2768 1192
all 2769
all 2770
* 1125 5
s 2772
= 672 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 142
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2786 89
imp 2771 2787
imp 2788 89
imp 2789 89
imp 261 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
= 246 479
imp 2799 89
all 2800
imp 2801 89
imp 2802 471
+ 479 1
= 2804 51
imp 2805 89
all 2806
imp 2807 89
imp 2808 206
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 119
imp 2798 2813
all 2814
spec 2815 5 2635
spec 2764 1 2816
mp 1639 2817 2635
mp 2627 2818 2635
refl 6
law 2820
subst 2728 5 1 2819 2821
subst 2695 208 17 2727 2822
mp 2660 2694 2823
mp 2162 2635 2824
intro 2825
gen 2826
mp 2641 2659 2827
intro 2828
dne 2829
mp 1702 2635 2830
intro 2831
gen 2832
mp 2637 2639 2833
intro 2834
dne 2835
intro 2836
mp 2634 2635 2837
spec 2632 1 2635
mp 1413 2839 2635
intro 2840
mp 2632 2838 2841
intro 2842
intro 2843
gen 2844
intro 2845
imp 1628 1064
imp 2847 89
imp 2848 89
imp 261 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2687 1959
imp 2753 2858
= 775 2773
imp 2860 89
all 2861
imp 2862 89
+ 2778 127
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2771 2872
imp 2873 89
imp 2874 89
imp 261 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 119
imp 2798 2884
all 2885
= 59 2324
imp 2887 89
all 2888
imp 2889 89
imp 2890 291
all 2891
imp 2892 311
imp 2892 89
imp 2894 325
imp 2895 89
imp 2893 2896
imp 2897 89
imp 280 2898
imp 1032 2899
all 2900
all 2901
imp 2902 1107
imp 2903 89
imp 2904 89
imp 261 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2902 1064
imp 2914 89
imp 2915 89
imp 261 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 119
imp 2913 2925
all 2926
all 2927
spec 1123 17 2635
spec 2928 17 2929
spec 2886 5 2930
spec 2859 1 2931
mp 1639 2932 2635
imp 622 330
all 2934
all 2935
* 413 5
s 2937
= 672 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 142
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2936 2952
imp 2953 89
imp 2954 89
imp 261 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
* 17 51
spec 53 17 2635
* 800 51
= 184 2966
imp 2967 89
all 2968
imp 2969 89
* 833 51
= 59 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 291
all 2976
imp 2977 311
imp 2977 89
imp 2979 325
imp 2980 89
imp 2978 2981
imp 2982 89
imp 280 2983
imp 2970 2984
all 2985
all 2986
* 281 51
s 2988
* 2989 5
s 2990
= 775 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 127
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
imp 3004 89
imp 2987 3005
imp 3006 89
imp 3007 89
imp 261 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
spec 53 1 2635
= 208 17
= 1402 1356
imp 3019 89
all 3020
imp 3021 89
+ 1361 51
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3022 3028
imp 3029 89
imp 3030 89
imp 1353 3031
imp 3032 89
imp 3033 89
imp 261 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 368 51
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
= 1849 51
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
* 127 51
s 3053
+ 3054 1
= 3055 2991
imp 3056 89
all 3057
imp 3058 89
+ 2996 3053
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3067 89
imp 2987 3068
imp 3069 89
imp 3070 89
imp 261 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 2583 3079
imp 3042 3080
imp 3052 3081
imp 2572 3082
= 1402 479
imp 3084 89
all 3085
imp 3086 89
= 1 479
imp 1407 3088
imp 285 3089
all 3090
imp 3091 89
imp 3087 3092
imp 3093 89
= 1816 51
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
= 672 1356
imp 3100 89
all 3101
imp 3102 89
+ 1361 142
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 1353 3112
imp 3113 89
imp 3114 89
imp 261 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
= 208 142
= 184 2971
imp 3125 89
all 3126
imp 3127 89
* 1179 51
= 59 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 291
all 3134
imp 3135 311
imp 3135 89
imp 3137 325
imp 3138 89
imp 3136 3139
imp 3140 89
imp 280 3141
imp 3128 3142
all 3143
all 3144
* 629 51
s 3146
* 3147 5
s 3148
= 1592 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 1590
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3145 3163
imp 3164 89
imp 3165 89
imp 261 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3124 3174
imp 3123 3175
imp 3099 3176
imp 3094 3177
all 3178
= 1402 281
imp 3180 89
all 3181
imp 3182 89
= 1 281
imp 1407 3184
imp 989 3185
all 3186
imp 3187 89
imp 3183 3188
imp 3189 89
* 281 1
= 3191 127
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
= 208 479
* 1179 629
= 184 3198
imp 3199 89
all 3200
imp 3201 89
* 2324 800
= 59 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 291
all 3208
imp 3209 311
imp 3209 89
imp 3211 325
imp 3212 89
imp 3210 3213
imp 3214 89
imp 280 3215
imp 3202 3216
all 3217
all 3218
* 800 479
s 3220
* 3221 5
s 3222
= 1592 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 1590
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3219 3237
imp 3238 89
imp 3239 89
imp 261 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3197 3248
imp 1639 3249
imp 3196 3250
imp 3190 3251
all 3252
all 3253
spec 2614 17 2635
spec 3254 51 3255
spec 3179 51 3256
spec 3083 1 3257
mp 2162 3258 2635
spec 2617 17 2635
mp 2162 3260 2635
mp 3047 3259 3261
imp 102 290
imp 1317 3263
all 3264
imp 265 1350
all 3266
all 3267
imp 3268 334
imp 3269 89
imp 3270 89
imp 261 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3268 1014
imp 3280 89
imp 3281 89
imp 261 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
= 941 1356
imp 3291 89
all 3292
imp 3293 89
+ 1361 413
= 17 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
imp 3302 89
imp 1353 3303
imp 3304 89
imp 3305 89
imp 261 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3265 3314
imp 3290 3315
imp 793 1350
all 3317
all 3318
imp 3319 884
imp 3320 89
imp 3321 89
imp 261 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 903 1350
all 3331
all 3332
imp 3333 954
imp 3334 89
imp 3335 89
imp 261 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 1343 3344
imp 3330 3345
all 3346
spec 969 51 2635
spec 3347 0 3348
spec 3316 0 3349
spec 345 51 2635
mp 3279 3350 3351
imp 3265 1322
imp 1322 3265
imp 3354 89
imp 3353 3355
spec 1336 0 2635
mp 3354 2635 2635
intro 3358
intro 3359
mp 3356 3357 3360
intro 3361
dne 3362
intro 2635
mp 1322 3363 3364
mp 3265 3352 3365
mp 3042 3262 3366
= 246 1354
imp 3368 89
all 3369
imp 3370 89
imp 1406 359
imp 3371 3372
imp 123 359
imp 355 3374
all 3375
spec 140 51 2635
spec 3376 1354 3377
spec 3373 17 3378
spec 117 51 2635
mp 3371 3379 3380
mp 2156 2635 2635
intro 3382
intro 3383
mp 2161 2635 3384
intro 3385
dne 3386
mp 2156 3381 3387
mp 604 2702 3388
subst 2696 246 17 3389 2726
mp 3018 3367 3390
subst 3016 52 1 3017 3391
subst 2963 2964 17 2965 3392
mp 2857 2933 3393
intro 3394
intro 3395
gen 3396
gen 3397
intro 3398
gen 3399
mp 2633 2846 3400
intro 3401
= 51 1
imp 3403 89
imp 1406 3404
spec 204 51 2635
spec 3405 1 3406
mp 1406 2635 2635
intro 3408
intro 3409
mp 1412 2635 3410
intro 3411
dne 3412
mp 1406 3407 3413
refl 1
law 3415
subst 1163 1 51 2635 3416
mp 3403 3414 3417
intro 3418
spec 1318 1 2635
mp 1317 3420 2635
mp 290 3419 3421
intro 3422
intro 3423
gen 3424
mp 2618 3402 3425
intro 3426
= 184 1464
imp 3428 89
all 3429
imp 3430 89
imp 3431 2182
all 3432
all 3433
* 629 281
s 3435
* 3436 5
s 3437
= 775 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 127
= 17 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
imp 3451 89
imp 3434 3452
imp 3453 89
imp 3454 89
imp 261 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 793 2338
all 3466
all 3467
imp 3468 884
imp 3469 89
imp 3470 89
imp 261 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
spec 974 463 2635
spec 3482 463 3483
* 142 479
s 3485
+ 3486 1
= 3487 3438
imp 3488 89
all 3489
imp 3490 89
+ 3443 3485
= 17 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
imp 3499 89
imp 3434 3500
imp 3501 89
imp 3502 89
imp 261 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 184 2169
imp 3512 89
all 3513
imp 3514 89
imp 3515 2338
all 3516
all 3517
s 1640
* 3519 5
s 3520
= 775 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 127
= 17 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 3534 89
imp 3518 3535
imp 3536 89
imp 3537 89
imp 261 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
* 5 17
+ 3547 17
= 42 3548
+ 2080 1
= 8 3550
= 5 2080
imp 3551 3552
spec 40 1 2635
spec 39 3547 3554
spec 3553 17 3555
+ 5 127
= 3557 1
* 1 127
+ 2080 127
= 3559 3560
= 1 183
subst 3562 6 142 2635 2821
refl 142
law 3564
subst 3088 142 6 3563 3565
= 266 1
+ 51 5
* 3568 17
+ 51 17
* 3570 127
= 3571 1
+ 17 3547
+ 1 127
= 128 3574
spec 15 17 2635
spec 3575 3547 3576
* 51 17
+ 3578 3547
* 51 127
+ 3580 2080
+ 1 2080
= 3581 3582
spec 56 17 2635
refl 3579
law 3585
subst 3583 3578 17 3584 3586
* 3570 1
+ 55 70
= 3588 3589
* 3568 1
+ 55 59
= 3591 3592
all 3593
spec 80 51 2635
spec 3594 5 3595
spec 3590 17 3596
subst 3572 3579 3573 3587 3597
subst 3572 3573 3548 3577 3598
= 266 3559
= 25 42
spec 15 5 2635
spec 3601 51 3602
+ 17 51
= 1 3604
= 3604 1
+ 17 0
s 3607
= 3608 208
add0 5
law 3610
refl 2713
law 3612
subst 3609 2712 5 3611 3613
addS 5 0
law 3615
subst 3606 2713 6 3614 3616
refl 2707
law 3618
subst 3605 2707 6 3617 3619
subst 2695 2707 3568 3603 3620
* 6 17
refl 3622
law 3623
subst 3600 6 3568 3621 3624
subst 3567 3569 3548 3599 3625
subst 3561 6 142 3566 3626
= 1816 142
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
= 3191 479
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
+ 899 1
= 3638 2773
imp 3639 89
all 3640
imp 3641 89
+ 2778 281
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 2771 3651
imp 3652 89
imp 3653 89
imp 261 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
* 479 127
= 3574 3663
imp 3546 3664
imp 3662 3665
imp 3637 3666
imp 3190 3667
= 1402 629
imp 3669 89
all 3670
imp 3671 89
= 1 629
imp 1407 3673
imp 871 3674
all 3675
imp 3676 89
imp 3672 3677
imp 3678 89
* 629 1
= 3680 281
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
= 184 1179
imp 3686 89
all 3687
imp 3688 89
imp 3689 2899
all 3690
all 3691
* 2381 5
s 3693
= 672 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 142
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3707 89
imp 3692 3708
imp 3709 89
imp 3710 89
imp 261 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
= 184 2325
imp 3720 89
all 3721
imp 3722 89
v n12
* 3724 2324
= 59 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 291
all 3730
imp 3731 311
imp 3731 89
imp 3733 325
imp 3734 89
imp 3732 3735
imp 3736 89
imp 280 3737
imp 3723 3738
all 3739
all 3740
s 1464
* 3742 5
s 3743
= 775 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 127
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3741 3758
imp 3759 89
imp 3760 89
imp 261 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
* 281 5
= 13 3770
imp 3769 3771
imp 3719 3772
imp 3685 3773
imp 3679 3774
all 3775
= 1402 800
imp 3777 89
all 3778
imp 3779 89
= 1 800
imp 1407 3781
imp 1036 3782
all 3783
imp 3784 89
imp 3780 3785
imp 3786 89
* 800 1
= 3788 127
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
* 3724 629
= 184 3794
imp 3795 89
all 3796
imp 3797 89
v n13
* 3799 800
= 59 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 291
all 3805
imp 3806 311
imp 3806 89
imp 3808 325
imp 3809 89
imp 3807 3810
imp 3811 89
imp 280 3812
imp 3798 3813
all 3814
all 3815
* 1179 479
s 3817
* 3818 5
s 3819
= 775 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 127
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 89
imp 3816 3834
imp 3835 89
imp 3836 89
imp 261 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
* 629 5
= 13 3846
imp 3845 3847
imp 1639 3848
imp 3793 3849
imp 3787 3850
all 3851
all 3852
spec 2581 142 2635
spec 3853 127 3854
spec 3776 17 3855
spec 3668 1 3856
mp 3094 3857 2635
mp 3632 3858 2635
mp 2753 3859 2635
mp 3463 3860 2635
subst 3558 161 3548 3627 3861
mp 3549 3556 3862
subst 3546 1 3547 3863 2635
mp 3511 2635 3864
intro 3865
gen 3866
mp 3465 3484 3867
intro 3868
dne 3869
intro 3870
intro 3871
intro 3872
intro 3873
gen 3874
gen 3875
gen 3876
gen 3877
mp 2615 3427 3878
intro 3879
imp 1644 880
all 3881
all 3882
* 281 142
s 3884
+ 3885 1
= 3886 1651
imp 3887 89
all 3888
imp 3889 89
+ 1656 3884
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 3898 89
imp 3883 3899
imp 3900 89
imp 3901 89
imp 261 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
+ 127 142
s 3911
+ 3912 1
= 3913 1651
imp 3914 89
all 3915
imp 3916 89
+ 1656 3911
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3925 89
imp 3883 3926
imp 3927 89
imp 3928 89
imp 261 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3431 1045
all 3938
all 3939
+ 142 479
s 3941
+ 3942 1
= 3943 3438
imp 3944 89
all 3945
imp 3946 89
+ 3443 3941
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 3940 3956
imp 3957 89
imp 3958 89
imp 261 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3940 3452
imp 3968 89
imp 3969 89
imp 261 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
+ 5 17
= 3979 1
imp 3978 3980
imp 3967 3981
imp 3515 1192
all 3983
all 3984
= 672 3521
imp 3986 89
all 3987
imp 3988 89
+ 3526 142
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 89
imp 3985 3998
imp 3999 89
imp 4000 89
imp 261 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3985 3535
imp 4010 89
imp 4011 89
imp 261 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 119
imp 4009 4021
all 4022
spec 2928 463 2929
spec 4023 13 4024
spec 3982 163 4025
= 672 3438
imp 4027 89
all 4028
imp 4029 89
+ 3443 142
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 89
imp 3434 4039
imp 4040 89
imp 4041 89
imp 261 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
= 2220 3438
imp 4051 89
all 4052
imp 4053 89
+ 3443 2218
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 3940 4063
imp 4064 89
imp 4065 89
imp 261 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 2687 4074
imp 4050 4075
imp 3518 3998
imp 4077 89
imp 4078 89
imp 261 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
= 2220 3521
imp 4088 89
all 4089
imp 4090 89
+ 3526 2218
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 89
imp 3985 4100
imp 4101 89
imp 4102 89
imp 261 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 2883 4111
imp 4087 4112
all 4113
* 2324 629
= 184 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 3738
all 4120
all 4121
* 833 479
s 4123
* 4124 5
s 4125
= 672 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 142
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 89
imp 4122 4140
imp 4141 89
imp 4142 89
imp 261 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4119 2899
all 4152
all 4153
= 2220 4126
imp 4155 89
all 4156
imp 4157 89
+ 4131 2218
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4158 4164
imp 4165 89
imp 4166 89
imp 4154 4167
imp 4168 89
imp 4169 89
imp 261 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 2924 4178
imp 4151 4179
all 4180
all 4181
= 1816 5
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
* 3799 833
= 59 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 291
all 4193
imp 4194 311
imp 4194 89
imp 4196 325
imp 4197 89
imp 4195 4198
imp 4199 89
imp 280 4200
imp 3798 4201
all 4202
all 4203
= 672 3820
imp 4205 89
all 4206
imp 4207 89
+ 3825 142
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
imp 4204 4217
imp 4218 89
imp 4219 89
imp 261 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 3798 1045
all 4229
all 4230
= 2220 3820
imp 4232 89
all 4233
imp 4234 89
+ 3825 2218
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 4231 4244
imp 4245 89
imp 4246 89
imp 261 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 1075 4255
imp 4228 4256
all 4257
all 4258
all 4259
imp 4187 4260
imp 3094 4261
spec 2560 127 2635
spec 4262 17 4263
mp 2572 4264 2635
mp 2573 4265 2635
spec 4182 17 4266
spec 4114 1 4267
spec 4076 5 4268
mp 1676 4269 2635
mp 1639 4270 2635
mp 3937 4026 4271
* 479 800
= 184 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 1045
all 4278
all 4279
+ 1594 1
* 127 281
s 4282
* 4283 5
s 4284
= 4281 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 1593
= 17 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
imp 4298 89
imp 4280 4299
imp 4300 89
imp 4301 89
imp 261 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
* 479 833
= 184 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 1192
all 4316
all 4317
* 127 629
s 4319
* 4320 5
s 4321
= 1592 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 1590
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
imp 4318 4336
imp 4337 89
imp 4338 89
imp 261 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
all 4347
imp 2687 4348
spec 1624 17 2635
spec 4349 5 4350
mp 1639 4351 2635
spec 4310 127 4352
mp 3910 4272 4353
intro 4354
intro 4355
intro 4356
intro 4357
gen 4358
gen 4359
gen 4360
gen 4361
mp 2582 3880 4362
intro 4363
* 833 1125
= 184 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 2182
all 4370
all 4371
* 629 673
s 4373
* 4374 5
s 4375
= 672 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 142
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
imp 4389 89
imp 4372 4390
imp 4391 89
imp 4392 89
imp 261 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4369 1045
all 4402
all 4403
= 2220 4376
imp 4405 89
all 4406
imp 4407 89
+ 4381 2218
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 4416 89
imp 4404 4417
imp 4418 89
imp 4419 89
imp 261 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 1160 4428
imp 4401 4429
all 4430
all 4431
imp 2248 4432
all 4433
* 800 0
= 184 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 1477
all 4440
all 4441
* 281 0
s 4443
* 4444 5
s 4445
= 672 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 142
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
imp 4459 89
imp 4442 4460
imp 4461 89
imp 4462 89
imp 261 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 265 880
all 4472
all 4473
imp 4474 1014
imp 4475 89
imp 4476 89
imp 261 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4439 880
all 4486
all 4487
= 2220 4446
imp 4489 89
all 4490
imp 4491 89
+ 4451 2218
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4500 89
imp 4488 4501
imp 4502 89
imp 4503 89
imp 261 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4485 4512
imp 4471 4513
all 4514
all 4515
ind 2248
imp 1032 2182
all 4518
all 4519
imp 4520 1107
imp 4521 89
imp 4522 89
imp 261 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 265 1045
all 4532
all 4533
imp 4534 1014
imp 4535 89
imp 4536 89
imp 261 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
= 2220 1050
imp 4546 89
all 4547
imp 4548 89
+ 1055 2218
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 1048 4558
imp 4559 89
imp 4560 89
imp 261 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4545 4569
imp 4531 4570
all 4571
all 4572
* 5 0
* 17 0
= 1 4575
mul0 5
law 4577
refl 4574
law 4579
subst 4576 4574 0 4578 4580
= 1 18
= 13 5
imp 265 1477
all 4584
all 4585
= 672 248
imp 4587 89
all 4588
imp 4589 89
+ 253 142
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 4586 4599
imp 4600 89
imp 4601 89
imp 261 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 265 2182
all 4611
all 4612
imp 4613 1014
imp 4614 89
imp 4615 89
imp 261 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 206
spec 1027 463 2635
spec 4625 5 4626
mp 4610 4627 2635
refl 5
law 4629
subst 1696 5 0 4628 4630
spec 3 1 2635
subst 4583 0 5 4631 4632
refl 8
law 4634
subst 4582 8 1 4633 4635
subst 4545 1 8 4636 2635
intro 4637
intro 4638
gen 4639
gen 4640
subst 4573 0 4574 4581 4641
mp 4516 4517 4642
= 127 208
imp 4644 89
all 4645
spec 213 17 2635
= 0 17
= 0 1
imp 4649 89
imp 359 4650
spec 204 0 2635
spec 4651 17 4652
mp 604 4653 3388
refl 17
law 4655
subst 1738 17 0 2635 4656
mp 4648 4654 4657
intro 4658
mp 2047 4647 4659
* 1179 2381
= 184 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 2338
all 4666
all 4667
* 800 899
s 4669
* 4670 5
s 4671
= 672 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 142
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4685 89
imp 4668 4686
imp 4687 89
imp 4688 89
imp 261 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4665 1192
all 4698
all 4699
= 2220 4672
imp 4701 89
all 4702
imp 4703 89
+ 4677 2218
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
imp 4700 4713
imp 4714 89
imp 4715 89
imp 261 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 2516 4724
imp 4697 4725
all 4726
all 4727
imp 1032 3738
all 4729
all 4730
imp 4731 1107
imp 4732 89
imp 4733 89
imp 261 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
s 833
= 184 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 2899
all 4748
all 4749
s 1125
* 4751 5
s 4752
= 775 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 127
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
imp 4750 4767
imp 4768 89
imp 4769 89
imp 261 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 2902 4558
imp 4779 89
imp 4780 89
imp 261 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4778 4789
imp 4742 4790
all 4791
all 4792
+ 163 208
* 127 6
* 1 17
+ 4796 6
* 1 183
= 4797 4798
refl 127
law 4800
subst 2566 127 208 2635 4801
+ 3622 6
= 4803 1
+ 64 5
+ 1 4805
+ 51 4806
* 208 6
* 6 183
= 1 4809
= 4809 1
* 246 3568
* 3568 3570
= 4813 1
+ 1 64
+ 3568 4815
+ 5 3547
+ 3570 4817
= 4818 1
+ 5 4815
+ 51 4820
+ 17 4817
+ 51 4822
= 4823 246
= 4822 1
+ 5 64
+ 1 4826
+ 5 3573
= 4828 8
spec 3601 64 3602
refl 4827
law 4831
subst 4829 4826 4805 4830 4832
+ 127 8
+ 5 128
= 4834 4835
all 4836
spec 34 5 2635
spec 4837 1 4838
spec 32 64 4839
subst 4825 4827 4806 4833 4840
refl 4821
law 4842
subst 4824 4820 4806 4841 4843
+ 3570 1
+ 51 25
= 4845 4846
+ 3568 1
+ 51 8
= 4848 4849
all 4850
spec 23 51 2635
spec 4851 5 4852
spec 4847 4815 4853
subst 4819 4821 4807 4844 4854
* 51 3568
* 1 3568
+ 4856 4857
* 51 3570
* 5 3570
+ 4859 4860
= 4861 1
+ 3568 4857
+ 3570 4860
= 4864 4845
= 4860 1
+ 52 64
* 5 51
+ 4868 3547
+ 1 3547
= 4869 4870
refl 4867
law 4872
subst 4871 52 1 3017 4873
* 5 246
+ 4868 59
= 4875 4876
spec 74 1 2635
spec 73 51 4878
spec 4877 5 4879
subst 4866 4867 4815 4874 4880
refl 4863
law 4882
subst 4865 4857 4815 4881 4883
+ 1 4860
= 4861 4885
= 4859 1
* 51 51
+ 4888 247
+ 4888 3578
= 4890 1
+ 51 247
+ 51 3578
= 4893 246
spec 56 5 2635
refl 4892
law 4896
subst 4894 247 5 4895 4897
+ 1 3578
= 4890 4899
spec 56 51 2635
refl 4889
law 4902
subst 4900 4888 51 4901 4903
subst 4891 4892 3568 4898 4904
* 51 246
+ 4888 55
= 4906 4907
* 51 8
+ 247 55
= 4909 4910
all 4911
spec 74 51 2635
spec 4912 51 4913
spec 4908 5 4914
subst 4887 4889 3568 4905 4915
refl 4858
law 4917
subst 4886 4856 3568 4916 4918
subst 4862 4863 4816 4884 4919
spec 3594 1 3595
spec 3593 3568 4921
subst 4814 4858 4816 4920 4922
subst 4814 4816 4807 4855 4923
* 246 6
* 3568 183
= 4926 3591
refl 4925
law 4928
subst 4927 6 3568 3621 4929
= 4809 4798
refl 4808
law 4932
subst 4931 208 246 2726 4933
subst 4811 4925 4812 4930 4934
subst 4811 4812 4807 4924 4935
subst 4810 4808 4807 4936 4933
+ 4805 246
+ 3548 3568
= 4939 1
+ 51 13
+ 64 4941
+ 51 3979
+ 3547 4943
= 4944 1
+ 64 13
+ 51 4946
+ 3547 3979
+ 51 4948
= 4949 246
+ 3547 8
+ 3547 1
+ 5 4952
= 4951 4953
+ 2080 8
+ 5 3550
= 4955 4956
all 4957
spec 34 64 2635
spec 4958 1 4959
spec 4954 5 4960
refl 4947
law 4962
subst 4950 4946 4806 4961 4963
+ 3547 246
+ 51 4952
= 4965 4966
spec 4958 51 4959
spec 4967 13 4968
subst 4945 4947 4807 4964 4969
+ 5 246
+ 64 4971
+ 17 3568
+ 3547 4973
= 4974 4952
= 4973 1
+ 51 18
= 4977 246
spec 3601 1 3602
refl 4849
law 4980
subst 4978 8 13 4979 4981
+ 17 246
= 4983 4846
spec 4837 51 4838
spec 4984 1 4985
subst 4976 4849 4941 4982 4986
refl 4972
law 4988
subst 4975 4971 4941 4987 4989
+ 3548 1
+ 3547 25
= 4991 4992
+ 2080 5
+ 4994 1
= 4995 4955
all 4996
spec 23 64 2635
spec 4997 5 4998
spec 4993 246 4999
subst 4940 4972 4942 4990 5000
subst 4940 4942 4807 4970 5001
+ 4805 208
+ 3548 6
= 5004 4991
refl 5003
law 5006
subst 5005 208 246 2726 5007
+ 1 6
= 4803 5009
* 208 5
= 3622 1
* 246 5
= 3569 1
+ 247 64
= 3579 4870
refl 5015
law 5017
subst 5016 247 5 4895 5018
spec 3593 5 4921
subst 5014 5015 4826 5019 5020
subst 5014 4826 4805 4830 5021
= 3622 4796
refl 5011
law 5024
subst 5023 208 246 2726 5025
subst 5012 5013 4805 5022 5026
+ 5011 208
refl 5028
law 5029
subst 5010 5011 4805 5027 5030
subst 4804 5003 4938 5008 5031
subst 4804 4938 4807 5002 5032
subst 4804 4807 4808 4937 5033
subst 4799 208 127 4802 5034
* 2324 833
+ 5036 1125
= 184 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 3738
all 5042
all 5043
+ 2164 673
s 5045
* 5046 5
s 5047
= 672 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 142
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
imp 5044 5062
imp 5063 89
imp 5064 89
imp 261 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5041 2899
all 5074
all 5075
= 2220 5048
imp 5077 89
all 5078
imp 5079 89
+ 5053 2218
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
imp 5088 89
imp 5076 5089
imp 5090 89
imp 5091 89
imp 261 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 4778 5100
imp 5073 5101
all 5102
all 5103
imp 1952 5104
= 184 2454
imp 5106 89
all 5107
imp 5108 89
imp 5109 2338
all 5110
all 5111
s 2463
* 5113 5
s 5114
= 672 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 142
= 17 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
imp 5128 89
imp 5112 5129
imp 5130 89
imp 5131 89
imp 261 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 1246 2676
imp 5141 89
imp 5142 89
imp 261 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5109 1192
all 5152
all 5153
= 2220 5115
imp 5155 89
all 5156
imp 5157 89
+ 5120 2218
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 5154 5167
imp 5168 89
imp 5169 89
imp 261 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5151 5178
imp 5140 5179
all 5180
all 5181
= 7 281
imp 5183 89
all 5184
imp 5185 89
* 3724 800
+ 5187 1125
= 184 5188
imp 5189 89
all 5190
imp 5191 89
* 3799 3724
= 59 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 291
all 5198
imp 5199 311
imp 5199 89
imp 5201 325
imp 5202 89
imp 5200 5203
imp 5204 89
imp 280 5205
imp 5192 5206
all 5207
all 5208
* 1179 281
+ 5210 673
s 5211
* 5212 5
s 5213
= 672 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 142
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
imp 5227 89
imp 5209 5228
imp 5229 89
imp 5230 89
imp 261 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
= 59 3724
imp 5240 89
all 5241
imp 5242 89
imp 5243 291
all 5244
imp 5245 311
imp 5245 89
imp 5247 325
imp 5248 89
imp 5246 5249
imp 5250 89
imp 280 5251
imp 2385 5252
all 5253
all 5254
imp 5255 2505
imp 5256 89
imp 5257 89
imp 261 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5192 5252
all 5267
all 5268
= 2220 5214
imp 5270 89
all 5271
imp 5272 89
+ 5219 2218
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 5269 5282
imp 5283 89
imp 5284 89
imp 261 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5266 5293
imp 5239 5294
all 5295
all 5296
imp 5186 5297
all 5298
imp 4182 5299
imp 3632 5300
imp 3094 5301
= 3191 17
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
= 7 629
imp 5308 89
all 5309
imp 5310 89
+ 3800 1125
= 184 5312
imp 5313 89
all 5314
imp 5315 89
v n14
* 5317 1179
= 59 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 291
all 5323
imp 5324 311
imp 5324 89
imp 5326 325
imp 5327 89
imp 5325 5328
imp 5329 89
imp 280 5330
imp 5316 5331
all 5332
all 5333
* 2324 281
+ 5335 673
s 5336
* 5337 5
s 5338
= 672 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 142
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5334 5353
imp 5354 89
imp 5355 89
imp 261 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5316 1192
all 5365
all 5366
= 2220 5339
imp 5368 89
all 5369
imp 5370 89
+ 5344 2218
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 5367 5380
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
imp 2516 5391
imp 5364 5392
all 5393
all 5394
imp 5311 5395
all 5396
imp 4259 5397
imp 5307 5398
imp 3190 5399
all 5400
spec 2554 127 2635
spec 5401 17 5402
spec 5302 5 5403
mp 2572 5404 2635
mp 2573 5405 2635
mp 5182 5406 2635
spec 5105 1 5407
imp 2696 201
spec 125 208 2635
spec 5409 127 5410
mp 2583 5411 4802
mp 1911 5408 5412
subst 4793 4794 4795 5035 5413
mp 4728 2635 5414
intro 5415
gen 5416
mp 4646 4660 5417
intro 5418
dne 5419
intro 5420
gen 5421
mp 4434 4643 5422
intro 5423
intro 5424
gen 5425
gen 5426
mp 2561 4364 5427
intro 5428
= 295 142
imp 5430 89
all 5431
imp 5432 89
+ 2454 4751
= 184 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 2338
all 5439
all 5440
+ 2463 1133
s 5442
* 5443 5
s 5444
= 672 5445
imp 5446 89
all 5447
imp 5448 89
* 1 5445
+ 5450 142
= 17 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5449 5456
imp 5457 89
imp 5458 89
imp 5441 5459
imp 5460 89
imp 5461 89
imp 261 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5438 1192
all 5471
all 5472
= 2220 5445
imp 5474 89
all 5475
imp 5476 89
+ 5450 2218
= 17 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 5485 89
imp 5473 5486
imp 5487 89
imp 5488 89
imp 261 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 2516 5497
imp 5470 5498
all 5499
all 5500
imp 5433 5501
imp 2548 5502
all 5503
+ 2164 51
= 184 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 2182
all 5510
all 5511
+ 2186 51
s 5513
* 5514 5
s 5515
= 672 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 142
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
imp 5529 89
imp 5512 5530
imp 5531 89
imp 5532 89
imp 261 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5509 1045
all 5542
all 5543
= 2220 5516
imp 5545 89
all 5546
imp 5547 89
+ 5521 2218
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
imp 5544 5557
imp 5558 89
imp 5559 89
imp 261 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 1160 5568
imp 5541 5569
all 5570
all 5571
imp 604 5572
ind 2548
imp 1032 2338
all 5575
all 5576
imp 5577 1107
imp 5578 89
imp 5579 89
imp 261 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 1276 4558
imp 5589 89
imp 5590 89
imp 261 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 2516 5599
imp 5588 5600
all 5601
all 5602
+ 70 51
s 163
= 5605 1
+ 51 4796
+ 163 51
= 1 5608
= 5608 1
+ 4796 51
* 5 127
+ 5612 1
+ 1 5612
= 5613 5614
spec 15 4796 2635
spec 5615 51 5616
= 5608 2704
= 368 3559
spec 66 17 2635
spec 5619 1 5620
refl 5604
law 5622
subst 5618 70 4796 5621 5623
subst 5610 5611 5607 5617 5624
subst 5609 5604 5607 5625 5623
s 4796
+ 5612 51
= 1 5628
= 5628 1
+ 4796 0
s 5631
+ 5612 0
s 5633
= 5634 208
add0 4796
law 5636
refl 5632
law 5638
subst 5635 5631 4796 5637 5639
addS 4796 0
law 5641
subst 5630 5632 5627 5640 5642
refl 5611
law 5644
subst 5629 5611 5627 5643 5645
= 5605 208
refl 517
law 5648
subst 5647 70 4796 5621 5649
subst 5606 5627 5611 5646 5650
subst 5606 5611 5607 5617 5651
subst 5606 5607 5604 5626 5652
imp 3202 2338
all 5654
all 5655
= 672 3223
imp 5657 89
all 5658
imp 5659 89
+ 3228 142
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 89
imp 5656 5669
imp 5670 89
imp 5671 89
imp 261 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 3202 1192
all 5681
all 5682
= 2220 3223
imp 5684 89
all 5685
imp 5686 89
+ 3228 2218
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 5683 5696
imp 5697 89
imp 5698 89
imp 261 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 1287 5707
imp 5680 5708
all 5709
all 5710
s 3198
= 184 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 2338
all 5717
all 5718
s 3221
* 5720 5
s 5721
= 672 5722
imp 5723 89
all 5724
imp 5725 89
* 1 5722
+ 5727 142
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5726 5733
imp 5734 89
imp 5735 89
imp 5719 5736
imp 5737 89
imp 5738 89
imp 261 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 1129 1192
all 5748
all 5749
imp 5750 1149
imp 5751 89
imp 5752 89
imp 261 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5716 1192
all 5762
all 5763
= 2220 5722
imp 5765 89
all 5766
imp 5767 89
+ 5727 2218
= 17 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
imp 5776 89
imp 5764 5777
imp 5778 89
imp 5779 89
imp 261 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5761 5788
imp 5747 5789
all 5790
all 5791
imp 5711 5792
imp 2573 5793
imp 2572 5794
= 1816 17
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
* 3724 833
= 59 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 291
all 5806
imp 5807 311
imp 5807 89
imp 5809 325
imp 5810 89
imp 5808 5811
imp 5812 89
imp 280 5813
imp 4119 5814
all 5815
all 5816
imp 5817 4140
imp 5818 89
imp 5819 89
imp 261 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 4119 1045
all 5829
all 5830
imp 5831 4167
imp 5832 89
imp 5833 89
imp 261 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 1075 5842
imp 5828 5843
all 5844
all 5845
s 4115
= 184 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 5814
all 5852
all 5853
s 4124
* 5855 5
s 5856
= 672 5857
imp 5858 89
all 5859
imp 5860 89
* 1 5857
+ 5862 142
= 17 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5861 5868
imp 5869 89
imp 5870 89
imp 5854 5871
imp 5872 89
imp 5873 89
imp 261 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5851 1045
all 5883
all 5884
= 2220 5857
imp 5886 89
all 5887
imp 5888 89
+ 5862 2218
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 89
imp 5885 5898
imp 5899 89
imp 5900 89
imp 261 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 1160 5909
imp 5882 5910
all 5911
all 5912
imp 5846 5913
imp 5800 5914
imp 3094 5915
all 5916
spec 2320 17 2635
spec 5917 5 5918
spec 5795 1 5919
mp 2162 5920 2635
mp 2163 5921 2635
mp 2248 5922 2635
subst 5603 517 5604 5653 5923
intro 5924
mp 5573 5574 5925
s 4794
s 208
+ 163 5928
+ 161 6
s 5930
= 5931 1
+ 51 5614
+ 51 5933
+ 161 294
= 1 5935
= 5935 1
+ 51 246
+ 5612 5938
+ 51 3568
+ 2075 5940
= 5941 1
+ 5612 246
+ 51 5943
+ 2075 3568
+ 51 5945
= 5946 246
= 5945 1
+ 51 5613
+ 2075 5
+ 51 5950
= 5951 246
+ 2075 1
+ 1 2075
= 5953 5954
spec 15 5612 2635
spec 5955 1 5956
refl 5949
law 5958
subst 5952 5613 5614 5957 5959
+ 2075 246
+ 51 5953
= 5961 5962
+ 1593 8
+ 1593 1
+ 5 5965
= 5964 5966
all 5967
spec 34 5612 2635
spec 5968 51 5969
spec 5963 1 5970
subst 5948 5949 5933 5960 5971
refl 5944
law 5973
subst 5947 5943 5933 5972 5974
spec 5963 246 5970
subst 5942 5944 5934 5975 5976
+ 5612 5928
+ 2075 294
= 5979 5953
= 294 1
+ 246 51
+ 3568 51
= 5983 1
+ 51 2704
+ 51 2707
= 5986 246
refl 5985
law 5988
subst 5987 2704 246 2706 5989
spec 4851 1 4852
spec 4850 51 5991
subst 5984 5985 5938 5990 5992
s 246
= 1 5983
+ 246 0
s 5996
+ 3568 0
s 5998
= 5999 208
add0 246
law 6001
refl 5997
law 6003
subst 6000 5996 246 6002 6004
addS 246 0
law 6006
subst 5984 5997 5994 6005 6007
refl 5982
law 6009
subst 5995 5982 5994 6008 6010
= 294 208
refl 5928
law 6013
subst 6012 208 246 2726 6014
subst 5981 5994 5982 6011 6015
subst 5981 5982 5938 5993 6016
refl 5978
law 6018
subst 5980 5928 5938 6017 6019
+ 1 294
= 5935 6021
* 1 142
= 1849 6023
spec 66 127 2635
spec 6024 5 6025
refl 5929
law 6027
subst 6022 163 5612 6026 6028
subst 5937 5978 5939 6020 6029
subst 5937 5939 5934 5977 6030
subst 5936 5929 5934 6031 6028
+ 5933 51
+ 5 2075
+ 51 6034
+ 6035 51
= 6036 1
+ 5614 51
+ 51 6038
+ 6034 51
+ 51 6040
= 6041 246
= 6040 1
+ 51 5612
+ 1 6044
= 4971 4849
spec 34 1 2635
spec 33 51 6047
spec 6046 5612 6048
+ 1 5628
+ 2075 51
+ 5 6051
= 6052 8
spec 5955 51 5956
refl 6050
law 6055
subst 6053 5628 6044 6054 6056
+ 6034 1
+ 5 5953
= 6058 6059
spec 23 1 2635
spec 22 5612 6061
spec 6060 51 6062
subst 6043 6050 6045 6057 6063
subst 6043 6045 5933 6049 6064
refl 6039
law 6066
subst 6042 6038 5933 6065 6067
+ 6035 1
+ 51 6058
= 6069 6070
spec 4851 5614 4852
spec 6071 51 6072
subst 6037 6039 5934 6068 6073
s 5933
= 1 6036
+ 5933 0
s 6077
+ 6035 0
s 6079
= 6080 208
add0 5933
law 6082
refl 6078
law 6084
subst 6081 6077 5933 6083 6085
addS 5933 0
law 6087
subst 6037 6078 6075 6086 6088
refl 6033
law 6090
subst 6076 6033 6075 6089 6091
= 5931 208
= 5930 1
+ 5612 208
+ 2075 6
= 6096 5953
refl 6095
law 6098
subst 6097 208 246 2726 6099
= 5930 5009
refl 4794
law 6102
subst 6101 163 5612 6026 6103
subst 6094 6095 5943 6100 6104
subst 6094 5943 5933 5972 6105
refl 5927
law 6107
subst 6093 4794 5933 6106 6108
subst 5932 6075 6033 6092 6109
subst 5932 6033 5934 6074 6110
subst 5932 5934 5929 6032 6111
+ 3663 183
= 59 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 290
imp 483 6118
all 6119
+ 3884 413
= 59 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 290
imp 285 6126
all 6127
+ 5036 2381
= 184 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 3738
all 6134
all 6135
+ 2164 899
s 6137
* 6138 5
s 6139
= 672 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 142
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
imp 6153 89
imp 6136 6154
imp 6155 89
imp 6156 89
imp 261 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6133 2899
all 6166
all 6167
= 2220 6140
imp 6169 89
all 6170
imp 6171 89
+ 6145 2218
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
imp 6168 6181
imp 6182 89
imp 6183 89
imp 261 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 2924 6192
imp 6165 6193
all 6194
all 6195
s 6129
= 184 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 3738
all 6202
all 6203
s 6138
* 6205 5
s 6206
= 672 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 142
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
imp 6220 89
imp 6204 6221
imp 6222 89
imp 6223 89
imp 261 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6201 2899
all 6233
all 6234
= 2220 6207
imp 6236 89
all 6237
imp 6238 89
+ 6212 2218
= 17 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6239 6245
imp 6246 89
imp 6247 89
imp 6235 6248
imp 6249 89
imp 6250 89
imp 261 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 2924 6259
imp 6232 6260
all 6261
all 6262
imp 6196 6263
imp 6128 6264
imp 1243 5206
all 6266
all 6267
imp 6268 1262
imp 6269 89
imp 6270 89
imp 261 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 1032 5252
all 6280
all 6281
imp 6282 1064
imp 6283 89
imp 6284 89
imp 261 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 1243 5252
all 6294
all 6295
imp 6296 2365
imp 6297 89
imp 6298 89
imp 261 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6293 6307
imp 6279 6308
all 6309
all 6310
imp 2385 5206
all 6312
all 6313
imp 6314 2405
imp 6315 89
imp 6316 89
imp 261 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 5255 2432
imp 6326 89
imp 6327 89
imp 261 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6293 6336
imp 6325 6337
all 6338
all 6339
imp 6311 6340
imp 991 6341
all 6342
imp 1243 5331
all 6344
all 6345
imp 6346 1262
imp 6347 89
imp 6348 89
imp 261 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 2377
all 6358
all 6359
imp 2385 5331
all 6361
all 6362
imp 6363 2405
imp 6364 89
imp 6365 89
imp 261 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 2444
all 6375
all 6376
imp 6360 6377
imp 873 6378
all 6379
all 6380
spec 2452 127 2635
spec 6381 17 6382
spec 6343 4794 6383
spec 6265 6 6384
= 1816 6113
imp 6386 89
all 6387
imp 6388 89
+ 296 1
= 6390 183
imp 6391 89
all 6392
imp 6393 89
spec 196 6 2635
= 2804 183
imp 6396 89
all 6397
imp 6398 89
= 6390 479
imp 6400 89
all 6401
imp 6402 89
= 941 281
imp 6404 89
all 6405
imp 6406 89
+ 281 1
= 6408 5
imp 6409 89
all 6410
imp 6411 89
= 941 5
imp 6413 89
all 6414
imp 6415 89
imp 6412 6416
imp 6407 6417
+ 907 1
= 6419 17
imp 6420 89
all 6421
imp 6422 89
= 6419 5
imp 6424 89
all 6425
imp 6426 89
imp 123 6427
imp 6423 6428
all 6429
spec 140 294 2635
spec 6430 142 6431
spec 6418 6 6432
mp 6403 6433 2635
= 6 0
imp 6435 89
= 1816 183
imp 6437 89
all 6438
imp 6439 89
= 3191 5
imp 6441 89
all 6442
imp 6443 89
imp 207 6412
imp 6444 6445
spec 1302 142 2635
spec 6446 6 6447
= 1816 3663
imp 6449 89
all 6450
imp 6451 89
= 3191 3884
imp 6453 89
all 6454
imp 6455 89
+ 3884 5
= 3191 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 6444
imp 6456 6462
= 3680 17
imp 6464 89
all 6465
imp 6466 89
= 3680 18
imp 6468 89
all 6469
imp 6470 89
= 3680 5
imp 6472 89
all 6473
imp 6474 89
imp 6471 6475
imp 6467 6476
all 6477
spec 1516 142 2635
spec 6478 161 6479
spec 6463 6 6480
= 161 161
spec 6450 17 2635
refl 161
law 6484
mp 6482 6483 6485
intro 6486
mp 6452 6481 6487
mp 6389 6488 2635
mp 6440 6448 6489
nz 5
law 6491
mp 6436 6490 6492
mp 6399 6434 6493
mp 6394 6395 6494
intro 6495
mp 3091 2635 2635
intro 6497
intro 6498
mp 3093 2635 6499
intro 6500
dne 6501
spec 3090 1 6502
mp 483 6503 2635
mp 1407 6504 2635
subst 6125 1 142 6505 2635
mp 6389 6496 6506
intro 6507
dne 6508
intro 6509
intro 6510
gen 6511
mp 6120 6385 6512
= 7 294
imp 6514 89
all 6515
imp 6516 89
= 184 296
imp 6518 89
all 6519
imp 6520 89
= 6390 5
imp 6522 89
all 6523
imp 6524 89
imp 6525 201
imp 6521 6526
= 775 17
imp 6528 89
all 6529
imp 6530 89
= 775 5
imp 6532 89
all 6533
imp 6534 89
imp 123 6535
imp 6531 6536
all 6537
spec 140 208 2635
spec 6538 5928 6539
spec 6527 127 6540
spec 190 1 2635
spec 189 208 6542
spec 117 1 2635
mp 117 6543 6544
mp 6517 6541 6545
mp 5433 6546 2635
mp 1911 2635 6547
mp 2547 6513 6548
subst 4793 5927 5929 6112 6549
intro 6550
intro 6551
gen 6552
mp 5504 5926 6553
intro 6554
intro 6555
intro 6556
gen 6557
gen 6558
gen 6559
mp 2555 5429 6560
intro 6561
imp 2768 3738
all 6563
all 6564
imp 6565 2872
imp 6566 89
imp 6567 89
imp 261 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 793 5206
all 6579
all 6580
imp 6581 884
imp 6582 89
imp 6583 89
imp 261 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
* 479 142
spec 974 6596 2635
spec 6595 127 6597
+ 479 142
s 6599
+ 6600 1
= 6601 4753
imp 6602 89
all 6603
imp 6604 89
+ 4758 6599
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 4750 6614
imp 6615 89
imp 6616 89
imp 261 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 2768 2899
all 6626
all 6627
= 3913 2773
imp 6629 89
all 6630
imp 6631 89
+ 2778 3911
= 17 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6632 6638
imp 6639 89
imp 6640 89
imp 6628 6641
imp 6642 89
imp 6643 89
imp 261 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 285 290
imp 989 6653
all 6654
imp 6655 89
s 1179
= 184 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 5252
all 6662
all 6663
s 2381
* 6665 5
s 6666
= 775 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 127
= 17 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
imp 6680 89
imp 6664 6681
imp 6682 89
imp 6683 89
imp 261 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
= 3979 42
= 59 1640
imp 6694 89
all 6695
imp 6696 89
imp 6697 6653
all 6698
imp 6699 89
= 17 208
imp 6699 6701
imp 6700 1959
imp 6703 89
imp 6702 6704
imp 4747 3738
all 6706
all 6707
= 2729 4753
imp 6709 89
all 6710
imp 6711 89
+ 4758 479
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6712 6718
imp 6719 89
imp 6720 89
imp 6708 6721
imp 6722 89
imp 6723 89
imp 261 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 3689 5206
all 6733
all 6734
imp 6735 3708
imp 6736 89
imp 6737 89
imp 261 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6661 5206
all 6747
all 6748
imp 6749 6681
imp 6750 89
imp 6751 89
imp 261 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 989 290
imp 1468 6761
all 6762
imp 6763 1161
imp 6763 89
imp 6765 1163
imp 6766 89
imp 6764 6767
imp 6768 89
imp 6760 6769
imp 6746 6770
= 184 2324
imp 6772 89
all 6773
imp 6774 89
* 5317 3799
= 59 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 291
all 6781
imp 6782 311
imp 6782 89
imp 6784 325
imp 6785 89
imp 6783 6786
imp 6787 89
imp 280 6788
imp 6775 6789
all 6790
all 6791
* 4743 5
s 6793
= 672 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 142
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
imp 6792 6808
imp 6809 89
imp 6810 89
imp 261 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
s 2324
= 184 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 6789
all 6825
all 6826
s 4743
* 6828 5
s 6829
= 775 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 127
= 17 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
imp 6843 89
imp 6827 6844
imp 6845 89
imp 6846 89
imp 261 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 871 290
imp 2173 6856
all 6857
imp 6858 1161
imp 6858 89
imp 6860 1163
imp 6861 89
imp 6859 6862
imp 6863 89
imp 6855 6864
imp 6819 6865
all 6866
v n15
* 6868 5317
= 59 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 291
all 6874
imp 6875 311
imp 6875 89
imp 6877 325
imp 6878 89
imp 6876 6879
imp 6880 89
imp 280 6881
imp 1032 6882
all 6883
all 6884
imp 6885 1107
imp 6886 89
imp 6887 89
imp 261 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 1129 6882
all 6897
all 6898
imp 6899 1149
imp 6900 89
imp 6901 89
imp 261 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 2329 1076
all 6911
imp 6912 1161
imp 6912 89
imp 6914 1163
imp 6915 89
imp 6913 6916
imp 6917 89
imp 6910 6918
imp 6896 6919
all 6920
all 6921
spec 1172 1648 2635
spec 6922 142 6923
spec 6867 1 6924
spec 6771 17 6925
mp 6576 6926 2635
mp 6732 6927 2635
mp 6703 2635 2635
intro 6929
intro 6930
mp 6705 6928 6931
intro 6932
dne 6933
= 3191 3435
imp 6935 89
all 6936
imp 6937 89
= 3680 1640
imp 6939 89
all 6940
imp 6941 89
imp 1468 1329
all 6943
imp 871 1329
all 6945
imp 6944 6946
imp 6942 6947
= 3788 17
imp 6949 89
all 6950
imp 6951 89
imp 1036 1329
all 6953
imp 1456 6954
imp 6952 6955
all 6956
spec 1462 479 2635
spec 6957 1648 6958
spec 6948 142 6959
* 479 281
= 6961 1648
spec 6936 281 2635
= 1 3435
* 1 629
= 3680 6965
spec 66 281 2635
spec 6966 479 6967
refl 1648
law 6969
subst 6964 1648 6961 6968 6970
mp 6962 6963 6971
intro 6972
mp 6938 6960 6973
mp 6699 6974 2635
mp 6655 2635 6975
intro 6976
mp 6700 6934 6977
subst 1738 17 1 6978 4656
refl 13
law 6980
subst 6693 1 17 6979 6981
imp 3689 5252
all 6983
all 6984
= 775 3694
imp 6986 89
all 6987
imp 6988 89
+ 3699 127
= 17 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6989 6995
imp 6996 89
imp 6997 89
imp 6985 6998
imp 6999 89
imp 7000 89
imp 261 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 871 6761
all 7010
imp 7011 89
imp 7012 6692
imp 7009 7013
= 59 3799
imp 7015 89
all 7016
imp 7017 89
imp 7018 291
all 7019
imp 7020 311
imp 7020 89
imp 7022 325
imp 7023 89
imp 7021 7024
imp 7025 89
imp 280 7026
imp 793 7027
all 7028
all 7029
imp 7030 884
imp 7031 89
imp 7032 89
imp 261 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 903 7027
all 7042
all 7043
imp 7044 923
imp 7045 89
imp 7046 89
imp 261 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 1040 7055
imp 7041 7056
all 7057
spec 938 479 2635
spec 7058 142 7059
spec 7014 13 7060
mp 6652 7061 2635
mp 6656 7062 2635
subst 6692 13 18 6982 7063
mp 6625 2635 7064
intro 7065
s 13
s 3979
= 7068 42
mp 6702 2635 2635
intro 7070
intro 7071
mp 6705 6928 7072
intro 7073
dne 7074
imp 871 6653
all 7076
imp 7077 6656
imp 7078 89
imp 6699 7079
imp 7079 6699
imp 7081 89
imp 7080 7082
imp 6946 89
imp 6954 7084
imp 7085 89
imp 6944 7086
imp 7086 6944
imp 7088 89
imp 7087 7089
imp 7090 89
* 1179 127
= 59 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 1329
all 7097
imp 1183 1329
all 7099
imp 7100 2142
imp 7101 89
imp 7098 7102
imp 7102 7098
imp 7104 89
imp 7103 7105
imp 7106 89
all 7107
spec 2151 281 2635
spec 7108 479 7109
spec 7091 142 7110
mp 7081 2635 2635
intro 7112
intro 7113
mp 7083 7111 7114
intro 7115
dne 7116
mp 7077 2635 2635
mp 6655 7118 2635
intro 7119
mp 7079 7117 7120
mp 6699 7075 7121
subst 1738 17 208 7122 4656
= 7068 1
+ 208 5
+ 6 17
= 1 7126
= 7126 1
+ 246 5
spec 4850 5 5991
= 7126 42
refl 7125
law 7132
subst 7131 208 246 2726 7133
subst 7128 7129 4941 7130 7134
subst 7127 7125 4941 7135 7133
+ 13 51
+ 3979 51
= 7138 1
+ 1 3568
spec 6046 5 6048
+ 1 2707
+ 5 3604
= 7143 8
refl 7142
law 7145
subst 7144 2707 3568 3603 7146
+ 3979 1
= 7148 31
spec 22 5 6061
spec 7149 51 7150
subst 7139 7142 7140 7147 7151
subst 7139 7140 4941 7141 7152
= 1 7138
+ 13 0
s 7155
+ 3979 0
s 7157
= 7158 208
add0 13
law 7160
refl 7156
law 7162
subst 7159 7155 13 7161 7163
addS 13 0
law 7165
subst 7139 7156 7067 7164 7166
refl 7137
law 7168
subst 7154 7137 7067 7167 7169
subst 7124 7137 4941 7153 7170
subst 7124 4941 7125 7136 7171
subst 7069 208 17 7123 7172
= 941 6667
imp 7174 89
all 7175
imp 7176 89
+ 6672 413
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7185 89
imp 6664 7186
imp 7187 89
imp 7188 89
imp 261 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7011 7197
imp 7009 7198
imp 7044 954
imp 7200 89
imp 7201 89
imp 261 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 1038 7210
imp 7041 7211
all 7212
spec 969 479 2635
spec 7213 142 7214
spec 7199 13 7215
mp 6652 7216 2635
mp 6655 7217 2635
subst 6692 7067 18 7173 7218
mp 6625 2635 7219
intro 7220
mp 6656 7066 7221
intro 7222
dne 7223
intro 7224
imp 1243 2899
all 7226
all 7227
imp 7228 1262
imp 7229 89
imp 7230 89
imp 261 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 2768 5252
all 7240
all 7241
imp 7242 2872
imp 7243 89
imp 7244 89
imp 261 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
= 2220 3694
imp 7254 89
all 7255
imp 7256 89
+ 3699 2218
= 17 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 89
imp 6985 7266
imp 7267 89
imp 7268 89
imp 261 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7253 7277
imp 6746 7278
imp 3689 7027
all 7280
all 7281
imp 7282 6998
imp 7283 89
imp 7284 89
imp 261 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 6775 7027
all 7294
all 7295
= 2220 6794
imp 7297 89
all 7298
imp 7299 89
+ 6799 2218
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 89
imp 7296 7309
imp 7310 89
imp 7311 89
imp 261 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7293 7320
imp 6819 7321
all 7322
spec 7323 1 2635
spec 7279 5 7324
mp 6576 7325 2635
mp 7239 7326 2635
mp 6652 7225 7327
mp 6625 2635 7328
intro 7329
gen 7330
mp 6578 6598 7331
intro 7332
dne 7333
intro 7334
intro 7335
gen 7336
gen 7337
intro 7338
intro 7339
gen 7340
gen 7341
gen 7342
gen 7343
mp 2453 6562 7344
intro 7345
= 775 5115
imp 7347 89
all 7348
imp 7349 89
+ 5120 127
= 17 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7350 7356
imp 7357 89
imp 7358 89
imp 5112 7359
imp 7360 89
imp 7361 89
imp 261 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 793 3738
all 7373
all 7374
imp 7375 884
imp 7376 89
imp 7377 89
imp 261 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
spec 974 1943 2635
spec 7389 161 7390
s 2454
= 184 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 1192
all 7397
all 7398
s 5113
* 7400 5
s 7401
= 6601 7402
imp 7403 89
all 7404
imp 7405 89
* 1 7402
+ 7407 6599
= 17 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7406 7413
imp 7414 89
imp 7415 89
imp 7399 7416
imp 7417 89
imp 7418 89
imp 261 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 6628 2872
imp 7428 89
imp 7429 89
imp 261 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 793 5252
all 7441
all 7442
imp 7443 884
imp 7444 89
imp 7445 89
imp 261 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
spec 974 142 2635
spec 7457 127 7458
s 5036
= 184 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 2899
all 7465
all 7466
+ 281 479
s 7468
+ 7469 1
s 2249
* 7471 5
s 7472
= 7470 7473
imp 7474 89
all 7475
imp 7476 89
* 1 7473
+ 7478 7468
= 17 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7477 7484
imp 7485 89
imp 7486 89
imp 7467 7487
imp 7488 89
imp 7489 89
imp 261 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
= 184 5036
imp 7499 89
all 7500
imp 7501 89
imp 7502 2899
all 7503
all 7504
* 2249 5
s 7506
= 2220 7507
imp 7508 89
all 7509
imp 7510 89
* 1 7507
+ 7512 2218
= 17 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
imp 7520 89
imp 7505 7521
imp 7522 89
imp 7523 89
imp 261 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
* 3724 1179
s 7533
= 184 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 5252
all 7539
all 7540
s 7392
* 7542 5
s 7543
= 775 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 127
= 17 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7557 89
imp 7541 7558
imp 7559 89
imp 7560 89
imp 261 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
= 18 3574
= 59 2463
imp 7571 89
all 7572
imp 7573 89
imp 7574 290
imp 6697 7575
all 7576
imp 7577 89
= 127 6
imp 7577 7579
imp 7578 1958
imp 7581 89
imp 7580 7582
imp 7464 3738
all 7584
all 7585
= 3638 7473
imp 7587 89
all 7588
imp 7589 89
+ 7478 281
= 17 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 89
imp 7586 7599
imp 7600 89
imp 7601 89
imp 261 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7502 3738
all 7611
all 7612
= 672 7507
imp 7614 89
all 7615
imp 7616 89
+ 7512 142
= 17 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 89
imp 7613 7626
imp 7627 89
imp 7628 89
imp 261 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
= 184 7533
imp 7638 89
all 7639
imp 7640 89
imp 7641 5206
all 7642
all 7643
* 7392 5
s 7645
= 2729 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 479
= 17 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
imp 7659 89
imp 7644 7660
imp 7661 89
imp 7662 89
imp 261 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7538 5206
all 7672
all 7673
imp 7674 7558
imp 7675 89
imp 7676 89
imp 261 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
= 59 2164
imp 7686 89
all 7687
imp 7688 89
imp 7689 290
imp 1468 7690
all 7691
imp 7692 3562
imp 7692 89
imp 7694 1696
imp 7695 89
imp 7693 7696
imp 7697 89
imp 7685 7698
imp 7671 7699
* 3799 2324
= 184 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 6789
all 7706
all 7707
* 7460 5
s 7709
= 672 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 142
= 17 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
imp 7723 89
imp 7708 7724
imp 7725 89
imp 7726 89
imp 261 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
s 7701
= 184 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 6789
all 7741
all 7742
s 7460
* 7744 5
s 7745
= 775 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 127
= 17 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 89
imp 7743 7760
imp 7761 89
imp 7762 89
imp 261 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
= 59 2454
imp 7772 89
all 7773
imp 7774 89
imp 7775 290
imp 2173 7776
all 7777
imp 7778 1161
imp 7778 89
imp 7780 1163
imp 7781 89
imp 7779 7782
imp 7783 89
imp 7771 7784
imp 7735 7785
all 7786
spec 6922 3884 6923
spec 7787 5 7788
spec 7700 127 7789
mp 7637 7790 2635
mp 7610 7791 2635
mp 7581 2635 2635
intro 7793
intro 7794
mp 7583 7792 7795
intro 7796
dne 7797
= 3680 2186
imp 7799 89
all 7800
imp 7801 89
= 281 51
= 51 281
spec 3405 281 3406
mp 3672 2635 2635
intro 7806
intro 7807
mp 3678 2635 7808
intro 7809
dne 7810
mp 3672 7805 7811
refl 281
law 7813
subst 3673 281 51 2635 7814
mp 7804 7812 7815
intro 7816
= 3680 629
imp 7818 89
all 7819
imp 7820 89
imp 871 7575
= 3680 3435
imp 7823 89
all 7824
imp 7825 89
= 3788 1640
imp 7827 89
all 7828
imp 7829 89
imp 6944 6954
imp 7830 7831
* 833 1
= 7833 17
imp 7834 89
all 7835
imp 7836 89
imp 1456 7100
imp 7837 7838
all 7839
spec 1462 281 2635
spec 7840 1648 7841
spec 7832 3884 7842
= 1648 1648
spec 7824 479 2635
mp 7844 7845 6970
intro 7846
mp 7826 7843 7847
mp 7577 7848 2635
spec 7822 281 7849
spec 92 281 2635
mp 7821 7850 7851
mp 7802 7852 2635
mp 7803 7817 7853
intro 7854
= 3884 3884
spec 7800 142 2635
refl 3884
law 7858
mp 7856 7857 7859
intro 7860
mp 7802 7855 7861
intro 7862
mp 7578 7798 7863
subst 2566 127 5 7864 4801
= 18 25
imp 6655 6701
imp 6656 1959
imp 7868 89
imp 7867 7869
imp 4750 6721
imp 7871 89
imp 7872 89
imp 261 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 6985 3708
imp 7882 89
imp 7883 89
imp 261 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7011 1161
imp 7012 1163
imp 7894 89
imp 7893 7895
imp 7896 89
imp 6692 7897
imp 7892 7898
imp 7296 6808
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
imp 6824 7027
all 7911
all 7912
imp 7913 6844
imp 7914 89
imp 7915 89
imp 261 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 1036 6856
all 7925
imp 7926 1161
imp 7926 89
imp 7928 1163
imp 7929 89
imp 7927 7930
imp 7931 89
imp 7924 7932
imp 7910 7933
all 7934
= 59 5317
imp 7936 89
all 7937
imp 7938 89
imp 7939 291
all 7940
imp 7941 311
imp 7941 89
imp 7943 325
imp 7944 89
imp 7942 7945
imp 7946 89
imp 280 7947
imp 1032 7948
all 7949
all 7950
imp 7951 1107
imp 7952 89
imp 7953 89
imp 261 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 1129 7948
all 7963
all 7964
imp 7965 1149
imp 7966 89
imp 7967 89
imp 261 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 1183 1076
all 7977
imp 7978 1161
imp 7978 89
imp 7980 1163
imp 7981 89
imp 7979 7982
imp 7983 89
imp 7976 7984
imp 7962 7985
all 7986
all 7987
spec 1172 479 2635
spec 7988 142 7989
spec 7935 1 7990
spec 7899 17 7991
mp 7438 7992 2635
mp 7881 7993 2635
mp 7868 2635 2635
intro 7995
intro 7996
mp 7870 7994 7997
intro 7998
dne 7999
mp 6656 8000 2635
subst 1738 17 1 8001 4656
subst 7866 1 17 8002 4635
subst 7570 5 127 7865 8003
imp 989 7575
all 8005
imp 8006 89
imp 7641 5252
all 8008
all 8009
= 775 7646
imp 8011 89
all 8012
imp 8013 89
+ 7651 127
= 17 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
imp 8022 89
imp 8010 8023
imp 8024 89
imp 8025 89
imp 261 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 871 7690
all 8035
imp 8036 89
imp 8037 7569
imp 8034 8038
spec 7058 3884 7059
spec 8039 8 8040
mp 7532 8041 2635
imp 285 6761
all 8043
imp 989 1329
all 8045
imp 398 6761
all 8047
imp 8046 8048
spec 1711 142 2635
spec 8049 479 8050
imp 7574 6761
all 8052
= 1816 2186
imp 8054 89
all 8055
imp 8056 89
= 3191 2463
imp 8058 89
all 8059
imp 8060 89
imp 7689 1329
all 8062
imp 8063 8046
imp 8061 8064
imp 1456 6946
imp 6467 8066
all 8067
spec 1462 142 2635
spec 8068 3884 8069
spec 8065 479 8070
* 142 281
= 8072 3884
spec 8055 281 2635
= 1 2186
spec 6966 142 6967
subst 8075 3884 8072 8076 7859
mp 8073 8074 8077
intro 8078
mp 8057 8071 8079
imp 398 6856
all 8081
imp 6946 8082
spec 1711 479 2635
spec 8083 3884 8084
mp 8006 8085 2635
mp 8053 8080 8086
mp 8044 8051 8087
mp 6655 2635 8088
intro 8089
mp 8007 8042 8090
subst 7569 8 1225 8004 8091
mp 7498 2635 8092
intro 8093
s 18
= 8095 3574
= 8095 25
mp 7867 2635 2635
intro 8098
intro 8099
mp 7870 7994 8100
intro 8101
dne 8102
mp 6655 8103 2635
subst 1738 17 208 8104 4656
= 8095 1
+ 5 208
+ 17 6
= 1 8108
= 8108 1
= 8108 25
refl 8107
law 8112
subst 8111 208 246 2726 8113
subst 8110 4971 4941 4987 8114
subst 8109 8107 4941 8115 8113
= 8095 208
refl 9
law 8118
subst 8117 8 13 4979 8119
subst 8106 7067 7137 7170 8120
subst 8106 7137 4941 7153 8121
subst 8106 4941 8107 8116 8122
subst 8097 208 17 8105 8123
subst 8096 5 127 7865 8124
= 941 7544
imp 8126 89
all 8127
imp 8128 89
+ 7549 413
= 17 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 8137 89
imp 7541 8138
imp 8139 89
imp 8140 89
imp 261 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8036 8149
imp 8034 8150
spec 7213 3884 7214
spec 8151 8 8152
mp 7532 8153 2635
imp 398 7690
all 8155
imp 8063 8156
spec 1711 3884 2635
spec 8157 479 8158
imp 8044 89
imp 7011 8160
imp 8161 89
imp 8053 8162
imp 8162 8053
imp 8164 89
imp 8163 8165
imp 8046 89
imp 6954 8167
imp 8168 89
imp 8063 8169
imp 8169 8063
imp 8171 89
imp 8170 8172
imp 8173 89
spec 7108 142 7109
spec 8174 479 8175
mp 8164 2635 2635
intro 8177
intro 8178
mp 8166 8176 8179
intro 8180
dne 8181
= 3788 629
imp 8183 89
all 8184
imp 8185 89
mp 3784 2635 2635
intro 8187
intro 8188
mp 3786 2635 8189
intro 8190
dne 8191
spec 3783 1 8192
mp 871 8193 2635
mp 1407 8194 2635
subst 871 1 629 8195 2635
mp 8186 2635 8196
intro 8197
dne 8198
intro 8199
intro 8200
gen 8201
mp 7011 2635 8202
spec 8083 142 8084
mp 6655 8204 2635
mp 8044 8203 8205
intro 8206
mp 8162 8182 8207
mp 8053 8159 8208
mp 8006 8154 8209
subst 7569 9 1225 8125 8210
mp 7498 2635 8211
intro 8212
mp 6656 8094 8213
intro 8214
dne 8215
intro 8216
= 1551 7646
imp 8218 89
all 8219
imp 8220 89
+ 7651 1549
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 89
imp 8010 8230
imp 8231 89
imp 8232 89
imp 261 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 7009 8241
imp 7671 8242
= 775 6794
imp 8244 89
all 8245
imp 8246 89
+ 6799 127
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 7296 8256
imp 8257 89
imp 8258 89
imp 261 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 7705 7027
all 8268
all 8269
= 2220 7710
imp 8271 89
all 8272
imp 8273 89
+ 7715 2218
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 8270 8283
imp 8284 89
imp 8285 89
imp 261 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8267 8294
imp 7735 8295
all 8296
spec 8297 5 2635
spec 8243 1 8298
mp 7637 8299 2635
mp 7438 8300 2635
mp 7532 8217 8301
mp 7498 2635 8302
intro 8303
gen 8304
mp 7440 7459 8305
intro 8306
dne 8307
mp 7427 2635 8308
intro 8309
gen 8310
mp 7372 7391 8311
intro 8312
dne 8313
intro 8314
intro 8315
gen 8316
gen 8317
intro 8318
intro 8319
intro 8320
gen 8321
gen 8322
gen 8323
mp 2321 7346 8324
intro 8325
= 368 463
imp 8327 89
all 8328
imp 8329 89
= 1849 1943
imp 8331 89
all 8332
imp 8333 89
= 59 6596
imp 8335 89
all 8336
imp 8337 89
imp 8338 1329
all 8339
imp 483 1329
all 8341
imp 8340 8342
imp 8334 8343
imp 285 1329
all 8345
imp 1456 8346
imp 5799 8347
all 8348
spec 1462 17 2635
spec 8349 69 8350
spec 8344 1 8351
= 69 69
spec 8328 5 2635
refl 69
law 8355
mp 8353 8354 8356
intro 8357
mp 8330 8352 8358
mp 2141 8359 2635
mp 1458 2635 8360
= 70 463
imp 8362 89
all 8363
imp 8364 89
= 368 1943
imp 8366 89
all 8367
imp 8368 89
imp 8340 1458
imp 8369 8370
= 1849 17
imp 8372 89
all 8373
imp 8374 89
imp 1456 8342
imp 8375 8376
all 8377
spec 1462 5 2635
spec 8378 69 8379
spec 8371 1 8380
= 3547 69
spec 8363 17 2635
= 1 463
spec 5619 5 5620
subst 8384 69 3547 8385 8356
mp 8382 8383 8386
intro 8387
mp 8365 8381 8388
mp 2141 8389 2635
mp 1456 8361 8390
intro 8391
intro 8392
mp 2145 2635 8393
spec 896 1 2635
imp 2139 289
imp 289 2139
imp 8397 89
imp 8396 8398
imp 483 290
imp 398 8400
all 8401
imp 398 6653
all 8403
imp 8338 608
imp 608 8338
imp 8406 89
imp 8405 8407
imp 8408 89
imp 8404 8409
* 281 17
= 59 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 398
imp 398 8415
imp 8417 89
imp 8416 8418
imp 8419 89
imp 8048 8420
all 8421
spec 2134 127 2635
spec 8422 17 8423
spec 8410 1 8424
imp 289 8400
all 8426
= 70 127
imp 8428 89
all 8429
imp 8430 89
imp 1458 1456
imp 8431 8432
spec 1462 1 2635
spec 1461 5 8434
spec 8433 127 8435
mp 398 8436 2635
imp 8346 8404
spec 1711 127 2635
spec 8438 5 8439
mp 2323 8440 2635
mp 8427 8437 8441
mp 8402 8425 8442
mp 8396 2635 2635
intro 8444
intro 8445
mp 8399 8443 8446
intro 8447
dne 8448
mp 2139 8449 2635
mp 289 8395 8450
mp 398 8451 2635
intro 8452
intro 8453
gen 8454
intro 8455
mp 1456 2635 2635
intro 8457
intro 8458
mp 2143 2635 8459
intro 8460
dne 8461
mp 1456 8456 8462
intro 8463
mp 1458 2635 2635
intro 8465
intro 8466
mp 2143 2635 8467
intro 8468
dne 8469
mp 1458 8464 8470
intro 8471
mp 2144 8472 2635
intro 8473
mp 2146 8394 8474
intro 8475
gen 8476
gen 8477
gen 8478
mp 2152 8326 8479
intro 8480
imp 2084 398
imp 398 2084
imp 8483 89
imp 8482 8484
= 59 1590
imp 8486 89
all 8487
imp 8488 89
imp 8489 289
imp 289 8489
imp 8491 89
imp 8490 8492
imp 8493 89
imp 8402 8494
= 59 161
imp 8496 89
all 8497
imp 8498 89
imp 8499 608
imp 608 8499
imp 8501 89
imp 8500 8502
imp 8503 89
imp 1709 8504
all 8505
spec 2123 5 2635
spec 8506 17 8507
spec 8495 1 8508
mp 2126 8509 2635
mp 8482 2635 2635
intro 8511
intro 8512
mp 8485 8510 8513
intro 8514
dne 8515
subst 1299 69 3547 8385 2635
mp 2084 8516 8517
intro 8518
mp 2127 2635 8519
= 70 163
imp 8521 89
all 8522
imp 8523 89
imp 8431 8524
spec 379 1 2635
spec 378 5 8526
spec 8525 17 8527
mp 398 8528 2635
subst 1299 3547 69 8386 8529
intro 8530
mp 2128 8520 8531
intro 8532
intro 8533
gen 8534
gen 8535
gen 8536
mp 2135 8481 8537
intro 8538
= 59 163
imp 8540 89
all 8541
imp 8542 89
imp 289 1317
imp 398 8544
all 8545
imp 8546 89
imp 2099 8547
imp 8548 89
imp 8549 89
imp 97 8550
imp 8551 89
= 55 127
imp 8553 89
all 8554
imp 8555 89
imp 608 1317
imp 289 8557
all 8558
imp 8559 89
imp 8556 8560
imp 8561 89
imp 8562 89
imp 2099 8563
imp 8564 89
* 142 51
= 59 8566
imp 8567 89
all 8568
imp 8569 89
imp 2139 8570
imp 8499 8571
imp 8565 8572
= 55 142
imp 8574 89
all 8575
imp 8576 89
imp 483 1317
imp 608 8578
all 8579
imp 8580 89
imp 8577 8581
imp 8582 89
imp 8583 89
imp 8556 8584
imp 8585 89
= 59 2964
imp 8587 89
all 8588
imp 8589 89
imp 2079 8590
imp 2084 8591
imp 8586 8592
all 8593
imp 285 608
imp 483 8595
all 8596
imp 8597 89
imp 2056 8598
imp 8599 89
imp 8600 89
imp 2060 8601
imp 8602 89
imp 2074 2084
imp 2079 8604
imp 8603 8605
all 8606
all 8607
spec 2091 1 2635
spec 2090 5 8609
spec 8608 51 8610
spec 8594 17 8611
spec 8573 1 8612
spec 2110 1 2635
spec 2109 5 8614
mp 1709 8615 2635
mp 8552 8613 8616
= 4796 70
spec 8541 17 2635
= 1 163
refl 70
law 8621
subst 8620 70 4796 5621 8622
mp 8618 8619 8623
intro 8624
mp 8543 8617 8625
mp 2115 8626 2635
subst 1299 2964 17 2965 8627
intro 8628
mp 2116 2635 8629
= 70 142
imp 8631 89
all 8632
imp 8633 89
= 70 1847
imp 8635 89
all 8636
imp 8637 89
imp 8634 8638
spec 378 17 8526
spec 8639 5 8640
mp 289 8641 2635
intro 8642
mp 2117 8630 8643
intro 8644
intro 8645
gen 8646
gen 8647
gen 8648
mp 2124 8539 8649
intro 8650
spec 97 5 2635
mp 2099 2635 8652
spec 97 1 2635
mp 97 2635 8654
spec 2094 1 2635
spec 2093 51 8656
mp 289 8395 2635
mp 398 8658 2635
mp 290 8657 8659
intro 8660
intro 8661
gen 8662
mp 2102 8655 8663
intro 8664
mp 2105 8653 8665
intro 8666
intro 8667
gen 8668
gen 8669
mp 2111 8651 8670
intro 8671
spec 92 5 2635
subst 1449 5 1 2635 8673
intro 8674
gen 8675
gen 8676
mp 2095 8672 8677
intro 8678
= 59 4282
imp 8680 89
all 8681
imp 8682 89
= 59 1593
imp 8684 89
all 8685
imp 8686 89
* 142 629
= 59 8688
imp 8689 89
all 8690
imp 8691 89
= 59 8072
imp 8693 89
all 8694
imp 8695 89
imp 8696 398
imp 8692 8697
all 8698
imp 8699 89
imp 8687 8700
imp 8701 89
imp 8702 89
imp 8683 8703
imp 8704 89
imp 8705 89
all 8706
= 59 4273
imp 8708 89
all 8709
imp 8710 89
imp 8711 1775
all 8712
imp 8713 89
imp 398 8714
imp 8715 89
imp 8716 89
imp 8692 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
* 5 142
spec 2036 8723 2635
spec 8722 5612 8724
= 70 1590
imp 8726 89
all 8727
imp 8728 89
= 368 1593
imp 8730 89
all 8731
imp 8732 89
= 368 4282
imp 8734 89
all 8735
imp 8736 89
mp 8702 2635 2635
intro 8738
intro 8739
mp 8704 2635 8740
intro 8741
dne 8742
mp 8699 2635 2635
intro 8744
intro 8745
mp 8701 8743 8746
intro 8747
dne 8748
spec 8698 17 8749
= 2070 2070
spec 8735 479 2635
refl 2070
law 8753
mp 8751 8752 8754
intro 8755
mp 8737 8750 8756
= 2075 2075
spec 8731 142 2635
refl 2075
law 8760
mp 8758 8759 8761
intro 8762
mp 8733 8757 8763
= 368 3485
imp 8765 89
all 8766
imp 8767 89
= 70 3485
imp 8769 89
all 8770
imp 8771 89
= 1849 5
imp 8773 89
all 8774
imp 8775 89
imp 1449 8776
imp 1874 8777
imp 1299 4186
imp 5799 8779
all 8780
spec 1453 17 2635
spec 8781 5 8782
spec 8778 1590 8783
= 368 8072
imp 8785 89
all 8786
imp 8787 89
= 368 8688
imp 8789 89
all 8790
imp 8791 89
= 59 1582
imp 8793 89
all 8794
imp 8795 89
imp 8796 289
imp 8711 8797
= 70 8072
imp 8799 89
all 8800
imp 8801 89
all 8798
imp 8803 89
imp 8802 8804
= 70 8688
imp 8806 89
all 8807
imp 8808 89
imp 8805 89
imp 8810 89
imp 8809 8811
mp 8810 2635 2635
intro 8813
intro 8814
mp 8812 2635 8815
intro 8816
dne 8817
mp 8803 2635 2635
intro 8819
intro 8820
mp 8805 8818 8821
intro 8822
dne 8823
spec 8798 17 8824
mp 8792 8825 2635
mp 8788 8826 2635
mp 372 8784 8827
= 59 6961
imp 8829 89
all 8830
imp 8831 89
* 479 17
* 8833 1
= 8834 1814
imp 8835 89
all 8836
imp 8837 89
imp 1299 8838
* 8411 1
= 8840 3770
imp 8841 89
all 8842
imp 8843 89
imp 1299 8844
all 8845
spec 2045 127 2635
spec 8846 1 8847
spec 8839 142 8848
imp 989 285
imp 871 8850
= 1816 281
imp 8852 89
all 8853
imp 8854 89
all 8851
imp 8856 89
imp 8855 8857
= 1816 629
imp 8859 89
all 8860
imp 8861 89
imp 8858 89
imp 8863 89
imp 8862 8864
mp 8863 2635 2635
intro 8866
intro 8867
mp 8865 2635 8868
intro 8869
dne 8870
mp 8856 2635 2635
intro 8872
intro 8873
mp 8858 8871 8874
intro 8875
dne 8876
spec 8851 1 8877
* 1847 1
= 8879 8688
imp 8880 89
all 8881
imp 8882 89
imp 1996 89
= 142 0
imp 8885 89
imp 8838 1299
imp 8886 8887
= 479 0
imp 8889 89
imp 8844 1299
imp 8890 8891
all 8892
spec 2051 127 2635
spec 8893 1 8894
spec 8888 281 8895
mp 8884 8896 2635
= 1 1847
refl 368
law 8899
subst 8898 368 5 2635 8900
mp 8809 2635 2635
intro 8902
intro 8903
mp 8812 2635 8904
intro 8905
dne 8906
subst 8711 5 368 8901 8907
mp 8883 8897 8908
mp 989 8878 8909
= 8879 8072
imp 8911 89
all 8912
imp 8913 89
spec 8888 479 8895
mp 8884 8915 2635
mp 8802 2635 2635
intro 8917
intro 8918
mp 8805 8818 8919
intro 8920
dne 8921
subst 8796 5 368 8901 8922
mp 8914 8916 8923
mp 285 8910 8924
mp 483 8849 8925
subst 8832 368 5 2635 8926
mp 8772 8828 8927
mp 8768 2635 8928
intro 8929
gen 8930
mp 1448 8764 8931
intro 8932
dne 8933
mp 8729 2635 8934
intro 8935
gen 8936
mp 8707 8725 8937
intro 8938
dne 8939
mp 2084 2635 8940
intro 8941
= 1 2080
= 3559 0
subst 1696 5 0 2635 4630
spec 49 17 2635
subst 8944 0 5 8945 8946
refl 3547
law 8948
subst 8943 3547 0 8947 8949
spec 102 1 2635
subst 1299 0 3547 8950 8951
mp 2084 2635 8952
intro 8953
mp 1429 8942 8954
intro 8955
dne 8956
intro 8957
intro 8958
intro 8959
gen 8960
gen 8961
gen 8962
gen 8963
gen 8964
mp 2092 8679 8965
intro 8966
spec 370 1 2635
= 142 208
imp 8969 89
all 8970
spec 213 127 2635
mp 8884 8972 2635
= 163 17
* 163 208
= 8975 235
* 161 208
* 127 208
= 8977 8978
= 161 127
imp 8979 8980
* 3663 208
= 8982 236
= 3663 5
imp 8983 8984
all 8985
spec 244 163 2635
spec 8986 17 8987
spec 8981 1 8988
* 161 1
= 8990 368
* 161 479
= 8992 1
* 1943 5
* 6596 17
= 8995 1
* 1 479
= 1816 8997
spec 66 142 2635
spec 8998 17 8999
subst 8996 161 2075 9000 2635
* 5 1590
= 1 8995
* 1590 5
* 3485 17
= 9005 1
* 127 8723
* 142 2070
= 9008 1
* 5612 142
* 2075 1
* 17 1849
= 9011 9012
* 163 1
* 127 59
= 9014 9015
all 9016
spec 86 5 2635
spec 9017 127 9018
spec 9013 142 9019
* 163 142
= 8992 8997
refl 9021
law 9023
subst 9022 163 5612 6026 9024
= 1 8992
* 142 70
= 8990 9027
* 1814 1
* 479 59
= 9029 9030
all 9031
spec 86 127 2635
spec 9032 5 9033
spec 9028 142 9034
subst 9026 9021 9007 9035 9024
subst 9009 9021 9010 9025 9036
subst 9009 9010 9002 9020 9037
* 127 1847
* 142 8833
= 9040 1849
spec 8998 5 8999
refl 9039
law 9043
subst 9041 1847 8723 9042 9044
* 3485 1
* 142 1816
= 9046 9047
spec 9032 142 9033
spec 9048 5 9049
subst 9006 9039 9007 9045 9050
subst 9006 9007 9002 9038 9051
= 8995 4796
spec 8998 127 8999
refl 8994
law 9055
subst 9053 1943 1590 9054 9056
subst 8996 9004 9002 9052 9057
subst 9003 8994 9002 9058 9056
subst 8993 9010 9002 9020 9025
subst 8993 9002 8994 9059 9060
subst 8993 8994 2075 9001 9061
subst 8991 142 208 2635 9062
mp 8976 8989 9063
mp 8974 2635 9064
intro 9065
gen 9066
mp 8971 8973 9067
intro 9068
dne 9069
mp 1296 8968 9070
intro 9071
mp 372 2635 9072
intro 9073
gen 9074
mp 2041 2635 9075
intro 9076
dne 9077
intro 9078
intro 9079
gen 9080
gen 9081
gen 9082
mp 2052 8967 9083
intro 9084
* 1943 1
= 9086 161
imp 9087 89
all 9088
imp 9089 89
spec 9088 1 2635
= 8994 1
* 127 70
* 142 163
= 9094 1849
refl 9093
law 9096
subst 9095 70 5 2635 9097
* 1 2080
= 1 9094
= 9094 1
* 127 4796
* 142 5612
= 9103 1
* 1 463
* 5 1943
= 9106 59
spec 6024 17 6025
refl 9105
law 9109
subst 9107 463 2080 9108 9110
* 3559 17
* 8723 1
* 5 1849
= 9113 9114
spec 86 1 2635
spec 85 127 9116
spec 9115 17 9117
* 368 17
* 1847 127
= 9120 3559
spec 6024 1 6025
refl 9119
law 9123
subst 9121 368 3559 9122 9124
= 1 9120
* 142 59
= 8879 9127
spec 9032 1 9033
spec 9128 17 9129
subst 9126 9119 9102 9130 9124
subst 9104 9119 9112 9125 9131
subst 9104 9112 9105 9118 9132
subst 9104 9105 9099 9111 9133
subst 9095 70 4796 5621 9097
subst 9101 9102 9099 9134 9135
subst 9100 9093 9099 9136 9097
* 2080 1
= 9004 1
* 17 3559
= 9007 1
* 4796 127
* 5612 1
* 5 368
= 9143 9144
spec 85 17 9116
spec 9145 127 9146
* 70 127
= 9021 6023
refl 9148
law 9150
subst 9149 70 4796 5621 9151
= 1 9021
all 9128
spec 86 17 2635
spec 9154 1 9155
spec 9016 127 9156
subst 9153 9148 9140 9157 9151
subst 9141 9148 9142 9152 9158
subst 9141 9142 9099 9147 9159
* 17 368
= 9039 368
refl 9161
law 9163
subst 9162 368 3559 9122 9164
* 1590 1
* 127 1849
= 9166 9167
spec 9154 127 9155
spec 9168 1 9169
subst 9139 9161 9140 9165 9170
subst 9139 9140 9099 9160 9171
= 8994 64
refl 2038
law 9174
subst 9173 463 2080 9108 9175
subst 9092 9138 9099 9172 9176
subst 9092 9099 9093 9137 9177
subst 9092 9093 163 9098 9178
mp 2039 9091 9179
intro 9180
mp 9090 2635 9181
intro 9182
gen 9183
mp 1298 2635 9184
intro 9185
dne 9186
intro 9187
gen 9188
gen 9189
gen 9190
mp 2046 9085 9191
intro 9192
= 25 17
imp 9194 89
all 9195
imp 9196 89
= 128 127
imp 9198 89
all 9199
imp 9200 89
imp 483 1775
all 9202
imp 9203 89
imp 398 9204
imp 9205 89
imp 9206 89
imp 608 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9201 9212
imp 2645 2031
all 9214
spec 2034 5 2635
spec 9215 5 9216
spec 9213 1 9217
spec 107 5 2635
mp 9197 9218 9219
gen 9220
gen 9221
mp 2037 9193 9222
intro 9223
= 25 413
imp 9225 89
all 9226
imp 9227 89
imp 9228 2031
all 9229
all 9230
imp 2034 9231
all 9232
= 25 0
imp 9234 89
all 9235
imp 9236 89
imp 9237 2031
all 9238
all 9239
ind 2034
imp 289 1713
all 9242
imp 9243 89
imp 92 9244
imp 9245 89
imp 9246 89
imp 398 9247
imp 9248 89
spec 2029 1 2635
= 70 17
imp 9251 89
all 9252
imp 9253 89
imp 289 289
imp 398 9255
all 9256
imp 9257 89
imp 9254 9258
imp 9259 89
imp 9260 89
imp 1299 9261
imp 9262 89
spec 1511 5 2635
mp 9237 9264 2635
subst 1696 5 0 9265 4630
spec 1721 1 2635
subst 9263 0 5 9266 9267
mp 9249 9250 9268
intro 9269
intro 9270
gen 9271
gen 9272
mp 9240 9241 9273
imp 1737 1163
= 1740 17
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 534 9280
imp 9281 89
imp 604 9282
imp 9283 89
imp 9275 9284
imp 9285 89
imp 9286 89
all 9287
spec 1773 1 2635
spec 1772 5 9289
imp 2022 89
all 9291
imp 9292 89
imp 1900 89
all 9294
= 25 479
imp 9296 89
all 9297
imp 9298 89
imp 9299 2031
= 25 281
imp 9301 89
all 9302
imp 9303 89
imp 9304 2031
all 9305
spec 9306 1 2635
spec 9300 17 9307
= 7 671
imp 9309 89
all 9310
imp 9311 89
spec 382 1 2635
spec 381 127 9313
= 128 671
imp 9315 89
all 9316
imp 9317 89
imp 745 201
imp 2002 9319
spec 6538 17 6539
spec 9320 413 9321
mp 9283 2635 2635
intro 9323
intro 9324
mp 9285 2635 9325
intro 9326
dne 9327
imp 4648 89
= 2 127
imp 9330 89
all 9331
imp 9332 89
imp 4650 359
imp 112 9334
spec 225 0 2635
spec 9335 17 9336
spec 112 17 2635
mp 9333 9337 9338
refl 0
law 9340
subst 206 0 17 2635 9341
mp 1737 2635 9342
intro 9343
mp 9329 9339 9344
mp 604 9328 9345
mp 534 2635 2635
intro 9347
intro 9348
mp 9281 9346 9349
intro 9350
dne 9351
mp 534 9322 9352
mp 9318 9353 2635
mp 9312 9314 9354
mp 478 9308 9355
imp 285 1884
all 9357
imp 9358 89
imp 608 9359
imp 9360 89
imp 9361 89
imp 483 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
spec 9365 1 2635
= 17 127
imp 8885 9369
+ 1816 127
= 9371 142
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 1942 9376
imp 9377 89
imp 2802 9378
imp 9379 89
imp 9370 9380
imp 9381 89
imp 285 398
imp 608 9383
all 9384
imp 9385 89
imp 483 9386
imp 9387 89
imp 9388 89
imp 289 9389
imp 9390 89
imp 9391 9364
imp 9382 9392
= 5 142
imp 8889 9394
= 246 281
imp 9396 89
all 9397
imp 9398 89
+ 3191 17
= 9400 479
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 793 9405
imp 9406 89
imp 9399 9407
imp 9408 89
imp 9395 9409
imp 9410 89
imp 989 398
imp 289 9412
all 9413
imp 9414 89
imp 285 9415
imp 9416 89
imp 9417 89
imp 398 9418
imp 9419 89
imp 989 9383
all 9421
imp 9422 89
imp 483 9423
imp 9424 89
imp 9425 89
imp 285 9426
imp 9427 89
imp 9420 9428
imp 9411 9429
all 9430
= 281 0
imp 9432 1997
= 246 629
imp 9434 89
all 9435
imp 9436 89
+ 3680 17
= 9438 127
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 1032 9443
imp 9444 89
imp 9437 9445
imp 9446 89
imp 9433 9447
imp 9448 89
imp 871 398
imp 289 9450
all 9451
imp 9452 89
imp 989 9453
imp 9454 89
imp 9455 89
imp 398 9456
imp 9457 89
imp 871 1784
all 9459
imp 9460 89
imp 289 9461
imp 9462 89
imp 9463 89
imp 989 9464
imp 9465 89
imp 9458 9466
imp 9449 9467
all 9468
all 9469
spec 2027 127 2635
spec 9470 17 9471
spec 9431 5 9472
spec 9393 1 9473
mp 2014 9474 2635
mp 1900 9475 2635
mp 2022 9368 9476
intro 9477
mp 9367 2635 9478
intro 9479
gen 9480
mp 9295 9356 9481
intro 9482
dne 9483
mp 9293 2635 9484
intro 9485
gen 9486
mp 9288 9290 9487
intro 9488
dne 9489
mp 2031 2635 9490
intro 9491
subst 9263 0 5 8945 9267
mp 9249 9250 9493
intro 9494
mp 2031 2635 9495
intro 9496
mp 1429 9492 9497
intro 9498
dne 9499
intro 9500
gen 9501
gen 9502
intro 9503
gen 9504
mp 9233 9274 9505
mp 2035 9224 9506
intro 9507
imp 483 9383
all 9509
imp 9510 89
imp 483 9511
imp 9512 89
imp 9513 89
imp 608 9514
imp 9515 89
imp 9516 9364
imp 285 1775
all 9518
imp 9519 89
imp 398 9520
imp 9521 89
imp 9522 89
imp 483 9523
imp 9524 89
imp 289 9383
all 9526
imp 9527 89
imp 483 9528
imp 9529 89
imp 9530 89
imp 398 9531
imp 9532 89
imp 9525 9533
all 9534
spec 1795 17 2635
spec 9535 127 9536
spec 9517 1 9537
+ 142 1816
= 1825 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
+ 142 3770
+ 479 3191
= 9547 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9391 9516
imp 9555 9556
+ 479 3846
+ 127 3680
= 9558 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 483 9412
all 9567
imp 9568 89
imp 285 9569
imp 9570 89
imp 9571 89
imp 608 9572
imp 9573 89
imp 9574 9420
imp 9566 9575
all 9576
* 800 5
+ 142 9578
+ 127 3788
= 9579 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 608 9450
all 9588
imp 9589 89
imp 989 9590
imp 9591 89
imp 9592 89
imp 289 9593
imp 9594 89
imp 9595 9458
imp 9587 9596
all 9597
all 9598
spec 1905 127 2635
spec 9599 5 9600
spec 9577 17 9601
spec 9557 1 9602
imp 8885 1738
+ 1816 5
= 9605 142
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 1952 9610
imp 9611 89
imp 2802 9612
imp 9613 89
imp 9604 9614
imp 9615 89
+ 17 3770
= 9617 9548
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9616 9624
imp 1428 2566
= 1758 479
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 494 9631
imp 9632 89
imp 355 9633
imp 9634 89
imp 9626 9635
imp 9636 89
+ 281 368
= 1802 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9637 9645
all 9646
spec 1994 17 2635
spec 9647 127 9648
spec 9625 5 9649
mp 2014 9650 2635
mp 9546 9603 9651
mp 1900 9652 2635
mp 1892 9538 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
gen 9659
mp 2028 9508 9660
intro 9661
imp 1737 206
+ 163 1
= 9664 142
imp 9665 89
imp 1911 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 604 9671
imp 9672 89
imp 9663 9673
imp 9674 89
imp 9675 89
all 9676
= 1723 479
imp 9678 89
imp 534 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 355 9684
imp 9685 89
imp 1929 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
spec 1937 17 2635
spec 9691 5 9692
+ 479 1849
= 1848 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
spec 9699 1 2635
+ 5 70
+ 127 4575
= 9703 9704
spec 1986 0 2635
= 1802 1
+ 163 17
= 9708 1
* 127 0
+ 142 9710
= 1 9711
= 9711 1
+ 127 0
add0 127
law 9715
= 9711 143
mul0 17
law 9718
refl 9704
law 9720
subst 9717 4575 0 9719 9721
subst 9713 9714 127 9716 9722
subst 9712 9704 127 9723 9721
= 5 127
imp 1737 9725
+ 368 17
= 9727 142
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 850 9732
imp 9733 89
imp 604 9734
imp 9735 89
imp 9726 9736
imp 9737 89
imp 1996 1428
= 162 479
imp 9740 89
imp 1952 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 474 9746
imp 9747 89
imp 9739 9748
imp 9749 89
imp 1996 2566
+ 1849 5
= 9752 479
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 1911 9757
imp 9758 89
imp 474 9759
imp 9760 89
imp 9751 9761
imp 9762 89
imp 9763 9665
imp 9750 9764
imp 8885 1428
+ 8833 1
= 9767 281
imp 9768 89
imp 5186 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 2802 9774
imp 9775 89
imp 9766 9776
imp 9777 89
imp 8885 3088
= 9605 281
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 1952 9784
imp 9785 89
imp 2802 9786
imp 9787 89
imp 9779 9788
imp 9789 89
imp 9790 1954
imp 9778 9791
all 9792
= 1912 629
imp 9794 89
imp 1911 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 604 9800
imp 9801 89
imp 1907 9802
imp 9803 89
imp 1737 3184
= 1740 629
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 534 9810
imp 9811 89
imp 604 9812
imp 9813 89
imp 9805 9814
imp 9815 89
= 1723 281
imp 9816 9817
imp 9804 9818
all 9819
all 9820
spec 1982 127 2635
spec 9821 17 9822
spec 9793 1 9823
spec 9765 5 9824
mp 9675 9825 2635
mp 9738 9826 2635
subst 9709 127 9704 9724 9827
+ 4796 5
= 1 9708
= 9708 42
refl 1758
law 9832
subst 9831 70 4796 5621 9833
subst 9830 1758 9829 9834 9833
+ 5 4796
spec 3601 4796 3602
= 1802 25
refl 9703
law 9839
subst 9838 70 4796 5621 9840
subst 9707 9836 9829 9837 9841
subst 9707 9829 1758 9835 9842
subst 9707 1758 9704 9828 9843
mp 9705 9706 9844
intro 9845
mp 1988 9702 9846
intro 9847
mp 9701 2635 9848
intro 9849
gen 9850
mp 9677 9693 9851
intro 9852
dne 9853
intro 9854
gen 9855
gen 9856
gen 9857
mp 1995 9662 9858
intro 9859
imp 1996 1737
+ 1943 1
= 9862 479
imp 9863 89
imp 1952 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 474 9869
imp 9870 89
imp 9861 9871
imp 9872 89
imp 9763 1916
imp 9873 9874
imp 474 9875
imp 9790 1957
imp 9778 9877
imp 2802 9878
all 9879
imp 9817 89
imp 534 9881
imp 9882 89
imp 9816 9883
imp 9804 9884
imp 604 9885
all 9886
all 9887
spec 1976 127 2635
spec 9888 17 9889
spec 9880 5 9890
spec 9876 1 9891
mp 604 9892 9345
mp 1923 9893 2635
mp 1751 9894 2635
mp 1724 2635 2635
intro 9896
intro 9897
mp 1726 9895 9898
intro 9899
dne 9900
mp 1724 2635 9901
intro 9902
= 556 1
mp 1739 2635 2635
intro 9905
intro 9906
mp 1750 2635 9907
intro 9908
dne 9909
mp 1737 9910 2635
= 556 13
= 463 1
* 0 5
spec 49 5 2635
= 463 4796
subst 9916 17 0 2635 8356
subst 9913 9914 0 9915 9917
refl 1723
law 9919
subst 9912 69 0 9918 9920
subst 9904 2 1 4632 9921
subst 9904 1 127 9911 9922
mp 1724 2635 9923
intro 9924
mp 2047 9903 9925
intro 9926
dne 9927
intro 9928
intro 9929
gen 9930
gen 9931
gen 9932
gen 9933
mp 1983 9860 9934
intro 9935
mp 1920 2635 2635
intro 9937
intro 9938
mp 1922 2635 9939
intro 9940
dne 9941
mp 604 9942 2635
= 556 142
imp 9944 89
imp 2002 9945
imp 9946 89
= 2003 479
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 2002 9952
imp 9953 89
imp 1942 9949
imp 9955 89
+ 6596 1
= 9957 281
imp 9958 89
imp 5186 9959
imp 9960 89
= 127 1
imp 1997 89
imp 9962 9963
+ 1943 5
= 9965 479
imp 9966 89
imp 622 9967
imp 9968 89
= 775 281
imp 9970 89
all 9971
imp 9972 89
+ 6596 17
= 9974 281
imp 9975 89
imp 9973 9976
imp 9977 89
+ 1814 1
= 9979 281
imp 9980 89
imp 5186 9981
imp 9982 89
= 142 5
imp 9984 1960
imp 9985 89
imp 9983 9986
imp 9978 9987
= 672 629
imp 9989 89
all 9990
imp 9991 89
+ 1648 127
= 9993 629
imp 9994 89
imp 9992 9995
imp 9996 89
+ 3770 1
= 9998 629
imp 9999 89
imp 5311 10000
imp 10001 89
= 479 5
imp 9962 89
imp 10003 10004
imp 10005 89
imp 10002 10006
imp 9997 10007
all 10008
= 775 800
imp 10010 89
all 10011
imp 10012 89
+ 3435 17
= 10014 800
imp 10015 89
imp 10013 10016
imp 10017 89
= 7 800
imp 10019 89
all 10020
imp 10021 89
+ 3846 1
= 10023 800
imp 10024 89
imp 10022 10025
imp 10026 89
= 281 5
imp 10028 1960
imp 10029 89
imp 10027 10030
imp 10018 10031
all 10032
all 10033
= 775 833
imp 10035 89
all 10036
imp 10037 89
* 800 127
+ 10039 17
= 10040 833
imp 10041 89
imp 10038 10042
imp 10043 89
= 7 833
imp 10045 89
all 10046
imp 10047 89
+ 9578 1
= 10049 833
imp 10050 89
imp 10048 10051
imp 10052 89
imp 10053 1962
imp 10044 10054
all 10055
all 10056
all 10057
= 1944 1179
imp 10059 89
imp 1942 10060
imp 10061 89
= 1953 1179
imp 10063 89
imp 1952 10064
imp 10065 89
imp 10066 1962
imp 10062 10067
all 10068
all 10069
all 10070
all 10071
spec 1969 479 2635
spec 10072 142 10073
spec 10058 127 10074
spec 10034 5 10075
spec 10009 1 10076
spec 9988 17 10077
mp 9969 10078 2635
mp 9956 10079 2635
mp 1997 2635 2635
intro 10081
intro 10082
mp 9964 10080 10083
intro 10084
dne 10085
subst 9961 5 17 10086 2635
intro 10087
mp 1942 2635 2635
mp 9948 10089 2635
intro 10090
mp 9956 10088 10091
mp 1948 2635 10092
intro 10093
gen 10094
mp 9950 2635 10095
intro 10096
dne 10097
intro 10098
mp 9951 2635 2635
intro 10100
intro 10101
mp 9953 2635 10102
intro 10103
dne 10104
mp 9951 10099 10105
intro 10106
mp 2002 2635 2635
intro 10108
intro 10109
mp 9953 2635 10110
intro 10111
dne 10112
mp 2002 10107 10113
intro 10114
imp 1996 9394
imp 474 9954
imp 10117 89
imp 10116 10118
mp 10117 2635 2635
intro 10120
intro 10121
mp 10119 2635 10122
intro 10123
dne 10124
mp 474 10125 2635
mp 9954 10115 10126
intro 10127
mp 1913 2635 2635
intro 10129
intro 10130
mp 1915 2635 10131
intro 10132
dne 10133
mp 1913 10128 10134
intro 10135
mp 1911 2635 2635
intro 10137
intro 10138
mp 1915 2635 10139
intro 10140
dne 10141
mp 1911 10136 10142
intro 10143
mp 1916 10144 2635
mp 9947 2635 10145
intro 10146
gen 10147
mp 1918 9943 10148
intro 10149
dne 10150
intro 10151
intro 10152
intro 10153
gen 10154
gen 10155
gen 10156
gen 10157
mp 1977 9936 10158
intro 10159
= 479 208
imp 10161 89
all 10162
spec 452 142 2635
= 246 413
imp 10165 89
all 10166
imp 10167 89
= 246 671
imp 10169 89
all 10170
imp 10171 89
= 672 5
imp 10173 89
all 10174
imp 10175 89
imp 10176 359
imp 10172 10177
spec 3376 183 3377
spec 10178 142 10179
imp 112 350
spec 190 0 2635
spec 10181 17 10182
mp 9333 10183 9338
mp 10168 10180 10184
intro 10089
intro 10186
mp 1947 2635 10187
intro 10188
dne 10189
mp 1942 10185 10190
mp 2802 10164 10191
= 142 17
imp 1958 89
imp 10193 10194
imp 10195 89
= 672 6
imp 10197 89
all 10198
imp 10199 89
* 208 142
+ 10201 127
= 10202 281
imp 10203 89
imp 10200 10204
imp 10205 89
* 208 17
+ 10207 5
= 10208 281
imp 10209 89
imp 188 10210
imp 10211 89
= 128 479
imp 10213 89
all 10214
imp 10215 89
= 2804 127
imp 10217 89
all 10218
imp 10219 89
= 8 281
imp 10221 89
all 10222
imp 10223 89
= 479 1
imp 10224 10225
imp 6412 10226
spec 229 142 2635
spec 10227 17 10228
= 775 183
imp 10230 89
all 10231
imp 10232 89
* 6 127
+ 10234 17
= 10235 629
+ 58 142
= 10237 629
imp 10238 478
imp 10236 10239
imp 10233 10240
= 672 413
imp 10242 89
all 10243
imp 10244 89
* 183 5
+ 10246 127
= 10247 800
* 183 1
+ 10249 479
= 10250 800
imp 10251 219
imp 10248 10252
imp 10245 10253
all 10254
= 2729 671
imp 10256 89
all 10257
imp 10258 89
+ 2937 142
= 10260 833
= 697 833
imp 10262 219
imp 10261 10263
imp 10259 10264
all 10265
all 10266
= 679 1179
= 682 1179
imp 10269 219
imp 10268 10270
imp 677 10271
all 10272
all 10273
all 10274
= 679 2324
= 682 2324
imp 10277 219
imp 10276 10278
imp 677 10279
all 10280
all 10281
all 10282
all 10283
spec 691 281 2635
spec 10284 1 10285
spec 10275 5 10286
spec 10267 127 10287
spec 10255 17 10288
spec 10241 142 10289
mp 188 10290 2635
mp 10209 10291 2635
mp 10203 10292 2635
mp 10220 10229 10293
= 2729 183
imp 10295 89
all 10296
imp 10297 89
* 6 479
+ 10299 142
= 10300 629
+ 58 17
= 10302 629
imp 10303 10224
imp 10301 10304
imp 10298 10305
= 3638 413
imp 10307 89
all 10308
imp 10309 89
+ 10246 479
= 10311 800
+ 10249 127
= 10313 800
imp 10314 219
imp 10312 10315
imp 10310 10316
all 10317
+ 1125 1
= 10319 671
imp 10320 89
all 10321
imp 10322 89
+ 2937 281
= 10324 833
imp 10325 10263
imp 10323 10326
all 10327
all 10328
spec 10275 127 10286
spec 10329 5 10330
spec 10318 142 10331
spec 10306 17 10332
mp 10200 10333 2635
mp 10203 10334 2635
mp 10209 10335 2635
mp 10216 10294 10336
mp 10193 2635 10337
+ 10201 5
= 10202 10339
+ 1 142
= 10341 42
imp 10342 10193
+ 1 479
= 10344 13
imp 10345 10003
all 10346
spec 46 127 2635
spec 10347 5 10348
spec 10343 10201 10349
= 10300 1
= 629 1
= 10235 10302
subst 3088 142 17 10337 3565
refl 10208
law 10355
subst 10353 17 142 10354 10356
= 1 10235
subst 10358 10208 281 2635 10356
subst 10352 10208 10339 10357 10359
subst 10351 281 10339 10360 2635
mp 10340 10350 10361
mp 1958 10338 10362
intro 10363
intro 10364
mp 10209 2635 2635
intro 10366
intro 10367
mp 10211 2635 10368
intro 10369
dne 10370
mp 10209 10365 10371
intro 10372
mp 188 2635 2635
intro 10374
intro 10375
mp 10211 2635 10376
intro 10377
dne 10378
mp 188 10373 10379
intro 10380
+ 3559 17
= 10382 629
imp 10383 89
imp 6535 10384
imp 10385 89
subst 10386 479 208 2635 2635
mp 10212 10381 10387
intro 10388
mp 10203 2635 2635
intro 10390
intro 10391
mp 10205 2635 10392
intro 10393
dne 10394
mp 10203 10389 10395
intro 10396
mp 10200 2635 2635
intro 10398
intro 10399
mp 10205 2635 10400
intro 10401
dne 10402
mp 10200 10397 10403
intro 10404
= 2729 5
imp 10406 89
all 10407
imp 10408 89
+ 8997 142
= 10410 629
imp 10411 89
imp 10409 10412
imp 10413 89
subst 10414 479 208 2635 2635
mp 10206 10405 10415
mp 10196 2635 10416
intro 10417
gen 10418
mp 10163 10192 10419
intro 10420
dne 10421
intro 10422
intro 10423
gen 10424
gen 10425
gen 10426
gen 10427
gen 10428
gen 10429
mp 1970 10160 10430
intro 10431
= 1723 142
imp 10433 89
imp 534 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 359 10442
spec 1735 5 2635
spec 10443 1 10444
spec 9335 1 9336
spec 112 1 2635
mp 112 10446 10447
subst 206 0 1 2635 9341
mp 206 2635 10449
intro 10450
mp 4650 10448 10451
mp 359 10445 10452
imp 9677 89
imp 1996 206
imp 1957 89
all 10456
imp 10457 89
imp 474 10458
imp 10459 89
imp 10455 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
spec 10463 5 2635
imp 1916 9873
imp 1957 9778
all 10468
imp 9883 9804
all 10470
all 10471
spec 1927 127 2635
spec 10472 17 10473
spec 10469 5 10474
spec 10467 1 10475
mp 1727 10476 2635
mp 1923 10466 10477
intro 10478
mp 10465 2635 10479
intro 10480
gen 10481
mp 1729 2635 10482
intro 10483
dne 10484
mp 10454 2635 10485
intro 10486
gen 10487
mp 1732 10453 10488
intro 10489
dne 10490
mp 1936 2635 10491
intro 10492
= 0 0
imp 206 10494
+ 4574 1
= 10496 17
imp 10497 89
imp 494 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 359 10503
imp 10504 89
imp 10495 10505
imp 10506 89
spec 1934 0 2635
intro 9341
mp 10495 2635 10509
spec 4651 1 4652
mp 359 10511 2635
subst 1163 1 0 2635 3416
mp 4649 10512 10513
intro 10514
dne 10515
intro 10516
mp 10504 10510 10517
intro 10518
mp 10507 10508 10519
intro 10520
mp 1936 2635 10521
intro 10522
mp 207 10493 10523
intro 10524
dne 10525
gen 10526
gen 10527
mp 1938 10432 10528
intro 10529
= 246 183
imp 10531 89
all 10532
imp 10533 89
imp 201 359
imp 10534 10535
spec 3376 208 3377
spec 10536 17 10537
spec 10181 1 10182
mp 112 10539 10447
mp 350 10538 10540
mp 1726 2635 9349
intro 10542
dne 10543
mp 534 10541 10544
mp 604 4653 10545
mp 4648 10546 4657
intro 10547
dne 10548
intro 10549
mp 1907 2635 10550
spec 1917 1 2635
mp 1727 10552 2635
intro 10553
intro 10554
mp 1920 10551 10555
intro 10556
intro 10557
gen 10558
gen 10559
gen 10560
gen 10561
mp 1928 10530 10562
intro 10563
+ 127 69
+ 0 70
= 10565 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
spec 1812 1 2635
spec 1811 5 10574
+ 142 69
= 10576 10566
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
+ 142 70
= 10565 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
+ 142 163
+ 479 368
= 10592 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
+ 479 163
+ 17 368
= 10601 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
= 10592 10602
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10609 10616
imp 10600 10617
+ 479 1847
= 10619 1859
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
= 10619 1850
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 1857 10633
imp 10626 10634
all 10635
spec 1845 1 2635
spec 1844 5 10637
spec 10636 17 10638
spec 10618 0 10639
+ 127 70
= 10576 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
= 1802 10593
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10609 10655
spec 1869 1 2635
spec 1868 17 10657
spec 10656 5 10658
= 70 479
imp 10660 89
all 10661
imp 10662 89
+ 479 3770
+ 17 3191
= 10664 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 10609
imp 10663 10673
= 368 281
imp 10675 89
all 10676
imp 10677 89
+ 127 3846
+ 17 3680
= 10679 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 1857
imp 10678 10688
all 10689
spec 1879 1 2635
spec 1878 127 10691
spec 10690 17 10692
spec 10674 5 10693
mp 1889 2635 2635
intro 10695
intro 10696
mp 1891 2635 10697
intro 10698
dne 10699
mp 608 2635 2635
intro 10701
intro 10702
mp 1888 10700 10703
intro 10704
dne 10705
mp 608 10694 10706
mp 1824 10707 2635
mp 10648 10659 10708
mp 10591 10640 10709
spec 1882 1 2635
spec 1881 17 10711
mp 289 2635 2635
intro 10713
intro 10714
mp 1891 2635 10715
intro 10716
dne 10717
mp 289 10712 10718
mp 10583 10710 10719
mp 10573 10575 10720
mp 398 2635 10721
mp 608 2635 10706
imp 285 289
imp 483 10724
all 10725
imp 10726 89
imp 10663 10727
imp 10728 89
imp 10729 89
imp 8634 10730
mp 10729 2635 2635
intro 10732
intro 10733
mp 10731 2635 10734
intro 10735
dne 10736
mp 10726 2635 2635
intro 10738
intro 10739
mp 10728 10737 10740
intro 10741
dne 10742
spec 10725 1 10743
+ 479 69
= 10745 10566
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
spec 1811 127 10574
= 10745 10584
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
+ 281 163
= 10761 10593
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
= 10761 10602
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10609 10775
imp 10768 10776
+ 629 1847
= 10778 1859
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
= 10778 1850
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 1857 10792
imp 10785 10793
all 10794
spec 1844 127 10637
spec 10795 17 10796
spec 10777 0 10797
+ 479 70
= 10576 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
spec 10656 127 10658
= 70 281
imp 10808 89
all 10809
imp 10810 89
= 9558 10680
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 10609
imp 10811 10819
= 368 629
imp 10821 89
all 10822
imp 10823 89
+ 127 9578
+ 17 3788
= 10825 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 1857
imp 10824 10834
all 10835
spec 1878 142 10691
spec 10836 17 10837
spec 10820 127 10838
mp 483 10839 2635
+ 142 3191
= 10664 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
+ 281 3846
= 10849 10680
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
+ 17 3846
+ 281 3680
= 10857 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10856 10865
+ 17 9578
= 10867 9580
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10833 10874
all 10875
spec 1869 142 2635
spec 10876 127 10877
spec 10866 17 10878
mp 10848 10879 2635
mp 9555 10840 10880
mp 10806 10807 10881
mp 10760 10798 10882
mp 289 10712 2635
mp 10583 10883 10884
mp 10752 10753 10885
mp 608 10744 10886
mp 483 10887 2635
intro 10888
intro 10889
gen 10890
mp 1894 10723 10891
intro 10892
mp 1897 10722 10893
intro 10894
intro 10895
intro 10896
gen 10897
gen 10898
gen 10899
gen 10900
mp 1906 10564 10901
intro 10902
+ 0 1849
= 1848 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
+ 17 9710
= 10912 1803
imp 10913 89
all 10914
imp 10915 89
spec 10909 0 2635
+ 5 4575
= 10918 10566
spec 10914 1 2635
= 10912 1
= 163 1
+ 0 163
= 1 10923
= 10923 1
+ 0 4796
spec 3 4796 2635
= 10923 2
refl 10566
law 10929
subst 10928 70 4796 5621 10930
subst 10925 10926 4796 10927 10931
subst 10924 10566 4796 10932 10930
subst 10922 4796 10566 10933 5621
subst 8620 70 5 2635 8622
subst 1959 70 10566 10934 10935
= 10912 25
refl 10918
law 10938
subst 10937 4575 0 9719 10939
subst 10921 2712 5 3611 10940
subst 10921 5 10566 10936 10941
mp 10919 10920 10942
intro 10943
mp 10916 10917 10944
intro 10945
mp 10911 2635 10946
intro 10947
gen 10948
mp 1298 2635 10949
intro 10950
dne 10951
intro 10952
gen 10953
gen 10954
mp 1883 10903 10955
intro 10956
+ 127 3191
= 9547 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
+ 142 3680
= 9558 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
+ 281 9578
+ 479 3788
= 10974 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
* 629 463
+ 479 10983
= 10984 10966
imp 10985 89
all 10986
imp 10987 89
spec 10980 69 2635
* 281 69
+ 142 10990
* 281 70
+ 127 10992
= 10991 10993
spec 10986 70 2635
= 10984 1
* 8411 5
+ 142 10997
* 629 127
* 10999 17
+ 479 11000
= 11001 1
+ 479 8411
= 11003 1
= 9547 1
+ 127 8840
* 10999 5
+ 142 11007
= 11008 1
* 17 281
* 1 11010
+ 11011 127
* 629 163
+ 142 11013
= 1 11014
= 11014 1
+ 127 11011
= 143 10341
spec 15 127 2635
spec 11018 11011 11019
= 11014 143
= 11013 1
* 281 4796
* 629 5612
= 11024 1
* 1 8411
* 5 10999
= 11027 59
spec 6966 17 6967
refl 11026
law 11030
subst 11028 8411 11010 11029 11031
* 1 281
* 11033 17
* 5 629
* 11035 1
* 5 3680
= 11036 11037
spec 85 281 9116
spec 11038 17 11039
* 3191 17
* 3846 127
= 11042 3559
spec 6966 1 6967
refl 11041
law 11045
subst 11043 3191 11033 11044 11046
= 1 11042
* 3846 1
* 629 59
= 11049 11050
* 9578 1
* 800 59
= 11052 11053
all 11054
spec 86 281 2635
spec 11055 1 11056
spec 11051 17 11057
subst 11048 11041 11023 11058 11046
subst 11025 11041 11034 11047 11059
subst 11025 11034 11026 11040 11060
subst 11025 11026 11011 11032 11061
= 11013 3680
refl 10992
law 11064
subst 11063 70 4796 5621 11065
subst 11022 11023 11011 11062 11066
refl 10993
law 11068
subst 11021 10992 11011 11067 11069
subst 11016 11017 11012 11020 11070
subst 11015 10993 11012 11071 11069
= 11008 143
= 11007 1
* 11010 1
* 4319 5
= 11076 1
* 17 11033
* 127 11035
= 11079 1
* 4796 281
spec 9145 281 9146
* 70 281
* 163 629
= 11084 6965
refl 11083
law 11086
subst 11085 70 4796 5621 11087
= 1 11084
spec 9016 281 9156
subst 11089 11083 11078 11090 11087
subst 11080 11083 11081 11088 11091
subst 11080 11081 11011 11082 11092
* 17 3191
* 127 3846
= 11095 368
refl 11094
law 11097
subst 11096 3191 11033 11044 11098
* 4319 1
* 127 3680
= 11100 11101
spec 9154 281 9155
spec 11102 1 11103
subst 11077 11094 11078 11099 11104
subst 11077 11078 11011 11093 11105
= 11007 64
refl 8840
law 11108
subst 11107 8411 11010 11029 11109
subst 11074 11075 11011 11106 11110
refl 11006
law 11112
subst 11073 8840 11011 11111 11113
subst 11009 11017 11012 11020 11114
subst 11009 11012 10993 11072 11115
+ 142 64
= 9547 11117
= 1 10999
refl 8411
law 11120
subst 11119 8411 479 2635 11121
refl 1817
law 11123
subst 11118 479 8411 11122 11124
subst 11005 11006 10993 11116 11125
subst 11004 1817 10993 11126 2635
+ 479 4796
= 11001 11128
refl 10998
law 11130
subst 11129 8411 479 2635 11131
subst 11002 1815 10993 11127 11132
* 5 11010
+ 11134 142
= 1 11001
+ 142 11134
= 2804 10344
spec 15 142 2635
spec 11138 11134 11139
= 11001 2804
= 11000 1
* 11010 5
* 4319 17
= 11144 1
* 5 281
* 17 11146
* 17 629
* 127 11148
= 11149 1
* 3547 281
= 9138 9161
spec 9017 17 9018
spec 11152 281 11153
* 69 281
* 463 629
= 11156 6965
refl 11155
law 11158
subst 11157 69 3547 8385 11159
= 1 11156
= 2038 9093
spec 9154 5 9155
spec 11162 281 11163
subst 11161 11155 11147 11164 11159
subst 11150 11155 11151 11160 11165
subst 11150 11151 11134 11154 11166
* 17 3770
* 629 17
* 127 11169
= 11170 368
spec 6966 5 6967
refl 11168
law 11173
subst 11171 3770 11146 11172 11174
spec 11102 5 11103
subst 11145 11168 11147 11175 11176
subst 11145 11147 11134 11167 11177
= 11000 4796
refl 10997
law 11180
subst 11179 8411 11010 11029 11181
subst 11142 11143 11134 11178 11182
subst 11141 10997 11134 11183 11131
subst 11002 11137 11135 11140 11184
subst 11136 10998 11135 11185 11131
= 10984 2804
= 10983 1
* 281 3547
* 629 2080
= 11190 1
* 5 8411
* 17 10999
= 11193 70
refl 11192
law 11195
subst 11194 8411 11010 11029 11196
* 11146 17
* 11148 1
* 17 3680
= 11199 11200
spec 9017 281 9018
spec 11201 17 11202
* 3770 17
* 11169 127
= 11205 3559
refl 11204
law 11207
subst 11206 3770 11146 11172 11208
= 1 11205
* 11169 1
* 629 70
= 11211 11212
spec 11055 5 11056
spec 11213 17 11214
subst 11210 11204 11189 11215 11208
subst 11191 11204 11198 11209 11216
subst 11191 11198 11192 11203 11217
subst 11191 11192 11134 11197 11218
= 10983 3680
refl 10990
law 11221
subst 11220 69 3547 8385 11222
subst 11188 11189 11134 11219 11223
refl 10991
law 11225
subst 11187 10990 11134 11224 11226
subst 10996 11137 11135 11140 11227
subst 10996 11135 10998 11186 11228
subst 10996 10998 10993 11133 11229
mp 10994 10995 11230
intro 11231
mp 10988 10989 11232
intro 11233
mp 10982 2635 11234
intro 11235
gen 11236
mp 1820 2635 11237
intro 11238
dne 11239
mp 10973 2635 11240
intro 11241
gen 11242
mp 1823 2635 11243
intro 11244
dne 11245
mp 10965 2635 11246
intro 11247
gen 11248
mp 1873 2635 11249
intro 11250
dne 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
mp 1880 10957 11258
intro 11259
spec 9553 1 2635
= 1850 1848
spec 9541 5 2635
+ 142 8833
= 1 11264
refl 1848
law 11266
subst 11265 1848 1850 2635 11267
mp 11262 11263 11268
intro 11269
mp 9543 11261 11270
intro 11271
mp 9555 2635 11272
intro 11273
gen 11274
mp 1853 2635 11275
intro 11276
dne 11277
mp 9546 2635 11278
intro 11279
gen 11280
mp 1856 2635 11281
intro 11282
dne 11283
intro 11284
gen 11285
gen 11286
gen 11287
mp 1870 11260 11288
intro 11289
= 10664 10958
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
= 10849 10966
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
+ 629 9578
= 11305 10975
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
* 833 5
+ 800 11313
+ 281 7833
= 11314 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
* 800 148
+ 629 11323
= 11324 10975
imp 11325 89
all 11326
imp 11327 89
spec 11320 150 2635
* 629 150
+ 281 11330
* 629 25
+ 142 11332
= 11331 11333
spec 11326 25 2635
= 11324 1
+ 281 10999
+ 11337 3846
* 800 142
+ 629 11339
* 800 17
+ 11340 11341
= 11342 1
+ 479 11169
+ 11344 3846
+ 281 10039
+ 11346 11341
= 11347 1
+ 9558 11169
+ 281 11341
+ 11350 10039
= 11351 1
+ 10966 11169
+ 479 9578
+ 11354 10039
= 11355 1
+ 11148 142
+ 6965 11357
* 800 150
+ 479 11359
= 1 11360
= 11360 1
+ 6965 11148
+ 142 11363
* 5 800
* 127 800
+ 11365 11366
+ 479 11367
= 11368 1
+ 142 11148
+ 6965 11370
+ 479 11366
+ 11365 11372
+ 11365 1
= 11373 11374
spec 11138 11148 11139
refl 11371
law 11377
subst 11375 11370 11357 11376 11378
+ 479 11374
+ 11365 2804
= 11380 11381
+ 281 8
+ 5 6408
= 11383 11384
all 11385
spec 34 142 2635
spec 11386 6965 11387
spec 11382 11148 11388
subst 11369 11371 11358 11379 11389
= 11360 2804
= 11359 1
* 629 42
* 800 3557
= 11394 1
+ 3680 11169
+ 9578 10039
= 11397 1
+ 6965 11169
+ 11365 10039
= 11400 11374
* 1 800
= 3788 11402
spec 66 629 2635
spec 11403 17 11404
refl 11399
law 11406
subst 11401 11169 11148 11405 11407
+ 1 10039
= 11397 11409
spec 11403 1 11404
refl 11396
law 11412
subst 11410 3680 6965 11411 11413
subst 11398 11399 11363 11408 11414
* 800 8
+ 9578 3788
= 11416 11417
* 833 8
+ 11313 7833
= 11419 11420
all 11421
spec 74 629 2635
spec 11422 1 11423
spec 11418 17 11424
subst 11395 11396 11363 11415 11425
= 11359 3788
spec 3575 1 3576
refl 11332
law 11429
subst 11427 25 42 11428 11430
subst 11392 11393 11363 11426 11431
refl 11333
law 11433
subst 11391 11332 11363 11432 11434
subst 11362 11364 11358 11390 11435
subst 11361 11333 11358 11436 11434
+ 6965 142
+ 11438 11148
+ 11365 479
+ 11440 11366
= 11441 1
+ 11440 1
= 11443 11381
* 17 833
+ 11445 5
+ 11446 1
+ 11445 8
= 11447 11448
all 11449
spec 23 6965 2635
spec 11450 142 11451
spec 11444 11148 11452
subst 11442 11371 11358 11379 11453
+ 11438 11169
+ 11440 10039
= 11456 11443
refl 11455
law 11458
subst 11457 11169 11148 11405 11459
= 11355 11409
= 11354 1
+ 142 6965
spec 11138 6965 11139
= 11354 2804
refl 10966
law 11466
subst 11465 3680 6965 11411 11467
subst 11462 11463 11438 11464 11468
refl 11353
law 11470
subst 11461 10966 11438 11469 11471
subst 11356 11455 11439 11460 11472
subst 11356 11439 11358 11454 11473
subst 11356 11358 11333 11437 11474
= 11351 11409
refl 11349
law 11477
subst 11476 9558 10966 2635 11478
subst 11352 11353 11333 11475 11479
+ 11148 479
+ 11035 11481
= 1 11351
+ 11035 479
+ 11484 11148
* 17 800
+ 11486 281
+ 11487 11366
= 11488 1
+ 479 11148
+ 11035 11490
+ 281 11366
+ 11486 11492
+ 11486 1
= 11493 11494
+ 1 281
= 6408 11496
spec 15 479 2635
spec 11497 11148 11498
refl 11491
law 11500
subst 11495 11490 11481 11499 11501
+ 11487 1
+ 11486 6408
= 11503 11504
* 127 833
+ 11506 5
+ 11507 1
+ 11506 8
= 11508 11509
all 11510
spec 23 11035 2635
spec 11511 479 11512
spec 11505 11148 11513
subst 11489 11491 11482 11502 11514
+ 11484 11169
+ 11487 10039
= 11517 11503
refl 11516
law 11519
subst 11518 11169 11148 11405 11520
= 11350 1
+ 479 11035
spec 11497 11035 11498
= 11350 6408
spec 11403 5 11404
refl 9558
law 11527
subst 11525 3846 11035 11526 11528
subst 11522 11523 11484 11524 11529
subst 11476 9558 11484 11530 11478
subst 11352 11516 11485 11521 11531
subst 11352 11485 11482 11515 11532
subst 11483 11349 11482 11533 11478
+ 11481 11035
+ 11366 281
+ 11536 11486
= 11537 1
+ 11148 11484
+ 11366 11494
+ 11366 1
+ 11486 11541
= 11540 11542
* 142 833
+ 11544 8
+ 11544 1
+ 5 11546
= 11545 11547
all 11548
spec 34 11148 2635
spec 11549 11035 11550
spec 11543 479 11551
+ 11148 11523
+ 281 11486
+ 11366 11554
= 11555 11541
refl 11553
law 11557
subst 11556 11523 11484 11524 11558
+ 11536 1
+ 11366 6408
= 11560 11561
+ 11544 5
+ 11563 1
= 11564 11545
all 11565
spec 23 11148 2635
spec 11566 479 11567
spec 11562 11035 11568
subst 11538 11553 11539 11559 11569
subst 11538 11539 11482 11552 11570
+ 11481 3846
+ 11536 11341
= 11573 11560
refl 11572
law 11575
subst 11574 3846 11035 11526 11576
+ 1 11341
= 11347 11578
= 11346 1
= 11346 6408
refl 11344
law 11582
subst 11581 11169 11148 11405 11583
subst 11580 11490 11481 11499 11584
refl 11345
law 11586
subst 11579 11344 11481 11585 11587
subst 11348 11572 11535 11577 11588
subst 11348 11535 11482 11571 11589
subst 11348 11482 11349 11534 11590
subst 11348 11349 11333 11480 11591
= 11342 11578
refl 11338
law 11594
subst 11593 11337 11344 2635 11595
subst 11343 11345 11333 11592 11596
+ 4319 281
+ 11035 11598
= 1 11342
+ 11598 11035
* 142 800
+ 11602 629
+ 11603 11486
= 11604 1
+ 11035 281
+ 4319 11606
+ 11602 11494
+ 11602 1
+ 11486 11609
= 11608 11610
+ 4311 8
+ 4311 1
+ 5 11613
= 11612 11614
all 11615
spec 34 4319 2635
spec 11616 11035 11617
spec 11611 281 11618
+ 281 11035
+ 4319 11620
+ 629 11486
+ 11602 11622
= 11623 11609
+ 629 1
+ 1 629
= 11625 11626
spec 15 281 2635
spec 11627 11035 11628
refl 11621
law 11630
subst 11624 11620 11606 11629 11631
+ 11603 1
+ 11602 11625
= 11633 11634
+ 4311 5
+ 11636 1
= 11637 11612
all 11638
spec 23 4319 2635
spec 11639 281 11640
spec 11635 11035 11641
subst 11605 11621 11607 11632 11642
subst 11605 11607 11599 11619 11643
+ 11598 3846
+ 11603 11341
= 11646 11633
refl 11645
law 11648
subst 11647 3846 11035 11526 11649
= 11340 1
+ 281 4319
spec 11627 4319 11628
= 11340 11625
spec 11403 127 11404
refl 11337
law 11656
subst 11654 10999 4319 11655 11657
subst 11651 11652 11598 11653 11658
subst 11593 11337 11598 11659 11595
subst 11343 11645 11601 11650 11660
subst 11343 11601 11599 11644 11661
subst 11600 11338 11599 11662 11595
+ 11035 4319
+ 281 11664
+ 11486 11602
+ 629 11666
= 11667 1
+ 11035 11652
+ 629 11602
+ 11486 11670
= 11671 11494
refl 11669
law 11673
subst 11672 11652 11598 11653 11674
+ 629 11494
+ 11486 11625
= 11676 11677
+ 800 8
+ 800 1
+ 5 11680
= 11679 11681
all 11682
spec 34 281 2635
spec 11683 11035 11684
spec 11678 4319 11685
subst 11668 11669 11599 11675 11686
= 11324 11625
= 11323 1
* 629 3557
+ 17 142
* 800 11691
= 11692 1
+ 3846 10999
+ 11341 11339
= 11695 1
+ 11035 10999
+ 11486 11339
= 11698 11494
refl 11697
law 11700
subst 11699 10999 4319 11655 11701
+ 1 11339
= 11695 11703
refl 11694
law 11705
subst 11704 3846 11035 11526 11706
subst 11696 11697 11664 11702 11707
* 800 25
+ 11341 3788
= 11709 11710
spec 11422 5 11423
spec 11711 127 11712
subst 11693 11694 11664 11708 11713
= 11323 3788
spec 11018 5 11019
refl 11330
law 11717
subst 11715 150 3557 11716 11718
subst 11689 11690 11664 11714 11719
refl 11331
law 11721
subst 11688 11330 11664 11720 11722
subst 11336 11665 11599 11687 11723
subst 11336 11599 11338 11663 11724
subst 11336 11338 11333 11597 11725
mp 11334 11335 11726
intro 11727
mp 11328 11329 11728
intro 11729
mp 11322 2635 11730
intro 11731
gen 11732
mp 10969 2635 11733
intro 11734
dne 11735
mp 11312 2635 11736
intro 11737
gen 11738
mp 10972 2635 11739
intro 11740
dne 11741
mp 11304 2635 11742
intro 11743
gen 11744
mp 1820 2635 11745
intro 11746
dne 11747
mp 11297 2635 11748
intro 11749
gen 11750
mp 1823 2635 11751
intro 11752
dne 11753
intro 11754
intro 11755
gen 11756
gen 11757
gen 11758
gen 11759
mp 1846 11290 11760
intro 11761
+ 127 161
= 1849 11763
imp 11764 89
all 11765
imp 11766 89
= 1849 161
imp 11768 89
all 11769
imp 11770 89
+ 142 5
= 1816 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 3631
imp 4186 11777
= 3191 18
imp 11779 89
all 11780
imp 11781 89
imp 11782 5306
imp 6444 11783
all 11784
spec 1800 127 2635
spec 11785 17 11786
spec 11778 163 11787
= 163 163
spec 11769 5 2635
refl 163
law 11791
mp 11789 11790 11792
intro 11793
mp 11771 11788 11794
= 368 1802
spec 11765 1 2635
= 1847 1
= 1 11763
refl 1802
law 11800
subst 11799 1802 1803 2635 11801
+ 0 1847
= 1 11803
= 11803 1
+ 0 3559
spec 3 3559 2635
= 11803 2
refl 1803
law 11809
subst 11808 368 3559 9122 11810
subst 11805 11806 3559 11807 11811
subst 11804 1803 3559 11812 11810
subst 11798 3559 1803 11813 9122
subst 11798 1803 1802 11802 11814
mp 11796 11797 11815
intro 11816
mp 11767 11795 11817
mp 1874 2635 11818
intro 11819
gen 11820
mp 1806 2635 11821
intro 11822
dne 11823
mp 372 2635 11824
intro 11825
gen 11826
mp 1809 2635 11827
intro 11828
dne 11829
intro 11830
gen 11831
gen 11832
mp 1813 11762 11833
intro 11834
= 368 3979
imp 11836 89
all 11837
imp 11838 89
= 1849 18
imp 11840 89
all 11841
imp 11842 89
imp 11843 8776
imp 8375 11844
= 1816 18
imp 11846 89
all 11847
imp 11848 89
imp 11849 4186
imp 5799 11850
all 11851
spec 1516 17 2635
spec 11852 1 11853
spec 11845 5 11854
mp 1449 11855 2635
subst 8776 8 13 4979 2635
mp 11839 11856 11857
intro 11858
intro 11859
gen 11860
gen 11861
gen 11862
mp 1801 11835 11863
intro 11864
mp 1780 2635 2635
intro 11866
intro 11867
mp 1782 2635 11868
intro 11869
dne 11870
mp 398 2635 2635
intro 11872
intro 11873
mp 1779 11871 11874
intro 11875
dne 11876
mp 398 2635 11877
mp 1782 2635 10715
intro 11879
dne 11880
mp 289 2635 11881
imp 608 289
imp 483 11883
all 11884
imp 11885 89
imp 8431 11886
imp 11887 89
imp 11888 89
imp 8634 11889
mp 11888 2635 2635
intro 11891
intro 11892
mp 11890 2635 11893
intro 11894
dne 11895
mp 11885 2635 2635
intro 11897
intro 11898
mp 11887 11896 11899
intro 11900
dne 11901
spec 11884 1 11902
mp 608 11903 2635
mp 289 11904 2635
intro 11905
intro 11906
gen 11907
mp 1786 11882 11908
intro 11909
mp 1789 11878 11910
intro 11911
intro 11912
gen 11913
gen 11914
gen 11915
mp 1796 11865 11916
intro 11917
imp 1751 89
all 11919
imp 11920 89
imp 9763 89
all 11922
imp 11923 89
spec 11922 1 2635
imp 1916 9763
imp 1957 9790
all 11927
imp 9883 9816
all 11929
all 11930
spec 1755 127 2635
spec 11931 17 11932
spec 11928 5 11933
spec 11926 1 11934
mp 1727 11935 2635
mp 1751 11925 11936
intro 11937
mp 11924 2635 11938
intro 11939
gen 11940
mp 1729 2635 11941
intro 11942
dne 11943
mp 11921 2635 11944
intro 11945
gen 11946
mp 1732 10453 11947
intro 11948
dne 11949
mp 1772 2635 11950
intro 11951
= 5 5
imp 206 11953
+ 59 17
= 11955 17
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 201 11960
imp 11961 89
imp 359 11962
imp 11963 89
imp 11954 11964
imp 11965 89
spec 1770 5 2635
intro 4630
mp 11954 2635 11968
mp 11963 11969 10517
intro 11970
mp 11966 11967 11971
intro 11972
mp 1772 2635 11973
intro 11974
mp 207 11952 11975
intro 11976
dne 11977
gen 11978
gen 11979
mp 1774 11918 11980
intro 11981
mp 1739 2635 10550
mp 534 2635 10544
spec 1742 5 2635
mp 1726 2635 9898
intro 11986
dne 11987
mp 1724 11985 11988
intro 11989
mp 1744 11984 11990
intro 11991
intro 11992
mp 1748 11983 11993
intro 11994
intro 11995
gen 11996
gen 11997
gen 11998
gen 11999
mp 1756 11982 12000
intro 12001
spec 452 1 2635
mp 359 12003 2635
imp 9671 89
all 12005
imp 12006 89
imp 9684 89
all 12008
imp 12009 89
subst 1696 5 208 2635 4630
= 7 183
imp 12012 89
all 12013
imp 12014 89
+ 10249 5
= 12016 142
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 12023 89
all 12024
spec 430 1 2635
spec 429 17 12026
+ 2937 1
= 12028 479
imp 12029 89
imp 9312 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
= 7 673
imp 12039 89
all 12040
imp 12041 89
+ 678 1
= 12043 281
imp 12044 89
imp 12042 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
spec 12051 1 2635
imp 696 12018
imp 12055 89
spec 12033 5 2635
mp 696 2635 2635
mp 12017 12058 2635
intro 12059
mp 12056 12057 12060
intro 12061
mp 12035 12054 12062
intro 12063
mp 12053 2635 12064
intro 12065
gen 12066
mp 12019 2635 12067
intro 12068
dne 12069
intro 12070
mp 12020 2635 2635
intro 12072
intro 12073
mp 12022 2635 12074
intro 12075
dne 12076
mp 12020 12071 12077
intro 12078
mp 12015 2635 2635
intro 12080
intro 12081
mp 12022 2635 12082
intro 12083
dne 12084
mp 12015 12079 12085
intro 12086
mp 12023 12087 2635
mp 12038 2635 12088
intro 12089
gen 12090
mp 12025 12027 12091
intro 12092
dne 12093
subst 12010 208 5 12011 12094
mp 12007 2635 12095
intro 12096
gen 12097
mp 211 12004 12098
intro 12099
dne 12100
intro 12101
gen 12102
gen 12103
mp 1736 12002 12104
intro 12105
mp 102 2635 8951
spec 92 1 2635
mp 92 2635 12108
intro 3364
gen 12110
mp 1715 12109 12111
intro 12112
mp 1718 12107 12113
intro 12114
gen 12115
mp 1722 12106 12116
intro 12117
intro 8659
intro 12119
gen 12120
intro 12121
gen 12122
gen 12123
mp 1712 12118 12124
intro 12125
imp 534 89
imp 1406 12127
imp 12128 89
imp 12129 89
imp 289 12130
imp 12131 89
imp 12132 89
all 12133
imp 1702 89
spec 1444 5 2635
mp 1695 12136 2635
mp 12135 12137 2635
= 6419 671
imp 12139 89
all 12140
imp 12141 89
spec 196 413 2635
= 2804 671
imp 12144 89
all 12145
imp 12146 89
= 6419 479
imp 12148 89
all 12149
imp 12150 89
+ 1133 1
= 12152 281
imp 12153 89
all 12154
imp 12155 89
= 12152 5
imp 12157 89
all 12158
imp 12159 89
imp 6412 12160
imp 12156 12161
+ 2389 1
= 12163 17
imp 12164 89
all 12165
imp 12166 89
= 12163 5
imp 12168 89
all 12169
imp 12170 89
imp 123 12171
imp 12167 12172
all 12173
spec 140 940 2635
spec 12174 142 12175
spec 12162 413 12176
+ 4795 1
= 12178 479
imp 12179 89
all 12180
imp 12181 89
= 6419 4795
imp 12183 89
all 12184
imp 12185 89
* 142 183
= 12152 12187
imp 12188 89
all 12189
imp 12190 89
+ 12187 1
= 12192 5
imp 12193 89
all 12194
imp 12195 89
imp 12196 12160
imp 12191 12197
spec 12174 235 12175
spec 12198 142 12199
+ 142 1354
+ 12201 1
= 12202 4795
imp 12203 89
all 12204
imp 12205 89
= 6419 12201
imp 12207 89
all 12208
imp 12209 89
+ 479 1354
= 12152 12211
imp 12212 89
all 12213
imp 12214 89
+ 12211 1
= 12216 5
imp 12217 89
all 12218
imp 12219 89
imp 12220 12160
imp 12215 12221
+ 127 1354
spec 12174 12223 12175
spec 12222 235 12224
= 940 12223
= 907 1
imp 12227 12160
spec 125 940 2635
spec 12228 12223 12229
+ 51 127
+ 51 12231
= 1 12201
= 12201 1
+ 51 51
+ 127 12235
+ 142 12235
= 12237 1
+ 127 51
+ 51 12239
+ 142 51
+ 51 12241
= 12242 246
spec 11018 51 11019
refl 12240
law 12245
subst 12243 12239 12231 12244 12246
+ 142 246
+ 51 143
= 12248 12249
+ 479 8
+ 5 2804
= 12251 12252
all 12253
spec 34 127 2635
spec 12254 51 12255
spec 12250 51 12256
subst 12238 12240 12232 12247 12257
= 12201 143
= 1 12235
= 12235 1
+ 51 0
s 12262
= 12263 208
add0 51
law 12265
refl 12263
law 12267
subst 12264 12262 51 12266 12268
addS 51 0
law 12270
subst 12261 12263 1354 12269 12271
refl 12235
law 12273
subst 12260 12235 1354 12272 12274
refl 12223
law 12276
subst 12259 1354 12235 12275 12277
subst 12234 12236 12232 12258 12278
subst 12233 12223 12232 12279 12277
+ 12231 51
+ 51 142
+ 12282 51
= 12283 1
+ 12282 1
= 12285 12249
spec 4851 127 4852
spec 12286 51 12287
subst 12284 12240 12232 12247 12288
s 12231
= 1 12283
+ 12231 0
s 12292
+ 12282 0
s 12294
= 12295 208
add0 12231
law 12297
refl 12293
law 12299
subst 12296 12292 12231 12298 12300
addS 12231 0
law 12302
subst 12284 12293 12290 12301 12303
refl 12281
law 12305
subst 12291 12281 12290 12304 12306
= 907 208
= 671 1
= 1 12241
= 12241 1
s 9714
+ 142 0
s 12313
= 12314 208
refl 12312
law 12316
subst 12315 9714 127 9716 12317
addS 127 0
law 12319
subst 12311 12312 413 12318 12320
refl 12239
law 12322
subst 12310 12239 413 12321 12323
subst 12309 12239 12231 12244 12324
refl 940
law 12326
subst 12308 413 12231 12325 12327
subst 12227 12290 12281 12307 12328
subst 12227 12281 12232 12289 12329
subst 12227 12232 12223 12280 12330
mp 12226 12230 12331
mp 12210 12225 12332
+ 163 127
+ 12334 1
= 12335 4795
imp 12336 89
all 12337
imp 12338 89
= 12202 12334
imp 12340 89
all 12341
imp 12342 89
+ 161 142
= 12216 12344
imp 12345 89
all 12346
imp 12347 89
+ 12344 1
= 12349 5
imp 12350 89
all 12351
imp 12352 89
imp 12353 12220
imp 12348 12354
+ 281 1354
+ 12356 1
= 12357 17
imp 12358 89
all 12359
imp 12360 89
= 12357 5
imp 12362 89
all 12363
imp 12364 89
imp 123 12365
imp 12361 12366
all 12367
+ 70 17
spec 140 12223 2635
spec 12368 12369 12370
spec 12355 235 12371
= 143 163
imp 12373 89
all 12374
imp 12375 89
= 2804 161
imp 12377 89
all 12378
imp 12379 89
+ 161 5
= 12216 12381
imp 12382 89
all 12383
imp 12384 89
imp 1406 12385
imp 12380 12386
= 6408 3663
imp 12388 89
all 12389
imp 12390 89
+ 281 17
+ 12392 1
+ 3663 5
= 12393 12394
imp 12395 89
all 12396
imp 12397 89
imp 123 12398
imp 12391 12399
all 12400
= 11625 127
imp 12402 89
all 12403
imp 12404 89
+ 629 17
+ 12406 1
= 12407 150
imp 12408 89
all 12409
imp 12410 89
imp 123 12411
imp 12405 12412
all 12413
all 12414
spec 159 127 2635
spec 12415 70 12416
spec 12401 1354 12417
spec 12387 17 12418
= 184 3435
imp 12420 89
all 12421
imp 12422 89
imp 6697 291
all 12424
imp 12425 311
imp 12425 89
imp 12427 325
imp 12428 89
imp 12426 12429
imp 12430 89
imp 280 12431
imp 12423 12432
all 12433
all 12434
s 6596
* 12436 5
s 12437
= 3638 12438
imp 12439 89
all 12440
imp 12441 89
* 1 12438
+ 12443 281
= 17 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12442 12449
imp 12450 89
imp 12451 89
imp 12435 12452
imp 12453 89
imp 12454 89
imp 261 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 2663 1262
imp 12464 89
imp 12465 89
imp 261 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
= 8 8833
imp 12475 89
all 12476
imp 12477 89
imp 3463 12478
imp 12474 12479
all 12480
= 775 3223
imp 12482 89
all 12483
imp 12484 89
+ 3228 127
= 17 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12485 12491
imp 12492 89
imp 12493 89
imp 3219 12494
imp 12495 89
imp 12496 89
imp 261 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
= 8 8411
imp 12506 89
all 12507
imp 12508 89
imp 12505 12509
imp 1639 12510
all 12511
all 12512
spec 1685 17 2635
spec 12513 5 12514
spec 12481 1 12515
spec 1682 127 12516
mp 1397 12517 2635
= 10319 2938
imp 12519 89
all 12520
imp 12521 89
+ 2943 629
= 17 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
imp 12530 89
imp 2936 12531
imp 12532 89
imp 12533 89
imp 261 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
subst 8384 69 142 2635 8356
subst 12542 142 69 12543 2635
mp 12463 12518 12544
mp 12376 12419 12545
mp 2156 12546 2635
mp 12343 12372 12547
= 12369 235
= 12334 1
imp 12550 12353
spec 125 12369 2635
spec 12551 235 12552
+ 4796 17
= 1 4795
= 4795 1
* 17 246
* 127 3568
= 12558 1
+ 17 4796
spec 3575 4796 3576
+ 2964 70
+ 3053 163
= 12563 1
+ 17 70
+ 127 163
= 12566 128
refl 12565
law 12568
subst 12567 70 4796 5621 12569
+ 1 163
= 12563 12571
refl 12562
law 12573
subst 12572 2964 17 2965 12574
subst 12564 12565 12560 12570 12575
* 127 246
+ 3053 368
= 12577 12578
* 142 8
+ 1847 1849
= 12580 12581
all 12582
spec 74 17 2635
spec 12583 51 12584
spec 12579 1 12585
subst 12559 12562 12560 12576 12586
subst 12559 12560 12554 12561 12587
= 4795 368
refl 235
law 12590
subst 12589 208 246 2726 12591
subst 12556 12557 12554 12588 12592
subst 12555 235 12554 12593 12591
= 12334 3574
refl 12369
law 12596
subst 12595 70 4796 5621 12597
subst 12550 12554 235 12594 12598
mp 12549 12553 12599
mp 12339 12548 12600
mp 12206 12333 12601
mp 12186 12200 12602
= 12178 4795
imp 12604 89
all 12605
imp 12606 89
= 12192 12187
imp 12608 89
all 12609
imp 12610 89
imp 12196 12196
imp 12611 12612
* 479 413
+ 12614 1
= 12615 17
imp 12616 89
all 12617
imp 12618 89
= 12615 5
imp 12620 89
all 12621
imp 12622 89
imp 123 12623
imp 12619 12624
all 12625
spec 140 235 2635
spec 12626 235 12627
spec 12613 142 12628
= 235 235
imp 12556 12196
spec 125 235 2635
spec 12631 235 12632
mp 12630 12633 12591
mp 12607 12629 12634
= 1912 479
imp 12636 89
all 12637
imp 12638 89
= 12178 463
imp 12640 89
all 12641
imp 12642 89
= 12192 1943
imp 12644 89
all 12645
imp 12646 89
= 9862 5
imp 12648 89
all 12649
imp 12650 89
imp 12651 12196
imp 12647 12652
spec 12626 69 12627
spec 12653 142 12654
= 143 142
imp 12656 89
all 12657
imp 12658 89
= 12192 1847
imp 12660 89
all 12661
imp 12662 89
imp 201 12663
imp 12659 12664
= 2804 479
imp 12666 89
all 12667
imp 12668 89
= 9767 1814
imp 12670 89
all 12671
imp 12672 89
imp 123 12673
imp 12669 12674
all 12675
= 6408 127
imp 12677 89
all 12678
imp 12679 89
+ 8411 1
= 12681 163
imp 12682 89
all 12683
imp 12684 89
imp 123 12685
imp 12680 12686
all 12687
all 12688
spec 172 17 2635
spec 12689 17 12690
spec 12676 208 12691
spec 12665 5 12692
spec 107 17 2635
mp 9201 12693 12694
imp 2857 534
spec 1689 5 2635
= 51 5
imp 12698 89
imp 3404 1406
imp 359 12700
spec 225 51 2635
spec 12701 5 12702
= 0 5
imp 12704 89
= 2 17
imp 12706 89
all 12707
imp 12708 89
spec 9335 5 9336
spec 112 5 2635
mp 12709 12710 12711
imp 207 2047
imp 1449 12713
spec 1432 5 2635
spec 12714 142 12715
= 3547 142
spec 10661 17 2635
= 2080 1
subst 12719 69 142 2635 8386
mp 12717 12718 12720
intro 12721
mp 10663 12716 12722
= 0 142
spec 4651 142 4652
spec 3373 142 3378
mp 3371 12726 3380
mp 3087 12727 2635
mp 2802 12725 12728
subst 3088 142 0 2635 3565
mp 12724 12729 12730
intro 12731
mp 8886 12723 12732
subst 206 0 5 2635 9341
mp 1428 12733 12734
intro 12735
mp 12705 12712 12736
mp 355 12703 12737
= 5 51
= 17 142
imp 10176 10004
spec 204 17 2635
spec 12741 142 12742
mp 1942 12743 2635
= 368 127
subst 1696 5 51 2635 4630
subst 12745 51 5 12746 2965
subst 8384 69 17 12747 8356
subst 9962 69 142 2635 12748
mp 12740 12744 12749
intro 12750
refl 51
law 12752
subst 290 51 5 2635 12753
mp 12739 12751 12754
intro 12755
mp 12699 12738 12756
mp 1695 12697 12757
spec 12696 1 12758
mp 1397 12759 2635
mp 494 12695 12760
mp 12643 12655 12761
= 69 142
imp 9913 12651
spec 125 69 2635
spec 12764 142 12765
mp 12763 12766 2635
mp 12639 12762 12767
mp 12182 12635 12768
mp 12182 12603 12769
mp 12151 12177 12770
= 142 413
imp 10225 6412
spec 125 142 2635
spec 12773 413 12774
= 1 671
refl 413
law 12777
subst 12776 413 142 2635 12778
mp 12772 12775 12779
mp 12147 12771 12780
mp 12142 12143 12781
mp 89 2635 12782
intro 12783
gen 12784
mp 2637 2639 12785
intro 12786
dne 12787
mp 89 2635 12788
intro 12789
gen 12790
mp 288 2635 12791
intro 12792
dne 12793
intro 12794
mp 12128 2635 9349
intro 12796
dne 12797
mp 534 12795 12798
intro 12799
mp 12128 2635 3410
intro 12801
dne 12802
mp 1406 12800 12803
intro 12804
mp 12129 2635 2635
intro 12806
intro 12807
mp 12131 2635 12808
intro 12809
dne 12810
mp 12129 12805 12811
intro 12812
mp 12131 2635 10715
intro 12814
dne 12815
mp 289 12813 12816
intro 12817
mp 12132 12818 2635
mp 89 2635 12819
intro 12820
gen 12821
mp 12134 12138 12822
intro 12823
dne 12824
intro 12825
= 1402 6
imp 12827 89
all 12828
imp 12829 89
imp 359 12830
spec 190 51 2635
spec 12831 1 12832
imp 2857 359
imp 604 12834
spec 1400 5 2635
spec 12835 1 12836
mp 355 12837 2635
mp 1397 12838 2635
mp 359 12833 12839
subst 1406 208 5 2635 12840
mp 1695 12826 12841
intro 12842
dne 12843
intro 12844
intro 12845
intro 12846
gen 12847
gen 12848
mp 1707 12126 12849
intro 12850
spec 3373 5 3378
mp 3371 12852 3380
mp 1695 12853 2635
= 184 183
imp 12855 89
all 12856
imp 12857 89
= 775 413
imp 12859 89
all 12860
imp 12861 89
imp 6535 6535
imp 12862 12863
= 672 17
imp 12865 89
all 12866
imp 12867 89
imp 123 10176
imp 12868 12869
all 12870
spec 140 6 2635
spec 12871 6 12872
spec 12864 17 12873
= 6 6
imp 2695 6535
spec 125 6 2635
spec 12876 6 12877
mp 12875 12878 2821
mp 12858 12874 12879
+ 0 5
s 12881
+ 12882 1
= 12883 127
imp 12884 89
all 12885
imp 12886 89
= 184 12882
imp 12888 89
all 12889
imp 12890 89
+ 0 17
s 12892
= 775 12893
imp 12894 89
all 12895
imp 12896 89
+ 12893 1
= 12898 5
imp 12899 89
all 12900
imp 12901 89
imp 12902 6535
imp 12897 12903
s 2
spec 12871 12905 12872
spec 12904 17 12906
= 25 12881
imp 12908 89
all 12909
imp 12910 89
= 775 6
imp 12912 89
all 12913
imp 12914 89
imp 136 12915
spec 190 5 2635
spec 12916 2 12917
imp 12911 89
imp 12709 12919
+ 51 479
= 184 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 880
all 12926
all 12927
* 12290 5
s 12929
= 672 12930
imp 12931 89
all 12932
imp 12933 89
* 1 12930
+ 12935 142
= 17 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12934 12941
imp 12942 89
imp 12943 89
imp 12928 12944
imp 12945 89
imp 12946 89
imp 261 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
+ 51 281
= 184 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 1045
all 12961
all 12962
s 12282
* 12964 5
s 12965
= 775 12966
imp 12967 89
all 12968
imp 12969 89
* 1 12966
+ 12971 127
= 17 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12970 12977
imp 12978 89
imp 12979 89
imp 12963 12980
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
= 8 12892
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 112 12996
imp 12997 89
imp 12991 12998
imp 12960 1192
all 13000
all 13001
imp 13002 12980
imp 13003 89
imp 13004 89
imp 261 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 12998
all 13014
imp 1341 880
all 13016
all 13017
= 246 1356
imp 13019 89
all 13020
imp 13021 89
+ 1361 0
= 17 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13022 13028
imp 13029 89
imp 13030 89
imp 13018 13031
imp 13032 89
imp 13033 89
imp 261 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 1341 1045
all 13043
all 13044
imp 13045 1370
imp 13046 89
imp 13047 89
imp 261 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 12960 2899
all 13057
all 13058
imp 13059 12980
imp 13060 89
imp 13061 89
imp 261 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 1232
all 13071
all 13072
imp 13056 13073
imp 793 1192
all 13075
all 13076
imp 13077 884
imp 13078 89
imp 13079 89
imp 261 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 1178 5252
all 13089
all 13090
imp 13091 1213
imp 13092 89
imp 13093 89
imp 261 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 1232
all 13103
all 13104
imp 13088 13105
all 13106
spec 1238 17 2635
spec 13107 51 13108
spec 13074 0 13109
imp 608 3263
all 13111
imp 13112 89
imp 4474 334
imp 13114 89
imp 13115 89
imp 261 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 483 3263
all 13125
imp 13126 89
imp 13127 13056
imp 4545 13128
imp 903 1192
all 13130
all 13131
imp 13132 923
imp 13133 89
imp 13134 89
imp 261 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 313 13143
imp 13088 13144
all 13145
spec 938 17 2635
spec 13146 0 13147
spec 13129 0 13148
spec 345 17 2635
mp 13124 13149 13150
= 17 51
= 51 17
spec 3405 17 3406
mp 2156 13154 2635
subst 1738 17 51 2635 4656
mp 13153 13155 13156
intro 13157
= 368 0
imp 13159 89
all 13160
imp 13161 89
imp 12745 89
all 13163
imp 13164 89
spec 13111 17 2635
spec 92 17 2635
mp 13165 13166 13167
spec 102 17 2635
mp 13162 13168 13169
mp 13152 13158 13170
intro 13171
mp 13113 13151 13172
mp 13042 13110 13173
spec 13015 1 13174
spec 12999 5 13175
imp 622 1045
all 13177
all 13178
= 2729 2938
imp 13180 89
all 13181
imp 13182 89
+ 2943 479
= 17 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13183 13189
imp 13190 89
imp 13191 89
imp 13179 13192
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
= 1 3568
refl 246
law 13205
subst 13204 246 17 2635 13206
subst 13203 17 246 13207 2635
mp 12955 13176 13208
mp 12911 2635 2635
intro 13210
intro 13211
mp 12920 13209 13212
intro 13213
dne 13214
mp 12911 12918 13215
mp 12891 12907 13216
= 12905 17
= 12882 1
imp 13219 12902
spec 125 12905 2635
spec 13220 17 13221
= 12882 208
refl 12905
law 13224
subst 13223 2 1 4632 13225
subst 13219 208 2704 2725 13226
subst 13219 2704 246 2706 13227
subst 13219 246 17 2635 13228
mp 13218 13222 13229
mp 12887 13217 13230
mp 850 12880 13231
mp 850 2635 13232
intro 13233
gen 13234
mp 354 12854 13235
intro 13236
dne 13237
intro 13238
gen 13239
intro 13240
gen 13241
mp 1690 12851 13242
intro 13243
imp 3978 123
imp 4020 123
all 13246
imp 3463 13247
imp 2924 123
all 13249
imp 3479 13250
all 13251
= 59 5187
imp 13253 89
all 13254
imp 13255 89
imp 13256 291
all 13257
imp 13258 311
imp 13258 89
imp 13260 325
imp 13261 89
imp 13259 13262
imp 13263 89
imp 280 13264
imp 793 13265
all 13266
all 13267
imp 13268 884
imp 13269 89
imp 13270 89
imp 261 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 1493
all 13280
all 13281
spec 1497 127 2635
spec 13282 17 13283
spec 13252 463 13284
spec 13248 1 13285
mp 1676 13286 2635
spec 13245 163 13287
mp 3910 13288 4353
intro 13289
intro 13290
gen 13291
gen 13292
gen 13293
gen 13294
mp 1686 13244 13295
intro 13296
* 673 629
= 184 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 880
all 13303
all 13304
+ 539 1
* 499 5
s 13307
= 13306 13308
imp 13309 89
all 13310
imp 13311 89
* 1 13308
+ 13313 538
= 17 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13312 13319
imp 13320 89
imp 13321 89
imp 13305 13322
imp 13323 89
imp 13324 89
imp 261 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 1621 13333
all 13334
* 0 281
= 184 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 998
all 13341
all 13342
* 0 127
s 13344
+ 13345 1
* 0 142
s 13347
* 13348 5
s 13349
= 13346 13350
imp 13351 89
all 13352
imp 13353 89
* 1 13350
+ 13355 13344
= 17 13356
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13354 13361
imp 13362 89
imp 13363 89
imp 13343 13364
imp 13365 89
imp 13366 89
imp 261 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
ind 1621
imp 622 880
all 13377
all 13378
+ 13348 1
= 13380 2938
imp 13381 89
all 13382
imp 13383 89
+ 2943 13347
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
imp 13379 13393
imp 13394 89
imp 13395 89
imp 261 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
* 0 17
= 1 13405
refl 9914
law 13407
subst 13406 9914 0 9915 13408
= 1 9914
spec 49 1 2635
refl 48
law 13412
subst 13410 48 0 13411 13413
spec 345 5 2635
subst 4485 0 48 13414 13415
subst 13404 0 9914 13409 13416
mp 13375 13376 13417
* 671 479
s 13419
+ 13420 1
= 13421 2938
imp 13422 89
all 13423
imp 13424 89
+ 2943 13419
= 17 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13425 13431
imp 13432 89
imp 13433 89
imp 13179 13434
imp 13435 89
imp 13436 89
imp 261 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
+ 127 5612
= 13446 1
= 1 10234
= 10234 1
* 246 17
* 3568 127
= 13451 1
+ 3578 4796
+ 3580 5612
= 13454 5614
refl 13453
law 13456
subst 13455 3578 17 3584 13457
spec 3593 17 4921
subst 13452 13453 12560 13458 13459
subst 13452 12560 12554 12561 13460
= 10234 3559
refl 10207
law 13463
subst 13462 208 246 2726 13464
subst 13449 13450 12554 13461 13465
subst 13448 10207 12554 13466 13464
subst 13447 12554 10207 13467 12561
* 281 800
+ 800 13469
= 184 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 1045
all 13475
all 13476
+ 281 8072
s 13478
* 13479 5
s 13480
= 775 13481
imp 13482 89
all 13483
imp 13484 89
* 1 13481
+ 13486 127
= 17 13487
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 13485 13492
imp 13493 89
imp 13494 89
imp 13477 13495
imp 13496 89
imp 13497 89
imp 261 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
= 3573 1
= 1 3622
subst 13508 5011 4805 5027 5025
subst 13507 4805 5011 13509 4830
= 184 13469
imp 13511 89
all 13512
imp 13513 89
imp 13514 1045
all 13515
all 13516
s 8072
* 13518 5
s 13519
= 775 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 127
= 17 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
imp 13533 89
imp 13517 13534
imp 13535 89
imp 13536 89
imp 261 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
= 1551 13481
imp 13546 89
all 13547
imp 13548 89
+ 13486 1549
= 17 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13549 13555
imp 13556 89
imp 13557 89
imp 13477 13558
imp 13559 89
imp 13560 89
imp 261 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13545 13569
+ 833 281
= 184 13571
imp 13572 89
all 13573
imp 13574 89
imp 13575 1192
all 13576
all 13577
+ 281 127
s 13579
+ 13580 1
+ 629 142
s 13582
* 13583 5
s 13584
= 13581 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 13579
= 17 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
imp 13598 89
imp 13578 13599
imp 13600 89
imp 13601 89
imp 261 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13088 13610
all 13611
imp 793 2899
all 13613
all 13614
imp 13615 884
imp 13616 89
imp 13617 89
imp 261 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
+ 1179 281
= 184 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 2899
all 13632
all 13633
+ 800 142
s 13635
* 13636 5
s 13637
= 1551 13638
imp 13639 89
all 13640
imp 13641 89
* 1 13638
+ 13643 1549
= 17 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
imp 13651 89
imp 13634 13652
imp 13653 89
imp 13654 89
imp 261 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13626 13663
all 13664
all 13665
imp 2687 13666
spec 1580 17 2635
spec 13667 5 13668
mp 1639 13669 2635
spec 13612 4796 13670
spec 13570 64 13671
mp 1621 13672 2635
subst 13506 4826 5011 13510 13673
subst 13445 12560 10207 13468 13674
intro 13675
gen 13676
mp 13335 13418 13677
intro 13678
gen 13679
gen 13680
mp 1625 13297 13681
intro 13682
imp 903 1045
all 13684
all 13685
imp 13686 923
imp 13687 89
imp 13688 89
imp 261 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
+ 800 899
= 184 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 1045
all 13703
all 13704
+ 281 671
s 13706
* 13707 5
s 13708
= 1551 13709
imp 13710 89
all 13711
imp 13712 89
* 1 13709
+ 13714 1549
= 17 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13713 13720
imp 13721 89
imp 13722 89
imp 13705 13723
imp 13724 89
imp 13725 89
imp 261 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13697 13734
all 13735
imp 1577 13736
all 13737
+ 629 0
= 184 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 880
all 13744
all 13745
+ 479 0
s 13747
* 13748 5
s 13749
= 2220 13750
imp 13751 89
all 13752
imp 13753 89
* 1 13750
+ 13755 2218
= 17 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13754 13761
imp 13762 89
imp 13763 89
imp 13746 13764
imp 13765 89
imp 13766 89
imp 261 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 4485 13775
all 13776
ind 1577
+ 800 0
= 184 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 1045
all 13784
all 13785
+ 281 0
s 13787
* 13788 5
s 13789
= 1551 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 1549
= 17 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
imp 13803 89
imp 13786 13804
imp 13805 89
imp 13806 89
imp 261 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 4534 334
imp 13816 89
imp 13817 89
imp 261 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 4545 4649
imp 13826 13827
imp 265 1192
all 13829
all 13830
imp 13831 4599
imp 13832 89
imp 13833 89
imp 261 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13831 1014
imp 13843 89
imp 13844 89
imp 261 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 119
imp 13842 13854
all 13855
spec 2928 0 2929
spec 13856 0 13857
spec 13828 1 13858
mp 13124 13859 13150
mp 4485 13860 2635
+ 13748 1
= 13862 2938
imp 13863 89
all 13864
imp 13865 89
+ 2943 13747
= 17 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13866 13872
imp 13873 89
imp 13874 89
imp 13179 13875
imp 13876 89
imp 13877 89
imp 261 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
= 1 9714
add0 17
law 13888
refl 3607
law 13890
subst 13887 3607 17 13889 13891
= 1 3607
refl 2712
law 13894
subst 13893 2712 5 3611 13895
subst 2687 5 2712 13896 2635
subst 13886 17 3607 13892 13897
subst 13815 0 1 13861 13898
intro 13899
gen 13900
mp 13777 13778 13901
imp 1287 89
all 13903
imp 13626 89
all 13905
imp 13906 89
spec 974 127 2635
spec 13907 5 13908
+ 833 1125
= 184 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 1192
all 13915
all 13916
+ 1197 1
+ 629 673
s 13919
* 13920 5
s 13921
= 13918 13922
imp 13923 89
all 13924
imp 13925 89
* 1 13922
+ 13927 1196
= 17 13928
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 13926 13933
imp 13934 89
imp 13935 89
imp 13917 13936
imp 13937 89
imp 13938 89
imp 261 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
+ 833 629
= 184 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 1192
all 13953
all 13954
+ 629 479
s 13956
* 13957 5
s 13958
= 13581 13959
imp 13960 89
all 13961
imp 13962 89
* 1 13959
+ 13964 13579
= 17 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13963 13970
imp 13971 89
imp 13972 89
imp 13955 13973
imp 13974 89
imp 13975 89
imp 261 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 285 1076
all 13985
imp 13986 89
+ 1179 2381
= 184 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 2899
all 13993
all 13994
+ 629 127
s 13996
+ 13997 1
s 13698
* 13999 5
s 14000
= 13998 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 13996
= 17 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
imp 14014 89
imp 13995 14015
imp 14016 89
imp 14017 89
imp 261 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 13986 209
imp 13987 119
imp 14028 89
imp 14027 14029
= 672 1135
imp 14031 89
all 14032
imp 14033 89
+ 1140 142
= 17 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14034 14040
imp 14041 89
imp 14042 89
imp 5750 14043
imp 14044 89
imp 14045 89
imp 261 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 2385 2899
all 14055
all 14056
imp 14057 2505
imp 14058 89
imp 14059 89
imp 261 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 989 8400
all 14069
imp 14070 1161
imp 14070 89
imp 14072 1163
imp 14073 89
imp 14071 14074
imp 14075 89
imp 14068 14076
imp 7239 14077
imp 7242 2787
imp 14079 89
imp 14080 89
imp 261 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 4747 5252
all 14090
all 14091
imp 14092 4767
imp 14093 89
imp 14094 89
imp 261 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 7077 1161
imp 7077 89
imp 14105 1163
imp 14106 89
imp 14104 14107
imp 14108 89
imp 14103 14109
imp 14089 14110
all 14111
imp 1032 7027
all 14113
all 14114
imp 14115 1107
imp 14116 89
imp 14117 89
imp 261 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 1129 7027
all 14127
all 14128
imp 14129 1149
imp 14130 89
imp 14131 89
imp 261 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 1036 1076
all 14141
imp 14142 1161
imp 14142 89
imp 14144 1163
imp 14145 89
imp 14143 14146
imp 14147 89
imp 14140 14148
imp 14126 14149
all 14150
all 14151
spec 1172 142 2635
spec 14152 17 14153
spec 14112 1 14154
spec 14078 5 14155
mp 1287 14156 2635
mp 14054 14157 2635
mp 14028 2635 2635
intro 14159
intro 14160
mp 14030 14158 14161
intro 14162
dne 14163
mp 13987 14164 2635
subst 1696 5 1 14165 4630
imp 622 2899
all 14167
all 14168
+ 13583 1
= 14170 2938
imp 14171 89
all 14172
imp 14173 89
+ 2943 13582
= 17 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14174 14180
imp 14181 89
imp 14182 89
imp 14169 14183
imp 14184 89
imp 14185 89
imp 261 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
s 148
+ 142 183
= 1550 1
+ 51 11691
+ 479 413
= 1 14199
= 14199 1
+ 142 3570
+ 479 12231
= 14203 1
+ 51 148
+ 51 1549
= 14206 246
spec 11138 17 11139
refl 14205
law 14209
subst 14207 148 11691 14208 14210
+ 479 246
+ 51 2804
= 14212 14213
spec 11386 51 11387
spec 14214 17 14215
subst 14204 14205 14198 14211 14216
= 14199 2804
= 413 1
spec 3575 51 3576
= 1 12239
= 12239 1
= 12312 208
refl 3608
law 14224
subst 14223 3607 17 13889 14225
addS 17 0
law 14227
subst 14222 3608 183 14226 14228
refl 3604
law 14230
subst 14221 3604 183 14229 14231
subst 14219 3604 3570 14220 14232
refl 14196
law 14234
subst 14218 183 3570 14233 14235
subst 14201 14202 14198 14217 14236
subst 14200 14196 14198 14237 14235
+ 11691 51
+ 127 479
+ 14240 51
= 14241 1
+ 17 12282
+ 127 246
+ 51 128
= 14244 14245
+ 142 8
+ 5 143
= 14247 14248
all 14249
spec 34 17 2635
spec 14250 51 14251
spec 14246 142 14252
+ 17 12241
+ 479 51
+ 127 14255
= 14256 128
spec 11138 51 11139
refl 14254
law 14259
subst 14257 12241 12282 14258 14260
+ 14240 1
+ 127 2804
= 14262 14263
+ 11772 1
= 14265 14247
all 14266
spec 23 17 2635
spec 14267 142 14268
spec 14264 51 14269
subst 14242 14254 14243 14261 14270
subst 14242 14243 14198 14253 14271
s 11691
= 1 14241
+ 11691 0
s 14275
+ 14240 0
s 14277
= 14278 208
add0 11691
law 14280
refl 14276
law 14282
subst 14279 14275 11691 14281 14283
addS 11691 0
law 14285
subst 14242 14276 14273 14284 14286
refl 14239
law 14288
subst 14274 14239 14273 14287 14289
= 1550 208
refl 14195
law 14292
subst 14291 148 11691 14208 14293
subst 14197 14273 14239 14290 14294
subst 14197 14239 14198 14272 14295
subst 14197 14198 14196 14238 14296
+ 1179 800
s 14298
= 184 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 2899
all 14304
all 14305
s 1174
s 14307
* 14308 5
s 14309
= 775 14310
imp 14311 89
all 14312
imp 14313 89
* 1 14310
+ 14315 127
= 17 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14314 14321
imp 14322 89
imp 14323 89
imp 14306 14324
imp 14325 89
imp 14326 89
imp 261 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
refl 128
law 14336
= 59 1196
imp 14338 89
all 14339
imp 14340 89
imp 14341 290
imp 285 14342
all 14343
imp 14344 89
= 184 14298
imp 14346 89
all 14347
imp 14348 89
imp 14349 2899
all 14350
all 14351
* 14307 5
s 14353
= 775 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 127
= 17 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
imp 14367 89
imp 14352 14368
imp 14369 89
imp 14370 89
imp 261 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
= 59 13956
imp 14380 89
all 14381
imp 14382 89
imp 14383 290
imp 989 14384
all 14385
imp 14386 89
imp 14387 14335
imp 14379 14388
imp 903 5252
all 14390
all 14391
imp 14392 923
imp 14393 89
imp 14394 89
imp 261 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 875 14403
imp 7454 14404
all 14405
spec 938 142 2635
spec 14406 148 14407
spec 14389 128 14408
mp 13984 14409 2635
imp 14344 13986
imp 13986 14344
imp 14412 89
imp 14411 14413
= 59 12406
imp 14415 89
all 14416
imp 14417 89
imp 14418 290
imp 989 14419
all 14420
imp 14421 8046
imp 8046 14421
imp 14423 89
imp 14422 14424
imp 14425 89
spec 1530 142 2635
spec 14426 17 14427
mp 14411 2635 2635
intro 14429
intro 14430
mp 14414 14428 14431
intro 14432
dne 14433
mp 14344 14434 2635
mp 13986 2635 14435
intro 14436
mp 14345 14410 14437
subst 14335 128 128 14337 14438
subst 14194 14195 14196 14297 14439
subst 14026 1 5 14166 14440
mp 13947 2635 14441
intro 14442
mp 14027 2635 2635
intro 14444
intro 14445
mp 14030 14158 14446
intro 14447
dne 14448
mp 13986 14449 2635
subst 1696 5 208 14450 4630
+ 629 671
s 14452
+ 14453 1
= 14454 2938
imp 14455 89
all 14456
imp 14457 89
+ 2943 14452
= 17 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 89
imp 14169 14467
imp 14468 89
imp 14469 89
imp 261 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
s 128
+ 127 208
s 11772
= 14481 1
+ 51 3574
+ 142 6
= 1 14484
= 14484 1
+ 142 3568
= 14487 1
+ 51 11772
= 14489 246
spec 11018 1 11019
refl 14245
law 14492
subst 14490 128 3574 14491 14493
spec 12250 1 12256
subst 14488 14245 14483 14494 14495
= 14484 143
refl 14480
law 14498
subst 14497 208 246 2726 14499
subst 14486 14244 14483 14496 14500
subst 14485 14480 14483 14501 14499
+ 3574 51
+ 5 142
+ 14504 51
= 14505 1
+ 1 12231
spec 6046 127 6048
+ 1 12239
+ 5 12241
= 14510 8
refl 14509
law 14512
subst 14511 12239 12231 12244 14513
+ 14504 1
= 14515 14248
spec 22 127 6061
spec 14516 51 14517
subst 14506 14509 14507 14514 14518
subst 14506 14507 14483 14508 14519
s 3574
= 1 14505
+ 3574 0
s 14523
+ 14504 0
s 14525
= 14526 208
add0 3574
law 14528
refl 14524
law 14530
subst 14527 14523 3574 14529 14531
addS 3574 0
law 14533
subst 14506 14524 14521 14532 14534
refl 14503
law 14536
subst 14522 14503 14521 14535 14537
= 14481 208
refl 14479
law 14540
subst 14539 128 3574 14491 14541
subst 14482 14521 14503 14538 14542
subst 14482 14503 14483 14520 14543
subst 14482 14483 14480 14502 14544
= 941 14310
imp 14546 89
all 14547
imp 14548 89
+ 14315 413
= 17 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14549 14555
imp 14556 89
imp 14557 89
imp 14306 14558
imp 14559 89
imp 14560 89
imp 261 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14386 14569
imp 14379 14570
imp 14392 954
imp 14572 89
imp 14573 89
imp 261 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 873 14582
imp 7454 14583
all 14584
spec 969 142 2635
spec 14585 148 14586
spec 14571 128 14587
mp 13984 14588 2635
mp 14412 2635 2635
intro 14590
intro 14591
mp 14414 14428 14592
intro 14593
dne 14594
mp 13986 14595 2635
mp 14344 14589 14596
subst 14335 14479 14480 14545 14597
subst 14478 14195 14196 14297 14598
subst 14026 208 5 14451 14599
mp 13947 2635 14600
intro 14601
mp 13987 14443 14602
intro 14603
dne 14604
intro 14605
imp 7228 2676
imp 14607 89
imp 14608 89
imp 261 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
= 13998 14354
imp 14618 89
all 14619
imp 14620 89
+ 14359 13996
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 89
imp 14352 14630
imp 14631 89
imp 14632 89
imp 261 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14617 14641
spec 14642 1 2635
mp 1287 14643 2635
mp 13984 14606 14644
mp 13947 2635 14645
intro 14646
gen 14647
mp 13904 13909 14648
intro 14649
dne 14650
intro 14651
gen 14652
intro 14653
gen 14654
mp 13738 13902 14655
intro 14656
gen 14657
gen 14658
mp 1581 13683 14659
intro 14660
= 59 2218
imp 14662 89
all 14663
imp 14664 89
imp 14665 290
imp 608 14666
spec 14667 1 2635
mp 289 14668 2635
= 70 11772
imp 14670 89
all 14671
imp 14672 89
imp 1299 14673
imp 8634 14674
spec 1506 1 2635
spec 1505 17 14676
spec 14675 5 14677
mp 289 14678 2635
mp 398 14679 2635
mp 1521 14669 14680
intro 14681
intro 14682
gen 14683
intro 14684
mp 1525 2635 14685
imp 14673 1299
imp 8634 14687
spec 1516 1 2635
spec 1515 17 14689
spec 14688 5 14690
mp 289 14691 2635
mp 1521 14692 2635
mp 398 8658 14693
intro 14694
intro 14695
gen 14696
intro 14697
mp 1526 14686 14698
intro 14699
gen 14700
gen 14701
mp 1531 14661 14702
intro 14703
= 1849 1225
imp 14705 89
all 14706
= 1816 127
imp 14708 89
all 14709
imp 14710 89
+ 2218 1
= 14712 142
imp 14713 89
all 14714
imp 14715 89
spec 102 142 2635
subst 6444 0 17 4657 14717
intro 14718
= 128 0
imp 14720 89
all 14721
imp 14722 89
spec 1511 17 2635
+ 3911 1
+ 0 142
= 14725 14726
imp 14727 89
all 14728
imp 14729 89
= 14265 12881
imp 14731 89
all 14732
imp 14733 89
= 143 0
imp 14735 89
all 14736
imp 14737 89
imp 14734 14738
+ 586 1
= 14740 18
imp 14741 89
all 14742
imp 14743 89
= 2804 17
imp 14745 89
all 14746
imp 14747 89
imp 14744 14748
all 14749
spec 181 17 2635
spec 14750 0 14751
spec 14739 127 14752
= 14712 14726
imp 14754 89
all 14755
imp 14756 89
= 14725 2218
imp 14758 89
all 14759
imp 14760 89
+ 3941 1
= 14762 6599
imp 14763 89
all 14764
imp 14765 89
+ 6599 1
= 14767 5
imp 14768 89
all 14769
imp 14770 89
= 14762 5
imp 14772 89
all 14773
imp 14774 89
imp 14771 14775
imp 14766 14776
+ 0 127
+ 479 281
+ 14779 1
= 14780 17
imp 14781 89
all 14782
imp 14783 89
= 14780 5
imp 14785 89
all 14786
imp 14787 89
imp 123 14788
imp 14784 14789
all 14790
+ 17 127
spec 140 14792 2635
spec 14791 1225 14793
spec 14777 14778 14794
= 14792 1225
= 3911 1
imp 14797 14775
spec 125 14792 2635
spec 14798 1225 14799
= 1 2218
spec 11018 17 11019
refl 1225
law 14803
subst 14801 1225 14792 14802 14804
mp 14796 14800 14805
mp 14761 14795 14806
= 143 14726
imp 14808 89
all 14809
imp 14810 89
= 14767 479
imp 14812 89
all 14813
imp 14814 89
= 2804 5
imp 14816 89
all 14817
imp 14818 89
imp 14819 14771
imp 14815 14820
+ 7468 1
= 14822 17
imp 14823 89
all 14824
imp 14825 89
= 14822 5
imp 14827 89
all 14828
imp 14829 89
imp 123 14830
imp 14826 14831
all 14832
spec 140 1225 2635
spec 14833 127 14834
spec 14821 14778 14835
mp 14716 14836 2635
= 127 14778
= 142 1
imp 14839 14819
spec 125 127 2635
spec 14840 14778 14841
= 1 14726
spec 3 127 2635
refl 14778
law 14845
subst 14843 14778 127 14844 14846
mp 14838 14842 14847
mp 14811 14837 14848
mp 14757 14807 14849
mp 14730 14753 14850
mp 14723 14724 14851
mp 1737 14719 14852
intro 14853
= 9979 142
imp 14855 89
all 14856
imp 14857 89
= 14712 1814
imp 14859 89
all 14860
imp 14861 89
= 14767 8411
imp 14863 89
all 14864
imp 14865 89
= 12681 5
imp 14867 89
all 14868
imp 14869 89
imp 14870 14771
imp 14866 14871
spec 14833 1849 14834
spec 14872 127 14873
= 1225 1849
= 2218 1
imp 14876 14771
spec 125 1225 2635
spec 14877 1849 14878
= 1 1814
refl 1849
law 14881
subst 14880 1849 1225 2635 14882
mp 14875 14879 14883
mp 14862 14874 14884
= 9767 142
imp 14886 89
all 14887
imp 14888 89
= 9979 8833
imp 14890 89
all 14891
imp 14892 89
* 281 127
= 12681 14894
imp 14895 89
all 14896
imp 14897 89
+ 14894 1
= 14899 5
imp 14900 89
all 14901
imp 14902 89
imp 14903 14870
imp 14898 14904
+ 10999 1
= 14906 17
imp 14907 89
all 14908
imp 14909 89
= 14906 5
imp 14911 89
all 14912
imp 14913 89
imp 123 14914
imp 14910 14915
all 14916
spec 140 1849 2635
spec 14917 1847 14918
spec 14905 127 14919
= 6408 281
imp 14921 89
all 14922
imp 14923 89
= 12681 3770
imp 14925 89
all 14926
imp 14927 89
imp 123 14928
imp 14924 14929
= 11625 629
imp 14931 89
all 14932
imp 14933 89
+ 11169 1
= 14935 3846
imp 14936 89
all 14937
imp 14938 89
imp 123 14939
imp 14934 14940
all 14941
= 11680 127
imp 14943 89
all 14944
imp 14945 89
+ 11341 1
= 14947 163
imp 14948 89
all 14949
imp 14950 89
imp 123 14951
imp 14946 14952
all 14953
all 14954
spec 172 142 2635
spec 14955 142 14956
spec 14942 1 14957
spec 14930 5 14958
spec 107 142 2635
mp 12669 14959 14960
imp 402 394
spec 221 5 2635
spec 14962 1 14963
mp 215 14964 2635
mp 219 14961 14965
mp 14893 14920 14966
= 1847 127
= 8833 1
imp 14969 14903
spec 125 1847 2635
spec 14970 127 14971
mp 14968 14972 2635
mp 14889 14967 14973
mp 14858 14885 14974
mp 14716 14854 14975
mp 14711 2635 14976
intro 14977
= 3191 142
imp 14979 89
all 14980
imp 14981 89
spec 14980 1 2635
= 9539 2218
+ 1 3770
= 14985 10341
= 3770 142
imp 14986 14987
+ 1 11169
= 14989 13
= 11169 5
imp 14990 14991
all 14992
spec 46 1816 2635
spec 14993 127 14994
spec 14988 142 14995
= 10664 1
+ 8833 1816
+ 14894 3770
= 14999 1
* 479 25
* 281 150
= 15002 1
= 15002 3191
refl 15001
law 15005
subst 15004 25 5 2635 15006
subst 15003 1814 2218 2635 15007
= 1 15002
* 281 128
+ 14894 3191
= 15010 15011
* 629 8
+ 3846 3680
= 15013 15014
all 15015
spec 74 479 2635
spec 15016 17 15017
spec 15012 1 15018
subst 15009 15001 14998 15019 15006
subst 15000 15001 2218 15008 15020
= 10664 14985
= 1 14894
refl 8833
law 15024
subst 15023 8833 142 2635 15025
refl 9539
law 15027
subst 15022 142 8833 15026 15028
subst 14997 14998 2218 15021 15029
mp 14984 14996 15030
mp 14708 14983 15031
intro 15032
mp 14982 2635 15033
intro 15034
gen 15035
mp 122 2635 15036
intro 15037
dne 15038
mp 14711 2635 15039
intro 15040
mp 215 14978 15041
intro 15042
dne 15043
mp 14711 2635 15044
intro 15045
gen 15046
mp 14707 2635 15047
intro 15048
dne 15049
mp 8375 2635 15050
intro 15051
gen 15052
mp 371 2635 15053
intro 15054
dne 15055
intro 15056
intro 15057
gen 15058
gen 15059
gen 15060
mp 1517 14704 15061
intro 15062
spec 229 1 2635
spec 228 0 15064
mp 1510 15065 2635
mp 112 15066 10447
intro 15067
gen 15068
mp 1512 15063 15069
intro 15070
imp 14707 89
= 1816 2218
imp 15073 89
all 15074
imp 15075 89
= 12580 1225
spec 15074 8 2635
* 479 18
= 15079 1
+ 8833 1814
= 15081 1
= 1815 143
refl 1859
law 15084
subst 15083 1849 17 2635 15085
+ 1 1814
= 15081 15087
refl 12581
law 15089
subst 15088 1847 127 2635 15090
subst 15082 1859 1225 15086 15091
= 15001 14998
* 281 8
+ 3770 3191
= 15094 15095
all 15096
spec 74 142 2635
spec 15097 5 15098
spec 15093 1 15099
subst 15080 12581 1225 15092 15100
mp 15077 15078 15101
intro 15102
mp 15076 2635 15103
intro 15104
gen 15105
mp 8374 2635 15106
intro 15107
dne 15108
mp 15072 2635 15109
intro 15110
gen 15111
mp 371 2635 15112
intro 15113
dne 15114
intro 15115
intro 15116
gen 15117
gen 15118
gen 15119
mp 1507 15071 15120
intro 15121
imp 903 1477
all 15123
all 15124
imp 15125 923
imp 15126 89
imp 15127 89
imp 261 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 1160 123
all 15137
imp 15136 15138
all 15139
imp 1495 15140
all 15141
imp 265 12432
all 15143
all 15144
imp 15145 1014
imp 15146 89
imp 15147 89
imp 261 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 4485 123
all 15157
imp 15156 15158
all 15159
ind 1495
imp 4545 123
all 15162
imp 15145 334
imp 15164 89
imp 15165 89
imp 261 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 4586 334
imp 15175 89
imp 15176 89
imp 261 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 4586 1014
imp 15186 89
imp 15187 89
imp 261 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 4649
imp 15185 15197
imp 4613 4599
imp 15199 89
imp 15200 89
imp 261 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 4624 119
imp 15209 15210
all 15211
imp 5577 1064
imp 15213 89
imp 15214 89
imp 261 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 119
imp 5588 15224
all 15225
all 15226
spec 1123 69 2635
spec 15227 0 15228
spec 15212 0 15229
spec 15198 1 15230
spec 345 69 2635
mp 15174 15231 15232
mp 15156 15233 2635
intro 10447
gen 15235
subst 15163 0 1 15234 15236
intro 15237
gen 15238
mp 15160 15161 15239
imp 4520 1064
imp 15241 89
imp 15242 89
imp 261 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
spec 3482 5 3483
imp 2516 136
all 15255
imp 5151 123
all 15257
= 59 1648
imp 15259 89
all 15260
imp 15261 89
imp 15262 1076
all 15263
imp 15264 89
imp 4778 123
all 15266
imp 15264 209
imp 15265 119
imp 15269 89
imp 15268 15270
imp 1129 2182
all 15272
all 15273
imp 15274 14043
imp 15275 89
imp 15276 89
imp 261 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 2388 2505
imp 15286 89
imp 15287 89
imp 261 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
= 59 3435
imp 15297 89
all 15298
imp 15299 89
imp 15300 8400
all 15301
imp 15302 1161
imp 15302 89
imp 15304 1163
imp 15305 89
imp 15303 15306
imp 15307 89
imp 15296 15308
imp 2352 15309
imp 6565 2787
imp 15311 89
imp 15312 89
imp 261 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 6708 4767
imp 15322 89
imp 15323 89
imp 261 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 6699 1161
imp 6700 1163
imp 15334 89
imp 15333 15335
imp 15336 89
imp 15332 15337
imp 15321 15338
all 15339
imp 1032 5206
all 15341
all 15342
imp 15343 1107
imp 15344 89
imp 15345 89
imp 261 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 1129 5206
all 15355
all 15356
imp 15357 1149
imp 15358 89
imp 15359 89
imp 261 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 1468 1076
all 15369
imp 15370 1161
imp 15370 89
imp 15372 1163
imp 15373 89
imp 15371 15374
imp 15375 89
imp 15368 15376
imp 15354 15377
all 15378
all 15379
spec 1172 1943 2635
spec 15380 17 15381
spec 15340 1 15382
spec 15310 5 15383
mp 15251 15384 2635
mp 15285 15385 2635
mp 15269 2635 2635
intro 15387
intro 15388
mp 15271 15386 15389
intro 15390
dne 15391
mp 15265 15392 2635
subst 1696 5 1 15393 4630
imp 123 745
imp 2650 15395
imp 123 14819
imp 14748 15397
all 15398
spec 140 17 2635
spec 15399 1 15400
spec 15396 5 15401
imp 7009 745
spec 15403 1 2635
mp 7438 15404 2635
mp 136 15402 15405
= 672 4753
imp 15407 89
all 15408
imp 15409 89
+ 4758 142
= 17 15411
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 15410 15416
imp 15417 89
imp 15418 89
imp 4750 15419
imp 15420 89
imp 15421 89
imp 261 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
= 2804 673
imp 15431 89
all 15432
imp 15433 89
= 6408 899
imp 15435 89
all 15436
imp 15437 89
imp 6692 123
imp 7892 15439
imp 15438 15440
= 11625 1125
imp 15442 89
all 15443
imp 15444 89
imp 7924 123
imp 7910 15446
imp 15445 15447
all 15448
= 184 3724
imp 15450 89
all 15451
imp 15452 89
imp 15453 7948
all 15454
all 15455
* 6657 5
s 15457
= 672 15458
imp 15459 89
all 15460
imp 15461 89
* 1 15458
+ 15463 142
= 17 15464
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 15462 15469
imp 15470 89
imp 15471 89
imp 15456 15472
imp 15473 89
imp 15474 89
imp 261 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 7951 1064
imp 15484 89
imp 15485 89
imp 261 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 123
imp 15483 15495
imp 14946 15496
all 15497
all 15498
= 59 6868
imp 15500 89
all 15501
imp 15502 89
imp 15503 291
all 15504
imp 15505 311
imp 15505 89
imp 15507 325
imp 15508 89
imp 15506 15509
imp 15510 89
imp 280 15511
imp 1243 15512
all 15513
all 15514
imp 15515 1262
imp 15516 89
imp 15517 89
imp 261 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 1032 15512
all 15527
all 15528
imp 15529 1064
imp 15530 89
imp 15531 89
imp 261 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 123
imp 15526 15541
imp 147 15542
all 15543
all 15544
all 15545
spec 1294 479 2635
spec 15546 142 15547
spec 15499 671 15548
spec 15449 1 15549
spec 15441 5 15550
spec 117 142 2635
mp 15434 15551 15552
mp 7438 15553 2635
mp 15430 15554 2635
mp 219 15406 15555
mp 132 2635 15556
intro 15557
gen 15558
mp 7440 7459 15559
intro 15560
dne 15561
intro 15562
gen 15563
subst 15267 1 5 15394 15564
mp 15256 2635 15565
intro 15566
mp 15268 2635 2635
intro 15568
intro 15569
mp 15271 15386 15570
intro 15571
dne 15572
mp 15264 15573 2635
subst 1696 5 208 15574 4630
imp 6655 209
imp 6656 119
imp 15577 89
imp 15576 15578
spec 7899 5 7991
mp 7438 15580 2635
mp 15430 15581 2635
mp 15576 2635 2635
intro 15583
intro 15584
mp 15579 15582 15585
intro 15586
dne 15587
mp 6655 15588 6975
subst 1696 5 208 15589 4630
imp 745 10200
spec 190 17 2635
spec 15591 1 15592
mp 136 15593 15405
subst 10176 208 5 15590 15594
mp 6531 2635 15595
intro 15596
gen 15597
mp 7440 7459 15598
intro 15599
dne 15600
intro 15601
gen 15602
subst 15267 208 5 15575 15603
mp 15256 2635 15604
intro 15605
mp 15265 15567 15606
intro 15607
dne 15608
intro 15609
imp 2341 2676
imp 15611 89
imp 15612 89
imp 261 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 7438 123
all 15622
imp 15621 15623
spec 15624 1 2635
mp 15251 15625 2635
mp 15258 15610 15626
mp 15256 2635 15627
intro 15628
gen 15629
mp 15253 15254 15630
intro 15631
dne 15632
intro 15633
gen 15634
intro 15635
gen 15636
mp 15142 15240 15637
gen 15638
gen 15639
mp 1498 15122 15640
intro 15641
imp 4186 1299
imp 10663 15643
spec 1453 1 2635
spec 1452 127 15645
spec 15644 17 15646
mp 608 15647 2635
mp 1874 15648 2635
mp 289 8395 15649
mp 398 15650 2635
intro 15651
intro 15652
gen 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
mp 1463 15642 15659
intro 15660
= 9127 17
spec 14709 59 2635
* 479 69
= 15664 1
* 8833 5
= 15666 1
= 15666 64
refl 8879
law 15669
subst 15668 1847 127 2635 15670
subst 15667 368 17 2635 15671
= 1 15666
* 479 70
= 8834 15674
* 3770 1
* 281 59
= 15676 15677
all 15678
spec 86 142 2635
spec 15679 5 15680
spec 15675 1 15681
subst 15673 8879 9127 15682 15670
subst 15665 8879 17 15672 15683
mp 15662 15663 15684
intro 15685
mp 14711 2635 15686
intro 15687
gen 15688
mp 371 2635 15689
intro 15690
dne 15691
mp 8375 2635 15692
intro 15693
gen 15694
mp 371 2635 15695
intro 15696
dne 15697
intro 15698
intro 15699
gen 15700
gen 15701
gen 15702
mp 1454 15661 15703
intro 15704
spec 1426 1 2635
mp 1406 15706 2635
mp 1414 15707 2635
imp 12134 89
spec 12133 1 2635
spec 12701 1 12702
spec 1432 1 2635
spec 1431 5 15712
mp 398 15713 2635
spec 4651 5 4652
mp 355 15715 12854
mp 12704 15716 8945
intro 15717
mp 1429 15714 15718
mp 206 15719 10449
intro 15720
mp 4650 10448 15721
mp 359 15711 15722
subst 290 51 1 2635 12753
mp 290 2635 15724
intro 15725
mp 3404 15723 15726
mp 1406 2635 15727
spec 225 1 2635
spec 224 5 15729
spec 1302 1 2635
spec 1301 5 15731
mp 398 15732 2635
mp 1429 15733 15718
mp 219 15730 15734
mp 1415 15735 2635
mp 494 15728 15736
intro 15737
mp 1436 11872 15738
intro 15739
mp 1439 15710 15740
intro 15741
intro 15742
mp 1415 2635 2635
intro 15744
intro 15745
mp 1417 2635 15746
intro 15747
dne 15748
mp 1415 15743 15749
intro 15750
mp 1407 2635 2635
intro 15752
intro 15753
mp 1417 2635 15754
intro 15755
dne 15756
mp 1407 15751 15757
intro 15758
mp 1418 2635 2635
intro 15760
intro 15761
mp 1420 2635 15762
intro 15763
dne 15764
mp 1418 15759 15765
intro 15766
mp 1420 2635 11874
intro 15768
dne 15769
mp 398 15767 15770
intro 15771
mp 1421 15772 2635
mp 15709 2635 15773
intro 15774
gen 15775
mp 1423 15708 15776
intro 15777
dne 15778
intro 15779
intro 15780
gen 15781
mp 1445 15705 15782
intro 15783
spec 1308 1 2635
subst 398 5 0 2635 2635
mp 1307 15785 15786
mp 206 2635 15787
intro 15788
intro 15789
intro 15790
gen 15791
gen 15792
mp 1433 15784 15793
intro 15794
imp 1696 89
imp 15796 89
imp 1407 15797
imp 15798 89
imp 15799 89
imp 289 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
spec 15803 1 2635
mp 1415 15752 2635
intro 15807
mp 1418 11872 15808
intro 15809
mp 1421 15806 15810
intro 15811
mp 15805 2635 15812
intro 15813
dne 15814
intro 15815
intro 15816
gen 15817
mp 1410 3408 15818
intro 15819
mp 1413 2635 15820
intro 15821
dne 15822
intro 15823
intro 15824
gen 15825
mp 1427 15795 15826
intro 15827
imp 12739 89
= 184 1354
imp 15830 89
all 15831
imp 15832 89
imp 15833 998
all 15834
all 15835
s 1354
* 15837 5
s 15838
= 1402 15839
imp 15840 89
all 15841
imp 15842 89
* 1 15839
+ 15844 51
= 17 15845
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 15843 15850
imp 15851 89
imp 15852 89
imp 15836 15853
imp 15854 89
imp 15855 89
imp 261 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15833 880
all 15865
all 15866
imp 15867 15853
imp 15868 89
imp 15869 89
imp 261 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 12834
imp 2156 15879
imp 15833 1045
all 15881
all 15882
= 672 15839
imp 15884 89
all 15885
imp 15886 89
+ 15844 142
= 17 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 15887 15893
imp 15894 89
imp 15895 89
imp 15883 15896
imp 15897 89
imp 15898 89
imp 261 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 2687 123
imp 15907 15908
imp 2565 15909
all 15910
imp 15833 1192
all 15912
all 15913
imp 15914 15896
imp 15915 89
imp 15916 89
imp 261 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 1288
imp 2156 15926
all 15927
all 15928
imp 7239 13249
imp 147 15930
all 15931
all 15932
all 15933
spec 1294 5 2635
spec 15934 1354 15935
spec 15929 5 15936
spec 15911 51 15937
spec 15880 1 15938
mp 1695 15939 2635
imp 289 1318
all 15941
imp 1341 998
all 15943
all 15944
imp 15945 13031
imp 15946 89
imp 15947 89
imp 261 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 13018 1370
imp 15957 89
imp 15958 89
imp 261 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 608 1318
all 15968
= 941 15839
imp 15970 89
all 15971
imp 15972 89
+ 15844 413
= 17 15974
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 15973 15979
imp 15980 89
imp 15981 89
imp 15867 15982
imp 15983 89
imp 15984 89
imp 261 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15969 15993
imp 15967 15994
imp 13686 954
imp 15996 89
imp 15997 89
imp 261 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 2323 16006
imp 1545 16007
all 16008
spec 969 5 2635
spec 16009 51 16010
spec 15995 0 16011
imp 289 3263
all 16013
imp 16014 89
imp 1001 334
imp 16016 89
imp 16017 89
imp 261 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 13113 15967
imp 4485 16027
imp 2323 89
imp 16029 13697
imp 1545 16030
all 16031
spec 938 5 2635
spec 16032 0 16033
spec 16028 0 16034
mp 16026 16035 13415
spec 3405 5 3406
mp 1695 16037 2635
mp 12698 16038 12746
intro 16039
= 70 0
imp 16041 89
all 16042
imp 16043 89
spec 16013 5 2635
mp 9254 16045 8673
spec 102 5 2635
mp 16044 16046 16047
mp 12739 16040 16048
intro 16049
mp 16015 16036 16050
mp 15956 16012 16051
imp 15942 1322
imp 1322 15942
imp 16054 89
imp 16053 16055
spec 1327 5 2635
mp 16054 2635 2635
intro 16058
intro 16059
mp 16056 16057 16060
intro 16061
dne 16062
mp 1322 16063 3364
mp 15942 16052 16064
mp 15864 15940 16065
mp 1397 16066 2635
intro 16067
mp 355 12703 2635
mp 12739 2635 12754
intro 16070
mp 12699 16069 16071
mp 1695 16068 16072
mp 359 2635 16073
intro 16074
imp 3403 359
spec 125 51 2635
spec 16076 1 16077
spec 1382 1 2635
subst 2963 5 51 2635 2635
mp 1381 16079 16080
subst 1163 1 51 16081 3416
mp 3403 16078 16082
mp 359 2635 16083
intro 16084
mp 15829 16075 16085
intro 16086
dne 16087
intro 16088
intro 16089
gen 16090
gen 16091
mp 1401 15828 16092
intro 16093
imp 1381 119
imp 3123 16095
all 16096
imp 1032 1350
all 16098
all 16099
imp 16100 1107
imp 16101 89
imp 16102 89
imp 261 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16100 1064
imp 16112 89
imp 16113 89
imp 261 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16122 119
imp 16111 16123
all 16124
all 16125
spec 1123 51 2635
spec 16126 51 16127
spec 16097 1 16128
spec 16096 51 16129
mp 1381 16130 2635
mp 3042 16131 3366
intro 16132
gen 16133
mp 1383 16094 16134
intro 16135
mp 1332 2635 12110
intro 3421
intro 16138
gen 16139
intro 16140
mp 1333 16137 16141
intro 16142
gen 16143
mp 1337 16136 16144
intro 16145
mp 1323 2635 12110
mp 1324 16147 16141
intro 16148
gen 16149
mp 1328 16146 16150
intro 16151
spec 1312 1 2635
spec 1311 51 16153
mp 1317 16154 2635
mp 97 16155 8654
intro 16156
gen 16157
mp 1319 16152 16158
intro 16159
imp 394 1959
imp 136 16161
spec 229 5 2635
spec 16162 1 16163
imp 207 136
imp 1449 16165
spec 1302 5 2635
spec 16166 1 16167
mp 1299 16168 2635
mp 207 16169 2635
mp 123 16164 16170
mp 1429 15733 2635
mp 219 16171 16172
mp 119 2635 16173
intro 16174
subst 119 0 5 8945 2635
intro 16176
= 48 17
imp 16178 89
all 16179
imp 16180 89
spec 1308 5 2635
subst 289 1 0 2635 2635
mp 16181 16182 16183
mp 1428 16177 16184
subst 1163 1 5 16185 3416
mp 119 2635 16186
intro 16187
mp 207 16175 16188
intro 16189
dne 16190
mp 119 2635 16191
intro 16192
subst 1959 0 1 10513 2635
intro 16194
mp 206 16195 15787
mp 119 2635 16196
intro 16197
mp 1429 16193 16198
intro 16199
dne 16200
intro 16201
intro 16202
gen 16203
gen 16204
mp 1313 16160 16205
intro 16206
subst 13410 48 5 2635 13413
subst 1959 48 0 13411 16208
mp 1428 2635 16209
intro 16210
gen 16211
mp 1306 2635 16212
intro 16213
dne 16214
intro 16215
gen 16216
mp 1309 16207 16217
intro 16218
= 9664 17
imp 16220 89
all 16221
imp 16222 89
= 128 163
imp 16224 89
all 16225
imp 16226 89
= 143 161
imp 16228 89
all 16229
imp 16230 89
= 162 5
imp 16232 89
all 16233
imp 16234 89
imp 16235 745
imp 16231 16236
spec 15399 70 15400
spec 16237 5 16238
= 143 1847
imp 16240 89
all 16241
imp 16242 89
imp 359 16243
spec 389 17 2635
spec 16244 1 16245
mp 359 16246 10452
mp 16227 16239 16247
imp 10922 16235
spec 125 70 2635
spec 16249 5 16250
mp 1296 16251 2635
mp 16223 16248 16252
intro 16253
= 163 368
subst 16255 1 0 2635 8622
subst 10922 4575 0 9719 16256
subst 1959 70 0 16257 10935
mp 1428 2635 16258
intro 16259
mp 207 16254 16260
mp 132 2635 16261
intro 16262
gen 16263
mp 1298 2635 16264
intro 16265
dne 16266
intro 16267
intro 16268
gen 16269
gen 16270
mp 1303 16219 16271
intro 16272
= 25 150
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 132 16278
+ 833 479
= 184 16280
imp 16281 89
all 16282
imp 16283 89
imp 16284 2899
all 16285
all 16286
* 13997 5
s 16288
= 672 16289
imp 16290 89
all 16291
imp 16292 89
* 1 16289
+ 16294 142
= 17 16295
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16293 16300
imp 16301 89
imp 16302 89
imp 16287 16303
imp 16304 89
imp 16305 89
imp 261 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 13631 5252
all 16315
all 16316
= 775 13638
imp 16318 89
all 16319
imp 16320 89
+ 13643 127
= 17 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16321 16327
imp 16328 89
imp 16329 89
imp 16317 16330
imp 16331 89
imp 16332 89
imp 261 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
= 8 148
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 745 16346
imp 16347 89
imp 16341 16348
+ 2324 281
= 184 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 7027
all 16355
all 16356
+ 833 142
s 16358
* 16359 5
s 16360
= 775 16361
imp 16362 89
all 16363
imp 16364 89
* 1 16361
+ 16366 127
= 17 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16365 16372
imp 16373 89
imp 16374 89
imp 16357 16375
imp 16376 89
imp 16377 89
imp 261 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
+ 479 17
= 8 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 14819 16392
imp 16393 89
imp 16386 16394
all 16395
= 2729 2773
imp 16397 89
all 16398
imp 16399 89
+ 2778 479
= 17 16401
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
imp 16400 16406
imp 16407 89
imp 16408 89
imp 6628 16409
imp 16410 89
imp 16411 89
imp 261 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
+ 3724 281
= 184 16421
imp 16422 89
all 16423
imp 16424 89
imp 16425 7948
all 16426
all 16427
+ 1179 142
s 16429
* 16430 5
s 16431
= 775 16432
imp 16433 89
all 16434
imp 16435 89
* 1 16432
+ 16437 127
= 17 16438
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 16436 16443
imp 16444 89
imp 16445 89
imp 16428 16446
imp 16447 89
imp 16448 89
imp 261 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 1232
all 16458
all 16459
imp 7009 16460
imp 1178 15512
all 16462
all 16463
imp 16464 1213
imp 16465 89
imp 16466 89
imp 261 16467
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 1232
all 16476
all 16477
imp 7041 16478
all 16479
spec 1238 479 2635
spec 16480 142 16481
spec 16461 17 16482
mp 16420 16483 2635
spec 16396 1 16484
spec 16349 5 16485
imp 622 5252
all 16487
all 16488
imp 16489 13192
imp 16490 89
imp 16491 89
imp 261 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
= 1 586
refl 143
law 16502
subst 16501 143 127 2635 16503
subst 16500 127 143 16504 2635
mp 16314 16486 16505
mp 132 2635 2635
intro 16507
intro 16508
mp 16279 16506 16509
intro 16510
dne 16511
mp 132 2635 16512
intro 16513
gen 16514
mp 146 2635 16515
intro 16516
dne 16517
intro 16518
intro 16519
intro 16520
gen 16521
gen 16522
gen 16523
gen 16524
gen 16525
mp 1295 16273 16526
intro 16527
imp 13702 1192
all 16529
all 16530
= 775 13709
imp 16532 89
all 16533
imp 16534 89
+ 13714 127
= 17 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16535 16541
imp 16542 89
imp 16543 89
imp 16531 16544
imp 16545 89
imp 16546 89
imp 261 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
+ 127 183
= 8 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 136 16561
imp 16562 89
imp 16555 16563
all 16564
imp 1234 16565
all 16566
imp 13743 1045
all 16568
all 16569
= 775 13750
imp 16571 89
all 16572
imp 16573 89
+ 13755 127
= 17 16575
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 16574 16580
imp 16581 89
imp 16582 89
imp 16570 16583
imp 16584 89
imp 16585 89
imp 261 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
= 8 3607
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 123 16599
imp 16600 89
imp 16594 16601
all 16602
ind 1234
imp 1959 136
spec 125 5 2635
spec 16605 1 16606
imp 1246 2742
imp 16608 89
imp 16609 89
imp 261 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 5151 1959
imp 16618 16619
imp 6628 2787
imp 16621 89
imp 16622 89
imp 261 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 7438 119
imp 16631 16632
all 16633
imp 6282 1107
imp 16635 89
imp 16636 89
imp 261 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 6293 119
imp 16645 16646
all 16647
all 16648
spec 1123 127 2635
spec 16649 17 16650
spec 16634 5 16651
spec 16620 1 16652
mp 1118 16653 2635
imp 622 1192
all 16655
all 16656
imp 16657 2952
imp 16658 89
imp 16659 89
imp 261 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
subst 16668 3607 17 13889 2635
mp 1075 16654 16669
mp 119 16607 16670
mp 123 2635 16671
= 1 2712
spec 125 1 2635
spec 124 2712 16674
subst 1696 5 1 16670 4630
subst 119 5 2712 13896 16676
mp 16673 16675 16677
mp 16598 16672 16678
intro 16679
intro 16680
gen 16681
mp 16603 16604 16682
imp 13952 2899
all 16684
all 16685
= 775 13959
imp 16687 89
all 16688
imp 16689 89
+ 13964 127
= 17 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16690 16696
imp 16697 89
imp 16698 89
imp 16686 16699
imp 16700 89
imp 16701 89
imp 261 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
spec 7457 150 7458
+ 142 413
= 25 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 2650 16719
imp 16720 89
= 8 2218
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 745 16726
imp 16727 89
imp 989 14342
all 16729
imp 16730 89
+ 479 671
= 8 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 14819 16737
imp 16738 89
imp 16730 209
imp 16731 119
imp 16741 89
imp 16740 16742
s 13948
= 184 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 2899
all 16749
all 16750
s 13957
* 16752 5
s 16753
= 672 16754
imp 16755 89
all 16756
imp 16757 89
* 1 16754
+ 16759 142
= 17 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 16758 16765
imp 16766 89
imp 16767 89
imp 16751 16768
imp 16769 89
imp 16770 89
imp 261 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 14349 5252
all 16780
all 16781
= 672 14354
imp 16783 89
all 16784
imp 16785 89
+ 14359 142
= 17 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16786 16792
imp 16793 89
imp 16794 89
imp 16782 16795
imp 16796 89
imp 16797 89
imp 261 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 14303 5252
all 16807
all 16808
imp 16809 14324
imp 16810 89
imp 16811 89
imp 261 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 871 14384
all 16821
imp 16822 1161
imp 16822 89
imp 16824 1163
imp 16825 89
imp 16823 16826
imp 16827 89
imp 16820 16828
imp 16806 16829
+ 2324 833
= 184 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 7027
all 16836
all 16837
* 16744 5
s 16839
= 672 16840
imp 16841 89
all 16842
imp 16843 89
* 1 16840
+ 16845 142
= 17 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16844 16851
imp 16852 89
imp 16853 89
imp 16838 16854
imp 16855 89
imp 16856 89
imp 261 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
s 16831
= 184 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 7027
all 16871
all 16872
s 16744
* 16874 5
s 16875
= 775 16876
imp 16877 89
all 16878
imp 16879 89
* 1 16876
+ 16881 127
= 17 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16880 16887
imp 16888 89
imp 16889 89
imp 16873 16890
imp 16891 89
imp 16892 89
imp 261 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
= 59 1174
imp 16902 89
all 16903
imp 16904 89
imp 16905 290
imp 1036 16906
all 16907
imp 16908 1161
imp 16908 89
imp 16910 1163
imp 16911 89
imp 16909 16912
imp 16913 89
imp 16901 16914
imp 16865 16915
all 16916
spec 7988 148 7989
spec 16917 1 16918
spec 16830 5 16919
mp 16710 16920 2635
= 1 1550
subst 16922 14195 14198 14296 14293
subst 14201 14198 14195 16923 14237
subst 16500 14196 14195 16924 2635
mp 16779 16921 16925
mp 16741 2635 2635
intro 16927
intro 16928
mp 16743 16926 16929
intro 16930
dne 16931
mp 16731 16932 2635
subst 1696 5 1 16933 4630
= 8 16714
imp 16935 89
all 16936
imp 16937 89
mp 745 2635 2635
= 14712 16714
imp 16940 89
all 16941
imp 16942 89
= 25 6599
imp 16944 89
all 16945
imp 16946 89
imp 14771 123
imp 16947 16948
spec 140 1 2635
spec 139 1225 16950
spec 16949 16556 16951
mp 16725 16952 2635
= 128 413
imp 16954 89
all 16955
imp 16956 89
= 14767 586
imp 16958 89
all 16959
imp 16960 89
imp 745 16961
imp 12669 16962
+ 281 5
= 12393 16964
imp 16965 89
all 16966
imp 16967 89
imp 123 16968
imp 14924 16969
all 16970
spec 12415 127 12416
spec 16971 17 16972
spec 16963 183 16973
spec 107 127 2635
mp 12659 16974 16975
spec 117 17 2635
mp 16957 16976 16977
mp 16943 16953 16978
mp 16938 16939 16979
intro 16980
subst 16739 1 5 16934 16981
mp 16721 2635 16982
intro 16983
mp 16740 2635 2635
intro 16985
intro 16986
mp 16743 16926 16987
intro 16988
dne 16989
mp 16730 16990 2635
subst 1696 5 208 16991 4630
= 7 16714
imp 16993 89
all 16994
imp 16995 89
= 143 6
imp 16997 89
all 16998
imp 16999 89
= 6408 17
imp 17001 89
all 17002
imp 17003 89
imp 123 6412
imp 17004 17005
all 17006
spec 140 127 2635
spec 17007 1 17008
spec 15398 208 17009
mp 745 17010 2635
mp 117 17011 6544
mp 17000 2635 17012
= 7 6
imp 17014 89
all 17015
imp 17016 89
imp 201 201
imp 12858 17018
spec 6538 208 6539
spec 17019 16556 17020
= 208 208
spec 5409 208 5410
refl 208
law 17024
mp 17022 17023 17025
mp 17017 17021 17026
= 2220 16714
imp 17028 89
all 17029
imp 17030 89
= 7 2219
imp 17032 89
all 17033
imp 17034 89
= 184 6600
imp 17036 89
all 17037
imp 17038 89
= 6601 5
imp 17040 89
all 17041
imp 17042 89
imp 17043 201
imp 17039 17044
s 1225
spec 6538 17046 6539
spec 17045 16556 17047
spec 189 1225 6542
mp 16725 17049 2635
mp 17035 17048 17050
= 17046 16556
= 2219 1
imp 17053 17043
spec 125 17046 2635
spec 17054 16556 17055
+ 51 14792
= 1 16714
= 16714 1
+ 127 3570
+ 142 12231
= 17061 1
+ 51 1225
+ 51 2218
= 17064 246
refl 17063
law 17066
subst 17065 1225 14792 14802 17067
spec 12250 17 12256
subst 17062 17063 17057 17068 17069
= 16714 143
refl 16556
law 17072
subst 17071 183 3570 14233 17073
subst 17059 17060 17057 17070 17074
subst 17058 16556 17057 17075 17073
+ 14792 51
+ 3911 51
= 17078 1
+ 17 12231
spec 14246 127 14252
+ 17 12239
+ 127 12241
= 17083 128
refl 17082
law 17085
subst 17084 12239 12231 12244 17086
+ 127 143
= 14725 17088
spec 14267 127 14268
spec 17089 51 17090
subst 17079 17082 17080 17087 17091
subst 17079 17080 17057 17081 17092
s 14792
= 1 17078
+ 14792 0
s 17096
+ 3911 0
s 17098
= 17099 208
add0 14792
law 17101
refl 17097
law 17103
subst 17100 17096 14792 17102 17104
addS 14792 0
law 17106
subst 17079 17097 17094 17105 17107
refl 17077
law 17109
subst 17095 17077 17094 17108 17110
= 2219 208
refl 17046
law 17113
subst 17112 1225 14792 14802 17114
subst 17053 17094 17077 17111 17115
subst 17053 17077 17057 17093 17116
subst 17053 17057 16556 17076 17117
mp 17052 17056 17118
mp 17031 17051 17119
mp 16996 17027 17120
mp 16996 17013 17121
intro 17122
subst 16739 208 5 16992 17123
mp 16721 2635 17124
intro 17125
mp 16731 16984 17126
intro 17127
dne 17128
intro 17129
mp 16725 2635 2635
intro 17131
intro 17132
mp 16727 2635 17133
intro 17134
dne 17135
mp 16725 17130 17136
intro 17137
intro 16939
intro 17139
mp 16727 2635 17140
intro 17141
dne 17142
mp 745 17138 17143
intro 17144
imp 16782 14368
imp 17146 89
imp 17147 89
imp 261 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
= 8 6599
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
imp 14819 17161
imp 17162 89
imp 17156 17163
spec 17164 1 2635
mp 16710 17165 2635
mp 16728 17145 17166
mp 16721 2635 17167
intro 17168
gen 17169
mp 16712 16713 17170
intro 17171
dne 17172
intro 17173
gen 17174
intro 17175
gen 17176
mp 16567 16683 17177
intro 17178
gen 17179
gen 17180
gen 17181
mp 1239 16528 17182
intro 17183
= 6419 1135
imp 17185 89
all 17186
imp 17187 89
+ 1140 671
= 17 17189
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 17188 17194
imp 17195 89
imp 17196 89
imp 1132 17197
imp 17198 89
imp 17199 89
imp 261 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 2419 2405
imp 17209 89
imp 17210 89
imp 261 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 2516 119
imp 17219 17220
imp 4778 119
imp 15430 17222
all 17223
spec 16649 183 16650
spec 17224 1 17225
spec 17221 6 17226
mp 1160 17227 2635
imp 285 8400
all 17229
= 941 2391
imp 17231 89
all 17232
imp 17233 89
+ 2396 413
= 17 17235
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 17234 17240
imp 17241 89
imp 17242 89
imp 2419 17243
imp 17244 89
imp 17245 89
imp 261 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17230 17254
imp 5151 17255
imp 903 2899
all 17257
all 17258
imp 17259 954
imp 17260 89
imp 17261 89
imp 261 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 991 17270
imp 13626 17271
all 17272
spec 969 127 2635
spec 17273 17 17274
spec 17256 5 17275
mp 1118 17276 2635
mp 1078 17277 2635
mp 17208 17228 17278
intro 17279
mp 1162 2635 17280
imp 1132 14043
imp 17282 89
imp 17283 89
imp 261 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
spec 17221 5 17226
mp 1160 17293 2635
imp 17230 89
imp 17295 2516
imp 5151 17296
imp 17259 923
imp 17298 89
imp 17299 89
imp 261 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 993 17308
imp 13626 17309
all 17310
spec 938 127 2635
spec 17311 17 17312
spec 17297 5 17313
mp 1118 17314 2635
mp 1080 17315 2635
mp 17292 17294 17316
intro 17317
mp 1164 17281 17318
intro 17319
intro 17320
intro 17321
gen 17322
gen 17323
gen 17324
gen 17325
mp 1173 17184 17326
intro 17327
imp 1160 119
imp 17292 17329
all 17330
all 17331
imp 1122 17332
all 17333
imp 4474 4599
imp 17335 89
imp 17336 89
imp 261 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 4485 119
imp 17345 17346
all 17347
all 17348
ind 1122
imp 4545 206
spec 1027 17 2635
spec 17351 1 17352
mp 4485 17353 2635
subst 1163 1 0 17354 3416
spec 17351 5 17352
mp 17345 17356 2635
subst 1959 0 1 17355 17357
intro 17358
intro 17359
gen 17360
gen 17361
mp 17349 17350 17362
imp 17230 6701
imp 17295 1959
imp 17365 89
imp 17364 17366
imp 17367 89
imp 17368 89
imp 5151 17369
imp 17370 89
imp 17371 89
all 17372
imp 15579 89
imp 17374 89
imp 7438 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 2516 17380
imp 871 1076
all 17382
imp 17383 209
imp 17383 89
imp 17385 119
imp 17386 89
imp 17384 17387
imp 17388 89
imp 17389 89
imp 6293 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17308 17395
all 17396
spec 1093 127 2635
spec 17397 17 17398
spec 17381 5 17399
mp 17292 17400 2635
imp 7870 89
imp 17402 89
imp 7438 17403
imp 17404 89
imp 17405 89
all 17406
imp 7011 209
imp 7012 119
imp 17409 89
imp 17408 17410
imp 17411 89
imp 17412 89
imp 7009 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 4778 17418
imp 14115 1064
imp 17420 89
imp 17421 89
imp 261 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 14142 209
imp 14144 119
imp 17432 89
imp 17431 17433
imp 17434 89
imp 17435 89
imp 17430 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 14403 17441
all 17442
spec 1093 142 2635
spec 17443 127 17444
spec 17419 5 17445
mp 17219 17446 2635
= 127 17
mp 7870 2635 7997
intro 17449
dne 17450
mp 6656 17451 2635
subst 1738 17 1 17452 4656
= 2729 3694
imp 17454 89
all 17455
imp 17456 89
+ 3699 479
= 17 17458
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
imp 17457 17463
imp 17464 89
imp 17465 89
imp 6985 17466
imp 17467 89
imp 17468 89
imp 261 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 7009 1959
imp 17477 17478
imp 8267 119
imp 7910 17480
all 17481
spec 17482 5 2635
spec 17479 1 17483
mp 16631 17484 2635
mp 7438 17485 2635
subst 1959 1 17 17453 17486
imp 6655 7579
imp 6656 1958
imp 17489 89
imp 17488 17490
mp 17489 2635 2635
intro 17492
intro 17493
mp 17491 2635 17494
intro 17495
dne 17496
mp 6656 17497 2635
subst 14839 5 17 17487 17498
mp 17448 2635 17499
intro 17500
mp 7870 2635 8100
intro 17502
dne 17503
mp 6655 17504 2635
subst 1738 17 208 17505 4656
subst 2728 5 1 17486 2821
subst 2695 208 17 17506 17507
mp 17488 2635 2635
intro 17509
intro 17510
mp 17491 2635 17511
intro 17512
dne 17513
mp 6655 17514 2635
subst 14839 6 17 17508 17515
mp 17448 2635 17516
intro 17517
mp 6656 17501 17518
intro 17519
dne 17520
intro 17521
mp 17402 2635 2635
intro 17523
intro 17524
mp 17404 2635 17525
intro 17526
dne 17527
mp 17402 17522 17528
intro 17529
mp 7438 2635 2635
intro 17531
intro 17532
mp 17404 2635 17533
intro 17534
dne 17535
mp 7438 17530 17536
intro 17537
mp 17405 17538 2635
mp 17448 2635 17539
intro 17540
gen 17541
mp 17407 17447 17542
intro 17543
dne 17544
intro 17545
mp 17368 2635 2635
intro 17547
intro 17548
mp 17370 2635 17549
intro 17550
dne 17551
mp 17368 17546 17552
intro 17553
mp 5151 2635 2635
intro 17555
intro 17556
mp 17370 2635 17557
intro 17558
dne 17559
mp 5151 17554 17560
intro 17561
mp 17371 17562 2635
mp 37 2635 17563
intro 17564
gen 17565
mp 17373 17401 17566
intro 17567
dne 17568
intro 17569
intro 17570
gen 17571
gen 17572
intro 17573
gen 17574
mp 17334 17363 17575
gen 17576
mp 1124 17328 17577
intro 17578
imp 17373 89
imp 6655 4644
imp 6656 9962
imp 17582 89
imp 17581 17583
imp 17584 89
imp 17585 89
imp 7438 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
* 673 17
s 17592
= 7 17593
imp 17594 89
all 17595
imp 17596 89
* 1 17593
+ 17598 5
= 127 17599
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 17597 17604
imp 17605 89
imp 17606 89
all 17607
= 479 273
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 271 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
all 17618
spec 450 5 2635
spec 17619 1 17620
spec 448 127 17621
imp 7011 8969
imp 7012 14839
imp 17624 89
imp 17623 17625
imp 17626 89
imp 17627 89
imp 7009 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
spec 17631 1 2635
= 142 254
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 252 17639
imp 17640 89
= 281 273
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 271 17646
imp 17647 89
= 281 304
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 302 17653
imp 17654 89
imp 1185 17655
= 281 318
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 317 17661
imp 17662 89
imp 1187 17663
imp 17664 89
imp 17656 17665
imp 17666 89
imp 17648 17667
imp 1243 17668
all 17669
all 17670
= 184 1248
imp 17672 89
all 17673
imp 17674 89
+ 1253 17
= 142 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17675 17681
imp 17682 89
imp 17683 89
imp 17671 17684
imp 17685 89
imp 17686 89
imp 17641 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
spec 7436 17 2635
s 3578
= 246 17694
imp 17695 89
all 17696
imp 17697 89
* 1 17694
+ 17699 0
= 127 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17698 17705
imp 17706 89
* 296 142
s 17708
= 295 17709
imp 17710 89
all 17711
imp 17712 89
* 1 17709
+ 17714 6
= 479 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
imp 17713 17720
imp 17721 89
imp 1038 17722
= 7 17709
imp 17724 89
all 17725
imp 17726 89
+ 17714 5
= 479 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17727 17733
imp 17734 89
imp 1040 17735
imp 17736 89
imp 17723 17737
imp 17738 89
imp 857 17739
imp 1032 17740
all 17741
all 17742
imp 17743 17607
imp 17744 89
imp 17745 89
imp 17707 17746
imp 17747 89
spec 17690 5 2635
mp 17707 2635 2635
= 775 2381
imp 17751 89
all 17752
imp 17753 89
= 7 499
imp 17755 89
all 17756
imp 17757 89
* 1 499
+ 17759 5
= 281 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17758 17765
imp 17766 89
* 940 479
s 17768
= 295 17769
imp 17770 89
all 17771
imp 17772 89
* 1 17769
+ 17774 6
= 281 17775
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 17773 17780
imp 17781 89
imp 7978 17782
= 7 17769
imp 17784 89
all 17785
imp 17786 89
+ 17774 5
= 281 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17787 17793
imp 17794 89
imp 7980 17795
imp 17796 89
imp 17783 17797
imp 17798 89
imp 17767 17799
imp 17754 17800
* 296 281
s 17802
= 295 17803
imp 17804 89
all 17805
imp 17806 89
* 1 17803
+ 17808 6
= 629 17809
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 17807 17814
imp 17815 89
imp 2892 17816
= 7 17803
imp 17818 89
all 17819
imp 17820 89
+ 17808 5
= 629 17822
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17821 17827
imp 17828 89
imp 2894 17829
imp 17830 89
imp 17817 17831
imp 17832 89
imp 638 17833
imp 4747 17834
all 17835
spec 17836 5 2635
spec 17801 1 17837
= 11680 5
imp 17839 89
all 17840
imp 17841 89
imp 17842 6535
imp 10013 17843
spec 12871 281 12872
spec 17844 899 17845
mp 1032 17846 2635
spec 117 281 2635
mp 15445 17847 17848
mp 1129 17838 17849
mp 857 17850 2635
intro 17851
intro 17852
gen 17853
gen 17854
mp 17743 2635 17855
mp 17606 17856 2635
intro 17857
mp 17745 17750 17858
intro 17859
mp 17748 17749 17860
intro 17861
mp 17692 17693 17862
intro 17863
mp 7438 2635 17864
* 1133 17
s 17866
= 295 17867
imp 17868 89
all 17869
imp 17870 89
* 1 17867
+ 17872 6
= 127 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17871 17878
imp 17879 89
= 672 17867
imp 17881 89
all 17882
imp 17883 89
+ 17872 142
= 127 17885
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
imp 17884 17890
imp 17891 89
* 2389 127
s 17893
= 2729 17894
imp 17895 89
all 17896
imp 17897 89
* 1 17894
+ 17899 479
= 142 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17898 17905
imp 17906 89
= 7 17894
imp 17908 89
all 17909
imp 17910 89
+ 17899 5
= 142 17912
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17911 17917
imp 17918 89
imp 17919 14839
imp 17907 17920
* 4751 142
s 17922
= 184 17923
imp 17924 89
all 17925
imp 17926 89
* 1 17923
+ 17928 17
= 479 17929
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
imp 17927 17934
imp 17935 89
= 7 17923
imp 17937 89
all 17938
imp 17939 89
+ 17928 5
= 479 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17940 17946
imp 17947 89
imp 17948 119
imp 17936 17949
all 17950
= 184 499
imp 17952 89
all 17953
imp 17954 89
+ 17759 17
= 281 17956
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
imp 17955 17961
imp 17962 89
imp 17767 119
imp 17963 17964
all 17965
all 17966
= 629 573
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 571 17972
imp 17973 89
= 629 727
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 726 17979
imp 17980 89
imp 17981 119
imp 17974 17982
all 17983
all 17984
all 17985
spec 740 17 2635
spec 17986 5 17987
spec 17967 671 17988
spec 17951 127 17989
spec 17921 208 17990
mp 17892 17991 2635
imp 6655 17880
= 7 17867
imp 17994 89
all 17995
imp 17996 89
+ 17872 5
= 127 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 17997 18003
imp 18004 89
imp 6656 18005
imp 18006 89
imp 17993 18007
= 2729 673
imp 18009 89
all 18010
imp 18011 89
= 3638 899
imp 18013 89
all 18014
imp 18015 89
* 899 127
s 18017
= 7 18018
imp 18019 89
all 18020
imp 18021 89
* 1 18018
+ 18023 5
= 142 18024
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
imp 18022 18029
imp 18030 89
= 295 17894
imp 18032 89
all 18033
imp 18034 89
+ 17899 6
= 142 18036
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 18035 18041
imp 18042 89
imp 7011 18043
imp 7012 17919
imp 18045 89
imp 18044 18046
imp 18047 89
imp 18031 18048
imp 18016 18049
imp 1129 17740
all 18051
spec 18052 142 2635
spec 18050 1 18053
spec 107 671 2635
mp 18012 18054 18055
mp 17606 18056 2635
mp 17993 2635 2635
intro 18058
intro 18059
mp 18008 18057 18060
intro 18061
dne 18062
mp 6655 18063 2635
mp 17880 17992 18064
intro 18065
mp 17581 2635 18066
spec 17921 1 17990
mp 17892 18068 2635
mp 18006 2635 2635
intro 18070
intro 18071
mp 18008 18057 18072
intro 18073
dne 18074
mp 6656 18075 2635
mp 18005 18069 18076
intro 18077
mp 17582 18067 18078
intro 18079
mp 17585 17865 18080
intro 18081
mp 17588 17634 18082
intro 18083
mp 17633 2635 18084
intro 18085
gen 18086
mp 17608 17622 18087
intro 18088
dne 18089
intro 18090
mp 922 2635 2635
intro 18092
intro 18093
mp 924 2635 18094
intro 18095
dne 18096
mp 922 18091 18097
intro 18098
mp 906 2635 2635
intro 18100
intro 18101
mp 924 2635 18102
intro 18103
dne 18104
mp 906 18099 18105
intro 18106
mp 925 2635 2635
intro 18108
intro 18109
mp 927 2635 18110
intro 18111
dne 18112
mp 925 18107 18113
intro 18114
mp 261 2635 2635
intro 18116
intro 18117
mp 927 2635 18118
intro 18119
dne 18120
mp 261 18115 18121
intro 18122
mp 928 18123 2635
mp 17591 2635 18124
intro 18125
gen 18126
mp 930 2635 18127
intro 18128
dne 18129
mp 17580 2635 18130
intro 18131
gen 18132
mp 933 2635 18133
intro 18134
dne 18135
intro 18136
gen 18137
gen 18138
gen 18139
mp 1094 17579 18140
intro 18141
= 672 17694
imp 18143 89
all 18144
imp 18145 89
+ 17699 142
= 127 18147
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 18146 18152
imp 18153 89
= 7 17694
imp 18155 89
all 18156
imp 18157 89
+ 17699 5
= 127 18159
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
imp 18158 18164
imp 18165 89
imp 18166 9962
imp 18154 18167
s 3580
= 184 18169
imp 18170 89
all 18171
imp 18172 89
* 1 18169
+ 18174 17
= 142 18175
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 18173 18180
imp 18181 89
= 7 18169
imp 18183 89
all 18184
imp 18185 89
+ 18174 5
= 142 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18186 18192
imp 18193 89
imp 18194 119
imp 18182 18195
all 18196
= 281 573
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 571 18202
imp 18203 89
= 281 727
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 726 18209
imp 18210 89
imp 18211 119
imp 18204 18212
all 18213
all 18214
all 18215
spec 740 5 2635
spec 18216 1 18217
spec 738 0 18218
spec 18197 17 18219
spec 18168 0 18220
mp 1013 18221 2635
mp 261 18222 2635
intro 18223
mp 1013 2635 2635
intro 18225
intro 18226
mp 1015 2635 18227
intro 18228
dne 18229
mp 1013 18224 18230
intro 18231
mp 1001 2635 2635
intro 18233
intro 18234
mp 1015 2635 18235
intro 18236
dne 18237
mp 1001 18232 18238
intro 18239
mp 1016 2635 2635
intro 18241
intro 18242
mp 1018 2635 18243
intro 18244
dne 18245
mp 1016 18240 18246
intro 18247
mp 1018 2635 18118
intro 18249
dne 18250
mp 261 18248 18251
intro 18252
mp 1019 18253 2635
mp 1737 2635 18254
intro 18255
gen 18256
mp 1021 2635 18257
intro 18258
dne 18259
mp 1428 2635 18260
intro 18261
gen 18262
mp 1024 2635 18263
intro 18264
dne 18265
intro 18266
gen 18267
gen 18268
mp 1028 18142 18269
intro 18270
= 128 142
imp 18272 89
all 18273
imp 18274 89
imp 18275 487
imp 147 206
imp 18277 89
imp 18276 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
spec 18281 1 2635
mp 976 2635 3364
dne 16508
intro 18286
mp 977 18285 18287
intro 18288
mp 980 18284 18289
intro 18290
mp 18283 2635 18291
intro 18292
gen 18293
mp 218 14965 18294
intro 18295
dne 18296
mp 983 2635 18297
intro 18298
= 2710 5
imp 219 18300
imp 123 10494
imp 18302 89
imp 18301 18303
imp 18304 89
spec 981 0 2635
= 2712 1
spec 228 5 15064
mp 219 18308 2635
mp 123 18309 2635
subst 18307 1 5 18310 2716
intro 18311
mp 18301 2635 18312
mp 18302 18313 10509
intro 18314
mp 18305 18306 18315
intro 18316
mp 983 2635 18317
intro 18318
mp 215 18299 18319
intro 18320
dne 18321
gen 18322
gen 18323
mp 985 18271 18324
intro 18325
imp 934 89
all 18327
imp 18328 89
imp 973 18329
all 18330
imp 1025 89
all 18332
imp 18333 89
ind 973
spec 18332 0 2635
spec 345 1 2635
mp 345 18336 18337
intro 18338
mp 18334 18335 18339
imp 1160 89
all 18341
imp 18342 89
spec 18341 1 2635
imp 1080 1160
imp 1075 18345
spec 13146 5 13147
spec 18346 1 18347
mp 895 18348 2635
mp 898 18349 2635
mp 934 18344 18350
intro 18351
mp 18343 2635 18352
intro 18353
spec 18341 208 2635
= 941 1135
imp 18356 89
all 18357
imp 18358 89
+ 1140 413
= 17 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18359 18365
imp 18366 89
imp 18367 89
imp 1132 18368
imp 18369 89
imp 18370 89
imp 261 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 1078 18379
imp 1075 18380
imp 13132 954
imp 18382 89
imp 18383 89
imp 261 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 293 18392
imp 13088 18393
all 18394
spec 969 17 2635
spec 18395 5 18396
spec 18381 1 18397
mp 895 18398 2635
mp 897 18399 2635
mp 965 18355 18400
intro 18401
mp 18343 2635 18402
intro 18403
mp 898 18354 18404
intro 18405
dne 18406
mp 18343 2635 18407
intro 18408
gen 18409
mp 972 2635 18410
intro 18411
dne 18412
intro 18413
gen 18414
mp 18331 18340 18415
gen 18416
mp 975 18326 18417
intro 18418
= 12152 2391
imp 18420 89
all 18421
imp 18422 89
+ 2396 673
= 17 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 18423 18429
imp 18430 89
imp 18431 89
imp 2419 18432
imp 18433 89
imp 18434 89
imp 261 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
= 7 496
imp 18444 89
all 18445
imp 18446 89
* 1 496
+ 18448 5
= 281 18449
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
imp 18447 18454
imp 18455 89
imp 18456 280
imp 2385 18457
all 18458
all 18459
imp 18460 89
imp 18431 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
all 18467
imp 638 280
imp 4747 18469
all 18470
all 18471
imp 18472 89
imp 4766 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
= 833 802
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 799 18486
imp 18487 89
imp 18488 280
imp 793 18489
all 18490
all 18491
imp 18492 89
imp 789 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
all 18501
all 18502
spec 825 5 2635
spec 18503 1 18504
spec 823 413 18505
spec 18481 183 18506
= 12163 4753
imp 18508 89
all 18509
imp 18510 89
+ 4758 899
= 17 18512
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
imp 18511 18517
imp 18518 89
imp 18519 89
imp 4750 18520
imp 18521 89
imp 18522 89
imp 261 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
+ 4751 1
= 18532 6667
imp 18533 89
all 18534
imp 18535 89
+ 6672 1125
= 17 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18536 18542
imp 18543 89
imp 18544 89
imp 6664 18545
imp 18546 89
imp 18547 89
imp 261 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 7011 18431
= 2729 2391
imp 18558 89
all 18559
imp 18560 89
+ 2396 479
= 17 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18561 18567
imp 18568 89
imp 7012 18569
imp 18570 89
imp 18557 18571
imp 18572 89
= 127 254
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
imp 252 18578
imp 18579 89
= 479 304
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 302 18585
imp 18586 89
imp 2892 18587
= 479 318
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
imp 317 18593
imp 18594 89
imp 2894 18595
imp 18596 89
imp 18588 18597
imp 18598 89
imp 17615 18599
imp 4747 18600
all 18601
all 18602
= 127 18512
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 18511 18608
imp 18609 89
imp 18610 89
imp 18603 18611
imp 18612 89
imp 18613 89
imp 18580 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
spec 18554 5 2635
spec 18617 1 2635
= 246 18169
imp 18622 89
all 18623
imp 18624 89
+ 18174 0
= 142 18626
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
imp 18625 18631
imp 18632 89
= 246 899
imp 18634 89
all 18635
imp 18636 89
= 246 1125
imp 18638 89
all 18639
imp 18640 89
* 51 142
s 18642
= 7 18643
imp 18644 89
all 18645
imp 18646 89
* 1 18643
+ 18648 5
= 479 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18647 18654
imp 18655 89
imp 18656 18166
imp 18641 18657
spec 18459 0 2635
spec 18658 0 18659
spec 350 479 2635
mp 18637 18660 18661
mp 18633 18662 2635
mp 261 2635 18663
= 5 629
imp 18665 89
* 296 479
s 18667
= 295 18668
imp 18669 89
all 18670
imp 18671 89
* 1 18668
+ 18673 6
= 281 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
= 6390 2381
imp 18682 89
all 18683
imp 18684 89
= 941 4743
imp 18686 89
all 18687
imp 18688 89
* 940 281
s 18690
= 7 18691
imp 18692 89
all 18693
imp 18694 89
* 1 18691
+ 18696 5
= 629 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18695 18702
imp 18703 89
* 940 142
s 18705
= 7 18706
imp 18707 89
all 18708
imp 18709 89
* 1 18706
+ 18711 5
= 479 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18710 18717
imp 18718 89
imp 18704 18719
imp 18689 18720
imp 809 18456
imp 6661 18722
all 18723
spec 18724 6 2635
spec 18721 208 18725
= 941 6
imp 18727 89
all 18728
imp 18729 89
imp 6535 18730
spec 190 6 2635
spec 18731 629 18732
mp 1243 18733 2635
mp 18685 18726 18734
imp 1185 18681
= 7 18668
imp 18737 89
all 18738
imp 18739 89
+ 18673 5
= 281 18741
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 18740 18746
imp 18747 89
imp 1187 18748
imp 18749 89
imp 18736 18750
* 413 281
s 18752
= 7 18753
imp 18754 89
all 18755
imp 18756 89
* 1 18753
+ 18758 5
= 629 18759
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 18757 18764
imp 18765 89
imp 2890 1076
all 18767
= 295 18691
imp 18769 89
all 18770
imp 18771 89
+ 18696 6
= 629 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 18772 18778
imp 18779 89
imp 18768 18780
imp 18768 89
imp 18782 18704
imp 18783 89
imp 18781 18784
imp 18785 89
imp 18766 18786
imp 10038 18787
* 296 629
s 18789
= 295 18790
imp 18791 89
all 18792
imp 18793 89
* 1 18790
+ 18795 6
= 800 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18794 18801
imp 18802 89
imp 5245 18803
= 7 18790
imp 18805 89
all 18806
imp 18807 89
+ 18795 5
= 800 18809
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 18808 18814
imp 18815 89
imp 5247 18816
imp 18817 89
imp 18804 18818
imp 18819 89
imp 809 18820
imp 3689 18821
all 18822
spec 18823 5 2635
spec 18788 1 18824
mp 1243 18825 2635
all 18724
imp 6824 843
all 18828
all 18829
= 775 4743
imp 18831 89
all 18832
imp 18833 89
imp 734 18766
imp 18834 18835
imp 18830 18836
s 3724
= 184 18838
imp 18839 89
all 18840
imp 18841 89
* 183 833
s 18843
= 7 18844
imp 18845 89
all 18846
imp 18847 89
* 1 18844
+ 18849 5
= 1179 18850
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
imp 18848 18855
imp 18856 89
imp 18857 809
imp 18842 18858
all 18859
all 18860
imp 18456 809
imp 6661 18862
imp 18861 18863
all 18864
* 183 1179
s 18866
= 7 18867
imp 18868 89
all 18869
imp 18870 89
* 1 18867
+ 18872 5
= 2324 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 18871 18878
imp 18879 89
imp 18880 842
imp 622 18881
all 18882
all 18883
imp 638 842
imp 850 18885
imp 18884 18886
all 18887
all 18888
* 183 2324
s 18890
= 7 18891
imp 18892 89
all 18893
imp 18894 89
* 1 18891
+ 18896 5
= 3724 18897
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 18895 18902
imp 18903 89
= 1179 631
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
imp 628 18909
imp 18910 89
imp 18904 18911
imp 622 18912
all 18913
all 18914
= 800 753
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 751 18920
imp 18921 89
imp 18922 18857
imp 850 18923
imp 18915 18924
all 18925
all 18926
all 18927
* 183 3724
s 18929
= 7 18930
imp 18931 89
all 18932
imp 18933 89
* 1 18930
+ 18935 5
= 3799 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
imp 18934 18941
imp 18942 89
imp 18943 638
imp 622 18944
all 18945
all 18946
imp 857 18880
imp 850 18948
imp 18947 18949
all 18950
all 18951
all 18952
all 18953
= 5317 835
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 832 18959
imp 18960 89
imp 18961 638
imp 622 18962
all 18963
all 18964
= 3724 631
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 628 18970
imp 18971 89
imp 857 18972
imp 850 18973
imp 18965 18974
all 18975
all 18976
all 18977
all 18978
all 18979
spec 866 479 2635
spec 18980 142 18981
spec 18954 127 18982
spec 18928 17 18983
spec 18889 1125 18984
spec 18865 5 18985
spec 18837 1 18986
mp 18827 18987 2635
mp 2385 18988 2635
mp 280 18989 2635
mp 18456 18826 18990
mp 18736 2635 2635
intro 18992
intro 18993
mp 18751 18991 18994
intro 18995
dne 18996
mp 1185 18997 2635
mp 18681 18735 18998
intro 18999
mp 1186 2635 19000
spec 18721 1 18725
mp 18685 19002 18734
mp 18749 2635 2635
intro 19004
intro 19005
mp 18751 18991 19006
intro 19007
dne 19008
mp 1187 19009 2635
mp 18748 19003 19010
intro 19011
mp 1188 19001 19012
intro 19013
intro 19014
= 25 800
imp 19016 89
all 19017
imp 19018 89
imp 1960 6535
imp 136 19020
spec 225 5 2635
spec 19021 629 19022
imp 12915 136
spec 382 5 2635
spec 19024 629 19025
mp 2385 19026 2635
mp 19019 19023 19027
mp 18666 19028 2635
mp 1243 19015 19029
mp 1191 2635 19030
intro 19031
imp 2890 1329
all 19033
* 294 142
s 19035
= 6390 19036
imp 19037 89
all 19038
imp 19039 89
* 1 19036
+ 19041 183
= 479 19042
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
imp 19040 19047
imp 19048 89
imp 19034 19049
imp 19034 89
= 184 19036
imp 19052 89
all 19053
imp 19054 89
+ 19041 17
= 479 19056
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 19055 19061
imp 19062 89
imp 19051 19063
imp 19064 89
imp 19050 19065
imp 19066 89
subst 1696 5 629 2635 4630
imp 1183 290
imp 2890 19069
all 19070
* 6828 142
s 19072
= 295 19073
imp 19074 89
all 19075
imp 19076 89
* 1 19073
+ 19078 6
= 479 19079
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 19077 19084
imp 19085 89
imp 19071 19086
imp 19071 89
= 7 19073
imp 19089 89
all 19090
imp 19091 89
+ 19078 5
= 479 19093
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 19092 19098
imp 19099 89
imp 19088 19100
imp 19101 89
imp 19087 19102
imp 19103 89
* 2381 127
s 19105
= 7 19106
imp 19107 89
all 19108
imp 19109 89
* 1 19106
+ 19111 5
= 142 19112
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
imp 19110 19117
imp 19118 89
= 10319 19106
imp 19120 89
all 19121
imp 19122 89
+ 19111 629
= 142 19124
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19123 19129
imp 19130 89
+ 2381 1
* 4743 142
s 19133
= 19132 19134
imp 19135 89
all 19136
imp 19137 89
* 1 19134
+ 19139 800
= 479 19140
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
imp 19138 19145
imp 19146 89
= 7 19134
imp 19148 89
all 19149
imp 19150 89
+ 19139 5
= 479 19152
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 19151 19157
imp 19158 89
imp 19159 10352
imp 19147 19160
* 6657 479
s 19162
= 184 19163
imp 19164 89
all 19165
imp 19166 89
* 1 19163
+ 19168 17
= 281 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19167 19174
imp 19175 89
= 7 19163
imp 19177 89
all 19178
imp 19179 89
+ 19168 5
= 281 19181
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 19180 19186
imp 19187 89
imp 19188 119
imp 19176 19189
all 19190
= 184 18753
imp 19192 89
all 19193
imp 19194 89
+ 18758 17
= 629 19196
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 19195 19201
imp 19202 89
imp 18766 119
imp 19203 19204
all 19205
all 19206
= 800 573
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
imp 571 19212
imp 19213 89
= 800 727
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 726 19219
imp 19220 89
imp 19221 119
imp 19214 19222
all 19223
all 19224
all 19225
spec 740 127 2635
spec 19226 17 19227
spec 19207 629 19228
spec 19191 281 19229
spec 19161 1 19230
* 2381 479
s 19232
= 10319 19233
imp 19234 89
all 19235
imp 19236 89
* 1 19233
+ 19238 629
= 281 19239
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 19237 19244
imp 19245 89
= 19132 2381
imp 19247 89
all 19248
imp 19249 89
+ 4743 1
= 19251 4743
imp 19252 89
all 19253
imp 19254 89
* 4743 281
s 19256
= 7 19257
imp 19258 89
all 19259
imp 19260 89
* 1 19257
+ 19262 5
= 629 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19261 19268
imp 19269 89
imp 19270 19159
imp 19255 19271
spec 18724 629 2635
spec 19272 281 19273
spec 107 1125 2635
mp 19250 19274 19275
mp 19246 19276 2635
mp 19131 19231 19277
= 184 536
imp 19279 89
all 19280
imp 19281 89
* 1 536
+ 19283 17
= 479 19284
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
imp 19282 19289
imp 19290 89
subst 19291 5 629 2635 2635
mp 19119 19278 19292
subst 19104 281 1 19293 2635
subst 19067 629 5 19068 19294
mp 1191 2635 19295
intro 19296
mp 18666 19032 19297
intro 19298
dne 19299
intro 19300
intro 19301
gen 19302
gen 19303
mp 2419 2635 19304
mp 18431 19305 2635
intro 19306
mp 18434 18664 19307
intro 19308
mp 18437 18621 19309
intro 19310
mp 18619 18620 19311
intro 19312
intro 19313
mp 18557 2635 3364
mp 7011 2635 2635
intro 19316
dne 19317
intro 19318
mp 18570 19315 19319
intro 19320
mp 18573 19314 19321
intro 19322
mp 18460 2635 2635
intro 19324
intro 19325
mp 18462 2635 19326
intro 19327
dne 19328
mp 18460 19323 19329
intro 19330
mp 18431 2635 2635
intro 19332
intro 19333
mp 18462 2635 19334
intro 19335
dne 19336
mp 18431 19331 19337
intro 19338
mp 18463 19339 2635
mp 18556 2635 19340
intro 19341
gen 19342
mp 18465 2635 19343
intro 19344
dne 19345
mp 18531 2635 19346
intro 19347
gen 19348
mp 18468 18507 19349
intro 19350
dne 19351
intro 19352
mp 789 2635 2635
intro 19354
intro 19355
mp 885 2635 19356
intro 19357
dne 19358
mp 789 19353 19359
intro 19360
mp 883 2635 2635
intro 19362
intro 19363
mp 885 2635 19364
intro 19365
dne 19366
mp 883 19361 19367
intro 19368
mp 886 2635 2635
intro 19370
intro 19371
mp 888 2635 19372
intro 19373
dne 19374
mp 886 19369 19375
intro 19376
mp 888 2635 18118
intro 19378
dne 19379
mp 261 19377 19380
intro 19381
mp 889 19382 2635
mp 18443 2635 19383
intro 19384
gen 19385
mp 891 2635 19386
intro 19387
dne 19388
mp 17208 2635 19389
intro 19390
gen 19391
mp 894 2635 19392
intro 19393
dne 19394
intro 19395
intro 19396
gen 19397
gen 19398
gen 19399
mp 970 18419 19400
intro 19401
imp 18569 89
imp 2419 19403
imp 19404 89
imp 19405 89
imp 261 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 18569 18461
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
spec 18481 17 18506
= 3638 4753
imp 19423 89
all 19424
imp 19425 89
+ 4758 281
= 17 19427
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 19426 19432
imp 19433 89
imp 19434 89
imp 4750 19435
imp 19436 89
imp 19437 89
imp 261 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
= 10319 6667
imp 19447 89
all 19448
imp 19449 89
+ 6672 629
= 17 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 19450 19456
imp 19457 89
imp 19458 89
imp 6664 19459
imp 19460 89
imp 19461 89
imp 261 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
= 127 19427
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19426 19475
imp 19476 89
imp 19477 89
imp 18603 19478
imp 19479 89
imp 19480 89
imp 18580 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
spec 19468 5 2635
spec 19484 1 2635
mp 18569 19305 2635
intro 19489
mp 19405 18664 19490
intro 19491
mp 19408 19488 19492
intro 19493
mp 19486 19487 19494
intro 19495
intro 19496
mp 18557 2635 19319
mp 18570 19498 3364
intro 19499
mp 18573 19497 19500
intro 19501
mp 19415 2635 19326
intro 19503
dne 19504
mp 18460 19502 19505
intro 19506
mp 18569 2635 2635
intro 19508
intro 19509
mp 19415 2635 19510
intro 19511
dne 19512
mp 18569 19507 19513
intro 19514
mp 19416 19515 2635
mp 19470 2635 19516
intro 19517
gen 19518
mp 19418 2635 19519
intro 19520
dne 19521
mp 19446 2635 19522
intro 19523
gen 19524
mp 19421 19422 19525
intro 19526
dne 19527
intro 19528
mp 789 19529 19359
intro 19530
mp 883 19531 19367
intro 19532
mp 886 19533 19375
intro 19534
mp 261 19535 19380
intro 19536
mp 889 19537 2635
mp 19414 2635 19538
intro 19539
gen 19540
mp 891 2635 19541
intro 19542
dne 19543
mp 17292 2635 19544
intro 19545
gen 19546
mp 894 2635 19547
intro 19548
dne 19549
intro 19550
intro 19551
gen 19552
gen 19553
gen 19554
mp 939 19402 19555
intro 19556
* 413 629
s 19558
= 7 19559
imp 19560 89
all 19561
imp 19562 89
* 1 19559
+ 19564 5
= 800 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19563 19570
imp 19571 89
imp 19572 89
all 19573
imp 842 89
all 19575
imp 19576 89
= 1179 273
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 271 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
all 19587
spec 450 281 2635
spec 19588 479 19589
spec 19577 5 19590
= 184 19559
imp 19592 89
all 19593
imp 19594 89
+ 19564 17
= 800 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
imp 19595 19601
imp 19602 89
* 671 800
s 19604
= 7 19605
imp 19606 89
all 19607
imp 19608 89
* 1 19605
+ 19610 5
= 833 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 19609 19616
imp 19617 89
* 671 281
s 19619
= 184 19620
imp 19621 89
all 19622
imp 19623 89
* 1 19620
+ 19625 17
= 629 19626
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 19624 19631
imp 19632 89
= 7 19620
imp 19634 89
all 19635
imp 19636 89
+ 19625 5
= 629 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 19637 19643
imp 19644 89
imp 19645 119
imp 19633 19646
s 13298
= 184 19648
imp 19649 89
all 19650
imp 19651 89
* 1 19648
+ 19653 17
= 800 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 19652 19659
imp 19660 89
= 7 19648
imp 19662 89
all 19663
imp 19664 89
+ 19653 5
= 800 19666
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 19665 19671
imp 19672 89
imp 19673 119
imp 19661 19674
all 19675
* 413 800
s 19677
= 184 19678
imp 19679 89
all 19680
imp 19681 89
* 1 19678
+ 19683 17
= 833 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19682 19689
imp 19690 89
= 7 19678
imp 19692 89
all 19693
imp 19694 89
+ 19683 5
= 833 19696
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
imp 19695 19701
imp 19702 89
imp 19703 119
imp 19691 19704
all 19705
all 19706
= 1179 573
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 571 19712
imp 19713 89
= 1179 727
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 726 19719
imp 19720 89
imp 19721 119
imp 19714 19722
all 19723
all 19724
all 19725
spec 740 479 2635
spec 19726 142 19727
spec 19707 17 19728
spec 19676 1 19729
spec 19647 5 19730
= 775 142
imp 19732 89
all 19733
imp 19734 89
= 672 479
imp 19736 89
all 19737
imp 19738 89
imp 19618 19645
imp 19739 19740
imp 793 18858
all 19742
spec 19743 17 2635
spec 19741 1 19744
mp 19735 19745 2635
mp 19572 19746 2635
mp 17767 19731 19747
mp 17963 19748 2635
subst 19618 1 5 19749 2635
mp 19603 2635 19750
intro 19751
gen 19752
mp 19574 19591 19753
intro 19754
dne 19755
intro 19756
intro 19757
intro 19758
gen 19759
gen 19760
gen 19761
gen 19762
gen 19763
gen 19764
gen 19765
mp 867 19557 19766
intro 19767
imp 478 398
imp 359 19769
all 19770
+ 16387 1
= 19772 5
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19771 19777
imp 19778 89
imp 19779 89
imp 359 19780
imp 19781 89
imp 19782 89
all 19783
+ 13579 1
= 19785 5
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
imp 401 19790
imp 19791 89
imp 19792 89
imp 359 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
spec 411 128 2635
spec 19798 5 19799
imp 842 280
imp 1032 19801
all 19802
all 19803
imp 19804 89
imp 1106 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 809 760
imp 793 19814
all 19815
all 19816
imp 19817 89
all 19818
= 8 479
imp 19820 89
all 19821
imp 19822 89
imp 19823 398
imp 359 19824
all 19825
imp 842 760
imp 1032 19827
all 19828
all 19829
imp 19830 89
all 19831
imp 19832 89
imp 6412 19833
imp 19826 19834
imp 359 19835
= 11625 5
imp 19837 89
all 19838
imp 19839 89
imp 18857 760
imp 622 19841
all 19842
all 19843
imp 19844 89
all 19845
imp 19846 89
imp 19840 19847
imp 401 19848
imp 359 19849
all 19850
= 2324 631
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 628 19856
imp 19857 89
imp 19858 760
imp 622 19859
all 19860
all 19861
imp 19862 89
all 19863
imp 19864 89
imp 17842 19865
imp 401 19866
imp 359 19867
all 19868
all 19869
spec 773 142 2635
spec 19870 127 19871
spec 19851 17 19872
spec 19836 1 19873
mp 359 19874 2635
mp 19771 19875 2635
= 2804 16387
imp 19877 89
all 19878
imp 19879 89
= 6408 13579
imp 19881 89
all 19882
imp 19883 89
imp 19789 6412
imp 19884 19885
= 11625 17
imp 19887 89
all 19888
imp 19889 89
imp 123 19840
imp 19890 19891
all 19892
spec 140 142 2635
spec 19893 11772 19894
spec 19886 1 19895
= 11772 11772
spec 19878 5 2635
refl 11772
law 19899
mp 19897 19898 19900
intro 19901
mp 19880 19896 19902
mp 19776 19903 2635
mp 14819 19876 19904
imp 18857 280
imp 1243 19906
all 19907
all 19908
imp 19909 89
imp 2741 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
* 673 127
s 19919
= 672 19920
imp 19921 89
all 19922
imp 19923 89
* 1 19920
+ 19925 142
= 5 19926
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
imp 19924 19931
imp 19932 89
= 142 18449
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
imp 18447 19938
imp 19939 89
= 127 18449
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 18447 19945
imp 19946 89
imp 19940 19947
imp 1032 19948
all 19949
all 19950
imp 19951 89
imp 19933 19952
imp 19953 89
imp 19954 89
all 19955
imp 19823 289
imp 359 19957
all 19958
imp 10224 608
imp 359 19960
all 19961
* 899 142
s 19963
= 184 19964
imp 19965 89
all 19966
imp 19967 89
* 1 19964
+ 19969 17
= 5 19970
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 19968 19975
imp 19976 89
= 479 631
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
imp 628 19982
imp 19983 89
imp 19984 645
imp 1243 19985
all 19986
all 19987
imp 19988 89
imp 19977 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 394 19994
imp 19962 19995
imp 604 19996
imp 394 483
imp 359 19998
all 19999
= 5 17956
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 17955 20005
imp 20006 89
= 281 802
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
imp 799 20012
imp 20013 89
= 127 802
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 799 20019
imp 20020 89
imp 20014 20021
imp 622 20022
all 20023
all 20024
imp 20025 89
imp 20007 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 478 20031
imp 20000 20032
imp 474 20033
all 20034
spec 661 1 2635
spec 660 5 20036
spec 20035 127 20037
spec 19997 17 20038
mp 355 20039 2635
mp 19959 20040 2635
= 19785 17
imp 20042 89
all 20043
imp 20044 89
= 128 13579
imp 20046 89
all 20047
imp 20048 89
= 143 13582
imp 20050 89
all 20051
imp 20052 89
+ 13582 1
= 20054 5
imp 20055 89
all 20056
imp 20057 89
imp 20058 745
imp 20053 20059
spec 15399 16387 15400
spec 20060 5 20061
+ 17 479
= 20063 16387
spec 20047 479 2635
spec 3575 479 3576
mp 20064 20065 20066
intro 20067
mp 20049 20062 20068
mp 20045 20069 2635
mp 132 20041 20070
imp 18880 280
imp 2768 20072
all 20073
all 20074
imp 20075 89
imp 3650 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
spec 20082 1 2635
imp 842 19947
imp 1032 20086
all 20087
all 20088
imp 20089 89
imp 19933 20090
imp 20091 89
spec 19913 17 2635
mp 19933 2635 2635
= 479 18759
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 18757 20099
imp 20100 89
= 142 18759
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 18757 20106
imp 20107 89
imp 20101 20108
imp 10013 20109
= 479 802
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
imp 799 20115
imp 20116 89
imp 20014 20117
imp 2768 20118
all 20119
spec 20120 5 2635
spec 20110 1 20121
mp 1032 20122 2635
* 413 833
s 20124
= 7 20125
imp 20126 89
all 20127
imp 20128 89
* 1 20125
+ 20130 5
= 1179 20131
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
imp 20129 20136
imp 20137 89
imp 20138 20101
imp 10013 20139
imp 18880 20014
imp 2768 20141
all 20142
spec 20143 5 2635
spec 20140 1 20144
mp 1032 20145 2635
mp 842 20146 2635
mp 19940 20123 20147
intro 20148
intro 20149
gen 20150
gen 20151
mp 20089 20094 20152
intro 20153
mp 20092 20093 20154
intro 20155
mp 19915 20085 20156
intro 20157
intro 20158
mp 19951 2635 2635
intro 20160
intro 20161
mp 19953 2635 20162
intro 20163
dne 20164
mp 19951 20159 20165
intro 20166
intro 20094
intro 20168
mp 19953 2635 20169
intro 20170
dne 20171
mp 19933 20167 20172
intro 20173
mp 19954 20174 2635
mp 20084 2635 20175
intro 20176
gen 20177
mp 19956 20071 20178
intro 20179
dne 20180
mp 19918 2635 20181
intro 20182
gen 20183
mp 19819 19905 20184
intro 20185
dne 20186
intro 20187
mp 19776 2635 2635
intro 20189
intro 20190
mp 19778 2635 20191
intro 20192
dne 20193
mp 19776 20188 20194
intro 20195
mp 19771 2635 2635
intro 20197
intro 20198
mp 19778 2635 20199
intro 20200
dne 20201
mp 19771 20196 20202
intro 20203
mp 19779 2635 2635
intro 20205
intro 20206
mp 19781 2635 20207
intro 20208
dne 20209
mp 19779 20204 20210
intro 20211
mp 359 2635 2635
intro 20213
intro 20214
mp 19781 2635 20215
intro 20216
dne 20217
mp 359 20212 20218
intro 20219
mp 19782 20220 2635
mp 19813 2635 20221
intro 20222
gen 20223
mp 19784 19800 20224
intro 20225
dne 20226
gen 20227
gen 20228
gen 20229
gen 20230
mp 826 19768 20231
intro 20232
imp 809 19947
imp 2002 20234
all 20235
all 20236
imp 20237 89
all 20238
imp 20239 89
imp 394 20240
all 20241
spec 20241 5 2635
mp 9197 20243 9219
intro 20244
= 184 671
imp 20246 89
all 20247
imp 20248 89
imp 20249 20234
all 20250
all 20251
imp 20252 89
all 20253
imp 20254 89
imp 534 20255
imp 20241 20256
all 20257
imp 265 761
all 20259
all 20260
imp 20261 89
all 20262
imp 20263 89
imp 12709 20264
ind 20241
= 0 273
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 271 20271
imp 20272 89
imp 18456 20273
imp 265 20274
all 20275
all 20276
spec 20262 0 2635
= 184 17
imp 20279 89
all 20280
imp 20281 89
spec 196 5 2635
= 775 0
imp 20284 89
all 20285
imp 20286 89
imp 112 6535
imp 20287 20288
spec 12871 0 12872
spec 20289 5 20290
mp 265 20291 2635
mp 12709 20292 12711
mp 20282 20283 20293
intro 20294
dne 20295
intro 20296
intro 20297
gen 20298
gen 20299
mp 20277 20278 20300
intro 20301
intro 20302
mp 20265 20266 20303
mp 394 2635 2635
= 184 673
imp 20306 89
all 20307
imp 20308 89
imp 842 645
imp 20309 20310
all 20311
all 20312
imp 20313 89
all 20314
imp 20315 89
imp 18766 89
all 20317
imp 809 89
all 20319
imp 20320 89
= 833 273
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 271 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
all 20331
spec 450 479 2635
spec 20332 142 20333
spec 20321 5 20334
imp 18857 20021
imp 903 20336
all 20337
all 20338
imp 20339 89
all 20340
imp 20341 89
= 184 13420
imp 20343 89
all 20344
imp 20345 89
* 1 13420
+ 20347 17
= 5 20348
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 20346 20353
imp 20354 89
imp 20117 20021
imp 793 20356
all 20357
all 20358
imp 20359 89
imp 20355 20360
imp 20361 89
imp 20362 89
all 20363
imp 19823 285
imp 359 20365
all 20366
* 673 281
s 20368
= 184 20369
imp 20370 89
all 20371
imp 20372 89
* 1 20369
+ 20374 17
= 5 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20373 20380
imp 20381 89
= 281 835
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 832 20387
imp 20388 89
= 127 835
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
imp 832 20394
imp 20395 89
imp 20389 20396
imp 1032 20397
all 20398
all 20399
imp 20400 89
imp 20382 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 19823 20406
imp 20367 20407
imp 2802 20408
imp 394 989
imp 359 20410
all 20411
= 5 19596
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 19595 20417
imp 20418 89
= 629 18850
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 18848 20424
imp 20425 89
= 127 18850
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 18848 20431
imp 20432 89
imp 20426 20433
imp 622 20434
all 20435
all 20436
imp 20437 89
imp 20419 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 10224 20443
imp 20412 20444
imp 9399 20445
all 20446
= 800 631
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 628 20452
imp 20453 89
imp 20454 645
imp 622 20455
all 20456
all 20457
imp 20458 89
imp 618 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 394 20464
imp 611 20465
imp 604 20466
all 20467
all 20468
spec 661 5 2635
spec 20469 127 20470
spec 20447 17 20471
spec 20409 1 20472
mp 474 20473 2635
= 8 629
imp 20475 89
all 20476
imp 20477 89
imp 20478 285
imp 359 20479
spec 20480 1 2635
mp 359 20481 2635
= 143 281
imp 20483 89
all 20484
imp 20485 89
imp 14819 123
imp 9299 20487
spec 139 127 16950
spec 20488 479 20489
mp 478 20490 2635
mp 20486 20491 2635
mp 10224 20482 20492
intro 20493
intro 20494
gen 20495
mp 486 20474 20496
= 11625 142
imp 20498 89
all 20499
imp 20500 89
imp 17842 123
imp 19019 20502
spec 139 281 16950
spec 20503 127 20504
* 671 629
s 20506
= 7 20507
imp 20508 89
all 20509
imp 20510 89
* 1 20507
+ 20512 5
= 800 20513
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
imp 20511 20518
imp 20519 89
= 8 800
imp 20521 89
all 20522
imp 20523 89
imp 20520 20524
= 8 833
imp 20526 89
all 20527
imp 20528 89
imp 842 20529
all 20530
= 8 1179
imp 20532 89
all 20533
imp 20534 89
imp 19584 20535
all 20536
all 20537
spec 666 281 2635
spec 20538 479 20539
spec 20531 17 20540
spec 20525 1 20541
mp 18766 20542 2635
mp 20478 20505 20543
mp 20501 20544 2635
mp 478 20497 20545
imp 18880 20396
imp 1129 20547
all 20548
all 20549
imp 20550 89
all 20551
imp 20552 89
spec 20551 1 2635
= 5 479
imp 20555 89
= 775 629
imp 20557 89
all 20558
imp 20559 89
= 281 19696
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 19695 20565
imp 20566 89
= 142 19696
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
imp 19695 20572
imp 20573 89
imp 20567 20574
imp 20560 20575
= 479 18850
imp 20577 89
all 20578
imp 20579 89
imp 20580 89
imp 18848 20581
imp 20582 89
imp 20426 20583
imp 1243 20584
all 20585
spec 20586 5 2635
spec 20576 1 20587
mp 793 20588 2635
* 413 1179
s 20590
= 7 20591
imp 20592 89
all 20593
imp 20594 89
* 1 20591
+ 20596 5
= 2324 20597
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
imp 20595 20602
imp 20603 89
imp 20604 20567
imp 20560 20605
imp 18904 20426
imp 1243 20607
all 20608
spec 20609 5 2635
spec 20606 1 20610
mp 793 20611 2635
mp 18857 20612 2635
mp 20117 20589 20613
intro 20614
spec 19021 479 19022
spec 19024 479 19025
mp 903 20617 2635
mp 9304 20616 20618
mp 20556 20619 2635
mp 793 20615 20620
mp 20021 2635 20621
intro 20622
* 6 800
s 20624
= 184 20625
imp 20626 89
all 20627
imp 20628 89
* 1 20625
+ 20630 17
= 142 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20629 20636
imp 20637 89
subst 1696 5 479 2635 4630
* 899 833
s 20640
= 7 20641
imp 20642 89
all 20643
imp 20644 89
* 1 20641
+ 20646 5
= 1179 20647
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 20645 20652
imp 20653 89
* 1125 800
s 20655
= 7 20656
imp 20657 89
all 20658
imp 20659 89
* 1 20656
+ 20661 5
= 142 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20660 20667
imp 20668 89
= 672 20641
imp 20670 89
all 20671
imp 20672 89
+ 20646 142
= 1179 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20673 20679
imp 20680 89
* 1125 1179
s 20682
= 2729 20683
imp 20684 89
all 20685
imp 20686 89
* 1 20683
+ 20688 479
= 2324 20689
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20687 20694
imp 20695 89
= 7 20683
imp 20697 89
all 20698
imp 20699 89
+ 20688 5
= 2324 20701
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
imp 20700 20706
imp 20707 89
imp 20708 14839
imp 20696 20709
* 2381 2324
s 20711
= 184 20712
imp 20713 89
all 20714
imp 20715 89
* 1 20712
+ 20717 17
= 3724 20718
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20716 20723
imp 20724 89
= 7 20712
imp 20726 89
all 20727
imp 20728 89
+ 20717 5
= 3724 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20737 119
imp 20725 20738
all 20739
* 413 3724
s 20741
= 184 20742
imp 20743 89
all 20744
imp 20745 89
* 1 20742
+ 20747 17
= 3799 20748
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 20746 20753
imp 20754 89
= 7 20742
imp 20756 89
all 20757
imp 20758 89
+ 20747 5
= 3799 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20759 20765
imp 20766 89
imp 20767 119
imp 20755 20768
all 20769
all 20770
= 5317 573
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
imp 571 20776
imp 20777 89
= 5317 727
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 726 20783
imp 20784 89
imp 20785 119
imp 20778 20786
all 20787
all 20788
all 20789
spec 740 833 2635
spec 20790 800 20791
spec 20771 479 20792
spec 20740 127 20793
spec 20710 1 20794
mp 20681 20795 2635
mp 20654 20796 2635
subst 20669 127 1 20797 2635
intro 20798
* 6 1179
s 20800
= 184 20801
imp 20802 89
all 20803
imp 20804 89
* 1 20801
+ 20806 17
= 2324 20807
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
imp 20805 20812
imp 20813 89
refl 479
law 20815
subst 3184 479 5 20639 20816
subst 20814 5 479 20817 2635
mp 20654 20799 20818
subst 20638 479 5 20639 20819
mp 20021 2635 20820
intro 20821
mp 20556 20623 20822
intro 20823
dne 20824
intro 20825
intro 20826
gen 20827
gen 20828
mp 20339 20554 20829
intro 20830
intro 20831
mp 20359 2635 2635
intro 20833
intro 20834
mp 20361 2635 20835
intro 20836
dne 20837
mp 20359 20832 20838
intro 20839
mp 20355 2635 2635
intro 20841
intro 20842
mp 20361 2635 20843
intro 20844
dne 20845
mp 20355 20840 20846
intro 20847
mp 20362 20848 2635
mp 20553 2635 20849
intro 20850
gen 20851
mp 20364 20546 20852
intro 20853
dne 20854
mp 20342 2635 20855
intro 20856
gen 20857
mp 20318 20335 20858
intro 20859
dne 20860
mp 20316 2635 20861
intro 20862
gen 20863
mp 20239 20305 20864
intro 20865
dne 20866
intro 20867
= 25 183
imp 20869 89
all 20870
imp 20871 89
imp 201 123
imp 20872 20873
spec 139 208 16950
spec 20874 17 20875
mp 117 20876 6544
mp 534 20877 2635
mp 394 20868 20878
intro 20879
intro 20880
gen 20881
mp 20258 20304 20882
mp 20242 20245 20883
intro 20884
intro 20885
intro 20886
gen 20887
gen 20888
gen 20889
gen 20890
mp 774 20233 20891
intro 20892
+ 581 5
= 20894 479
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
imp 726 20899
imp 20900 89
+ 581 17
= 20902 479
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
imp 571 20907
imp 20908 89
= 775 13420
imp 20910 89
all 20911
imp 20912 89
* 13420 1
+ 20914 127
= 20915 281
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20913 20920
imp 20921 89
= 7 13420
imp 20923 89
all 20924
imp 20925 89
+ 20914 5
= 20927 281
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
imp 20926 20932
imp 20933 89
imp 20934 1959
imp 20922 20935
* 20369 1
+ 20937 17
= 20938 629
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
imp 20373 20943
imp 20944 89
= 7 20369
imp 20946 89
all 20947
imp 20948 89
+ 20937 5
= 20950 629
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 20949 20955
imp 20956 89
imp 20957 119
imp 20945 20958
all 20959
= 697 800
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
imp 696 20965
imp 20966 89
= 419 800
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 417 20972
imp 20973 89
imp 20974 119
imp 20967 20975
all 20976
all 20977
spec 716 142 2635
spec 20978 266 20979
spec 20960 5 20980
spec 20936 1 20981
+ 20347 5
= 281 20983
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
imp 20926 20988
imp 20989 89
imp 20990 20934
* 624 1
+ 20992 5
= 20993 629
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 628 20998
imp 20999 89
imp 638 21000
all 21001
= 800 273
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 271 21007
imp 21008 89
= 433 800
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 271 21014
imp 21015 89
imp 21009 21016
all 21017
all 21018
spec 721 142 2635
spec 21019 127 21020
spec 21002 17 21021
spec 20991 5 21022
mp 580 21023 2635
mp 20909 20982 21024
spec 20991 1 21022
mp 734 21026 2635
mp 20901 21025 21027
intro 21028
intro 21029
gen 21030
gen 21031
gen 21032
gen 21033
gen 21034
mp 741 20893 21035
intro 21036
mp 271 2635 2635
intro 21038
intro 21039
mp 279 2635 21040
intro 21041
dne 21042
mp 271 2635 21043
mp 277 2635 2635
intro 21045
intro 21046
mp 279 2635 21047
intro 21048
dne 21049
spec 20904 1 2635
* 539 5
+ 21052 17
= 21053 1
subst 3088 142 273 2635 3565
= 21053 42
= 581 572
spec 66 267 2635
spec 21057 1 21058
refl 433
law 21060
subst 21056 432 272 21059 21061
subst 21054 273 142 21055 21062
mp 434 21051 21063
intro 21064
mp 20906 2635 21065
intro 21066
gen 21067
mp 276 21050 21068
intro 21069
dne 21070
mp 437 21044 21071
intro 21072
intro 21073
gen 21074
gen 21075
gen 21076
gen 21077
mp 722 21037 21078
intro 21079
imp 683 89
all 21081
+ 678 17
= 679 21083
= 10341 3574
= 142 127
imp 21085 21086
spec 10347 17 10348
spec 21087 678 21088
+ 17592 142
= 21090 1
= 281 1
* 673 1
+ 21093 127
+ 17592 127
= 21094 21095
= 775 673
imp 21097 89
all 21098
imp 21099 89
= 672 899
imp 21101 89
all 21102
imp 21103 89
+ 1049 127
= 21105 281
+ 21093 142
= 21107 281
imp 21108 219
imp 21106 21109
imp 21104 21110
= 2729 1125
imp 21112 89
all 21113
imp 21114 89
+ 1247 142
= 21116 629
* 899 1
+ 21118 479
= 21119 629
imp 21120 219
imp 21117 21121
imp 21115 21122
all 21123
= 3638 2381
imp 21125 89
all 21126
imp 21127 89
+ 2772 479
= 21129 800
* 1125 1
+ 21131 17
= 21132 800
imp 21133 219
imp 21130 21134
imp 21128 21135
all 21136
all 21137
= 672 4743
imp 21139 89
all 21140
imp 21141 89
+ 3693 127
= 21143 833
* 2381 1
+ 21145 17
= 21146 833
imp 21147 219
imp 21144 21148
imp 21142 21149
all 21150
all 21151
all 21152
all 10275
spec 691 479 2635
spec 21154 142 21155
spec 21153 17 21156
spec 21138 127 21157
spec 21124 1 21158
spec 21111 5 21159
mp 21100 21160 2635
mp 683 21161 2635
mp 680 21162 2635
mp 123 16164 21163
= 2729 899
imp 21165 89
all 21166
imp 21167 89
= 21090 281
= 21094 281
imp 21170 394
imp 21169 21171
imp 21168 21172
= 3638 1125
imp 21174 89
all 21175
imp 21176 89
+ 1247 479
= 21178 629
+ 21118 142
= 21180 629
imp 21181 219
imp 21179 21182
imp 21177 21183
all 21184
= 10319 2381
imp 21186 89
all 21187
imp 21188 89
+ 2772 281
= 21190 800
imp 21191 21134
imp 21189 21192
all 21193
all 21194
spec 21153 127 21156
spec 21195 17 21196
spec 21185 5 21197
spec 21173 1 21198
mp 677 21199 2635
mp 680 21200 2635
mp 683 21201 2635
mp 219 21164 21202
subst 1696 5 1 21203 4630
subst 1163 1 5 21204 3416
refl 21083
law 21206
subst 21096 5 1 21205 21207
= 1 21105
refl 682
law 21210
subst 21209 682 479 2635 21211
subst 21092 682 21083 21208 21212
subst 21091 479 21083 21213 2635
mp 21084 21089 21214
mp 17448 2635 21215
intro 21216
gen 21217
mp 21082 2635 21218
intro 21219
dne 21220
mp 37 2635 21221
intro 21222
gen 21223
mp 700 2635 21224
intro 21225
dne 21226
intro 21227
mp 708 2635 2635
intro 21229
intro 21230
mp 710 2635 21231
intro 21232
dne 21233
mp 708 21228 21234
intro 21235
mp 417 2635 2635
intro 21237
intro 21238
mp 710 2635 21239
intro 21240
dne 21241
mp 417 21236 21242
intro 21243
mp 711 21244 2635
intro 21245
mp 701 2635 2635
intro 21247
intro 21248
mp 703 2635 21249
intro 21250
dne 21251
mp 701 21246 21252
intro 21253
intro 12058
intro 21255
mp 703 2635 21256
intro 21257
dne 21258
mp 696 21254 21259
intro 21260
mp 704 21261 2635
intro 21262
intro 21263
gen 21264
gen 21265
gen 21266
gen 21267
mp 717 21080 21268
intro 21269
s 21090
+ 21271 1
= 21272 21090
imp 21273 89
all 21274
imp 21275 89
spec 196 679 2635
+ 21105 1
= 21278 21090
imp 21279 89
all 21280
imp 21281 89
= 21272 21105
imp 21283 89
all 21284
imp 21285 89
+ 18017 479
s 21287
+ 21288 1
* 899 17
+ 21290 142
= 21289 21291
imp 21292 89
all 21293
imp 21294 89
+ 21291 1
= 21296 5
imp 21297 89
all 21298
imp 21299 89
= 21289 5
imp 21301 89
all 21302
imp 21303 89
imp 21300 21304
imp 21295 21305
* 1125 142
+ 21307 281
s 21308
+ 21309 1
= 21310 17
imp 21311 89
all 21312
imp 21313 89
= 21310 5
imp 21315 89
all 21316
imp 21317 89
imp 123 21318
imp 21314 21319
all 21320
s 679
spec 140 21322 2635
spec 21321 682 21323
spec 21306 679 21324
+ 17592 673
+ 21326 1
= 21327 21105
imp 21328 89
all 21329
imp 21330 89
= 21272 21326
imp 21332 89
all 21333
imp 21334 89
+ 18017 899
= 21289 21336
imp 21337 89
all 21338
imp 21339 89
+ 21336 1
= 21341 5
imp 21342 89
all 21343
imp 21344 89
imp 21345 21304
imp 21340 21346
+ 678 671
spec 21321 21348 21323
spec 21347 682 21349
+ 17592 671
+ 21351 1
= 21352 21326
imp 21353 89
all 21354
imp 21355 89
= 21272 21351
imp 21357 89
all 21358
imp 21359 89
+ 18017 673
= 21289 21361
imp 21362 89
all 21363
imp 21364 89
+ 21361 1
= 21366 5
imp 21367 89
all 21368
imp 21369 89
imp 21370 21304
imp 21365 21371
+ 678 413
spec 21321 21373 21323
spec 21372 21348 21374
= 21322 21373
= 21271 1
imp 21377 21304
spec 125 21322 2635
spec 21378 21373 21379
= 1 21351
addS 678 127
law 21382
refl 21373
law 21384
subst 21381 21373 21322 21383 21385
mp 21376 21380 21386
mp 21360 21375 21387
+ 17592 1
= 21389 17592
imp 21390 89
all 21391
imp 21392 89
+ 18017 1
= 21394 18017
imp 21395 89
all 21396
imp 21397 89
+ 18017 5
= 21366 21399
imp 21400 89
all 21401
imp 21402 89
imp 10409 21403
imp 21398 21404
+ 21307 1
= 21406 21307
imp 21407 89
all 21408
imp 21409 89
+ 21307 17
+ 21411 1
+ 21307 5
= 21412 21413
imp 21414 89
all 21415
imp 21416 89
imp 123 21417
imp 21410 21418
all 21419
+ 19232 1
= 21421 127
imp 21422 89
all 21423
imp 21424 89
+ 19232 17
+ 21426 1
= 21427 150
imp 21428 89
all 21429
imp 21430 89
imp 123 21431
imp 21425 21432
all 21433
all 21434
spec 159 678 2635
spec 21435 678 21436
spec 21420 413 21437
spec 21405 671 21438
spec 107 678 2635
mp 21393 21439 21440
mp 677 21441 2635
mp 21356 21388 21442
mp 21335 21350 21443
+ 1049 1
= 21445 21105
imp 21446 89
all 21447
imp 21448 89
= 21327 1049
imp 21450 89
all 21451
imp 21452 89
= 21341 21290
imp 21454 89
all 21455
imp 21456 89
+ 21290 1
= 21458 5
imp 21459 89
all 21460
imp 21461 89
imp 21462 21345
imp 21457 21463
+ 21307 1125
+ 21465 1
= 21466 17
imp 21467 89
all 21468
imp 21469 89
= 21466 5
imp 21471 89
all 21472
imp 21473 89
imp 123 21474
imp 21470 21475
all 21476
spec 140 21348 2635
spec 21477 681 21478
spec 21464 682 21479
* 673 183
+ 21481 1
= 21482 1049
imp 21483 89
all 21484
imp 21485 89
= 21327 21481
imp 21487 89
all 21488
imp 21489 89
* 899 413
= 21341 21491
imp 21492 89
all 21493
imp 21494 89
+ 21491 1
= 21496 5
imp 21497 89
all 21498
imp 21499 89
imp 21500 21345
imp 21495 21501
* 671 6
spec 21477 21503 21478
spec 21502 681 21504
= 21348 21503
= 21326 1
imp 21507 21345
spec 125 21348 2635
spec 21508 21503 21509
= 1 21481
mulS 671 5
law 21512
refl 21503
law 21514
subst 21511 21503 21348 21513 21515
mp 21506 21510 21516
mp 21490 21505 21517
= 21496 1247
imp 21519 89
all 21520
imp 21521 89
imp 6535 21522
imp 18016 21523
= 10319 1125
imp 21525 89
all 21526
imp 21527 89
* 1125 17
+ 21529 1
= 21530 2772
imp 21531 89
all 21532
imp 21533 89
imp 123 21534
imp 21528 21535
all 21536
= 19132 127
imp 21538 89
all 21539
imp 21540 89
* 2381 17
+ 21542 1
= 21543 163
imp 21544 89
all 21545
imp 21546 89
imp 123 21547
imp 21541 21548
all 21549
all 21550
spec 172 671 2635
spec 21551 671 21552
spec 21537 6 21553
spec 21524 1 21554
mp 18012 21555 18055
mp 201 21556 2635
mp 21486 21518 21557
mp 21453 21480 21558
= 682 682
spec 21447 17 2635
mp 21560 21561 21211
intro 21562
mp 21449 21559 21563
mp 21331 21444 21564
mp 21286 21325 21565
= 682 679
= 21105 1
imp 21568 21300
spec 125 682 2635
spec 21569 679 21570
= 1 21090
refl 679
law 21573
subst 21572 679 479 2635 21574
subst 21568 479 679 21575 2635
mp 21567 21571 21576
mp 21282 21566 21577
mp 21276 21277 21578
intro 21579
imp 219 89
spec 669 1 2635
spec 668 5 21582
mp 21581 21583 2635
mp 201 21580 21584
intro 21585
dne 21586
intro 21587
intro 21588
intro 21589
gen 21590
gen 21591
gen 21592
gen 21593
gen 21594
gen 21595
mp 692 21270 21596
intro 21597
mp 219 15730 14965
subst 1163 1 5 2635 3416
mp 119 16607 21600
mp 123 2635 21601
intro 21602
mp 1415 21599 21603
intro 21604
gen 21605
gen 21606
mp 670 21598 21607
intro 21608
+ 5 272
= 21610 142
spec 9297 272 2635
* 5 539
+ 17 21613
= 21614 1
spec 3601 272 3602
subst 21615 273 142 21055 21616
mp 21611 21612 21617
intro 21618
mp 9299 2635 21619
intro 21620
gen 21621
mp 276 21050 21622
intro 21623
dne 21624
intro 21625
gen 21626
gen 21627
gen 21628
gen 21629
mp 667 21609 21630
intro 21631
s 10299
* 21633 1
* 13420 17
s 21635
= 21634 21636
imp 21637 89
all 21638
imp 21639 89
imp 1911 21640
all 21641
imp 21642 89
all 21643
imp 219 483
imp 359 21645
all 21646
* 6 281
s 21648
* 21649 1
* 18753 17
s 21651
= 21650 21652
imp 21653 89
all 21654
imp 21655 89
imp 534 21656
all 21657
imp 21658 89
all 21659
imp 21660 89
imp 21647 21661
imp 474 21662
spec 553 17 2635
spec 21663 5 21664
mp 604 21665 2635
mp 611 21666 2635
+ 20347 127
= 5 21668
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
imp 20913 21673
imp 21674 89
imp 809 20021
imp 793 21676
all 21677
all 21678
imp 21679 89
imp 21675 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
s 21052
* 538 479
+ 21687 17
* 21686 21688
+ 479 21689
= 21690 573
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 571 21695
imp 21696 89
* 20369 127
s 21698
* 20368 629
+ 21700 142
* 21699 21701
+ 629 21702
= 21703 631
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 628 21708
imp 21709 89
imp 638 21710
imp 622 21711
all 21712
all 21713
imp 21714 89
imp 21697 21715
imp 21716 89
s 432
* 266 142
+ 21719 5
* 21718 21720
+ 142 21721
spec 21683 21722 2635
= 25 538
imp 21724 89
all 21725
imp 21726 89
spec 12916 266 12917
= 143 538
imp 21729 89
all 21730
imp 21731 89
imp 14819 136
imp 10216 21733
all 15396
spec 140 5 2635
spec 21735 127 21736
spec 21734 266 21737
mp 2645 21738 2635
+ 18642 1
= 21740 538
imp 21741 89
all 21742
imp 21743 89
= 143 18642
imp 21745 89
all 21746
imp 21747 89
* 51 479
= 2804 21749
imp 21750 89
all 21751
imp 21752 89
+ 21749 1
= 21754 5
imp 21755 89
all 21756
imp 21757 89
imp 21758 14819
imp 21753 21759
spec 17007 3580 17008
spec 21760 266 21761
= 127 3580
spec 14840 3580 14841
= 1 18642
spec 56 127 2635
refl 3580
law 21767
subst 21765 3580 127 21766 21768
mp 21763 21764 21769
mp 21748 21762 21770
= 21754 678
imp 21772 89
all 21773
imp 21774 89
imp 14819 21775
imp 10172 21776
= 246 673
imp 21778 89
all 21779
imp 21780 89
+ 3578 1
= 21782 1049
imp 21783 89
all 21784
imp 21785 89
imp 123 21786
imp 21781 21787
all 21788
= 21782 163
imp 21790 89
all 21791
imp 21792 89
imp 123 21793
imp 604 21794
all 21795
all 21796
spec 172 51 2635
spec 21797 183 21798
spec 21789 127 21799
spec 21777 127 21800
spec 350 17 2635
mp 10168 21801 21802
mp 12659 21803 16975
mp 21744 21771 21804
mp 21732 21739 21805
mp 21727 21728 21806
mp 571 2635 21807
* 1 21720
+ 21809 142
* 21810 267
+ 21811 5
= 21722 21812
spec 21692 21810 2635
s 581
* 21815 21688
+ 479 21816
* 1 21688
+ 21818 479
* 21819 539
+ 21820 17
= 21817 21821
s 20914
* 13419 281
+ 21824 5
* 21823 21825
+ 281 21826
* 1 21825
+ 21828 281
* 21829 13420
+ 21830 5
= 21827 21831
all 21832
s 20937
* 20368 17
+ 21835 5
* 21834 21836
+ 17 21837
* 1 21836
+ 21839 17
* 21840 20369
+ 21841 5
= 21838 21842
all 21843
all 21844
spec 566 266 2635
spec 21845 142 21846
spec 21833 5 21847
spec 21822 1 21848
mp 21813 21814 21849
intro 21850
mp 21694 21808 21851
intro 21852
mp 21697 2635 21853
= 20992 21702
imp 21855 89
all 21856
imp 21857 89
* 19559 1
= 21859 5
imp 21860 89
all 21861
imp 21862 89
+ 800 5
= 21864 19596
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 19595 21869
imp 21870 89
imp 21863 21871
imp 19603 21872
+ 21824 127
* 21636 21874
= 184 19605
imp 21876 89
all 21877
imp 21878 89
+ 19610 17
= 833 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21879 21885
imp 21886 89
* 19605 1
= 21888 5
imp 21889 89
all 21890
imp 21891 89
+ 833 5
= 21893 21880
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 21879 21898
imp 21899 89
imp 21892 21900
imp 21887 21901
all 21902
= 184 20125
imp 21904 89
all 21905
imp 21906 89
+ 20130 17
= 1179 21908
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 21907 21913
imp 21914 89
* 20125 1
= 21916 5
imp 21917 89
all 21918
imp 21919 89
+ 1179 5
= 21921 21908
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21907 21926
imp 21927 89
imp 21920 21928
imp 21915 21929
all 21930
all 21931
= 2324 573
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 571 21937
imp 21938 89
+ 2324 5
= 21940 573
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 571 21945
imp 21946 89
imp 585 21947
imp 21939 21948
all 21949
all 21950
all 21951
spec 599 281 2635
spec 21952 479 21953
spec 21932 5 21954
spec 21903 1 21955
spec 21873 21875 21956
mp 638 21957 2635
= 20992 21699
imp 21959 89
all 21960
imp 21961 89
* 899 629
s 21963
* 21964 142
s 21965
= 21859 21966
imp 21967 89
all 21968
imp 21969 89
* 21966 5
= 21859 21971
imp 21972 89
all 21973
imp 21974 89
imp 21970 21975
= 21888 17
imp 21977 89
all 21978
imp 21979 89
= 21888 69
imp 21981 89
all 21982
imp 21983 89
imp 21980 21984
all 21985
spec 379 21633 2635
spec 21986 21636 21987
spec 21976 21874 21988
* 6 629
s 21990
* 21991 1
= 21992 21966
imp 21993 89
all 21994
imp 21995 89
imp 5186 21996
spec 21997 5 2635
mp 622 21998 2635
mp 21962 21989 21999
mp 21858 21958 22000
intro 22001
intro 22002
gen 22003
gen 22004
mp 21714 21854 22005
intro 22006
mp 21717 21723 22007
intro 22008
mp 21685 2635 22009
intro 22010
gen 22011
mp 21644 21667 22012
intro 22013
dne 22014
intro 22015
intro 22016
intro 22017
gen 22018
gen 22019
gen 22020
gen 22021
mp 662 21632 22022
intro 22023
mp 571 2635 2635
intro 22025
intro 22026
mp 579 2635 22027
intro 22028
dne 22029
mp 571 2635 22030
mp 577 2635 2635
intro 22032
intro 22033
mp 579 2635 22034
intro 22035
dne 22036
= 12392 21668
imp 22038 89
all 22039
imp 22040 89
= 20914 17
imp 22042 89
all 22043
+ 20374 142
= 13996 22045
imp 22046 89
all 22047
imp 22048 89
* 8 13420
+ 22050 127
= 12392 22051
spec 22047 8 2635
* 18 20369
+ 22054 142
= 3574 22055
* 5 13420
+ 22057 127
subst 3673 281 22058 2635 7814
* 17 20369
+ 22060 142
+ 22061 1
= 22062 22055
* 20369 5
= 1 22064
refl 20914
law 22066
subst 22065 20914 17 2635 22067
subst 1738 17 20914 22068 4656
+ 22061 22064
= 22070 1
* 1 3485
* 5 3485
* 5 479
+ 22074 127
+ 22073 22075
+ 5 22076
+ 8997 22077
+ 22072 22078
+ 1 22079
= 1 22055
= 22055 1
+ 22073 22074
+ 5 22083
+ 8997 22084
+ 22072 22085
+ 1 22086
+ 22087 127
* 5 6961
* 17 6961
+ 22090 11010
+ 17 22091
+ 11146 22092
+ 22089 22093
+ 5 22094
+ 22095 142
= 22096 1
+ 22086 127
+ 1 22098
+ 22094 142
+ 5 22100
= 22101 8
= 22100 1
+ 22085 127
+ 22072 22104
+ 22093 142
+ 22089 22106
+ 22089 1
= 22107 22108
= 22106 1
+ 22084 127
+ 8997 22111
+ 22092 142
+ 11146 22113
+ 11146 1
= 22114 22115
= 22113 1
+ 22083 127
+ 5 22118
+ 22091 142
+ 17 22120
= 22121 25
+ 22091 1
+ 11010 1
+ 22090 22124
= 22123 22125
* 281 629
* 127 22127
+ 22128 5
+ 22129 1
+ 22128 8
= 22130 22131
all 22132
spec 23 22073 2635
spec 22133 22074 22134
spec 22126 127 22135
refl 22119
law 22137
subst 22122 22118 22076 22136 22138
+ 22092 1
+ 17 22123
= 22140 22141
= 174 4834
all 22143
spec 23 5 2635
spec 22144 22083 22145
spec 22142 127 22146
subst 22117 22119 22077 22139 22147
refl 22112
law 22149
subst 22116 22111 22077 22148 22150
+ 22093 1
+ 11146 22140
= 22152 22153
+ 11148 5
+ 22155 1
+ 11148 8
= 22156 22157
all 22158
spec 23 8997 2635
spec 22159 22084 22160
spec 22154 127 22161
subst 22110 22112 22078 22151 22162
refl 22105
law 22164
subst 22109 22104 22078 22163 22165
+ 22094 1
+ 22089 22152
= 22167 22168
* 17 22127
+ 22170 5
+ 22171 1
+ 22170 8
= 22172 22173
all 22174
spec 23 22072 2635
spec 22175 22085 22176
spec 22169 127 22177
subst 22103 22105 22079 22166 22178
refl 22099
law 22180
subst 22102 22098 22079 22179 22181
+ 22095 1
+ 5 22167
= 22183 22184
spec 22 22086 6061
spec 22185 127 22186
subst 22097 22099 22080 22182 22187
= 22055 10341
= 22054 1
+ 3485 479
+ 51 22191
* 13 22192
+ 6961 281
+ 51 22194
* 3979 22195
= 22196 1
+ 22072 8997
+ 1 22198
+ 22199 22084
+ 22089 11146
+ 5 22201
+ 22202 22092
= 22203 1
+ 22198 22084
+ 1 22205
+ 22201 22092
+ 5 22207
= 22208 8
+ 22201 1
+ 22089 22115
= 22210 22211
spec 22175 8997 22176
spec 22212 22084 22213
refl 22206
law 22215
subst 22209 22205 22086 22214 22216
+ 22202 1
+ 5 22210
= 22218 22219
spec 22 22198 6061
spec 22220 22084 22221
subst 22204 22206 22087 22217 22222
* 1 22192
* 5 22192
+ 22224 22225
* 5 22195
* 17 22195
+ 22227 22228
= 22229 1
+ 22199 22225
+ 22202 22228
= 22232 22218
= 22228 1
* 5 22191
+ 4868 22235
* 17 22194
+ 2964 22237
= 22238 1
+ 5 22235
+ 17 22237
= 22241 25
+ 6961 1
* 17 22243
+ 22090 70
= 22244 22245
* 127 8
+ 163 368
= 22247 22248
all 22249
spec 74 5 2635
spec 22250 3485 22251
spec 22246 479 22252
refl 22240
law 22254
subst 22242 22235 22083 22253 22255
+ 1 22237
= 22238 22257
spec 53 5 2635
refl 22236
law 22260
subst 22258 4868 5 22259 22261
subst 22239 22240 22084 22256 22262
= 12557 12562
spec 22250 51 22251
spec 22264 22191 22265
subst 22234 22236 22084 22263 22266
refl 22231
law 22268
subst 22233 22225 22084 22267 22269
+ 1 22228
= 22229 22271
= 22227 1
* 1 22191
+ 52 22274
* 5 22194
+ 4868 22276
= 22277 1
+ 1 22274
+ 5 22276
= 22280 8
* 5 22243
+ 22089 59
= 22282 22283
spec 73 3485 4878
spec 22284 479 22285
refl 22279
law 22287
subst 22281 22274 22198 22286 22288
+ 1 22276
= 22277 22290
refl 22275
law 22292
subst 22291 52 1 3017 22293
subst 22278 22279 22199 22289 22294
spec 4877 22191 4879
subst 22273 22275 22199 22295 22296
refl 22226
law 22298
subst 22272 22224 22199 22297 22299
subst 22230 22231 22200 22270 22300
* 3979 1
+ 59 70
= 22302 22303
spec 80 1 2635
spec 79 5 22305
spec 22304 22192 22306
subst 22197 22226 22200 22301 22307
subst 22197 22200 22087 22223 22308
* 13 13420
* 3979 20369
= 22311 22302
= 20369 1
+ 22191 51
+ 22194 51
= 22315 1
+ 3485 12921
+ 6961 246
+ 51 22243
= 22318 22319
+ 22127 8
+ 22127 1
+ 5 22322
= 22321 22323
all 22324
spec 34 3485 2635
spec 22325 51 22326
spec 22320 479 22327
+ 3485 14255
+ 281 51
+ 6961 22330
= 22331 22243
spec 11497 51 11498
refl 22329
law 22334
subst 22332 14255 12921 22333 22335
+ 22194 1
+ 6961 6408
= 22337 22338
+ 22127 5
+ 22340 1
= 22341 22321
all 22342
spec 23 3485 2635
spec 22343 479 22344
spec 22339 51 22345
subst 22316 22329 22317 22336 22346
subst 22316 22317 22192 22328 22347
s 22191
= 1 22315
+ 22191 0
s 22351
+ 22194 0
s 22353
= 22354 208
add0 22191
law 22356
refl 22352
law 22358
subst 22355 22351 22191 22357 22359
addS 22191 0
law 22361
subst 22316 22352 22349 22360 22362
refl 22314
law 22364
subst 22350 22314 22349 22363 22365
= 20369 208
= 20368 1
* 12282 479
* 12921 281
= 22370 1
+ 479 3485
spec 11497 3485 11498
+ 21749 3485
* 51 281
+ 22375 6961
+ 1 6961
= 22376 22377
spec 56 479 2635
refl 22374
law 22380
subst 22378 21749 479 22379 22381
* 12921 1
+ 55 1816
= 22383 22384
spec 3594 142 3595
spec 22385 479 22386
subst 22371 22374 22372 22382 22387
subst 22371 22372 22191 22373 22388
= 20368 11033
= 673 1
= 1 14255
= 14255 1
= 13748 208
add0 142
law 22395
refl 12314
law 22397
subst 22394 12313 142 22396 22398
addS 142 0
law 22400
subst 22393 12314 671 22399 22401
refl 12241
law 22403
subst 22392 12241 671 22402 22404
subst 22391 12241 12282 14258 22405
refl 13419
law 22407
subst 22390 671 12282 22406 22408
subst 22368 22369 22191 22389 22409
refl 13420
law 22411
subst 22367 13419 22191 22410 22412
subst 22313 22349 22314 22366 22413
subst 22313 22314 22192 22348 22414
refl 22310
law 22416
subst 22312 13420 22192 22415 22417
= 22054 20374
refl 22050
law 22420
subst 22419 8 13 4979 22421
subst 22190 22310 22193 22418 22422
subst 22190 22193 22087 22309 22423
refl 22051
law 22425
subst 22189 22050 22087 22424 22426
subst 22082 22088 22080 22188 22427
subst 22081 22051 22080 22428 22426
+ 22077 22199
+ 11010 142
+ 22090 22431
+ 17 22432
+ 22433 22202
= 22434 1
+ 8997 22076
+ 22072 22436
+ 1 22437
+ 5 22438
+ 11146 22432
+ 22089 22440
+ 5 22441
+ 17 22442
= 22443 1
+ 5 22437
+ 1 22445
+ 17 22441
+ 5 22447
= 22448 8
= 22447 1
+ 5 22436
+ 22072 22451
+ 17 22440
+ 22089 22453
= 22454 22108
+ 17 22115
+ 11146 25
= 22456 22457
spec 4837 8997 4838
spec 22458 22076 22459
refl 22452
law 22461
subst 22455 22451 22078 22460 22462
+ 17 22108
+ 22089 25
= 22464 22465
spec 4837 22072 4838
spec 22466 22436 22467
subst 22450 22452 22079 22463 22468
refl 22446
law 22470
subst 22449 22445 22079 22469 22471
spec 32 22437 4839
subst 22444 22446 22080 22472 22473
+ 22076 22199
+ 5 22475
+ 22432 22202
+ 17 22477
= 22478 25
= 22477 1
+ 8997 22075
+ 22072 22481
+ 1 22482
+ 22073 22483
+ 11146 22431
+ 22089 22485
+ 5 22486
+ 22090 22487
= 22488 1
+ 22073 22482
+ 1 22490
+ 22090 22486
+ 5 22492
= 22493 8
= 22492 1
+ 22073 22481
+ 22072 22496
+ 22090 22485
+ 22089 22498
= 22499 22108
+ 22090 22115
+ 22090 1
+ 11146 22502
= 22501 22503
+ 22128 1
+ 5 22505
= 22131 22506
all 22507
spec 34 22073 2635
spec 22508 8997 22509
spec 22504 22075 22510
refl 22497
law 22512
subst 22500 22496 22436 22511 22513
+ 22090 22108
+ 22089 22502
= 22515 22516
spec 22508 22072 22509
spec 22517 22481 22518
subst 22495 22497 22437 22514 22519
refl 22491
law 22521
subst 22494 22490 22437 22520 22522
+ 22090 8
+ 5 22502
= 22524 22525
spec 22508 1 22509
spec 22526 22482 22527
subst 22489 22491 22438 22523 22528
+ 22075 22199
+ 22073 22530
+ 22431 22202
+ 22090 22532
= 22533 22502
= 22532 1
+ 8997 127
+ 22072 22536
+ 1 22537
+ 22074 22538
+ 11146 142
+ 22089 22540
+ 5 22541
+ 11010 22542
= 22543 1
+ 22074 22537
+ 1 22545
+ 11010 22541
+ 5 22547
= 22548 8
= 22547 1
+ 22074 22536
+ 22072 22551
+ 11010 22540
+ 22089 22553
= 22554 22108
+ 11010 22115
+ 11146 22124
= 22556 22557
+ 4319 8
+ 4319 1
+ 5 22560
= 22559 22561
all 22562
spec 34 22074 2635
spec 22563 8997 22564
spec 22558 127 22565
refl 22552
law 22567
subst 22555 22551 22481 22566 22568
+ 11010 22108
+ 22089 22124
= 22570 22571
spec 22563 22072 22564
spec 22572 22536 22573
subst 22550 22552 22482 22569 22574
refl 22546
law 22576
subst 22549 22545 22482 22575 22577
+ 11010 8
+ 5 22124
= 22579 22580
spec 22563 1 22564
spec 22581 22537 22582
subst 22544 22546 22483 22578 22583
+ 127 22199
+ 22074 22585
+ 142 22202
+ 11010 22587
= 22588 22124
= 22587 1
+ 127 22198
+ 1 22591
+ 142 22201
+ 5 22593
= 22594 8
= 22593 1
+ 127 8997
+ 22072 22597
+ 142 11146
+ 22089 22599
= 22600 22108
spec 11018 8997 11019
refl 22598
law 22603
subst 22601 22597 22536 22602 22604
+ 142 22108
+ 22089 143
= 22606 22607
spec 12254 22072 12255
spec 22608 8997 22609
subst 22596 22598 22537 22605 22610
refl 22592
law 22612
subst 22595 22591 22537 22611 22613
spec 12254 1 12255
spec 14249 22198 22615
subst 22590 22592 22538 22614 22616
refl 22586
law 22618
subst 22589 22585 22538 22617 22619
+ 22431 1
+ 11010 143
= 22621 22622
+ 4319 5
+ 22624 1
= 22625 22559
all 22626
spec 23 22074 2635
spec 22627 127 22628
spec 22623 22199 22629
subst 22535 22586 22539 22620 22630
subst 22535 22539 22483 22584 22631
refl 22531
law 22633
subst 22534 22530 22483 22632 22634
+ 22432 1
+ 22090 22621
= 22636 22637
spec 22133 22075 22134
spec 22638 22199 22639
subst 22480 22531 22484 22635 22640
subst 22480 22484 22438 22529 22641
refl 22476
law 22643
subst 22479 22475 22438 22642 22644
+ 22433 1
+ 17 22636
= 22646 22647
spec 22144 22076 22145
spec 22648 22199 22649
subst 22435 22476 22439 22645 22650
subst 22435 22439 22080 22474 22651
+ 22077 20914
+ 22433 22064
= 22654 22646
= 22064 1
* 22192 1
* 22195 5
= 22658 1
* 22191 1
+ 55 22660
* 22194 5
+ 247 22662
= 22663 1
+ 1 22660
+ 5 22662
= 22666 8
= 22662 1
+ 9046 1816
* 6961 5
+ 22670 3770
= 22671 1
+ 22072 1816
+ 22089 3770
= 22674 22108
= 3191 11033
spec 66 479 2635
spec 22676 1 22677
refl 22673
law 22679
subst 22675 1816 8997 22678 22680
= 22671 14985
= 22670 1
* 142 8997
* 479 11146
= 22685 1
* 6023 479
* 22074 1
* 5 1816
= 22688 22689
spec 85 142 9116
spec 22690 479 22691
* 1849 479
* 1814 281
= 22694 11033
spec 8998 1 8999
refl 22693
law 22697
subst 22695 1849 6023 22696 22698
= 1 22694
spec 15679 1 15680
spec 9031 479 22701
subst 22700 22693 22684 22702 22698
subst 22686 22693 22687 22699 22703
subst 22686 22687 22072 22692 22704
* 479 3770
= 22706 1816
refl 9047
law 22708
subst 22707 1816 8997 22678 22709
* 6961 1
* 479 3191
= 22711 22712
spec 15679 479 15680
spec 22713 1 22714
subst 22683 9047 22684 22710 22715
subst 22683 22684 22072 22705 22716
refl 22669
law 22718
subst 22682 9046 22072 22717 22719
subst 22672 22673 22198 22681 22720
* 22194 1
+ 22711 3191
= 22722 22723
* 22340 1
* 22127 1
+ 22726 59
= 22725 22727
all 22728
spec 80 3485 2635
spec 22729 479 22730
spec 22724 1 22731
subst 22668 22669 22198 22721 22732
refl 22665
law 22734
subst 22667 22660 22198 22733 22735
+ 1 22662
= 22663 22737
spec 56 1 2635
refl 22661
law 22740
subst 22738 55 1 22739 22741
subst 22664 22665 22199 22736 22742
* 22195 1
+ 55 22722
= 22744 22745
spec 3594 22191 3595
spec 22746 1 22747
subst 22659 22661 22199 22743 22748
= 22064 64
subst 22750 13420 22192 22415 22067
subst 22656 22657 22199 22749 22751
refl 22653
law 22753
subst 22655 20914 22199 22752 22754
+ 1 22064
= 22070 22756
= 22061 1
= 22061 10341
= 22060 1
= 22060 70
refl 22057
law 22762
subst 22761 13420 22192 22415 22763
subst 22760 22225 22084 22267 22764
refl 22058
law 22766
subst 22759 22057 22084 22765 22767
subst 22758 22111 22077 22148 22768
+ 22058 20914
refl 22770
law 22771
subst 22757 22058 22077 22769 22772
subst 22071 22653 22430 22755 22773
subst 22071 22430 22080 22652 22774
subst 22071 22080 22051 22429 22775
subst 22063 20914 17 22069 22776
subst 22056 22058 281 22059 22777
mp 22052 22053 22778
intro 22779
mp 22049 2635 22780
intro 22781
gen 22782
mp 22044 2635 22783
intro 22784
dne 22785
mp 22041 2635 22786
intro 22787
gen 22788
mp 576 22037 22789
intro 22790
dne 22791
mp 590 22031 22792
intro 22793
intro 22794
intro 22795
gen 22796
gen 22797
gen 22798
gen 22799
gen 22800
mp 600 22024 22801
intro 22802
* 776 1944
+ 127 22804
= 22805 1
* 1 5612
* 127 127
* 17 22808
* 1 22809
+ 17 2080
+ 5 22811
+ 22810 22812
+ 9099 22813
+ 22807 22814
+ 64 22815
* 5 1944
+ 22817 127
* 22818 671
+ 22819 17
= 1 22820
= 22820 1
+ 22810 22811
+ 9099 22823
+ 22807 22824
+ 64 22825
+ 22826 5
* 5 2075
* 142 142
* 127 22829
* 5 22830
+ 127 1590
+ 22831 22832
+ 9002 22833
+ 22828 22834
+ 3547 22835
+ 22836 17
= 22837 1
+ 22825 5
+ 64 22839
+ 22835 17
+ 3547 22841
= 22842 4952
= 22841 1
+ 22824 5
+ 22807 22845
+ 22834 17
+ 22828 22847
+ 22828 1
= 22848 22849
= 22847 1
+ 22823 5
+ 9099 22852
+ 22833 17
+ 9002 22854
+ 9002 1
= 22855 22856
= 22854 1
+ 22811 5
+ 22810 22859
+ 22832 17
+ 22831 22861
+ 22831 1
= 22862 22863
= 22861 1
+ 5 2080
+ 17 22866
+ 127 25
+ 17 128
= 22868 22869
spec 14250 5 14251
spec 22870 2080 22871
+ 17 4994
+ 1590 17
+ 127 22874
= 22875 128
+ 1590 1
+ 1 1590
= 22877 22878
spec 15 2080 2635
spec 22879 5 22880
refl 22873
law 22882
subst 22876 4994 22866 22881 22883
+ 22832 1
+ 127 22877
= 22885 22886
spec 14267 2080 14268
spec 22887 5 22888
subst 22865 22873 22867 22884 22889
subst 22865 22867 22812 22872 22890
refl 22860
law 22892
subst 22864 22859 22812 22891 22893
+ 22833 1
+ 22831 22885
= 22895 22896
* 479 479
* 142 22898
* 17 22899
+ 22900 5
+ 22901 1
+ 22900 8
= 22902 22903
all 22904
spec 23 22810 2635
spec 22905 22811 22906
spec 22897 5 22907
subst 22858 22860 22813 22894 22908
refl 22853
law 22910
subst 22857 22852 22813 22909 22911
+ 22834 1
+ 9002 22895
= 22913 22914
* 17 3485
+ 22916 5
+ 22917 1
+ 22916 8
= 22918 22919
all 22920
spec 23 9099 2635
spec 22921 22823 22922
spec 22915 5 22923
subst 22851 22853 22814 22912 22924
refl 22846
law 22926
subst 22850 22845 22814 22925 22927
+ 22835 1
+ 22828 22913
= 22929 22930
* 17 1593
+ 22932 5
+ 22933 1
+ 22932 8
= 22934 22935
all 22936
spec 23 22807 2635
spec 22937 22824 22938
spec 22931 5 22939
subst 22844 22846 22815 22928 22940
refl 22840
law 22942
subst 22843 22839 22815 22941 22943
+ 22836 1
+ 3547 22929
= 22945 22946
spec 4997 22825 4998
spec 22947 5 22948
subst 22838 22840 22816 22944 22949
= 22820 42
= 22819 1
+ 9099 17
+ 64 22953
* 22954 12231
+ 9002 127
+ 3547 22956
* 22957 12282
= 22958 1
+ 64 22807
+ 22960 22824
+ 3547 22828
+ 22962 1
+ 3547 22849
= 22963 22964
spec 4997 22807 4998
spec 22965 22824 22966
* 64 12231
* 22953 12231
+ 22968 22969
* 3547 12282
* 22956 12282
+ 22971 22972
= 22973 1
+ 22960 22969
+ 22962 22972
= 22976 22963
= 22972 1
+ 9099 22810
+ 22979 22811
+ 9002 22831
+ 22981 1
+ 9002 22863
= 22982 22983
spec 22921 22810 22922
spec 22984 22811 22985
* 9099 12231
* 17 12231
+ 22987 22988
* 9002 12282
* 127 12282
+ 22990 22991
= 22992 1
+ 22979 22988
+ 22981 22991
= 22995 22982
= 22991 1
+ 2964 2080
+ 3053 1590
= 22999 22878
refl 22998
law 23001
subst 23000 2964 17 2965 23002
spec 12579 127 12585
subst 22997 22998 22811 23003 23004
refl 22994
law 23006
subst 22996 22988 22811 23005 23007
+ 1 22991
= 22992 23009
= 22990 1
* 9099 51
* 9099 127
+ 23012 23013
* 9002 51
* 9002 142
+ 23015 23016
= 23017 1
+ 9099 23013
+ 9002 23016
= 23020 22856
= 23016 1
* 2080 127
* 1 23023
* 1590 142
* 5 23025
= 23026 59
spec 9168 127 9169
refl 23024
law 23029
subst 23027 23023 22809 23028 23030
* 9002 1
* 5 9166
= 23032 23033
spec 85 2080 9116
spec 23034 127 23035
subst 23022 23024 22810 23031 23036
refl 23019
law 23038
subst 23021 23013 22810 23037 23039
+ 1 23016
= 23017 23041
spec 53 9099 2635
refl 23014
law 23044
subst 23042 23012 9099 23043 23045
subst 23018 23019 22979 23040 23046
* 9002 246
+ 23015 23032
= 23048 23049
* 22916 8
* 22916 5
* 22916 1
+ 23052 23053
= 23051 23054
all 23055
spec 74 9099 2635
spec 23056 51 23057
spec 23050 127 23058
subst 23011 23014 22979 23047 23059
refl 22989
law 23061
subst 23010 22987 22979 23060 23062
subst 22993 22994 22980 23008 23063
* 22956 1
+ 23032 368
= 23065 23066
* 22917 1
+ 23053 59
= 23068 23069
all 23070
spec 80 9099 2635
spec 23071 17 23072
spec 23067 12231 23073
subst 22978 22989 22980 23064 23074
subst 22978 22980 22824 22986 23075
refl 22975
law 23077
subst 22977 22969 22824 23076 23078
+ 1 22972
= 22973 23080
= 22971 1
* 64 51
* 64 127
+ 23083 23084
* 3547 51
* 3547 142
+ 23086 23087
= 23088 1
+ 64 23084
+ 3547 23087
= 23091 4952
* 3547 1
* 5 70
= 23093 23094
spec 85 5 9116
spec 23095 127 23096
refl 23090
law 23098
subst 23092 23084 22807 23097 23099
+ 1 23087
= 23088 23101
spec 53 64 2635
refl 23085
law 23104
subst 23102 23083 64 23103 23105
subst 23089 23090 22960 23100 23106
* 3547 246
+ 23086 23093
= 23108 23109
* 2080 8
* 2080 5
+ 23112 9138
= 23111 23113
all 23114
spec 74 64 2635
spec 23115 51 23116
spec 23110 127 23117
subst 23082 23085 22960 23107 23118
refl 22970
law 23120
subst 23081 22968 22960 23119 23121
subst 22974 22975 22961 23079 23122
* 22957 1
+ 23093 23065
= 23124 23125
* 4994 1
+ 9138 59
= 23127 23128
all 23129
spec 80 64 2635
spec 23130 22953 23131
spec 23126 12231 23132
subst 22959 22970 22961 23123 23133
subst 22959 22961 22826 22967 23134
* 22954 413
* 22957 671
= 23137 23124
refl 23136
law 23139
subst 23138 413 12231 12325 23140
* 1 671
= 22819 23142
= 22818 1
+ 64 9099
+ 23145 17
+ 3547 9002
+ 23147 1
+ 3547 22856
= 23148 23149
spec 4997 9099 4998
spec 23150 17 23151
= 22818 3574
= 22817 1
* 1 22866
* 5 25
+ 3547 59
= 23156 23157
spec 73 5 4878
spec 23158 2080 23159
= 22817 59
= 1944 1
= 1944 42
refl 556
law 23164
subst 23163 463 2080 9108 23165
subst 23162 4994 22866 22881 23166
refl 559
law 23168
subst 23161 556 22866 23167 23169
subst 23154 23155 23145 23160 23170
refl 560
law 23172
subst 23153 559 23145 23171 23173
subst 23144 23146 22954 23152 23174
refl 561
law 23176
subst 23143 560 22954 23175 23177
subst 22952 23136 22955 23141 23178
subst 22952 22955 22826 23135 23179
refl 562
law 23181
subst 22951 561 22826 23180 23182
subst 22822 22827 22816 22950 23183
subst 22821 562 22816 23184 23182
+ 22810 22866
+ 9099 23186
+ 22807 23187
+ 64 23188
+ 17 23189
+ 17 1590
+ 22831 23191
+ 9002 23192
+ 22828 23193
+ 3547 23194
+ 127 23195
= 23196 1
+ 17 23188
+ 64 23198
+ 127 23194
+ 3547 23200
= 23201 4952
= 23200 1
+ 17 23187
+ 22807 23204
+ 127 23193
+ 22828 23206
= 23207 22849
= 23206 1
+ 17 23186
+ 9099 23210
+ 127 23192
+ 9002 23212
= 23213 22856
= 23212 1
+ 22810 22867
+ 127 23191
+ 22831 23217
= 23218 22863
refl 23216
law 23220
subst 23219 22867 22812 22872 23221
+ 127 22863
+ 22831 128
= 23223 23224
spec 14250 22810 14251
spec 23225 22866 23226
subst 23215 23216 22813 23222 23227
refl 23211
law 23229
subst 23214 23210 22813 23228 23230
+ 127 22856
+ 9002 128
= 23232 23233
spec 14250 9099 14251
spec 23234 23186 23235
subst 23209 23211 22814 23231 23236
refl 23205
law 23238
subst 23208 23204 22814 23237 23239
+ 127 22849
+ 22828 128
= 23241 23242
spec 14250 22807 14251
spec 23243 23187 23244
subst 23203 23205 22815 23240 23245
refl 23199
law 23247
subst 23202 23198 22815 23246 23248
+ 127 4952
+ 3547 128
= 23250 23251
spec 14250 64 14251
spec 23252 23188 23253
subst 23197 23199 22816 23249 23254
= 22805 128
= 22804 1
+ 1 3559
+ 51 23258
* 23259 22866
+ 5 8723
+ 51 23261
* 23262 23191
= 23263 1
+ 22807 22979
+ 64 23265
+ 22866 23266
+ 22828 22981
+ 3547 23268
+ 23191 23269
= 23270 1
+ 22810 2080
+ 9099 23272
+ 22807 23273
+ 64 23274
+ 5 23275
+ 22831 1590
+ 9002 23277
+ 22828 23278
+ 3547 23279
+ 17 23280
= 23281 1
+ 5 23274
+ 64 23283
+ 17 23279
+ 3547 23285
= 23286 4952
= 23285 1
+ 5 23273
+ 22807 23289
+ 17 23278
+ 22828 23291
= 23292 22849
= 23291 1
+ 5 23272
+ 9099 23295
+ 17 23277
+ 9002 23297
= 23298 22856
+ 17 22863
+ 22831 25
= 23300 23301
spec 4837 22810 4838
spec 23302 2080 23303
refl 23296
law 23305
subst 23299 23295 23186 23304 23306
+ 17 22856
+ 9002 25
= 23308 23309
spec 4837 9099 4838
spec 23310 23272 23311
subst 23294 23296 23187 23307 23312
refl 23290
law 23314
subst 23293 23289 23187 23313 23315
+ 17 22849
+ 22828 25
= 23317 23318
spec 4837 22807 4838
spec 23319 23273 23320
subst 23288 23290 23188 23316 23321
refl 23284
law 23323
subst 23287 23283 23188 23322 23324
+ 17 4952
= 23326 4992
spec 4837 64 4838
spec 23327 23274 23328
subst 23282 23284 23189 23325 23329
+ 2080 23266
+ 5 23331
+ 1590 23269
+ 17 23333
= 23334 25
= 23333 1
+ 2080 23265
+ 64 23337
+ 1590 23268
+ 3547 23339
= 23340 4952
= 23339 1
+ 2080 22979
+ 22807 23343
+ 1590 22981
+ 22828 23345
= 23346 22849
= 23345 1
+ 2080 22810
+ 9099 23349
+ 1590 22831
+ 9002 23351
= 23352 22856
spec 22879 22810 22880
refl 23350
law 23355
subst 23353 23349 23272 23354 23356
+ 1590 22856
+ 9002 22877
= 23358 23359
+ 3485 8
+ 3485 1
+ 5 23362
= 23361 23363
all 23364
spec 34 2080 2635
spec 23365 9099 23366
spec 23360 22810 23367
subst 23348 23350 23273 23357 23368
refl 23344
law 23370
subst 23347 23343 23273 23369 23371
+ 1590 22849
+ 22828 22877
= 23373 23374
spec 23365 22807 23366
spec 23375 22979 23376
subst 23342 23344 23274 23372 23377
refl 23338
law 23379
subst 23341 23337 23274 23378 23380
+ 1590 4952
+ 3547 22877
= 23382 23383
spec 23365 64 23366
spec 23384 23265 23385
subst 23336 23338 23275 23381 23386
refl 23332
law 23388
subst 23335 23331 23275 23387 23389
+ 23191 1
+ 17 22877
= 23391 23392
spec 22144 2080 22145
spec 23393 23266 23394
subst 23271 23332 23276 23390 23395
subst 23271 23276 23189 23330 23396
* 51 22866
* 23258 22866
+ 23398 23399
* 51 23191
* 23261 23191
+ 23401 23402
= 23403 1
+ 22866 23399
+ 23191 23402
= 23406 23391
= 23402 1
+ 22807 22810
+ 23145 23409
+ 22828 22831
+ 23147 23411
= 23412 1
+ 9099 23409
+ 64 23414
+ 9002 23411
+ 3547 23416
= 23417 4952
+ 9002 22849
+ 22828 22856
= 23419 23420
+ 22916 1
+ 5 23422
= 22919 23423
all 23424
spec 34 9099 2635
spec 23425 22807 23426
spec 23421 22810 23427
refl 23415
law 23429
subst 23418 23414 23265 23428 23430
spec 23150 23409 23151
subst 23413 23415 23266 23431 23432
* 3559 22866
+ 23155 23434
* 5 23191
* 8723 23191
+ 23436 23437
= 23438 1
+ 23145 23434
+ 23147 23437
= 23441 23148
= 23437 1
* 3559 5
* 3559 2080
+ 23444 23445
* 8723 17
* 8723 1590
+ 23447 23448
= 23449 1
+ 22807 23445
+ 22828 23448
= 23452 22849
= 23448 1
* 127 2080
* 1 23455
* 142 1590
* 5 23457
= 23458 59
= 23457 1
* 463 127
* 1943 142
= 23462 6023
refl 23461
law 23464
subst 23463 463 2080 9108 23465
= 1 23462
* 142 368
= 9086 23468
spec 9032 17 9033
spec 23469 127 23470
subst 23467 23461 23455 23471 23465
subst 23460 23461 23023 23466 23472
subst 23460 23023 22809 23028 23473
refl 23456
law 23475
subst 23459 23455 22809 23474 23476
spec 9115 2080 9117
subst 23454 23456 22810 23477 23478
refl 23451
law 23480
subst 23453 23445 22810 23479 23481
+ 1 23448
= 23449 23483
= 23447 1
* 1 163
* 5 161
= 23487 59
refl 23486
law 23489
subst 23488 163 5612 6026 23490
spec 9115 5 9117
subst 23485 23486 22807 23491 23492
refl 23446
law 23494
subst 23484 23444 22807 23493 23495
subst 23450 23451 23409 23482 23496
* 8723 25
+ 23447 9113
= 23498 23499
* 2070 8
* 2070 5
* 2070 1
+ 23502 23503
= 23501 23504
all 23505
spec 74 3559 2635
spec 23506 5 23507
spec 23500 2080 23508
subst 23443 23446 23409 23497 23509
refl 23440
law 23511
subst 23442 23434 23409 23510 23512
+ 1 23437
= 23438 23514
refl 23435
law 23516
subst 23515 23155 23145 23160 23517
subst 23439 23440 23410 23513 23518
* 23261 1
+ 59 9113
= 23520 23521
spec 79 3559 22305
spec 23522 22866 23523
subst 23408 23435 23410 23519 23524
subst 23408 23410 23266 23433 23525
refl 23405
law 23527
subst 23407 23399 23266 23526 23528
+ 1 23402
= 23403 23530
= 23401 1
* 51 2080
+ 247 23533
* 51 1590
+ 3578 23535
= 23536 1
+ 5 23533
+ 17 23535
= 23539 25
spec 56 2080 2635
refl 23538
law 23542
subst 23540 23533 2080 23541 23543
+ 1 23535
= 23536 23545
refl 23534
law 23547
subst 23546 247 5 4895 23548
subst 23537 23538 22866 23544 23549
* 51 25
+ 3578 55
= 23551 23552
spec 4912 5 4913
spec 23553 2080 23554
subst 23532 23534 22866 23550 23555
refl 23400
law 23557
subst 23531 23398 22866 23556 23558
subst 23404 23405 23267 23529 23559
* 23262 1
+ 55 23520
= 23561 23562
spec 3594 23258 3595
spec 23563 22866 23564
subst 23264 23400 23267 23560 23565
subst 23264 23267 23189 23397 23566
* 23259 556
* 23262 1944
= 23569 23561
refl 23568
law 23571
subst 23570 556 22866 23167 23572
* 1 1944
= 22804 23574
= 776 1
+ 23258 51
+ 23261 51
= 23578 1
+ 51 3559
+ 1 23580
spec 6046 3559 6048
+ 3559 51
+ 1 23583
+ 8723 51
+ 5 23585
= 23586 8
+ 8723 1
+ 1 8723
= 23588 23589
spec 15 3559 2635
spec 23590 51 23591
refl 23584
law 23593
subst 23587 23583 23580 23592 23594
+ 23261 1
+ 5 23588
= 23596 23597
spec 22 3559 6061
spec 23598 51 23599
subst 23579 23584 23581 23595 23600
subst 23579 23581 23259 23582 23601
s 23258
= 1 23578
+ 23258 0
s 23605
+ 23261 0
s 23607
= 23608 208
add0 23258
law 23610
refl 23606
law 23612
subst 23609 23605 23258 23611 23613
addS 23258 0
law 23615
subst 23579 23606 23603 23614 23616
refl 23577
law 23618
subst 23604 23577 23603 23617 23619
= 776 208
= 678 1
* 12231 1
* 12282 5
= 23624 1
+ 55 368
+ 247 1847
= 23627 1
+ 1 368
+ 5 1847
= 23630 8
refl 23629
law 23632
subst 23631 368 3559 9122 23633
+ 1 1847
= 23627 23635
refl 23626
law 23637
subst 23636 55 1 22739 23638
subst 23628 23629 23258 23634 23639
* 12282 1
+ 55 1849
= 23641 23642
spec 3594 127 3595
spec 23643 1 23644
subst 23625 23626 23258 23640 23645
= 678 64
refl 418
law 23648
subst 23647 413 12231 12325 23649
subst 23622 23623 23258 23646 23650
refl 555
law 23652
subst 23621 418 23258 23651 23653
subst 23576 23603 23577 23620 23654
subst 23576 23577 23259 23602 23655
refl 557
law 23657
subst 23575 555 23259 23656 23658
subst 23257 23568 23260 23573 23659
subst 23257 23260 23189 23567 23660
refl 558
law 23662
subst 23256 557 23189 23661 23663
subst 22806 23190 22816 23255 23664
subst 22806 22816 562 23185 23665
gen 23666
gen 23667
gen 23668
gen 23669
mp 567 22803 23670
intro 23671
imp 534 21640
all 23673
imp 23674 89
all 23675
imp 23676 89
imp 219 23677
all 23678
spec 23678 1 2635
spec 107 1 2635
mp 107 23680 23681
intro 23682
imp 417 21640
all 23684
imp 23685 89
all 23686
imp 23687 89
imp 494 23688
imp 23678 23689
all 23690
= 7 0
imp 23692 89
all 23693
imp 23694 89
imp 23695 545
all 23696
imp 23697 89
all 23698
imp 23699 89
imp 112 23700
ind 23678
s 10234
* 23703 1
* 267 0
s 23705
= 23704 23706
imp 23707 89
all 23708
imp 23709 89
imp 23695 23710
all 23711
spec 23698 0 2635
spec 196 1 2635
imp 112 201
imp 265 23715
spec 6538 0 6539
spec 23716 1 23717
mp 23695 23718 2635
mp 112 23719 10447
mp 195 23714 23720
intro 23721
dne 23722
intro 23723
gen 23724
mp 23712 23713 23725
intro 23726
intro 23727
mp 23701 23702 23728
spec 20874 5 20875
mp 117 23730 6544
mp 494 23731 2635
mp 219 2635 23732
* 20369 17
s 23734
= 21650 23735
imp 23736 89
all 23737
imp 23738 89
imp 9312 23739
all 23740
imp 23741 89
all 23742
imp 23743 89
= 13307 21823
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
all 23749
* 624 5
= 23751 21834
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 1911 23758
imp 12659 23759
imp 20367 23760
imp 2802 23761
imp 10224 989
imp 359 23763
all 23764
* 795 5
s 21859
= 23766 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 494 23774
imp 9299 23775
imp 23765 23776
imp 9399 23777
all 23778
imp 478 871
imp 359 23780
all 23781
* 828 5
* 19678 1
s 23784
= 23783 23785
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 494 23792
imp 490 23793
imp 23782 23794
imp 9437 23795
all 23796
all 23797
spec 515 127 2635
spec 23798 17 23799
spec 23779 17 23800
spec 23762 5 23801
mp 474 23802 2635
mp 486 23803 2635
mp 9201 23804 12694
mp 850 23805 2635
* 21964 17
s 23807
= 21992 23808
imp 23809 89
all 23810
imp 23811 89
imp 12042 23812
all 23813
imp 23814 89
all 23815
imp 23816 89
= 7 899
imp 23818 89
all 23819
imp 23820 89
* 20625 1
* 20656 17
s 23823
= 23822 23824
imp 23825 89
all 23826
imp 23827 89
imp 23821 23828
all 23829
imp 23830 89
all 23831
imp 23832 89
* 142 23808
+ 23834 17
* 21964 23835
s 23836
= 21992 23837
imp 23838 89
all 23839
imp 23840 89
imp 12042 23841
all 23842
* 17 21823
+ 23844 1
spec 23831 23845 2635
* 828 1
= 23847 5
imp 23848 89
all 23849
imp 23850 89
s 22064
* 21699 23852
* 127 23852
+ 23854 5
* 20369 23855
s 23856
= 1 23837
* 21964 1
s 23859
* 142 23860
+ 23861 1
* 21964 23862
s 23863
* 21966 23860
= 23864 23865
* 20656 1
s 23867
* 5 23868
+ 23869 1
* 20656 23870
s 23871
* 20656 5
s 23873
* 23874 23868
= 23872 23875
all 23876
spec 526 20369 2635
spec 23877 127 23878
spec 23866 5 23879
refl 23857
law 23881
subst 23858 23857 23853 23880 23882
imp 2566 89
* 21966 23808
= 21992 23885
imp 23886 89
all 23887
imp 23888 89
* 20656 479
s 23890
= 23847 23891
imp 23892 89
all 23893
imp 23894 89
* 23891 5
= 23847 23896
imp 23897 89
all 23898
imp 23899 89
imp 23895 23900
= 21916 17
imp 23902 89
all 23903
imp 23904 89
= 21916 69
imp 23906 89
all 23907
imp 23908 89
imp 23905 23909
all 23910
* 208 281
s 23912
spec 379 23913 2635
spec 23911 21699 23914
spec 23901 23852 23915
= 23822 23891
imp 23917 89
all 23918
imp 23919 89
imp 5186 23920
spec 23921 1 2635
spec 224 142 15729
spec 381 142 9313
mp 12042 23924 2635
mp 19823 23923 23925
mp 23884 23926 2635
mp 1952 23922 23927
mp 21996 23916 23928
mp 23889 2635 23929
intro 23930
* 20656 127
s 23932
* 23891 23933
= 23822 23934
imp 23935 89
all 23936
imp 23937 89
subst 1163 1 142 2635 3416
* 899 800
s 23940
* 23941 1
= 23942 5
imp 23943 89
all 23944
imp 23945 89
* 23852 21699
= 1 23885
* 21966 1
* 1 21966
= 23949 23950
spec 66 21699 2635
spec 23951 23852 23952
refl 23853
law 23954
subst 23948 23853 23947 23953 23955
* 19648 1
= 23957 23808
imp 23958 89
all 23959
imp 23960 89
= 23942 23933
imp 23962 89
all 23963
imp 23964 89
* 23933 5
= 23942 23966
imp 23967 89
all 23968
imp 23969 89
imp 23965 23970
* 1125 833
s 23972
* 23973 1
= 23974 17
imp 23975 89
all 23976
imp 23977 89
= 23974 69
imp 23979 89
all 23980
imp 23981 89
imp 23978 23982
all 23983
spec 379 19620 2635
spec 23984 23852 23985
spec 23971 21699 23986
* 19620 17
= 23988 23852
spec 23959 17 2635
mp 23989 23990 2635
intro 23991
mp 23961 23987 23992
subst 23946 23947 23853 23956 23993
subst 23938 142 1 23939 23994
mp 23889 2635 23995
intro 23996
mp 23884 23931 23997
intro 23998
dne 23999
subst 23851 23853 23857 23883 24000
intro 24001
gen 24002
mp 23843 23846 24003
intro 24004
mp 23833 2635 24005
intro 24006
gen 24007
mp 23747 2635 24008
intro 24009
dne 24010
mp 23817 2635 24011
intro 24012
gen 24013
mp 23750 23806 24014
intro 24015
dne 24016
mp 23744 2635 24017
intro 24018
gen 24019
mp 23676 23733 24020
intro 24021
dne 24022
intro 24023
intro 24024
gen 24025
mp 23691 23729 24026
mp 23679 23683 24027
intro 24028
intro 24029
gen 24030
gen 24031
mp 554 23672 24032
intro 24033
* 17 5605
+ 24035 5
* 127 24036
s 24037
= 24038 1
* 17 17
* 5 24040
* 1 24041
+ 4796 3547
+ 24042 24043
+ 51 24044
s 463
* 24046 5605
= 1 24047
= 24047 1
+ 51 3547
* 24050 5607
+ 51 2080
* 24052 6044
= 24053 1
+ 24042 3547
+ 5607 24055
* 5 22809
+ 24057 2080
+ 6044 24058
= 24059 1
+ 4796 24055
+ 51 24061
+ 5612 24058
+ 51 24063
= 24064 246
+ 24057 1
+ 5612 24066
+ 24057 5613
= 24067 24068
+ 2075 8
= 24070 6059
all 24071
spec 34 4796 2635
spec 24072 24042 24073
spec 24069 3547 24074
refl 24062
law 24076
subst 24065 24061 24044 24075 24077
+ 6044 1
= 24079 5949
spec 4851 4796 4852
spec 24080 24055 24081
subst 24060 24062 24045 24078 24082
* 51 5607
* 3547 5607
+ 24084 24085
* 51 6044
* 2080 6044
+ 24087 24088
= 24089 1
+ 5607 24085
+ 6044 24088
= 24092 24079
= 24088 1
+ 3547 24042
= 3550 3582
spec 15 3547 2635
spec 24096 24042 24097
* 3547 4796
+ 23086 24099
* 2080 51
* 2080 5612
+ 24101 24102
= 24103 1
+ 3547 24099
+ 2080 24102
= 24106 3550
= 24102 1
* 1 24040
* 5 24109
* 5 22808
* 17 24111
= 24112 1
* 64 24040
spec 23095 24040 23096
* 59 24040
* 69 22808
* 1 22808
= 24117 24118
= 70 4796
spec 66 5 2635
spec 24120 1 24121
refl 24116
law 24123
subst 24119 59 64 24122 24124
= 1 24117
spec 9017 1 9018
spec 84 24040 24127
subst 24126 24116 24110 24128 24124
subst 24113 24116 24114 24125 24129
subst 24113 24114 24042 24115 24130
* 17 4796
* 5 24132
* 127 5612
* 17 24134
= 24135 70
= 24134 1
* 4796 17
spec 9145 17 9146
* 70 17
* 163 127
= 24141 3559
refl 24140
law 24143
subst 24142 70 4796 5621 24144
= 1 24141
spec 9016 17 9156
subst 24146 24140 24132 24147 24144
subst 24137 24140 24138 24145 24148
subst 24137 24138 24109 24139 24149
refl 24133
law 24151
subst 24136 24132 24109 24150 24152
spec 11152 4796 11153
subst 24108 24133 24110 24153 24154
subst 24108 24110 24042 24131 24155
refl 24105
law 24157
subst 24107 24099 24042 24156 24158
+ 1 24102
= 24103 24160
spec 53 3547 2635
refl 24100
law 24163
subst 24161 23086 3547 24162 24164
subst 24104 24105 24095 24159 24165
* 2080 246
+ 24101 9138
= 24167 24168
* 1590 8
+ 9004 9166
= 24170 24171
all 24172
spec 74 3547 2635
spec 24173 51 24174
spec 24169 4796 24175
subst 24094 24100 24095 24166 24176
subst 24094 24095 24055 24098 24177
refl 24091
law 24179
subst 24093 24085 24055 24178 24180
+ 1 24088
= 24089 24182
= 24087 1
* 51 4796
+ 4888 24185
* 51 5612
+ 4888 24187
= 24188 1
+ 51 24185
+ 51 24187
= 24191 246
spec 56 4796 2635
refl 24190
law 24194
subst 24192 24185 4796 24193 24195
+ 1 24187
= 24188 24197
refl 24186
law 24199
subst 24198 4888 51 4901 24200
subst 24189 24190 5607 24196 24201
spec 4908 4796 4914
subst 24184 24186 5607 24202 24203
refl 24086
law 24205
subst 24183 24084 5607 24204 24206
subst 24090 24091 24056 24181 24207
* 24052 1
+ 55 9138
= 24209 24210
spec 3594 3547 3595
spec 24211 5607 24212
subst 24054 24086 24056 24208 24213
subst 24054 24056 24045 24083 24214
* 24050 517
* 24052 5605
= 24217 24209
refl 24216
law 24219
subst 24218 517 5607 5652 24220
* 1 5605
= 24047 24222
= 24046 1
+ 3547 51
spec 24096 51 24097
s 3547
+ 2080 51
= 1 24228
= 24228 1
+ 3547 0
s 24231
+ 2080 0
s 24233
= 24234 208
add0 3547
law 24236
refl 24232
law 24238
subst 24235 24231 3547 24237 24239
addS 3547 0
law 24241
subst 24230 24232 24227 24240 24242
refl 24225
law 24244
subst 24229 24225 24227 24243 24245
= 24046 208
refl 522
law 24248
subst 24247 69 3547 8385 24249
subst 24224 24227 24225 24246 24250
subst 24224 24225 24050 24226 24251
refl 523
law 24253
subst 24223 522 24050 24252 24254
subst 24049 24216 24051 24221 24255
subst 24049 24051 24045 24215 24256
subst 24048 523 24045 24257 24254
+ 24044 51
+ 5612 2080
+ 24057 24260
+ 24261 51
= 24262 1
+ 51 24043
+ 24042 24264
+ 24057 246
+ 51 24066
= 24266 24267
* 17 22830
+ 24269 8
+ 24269 1
+ 5 24271
= 24270 24272
all 24273
spec 34 24042 2635
spec 24274 51 24275
spec 24268 24043 24276
+ 24043 51
+ 24042 24278
+ 24260 51
+ 24057 24280
= 24281 24066
= 24280 1
+ 4796 24050
= 5943 5949
spec 24072 51 24073
spec 24285 3547 24286
+ 4796 24225
+ 5612 24228
= 24289 5613
refl 24288
law 24291
subst 24290 24225 24050 24226 24292
+ 24260 1
+ 5612 3550
= 24294 24295
+ 5950 1
= 24297 24070
all 24298
spec 23 4796 2635
spec 24299 3547 24300
spec 24296 51 24301
subst 24283 24288 24284 24293 24302
subst 24283 24284 24264 24287 24303
refl 24279
law 24305
subst 24282 24278 24264 24304 24306
+ 24261 1
+ 24057 24294
= 24308 24309
+ 24269 5
+ 24311 1
= 24312 24270
all 24313
spec 23 24042 2635
spec 24314 24043 24315
spec 24310 51 24316
subst 24263 24279 24265 24307 24317
subst 24263 24265 24045 24277 24318
s 24044
= 1 24262
+ 24044 0
s 24322
+ 24261 0
s 24324
= 24325 208
add0 24044
law 24327
refl 24323
law 24329
subst 24326 24322 24044 24328 24330
addS 24044 0
law 24332
subst 24263 24323 24320 24331 24333
refl 24259
law 24335
subst 24321 24259 24320 24334 24336
= 24038 208
= 24037 1
* 1 3547
+ 24340 5
+ 1 24341
* 17 24342
* 5 2080
+ 24344 17
+ 5 24345
* 127 24346
= 24347 1
* 17 24341
+ 70 24349
* 127 24345
+ 163 24351
= 24352 1
+ 4796 24349
+ 5612 24351
= 24355 5613
= 24351 1
* 17 24340
+ 24358 69
* 127 24344
+ 24360 463
= 24361 1
+ 24042 69
+ 24057 463
= 24364 24066
refl 24363
law 24366
subst 24365 69 3547 8385 24367
+ 1 463
= 24361 24369
= 24360 1
* 17 3547
* 1 24372
* 5 23455
= 24374 59
= 23455 1
* 3547 17
spec 11152 17 11153
* 69 17
= 23461 3559
refl 24379
law 24381
subst 24380 69 3547 8385 24382
= 1 23461
spec 11162 17 11163
subst 24384 24379 24372 24385 24382
subst 24376 24379 24377 24383 24386
subst 24376 24377 24041 24378 24387
refl 24373
law 24389
subst 24375 24372 24041 24388 24390
* 4796 3547
spec 9145 3547 9146
* 70 3547
* 163 2080
= 24395 9099
refl 24394
law 24397
subst 24396 70 4796 5621 24398
= 1 24395
spec 9016 3547 9156
subst 24400 24394 24358 24401 24398
subst 24371 24394 24392 24399 24402
subst 24371 24392 24373 24393 24403
subst 24371 24373 24042 24391 24404
refl 24359
law 24406
subst 24370 24358 24042 24405 24407
subst 24362 24363 24055 24368 24408
+ 24344 1
* 127 24410
+ 24360 368
= 24411 24412
spec 12583 24340 12584
spec 24413 5 24414
subst 24357 24359 24055 24409 24415
refl 24354
law 24417
subst 24356 24349 24055 24416 24418
+ 1 24351
= 24352 24420
refl 24350
law 24422
subst 24421 70 4796 5621 24423
subst 24353 24354 24061 24419 24424
spec 12583 1 12584
spec 22249 24341 24426
subst 24348 24350 24061 24425 24427
subst 24348 24061 24044 24075 24428
= 24037 368
= 24036 1
+ 24341 1
+ 24345 5
= 24433 1
+ 24340 13
+ 24344 8
+ 5 24410
= 24436 24437
* 17 1590
+ 24439 8
+ 24439 1
+ 5 24441
= 24440 24442
all 24443
spec 34 24340 2635
spec 24444 1 24445
spec 24438 5 24446
+ 24340 8
+ 24344 18
= 24449 24410
refl 24448
law 24451
subst 24450 8 13 4979 24452
+ 24345 1
+ 24344 25
= 24454 24455
+ 24439 5
+ 24457 1
= 24458 24440
all 24459
spec 23 24340 2635
spec 24460 5 24461
spec 24456 1 24462
subst 24434 24448 24435 24453 24463
subst 24434 24435 24342 24447 24464
= 24036 13
= 24035 1
* 5 5607
* 17 6044
= 24469 1
+ 5 24340
spec 3601 24340 3602
* 5 4796
+ 4868 24473
* 17 5612
+ 2964 24475
= 24476 1
+ 5 24473
+ 17 24475
= 24479 25
= 24475 1
* 64 17
spec 23095 17 23096
* 59 17
* 69 127
= 24485 3559
refl 24484
law 24487
subst 24486 59 64 24122 24488
= 1 24485
spec 84 17 24127
subst 24490 24484 24473 24491 24488
subst 24481 24484 24482 24489 24492
subst 24481 24482 24340 24483 24493
refl 24478
law 24495
subst 24480 24473 24340 24494 24496
+ 1 24475
= 24476 24498
refl 24474
law 24500
subst 24499 4868 5 22259 24501
subst 24477 24478 24471 24497 24502
spec 22264 4796 22265
subst 24470 24474 24471 24503 24504
subst 24470 24471 24341 24472 24505
= 24035 70
refl 518
law 24508
subst 24507 517 5607 5652 24509
subst 24467 24468 24341 24506 24510
refl 519
law 24512
subst 24466 518 24341 24511 24513
subst 24431 24432 24342 24465 24514
refl 520
law 24516
subst 24430 519 24342 24515 24517
subst 24339 24343 24044 24429 24518
refl 521
law 24520
subst 24338 520 24044 24519 24521
subst 24039 24320 24259 24337 24522
subst 24039 24259 24045 24319 24523
subst 24039 24045 523 24258 24524
gen 24525
gen 24526
gen 24527
mp 527 24034 24528
intro 24529
* 18753 5
* 19620 1
s 24532
= 24531 24533
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
= 58 479
imp 24541 89
all 24542
spec 20366 208 2635
spec 350 1 2635
mp 350 24544 24545
spec 9320 127 9321
= 7125 17
spec 532 5 2635
+ 183 5
= 1 24550
= 24550 1
+ 3570 5
= 24553 1
spec 4847 1 4853
subst 24554 4849 4941 4982 24555
= 24550 13
refl 7
law 24558
subst 24557 6 3568 3621 24559
subst 24552 4848 4941 24556 24560
subst 24551 7 4941 24561 24559
subst 7128 4941 7 24562 7135
subst 7128 7 17 2635 24563
mp 24548 24549 24564
intro 24565
mp 534 24547 24566
mp 18275 24567 2635
mp 1911 24546 24568
* 20507 5
s 23957
= 24570 24571
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
* 18753 1
* 18752 18752
* 18752 24580
s 24581
= 24579 24582
imp 24583 89
all 24584
= 246 18752
imp 24586 89
all 24587
imp 24588 89
spec 461 495 2635
= 246 678
imp 24591 89
all 24592
imp 24593 89
imp 359 24594
imp 10172 24595
spec 366 183 2635
spec 24596 479 24597
mp 10168 24598 21802
mp 9399 24599 2635
mp 24589 24590 24600
* 673 800
s 24602
* 24603 5
s 23942
= 24604 24605
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
* 671 17
* 671 20506
* 24613 24614
+ 24615 5
* 20507 24616
= 24617 24571
imp 24618 89
all 24619
imp 24620 89
* 413 18752
* 2937 24622
+ 24623 1
spec 24610 24624 2635
* 18753 24624
* 19620 24623
s 24627
= 24626 24628
spec 24619 24623 2635
= 24617 1
* 18753 24623
+ 24632 24579
* 20507 24615
+ 24634 24570
= 24635 1
+ 24632 24582
* 20506 20506
* 20506 24638
s 24639
+ 24634 24640
= 24641 1
* 623 24623
s 24643
+ 24632 24644
* 19558 24615
s 24646
+ 24634 24647
= 24648 1
+ 18753 623
* 24650 24623
s 24651
+ 20507 19558
* 24653 24615
s 24654
* 1 24615
s 24656
= 24655 24657
= 1 19648
= 19648 1
+ 413 183
* 24661 281
s 24662
+ 671 413
* 24664 629
s 24665
= 24666 1
+ 18752 623
s 24668
= 1 24653
+ 20507 1
+ 20506 1
s 24672
= 24671 24673
spec 11 18752 2635
spec 24674 623 24675
refl 24650
law 24677
subst 24670 24650 24669 24676 24678
= 24666 208
* 24664 1
+ 681 418
= 24681 24682
+ 673 5
* 24684 1
+ 21093 59
= 24685 24686
all 24687
spec 80 413 2635
spec 24688 183 24689
spec 24683 281 24690
refl 24663
law 24692
subst 24680 24662 24668 24691 24693
subst 24667 24669 24650 24679 24694
s 6965
= 19648 24696
+ 413 17
s 24698
= 1 24664
addS 413 17
law 24701
refl 24661
law 24703
subst 24700 24661 24699 24702 24704
= 673 208
+ 671 127
= 1 24707
refl 24698
law 24709
subst 24708 24698 142 2635 24710
refl 671
law 24712
subst 24706 142 24698 24711 24713
subst 22391 24699 24661 24705 24714
refl 19620
law 24716
subst 24697 671 24661 24715 24717
subst 24660 24663 24650 24695 24718
subst 24659 19620 24650 24719 24717
refl 24652
law 24721
subst 24658 24650 19620 24720 24722
+ 24632 24643
s 24724
+ 24634 24646
s 24726
= 24727 208
= 1 24654
* 24653 1
* 20507 1
* 19558 1
+ 24731 24732
= 24730 24733
+ 24603 5
* 24735 1
* 24603 1
+ 24737 59
= 24736 24738
all 24739
spec 80 18753 2635
spec 24740 623 24741
spec 24734 24623 24742
refl 24651
law 24744
subst 24729 24651 24724 24743 24745
refl 24725
law 24747
subst 24728 24724 24651 24746 24748
addS 24632 24643
law 24750
subst 24649 24725 24652 24749 24751
subst 24649 24652 24628 24723 24752
+ 24634 208
= 24641 24754
= 1 24646
= 24646 1
* 183 2937
* 281 24622
* 24758 24759
* 629 24614
* 1 24761
= 24762 24639
* 413 24613
= 1 24764
= 24764 1
* 413 10246
* 413 17
* 671 24768
= 24769 681
refl 24767
law 24771
subst 24770 10246 281 2635 24772
+ 24344 5612
+ 3547 24774
+ 5 24775
= 1 24769
= 24769 1
* 12231 4817
* 12282 22811
= 24780 1
+ 4817 24774
+ 22811 1
+ 17 3550
= 24783 24784
spec 22144 3547 22145
spec 24785 24774 24786
* 51 4817
* 127 4817
+ 24788 24789
* 51 22811
* 142 22811
+ 24791 24792
= 24793 1
+ 4817 24789
+ 22811 24792
= 24796 24783
= 24792 1
+ 5612 24344
spec 5955 24344 5956
* 127 3547
+ 163 24801
* 142 2080
+ 161 24803
= 24804 1
+ 5612 24801
+ 2075 24803
= 24807 5953
= 24803 1
* 5 463
* 17 1943
= 24811 70
refl 24810
law 24813
subst 24812 463 2080 9108 24814
* 5612 17
spec 9013 17 9019
* 163 17
* 161 127
= 24819 3559
refl 24818
law 24821
subst 24820 163 5612 6026 24822
= 1 24819
spec 9028 17 9034
subst 24824 24818 24801 24825 24822
subst 24809 24818 24816 24823 24826
subst 24809 24816 24810 24817 24827
subst 24809 24810 24344 24815 24828
refl 24806
law 24830
subst 24808 24801 24344 24829 24831
+ 1 24803
= 24804 24833
refl 24802
law 24835
subst 24834 163 5612 6026 24836
subst 24805 24806 24799 24832 24837
* 142 25
+ 161 1849
= 24839 24840
* 479 8
+ 1814 1816
= 24842 24843
all 24844
spec 74 127 2635
spec 24845 5 24846
spec 24841 3547 24847
subst 24798 24802 24799 24838 24848
subst 24798 24799 24774 24800 24849
refl 24795
law 24851
subst 24797 24789 24774 24850 24852
+ 1 24792
= 24793 24854
= 24791 1
* 51 3547
+ 247 24857
+ 3578 23533
= 24859 1
+ 5 24857
+ 17 23533
= 24862 25
spec 56 3547 2635
refl 24861
law 24865
subst 24863 24857 3547 24864 24866
+ 1 23533
= 24859 24868
refl 24858
law 24870
subst 24869 247 5 4895 24871
subst 24860 24861 4817 24867 24872
spec 23553 3547 23554
subst 24856 24858 4817 24873 24874
refl 24790
law 24876
subst 24855 24788 4817 24875 24877
subst 24794 24795 24782 24853 24878
spec 23643 4817 23644
subst 24781 24790 24782 24879 24880
subst 24781 24782 24776 24787 24881
* 12231 10246
* 12282 24768
= 24884 23641
= 24768 1
* 3570 5
* 12231 17
= 24888 1
+ 247 69
+ 3578 463
= 24891 1
+ 5 69
+ 17 463
= 24894 25
refl 24893
law 24896
subst 24895 69 3547 8385 24897
= 24891 24369
refl 24890
law 24900
subst 24899 247 5 4895 24901
subst 24892 24893 4817 24898 24902
= 23623 23626
spec 3594 17 3595
spec 24904 5 24905
subst 24889 24890 4817 24903 24906
= 24768 4796
refl 10246
law 24909
subst 24908 183 3570 14233 24910
subst 24886 24887 4817 24907 24911
refl 24883
law 24913
subst 24885 10246 4817 24912 24914
* 1 24768
= 24769 24916
subst 24917 413 12231 12325 24772
subst 24778 24883 24779 24915 24918
subst 24778 24779 24776 24882 24919
subst 24777 24767 24776 24920 24772
+ 5 5612
* 3570 24922
+ 17 2075
* 12231 24924
= 24925 1
+ 3547 24344
+ 24922 24927
+ 2080 24439
+ 24924 24929
= 24930 1
+ 5612 24927
+ 5 24932
+ 2075 24929
+ 17 24934
= 24935 25
= 24934 1
+ 3547 24799
+ 2075 24439
+ 2080 24939
= 24940 3550
refl 24938
law 24942
subst 24941 24799 24774 24800 24943
+ 2075 3550
+ 2080 5953
= 24945 24946
spec 5968 3547 5969
spec 24947 24344 24948
subst 24937 24938 24775 24944 24949
refl 24933
law 24951
subst 24936 24932 24775 24950 24952
+ 24924 1
+ 17 5953
= 24954 24955
spec 22144 5612 22145
spec 24956 24927 24957
subst 24931 24933 24776 24953 24958
* 51 24922
* 17 24922
+ 24960 24961
* 51 24924
* 127 24924
+ 24963 24964
= 24965 1
+ 24922 24961
+ 24924 24964
= 24968 24954
= 24964 1
+ 69 24475
* 127 2075
+ 463 24972
= 24973 1
+ 3547 24475
+ 2080 24972
= 24976 3550
= 24972 1
* 3547 127
spec 11152 127 11153
* 463 142
= 24981 6023
refl 24485
law 24983
subst 24982 69 3547 8385 24984
= 1 24981
spec 11162 127 11163
subst 24986 24485 24475 24987 24984
subst 24978 24485 24979 24985 24988
subst 24978 24979 24344 24980 24989
refl 24975
law 24991
subst 24977 24475 24344 24990 24992
+ 1 24972
= 24973 24994
refl 24971
law 24996
subst 24995 69 3547 8385 24997
subst 24974 24975 24927 24993 24998
* 127 25
+ 463 368
= 25000 25001
spec 12583 5 12584
spec 25002 5612 25003
subst 24970 24971 24927 24999 25004
refl 24967
law 25006
subst 24969 24961 24927 25005 25007
+ 1 24964
= 24965 25009
= 24963 1
+ 247 24187
* 51 2075
+ 3578 25013
= 25014 1
+ 5 24187
+ 17 25013
= 25017 25
spec 56 5612 2635
refl 25016
law 25020
subst 25018 24187 5612 25019 25021
+ 1 25013
= 25014 25023
refl 25012
law 25025
subst 25024 247 5 4895 25026
subst 25015 25016 24922 25022 25027
spec 23553 5612 23554
subst 25011 25012 24922 25028 25029
refl 24962
law 25031
subst 25010 24960 24922 25030 25032
subst 24966 24967 24928 25008 25033
spec 24904 24922 24905
subst 24926 24962 24928 25034 25035
subst 24926 24928 24776 24959 25036
* 3570 2937
* 12231 24613
= 25039 23623
= 24613 1
* 12231 5
* 12282 17
= 25043 1
+ 247 163
+ 3578 161
= 25046 1
+ 5 163
+ 17 161
= 25049 25
refl 25048
law 25051
subst 25050 163 5612 6026 25052
+ 1 161
= 25046 25054
refl 25045
law 25056
subst 25055 247 5 4895 25057
subst 25047 25048 24922 25053 25058
spec 23643 5 23644
subst 25044 25045 24922 25059 25060
= 24613 4796
refl 2937
law 25063
subst 25062 413 12231 12325 25064
subst 25041 25042 24922 25061 25065
refl 25038
law 25067
subst 25040 2937 24922 25066 25068
* 1 24613
= 24764 25070
refl 24758
law 25072
subst 25071 183 3570 14233 25073
subst 24766 25038 24923 25069 25074
subst 24766 24923 24776 25037 25075
subst 24766 24776 24767 24921 25076
subst 24766 24767 18752 24773 25077
subst 24765 24758 18752 25078 25073
* 20506 1
= 25080 24639
= 1 24761
= 24761 1
* 281 413
* 25084 18752
* 629 671
* 25086 20506
* 1 20506
= 25087 25088
spec 6966 413 6967
refl 25085
law 25091
subst 25089 25084 18752 25090 25092
= 1 25087
* 25086 1
* 629 681
= 25095 25096
spec 11055 413 11056
spec 25097 18752 25098
subst 25094 25085 24759 25099 25092
subst 25083 25085 24580 25093 25100
refl 24759
law 25102
subst 25082 24759 24580 25101 25103
refl 24581
law 25105
subst 25081 24580 24759 25104 25106
subst 24763 18752 24758 25079 25107
* 24613 1
* 19558 25109
* 24764 3680
= 25110 25111
* 19604 59
* 678 3788
= 25113 25114
all 25115
* 17592 59
* 1049 70
= 25117 25118
all 25119
all 25120
spec 469 183 2635
spec 25121 281 25122
spec 25116 2937 25123
spec 25112 24622 25124
subst 24757 24760 24581 25108 25125
refl 24643
law 25127
subst 24756 24643 24581 25126 25128
refl 24637
law 25130
subst 24755 24581 24643 25129 25131
subst 24642 24645 24628 24753 25132
+ 24634 1
= 24635 25134
refl 24633
law 25136
subst 25135 24579 24582 2635 25137
subst 24636 24637 24628 25133 25138
+ 24615 1
* 20507 25140
+ 24634 24731
= 25141 25142
* 24603 8
+ 24604 24737
= 25144 25145
all 25146
spec 74 18753 2635
spec 25147 24623 25148
spec 25143 1 25149
subst 24631 24633 24628 25139 25150
mp 24629 24630 25151
intro 25152
mp 24621 24625 25153
intro 25154
mp 24612 2635 25155
intro 25156
gen 25157
mp 24585 24601 25158
intro 25159
dne 25160
mp 24578 2635 25161
intro 25162
gen 25163
mp 24543 24569 25164
intro 25165
dne 25166
mp 24540 2635 25167
intro 25168
gen 25169
mp 493 2635 25170
intro 25171
dne 25172
intro 25173
intro 25174
intro 25175
intro 25176
gen 25177
gen 25178
gen 25179
gen 25180
mp 516 24530 25181
intro 25182
* 1943 69
= 25184 1
* 127 83
* 127 69
* 142 25187
= 25188 1
* 127 23094
* 161 163
= 1 25191
spec 9028 70 9034
refl 465
law 25194
subst 25192 465 25190 25193 25195
= 25188 1849
= 25187 1
* 17 163
= 1 25199
= 25199 1
= 25199 70
refl 23094
law 25203
subst 25202 70 4796 5621 25204
subst 25201 24473 24340 24494 25205
subst 25200 23094 24340 25206 25204
* 17 64
= 24801 1
* 1 69
= 24810 59
refl 25210
law 25212
subst 25211 69 3547 8385 25213
* 4796 5
spec 9145 5 9146
* 70 5
= 24818 4796
refl 25217
law 25219
subst 25218 70 4796 5621 25220
= 1 24818
spec 9016 5 9156
subst 25222 25217 25208 25223 25220
subst 25209 25217 25215 25221 25224
subst 25209 25215 25210 25216 25225
subst 25209 25210 24340 25214 25226
= 25187 368
refl 83
law 25229
subst 25228 59 64 24122 25230
subst 25198 25208 24340 25227 25231
subst 25198 24340 23094 25207 25232
refl 25186
law 25234
subst 25197 83 23094 25233 25235
subst 25189 25190 465 25196 25236
spec 23469 59 23470
subst 25185 25186 465 25237 25238
gen 25239
gen 25240
gen 25241
gen 25242
mp 470 25183 25243
intro 25244
* 17 24040
s 25246
= 10249 25247
imp 25248 89
all 25249
imp 25250 89
s 59
* 6 25252
= 25253 456
spec 25249 25252 2635
s 64
* 208 25256
* 1 1
* 1 25258
s 25259
= 25257 25260
* 6 5
s 25262
* 294 25263
= 25264 1
+ 25258 25259
+ 25258 25266
+ 25258 25267
+ 1 25268
+ 1 25269
+ 1 25270
+ 51 25271
+ 51 25272
* 208 208
* 208 25274
s 25275
* 6 6
* 6 25277
s 25278
= 1 25279
= 25279 1
+ 25272 51
+ 454 455
+ 454 25283
+ 454 25284
+ 5 25285
+ 5 25286
+ 5 25287
+ 51 25288
+ 25289 51
= 25290 1
+ 25271 51
+ 51 25292
+ 25288 51
+ 51 25294
= 25295 246
= 25294 1
+ 51 25270
+ 1 25298
spec 6046 25270 6048
+ 25270 51
+ 1 25301
+ 25287 51
+ 5 25303
= 25304 8
= 25303 1
+ 51 25269
+ 1 25307
spec 6046 25269 6048
+ 25269 51
+ 1 25310
+ 25286 51
+ 5 25312
= 25313 8
= 25312 1
+ 51 25268
+ 1 25316
spec 6046 25268 6048
+ 25268 51
+ 1 25319
+ 25285 51
+ 5 25321
= 25322 8
= 25321 1
+ 51 25267
+ 25258 25325
+ 454 246
+ 454 1
+ 51 25328
= 25327 25329
+ 24040 8
+ 24040 1
+ 5 25332
= 25331 25333
all 25334
spec 34 25258 2635
spec 25335 51 25336
spec 25330 25267 25337
+ 25267 51
+ 25258 25339
+ 25284 51
+ 454 25341
= 25342 25328
= 25341 1
+ 51 25266
+ 25258 25345
spec 25330 25266 25337
+ 25266 51
+ 25258 25348
+ 25283 51
+ 454 25350
= 25351 25328
= 25350 1
+ 51 25259
+ 25258 25354
spec 25330 25259 25337
+ 25259 51
+ 25258 25357
+ 455 51
+ 454 25359
= 25360 25328
+ 455 1
+ 1 455
= 25362 25363
spec 15 25259 2635
spec 25364 51 25365
refl 25358
law 25367
subst 25361 25357 25354 25366 25368
+ 25283 1
+ 454 25362
= 25370 25371
+ 24040 5
+ 25373 1
= 25374 25331
all 25375
spec 23 25258 2635
spec 25376 25259 25377
spec 25372 51 25378
subst 25353 25358 25355 25369 25379
subst 25353 25355 25345 25356 25380
refl 25349
law 25382
subst 25352 25348 25345 25381 25383
+ 25284 1
+ 454 25370
= 25385 25386
spec 25376 25266 25377
spec 25387 51 25388
subst 25344 25349 25346 25384 25389
subst 25344 25346 25325 25347 25390
refl 25340
law 25392
subst 25343 25339 25325 25391 25393
+ 25285 1
+ 454 25385
= 25395 25396
spec 25376 25267 25377
spec 25397 51 25398
subst 25324 25340 25326 25394 25399
subst 25324 25326 25316 25338 25400
refl 25320
law 25402
subst 25323 25319 25316 25401 25403
+ 25286 1
+ 5 25395
= 25405 25406
spec 22 25268 6061
spec 25407 51 25408
subst 25315 25320 25317 25404 25409
subst 25315 25317 25307 25318 25410
refl 25311
law 25412
subst 25314 25310 25307 25411 25413
+ 25287 1
+ 5 25405
= 25415 25416
spec 22 25269 6061
spec 25417 51 25418
subst 25306 25311 25308 25414 25419
subst 25306 25308 25298 25309 25420
refl 25302
law 25422
subst 25305 25301 25298 25421 25423
+ 25288 1
+ 5 25415
= 25425 25426
spec 22 25270 6061
spec 25427 51 25428
subst 25297 25302 25299 25424 25429
subst 25297 25299 25272 25300 25430
refl 25293
law 25432
subst 25296 25292 25272 25431 25433
+ 25289 1
+ 51 25425
= 25435 25436
spec 4851 25271 4852
spec 25437 51 25438
subst 25291 25293 25273 25434 25439
s 25272
= 1 25290
+ 25272 0
s 25443
+ 25289 0
s 25445
= 25446 208
add0 25272
law 25448
refl 25444
law 25450
subst 25447 25443 25272 25449 25451
addS 25272 0
law 25453
subst 25291 25444 25441 25452 25454
refl 25282
law 25456
subst 25442 25282 25441 25455 25457
= 25279 208
= 25278 1
+ 1 25258
+ 1 25461
+ 51 25462
* 246 25463
+ 5 454
+ 5 25465
+ 51 25466
* 3568 25467
= 25468 1
+ 1 25267
+ 25463 25470
+ 5 25284
+ 25467 25472
= 25473 1
+ 25462 25470
+ 51 25475
+ 25466 25472
+ 51 25477
= 25478 246
= 25477 1
+ 25461 25470
+ 1 25481
+ 25465 25472
+ 5 25483
= 25484 8
= 25483 1
+ 25258 25470
+ 1 25487
+ 454 25472
+ 5 25489
= 25490 8
+ 454 8
+ 5 25328
= 25492 25493
spec 25335 1 25336
spec 25494 25267 25495
refl 25488
law 25497
subst 25491 25487 25269 25496 25498
+ 25465 1
= 25500 25493
spec 22 25258 6061
spec 25501 25470 25502
subst 25486 25488 25270 25499 25503
refl 25482
law 25505
subst 25485 25481 25270 25504 25506
+ 25466 1
+ 5 25500
= 25508 25509
spec 22 25461 6061
spec 25510 25470 25511
subst 25480 25482 25271 25507 25512
refl 25476
law 25514
subst 25479 25475 25271 25513 25515
+ 25467 1
+ 51 25508
= 25517 25518
spec 4851 25462 4852
spec 25519 25470 25520
subst 25474 25476 25272 25516 25521
* 51 25463
* 1 25463
+ 25523 25524
* 51 25467
* 5 25467
+ 25526 25527
= 25528 1
+ 25463 25524
+ 25467 25527
= 25531 25517
= 25527 1
* 1 25462
+ 52 25534
* 5 25466
+ 4868 25536
= 25537 1
+ 1 25534
+ 5 25536
= 25540 8
= 25536 1
* 1 25461
+ 25258 25543
* 5 25465
+ 454 25545
= 25546 25328
* 5 8
+ 454 59
= 25548 25549
spec 73 1 4878
spec 25550 25258 25551
refl 25544
law 25553
subst 25547 25543 25266 25552 25554
spec 25550 25461 25551
subst 25542 25544 25267 25555 25556
refl 25539
law 25558
subst 25541 25534 25267 25557 25559
+ 1 25536
= 25537 25561
refl 25535
law 25563
subst 25562 52 1 3017 25564
subst 25538 25539 25470 25560 25565
spec 4877 25462 4879
subst 25533 25535 25470 25566 25567
refl 25530
law 25569
subst 25532 25524 25470 25568 25570
+ 1 25527
= 25528 25572
= 25526 1
* 51 25462
+ 4888 25575
* 51 25466
+ 4888 25577
= 25578 1
+ 51 25575
+ 51 25577
= 25581 246
= 25577 1
* 51 25461
+ 55 25584
* 51 25465
+ 247 25586
= 25587 1
+ 1 25584
+ 5 25586
= 25590 8
= 25586 1
* 51 25258
+ 55 25593
* 51 454
+ 247 25595
= 25596 1
+ 1 25593
+ 5 25595
= 25599 8
spec 56 25258 2635
refl 25598
law 25602
subst 25600 25593 25258 25601 25603
+ 1 25595
= 25596 25605
refl 25594
law 25607
subst 25606 55 1 22739 25608
subst 25597 25598 25461 25604 25609
spec 4912 1 4913
spec 4911 25258 25611
subst 25592 25594 25461 25610 25612
refl 25589
law 25614
subst 25591 25584 25461 25613 25615
+ 1 25586
= 25587 25617
refl 25585
law 25619
subst 25618 55 1 22739 25620
subst 25588 25589 25462 25616 25621
spec 4911 25461 25611
subst 25583 25585 25462 25622 25623
refl 25580
law 25625
subst 25582 25575 25462 25624 25626
+ 1 25577
= 25578 25628
refl 25576
law 25630
subst 25629 4888 51 4901 25631
subst 25579 25580 25463 25627 25632
spec 4908 25462 4914
subst 25574 25576 25463 25633 25634
refl 25525
law 25636
subst 25573 25523 25463 25635 25637
subst 25529 25530 25471 25571 25638
spec 3593 25463 4921
subst 25469 25525 25471 25639 25640
subst 25469 25471 25272 25522 25641
* 246 25274
* 3568 25277
= 25644 3591
= 25277 1
* 246 246
* 3568 3568
= 25648 1
+ 246 25461
spec 4850 25461 5991
* 1 246
+ 4906 25652
* 5 3568
+ 4856 25654
= 25655 1
+ 246 25652
+ 3568 25654
= 25658 4848
= 25654 1
+ 52 25258
+ 4868 454
+ 1 454
= 25662 25663
refl 25661
law 25665
subst 25664 52 1 3017 25666
spec 4877 1 4879
subst 25660 25661 25461 25667 25668
refl 25657
law 25670
subst 25659 25652 25461 25669 25671
+ 1 25654
= 25655 25673
= 4856 1
= 4889 1
+ 51 55
= 4892 246
refl 25677
law 25679
subst 25678 55 1 22739 25680
+ 1 247
= 4889 25682
refl 4907
law 25684
subst 25683 4888 51 4901 25685
subst 25676 25677 246 25681 25686
spec 4908 1 4914
subst 25675 4907 246 25687 25688
refl 25653
law 25690
subst 25674 4906 246 25689 25691
subst 25656 25657 25650 25672 25692
spec 3593 246 4921
subst 25649 25653 25650 25693 25694
subst 25649 25650 25463 25651 25695
* 246 208
* 3568 6
= 25698 3591
refl 25697
law 25700
subst 25699 208 246 2726 25701
* 1 6
= 25277 25703
refl 25274
law 25705
subst 25704 208 246 2726 25706
subst 25646 25697 25647 25702 25707
subst 25646 25647 25463 25696 25708
refl 25643
law 25710
subst 25645 25274 25463 25709 25711
* 1 25277
= 25278 25713
refl 25275
law 25715
subst 25714 208 246 2726 25716
subst 25460 25643 25464 25712 25717
subst 25460 25464 25272 25642 25718
refl 25276
law 25720
subst 25459 25275 25272 25719 25721
subst 25281 25441 25282 25458 25722
subst 25281 25282 25273 25440 25723
subst 25280 25276 25273 25724 25721
+ 51 25461
* 5938 25726
+ 51 25465
* 5940 25728
= 25729 1
+ 1 25470
+ 51 25731
+ 25726 25732
+ 5 25472
+ 51 25734
+ 25728 25735
= 25736 1
+ 25461 25732
+ 51 25738
+ 25465 25735
+ 51 25740
= 25741 246
= 25740 1
+ 25258 25732
+ 1 25744
+ 454 25735
+ 5 25746
= 25747 8
= 25746 1
+ 25258 25731
+ 51 25750
+ 454 25734
+ 51 25752
= 25753 246
= 25752 1
spec 25494 25470 25495
subst 25755 25488 25270 25499 25756
refl 25751
law 25758
subst 25754 25750 25270 25757 25759
spec 25330 25731 25337
subst 25749 25751 25298 25760 25761
refl 25745
law 25763
subst 25748 25744 25298 25762 25764
spec 25501 25732 25502
subst 25743 25745 25299 25765 25766
subst 25743 25299 25272 25300 25767
refl 25739
law 25769
subst 25742 25738 25272 25768 25770
+ 25728 1
+ 51 25500
= 25772 25773
spec 4851 25461 4852
spec 25774 25732 25775
subst 25737 25739 25273 25771 25776
* 51 25726
* 246 25726
+ 25778 25779
* 51 25728
* 3568 25728
+ 25781 25782
= 25783 1
+ 25726 25779
+ 25728 25782
= 25786 25772
= 25782 1
+ 1 25266
+ 25726 25789
+ 5 25283
+ 25728 25791
= 25792 1
+ 25461 25789
+ 51 25794
+ 25465 25791
+ 51 25796
= 25797 246
= 25796 1
+ 25258 25789
+ 1 25800
+ 454 25791
+ 5 25802
= 25803 8
spec 25494 25266 25495
refl 25801
law 25806
subst 25804 25800 25470 25805 25807
spec 25501 25789 25502
subst 25799 25801 25731 25808 25809
refl 25795
law 25811
subst 25798 25794 25731 25810 25812
spec 25774 25789 25775
subst 25793 25795 25732 25813 25814
* 1 25726
+ 25778 25816
* 5 25728
+ 25781 25818
= 25819 1
+ 25726 25816
+ 25728 25818
= 25822 25772
= 25818 1
+ 52 25543
+ 4868 25545
= 25826 1
+ 1 25543
+ 5 25545
= 25829 8
refl 25828
law 25831
subst 25830 25543 25266 25552 25832
+ 1 25545
= 25826 25834
refl 25825
law 25836
subst 25835 52 1 3017 25837
subst 25827 25828 25789 25833 25838
spec 4877 25461 4879
subst 25824 25825 25789 25839 25840
refl 25821
law 25842
subst 25823 25816 25789 25841 25843
+ 1 25818
= 25819 25845
= 25781 1
+ 4888 25584
+ 4888 25586
= 25849 1
+ 51 25584
+ 51 25586
= 25852 246
refl 25851
law 25854
subst 25853 25584 25461 25613 25855
= 25849 25617
refl 25848
law 25858
subst 25857 4888 51 4901 25859
subst 25850 25851 25726 25856 25860
spec 4908 25461 4914
subst 25847 25848 25726 25861 25862
refl 25817
law 25864
subst 25846 25778 25726 25863 25865
subst 25820 25821 25790 25844 25866
spec 3593 25726 4921
subst 25788 25817 25790 25867 25868
subst 25788 25790 25732 25815 25869
refl 25785
law 25871
subst 25787 25779 25732 25870 25872
+ 1 25782
= 25783 25874
refl 25780
law 25876
subst 25875 25778 25726 25863 25877
subst 25784 25785 25733 25873 25878
* 5940 1
+ 55 3591
= 25880 25881
spec 3594 246 3595
spec 25882 25726 25883
subst 25730 25780 25733 25879 25884
subst 25730 25733 25273 25777 25885
* 208 1
s 25887
* 5938 25888
* 5940 25263
= 25890 25880
= 25263 1
+ 25461 51
+ 25465 51
= 25894 1
+ 51 25258
+ 1 25896
spec 6046 25258 6048
+ 25258 51
+ 1 25899
+ 454 51
+ 5 25901
= 25902 8
= 25328 25663
spec 15 25258 2635
spec 25904 51 25905
refl 25900
law 25907
subst 25903 25899 25896 25906 25908
spec 25501 51 25502
subst 25895 25900 25897 25909 25910
subst 25895 25897 25726 25898 25911
s 25461
= 1 25894
+ 25461 0
s 25915
+ 25465 0
s 25917
= 25918 208
add0 25461
law 25920
refl 25916
law 25922
subst 25919 25915 25461 25921 25923
addS 25461 0
law 25925
subst 25895 25916 25913 25924 25926
refl 25893
law 25928
subst 25914 25893 25913 25927 25929
= 25263 208
= 25262 1
* 246 1
* 3568 5
= 25934 1
+ 55 25258
+ 247 454
= 25937 25663
refl 25936
law 25939
subst 25938 55 1 22739 25940
spec 3593 1 4921
subst 25935 25936 25461 25941 25942
= 25262 64
refl 25887
law 25945
subst 25944 208 246 2726 25946
subst 25932 25933 25461 25943 25947
refl 25888
law 25949
subst 25931 25887 25461 25948 25950
subst 25892 25913 25893 25930 25951
subst 25892 25893 25726 25912 25952
refl 25889
law 25954
subst 25891 25888 25726 25953 25955
* 1 25263
= 25264 25957
* 5928 25888
refl 25959
law 25960
subst 25958 5928 5938 6017 25961
subst 25265 25889 25727 25956 25962
subst 25265 25727 25273 25886 25963
subst 25265 25273 25276 25725 25964
subst 25261 208 5 12011 25965
mp 25254 25255 25966
intro 25967
mp 25251 2635 25968
intro 25969
gen 25970
mp 211 12004 25971
intro 25972
dne 25973
intro 25974
gen 25975
mp 462 25245 25976
intro 25977
spec 213 1 2635
mp 207 25979 10515
intro 25980
gen 25981
mp 453 25978 25982
intro 25983
imp 440 89
all 25985
= 20894 17
imp 25987 89
all 25988
imp 25989 89
imp 25990 89
imp 726 25991
imp 25992 89
imp 25993 89
all 25994
imp 25995 89
spec 430 5011 2635
spec 25996 17 25997
imp 734 89
all 25999
imp 26000 89
spec 25999 1 2635
imp 20901 734
* 496 1
+ 26004 5
= 26005 281
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
imp 18447 26010
imp 26011 89
imp 26012 18456
all 26013
= 433 629
imp 26015 89
all 26016
imp 26017 89
imp 26018 89
imp 271 26019
imp 26020 89
= 629 273
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
imp 271 26026
imp 26027 89
imp 26021 26028
all 26029
all 26030
spec 444 127 2635
spec 26031 17 26032
spec 26014 5 26033
spec 26003 1 26034
mp 440 26035 2635
mp 280 26002 26036
intro 26037
mp 26001 2635 26038
intro 26039
gen 26040
mp 25986 25998 26041
intro 26042
dne 26043
gen 26044
gen 26045
gen 26046
mp 451 25984 26047
intro 26048
mp 439 2635 21040
intro 26050
dne 26051
mp 271 2635 26052
mp 437 2635 2635
intro 26054
intro 26055
mp 439 2635 26056
intro 26057
dne 26058
spec 575 1 2635
= 1 21053
subst 26061 433 142 2635 21061
subst 10225 433 273 21062 26062
mp 274 26060 26063
intro 26064
mp 577 2635 26065
intro 26066
gen 26067
mp 436 26059 26068
intro 26069
dne 26070
mp 277 26053 26071
intro 26072
intro 26073
gen 26074
gen 26075
gen 26076
gen 26077
mp 445 26049 26078
intro 26079
= 419 183
imp 26081 89
all 26082
imp 26083 89
imp 26084 89
imp 417 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 429 26090
all 26091
= 12016 0
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
imp 12015 26097
imp 26098 89
imp 26099 89
all 26100
imp 26101 89
ind 429
+ 58 0
= 26104 0
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 350 26109
imp 26110 89
spec 26100 0 2635
mp 350 2635 24545
* 208 0
+ 26114 0
= 26115 0
spec 26106 0 2635
* 6 0
+ 26118 0
= 26119 1
mul0 208
law 26121
add0 26114
law 26123
subst 26120 26114 0 26122 26124
mp 26116 26117 26125
intro 26126
mp 26108 26113 26127
intro 26128
mp 26111 26112 26129
intro 26130
mp 26102 26103 26131
+ 681 5
= 26133 413
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
imp 9312 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
mp 423 2635 2635
intro 26144
intro 26145
mp 425 2635 26146
intro 26147
dne 26148
+ 21093 5
= 26150 671
imp 26151 89
all 26152
imp 26153 89
imp 26154 89
imp 12042 26155
imp 26156 89
imp 26157 89
all 26158
imp 26159 89
= 6 413
imp 26161 89
= 6390 671
imp 26163 89
all 26164
imp 26165 89
+ 681 183
= 26167 413
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 26166 26172
imp 26173 89
spec 26158 6 2635
imp 2695 89
imp 26176 6416
imp 6535 26177
spec 225 6 2635
spec 26178 413 26179
mp 20249 26180 2635
mp 26162 26181 2635
mp 26166 2635 26182
+ 418 6
= 26184 183
spec 26169 1 2635
+ 678 183
= 26187 1
s 419
s 21083
= 26190 208
refl 26189
law 26192
subst 26191 419 17 2635 26193
addS 418 5
law 26195
subst 26188 26189 183 26194 26196
mp 26185 26186 26197
intro 26198
mp 26171 26183 26199
intro 26200
mp 26174 26175 26201
intro 26202
mp 26160 2635 26203
intro 26204
+ 681 0
= 26206 413
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
imp 10172 26211
imp 26212 89
spec 26158 0 2635
spec 350 127 2635
mp 10172 2635 26215
* 413 208
+ 26217 0
= 26218 183
spec 26208 208 2635
+ 21503 0
= 26221 1
+ 418 413
= 21348 1
+ 64 1
+ 64 183
= 26225 26226
subst 3562 6 413 2635 2821
subst 12776 413 6 26228 12778
+ 58 6
refl 26230
law 26231
subst 26227 6 413 26229 26232
subst 26224 26184 183 26197 26233
mulS 413 1
law 26235
add0 26217
law 26237
subst 26222 26217 26223 26236 26238
subst 26222 26223 183 26234 26239
mp 26219 26220 26240
intro 26241
mp 26210 26216 26242
intro 26243
mp 26213 26214 26244
intro 26245
mp 26160 2635 26246
intro 26247
mp 26162 26205 26248
intro 26249
dne 26250
mp 26160 2635 26251
intro 26252
gen 26253
mp 422 26149 26254
intro 26255
dne 26256
intro 26257
mp 425 2635 21239
intro 26259
dne 26260
mp 417 26258 26261
mp 26143 2635 26262
intro 26263
gen 26264
mp 428 2635 26265
intro 26266
dne 26267
intro 26268
gen 26269
mp 26092 26132 26270
gen 26271
mp 431 26080 26272
intro 26273
= 8 413
imp 26275 89
all 26276
imp 26277 89
imp 26278 398
imp 359 26279
all 26280
imp 26281 402
imp 26282 89
imp 26283 89
imp 359 26284
imp 26285 89
imp 26286 89
all 26287
imp 26288 89
imp 410 26289
all 26290
imp 1510 398
imp 359 26292
all 26293
imp 26294 215
imp 26295 89
imp 26296 89
imp 359 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
ind 410
= 59 183
imp 26304 89
all 26305
imp 26306 89
imp 1510 26307
imp 359 26308
all 26309
imp 117 89
imp 26310 26311
imp 26312 89
imp 26313 89
imp 350 26314
imp 26315 89
spec 26300 208 2635
= 246 0
imp 26318 89
all 26319
imp 26320 89
spec 196 0 2635
spec 3376 1 3377
spec 3375 0 26323
mp 359 26324 2635
mp 1510 26325 2635
mp 26321 26322 26326
intro 26327
dne 26328
intro 26329
intro 26330
gen 26331
mp 26310 2635 26332
mp 117 26333 6544
intro 26334
mp 26313 26113 26335
intro 26336
mp 26316 26317 26337
intro 26338
mp 26302 26303 26339
= 8 671
imp 26341 89
all 26342
imp 26343 89
imp 26344 398
imp 359 26345
all 26346
imp 745 89
imp 26347 26348
imp 26349 89
imp 26350 89
imp 359 26351
imp 26352 89
imp 26353 89
all 26354
imp 26355 89
* 5 183
= 246 26357
imp 26358 89
all 26359
imp 26360 89
* 17 413
= 59 26362
imp 26363 89
all 26364
imp 26365 89
imp 26278 26366
imp 359 26367
all 26368
= 128 26357
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
imp 26369 26374
imp 26375 89
imp 26376 89
imp 26361 26377
imp 26378 89
spec 26354 25703 2635
spec 366 1 2635
spec 365 6 26381
mp 359 26382 2635
spec 350 5 2635
mp 10534 26383 26384
mp 26361 2635 26385
imp 3562 89
spec 8525 183 8527
imp 478 289
imp 359 26389
spec 26390 1 2635
mp 359 26391 2635
spec 381 17 9313
spec 224 183 15729
mp 26278 26394 2635
mp 26387 26395 2635
mp 417 26393 26396
mp 394 26392 26397
mp 398 26388 26398
mp 26366 2635 26399
intro 26400
= 64 26357
spec 26364 5 2635
= 4796 26362
subst 1163 1 183 2635 3416
* 1 413
= 418 26406
spec 66 183 2635
spec 26407 5 26408
subst 26404 183 1 26405 26409
mp 26402 26403 26410
intro 26411
mp 26366 2635 26412
intro 26413
mp 26387 26401 26414
intro 26415
dne 26416
intro 26417
intro 26418
gen 26419
mp 26369 2635 26420
= 8 26357
imp 26422 89
all 26423
imp 26424 89
spec 15396 25703 15401
mp 136 26426 2635
spec 389 1 2635
spec 388 6 26428
mp 10534 26429 26384
mp 26425 26427 26430
mp 26373 26421 26431
intro 26432
mp 26376 26386 26433
intro 26434
mp 26379 26380 26435
intro 26436
intro 26437
mp 136 2635 2635
intro 26439
intro 26440
mp 403 2635 26441
intro 26442
dne 26443
mp 136 26438 26444
intro 26445
mp 401 2635 2635
intro 26447
intro 26448
mp 403 2635 26449
intro 26450
dne 26451
mp 401 26446 26452
intro 26453
mp 404 2635 2635
intro 26455
intro 26456
mp 406 2635 26457
intro 26458
dne 26459
mp 404 26454 26460
intro 26461
mp 406 2635 20215
intro 26463
dne 26464
mp 359 26462 26465
intro 26466
mp 407 26467 2635
mp 26356 2635 26468
intro 26469
gen 26470
mp 409 2635 26471
intro 26472
dne 26473
intro 26474
gen 26475
mp 26291 26340 26476
gen 26477
mp 412 26274 26478
intro 26479
+ 2964 1
= 26481 69
imp 26482 89
all 26483
imp 26484 89
= 25 2964
imp 26486 89
all 26487
imp 26488 89
= 128 3053
imp 26490 89
all 26491
imp 26492 89
+ 3053 1
= 26494 5
imp 26495 89
all 26496
imp 26497 89
imp 26498 136
imp 26493 26499
spec 21735 4868 21736
spec 26500 59 26501
= 5 4868
spec 16605 4868 16606
= 1 2964
refl 4868
law 26506
subst 26505 4868 5 22259 26507
mp 26503 26504 26508
mp 26489 26502 26509
= 26494 163
imp 26511 89
all 26512
imp 26513 89
imp 359 26514
imp 9201 26515
= 162 1847
imp 26517 89
all 26518
imp 26519 89
imp 123 26520
imp 12659 26521
all 26522
= 9767 163
imp 26524 89
all 26525
imp 26526 89
imp 123 26527
imp 10220 26528
all 26529
all 26530
spec 172 5 2635
spec 26531 5 26532
spec 26523 51 26533
spec 26516 1 26534
mp 9197 26535 9219
mp 359 26536 2635
mp 26485 26510 26537
intro 26538
gen 26539
gen 26540
mp 390 26480 26541
intro 26542
+ 3604 1
= 26544 2707
imp 26545 89
all 26546
imp 26547 89
= 14265 18
imp 26549 89
all 26550
imp 26551 89
imp 26552 2650
all 26553
spec 181 5 2635
spec 26554 1 26555
spec 179 51 26556
= 184 2707
imp 26558 89
all 26559
imp 26560 89
= 26544 183
imp 26562 89
all 26563
imp 26564 89
+ 12239 1
= 26566 413
imp 26567 89
all 26568
imp 26569 89
= 26566 5
imp 26571 89
all 26572
imp 26573 89
imp 6535 26574
imp 26570 26575
+ 12241 1
= 26577 17
imp 26578 89
all 26579
imp 26580 89
= 26577 5
imp 26582 89
all 26583
imp 26584 89
imp 123 26585
imp 26581 26586
all 26587
spec 140 2707 2635
spec 26588 6 26589
spec 26576 2704 26590
= 2707 6
imp 3606 26574
spec 125 2707 2635
spec 26593 6 26594
subst 3562 6 3568 3621 2821
subst 3606 3568 6 26596 3603
mp 26592 26595 26597
mp 26565 26591 26598
= 7 2707
imp 26600 89
all 26601
imp 26602 89
imp 201 6535
imp 10233 26604
spec 12871 208 12872
spec 26605 2704 26606
mp 188 26607 2635
= 208 2704
spec 5409 2704 5410
subst 2708 2704 246 2706 2724
subst 2696 246 2704 26611 2726
mp 26609 26610 26612
mp 26603 26608 26613
mp 26561 26599 26614
mp 26548 26557 26615
intro 26616
gen 26617
gen 26618
mp 383 26543 26619
intro 26620
= 1849 463
imp 26622 89
all 26623
imp 26624 89
* 127 64
= 26626 69
spec 26623 64 2635
* 142 3547
= 26629 1
* 368 5
* 1847 17
= 26632 4796
refl 26631
law 26634
subst 26633 368 17 2635 26635
= 1 26632
spec 9128 5 9129
subst 26637 26631 26626 26638 26635
subst 26630 26631 69 26636 26639
mp 26627 26628 26640
intro 26641
mp 26625 2635 26642
intro 26643
gen 26644
mp 371 2635 26645
intro 26646
dne 26647
intro 26648
gen 26649
gen 26650
gen 26651
mp 380 26621 26652
intro 26653
+ 4888 1
= 26655 69
imp 26656 89
all 26657
imp 26658 89
= 246 4888
imp 26660 89
all 26661
imp 26662 89
= 26655 5
imp 26664 89
all 26665
imp 26666 89
imp 26667 359
imp 26663 26668
spec 3376 4888 3377
spec 26669 59 26670
= 51 4888
spec 16076 4888 16077
= 1 4888
refl 4888
law 26675
subst 26674 4888 51 4901 26676
mp 26672 26673 26677
mp 26663 26671 26678
= 26655 163
imp 26680 89
all 26681
imp 26682 89
imp 359 26683
imp 604 26684
= 21782 1847
imp 26686 89
all 26687
imp 26688 89
imp 123 26689
imp 474 26690
all 26691
spec 21797 5 21798
spec 26692 51 26693
spec 26685 1 26694
mp 355 26695 2635
mp 359 26696 2635
mp 26659 26679 26697
intro 26698
intro 26699
gen 26700
gen 26701
mp 367 26654 26702
intro 26703
gen 10540
mp 351 26704 26705
intro 26706
= 0 254
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 252 26712
imp 26713 89
= 0 304
imp 26715 89
all 26716
imp 26717 89
imp 26718 89
imp 302 26719
imp 26720 89
imp 2323 26721
= 0 318
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
imp 317 26727
imp 26728 89
imp 16029 26729
imp 26730 89
imp 26722 26731
imp 26732 89
imp 20273 26733
imp 265 26734
all 26735
all 26736
imp 26714 89
imp 26737 26738
imp 26739 89
imp 26740 89
imp 26714 26741
imp 26742 89
imp 26743 89
all 26744
imp 26745 89
spec 343 0 2635
* 51 0
s 26748
= 246 26749
imp 26750 89
all 26751
imp 26752 89
* 1 26749
+ 26754 0
= 0 26755
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
imp 26753 26760
imp 26761 89
* 183 0
s 26763
= 7 26764
imp 26765 89
all 26766
imp 26767 89
* 1 26764
+ 26769 5
= 0 26770
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
imp 26768 26775
imp 26776 89
* 296 0
s 26778
= 295 26779
imp 26780 89
all 26781
imp 26782 89
* 1 26779
+ 26784 6
= 0 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
imp 26783 26790
imp 26791 89
imp 897 26792
= 7 26779
imp 26794 89
all 26795
imp 26796 89
+ 26784 5
= 0 26798
imp 26799 89
all 26800
imp 26801 89
imp 26802 89
imp 26797 26803
imp 26804 89
imp 898 26805
imp 26806 89
imp 26793 26807
imp 26808 89
imp 26777 26809
imp 265 26810
all 26811
all 26812
imp 26762 89
imp 26813 26814
imp 26815 89
imp 26816 89
imp 26762 26817
imp 26818 89
spec 26744 0 2635
= 12262 26749
spec 26751 0 2635
= 12262 1
= 1 26749
= 26749 208
mul0 51
law 26826
refl 26749
law 26828
subst 26825 26748 0 26827 26829
subst 26824 26749 51 26830 26829
subst 26823 51 26749 26831 12266
mp 26821 26822 26832
intro 26833
mp 26753 2635 26834
* 0 26749
+ 26836 0
= 0 26837
spec 26757 0 2635
= 1 26837
= 26837 1
+ 0 0
add0 0
law 26843
= 26837 2710
= 26836 1
* 0 51
spec 49 51 2635
= 26836 48
refl 26836
law 26850
subst 26849 26749 51 26830 26851
subst 26846 26847 0 26848 26852
refl 26837
law 26854
subst 26845 26836 0 26853 26855
subst 26841 26842 0 26844 26856
subst 26840 26837 0 26857 26855
mp 26838 26839 26858
intro 26859
mp 26759 26835 26860
intro 26861
mp 26762 2635 26862
mp 26813 2635 20300
mp 26762 26864 26862
intro 26865
mp 26816 26863 26866
intro 26867
mp 26819 26820 26868
intro 26869
mp 26746 26747 26870
intro 26871
gen 26872
mp 346 26707 26873
intro 26874
imp 132 89
= 236 235
= 235 8978
imp 26878 9369
imp 18275 26879
= 8978 236
imp 26881 1958
imp 2650 26882
all 26883
spec 241 5 2635
spec 26884 17 26885
spec 26880 1 26886
imp 26348 478
spec 221 17 2635
spec 26888 5 26889
mp 26876 26890 2635
mp 490 26887 26891
subst 12555 235 236 2635 12591
mp 26877 26892 26893
subst 1696 5 17 26894 4630
mp 37 2635 26895
intro 26896
= 8978 235
imp 26898 17448
imp 147 26899
* 142 208
= 26901 236
imp 26902 9984
imp 14748 26903
all 26904
spec 241 17 2635
spec 26905 5 26906
spec 26900 1 26907
mp 132 26908 2635
mp 237 26909 2635
mp 37 2635 26910
intro 26911
mp 26876 26897 26912
intro 26913
dne 26914
intro 26915
gen 26916
gen 26917
gen 26918
mp 245 26875 26919
intro 26920
= 25703 0
= 142 143
= 1 12313
refl 9714
law 26925
subst 26924 9714 127 9716 26926
subst 26923 0 1 10513 26927
subst 14839 128 17 2635 26928
intro 26929
= 26225 0
= 4952 0
imp 26932 206
spec 233 64 2635
spec 26933 1 26934
+ 3547 5
= 26936 1
= 1 26357
mulS 1 5
law 26939
refl 25703
law 26941
subst 26938 25703 26225 26940 26942
subst 26937 25703 0 2635 26943
mp 26931 26935 26944
mp 206 26930 26945
intro 26946
+ 4795 25703
+ 4795 0
= 26948 26949
+ 1 26357
= 26951 2710
= 26357 0
imp 26952 26953
+ 1 26362
= 26955 13
= 26362 5
imp 26956 26957
all 26958
spec 46 25703 2635
spec 26959 0 26960
spec 26954 4795 26961
+ 12187 26357
= 26963 1
* 128 6
* 11772 183
= 26966 1
* 17 6
* 127 183
= 26969 1
+ 12187 0
= 1 26971
add0 4795
law 26973
refl 26949
law 26975
subst 26972 26949 4795 26974 26976
= 1 12187
refl 4795
law 26979
subst 26978 4795 26968 2635 26980
subst 26970 4795 26949 26977 26981
= 26966 4798
refl 26965
law 26984
subst 26983 128 17 2635 26985
subst 26967 26968 26949 26982 26986
+ 5612 127
+ 64 26988
+ 1 26989
= 1 26966
* 3574 3568
* 14504 3570
= 26993 1
+ 4815 26988
+ 4817 1
= 26996 4953
spec 22 64 6061
spec 26997 26988 26998
+ 4857 12558
* 142 3570
+ 4860 27001
= 27002 1
+ 4815 12558
+ 4817 27001
= 27005 26996
= 27001 1
spec 11018 5612 11019
+ 8566 161
= 27009 1
+ 142 161
= 27011 143
refl 12566
law 27013
subst 27012 163 5612 6026 27014
= 27009 25054
spec 53 127 2635
refl 12563
law 27018
subst 27016 3053 127 27017 27019
subst 27010 12566 13446 27015 27020
* 142 246
+ 8566 1849
= 27022 27023
spec 24845 51 24846
spec 27024 5 27025
subst 27007 12563 13446 27021 27026
subst 27007 13446 26988 27008 27027
refl 27004
law 27029
subst 27006 12558 26988 27028 27030
+ 1 27001
= 27002 27032
refl 27000
law 27034
subst 27033 4857 4815 4881 27035
subst 27003 27004 26995 27031 27036
* 14504 1
+ 59 1849
= 27038 27039
spec 79 127 22305
spec 27040 3568 27041
subst 26994 27000 26995 27037 27042
subst 26994 26995 26990 26999 27043
* 3574 6
* 14504 183
= 27046 27038
refl 27045
law 27048
subst 27047 6 3568 3621 27049
subst 26983 128 3574 14491 26985
subst 26967 27045 26992 27050 27051
subst 26967 26992 26990 27044 27052
subst 26991 26965 26990 27053 26985
+ 26988 4815
+ 2075 142
+ 27056 4817
= 27057 1
+ 64 127
+ 1 27059
+ 5612 27060
+ 3547 142
+ 5 27062
+ 2075 27063
= 27064 1
+ 5612 27059
+ 1 27066
+ 2075 27062
+ 5 27068
= 27069 8
+ 2075 4952
+ 3547 5953
= 27071 27072
spec 5968 64 5969
spec 27073 127 27074
refl 27067
law 27076
subst 27070 27066 26989 27075 27077
spec 5968 1 5969
spec 24071 27059 27079
subst 27065 27067 26990 27078 27080
+ 127 4815
+ 5612 27082
+ 142 4817
+ 2075 27084
= 27085 5953
= 27084 1
+ 127 64
+ 1 27088
+ 142 3547
+ 5 27090
= 27091 8
spec 11018 64 11019
refl 27089
law 27094
subst 27092 27088 27059 27093 27095
spec 14249 64 22615
subst 27087 27089 27060 27096 27097
refl 27083
law 27099
subst 27086 27082 27060 27098 27100
+ 27056 1
+ 2075 143
= 27102 27103
+ 1593 5
+ 27105 1
= 27106 5964
all 27107
spec 23 5612 2635
spec 27108 127 27109
spec 27104 4815 27110
subst 27058 27083 27061 27101 27111
subst 27058 27061 26990 27081 27112
+ 26988 25703
+ 27056 26357
= 27115 27102
= 26357 1
= 26357 59
subst 27118 6 3568 3621 26942
subst 27117 4857 4815 4881 27119
refl 27114
law 27121
subst 27116 25703 4815 27120 27122
= 26963 26951
= 12187 1
= 12187 1849
subst 27126 6 3568 3621 26980
subst 27125 12558 26988 27028 27127
refl 26948
law 27129
subst 27124 4795 26988 27128 27130
subst 26964 27114 27055 27123 27131
subst 26964 27055 26990 27113 27132
subst 26964 26990 26965 27054 27133
subst 26964 26965 26949 26987 27134
mp 26950 26962 27135
mp 26922 26947 27136
mp 17448 2635 27137
intro 27138
gen 27139
mp 131 2635 27140
intro 27141
dne 27142
intro 27143
intro 27144
gen 27145
gen 27146
gen 27147
mp 242 26921 27148
intro 27149
= 8107 0
= 208 0
imp 27151 27152
imp 232 27153
all 27154
= 2710 0
imp 27156 10494
ind 232
mp 27157 27158 10509
= 9 0
nz 8
law 27161
addS 5 1
law 27163
subst 8109 8107 9 27164 8113
subst 8106 8107 0 2635 27165
mp 27160 27162 27166
intro 27167
dne 27168
intro 27169
intro 27170
gen 27171
mp 27155 27159 27172
gen 27173
mp 234 27150 27174
intro 27175
spec 12871 1 12872
spec 6537 5 27177
spec 19021 1 19022
mp 123 27179 2635
mp 202 27180 2635
mp 201 27178 27181
mp 219 27182 2635
mp 20282 20283 27183
intro 27184
dne 27185
intro 27186
intro 27187
gen 27188
gen 27189
mp 230 27176 27190
intro 27191
mp 207 25979 2635
= 672 127
imp 27194 89
all 27195
imp 27196 89
spec 27195 1 2635
+ 671 5
= 27199 1
= 1 148
refl 150
law 27202
subst 27201 150 17 2635 27203
subst 1738 17 150 27204 4656
= 27199 143
+ 12231 1
+ 12282 5
= 27208 1
spec 12286 1 12287
subst 27209 14245 14483 14494 27210
= 27199 13
refl 775
law 27213
subst 27212 413 12231 12325 27214
subst 27200 27207 14483 27211 27215
subst 27200 14483 14480 14502 27216
subst 27206 208 5 12011 27217
subst 27200 150 17 27205 27218
mp 6528 27198 27219
intro 27220
mp 27197 2635 27221
intro 27222
gen 27223
mp 211 27193 27224
intro 27225
dne 27226
mp 6531 2635 27227
intro 27228
= 127 128
subst 27230 0 1 10513 13892
subst 9962 25 5 2635 27231
mp 37 2635 27232
intro 27233
dne 27234
mp 6531 2635 27235
intro 27236
mp 207 27229 27237
intro 27238
dne 27239
mp 6531 2635 27240
intro 27241
gen 27242
mp 122 2635 27243
intro 27244
dne 27245
intro 27246
intro 27247
gen 27248
gen 27249
mp 226 27192 27250
intro 27251
imp 201 89
= 8 183
imp 27254 89
all 27255
imp 27256 89
imp 27253 27257
all 27258
imp 221 27259
all 27260
imp 112 89
imp 27262 1510
all 27263
ind 221
mp 112 2635 10447
intro 27266
dne 27267
intro 27268
gen 27269
mp 27264 27265 27270
spec 189 17 6542
spec 26888 1 2635
mp 136 15593 2635
subst 10176 208 5 12011 27274
mp 6531 2635 27275
intro 27276
mp 402 27273 27277
mp 394 27272 27278
subst 26344 208 5 12011 27279
mp 9228 2635 27280
intro 27281
gen 27282
mp 211 27193 27283
intro 27284
dne 27285
mp 27257 2635 27286
intro 27287
spec 112 6 2635
subst 26278 0 1 10513 27289
mp 27257 2635 27290
intro 27291
mp 207 27288 27292
intro 27293
dne 27294
intro 27295
gen 27296
intro 27297
gen 27298
mp 27261 27271 27299
mp 222 27252 27300
intro 27301
imp 27152 89
= 6 208
imp 27304 89
all 27305
imp 27306 89
imp 27303 27307
imp 213 27308
all 27309
imp 10494 89
= 0 208
imp 27312 89
all 27313
imp 27314 89
imp 27311 27315
ind 213
mp 10494 2635 9341
intro 27318
dne 27319
intro 27320
mp 27316 27317 27321
spec 27305 1 2635
mp 17022 27323 17025
intro 27324
intro 27325
intro 27326
gen 27327
mp 27310 27322 27328
mp 214 27302 27329
intro 27330
mp 201 27178 2635
spec 124 5 16674
subst 1696 5 1 2635 4630
mp 1163 27333 27334
mp 219 27332 27335
mp 20282 20283 27336
intro 27337
intro 27338
gen 27339
gen 27340
mp 205 27331 27341
intro 27342
nz 1
law 27344
= 8107 2712
= 5009 2710
imp 27347 6435
+ 1 183
= 27349 13
= 183 5
imp 27350 27351
all 27352
spec 46 208 2635
spec 27353 0 27354
spec 27348 5 27355
subst 24552 5 2712 13896 2635
subst 8110 4941 7 24562 8115
subst 8110 7 2712 27357 27358
mp 27346 27356 27359
mp 27152 27345 27360
mp 89 2635 27361
intro 27362
gen 27363
mp 194 2635 27364
intro 27365
dne 27366
intro 27367
gen 27368
mp 197 27343 27369
intro 27370
spec 10231 1 2635
+ 413 5
= 27373 208
= 1 150
refl 25
law 27376
subst 27375 25 5 2635 27377
subst 1696 5 25 27378 4630
= 27373 1
+ 51 42
s 25
s 150
= 1 27383
= 27383 1
+ 42 51
+ 3557 51
= 27387 1
+ 1 3570
spec 6046 17 6048
+ 1 3604
+ 5 12239
= 27392 8
refl 27391
law 27394
subst 27393 3604 3570 14220 27395
+ 3557 1
= 27397 4835
spec 22 17 6061
spec 27398 51 27399
subst 27388 27391 27389 27396 27400
subst 27388 27389 27381 27390 27401
s 42
= 1 27387
+ 42 0
s 27405
+ 3557 0
s 27407
= 27408 208
add0 42
law 27410
refl 27406
law 27412
subst 27409 27405 42 27411 27413
addS 42 0
law 27415
subst 27388 27406 27403 27414 27416
refl 27386
law 27418
subst 27404 27386 27403 27417 27419
= 27383 208
refl 27382
law 27422
subst 27421 25 42 11428 27423
subst 27385 27403 27386 27420 27424
subst 27385 27386 27381 27402 27425
subst 27384 27382 27381 27426 27423
+ 12231 5
= 27428 1
+ 51 150
= 27430 246
refl 4846
law 27432
subst 27431 25 42 11428 27433
= 27207 14245
spec 4851 17 4852
spec 27435 1 27436
subst 27429 4846 27381 27434 27437
= 27373 13
refl 184
law 27440
subst 27439 183 3570 14233 27441
subst 27380 4845 27381 27438 27442
subst 27380 27381 27382 27427 27443
subst 27374 25 5 27379 27444
mp 185 27372 27445
intro 27446
mp 10233 2635 27447
intro 27448
gen 27449
mp 122 2635 27450
intro 27451
dne 27452
intro 27453
gen 27454
gen 27455
mp 191 27371 27456
intro 27457
spec 145 1 2635
+ 128 5
= 27460 18
= 14265 128
= 11772 127
imp 27462 27463
= 19772 8
= 16387 5
imp 27465 27466
all 27467
spec 40 128 2635
spec 27468 17 27469
spec 27464 5 27470
+ 11772 17
= 27472 1
+ 1 3557
+ 148 5
= 1 27475
= 27475 1
+ 11691 5
= 27478 1
+ 5 3574
spec 32 127 4839
+ 17 11772
= 27482 25
refl 4835
law 27484
subst 27483 128 3574 14491 27485
+ 11691 1
+ 17 143
= 27487 27488
spec 22144 127 22145
spec 27489 1 27490
subst 27479 4835 27480 27486 27491
subst 27479 27480 27474 27481 27492
= 27475 13
refl 174
law 27495
subst 27494 150 3557 11716 27496
subst 27477 27397 27474 27493 27497
subst 27476 174 27474 27498 27496
+ 3574 5
+ 14504 17
= 27501 1
+ 1 150
+ 5 148
= 27504 8
refl 27503
law 27506
subst 27505 150 3557 11716 27507
spec 14516 5 14517
subst 27502 27503 27474 27508 27509
= 27472 42
refl 27460
law 27512
subst 27511 128 3574 14491 27513
subst 27473 27500 27474 27510 27514
subst 27473 27474 174 27499 27515
subst 27473 174 18 2635 27516
mp 27461 27471 27517
mp 129 27459 27518
intro 27519
mp 147 2635 27520
intro 27521
gen 27522
mp 177 2635 27523
intro 27524
dne 27525
intro 27526
gen 27527
gen 27528
gen 27529
mp 182 27458 27530
intro 27531
+ 3663 1
= 27533 161
imp 27534 89
all 27535
imp 27536 89
+ 3884 1
= 27538 3663
imp 27539 89
all 27540
imp 27541 89
+ 5612 1849
+ 3663 27543
= 27544 161
spec 27540 27543 2635
+ 2075 64
+ 3884 27547
= 27548 3559
= 1 12392
refl 586
law 27551
subst 27550 586 142 2635 27552
subst 3088 142 586 27553 3565
* 12392 5
+ 2075 27555
+ 3884 27556
* 12392 1
= 27557 27558
= 1 11772
subst 27560 128 17 2635 14337
subst 1738 17 128 27561 4656
= 27557 1
+ 5612 1593
+ 8997 27564
+ 64 27565
* 586 128
* 12392 11772
= 1 27568
= 27568 1
+ 5 479
* 27571 3574
+ 17 281
* 27573 14504
= 27574 1
+ 64 5612
+ 8997 1593
+ 27576 27577
+ 3547 2075
+ 11146 8072
+ 27579 27580
= 27581 1
+ 5612 27577
+ 64 27583
+ 2075 27580
+ 3547 27585
= 27586 4952
+ 2075 22115
+ 11146 5953
= 27588 27589
spec 5968 8997 5969
spec 27590 1593 27591
refl 27584
law 27593
subst 27587 27583 27565 27592 27594
+ 27579 1
= 27596 27072
spec 4997 5612 4998
spec 27597 27577 27598
subst 27582 27584 27566 27595 27599
* 5 3574
* 479 3574
+ 27601 27602
* 17 14504
* 281 14504
+ 27604 27605
= 27606 1
+ 27576 27602
+ 27579 27605
= 27609 27596
= 27605 1
+ 1816 3663
+ 3770 3884
= 27613 1
+ 8997 3663
+ 11146 3884
= 27616 22115
spec 22676 127 22677
refl 27615
law 27619
subst 27617 3663 1593 27618 27620
+ 1 3884
= 27613 27622
refl 27612
law 27624
subst 27623 1816 8997 22678 27625
subst 27614 27615 27577 27621 27626
spec 15016 1 15017
spec 15096 127 27628
subst 27611 27612 27577 27627 27629
refl 27608
law 27631
subst 27610 27602 27577 27630 27632
+ 1 27605
= 27606 27634
= 27604 1
+ 59 5612
+ 69 2075
= 27638 5954
refl 27637
law 27640
subst 27639 59 64 24122 27641
spec 22250 1 22251
spec 72 127 27643
subst 27636 27637 27576 27642 27644
refl 27603
law 27646
subst 27635 27601 27576 27645 27647
subst 27607 27608 27578 27633 27648
* 27573 1
+ 70 3191
= 27650 27651
* 150 1
+ 368 59
= 27653 27654
all 27655
spec 80 5 2635
spec 27656 479 27657
spec 27652 3574 27658
subst 27575 27603 27578 27649 27659
subst 27575 27578 27566 27600 27660
* 27571 128
* 27573 11772
= 27663 27650
refl 27662
law 27665
subst 27664 128 3574 14491 27666
* 1 11772
= 27568 27668
spec 11497 5 11498
refl 27567
law 27671
subst 27669 586 27571 27670 27672
subst 27570 27662 27572 27667 27673
subst 27570 27572 27566 27661 27674
subst 27569 27567 27566 27675 27672
+ 8997 5612
+ 64 27677
+ 1593 27678
+ 11146 2075
+ 3547 27680
+ 8072 27681
= 27682 1
+ 1593 27677
+ 64 27684
+ 8072 27680
+ 3547 27686
= 27687 4952
= 27686 1
+ 1593 5612
+ 8997 27690
+ 8072 2075
+ 11146 27692
= 27693 22115
+ 8072 1
+ 1 8072
= 27695 27696
spec 15 1593 2635
spec 27697 5612 27698
refl 27691
law 27700
subst 27694 27690 27564 27699 27701
+ 8072 22115
+ 11146 27695
= 27703 27704
+ 1582 8
+ 1582 1
+ 5 27707
= 27706 27708
all 27709
spec 34 1593 2635
spec 27710 8997 27711
spec 27705 5612 27712
subst 27689 27691 27565 27702 27713
refl 27685
law 27715
subst 27688 27684 27565 27714 27716
+ 8072 4952
+ 3547 27695
= 27718 27719
spec 27710 64 27711
spec 27720 27677 27721
subst 27683 27685 27566 27717 27722
* 586 1
+ 5612 27724
+ 1593 27725
+ 8072 27556
= 27727 27695
= 27556 1
+ 64 8997
+ 5612 27730
+ 3547 11146
+ 2075 27732
= 27733 1
+ 5612 8997
+ 64 27735
+ 2075 11146
+ 3547 27737
= 27738 4952
spec 5955 8997 5956
refl 27736
law 27741
subst 27739 27735 27677 27740 27742
spec 27073 8997 27074
subst 27734 27736 27678 27743 27744
= 27556 5953
= 27555 1
* 27571 1
* 27573 5
= 27749 1
+ 59 1816
+ 69 3770
= 27752 1
+ 64 1816
+ 3547 3770
= 27755 4952
refl 27754
law 27757
subst 27756 1816 8997 22678 27758
= 27752 14985
refl 27751
law 27761
subst 27760 59 64 24122 27762
subst 27753 27754 27730 27759 27763
spec 27652 1 27658
subst 27750 27751 27730 27764 27765
= 27555 64
refl 27724
law 27768
subst 27767 586 27571 27670 27769
subst 27747 27748 27730 27766 27770
refl 27725
law 27772
subst 27746 27724 27730 27771 27773
subst 27729 27731 27678 27745 27774
refl 27726
law 27776
subst 27728 27725 27678 27775 27777
+ 1 27556
= 27557 27779
+ 3663 27725
refl 27781
law 27782
subst 27780 3663 1593 27618 27783
subst 27563 27726 27679 27778 27784
subst 27563 27679 27566 27723 27785
subst 27563 27566 27567 27676 27786
subst 27559 128 17 27562 27787
subst 27549 586 142 27554 27788
mp 27545 27546 27789
intro 27790
mp 27542 2635 27791
intro 27792
gen 27793
mp 131 2635 27794
intro 27795
dne 27796
mp 27537 2635 27797
intro 27798
gen 27799
mp 146 2635 27800
intro 27801
dne 27802
intro 27803
intro 27804
gen 27805
gen 27806
gen 27807
gen 27808
mp 173 27532 27809
intro 27810
+ 1549 1
= 27812 148
imp 27813 89
all 27814
imp 27815 89
+ 1196 1
= 27817 1549
imp 27818 89
all 27819
imp 27820 89
+ 1549 8
= 27822 148
spec 27819 8 2635
+ 1196 18
= 27825 3574
= 27825 12393
= 27825 1
+ 5 14240
+ 1 27829
+ 586 128
+ 12392 11772
= 1 27832
= 27832 1
+ 27571 3574
+ 27573 14504
= 27836 1
+ 1 14240
+ 5 27838
spec 32 14240 4839
+ 479 3574
+ 5 27841
+ 281 14504
+ 17 27843
= 27844 25
= 27843 1
+ 1 1549
+ 5 1196
= 27848 8
spec 11497 127 11498
refl 27847
law 27851
subst 27849 1549 14240 27850 27852
+ 629 8
+ 5 11625
= 27854 27855
all 27856
spec 34 479 2635
spec 27857 1 27858
spec 11385 127 27859
subst 27846 27847 27838 27853 27860
refl 27842
law 27862
subst 27845 27841 27838 27861 27863
+ 27573 1
+ 17 6408
= 27865 27866
spec 22144 479 22145
spec 27867 3574 27868
subst 27837 27842 27839 27864 27869
subst 27837 27839 27830 27840 27870
+ 27571 128
+ 27573 11772
= 27873 27865
refl 27872
law 27875
subst 27874 128 3574 14491 27876
+ 1 11772
= 27832 27878
refl 27831
law 27880
subst 27879 586 27571 27670 27881
subst 27834 27872 27835 27877 27882
subst 27834 27835 27830 27871 27883
subst 27833 27831 27830 27884 27881
+ 14240 13
+ 142 281
+ 27887 3979
= 27888 1
+ 1 27571
+ 127 27890
+ 5 27573
+ 142 27892
= 27893 1
+ 127 27571
+ 1 27895
+ 142 27573
+ 5 27897
= 27898 8
+ 142 25
= 27900 27488
spec 12254 5 12255
spec 27901 479 27902
refl 27896
law 27904
subst 27899 27895 27829 27903 27905
spec 14249 27571 22615
subst 27894 27896 27830 27906 27907
+ 479 13
+ 127 27909
+ 281 3979
+ 142 27911
= 27912 143
= 27911 1
+ 1 586
+ 5 12392
= 27916 8
refl 27915
law 27918
subst 27917 586 27571 27670 27919
spec 11385 5 27859
subst 27914 27915 27890 27920 27921
refl 27910
law 27923
subst 27913 27909 27890 27922 27924
+ 27887 1
+ 142 6408
= 27926 27927
= 14740 12251
all 27929
spec 23 127 2635
spec 27930 479 27931
spec 27928 13 27932
subst 27889 27910 27891 27925 27933
subst 27889 27891 27830 27908 27934
+ 14240 8
+ 27887 18
= 27937 27926
refl 27936
law 27939
subst 27938 8 13 4979 27940
+ 1 18
= 27825 27942
refl 27822
law 27944
subst 27943 1549 14240 27850 27945
subst 27828 27936 27886 27941 27946
subst 27828 27886 27830 27935 27947
subst 27828 27830 27831 27885 27948
subst 27827 128 17 27562 27949
subst 27826 586 142 27554 27950
mp 27823 27824 27951
intro 27952
mp 27821 2635 27953
intro 27954
gen 27955
mp 131 2635 27956
intro 27957
dne 27958
mp 27816 2635 27959
intro 27960
gen 27961
mp 146 2635 27962
intro 27963
dne 27964
intro 27965
intro 27966
gen 27967
gen 27968
gen 27969
gen 27970
mp 160 27811 27971
intro 27972
= 14247 17
spec 10218 8 2635
+ 479 18
= 27976 1
= 27976 13
= 1 16387
subst 27979 11772 127 2635 19900
subst 2566 127 11772 27980 4801
+ 1 14504
+ 16387 5
= 1 27983
= 27983 1
+ 20063 5
= 27986 1
+ 5 10341
spec 32 142 4839
+ 17 586
= 27990 25
spec 11138 1 11139
refl 14248
law 27993
subst 27991 143 10341 27992 27994
+ 20063 1
+ 17 2804
= 27996 27997
spec 22144 142 22145
spec 27998 1 27999
subst 27987 14248 27988 27995 28000
subst 27987 27988 27982 27989 28001
= 27983 13
spec 11138 5 11139
refl 14265
law 28005
subst 28003 11772 14504 28004 28006
subst 27985 14515 27982 28002 28007
subst 27984 14265 27982 28008 28006
+ 142 13
+ 479 3979
= 28011 1
+ 5 16387
= 28013 8
refl 27878
law 28015
subst 28014 11772 14504 28004 28016
spec 11386 1 11387
spec 12253 5 28018
subst 28012 27878 27982 28017 28019
= 27976 2804
refl 14247
law 28022
subst 28021 8 13 4979 28023
subst 27977 28010 27982 28020 28024
subst 27977 27982 14265 28009 28025
subst 27978 11772 127 27981 28026
subst 27977 128 17 27562 28027
mp 27974 27975 28028
intro 28029
mp 10220 2635 28030
intro 28031
gen 28032
mp 131 2635 28033
intro 28034
dne 28035
mp 2650 2635 28036
intro 28037
gen 28038
mp 131 2635 28039
intro 28040
dne 28041
intro 28042
intro 28043
gen 28044
gen 28045
gen 28046
mp 141 27973 28047
intro 28048
spec 121 0 2635
= 3607 1
subst 28051 5 1 2635 3611
mp 18307 28050 28052
intro 28053
intro 28054
gen 28055
gen 28056
mp 126 28049 28057
intro 28058
= 2704 208
spec 115 51 2635
subst 1161 208 246 2726 17025
subst 2709 246 208 28062 2706
mp 28060 28061 28063
intro 28064
gen 28065
mp 118 28059 28066
intro 28067
spec 110 1 2635
mp 3 28069 4632
intro 28070
gen 28071
mp 113 28068 28072
intro 28073
= 2710 1
spec 105 0 2635
mp 28075 28076 2716
intro 28077
gen 28078
mp 108 28074 28079
intro 28080
* 1 0
= 28082 0
spec 100 0 2635
mul0 1
law 28085
mp 28083 28084 28086
intro 28087
gen 28088
mp 103 28081 28089
intro 28090
spec 95 1 2635
mp 56 28092 22739
intro 28093
gen 28094
mp 98 28091 28095
intro 28096
spec 90 51 2635
mp 53 28098 3017
intro 28099
gen 28100
mp 93 28097 28101
intro 28102
* 69 208
* 17 236
= 28104 28105
imp 84 28106
all 28107
* 59 0
* 5 28082
= 28109 28110
ind 84
* 69 0
= 28113 1
= 4575 70
= 1 4574
refl 28082
law 28117
subst 28116 28082 0 28086 28118
subst 28115 0 28082 28119 4580
subst 4649 4574 28110 28120 4581
mul0 59
law 28122
subst 28114 0 28110 28121 28123
mp 28111 28112 28124
* 463 6
= 28126 1
+ 82 69
* 463 5
+ 28129 463
= 28130 1
+ 83 69
+ 25187 463
= 28133 1
+ 59 5
* 17 28135
+ 69 17
* 127 28137
= 28138 368
= 1 26968
mulS 5 1
law 28141
refl 236
law 28143
subst 28140 236 28135 28142 28144
refl 28136
law 28146
subst 28139 28135 236 28145 28147
= 1 28138
* 127 1723
+ 25187 368
= 28150 28151
spec 12583 59 12584
spec 28152 5 28153
subst 28149 28136 28132 28154 28147
subst 28134 28136 28105 28148 28155
= 28130 24369
refl 28128
law 28158
subst 28157 82 83 2635 28159
subst 28131 28132 28105 28156 28160
mulS 69 1
law 28162
subst 28127 28128 28105 28161 28163
intro 28164
gen 28165
mp 28108 28125 28166
gen 28167
gen 28168
mp 87 28103 28169
intro 28170
* 1225 5
= 28172 1
* 1 18
* 5 1225
= 28175 1
+ 4796 64
+ 5612 3547
= 28178 1
+ 70 64
+ 163 3547
= 28181 9664
spec 66 1 2635
spec 65 5 28183
refl 28180
law 28185
subst 28182 64 59 28184 28186
= 28178 4870
spec 65 17 28183
refl 28177
law 28190
subst 28188 4796 70 28189 28191
subst 28179 28180 77 28187 28192
* 5 128
+ 5612 59
= 28194 28195
spec 73 17 4878
spec 28196 5 28197
subst 28176 28177 77 28193 28198
* 1225 1
* 1 1225
= 28200 28201
spec 66 18 2635
spec 28202 1 28203
subst 28173 28174 77 28199 28204
gen 28205
gen 28206
gen 28207
mp 81 28171 28208
intro 28209
* 17 8107
+ 69 235
= 28211 28212
imp 72 28213
all 28214
* 5 2710
+ 59 4574
= 28216 28217
ind 72
* 17 2712
= 28220 1
= 69 1
+ 59 0
+ 69 0
= 28224 1723
refl 28223
law 28226
subst 28225 0 4574 4581 28227
= 1 28224
add0 59
law 28230
subst 28229 28223 59 28231 28227
subst 28222 28223 28217 28228 28232
= 28220 70
refl 28216
law 28235
subst 28234 2710 1 2716 28236
subst 28221 59 28217 28233 28237
mp 28218 28219 28238
* 127 8108
= 28240 1
* 17 9
* 127 8095
= 28243 1
+ 68 17
* 127 18
+ 28246 127
= 28247 1
+ 71 17
+ 463 163
+ 28250 127
= 28251 1
+ 69 12369
+ 463 12334
= 28254 1912
mulS 17 1
law 28256
subst 12555 235 12369 28257 12591
refl 28253
law 28259
subst 28255 12369 235 28258 28260
+ 28250 1
+ 463 9664
= 28262 28263
+ 9965 1
+ 1943 8
= 28265 28266
all 28267
spec 23 69 2635
spec 28268 70 28269
spec 28264 17 28270
subst 28252 28253 28212 28261 28271
= 28247 3574
refl 28245
law 28274
subst 28273 68 71 2635 28275
subst 28248 28249 28212 28272 28276
mulS 17 8
law 28278
subst 28244 28245 28212 28277 28279
= 28240 368
refl 28211
law 28282
subst 28281 8107 9 27164 28283
subst 28241 28242 28212 28280 28284
intro 28285
gen 28286
mp 28215 28239 28287
gen 28288
gen 28289
mp 75 28210 28290
intro 28291
= 236 5011
imp 65 28293
all 28294
= 28082 48
ind 65
= 4574 1
subst 28298 0 48 13414 28086
mp 28296 28297 28299
= 26968 1
= 28137 1
spec 62 1 2635
spec 61 5 28303
subst 13508 5011 4805 28304 5025
= 28137 42
refl 28135
law 28307
subst 28306 59 64 2635 28308
subst 28302 4805 5011 28305 28309
subst 28301 28135 5011 28310 28142
intro 28311
gen 28312
mp 28295 28300 28313
gen 28314
mp 67 28292 28315
intro 28316
* 6 208
+ 236 208
= 28318 28319
imp 61 28320
all 28321
+ 28082 0
= 26114 28323
ind 61
= 26118 1
+ 4574 0
= 1 28327
add0 28082
law 28329
refl 28323
law 28331
subst 28328 28323 28082 28330 28332
subst 4649 28082 28323 28333 28119
subst 28326 0 28323 28334 26122
mp 28324 28325 28335
* 183 6
= 28337 1
+ 10246 183
= 28339 1
+ 60 6
+ 69 5
+ 28342 183
= 28343 1
+ 60 5
s 28345
+ 28342 17
s 28347
= 28348 1
+ 28135 1
s 28350
+ 28137 5
s 28352
= 28353 1
+ 28135 208
+ 28137 6
= 28356 5009
refl 28355
law 28358
subst 28357 28135 236 28145 28359
= 1 28356
addS 28135 1
law 28362
subst 28361 28355 28351 28363 28359
subst 28354 28355 28319 28360 28364
= 28348 208
+ 28342 1
+ 1723 5
= 28367 28368
+ 556 1
+ 1912 5
= 28370 28371
all 28372
spec 29 59 2635
spec 28373 1 28374
spec 28369 5 28375
refl 28346
law 28377
subst 28366 28345 28350 28376 28378
subst 28349 28351 28319 28365 28379
addS 60 5
law 28381
subst 28344 28346 28319 28380 28382
= 28339 27349
subst 28384 58 60 2635 26232
subst 28340 28341 28319 28383 28385
mulS 6 1
law 28387
subst 28338 26230 28319 28386 28388
intro 28389
gen 28390
mp 28322 28336 28391
gen 28392
mp 63 28317 28393
intro 28394
* 51 208
= 28396 208
imp 56 28397
all 28398
= 26748 0
ind 56
mp 28400 28401 26827
* 51 6
= 28403 1
+ 55 51
+ 247 51
= 28406 1
+ 55 0
s 28408
+ 247 0
s 28410
= 28411 1
s 55
= 248 208
refl 28413
law 28415
subst 28414 55 1 2635 28416
= 28411 208
add0 55
law 28419
refl 28409
law 28421
subst 28418 28408 55 28420 28422
subst 28412 28413 208 28417 28423
addS 55 0
law 28425
subst 28407 28409 208 28424 28426
mulS 51 1
law 28428
subst 28404 28405 208 28427 28429
intro 28430
gen 28431
mp 28399 28402 28432
mp 57 28395 28433
intro 28434
= 4868 1
+ 28082 1
+ 4574 5
= 28438 1
= 28438 13
refl 28437
law 28441
subst 28440 28082 0 28086 28442
subst 28439 2 1 4632 28443
mulS 1 0
law 28445
subst 28436 28437 1 28444 28446
gen 28447
mp 54 28435 28448
intro 28449
* 0 208
= 28451 0
imp 49 28452
all 28453
* 0 0
= 28455 0
ind 49
mul0 0
law 28458
mp 28456 28457 28459
* 0 6
= 28461 1
+ 48 0
+ 9914 0
= 28464 1
add0 48
law 28466
subst 28465 48 0 2635 28467
mulS 0 1
law 28469
subst 28462 28463 0 28468 28470
intro 28471
gen 28472
mp 28454 28460 28473
mp 50 28450 28474
intro 28475
= 128 25
imp 28477 17448
= 143 8
imp 28479 9984
all 28480
spec 40 17 2635
spec 28481 5 28482
spec 28478 1 28483
= 150 1
spec 14 5 2705
subst 3558 13 8 28486 2635
subst 28485 42 8 28487 11428
mp 36 28484 28488
intro 28489
gen 28490
gen 28491
gen 28492
mp 47 28476 28493
intro 28494
+ 17 208
= 28496 8107
imp 28497 37
imp 38 28498
all 28499
= 2712 2710
imp 28501 119
ind 38
subst 28051 2710 1 2716 2635
subst 1959 2712 1 28504 13896
intro 28505
mp 28502 28503 28506
= 27382 9
inj 25 8
law 28509
+ 127 6
= 28511 1
subst 28512 8107 9 27164 2635
= 1 28511
addS 17 1
law 28515
refl 28496
law 28517
subst 28514 28496 27382 28516 28518
subst 27385 28496 9 28513 28519
mp 28508 28510 28520
mp 36 2635 28521
intro 28522
intro 28523
gen 28524
mp 28500 28507 28525
gen 28526
gen 28527
mp 41 28495 28528
intro 28529
+ 127 18
= 28531 1
+ 1225 5
= 28533 1
+ 14792 1
= 28535 22869
spec 22144 17 22145
spec 28536 1 28537
= 28533 13
spec 3575 5 3576
refl 19
law 28541
subst 28539 18 3979 28540 28542
subst 28534 7148 31 28538 28543
= 1 28533
+ 1225 1
= 28546 22868
spec 14267 5 14268
spec 28547 1 28548
subst 28545 19 20 28549 28542
subst 28532 19 31 28544 28550
gen 28551
gen 28552
gen 28553
mp 35 28530 28554
intro 28555
+ 17 13
+ 150 17
= 1 28558
spec 14267 1 14268
spec 22143 5 28560
refl 26
law 28562
subst 28559 26 28557 28561 28563
= 28531 128
refl 20
law 28566
subst 28565 8 13 4979 28567
subst 28532 28557 26 28564 28568
subst 28534 20 26 28569 28549
gen 28570
gen 28571
gen 28572
mp 30 28556 28573
intro 28574
+ 18 208
+ 17 8107
= 28576 28577
imp 21 28578
all 28579
+ 8 0
+ 5 2710
= 28581 28582
ind 21
+ 18 0
= 28585 1
refl 2710
law 28587
subst 16673 2710 1 2716 28588
subst 7866 1 2710 28589 4635
add0 8
law 28591
subst 28586 8 28582 28590 28592
mp 28583 28584 28593
+ 1225 6
= 28595 1
s 19
s 28533
= 28598 1
s 20
s 28531
= 28601 1
+ 17 9
+ 127 8095
= 28604 128
refl 28603
law 28606
subst 28605 9 8107 27165 28607
= 1 28604
addS 17 8
law 28610
subst 28609 28603 28600 28611 28607
subst 28602 28603 28577 28608 28612
= 28598 208
refl 28597
law 28615
subst 28614 19 20 2635 28616
subst 28599 28600 28577 28613 28617
addS 18 1
law 28619
subst 28596 28597 28577 28618 28620
intro 28621
gen 28622
mp 28580 28594 28623
gen 28624
gen 28625
mp 24 28575 28626
intro 28627
= 8107 7125
imp 14 28629
all 28630
= 2710 2
ind 14
= 1 12881
refl 2
law 28635
subst 28634 2 1 4632 28636
subst 18307 1 2 28637 2716
mp 28632 28633 28638
spec 11 1 2635
spec 10 5 28640
subst 7127 7125 7067 28641 7133
subst 8117 8 13 2635 8119
subst 8106 7067 7125 28642 28643
subst 8110 9 7125 28644 27164
intro 28645
gen 28646
mp 28631 28639 28647
gen 28648
mp 16 28628 28649
intro 28650
+ 6 208
s 8107
= 28652 28653
imp 10 28654
all 28655
+ 208 0
= 28657 2711
ind 10
+ 6 0
= 28660 1
subst 27304 1 2710 28589 17025
add0 208
law 28663
subst 28661 208 2711 28662 28664
mp 28658 28659 28665
+ 183 6
= 28667 1
s 7
s 24550
= 28670 1
s 9
s 8095
= 28673 208
refl 28672
law 28675
subst 28674 9 8107 27165 28676
= 28670 208
refl 28669
law 28679
subst 28678 7 9 2635 28680
subst 28671 28672 28653 28677 28681
addS 6 1
law 28683
subst 28668 28669 28653 28682 28684
intro 28685
gen 28686
mp 28656 28666 28687
gen 28688
mp 12 28651 28689
intro 28690
+ 0 208
= 28692 208
imp 3 28693
all 28694
= 26842 0
ind 3
mp 28696 28697 26844
+ 0 6
= 28699 1
subst 13223 2 1 2635 13225
addS 0 1
law 28702
subst 28700 12905 208 28701 28703
intro 28704
gen 28705
mp 28695 28698 28706
mp 4 28691 28707"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 15
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 15 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 6 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (n1 = n2))))) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (n1 = n2)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (((∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0))) → (n1 = n2))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0))) → (n1 = n2))))))))) :=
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
