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
  peanis_table% "v n6
v n0
* 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n7
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n9
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
z
s 38
+ 39 1
* 39 14
s 41
= 40 42
imp 43 5
all 44
imp 45 5
v n2
* 1 42
+ 48 38
= 47 49
imp 50 5
all 51
imp 52 5
imp 53 5
imp 46 54
imp 55 5
s 47
+ 57 1
v n10
= 58 59
imp 60 5
all 61
imp 62 5
s 14
+ 64 1
v n3
* 57 66
s 67
= 65 68
imp 69 5
all 70
imp 71 5
v n4
* 1 68
+ 74 14
= 73 75
imp 76 5
all 77
imp 78 5
imp 79 5
imp 72 80
imp 81 5
v n11
= 15 83
imp 84 5
all 85
imp 86 5
= 15 66
imp 88 5
all 89
imp 90 5
= 1 39
imp 91 92
imp 87 93
all 94
s 64
+ 96 1
s 57
* 98 66
s 99
= 97 100
imp 101 5
all 102
imp 103 5
* 1 100
+ 105 64
= 73 106
imp 107 5
all 108
imp 109 5
imp 110 5
imp 104 111
imp 112 5
imp 95 113
imp 95 5
= 65 100
imp 116 5
all 117
imp 118 5
+ 105 14
= 73 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 119 125
imp 126 5
imp 115 127
imp 128 5
imp 114 129
imp 130 5
imp 82 131
imp 63 132
all 133
all 134
s 9
+ 136 1
s 3
* 138 14
s 139
= 137 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 9
= 47 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 135 154
imp 155 5
imp 156 5
imp 56 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
v n12
* 166 83
= 58 167
imp 168 5
all 169
imp 170 5
v n13
* 172 166
= 15 173
imp 174 5
all 175
imp 176 5
imp 177 93
all 178
imp 179 113
imp 179 5
imp 181 127
imp 182 5
imp 180 183
imp 184 5
imp 82 185
imp 171 186
all 187
all 188
s 0
+ 190 1
* 59 16
s 192
* 193 14
s 194
= 191 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 0
= 47 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 208 5
imp 189 209
imp 210 5
imp 211 5
imp 56 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
= 58 166
imp 221 5
all 222
imp 223 5
= 15 172
imp 225 5
all 226
imp 227 5
imp 228 93
all 229
imp 230 113
imp 230 5
imp 232 127
imp 233 5
imp 231 234
imp 235 5
imp 82 236
imp 224 237
all 238
all 239
v n5
s 241
+ 242 1
s 59
* 244 14
s 245
= 243 246
imp 247 5
all 248
imp 249 5
* 1 246
+ 251 241
= 47 252
imp 253 5
all 254
imp 255 5
imp 256 5
imp 250 257
imp 258 5
imp 259 5
imp 240 260
imp 261 5
imp 262 5
imp 56 263
imp 264 5
imp 265 5
all 266
imp 267 5
imp 268 5
all 269
imp 270 5
= 58 83
imp 272 5
all 273
imp 274 5
= 15 166
imp 276 5
all 277
imp 278 5
imp 279 93
all 280
imp 281 113
imp 281 5
imp 283 127
imp 284 5
imp 282 285
imp 286 5
imp 82 287
imp 275 288
all 289
all 290
s 73
+ 292 1
s 16
* 294 14
s 295
= 293 296
imp 297 5
all 298
imp 299 5
* 1 296
+ 301 73
= 47 302
imp 303 5
all 304
imp 305 5
imp 306 5
imp 300 307
imp 308 5
imp 309 5
imp 291 310
imp 311 5
imp 312 5
imp 56 313
imp 314 5
imp 315 5
all 316
imp 317 5
imp 318 5
all 319
imp 320 5
= 15 47
imp 322 5
all 323
imp 324 5
imp 24 325
imp 20 326
all 327
imp 328 5
imp 28 329
imp 330 5
imp 331 5
imp 24 332
imp 333 5
* 73 66
* 47 14
* 336 1
= 335 337
imp 334 338
imp 321 339
imp 271 340
imp 220 341
imp 165 342
imp 37 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351"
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
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 70 142
imp 280 89
all 281
imp 282 89
= 70 127
imp 284 89
all 285
imp 286 89
v n5
= 59 288
imp 289 89
all 290
imp 291 89
= 59 142
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
imp 296 300
imp 292 301
all 302
imp 303 89
imp 287 304
imp 305 89
imp 306 89
imp 283 307
imp 308 89
imp 296 275
imp 292 310
all 311
imp 312 89
imp 300 313
imp 314 89
imp 315 89
imp 296 316
imp 317 89
imp 318 119
imp 309 319
all 320
all 321
all 322
all 323
imp 188 123
all 325
all 326
s 51
+ 328 1
= 329 5
imp 330 89
all 331
imp 332 89
= 1 51
imp 334 89
= 1 5
imp 335 336
imp 275 337
all 338
imp 339 89
imp 333 340
imp 341 89
imp 342 89
imp 336 89
imp 344 89
imp 335 345
imp 346 89
imp 347 89
imp 275 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 343 353
imp 333 354
all 355
= 5 0
imp 357 89
imp 207 358
imp 261 359
all 360
all 361
= 7 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 333 367
imp 368 89
imp 369 89
imp 275 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 343 375
imp 333 376
all 377
* 127 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 5
imp 384 89
all 385
imp 386 89
imp 261 387
imp 383 388
all 389
all 390
all 391
* 0 0
+ 393 1
= 394 0
imp 395 89
all 396
imp 397 89
* 51 51
= 246 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 398 404
imp 405 89
imp 215 366
all 407
all 408
imp 201 89
imp 410 219
all 411
all 412
* 5 5
s 414
+ 415 1
* 6 6
= 416 417
imp 418 89
all 419
imp 420 89
all 421
+ 414 1
= 423 414
imp 424 89
all 425
imp 426 89
imp 421 89
imp 427 428
imp 429 89
all 430
= 423 17
imp 432 89
all 433
imp 434 89
= 184 417
imp 436 89
all 437
imp 438 89
imp 439 89
imp 435 440
imp 441 89
s 127
= 423 443
imp 444 89
all 445
imp 446 89
s 443
+ 448 1
= 449 417
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 442 459
all 460
all 461
imp 442 89
all 463
imp 464 89
all 465
= 5 51
imp 467 89
imp 202 343
imp 468 469
imp 261 470
all 471
all 472
= 329 17
imp 474 89
all 475
imp 476 89
imp 201 343
imp 477 478
imp 261 479
all 480
all 481
s 142
+ 483 1
= 484 127
imp 485 89
all 486
imp 487 89
= 246 17
imp 489 89
all 490
imp 491 89
s 161
+ 493 1
= 494 163
imp 495 89
all 496
imp 497 89
imp 123 498
imp 492 499
imp 488 500
all 501
all 502
all 503
all 504
= 7 414
imp 506 89
all 507
imp 508 89
imp 333 509
all 510
imp 442 366
imp 477 512
all 513
all 514
all 512
imp 333 516
all 517
* 17 17
+ 519 1
= 520 127
imp 521 89
all 522
imp 523 89
= 423 127
imp 525 89
all 526
imp 527 89
+ 443 1
= 529 417
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 536 123
imp 524 537
all 538
all 539
all 540
all 537
imp 275 89
imp 542 543
imp 333 544
all 545
imp 546 89
imp 333 547
imp 548 89
imp 342 549
imp 549 342
imp 551 89
imp 550 552
imp 553 89
all 554
imp 300 89
imp 219 556
imp 333 557
all 558
= 1 17
imp 335 560
imp 300 561
all 562
imp 563 89
imp 477 564
imp 565 89
imp 559 566
imp 439 567
imp 477 568
all 569
all 570
= 329 328
imp 572 89
all 573
imp 574 89
= 59 328
imp 576 89
all 577
imp 578 89
= 1 328
imp 335 580
imp 579 581
all 582
imp 583 89
imp 575 584
imp 585 89
imp 342 543
imp 587 89
imp 588 89
all 589
imp 590 89
imp 335 591
all 592
= 7 69
imp 594 89
all 595
imp 596 89
imp 207 597
imp 566 598
all 599
all 600
imp 231 89
all 602
imp 603 89
imp 604 206
all 605
imp 275 275
imp 102 607
all 608
imp 609 89
imp 92 610
imp 611 89
imp 612 89
imp 102 613
imp 614 89
all 615
imp 250 212
all 617
= 246 6
imp 619 89
all 620
imp 621 89
all 622
= 7 443
imp 624 89
all 625
imp 626 89
* 443 1
+ 628 5
= 629 17
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 636 89
all 637
imp 638 89
all 639
all 640
= 7 127
imp 642 89
all 643
imp 644 89
+ 69 1
= 646 127
imp 647 89
imp 645 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 250 656
all 657
all 658
= 17 0
= 1 127
imp 660 661
= 246 127
imp 663 89
all 664
imp 665 89
+ 379 5
= 667 142
imp 668 89
all 669
imp 670 89
imp 671 89
imp 645 672
imp 673 89
imp 666 674
imp 675 89
imp 662 676
imp 677 89
imp 650 678
all 679
all 680
all 681
all 682
imp 357 560
+ 70 5
= 685 127
imp 686 89
all 687
imp 688 89
imp 689 89
imp 366 690
imp 691 89
imp 492 692
imp 693 89
imp 684 694
imp 695 89
imp 696 89
all 697
imp 698 89
all 699
all 700
imp 300 275
imp 296 702
all 703
imp 704 89
imp 275 705
imp 706 89
imp 707 89
imp 300 708
imp 709 89
imp 300 310
all 711
imp 712 89
imp 300 713
imp 714 89
imp 715 89
imp 275 716
imp 717 89
imp 710 718
all 719
all 720
all 721
= 379 18
imp 723 89
all 724
imp 725 89
imp 726 387
imp 383 727
all 728
all 729
all 730
imp 726 383
imp 387 732
all 733
all 734
all 735
+ 17 163
+ 0 379
= 737 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 261
all 746
all 747
* 288 5
+ 142 749
* 288 1
+ 127 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
+ 127 749
+ 17 751
= 760 761
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
= 750 761
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 768 775
imp 759 776
all 777
all 778
all 779
all 780
* 142 5
+ 127 782
* 142 1
+ 17 784
= 783 785
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
+ 17 782
+ 127 784
= 793 794
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 792 801
all 802
all 803
all 804
= 784 127
imp 806 89
all 807
imp 808 89
imp 792 768
imp 809 810
all 811
all 812
all 813
all 814
imp 261 745
all 816
all 817
imp 292 275
imp 296 819
all 820
imp 821 89
imp 296 822
imp 823 89
imp 824 89
imp 300 825
imp 826 89
imp 300 819
all 828
imp 829 89
imp 296 830
imp 831 89
imp 832 89
imp 275 833
imp 834 89
imp 827 835
imp 759 836
all 837
all 838
all 839
all 840
imp 660 357
= 7 142
imp 843 89
all 844
imp 845 89
* 127 17
+ 847 1
= 848 142
imp 849 89
imp 846 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 666 855
imp 856 89
imp 842 857
imp 858 89
imp 650 859
all 860
all 861
all 862
all 863
imp 357 206
imp 492 653
imp 866 89
imp 865 867
imp 868 89
imp 869 89
all 870
imp 871 89
all 872
all 873
s 288
= 484 875
imp 876 89
all 877
imp 878 89
* 483 5
+ 880 127
= 881 288
* 483 1
+ 883 17
= 884 288
imp 885 219
imp 882 886
imp 879 887
all 888
all 889
all 890
all 891
all 892
all 893
= 529 288
imp 895 89
all 896
imp 897 89
* 142 127
+ 899 17
= 900 288
imp 901 89
imp 898 902
imp 903 89
= 7 288
imp 905 89
all 906
imp 907 89
+ 782 1
= 909 288
imp 910 89
imp 908 911
imp 912 89
= 127 5
= 17 1
imp 915 89
imp 914 916
imp 917 89
imp 913 918
imp 904 919
all 920
all 921
all 922
all 923
all 924
all 925
imp 678 650
imp 859 927
imp 666 928
all 929
all 930
all 931
all 932
imp 678 647
imp 859 934
all 935
all 936
all 937
all 938
+ 142 379
= 737 940
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 696 947
all 948
all 949
all 950
= 127 0
= 5 17
imp 952 953
= 246 142
imp 955 89
all 956
imp 957 89
= 184 142
imp 959 89
all 960
imp 961 89
+ 784 17
= 963 127
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 958 970
imp 971 89
imp 954 972
imp 973 89
imp 835 318
imp 974 975
all 976
all 977
all 978
all 979
= 25 127
imp 981 89
all 982
imp 983 89
imp 710 89
all 985
imp 986 89
imp 984 987
all 988
all 989
all 990
all 987
all 992
* 51 5
s 994
= 246 995
imp 996 89
all 997
imp 998 89
* 1 995
+ 1000 0
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
= 184 0
imp 1009 89
all 1010
imp 1011 89
* 183 127
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 142 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
v n6
= 59 1028
imp 1029 89
all 1030
imp 1031 89
imp 300 334
imp 1032 1033
all 1034
s 6
+ 1036 1
s 183
* 1038 127
s 1039
= 1037 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 6
= 142 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1035 1053
imp 1035 89
= 7 1040
imp 1056 89
all 1057
imp 1058 89
+ 1045 5
= 142 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1055 1067
imp 1068 89
imp 1054 1069
imp 1070 89
imp 1027 1071
imp 1012 1072
all 1073
all 1074
imp 1008 89
imp 1075 1076
imp 1077 89
imp 1078 89
imp 1008 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
all 1087
= 246 69
imp 1089 89
all 1090
imp 1091 89
imp 250 1092
imp 492 1093
all 1094
all 1095
= 379 69
imp 1097 89
all 1098
imp 1099 89
imp 383 1100
all 1101
all 1102
all 1103
= 8 127
imp 1105 89
all 1106
imp 1107 89
imp 1108 275
imp 250 1109
all 1110
imp 136 89
imp 1111 1112
imp 1113 89
imp 1114 89
imp 250 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
all 1120
all 1121
* 1014 1
+ 1123 5
= 1124 142
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1018 1129
imp 1130 89
imp 1131 1027
all 1132
all 1133
all 1134
all 1135
imp 1027 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
* 5 414
s 1143
= 58 1144
imp 1145 89
all 1146
imp 1147 89
imp 250 1148
all 1149
* 847 59
* 163 70
= 1151 1152
all 1153
all 1154
all 1155
all 1156
= 8 142
imp 1158 89
all 1159
imp 1160 89
imp 1161 292
imp 250 1162
all 1163
* 183 288
s 1165
* 1166 5
* 443 288
s 1168
* 1169 1
s 1170
= 1167 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 366 1178
imp 984 1179
imp 1164 1180
imp 958 1181
all 1182
all 1183
all 1184
all 1185
s 70
* 5 1187
+ 1188 1
* 17 1189
s 1190
s 69
* 1192 1187
= 1191 1193
all 1194
all 1195
all 1196
imp 219 300
imp 250 1198
all 1199
* 6 142
s 1201
* 1202 1
* 443 142
s 1204
* 1205 17
s 1206
= 1203 1207
imp 1208 89
all 1209
imp 1210 89
imp 645 1211
all 1212
imp 1213 89
all 1214
imp 1215 89
imp 1200 1216
imp 492 1217
all 1218
all 1219
s 628
+ 847 5
* 1221 1222
+ 17 1223
* 1 1222
+ 1225 17
* 1226 443
+ 1227 5
= 1224 1228
all 1229
all 1230
all 1231
all 1232
= 184 1205
imp 1234 89
all 1235
imp 1236 89
* 1 1205
+ 1238 17
= 288 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
* 1205 1
= 1247 5
imp 1248 89
all 1249
imp 1250 89
+ 288 5
= 1252 1239
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1237 1257
imp 1258 89
imp 1251 1259
imp 1246 1260
all 1261
all 1262
all 1263
all 1264
all 1265
imp 1108 296
imp 250 1267
all 1268
= 5 1239
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1237 1274
imp 1275 89
= 184 288
imp 1277 89
all 1278
imp 1279 89
* 183 1028
s 1281
= 7 1282
imp 1283 89
all 1284
imp 1285 89
v n7
* 1 1282
+ 1288 5
= 1287 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1286 1294
imp 1295 89
= 127 1289
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1286 1301
imp 1302 89
imp 1296 1303
imp 1280 1304
all 1305
all 1306
imp 1307 89
imp 1276 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1108 1313
imp 1269 1314
imp 666 1315
all 1316
all 1317
all 1318
all 1319
imp 1027 1161
all 1321
all 1322
all 1323
all 1324
= 184 443
imp 1326 89
all 1327
imp 1328 89
+ 628 17
= 1330 142
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
= 629 142
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 627 1342
imp 1343 89
imp 1344 119
imp 1337 1345
all 1346
all 1347
all 1348
all 1349
imp 1027 1131
all 1351
all 1352
all 1353
all 1354
= 7 1205
imp 1356 89
all 1357
imp 1358 89
+ 1238 5
= 288 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 119
imp 1246 1368
all 1369
all 1370
all 1371
all 1372
all 1373
= 143 5
imp 1375 89
all 1376
imp 1377 89
* 183 142
s 1379
= 7 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 5
= 127 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1296 1393
imp 1280 1394
all 1395
all 1396
imp 1397 89
all 1398
imp 1399 89
imp 1378 1400
imp 1111 1401
imp 250 1402
all 1403
all 1404
all 1405
all 1406
s 880
= 529 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 127
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
= 184 1028
imp 1422 89
all 1423
imp 1424 89
* 183 1287
s 1426
= 7 1427
imp 1428 89
all 1429
imp 1430 89
v n8
* 1 1427
+ 1433 5
= 1432 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1431 1439
imp 1440 89
imp 1441 1027
imp 1425 1442
all 1443
all 1444
imp 1445 89
imp 1421 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
all 1454
all 1455
all 1456
all 1457
* 183 1432
s 1459
= 7 1460
imp 1461 89
all 1462
imp 1463 89
v n9
* 1 1460
+ 1466 5
= 1465 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1464 1472
imp 1473 89
imp 1474 1296
imp 1280 1475
all 1476
all 1477
= 184 127
imp 1479 89
all 1480
imp 1481 89
= 288 1386
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1384 1487
imp 1488 89
imp 1489 1296
imp 1482 1490
imp 1478 1491
all 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
= 59 1432
imp 1500 89
all 1501
imp 1502 89
imp 1503 1033
all 1504
imp 1505 1053
imp 1505 89
imp 1507 1067
imp 1508 89
imp 1506 1509
imp 1510 89
imp 1027 1511
imp 1425 1512
all 1513
all 1514
imp 1421 89
imp 1515 1516
imp 1517 89
imp 1518 89
imp 1008 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 296 1033
all 1528
imp 1529 89
s 1028
= 184 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 1512
all 1536
all 1537
s 483
* 1539 5
s 1540
= 529 1541
imp 1542 89
all 1543
imp 1544 89
* 1 1541
+ 1546 127
= 17 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1545 1552
imp 1553 89
imp 1554 89
imp 1538 1555
imp 1556 89
imp 1557 89
imp 1008 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1530 1566
imp 1527 1567
all 1568
all 1569
all 1570
= 449 1541
imp 1572 89
all 1573
imp 1574 89
+ 1546 443
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 1538 1584
imp 1585 89
imp 1586 89
imp 1008 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1529 1595
imp 1527 1596
all 1597
all 1598
all 1599
imp 1527 89
all 1601
imp 1602 89
all 1603
all 1604
imp 660 89
* 847 1
= 1607 163
imp 1608 89
all 1609
imp 1610 89
imp 1611 261
imp 1606 1612
all 1613
all 1614
all 1615
imp 261 1611
all 1617
all 1618
all 1619
= 379 288
imp 1621 89
all 1622
imp 1623 89
= 379 142
imp 1625 89
all 1626
imp 1627 89
imp 292 296
imp 1032 1629
all 1630
imp 1631 89
imp 1628 1632
imp 1633 89
imp 1634 89
imp 1624 1635
imp 1636 89
* 17 288
= 59 1638
imp 1639 89
all 1640
imp 1641 89
* 17 142
= 59 1643
imp 1644 89
all 1645
imp 1646 89
* 17 127
= 59 1648
imp 1649 89
all 1650
imp 1651 89
imp 1647 1652
imp 1642 1653
imp 1637 1654
all 1655
all 1656
all 1657
all 1658
all 1659
= 329 288
imp 1661 89
all 1662
imp 1663 89
= 1 288
imp 335 1665
imp 1032 1666
all 1667
imp 1668 89
imp 1664 1669
imp 1670 89
* 288 142
= 59 1672
imp 1673 89
all 1674
imp 1675 89
* 1028 288
= 59 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 310
all 1682
imp 1683 89
imp 300 1684
imp 1685 89
imp 1686 89
imp 1676 1687
imp 1688 89
= 1 782
imp 344 1690
imp 1689 1691
imp 309 1692
imp 1671 1693
all 1694
all 1695
all 1696
all 1697
all 1698
= 59 1287
imp 1700 89
all 1701
imp 1702 89
imp 1703 1033
all 1704
imp 1705 1053
imp 1705 89
imp 1707 1067
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1027 1711
imp 1012 1712
all 1713
all 1714
= 529 995
imp 1716 89
all 1717
imp 1718 89
+ 1000 127
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1715 1728
imp 1729 89
imp 1730 89
imp 1008 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 206
all 1740
all 1741
= 184 1287
imp 1743 89
all 1744
imp 1745 89
= 59 1465
imp 1747 89
all 1748
imp 1749 89
imp 1750 1033
all 1751
imp 1752 1053
imp 1752 89
imp 1754 1067
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1027 1758
imp 1746 1759
all 1760
all 1761
* 875 5
s 1763
= 529 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 127
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 89
imp 1762 1778
imp 1779 89
imp 1780 89
imp 1008 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 296 334
imp 292 1790
all 1791
imp 1792 209
imp 1792 89
imp 1794 119
imp 1795 89
imp 1793 1796
imp 1797 89
imp 1798 89
imp 1789 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1566 1804
all 1805
all 1806
all 1807
= 484 1764
imp 1809 89
all 1810
imp 1811 89
+ 1769 142
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 1820 89
imp 1762 1821
imp 1822 89
imp 1823 89
imp 1008 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1789 119
imp 1832 1833
all 1834
all 1835
all 1836
all 1837
s 1287
= 184 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 1759
all 1844
all 1845
s 875
* 1847 5
s 1848
= 529 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 1865 89
imp 1008 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
= 1 6
imp 1792 1875
imp 1794 336
imp 1877 89
imp 1876 1878
imp 1879 89
imp 1874 1880
imp 1832 1881
all 1882
all 1883
all 1884
all 1885
imp 275 334
imp 300 1887
all 1888
imp 296 1887
all 1890
imp 1889 1891
imp 383 1892
all 1893
all 1894
all 1895
imp 275 1033
all 1897
imp 1889 1898
all 1899
all 1900
imp 119 261
all 1902
all 1903
= 55 17
imp 1905 89
all 1906
imp 1907 89
= 59 51
imp 1909 89
all 1910
imp 1911 89
imp 275 1912
imp 300 1913
all 1914
imp 1915 89
imp 97 1916
imp 1917 89
imp 1918 89
imp 1908 1919
imp 1920 89
imp 1889 1921
all 1922
all 1923
= 59 847
imp 1925 89
all 1926
imp 1927 89
imp 1928 300
imp 300 1928
imp 1930 89
imp 1929 1931
imp 1932 89
imp 1898 1933
all 1934
all 1935
all 1936
imp 275 1790
all 1938
imp 1928 275
imp 275 1928
imp 1941 89
imp 1940 1942
imp 1943 89
imp 1939 1944
all 1945
all 1946
all 1947
= 59 899
imp 1949 89
all 1950
imp 1951 89
imp 1952 1887
all 1953
imp 1889 89
imp 1891 1955
imp 1956 89
imp 1954 1957
imp 1957 1954
imp 1959 89
imp 1958 1960
imp 1961 89
all 1962
all 1963
all 1964
= 329 127
imp 1966 89
all 1967
imp 1968 89
imp 335 661
imp 296 1970
all 1971
imp 1972 89
imp 1969 1973
imp 1974 89
imp 383 89
* 1465 1287
= 184 1977
imp 1978 89
all 1979
imp 1980 89
v n10
* 1982 1465
= 59 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 1033
all 1988
imp 1989 1053
imp 1989 89
imp 1991 1067
imp 1992 89
imp 1990 1993
imp 1994 89
imp 1027 1995
imp 1981 1996
all 1997
all 1998
* 1287 288
s 2000
* 2001 5
s 2002
= 484 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 142
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 1999 2017
imp 2018 89
imp 2019 89
imp 1008 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1981 1759
all 2029
all 2030
+ 142 127
s 2032
+ 2033 1
= 2034 2003
imp 2035 89
all 2036
imp 2037 89
+ 2008 2032
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2038 2044
imp 2045 89
imp 2046 89
imp 2031 2047
imp 2048 89
imp 2049 89
imp 1008 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1789 2058
imp 2028 2059
all 2060
all 2061
s 1977
= 184 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 1996
all 2068
all 2069
s 2001
* 2071 5
s 2072
= 484 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 142
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2070 2087
imp 2088 89
imp 2089 89
imp 1008 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2067 1759
all 2099
all 2100
= 2034 2073
imp 2102 89
all 2103
imp 2104 89
+ 2078 2032
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
imp 2101 2114
imp 2115 89
imp 2116 89
imp 1008 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1874 2125
imp 2098 2126
all 2127
all 2128
imp 2062 2129
imp 1976 2130
imp 1975 2131
all 2132
all 2133
all 2134
imp 292 1033
all 2136
= 184 1432
imp 2138 89
all 2139
imp 2140 89
v n11
* 2142 1982
= 59 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 1033
all 2148
imp 2149 1053
imp 2149 89
imp 2151 1067
imp 2152 89
imp 2150 2153
imp 2154 89
imp 1027 2155
imp 2141 2156
all 2157
all 2158
* 1531 5
s 2160
= 484 2161
imp 2162 89
all 2163
imp 2164 89
* 1 2161
+ 2166 142
= 17 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
imp 2174 89
imp 2159 2175
imp 2176 89
imp 2177 89
imp 1008 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
= 59 1982
imp 2187 89
all 2188
imp 2189 89
imp 2190 1033
all 2191
imp 2192 1053
imp 2192 89
imp 2194 1067
imp 2195 89
imp 2193 2196
imp 2197 89
imp 1027 2198
imp 1746 2199
all 2200
all 2201
imp 2202 1778
imp 2203 89
imp 2204 89
imp 1008 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2141 2199
all 2214
all 2215
= 2034 2161
imp 2217 89
all 2218
imp 2219 89
+ 2166 2032
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 2216 2229
imp 2230 89
imp 2231 89
imp 1008 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2213 2240
imp 2186 2241
all 2242
all 2243
s 1432
= 184 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 2156
all 2250
all 2251
s 1531
* 2253 5
s 2254
= 484 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 142
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
imp 2252 2269
imp 2270 89
imp 2271 89
imp 1008 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2249 2199
all 2281
all 2282
= 2034 2255
imp 2284 89
all 2285
imp 2286 89
+ 2260 2032
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 2283 2296
imp 2297 89
imp 2298 89
imp 1008 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2213 2307
imp 2280 2308
all 2309
all 2310
imp 2244 2311
imp 2137 2312
all 2313
all 2314
all 2315
all 2316
* 1982 1432
+ 2318 1839
= 184 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 2156
all 2324
all 2325
* 1432 1028
+ 2327 875
s 2328
* 2329 5
s 2330
= 484 2331
imp 2332 89
all 2333
imp 2334 89
* 1 2331
+ 2336 142
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2335 2342
imp 2343 89
imp 2344 89
imp 2326 2345
imp 2346 89
imp 2347 89
imp 1008 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 529 2255
imp 2357 89
all 2358
imp 2359 89
+ 2260 127
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2368 89
imp 2283 2369
imp 2370 89
imp 2371 89
imp 1008 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2323 2199
all 2381
all 2382
= 2034 2331
imp 2384 89
all 2385
imp 2386 89
+ 2336 2032
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 2395 89
imp 2383 2396
imp 2397 89
imp 2398 89
imp 1008 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2380 2407
imp 2356 2408
all 2409
all 2410
imp 846 2411
all 2412
imp 2062 2413
imp 1976 2414
imp 1975 2415
all 2416
all 2417
all 2418
imp 261 89
all 2062
imp 2420 2421
imp 566 2422
all 2423
all 2424
imp 387 726
imp 383 2426
all 2427
all 2428
all 2429
+ 127 17
= 59 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 334
imp 300 2436
all 2437
imp 2438 1889
imp 1889 2438
imp 2440 89
imp 2439 2441
imp 2442 89
all 2443
all 2444
imp 1425 1712
all 2446
all 2447
imp 2448 1516
imp 2449 89
imp 2450 89
imp 1008 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 1425 1759
all 2460
all 2461
imp 2462 1516
imp 2463 89
imp 2464 89
imp 1008 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
+ 1432 1028
= 184 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 1759
all 2479
all 2480
+ 288 127
s 2482
+ 2483 1
+ 1028 142
s 2485
* 2486 5
s 2487
= 2484 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 2482
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2481 2502
imp 2503 89
imp 2504 89
imp 1008 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2473 2513
all 2514
all 2515
imp 2459 2516
all 2517
all 2518
* 288 1287
= 184 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 1512
all 2525
all 2526
* 127 142
s 2528
+ 2529 1
* 127 288
s 2531
* 2532 5
s 2533
= 2530 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 2528
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2527 2548
imp 2549 89
imp 2550 89
imp 1008 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
all 2559
imp 2459 2560
all 2561
all 2562
= 329 142
imp 2564 89
all 2565
imp 2566 89
= 1 142
imp 335 2568
imp 292 2569
all 2570
imp 2571 89
imp 2567 2572
imp 2573 89
imp 809 89
imp 1746 1512
all 2576
all 2577
imp 2578 1821
imp 2579 89
imp 2580 89
imp 1008 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
* 1432 1287
= 184 2590
imp 2591 89
all 2592
imp 2593 89
* 1465 1432
= 59 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 1033
all 2600
imp 2601 1053
imp 2601 89
imp 2603 1067
imp 2604 89
imp 2602 2605
imp 2606 89
imp 1027 2607
imp 2594 2608
all 2609
all 2610
s 1677
* 2612 5
s 2613
= 529 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 127
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 89
imp 2611 2628
imp 2629 89
imp 2630 89
imp 1008 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
= 13 163
imp 2639 2640
imp 2589 2641
imp 2575 2642
imp 2574 2643
all 2644
all 2645
all 2646
all 2647
= 208 127
= 2530 2614
imp 2650 89
all 2651
imp 2652 89
+ 2619 2528
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 2611 2662
imp 2663 89
imp 2664 89
imp 1008 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2649 2673
imp 2589 2674
imp 2575 2675
imp 2574 2676
all 2677
all 2678
all 2679
all 2680
imp 1425 2608
all 2682
all 2683
imp 2684 1516
imp 2685 89
imp 2686 89
imp 1008 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 1527 2695
all 2696
all 2697
imp 261 2698
all 2699
all 2700
imp 387 89
imp 1100 89
imp 2702 2703
imp 1976 2704
imp 1975 2705
all 2706
all 2707
all 2708
imp 1912 334
all 2710
imp 1912 1887
all 2712
imp 89 89
imp 2713 2714
imp 2714 2713
imp 2716 89
imp 2715 2717
imp 2718 89
all 2719
= 184 51
imp 2721 89
all 2722
imp 2723 89
imp 1912 1033
all 2725
imp 2726 1053
imp 2726 89
imp 2728 1067
imp 2729 89
imp 2727 2730
imp 2731 89
imp 1027 2732
imp 2724 2733
all 2734
all 2735
* 328 5
s 2737
= 529 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 127
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2736 2752
imp 2753 89
imp 2754 89
imp 1008 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 334
all 2764
imp 102 1033
all 2766
imp 2767 1053
imp 2767 89
imp 2769 1067
imp 2770 89
imp 2768 2771
imp 2772 89
imp 1027 2773
imp 1012 2774
all 2775
all 2776
imp 2777 1728
imp 2778 89
imp 2779 89
imp 1008 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 206
all 2789
= 751 1287
imp 2791 89
all 2792
imp 2793 89
= 751 1028
imp 2795 89
all 2796
imp 2797 89
imp 1703 1032
imp 1503 2799
all 2800
imp 2801 89
imp 2798 2802
imp 2803 89
imp 2804 89
imp 2794 2805
imp 2806 89
= 184 1465
imp 2808 89
all 2809
imp 2810 89
imp 2811 2199
all 2812
all 2813
+ 1531 1
* 1839 5
s 2816
= 2815 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 1028
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2814 2831
imp 2832 89
imp 2833 89
imp 1008 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
= 184 2143
imp 2843 89
all 2844
imp 2845 89
v n12
* 2847 2142
= 59 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 1033
all 2853
imp 2854 1053
imp 2854 89
imp 2856 1067
imp 2857 89
imp 2855 2858
imp 2859 89
imp 1027 2860
imp 2846 2861
all 2862
all 2863
+ 875 1
s 2595
* 2866 5
s 2867
= 2865 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 288
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2864 2882
imp 2883 89
imp 2884 89
imp 1008 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
= 184 2142
imp 2894 89
all 2895
imp 2896 89
= 59 2847
imp 2898 89
all 2899
imp 2900 89
imp 2901 1033
all 2902
imp 2903 1053
imp 2903 89
imp 2905 1067
imp 2906 89
imp 2904 2907
imp 2908 89
imp 1027 2909
imp 2897 2910
all 2911
all 2912
s 1465
* 2914 5
s 2915
= 484 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 142
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2913 2930
imp 2931 89
imp 2932 89
imp 1008 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
= 184 1982
imp 2942 89
all 2943
imp 2944 89
= 59 2142
imp 2946 89
all 2947
imp 2948 89
imp 2949 1033
all 2950
imp 2951 1053
imp 2951 89
imp 2953 1067
imp 2954 89
imp 2952 2955
imp 2956 89
imp 1027 2957
imp 2945 2958
all 2959
all 2960
* 2245 5
s 2962
= 529 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 127
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2961 2977
imp 2978 89
imp 2979 89
imp 1008 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
* 59 142
= 847 2989
imp 2988 2990
imp 2941 2991
imp 2893 2992
imp 2842 2993
imp 2807 2994
all 2995
all 2996
all 2997
all 2998
all 2999
all 3000
all 3001
= 1672 1607
imp 1503 275
imp 1750 3004
all 3005
imp 3006 89
imp 1703 3007
imp 3008 89
imp 3009 89
imp 1503 3010
imp 3011 89
* 1028 1
= 3013 1432
imp 3014 89
all 3015
imp 3016 89
= 3013 1287
imp 3018 89
all 3019
imp 3020 89
imp 1503 1703
imp 1750 3022
all 3023
imp 3024 89
imp 3021 3025
imp 3026 89
imp 3027 89
imp 3017 3028
imp 3029 89
* 1287 1
= 3031 1465
imp 3032 89
all 3033
imp 3034 89
= 3031 1432
imp 3036 89
all 3037
imp 3038 89
imp 1750 1503
imp 2190 3040
all 3041
imp 3042 89
imp 3039 3043
imp 3044 89
imp 3045 89
imp 3035 3046
imp 3047 89
imp 1750 275
imp 2190 3049
all 3050
imp 3051 89
imp 1503 3052
imp 3053 89
imp 3054 89
imp 1750 3055
imp 3056 89
= 1028 1
imp 3057 3058
imp 3048 3059
= 70 1982
imp 3061 89
all 3062
imp 3063 89
= 70 1465
imp 3065 89
all 3066
imp 3067 89
imp 2190 300
imp 2949 3069
all 3070
imp 3071 89
imp 3068 3072
imp 3073 89
imp 3074 89
imp 3064 3075
imp 3076 89
imp 2190 275
imp 2949 3078
all 3079
imp 3080 89
imp 1750 3081
imp 3082 89
imp 3083 89
imp 2190 3084
imp 3085 89
imp 3086 119
imp 3077 3087
all 3088
= 70 2142
imp 3090 89
all 3091
imp 3092 89
imp 2901 301
all 3094
imp 3095 89
imp 287 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 2901 310
all 3102
imp 3103 89
imp 300 3104
imp 3105 89
imp 3106 89
imp 2949 3107
imp 3108 89
imp 3109 119
imp 3101 3110
all 3111
all 3112
hyp
spec 323 1287 3114
spec 3113 1028 3115
spec 3089 288 3116
spec 3060 1 3117
mp 3030 3118 3114
mp 3012 3119 3114
= 184 2847
imp 3121 89
all 3122
imp 3123 89
v n13
= 59 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 1033
all 3130
imp 3131 1053
imp 3131 89
imp 3133 1067
imp 3134 89
imp 3132 3135
imp 3136 89
imp 1027 3137
imp 3124 3138
all 3139
all 3140
s 1982
* 3142 5
s 3143
= 2865 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 288
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
imp 3157 89
imp 3141 3158
imp 3159 89
imp 3160 89
imp 1008 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
= 184 2848
imp 3170 89
all 3171
imp 3172 89
* 3125 2847
= 59 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 1033
all 3179
imp 3180 1053
imp 3180 89
imp 3182 1067
imp 3183 89
imp 3181 3184
imp 3185 89
imp 1027 3186
imp 3173 3187
all 3188
all 3189
s 1983
* 3191 5
s 3192
= 2815 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 1028
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3190 3207
imp 3208 89
imp 3209 89
imp 1008 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
+ 1839 1
= 3219 2963
imp 3220 89
all 3221
imp 3222 89
+ 2968 1287
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 89
imp 2961 3232
imp 3233 89
imp 3234 89
imp 1008 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
+ 2245 1
= 3244 2916
imp 3245 89
all 3246
imp 3247 89
+ 2921 1432
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 89
imp 2913 3257
imp 3258 89
imp 3259 89
imp 1008 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 184 3174
imp 3269 89
all 3270
imp 3271 89
v n14
* 3273 3125
= 59 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 1033
all 3279
imp 3280 1053
imp 3280 89
imp 3282 1067
imp 3283 89
imp 3281 3284
imp 3285 89
imp 1027 3286
imp 3272 3287
all 3288
all 3289
s 2143
* 3291 5
s 3292
= 3219 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 1287
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
imp 3306 89
imp 3290 3307
imp 3308 89
imp 3309 89
imp 1008 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 184 3125
imp 3319 89
all 3320
imp 3321 89
= 59 3273
imp 3323 89
all 3324
imp 3325 89
imp 3326 1033
all 3327
imp 3328 1053
imp 3328 89
imp 3330 1067
imp 3331 89
imp 3329 3332
imp 3333 89
imp 1027 3334
imp 3322 3335
all 3336
all 3337
s 2142
* 3339 5
s 3340
= 2815 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 1028
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 89
imp 3338 3355
imp 3356 89
imp 3357 89
imp 1008 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 529 3144
imp 3367 89
all 3368
imp 3369 89
+ 3149 127
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 3141 3379
imp 3380 89
imp 3381 89
imp 1008 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
* 379 1028
= 1672 3391
imp 3390 3392
imp 3366 3393
imp 3318 3394
imp 3268 3395
imp 3048 3396
* 1432 1
= 3398 1982
imp 3399 89
all 3400
imp 3401 89
= 3398 1465
imp 3403 89
all 3404
imp 3405 89
imp 2190 1750
imp 2949 3407
all 3408
imp 3409 89
imp 3406 3410
imp 3411 89
imp 3412 89
imp 3402 3413
imp 3414 89
+ 2914 1
= 3416 3144
imp 3417 89
all 3418
imp 3419 89
+ 3149 1465
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 3141 3429
imp 3430 89
imp 3431 89
imp 1008 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
= 184 3274
imp 3441 89
all 3442
imp 3443 89
v n15
* 3445 3273
= 59 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 1033
all 3451
imp 3452 1053
imp 3452 89
imp 3454 1067
imp 3455 89
imp 3453 3456
imp 3457 89
imp 1027 3458
imp 3444 3459
all 3460
all 3461
s 2848
* 3463 5
s 3464
= 3244 3465
imp 3466 89
all 3467
imp 3468 89
* 1 3465
+ 3470 1432
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
imp 3478 89
imp 3462 3479
imp 3480 89
imp 3481 89
imp 1008 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 184 3273
imp 3491 89
all 3492
imp 3493 89
= 59 3445
imp 3495 89
all 3496
imp 3497 89
imp 3498 1033
all 3499
imp 3500 1053
imp 3500 89
imp 3502 1067
imp 3503 89
imp 3501 3504
imp 3505 89
imp 1027 3506
imp 3494 3507
all 3508
all 3509
s 2847
* 3511 5
s 3512
= 484 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 142
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
imp 3526 89
imp 3510 3527
imp 3528 89
imp 3529 89
imp 1008 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 529 3341
imp 3539 89
all 3540
imp 3541 89
+ 3346 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 3338 3551
imp 3552 89
imp 3553 89
imp 1008 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
* 59 1287
= 1677 3563
imp 3562 3564
imp 3538 3565
imp 3490 3566
imp 3440 3567
imp 3415 3568
all 3569
* 1465 1
= 3571 2142
imp 3572 89
all 3573
imp 3574 89
= 3571 1982
imp 3576 89
all 3577
imp 3578 89
imp 2949 2190
imp 2901 3580
all 3581
imp 3582 89
imp 3579 3583
imp 3584 89
imp 3585 89
imp 3575 3586
imp 3587 89
+ 3142 1
= 3589 3341
imp 3590 89
all 3591
imp 3592 89
+ 3346 1982
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 3338 3602
imp 3603 89
imp 3604 89
imp 1008 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 184 3446
imp 3614 89
all 3615
imp 3616 89
v n16
* 3618 3445
= 59 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 1033
all 3624
imp 3625 1053
imp 3625 89
imp 3627 1067
imp 3628 89
imp 3626 3629
imp 3630 89
imp 1027 3631
imp 3617 3632
all 3633
all 3634
s 3174
* 3636 5
s 3637
= 2865 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 288
= 17 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
imp 3651 89
imp 3635 3652
imp 3653 89
imp 3654 89
imp 1008 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 184 3445
imp 3664 89
all 3665
imp 3666 89
= 59 3618
imp 3668 89
all 3669
imp 3670 89
imp 3671 1033
all 3672
imp 3673 1053
imp 3673 89
imp 3675 1067
imp 3676 89
imp 3674 3677
imp 3678 89
imp 1027 3679
imp 3667 3680
all 3681
all 3682
s 3125
* 3684 5
s 3685
= 484 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 142
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3683 3700
imp 3701 89
imp 3702 89
imp 1008 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
= 529 3513
imp 3712 89
all 3713
imp 3714 89
+ 3518 127
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3715 3721
imp 3722 89
imp 3723 89
imp 3510 3724
imp 3725 89
imp 3726 89
imp 1008 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
* 1287 17
* 59 1432
= 3736 3737
imp 3735 3738
imp 3711 3739
imp 3663 3740
imp 3613 3741
imp 3588 3742
all 3743
all 3744
* 1982 1
= 3746 2847
imp 3747 89
all 3748
imp 3749 89
= 3746 2142
imp 3751 89
all 3752
imp 3753 89
imp 2901 2949
imp 3129 3755
all 3756
imp 3757 89
imp 3754 3758
imp 3759 89
imp 3760 89
imp 3750 3761
imp 3762 89
= 2815 3513
imp 3764 89
all 3765
imp 3766 89
+ 3518 1028
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
imp 3775 89
imp 3510 3776
imp 3777 89
imp 3778 89
imp 1008 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 184 3619
imp 3788 89
all 3789
imp 3790 89
v n17
* 3792 3618
= 59 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 1033
all 3798
imp 3799 1053
imp 3799 89
imp 3801 1067
imp 3802 89
imp 3800 3803
imp 3804 89
imp 1027 3805
imp 3791 3806
all 3807
all 3808
s 3274
* 3810 5
s 3811
= 2865 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 288
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3809 3826
imp 3827 89
imp 3828 89
imp 1008 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
= 184 3618
imp 3838 89
all 3839
imp 3840 89
= 59 3792
imp 3842 89
all 3843
imp 3844 89
imp 3845 1033
all 3846
imp 3847 1053
imp 3847 89
imp 3849 1067
imp 3850 89
imp 3848 3851
imp 3852 89
imp 1027 3853
imp 3841 3854
all 3855
all 3856
s 3273
* 3858 5
s 3859
= 484 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 142
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
imp 3857 3874
imp 3875 89
imp 3876 89
imp 1008 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
= 529 3686
imp 3886 89
all 3887
imp 3888 89
+ 3691 127
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
imp 3897 89
imp 3683 3898
imp 3899 89
imp 3900 89
imp 1008 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
* 59 1465
= 847 3910
imp 3909 3911
imp 3885 3912
imp 3837 3913
imp 3787 3914
imp 3763 3915
all 3916
all 3917
all 3918
= 751 3125
imp 3920 89
all 3921
imp 3922 89
= 751 2847
imp 3924 89
all 3925
imp 3926 89
imp 3129 1032
imp 3326 3928
all 3929
imp 3930 89
imp 3927 3931
imp 3932 89
imp 3933 89
imp 3923 3934
imp 3935 89
= 184 3793
imp 3937 89
all 3938
imp 3939 89
v n18
* 3941 3792
= 59 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 1033
all 3947
imp 3948 1053
imp 3948 89
imp 3950 1067
imp 3951 89
imp 3949 3952
imp 3953 89
imp 1027 3954
imp 3940 3955
all 3956
all 3957
s 3446
* 3959 5
s 3960
= 2865 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 288
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
imp 3974 89
imp 3958 3975
imp 3976 89
imp 3977 89
imp 1008 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 184 3792
imp 3987 89
all 3988
imp 3989 89
= 59 3941
imp 3991 89
all 3992
imp 3993 89
imp 3994 1033
all 3995
imp 3996 1053
imp 3996 89
imp 3998 1067
imp 3999 89
imp 3997 4000
imp 4001 89
imp 1027 4002
imp 3990 4003
all 4004
all 4005
s 3445
* 4007 5
s 4008
= 484 4009
imp 4010 89
all 4011
imp 4012 89
* 1 4009
+ 4014 142
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4013 4020
imp 4021 89
imp 4022 89
imp 4006 4023
imp 4024 89
imp 4025 89
imp 1008 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
= 529 3860
imp 4035 89
all 4036
imp 4037 89
+ 3865 127
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 89
imp 3857 4047
imp 4048 89
imp 4049 89
imp 1008 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 2990
imp 4034 4059
imp 3986 4060
imp 2842 4061
imp 3936 4062
all 4063
all 4064
all 4065
all 4066
= 751 3273
imp 4068 89
all 4069
imp 4070 89
imp 3498 2799
all 4072
imp 4073 89
imp 2798 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
* 3941 1982
= 184 4080
imp 4081 89
all 4082
imp 4083 89
v n19
* 4085 2142
= 59 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 1033
all 4091
imp 4092 1053
imp 4092 89
imp 4094 1067
imp 4095 89
imp 4093 4096
imp 4097 89
imp 1027 4098
imp 4084 4099
all 4100
all 4101
* 3618 1432
s 4103
* 4104 5
s 4105
= 2865 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 288
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4102 4120
imp 4121 89
imp 4122 89
imp 1008 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
= 184 3941
imp 4132 89
all 4133
imp 4134 89
= 59 4085
imp 4136 89
all 4137
imp 4138 89
imp 4139 1033
all 4140
imp 4141 1053
imp 4141 89
imp 4143 1067
imp 4144 89
imp 4142 4145
imp 4146 89
imp 1027 4147
imp 4135 4148
all 4149
all 4150
s 3618
* 4152 5
s 4153
= 484 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 142
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4151 4168
imp 4169 89
imp 4170 89
imp 1008 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 2991
imp 4131 4180
imp 2842 4181
imp 4079 4182
all 4183
all 4184
all 4185
all 4186
all 4187
spec 3001 1287 3114
spec 4188 1028 4189
spec 4067 288 4190
spec 3919 142 4191
spec 3745 127 4192
spec 3570 17 4193
spec 3397 5 4194
mp 3030 4195 3114
mp 3243 4196 3114
mp 3218 4197 3114
mp 3169 4198 3114
mp 2941 4199 3114
subst 3003 288 1 3120 4200
intro 4201
intro 4202
intro 4203
intro 4204
intro 4205
intro 4206
gen 4207
gen 4208
gen 4209
gen 4210
gen 4211
gen 4212
gen 4213
gen 4214
intro 4215
imp 366 3001
all 4217
all 4218
= 7 6
imp 4220 89
all 4221
imp 4222 89
= 7 183
imp 4224 89
all 4225
imp 4226 89
imp 4227 3001
spec 4218 208 3114
spec 4228 1 4229
spec 107 208 3114
mp 4223 4230 4231
gen 4232
intro 4233
all 4228
imp 4218 4235
all 4236
= 7 0
imp 4238 89
all 4239
imp 4240 89
imp 4241 3001
all 4242
ind 4218
spec 196 1 3114
imp 112 201
imp 1012 4246
= 529 17
imp 4248 89
all 4249
imp 4250 89
= 529 5
imp 4252 89
all 4253
imp 4254 89
imp 123 4255
imp 4251 4256
all 4257
spec 140 208 3114
spec 4258 0 4259
spec 4247 1 4260
mp 4241 4261 3114
spec 112 1 3114
mp 112 4262 4263
mp 195 4245 4264
intro 4265
dne 4266
intro 4267
gen 4268
mp 4243 4244 4269
spec 592 1 3114
mp 335 4271 3114
= 751 1432
imp 4273 89
all 4274
imp 4275 89
imp 1750 2799
all 4277
imp 4278 89
imp 2798 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
* 2847 1982
= 184 4285
imp 4286 89
all 4287
imp 4288 89
* 3125 2142
= 59 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 1033
all 4295
imp 4296 1053
imp 4296 89
imp 4298 1067
imp 4299 89
imp 4297 4300
imp 4301 89
imp 1027 4302
imp 4289 4303
all 4304
all 4305
s 2318
* 4307 5
s 4308
= 2865 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 288
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
imp 4322 89
imp 4306 4323
imp 4324 89
imp 4325 89
imp 1008 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
= 484 3144
imp 4335 89
all 4336
imp 4337 89
+ 3149 142
= 17 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 89
imp 3141 4347
imp 4348 89
imp 4349 89
imp 1008 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 2991
imp 4334 4359
imp 2842 4360
imp 4284 4361
all 4362
all 4363
all 4364
all 4365
all 4366
all 4367
= 751 1465
imp 4369 89
all 4370
imp 4371 89
imp 2190 2799
all 4373
imp 4374 89
imp 2798 4375
imp 4376 89
imp 4377 89
imp 4372 4378
imp 4379 89
* 3125 1982
= 184 4381
imp 4382 89
all 4383
imp 4384 89
* 3273 2142
= 59 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 1033
all 4391
imp 4392 1053
imp 4392 89
imp 4394 1067
imp 4395 89
imp 4393 4396
imp 4397 89
imp 1027 4398
imp 4385 4399
all 4400
all 4401
* 2142 1432
s 4403
* 4404 5
s 4405
= 2865 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 288
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
imp 4419 89
imp 4402 4420
imp 4421 89
imp 4422 89
imp 1008 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
= 484 3341
imp 4432 89
all 4433
imp 4434 89
+ 3346 142
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 89
imp 3338 4444
imp 4445 89
imp 4446 89
imp 1008 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 2991
imp 4431 4456
imp 2842 4457
imp 4380 4458
all 4459
all 4460
all 4461
all 4462
all 4463
all 4464
imp 3012 89
all 4466
imp 2190 702
all 4468
imp 4469 89
imp 275 4470
imp 4471 89
imp 4472 89
imp 1750 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
spec 992 1028 3114
spec 4478 288 4479
* 69 288
= 899 4481
imp 2459 89
all 4483
spec 1604 1 3114
spec 1603 1 4485
* 847 1028
= 1672 4487
= 529 3465
imp 4489 89
all 4490
imp 4491 89
+ 3470 127
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4500 89
imp 3462 4501
imp 4502 89
imp 4503 89
imp 1008 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 1425 3632
all 4515
all 4516
imp 4517 1516
imp 4518 89
imp 4519 89
imp 1008 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
spec 1604 2590 3114
spec 4531 2590 4532
* 899 1287
= 1677 4534
imp 3909 89
all 4536
imp 1425 3854
all 4538
all 4539
imp 4540 1516
imp 4541 89
imp 4542 89
imp 1008 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
spec 1604 1465 3114
spec 4554 1465 4555
* 1287 1028
* 1672 1432
= 4557 4558
= 1432 127
imp 4560 89
* 2142 127
= 1432 4562
* 2847 1
= 4564 2142
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
= 2847 208
imp 4570 89
all 4571
= 2142 0
imp 4573 89
spec 213 2142 3114
= 0 2142
= 246 2847
imp 4577 89
all 4578
imp 4579 89
= 0 1
imp 4581 89
imp 250 4582
spec 204 0 3114
spec 4583 2142 4584
= 329 2847
imp 4586 89
all 4587
imp 4588 89
= 246 328
imp 4590 89
all 4591
imp 4592 89
imp 333 250
imp 4593 4594
imp 123 250
imp 492 4596
all 4597
spec 140 51 3114
spec 4598 328 4599
spec 4595 2142 4600
spec 117 51 3114
mp 4593 4601 4602
= 1 2847
imp 335 4604
imp 3129 4605
all 4606
imp 4607 89
imp 4589 4608
mp 4589 3114 3114
intro 4610
intro 4611
mp 4609 3114 4612
intro 4613
dne 4614
mp 4589 4603 4615
mp 4580 4585 4616
refl 2142
law 4618
subst 4604 2142 0 3114 4619
mp 4576 4617 4620
intro 4621
mp 4574 4575 4622
* 1677 1465
= 2590 4624
= 2595 1
* 1 2847
* 4627 847
* 5 3125
* 4629 899
= 4630 1
* 5 288
* 4632 142
* 4627 4633
* 4557 1982
= 1 4635
* 1 1028
* 4637 1982
* 17 1028
* 4639 288
* 4629 4640
= 4638 4641
= 1 1287
= 2530 3961
imp 4644 89
all 4645
imp 4646 89
+ 3966 2528
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
imp 4655 89
imp 3958 4656
imp 4657 89
imp 4658 89
imp 1008 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 3416 3961
imp 4668 89
all 4669
imp 4670 89
+ 3966 1465
= 17 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4671 4677
imp 4678 89
imp 4679 89
imp 3958 4680
imp 4681 89
imp 4682 89
imp 1008 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
= 184 3942
imp 4692 89
all 4693
imp 4694 89
* 4085 3941
= 59 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 1033
all 4701
imp 4702 1053
imp 4702 89
imp 4704 1067
imp 4705 89
imp 4703 4706
imp 4707 89
imp 1027 4708
imp 4695 4709
all 4710
all 4711
s 3619
* 4713 5
s 4714
= 3589 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 1982
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
imp 4728 89
imp 4712 4729
imp 4730 89
imp 4731 89
imp 1008 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 529 4715
imp 4741 89
all 4742
imp 4743 89
+ 4720 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 4712 4753
imp 4754 89
imp 4755 89
imp 1008 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
= 1287 1
imp 4764 4765
imp 4740 4766
= 184 4696
imp 4768 89
all 4769
imp 4770 89
v n20
* 4772 4085
= 59 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 1033
all 4778
imp 4779 1053
imp 4779 89
imp 4781 1067
imp 4782 89
imp 4780 4783
imp 4784 89
imp 1027 4785
imp 4771 4786
all 4787
all 4788
s 3793
* 4790 5
s 4791
= 484 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 142
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 89
imp 4789 4806
imp 4807 89
imp 4808 89
imp 1008 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 529 4792
imp 4818 89
all 4819
imp 4820 89
+ 4797 127
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 4789 4830
imp 4831 89
imp 4832 89
imp 1008 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 119
imp 4817 4842
all 4843
v n21
* 4845 4772
= 59 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 1033
all 4851
imp 4852 1053
imp 4852 89
imp 4854 1067
imp 4855 89
imp 4853 4856
imp 4857 89
imp 1027 4858
imp 1746 4859
all 4860
all 4861
imp 4862 1821
imp 4863 89
imp 4864 89
imp 1008 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4862 1778
imp 4874 89
imp 4875 89
imp 1008 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 119
imp 4873 4885
all 4886
all 4887
spec 1837 2848 3114
spec 4888 2848 4889
spec 4844 1028 4890
spec 4767 64 4891
mp 4691 4892 3114
= 208 2847
* 3125 1
= 4895 2847
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
= 329 3125
imp 4901 89
all 4902
imp 4903 89
= 1 3125
imp 335 4905
imp 3326 4906
all 4907
imp 4908 89
imp 4904 4909
imp 4910 89
= 329 3273
imp 4912 89
all 4913
imp 4914 89
= 1 3273
imp 335 4916
imp 3498 4917
all 4918
imp 4919 89
imp 4915 4920
imp 4921 89
* 3273 1
= 4923 3125
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
= 2865 4009
imp 4929 89
all 4930
imp 4931 89
+ 4014 288
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
imp 4006 4941
imp 4942 89
imp 4943 89
imp 1008 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
= 208 3125
+ 2532 1
= 4954 4715
imp 4955 89
all 4956
imp 4957 89
+ 4720 2531
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 4712 4967
imp 4968 89
imp 4969 89
imp 1008 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4953 4978
imp 4952 4979
imp 4928 4980
imp 4922 4981
= 329 3445
imp 4983 89
all 4984
imp 4985 89
= 1 3445
imp 335 4987
imp 3671 4988
all 4989
imp 4990 89
imp 4986 4991
imp 4992 89
* 3445 1
= 4994 3273
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
= 208 3273
= 2530 4792
imp 5001 89
all 5002
imp 5003 89
+ 4797 2528
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 89
imp 4789 5013
imp 5014 89
imp 5015 89
imp 1008 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5000 5024
imp 4179 5025
imp 4999 5026
imp 4993 5027
all 5028
= 329 3618
imp 5030 89
all 5031
imp 5032 89
= 1 3618
imp 335 5034
imp 3845 5035
all 5036
imp 5037 89
imp 5033 5038
imp 5039 89
* 3618 1
= 5041 127
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
= 208 3445
* 4772 1287
= 184 5048
imp 5049 89
all 5050
imp 5051 89
* 4845 1432
= 59 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 1033
all 5058
imp 5059 1053
imp 5059 89
imp 5061 1067
imp 5062 89
imp 5060 5063
imp 5064 89
imp 1027 5065
imp 5052 5066
all 5067
all 5068
* 3941 288
s 5070
* 5071 5
s 5072
= 2530 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 2528
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 5086 89
imp 5069 5087
imp 5088 89
imp 5089 89
imp 1008 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5047 5098
imp 2589 5099
imp 5046 5100
imp 5040 5101
all 5102
all 5103
spec 2680 2847 3114
spec 5104 2142 5105
spec 5029 5 5106
spec 4982 1 5107
mp 4911 5108 3114
mp 4900 5109 3114
mp 3885 5110 3114
refl 2847
law 5112
subst 4905 2847 208 3114 5113
mp 4894 5111 5114
mp 4667 4893 5115
refl 1028
law 5117
subst 4643 1028 64 5116 5118
* 5 17
* 5120 1028
* 5121 1
= 5122 4641
* 2847 142
= 1 1982
refl 1465
law 5126
subst 5125 1465 5124 3114 5127
* 3125 288
* 5121 5129
= 5130 1
* 288 2847
* 142 5132
* 5 5133
* 1 5134
= 1 4641
= 4641 1
* 142 288
* 5 5138
* 4627 5139
* 288 1028
* 17 5141
* 4629 5142
= 5143 1
* 2847 5139
* 1 5145
* 3125 5142
* 5 5147
= 5148 59
= 5147 1
* 2847 5138
* 5 5151
* 3125 5141
* 17 5153
= 5154 70
= 5153 1
* 2847 288
* 142 5157
* 3125 1028
* 288 5159
= 5160 751
* 1 3125
= 4895 5162
spec 66 2847 3114
spec 5163 288 5164
refl 5158
law 5166
subst 5161 5157 5132 5165 5167
* 142 2847
* 5169 288
* 288 3125
* 5171 1
* 288 4895
= 5172 5173
* 1028 5
* 5175 1
* 1028 59
= 5176 5177
all 5178
spec 86 142 3114
spec 5179 2847 5180
spec 5174 288 5181
* 5124 288
* 5129 1028
= 5184 4637
spec 5163 142 5164
refl 5183
law 5187
subst 5185 5124 5169 5186 5188
= 1 5184
* 5129 1
* 3125 751
= 5191 5192
* 3273 5
* 5194 1
* 3273 59
= 5195 5196
all 5197
spec 86 2847 3114
spec 5198 142 5199
spec 5193 288 5200
subst 5190 5183 5151 5201 5188
subst 5156 5183 5170 5189 5202
subst 5156 5170 5158 5182 5203
subst 5156 5158 5133 5168 5204
refl 5152
law 5206
subst 5155 5151 5133 5205 5207
* 5 2847
* 5209 5138
* 17 3125
* 5211 1
* 17 4895
= 5212 5213
* 163 1
* 127 59
= 5215 5216
all 5217
spec 86 5 3114
spec 5218 2847 5219
spec 5214 5138 5220
* 2847 5
* 5222 5138
* 3125 17
* 5224 5141
* 1 5141
= 5225 5226
spec 5163 5 5164
refl 5223
law 5229
subst 5227 5222 5209 5228 5230
= 1 5225
* 5224 1
* 3125 70
= 5233 5234
spec 5198 5 5199
spec 5235 5138 5236
subst 5232 5223 5145 5237 5230
subst 5150 5223 5210 5231 5238
subst 5150 5210 5152 5221 5239
subst 5150 5152 5134 5208 5240
refl 5146
law 5242
subst 5149 5145 5134 5241 5243
* 4629 1
* 5 4895
= 5245 5246
spec 86 1 3114
spec 85 2847 5248
spec 5247 5139 5249
subst 5144 5146 5135 5244 5250
= 4641 5245
= 4640 1
* 5 1672
* 17 1677
= 5255 70
= 3013 4637
spec 66 288 3114
spec 5257 142 5258
refl 5254
law 5260
subst 5256 1672 5138 5259 5261
* 4639 1
* 17 3013
= 5263 5264
spec 5218 288 5219
spec 5265 142 5266
subst 5253 5254 5139 5262 5267
refl 4634
law 5269
subst 5252 4633 5139 5268 5270
subst 5137 5140 5135 5251 5271
subst 5136 4634 5135 5272 5270
* 1 4632
* 5274 5169
* 5 4639
* 5276 5171
= 5277 1
* 4632 5169
* 1 5279
* 4639 5171
* 5 5281
= 5282 59
= 5281 1
* 288 5169
* 5 5285
* 1028 5171
* 17 5287
= 5288 70
= 5287 1
* 5138 2847
* 5141 1
* 288 3013
= 5292 5293
spec 5179 288 5180
spec 5294 2847 5295
* 1672 2847
* 1677 3125
= 5298 5162
refl 5297
law 5300
subst 5299 1672 5138 5259 5301
= 1 5298
* 1677 1
* 1028 751
= 5304 5305
* 1287 5
* 5307 1
* 1287 59
= 5308 5309
all 5310
spec 86 288 3114
spec 5311 142 5312
spec 5306 2847 5313
subst 5303 5297 5285 5314 5301
subst 5290 5297 5291 5302 5315
subst 5290 5291 5133 5296 5316
refl 5286
law 5318
subst 5289 5285 5133 5317 5319
spec 5265 5169 5266
subst 5284 5286 5134 5320 5321
refl 5280
law 5323
subst 5283 5279 5134 5322 5324
* 5276 1
* 5 5263
= 5326 5327
spec 85 4632 5248
spec 5328 5169 5329
subst 5278 5280 5135 5325 5330
* 5274 5124
* 5276 5129
= 5333 5326
refl 5332
law 5335
subst 5334 5124 5169 5186 5336
* 1 5129
= 5130 5338
* 64 288
* 5120 1
* 5 70
= 5341 5342
spec 85 5 5248
spec 5343 288 5344
* 5340 5124
refl 5346
law 5347
subst 5339 5340 5274 5345 5348
subst 5131 5332 5275 5337 5349
subst 5131 5275 5135 5331 5350
subst 5131 5135 4634 5273 5351
subst 5123 5124 1465 5128 5352
subst 4642 64 1028 5119 5353
refl 4624
law 5355
subst 4636 4624 4634 5354 5356
= 5245 4641
= 1 899
= 3244 3686
imp 5360 89
all 5361
imp 5362 89
+ 3691 1432
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
imp 5371 89
imp 3683 5372
imp 5373 89
imp 5374 89
imp 1008 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
= 751 2142
imp 5384 89
all 5385
imp 5386 89
imp 2901 1032
imp 3129 5388
all 5389
imp 5390 89
imp 5387 5391
imp 5392 89
imp 5393 89
imp 3927 5394
imp 5395 89
= 3013 3125
imp 5397 89
all 5398
imp 5399 89
= 3013 2847
imp 5401 89
all 5402
imp 5403 89
imp 3129 1703
imp 3326 5405
all 5406
imp 5407 89
imp 5404 5408
imp 5409 89
imp 5410 89
imp 5400 5411
imp 5412 89
= 2815 3961
imp 5414 89
all 5415
imp 5416 89
+ 3966 1028
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 3958 5426
imp 5427 89
imp 5428 89
imp 1008 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
* 70 288
= 899 5438
imp 4058 5439
imp 4952 5440
imp 5437 5441
imp 3243 5442
imp 5413 5443
= 3031 3273
imp 5445 89
all 5446
imp 5447 89
= 3031 3125
imp 5449 89
all 5450
imp 5451 89
imp 3326 1503
imp 3498 5453
all 5454
imp 5455 89
imp 5452 5456
imp 5457 89
imp 5458 89
imp 5448 5459
imp 5460 89
= 3219 4715
imp 5462 89
all 5463
imp 5464 89
+ 4720 1287
= 17 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5465 5471
imp 5472 89
imp 5473 89
imp 4712 5474
imp 5475 89
imp 5476 89
imp 1008 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
= 529 4009
imp 5486 89
all 5487
imp 5488 89
+ 4014 127
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 4006 5498
imp 5499 89
imp 5500 89
imp 1008 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
* 59 1028
= 1672 5510
imp 5509 5511
imp 4179 5512
imp 5485 5513
imp 3268 5514
imp 5461 5515
all 5516
= 3398 3445
imp 5518 89
all 5519
imp 5520 89
= 3398 3273
imp 5522 89
all 5523
imp 5524 89
imp 3498 1750
imp 3671 5526
all 5527
imp 5528 89
imp 5525 5529
imp 5530 89
imp 5531 89
imp 5521 5532
imp 5533 89
= 2865 4792
imp 5535 89
all 5536
imp 5537 89
+ 4797 288
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 4789 5547
imp 5548 89
imp 5549 89
imp 1008 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
= 184 4085
imp 5559 89
all 5560
imp 5561 89
= 59 4772
imp 5563 89
all 5564
imp 5565 89
imp 5566 1033
all 5567
imp 5568 1053
imp 5568 89
imp 5570 1067
imp 5571 89
imp 5569 5572
imp 5573 89
imp 1027 5574
imp 5562 5575
all 5576
all 5577
s 3792
* 5579 5
s 5580
= 484 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 142
= 17 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
imp 5594 89
imp 5578 5595
imp 5596 89
imp 5597 89
imp 1008 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
= 529 4154
imp 5607 89
all 5608
imp 5609 89
+ 4159 127
= 17 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5610 5616
imp 5617 89
imp 5618 89
imp 4151 5619
imp 5620 89
imp 5621 89
imp 1008 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
* 1028 17
= 5631 3563
imp 5630 5632
imp 5606 5633
imp 5558 5634
imp 3440 5635
imp 5534 5636
all 5637
all 5638
= 3571 3618
imp 5640 89
all 5641
imp 5642 89
= 3571 3445
imp 5644 89
all 5645
imp 5646 89
imp 3671 2190
imp 3845 5648
all 5649
imp 5650 89
imp 5647 5651
imp 5652 89
imp 5653 89
imp 5643 5654
imp 5655 89
= 184 4773
imp 5657 89
all 5658
imp 5659 89
imp 5660 4859
all 5661
all 5662
s 3942
* 5664 5
s 5665
= 2865 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 288
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
imp 5679 89
imp 5663 5680
imp 5681 89
imp 5682 89
imp 1008 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
= 184 4772
imp 5692 89
all 5693
imp 5694 89
= 59 4845
imp 5696 89
all 5697
imp 5698 89
imp 5699 1033
all 5700
imp 5701 1053
imp 5701 89
imp 5703 1067
imp 5704 89
imp 5702 5705
imp 5706 89
imp 1027 5707
imp 5695 5708
all 5709
all 5710
s 3941
* 5712 5
s 5713
= 484 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 142
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
imp 5711 5728
imp 5729 89
imp 5730 89
imp 1008 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
= 529 5581
imp 5740 89
all 5741
imp 5742 89
+ 5586 127
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
imp 5578 5752
imp 5753 89
imp 5754 89
imp 1008 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 847 3737
imp 5763 5764
imp 5739 5765
imp 5691 5766
imp 3366 5767
imp 5656 5768
all 5769
all 5770
all 5771
= 751 3792
imp 5773 89
all 5774
imp 5775 89
= 751 3618
imp 5777 89
all 5778
imp 5779 89
imp 3845 1032
imp 3994 5781
all 5782
imp 5783 89
imp 5780 5784
imp 5785 89
imp 5786 89
imp 5776 5787
imp 5788 89
= 184 4846
imp 5790 89
all 5791
imp 5792 89
v n22
* 5794 4845
= 59 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 1033
all 5800
imp 5801 1053
imp 5801 89
imp 5803 1067
imp 5804 89
imp 5802 5805
imp 5806 89
imp 1027 5807
imp 5793 5808
all 5809
all 5810
s 4696
* 5812 5
s 5813
= 2865 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 288
= 17 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 89
imp 5811 5828
imp 5829 89
imp 5830 89
imp 1008 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 184 4845
imp 5840 89
all 5841
imp 5842 89
= 59 5794
imp 5844 89
all 5845
imp 5846 89
imp 5847 1033
all 5848
imp 5849 1053
imp 5849 89
imp 5851 1067
imp 5852 89
imp 5850 5853
imp 5854 89
imp 1027 5855
imp 5843 5856
all 5857
all 5858
s 4085
* 5860 5
s 5861
= 484 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 142
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 89
imp 5859 5876
imp 5877 89
imp 5878 89
imp 1008 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
= 529 5714
imp 5888 89
all 5889
imp 5890 89
+ 5719 127
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 5899 89
imp 5711 5900
imp 5901 89
imp 5902 89
imp 1008 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 2990
imp 5887 5912
imp 5839 5913
imp 2842 5914
imp 5789 5915
all 5916
all 5917
all 5918
all 5919
= 751 3941
imp 5921 89
all 5922
imp 5923 89
imp 4139 2799
all 5925
imp 5926 89
imp 2798 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
* 5794 1982
= 184 5933
imp 5934 89
all 5935
imp 5936 89
v n23
* 5938 2142
= 59 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 1033
all 5944
imp 5945 1053
imp 5945 89
imp 5947 1067
imp 5948 89
imp 5946 5949
imp 5950 89
imp 1027 5951
imp 5937 5952
all 5953
all 5954
* 4772 1432
s 5956
* 5957 5
s 5958
= 2865 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 288
= 17 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
imp 5972 89
imp 5955 5973
imp 5974 89
imp 5975 89
imp 1008 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
= 184 5794
imp 5985 89
all 5986
imp 5987 89
= 59 5938
imp 5989 89
all 5990
imp 5991 89
imp 5992 1033
all 5993
imp 5994 1053
imp 5994 89
imp 5996 1067
imp 5997 89
imp 5995 5998
imp 5999 89
imp 1027 6000
imp 5988 6001
all 6002
all 6003
s 4772
* 6005 5
s 6006
= 484 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 142
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 89
imp 6004 6021
imp 6022 89
imp 6023 89
imp 1008 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 2991
imp 5984 6033
imp 2842 6034
imp 5932 6035
all 6036
all 6037
all 6038
all 6039
all 6040
spec 6041 1982 3114
spec 5920 142 6042
spec 5772 127 6043
spec 5639 17 6044
spec 5517 5 6045
spec 5444 288 6046
mp 5396 6047 3114
mp 2842 6048 3114
mp 3837 6049 3114
mp 3885 6050 3114
mp 5383 6051 3114
refl 847
law 6053
subst 5359 847 4633 6052 6054
subst 5358 4633 847 6055 5270
subst 4631 4634 4624 5357 6056
* 1 1432
= 6058 4630
* 1 127
= 1 1465
* 3792 1465
= 184 6062
imp 6063 89
all 6064
imp 6065 89
= 59 4080
imp 6067 89
all 6068
imp 6069 89
imp 6070 1033
all 6071
imp 6072 1053
imp 6072 89
imp 6074 1067
imp 6075 89
imp 6073 6076
imp 6077 89
imp 1027 6078
imp 6066 6079
all 6080
all 6081
* 127 1028
s 6083
+ 6084 1
* 3445 1287
s 6086
* 6087 5
s 6088
= 6085 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 6083
= 17 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
imp 6102 89
imp 6082 6103
imp 6104 89
imp 6105 89
imp 1008 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
+ 3339 1
= 6115 6089
imp 6116 89
all 6117
imp 6118 89
+ 6094 2142
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 6082 6128
imp 6129 89
imp 6130 89
imp 1008 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
+ 3511 1
= 6140 4106
imp 6141 89
all 6142
imp 6143 89
+ 4111 2847
= 17 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
imp 6152 89
imp 4102 6153
imp 6154 89
imp 6155 89
imp 1008 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
= 529 4106
imp 6165 89
all 6166
imp 6167 89
+ 4111 127
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 6176 89
imp 4102 6177
imp 6178 89
imp 6179 89
imp 1008 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 1465 1
imp 6188 6189
imp 6164 6190
= 184 4086
imp 6192 89
all 6193
imp 6194 89
* 4772 2847
= 59 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 1033
all 6201
imp 6202 1053
imp 6202 89
imp 6204 1067
imp 6205 89
imp 6203 6206
imp 6207 89
imp 1027 6208
imp 6195 6209
all 6210
all 6211
s 6062
* 6213 5
s 6214
= 484 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 142
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
imp 6228 89
imp 6212 6229
imp 6230 89
imp 6231 89
imp 1008 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
= 529 6215
imp 6241 89
all 6242
imp 6243 89
+ 6220 127
= 17 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
imp 6252 89
imp 6212 6253
imp 6254 89
imp 6255 89
imp 1008 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 119
imp 6240 6265
all 6266
* 4845 3125
= 59 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 1033
all 6273
imp 6274 1053
imp 6274 89
imp 6276 1067
imp 6277 89
imp 6275 6278
imp 6279 89
imp 1027 6280
imp 1746 6281
all 6282
all 6283
imp 6284 1821
imp 6285 89
imp 6286 89
imp 1008 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6284 1778
imp 6296 89
imp 6297 89
imp 1008 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 119
imp 6295 6307
all 6308
all 6309
spec 1837 5124 3114
spec 6310 5124 6311
spec 6267 1432 6312
spec 6191 6060 6313
imp 1280 1072
all 6315
all 6316
* 443 5
s 6318
= 6140 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 2847
= 17 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
imp 6332 89
imp 6317 6333
imp 6334 89
imp 6335 89
imp 1008 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
subst 6344 1465 5124 3114 3114
mp 6139 6314 6345
= 4895 288
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
= 4923 1028
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
* 127 1287
s 6357
+ 6358 1
= 6359 4106
imp 6360 89
all 6361
imp 6362 89
+ 4111 6357
= 17 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 89
imp 4102 6372
imp 6373 89
imp 6374 89
imp 1008 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 4953 6383
imp 3243 6384
imp 6356 6385
imp 4922 6386
= 4994 1287
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
= 2530 6215
imp 6393 89
all 6394
imp 6395 89
+ 6220 2528
= 17 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
imp 6404 89
imp 6212 6405
imp 6406 89
imp 6407 89
imp 1008 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 5000 6416
imp 2941 6417
imp 6392 6418
imp 4993 6419
all 6420
spec 5104 142 5105
spec 6421 127 6422
spec 6387 1 6423
mp 4911 6424 3114
= 3013 5
imp 6426 89
all 6427
imp 6428 89
= 4923 5
imp 6430 89
all 6431
imp 6432 89
imp 6429 6433
imp 6355 6434
= 4994 17
imp 6436 89
all 6437
imp 6438 89
= 4994 5
imp 6440 89
all 6441
imp 6442 89
imp 261 6443
imp 6439 6444
all 6445
spec 391 2847 3114
spec 6446 142 6447
spec 6435 2142 6448
mp 6350 6449 3114
mp 3927 3114 3114
intro 6451
intro 6452
mp 5395 3114 6453
intro 6454
dne 6455
mp 3927 6450 6456
mp 4899 3114 6457
intro 6458
mp 6351 6425 6459
mp 2842 6460 3114
mp 4894 6461 5114
mp 6114 6346 6462
refl 1432
law 6464
subst 6061 1432 6060 6463 6465
* 5 142
* 6467 1
= 6468 4630
* 2847 17
= 1 1432
* 3792 3619
= 184 6472
imp 6473 89
all 6474
imp 6475 89
* 3941 3793
= 59 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 1033
all 6482
imp 6483 1053
imp 6483 89
imp 6485 1067
imp 6486 89
imp 6484 6487
imp 6488 89
imp 1027 6489
imp 6476 6490
all 6491
all 6492
* 3445 288
s 6494
+ 6495 1
* 3445 3274
s 6497
* 6498 5
s 6499
= 6496 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 6494
= 17 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6513 89
imp 6493 6514
imp 6515 89
imp 6516 89
imp 1008 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
= 3589 6500
imp 6526 89
all 6527
imp 6528 89
+ 6505 1982
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 89
imp 6493 6538
imp 6539 89
imp 6540 89
imp 1008 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
= 184 6477
imp 6550 89
all 6551
imp 6552 89
* 4085 3942
= 59 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 1033
all 6559
imp 6560 1053
imp 6560 89
imp 6562 1067
imp 6563 89
imp 6561 6564
imp 6565 89
imp 1027 6566
imp 6553 6567
all 6568
all 6569
* 3618 3446
s 6571
* 6572 5
s 6573
= 6115 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 2142
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 6570 6588
imp 6589 89
imp 6590 89
imp 1008 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
= 529 6574
imp 6600 89
all 6601
imp 6602 89
+ 6579 127
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 6570 6612
imp 6613 89
imp 6614 89
imp 1008 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
= 1432 1
imp 6623 6624
imp 6599 6625
= 184 6554
imp 6627 89
all 6628
imp 6629 89
* 4772 4696
= 59 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 1033
all 6636
imp 6637 1053
imp 6637 89
imp 6639 1067
imp 6640 89
imp 6638 6641
imp 6642 89
imp 1027 6643
imp 6630 6644
all 6645
all 6646
s 6472
* 6648 5
s 6649
= 484 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 142
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
imp 6663 89
imp 6647 6664
imp 6665 89
imp 6666 89
imp 1008 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
= 529 6650
imp 6676 89
all 6677
imp 6678 89
+ 6655 127
= 17 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
imp 6687 89
imp 6647 6688
imp 6689 89
imp 6690 89
imp 1008 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 119
imp 6675 6700
all 6701
* 4845 4773
= 59 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 1033
all 6708
imp 6709 1053
imp 6709 89
imp 6711 1067
imp 6712 89
imp 6710 6713
imp 6714 89
imp 1027 6715
imp 1746 6716
all 6717
all 6718
imp 6719 1821
imp 6720 89
imp 6721 89
imp 1008 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6719 1778
imp 6731 89
imp 6732 89
imp 1008 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 119
imp 6730 6742
all 6743
all 6744
* 2847 2143
spec 1837 6746 3114
spec 6745 6746 6747
spec 6702 1287 6748
spec 6626 6470 6749
= 6115 6319
imp 6751 89
all 6752
imp 6753 89
+ 6324 2142
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 6317 6763
imp 6764 89
imp 6765 89
imp 1008 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
* 2848 1982
* 3174 2142
= 6776 1
* 2142 2847
* 1982 6778
* 3125 2848
= 1 6780
= 6780 1
* 1982 2142
* 2847 6783
* 3125 6778
= 6785 1
* 1982 2848
* 2142 3174
* 2142 1
= 6788 6789
spec 5163 2142 5164
refl 6787
law 6792
subst 6790 2848 6778 6791 6793
* 1982 2847
* 6795 2142
* 2142 3125
* 6797 1
* 2142 4895
= 6798 6799
* 5222 1
* 2847 59
= 6801 6802
all 6803
spec 86 1982 3114
spec 6804 2847 6805
spec 6800 2142 6806
* 4285 2142
* 4290 2847
= 6809 4627
spec 5163 1982 5164
refl 6808
law 6812
subst 6810 4285 6795 6811 6813
= 1 6809
* 4290 1
* 3125 6789
= 6816 6817
spec 5198 1982 5199
spec 6818 2142 6819
subst 6815 6808 6784 6820 6813
subst 6786 6808 6796 6814 6821
subst 6786 6796 6787 6807 6822
subst 6786 6787 6779 6794 6823
= 6780 4895
= 4564 4627
spec 66 2142 3114
spec 6826 1982 6827
refl 6746
law 6829
subst 6825 2143 6783 6828 6830
subst 6782 6784 6779 6824 6831
subst 6781 6746 6779 6832 6830
* 6778 1982
* 2847 3125
* 6835 2142
= 6836 1
* 2142 6795
* 2847 6797
= 6839 1
* 6783 2847
* 6778 1
* 2142 4564
= 6842 6843
spec 6804 2142 6805
spec 6844 2847 6845
* 2143 2847
* 2848 3125
= 6848 5162
refl 6847
law 6850
subst 6849 2143 6783 6828 6851
= 1 6848
* 2848 1
* 2847 6789
= 6854 6855
* 3125 5
* 6857 1
* 3125 59
= 6858 6859
all 6860
spec 86 2142 3114
spec 6861 1982 6862
spec 6856 2847 6863
subst 6853 6847 6838 6864 6851
subst 6840 6847 6841 6852 6865
subst 6840 6841 6779 6846 6866
* 2142 4285
* 2847 4290
= 6869 4564
refl 6868
law 6871
subst 6870 4285 6795 6811 6872
* 6835 1
* 2847 4895
= 6874 6875
spec 6861 2847 6862
spec 6876 1982 6877
subst 6837 6868 6838 6873 6878
subst 6837 6838 6779 6867 6879
* 1 2142
= 6776 6881
refl 6775
law 6883
subst 6882 2848 6778 6791 6884
subst 6777 6834 6779 6880 6885
subst 6777 6779 6746 6833 6886
subst 6774 6775 6746 6887 3114
mp 6549 6750 6888
imp 6476 3806
all 6890
all 6891
imp 6892 6514
imp 6893 89
imp 6894 89
imp 1008 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6553 3955
all 6904
all 6905
imp 6906 6612
imp 6907 89
imp 6908 89
imp 1008 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 6623
imp 1425 4709
all 6919
all 6920
imp 6921 1516
imp 6922 89
imp 6923 89
imp 1008 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 1425 6644
all 6933
all 6934
imp 6935 1516
imp 6936 89
imp 6937 89
imp 1008 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6932 6946
all 6947
= 4895 2848
imp 6949 89
all 6950
imp 6951 89
imp 1425 5066
all 6953
all 6954
imp 6955 1516
imp 6956 89
imp 6957 89
imp 1008 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 1527 6966
all 6967
all 6968
imp 6433 6969
spec 2700 2847 3114
spec 6970 2143 6971
= 1 2848
refl 2143
law 6974
subst 6973 2143 6783 6828 6975
= 4895 2142
imp 6977 89
all 6978
imp 6979 89
= 4923 2847
imp 6981 89
all 6982
imp 6983 89
= 4923 5222
imp 6985 89
all 6986
imp 6987 89
imp 6984 6988
= 4994 69
imp 6990 89
all 6991
imp 6992 89
imp 6439 6993
all 6994
spec 1103 2847 3114
spec 6995 1982 6996
spec 6989 2142 6997
= 4895 1982
imp 6999 89
all 7000
imp 7001 89
= 4923 2142
imp 7003 89
all 7004
imp 7005 89
= 6789 5
imp 7007 89
all 7008
imp 7009 89
imp 7010 6433
imp 7006 7011
spec 6446 1465 6447
spec 7012 1982 7013
= 5124 5124
= 4895 5129
imp 7016 89
spec 7017 142 3114
refl 5124
law 7019
mp 7015 7018 7020
intro 7021
subst 6433 5124 1465 5128 7022
mp 7002 7014 7023
imp 3278 3755
all 7025
imp 7026 89
imp 3754 7027
= 3746 3174
imp 7029 89
all 7030
imp 7031 89
imp 7028 89
imp 7033 89
imp 7032 7034
mp 7033 3114 3114
intro 7036
intro 7037
mp 7035 3114 7038
intro 7039
dne 7040
mp 3754 3114 3114
intro 7042
intro 7043
mp 7028 7041 7044
intro 7045
dne 7046
mp 3754 7024 7047
mp 6980 6998 7048
subst 6433 6783 2143 6976 7049
mp 6952 6972 7050
spec 6948 6746 7051
spec 6918 6470 7052
* 288 3793
= 184 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 3955
all 7059
all 7060
* 127 3446
s 7062
* 7063 5
s 7064
= 6085 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 6083
= 17 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
imp 7078 89
imp 7061 7079
imp 7080 89
imp 7081 89
imp 1008 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
= 529 3961
imp 7091 89
all 7092
imp 7093 89
+ 3966 127
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 89
imp 3958 7103
imp 7104 89
imp 7105 89
imp 1008 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
* 288 3942
= 184 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 4709
all 7120
all 7121
* 127 3619
s 7123
* 7124 5
s 7125
= 2530 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 2528
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
imp 7139 89
imp 7122 7140
imp 7141 89
imp 7142 89
imp 1008 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
all 7151
imp 7114 7152
spec 2562 2143 3114
spec 7153 17 7154
mp 3837 7155 3114
spec 7090 2847 7156
mp 6903 7053 7157
mp 6525 6889 7158
refl 1287
law 7160
subst 6471 1287 6470 7159 7161
* 3125 127
* 6467 7163
= 7164 1
* 127 2847
* 17 7166
* 1 7167
= 1 4630
* 4627 1648
* 4629 2528
= 7171 1
* 2847 1648
* 1 7173
* 3125 2528
* 5 7175
= 7176 59
= 7175 1
* 2847 127
* 17 7179
* 3125 142
* 127 7181
= 7182 379
spec 5163 127 5164
refl 7180
law 7185
subst 7183 7179 7166 7184 7186
* 17 2847
* 7188 127
* 127 3125
* 7190 1
* 127 4895
= 7191 7192
* 782 1
* 142 59
= 7194 7195
all 7196
spec 86 17 3114
spec 7197 2847 7198
spec 7193 127 7199
* 6470 127
* 7163 142
* 1 142
= 7202 7203
spec 5163 17 5164
refl 7201
law 7206
subst 7204 6470 7188 7205 7207
= 1 7202
* 7163 1
* 3125 379
= 7210 7211
spec 5198 17 5199
spec 7212 127 7213
subst 7209 7201 7173 7214 7207
subst 7178 7201 7189 7208 7215
subst 7178 7189 7180 7200 7216
subst 7178 7180 7167 7187 7217
refl 7174
law 7219
subst 7177 7173 7167 7218 7220
spec 5247 1648 5249
subst 7172 7174 7168 7221 7222
= 4630 5245
= 784 7203
spec 66 127 3114
spec 7225 17 7226
refl 4628
law 7228
subst 7224 847 1648 7227 7229
subst 4631 7170 7168 7223 7230
subst 7169 4628 7168 7231 7229
* 6060 7188
* 6467 7190
= 7234 1
* 127 7188
* 1 7236
* 142 7190
* 5 7238
= 7239 59
= 7238 1
* 1648 2847
* 2528 1
* 127 784
= 7243 7244
spec 7197 127 7198
spec 7245 2847 7246
* 847 2847
* 899 3125
= 7249 5162
refl 7248
law 7251
subst 7250 847 1648 7227 7252
= 1 7249
* 899 1
* 142 379
= 7255 7256
* 749 1
* 288 59
= 7258 7259
all 7260
spec 86 127 3114
spec 7261 17 7262
spec 7257 2847 7263
subst 7254 7248 7236 7264 7252
subst 7241 7248 7242 7253 7265
subst 7241 7242 7167 7247 7266
refl 7237
law 7268
subst 7240 7236 7167 7267 7269
* 5 784
= 6468 7271
spec 85 127 5248
spec 7272 7188 7273
subst 7235 7237 7168 7270 7274
= 7164 6468
* 6060 6470
refl 7277
law 7278
subst 7276 6470 7188 7205 7279
subst 7165 7233 7168 7275 7280
subst 7165 7168 4628 7232 7281
subst 6469 6470 1287 7162 7282
subst 6059 6060 1432 6466 7283
subst 4626 4628 4624 6057 7284
mp 4625 3114 7285
intro 7286
gen 7287
mp 4572 4623 7288
intro 7289
dne 7290
mp 4559 3114 7291
intro 7292
= 2590 1
* 2142 2142
* 7295 69
* 2847 2847
* 7297 847
= 7298 1
* 7203 127
* 7295 7300
= 1 4624
* 1 288
* 7303 1465
* 7297 4633
= 7304 7305
= 1 1028
* 3273 127
s 7308
+ 7309 1
= 7310 3812
imp 7311 89
all 7312
imp 7313 89
+ 3817 7308
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 3809 7323
imp 7324 89
imp 7325 89
imp 1008 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
= 3244 3812
imp 7335 89
all 7336
imp 7337 89
+ 3817 1432
= 17 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 7346 89
imp 3809 7347
imp 7348 89
imp 7349 89
imp 1008 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7114 3058
imp 4691 7359
= 484 4715
imp 7361 89
all 7362
imp 7363 89
+ 4720 142
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 7372 89
imp 4712 7373
imp 7374 89
imp 7375 89
imp 1008 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 4764 119
imp 7384 7385
all 7386
imp 1746 4786
all 7388
all 7389
imp 7390 1821
imp 7391 89
imp 7392 89
imp 1008 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7390 1778
imp 7402 89
imp 7403 89
imp 1008 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 119
imp 7401 7413
all 7414
all 7415
spec 1837 2143 3114
spec 7416 2143 7417
spec 7387 288 7418
spec 7360 6789 7419
mp 7358 7420 3114
imp 3791 3680
all 7422
all 7423
imp 7424 7323
imp 7425 89
imp 7426 89
imp 1008 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 3940 3854
all 7436
all 7437
imp 7438 7103
imp 7439 89
imp 7440 89
imp 1008 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 7114
imp 1425 4003
all 7451
all 7452
imp 7453 1516
imp 7454 89
imp 7455 89
imp 1008 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 6932
all 7465
= 4895 5
imp 7467 89
all 7468
imp 7469 89
= 59 5956
imp 7471 89
all 7472
imp 7473 89
imp 7474 1033
all 7475
imp 7476 1053
imp 7476 89
imp 7478 1067
imp 7479 89
imp 7477 7480
imp 7481 89
imp 1027 7482
imp 1425 7483
all 7484
all 7485
imp 7486 1516
imp 7487 89
imp 7488 89
imp 1008 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 1527 7497
all 7498
all 7499
imp 7470 7500
spec 2700 2142 3114
spec 7501 1982 7502
mp 4568 7503 3114
spec 7466 2143 7504
spec 7450 6789 7505
* 288 3618
= 184 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 3854
all 7512
all 7513
* 127 3273
s 7515
* 7516 5
s 7517
= 2530 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 2528
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
imp 7531 89
imp 7514 7532
imp 7533 89
imp 7534 89
imp 1008 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
* 288 3792
= 184 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 4003
all 7549
all 7550
* 127 3445
s 7552
* 7553 5
s 7554
= 2530 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 2528
= 17 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
imp 7568 89
imp 7551 7569
imp 7570 89
imp 7571 89
imp 1008 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
all 7580
imp 4058 7581
spec 2562 1982 3114
spec 7582 1 7583
mp 3909 7584 3114
spec 7543 2142 7585
mp 7435 7506 7586
mp 7334 7421 7587
refl 288
law 7589
subst 7307 288 6789 7588 7590
* 5222 288
* 7592 1
= 7593 7305
subst 6061 1432 4562 3114 6465
* 7592 5124
= 7596 1
* 142 7295
* 127 7598
* 1 7599
= 1 7305
= 7305 1
* 1 2528
* 7295 7603
* 7297 5139
= 7605 1
* 142 2142
* 127 7607
* 1 7608
* 2142 7609
* 2847 5134
= 7611 1
* 2142 7608
* 1 7613
* 2847 5133
* 5 7615
= 7616 59
= 7615 1
* 2142 7607
* 127 7619
* 2847 5132
* 142 7621
= 7622 784
= 7621 1
* 7607 2142
* 5132 1
* 288 4564
= 7626 7627
spec 5179 2142 5180
spec 7628 2142 7629
* 2142 142
* 7631 2142
* 5157 2847
= 7633 4627
spec 6826 142 6827
refl 7632
law 7636
subst 7634 7631 7607 7635 7637
= 1 7633
* 5157 1
* 2847 751
= 7640 7641
spec 6861 142 6862
spec 7642 2142 7643
subst 7639 7632 7619 7644 7637
subst 7624 7632 7625 7638 7645
subst 7624 7625 7598 7630 7646
refl 7620
law 7648
subst 7623 7619 7598 7647 7649
* 127 2142
* 7651 7607
* 5169 1
* 142 4564
= 7653 7654
spec 7261 2142 7262
spec 7655 7607 7656
* 4562 7607
* 5124 5132
* 1 5132
= 7659 7660
spec 6826 127 6827
refl 7658
law 7663
subst 7661 4562 7651 7662 7664
= 1 7659
* 5124 1
* 2847 784
= 7667 7668
spec 6861 127 6862
spec 7669 7607 7670
subst 7666 7658 7613 7671 7664
subst 7618 7658 7652 7665 7672
subst 7618 7652 7620 7657 7673
subst 7618 7620 7599 7650 7674
refl 7614
law 7676
subst 7617 7613 7599 7675 7677
* 6881 7608
* 5209 1
* 5 4564
= 7680 7681
spec 85 2142 5248
spec 7682 7608 7683
* 6789 7608
* 5222 5133
* 1 5133
= 7686 7687
spec 6826 1 6827
refl 7685
law 7690
subst 7688 6789 6881 7689 7691
= 1 7686
spec 6861 1 6862
spec 6803 7608 7694
subst 7693 7685 7610 7695 7691
subst 7612 7685 7679 7692 7696
subst 7612 7679 7614 7684 7697
subst 7612 7614 7600 7678 7698
* 2142 7603
* 2142 7700
* 2847 5145
= 7702 4564
= 5145 1
* 2142 2528
* 1 7705
= 5152 59
= 5151 1
* 127 7631
= 5158 784
refl 7709
law 7711
subst 7710 7631 7607 7635 7712
* 7651 142
spec 7655 142 7656
* 4562 142
= 5183 7303
refl 7716
law 7718
subst 7717 4562 7651 7662 7719
= 1 5183
spec 7669 142 7670
subst 7721 7716 7705 7722 7719
subst 7708 7716 7714 7720 7723
subst 7708 7714 7709 7715 7724
subst 7708 7709 7608 7713 7725
refl 7706
law 7727
subst 7707 7705 7608 7726 7728
* 6881 2528
spec 7682 2528 7683
* 6789 2528
* 1 5138
= 5223 7733
refl 7732
law 7735
subst 7734 6789 6881 7689 7736
= 1 5223
spec 6803 2528 7694
subst 7738 7732 7700 7739 7736
subst 7704 7732 7730 7737 7740
subst 7704 7730 7706 7731 7741
subst 7704 7706 7609 7729 7742
refl 7701
law 7744
subst 7703 7700 7609 7743 7745
* 7297 1
* 2847 4564
= 7747 7748
spec 6861 2142 6862
spec 7749 7603 7750
subst 7606 7701 7610 7746 7751
subst 7606 7610 7600 7699 7752
= 7305 7747
= 4633 1
* 1 899
= 5254 59
= 751 7303
spec 66 142 3114
spec 7758 127 7759
refl 7756
law 7761
subst 7757 899 2528 7760 7762
* 4632 1
* 5 751
= 7764 7765
spec 85 142 5248
spec 7766 127 7767
subst 7755 7756 7603 7763 7768
refl 7301
law 7770
subst 7754 7300 7603 7769 7771
subst 7602 7604 7600 7753 7772
subst 7601 7301 7600 7773 7771
* 1 7607
* 7775 7651
* 5 5132
* 7777 5169
= 7778 1
* 7607 7651
* 1 7780
* 5132 5169
* 5 7782
= 7783 59
= 7782 1
* 127 7295
* 142 7786
* 142 7297
* 288 7788
= 7789 1
* 2528 7295
* 5138 1
* 142 751
= 7792 7793
spec 7261 142 7262
spec 7794 7295 7795
* 899 7295
* 1672 7297
* 1 7297
= 7798 7799
refl 7797
law 7801
subst 7800 899 2528 7760 7802
= 1 7798
* 1672 1
* 288 784
= 7805 7806
spec 5179 127 5180
spec 7807 7295 7808
subst 7804 7797 7787 7809 7802
subst 7790 7797 7791 7803 7810
subst 7790 7791 7599 7796 7811
* 2142 7651
* 142 7813
* 2847 5169
* 288 7815
= 7816 751
= 7815 1
* 7651 2142
spec 7655 2142 7656
* 4562 2142
* 5124 2847
= 7822 4627
refl 7821
law 7824
subst 7823 4562 7651 7662 7825
= 1 7822
spec 7669 2142 7670
subst 7827 7821 7813 7828 7825
subst 7818 7821 7819 7826 7829
subst 7818 7819 7786 7820 7830
refl 7814
law 7832
subst 7817 7813 7786 7831 7833
spec 7628 7651 7629
subst 7785 7814 7787 7834 7835
subst 7785 7787 7599 7812 7836
refl 7781
law 7838
subst 7784 7780 7599 7837 7839
* 7777 1
* 5 7626
= 7841 7842
spec 85 7607 5248
spec 7843 7651 7844
subst 7779 7781 7600 7840 7845
* 7775 4562
* 7777 5124
= 7848 7841
refl 7847
law 7850
subst 7849 4562 7651 7662 7851
* 1 5124
= 7596 7853
* 6789 142
= 7592 1
* 6881 142
* 5209 288
= 7858 1
* 1 7631
* 5 5157
= 7861 59
refl 7860
law 7863
subst 7862 7631 7607 7635 7864
spec 7682 142 7683
subst 7859 7860 7775 7865 7866
= 7592 7303
refl 7855
law 7869
subst 7868 6789 6881 7689 7870
subst 7856 7857 7775 7867 7871
* 7855 4562
refl 7873
law 7874
subst 7854 7855 7775 7872 7875
subst 7597 7847 7776 7852 7876
subst 7597 7776 7600 7846 7877
subst 7597 7600 7301 7774 7878
subst 7594 4562 1432 7595 7879
subst 7306 6789 288 7591 7880
refl 4558
law 7882
subst 7302 4558 7301 7881 7883
= 7747 7305
= 1 847
= 3219 3513
imp 7887 89
all 7888
imp 7889 89
+ 3518 1287
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 3510 7899
imp 7900 89
imp 7901 89
imp 1008 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
= 484 3638
imp 7911 89
all 7912
imp 7913 89
+ 3643 142
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 3635 7923
imp 7924 89
imp 7925 89
imp 1008 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 2141 1759
all 7935
all 7936
= 2865 2161
imp 7938 89
all 7939
imp 7940 89
+ 2166 288
= 17 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 89
imp 7937 7950
imp 7951 89
imp 7952 89
imp 1008 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
= 784 2142
imp 7962 89
all 7963
imp 7964 89
= 784 1982
imp 7966 89
all 7967
imp 7968 89
imp 2949 292
imp 2901 7970
all 7971
imp 7972 89
imp 7969 7973
imp 7974 89
imp 7975 89
imp 7965 7976
imp 7977 89
imp 3909 2990
imp 3885 7979
imp 3837 7980
imp 2842 7981
imp 5396 7982
* 59 288
= 899 7984
imp 4058 7985
imp 4034 7986
imp 5437 7987
imp 3243 7988
imp 5413 7989
all 7990
= 2865 4715
imp 7992 89
all 7993
imp 7994 89
+ 4720 288
= 17 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 89
imp 4712 8004
imp 8005 89
imp 8006 89
imp 1008 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
* 288 17
= 8016 5510
imp 5509 8017
imp 4179 8018
imp 8015 8019
imp 3268 8020
imp 5461 8021
all 8022
all 8023
= 2815 3144
imp 8025 89
all 8026
imp 8027 89
+ 3149 1028
= 17 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8028 8034
imp 8035 89
imp 8036 89
imp 3141 8037
imp 8038 89
imp 8039 89
imp 1008 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
= 847 3563
imp 5630 8049
imp 5606 8050
imp 5558 8051
imp 8048 8052
imp 5534 8053
all 8054
all 8055
all 8056
= 751 3445
imp 8058 89
all 8059
imp 8060 89
imp 3671 1032
imp 3845 8062
all 8063
imp 8064 89
imp 8061 8065
imp 8066 89
imp 8067 89
imp 5780 8068
imp 8069 89
imp 5763 2990
imp 5739 8071
imp 5691 8072
imp 2842 8073
imp 8070 8074
all 8075
all 8076
all 8077
all 8078
imp 3994 2799
all 8080
imp 8081 89
imp 2798 8082
imp 8083 89
imp 8084 89
imp 5776 8085
imp 8086 89
* 4845 1982
= 184 8088
imp 8089 89
all 8090
imp 8091 89
* 5794 2142
= 59 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 1033
all 8098
imp 8099 1053
imp 8099 89
imp 8101 1067
imp 8102 89
imp 8100 8103
imp 8104 89
imp 1027 8105
imp 8092 8106
all 8107
all 8108
* 4085 1432
s 8110
* 8111 5
s 8112
= 2865 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 288
= 17 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
imp 8126 89
imp 8109 8127
imp 8128 89
imp 8129 89
imp 1008 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 5887 2991
imp 8138 8139
imp 2842 8140
imp 8087 8141
all 8142
all 8143
all 8144
all 8145
all 8146
spec 8147 1465 3114
spec 8079 127 8148
spec 8057 17 8149
spec 8024 5 8150
spec 7991 1 8151
spec 7983 142 8152
mp 7978 8153 3114
mp 7961 8154 3114
mp 7934 8155 3114
mp 3909 8156 3114
mp 7910 8157 3114
refl 69
law 8159
subst 7886 69 7300 8158 8160
subst 7885 7300 69 8161 7771
subst 7299 7301 4558 7884 8162
* 1 1287
= 8164 7298
* 2142 17
= 184 4103
imp 8167 89
all 8168
imp 8169 89
= 59 6062
imp 8171 89
all 8172
imp 8173 89
imp 8174 1033
all 8175
imp 8176 1053
imp 8176 89
imp 8178 1067
imp 8179 89
imp 8177 8180
imp 8181 89
imp 1027 8182
imp 8170 8183
all 8184
all 8185
* 3273 288
s 8187
+ 8188 1
* 3273 1028
s 8190
* 8191 5
s 8192
= 8189 8193
imp 8194 89
all 8195
imp 8196 89
* 1 8193
+ 8198 8187
= 17 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8197 8204
imp 8205 89
imp 8206 89
imp 8186 8207
imp 8208 89
imp 8209 89
imp 1008 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
= 3589 8193
imp 8219 89
all 8220
imp 8221 89
+ 8198 1982
= 17 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
imp 8186 8231
imp 8232 89
imp 8233 89
imp 1008 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
= 529 6089
imp 8243 89
all 8244
imp 8245 89
+ 6094 127
= 17 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
imp 8254 89
imp 6082 8255
imp 8256 89
imp 8257 89
imp 1008 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 6624
imp 6139 8267
= 484 4106
imp 8269 89
all 8270
imp 8271 89
+ 4111 142
= 17 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 89
imp 4102 8281
imp 8282 89
imp 8283 89
imp 1008 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 6188 119
imp 8292 8293
all 8294
imp 1746 6209
all 8296
all 8297
imp 8298 1821
imp 8299 89
imp 8300 89
imp 1008 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8298 1778
imp 8310 89
imp 8311 89
imp 1008 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 119
imp 8309 8321
all 8322
all 8323
spec 1837 4562 3114
spec 8324 4562 8325
spec 8295 1287 8326
spec 8268 8166 8327
subst 6774 1432 4562 3114 3114
mp 8242 8328 8329
imp 8170 1759
all 8331
all 8332
imp 8333 8207
imp 8334 89
imp 8335 89
imp 1008 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 6066 2199
all 8345
all 8346
imp 8347 8255
imp 8348 89
imp 8349 89
imp 1008 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 8266
imp 1425 2958
all 8360
all 8361
imp 8362 1516
imp 8363 89
imp 8364 89
imp 1008 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 1425 4099
all 8374
all 8375
imp 8376 1516
imp 8377 89
imp 8378 89
imp 1008 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8373 8387
all 8388
= 4564 142
imp 8390 89
all 8391
imp 8392 89
spec 7501 127 7502
= 4564 1982
imp 8395 89
all 8396
imp 8397 89
mp 7975 3114 3114
intro 8399
intro 8400
mp 7977 3114 8401
intro 8402
dne 8403
mp 7972 3114 3114
intro 8405
intro 8406
mp 7974 8404 8407
intro 8408
dne 8409
spec 7971 2142 8410
mp 4568 8411 3114
= 4564 1465
imp 8413 89
all 8414
imp 8415 89
= 3746 5
imp 8417 89
all 8418
imp 8419 89
imp 8420 7470
imp 7002 8421
= 4923 17
imp 8423 89
all 8424
imp 8425 89
imp 261 6433
imp 8426 8427
all 8428
spec 391 2142 3114
spec 8429 1432 8430
spec 8422 1465 8431
= 4562 4562
= 4564 5124
imp 8434 89
spec 8435 127 3114
refl 4562
law 8437
mp 8433 8436 8438
intro 8439
subst 7470 4562 1432 7595 8440
mp 8416 8432 8441
imp 3178 3580
all 8443
imp 8444 89
imp 3579 8445
= 3571 2848
imp 8447 89
all 8448
imp 8449 89
imp 8446 89
imp 8451 89
imp 8450 8452
mp 8451 3114 3114
intro 8454
intro 8455
mp 8453 3114 8456
intro 8457
dne 8458
mp 3579 3114 3114
intro 8460
intro 8461
mp 8446 8459 8462
intro 8463
dne 8464
mp 3579 8442 8465
mp 8398 8412 8466
mp 8393 8394 8467
spec 8389 4562 8468
spec 8359 8166 8469
* 288 1465
= 184 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 2199
all 8476
all 8477
* 6358 5
s 8479
= 6085 8480
imp 8481 89
all 8482
imp 8483 89
* 1 8480
+ 8485 6083
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8484 8491
imp 8492 89
imp 8493 89
imp 8478 8494
imp 8495 89
imp 8496 89
imp 1008 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
= 529 2817
imp 8506 89
all 8507
imp 8508 89
+ 2822 127
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
imp 2814 8518
imp 8519 89
imp 8520 89
imp 1008 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
* 288 1982
= 184 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 2958
all 8535
all 8536
* 127 1432
s 8538
* 8539 5
s 8540
= 2530 8541
imp 8542 89
all 8543
imp 8544 89
* 1 8541
+ 8546 2528
= 17 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8545 8552
imp 8553 89
imp 8554 89
imp 8537 8555
imp 8556 89
imp 8557 89
imp 1008 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
all 8566
imp 8529 8567
spec 2562 127 3114
spec 8568 17 8569
mp 7961 8570 3114
spec 8505 2142 8571
mp 8344 8470 8572
mp 8218 8330 8573
subst 6471 1287 8166 8574 7161
* 7179 1
= 8576 7298
* 2142 5
= 184 6571
imp 8579 89
all 8580
imp 8581 89
= 59 6472
imp 8583 89
all 8584
imp 8585 89
imp 8586 1033
all 8587
imp 8588 1053
imp 8588 89
imp 8590 1067
imp 8591 89
imp 8589 8592
imp 8593 89
imp 1027 8594
imp 8582 8595
all 8596
all 8597
* 3273 142
s 8599
+ 8600 1
* 3273 3174
s 8602
* 8603 5
s 8604
= 8601 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 8599
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8618 89
imp 8598 8619
imp 8620 89
imp 8621 89
imp 1008 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
= 3416 8605
imp 8631 89
all 8632
imp 8633 89
+ 8610 1465
= 17 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 89
imp 8598 8643
imp 8644 89
imp 8645 89
imp 1008 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
= 529 6500
imp 8655 89
all 8656
imp 8657 89
+ 6505 127
= 17 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8658 8664
imp 8665 89
imp 8666 89
imp 6493 8667
imp 8668 89
imp 8669 89
imp 1008 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 4765
imp 6549 8679
= 484 6574
imp 8681 89
all 8682
imp 8683 89
+ 6579 142
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 8692 89
imp 6570 8693
imp 8694 89
imp 8695 89
imp 1008 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 6623 119
imp 8704 8705
all 8706
imp 1746 6644
all 8708
all 8709
imp 8710 1821
imp 8711 89
imp 8712 89
imp 1008 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8710 1778
imp 8722 89
imp 8723 89
imp 1008 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 119
imp 8721 8733
all 8734
all 8735
* 2142 1983
spec 1837 8737 3114
spec 8736 8737 8738
spec 8707 1028 8739
spec 8680 8578 8740
= 3589 6319
imp 8742 89
all 8743
imp 8744 89
+ 6324 1982
= 17 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 8753 89
imp 6317 8754
imp 8755 89
imp 8756 89
imp 1008 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
* 2143 1465
= 6775 1
* 1465 6783
= 1 6746
= 6746 1
* 1465 1982
* 2142 8771
= 6784 1
* 1465 2143
= 6787 3746
refl 8774
law 8776
subst 8775 2143 6783 6828 8777
* 1465 2142
* 8779 1982
* 6795 1
* 1982 4564
= 8781 8782
* 8578 1
* 2142 59
= 8784 8785
all 8786
spec 86 1465 3114
spec 8787 2142 8788
spec 8783 1982 8789
* 2142 1465
* 8791 1982
= 6808 6881
spec 6826 1465 6827
refl 8792
law 8795
subst 8793 8791 8779 8794 8796
= 1 6808
* 4285 1
* 2847 3746
= 8799 8800
spec 6861 1465 6862
spec 8801 1982 8802
subst 8798 8792 8772 8803 8796
subst 8773 8792 8780 8797 8804
subst 8773 8780 8774 8790 8805
subst 8773 8774 8768 8778 8806
= 6746 4564
= 6789 6881
spec 66 1982 3114
spec 8809 1465 8810
refl 8737
law 8812
subst 8808 1983 8771 8811 8813
subst 8770 8772 8768 8807 8814
subst 8769 8737 8768 8815 8813
* 6783 1465
= 6834 1
* 1982 8779
= 6838 1
* 8771 2142
* 6783 1
* 1982 6789
= 8822 8823
spec 8787 1982 8788
spec 8824 2142 8825
* 1983 2142
= 6847 4627
refl 8827
law 8829
subst 8828 1983 8771 8811 8830
= 1 6847
* 2143 1
* 2142 3746
= 8833 8834
spec 6804 1465 6805
spec 8835 2142 8836
subst 8832 8827 8819 8837 8830
subst 8820 8827 8821 8831 8838
subst 8820 8821 8768 8826 8839
* 1982 8791
= 6868 6789
refl 8841
law 8843
subst 8842 8791 8779 8794 8844
spec 6844 1465 6845
subst 8818 8841 8819 8845 8846
subst 8818 8819 8768 8840 8847
* 1 1982
= 6775 8849
refl 8766
law 8851
subst 8850 2143 6783 6828 8852
subst 8767 8817 8768 8848 8853
subst 8767 8768 8737 8816 8854
subst 8765 8766 8737 8855 3114
mp 8654 8741 8856
imp 8582 3632
all 8858
all 8859
imp 8860 8619
imp 8861 89
imp 8862 89
imp 1008 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 6892 8667
imp 8872 89
imp 8873 89
imp 1008 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 8678
imp 1425 3955
all 8884
all 8885
imp 8886 1516
imp 8887 89
imp 8888 89
imp 1008 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 1425 6567
all 8898
all 8899
imp 8900 1516
imp 8901 89
imp 8902 89
imp 1008 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8897 8911
all 8912
= 4564 2143
imp 8914 89
all 8915
imp 8916 89
spec 7501 1983 7502
= 1 2143
refl 1983
law 8920
subst 8919 1983 8771 8811 8921
= 4895 8578
imp 8923 89
all 8924
imp 8925 89
imp 6980 8926
= 4923 69
imp 8928 89
all 8929
imp 8930 89
imp 8426 8931
all 8932
spec 1103 2142 3114
spec 8933 1465 8934
spec 8927 1982 8935
mp 8398 8936 8466
subst 7470 8771 1983 8922 8937
mp 8917 8918 8938
spec 8913 8737 8939
spec 8883 8578 8940
* 288 3619
= 184 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 3806
all 8947
all 8948
* 127 3274
s 8950
* 8951 5
s 8952
= 4954 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 2531
= 17 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
imp 8966 89
imp 8949 8967
imp 8968 89
imp 8969 89
imp 1008 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
= 529 3812
imp 8979 89
all 8980
imp 8981 89
+ 3817 127
= 17 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
imp 8990 89
imp 3809 8991
imp 8992 89
imp 8993 89
imp 1008 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
= 2530 7065
imp 9003 89
all 9004
imp 9005 89
+ 7070 2528
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 9014 89
imp 7061 9015
imp 9016 89
imp 9017 89
imp 1008 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
all 9026
imp 9002 9027
spec 2562 1983 3114
spec 9028 5 9029
mp 7934 9030 3114
spec 8978 2142 9031
mp 8871 8941 9032
mp 8630 8857 9033
subst 4643 1028 8578 9034 5118
* 7179 6470
= 9036 1
* 17 7295
* 5 9038
= 1 7298
* 7295 5120
* 7297 1648
= 9042 1
* 17 2142
* 5 9044
* 2142 9045
* 2847 7167
= 9047 1
* 2142 9044
* 5 9049
* 2847 7166
* 17 9051
= 9052 70
= 9051 1
* 9044 2142
* 7166 1
* 127 4564
= 9056 9057
spec 7197 2142 7198
spec 9058 2142 9059
* 8166 2142
* 7179 2847
= 9062 4627
spec 6826 17 6827
refl 9061
law 9065
subst 9063 8166 9044 9064 9066
= 1 9062
* 2847 379
= 8576 9069
spec 6861 17 6862
spec 9070 2142 9071
subst 9068 9061 9049 9072 9066
subst 9054 9061 9055 9067 9073
subst 9054 9055 9038 9060 9074
refl 9050
law 9076
subst 9053 9049 9038 9075 9077
* 5 2142
* 9079 9044
* 7188 1
* 17 4564
= 9081 9082
spec 5218 2142 5219
spec 9083 9044 9084
* 8578 9044
* 6470 7166
* 1 7166
= 9087 9088
spec 6826 5 6827
refl 9086
law 9091
subst 9089 8578 9079 9090 9092
= 1 9087
* 6470 1
* 2847 70
= 9095 9096
spec 6861 5 6862
spec 9097 9044 9098
subst 9094 9086 9046 9099 9092
subst 9048 9086 9080 9093 9100
subst 9048 9080 9050 9085 9101
subst 9048 9050 9039 9078 9102
* 2142 5120
* 2142 9104
* 2847 7173
= 9106 4564
= 7173 1
* 5 8166
= 7180 70
refl 9109
law 9111
subst 9110 8166 9044 9064 9112
* 9079 17
spec 9083 17 9084
* 8578 17
= 7201 6060
refl 9116
law 9118
subst 9117 8578 9079 9090 9119
= 1 7201
spec 9097 17 9098
subst 9121 9116 9104 9122 9119
subst 9108 9116 9114 9120 9123
subst 9108 9114 9109 9115 9124
subst 9108 9109 9045 9113 9125
refl 9105
law 9127
subst 9107 9104 9045 9126 9128
spec 7749 5120 7750
subst 9043 9105 9046 9129 9130
subst 9043 9046 9039 9103 9131
= 7298 7747
= 379 6060
spec 66 17 3114
spec 9134 5 9135
refl 7296
law 9137
subst 9133 69 5120 9136 9138
subst 7299 9041 9039 9132 9139
subst 9040 7296 9039 9140 9138
* 9044 9079
* 7166 7188
= 9143 1
* 5 7295
* 17 9145
* 17 7297
* 127 9147
= 9148 1
* 5120 7295
* 1648 1
* 17 379
= 9151 9152
spec 5218 17 5219
spec 9153 7295 9154
* 69 7295
* 847 7297
= 9157 7799
refl 9156
law 9159
subst 9158 69 5120 9136 9160
= 1 9157
* 127 70
= 1607 9163
spec 7197 5 7198
spec 9164 7295 9165
subst 9162 9156 9146 9166 9160
subst 9149 9156 9150 9161 9167
subst 9149 9150 9039 9155 9168
* 2142 9079
* 17 9170
* 2847 7188
* 127 9172
= 9173 379
= 9172 1
* 9079 2142
spec 9083 2142 9084
* 8578 2142
* 6470 2847
= 9179 4627
refl 9178
law 9181
subst 9180 8578 9079 9090 9182
= 1 9179
spec 9097 2142 9098
subst 9184 9178 9170 9185 9182
subst 9175 9178 9176 9183 9186
subst 9175 9176 9145 9177 9187
refl 9171
law 9189
subst 9174 9170 9145 9188 9190
spec 9058 9079 9059
subst 9144 9171 9146 9191 9192
subst 9144 9146 9039 9169 9193
* 9044 8578
* 7166 6470
= 9196 9056
refl 9195
law 9198
subst 9197 8578 9079 9090 9199
* 1 6470
= 9036 9201
* 8166 8578
refl 9203
law 9204
subst 9202 8166 9044 9064 9205
subst 9037 9195 9142 9200 9206
subst 9037 9142 9039 9194 9207
subst 9037 9039 7296 9141 9208
subst 8577 8578 1028 9035 9209
subst 8165 8166 1287 8575 9210
subst 7294 7296 4558 8163 9211
mp 4559 3114 9212
intro 9213
mp 4569 7293 9214
intro 9215
dne 9216
intro 9217
imp 8453 89
imp 4609 89
imp 2901 275
imp 3278 9221
all 9222
imp 9223 89
imp 2949 9224
imp 9225 89
imp 9226 89
imp 3178 9227
imp 9228 89
imp 2568 89
= 1 5124
imp 9230 9231
imp 9229 9232
imp 5396 9233
imp 4911 9234
= 70 3125
imp 9236 89
all 9237
imp 9238 89
= 70 2847
imp 9240 89
all 9241
imp 9242 89
imp 3129 300
imp 3326 9244
all 9245
imp 9246 89
imp 9243 9247
imp 9248 89
imp 9249 89
imp 9239 9250
imp 9251 89
imp 3129 275
imp 3450 9253
all 9254
imp 9255 89
imp 2901 9256
imp 9257 89
imp 9258 89
imp 3278 9259
imp 9260 89
= 1 6857
imp 344 9262
imp 9261 9263
imp 9252 9264
imp 4922 9265
all 9266
= 70 3273
imp 9268 89
all 9269
imp 9270 89
imp 3498 301
all 9272
imp 9273 89
imp 287 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 3623 310
all 9280
imp 9281 89
imp 300 9282
imp 9283 89
imp 9284 89
imp 3450 9285
imp 9286 89
= 1 5194
imp 344 9288
imp 9287 9289
imp 9279 9290
imp 4993 9291
all 9292
all 9293
* 3618 142
= 59 9295
imp 9296 89
all 9297
imp 9298 89
* 3792 288
= 59 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 310
all 9305
imp 9306 89
imp 300 9307
imp 9308 89
imp 9309 89
imp 9299 9310
imp 9311 89
* 3445 5
= 1 9313
imp 344 9314
imp 9312 9315
imp 309 9316
imp 5040 9317
all 9318
all 9319
all 9320
spec 1698 2142 3114
spec 9321 1982 9322
spec 9294 1465 9323
spec 9267 127 9324
spec 9235 1432 9325
mp 9220 9326 3114
mp 7978 9327 3114
mp 9219 9328 3114
mp 4561 9329 3114
mp 4563 9218 9330
mp 4559 3114 9331
intro 9332
* 1 847
* 5 899
= 9335 1
* 1 4633
* 5 4640
= 4638 9338
= 5122 9338
subst 5125 1465 142 3114 5127
* 5121 288
= 9342 1
* 1 5139
= 1 9338
= 9338 59
refl 9337
law 9347
subst 9346 4633 5139 5268 9348
subst 9345 9337 9344 9349 9348
* 5274 142
* 5276 288
= 9352 1
spec 5328 142 5329
subst 9353 9337 9344 9349 9354
= 9342 7303
* 5340 142
refl 9357
law 9358
subst 9356 5340 5274 5345 9359
subst 9343 9351 9344 9355 9360
subst 9343 9344 9337 9350 9361
subst 9340 142 1465 9341 9362
subst 9339 64 1028 5119 9363
subst 4636 4624 9337 9364 5356
= 59 9338
subst 9366 4633 847 6055 9348
subst 9336 9337 4624 9365 9367
= 6058 9335
= 6115 2817
imp 9370 89
all 9371
imp 9372 89
+ 2822 2142
= 17 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9373 9379
imp 9380 89
imp 9381 89
imp 2814 9382
imp 9383 89
imp 9384 89
imp 1008 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
= 6140 2963
imp 9394 89
all 9395
imp 9396 89
+ 2968 2847
= 17 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 9405 89
imp 2961 9406
imp 9407 89
imp 9408 89
imp 1008 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 2988 6189
imp 9417 9418
= 529 2916
imp 9420 89
all 9421
imp 9422 89
+ 2921 127
= 17 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
imp 9431 89
imp 2913 9432
imp 9433 89
imp 9434 89
imp 1008 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 119
imp 2941 9444
all 9445
imp 1746 3138
all 9447
all 9448
imp 9449 1821
imp 9450 89
imp 9451 89
imp 1008 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9449 1778
imp 9461 89
imp 9462 89
imp 1008 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 119
imp 9460 9472
all 9473
all 9474
spec 1837 142 3114
spec 9475 142 9476
spec 9446 1432 9477
spec 9419 127 9478
subst 6344 1465 142 3114 3114
mp 9393 9479 9480
mp 2842 9481 3114
subst 6061 1432 127 9482 6465
= 784 9335
* 1 17
= 4954 6500
imp 9486 89
all 9487
imp 9488 89
+ 6505 2531
= 17 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 89
imp 6493 9498
imp 9499 89
imp 9500 89
imp 1008 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
spec 6626 9485 6749
mp 6549 9510 6888
imp 6952 89
= 4923 3174
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
= 6085 6574
imp 9518 89
all 9519
imp 9520 89
+ 6579 6083
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 9529 89
imp 6570 9530
imp 9531 89
imp 9532 89
imp 1008 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 4953 9541
imp 5437 9542
imp 9517 9543
imp 4922 9544
= 4994 3274
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
= 2530 6650
imp 9551 89
all 9552
imp 9553 89
+ 6655 2528
= 17 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 9562 89
imp 6647 9563
imp 9564 89
imp 9565 89
imp 1008 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 5000 9574
imp 7384 9575
imp 9550 9576
imp 4993 9577
all 9578
spec 5104 2143 5105
spec 9579 17 9580
spec 9545 1 9581
mp 4911 9582 3114
imp 6980 89
imp 6433 89
= 4923 6857
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9585 9590
imp 4928 9591
imp 4922 9592
imp 6439 89
imp 6443 89
imp 6993 89
imp 9595 9596
imp 9594 9597
imp 4993 9598
all 9599
spec 2708 2847 3114
spec 9600 2142 9601
spec 9593 1982 9602
mp 4911 9603 3114
mp 4900 9604 3114
= 4895 3174
imp 9606 89
all 9607
imp 9608 89
mp 7026 3114 3114
intro 9610
intro 9611
mp 7028 7041 9612
intro 9613
dne 9614
spec 7025 2847 9615
= 2848 2848
spec 9607 2142 3114
refl 2848
law 9619
mp 9617 9618 9620
intro 9621
mp 9609 9616 9622
mp 6980 9623 3114
subst 6433 1465 142 3114 9624
mp 6350 6449 9625
mp 3927 9626 6456
mp 4899 3114 9627
intro 9628
mp 9584 9605 9629
mp 9512 9583 9630
mp 3837 9631 3114
mp 4894 9632 5114
mp 9509 9511 9633
subst 6471 1287 9485 9634 7161
* 5 127
* 142 9636
= 9637 1
* 1 1648
= 1 9335
= 9335 59
refl 9334
law 9642
subst 9641 847 1648 7227 9643
subst 9640 9334 9639 9644 9643
* 6060 17
spec 7272 17 7273
* 379 17
* 782 127
= 9649 6060
spec 7225 1 7226
refl 9648
law 9652
subst 9650 379 6060 9651 9653
= 1 9649
* 127 9485
spec 7261 1 7262
spec 7196 17 9657
subst 9655 9648 9656 9658 9653
subst 9638 9648 9646 9654 9659
subst 9638 9646 9334 9647 9660
subst 9638 9334 9639 9644 9661
subst 9638 9639 9334 9645 9662
subst 9484 9485 1287 9635 9663
subst 9369 127 1432 9483 9664
subst 4626 9334 4624 9368 9665
mp 4625 3114 9666
intro 9667
gen 9668
mp 4572 4623 9669
intro 9670
dne 9671
mp 4559 3114 9672
intro 9673
* 2142 69
* 2847 847
= 9676 1
* 2142 7300
* 2847 4633
= 7304 9679
= 7593 9679
subst 6061 1432 127 3114 6465
* 7592 142
= 9683 1
= 1 9679
= 9679 1
= 9679 4564
refl 9678
law 9688
subst 9687 7300 7603 7769 9689
subst 9686 7700 7609 7743 9690
subst 9685 9678 7609 9691 9689
* 7775 127
* 7777 142
= 9694 1
* 7607 127
* 1 9696
* 5132 142
* 5 9698
= 9699 59
= 9698 1
* 142 7651
= 5285 1
* 2528 2142
spec 7794 2142 7795
* 899 2142
= 5297 4627
refl 9706
law 9708
subst 9707 899 2528 7760 9709
= 1 5297
spec 7807 2142 7808
subst 9711 9706 9702 9712 9709
subst 9703 9706 9704 9710 9713
subst 9703 9704 7608 9705 9714
* 142 4562
* 288 5124
= 9717 751
refl 9716
law 9719
subst 9718 4562 7651 7662 9720
spec 7628 127 7629
subst 9701 9716 9702 9721 9722
subst 9701 9702 7608 9715 9723
refl 9697
law 9725
subst 9700 9696 7608 9724 9726
spec 7843 127 7844
subst 9695 9697 7609 9727 9728
= 9683 7203
* 7855 127
refl 9731
law 9732
subst 9730 7855 7775 7872 9733
subst 9684 9693 7609 9729 9734
subst 9684 7609 9678 9692 9735
subst 9681 127 1432 9682 9736
subst 9680 6789 288 7591 9737
subst 7302 4558 9678 9738 7883
= 4564 9679
subst 9740 7300 69 8161 9689
subst 9677 9678 4558 9739 9741
= 8164 9676
= 3589 2161
imp 9744 89
all 9745
imp 9746 89
+ 2166 1982
= 17 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9747 9753
imp 9754 89
imp 9755 89
imp 7937 9756
imp 9757 89
imp 9758 89
imp 1008 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 8529 6624
imp 9393 9768
= 484 2963
imp 9770 89
all 9771
imp 9772 89
+ 2968 142
= 17 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9773 9779
imp 9780 89
imp 9781 89
imp 2961 9782
imp 9783 89
imp 9784 89
imp 1008 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 2988 119
imp 9793 9794
all 9795
imp 1746 2910
all 9797
all 9798
imp 9799 1821
imp 9800 89
imp 9801 89
imp 1008 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9799 1778
imp 9811 89
imp 9812 89
imp 1008 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 119
imp 9810 9822
all 9823
all 9824
spec 1837 127 3114
spec 9825 127 9826
spec 9796 1287 9827
spec 9769 17 9828
subst 6774 1432 127 3114 3114
mp 9767 9829 9830
mp 7961 9831 3114
subst 6471 1287 17 9832 7161
= 379 9676
= 4895 5222
imp 9835 89
all 9836
imp 9837 89
imp 4899 9838
spec 8933 1982 8934
spec 9839 1465 9840
mp 4568 9841 3114
mp 8917 8918 9842
spec 8913 8737 9843
spec 8883 8578 9844
mp 8871 9845 9032
mp 8630 8857 9846
subst 4643 1028 8578 9847 5118
* 127 6470
= 9849 1
= 1 9676
= 9676 4564
refl 9675
law 9853
subst 9852 69 5120 9136 9854
subst 9677 9104 9045 9126 9855
subst 9851 9675 9045 9856 9854
* 17 9079
= 7236 1
* 5120 2142
spec 9153 2142 9154
* 69 2142
= 7248 4627
refl 9862
law 9864
subst 9863 69 5120 9136 9865
= 1 7248
spec 9164 2142 9165
subst 9867 9862 9858 9868 9865
subst 9859 9862 9860 9866 9869
subst 9859 9860 9045 9861 9870
= 9849 379
* 17 8578
refl 9873
law 9874
subst 9872 8578 9079 9090 9875
subst 9850 9858 9045 9871 9876
subst 9850 9045 9675 9857 9877
subst 9834 8578 1028 9848 9878
subst 9743 17 1287 9833 9879
subst 7294 9675 4558 9742 9880
mp 4559 3114 9881
intro 9882
mp 4569 9674 9883
intro 9884
dne 9885
mp 4559 3114 9886
intro 9887
mp 4561 9333 9888
intro 9889
dne 9890
mp 4559 3114 9891
intro 9892
gen 9893
mp 4537 4556 9894
intro 9895
dne 9896
mp 4535 3114 9897
intro 9898
gen 9899
mp 4514 4533 9900
intro 9901
dne 9902
mp 4488 3114 9903
intro 9904
gen 9905
mp 4484 4486 9906
intro 9907
dne 9908
mp 4482 3114 9909
intro 9910
gen 9911
mp 4467 4480 9912
intro 9913
dne 9914
intro 9915
intro 9916
intro 9917
intro 9918
intro 9919
gen 9920
gen 9921
gen 9922
gen 9923
gen 9924
gen 9925
subst 3001 59 17 3114 9926
intro 9927
imp 846 3001
spec 9929 1 3114
= 7 163
imp 9931 89
all 9932
imp 9933 89
imp 207 9934
imp 1975 9935
spec 600 5 3114
spec 9936 1 9937
mp 566 9938 3114
mp 207 9939 3114
subst 201 59 17 3114 9940
mp 645 9930 9941
mp 3001 9928 9942
intro 9943
spec 361 1 3114
spec 360 17 9945
= 64 17
spec 298 5 3114
= 5120 1
= 1 69
= 70 9485
spec 66 5 3114
spec 9951 1 9952
refl 59
law 9954
subst 9950 59 64 9953 9955
subst 9949 59 17 3114 9956
mp 9947 9948 9957
intro 9958
mp 300 9946 9959
mp 1606 9960 3114
mp 207 9944 9961
mp 4465 3114 9962
intro 9963
gen 9964
mp 274 3114 9965
intro 9966
dne 9967
intro 9968
mp 275 3114 3114
intro 9970
intro 9971
mp 587 3114 9972
intro 9973
dne 9974
mp 275 9969 9975
intro 9976
mp 342 3114 3114
intro 9978
intro 9979
mp 587 3114 9980
intro 9981
dne 9982
mp 342 9977 9983
intro 9984
mp 588 9985 3114
mp 4368 3114 9986
intro 9987
gen 9988
mp 590 4272 9989
intro 9990
dne 9991
mp 3001 3114 9992
intro 9993
refl 1
law 9995
subst 336 1 51 3114 9996
= 899 1
= 1 4481
= 5340 5
= 484 2738
imp 10001 89
all 10002
imp 10003 89
+ 2743 142
= 17 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
imp 10012 89
imp 2736 10013
imp 10014 89
imp 10015 89
imp 1008 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
spec 2764 5 3114
mp 10024 10025 3114
refl 5
law 10027
subst 560 5 51 10026 10028
* 994 1
= 10030 5
= 751 51
imp 10032 89
all 10033
imp 10034 89
spec 2710 142 3114
imp 1912 2799
all 10037
imp 10038 89
imp 2798 10039
imp 10040 89
imp 10041 89
imp 10035 10042
mp 10035 3114 3114
intro 10044
intro 10045
mp 10043 3114 10046
intro 10047
dne 10048
mp 10035 10036 10049
refl 142
law 10051
subst 1665 142 51 10050 10052
* 994 51
= 10054 1
spec 53 1 3114
= 10054 52
spec 56 1 3114
* 55 51
refl 10059
law 10060
subst 10057 55 1 10058 10061
subst 10055 52 1 10056 10062
subst 10031 51 142 10053 10063
subst 10000 51 5 10029 10064
refl 2989
law 10066
subst 9999 2989 1 10065 10067
= 6060 5
= 2815 2738
imp 10070 89
all 10071
imp 10072 89
+ 2743 1028
= 17 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 89
imp 2736 10082
imp 10083 89
imp 10084 89
imp 1008 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
spec 2764 127 3114
= 3219 6319
imp 10095 89
all 10096
imp 10097 89
+ 6324 1287
= 17 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
imp 10106 89
imp 6317 10107
imp 10108 89
imp 10109 89
imp 1008 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
subst 10118 142 51 10050 3114
mp 10093 10094 10119
refl 127
law 10121
subst 2568 127 51 10120 10122
= 2865 2963
imp 10124 89
all 10125
imp 10126 89
+ 2968 288
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 89
imp 2961 10136
imp 10137 89
imp 10138 89
imp 1008 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
= 2815 2916
imp 10148 89
all 10149
imp 10150 89
+ 2921 1028
= 17 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10151 10157
imp 10158 89
imp 10159 89
imp 2913 10160
imp 10161 89
imp 10162 89
imp 1008 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
= 127 1
imp 9443 10172
imp 10171 10173
imp 3390 119
imp 4358 10175
all 10176
imp 1746 3335
all 10178
all 10179
imp 10180 1821
imp 10181 89
imp 10182 89
imp 1008 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10180 1778
imp 10192 89
imp 10193 89
imp 1008 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 119
imp 10191 10203
all 10204
all 10205
spec 1837 288 3114
spec 10206 288 10207
spec 10177 17 10208
spec 10174 1 10209
= 2815 6319
imp 10211 89
all 10212
imp 10213 89
+ 6324 1028
= 17 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
imp 10222 89
imp 6317 10223
imp 10224 89
imp 10225 89
imp 1008 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
* 51 288
spec 56 288 3114
subst 10234 10235 288 10236 3114
mp 10147 10210 10237
mp 2988 10238 3114
refl 17
law 10240
subst 661 17 1 10239 10241
subst 94 1 17 10242 10058
subst 10069 51 127 10123 10243
subst 9998 1 2989 10068 10244
intro 10245
intro 10246
intro 10247
intro 10248
intro 10249
gen 10250
gen 10251
gen 10252
gen 10253
gen 10254
gen 10255
subst 3001 51 1 9997 10256
mp 3001 3114 10257
intro 10258
mp 335 9994 10259
intro 10260
dne 10261
mp 3001 3114 10262
intro 10263
subst 336 1 0 3114 9996
= 5340 0
= 484 995
imp 10267 89
all 10268
imp 10269 89
+ 1000 142
= 17 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 10278 89
imp 2777 10279
imp 10280 89
imp 10281 89
imp 1008 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
spec 2789 5 3114
mp 10290 10291 3114
subst 560 5 0 10292 10028
* 0 5
* 10294 288
= 10295 1
* 0 142
spec 49 142 3114
= 10295 7303
spec 49 1 3114
* 48 142
refl 10301
law 10302
subst 10299 48 0 10300 10303
subst 10296 10297 0 10298 10304
subst 10266 0 5 10293 10305
subst 9999 2989 0 10306 10067
= 784 0
= 2865 995
imp 10309 89
all 10310
imp 10311 89
+ 1000 288
= 17 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 89
imp 2777 10321
imp 10322 89
imp 10323 89
imp 1008 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
spec 2789 17 3114
* 0 288
spec 49 288 3114
subst 10234 10334 0 10335 3114
mp 10332 10333 10336
subst 661 17 0 10337 10241
mul0 127
law 10339
subst 10308 0 17 10338 10340
subst 9998 0 2989 10307 10341
intro 10342
intro 10343
intro 10344
intro 10345
intro 10346
gen 10347
gen 10348
gen 10349
gen 10350
gen 10351
gen 10352
subst 3001 0 1 10265 10353
mp 3001 3114 10354
intro 10355
mp 207 10264 10356
intro 10357
dne 10358
intro 10359
imp 136 201
imp 1482 10361
spec 4258 5 4259
spec 10362 17 10363
mp 366 10364 3114
= 529 6
imp 10366 89
all 10367
imp 10368 89
imp 10369 136
spec 326 5 3114
spec 10370 17 10371
mp 1329 10372 3114
mp 984 10365 10373
mp 645 9930 10374
intro 10375
gen 10376
mp 4218 10360 10377
intro 10378
gen 10379
intro 10380
gen 10381
mp 4237 4270 10382
mp 4219 4234 10383
mp 3002 4216 10384
intro 10385
imp 2777 1076
imp 10387 89
imp 10388 89
imp 1008 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 2788 119
imp 10290 10398
all 10399
imp 1746 2774
all 10401
all 10402
imp 10403 1821
imp 10404 89
imp 10405 89
imp 1008 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10403 1778
imp 10415 89
imp 10416 89
imp 1008 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 119
imp 10414 10426
all 10427
all 10428
spec 1837 0 3114
spec 10429 0 10430
spec 10400 1 10431
spec 10399 0 10432
mp 2788 10433 3114
spec 1087 0 3114
mp 10397 10434 10435
intro 10436
gen 10437
mp 2790 10386 10438
intro 10439
= 329 2738
imp 10441 89
all 10442
imp 10443 89
+ 2743 51
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 2736 10453
imp 10454 89
imp 10455 89
imp 1008 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 2763 119
imp 10024 10465
all 10466
imp 1746 2733
all 10468
all 10469
imp 10470 1821
imp 10471 89
imp 10472 89
imp 1008 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10470 1778
imp 10482 89
imp 10483 89
imp 1008 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 119
imp 10481 10493
all 10494
all 10495
spec 1837 51 3114
spec 10496 51 10497
spec 10467 1 10498
spec 10466 51 10499
mp 2763 10500 3114
imp 102 334
imp 1912 10502
all 10503
imp 1012 2733
all 10505
all 10506
imp 10507 1076
imp 10508 89
imp 10509 89
imp 1008 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10507 1728
imp 10519 89
imp 10520 89
imp 1008 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
= 449 2738
imp 10530 89
all 10531
imp 10532 89
+ 2743 443
= 17 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 89
imp 2736 10542
imp 10543 89
imp 10544 89
imp 1008 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10504 10553
imp 10529 10554
imp 1425 2733
all 10556
all 10557
imp 10558 1516
imp 10559 89
imp 10560 89
imp 1008 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 1535 2733
all 10570
all 10571
imp 10572 1584
imp 10573 89
imp 10574 89
imp 1008 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 2726 10583
imp 10569 10584
all 10585
spec 1599 51 3114
spec 10586 0 10587
spec 10555 0 10588
spec 1087 51 3114
mp 10518 10589 10590
imp 10504 2714
imp 2714 10504
imp 10593 89
imp 10592 10594
spec 2719 0 3114
mp 10593 3114 3114
intro 10597
intro 10598
mp 10595 10596 10599
intro 10600
dne 10601
intro 3114
mp 2714 10602 10603
mp 10504 10591 10604
mp 10464 10501 10605
intro 10606
gen 10607
mp 2765 10440 10608
intro 10609
intro 10603
mp 2715 3114 10611
spec 2710 1 3114
mp 1912 10613 3114
intro 10614
intro 10615
gen 10616
intro 10617
mp 2716 10612 10618
intro 10619
gen 10620
mp 2720 10610 10621
intro 10622
spec 278 1 3114
spec 277 51 10624
mp 1912 10625 3114
spec 97 1 3114
mp 97 10626 10627
intro 10628
gen 10629
mp 2711 10623 10630
intro 10631
imp 1100 387
imp 387 1100
imp 10634 89
imp 10633 10635
imp 292 334
imp 275 10637
all 10638
= 59 161
imp 10640 89
all 10641
imp 10642 89
imp 10643 275
imp 275 10643
imp 10645 89
imp 10644 10646
imp 10647 89
imp 10639 10648
all 10649
spec 1947 5 3114
spec 10650 1 10651
spec 1945 17 10652
mp 2571 3114 3114
intro 10654
intro 10655
mp 2573 3114 10656
intro 10657
dne 10658
spec 2570 1 10659
mp 296 10660 3114
mp 335 10661 3114
subst 296 1 127 10662 3114
mp 809 3114 10663
intro 10664
dne 10665
intro 10666
intro 10667
gen 10668
mp 1529 10653 10669
mp 10633 3114 3114
intro 10671
intro 10672
mp 10636 10670 10673
intro 10674
dne 10675
mp 1100 10676 3114
mp 387 3114 10677
intro 10678
intro 10679
intro 10680
intro 10681
gen 10682
gen 10683
gen 10684
mp 2709 10632 10685
intro 10686
imp 1535 2608
all 10688
all 10689
imp 10690 1555
imp 10691 89
imp 10692 89
imp 1008 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 1566 10701
all 10702
imp 2697 10703
all 10704
= 59 2590
imp 10706 89
all 10707
imp 10708 89
imp 10709 1033
all 10710
imp 10711 1053
imp 10711 89
imp 10713 1067
imp 10714 89
imp 10712 10715
imp 10716 89
imp 1027 10717
imp 1012 10718
all 10719
all 10720
imp 10721 1728
imp 10722 89
imp 10723 89
imp 1008 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 1739 10732
all 10733
ind 2697
imp 1012 2608
all 10736
all 10737
imp 10738 1728
imp 10739 89
imp 10740 89
imp 1008 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 1715 1076
imp 10750 89
imp 10751 89
imp 1008 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 1012 1512
all 10761
all 10762
imp 10763 1076
imp 10764 89
imp 10765 89
imp 1008 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10763 1728
imp 10775 89
imp 10776 89
imp 1008 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 4581
imp 10774 10786
imp 1012 1759
all 10788
all 10789
imp 10790 10279
imp 10791 89
imp 10792 89
imp 1008 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10790 1728
imp 10802 89
imp 10803 89
imp 1008 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 119
imp 10801 10813
all 10814
imp 2202 1821
imp 10816 89
imp 10817 89
imp 1008 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 2213 119
imp 10826 10827
all 10828
all 10829
spec 1837 5 3114
spec 10830 0 10831
spec 10815 0 10832
spec 10787 1 10833
spec 1087 5 3114
mp 10760 10834 10835
mp 1739 10836 3114
spec 1087 69 3114
subst 10749 0 1 10837 10838
intro 10839
gen 10840
mp 10734 10735 10841
imp 1789 89
all 10843
imp 1425 2199
all 10845
all 10846
imp 10847 1516
imp 10848 89
imp 10849 89
imp 1008 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
spec 1604 17 3114
spec 10861 5 10862
imp 1843 1996
all 10864
all 10865
= 484 1849
imp 10867 89
all 10868
imp 10869 89
+ 1854 142
= 17 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10870 10876
imp 10877 89
imp 10878 89
imp 10866 10879
imp 10880 89
imp 10881 89
imp 1008 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 1746 1996
all 10891
all 10892
imp 10893 1778
imp 10894 89
imp 10895 89
imp 1008 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 2252 2369
imp 10905 89
imp 10906 89
imp 1008 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 1846 10879
imp 10916 89
imp 10917 89
imp 1008 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 2216 2175
imp 10927 89
imp 10928 89
imp 1008 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 1032 10637
all 10938
imp 10939 1875
imp 10939 89
imp 10941 336
imp 10942 89
imp 10940 10943
imp 10944 89
imp 2380 10945
imp 10937 10946
imp 2811 2958
all 10948
all 10949
= 484 2817
imp 10951 89
all 10952
imp 10953 89
+ 2822 142
= 17 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10962 89
imp 10950 10963
imp 10964 89
imp 10965 89
imp 1008 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
= 184 2914
imp 10975 89
all 10976
imp 10977 89
imp 10978 2958
all 10979
all 10980
s 1839
* 10982 5
s 10983
= 529 10984
imp 10985 89
all 10986
imp 10987 89
* 1 10984
+ 10989 127
= 17 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
imp 10988 10995
imp 10996 89
imp 10997 89
imp 10981 10998
imp 10999 89
imp 11000 89
imp 1008 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 1032 334
imp 1703 11010
all 11011
imp 11012 1875
imp 11012 89
imp 11014 336
imp 11015 89
imp 11013 11016
imp 11017 89
imp 11009 11018
imp 10974 11019
all 11020
imp 1843 2910
all 11022
all 11023
imp 11024 1863
imp 11025 89
imp 11026 89
imp 1008 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 1503 1790
all 11036
imp 11037 1875
imp 11037 89
imp 11039 336
imp 11040 89
imp 11038 11041
imp 11042 89
imp 11035 11043
imp 9810 11044
all 11045
all 11046
spec 1885 127 3114
spec 11047 17 11048
spec 11021 1 11049
spec 10947 5 11050
mp 1789 11051 3114
mp 10926 11052 3114
mp 1795 3114 3114
intro 11054
intro 11055
mp 1797 11053 11056
intro 11057
dne 11058
mp 1794 11059 3114
subst 560 5 1 11060 10028
imp 1681 1790
all 11062
imp 11063 89
= 529 2161
imp 11065 89
all 11066
imp 11067 89
+ 2166 127
= 17 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 11076 89
imp 2159 11077
imp 11078 89
imp 11079 89
imp 1008 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
= 59 4557
imp 11089 89
all 11090
imp 11091 89
imp 11092 10637
all 11093
imp 11094 89
imp 11095 10915
imp 11088 11096
imp 1425 2861
all 11098
all 11099
imp 11100 1516
imp 11101 89
imp 11102 89
imp 1008 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 1535 2861
all 11112
all 11113
imp 11114 1555
imp 11115 89
imp 11116 89
imp 1008 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 10713 11125
imp 11111 11126
all 11127
spec 1570 899 3114
spec 11128 17 11129
spec 11097 1 11130
mp 10904 11131 3114
= 784 1672
imp 11133 89
all 11134
imp 11135 89
= 751 1677
imp 11137 89
all 11138
imp 11139 89
imp 11092 1887
all 11141
imp 1032 1887
all 11143
imp 11142 11144
imp 11140 11145
= 3013 17
imp 11147 89
all 11148
imp 11149 89
imp 1703 1887
all 11151
imp 1889 11152
imp 11150 11153
all 11154
spec 1895 127 3114
spec 11155 899 11156
spec 11146 17 11157
= 2528 899
spec 11134 142 3114
= 1 1672
refl 899
law 11162
subst 11161 899 2528 7760 11163
mp 11159 11160 11164
intro 11165
mp 11136 11158 11166
mp 11063 11167 3114
mp 1792 3114 11168
intro 11169
mp 11064 11132 11170
subst 10915 1 5 11061 11171
mp 10890 3114 11172
intro 11173
mp 1793 3114 3114
intro 11175
intro 11176
mp 1797 11053 11177
intro 11178
dne 11179
mp 1792 11180 3114
subst 560 5 208 11181 10028
= 449 2255
imp 11183 89
all 11184
imp 11185 89
+ 2260 443
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 2252 11195
imp 11196 89
imp 11197 89
imp 1008 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11094 11206
imp 11088 11207
imp 11114 1584
imp 11209 89
imp 11210 89
imp 1008 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 10711 11219
imp 11111 11220
all 11221
spec 1599 899 3114
spec 11222 17 11223
spec 11208 1 11224
mp 10904 11225 3114
imp 1032 1790
all 11227
imp 11228 1794
imp 11229 89
imp 11063 11230
imp 11230 11063
imp 11232 89
imp 11231 11233
imp 11144 89
imp 11152 11235
imp 11236 89
imp 11142 11237
imp 11237 11142
imp 11239 89
imp 11238 11240
imp 11241 89
* 1432 127
= 59 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 1887
all 11248
imp 1503 1887
all 11250
imp 11251 1955
imp 11252 89
imp 11249 11253
imp 11253 11249
imp 11255 89
imp 11254 11256
imp 11257 89
all 11258
spec 1964 142 3114
spec 11259 127 11260
spec 11242 17 11261
mp 11232 3114 3114
intro 11263
intro 11264
mp 11234 11262 11265
intro 11266
dne 11267
= 751 142
imp 11269 89
all 11270
imp 11271 89
= 3013 288
imp 11273 89
all 11274
imp 11275 89
imp 11144 11152
imp 11276 11277
= 3031 17
imp 11279 89
all 11280
imp 11281 89
imp 1889 11251
imp 11282 11283
all 11284
spec 1895 142 3114
spec 11285 127 11286
spec 11278 17 11287
mp 11272 11288 3114
mp 1792 11289 3114
mp 11228 3114 11290
mp 1792 11291 3114
intro 11292
mp 11230 11268 11293
mp 11063 11226 11294
subst 10915 208 5 11182 11295
mp 10890 3114 11296
intro 11297
mp 1794 11174 11298
intro 11299
dne 11300
intro 11301
imp 2216 11077
imp 11303 89
imp 11304 89
imp 1008 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 11088
spec 11314 1 3114
mp 1789 11315 3114
mp 10904 11302 11316
mp 10890 3114 11317
intro 11318
gen 11319
mp 10844 10863 11320
intro 11321
dne 11322
intro 11323
gen 11324
intro 11325
gen 11326
mp 10705 10842 11327
intro 11328
gen 11329
gen 11330
mp 2701 10687 11331
intro 11332
= 184 2595
imp 11334 89
all 11335
imp 11336 89
imp 11337 1996
all 11338
all 11339
s 4557
* 11341 5
s 11342
= 529 11343
imp 11344 89
all 11345
imp 11346 89
* 1 11343
+ 11348 127
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11347 11354
imp 11355 89
imp 11356 89
imp 11340 11357
imp 11358 89
imp 11359 89
imp 1008 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 1425 2156
all 11371
all 11372
imp 11373 1516
imp 11374 89
imp 11375 89
imp 1008 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
spec 1604 847 3114
spec 11387 847 11388
s 5138
+ 11390 1
= 11391 11343
imp 11392 89
all 11393
imp 11394 89
+ 11348 5138
= 17 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
imp 11403 89
imp 11340 11404
imp 11405 89
imp 11406 89
imp 1008 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
= 184 1983
imp 11416 89
all 11417
imp 11418 89
imp 11419 2156
all 11420
all 11421
s 2590
* 11423 5
s 11424
= 529 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 127
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
imp 11438 89
imp 11422 11439
imp 11440 89
imp 11441 89
imp 1008 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
+ 5120 17
= 42 11451
+ 1648 1
= 8 11453
= 5 1648
imp 11454 11455
spec 40 1 3114
spec 39 5120 11457
spec 11456 17 11458
+ 5 127
= 11460 1
+ 1648 127
= 6060 11462
= 1 183
refl 6
law 11465
subst 11464 6 142 3114 11466
subst 1665 142 6 11467 10052
= 1013 1
+ 51 5
* 11470 17
+ 51 17
* 11472 127
= 11473 1
+ 17 5120
+ 1 127
= 128 11476
spec 15 17 3114
spec 11477 5120 11478
* 51 17
+ 11480 5120
* 51 127
+ 11482 1648
+ 1 1648
= 11483 11484
spec 56 17 3114
refl 11481
law 11487
subst 11485 11480 17 11486 11488
* 11472 1
+ 55 70
= 11490 11491
* 11470 1
+ 55 59
= 11493 11494
all 11495
spec 80 51 3114
spec 11496 5 11497
spec 11492 17 11498
subst 11474 11481 11475 11489 11499
subst 11474 11475 11451 11479 11500
= 1013 6060
= 183 1
+ 5 51
= 25 42
spec 15 5 3114
spec 11505 51 11506
+ 17 51
= 1 11508
= 11508 1
+ 5 0
s 11511
+ 17 0
s 11513
= 11514 208
add0 5
law 11516
refl 11512
law 11518
subst 11515 11511 5 11517 11519
addS 5 0
law 11521
subst 11510 11512 6 11520 11522
refl 11504
law 11524
subst 11509 11504 6 11523 11525
subst 11503 11504 11470 11507 11526
* 6 17
refl 11528
law 11529
subst 11502 6 11470 11527 11530
subst 11469 11471 11451 11501 11531
subst 11463 6 142 11468 11532
imp 11272 89
= 329 1028
imp 11535 89
all 11536
imp 11537 89
imp 335 7307
imp 1703 11539
all 11540
imp 11541 89
imp 11538 11542
imp 11543 89
imp 11276 89
* 288 127
= 11476 11546
imp 11450 11547
imp 2842 11548
imp 11545 11549
imp 11544 11550
= 329 1287
imp 11552 89
all 11553
imp 11554 89
imp 335 4643
imp 1503 11556
all 11557
imp 11558 89
imp 11555 11559
imp 11560 89
= 3031 1028
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
= 529 2868
imp 11567 89
all 11568
imp 11569 89
+ 2873 127
= 17 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
imp 11578 89
imp 2864 11579
imp 11580 89
imp 11581 89
imp 1008 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
= 13 5175
imp 11590 11591
imp 9793 11592
imp 11566 11593
imp 11561 11594
all 11595
= 329 1432
imp 11597 89
all 11598
imp 11599 89
imp 335 6471
imp 1750 11601
all 11602
imp 11603 89
imp 11600 11604
imp 11605 89
= 3398 127
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
* 2847 1287
= 184 11612
imp 11613 89
all 11614
imp 11615 89
* 3125 1432
= 59 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 1033
all 11622
imp 11623 1053
imp 11623 89
imp 11625 1067
imp 11626 89
imp 11624 11627
imp 11628 89
imp 1027 11629
imp 11616 11630
all 11631
all 11632
* 1982 288
s 11634
* 11635 5
s 11636
= 529 11637
imp 11638 89
all 11639
imp 11640 89
* 1 11637
+ 11642 127
= 17 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11641 11648
imp 11649 89
imp 11650 89
imp 11633 11651
imp 11652 89
imp 11653 89
imp 1008 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
= 13 5307
imp 11662 11663
imp 2589 11664
imp 11611 11665
imp 11606 11666
all 11667
all 11668
spec 2647 142 3114
spec 11669 127 11670
spec 11596 17 11671
spec 11551 1 11672
mp 1671 11673 3114
mp 11534 11674 3114
mp 7961 11675 3114
mp 11368 11676 3114
subst 11461 161 11451 11533 11677
mp 11452 11459 11678
subst 11450 1 5120 11679 3114
mp 11415 3114 11680
intro 11681
gen 11682
mp 11370 11389 11683
intro 11684
dne 11685
intro 11686
intro 11687
intro 11688
intro 11689
gen 11690
gen 11691
gen 11692
gen 11693
mp 2681 11333 11694
intro 11695
imp 2594 1512
all 11697
all 11698
* 1028 142
s 11700
+ 11701 1
= 11702 2614
imp 11703 89
all 11704
imp 11705 89
+ 2619 11700
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11706 11712
imp 11713 89
imp 11714 89
imp 11699 11715
imp 11716 89
imp 11717 89
imp 1008 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
+ 127 142
s 11727
+ 11728 1
= 11729 2614
imp 11730 89
all 11731
imp 11732 89
+ 2619 11727
= 17 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
imp 11741 89
imp 11699 11742
imp 11743 89
imp 11744 89
imp 1008 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11337 1759
all 11754
all 11755
+ 142 288
s 11757
+ 11758 1
= 11759 11343
imp 11760 89
all 11761
imp 11762 89
+ 11348 11757
= 17 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11763 11769
imp 11770 89
imp 11771 89
imp 11756 11772
imp 11773 89
imp 11774 89
imp 1008 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11756 11357
imp 11784 89
imp 11785 89
imp 1008 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
+ 5 17
= 11795 1
imp 11794 11796
imp 11783 11797
imp 11419 2199
all 11799
all 11800
= 484 11425
imp 11802 89
all 11803
imp 11804 89
+ 11430 142
= 17 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11805 11811
imp 11812 89
imp 11813 89
imp 11801 11814
imp 11815 89
imp 11816 89
imp 1008 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11801 11439
imp 11826 89
imp 11827 89
imp 1008 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 119
imp 11825 11837
all 11838
imp 1746 2958
all 11840
all 11841
imp 11842 1821
imp 11843 89
imp 11844 89
imp 1008 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11842 1778
imp 11854 89
imp 11855 89
imp 1008 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 119
imp 11853 11865
all 11866
all 11867
spec 1837 17 3114
spec 11868 847 11869
spec 11839 13 11870
spec 11798 163 11871
= 484 11343
imp 11873 89
all 11874
imp 11875 89
+ 11348 142
= 17 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11876 11882
imp 11883 89
imp 11884 89
imp 11340 11885
imp 11886 89
imp 11887 89
imp 1008 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 7937 11077
imp 11897 89
imp 11898 89
imp 1008 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
= 2034 11343
imp 11908 89
all 11909
imp 11910 89
+ 11348 2032
= 17 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11911 11917
imp 11918 89
imp 11919 89
imp 11756 11920
imp 11921 89
imp 11922 89
imp 1008 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11907 11931
imp 11896 11932
imp 11422 11814
imp 11934 89
imp 11935 89
imp 1008 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
= 2034 11425
imp 11945 89
all 11946
imp 11947 89
+ 11430 2032
= 17 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11948 11954
imp 11955 89
imp 11956 89
imp 11801 11957
imp 11958 89
imp 11959 89
imp 1008 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 8529 11968
imp 11944 11969
all 11970
* 2142 1287
= 184 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 2861
all 11977
all 11978
* 1465 288
s 11980
* 11981 5
s 11982
= 484 11983
imp 11984 89
all 11985
imp 11986 89
* 1 11983
+ 11988 142
= 17 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11987 11994
imp 11995 89
imp 11996 89
imp 11979 11997
imp 11998 89
imp 11999 89
imp 1008 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 11976 2958
all 12009
all 12010
= 2034 11983
imp 12012 89
all 12013
imp 12014 89
+ 11988 2032
= 17 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 12023 89
imp 12011 12024
imp 12025 89
imp 12026 89
imp 1008 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 11864 12035
imp 12008 12036
all 12037
all 12038
= 751 5
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
* 3125 1465
= 59 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 1033
all 12050
imp 12051 1053
imp 12051 89
imp 12053 1067
imp 12054 89
imp 12052 12055
imp 12056 89
imp 1027 12057
imp 11616 12058
all 12059
all 12060
= 484 11637
imp 12062 89
all 12063
imp 12064 89
+ 11642 142
= 17 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12065 12071
imp 12072 89
imp 12073 89
imp 12061 12074
imp 12075 89
imp 12076 89
imp 1008 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 11616 1759
all 12086
all 12087
= 2034 11637
imp 12089 89
all 12090
imp 12091 89
+ 11642 2032
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 12088 12101
imp 12102 89
imp 12103 89
imp 1008 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 1789 12112
imp 12085 12113
all 12114
all 12115
all 12116
imp 12044 12117
imp 1671 12118
spec 2424 127 3114
spec 12119 17 12120
mp 2574 12121 3114
mp 2575 12122 3114
spec 12039 17 12123
spec 11971 1 12124
spec 11933 5 12125
mp 2639 12126 3114
mp 2589 12127 3114
mp 11753 11872 12128
* 288 1432
= 184 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 1759
all 12135
all 12136
* 6084 5
s 12138
= 4954 12139
imp 12140 89
all 12141
imp 12142 89
* 1 12139
+ 12144 2531
= 17 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
imp 12152 89
imp 12137 12153
imp 12154 89
imp 12155 89
imp 1008 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
= 2530 8480
imp 12165 89
all 12166
imp 12167 89
+ 8485 2528
= 17 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12168 12174
imp 12175 89
imp 12176 89
imp 8478 12177
imp 12178 89
imp 12179 89
imp 1008 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
all 12188
imp 11907 12189
spec 2562 17 3114
spec 12190 5 12191
mp 2589 12192 3114
spec 12164 127 12193
mp 11726 12129 12194
intro 12195
intro 12196
intro 12197
intro 12198
gen 12199
gen 12200
gen 12201
gen 12202
mp 2648 11696 12203
intro 12204
* 875 1287
= 184 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 1512
all 12211
all 12212
+ 1205 1
* 1169 5
s 12215
= 12214 12216
imp 12217 89
all 12218
imp 12219 89
* 1 12216
+ 12221 1204
= 17 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12220 12227
imp 12228 89
imp 12229 89
imp 12213 12230
imp 12231 89
imp 12232 89
imp 1008 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 2559 12241
all 12242
* 0 1028
= 184 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 1712
all 12249
all 12250
* 0 127
s 12252
+ 12253 1
s 10297
* 12255 5
s 12256
= 12254 12257
imp 12258 89
all 12259
imp 12260 89
* 1 12257
+ 12262 12252
= 17 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12261 12268
imp 12269 89
imp 12270 89
imp 12251 12271
imp 12272 89
imp 12273 89
imp 1008 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
ind 2559
imp 1280 1512
all 12284
all 12285
+ 12255 1
= 12287 6319
imp 12288 89
all 12289
imp 12290 89
+ 6324 10297
= 17 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
imp 12299 89
imp 12286 12300
imp 12301 89
imp 12302 89
imp 1008 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
* 0 17
= 1 12312
spec 49 5 3114
refl 10294
law 12315
subst 12313 10294 0 12314 12316
= 1 10294
refl 48
law 12319
subst 12318 48 0 10300 12320
subst 10785 0 48 12321 10835
subst 12311 0 10294 12317 12322
mp 12282 12283 12323
imp 1280 1759
all 12325
all 12326
* 483 288
s 12328
+ 12329 1
= 12330 6319
imp 12331 89
all 12332
imp 12333 89
+ 6324 12328
= 17 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12334 12340
imp 12341 89
imp 12342 89
imp 12327 12343
imp 12344 89
imp 12345 89
imp 1008 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
+ 17 9485
* 208 17
+ 127 9636
= 12357 1
+ 9485 17
* 6 127
= 1 12360
= 12360 1
* 246 17
* 11470 127
= 12364 1
spec 11477 9485 11478
+ 11480 9485
+ 11482 9636
+ 1 9636
= 12368 12369
refl 12367
law 12371
subst 12370 11480 17 11486 12372
spec 11496 1 11497
spec 11495 17 12374
subst 12365 12367 12355 12373 12375
subst 12365 12355 12359 12366 12376
= 12360 6060
= 6 1
+ 1 51
spec 15 1 3114
spec 14 51 12381
= 1 11504
= 11504 1
+ 1 0
s 12385
= 11512 208
add0 1
law 12388
refl 12386
law 12390
subst 12387 12385 1 12389 12391
addS 1 0
law 12393
subst 12384 12386 208 12392 12394
refl 12380
law 12396
subst 12383 12380 208 12395 12397
subst 12379 12380 246 12382 12398
refl 12356
law 12400
subst 12378 208 246 12399 12401
subst 12362 12363 12359 12377 12402
subst 12361 12356 12359 12403 12401
subst 12358 12359 12356 12404 12366
* 1028 1432
+ 1432 12406
= 184 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 1759
all 12412
all 12413
* 142 1028
+ 1028 12415
s 12416
* 12417 5
s 12418
= 529 12419
imp 12420 89
all 12421
imp 12422 89
* 1 12419
+ 12424 127
= 17 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12423 12430
imp 12431 89
imp 12432 89
imp 12414 12433
imp 12434 89
imp 12435 89
imp 1008 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
+ 5 64
* 208 5
= 11475 1
+ 64 5
= 1 11528
= 11528 1
* 246 5
= 11471 1
spec 11505 64 11506
+ 994 64
+ 1 5120
= 11481 12455
spec 56 5 3114
refl 12454
law 12458
subst 12456 994 5 12457 12459
spec 11495 5 12374
subst 12452 12454 12445 12460 12461
subst 12452 12445 12448 12453 12462
= 11528 9485
refl 12446
law 12465
subst 12464 208 246 12399 12466
subst 12450 12451 12448 12463 12467
subst 12449 12446 12448 12468 12466
subst 12447 12448 12446 12469 12453
= 184 12406
imp 12471 89
all 12472
imp 12473 89
imp 12474 1759
all 12475
all 12476
s 12415
* 12478 5
s 12479
= 529 12480
imp 12481 89
all 12482
imp 12483 89
* 1 12480
+ 12485 127
= 17 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12484 12491
imp 12492 89
imp 12493 89
imp 12477 12494
imp 12495 89
imp 12496 89
imp 1008 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
= 2484 12419
imp 12506 89
all 12507
imp 12508 89
+ 12424 2482
= 17 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12509 12515
imp 12516 89
imp 12517 89
imp 12414 12518
imp 12519 89
imp 12520 89
imp 1008 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12505 12529
+ 1465 1028
= 184 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 2199
all 12536
all 12537
+ 1028 127
s 12539
+ 12540 1
+ 1287 142
s 12542
* 12543 5
s 12544
= 12541 12545
imp 12546 89
all 12547
imp 12548 89
* 1 12545
+ 12550 12539
= 17 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
imp 12558 89
imp 12538 12559
imp 12560 89
imp 12561 89
imp 1008 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 10858 12570
all 12571
+ 1982 1028
= 184 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 2958
all 12578
all 12579
+ 1432 142
s 12581
* 12582 5
s 12583
= 2484 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 2482
= 17 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
imp 12597 89
imp 12580 12598
imp 12599 89
imp 12600 89
imp 1008 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 8373 12609
all 12610
all 12611
imp 11907 12612
spec 2518 17 3114
spec 12613 5 12614
mp 2589 12615 3114
spec 12572 9485 12616
spec 12530 64 12617
mp 2559 12618 3114
subst 12444 12445 12446 12470 12619
subst 12354 12355 12356 12405 12620
intro 12621
gen 12622
mp 12243 12324 12623
intro 12624
gen 12625
gen 12626
mp 2563 12205 12627
intro 12628
imp 1535 1759
all 12630
all 12631
imp 12632 1555
imp 12633 89
imp 12634 89
imp 1008 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
+ 1432 1531
= 184 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 1759
all 12649
all 12650
+ 1028 483
s 12652
* 12653 5
s 12654
= 2484 12655
imp 12656 89
all 12657
imp 12658 89
* 1 12655
+ 12660 2482
= 17 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12659 12666
imp 12667 89
imp 12668 89
imp 12651 12669
imp 12670 89
imp 12671 89
imp 1008 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12643 12680
all 12681
imp 2515 12682
all 12683
+ 1287 0
= 184 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 1512
all 12690
all 12691
+ 288 0
s 12693
* 12694 5
s 12695
= 2034 12696
imp 12697 89
all 12698
imp 12699 89
* 1 12696
+ 12701 2032
= 17 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12700 12707
imp 12708 89
imp 12709 89
imp 12692 12710
imp 12711 89
imp 12712 89
imp 1008 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 10785 12721
all 12722
ind 2515
+ 1432 0
= 184 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 1759
all 12730
all 12731
+ 1028 0
s 12733
* 12734 5
s 12735
= 2484 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 2482
= 17 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
imp 12749 89
imp 12732 12750
imp 12751 89
imp 12752 89
imp 1008 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 10790 1076
imp 12762 89
imp 12763 89
imp 1008 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 10812 4581
imp 12772 12773
imp 1012 2199
all 12775
all 12776
imp 12777 10279
imp 12778 89
imp 12779 89
imp 1008 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12777 1728
imp 12789 89
imp 12790 89
imp 1008 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 119
imp 12788 12800
all 12801
spec 11868 0 11869
spec 12802 0 12803
spec 12774 1 12804
spec 1087 17 3114
mp 10774 12805 12806
mp 10785 12807 3114
+ 12694 1
= 12809 6319
imp 12810 89
all 12811
imp 12812 89
+ 6324 12693
= 17 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12813 12819
imp 12820 89
imp 12821 89
imp 12327 12822
imp 12823 89
imp 12824 89
imp 1008 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
+ 127 0
= 1 12834
add0 17
law 12836
refl 11513
law 12838
subst 12835 11513 17 12837 12839
= 1 11513
refl 11511
law 12842
subst 12841 11511 5 11517 12843
subst 11907 5 11511 12844 3114
subst 12833 17 11513 12840 12845
subst 12761 0 1 12808 12846
intro 12847
gen 12848
mp 12723 12724 12849
imp 2213 89
all 12851
imp 8373 89
all 12853
imp 12854 89
spec 1604 127 3114
spec 12855 5 12856
+ 1465 1839
= 184 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 2199
all 12863
all 12864
+ 2486 1
+ 1287 875
s 12867
* 12868 5
s 12869
= 12866 12870
imp 12871 89
all 12872
imp 12873 89
* 1 12870
+ 12875 2485
= 17 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12874 12881
imp 12882 89
imp 12883 89
imp 12865 12884
imp 12885 89
imp 12886 89
imp 1008 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
+ 1465 1287
= 184 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 2199
all 12901
all 12902
+ 1287 288
s 12904
* 12905 5
s 12906
= 12541 12907
imp 12908 89
all 12909
imp 12910 89
* 1 12907
+ 12912 12539
= 17 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12911 12918
imp 12919 89
imp 12920 89
imp 12903 12921
imp 12922 89
imp 12923 89
imp 1008 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 11228 89
+ 1982 2245
= 184 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 2958
all 12939
all 12940
+ 1287 127
s 12942
+ 12943 1
s 12644
* 12945 5
s 12946
= 12944 12947
imp 12948 89
all 12949
imp 12950 89
* 1 12947
+ 12952 12942
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12951 12958
imp 12959 89
imp 12960 89
imp 12941 12961
imp 12962 89
imp 12963 89
imp 1008 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 11228 209
imp 12933 119
imp 12974 89
imp 12973 12975
imp 1843 2199
all 12977
all 12978
imp 12979 10879
imp 12980 89
imp 12981 89
imp 1008 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 2141 2958
all 12991
all 12992
imp 12993 2175
imp 12994 89
imp 12995 89
imp 1008 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 2249 2958
all 13005
all 13006
imp 13007 2369
imp 13008 89
imp 13009 89
imp 1008 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 1703 10637
all 13019
imp 13020 1875
imp 13020 89
imp 13022 336
imp 13023 89
imp 13021 13024
imp 13025 89
imp 13018 13026
imp 13004 13027
imp 2811 2910
all 13029
all 13030
imp 13031 10963
imp 13032 89
imp 13033 89
imp 1008 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 10978 2910
all 13043
all 13044
imp 13045 10998
imp 13046 89
imp 13047 89
imp 1008 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 1503 11010
all 13057
imp 13058 1875
imp 13058 89
imp 13060 336
imp 13061 89
imp 13059 13062
imp 13063 89
imp 13056 13064
imp 13042 13065
all 13066
imp 1843 3138
all 13068
all 13069
imp 13070 1863
imp 13071 89
imp 13072 89
imp 1008 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 1750 1790
all 13082
imp 13083 1875
imp 13083 89
imp 13085 336
imp 13086 89
imp 13084 13087
imp 13088 89
imp 13081 13089
imp 9460 13090
all 13091
all 13092
spec 1885 142 3114
spec 13093 17 13094
spec 13067 1 13095
spec 13028 5 13096
mp 2213 13097 3114
mp 12990 13098 3114
mp 12974 3114 3114
intro 13100
intro 13101
mp 12976 13099 13102
intro 13103
dne 13104
mp 12933 13105 3114
subst 560 5 1 13106 10028
imp 1280 2958
all 13108
all 13109
+ 12543 1
= 13111 6319
imp 13112 89
all 13113
imp 13114 89
+ 6324 12542
= 17 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13115 13121
imp 13122 89
imp 13123 89
imp 13110 13124
imp 13125 89
imp 13126 89
imp 1008 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
s 148
+ 142 183
= 2483 1
+ 17 142
+ 51 13139
+ 288 443
= 1 13141
= 13141 1
+ 142 11472
+ 51 127
+ 288 13145
= 13146 1
+ 51 148
+ 51 2482
= 13149 246
+ 288 1
+ 1 288
= 13151 13152
spec 15 142 3114
spec 13153 17 13154
refl 13148
law 13156
subst 13150 148 13139 13155 13157
+ 288 246
+ 51 13151
= 13159 13160
+ 1028 8
+ 1028 1
+ 5 13163
= 13162 13164
all 13165
spec 34 142 3114
spec 13166 51 13167
spec 13161 17 13168
subst 13147 13148 13140 13158 13169
= 13141 13151
= 443 1
spec 11477 51 11478
+ 127 51
= 1 13174
= 13174 1
s 12834
= 13177 208
refl 11514
law 13179
subst 13178 11513 17 12837 13180
addS 17 0
law 13182
subst 13176 11514 183 13181 13183
refl 11508
law 13185
subst 13175 11508 183 13184 13186
subst 13172 11508 11472 13173 13187
refl 13137
law 13189
subst 13171 183 11472 13188 13190
subst 13143 13144 13140 13170 13191
subst 13142 13137 13140 13192 13190
+ 13139 51
+ 127 288
+ 13195 51
= 13196 1
+ 51 142
+ 17 13198
+ 127 246
+ 51 128
= 13200 13201
+ 142 8
+ 5 143
= 13203 13204
all 13205
spec 34 17 3114
spec 13206 51 13207
spec 13202 142 13208
+ 142 51
+ 17 13210
+ 288 51
+ 127 13212
= 13213 128
spec 13153 51 13154
refl 13211
law 13216
subst 13214 13210 13198 13215 13217
+ 13195 1
+ 127 13151
= 13219 13220
+ 142 5
+ 13222 1
= 13223 13203
all 13224
spec 23 17 3114
spec 13225 142 13226
spec 13221 51 13227
subst 13197 13211 13199 13218 13228
subst 13197 13199 13140 13209 13229
s 13139
= 1 13196
+ 13139 0
s 13233
+ 13195 0
s 13235
= 13236 208
add0 13139
law 13238
refl 13234
law 13240
subst 13237 13233 13139 13239 13241
addS 13139 0
law 13243
subst 13197 13234 13231 13242 13244
refl 13194
law 13246
subst 13232 13194 13231 13245 13247
= 2483 208
refl 13136
law 13250
subst 13249 148 13139 13155 13251
subst 13138 13231 13194 13248 13252
subst 13138 13194 13140 13230 13253
subst 13138 13140 13137 13193 13254
+ 1982 1432
s 13256
= 184 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 2958
all 13262
all 13263
s 2474
s 13265
* 13266 5
s 13267
= 529 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 127
= 17 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
imp 13281 89
imp 13264 13282
imp 13283 89
imp 13284 89
imp 1008 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
refl 128
law 13294
= 59 2485
imp 13296 89
all 13297
imp 13298 89
imp 13299 334
imp 1032 13300
all 13301
imp 13302 89
= 184 13256
imp 13304 89
all 13305
imp 13306 89
imp 13307 2958
all 13308
all 13309
* 13265 5
s 13311
= 529 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 127
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
imp 13325 89
imp 13310 13326
imp 13327 89
imp 13328 89
imp 1008 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
= 59 12904
imp 13338 89
all 13339
imp 13340 89
imp 13341 334
imp 1703 13342
all 13343
imp 13344 89
imp 13345 13293
imp 13337 13346
imp 1425 2910
all 13348
all 13349
imp 13350 1516
imp 13351 89
imp 13352 89
imp 1008 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 1535 2910
all 13362
all 13363
imp 13364 1555
imp 13365 89
imp 13366 89
imp 1008 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 1507 13375
imp 13361 13376
all 13377
spec 1570 142 3114
spec 13378 148 13379
spec 13347 128 13380
mp 12932 13381 3114
imp 13302 11228
imp 11228 13302
imp 13384 89
imp 13383 13385
+ 1287 17
= 59 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 334
imp 1703 13392
all 13393
imp 13394 11152
imp 11152 13394
imp 13396 89
imp 13395 13397
imp 13398 89
spec 2444 142 3114
spec 13399 17 13400
mp 13383 3114 3114
intro 13402
intro 13403
mp 13386 13401 13404
intro 13405
dne 13406
mp 13302 13407 3114
mp 11228 3114 13408
intro 13409
mp 13303 13382 13410
subst 13293 128 128 13295 13411
subst 13135 13136 13137 13255 13412
subst 12972 1 5 13107 13413
mp 12895 3114 13414
intro 13415
mp 12973 3114 3114
intro 13417
intro 13418
mp 12976 13099 13419
intro 13420
dne 13421
mp 11228 13422 3114
subst 560 5 208 13423 10028
+ 1287 483
s 13425
+ 13426 1
= 13427 6319
imp 13428 89
all 13429
imp 13430 89
+ 6324 13425
= 17 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 89
imp 13110 13440
imp 13441 89
imp 13442 89
imp 1008 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
s 128
+ 127 208
s 13222
= 13454 1
+ 51 11476
+ 142 6
= 1 13457
= 13457 1
+ 142 11470
= 13460 1
+ 51 13222
= 13462 246
+ 1 142
= 143 13464
spec 15 127 3114
spec 13465 1 13466
refl 13201
law 13468
subst 13463 128 11476 13467 13469
+ 142 246
+ 51 143
= 13471 13472
+ 288 8
+ 5 13151
= 13474 13475
all 13476
spec 34 127 3114
spec 13477 51 13478
spec 13473 1 13479
subst 13461 13201 13456 13470 13480
= 13457 143
refl 13453
law 13483
subst 13482 208 246 12399 13484
subst 13459 13200 13456 13481 13485
subst 13458 13453 13456 13486 13484
+ 11476 51
+ 5 142
+ 13489 51
= 13490 1
+ 1 13145
+ 5 246
+ 51 8
= 13493 13494
spec 34 1 3114
spec 33 51 13496
spec 13495 127 13497
+ 1 13174
+ 5 13210
= 13500 8
spec 13465 51 13466
refl 13499
law 13503
subst 13501 13174 13145 13502 13504
+ 13489 1
= 13506 13204
spec 23 1 3114
spec 22 127 13508
spec 13507 51 13509
subst 13491 13499 13492 13505 13510
subst 13491 13492 13456 13498 13511
s 11476
= 1 13490
+ 11476 0
s 13515
+ 13489 0
s 13517
= 13518 208
add0 11476
law 13520
refl 13516
law 13522
subst 13519 13515 11476 13521 13523
addS 11476 0
law 13525
subst 13491 13516 13513 13524 13526
refl 13488
law 13528
subst 13514 13488 13513 13527 13529
= 13454 208
refl 13452
law 13532
subst 13531 128 11476 13467 13533
subst 13455 13513 13488 13530 13534
subst 13455 13488 13456 13512 13535
subst 13455 13456 13453 13487 13536
= 449 13268
imp 13538 89
all 13539
imp 13540 89
+ 13273 443
= 17 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 89
imp 13264 13550
imp 13551 89
imp 13552 89
imp 1008 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13344 13561
imp 13337 13562
imp 13364 1584
imp 13564 89
imp 13565 89
imp 1008 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 1505 13574
imp 13361 13575
all 13576
spec 1599 142 3114
spec 13577 148 13578
spec 13563 128 13579
mp 12932 13580 3114
mp 13384 3114 3114
intro 13582
intro 13583
mp 13386 13401 13584
intro 13585
dne 13586
mp 11228 13587 3114
mp 13302 13581 13588
subst 13293 13452 13453 13537 13589
subst 13451 13136 13137 13255 13590
subst 12972 208 5 13424 13591
mp 12895 3114 13592
intro 13593
mp 12933 13416 13594
intro 13595
dne 13596
intro 13597
imp 12993 11077
imp 13599 89
imp 13600 89
imp 1008 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
= 12944 13312
imp 13610 89
all 13611
imp 13612 89
+ 13317 12942
= 17 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13613 13619
imp 13620 89
imp 13621 89
imp 13310 13622
imp 13623 89
imp 13624 89
imp 1008 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13609 13633
spec 13634 1 3114
mp 2213 13635 3114
mp 12932 13598 13636
mp 12895 3114 13637
intro 13638
gen 13639
mp 12852 12857 13640
intro 13641
dne 13642
intro 13643
gen 13644
intro 13645
gen 13646
mp 12684 12850 13647
intro 13648
gen 13649
gen 13650
mp 2519 12629 13651
intro 13652
= 59 2032
imp 13654 89
all 13655
imp 13656 89
imp 13657 334
imp 296 13658
spec 13659 1 3114
mp 300 13660 3114
= 70 13222
imp 13662 89
all 13663
imp 13664 89
imp 261 13665
imp 283 13666
spec 2429 1 3114
spec 2428 17 13668
spec 13667 5 13669
mp 300 13670 3114
mp 275 13671 3114
mp 2435 13661 13672
intro 13673
intro 13674
gen 13675
intro 13676
mp 2439 3114 13677
spec 1528 1 3114
mp 300 13679 3114
imp 13665 261
imp 283 13681
spec 730 1 3114
spec 729 17 13683
spec 13682 5 13684
mp 300 13685 3114
mp 2435 13686 3114
mp 275 13680 13687
intro 13688
intro 13689
gen 13690
intro 13691
mp 2440 13678 13692
intro 13693
gen 13694
gen 13695
mp 2445 13653 13696
intro 13697
= 784 2431
imp 13699 89
all 13700
imp 13701 89
= 784 17
imp 13703 89
all 13704
= 751 2032
imp 13706 89
all 13707
imp 13708 89
* 142 8
= 13710 2431
spec 13707 8 3114
* 288 18
= 13713 1
+ 782 784
+ 8016 749
= 13716 1
= 750 143
refl 794
law 13719
subst 13718 784 17 3114 13720
+ 1 749
= 13716 13722
refl 13715
law 13724
subst 13723 782 127 3114 13725
subst 13717 794 2431 13721 13726
* 288 25
+ 8016 751
= 13728 13729
* 1028 8
+ 5175 3013
= 13731 13732
all 13733
spec 74 142 3114
spec 13734 5 13735
spec 13730 1 13736
subst 13714 13715 2431 13727 13737
mp 13711 13712 13738
intro 13739
mp 13709 3114 13740
intro 13741
gen 13742
mp 13705 3114 13743
intro 13744
dne 13745
mp 13702 3114 13746
intro 13747
gen 13748
mp 382 3114 13749
intro 13750
dne 13751
intro 13752
intro 13753
gen 13754
gen 13755
gen 13756
mp 2430 13698 13757
intro 13758
* 1465 1839
= 184 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 1996
all 13765
all 13766
* 1287 875
s 13768
* 13769 5
s 13770
= 484 13771
imp 13772 89
all 13773
imp 13774 89
* 1 13771
+ 13776 142
= 17 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13775 13782
imp 13783 89
imp 13784 89
imp 13767 13785
imp 13786 89
imp 13787 89
imp 1008 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13764 1759
all 13797
all 13798
= 2034 13771
imp 13800 89
all 13801
imp 13802 89
+ 13776 2032
= 17 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13803 13809
imp 13810 89
imp 13811 89
imp 13799 13812
imp 13813 89
imp 13814 89
imp 1008 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 1874 13823
imp 13796 13824
all 13825
all 13826
imp 2062 13827
all 13828
* 1432 0
= 184 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 2608
all 13835
all 13836
* 1028 0
s 13838
* 13839 5
s 13840
= 484 13841
imp 13842 89
all 13843
imp 13844 89
* 1 13841
+ 13846 142
= 17 13847
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 13845 13852
imp 13853 89
imp 13854 89
imp 13837 13855
imp 13856 89
imp 13857 89
imp 1008 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13834 1512
all 13867
all 13868
= 2034 13841
imp 13870 89
all 13871
imp 13872 89
+ 13846 2032
= 17 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13873 13879
imp 13880 89
imp 13881 89
imp 13869 13882
imp 13883 89
imp 13884 89
imp 1008 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 10785 13893
imp 13866 13894
all 13895
all 13896
ind 2062
imp 10893 1821
imp 13899 89
imp 13900 89
imp 1008 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
= 2034 1764
imp 13910 89
all 13911
imp 13912 89
+ 1769 2032
= 17 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13913 13919
imp 13920 89
imp 13921 89
imp 1762 13922
imp 13923 89
imp 13924 89
imp 1008 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 10812 13933
imp 13909 13934
all 13935
all 13936
* 5 0
* 17 0
= 1 13939
mul0 5
law 13941
refl 13938
law 13943
subst 13940 13938 0 13942 13944
= 1 18
= 13 5
imp 10738 10279
imp 13948 89
imp 13949 89
imp 1008 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 1012 1996
all 13959
all 13960
imp 13961 1728
imp 13962 89
imp 13963 89
imp 1008 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 206
spec 1741 847 3114
spec 13973 5 13974
mp 13958 13975 3114
subst 560 5 0 13976 10028
spec 3 1 3114
subst 13947 0 5 13977 13978
refl 8
law 13980
subst 13946 8 1 13979 13981
subst 10812 1 8 13982 3114
intro 13983
intro 13984
gen 13985
gen 13986
subst 13937 0 13938 13945 13987
mp 13897 13898 13988
= 127 208
imp 13990 89
all 13991
spec 213 17 3114
= 0 17
spec 4583 17 4584
spec 4595 17 4600
mp 4593 13996 4602
mp 1969 3114 3114
intro 13998
intro 13999
mp 1974 3114 14000
intro 14001
dne 14002
mp 1969 13997 14003
mp 666 13995 14004
subst 661 17 0 3114 10241
mp 13994 14005 14006
intro 14007
mp 1606 13993 14008
* 1982 2245
= 184 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 2156
all 14015
all 14016
* 1432 1531
s 14018
* 14019 5
s 14020
= 484 14021
imp 14022 89
all 14023
imp 14024 89
* 1 14021
+ 14026 142
= 17 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14025 14032
imp 14033 89
imp 14034 89
imp 14017 14035
imp 14036 89
imp 14037 89
imp 1008 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14014 2199
all 14047
all 14048
= 2034 14021
imp 14050 89
all 14051
imp 14052 89
+ 14026 2032
= 17 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14053 14059
imp 14060 89
imp 14061 89
imp 14049 14062
imp 14063 89
imp 14064 89
imp 1008 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 2380 14073
imp 14046 14074
all 14075
all 14076
imp 1746 2861
all 14078
all 14079
imp 14080 1821
imp 14081 89
imp 14082 89
imp 1008 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 11842 13922
imp 14092 89
imp 14093 89
imp 1008 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 11009 14102
imp 14091 14103
all 14104
all 14105
+ 163 208
* 127 6
+ 9485 6
* 1 183
= 14109 14110
subst 2568 127 208 3114 10122
+ 11528 6
= 14113 1
+ 1 12448
+ 51 14115
* 208 6
* 6 183
= 1 14118
= 14118 1
* 246 11470
* 11470 11472
= 14122 1
+ 1 64
+ 11470 14124
+ 5 5120
+ 11472 14126
= 14127 1
+ 5 14124
+ 51 14129
+ 17 14126
+ 51 14131
= 14132 246
= 14131 1
+ 1 12445
+ 5 11475
= 14136 8
refl 14135
law 14138
subst 14137 12445 12448 12453 14139
+ 127 8
+ 5 128
= 14141 14142
all 14143
spec 34 5 3114
spec 14144 1 14145
spec 32 64 14146
subst 14134 14135 14115 14140 14147
refl 14130
law 14149
subst 14133 14129 14115 14148 14150
+ 11472 1
+ 51 25
= 14152 14153
+ 11470 1
= 14155 13494
all 14156
spec 23 51 3114
spec 14157 5 14158
spec 14154 14124 14159
subst 14128 14130 14116 14151 14160
* 51 11470
* 1 11470
+ 14162 14163
* 51 11472
* 5 11472
+ 14165 14166
= 14167 1
+ 11470 14163
+ 11472 14166
= 14170 14152
= 14166 1
+ 52 64
* 5 51
+ 14174 5120
= 14175 12455
refl 14173
law 14177
subst 14176 52 1 10056 14178
* 5 246
+ 14174 59
= 14180 14181
spec 74 1 3114
spec 73 51 14183
spec 14182 5 14184
subst 14172 14173 14124 14179 14185
refl 14169
law 14187
subst 14171 14163 14124 14186 14188
+ 1 14166
= 14167 14190
= 14165 1
+ 399 994
+ 399 11480
= 14194 1
+ 51 994
+ 51 11480
= 14197 246
refl 14196
law 14199
subst 14198 994 5 12457 14200
+ 1 11480
= 14194 14202
spec 56 51 3114
refl 14193
law 14205
subst 14203 399 51 14204 14206
subst 14195 14196 11470 14201 14207
* 51 246
+ 399 55
= 14209 14210
* 51 8
+ 994 55
= 14212 14213
all 14214
spec 74 51 3114
spec 14215 51 14216
spec 14211 5 14217
subst 14192 14193 11470 14208 14218
refl 14164
law 14220
subst 14191 14162 11470 14219 14221
subst 14168 14169 14125 14189 14222
spec 11495 11470 12374
subst 14123 14164 14125 14223 14224
subst 14123 14125 14116 14161 14225
* 246 6
* 11470 183
= 14228 11493
refl 14227
law 14230
subst 14229 6 11470 11527 14231
= 14118 14110
refl 14117
law 14234
subst 14233 208 246 12399 14235
subst 14120 14227 14121 14232 14236
subst 14120 14121 14116 14226 14237
subst 14119 14117 14116 14238 14235
+ 12448 246
+ 11451 11470
= 14241 1
+ 51 13
+ 64 14243
+ 51 11795
+ 5120 14245
= 14246 1
+ 64 13
+ 51 14248
+ 5120 11795
+ 51 14250
= 14251 246
+ 5120 8
+ 5120 1
+ 5 14254
= 14253 14255
+ 1648 8
+ 5 11453
= 14257 14258
all 14259
spec 34 64 3114
spec 14260 1 14261
spec 14256 5 14262
refl 14249
law 14264
subst 14252 14248 14115 14263 14265
+ 5120 246
+ 51 14254
= 14267 14268
spec 14260 51 14261
spec 14269 13 14270
subst 14247 14249 14116 14266 14271
+ 64 13493
+ 17 11470
+ 5120 14274
= 14275 14254
= 14274 1
+ 51 18
= 14278 246
spec 11505 1 11506
refl 13494
law 14281
subst 14279 8 13 14280 14282
+ 17 246
= 14284 14153
spec 14144 51 14145
spec 14285 1 14286
subst 14277 13494 14243 14283 14287
refl 14273
law 14289
subst 14276 13493 14243 14288 14290
+ 11451 1
+ 5120 25
= 14292 14293
+ 1648 5
+ 14295 1
= 14296 14257
all 14297
spec 23 64 3114
spec 14298 5 14299
spec 14294 246 14300
subst 14242 14273 14244 14291 14301
subst 14242 14244 14116 14272 14302
+ 12448 208
+ 11451 6
= 14305 14292
refl 14304
law 14307
subst 14306 208 246 12399 14308
+ 1 6
= 14113 14310
+ 12446 208
refl 14312
law 14313
subst 14311 12446 12448 12468 14314
subst 14114 14304 14240 14309 14315
subst 14114 14240 14116 14303 14316
subst 14114 14116 14117 14239 14317
subst 14111 208 127 14112 14318
+ 8791 1839
= 184 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 2861
all 14325
all 14326
+ 1977 875
s 14328
* 14329 5
s 14330
= 484 14331
imp 14332 89
all 14333
imp 14334 89
* 1 14331
+ 14336 142
= 17 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14335 14342
imp 14343 89
imp 14344 89
imp 14327 14345
imp 14346 89
imp 14347 89
imp 1008 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14324 2958
all 14357
all 14358
= 2034 14331
imp 14360 89
all 14361
imp 14362 89
+ 14336 2032
= 17 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
imp 14371 89
imp 14359 14372
imp 14373 89
imp 14374 89
imp 1008 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 11009 14383
imp 14356 14384
all 14385
all 14386
imp 908 14387
= 184 2318
imp 14389 89
all 14390
imp 14391 89
imp 14392 2156
all 14393
all 14394
s 2327
* 14396 5
s 14397
= 484 14398
imp 14399 89
all 14400
imp 14401 89
* 1 14398
+ 14403 142
= 17 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14402 14409
imp 14410 89
imp 14411 89
imp 14395 14412
imp 14413 89
imp 14414 89
imp 1008 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14392 2199
all 14424
all 14425
= 2034 14398
imp 14427 89
all 14428
imp 14429 89
+ 14403 2032
= 17 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14430 14436
imp 14437 89
imp 14438 89
imp 14426 14439
imp 14440 89
imp 14441 89
imp 1008 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 11313 14450
imp 14423 14451
all 14452
all 14453
= 7 1028
imp 14455 89
all 14456
imp 14457 89
* 2847 1432
+ 14459 1839
= 184 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 3187
all 14465
all 14466
* 1982 1028
+ 14468 875
s 14469
* 14470 5
s 14471
= 484 14472
imp 14473 89
all 14474
imp 14475 89
* 1 14472
+ 14477 142
= 17 14478
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 14476 14483
imp 14484 89
imp 14485 89
imp 14467 14486
imp 14487 89
imp 14488 89
imp 1008 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 2249 2910
all 14498
all 14499
imp 14500 2369
imp 14501 89
imp 14502 89
imp 1008 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14464 2910
all 14512
all 14513
= 2034 14472
imp 14515 89
all 14516
imp 14517 89
+ 14477 2032
= 17 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14518 14524
imp 14525 89
imp 14526 89
imp 14514 14527
imp 14528 89
imp 14529 89
imp 1008 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14511 14538
imp 14497 14539
all 14540
all 14541
imp 14458 14542
all 14543
imp 12039 14544
imp 11534 14545
imp 1671 14546
imp 11150 89
= 7 1287
imp 14549 89
all 14550
imp 14551 89
+ 11617 1839
= 184 14553
imp 14554 89
all 14555
imp 14556 89
* 3273 1982
= 59 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 1033
all 14563
imp 14564 1053
imp 14564 89
imp 14566 1067
imp 14567 89
imp 14565 14568
imp 14569 89
imp 1027 14570
imp 14557 14571
all 14572
all 14573
* 2142 1028
+ 14575 875
s 14576
* 14577 5
s 14578
= 484 14579
imp 14580 89
all 14581
imp 14582 89
* 1 14579
+ 14584 142
= 17 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14583 14590
imp 14591 89
imp 14592 89
imp 14574 14593
imp 14594 89
imp 14595 89
imp 1008 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14557 2199
all 14605
all 14606
= 2034 14579
imp 14608 89
all 14609
imp 14610 89
+ 14584 2032
= 17 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14611 14617
imp 14618 89
imp 14619 89
imp 14607 14620
imp 14621 89
imp 14622 89
imp 1008 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 2380 14631
imp 14604 14632
all 14633
all 14634
imp 14552 14635
all 14636
imp 12116 14637
imp 14548 14638
imp 11544 14639
all 14640
spec 2418 127 3114
spec 14641 17 14642
spec 14547 5 14643
mp 2574 14644 3114
mp 2575 14645 3114
mp 14454 14646 3114
spec 14388 1 14647
imp 12379 201
spec 125 208 3114
spec 14649 127 14650
mp 2649 14651 14112
mp 846 14648 14652
subst 14106 14107 14108 14319 14653
mp 14077 3114 14654
intro 14655
gen 14656
mp 13992 14009 14657
intro 14658
dne 14659
intro 14660
gen 14661
mp 13829 13989 14662
intro 14663
intro 14664
gen 14665
gen 14666
mp 2425 13759 14667
intro 14668
= 1037 142
imp 14670 89
all 14671
imp 14672 89
+ 2318 10982
= 184 14674
imp 14675 89
all 14676
imp 14677 89
imp 14678 2156
all 14679
all 14680
+ 2327 1847
s 14682
* 14683 5
s 14684
= 484 14685
imp 14686 89
all 14687
imp 14688 89
* 1 14685
+ 14690 142
= 17 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 14689 14696
imp 14697 89
imp 14698 89
imp 14681 14699
imp 14700 89
imp 14701 89
imp 1008 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14678 2199
all 14711
all 14712
= 2034 14685
imp 14714 89
all 14715
imp 14716 89
+ 14690 2032
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14717 14723
imp 14724 89
imp 14725 89
imp 14713 14726
imp 14727 89
imp 14728 89
imp 1008 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 2380 14737
imp 14710 14738
all 14739
all 14740
imp 14673 14741
imp 2412 14742
all 14743
+ 1977 51
= 184 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 1996
all 14750
all 14751
+ 2000 51
s 14753
* 14754 5
s 14755
= 484 14756
imp 14757 89
all 14758
imp 14759 89
* 1 14756
+ 14761 142
= 17 14762
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 14760 14767
imp 14768 89
imp 14769 89
imp 14752 14770
imp 14771 89
imp 14772 89
imp 1008 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14749 1759
all 14782
all 14783
= 2034 14756
imp 14785 89
all 14786
imp 14787 89
+ 14761 2032
= 17 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14788 14794
imp 14795 89
imp 14796 89
imp 14784 14797
imp 14798 89
imp 14799 89
imp 1008 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 1874 14808
imp 14781 14809
all 14810
all 14811
imp 666 14812
ind 2412
imp 1746 2156
all 14815
all 14816
imp 14817 1821
imp 14818 89
imp 14819 89
imp 1008 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 2202 13922
imp 14829 89
imp 14830 89
imp 1008 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 2380 14839
imp 14828 14840
all 14841
all 14842
+ 70 51
s 163
= 14845 1
+ 51 9485
+ 163 51
= 1 14848
= 14848 1
+ 9485 51
+ 9636 1
= 14852 12369
spec 15 9485 3114
spec 14853 51 14854
= 14848 12380
spec 9134 1 9135
refl 14844
law 14858
subst 14856 70 9485 14857 14859
subst 14850 14851 14847 14855 14860
subst 14849 14844 14847 14861 14859
s 9485
+ 9636 51
= 1 14864
= 14864 1
+ 9485 0
s 14867
+ 9636 0
s 14869
= 14870 208
add0 9485
law 14872
refl 14868
law 14874
subst 14871 14867 9485 14873 14875
addS 9485 0
law 14877
subst 14866 14868 14863 14876 14878
refl 14851
law 14880
subst 14865 14851 14863 14879 14881
= 14845 208
refl 1187
law 14884
subst 14883 70 9485 14857 14885
subst 14846 14863 14851 14882 14886
subst 14846 14851 14847 14855 14887
subst 14846 14847 14844 14862 14888
* 1982 1287
= 184 14890
imp 14891 89
all 14892
imp 14893 89
imp 14894 2156
all 14895
all 14896
* 1432 288
s 14898
* 14899 5
s 14900
= 484 14901
imp 14902 89
all 14903
imp 14904 89
* 1 14901
+ 14906 142
= 17 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14905 14912
imp 14913 89
imp 14914 89
imp 14897 14915
imp 14916 89
imp 14917 89
imp 1008 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14894 2199
all 14927
all 14928
= 2034 14901
imp 14930 89
all 14931
imp 14932 89
+ 14906 2032
= 17 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 14941 89
imp 14929 14942
imp 14943 89
imp 14944 89
imp 1008 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 2213 14953
imp 14926 14954
all 14955
all 14956
s 14890
= 184 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 2156
all 14963
all 14964
s 14899
* 14966 5
s 14967
= 484 14968
imp 14969 89
all 14970
imp 14971 89
* 1 14968
+ 14973 142
= 17 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 14972 14979
imp 14980 89
imp 14981 89
imp 14965 14982
imp 14983 89
imp 14984 89
imp 1008 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 12979 1863
imp 14994 89
imp 14995 89
imp 1008 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 14962 2199
all 15005
all 15006
= 2034 14968
imp 15008 89
all 15009
imp 15010 89
+ 14973 2032
= 17 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
imp 15019 89
imp 15007 15020
imp 15021 89
imp 15022 89
imp 1008 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15004 15031
imp 14993 15032
all 15033
all 15034
imp 14957 15035
imp 2575 15036
imp 2574 15037
= 751 17
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
* 2847 1465
= 59 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 1033
all 15049
imp 15050 1053
imp 15050 89
imp 15052 1067
imp 15053 89
imp 15051 15054
imp 15055 89
imp 1027 15056
imp 11976 15057
all 15058
all 15059
imp 15060 11997
imp 15061 89
imp 15062 89
imp 1008 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 11976 1759
all 15072
all 15073
imp 15074 12024
imp 15075 89
imp 15076 89
imp 1008 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 1789 15085
imp 15071 15086
all 15087
all 15088
s 11972
= 184 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 15057
all 15095
all 15096
s 11981
* 15098 5
s 15099
= 484 15100
imp 15101 89
all 15102
imp 15103 89
* 1 15100
+ 15105 142
= 17 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15104 15111
imp 15112 89
imp 15113 89
imp 15097 15114
imp 15115 89
imp 15116 89
imp 1008 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15094 1759
all 15126
all 15127
= 2034 15100
imp 15129 89
all 15130
imp 15131 89
+ 15105 2032
= 17 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15132 15138
imp 15139 89
imp 15140 89
imp 15128 15141
imp 15142 89
imp 15143 89
imp 1008 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 1874 15152
imp 15125 15153
all 15154
all 15155
imp 15089 15156
imp 15043 15157
imp 1671 15158
all 15159
spec 2134 17 3114
spec 15160 5 15161
spec 15038 1 15162
mp 1975 15163 3114
mp 1976 15164 3114
mp 2062 15165 3114
subst 14843 1187 14844 14889 15166
intro 15167
mp 14813 14814 15168
s 14107
s 208
+ 163 15171
+ 161 6
s 15173
= 15174 1
+ 51 12369
+ 51 15176
+ 161 1036
= 1 15178
= 15178 1
+ 51 246
+ 9636 15181
+ 51 11470
+ 1643 15183
= 15184 1
+ 9636 246
+ 51 15186
+ 1643 11470
+ 51 15188
= 15189 246
= 15188 1
+ 51 14852
+ 1643 5
+ 51 15193
= 15194 246
+ 1643 1
+ 1 1643
= 15196 15197
spec 15 9636 3114
spec 15198 1 15199
refl 15192
law 15201
subst 15195 14852 12369 15200 15202
+ 1643 246
+ 51 15196
= 15204 15205
+ 2531 8
+ 2531 1
+ 5 15208
= 15207 15209
all 15210
spec 34 9636 3114
spec 15211 51 15212
spec 15206 1 15213
subst 15191 15192 15176 15203 15214
refl 15187
law 15216
subst 15190 15186 15176 15215 15217
spec 15206 246 15213
subst 15185 15187 15177 15218 15219
+ 9636 15171
+ 1643 1036
= 15222 15196
= 1036 1
+ 246 51
+ 11470 51
= 15226 1
+ 51 12380
+ 51 11504
= 15229 246
refl 15228
law 15231
subst 15230 12380 246 12382 15232
spec 14157 1 14158
spec 14156 51 15234
subst 15227 15228 15181 15233 15235
s 246
= 1 15226
+ 246 0
s 15239
+ 11470 0
s 15241
= 15242 208
add0 246
law 15244
refl 15240
law 15246
subst 15243 15239 246 15245 15247
addS 246 0
law 15249
subst 15227 15240 15237 15248 15250
refl 15225
law 15252
subst 15238 15225 15237 15251 15253
= 1036 208
refl 15171
law 15256
subst 15255 208 246 12399 15257
subst 15224 15237 15225 15254 15258
subst 15224 15225 15181 15236 15259
refl 15221
law 15261
subst 15223 15171 15181 15260 15262
+ 1 1036
= 15178 15264
spec 7225 5 7226
refl 15172
law 15267
subst 15265 163 9636 15266 15268
subst 15180 15221 15182 15263 15269
subst 15180 15182 15177 15220 15270
subst 15179 15172 15177 15271 15268
+ 15176 51
+ 5 1643
+ 51 15274
+ 15275 51
= 15276 1
+ 12369 51
+ 51 15278
+ 15274 51
+ 51 15280
= 15281 246
= 15280 1
+ 51 9636
+ 1 15284
spec 13495 9636 13497
+ 1 14864
+ 1643 51
+ 5 15288
= 15289 8
spec 15198 51 15199
refl 15287
law 15292
subst 15290 14864 15284 15291 15293
+ 15274 1
+ 5 15196
= 15295 15296
spec 22 9636 13508
spec 15297 51 15298
subst 15283 15287 15285 15294 15299
subst 15283 15285 15176 15286 15300
refl 15279
law 15302
subst 15282 15278 15176 15301 15303
+ 15275 1
+ 51 15295
= 15305 15306
spec 14157 12369 14158
spec 15307 51 15308
subst 15277 15279 15177 15304 15309
s 15176
= 1 15276
+ 15176 0
s 15313
+ 15275 0
s 15315
= 15316 208
add0 15176
law 15318
refl 15314
law 15320
subst 15317 15313 15176 15319 15321
addS 15176 0
law 15323
subst 15277 15314 15311 15322 15324
refl 15273
law 15326
subst 15312 15273 15311 15325 15327
= 15174 208
= 15173 1
+ 9636 208
+ 1643 6
= 15332 15196
refl 15331
law 15334
subst 15333 208 246 12399 15335
= 15173 14310
refl 14107
law 15338
subst 15337 163 9636 15266 15339
subst 15330 15331 15186 15336 15340
subst 15330 15186 15176 15215 15341
refl 15170
law 15343
subst 15329 14107 15176 15342 15344
subst 15175 15311 15273 15328 15345
subst 15175 15273 15177 15310 15346
subst 15175 15177 15172 15272 15347
+ 11546 183
= 59 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 334
imp 292 15354
all 15355
+ 11700 443
= 59 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 334
imp 1032 15362
all 15363
+ 8791 2245
= 184 15365
imp 15366 89
all 15367
imp 15368 89
imp 15369 2861
all 15370
all 15371
+ 1977 1531
s 15373
* 15374 5
s 15375
= 484 15376
imp 15377 89
all 15378
imp 15379 89
* 1 15376
+ 15381 142
= 17 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15380 15387
imp 15388 89
imp 15389 89
imp 15372 15390
imp 15391 89
imp 15392 89
imp 1008 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15369 2958
all 15402
all 15403
= 2034 15376
imp 15405 89
all 15406
imp 15407 89
+ 15381 2032
= 17 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15408 15414
imp 15415 89
imp 15416 89
imp 15404 15417
imp 15418 89
imp 15419 89
imp 1008 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 11864 15428
imp 15401 15429
all 15430
all 15431
s 15365
= 184 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 2861
all 15438
all 15439
s 15374
* 15441 5
s 15442
= 484 15443
imp 15444 89
all 15445
imp 15446 89
* 1 15443
+ 15448 142
= 17 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15447 15454
imp 15455 89
imp 15456 89
imp 15440 15457
imp 15458 89
imp 15459 89
imp 1008 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15437 2958
all 15469
all 15470
= 2034 15443
imp 15472 89
all 15473
imp 15474 89
+ 15448 2032
= 17 15476
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
imp 15475 15481
imp 15482 89
imp 15483 89
imp 15471 15484
imp 15485 89
imp 15486 89
imp 1008 15487
imp 15488 89
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 11864 15495
imp 15468 15496
all 15497
all 15498
imp 15432 15499
imp 15364 15500
imp 2141 3187
all 15502
all 15503
imp 15504 2175
imp 15505 89
imp 15506 89
imp 1008 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 2141 2910
all 15516
all 15517
imp 15518 2229
imp 15519 89
imp 15520 89
imp 1008 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 9821 15529
imp 15515 15530
all 15531
all 15532
imp 2249 3187
all 15534
all 15535
imp 15536 2269
imp 15537 89
imp 15538 89
imp 1008 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 14500 2296
imp 15548 89
imp 15549 89
imp 1008 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 9821 15558
imp 15547 15559
all 15560
all 15561
imp 15533 15562
imp 1705 15563
all 15564
imp 2141 14571
all 15566
all 15567
imp 15568 2175
imp 15569 89
imp 15570 89
imp 1008 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 2241
all 15580
all 15581
imp 2249 14571
all 15583
all 15584
imp 15585 2269
imp 15586 89
imp 15587 89
imp 1008 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 2308
all 15597
all 15598
imp 15582 15599
imp 1505 15600
all 15601
all 15602
spec 2316 127 3114
spec 15603 17 15604
spec 15565 14107 15605
spec 15501 6 15606
= 751 15349
imp 15608 89
all 15609
imp 15610 89
+ 1038 1
= 15612 183
imp 15613 89
all 15614
imp 15615 89
spec 196 6 3114
= 13151 183
imp 15618 89
all 15619
imp 15620 89
= 15612 288
imp 15622 89
all 15623
imp 15624 89
= 449 1028
imp 15626 89
all 15627
imp 15628 89
= 13163 5
imp 15630 89
all 15631
imp 15632 89
= 449 5
imp 15634 89
all 15635
imp 15636 89
imp 15633 15637
imp 15629 15638
+ 1539 1
= 15640 17
imp 15641 89
all 15642
imp 15643 89
= 15640 5
imp 15645 89
all 15646
imp 15647 89
imp 123 15648
imp 15644 15649
all 15650
spec 140 1036 3114
spec 15651 142 15652
spec 15639 6 15653
mp 15625 15654 3114
= 6 0
imp 15656 89
= 751 183
imp 15658 89
all 15659
imp 15660 89
imp 207 15633
imp 6429 15662
spec 264 142 3114
spec 15663 6 15664
= 751 11546
imp 15666 89
all 15667
imp 15668 89
= 3013 11700
imp 15670 89
all 15671
imp 15672 89
+ 11700 5
= 3013 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 6429
imp 15673 15679
= 3031 18
imp 15681 89
all 15682
imp 15683 89
= 3031 5
imp 15685 89
all 15686
imp 15687 89
imp 15684 15688
imp 11282 15689
all 15690
spec 730 142 3114
spec 15691 161 15692
spec 15680 6 15693
= 161 161
spec 15667 17 3114
refl 161
law 15697
mp 15695 15696 15698
intro 15699
mp 15669 15694 15700
mp 15611 15701 3114
mp 15661 15665 15702
nz 5
law 15704
mp 15657 15703 15705
mp 15621 15655 15706
mp 15616 15617 15707
intro 15708
mp 1668 3114 3114
intro 15710
intro 15711
mp 1670 3114 15712
intro 15713
dne 15714
spec 1667 1 15715
mp 292 15716 3114
mp 335 15717 3114
subst 15361 1 142 15718 3114
mp 15611 15709 15719
intro 15720
dne 15721
intro 15722
intro 15723
gen 15724
mp 15356 15607 15725
= 7 1036
imp 15727 89
all 15728
imp 15729 89
= 184 1038
imp 15731 89
all 15732
imp 15733 89
= 15612 5
imp 15735 89
all 15736
imp 15737 89
imp 15738 201
imp 15734 15739
spec 4258 15171 4259
spec 15740 127 15741
spec 190 1 3114
spec 189 208 15743
spec 117 1 3114
mp 117 15744 15745
mp 15730 15742 15746
mp 14673 15747 3114
mp 846 3114 15748
mp 2411 15726 15749
subst 14106 15170 15172 15348 15750
intro 15751
intro 15752
gen 15753
mp 14744 15169 15754
intro 15755
intro 15756
intro 15757
gen 15758
gen 15759
gen 15760
mp 2419 14669 15761
intro 15762
imp 2811 2861
all 15764
all 15765
imp 15766 8518
imp 15767 89
imp 15768 89
imp 1008 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 1425 3187
all 15780
all 15781
imp 15782 1516
imp 15783 89
imp 15784 89
imp 1008 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
spec 1604 1672 3114
spec 15796 127 15797
+ 288 142
s 15799
+ 15800 1
= 15801 10984
imp 15802 89
all 15803
imp 15804 89
+ 10989 15799
= 17 15806
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 15805 15811
imp 15812 89
imp 15813 89
imp 10981 15814
imp 15815 89
imp 15816 89
imp 1008 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
= 11729 2817
imp 15826 89
all 15827
imp 15828 89
+ 2822 11727
= 17 15830
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 15829 15835
imp 15836 89
imp 15837 89
imp 10950 15838
imp 15839 89
imp 15840 89
imp 1008 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
= 184 3142
imp 15850 89
all 15851
imp 15852 89
imp 15853 2910
all 15854
all 15855
s 2245
* 15857 5
s 15858
= 529 15859
imp 15860 89
all 15861
imp 15862 89
* 1 15859
+ 15864 127
= 17 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15863 15870
imp 15871 89
imp 15872 89
imp 15856 15873
imp 15874 89
imp 15875 89
imp 1008 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
= 11795 42
imp 10709 11010
all 15886
imp 15887 89
= 17 208
imp 15887 15889
imp 15888 915
imp 15891 89
imp 15890 15892
imp 10978 2861
all 15894
all 15895
= 2865 10984
imp 15897 89
all 15898
imp 15899 89
+ 10989 288
= 17 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15900 15906
imp 15907 89
imp 15908 89
imp 15896 15909
imp 15910 89
imp 15911 89
imp 1008 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 2945 3187
all 15921
all 15922
imp 15923 9782
imp 15924 89
imp 15925 89
imp 1008 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15853 3187
all 15935
all 15936
imp 15937 15873
imp 15938 89
imp 15939 89
imp 1008 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 1703 334
imp 2599 15949
all 15950
imp 15951 1875
imp 15951 89
imp 15953 336
imp 15954 89
imp 15952 15955
imp 15956 89
imp 15948 15957
imp 15934 15958
imp 2897 3287
all 15960
all 15961
imp 15962 2930
imp 15963 89
imp 15964 89
imp 1008 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
= 184 3339
imp 15974 89
all 15975
imp 15976 89
imp 15977 3287
all 15978
all 15979
s 2914
* 15981 5
s 15982
= 529 15983
imp 15984 89
all 15985
imp 15986 89
* 1 15983
+ 15988 127
= 17 15989
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
imp 15987 15994
imp 15995 89
imp 15996 89
imp 15980 15997
imp 15998 89
imp 15999 89
imp 1008 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 1503 334
imp 1987 16009
all 16010
imp 16011 1875
imp 16011 89
imp 16013 336
imp 16014 89
imp 16012 16015
imp 16016 89
imp 16008 16017
imp 15973 16018
all 16019
imp 1746 3459
all 16021
all 16022
imp 16023 1821
imp 16024 89
imp 16025 89
imp 1008 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 1843 3459
all 16035
all 16036
imp 16037 1863
imp 16038 89
imp 16039 89
imp 1008 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
all 16046
imp 16047 89
imp 2147 1790
all 16049
imp 16050 1875
imp 16050 89
imp 16052 336
imp 16053 89
imp 16051 16054
imp 16055 89
imp 16048 16056
imp 16034 16057
all 16058
all 16059
spec 1885 1677 3114
spec 16060 142 16061
spec 16020 1 16062
spec 15959 17 16063
mp 15777 16064 3114
mp 15920 16065 3114
mp 15891 3114 3114
intro 16067
intro 16068
mp 15893 16066 16069
intro 16070
dne 16071
= 3013 4557
imp 16073 89
all 16074
imp 16075 89
= 3031 2590
imp 16077 89
all 16078
imp 16079 89
imp 2599 1887
all 16081
imp 16082 11251
imp 16080 16083
= 3398 17
imp 16085 89
all 16086
imp 16087 89
imp 1750 1887
all 16089
imp 1889 16090
imp 16088 16091
all 16092
spec 1895 288 3114
spec 16093 1677 16094
spec 16084 142 16095
= 5141 1677
spec 16074 1028 3114
= 1 4557
= 3031 8164
spec 66 1028 3114
spec 16100 288 16101
refl 1677
law 16103
subst 16099 1677 5141 16102 16104
mp 16097 16098 16105
intro 16106
mp 16076 16096 16107
mp 15887 16108 3114
mp 11012 3114 16109
intro 16110
mp 15888 16072 16111
subst 661 17 1 16112 10241
refl 13
law 16114
subst 15885 1 17 16113 16115
imp 2945 2910
all 16117
all 16118
imp 16119 2977
imp 16120 89
imp 16121 89
imp 1008 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 1503 15949
all 16131
imp 16132 89
imp 16133 15884
imp 16130 16134
imp 1425 3138
all 16136
all 16137
imp 16138 1516
imp 16139 89
imp 16140 89
imp 1008 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 1535 3138
all 16150
all 16151
imp 16152 1555
imp 16153 89
imp 16154 89
imp 1008 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 1754 16163
imp 16149 16164
all 16165
spec 1570 288 3114
spec 16166 142 16167
spec 16135 13 16168
mp 15849 16169 3114
mp 11014 16170 3114
subst 15884 13 18 16116 16171
mp 15825 3114 16172
intro 16173
s 13
s 11795
= 16176 42
mp 15890 3114 3114
intro 16178
intro 16179
mp 15893 16066 16180
intro 16181
dne 16182
imp 13058 11014
imp 16184 89
imp 15887 16185
imp 16185 15887
imp 16187 89
imp 16186 16188
imp 11251 89
imp 16090 16190
imp 16191 89
imp 16082 16192
imp 16192 16082
imp 16194 89
imp 16193 16195
imp 16196 89
* 1982 127
= 59 16198
imp 16199 89
all 16200
imp 16201 89
imp 16202 1887
all 16203
imp 2190 1887
all 16205
imp 16206 1955
imp 16207 89
imp 16204 16208
imp 16208 16204
imp 16210 89
imp 16209 16211
imp 16212 89
all 16213
spec 1964 1028 3114
spec 16214 288 16215
spec 16197 142 16216
mp 16187 3114 3114
intro 16218
intro 16219
mp 16189 16217 16220
intro 16221
dne 16222
mp 13058 3114 3114
mp 11012 16224 3114
intro 16225
mp 16185 16223 16226
mp 15887 16183 16227
subst 661 17 208 16228 10241
= 16176 1
+ 208 5
+ 6 17
= 1 16232
= 16232 1
+ 246 5
spec 14156 5 15234
= 16232 42
refl 16231
law 16238
subst 16237 208 246 12399 16239
subst 16234 16235 14243 16236 16240
subst 16233 16231 14243 16241 16239
+ 13 51
+ 11795 51
= 16244 1
+ 1 11470
spec 13495 5 13497
+ 1 11504
+ 5 11508
= 16249 8
refl 16248
law 16251
subst 16250 11504 11470 11507 16252
+ 11795 1
= 16254 31
spec 22 5 13508
spec 16255 51 16256
subst 16245 16248 16246 16253 16257
subst 16245 16246 14243 16247 16258
= 1 16244
+ 13 0
s 16261
+ 11795 0
s 16263
= 16264 208
add0 13
law 16266
refl 16262
law 16268
subst 16265 16261 13 16267 16269
addS 13 0
law 16271
subst 16245 16262 16175 16270 16272
refl 16243
law 16274
subst 16260 16243 16175 16273 16275
subst 16230 16243 14243 16259 16276
subst 16230 14243 16231 16242 16277
subst 16177 208 17 16229 16278
= 449 15859
imp 16280 89
all 16281
imp 16282 89
+ 15864 443
= 17 16284
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16283 16289
imp 16290 89
imp 16291 89
imp 15856 16292
imp 16293 89
imp 16294 89
imp 1008 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16132 16303
imp 16130 16304
imp 16152 1584
imp 16306 89
imp 16307 89
imp 1008 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 1752 16316
imp 16149 16317
all 16318
spec 1599 288 3114
spec 16319 142 16320
spec 16305 13 16321
mp 15849 16322 3114
mp 11012 16323 3114
subst 15884 16175 18 16279 16324
mp 15825 3114 16325
intro 16326
mp 11014 16174 16327
intro 16328
dne 16329
intro 16330
imp 13031 8518
imp 16332 89
imp 16333 89
imp 1008 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
= 2034 2963
imp 16343 89
all 16344
imp 16345 89
+ 2968 2032
= 17 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16346 16352
imp 16353 89
imp 16354 89
imp 16119 16355
imp 16356 89
imp 16357 89
imp 1008 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16342 16366
imp 15934 16367
imp 2945 3138
all 16369
all 16370
imp 16371 2977
imp 16372 89
imp 16373 89
imp 1008 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 2897 3138
all 16383
all 16384
= 2034 2916
imp 16386 89
all 16387
imp 16388 89
+ 2921 2032
= 17 16390
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 16389 16395
imp 16396 89
imp 16397 89
imp 16385 16398
imp 16399 89
imp 16400 89
imp 1008 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16382 16409
imp 15973 16410
all 16411
spec 16412 1 3114
spec 16368 5 16413
mp 15777 16414 3114
mp 13004 16415 3114
mp 15849 16331 16416
mp 15825 3114 16417
intro 16418
gen 16419
mp 15779 15798 16420
intro 16421
dne 16422
intro 16423
intro 16424
gen 16425
gen 16426
intro 16427
intro 16428
gen 16429
gen 16430
gen 16431
gen 16432
mp 2317 15763 16433
intro 16434
= 529 14398
imp 16436 89
all 16437
imp 16438 89
+ 14403 127
= 17 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
imp 16447 89
imp 14395 16448
imp 16449 89
imp 16450 89
imp 1008 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 11111 89
all 16462
imp 16463 89
spec 1604 899 3114
spec 16464 161 16465
= 184 4307
imp 16467 89
all 16468
imp 16469 89
imp 16470 2199
all 16471
all 16472
s 14396
* 16474 5
s 16475
= 15801 16476
imp 16477 89
all 16478
imp 16479 89
* 1 16476
+ 16481 15799
= 17 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16480 16487
imp 16488 89
imp 16489 89
imp 16473 16490
imp 16491 89
imp 16492 89
imp 1008 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 10950 8518
imp 16502 89
imp 16503 89
imp 1008 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 13361 89
all 16515
imp 16516 89
spec 1604 142 3114
spec 16517 127 16518
s 8791
= 184 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 2958
all 16525
all 16526
+ 1028 288
s 16528
+ 16529 1
s 2063
* 16531 5
s 16532
= 16530 16533
imp 16534 89
all 16535
imp 16536 89
* 1 16533
+ 16538 16528
= 17 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
imp 16546 89
imp 16527 16547
imp 16548 89
imp 16549 89
imp 1008 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
= 184 8791
imp 16559 89
all 16560
imp 16561 89
imp 16562 2958
all 16563
all 16564
* 2063 5
s 16566
= 2034 16567
imp 16568 89
all 16569
imp 16570 89
* 1 16567
+ 16572 2032
= 17 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16571 16578
imp 16579 89
imp 16580 89
imp 16565 16581
imp 16582 89
imp 16583 89
imp 1008 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
s 4285
= 184 16593
imp 16594 89
all 16595
imp 16596 89
imp 16597 2910
all 16598
all 16599
s 4307
* 16601 5
s 16602
= 529 16603
imp 16604 89
all 16605
imp 16606 89
* 1 16603
+ 16608 127
= 17 16609
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 16607 16614
imp 16615 89
imp 16616 89
imp 16600 16617
imp 16618 89
imp 16619 89
imp 1008 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
= 18 11476
= 59 2327
imp 16630 89
all 16631
imp 16632 89
imp 16633 334
imp 10709 16634
all 16635
imp 16636 89
= 127 6
imp 16636 16638
imp 16637 914
imp 16640 89
imp 16639 16641
imp 16524 2861
all 16643
all 16644
= 2815 16533
imp 16646 89
all 16647
imp 16648 89
+ 16538 1028
= 17 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 16649 16655
imp 16656 89
imp 16657 89
imp 16645 16658
imp 16659 89
imp 16660 89
imp 1008 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16562 2861
all 16670
all 16671
= 484 16567
imp 16673 89
all 16674
imp 16675 89
+ 16572 142
= 17 16677
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 16676 16682
imp 16683 89
imp 16684 89
imp 16672 16685
imp 16686 89
imp 16687 89
imp 1008 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 4289 3187
all 16697
all 16698
imp 16699 4323
imp 16700 89
imp 16701 89
imp 1008 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16597 3187
all 16711
all 16712
imp 16713 16617
imp 16714 89
imp 16715 89
imp 1008 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
= 59 1977
imp 16725 89
all 16726
imp 16727 89
imp 16728 334
imp 2599 16729
all 16730
imp 16731 11464
imp 16731 89
imp 16733 560
imp 16734 89
imp 16732 16735
imp 16736 89
imp 16724 16737
imp 16710 16738
= 184 4290
imp 16740 89
all 16741
imp 16742 89
imp 16743 3287
all 16744
all 16745
* 16520 5
s 16747
= 484 16748
imp 16749 89
all 16750
imp 16751 89
* 1 16748
+ 16753 142
= 17 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
imp 16752 16759
imp 16760 89
imp 16761 89
imp 16746 16762
imp 16763 89
imp 16764 89
imp 1008 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
s 4290
= 184 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 3287
all 16779
all 16780
s 16520
* 16782 5
s 16783
= 529 16784
imp 16785 89
all 16786
imp 16787 89
* 1 16784
+ 16789 127
= 17 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16788 16795
imp 16796 89
imp 16797 89
imp 16781 16798
imp 16799 89
imp 16800 89
imp 1008 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
= 59 2318
imp 16810 89
all 16811
imp 16812 89
imp 16813 334
imp 1987 16814
all 16815
imp 16816 1875
imp 16816 89
imp 16818 336
imp 16819 89
imp 16817 16820
imp 16821 89
imp 16809 16822
imp 16773 16823
all 16824
spec 16060 11700 16061
spec 16825 5 16826
spec 16739 127 16827
mp 16696 16828 3114
mp 16669 16829 3114
mp 16640 3114 3114
intro 16831
intro 16832
mp 16642 16830 16833
intro 16834
dne 16835
= 3031 2000
imp 16837 89
all 16838
imp 16839 89
= 1028 51
= 51 1028
= 51 1
imp 16843 89
imp 333 16844
spec 204 51 3114
spec 16845 1028 16846
mp 11555 3114 3114
intro 16848
intro 16849
mp 11560 3114 16850
intro 16851
dne 16852
mp 11555 16847 16853
subst 4643 1028 51 3114 5118
mp 16842 16854 16855
intro 16856
= 3031 1287
imp 16858 89
all 16859
imp 16860 89
imp 1503 16634
= 3031 4557
imp 16863 89
all 16864
imp 16865 89
= 3398 2590
imp 16867 89
all 16868
imp 16869 89
imp 16082 16090
imp 16870 16871
= 3571 17
imp 16873 89
all 16874
imp 16875 89
imp 1889 16206
imp 16876 16877
all 16878
spec 1895 1028 3114
spec 16879 1677 16880
spec 16872 11700 16881
= 1677 1677
spec 16864 288 3114
mp 16883 16884 16104
intro 16885
mp 16866 16882 16886
mp 16636 16887 3114
spec 16862 1028 16888
spec 92 1028 3114
mp 16861 16889 16890
mp 16840 16891 3114
mp 16841 16857 16892
intro 16893
= 11700 11700
spec 16838 142 3114
refl 11700
law 16897
mp 16895 16896 16898
intro 16899
mp 16840 16894 16900
intro 16901
mp 16637 16836 16902
subst 2568 127 5 16903 10122
= 18 25
imp 11012 15889
imp 11014 915
imp 16907 89
imp 16906 16908
imp 10981 15909
imp 16910 89
imp 16911 89
imp 1008 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16119 9782
imp 16921 89
imp 16922 89
imp 1008 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16132 1875
imp 16133 336
imp 16933 89
imp 16932 16934
imp 16935 89
imp 15884 16936
imp 16931 16937
imp 16385 2930
imp 16939 89
imp 16940 89
imp 1008 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 15977 3138
all 16950
all 16951
imp 16952 15997
imp 16953 89
imp 16954 89
imp 1008 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 1750 16009
all 16964
imp 16965 1875
imp 16965 89
imp 16967 336
imp 16968 89
imp 16966 16969
imp 16970 89
imp 16963 16971
imp 16949 16972
all 16973
imp 1843 3335
all 16975
all 16976
imp 16977 1863
imp 16978 89
imp 16979 89
imp 1008 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 2190 1790
all 16989
imp 16990 1875
imp 16990 89
imp 16992 336
imp 16993 89
imp 16991 16994
imp 16995 89
imp 16988 16996
imp 10191 16997
all 16998
all 16999
spec 1885 288 3114
spec 17000 142 17001
spec 16974 1 17002
spec 16938 17 17003
mp 16512 17004 3114
mp 16920 17005 3114
mp 16907 3114 3114
intro 17007
intro 17008
mp 16909 17006 17009
intro 17010
dne 17011
mp 11014 17012 3114
subst 661 17 1 17013 10241
subst 16905 1 17 17014 13981
subst 16629 5 127 16904 17015
imp 1703 16634
all 17017
imp 17018 89
imp 4289 2910
all 17020
all 17021
= 529 4309
imp 17023 89
all 17024
imp 17025 89
+ 4314 127
= 17 17027
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
imp 17026 17032
imp 17033 89
imp 17034 89
imp 17022 17035
imp 17036 89
imp 17037 89
imp 1008 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 1503 16729
all 17047
imp 17048 89
imp 17049 16628
imp 17046 17050
spec 16166 11700 16167
spec 17051 8 17052
mp 16592 17053 3114
imp 1032 15949
all 17055
imp 275 15949
all 17057
imp 11152 17058
spec 1900 142 3114
spec 17059 288 17060
imp 16633 15949
all 17062
= 751 2000
imp 17064 89
all 17065
imp 17066 89
= 3013 2327
imp 17068 89
all 17069
imp 17070 89
imp 16728 1887
all 17072
imp 17073 11152
imp 17071 17074
spec 11285 11700 11286
spec 17075 288 17076
= 12415 11700
spec 17065 1028 3114
= 1 2000
spec 16100 142 16101
subst 17080 11700 12415 17081 16898
mp 17078 17079 17082
intro 17083
mp 17067 17077 17084
imp 275 16009
all 17086
imp 11251 17087
spec 1900 288 3114
spec 17088 11700 17089
mp 17018 17090 3114
mp 17063 17085 17091
mp 17056 17061 17092
mp 11012 3114 17093
intro 17094
mp 17019 17054 17095
subst 16628 8 2431 17016 17096
mp 16558 3114 17097
intro 17098
s 18
= 17100 11476
= 17100 25
mp 16906 3114 3114
intro 17103
intro 17104
mp 16909 17006 17105
intro 17106
dne 17107
mp 11012 17108 3114
subst 661 17 208 17109 10241
= 17100 1
+ 5 208
+ 17 6
= 1 17113
= 17113 1
= 17113 25
refl 17112
law 17117
subst 17116 208 246 12399 17118
subst 17115 13493 14243 14288 17119
subst 17114 17112 14243 17120 17118
= 17100 208
refl 9
law 17123
subst 17122 8 13 14280 17124
subst 17111 16175 16243 16276 17125
subst 17111 16243 14243 16259 17126
subst 17111 14243 17112 17121 17127
subst 17102 208 17 17110 17128
subst 17101 5 127 16904 17129
= 449 16603
imp 17131 89
all 17132
imp 17133 89
+ 16608 443
= 17 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17134 17140
imp 17141 89
imp 17142 89
imp 16600 17143
imp 17144 89
imp 17145 89
imp 1008 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17048 17154
imp 17046 17155
spec 16319 11700 16320
spec 17156 8 17157
mp 16592 17158 3114
imp 275 16729
all 17160
imp 17073 17161
spec 1900 11700 3114
spec 17162 288 17163
imp 17056 89
imp 16132 17165
imp 17166 89
imp 17063 17167
imp 17167 17063
imp 17169 89
imp 17168 17170
imp 11152 89
imp 16090 17172
imp 17173 89
imp 17073 17174
imp 17174 17073
imp 17176 89
imp 17175 17177
imp 17178 89
spec 16214 142 16215
spec 17179 288 17180
mp 17169 3114 3114
intro 17182
intro 17183
mp 17171 17181 17184
intro 17185
dne 17186
= 3398 1287
imp 17188 89
all 17189
imp 17190 89
mp 11603 3114 3114
intro 17192
intro 17193
mp 11605 3114 17194
intro 17195
dne 17196
spec 11602 1 17197
mp 1503 17198 3114
mp 335 17199 3114
subst 1503 1 1287 17200 3114
mp 17191 3114 17201
intro 17202
dne 17203
intro 17204
intro 17205
gen 17206
mp 16132 3114 17207
spec 17088 142 17089
mp 11012 17209 3114
mp 17056 17208 17210
intro 17211
mp 17167 17187 17212
mp 17063 17164 17213
mp 17018 17159 17214
subst 16628 9 2431 17130 17215
mp 16558 3114 17216
intro 17217
mp 11014 17099 17218
intro 17219
dne 17220
intro 17221
= 2484 4309
imp 17223 89
all 17224
imp 17225 89
+ 4314 2482
= 17 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
imp 17226 17232
imp 17233 89
imp 17234 89
imp 17022 17235
imp 17236 89
imp 17237 89
imp 1008 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 16130 17246
imp 16710 17247
imp 16385 9432
imp 17249 89
imp 17250 89
imp 1008 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 16743 3138
all 17260
all 17261
= 2034 16748
imp 17263 89
all 17264
imp 17265 89
+ 16753 2032
= 17 17267
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 17266 17272
imp 17273 89
imp 17274 89
imp 17262 17275
imp 17276 89
imp 17277 89
imp 1008 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 17259 17286
imp 16773 17287
all 17288
spec 17289 5 3114
spec 17248 1 17290
mp 16696 17291 3114
mp 16512 17292 3114
mp 16592 17222 17293
mp 16558 3114 17294
intro 17295
gen 17296
mp 16514 16519 17297
intro 17298
dne 17299
mp 16501 3114 17300
intro 17301
gen 17302
mp 16461 16466 17303
intro 17304
dne 17305
intro 17306
intro 17307
gen 17308
gen 17309
intro 17310
intro 17311
intro 17312
gen 17313
gen 17314
gen 17315
mp 2135 16435 17316
intro 17317
= 379 847
imp 17319 89
all 17320
imp 17321 89
= 784 899
imp 17323 89
all 17324
imp 17325 89
imp 1676 1887
all 17327
imp 292 1887
all 17329
imp 17328 17330
imp 17326 17331
imp 1889 11144
imp 15042 17333
all 17334
spec 1895 17 3114
spec 17335 69 17336
spec 17332 1 17337
= 69 69
spec 17320 5 3114
mp 17339 17340 8160
intro 17341
mp 17322 17338 17342
mp 1954 17343 3114
mp 1891 3114 17344
= 70 847
imp 17346 89
all 17347
imp 17348 89
= 379 899
imp 17350 89
all 17351
imp 17352 89
imp 17328 1891
imp 17353 17354
imp 13705 89
imp 1889 17330
imp 17356 17357
all 17358
spec 1895 5 3114
spec 17359 69 17360
spec 17355 1 17361
= 5120 69
spec 17347 17 3114
subst 7886 69 5120 9136 8160
mp 17363 17364 17365
intro 17366
mp 17349 17362 17367
mp 1954 17368 3114
mp 1889 17345 17369
intro 17370
intro 17371
mp 1958 3114 17372
imp 1952 300
imp 300 1952
imp 17375 89
imp 17374 17376
imp 275 11010
all 17378
imp 1676 296
imp 296 1676
imp 17381 89
imp 17380 17382
imp 17383 89
imp 17379 17384
= 59 5631
imp 17386 89
all 17387
imp 17388 89
imp 17389 275
imp 275 17389
imp 17391 89
imp 17390 17392
imp 17393 89
imp 17058 17394
all 17395
spec 1947 127 3114
spec 17396 17 17397
spec 17385 1 17398
imp 300 10637
all 17400
imp 1891 1889
imp 287 17402
spec 1895 1 3114
spec 1894 5 17404
spec 17403 127 17405
mp 275 17406 3114
imp 11144 17379
spec 1900 127 3114
spec 17408 5 17409
mp 2137 17410 3114
mp 17401 17407 17411
mp 10639 17399 17412
mp 17374 3114 3114
intro 17414
intro 17415
mp 17377 17413 17416
intro 17417
dne 17418
mp 1952 17419 3114
mp 300 13679 17420
mp 275 17421 3114
intro 17422
intro 17423
gen 17424
intro 17425
mp 1889 3114 3114
intro 17427
intro 17428
mp 1956 3114 17429
intro 17430
dne 17431
mp 1889 17426 17432
intro 17433
mp 1891 3114 3114
intro 17435
intro 17436
mp 1956 3114 17437
intro 17438
dne 17439
mp 1891 17434 17440
intro 17441
mp 1957 17442 3114
intro 17443
mp 1959 17373 17444
intro 17445
gen 17446
gen 17447
gen 17448
mp 1965 17318 17449
intro 17450
imp 1652 275
imp 275 1652
imp 17453 89
imp 17452 17454
= 59 2528
imp 17456 89
all 17457
imp 17458 89
imp 17459 300
imp 300 17459
imp 17461 89
imp 17460 17462
imp 17463 89
imp 10639 17464
imp 10643 296
imp 296 10643
imp 17467 89
imp 17466 17468
imp 17469 89
imp 1898 17470
all 17471
spec 1936 5 3114
spec 17472 17 17473
spec 17465 1 17474
mp 1939 17475 3114
mp 17452 3114 3114
intro 17477
intro 17478
mp 17455 17476 17479
intro 17480
dne 17481
subst 261 69 5120 9136 3114
mp 1652 17482 17483
intro 17484
mp 1940 3114 17485
= 70 163
imp 17487 89
all 17488
imp 17489 89
imp 287 17490
spec 1103 1 3114
spec 1102 5 17492
spec 17491 17 17493
mp 275 17494 3114
subst 261 5120 69 17365 17495
intro 17496
mp 1941 17486 17497
intro 17498
intro 17499
gen 17500
gen 17501
gen 17502
mp 1948 17451 17503
intro 17504
* 17 51
spec 53 17 3114
= 59 163
imp 17508 89
all 17509
imp 17510 89
imp 300 1912
imp 275 17512
all 17513
imp 17514 89
imp 1908 17515
imp 17516 89
imp 17517 89
imp 97 17518
imp 17519 89
= 55 127
imp 17521 89
all 17522
imp 17523 89
imp 296 1912
imp 300 17525
all 17526
imp 17527 89
imp 17524 17528
imp 17529 89
imp 17530 89
imp 1908 17531
imp 17532 89
* 142 51
= 59 17534
imp 17535 89
all 17536
imp 17537 89
imp 1952 17538
imp 10643 17539
imp 17533 17540
= 55 142
imp 17542 89
all 17543
imp 17544 89
imp 292 1912
imp 296 17546
all 17547
imp 17548 89
imp 17545 17549
imp 17550 89
imp 17551 89
imp 17524 17552
imp 17553 89
= 59 17506
imp 17555 89
all 17556
imp 17557 89
imp 1647 17558
imp 1652 17559
imp 17554 17560
all 17561
imp 1032 296
imp 292 17563
all 17564
imp 17565 89
imp 1624 17566
imp 17567 89
imp 17568 89
imp 1628 17569
imp 17570 89
imp 1642 1652
imp 1647 17572
imp 17571 17573
all 17574
all 17575
spec 1659 1 3114
spec 1658 5 17577
spec 17576 51 17578
spec 17562 17 17579
spec 17541 1 17580
spec 1923 1 3114
spec 1922 5 17582
mp 1898 17583 3114
mp 17520 17581 17584
= 9485 70
spec 17509 17 3114
= 1 163
refl 70
law 17589
subst 17588 70 9485 14857 17590
mp 17586 17587 17591
intro 17592
mp 17511 17585 17593
mp 1928 17594 3114
subst 261 17506 17 17507 17595
intro 17596
mp 1929 3114 17597
= 70 782
imp 17599 89
all 17600
imp 17601 89
imp 283 17602
spec 1102 17 17492
spec 17603 5 17604
mp 300 17605 3114
intro 17606
mp 1930 17598 17607
intro 17608
intro 17609
gen 17610
gen 17611
gen 17612
mp 1937 17505 17613
intro 17614
spec 97 5 3114
mp 1908 3114 17616
mp 97 3114 10627
spec 1903 1 3114
spec 1902 51 17619
mp 275 13680 3114
mp 334 17620 17621
intro 17622
intro 17623
gen 17624
mp 1915 17618 17625
intro 17626
mp 1918 17617 17627
intro 17628
intro 17629
gen 17630
gen 17631
mp 1924 17615 17632
intro 17633
spec 92 5 3114
subst 387 5 1 3114 17635
intro 17636
gen 17637
gen 17638
mp 1904 17634 17639
intro 17640
intro 17621
intro 17642
gen 17643
intro 17644
gen 17645
gen 17646
mp 1901 17641 17647
intro 17648
= 70 288
imp 17650 89
all 17651
imp 17652 89
imp 12043 261
imp 17653 17654
spec 391 1 3114
spec 390 127 17656
spec 17655 17 17657
mp 296 17658 3114
mp 809 17659 3114
mp 300 13679 17660
mp 275 17661 3114
intro 17662
intro 17663
gen 17664
intro 17665
intro 17666
gen 17667
gen 17668
gen 17669
mp 1896 17649 17670
intro 17671
= 15640 1849
imp 17673 89
all 17674
imp 17675 89
+ 1854 483
= 17 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17676 17682
imp 17683 89
imp 17684 89
imp 1846 17685
imp 17686 89
imp 17687 89
imp 1008 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 2283 2269
imp 17697 89
imp 17698 89
imp 1008 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 2380 119
imp 17707 17708
= 484 10984
imp 17710 89
all 17711
imp 17712 89
+ 10989 142
= 17 17714
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
imp 17713 17719
imp 17720 89
imp 17721 89
imp 10981 17722
imp 17723 89
imp 17724 89
imp 1008 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 11009 119
imp 17733 17734
all 17735
spec 9825 183 9826
spec 17736 1 17737
spec 17709 6 17738
mp 1874 17739 3114
imp 2283 11195
imp 17741 89
imp 17742 89
imp 1008 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 10939 17751
imp 11313 17752
imp 1535 2958
all 17754
all 17755
imp 17756 1584
imp 17757 89
imp 17758 89
imp 1008 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 1705 17767
imp 8373 17768
all 17769
spec 1599 127 3114
spec 17770 17 17771
spec 17753 5 17772
mp 1832 17773 3114
mp 1792 17774 3114
mp 17696 17740 17775
intro 17776
mp 1876 3114 17777
spec 17709 5 17738
mp 1874 17779 3114
imp 10941 2380
imp 11313 17781
imp 17756 1555
imp 17783 89
imp 17784 89
imp 1008 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 1707 17793
imp 8373 17794
all 17795
spec 1570 127 3114
spec 17796 17 17797
spec 17782 5 17798
mp 1832 17799 3114
mp 1794 17800 3114
mp 10926 17780 17801
intro 17802
mp 1877 17778 17803
intro 17804
intro 17805
intro 17806
gen 17807
gen 17808
gen 17809
gen 17810
mp 1886 17672 17811
intro 17812
imp 1874 119
imp 10926 17814
all 17815
all 17816
imp 1836 17817
all 17818
imp 10763 10279
imp 17820 89
imp 17821 89
imp 1008 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 10785 119
imp 17830 17831
all 17832
all 17833
ind 1836
imp 10812 206
spec 1741 17 3114
spec 17836 1 17837
mp 10785 17838 3114
subst 336 1 0 17839 9996
spec 17836 5 17837
mp 17830 17841 3114
subst 915 0 1 17840 17842
intro 17843
intro 17844
gen 17845
gen 17846
mp 17834 17835 17847
imp 10939 15889
imp 10941 915
imp 17850 89
imp 17849 17851
imp 17852 89
imp 17853 89
imp 11313 17854
imp 17855 89
imp 17856 89
all 17857
imp 11012 209
imp 11014 119
imp 17860 89
imp 17859 17861
imp 17862 89
imp 17863 89
imp 16512 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 2380 17869
imp 11037 209
imp 11039 119
imp 17872 89
imp 17871 17873
imp 17874 89
imp 17875 89
imp 9821 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17793 17881
all 17882
spec 1807 127 3114
spec 17883 17 17884
spec 17870 5 17885
mp 10926 17886 3114
imp 16909 89
imp 17888 89
imp 16512 17889
imp 17890 89
imp 17891 89
all 17892
imp 16132 209
imp 16133 119
imp 17895 89
imp 17894 17896
imp 17897 89
imp 17898 89
imp 16130 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 11009 17904
imp 13083 209
imp 13085 119
imp 17907 89
imp 17906 17908
imp 17909 89
imp 17910 89
imp 9471 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 13375 17916
all 17917
spec 1807 142 3114
spec 17918 127 17919
spec 17905 5 17920
mp 17707 17921 3114
= 127 17
= 142 1
mp 16909 3114 17009
intro 17925
dne 17926
mp 11014 17927 3114
subst 661 17 1 17928 10241
imp 16119 10136
imp 17930 89
imp 17931 89
imp 1008 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 16130 915
imp 17940 17941
imp 17259 119
imp 16949 17943
all 17944
spec 17945 5 3114
spec 17942 1 17946
mp 10974 17947 3114
mp 16512 17948 3114
subst 915 1 17 17929 17949
imp 11012 16638
imp 11014 914
imp 17952 89
imp 17951 17953
mp 17952 3114 3114
intro 17955
intro 17956
mp 17954 3114 17957
intro 17958
dne 17959
mp 11014 17960 3114
subst 17924 5 17 17950 17961
mp 17923 3114 17962
intro 17963
mp 16909 3114 17105
intro 17965
dne 17966
mp 11012 17967 3114
subst 661 17 208 17968 10241
= 183 208
subst 17970 5 1 17949 11466
subst 11503 208 17 17969 17971
mp 17951 3114 3114
intro 17973
intro 17974
mp 17954 3114 17975
intro 17976
dne 17977
mp 11012 17978 3114
subst 17924 6 17 17972 17979
mp 17923 3114 17980
intro 17981
mp 11014 17964 17982
intro 17983
dne 17984
intro 17985
mp 17888 3114 3114
intro 17987
intro 17988
mp 17890 3114 17989
intro 17990
dne 17991
mp 17888 17986 17992
intro 17993
mp 16512 3114 3114
intro 17995
intro 17996
mp 17890 3114 17997
intro 17998
dne 17999
mp 16512 17994 18000
intro 18001
mp 17891 18002 3114
mp 17923 3114 18003
intro 18004
gen 18005
mp 17893 17922 18006
intro 18007
dne 18008
intro 18009
mp 17853 3114 3114
intro 18011
intro 18012
mp 17855 3114 18013
intro 18014
dne 18015
mp 17853 18010 18016
intro 18017
mp 11313 3114 3114
intro 18019
intro 18020
mp 17855 3114 18021
intro 18022
dne 18023
mp 11313 18018 18024
intro 18025
mp 17856 18026 3114
mp 37 3114 18027
intro 18028
gen 18029
mp 17858 17887 18030
intro 18031
dne 18032
intro 18033
intro 18034
gen 18035
gen 18036
intro 18037
gen 18038
mp 17819 17848 18039
gen 18040
mp 1838 17813 18041
intro 18042
imp 17858 89
imp 11012 13990
imp 11014 10172
imp 18046 89
imp 18045 18047
imp 18048 89
imp 18049 89
imp 16512 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
* 875 17
s 18056
= 7 18057
imp 18058 89
all 18059
imp 18060 89
* 1 18057
+ 18062 5
= 127 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 18061 18068
imp 18069 89
imp 18070 89
all 18071
= 288 1020
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 1018 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
all 18082
spec 1141 5 3114
spec 18083 1 18084
spec 1139 127 18085
= 142 208
imp 16132 18087
imp 16133 17924
imp 18089 89
imp 18088 18090
imp 18091 89
imp 18092 89
imp 16130 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
spec 18096 1 3114
= 142 1001
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 999 18104
imp 18105 89
= 1028 1020
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 1018 18111
imp 18112 89
= 1028 1046
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 1044 18118
imp 18119 89
imp 2192 18120
= 1028 1060
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 1059 18126
imp 18127 89
imp 2194 18128
imp 18129 89
imp 18121 18130
imp 18131 89
imp 18113 18132
imp 2141 18133
all 18134
all 18135
= 184 2161
imp 18137 89
all 18138
imp 18139 89
+ 2166 17
= 142 18141
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 18140 18146
imp 18147 89
imp 18148 89
imp 18136 18149
imp 18150 89
imp 18151 89
imp 18106 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
spec 16510 17 3114
s 11480
= 246 18159
imp 18160 89
all 18161
imp 18162 89
* 1 18159
+ 18164 0
= 127 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18163 18170
imp 18171 89
* 1038 142
s 18173
= 1037 18174
imp 18175 89
all 18176
imp 18177 89
* 1 18174
+ 18179 6
= 288 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18178 18185
imp 18186 89
imp 1752 18187
= 7 18174
imp 18189 89
all 18190
imp 18191 89
+ 18179 5
= 288 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 18192 18198
imp 18199 89
imp 1754 18200
imp 18201 89
imp 18188 18202
imp 18203 89
imp 1489 18204
imp 1746 18205
all 18206
all 18207
imp 18208 18071
imp 18209 89
imp 18210 89
imp 18172 18211
imp 18212 89
spec 18155 5 3114
mp 18172 3114 3114
= 529 2245
imp 18216 89
all 18217
imp 18218 89
= 7 1169
imp 18220 89
all 18221
imp 18222 89
* 1 1169
+ 18224 5
= 1028 18225
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 18223 18230
imp 18231 89
* 448 288
s 18233
= 1037 18234
imp 18235 89
all 18236
imp 18237 89
* 1 18234
+ 18239 6
= 1028 18240
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
imp 18238 18245
imp 18246 89
imp 16990 18247
= 7 18234
imp 18249 89
all 18250
imp 18251 89
+ 18239 5
= 1028 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
imp 16992 18260
imp 18261 89
imp 18248 18262
imp 18263 89
imp 18232 18264
imp 18219 18265
* 1038 1028
s 18267
= 1037 18268
imp 18269 89
all 18270
imp 18271 89
* 1 18268
+ 18273 6
= 1287 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 18272 18279
imp 18280 89
imp 2951 18281
= 7 18268
imp 18283 89
all 18284
imp 18285 89
+ 18273 5
= 1287 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18286 18292
imp 18293 89
imp 2953 18294
imp 18295 89
imp 18282 18296
imp 18297 89
imp 1296 18298
imp 10978 18299
all 18300
spec 18301 5 3114
spec 18266 1 18302
+ 1287 1
= 18304 1839
imp 18305 89
all 18306
imp 18307 89
= 529 1432
imp 18309 89
all 18310
imp 18311 89
+ 1432 1
= 18313 5
imp 18314 89
all 18315
imp 18316 89
imp 18317 4255
imp 18312 18318
= 484 17
imp 18320 89
all 18321
imp 18322 89
= 484 5
imp 18324 89
all 18325
imp 18326 89
imp 123 18327
imp 18323 18328
all 18329
spec 140 6 3114
spec 18330 1028 18331
spec 18319 1531 18332
mp 1746 18333 3114
spec 117 1028 3114
mp 18308 18334 18335
mp 1843 18303 18336
mp 1489 18337 3114
intro 18338
intro 18339
gen 18340
gen 18341
mp 18208 3114 18342
mp 18070 18343 3114
intro 18344
mp 18210 18215 18345
intro 18346
mp 18213 18214 18347
intro 18348
mp 18157 18158 18349
intro 18350
mp 16512 3114 18351
* 1847 17
s 18353
= 1037 18354
imp 18355 89
all 18356
imp 18357 89
* 1 18354
+ 18359 6
= 127 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18358 18365
imp 18366 89
= 484 18354
imp 18368 89
all 18369
imp 18370 89
+ 18359 142
= 127 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18371 18377
imp 18378 89
* 2253 127
s 18380
= 2865 18381
imp 18382 89
all 18383
imp 18384 89
* 1 18381
+ 18386 288
= 142 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 18385 18392
imp 18393 89
= 7 18381
imp 18395 89
all 18396
imp 18397 89
+ 18386 5
= 142 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 18398 18404
imp 18405 89
imp 18406 17924
imp 18394 18407
* 10982 142
s 18409
= 184 18410
imp 18411 89
all 18412
imp 18413 89
* 1 18410
+ 18415 17
= 288 18416
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 18414 18421
imp 18422 89
= 7 18410
imp 18424 89
all 18425
imp 18426 89
+ 18415 5
= 288 18428
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 18427 18433
imp 18434 89
imp 18435 119
imp 18423 18436
all 18437
= 184 1169
imp 18439 89
all 18440
imp 18441 89
+ 18224 17
= 1028 18443
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
imp 18442 18448
imp 18449 89
imp 18232 119
imp 18450 18451
all 18452
all 18453
= 1287 1239
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 1237 18459
imp 18460 89
= 1287 1360
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 1359 18466
imp 18467 89
imp 18468 119
imp 18461 18469
all 18470
all 18471
all 18472
spec 1373 17 3114
spec 18473 5 18474
spec 18454 483 18475
spec 18438 127 18476
spec 18408 208 18477
mp 18379 18478 3114
imp 11012 18367
= 7 18354
imp 18481 89
all 18482
imp 18483 89
+ 18359 5
= 127 18485
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
imp 18484 18490
imp 18491 89
imp 11014 18492
imp 18493 89
imp 18480 18494
= 2865 875
imp 18496 89
all 18497
imp 18498 89
= 2815 1531
imp 18500 89
all 18501
imp 18502 89
* 1531 127
s 18504
= 7 18505
imp 18506 89
all 18507
imp 18508 89
* 1 18505
+ 18510 5
= 142 18511
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 18509 18516
imp 18517 89
= 1037 18381
imp 18519 89
all 18520
imp 18521 89
+ 18386 6
= 142 18523
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
imp 18522 18528
imp 18529 89
imp 16132 18530
imp 16133 18406
imp 18532 89
imp 18531 18533
imp 18534 89
imp 18518 18535
imp 18503 18536
imp 1843 18205
all 18538
spec 18539 142 3114
spec 18537 1 18540
spec 107 483 3114
mp 18499 18541 18542
mp 18070 18543 3114
mp 18480 3114 3114
intro 18545
intro 18546
mp 18495 18544 18547
intro 18548
dne 18549
mp 11012 18550 3114
mp 18367 18479 18551
intro 18552
mp 18045 3114 18553
spec 18408 1 18477
mp 18379 18555 3114
mp 18493 3114 3114
intro 18557
intro 18558
mp 18495 18544 18559
intro 18560
dne 18561
mp 11014 18562 3114
mp 18492 18556 18563
intro 18564
mp 18046 18554 18565
intro 18566
mp 18049 18352 18567
intro 18568
mp 18052 18099 18569
intro 18570
mp 18098 3114 18571
intro 18572
gen 18573
mp 18072 18086 18574
intro 18575
dne 18576
intro 18577
mp 1554 3114 3114
intro 18579
intro 18580
mp 1556 3114 18581
intro 18582
dne 18583
mp 1554 18578 18584
intro 18585
mp 1538 3114 3114
intro 18587
intro 18588
mp 1556 3114 18589
intro 18590
dne 18591
mp 1538 18586 18592
intro 18593
mp 1557 3114 3114
intro 18595
intro 18596
mp 1559 3114 18597
intro 18598
dne 18599
mp 1557 18594 18600
intro 18601
mp 1008 3114 3114
intro 18603
intro 18604
mp 1559 3114 18605
intro 18606
dne 18607
mp 1008 18602 18608
intro 18609
mp 1560 18610 3114
mp 18055 3114 18611
intro 18612
gen 18613
mp 1562 3114 18614
intro 18615
dne 18616
mp 18044 3114 18617
intro 18618
gen 18619
mp 1565 3114 18620
intro 18621
dne 18622
intro 18623
gen 18624
gen 18625
gen 18626
mp 1808 18043 18627
intro 18628
= 484 18159
imp 18630 89
all 18631
imp 18632 89
+ 18164 142
= 127 18634
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
imp 18633 18639
imp 18640 89
= 7 18159
imp 18642 89
all 18643
imp 18644 89
+ 18164 5
= 127 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18645 18651
imp 18652 89
imp 18653 10172
imp 18641 18654
s 11482
= 184 18656
imp 18657 89
all 18658
imp 18659 89
* 1 18656
+ 18661 17
= 142 18662
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
imp 18660 18667
imp 18668 89
= 7 18656
imp 18670 89
all 18671
imp 18672 89
+ 18661 5
= 142 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18673 18679
imp 18680 89
imp 18681 119
imp 18669 18682
all 18683
= 1028 1239
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 1237 18689
imp 18690 89
= 1028 1360
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 1359 18696
imp 18697 89
imp 18698 119
imp 18691 18699
all 18700
all 18701
all 18702
spec 1373 5 3114
spec 18703 1 18704
spec 1371 0 18705
spec 18684 17 18706
spec 18655 0 18707
mp 1727 18708 3114
mp 1008 18709 3114
intro 18710
mp 1727 3114 3114
intro 18712
intro 18713
mp 1729 3114 18714
intro 18715
dne 18716
mp 1727 18711 18717
intro 18718
mp 1715 3114 3114
intro 18720
intro 18721
mp 1729 3114 18722
intro 18723
dne 18724
mp 1715 18719 18725
intro 18726
mp 1730 3114 3114
intro 18728
intro 18729
mp 1732 3114 18730
intro 18731
dne 18732
mp 1730 18727 18733
intro 18734
mp 1732 3114 18605
intro 18736
dne 18737
mp 1008 18735 18738
intro 18739
mp 1733 18740 3114
mp 660 3114 18741
intro 18742
gen 18743
mp 1735 3114 18744
intro 18745
dne 18746
mp 357 3114 18747
intro 18748
gen 18749
mp 1738 3114 18750
intro 18751
dne 18752
intro 18753
gen 18754
gen 18755
mp 1742 18629 18756
intro 18757
= 70 1672
imp 18759 89
all 18760
imp 18761 89
mp 1686 3114 3114
intro 18763
intro 18764
mp 1688 3114 18765
intro 18766
dne 18767
mp 1683 3114 3114
intro 18769
intro 18770
mp 1685 18768 18771
intro 18772
dne 18773
spec 1682 5 18774
= 379 749
imp 18776 89
all 18777
imp 18778 89
imp 1624 18779
= 784 69
imp 18781 89
all 18782
imp 18783 89
imp 17356 18784
all 18785
spec 1103 5 3114
spec 18786 127 18787
spec 18780 142 18788
mp 283 3114 3114
intro 18790
intro 18791
mp 308 3114 18792
intro 18793
dne 18794
mp 283 18789 18795
subst 387 2528 899 11164 18796
mp 18762 18775 18797
mp 306 3114 3114
intro 18799
intro 18800
mp 308 3114 18801
intro 18802
dne 18803
mp 287 3114 3114
intro 18805
intro 18806
mp 305 18804 18807
intro 18808
dne 18809
mp 287 18798 18810
= 5 8016
* 1028 127
= 379 18813
mp 11541 3114 3114
intro 18815
intro 18816
mp 11543 3114 18817
intro 18818
dne 18819
spec 11540 1 18820
= 5215 6083
imp 18822 89
all 18823
imp 18824 89
imp 952 89
* 161 1
= 18827 782
imp 18828 89
all 18829
imp 18830 89
imp 18831 261
imp 18826 18832
= 142 0
imp 18834 89
* 8016 1
= 18836 749
imp 18837 89
all 18838
imp 18839 89
imp 18840 261
imp 18835 18841
all 18842
spec 1615 17 3114
spec 18843 1 18844
spec 18833 288 18845
mp 1606 18846 3114
= 18827 5
imp 18848 89
all 18849
imp 18850 89
spec 5257 17 5258
* 1287 142
= 59 18853
imp 18854 89
all 18855
imp 18856 89
subst 17588 70 5 3114 17590
= 70 11700
imp 18859 89
all 18860
imp 18861 89
= 70 1677
imp 18863 89
all 18864
imp 18865 89
= 784 1028
imp 18867 89
all 18868
imp 18869 89
= 784 288
imp 18871 89
all 18872
imp 18873 89
imp 1032 292
imp 1703 18875
all 18876
imp 18877 89
imp 18874 18878
imp 18879 89
imp 18880 89
imp 18870 18881
imp 18882 89
= 59 2000
imp 18884 89
all 18885
imp 18886 89
imp 18887 18857
imp 11092 18888
imp 18883 18889
* 17 1287
= 59 18891
imp 18892 89
all 18893
imp 18894 89
= 59 4639
imp 18896 89
all 18897
imp 18898 89
imp 18899 1642
imp 18895 18900
imp 2807 18901
all 18902
= 379 1432
imp 18904 89
all 18905
imp 18906 89
= 379 1287
imp 18908 89
all 18909
imp 18910 89
imp 1503 296
imp 1750 18912
all 18913
imp 18914 89
imp 18911 18915
imp 18916 89
imp 18917 89
imp 18907 18918
imp 18919 89
* 17 1432
= 59 18921
imp 18922 89
all 18923
imp 18924 89
imp 18895 1652
imp 18925 18926
imp 18920 18927
all 18928
all 18929
= 379 1465
imp 18931 89
all 18932
imp 18933 89
imp 2190 1629
all 18935
imp 18936 89
imp 1628 18937
imp 18938 89
imp 18939 89
imp 18934 18940
imp 18941 89
* 17 1465
= 59 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 1653
imp 18942 18948
all 18949
all 18950
all 18951
spec 1659 142 3114
spec 18952 127 18953
spec 18930 17 18954
spec 18903 288 18955
spec 18890 5 18956
mp 1637 18957 3114
imp 292 300
imp 11092 18959
all 18960
imp 18961 89
imp 283 18962
imp 18963 89
imp 18964 89
imp 18866 18965
mp 18866 3114 3114
intro 18967
intro 18968
mp 18966 3114 18969
intro 18970
dne 18971
mp 18866 18958 18972
= 1 11700
spec 5257 127 5258
refl 11546
law 18976
subst 18974 11546 2531 18975 18977
spec 18780 288 18788
mp 18964 3114 3114
intro 18980
intro 18981
mp 18966 3114 18982
intro 18983
dne 18984
mp 18963 18985 18792
intro 18986
dne 18987
mp 283 18979 18988
subst 387 2531 11546 18978 18989
mp 18862 18973 18990
subst 18857 5 70 18858 18991
subst 18851 8016 1638 18852 18992
mp 18825 18847 18993
mp 1032 18821 18994
= 379 127
subst 18996 51 1 9997 17507
subst 915 70 17 18997 18858
mp 953 3114 18998
intro 18999
mp 335 18995 19000
subst 336 1 288 19001 9996
= 1 18813
refl 8016
law 19004
subst 19003 8016 1638 18852 19005
subst 18814 288 1 19002 19006
subst 915 70 8016 19007 18858
mp 18812 3114 19008
intro 19009
gen 19010
mp 260 18811 19011
intro 19012
dne 19013
intro 19014
subst 560 5 0 3114 10028
spec 270 1 3114
subst 275 5 0 3114 18811
mp 269 19017 19018
subst 119 0 5 19016 19019
mp 336 3114 19020
intro 19021
mp 358 19015 19022
intro 19023
intro 19024
intro 19025
intro 19026
gen 19027
gen 19028
gen 19029
gen 19030
gen 19031
mp 1699 18758 19032
intro 19033
= 59 6083
imp 19035 89
all 19036
imp 19037 89
= 59 2531
imp 19039 89
all 19040
imp 19041 89
* 142 1287
= 59 19043
imp 19044 89
all 19045
imp 19046 89
= 59 12415
imp 19048 89
all 19049
imp 19050 89
imp 19051 275
imp 19047 19052
all 19053
imp 19054 89
imp 19042 19055
imp 19056 89
imp 19057 89
imp 19038 19058
imp 19059 89
imp 19060 89
all 19061
= 59 12130
imp 19063 89
all 19064
imp 19065 89
imp 19066 702
all 19067
imp 19068 89
imp 275 19069
imp 19070 89
imp 19071 89
imp 19047 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
spec 992 6467 3114
spec 19077 9636 19078
= 70 2528
imp 19080 89
all 19081
imp 19082 89
= 379 2531
imp 19084 89
all 19085
imp 19086 89
= 379 6083
imp 19088 89
all 19089
imp 19090 89
mp 19057 3114 3114
intro 19092
intro 19093
mp 19059 3114 19094
intro 19095
dne 19096
mp 19054 3114 3114
intro 19098
intro 19099
mp 19056 19097 19100
intro 19101
dne 19102
spec 19053 17 19103
= 1638 1638
spec 19089 288 3114
refl 1638
law 19107
mp 19105 19106 19108
intro 19109
mp 19091 19104 19110
= 1643 1643
spec 19085 142 3114
refl 1643
law 19114
mp 19112 19113 19115
intro 19116
mp 19087 19111 19117
= 379 5138
imp 19119 89
all 19120
imp 19121 89
= 70 5138
imp 19123 89
all 19124
imp 19125 89
= 784 5
imp 19127 89
all 19128
imp 19129 89
imp 387 19130
imp 809 19131
imp 261 12043
imp 15042 19133
all 19134
spec 391 17 3114
spec 19135 5 19136
spec 19132 2528 19137
= 379 12415
imp 19139 89
all 19140
imp 19141 89
= 379 19043
imp 19143 89
all 19144
imp 19145 89
= 59 2520
imp 19147 89
all 19148
imp 19149 89
imp 19150 300
imp 19066 19151
= 70 12415
imp 19153 89
all 19154
imp 19155 89
all 19152
imp 19157 89
imp 19156 19158
= 70 19043
imp 19160 89
all 19161
imp 19162 89
imp 19159 89
imp 19164 89
imp 19163 19165
mp 19164 3114 3114
intro 19167
intro 19168
mp 19166 3114 19169
intro 19170
dne 19171
mp 19157 3114 3114
intro 19173
intro 19174
mp 19159 19172 19175
intro 19176
dne 19177
spec 19152 17 19178
mp 19146 19179 3114
mp 19142 19180 3114
mp 383 19138 19181
= 59 5141
imp 19183 89
all 19184
imp 19185 89
imp 261 18840
* 5631 1
= 19188 5175
imp 19189 89
all 19190
imp 19191 89
imp 261 19192
all 19193
spec 1619 127 3114
spec 19194 1 19195
spec 19187 142 19196
mp 2804 3114 3114
intro 19198
intro 19199
mp 2806 3114 19200
intro 19201
dne 19202
mp 2801 3114 3114
intro 19204
intro 19205
mp 2803 19203 19206
intro 19207
dne 19208
spec 2800 1 19209
= 7194 19043
imp 19211 89
all 19212
imp 19213 89
= 288 0
imp 19215 89
imp 19192 261
imp 19216 19217
all 19218
spec 1615 127 3114
spec 19219 1 19220
spec 18842 1028 19221
mp 18826 19222 3114
refl 379
law 19224
subst 1690 379 5 3114 19225
mp 19163 3114 3114
intro 19227
intro 19228
mp 19166 3114 19229
intro 19230
dne 19231
subst 19066 5 379 19226 19232
mp 19214 19223 19233
mp 1703 19210 19234
= 7194 12415
imp 19236 89
all 19237
imp 19238 89
spec 18842 288 19221
mp 18826 19240 3114
mp 19156 3114 3114
intro 19242
intro 19243
mp 19159 19172 19244
intro 19245
dne 19246
subst 19150 5 379 19226 19247
mp 19239 19241 19248
mp 1032 19235 19249
mp 292 19197 19250
subst 19186 379 5 3114 19251
mp 19126 19182 19252
mp 19122 3114 19253
intro 19254
gen 19255
mp 386 19118 19256
intro 19257
dne 19258
mp 19083 3114 19259
intro 19260
gen 19261
mp 19062 19079 19262
intro 19263
dne 19264
mp 1652 3114 19265
intro 19266
= 1 1648
= 6060 0
spec 49 17 3114
subst 19269 0 5 19016 19270
refl 5120
law 19272
subst 19268 5120 0 19271 19273
spec 102 1 3114
subst 261 0 5120 19274 19275
mp 1652 3114 19276
intro 19277
mp 358 19267 19278
intro 19279
dne 19280
intro 19281
intro 19282
intro 19283
gen 19284
gen 19285
gen 19286
gen 19287
gen 19288
mp 1660 19034 19289
intro 19290
= 7255 161
imp 19292 89
all 19293
imp 19294 89
spec 19293 1 3114
* 899 5
= 19297 1
* 142 163
= 19299 784
refl 9163
law 19301
subst 19300 70 5 3114 19302
= 1 19299
= 19299 1
subst 19300 70 9485 14857 19302
subst 19305 9656 9639 9662 19306
subst 19304 9163 9639 19307 19302
* 2528 5
= 19309 1
* 17 6060
* 127 6467
= 19312 1
* 9485 127
* 9636 1
* 5 379
= 19315 19316
spec 85 17 5248
spec 19317 127 19318
* 70 127
* 163 142
= 19321 7203
refl 19320
law 19323
subst 19322 70 9485 14857 19324
= 1 19321
spec 7197 1 7198
spec 5217 127 19327
subst 19326 19320 19311 19328 19324
subst 19313 19320 19314 19325 19329
subst 19313 19314 9639 19319 19330
* 127 782
= 19332 379
refl 9152
law 19334
subst 19333 379 6060 9651 19335
spec 7245 1 7246
subst 19310 9152 19311 19336 19337
subst 19310 19311 9639 19331 19338
= 19297 64
refl 1607
law 19341
subst 19340 847 1648 7227 19342
subst 19298 9151 9639 19339 19343
subst 19298 9639 9163 19308 19344
subst 19298 9163 163 19303 19345
mp 1608 19296 19346
intro 19347
mp 19295 3114 19348
intro 19349
gen 19350
mp 260 3114 19351
intro 19352
dne 19353
intro 19354
gen 19355
gen 19356
gen 19357
mp 1620 19291 19358
intro 19359
spec 381 1 3114
imp 18087 89
all 19362
spec 213 127 3114
mp 18826 19364 3114
= 163 17
* 163 208
= 19367 235
* 161 208
* 127 208
= 19369 19370
= 161 127
imp 19371 19372
* 11546 208
= 19374 236
= 11546 5
imp 19375 19376
all 19377
spec 244 163 3114
spec 19378 17 19379
spec 19373 1 19380
= 18827 379
* 161 288
= 19383 1
* 1672 17
= 19385 1
spec 7758 17 7759
subst 19386 161 1643 19387 3114
* 5 2528
= 1 19385
* 5138 17
= 19391 1
* 142 1638
= 19393 1
* 9636 142
* 1643 1
* 17 784
= 19396 19397
spec 5218 127 5219
spec 19398 142 19399
= 19383 7303
refl 19321
law 19402
subst 19401 163 9636 15266 19403
= 1 19383
* 142 70
= 18827 19406
spec 7261 5 7262
spec 19407 142 19408
subst 19405 19321 19312 19409 19403
subst 19394 19321 19395 19404 19410
subst 19394 19395 19389 19400 19411
* 142 8016
= 19413 784
spec 7758 5 7759
refl 19332
law 19416
subst 19414 782 6467 19415 19417
spec 7794 5 7795
subst 19392 19332 19312 19418 19419
subst 19392 19312 19389 19412 19420
= 19385 9485
refl 19297
law 19423
subst 19422 899 2528 7760 19424
subst 19386 19309 19389 19421 19425
subst 19390 19297 19389 19426 19424
subst 19384 19395 19389 19400 19404
subst 19384 19389 19297 19427 19428
subst 19384 19297 1643 19388 19429
subst 19382 142 208 3114 19430
mp 19368 19381 19431
mp 19366 3114 19432
intro 19433
gen 19434
mp 19363 19365 19435
intro 19436
dne 19437
mp 258 19361 19438
intro 19439
mp 383 3114 19440
intro 19441
gen 19442
mp 1610 3114 19443
intro 19444
dne 19445
intro 19446
intro 19447
gen 19448
gen 19449
gen 19450
mp 1616 19360 19451
intro 19452
imp 1566 89
all 19454
imp 19455 89
imp 1603 19456
all 19457
imp 1739 89
all 19459
imp 19460 89
ind 1603
spec 19459 0 3114
spec 1087 1 3114
mp 1087 19463 19464
intro 19465
mp 19461 19462 19466
imp 1874 89
all 19468
imp 19469 89
spec 19468 1 3114
imp 1794 1874
imp 1789 19472
imp 1535 2199
all 19474
all 19475
imp 19476 1555
imp 19477 89
imp 19478 89
imp 1008 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 1055 19487
imp 10858 19488
all 19489
spec 1570 17 3114
spec 19490 5 19491
spec 19473 1 19492
mp 1527 19493 3114
mp 1530 19494 3114
mp 1566 19471 19495
intro 19496
mp 19470 3114 19497
intro 19498
spec 19468 208 3114
= 449 1849
imp 19501 89
all 19502
imp 19503 89
+ 1854 443
= 17 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19504 19510
imp 19511 89
imp 19512 89
imp 1846 19513
imp 19514 89
imp 19515 89
imp 1008 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 1792 19524
imp 1789 19525
imp 19476 1584
imp 19527 89
imp 19528 89
imp 1008 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 1035 19537
imp 10858 19538
all 19539
spec 1599 17 3114
spec 19540 5 19541
spec 19526 1 19542
mp 1527 19543 3114
mp 1529 19544 3114
mp 1595 19500 19545
intro 19546
mp 19470 3114 19547
intro 19548
mp 1530 19499 19549
intro 19550
dne 19551
mp 19470 3114 19552
intro 19553
gen 19554
mp 1602 3114 19555
intro 19556
dne 19557
intro 19558
gen 19559
mp 19458 19467 19560
gen 19561
mp 1605 19453 19562
intro 19563
+ 1847 1
= 19565 2255
imp 19566 89
all 19567
imp 19568 89
+ 2260 875
= 17 19570
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 19569 19575
imp 19576 89
imp 19577 89
imp 2283 19578
imp 19579 89
imp 19580 89
imp 1008 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
= 7 1166
imp 19590 89
all 19591
imp 19592 89
* 1 1166
+ 19594 5
= 1028 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
imp 19602 1027
imp 2249 19603
all 19604
all 19605
imp 19606 89
imp 19577 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
all 19613
imp 1296 1027
imp 10978 19615
all 19616
all 19617
imp 19618 89
imp 10997 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
= 1465 1434
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 1431 19632
imp 19633 89
imp 19634 1027
imp 1425 19635
all 19636
all 19637
imp 19638 89
imp 1421 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
all 19647
all 19648
spec 1457 5 3114
spec 19649 1 19650
spec 1455 443 19651
spec 19627 183 19652
+ 2253 1
= 19654 10984
imp 19655 89
all 19656
imp 19657 89
+ 10989 1531
= 17 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19658 19664
imp 19665 89
imp 19666 89
imp 10981 19667
imp 19668 89
imp 19669 89
imp 1008 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
+ 10982 1
= 19679 15859
imp 19680 89
all 19681
imp 19682 89
+ 15864 1839
= 17 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19683 19689
imp 19690 89
imp 19691 89
imp 15856 19692
imp 19693 89
imp 19694 89
imp 1008 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 16132 19577
= 2865 2255
imp 19705 89
all 19706
imp 19707 89
+ 2260 288
= 17 19709
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 19708 19714
imp 19715 89
imp 16133 19716
imp 19717 89
imp 19704 19718
imp 19719 89
= 127 1001
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
imp 999 19725
imp 19726 89
= 288 1046
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
imp 1044 19732
imp 19733 89
imp 2951 19734
= 288 1060
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 1059 19740
imp 19741 89
imp 2953 19742
imp 19743 89
imp 19735 19744
imp 19745 89
imp 18079 19746
imp 10978 19747
all 19748
all 19749
= 127 19659
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 19658 19755
imp 19756 89
imp 19757 89
imp 19750 19758
imp 19759 89
imp 19760 89
imp 19727 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
spec 19701 5 3114
spec 19764 1 3114
= 246 18656
imp 19769 89
all 19770
imp 19771 89
+ 18661 0
= 142 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19772 19778
imp 19779 89
= 246 1531
imp 19781 89
all 19782
imp 19783 89
= 246 1839
imp 19785 89
all 19786
imp 19787 89
* 51 142
s 19789
= 7 19790
imp 19791 89
all 19792
imp 19793 89
* 1 19790
+ 19795 5
= 288 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 19794 19801
imp 19802 89
imp 19803 18653
imp 19788 19804
spec 19605 0 3114
spec 19805 0 19806
spec 622 288 3114
mp 19784 19807 19808
mp 19780 19809 3114
mp 1008 3114 19810
= 5 1287
imp 19812 89
* 1038 288
s 19814
= 1037 19815
imp 19816 89
all 19817
imp 19818 89
* 1 19815
+ 19820 6
= 1028 19821
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
imp 19819 19826
imp 19827 89
= 15612 2245
imp 19829 89
all 19830
imp 19831 89
= 449 2914
imp 19833 89
all 19834
imp 19835 89
* 448 1028
s 19837
= 7 19838
imp 19839 89
all 19840
imp 19841 89
* 1 19838
+ 19843 5
= 1287 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
* 448 142
s 19852
= 7 19853
imp 19854 89
all 19855
imp 19856 89
* 1 19853
+ 19858 5
= 288 19859
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
imp 19857 19864
imp 19865 89
imp 19851 19866
imp 19836 19867
imp 1441 19602
imp 15853 19869
all 19870
spec 19871 6 3114
spec 19868 208 19872
= 449 6
imp 19874 89
all 19875
imp 19876 89
imp 4255 19877
spec 190 6 3114
spec 19878 1287 19879
mp 2141 19880 3114
mp 19832 19873 19881
imp 2192 19828
= 7 19815
imp 19884 89
all 19885
imp 19886 89
+ 19820 5
= 1028 19888
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19887 19893
imp 19894 89
imp 2194 19895
imp 19896 89
imp 19883 19897
= 529 1465
imp 19899 89
all 19900
imp 19901 89
* 443 1028
s 19903
= 7 19904
imp 19905 89
all 19906
imp 19907 89
* 1 19904
+ 19909 5
= 1287 19910
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19908 19915
imp 19916 89
imp 2949 1790
all 19918
= 1037 19838
imp 19920 89
all 19921
imp 19922 89
+ 19843 6
= 1287 19924
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 19923 19929
imp 19930 89
imp 19919 19931
imp 19919 89
imp 19933 19851
imp 19934 89
imp 19932 19935
imp 19936 89
imp 19917 19937
imp 19902 19938
* 1038 1287
s 19940
= 1037 19941
imp 19942 89
all 19943
imp 19944 89
* 1 19941
+ 19946 6
= 1432 19947
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
imp 19945 19952
imp 19953 89
imp 2903 19954
= 7 19941
imp 19956 89
all 19957
imp 19958 89
+ 19946 5
= 1432 19960
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 19959 19965
imp 19966 89
imp 2905 19967
imp 19968 89
imp 19955 19969
imp 19970 89
imp 1441 19971
imp 2945 19972
all 19973
spec 19974 5 3114
spec 19939 1 19975
mp 2141 19976 3114
all 19871
imp 15977 1475
all 19979
all 19980
= 529 2914
imp 19982 89
all 19983
imp 19984 89
imp 1367 19917
imp 19985 19986
imp 19981 19987
= 184 3511
imp 19989 89
all 19990
imp 19991 89
* 183 1465
s 19993
= 7 19994
imp 19995 89
all 19996
imp 19997 89
* 1 19994
+ 19999 5
= 1982 20000
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 19998 20005
imp 20006 89
imp 20007 1441
imp 19992 20008
all 20009
all 20010
imp 19602 1441
imp 15853 20012
imp 20011 20013
all 20014
* 183 1982
s 20016
= 7 20017
imp 20018 89
all 20019
imp 20020 89
* 1 20017
+ 20022 5
= 2142 20023
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
imp 20021 20028
imp 20029 89
imp 20030 1474
imp 1280 20031
all 20032
all 20033
imp 1296 1474
imp 1482 20035
imp 20034 20036
all 20037
all 20038
* 183 2142
s 20040
= 7 20041
imp 20042 89
all 20043
imp 20044 89
* 1 20041
+ 20046 5
= 2847 20047
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
imp 20045 20052
imp 20053 89
= 1982 1289
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
imp 1286 20059
imp 20060 89
imp 20054 20061
imp 1280 20062
all 20063
all 20064
= 1432 1386
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 1384 20070
imp 20071 89
imp 20072 20007
imp 1482 20073
imp 20065 20074
all 20075
all 20076
all 20077
* 183 2847
s 20079
= 7 20080
imp 20081 89
all 20082
imp 20083 89
* 1 20080
+ 20085 5
= 3125 20086
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
imp 20084 20091
imp 20092 89
imp 20093 1296
imp 1280 20094
all 20095
all 20096
imp 1489 20030
imp 1482 20098
imp 20097 20099
all 20100
all 20101
all 20102
all 20103
= 3273 1467
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 1464 20109
imp 20110 89
imp 20111 1296
imp 1280 20112
all 20113
all 20114
= 2847 1289
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 1286 20120
imp 20121 89
imp 1489 20122
imp 1482 20123
imp 20115 20124
all 20125
all 20126
all 20127
all 20128
all 20129
spec 1498 288 3114
spec 20130 142 20131
spec 20104 127 20132
spec 20078 17 20133
spec 20039 1839 20134
spec 20015 5 20135
spec 19988 1 20136
mp 19978 20137 3114
mp 2249 20138 3114
mp 1027 20139 3114
mp 19602 19977 20140
mp 19883 3114 3114
intro 20142
intro 20143
mp 19898 20141 20144
intro 20145
dne 20146
mp 2192 20147 3114
mp 19828 19882 20148
intro 20149
mp 2193 3114 20150
spec 19868 1 19872
mp 19832 20152 19881
mp 19896 3114 3114
intro 20154
intro 20155
mp 19898 20141 20156
intro 20157
dne 20158
mp 2194 20159 3114
mp 19895 20153 20160
intro 20161
mp 2195 20151 20162
intro 20163
intro 20164
= 25 1432
imp 20166 89
all 20167
imp 20168 89
imp 916 4255
imp 136 20170
spec 225 5 3114
spec 20171 1287 20172
spec 10370 1287 10371
mp 2249 20174 3114
mp 20169 20173 20175
mp 19813 20176 3114
mp 2141 20165 20177
mp 2198 3114 20178
intro 20179
imp 2949 1887
all 20181
* 1036 142
s 20183
= 15612 20184
imp 20185 89
all 20186
imp 20187 89
* 1 20184
+ 20189 183
= 288 20190
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
imp 20188 20195
imp 20196 89
imp 20182 20197
imp 20182 89
= 184 20184
imp 20200 89
all 20201
imp 20202 89
+ 20189 17
= 288 20204
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
imp 20203 20209
imp 20210 89
imp 20199 20211
imp 20212 89
imp 20198 20213
imp 20214 89
subst 560 5 1287 3114 10028
imp 2190 334
imp 2949 20217
all 20218
* 15981 142
s 20220
= 1037 20221
imp 20222 89
all 20223
imp 20224 89
* 1 20221
+ 20226 6
= 288 20227
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 20225 20232
imp 20233 89
imp 20219 20234
imp 20219 89
= 7 20221
imp 20237 89
all 20238
imp 20239 89
+ 20226 5
= 288 20241
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
imp 20240 20246
imp 20247 89
imp 20236 20248
imp 20249 89
imp 20235 20250
imp 20251 89
* 2245 127
s 20253
= 7 20254
imp 20255 89
all 20256
imp 20257 89
* 1 20254
+ 20259 5
= 142 20260
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 20258 20265
imp 20266 89
= 3219 20254
imp 20268 89
all 20269
imp 20270 89
+ 20259 1287
= 142 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20271 20277
imp 20278 89
* 2914 142
s 20280
= 3244 20281
imp 20282 89
all 20283
imp 20284 89
* 1 20281
+ 20286 1432
= 288 20287
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20285 20292
imp 20293 89
= 7 20281
imp 20295 89
all 20296
imp 20297 89
+ 20286 5
= 288 20299
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 20298 20304
imp 20305 89
imp 20306 4765
imp 20294 20307
* 3142 288
s 20309
= 184 20310
imp 20311 89
all 20312
imp 20313 89
* 1 20310
+ 20315 17
= 1028 20316
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 20314 20321
imp 20322 89
= 7 20310
imp 20324 89
all 20325
imp 20326 89
+ 20315 5
= 1028 20328
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
imp 20327 20333
imp 20334 89
imp 20335 119
imp 20323 20336
all 20337
= 184 19904
imp 20339 89
all 20340
imp 20341 89
+ 19909 17
= 1287 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20342 20348
imp 20349 89
imp 19917 119
imp 20350 20351
all 20352
all 20353
= 1432 1239
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 1237 20359
imp 20360 89
= 1432 1360
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 1359 20366
imp 20367 89
imp 20368 119
imp 20361 20369
all 20370
all 20371
all 20372
spec 1373 127 3114
spec 20373 17 20374
spec 20354 1287 20375
spec 20338 1028 20376
spec 20308 1 20377
* 2245 288
s 20379
= 3219 20380
imp 20381 89
all 20382
imp 20383 89
* 1 20380
+ 20385 1287
= 1028 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20384 20391
imp 20392 89
= 3244 2245
imp 20394 89
all 20395
imp 20396 89
= 3416 2914
imp 20398 89
all 20399
imp 20400 89
* 2914 1028
s 20402
= 7 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 5
= 1287 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
imp 20416 20306
imp 20401 20417
spec 19871 1287 3114
spec 20418 1028 20419
spec 107 1839 3114
mp 20397 20420 20421
mp 20393 20422 3114
mp 20279 20378 20423
= 184 1202
imp 20425 89
all 20426
imp 20427 89
* 1 1202
+ 20429 17
= 288 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20428 20435
imp 20436 89
subst 20437 5 1287 3114 3114
mp 20267 20424 20438
subst 20252 1028 1 20439 3114
subst 20215 1287 5 20216 20440
mp 2198 3114 20441
intro 20442
mp 19813 20180 20443
intro 20444
dne 20445
intro 20446
intro 20447
gen 20448
gen 20449
mp 2283 3114 20450
mp 19577 20451 3114
intro 20452
mp 19580 19811 20453
intro 20454
mp 19583 19768 20455
intro 20456
mp 19766 19767 20457
intro 20458
intro 20459
mp 19704 3114 10603
mp 16132 3114 3114
intro 20462
dne 20463
intro 20464
mp 19717 20461 20465
intro 20466
mp 19720 20460 20467
intro 20468
mp 19606 3114 3114
intro 20470
intro 20471
mp 19608 3114 20472
intro 20473
dne 20474
mp 19606 20469 20475
intro 20476
mp 19577 3114 3114
intro 20478
intro 20479
mp 19608 3114 20480
intro 20481
dne 20482
mp 19577 20477 20483
intro 20484
mp 19609 20485 3114
mp 19703 3114 20486
intro 20487
gen 20488
mp 19611 3114 20489
intro 20490
dne 20491
mp 19678 3114 20492
intro 20493
gen 20494
mp 19614 19653 20495
intro 20496
dne 20497
intro 20498
mp 1421 3114 3114
intro 20500
intro 20501
mp 1517 3114 20502
intro 20503
dne 20504
mp 1421 20499 20505
intro 20506
mp 1515 3114 3114
intro 20508
intro 20509
mp 1517 3114 20510
intro 20511
dne 20512
mp 1515 20507 20513
intro 20514
mp 1518 3114 3114
intro 20516
intro 20517
mp 1520 3114 20518
intro 20519
dne 20520
mp 1518 20515 20521
intro 20522
mp 1520 3114 18605
intro 20524
dne 20525
mp 1008 20523 20526
intro 20527
mp 1521 20528 3114
mp 19589 3114 20529
intro 20530
gen 20531
mp 1523 3114 20532
intro 20533
dne 20534
mp 17696 3114 20535
intro 20536
gen 20537
mp 1526 3114 20538
intro 20539
dne 20540
intro 20541
intro 20542
gen 20543
gen 20544
gen 20545
mp 1600 19564 20546
intro 20547
imp 19716 89
imp 2283 20549
imp 20550 89
imp 20551 89
imp 1008 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 19716 19607
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
all 20566
spec 19627 17 19652
= 2815 10984
imp 20569 89
all 20570
imp 20571 89
+ 10989 1028
= 17 20573
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 20572 20578
imp 20579 89
imp 20580 89
imp 10981 20581
imp 20582 89
imp 20583 89
imp 1008 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
= 3219 15859
imp 20593 89
all 20594
imp 20595 89
+ 15864 1287
= 17 20597
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
imp 20596 20602
imp 20603 89
imp 20604 89
imp 15856 20605
imp 20606 89
imp 20607 89
imp 1008 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
= 127 20573
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
imp 20572 20621
imp 20622 89
imp 20623 89
imp 19750 20624
imp 20625 89
imp 20626 89
imp 19727 20627
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
spec 20614 5 3114
spec 20630 1 3114
mp 19716 20451 3114
intro 20635
mp 20551 19811 20636
intro 20637
mp 20554 20634 20638
intro 20639
mp 20632 20633 20640
intro 20641
intro 20642
mp 19704 3114 20465
mp 19717 20644 10603
intro 20645
mp 19720 20643 20646
intro 20647
mp 20561 3114 20472
intro 20649
dne 20650
mp 19606 20648 20651
intro 20652
mp 19716 3114 3114
intro 20654
intro 20655
mp 20561 3114 20656
intro 20657
dne 20658
mp 19716 20653 20659
intro 20660
mp 20562 20661 3114
mp 20616 3114 20662
intro 20663
gen 20664
mp 20564 3114 20665
intro 20666
dne 20667
mp 20592 3114 20668
intro 20669
gen 20670
mp 20567 20568 20671
intro 20672
dne 20673
intro 20674
mp 1421 20675 20505
intro 20676
mp 1515 20677 20513
intro 20678
mp 1518 20679 20521
intro 20680
mp 1008 20681 20526
intro 20682
mp 1521 20683 3114
mp 20560 3114 20684
intro 20685
gen 20686
mp 1523 3114 20687
intro 20688
dne 20689
mp 10926 3114 20690
intro 20691
gen 20692
mp 1526 3114 20693
intro 20694
dne 20695
intro 20696
intro 20697
gen 20698
gen 20699
gen 20700
mp 1571 20548 20701
intro 20702
* 443 1287
s 20704
= 7 20705
imp 20706 89
all 20707
imp 20708 89
* 1 20705
+ 20710 5
= 1432 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
imp 20709 20716
imp 20717 89
imp 20718 89
all 20719
imp 1474 89
all 20721
imp 20722 89
= 1982 1020
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 1018 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
all 20733
spec 1141 1028 3114
spec 20734 288 20735
spec 20723 5 20736
= 184 20705
imp 20738 89
all 20739
imp 20740 89
+ 20710 17
= 1432 20742
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
imp 20741 20747
imp 20748 89
* 483 1432
s 20750
= 7 20751
imp 20752 89
all 20753
imp 20754 89
* 1 20751
+ 20756 5
= 1465 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20755 20762
imp 20763 89
* 483 1028
s 20765
= 184 20766
imp 20767 89
all 20768
imp 20769 89
* 1 20766
+ 20771 17
= 1287 20772
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
imp 20770 20777
imp 20778 89
= 7 20766
imp 20780 89
all 20781
imp 20782 89
+ 20771 5
= 1287 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
imp 20791 119
imp 20779 20792
s 12206
= 184 20794
imp 20795 89
all 20796
imp 20797 89
* 1 20794
+ 20799 17
= 1432 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 20798 20805
imp 20806 89
= 7 20794
imp 20808 89
all 20809
imp 20810 89
+ 20799 5
= 1432 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 20811 20817
imp 20818 89
imp 20819 119
imp 20807 20820
all 20821
* 443 1432
s 20823
= 184 20824
imp 20825 89
all 20826
imp 20827 89
* 1 20824
+ 20829 17
= 1465 20830
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 20828 20835
imp 20836 89
= 7 20824
imp 20838 89
all 20839
imp 20840 89
+ 20829 5
= 1465 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20841 20847
imp 20848 89
imp 20849 119
imp 20837 20850
all 20851
all 20852
= 1982 1239
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 1237 20858
imp 20859 89
= 1982 1360
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 1359 20865
imp 20866 89
imp 20867 119
imp 20860 20868
all 20869
all 20870
all 20871
spec 1373 288 3114
spec 20872 142 20873
spec 20853 17 20874
spec 20822 1 20875
spec 20793 5 20876
= 529 142
imp 20878 89
all 20879
imp 20880 89
= 484 288
imp 20882 89
all 20883
imp 20884 89
imp 20764 20791
imp 20885 20886
imp 1425 20008
all 20888
spec 20889 17 3114
spec 20887 1 20890
mp 20881 20891 3114
mp 20718 20892 3114
mp 18232 20877 20893
mp 18450 20894 3114
subst 20764 1 5 20895 3114
mp 20749 3114 20896
intro 20897
gen 20898
mp 20720 20737 20899
intro 20900
dne 20901
intro 20902
intro 20903
intro 20904
gen 20905
gen 20906
gen 20907
gen 20908
gen 20909
gen 20910
gen 20911
mp 1499 20703 20912
intro 20913
imp 1161 275
imp 250 20915
all 20916
+ 288 17
+ 20918 1
= 20919 5
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
imp 20917 20924
imp 20925 89
imp 20926 89
imp 250 20927
imp 20928 89
imp 20929 89
all 20930
+ 12539 1
= 20932 5
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 1111 20937
imp 20938 89
imp 20939 89
imp 250 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
spec 1121 128 3114
spec 20945 5 20946
imp 1474 1027
imp 1746 20948
all 20949
all 20950
imp 20951 89
imp 1820 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 1441 1393
imp 1425 20961
all 20962
all 20963
imp 20964 89
all 20965
= 13151 5
imp 20967 89
all 20968
imp 20969 89
= 8 288
imp 20971 89
all 20972
imp 20973 89
imp 20974 275
imp 250 20975
all 20976
imp 1474 1393
imp 1746 20978
all 20979
all 20980
imp 20981 89
all 20982
imp 20983 89
imp 15633 20984
imp 20977 20985
imp 250 20986
= 18304 5
imp 20988 89
all 20989
imp 20990 89
imp 20007 1393
imp 1280 20992
all 20993
all 20994
imp 20995 89
all 20996
imp 20997 89
imp 20991 20998
imp 1111 20999
imp 250 21000
all 21001
= 2142 1289
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 1286 21007
imp 21008 89
imp 21009 1393
imp 1280 21010
all 21011
all 21012
imp 21013 89
all 21014
imp 21015 89
imp 18317 21016
imp 1111 21017
imp 250 21018
all 21019
all 21020
spec 1406 142 3114
spec 21021 127 21022
spec 21002 17 21023
spec 20987 1 21024
mp 250 21025 3114
mp 20917 21026 3114
= 13151 20918
imp 21028 89
all 21029
imp 21030 89
= 13163 12539
imp 21032 89
all 21033
imp 21034 89
imp 20936 15633
imp 21035 21036
= 18304 17
imp 21038 89
all 21039
imp 21040 89
imp 123 20991
imp 21041 21042
all 21043
spec 140 142 3114
spec 21044 13222 21045
spec 21037 1 21046
= 13222 13222
spec 21029 5 3114
refl 13222
law 21050
mp 21048 21049 21051
intro 21052
mp 21031 21047 21053
mp 20923 21054 3114
mp 20970 21027 21055
imp 20007 1027
imp 2141 21057
all 21058
all 21059
imp 21060 89
imp 7949 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
* 875 127
s 21070
= 484 21071
imp 21072 89
all 21073
imp 21074 89
* 1 21071
+ 21076 142
= 5 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 21075 21082
imp 21083 89
= 142 19595
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
imp 19593 21089
imp 21090 89
= 127 19595
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 19593 21096
imp 21097 89
imp 21091 21098
imp 1746 21099
all 21100
all 21101
imp 21102 89
imp 21084 21103
imp 21104 89
imp 21105 89
all 21106
imp 20974 300
imp 250 21108
all 21109
= 8 1028
imp 21111 89
all 21112
imp 21113 89
imp 21114 296
imp 250 21115
all 21116
* 1531 142
s 21118
= 184 21119
imp 21120 89
all 21121
imp 21122 89
* 1 21119
+ 21124 17
= 5 21125
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 21123 21130
imp 21131 89
= 288 1289
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 1286 21137
imp 21138 89
imp 21139 1303
imp 2141 21140
all 21141
all 21142
imp 21143 89
imp 21132 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 1108 21149
imp 21117 21150
imp 666 21151
imp 1108 292
imp 250 21153
all 21154
= 5 18443
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 18442 21160
imp 21161 89
= 1028 1434
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
imp 1431 21167
imp 21168 89
= 127 1434
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 1431 21174
imp 21175 89
imp 21169 21176
imp 1280 21177
all 21178
all 21179
imp 21180 89
imp 21162 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
imp 1161 21186
imp 21155 21187
imp 958 21188
all 21189
spec 1319 1 3114
spec 1318 5 21191
spec 21190 127 21192
spec 21152 17 21193
mp 492 21194 3114
mp 21110 21195 3114
= 20932 17
imp 21197 89
all 21198
imp 21199 89
= 128 12539
imp 21201 89
all 21202
imp 21203 89
= 143 12542
imp 21205 89
all 21206
imp 21207 89
+ 12542 1
= 21209 5
imp 21210 89
all 21211
imp 21212 89
imp 21213 1378
imp 21208 21214
= 13151 17
imp 21216 89
all 21217
imp 21218 89
imp 123 20970
imp 21219 21220
all 21221
spec 140 17 3114
spec 21222 20918 21223
spec 21215 5 21224
+ 17 288
= 21226 20918
spec 21202 288 3114
spec 11477 288 11478
mp 21227 21228 21229
intro 21230
mp 21204 21225 21231
mp 21200 21232 3114
mp 132 21196 21233
imp 20030 1027
imp 2811 21235
all 21236
all 21237
imp 21238 89
imp 2830 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
spec 21245 1 3114
imp 1474 21098
imp 1746 21249
all 21250
all 21251
imp 21252 89
imp 21084 21253
imp 21254 89
spec 21064 17 3114
mp 21084 3114 3114
= 288 19910
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 19908 21262
imp 21263 89
= 142 19910
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
imp 19908 21269
imp 21270 89
imp 21264 21271
imp 18312 21272
= 288 1434
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 1431 21278
imp 21279 89
imp 21169 21280
imp 2811 21281
all 21282
spec 21283 5 3114
spec 21273 1 21284
mp 1746 21285 3114
* 443 1465
s 21287
= 7 21288
imp 21289 89
all 21290
imp 21291 89
* 1 21288
+ 21293 5
= 1982 21294
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 21292 21299
imp 21300 89
imp 21301 21264
imp 18312 21302
imp 20030 21169
imp 2811 21304
all 21305
spec 21306 5 3114
spec 21303 1 21307
mp 1746 21308 3114
mp 1474 21309 3114
mp 21091 21286 21310
intro 21311
intro 21312
gen 21313
gen 21314
mp 21252 21257 21315
intro 21316
mp 21255 21256 21317
intro 21318
mp 21066 21248 21319
intro 21320
intro 21321
mp 21102 3114 3114
intro 21323
intro 21324
mp 21104 3114 21325
intro 21326
dne 21327
mp 21102 21322 21328
intro 21329
intro 21257
intro 21331
mp 21104 3114 21332
intro 21333
dne 21334
mp 21084 21330 21335
intro 21336
mp 21105 21337 3114
mp 21247 3114 21338
intro 21339
gen 21340
mp 21107 21234 21341
intro 21342
dne 21343
mp 21069 3114 21344
intro 21345
gen 21346
mp 20966 21056 21347
intro 21348
dne 21349
intro 21350
mp 20923 3114 3114
intro 21352
intro 21353
mp 20925 3114 21354
intro 21355
dne 21356
mp 20923 21351 21357
intro 21358
mp 20917 3114 3114
intro 21360
intro 21361
mp 20925 3114 21362
intro 21363
dne 21364
mp 20917 21359 21365
intro 21366
mp 20926 3114 3114
intro 21368
intro 21369
mp 20928 3114 21370
intro 21371
dne 21372
mp 20926 21367 21373
intro 21374
mp 250 3114 3114
intro 21376
intro 21377
mp 20928 3114 21378
intro 21379
dne 21380
mp 250 21375 21381
intro 21382
mp 20929 21383 3114
mp 20960 3114 21384
intro 21385
gen 21386
mp 20931 20947 21387
intro 21388
dne 21389
gen 21390
gen 21391
gen 21392
gen 21393
mp 1458 20914 21394
intro 21395
imp 1441 21098
imp 962 21397
all 21398
all 21399
imp 21400 89
all 21401
imp 21402 89
imp 1108 21403
all 21404
= 25 17
imp 21406 89
all 21407
imp 21408 89
spec 21404 5 3114
spec 107 5 3114
mp 21409 21410 21411
intro 21412
= 184 483
imp 21414 89
all 21415
imp 21416 89
imp 21417 21397
all 21418
all 21419
imp 21420 89
all 21421
imp 21422 89
imp 645 21423
imp 21404 21424
all 21425
= 2 17
imp 21427 89
all 21428
imp 21429 89
imp 1012 1394
all 21431
all 21432
imp 21433 89
all 21434
imp 21435 89
imp 21430 21436
ind 21404
= 0 1020
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
imp 1018 21443
imp 21444 89
imp 19602 21445
imp 1012 21446
all 21447
all 21448
spec 21434 0 3114
= 184 17
imp 21451 89
all 21452
imp 21453 89
spec 196 5 3114
= 529 0
imp 21456 89
all 21457
imp 21458 89
imp 112 4255
imp 21459 21460
spec 18330 0 18331
spec 21461 5 21462
mp 1012 21463 3114
spec 112 5 3114
mp 21430 21464 21465
mp 21454 21455 21466
intro 21467
dne 21468
intro 21469
intro 21470
gen 21471
gen 21472
mp 21449 21450 21473
intro 21474
intro 21475
mp 21437 21438 21476
mp 1108 3114 3114
= 184 875
imp 21479 89
all 21480
imp 21481 89
imp 1474 1303
imp 21482 21483
all 21484
all 21485
imp 21486 89
all 21487
imp 21488 89
imp 19917 89
all 21490
imp 1441 89
all 21492
imp 21493 89
= 1465 1020
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 1018 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
all 21504
spec 1141 288 3114
spec 21505 142 21506
spec 21494 5 21507
imp 20007 21176
imp 1535 21509
all 21510
all 21511
imp 21512 89
all 21513
imp 21514 89
= 184 12329
imp 21516 89
all 21517
imp 21518 89
* 1 12329
+ 21520 17
= 5 21521
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 21519 21526
imp 21527 89
imp 21280 21176
imp 1425 21529
all 21530
all 21531
imp 21532 89
imp 21528 21533
imp 21534 89
imp 21535 89
all 21536
= 246 288
imp 21538 89
all 21539
imp 21540 89
imp 20974 1032
imp 250 21542
all 21543
* 875 1028
s 21545
= 184 21546
imp 21547 89
all 21548
imp 21549 89
* 1 21546
+ 21551 17
= 5 21552
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
imp 21550 21557
imp 21558 89
= 1028 1467
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 1464 21564
imp 21565 89
= 127 1467
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
imp 1464 21571
imp 21572 89
imp 21566 21573
imp 1746 21574
all 21575
all 21576
imp 21577 89
imp 21559 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 20974 21583
imp 21544 21584
imp 21541 21585
= 246 1028
imp 21587 89
all 21588
imp 21589 89
imp 1108 1703
imp 250 21591
all 21592
= 5 20742
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
imp 20741 21598
imp 21599 89
= 1287 20000
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 19998 21605
imp 21606 89
= 127 20000
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 19998 21612
imp 21613 89
imp 21607 21614
imp 1280 21615
all 21616
all 21617
imp 21618 89
imp 21600 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21114 21624
imp 21593 21625
imp 21590 21626
all 21627
= 1432 1289
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
imp 1286 21633
imp 21634 89
imp 21635 1303
imp 1280 21636
all 21637
all 21638
imp 21639 89
imp 1276 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 1108 21645
imp 1269 21646
imp 666 21647
all 21648
all 21649
spec 1319 5 3114
spec 21650 127 21651
spec 21628 17 21652
spec 21586 1 21653
mp 958 21654 3114
= 8 1287
imp 21656 89
all 21657
imp 21658 89
imp 21659 1032
imp 250 21660
spec 21661 1 3114
mp 250 21662 3114
= 143 1028
imp 21664 89
all 21665
imp 21666 89
= 25 288
imp 21668 89
all 21669
imp 21670 89
imp 20970 123
imp 21671 21672
spec 140 1 3114
spec 139 127 21674
spec 21673 288 21675
mp 1161 21676 3114
mp 21667 21677 3114
mp 21114 21663 21678
intro 21679
intro 21680
gen 21681
mp 1164 21655 21682
= 18304 142
imp 21684 89
all 21685
imp 21686 89
imp 18317 123
imp 20169 21688
spec 139 1028 21674
spec 21689 127 21690
* 483 1287
s 21692
= 7 21693
imp 21694 89
all 21695
imp 21696 89
* 1 21693
+ 21698 5
= 1432 21699
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
imp 21697 21704
imp 21705 89
= 8 1432
imp 21707 89
all 21708
imp 21709 89
imp 21706 21710
= 8 1465
imp 21712 89
all 21713
imp 21714 89
imp 1474 21715
all 21716
= 8 1982
imp 21718 89
all 21719
imp 21720 89
imp 20730 21721
all 21722
all 21723
spec 1324 1028 3114
spec 21724 288 21725
spec 21717 17 21726
spec 21711 1 21727
mp 19917 21728 3114
mp 21659 21691 21729
mp 21687 21730 3114
mp 1161 21683 21731
imp 20030 21573
imp 1843 21733
all 21734
all 21735
imp 21736 89
all 21737
imp 21738 89
spec 21737 1 3114
= 5 288
imp 21741 89
= 529 1287
imp 21743 89
all 21744
imp 21745 89
= 1028 20842
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 20841 21751
imp 21752 89
= 142 20842
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 20841 21758
imp 21759 89
imp 21753 21760
imp 21746 21761
= 288 20000
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
imp 19998 21767
imp 21768 89
imp 21607 21769
imp 2141 21770
all 21771
spec 21772 5 3114
spec 21762 1 21773
mp 1425 21774 3114
* 443 1982
s 21776
= 7 21777
imp 21778 89
all 21779
imp 21780 89
* 1 21777
+ 21782 5
= 2142 21783
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
imp 21781 21788
imp 21789 89
imp 21790 21753
imp 21746 21791
imp 20054 21607
imp 2141 21793
all 21794
spec 21795 5 3114
spec 21792 1 21796
mp 1425 21797 3114
mp 20007 21798 3114
mp 21280 21775 21799
intro 21800
= 25 1028
imp 21802 89
all 21803
imp 21804 89
spec 20171 288 20172
spec 10370 288 10371
mp 1535 21807 3114
mp 21805 21806 21808
mp 21742 21809 3114
mp 1425 21801 21810
mp 21176 3114 21811
intro 21812
* 6 1432
s 21814
= 184 21815
imp 21816 89
all 21817
imp 21818 89
* 1 21815
+ 21820 17
= 142 21821
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 21819 21826
imp 21827 89
subst 560 5 288 3114 10028
* 1531 1465
s 21830
= 7 21831
imp 21832 89
all 21833
imp 21834 89
* 1 21831
+ 21836 5
= 1982 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
imp 21835 21842
imp 21843 89
* 1839 1432
s 21845
= 7 21846
imp 21847 89
all 21848
imp 21849 89
* 1 21846
+ 21851 5
= 142 21852
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 21850 21857
imp 21858 89
= 484 21831
imp 21860 89
all 21861
imp 21862 89
+ 21836 142
= 1982 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21863 21869
imp 21870 89
* 1839 1982
s 21872
= 2865 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 288
= 2142 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
= 7 21873
imp 21887 89
all 21888
imp 21889 89
+ 21878 5
= 2142 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21890 21896
imp 21897 89
imp 21898 17924
imp 21886 21899
* 2245 2142
s 21901
= 184 21902
imp 21903 89
all 21904
imp 21905 89
* 1 21902
+ 21907 17
= 2847 21908
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 21906 21913
imp 21914 89
= 7 21902
imp 21916 89
all 21917
imp 21918 89
+ 21907 5
= 2847 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21919 21925
imp 21926 89
imp 21927 119
imp 21915 21928
all 21929
* 443 2847
s 21931
= 184 21932
imp 21933 89
all 21934
imp 21935 89
* 1 21932
+ 21937 17
= 3125 21938
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
imp 21936 21943
imp 21944 89
= 7 21932
imp 21946 89
all 21947
imp 21948 89
+ 21937 5
= 3125 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21949 21955
imp 21956 89
imp 21957 119
imp 21945 21958
all 21959
all 21960
= 3273 1239
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
imp 1237 21966
imp 21967 89
= 3273 1360
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
imp 1359 21973
imp 21974 89
imp 21975 119
imp 21968 21976
all 21977
all 21978
all 21979
spec 1373 1465 3114
spec 21980 1432 21981
spec 21961 288 21982
spec 21930 127 21983
spec 21900 1 21984
mp 21871 21985 3114
mp 21844 21986 3114
subst 21859 127 1 21987 3114
intro 21988
* 6 1982
s 21990
= 184 21991
imp 21992 89
all 21993
imp 21994 89
* 1 21991
+ 21996 17
= 2142 21997
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 21995 22002
imp 22003 89
subst 7307 288 5 21829 7590
subst 22004 5 288 22005 3114
mp 21844 21989 22006
subst 21828 288 5 21829 22007
mp 21176 3114 22008
intro 22009
mp 21742 21813 22010
intro 22011
dne 22012
intro 22013
intro 22014
gen 22015
gen 22016
mp 21512 21740 22017
intro 22018
intro 22019
mp 21532 3114 3114
intro 22021
intro 22022
mp 21534 3114 22023
intro 22024
dne 22025
mp 21532 22020 22026
intro 22027
mp 21528 3114 3114
intro 22029
intro 22030
mp 21534 3114 22031
intro 22032
dne 22033
mp 21528 22028 22034
intro 22035
mp 21535 22036 3114
mp 21739 3114 22037
intro 22038
gen 22039
mp 21537 21732 22040
intro 22041
dne 22042
mp 21515 3114 22043
intro 22044
gen 22045
mp 21491 21508 22046
intro 22047
dne 22048
mp 21489 3114 22049
intro 22050
gen 22051
mp 21402 21478 22052
intro 22053
dne 22054
intro 22055
= 25 183
imp 22057 89
all 22058
imp 22059 89
imp 201 123
imp 22060 22061
spec 139 208 21674
spec 22062 17 22063
mp 117 22064 15745
mp 645 22065 3114
mp 1108 22056 22066
intro 22067
intro 22068
gen 22069
mp 21426 21477 22070
mp 21405 21413 22071
intro 22072
intro 22073
intro 22074
gen 22075
gen 22076
gen 22077
gen 22078
mp 1407 21396 22079
intro 22080
+ 1247 5
= 22082 288
imp 22083 89
all 22084
imp 22085 89
imp 22086 89
imp 1359 22087
imp 22088 89
+ 1247 17
= 22090 288
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
imp 1237 22095
imp 22096 89
= 529 12329
imp 22098 89
all 22099
imp 22100 89
* 12329 1
+ 22102 127
= 22103 1028
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 22101 22108
imp 22109 89
= 7 12329
imp 22111 89
all 22112
imp 22113 89
+ 22102 5
= 22115 1028
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
imp 22114 22120
imp 22121 89
imp 22122 915
imp 22110 22123
* 21546 1
+ 22125 17
= 22126 1287
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
imp 21550 22131
imp 22132 89
= 7 21546
imp 22134 89
all 22135
imp 22136 89
+ 22125 5
= 22138 1287
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 22137 22143
imp 22144 89
imp 22145 119
imp 22133 22146
all 22147
= 1330 1432
imp 22149 89
all 22150
imp 22151 89
imp 22152 89
imp 1329 22153
imp 22154 89
= 629 1432
imp 22156 89
all 22157
imp 22158 89
imp 22159 89
imp 627 22160
imp 22161 89
imp 22162 119
imp 22155 22163
all 22164
all 22165
spec 1349 142 3114
spec 22166 1013 22167
spec 22148 5 22168
spec 22124 1 22169
+ 21520 5
= 1028 22171
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
imp 22114 22176
imp 22177 89
imp 22178 22122
* 1282 1
+ 22180 5
= 22181 1287
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
imp 1286 22186
imp 22187 89
imp 1296 22188
all 22189
= 1432 1020
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 1018 22195
imp 22196 89
= 1124 1432
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 1018 22202
imp 22203 89
imp 22197 22204
all 22205
all 22206
spec 1354 142 3114
spec 22207 127 22208
spec 22190 17 22209
spec 22179 5 22210
mp 1246 22211 3114
mp 22097 22170 22212
spec 22179 1 22210
mp 1367 22214 3114
mp 22089 22213 22215
intro 22216
intro 22217
gen 22218
gen 22219
gen 22220
gen 22221
gen 22222
mp 1374 22081 22223
intro 22224
mp 1018 3114 3114
intro 22226
intro 22227
mp 1026 3114 22228
intro 22229
dne 22230
mp 1018 3114 22231
mp 1024 3114 3114
intro 22233
intro 22234
mp 1026 3114 22235
intro 22236
dne 22237
spec 22092 1 3114
* 1205 5
+ 22240 17
= 22241 1
subst 1665 142 1020 3114 10052
= 22241 42
= 1247 1238
spec 66 1014 3114
spec 22245 1 22246
refl 1124
law 22248
subst 22244 1123 1019 22247 22249
subst 22242 1020 142 22243 22250
mp 1125 22239 22251
intro 22252
mp 22094 3114 22253
intro 22254
gen 22255
mp 1023 22238 22256
intro 22257
dne 22258
mp 1128 22232 22259
intro 22260
intro 22261
gen 22262
gen 22263
gen 22264
gen 22265
mp 1355 22225 22266
intro 22267
imp 885 89
all 22269
+ 880 17
= 881 22271
= 13464 11476
= 142 127
imp 22273 22274
= 13152 13
= 288 5
imp 22276 22277
all 22278
spec 46 127 3114
spec 22279 17 22280
spec 22275 880 22281
+ 18056 142
= 22283 1
* 875 1
+ 22285 127
+ 18056 127
= 22286 22287
imp 1108 915
imp 136 22289
spec 229 5 3114
spec 22290 1 22291
= 529 875
imp 22293 89
all 22294
imp 22295 89
= 484 1531
imp 22297 89
all 22298
imp 22299 89
+ 1763 127
= 22301 1028
+ 22285 142
= 22303 1028
imp 22304 219
imp 22302 22305
imp 22300 22306
= 2865 1839
imp 22308 89
all 22309
imp 22310 89
+ 2160 142
= 22312 1287
* 1531 1
+ 22314 288
= 22315 1287
imp 22316 219
imp 22313 22317
imp 22311 22318
all 22319
= 2815 2245
imp 22321 89
all 22322
imp 22323 89
+ 2816 288
= 22325 1432
* 1839 1
+ 22327 17
= 22328 1432
imp 22329 219
imp 22326 22330
imp 22324 22331
all 22332
all 22333
= 484 2914
imp 22335 89
all 22336
imp 22337 89
+ 2962 127
= 22339 1465
* 2245 1
+ 22341 17
= 22342 1465
imp 22343 219
imp 22340 22344
imp 22338 22345
all 22346
all 22347
all 22348
= 881 1982
= 884 1982
imp 22351 219
imp 22350 22352
imp 879 22353
all 22354
all 22355
all 22356
all 22357
spec 893 288 3114
spec 22358 142 22359
spec 22349 17 22360
spec 22334 127 22361
spec 22320 1 22362
spec 22307 5 22363
mp 22296 22364 3114
mp 885 22365 3114
mp 882 22366 3114
mp 123 22292 22367
= 2865 1531
imp 22369 89
all 22370
imp 22371 89
= 22283 1028
= 22286 1028
imp 22374 1108
imp 22373 22375
imp 22372 22376
= 2815 1839
imp 22378 89
all 22379
imp 22380 89
+ 2160 288
= 22382 1287
+ 22314 142
= 22384 1287
imp 22385 219
imp 22383 22386
imp 22381 22387
all 22388
= 3219 2245
imp 22390 89
all 22391
imp 22392 89
+ 2816 1028
= 22394 1432
imp 22395 22330
imp 22393 22396
all 22397
all 22398
spec 22349 127 22360
spec 22399 17 22400
spec 22389 5 22401
spec 22377 1 22402
mp 879 22403 3114
mp 882 22404 3114
mp 885 22405 3114
mp 219 22368 22406
subst 560 5 1 22407 10028
subst 336 1 5 22408 9996
refl 22271
law 22410
subst 22288 5 1 22409 22411
= 1 22301
refl 884
law 22414
subst 22413 884 288 3114 22415
subst 3058 884 22271 22412 22416
subst 22284 288 22271 22417 3114
mp 22272 22282 22418
mp 17923 3114 22419
intro 22420
gen 22421
mp 22270 3114 22422
intro 22423
dne 22424
mp 37 3114 22425
intro 22426
gen 22427
mp 1333 3114 22428
intro 22429
dne 22430
intro 22431
mp 1341 3114 3114
intro 22433
intro 22434
mp 1343 3114 22435
intro 22436
dne 22437
mp 1341 22432 22438
intro 22439
mp 627 3114 3114
intro 22441
intro 22442
mp 1343 3114 22443
intro 22444
dne 22445
mp 627 22440 22446
intro 22447
mp 1344 22448 3114
intro 22449
mp 1334 3114 3114
intro 22451
intro 22452
mp 1336 3114 22453
intro 22454
dne 22455
mp 1334 22450 22456
intro 22457
mp 1329 3114 3114
intro 22459
intro 22460
mp 1336 3114 22461
intro 22462
dne 22463
mp 1329 22458 22464
intro 22465
mp 1337 22466 3114
intro 22467
intro 22468
gen 22469
gen 22470
gen 22471
gen 22472
mp 1350 22268 22473
intro 22474
+ 5 1019
= 22476 142
spec 21669 1019 3114
* 5 1205
+ 17 22479
= 22480 1
spec 11505 1019 11506
subst 22481 1020 142 22243 22482
mp 22477 22478 22483
intro 22484
mp 21671 3114 22485
intro 22486
gen 22487
mp 1023 22238 22488
intro 22489
dne 22490
intro 22491
gen 22492
gen 22493
gen 22494
gen 22495
mp 1325 22475 22496
intro 22497
* 6 288
s 22499
* 22500 1
* 12329 17
s 22502
= 22501 22503
imp 22504 89
all 22505
imp 22506 89
imp 846 22507
all 22508
imp 22509 89
all 22510
imp 219 292
imp 250 22512
all 22513
* 6 1028
s 22515
* 22516 1
* 19904 17
s 22518
= 22517 22519
imp 22520 89
all 22521
imp 22522 89
imp 645 22523
all 22524
imp 22525 89
all 22526
imp 22527 89
imp 22514 22528
imp 958 22529
spec 1219 17 3114
spec 22530 5 22531
mp 666 22532 3114
mp 1269 22533 3114
+ 21520 127
= 5 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 22101 22540
imp 22541 89
imp 1441 21176
imp 1425 22543
all 22544
all 22545
imp 22546 89
imp 22542 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
s 22240
* 1204 288
+ 22554 17
* 22553 22555
+ 288 22556
= 22557 1239
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 1237 22562
imp 22563 89
* 21546 127
s 22565
* 21545 1287
+ 22567 142
* 22566 22568
+ 1287 22569
= 22570 1289
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
imp 1286 22575
imp 22576 89
imp 1296 22577
imp 1280 22578
all 22579
all 22580
imp 22581 89
imp 22564 22582
imp 22583 89
s 1123
* 1013 142
+ 22586 5
* 22585 22587
+ 142 22588
spec 22550 22589 3114
= 25 1204
imp 22591 89
all 22592
imp 22593 89
imp 136 10369
spec 190 5 3114
spec 22595 1013 22596
= 143 1204
imp 22598 89
all 22599
imp 22600 89
= 25 142
imp 22602 89
all 22603
imp 22604 89
= 128 288
imp 22606 89
all 22607
imp 22608 89
imp 20970 136
imp 22609 22610
= 143 17
imp 22612 89
all 22613
imp 22614 89
imp 123 1378
imp 22615 22616
all 22617
spec 140 5 3114
spec 22618 127 22619
spec 22611 1013 22620
mp 22605 22621 3114
+ 19789 1
= 22623 1204
imp 22624 89
all 22625
imp 22626 89
= 143 19789
imp 22628 89
all 22629
imp 22630 89
= 13151 10235
imp 22632 89
all 22633
imp 22634 89
+ 10235 1
= 22636 5
imp 22637 89
all 22638
imp 22639 89
imp 22640 20970
imp 22635 22641
= 13163 17
imp 22643 89
all 22644
imp 22645 89
imp 123 15633
imp 22646 22647
all 22648
spec 140 127 3114
spec 22649 11482 22650
spec 22642 1013 22651
= 127 11482
imp 17924 20970
spec 125 127 3114
spec 22654 11482 22655
= 1 19789
spec 56 127 3114
refl 11482
law 22659
subst 22657 11482 127 22658 22660
mp 22653 22656 22661
mp 22631 22652 22662
= 143 142
imp 22664 89
all 22665
imp 22666 89
= 246 443
imp 22668 89
all 22669
imp 22670 89
= 246 483
imp 22672 89
all 22673
imp 22674 89
= 22636 880
imp 22676 89
all 22677
imp 22678 89
imp 20970 22679
imp 22675 22680
= 246 875
imp 22682 89
all 22683
imp 22684 89
+ 11480 1
= 22686 1763
imp 22687 89
all 22688
imp 22689 89
imp 123 22690
imp 22685 22691
all 22692
= 22686 163
imp 22694 89
all 22695
imp 22696 89
imp 123 22697
imp 666 22698
all 22699
all 22700
spec 172 51 3114
spec 22701 183 22702
spec 22693 127 22703
spec 22681 127 22704
spec 622 17 3114
mp 22671 22705 22706
spec 107 127 3114
mp 22667 22707 22708
mp 22627 22663 22709
mp 22601 22622 22710
mp 22594 22597 22711
mp 1237 3114 22712
* 1 22587
+ 22714 142
* 22715 1014
+ 22716 5
= 22589 22717
spec 22559 22715 3114
s 1247
* 22720 22555
+ 288 22721
* 1 22555
+ 22723 288
* 22724 1205
+ 22725 17
= 22722 22726
s 22102
* 12328 1028
+ 22729 5
* 22728 22730
+ 1028 22731
* 1 22730
+ 22733 1028
* 22734 12329
+ 22735 5
= 22732 22736
all 22737
s 22125
* 21545 17
+ 22740 5
* 22739 22741
+ 17 22742
* 1 22741
+ 22744 17
* 22745 21546
+ 22746 5
= 22743 22747
all 22748
all 22749
spec 1232 1013 3114
spec 22750 142 22751
spec 22738 5 22752
spec 22727 1 22753
mp 22718 22719 22754
intro 22755
mp 22561 22713 22756
intro 22757
mp 22564 3114 22758
= 22180 22569
imp 22760 89
all 22761
imp 22762 89
* 20705 1
= 22764 5
imp 22765 89
all 22766
imp 22767 89
+ 1432 5
= 22769 20742
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
imp 20741 22774
imp 22775 89
imp 22768 22776
imp 20749 22777
+ 22729 127
* 22503 22779
= 184 20751
imp 22781 89
all 22782
imp 22783 89
+ 20756 17
= 1465 22785
imp 22786 89
all 22787
imp 22788 89
imp 22789 89
imp 22784 22790
imp 22791 89
* 20751 1
= 22793 5
imp 22794 89
all 22795
imp 22796 89
+ 1465 5
= 22798 22785
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
imp 22784 22803
imp 22804 89
imp 22797 22805
imp 22792 22806
all 22807
= 184 21288
imp 22809 89
all 22810
imp 22811 89
+ 21293 17
= 1982 22813
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
imp 22812 22818
imp 22819 89
* 21288 1
= 22821 5
imp 22822 89
all 22823
imp 22824 89
+ 1982 5
= 22826 22813
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 22812 22831
imp 22832 89
imp 22825 22833
imp 22820 22834
all 22835
all 22836
= 2142 1239
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 1237 22842
imp 22843 89
+ 2142 5
= 22845 1239
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
imp 1237 22850
imp 22851 89
imp 1251 22852
imp 22844 22853
all 22854
all 22855
all 22856
spec 1265 1028 3114
spec 22857 288 22858
spec 22837 5 22859
spec 22808 1 22860
spec 22778 22780 22861
mp 1296 22862 3114
= 22180 22566
imp 22864 89
all 22865
imp 22866 89
* 1531 1287
s 22868
* 22869 142
s 22870
= 22764 22871
imp 22872 89
all 22873
imp 22874 89
* 22871 5
= 22764 22876
imp 22877 89
all 22878
imp 22879 89
imp 22875 22880
= 22793 17
imp 22882 89
all 22883
imp 22884 89
= 22793 69
imp 22886 89
all 22887
imp 22888 89
imp 22885 22889
all 22890
spec 1103 22500 3114
spec 22891 22503 22892
spec 22881 22779 22893
* 6 1287
s 22895
* 22896 1
= 22897 22871
imp 22898 89
all 22899
imp 22900 89
imp 14458 22901
spec 22902 5 3114
mp 1280 22903 3114
mp 22867 22894 22904
mp 22763 22863 22905
intro 22906
intro 22907
gen 22908
gen 22909
mp 22581 22759 22910
intro 22911
mp 22584 22590 22912
intro 22913
mp 22552 3114 22914
intro 22915
gen 22916
mp 22511 22534 22917
intro 22918
dne 22919
intro 22920
intro 22921
intro 22922
gen 22923
gen 22924
gen 22925
gen 22926
mp 1320 22498 22927
intro 22928
mp 1237 3114 3114
intro 22930
intro 22931
mp 1245 3114 22932
intro 22933
dne 22934
mp 1237 3114 22935
mp 1243 3114 3114
intro 22937
intro 22938
mp 1245 3114 22939
intro 22940
dne 22941
+ 1028 17
= 22943 22535
imp 22944 89
all 22945
imp 22946 89
= 22102 17
imp 22948 89
all 22949
+ 21551 142
= 12942 22951
imp 22952 89
all 22953
imp 22954 89
* 8 12329
+ 22956 127
= 22943 22957
spec 22953 8 3114
* 18 21546
+ 22960 142
= 11476 22961
* 5 12329
+ 22963 127
subst 4643 1028 22964 3114 5118
* 17 21546
+ 22966 142
+ 22967 1
= 22968 22961
* 21546 5
= 1 22970
refl 22102
law 22972
subst 22971 22102 17 3114 22973
subst 661 17 22102 22974 10241
+ 22967 22970
= 22976 1
+ 4632 127
+ 5139 22978
+ 5 22979
+ 7303 22980
+ 7733 22981
+ 1 22982
= 1 22961
= 22961 1
+ 5139 4632
+ 5 22986
+ 7303 22987
+ 7733 22988
+ 1 22989
+ 22990 127
* 5 5141
* 5 1028
+ 5142 4639
+ 17 22994
+ 22993 22995
+ 22992 22996
+ 5 22997
+ 22998 142
= 22999 1
+ 22989 127
+ 1 23001
+ 22997 142
+ 5 23003
= 23004 8
= 23003 1
+ 22988 127
+ 7733 23007
+ 22996 142
+ 22992 23009
+ 22992 1
= 23010 23011
= 23009 1
+ 22987 127
+ 7303 23014
+ 22995 142
+ 22993 23016
+ 22993 1
= 23017 23018
= 23016 1
+ 22986 127
+ 5 23021
+ 22994 142
+ 17 23023
= 23024 25
+ 22994 1
+ 4639 1
+ 5142 23027
= 23026 23028
* 1028 1287
* 127 23030
+ 23031 5
+ 23032 1
+ 23031 8
= 23033 23034
all 23035
spec 23 5139 3114
spec 23036 4632 23037
spec 23029 127 23038
refl 23022
law 23040
subst 23025 23021 22979 23039 23041
+ 22995 1
+ 17 23026
= 23043 23044
= 174 14141
all 23046
spec 23 5 3114
spec 23047 22986 23048
spec 23045 127 23049
subst 23020 23022 22980 23042 23050
refl 23015
law 23052
subst 23019 23014 22980 23051 23053
+ 22996 1
+ 22993 23043
= 23055 23056
+ 18891 5
+ 23058 1
+ 18891 8
= 23059 23060
all 23061
spec 23 7303 3114
spec 23062 22987 23063
spec 23057 127 23064
subst 23013 23015 22981 23054 23065
refl 23008
law 23067
subst 23012 23007 22981 23066 23068
+ 22997 1
+ 22992 23055
= 23070 23071
* 17 23030
+ 23073 5
+ 23074 1
+ 23073 8
= 23075 23076
all 23077
spec 23 7733 3114
spec 23078 22988 23079
spec 23072 127 23080
subst 23006 23008 22982 23069 23081
refl 23002
law 23083
subst 23005 23001 22982 23082 23084
+ 22998 1
+ 5 23070
= 23086 23087
spec 22 22989 13508
spec 23088 127 23089
subst 23000 23002 22983 23085 23090
= 22961 13464
= 22960 1
+ 5138 288
+ 51 23094
* 13 23095
+ 5141 1028
+ 51 23097
* 11795 23098
= 23099 1
+ 7733 7303
+ 1 23101
+ 23102 22987
+ 22992 22993
+ 5 23104
+ 23105 22995
= 23106 1
+ 23101 22987
+ 1 23108
+ 23104 22995
+ 5 23110
= 23111 8
+ 23104 1
+ 22992 23018
= 23113 23114
spec 23078 7303 23079
spec 23115 22987 23116
refl 23109
law 23118
subst 23112 23108 22989 23117 23119
+ 23105 1
+ 5 23113
= 23121 23122
spec 22 23101 13508
spec 23123 22987 23124
subst 23107 23109 22990 23120 23125
* 1 23095
* 5 23095
+ 23127 23128
* 5 23098
* 17 23098
+ 23130 23131
= 23132 1
+ 23102 23128
+ 23105 23131
= 23135 23121
= 23131 1
* 5 23094
+ 14174 23138
* 17 23097
+ 17506 23140
= 23141 1
+ 5 23138
+ 17 23140
= 23144 25
+ 5141 1
* 17 23146
+ 5142 70
= 23147 23148
* 127 8
+ 163 379
= 23150 23151
all 23152
spec 74 5 3114
spec 23153 5138 23154
spec 23149 288 23155
refl 23143
law 23157
subst 23145 23138 22986 23156 23158
+ 1 23140
= 23141 23160
spec 53 5 3114
refl 23139
law 23163
subst 23161 14174 5 23162 23164
subst 23142 23143 22987 23159 23165
* 17 246
+ 17506 70
= 23167 23168
spec 23153 51 23154
spec 23169 23094 23170
subst 23137 23139 22987 23166 23171
refl 23134
law 23173
subst 23136 23128 22987 23172 23174
+ 1 23131
= 23132 23176
= 23130 1
* 1 23094
+ 52 23179
* 5 23097
+ 14174 23181
= 23182 1
+ 1 23179
+ 5 23181
= 23185 8
* 5 23146
+ 22992 59
= 23187 23188
spec 73 5138 14183
spec 23189 288 23190
refl 23184
law 23192
subst 23186 23179 23101 23191 23193
+ 1 23181
= 23182 23195
refl 23180
law 23197
subst 23196 52 1 10056 23198
subst 23183 23184 23102 23194 23199
spec 14182 23094 14184
subst 23178 23180 23102 23200 23201
refl 23129
law 23203
subst 23177 23127 23102 23202 23204
subst 23133 23134 23103 23175 23205
* 11795 1
+ 59 70
= 23207 23208
spec 80 1 3114
spec 79 5 23210
spec 23209 23095 23211
subst 23100 23129 23103 23206 23212
subst 23100 23103 22990 23126 23213
* 13 12329
* 11795 21546
= 23216 23207
= 21546 1
+ 23094 51
+ 23097 51
= 23220 1
+ 51 288
+ 5138 23222
+ 5141 246
+ 51 23146
= 23224 23225
+ 23030 8
+ 23030 1
+ 5 23228
= 23227 23229
all 23230
spec 34 5138 3114
spec 23231 51 23232
spec 23226 288 23233
+ 5138 13212
+ 1028 51
+ 5141 23236
= 23237 23146
+ 1 1028
= 13163 23239
spec 15 288 3114
spec 23240 51 23241
refl 23235
law 23243
subst 23238 13212 23222 23242 23244
+ 23097 1
+ 5141 13163
= 23246 23247
+ 23030 5
+ 23249 1
= 23250 23227
all 23251
spec 23 5138 3114
spec 23252 288 23253
spec 23248 51 23254
subst 23221 23235 23223 23245 23255
subst 23221 23223 23095 23234 23256
s 23094
= 1 23220
+ 23094 0
s 23260
+ 23097 0
s 23262
= 23263 208
add0 23094
law 23265
refl 23261
law 23267
subst 23264 23260 23094 23266 23268
addS 23094 0
law 23270
subst 23221 23261 23258 23269 23271
refl 23219
law 23273
subst 23259 23219 23258 23272 23274
= 21546 208
= 21545 1
* 13198 288
* 23222 1028
= 23279 1
+ 288 5138
spec 23240 5138 23241
+ 10235 5138
* 51 1028
+ 23284 5141
+ 1 5141
= 23285 23286
refl 23283
law 23288
subst 23287 10235 288 10236 23289
* 23222 1
+ 55 751
= 23291 23292
spec 11496 142 11497
spec 23293 288 23294
subst 23280 23283 23281 23290 23295
subst 23280 23281 23094 23282 23296
= 21545 4637
= 875 1
= 1 13212
= 13212 1
+ 142 0
s 23302
= 12694 208
add0 142
law 23305
refl 23303
law 23307
subst 23304 23302 142 23306 23308
addS 142 0
law 23310
subst 23301 23303 483 23309 23311
refl 13210
law 23313
subst 23300 13210 483 23312 23314
subst 23299 13210 13198 13215 23315
refl 12328
law 23317
subst 23298 483 13198 23316 23318
subst 23277 23278 23094 23297 23319
refl 12329
law 23321
subst 23276 12328 23094 23320 23322
subst 23218 23258 23219 23275 23323
subst 23218 23219 23095 23257 23324
refl 23215
law 23326
subst 23217 12329 23095 23325 23327
= 22960 21551
refl 22956
law 23330
subst 23329 8 13 14280 23331
subst 23093 23215 23096 23328 23332
subst 23093 23096 22990 23214 23333
refl 22957
law 23335
subst 23092 22956 22990 23334 23336
subst 22985 22991 22983 23091 23337
subst 22984 22957 22983 23338 23336
+ 22980 23102
+ 4639 142
+ 5142 23341
+ 17 23342
+ 23343 23105
= 23344 1
+ 7303 22979
+ 7733 23346
+ 1 23347
+ 5 23348
+ 22993 23342
+ 22992 23350
+ 5 23351
+ 17 23352
= 23353 1
+ 5 23347
+ 1 23355
+ 17 23351
+ 5 23357
= 23358 8
= 23357 1
+ 5 23346
+ 7733 23361
+ 17 23350
+ 22992 23363
= 23364 23011
+ 17 23018
+ 22993 25
= 23366 23367
spec 14144 7303 14145
spec 23368 22979 23369
refl 23362
law 23371
subst 23365 23361 22981 23370 23372
+ 17 23011
+ 22992 25
= 23374 23375
spec 14144 7733 14145
spec 23376 23346 23377
subst 23360 23362 22982 23373 23378
refl 23356
law 23380
subst 23359 23355 22982 23379 23381
spec 32 23347 14146
subst 23354 23356 22983 23382 23383
+ 22979 23102
+ 5 23385
+ 23342 23105
+ 17 23387
= 23388 25
= 23387 1
+ 7303 22978
+ 7733 23391
+ 1 23392
+ 5139 23393
+ 22993 23341
+ 22992 23395
+ 5 23396
+ 5142 23397
= 23398 1
+ 5139 23392
+ 1 23400
+ 5142 23396
+ 5 23402
= 23403 8
= 23402 1
+ 5139 23391
+ 7733 23406
+ 5142 23395
+ 22992 23408
= 23409 23011
+ 5142 23018
+ 5142 1
+ 22993 23412
= 23411 23413
+ 23031 1
+ 5 23415
= 23034 23416
all 23417
spec 34 5139 3114
spec 23418 7303 23419
spec 23414 22978 23420
refl 23407
law 23422
subst 23410 23406 23346 23421 23423
+ 5142 23011
+ 22992 23412
= 23425 23426
spec 23418 7733 23419
spec 23427 23391 23428
subst 23405 23407 23347 23424 23429
refl 23401
law 23431
subst 23404 23400 23347 23430 23432
+ 5142 8
+ 5 23412
= 23434 23435
spec 23418 1 23419
spec 23436 23392 23437
subst 23399 23401 23348 23433 23438
+ 22978 23102
+ 5139 23440
+ 23341 23105
+ 5142 23442
= 23443 23412
= 23442 1
+ 7303 127
+ 7733 23446
+ 1 23447
+ 4632 23448
+ 22993 142
+ 22992 23450
+ 5 23451
+ 4639 23452
= 23453 1
+ 4632 23447
+ 1 23455
+ 4639 23451
+ 5 23457
= 23458 8
= 23457 1
+ 4632 23446
+ 7733 23461
+ 4639 23450
+ 22992 23463
= 23464 23011
+ 4639 23018
+ 22993 23027
= 23466 23467
+ 6357 8
+ 6357 1
+ 5 23470
= 23469 23471
all 23472
spec 34 4632 3114
spec 23473 7303 23474
spec 23468 127 23475
refl 23462
law 23477
subst 23465 23461 23391 23476 23478
+ 4639 23011
+ 22992 23027
= 23480 23481
spec 23473 7733 23474
spec 23482 23446 23483
subst 23460 23462 23392 23479 23484
refl 23456
law 23486
subst 23459 23455 23392 23485 23487
+ 4639 8
+ 5 23027
= 23489 23490
spec 23473 1 23474
spec 23491 23447 23492
subst 23454 23456 23393 23488 23493
+ 127 23102
+ 4632 23495
+ 142 23105
+ 4639 23497
= 23498 23027
= 23497 1
+ 127 23101
+ 1 23501
+ 142 23104
+ 5 23503
= 23504 8
= 23503 1
+ 127 7303
+ 7733 23507
+ 142 22993
+ 22992 23509
= 23510 23011
spec 13465 7303 13466
refl 23508
law 23513
subst 23511 23507 23446 23512 23514
+ 142 23011
+ 22992 143
= 23516 23517
spec 13477 7733 13478
spec 23518 7303 23519
subst 23506 23508 23447 23515 23520
refl 23502
law 23522
subst 23505 23501 23447 23521 23523
spec 13477 1 13478
spec 13205 23101 23525
subst 23500 23502 23448 23524 23526
refl 23496
law 23528
subst 23499 23495 23448 23527 23529
+ 23341 1
+ 4639 143
= 23531 23532
+ 6357 5
+ 23534 1
= 23535 23469
all 23536
spec 23 4632 3114
spec 23537 127 23538
spec 23533 23102 23539
subst 23445 23496 23449 23530 23540
subst 23445 23449 23393 23494 23541
refl 23441
law 23543
subst 23444 23440 23393 23542 23544
+ 23342 1
+ 5142 23531
= 23546 23547
spec 23036 22978 23037
spec 23548 23102 23549
subst 23390 23441 23394 23545 23550
subst 23390 23394 23348 23439 23551
refl 23386
law 23553
subst 23389 23385 23348 23552 23554
+ 23343 1
+ 17 23546
= 23556 23557
spec 23047 22979 23048
spec 23558 23102 23559
subst 23345 23386 23349 23555 23560
subst 23345 23349 22983 23384 23561
+ 22980 22102
+ 23343 22970
= 23564 23556
= 22970 1
* 23095 1
* 23098 5
= 23568 1
* 23094 1
+ 55 23570
* 23097 5
+ 994 23572
= 23573 1
+ 1 23570
+ 5 23572
= 23576 8
= 23572 1
+ 7792 751
* 5141 5
+ 23580 5175
= 23581 1
+ 7733 751
+ 22992 5175
= 23584 23011
spec 5257 1 5258
refl 23583
law 23587
subst 23585 751 7303 23586 23588
+ 1 5175
= 23581 23590
= 23580 1
* 142 7303
* 288 22993
= 23594 1
* 7203 288
spec 7766 288 7767
* 784 288
* 749 1028
= 23599 4637
spec 7758 1 7759
refl 23598
law 23602
subst 23600 784 7203 23601 23603
= 1 23599
spec 5179 1 5180
spec 7260 288 23606
subst 23605 23598 23593 23607 23603
subst 23595 23598 23596 23604 23608
subst 23595 23596 7733 23597 23609
* 288 5175
= 23611 751
refl 7793
law 23613
subst 23612 751 7303 23586 23614
spec 5294 1 5295
subst 23592 7793 23593 23615 23616
subst 23592 23593 7733 23610 23617
refl 23579
law 23619
subst 23591 7792 7733 23618 23620
subst 23582 23583 23101 23589 23621
* 23097 1
+ 5292 3013
= 23623 23624
* 23249 1
* 23030 1
+ 23627 59
= 23626 23628
all 23629
spec 80 5138 3114
spec 23630 288 23631
spec 23625 1 23632
subst 23578 23579 23101 23622 23633
refl 23575
law 23635
subst 23577 23570 23101 23634 23636
+ 1 23572
= 23573 23638
refl 23571
law 23640
subst 23639 55 1 10058 23641
subst 23574 23575 23102 23637 23642
* 23098 1
+ 55 23623
= 23644 23645
spec 11496 23094 11497
spec 23646 1 23647
subst 23569 23571 23102 23643 23648
= 22970 64
subst 23650 12329 23095 23325 22973
subst 23566 23567 23102 23649 23651
refl 23563
law 23653
subst 23565 22102 23102 23652 23654
+ 1 22970
= 22976 23656
= 22967 1
= 22967 13464
= 22966 1
= 22966 70
refl 22963
law 23662
subst 23661 12329 23095 23325 23663
subst 23660 23128 22987 23172 23664
refl 22964
law 23666
subst 23659 22963 22987 23665 23667
subst 23658 23014 22980 23051 23668
+ 22964 22102
refl 23670
law 23671
subst 23657 22964 22980 23669 23672
subst 22977 23563 23340 23655 23673
subst 22977 23340 22983 23562 23674
subst 22977 22983 22957 23339 23675
subst 22969 22102 17 22975 23676
subst 22962 22964 1028 22965 23677
mp 22958 22959 23678
intro 23679
mp 22955 3114 23680
intro 23681
gen 23682
mp 22950 3114 23683
intro 23684
dne 23685
mp 22947 3114 23686
intro 23687
gen 23688
mp 1242 22942 23689
intro 23690
dne 23691
mp 1256 22936 23692
intro 23693
intro 23694
intro 23695
gen 23696
gen 23697
gen 23698
gen 23699
gen 23700
mp 1266 22929 23701
intro 23702
* 1408 900
+ 127 23704
= 23705 1
* 1 9636
* 127 127
* 17 23708
* 1 23709
+ 17 1648
+ 5 23711
+ 23710 23712
+ 9639 23713
+ 23707 23714
+ 64 23715
* 5 900
+ 23717 127
* 23718 483
+ 23719 17
= 1 23720
= 23720 1
+ 23710 23711
+ 9639 23723
+ 23707 23724
+ 64 23725
+ 23726 5
* 5 1643
* 142 142
* 127 23729
* 5 23730
+ 127 2528
+ 23731 23732
+ 19389 23733
+ 23728 23734
+ 5120 23735
+ 23736 17
= 23737 1
+ 23725 5
+ 64 23739
+ 23735 17
+ 5120 23741
= 23742 14254
= 23741 1
+ 23724 5
+ 23707 23745
+ 23734 17
+ 23728 23747
+ 23728 1
= 23748 23749
= 23747 1
+ 23723 5
+ 9639 23752
+ 23733 17
+ 19389 23754
+ 19389 1
= 23755 23756
= 23754 1
+ 23711 5
+ 23710 23759
+ 23732 17
+ 23731 23761
+ 23731 1
= 23762 23763
= 23761 1
+ 5 1648
+ 17 23766
+ 127 25
+ 17 128
= 23768 23769
spec 13206 5 13207
spec 23770 1648 23771
+ 17 14295
+ 2528 17
+ 127 23774
= 23775 128
+ 2528 1
+ 1 2528
= 23777 23778
spec 15 1648 3114
spec 23779 5 23780
refl 23773
law 23782
subst 23776 14295 23766 23781 23783
+ 23732 1
+ 127 23777
= 23785 23786
spec 13225 1648 13226
spec 23787 5 23788
subst 23765 23773 23767 23784 23789
subst 23765 23767 23712 23772 23790
refl 23760
law 23792
subst 23764 23759 23712 23791 23793
+ 23733 1
+ 23731 23785
= 23795 23796
* 288 288
* 142 23798
* 17 23799
+ 23800 5
+ 23801 1
+ 23800 8
= 23802 23803
all 23804
spec 23 23710 3114
spec 23805 23711 23806
spec 23797 5 23807
subst 23758 23760 23713 23794 23808
refl 23753
law 23810
subst 23757 23752 23713 23809 23811
+ 23734 1
+ 19389 23795
= 23813 23814
* 17 5138
+ 23816 5
+ 23817 1
+ 23816 8
= 23818 23819
all 23820
spec 23 9639 3114
spec 23821 23723 23822
spec 23815 5 23823
subst 23751 23753 23714 23812 23824
refl 23746
law 23826
subst 23750 23745 23714 23825 23827
+ 23735 1
+ 23728 23813
= 23829 23830
* 17 2531
+ 23832 5
+ 23833 1
+ 23832 8
= 23834 23835
all 23836
spec 23 23707 3114
spec 23837 23724 23838
spec 23831 5 23839
subst 23744 23746 23715 23828 23840
refl 23740
law 23842
subst 23743 23739 23715 23841 23843
+ 23736 1
+ 5120 23829
= 23845 23846
spec 14298 23725 14299
spec 23847 5 23848
subst 23738 23740 23716 23844 23849
= 23720 42
= 23719 1
+ 9639 17
+ 64 23853
* 23854 13145
+ 19389 127
+ 5120 23856
* 23857 13198
= 23858 1
+ 64 23707
+ 23860 23724
+ 5120 23728
+ 23862 1
+ 5120 23749
= 23863 23864
spec 14298 23707 14299
spec 23865 23724 23866
* 64 13145
* 23853 13145
+ 23868 23869
* 5120 13198
* 23856 13198
+ 23871 23872
= 23873 1
+ 23860 23869
+ 23862 23872
= 23876 23863
= 23872 1
+ 9639 23710
+ 23879 23711
+ 19389 23731
+ 23881 1
+ 19389 23763
= 23882 23883
spec 23821 23710 23822
spec 23884 23711 23885
* 9639 13145
* 17 13145
+ 23887 23888
* 19389 13198
* 127 13198
+ 23890 23891
= 23892 1
+ 23879 23888
+ 23881 23891
= 23895 23882
= 23891 1
+ 17506 1648
* 127 51
+ 23899 2528
= 23900 23778
refl 23898
law 23902
subst 23901 17506 17 17507 23903
* 127 246
+ 23899 379
= 23905 23906
= 13710 13715
all 23908
spec 74 17 3114
spec 23909 51 23910
spec 23907 127 23911
subst 23897 23898 23711 23904 23912
refl 23894
law 23914
subst 23896 23888 23711 23913 23915
+ 1 23891
= 23892 23917
= 23890 1
* 9639 51
* 9639 127
+ 23920 23921
* 19389 51
* 19389 142
+ 23923 23924
= 23925 1
+ 9639 23921
+ 19389 23924
= 23928 23756
= 23924 1
* 1648 127
* 1 23931
* 2528 142
* 5 23933
= 23934 59
spec 7245 127 7246
refl 23932
law 23937
subst 23935 23931 23709 23936 23938
* 19389 1
* 5 7243
= 23940 23941
spec 85 1648 5248
spec 23942 127 23943
subst 23930 23932 23710 23939 23944
refl 23927
law 23946
subst 23929 23921 23710 23945 23947
+ 1 23924
= 23925 23949
spec 53 9639 3114
refl 23922
law 23952
subst 23950 23920 9639 23951 23953
subst 23926 23927 23879 23948 23954
* 19389 246
+ 23923 23940
= 23956 23957
* 23816 8
* 23816 5
* 23816 1
+ 23960 23961
= 23959 23962
all 23963
spec 74 9639 3114
spec 23964 51 23965
spec 23958 127 23966
subst 23919 23922 23879 23955 23967
refl 23889
law 23969
subst 23918 23887 23879 23968 23970
subst 23893 23894 23880 23916 23971
* 23856 1
+ 23940 379
= 23973 23974
* 23817 1
+ 23961 59
= 23976 23977
all 23978
spec 80 9639 3114
spec 23979 17 23980
spec 23975 13145 23981
subst 23878 23889 23880 23972 23982
subst 23878 23880 23724 23886 23983
refl 23875
law 23985
subst 23877 23869 23724 23984 23986
+ 1 23872
= 23873 23988
= 23871 1
* 64 51
* 64 127
+ 23991 23992
* 5120 51
* 5120 142
+ 23994 23995
= 23996 1
+ 64 23992
+ 5120 23995
= 23999 14254
spec 5343 127 5344
refl 23998
law 24002
subst 24000 23992 23707 24001 24003
+ 1 23995
= 23996 24005
spec 53 64 3114
refl 23993
law 24008
subst 24006 23991 64 24007 24009
subst 23997 23998 23860 24004 24010
* 5120 246
+ 23994 5341
= 24012 24013
* 1648 8
* 1648 5
+ 24016 9151
= 24015 24017
all 24018
spec 74 64 3114
spec 24019 51 24020
spec 24014 127 24021
subst 23990 23993 23860 24011 24022
refl 23870
law 24024
subst 23989 23868 23860 24023 24025
subst 23874 23875 23861 23987 24026
* 23857 1
+ 5341 23973
= 24028 24029
* 14295 1
+ 9151 59
= 24031 24032
all 24033
spec 80 64 3114
spec 24034 23853 24035
spec 24030 13145 24036
subst 23859 23870 23861 24027 24037
subst 23859 23861 23726 23867 24038
* 23854 443
* 23857 483
= 24041 24028
= 483 1
= 1 13210
= 13210 1
= 23303 208
add0 127
law 24047
refl 13177
law 24049
subst 24046 12834 127 24048 24050
addS 127 0
law 24052
subst 24045 13177 443 24051 24053
refl 13174
law 24055
subst 24044 13174 443 24054 24056
subst 24043 13174 13145 13502 24057
refl 24040
law 24059
subst 24042 443 13145 24058 24060
* 1 483
= 23719 24062
= 23718 1
+ 64 9639
+ 24065 17
+ 5120 19389
+ 24067 1
+ 5120 23756
= 24068 24069
spec 14298 9639 14299
spec 24070 17 24071
= 23718 11476
= 23717 1
* 1 23766
* 5 25
+ 5120 59
= 24076 24077
spec 73 5 14183
spec 24078 1648 24079
= 23717 59
= 900 1
= 900 42
refl 1222
law 24084
subst 24083 847 1648 7227 24085
subst 24082 14295 23766 23781 24086
refl 1225
law 24088
subst 24081 1222 23766 24087 24089
subst 24074 24075 24065 24080 24090
refl 1226
law 24092
subst 24073 1225 24065 24091 24093
subst 24064 24066 23854 24072 24094
refl 1227
law 24096
subst 24063 1226 23854 24095 24097
subst 23852 24040 23855 24061 24098
subst 23852 23855 23726 24039 24099
refl 1228
law 24101
subst 23851 1227 23726 24100 24102
subst 23722 23727 23716 23850 24103
subst 23721 1228 23716 24104 24102
+ 23710 23766
+ 9639 24106
+ 23707 24107
+ 64 24108
+ 17 24109
+ 17 2528
+ 23731 24111
+ 19389 24112
+ 23728 24113
+ 5120 24114
+ 127 24115
= 24116 1
+ 17 24108
+ 64 24118
+ 127 24114
+ 5120 24120
= 24121 14254
= 24120 1
+ 17 24107
+ 23707 24124
+ 127 24113
+ 23728 24126
= 24127 23749
= 24126 1
+ 17 24106
+ 9639 24130
+ 127 24112
+ 19389 24132
= 24133 23756
= 24132 1
+ 23710 23767
+ 127 24111
+ 23731 24137
= 24138 23763
refl 24136
law 24140
subst 24139 23767 23712 23772 24141
+ 127 23763
+ 23731 128
= 24143 24144
spec 13206 23710 13207
spec 24145 23766 24146
subst 24135 24136 23713 24142 24147
refl 24131
law 24149
subst 24134 24130 23713 24148 24150
+ 127 23756
+ 19389 128
= 24152 24153
spec 13206 9639 13207
spec 24154 24106 24155
subst 24129 24131 23714 24151 24156
refl 24125
law 24158
subst 24128 24124 23714 24157 24159
+ 127 23749
+ 23728 128
= 24161 24162
spec 13206 23707 13207
spec 24163 24107 24164
subst 24123 24125 23715 24160 24165
refl 24119
law 24167
subst 24122 24118 23715 24166 24168
+ 127 14254
+ 5120 128
= 24170 24171
spec 13206 64 13207
spec 24172 24108 24173
subst 24117 24119 23716 24169 24174
= 23705 128
= 23704 1
+ 1 6060
+ 51 24178
* 24179 23766
+ 5 6467
+ 51 24181
* 24182 24111
= 24183 1
+ 23707 23879
+ 64 24185
+ 23766 24186
+ 23728 23881
+ 5120 24188
+ 24111 24189
= 24190 1
+ 23710 1648
+ 9639 24192
+ 23707 24193
+ 64 24194
+ 5 24195
+ 23731 2528
+ 19389 24197
+ 23728 24198
+ 5120 24199
+ 17 24200
= 24201 1
+ 5 24194
+ 64 24203
+ 17 24199
+ 5120 24205
= 24206 14254
= 24205 1
+ 5 24193
+ 23707 24209
+ 17 24198
+ 23728 24211
= 24212 23749
= 24211 1
+ 5 24192
+ 9639 24215
+ 17 24197
+ 19389 24217
= 24218 23756
+ 17 23763
+ 23731 25
= 24220 24221
spec 14144 23710 14145
spec 24222 1648 24223
refl 24216
law 24225
subst 24219 24215 24106 24224 24226
+ 17 23756
+ 19389 25
= 24228 24229
spec 14144 9639 14145
spec 24230 24192 24231
subst 24214 24216 24107 24227 24232
refl 24210
law 24234
subst 24213 24209 24107 24233 24235
+ 17 23749
+ 23728 25
= 24237 24238
spec 14144 23707 14145
spec 24239 24193 24240
subst 24208 24210 24108 24236 24241
refl 24204
law 24243
subst 24207 24203 24108 24242 24244
+ 17 14254
= 24246 14293
spec 14144 64 14145
spec 24247 24194 24248
subst 24202 24204 24109 24245 24249
+ 1648 24186
+ 5 24251
+ 2528 24189
+ 17 24253
= 24254 25
= 24253 1
+ 1648 24185
+ 64 24257
+ 2528 24188
+ 5120 24259
= 24260 14254
= 24259 1
+ 1648 23879
+ 23707 24263
+ 2528 23881
+ 23728 24265
= 24266 23749
= 24265 1
+ 1648 23710
+ 9639 24269
+ 2528 23731
+ 19389 24271
= 24272 23756
spec 23779 23710 23780
refl 24270
law 24275
subst 24273 24269 24192 24274 24276
+ 2528 23756
+ 19389 23777
= 24278 24279
+ 5138 8
+ 5138 1
+ 5 24282
= 24281 24283
all 24284
spec 34 1648 3114
spec 24285 9639 24286
spec 24280 23710 24287
subst 24268 24270 24193 24277 24288
refl 24264
law 24290
subst 24267 24263 24193 24289 24291
+ 2528 23749
+ 23728 23777
= 24293 24294
spec 24285 23707 24286
spec 24295 23879 24296
subst 24262 24264 24194 24292 24297
refl 24258
law 24299
subst 24261 24257 24194 24298 24300
+ 2528 14254
+ 5120 23777
= 24302 24303
spec 24285 64 24286
spec 24304 24185 24305
subst 24256 24258 24195 24301 24306
refl 24252
law 24308
subst 24255 24251 24195 24307 24309
+ 24111 1
+ 17 23777
= 24311 24312
spec 23047 1648 23048
spec 24313 24186 24314
subst 24191 24252 24196 24310 24315
subst 24191 24196 24109 24250 24316
* 51 23766
* 24178 23766
+ 24318 24319
* 51 24111
* 24181 24111
+ 24321 24322
= 24323 1
+ 23766 24319
+ 24111 24322
= 24326 24311
= 24322 1
+ 23707 23710
+ 24065 24329
+ 23728 23731
+ 24067 24331
= 24332 1
+ 9639 24329
+ 64 24334
+ 19389 24331
+ 5120 24336
= 24337 14254
+ 19389 23749
+ 23728 23756
= 24339 24340
+ 23816 1
+ 5 24342
= 23819 24343
all 24344
spec 34 9639 3114
spec 24345 23707 24346
spec 24341 23710 24347
refl 24335
law 24349
subst 24338 24334 24185 24348 24350
spec 24070 24329 24071
subst 24333 24335 24186 24351 24352
* 6060 23766
+ 24075 24354
* 5 24111
* 6467 24111
+ 24356 24357
= 24358 1
+ 24065 24354
+ 24067 24357
= 24361 24068
= 24357 1
* 6060 5
* 6060 1648
+ 24364 24365
* 6467 17
* 6467 2528
+ 24367 24368
= 24369 1
+ 23707 24365
+ 23728 24368
= 24372 23749
= 24368 1
* 127 1648
* 1 24375
* 142 2528
* 5 24377
= 24378 59
= 24377 1
* 847 127
* 899 142
= 24382 7203
refl 24381
law 24384
subst 24383 847 1648 7227 24385
= 1 24382
spec 7257 127 7263
subst 24387 24381 24375 24388 24385
subst 24380 24381 23931 24386 24389
subst 24380 23931 23709 23936 24390
refl 24376
law 24392
subst 24379 24375 23709 24391 24393
spec 7272 1648 7273
subst 24374 24376 23710 24394 24395
refl 24371
law 24397
subst 24373 24365 23710 24396 24398
+ 1 24368
= 24369 24400
= 24367 1
* 1 163
* 5 161
= 24404 59
refl 24403
law 24406
subst 24405 163 9636 15266 24407
spec 7272 5 7273
subst 24402 24403 23707 24408 24409
refl 24366
law 24411
subst 24401 24364 23707 24410 24412
subst 24370 24371 24329 24399 24413
* 6467 25
+ 24367 6468
= 24415 24416
* 1638 8
* 1638 5
* 1638 1
+ 24419 24420
= 24418 24421
all 24422
spec 74 6060 3114
spec 24423 5 24424
spec 24417 1648 24425
subst 24363 24366 24329 24414 24426
refl 24360
law 24428
subst 24362 24354 24329 24427 24429
+ 1 24357
= 24358 24431
refl 24355
law 24433
subst 24432 24075 24065 24080 24434
subst 24359 24360 24330 24430 24435
* 24181 1
+ 59 6468
= 24437 24438
spec 79 6060 23210
spec 24439 23766 24440
subst 24328 24355 24330 24436 24441
subst 24328 24330 24186 24353 24442
refl 24325
law 24444
subst 24327 24319 24186 24443 24445
+ 1 24322
= 24323 24447
= 24321 1
* 51 1648
+ 994 24450
* 51 2528
+ 11480 24452
= 24453 1
+ 5 24450
+ 17 24452
= 24456 25
spec 56 1648 3114
refl 24455
law 24459
subst 24457 24450 1648 24458 24460
+ 1 24452
= 24453 24462
refl 24451
law 24464
subst 24463 994 5 12457 24465
subst 24454 24455 23766 24461 24466
* 51 25
+ 11480 55
= 24468 24469
spec 14215 5 14216
spec 24470 1648 24471
subst 24449 24451 23766 24467 24472
refl 24320
law 24474
subst 24448 24318 23766 24473 24475
subst 24324 24325 24187 24446 24476
* 24182 1
+ 55 24437
= 24478 24479
spec 11496 24178 11497
spec 24480 23766 24481
subst 24184 24320 24187 24477 24482
subst 24184 24187 24109 24317 24483
* 24179 1222
* 24182 900
= 24486 24478
refl 24485
law 24488
subst 24487 1222 23766 24087 24489
* 1 900
= 23704 24491
= 1408 1
+ 24178 51
+ 24181 51
= 24495 1
+ 51 6060
+ 1 24497
spec 13495 6060 13497
+ 6060 51
+ 1 24500
+ 6467 51
+ 5 24502
= 24503 8
+ 6467 1
+ 1 6467
= 24505 24506
spec 15 6060 3114
spec 24507 51 24508
refl 24501
law 24510
subst 24504 24500 24497 24509 24511
+ 24181 1
+ 5 24505
= 24513 24514
spec 22 6060 13508
spec 24515 51 24516
subst 24496 24501 24498 24512 24517
subst 24496 24498 24179 24499 24518
s 24178
= 1 24495
+ 24178 0
s 24522
+ 24181 0
s 24524
= 24525 208
add0 24178
law 24527
refl 24523
law 24529
subst 24526 24522 24178 24528 24530
addS 24178 0
law 24532
subst 24496 24523 24520 24531 24533
refl 24494
law 24535
subst 24521 24494 24520 24534 24536
= 1408 208
= 880 1
* 13145 1
* 13198 5
= 24541 1
+ 55 379
+ 994 782
= 24544 1
+ 1 379
+ 5 782
= 24547 8
refl 24546
law 24549
subst 24548 379 6060 9651 24550
+ 1 782
= 24544 24552
refl 24543
law 24554
subst 24553 55 1 10058 24555
subst 24545 24546 24178 24551 24556
* 13198 1
+ 55 784
= 24558 24559
spec 11496 127 11497
spec 24560 1 24561
subst 24542 24543 24178 24557 24562
= 880 64
refl 628
law 24565
subst 24564 443 13145 24058 24566
subst 24539 24540 24178 24563 24567
refl 1221
law 24569
subst 24538 628 24178 24568 24570
subst 24493 24520 24494 24537 24571
subst 24493 24494 24179 24519 24572
refl 1223
law 24574
subst 24492 1221 24179 24573 24575
subst 24177 24485 24180 24490 24576
subst 24177 24180 24109 24484 24577
refl 1224
law 24579
subst 24176 1223 24109 24578 24580
subst 23706 24110 23716 24175 24581
subst 23706 23716 1228 24105 24582
gen 24583
gen 24584
gen 24585
gen 24586
mp 1233 23703 24587
intro 24588
imp 645 22507
all 24590
imp 24591 89
all 24592
imp 24593 89
imp 219 24594
all 24595
spec 24595 1 3114
spec 107 1 3114
mp 107 24597 24598
intro 24599
imp 627 22507
all 24601
imp 24602 89
all 24603
imp 24604 89
imp 366 24605
imp 24595 24606
all 24607
imp 4241 1211
all 24609
imp 24610 89
all 24611
imp 24612 89
imp 112 24613
ind 24595
s 12360
* 24616 1
* 1014 0
s 24618
= 24617 24619
imp 24620 89
all 24621
imp 24622 89
imp 4241 24623
all 24624
spec 24611 0 3114
mp 24625 24626 4269
intro 24627
intro 24628
mp 24614 24615 24629
spec 22062 5 22063
mp 117 24631 15745
mp 366 24632 3114
mp 219 3114 24633
= 7 483
imp 24635 89
all 24636
imp 24637 89
* 21546 17
s 24639
= 22517 24640
imp 24641 89
all 24642
imp 24643 89
imp 24638 24644
all 24645
imp 24646 89
all 24647
imp 24648 89
= 12215 22728
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
all 24654
= 128 127
imp 24656 89
all 24657
imp 24658 89
* 1282 5
= 24660 22739
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 846 24667
imp 22667 24668
imp 21544 24669
imp 21541 24670
imp 21114 1703
imp 250 24672
all 24673
* 1427 5
s 22764
= 24675 24676
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 366 24683
imp 21671 24684
imp 24674 24685
imp 21590 24686
all 24687
= 246 1287
imp 24689 89
all 24690
imp 24691 89
imp 1161 1503
imp 250 24693
all 24694
* 1460 5
* 20824 1
s 24697
= 24696 24698
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 366 24705
imp 984 24706
imp 24695 24707
imp 24692 24708
all 24709
all 24710
spec 1185 127 3114
spec 24711 17 24712
spec 24688 17 24713
spec 24671 5 24714
mp 958 24715 3114
mp 1164 24716 3114
spec 107 17 3114
mp 24659 24717 24718
mp 1482 24719 3114
= 7 875
imp 24721 89
all 24722
imp 24723 89
* 22869 17
s 24725
= 22897 24726
imp 24727 89
all 24728
imp 24729 89
imp 24724 24730
all 24731
imp 24732 89
all 24733
imp 24734 89
= 7 1531
imp 24736 89
all 24737
imp 24738 89
* 21815 1
* 21846 17
s 24741
= 24740 24742
imp 24743 89
all 24744
imp 24745 89
imp 24739 24746
all 24747
imp 24748 89
all 24749
imp 24750 89
* 142 24726
+ 24752 17
* 22869 24753
s 24754
= 22897 24755
imp 24756 89
all 24757
imp 24758 89
imp 24724 24759
all 24760
* 17 22728
+ 24762 1
spec 24749 24763 3114
* 1460 1
= 24765 5
imp 24766 89
all 24767
imp 24768 89
s 22970
* 22566 24770
* 127 24770
+ 24772 5
* 21546 24773
s 24774
= 1 24755
* 22869 1
s 24777
* 142 24778
+ 24779 1
* 22869 24780
s 24781
* 22871 24778
= 24782 24783
* 21846 1
s 24785
* 5 24786
+ 24787 1
* 21846 24788
s 24789
* 21846 5
s 24791
* 24792 24786
= 24790 24793
all 24794
spec 1196 21546 3114
spec 24795 127 24796
spec 24784 5 24797
refl 24775
law 24799
subst 24776 24775 24771 24798 24800
* 22871 24726
= 22897 24802
imp 24803 89
all 24804
imp 24805 89
* 21846 288
s 24807
= 24765 24808
imp 24809 89
all 24810
imp 24811 89
* 24808 5
= 24765 24813
imp 24814 89
all 24815
imp 24816 89
imp 24812 24817
= 22821 17
imp 24819 89
all 24820
imp 24821 89
= 22821 69
imp 24823 89
all 24824
imp 24825 89
imp 24822 24826
all 24827
* 208 1028
s 24829
spec 1103 24830 3114
spec 24828 22566 24831
spec 24818 24770 24832
= 24740 24808
imp 24834 89
all 24835
imp 24836 89
imp 14458 24837
spec 24838 1 3114
spec 225 1 3114
spec 224 142 24840
spec 326 1 3114
spec 325 142 24842
mp 24724 24843 3114
mp 20974 24841 24844
mp 9230 24845 3114
mp 908 24839 24846
mp 22901 24833 24847
mp 24806 3114 24848
intro 24849
* 21846 127
s 24851
* 24808 24852
= 24740 24853
imp 24854 89
all 24855
imp 24856 89
subst 336 1 142 3114 9996
* 1531 1432
s 24859
* 24860 1
= 24861 5
imp 24862 89
all 24863
imp 24864 89
* 24770 22566
= 1 24802
* 22871 1
* 1 22871
= 24868 24869
spec 66 22566 3114
spec 24870 24770 24871
refl 24771
law 24873
subst 24867 24771 24866 24872 24874
* 20794 1
= 24876 24726
imp 24877 89
all 24878
imp 24879 89
= 24861 24852
imp 24881 89
all 24882
imp 24883 89
* 24852 5
= 24861 24885
imp 24886 89
all 24887
imp 24888 89
imp 24884 24889
* 1839 1465
s 24891
* 24892 1
= 24893 17
imp 24894 89
all 24895
imp 24896 89
= 24893 69
imp 24898 89
all 24899
imp 24900 89
imp 24897 24901
all 24902
spec 1103 20766 3114
spec 24903 24770 24904
spec 24890 22566 24905
* 20766 17
= 24907 24770
spec 24878 17 3114
mp 24908 24909 3114
intro 24910
mp 24880 24906 24911
subst 24865 24866 24771 24875 24912
subst 24857 142 1 24858 24913
mp 24806 3114 24914
intro 24915
mp 9230 24850 24916
intro 24917
dne 24918
subst 24769 24771 24775 24801 24919
intro 24920
gen 24921
mp 24761 24764 24922
intro 24923
mp 24751 3114 24924
intro 24925
gen 24926
mp 24652 3114 24927
intro 24928
dne 24929
mp 24735 3114 24930
intro 24931
gen 24932
mp 24655 24720 24933
intro 24934
dne 24935
mp 24649 3114 24936
intro 24937
gen 24938
mp 24593 24634 24939
intro 24940
dne 24941
intro 24942
intro 24943
gen 24944
mp 24608 24630 24945
mp 24596 24600 24946
intro 24947
intro 24948
gen 24949
gen 24950
mp 1220 24589 24951
intro 24952
* 17 14845
+ 24954 5
* 127 24955
s 24956
= 24957 1
* 5 519
* 1 24959
+ 9485 5120
+ 24960 24961
+ 51 24962
s 847
* 24964 14845
= 1 24965
= 24965 1
+ 51 5120
* 24968 14847
+ 51 1648
* 24970 15284
= 24971 1
+ 24960 5120
+ 14847 24973
* 5 23709
+ 24975 1648
+ 15284 24976
= 24977 1
+ 9485 24973
+ 51 24979
+ 9636 24976
+ 51 24981
= 24982 246
+ 24975 1
+ 9636 24984
+ 24975 14852
= 24985 24986
+ 1643 8
= 24988 15296
all 24989
spec 34 9485 3114
spec 24990 24960 24991
spec 24987 5120 24992
refl 24980
law 24994
subst 24983 24979 24962 24993 24995
+ 15284 1
= 24997 15192
spec 14157 9485 14158
spec 24998 24973 24999
subst 24978 24980 24963 24996 25000
* 51 14847
* 5120 14847
+ 25002 25003
* 51 15284
* 1648 15284
+ 25005 25006
= 25007 1
+ 14847 25003
+ 15284 25006
= 25010 24997
= 25006 1
+ 5120 24960
= 11453 11484
spec 15 5120 3114
spec 25014 24960 25015
* 5120 9485
+ 23994 25017
* 1648 51
* 1648 9636
+ 25019 25020
= 25021 1
+ 5120 25017
+ 1648 25020
= 25024 11453
= 25020 1
* 1 519
* 5 25027
* 5 23708
* 17 25029
= 25030 1
* 64 519
spec 5343 519 5344
* 59 519
* 69 23708
* 1 23708
= 25035 25036
refl 25034
law 25038
subst 25037 59 64 9953 25039
= 1 25035
spec 5218 1 5219
spec 84 519 25042
subst 25041 25034 25028 25043 25039
subst 25031 25034 25032 25040 25044
subst 25031 25032 24960 25033 25045
* 17 9485
* 5 25047
* 127 9636
* 17 25049
= 25050 70
= 25049 1
* 9485 17
spec 19317 17 19318
* 70 17
* 163 127
= 25056 6060
refl 25055
law 25058
subst 25057 70 9485 14857 25059
= 1 25056
spec 5217 17 19327
subst 25061 25055 25047 25062 25059
subst 25052 25055 25053 25060 25063
subst 25052 25053 25027 25054 25064
refl 25048
law 25066
subst 25051 25047 25027 25065 25067
spec 9153 9485 9154
subst 25026 25048 25028 25068 25069
subst 25026 25028 24960 25046 25070
refl 25023
law 25072
subst 25025 25017 24960 25071 25073
+ 1 25020
= 25021 25075
spec 53 5120 3114
refl 25018
law 25078
subst 25076 23994 5120 25077 25079
subst 25022 25023 25013 25074 25080
* 1648 246
+ 25019 9151
= 25082 25083
* 2528 8
+ 19309 7243
= 25085 25086
all 25087
spec 74 5120 3114
spec 25088 51 25089
spec 25084 9485 25090
subst 25012 25018 25013 25081 25091
subst 25012 25013 24973 25016 25092
refl 25009
law 25094
subst 25011 25003 24973 25093 25095
+ 1 25006
= 25007 25097
= 25005 1
* 51 9485
+ 399 25100
* 51 9636
+ 399 25102
= 25103 1
+ 51 25100
+ 51 25102
= 25106 246
spec 56 9485 3114
refl 25105
law 25109
subst 25107 25100 9485 25108 25110
+ 1 25102
= 25103 25112
refl 25101
law 25114
subst 25113 399 51 14204 25115
subst 25104 25105 14847 25111 25116
spec 14211 9485 14217
subst 25099 25101 14847 25117 25118
refl 25004
law 25120
subst 25098 25002 14847 25119 25121
subst 25008 25009 24974 25096 25122
* 24970 1
+ 55 9151
= 25124 25125
spec 11496 5120 11497
spec 25126 14847 25127
subst 24972 25004 24974 25123 25128
subst 24972 24974 24963 25001 25129
* 24968 1187
* 24970 14845
= 25132 25124
refl 25131
law 25134
subst 25133 1187 14847 14888 25135
* 1 14845
= 24965 25137
= 24964 1
+ 5120 51
spec 25014 51 25015
s 5120
+ 1648 51
= 1 25143
= 25143 1
+ 5120 0
s 25146
+ 1648 0
s 25148
= 25149 208
add0 5120
law 25151
refl 25147
law 25153
subst 25150 25146 5120 25152 25154
addS 5120 0
law 25156
subst 25145 25147 25142 25155 25157
refl 25140
law 25159
subst 25144 25140 25142 25158 25160
= 24964 208
refl 1192
law 25163
subst 25162 69 5120 9136 25164
subst 25139 25142 25140 25161 25165
subst 25139 25140 24968 25141 25166
refl 1193
law 25168
subst 25138 1192 24968 25167 25169
subst 24967 25131 24969 25136 25170
subst 24967 24969 24963 25130 25171
subst 24966 1193 24963 25172 25169
+ 24962 51
+ 9636 1648
+ 24975 25175
+ 25176 51
= 25177 1
+ 51 24961
+ 24960 25179
+ 24975 246
+ 51 24984
= 25181 25182
* 17 23730
+ 25184 8
+ 25184 1
+ 5 25186
= 25185 25187
all 25188
spec 34 24960 3114
spec 25189 51 25190
spec 25183 24961 25191
+ 24961 51
+ 24960 25193
+ 25175 51
+ 24975 25195
= 25196 24984
= 25195 1
+ 9485 24968
= 15186 15192
spec 24990 51 24991
spec 25200 5120 25201
+ 9485 25140
+ 9636 25143
= 25204 14852
refl 25203
law 25206
subst 25205 25140 24968 25141 25207
+ 25175 1
+ 9636 11453
= 25209 25210
+ 15193 1
= 25212 24988
all 25213
spec 23 9485 3114
spec 25214 5120 25215
spec 25211 51 25216
subst 25198 25203 25199 25208 25217
subst 25198 25199 25179 25202 25218
refl 25194
law 25220
subst 25197 25193 25179 25219 25221
+ 25176 1
+ 24975 25209
= 25223 25224
+ 25184 5
+ 25226 1
= 25227 25185
all 25228
spec 23 24960 3114
spec 25229 24961 25230
spec 25225 51 25231
subst 25178 25194 25180 25222 25232
subst 25178 25180 24963 25192 25233
s 24962
= 1 25177
+ 24962 0
s 25237
+ 25176 0
s 25239
= 25240 208
add0 24962
law 25242
refl 25238
law 25244
subst 25241 25237 24962 25243 25245
addS 24962 0
law 25247
subst 25178 25238 25235 25246 25248
refl 25174
law 25250
subst 25236 25174 25235 25249 25251
= 24957 208
= 24956 1
* 1 5120
+ 25255 5
+ 1 25256
* 17 25257
* 5 1648
+ 25259 17
+ 5 25260
* 127 25261
= 25262 1
* 17 25256
+ 70 25264
* 127 25260
+ 163 25266
= 25267 1
+ 9485 25264
+ 9636 25266
= 25270 14852
= 25266 1
* 17 25255
+ 25273 69
* 127 25259
+ 25275 847
= 25276 1
+ 24960 69
+ 24975 847
= 25279 24984
refl 25278
law 25281
subst 25280 69 5120 9136 25282
+ 1 847
= 25276 25284
= 25275 1
* 17 5120
* 1 25287
* 5 24375
= 25289 59
= 24375 1
* 5120 17
spec 9153 17 9154
* 69 17
= 24381 6060
refl 25294
law 25296
subst 25295 69 5120 9136 25297
= 1 24381
spec 9164 17 9165
subst 25299 25294 25287 25300 25297
subst 25291 25294 25292 25298 25301
subst 25291 25292 24959 25293 25302
refl 25288
law 25304
subst 25290 25287 24959 25303 25305
* 9485 5120
spec 19317 5120 19318
* 70 5120
* 163 1648
= 25310 9639
refl 25309
law 25312
subst 25311 70 9485 14857 25313
= 1 25310
spec 5217 5120 19327
subst 25315 25309 25273 25316 25313
subst 25286 25309 25307 25314 25317
subst 25286 25307 25288 25308 25318
subst 25286 25288 24960 25306 25319
refl 25274
law 25321
subst 25285 25273 24960 25320 25322
subst 25277 25278 24973 25283 25323
+ 25259 1
* 127 25325
+ 25275 379
= 25326 25327
spec 23909 25255 23910
spec 25328 5 25329
subst 25272 25274 24973 25324 25330
refl 25269
law 25332
subst 25271 25264 24973 25331 25333
+ 1 25266
= 25267 25335
refl 25265
law 25337
subst 25336 70 9485 14857 25338
subst 25268 25269 24979 25334 25339
spec 23909 1 23910
spec 23152 25256 25341
subst 25263 25265 24979 25340 25342
subst 25263 24979 24962 24993 25343
= 24956 379
= 24955 1
+ 25256 1
+ 25260 5
= 25348 1
+ 25255 13
+ 25259 8
+ 5 25325
= 25351 25352
* 17 2528
+ 25354 8
+ 25354 1
+ 5 25356
= 25355 25357
all 25358
spec 34 25255 3114
spec 25359 1 25360
spec 25353 5 25361
+ 25255 8
+ 25259 18
= 25364 25325
refl 25363
law 25366
subst 25365 8 13 14280 25367
+ 25260 1
+ 25259 25
= 25369 25370
+ 25354 5
+ 25372 1
= 25373 25355
all 25374
spec 23 25255 3114
spec 25375 5 25376
spec 25371 1 25377
subst 25349 25363 25350 25368 25378
subst 25349 25350 25257 25362 25379
= 24955 13
= 24954 1
* 5 14847
* 17 15284
= 25384 1
+ 5 25255
spec 11505 25255 11506
* 5 9485
+ 14174 25388
* 17 9636
+ 17506 25390
= 25391 1
+ 5 25388
+ 17 25390
= 25394 25
= 25390 1
* 64 17
spec 5343 17 5344
* 59 17
* 69 127
= 25400 6060
refl 25399
law 25402
subst 25401 59 64 9953 25403
= 1 25400
spec 84 17 25042
subst 25405 25399 25388 25406 25403
subst 25396 25399 25397 25404 25407
subst 25396 25397 25255 25398 25408
refl 25393
law 25410
subst 25395 25388 25255 25409 25411
+ 1 25390
= 25391 25413
refl 25389
law 25415
subst 25414 14174 5 23162 25416
subst 25392 25393 25386 25412 25417
spec 23169 9485 23170
subst 25385 25389 25386 25418 25419
subst 25385 25386 25256 25387 25420
= 24954 70
refl 1188
law 25423
subst 25422 1187 14847 14888 25424
subst 25382 25383 25256 25421 25425
refl 1189
law 25427
subst 25381 1188 25256 25426 25428
subst 25346 25347 25257 25380 25429
refl 1190
law 25431
subst 25345 1189 25257 25430 25432
subst 25254 25258 24962 25344 25433
refl 1191
law 25435
subst 25253 1190 24962 25434 25436
subst 24958 25235 25174 25252 25437
subst 24958 25174 24963 25234 25438
subst 24958 24963 1193 25173 25439
gen 25440
gen 25441
gen 25442
mp 1197 24953 25443
intro 25444
* 19904 5
* 20766 1
s 25447
= 25446 25448
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
= 58 288
imp 25456 89
all 25457
spec 21543 208 3114
spec 622 1 3114
mp 622 25459 25460
= 128 142
imp 25462 89
all 25463
imp 25464 89
imp 1378 201
imp 962 25466
spec 4258 17 4259
spec 25467 127 25468
= 16231 17
spec 643 5 3114
+ 183 5
= 1 25472
= 25472 1
+ 11472 5
= 25475 1
spec 14154 1 14159
subst 25476 13494 14243 14283 25477
= 25472 13
refl 7
law 25480
subst 25479 6 11470 11527 25481
subst 25474 14155 14243 25478 25482
subst 25473 7 14243 25483 25481
subst 16234 14243 7 25484 16241
subst 16234 7 17 3114 25485
mp 25470 25471 25486
intro 25487
mp 645 25469 25488
mp 25465 25489 3114
mp 846 25461 25490
* 21693 5
s 24876
= 25492 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
* 19904 1
* 19903 19903
* 19903 25502
s 25503
= 25501 25504
imp 25505 89
all 25506
= 246 19903
imp 25508 89
all 25509
imp 25510 89
spec 1149 1165 3114
= 246 880
imp 25513 89
all 25514
imp 25515 89
imp 250 25516
imp 22675 25517
spec 1095 183 3114
spec 25518 288 25519
mp 22671 25520 22706
mp 21590 25521 3114
mp 25511 25512 25522
* 875 1432
s 25524
* 25525 5
s 24861
= 25526 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
* 483 17
* 483 21692
* 25535 25536
+ 25537 5
* 21693 25538
= 25539 25493
imp 25540 89
all 25541
imp 25542 89
* 443 19903
* 6318 25544
+ 25545 1
spec 25532 25546 3114
* 19904 25546
* 20766 25545
s 25549
= 25548 25550
spec 25541 25545 3114
= 25539 1
* 19904 25545
+ 25554 25501
* 21693 25537
+ 25556 25492
= 25557 1
+ 25554 25504
* 21692 21692
* 21692 25560
s 25561
+ 25556 25562
= 25563 1
* 1281 25545
s 25565
+ 25554 25566
* 20704 25537
s 25568
+ 25556 25569
= 25570 1
+ 19904 1281
* 25572 25545
s 25573
+ 21693 20704
* 25575 25537
s 25576
* 1 25537
s 25578
= 25577 25579
= 1 20794
= 20794 1
+ 443 183
* 25583 1028
s 25584
+ 483 443
* 25586 1287
s 25587
= 25588 1
+ 19903 1281
s 25590
= 1 25575
+ 21693 1
+ 21692 1
s 25594
= 25593 25595
spec 11 19903 3114
spec 25596 1281 25597
refl 25572
law 25599
subst 25592 25572 25591 25598 25600
= 25588 208
* 25586 1
+ 883 628
= 25603 25604
+ 875 5
* 25606 1
+ 22285 59
= 25607 25608
all 25609
spec 80 443 3114
spec 25610 183 25611
spec 25605 1028 25612
refl 25585
law 25614
subst 25602 25584 25590 25613 25615
subst 25589 25591 25572 25601 25616
s 8164
= 20794 25618
+ 443 17
s 25620
= 1 25586
addS 443 17
law 25623
refl 25583
law 25625
subst 25622 25583 25621 25624 25626
= 875 208
+ 483 127
= 1 25629
refl 25620
law 25631
subst 25630 25620 142 3114 25632
refl 483
law 25634
subst 25628 142 25620 25633 25635
subst 23299 25621 25583 25627 25636
refl 20766
law 25638
subst 25619 483 25583 25637 25639
subst 25582 25585 25572 25617 25640
subst 25581 20766 25572 25641 25639
refl 25574
law 25643
subst 25580 25572 20766 25642 25644
+ 25554 25565
s 25646
+ 25556 25568
s 25648
= 25649 208
= 1 25576
* 25575 1
* 21693 1
* 20704 1
+ 25653 25654
= 25652 25655
+ 25525 5
* 25657 1
* 25525 1
+ 25659 59
= 25658 25660
all 25661
spec 80 19904 3114
spec 25662 1281 25663
spec 25656 25545 25664
refl 25573
law 25666
subst 25651 25573 25646 25665 25667
refl 25647
law 25669
subst 25650 25646 25573 25668 25670
addS 25554 25565
law 25672
subst 25571 25647 25574 25671 25673
subst 25571 25574 25550 25645 25674
+ 25556 208
= 25563 25676
= 1 25568
= 25568 1
* 183 6318
* 1028 25544
* 25680 25681
* 1287 25536
* 1 25683
= 25684 25561
* 443 25535
= 1 25686
= 25686 1
* 183 5
* 443 25689
* 443 17
* 483 25691
= 25692 883
refl 25690
law 25694
subst 25693 25689 1028 3114 25695
+ 25259 9636
+ 5120 25697
+ 5 25698
= 1 25692
= 25692 1
* 13145 14126
* 13198 23711
= 25703 1
+ 14126 25697
+ 23711 1
+ 17 11453
= 25706 25707
spec 23047 5120 23048
spec 25708 25697 25709
* 51 14126
* 127 14126
+ 25711 25712
* 51 23711
* 142 23711
+ 25714 25715
= 25716 1
+ 14126 25712
+ 23711 25715
= 25719 25706
= 25715 1
+ 9636 25259
spec 15198 25259 15199
* 127 5120
+ 163 25724
* 142 1648
+ 161 25726
= 25727 1
+ 9636 25724
+ 1643 25726
= 25730 15196
= 25726 1
* 5 847
* 17 899
= 25734 70
refl 25733
law 25736
subst 25735 847 1648 7227 25737
* 9636 17
spec 19398 17 19399
* 163 17
* 161 127
= 25742 6060
refl 25741
law 25744
subst 25743 163 9636 15266 25745
= 1 25742
spec 19407 17 19408
subst 25747 25741 25724 25748 25745
subst 25732 25741 25739 25746 25749
subst 25732 25739 25733 25740 25750
subst 25732 25733 25259 25738 25751
refl 25729
law 25753
subst 25731 25724 25259 25752 25754
+ 1 25726
= 25727 25756
refl 25725
law 25758
subst 25757 163 9636 15266 25759
subst 25728 25729 25722 25755 25760
* 142 25
+ 161 784
= 25762 25763
* 288 8
+ 749 751
= 25765 25766
all 25767
spec 74 127 3114
spec 25768 5 25769
spec 25764 5120 25770
subst 25721 25725 25722 25761 25771
subst 25721 25722 25697 25723 25772
refl 25718
law 25774
subst 25720 25712 25697 25773 25775
+ 1 25715
= 25716 25777
= 25714 1
* 51 5120
+ 994 25780
+ 11480 24450
= 25782 1
+ 5 25780
+ 17 24450
= 25785 25
spec 56 5120 3114
refl 25784
law 25788
subst 25786 25780 5120 25787 25789
+ 1 24450
= 25782 25791
refl 25781
law 25793
subst 25792 994 5 12457 25794
subst 25783 25784 14126 25790 25795
spec 24470 5120 24471
subst 25779 25781 14126 25796 25797
refl 25713
law 25799
subst 25778 25711 14126 25798 25800
subst 25717 25718 25705 25776 25801
spec 24560 14126 24561
subst 25704 25713 25705 25802 25803
subst 25704 25705 25699 25710 25804
* 13145 25689
* 13198 25691
= 25807 24558
= 25691 1
* 11472 5
* 13145 17
= 25811 1
+ 994 69
+ 11480 847
= 25814 1
+ 5 69
+ 17 847
= 25817 25
refl 25816
law 25819
subst 25818 69 5120 9136 25820
= 25814 25284
refl 25813
law 25823
subst 25822 994 5 12457 25824
subst 25815 25816 14126 25821 25825
= 24540 24543
spec 11496 17 11497
spec 25827 5 25828
subst 25812 25813 14126 25826 25829
= 25691 9485
refl 25689
law 25832
subst 25831 183 11472 13188 25833
subst 25809 25810 14126 25830 25834
refl 25806
law 25836
subst 25808 25689 14126 25835 25837
* 1 25691
= 25692 25839
subst 25840 443 13145 24058 25695
subst 25701 25806 25702 25838 25841
subst 25701 25702 25699 25805 25842
subst 25700 25690 25699 25843 25695
+ 5 9636
* 11472 25845
+ 17 1643
* 13145 25847
= 25848 1
+ 5120 25259
+ 25845 25850
+ 1648 25354
+ 25847 25852
= 25853 1
+ 9636 25850
+ 5 25855
+ 1643 25852
+ 17 25857
= 25858 25
= 25857 1
+ 5120 25722
+ 1643 25354
+ 1648 25862
= 25863 11453
refl 25861
law 25865
subst 25864 25722 25697 25723 25866
+ 1643 11453
+ 1648 15196
= 25868 25869
spec 15211 5120 15212
spec 25870 25259 25871
subst 25860 25861 25698 25867 25872
refl 25856
law 25874
subst 25859 25855 25698 25873 25875
+ 25847 1
+ 17 15196
= 25877 25878
spec 23047 9636 23048
spec 25879 25850 25880
subst 25854 25856 25699 25876 25881
* 51 25845
* 17 25845
+ 25883 25884
* 51 25847
* 127 25847
+ 25886 25887
= 25888 1
+ 25845 25884
+ 25847 25887
= 25891 25877
= 25887 1
+ 69 25390
* 127 1643
+ 847 25895
= 25896 1
+ 5120 25390
+ 1648 25895
= 25899 11453
= 25895 1
* 5120 127
spec 9153 127 9154
* 847 142
= 25904 7203
refl 25400
law 25906
subst 25905 69 5120 9136 25907
= 1 25904
spec 9164 127 9165
subst 25909 25400 25390 25910 25907
subst 25901 25400 25902 25908 25911
subst 25901 25902 25259 25903 25912
refl 25898
law 25914
subst 25900 25390 25259 25913 25915
+ 1 25895
= 25896 25917
refl 25894
law 25919
subst 25918 69 5120 9136 25920
subst 25897 25898 25850 25916 25921
* 127 25
+ 847 379
= 25923 25924
spec 23909 5 23910
spec 25925 9636 25926
subst 25893 25894 25850 25922 25927
refl 25890
law 25929
subst 25892 25884 25850 25928 25930
+ 1 25887
= 25888 25932
= 25886 1
+ 994 25102
* 51 1643
+ 11480 25936
= 25937 1
+ 5 25102
+ 17 25936
= 25940 25
spec 56 9636 3114
refl 25939
law 25943
subst 25941 25102 9636 25942 25944
+ 1 25936
= 25937 25946
refl 25935
law 25948
subst 25947 994 5 12457 25949
subst 25938 25939 25845 25945 25950
spec 24470 9636 24471
subst 25934 25935 25845 25951 25952
refl 25885
law 25954
subst 25933 25883 25845 25953 25955
subst 25889 25890 25851 25931 25956
spec 25827 25845 25828
subst 25849 25885 25851 25957 25958
subst 25849 25851 25699 25882 25959
* 11472 6318
* 13145 25535
= 25962 24540
= 25535 1
* 13145 5
* 13198 17
= 25966 1
+ 994 163
+ 11480 161
= 25969 1
+ 5 163
+ 17 161
= 25972 25
refl 25971
law 25974
subst 25973 163 9636 15266 25975
+ 1 161
= 25969 25977
refl 25968
law 25979
subst 25978 994 5 12457 25980
subst 25970 25971 25845 25976 25981
spec 24560 5 24561
subst 25967 25968 25845 25982 25983
= 25535 9485
refl 6318
law 25986
subst 25985 443 13145 24058 25987
subst 25964 25965 25845 25984 25988
refl 25961
law 25990
subst 25963 6318 25845 25989 25991
* 1 25535
= 25686 25993
refl 25680
law 25995
subst 25994 183 11472 13188 25996
subst 25688 25961 25846 25992 25997
subst 25688 25846 25699 25960 25998
subst 25688 25699 25690 25844 25999
subst 25688 25690 19903 25696 26000
subst 25687 25680 19903 26001 25996
* 21692 1
= 26003 25561
= 1 25683
= 25683 1
* 1028 443
* 26007 19903
* 1287 483
* 26009 21692
* 1 21692
= 26010 26011
spec 16100 443 16101
refl 26008
law 26014
subst 26012 26007 19903 26013 26015
= 1 26010
* 26009 1
* 1287 883
= 26018 26019
* 1432 5
* 26021 1
* 1432 59
= 26022 26023
all 26024
spec 86 1028 3114
spec 26025 443 26026
spec 26020 19903 26027
subst 26017 26008 25681 26028 26015
subst 26006 26008 25502 26016 26029
refl 25681
law 26031
subst 26005 25681 25502 26030 26032
refl 25503
law 26034
subst 26004 25502 25681 26033 26035
subst 25685 19903 25680 26002 26036
* 25535 1
* 20704 26038
* 25686 3031
= 26039 26040
* 20750 59
* 880 3398
= 26042 26043
all 26044
* 18056 59
* 1763 70
= 26046 26047
all 26048
all 26049
spec 1156 183 3114
spec 26050 1028 26051
spec 26045 6318 26052
spec 26041 25544 26053
subst 25679 25682 25503 26037 26054
refl 25565
law 26056
subst 25678 25565 25503 26055 26057
refl 25559
law 26059
subst 25677 25503 25565 26058 26060
subst 25564 25567 25550 25675 26061
+ 25556 1
= 25557 26063
refl 25555
law 26065
subst 26064 25501 25504 3114 26066
subst 25558 25559 25550 26062 26067
+ 25537 1
* 21693 26069
+ 25556 25653
= 26070 26071
* 25525 8
+ 25526 25659
= 26073 26074
all 26075
spec 74 19904 3114
spec 26076 25545 26077
spec 26072 1 26078
subst 25553 25555 25550 26068 26079
mp 25551 25552 26080
intro 26081
mp 25543 25547 26082
intro 26083
mp 25534 3114 26084
intro 26085
gen 26086
mp 25507 25523 26087
intro 26088
dne 26089
mp 25500 3114 26090
intro 26091
gen 26092
mp 25458 25491 26093
intro 26094
dne 26095
mp 25455 3114 26096
intro 26097
gen 26098
mp 365 3114 26099
intro 26100
dne 26101
intro 26102
intro 26103
intro 26104
intro 26105
gen 26106
gen 26107
gen 26108
gen 26109
mp 1186 25445 26110
intro 26111
* 899 69
= 26113 1
* 127 83
* 127 69
* 142 26116
= 26117 1
* 127 5342
* 161 163
= 1 26120
spec 19407 70 19408
refl 1152
law 26123
subst 26121 1152 26119 26122 26124
= 26117 784
= 26116 1
* 17 163
= 1 26128
= 26128 1
= 26128 70
refl 5342
law 26132
subst 26131 70 9485 14857 26133
subst 26130 25388 25255 25409 26134
subst 26129 5342 25255 26135 26133
* 17 64
= 25724 1
* 1 69
= 25733 59
refl 26139
law 26141
subst 26140 69 5120 9136 26142
* 9485 5
spec 19317 5 19318
* 70 5
= 25741 9485
refl 26146
law 26148
subst 26147 70 9485 14857 26149
= 1 25741
spec 5217 5 19327
subst 26151 26146 26137 26152 26149
subst 26138 26146 26144 26150 26153
subst 26138 26144 26139 26145 26154
subst 26138 26139 25255 26143 26155
= 26116 379
refl 83
law 26158
subst 26157 59 64 9953 26159
subst 26127 26137 25255 26156 26160
subst 26127 25255 5342 26136 26161
refl 26115
law 26163
subst 26126 83 5342 26162 26164
subst 26118 26119 1152 26125 26165
spec 7257 59 7263
subst 26114 26115 1152 26166 26167
gen 26168
gen 26169
gen 26170
gen 26171
mp 1157 26112 26172
intro 26173
spec 617 1 3114
mp 250 26175 3114
* 183 1
* 17 519
s 26178
= 26177 26179
imp 26180 89
all 26181
imp 26182 89
s 59
* 6 26184
= 26185 1144
spec 26181 26184 3114
s 64
* 208 26188
* 1 1
* 1 26190
s 26191
= 26189 26192
subst 560 5 208 3114 10028
* 6 5
s 26195
* 1036 26196
= 26197 1
+ 26190 26191
+ 26190 26199
+ 26190 26200
+ 1 26201
+ 1 26202
+ 1 26203
+ 51 26204
+ 51 26205
* 208 208
* 208 26207
s 26208
* 6 417
s 26210
= 1 26211
= 26211 1
+ 26205 51
+ 414 1143
+ 414 26215
+ 414 26216
+ 5 26217
+ 5 26218
+ 5 26219
+ 51 26220
+ 26221 51
= 26222 1
+ 26204 51
+ 51 26224
+ 26220 51
+ 51 26226
= 26227 246
= 26226 1
+ 51 26203
+ 1 26230
spec 13495 26203 13497
+ 26203 51
+ 1 26233
+ 26219 51
+ 5 26235
= 26236 8
= 26235 1
+ 51 26202
+ 1 26239
spec 13495 26202 13497
+ 26202 51
+ 1 26242
+ 26218 51
+ 5 26244
= 26245 8
= 26244 1
+ 51 26201
+ 1 26248
spec 13495 26201 13497
+ 26201 51
+ 1 26251
+ 26217 51
+ 5 26253
= 26254 8
= 26253 1
+ 51 26200
+ 26190 26257
+ 414 246
+ 51 423
= 26259 26260
+ 519 8
+ 5 520
= 26262 26263
all 26264
spec 34 26190 3114
spec 26265 51 26266
spec 26261 26200 26267
+ 26200 51
+ 26190 26269
+ 26216 51
+ 414 26271
= 26272 423
= 26271 1
+ 51 26199
+ 26190 26275
spec 26261 26199 26267
+ 26199 51
+ 26190 26278
+ 26215 51
+ 414 26280
= 26281 423
= 26280 1
+ 51 26191
+ 26190 26284
spec 26261 26191 26267
+ 26191 51
+ 26190 26287
+ 1143 51
+ 414 26289
= 26290 423
+ 1143 1
+ 1 1143
= 26292 26293
spec 15 26191 3114
spec 26294 51 26295
refl 26288
law 26297
subst 26291 26287 26284 26296 26298
+ 26215 1
+ 414 26292
= 26300 26301
+ 519 5
+ 26303 1
= 26304 26262
all 26305
spec 23 26190 3114
spec 26306 26191 26307
spec 26302 51 26308
subst 26283 26288 26285 26299 26309
subst 26283 26285 26275 26286 26310
refl 26279
law 26312
subst 26282 26278 26275 26311 26313
+ 26216 1
+ 414 26300
= 26315 26316
spec 26306 26199 26307
spec 26317 51 26318
subst 26274 26279 26276 26314 26319
subst 26274 26276 26257 26277 26320
refl 26270
law 26322
subst 26273 26269 26257 26321 26323
+ 26217 1
+ 414 26315
= 26325 26326
spec 26306 26200 26307
spec 26327 51 26328
subst 26256 26270 26258 26324 26329
subst 26256 26258 26248 26268 26330
refl 26252
law 26332
subst 26255 26251 26248 26331 26333
+ 26218 1
+ 5 26325
= 26335 26336
spec 22 26201 13508
spec 26337 51 26338
subst 26247 26252 26249 26334 26339
subst 26247 26249 26239 26250 26340
refl 26243
law 26342
subst 26246 26242 26239 26341 26343
+ 26219 1
+ 5 26335
= 26345 26346
spec 22 26202 13508
spec 26347 51 26348
subst 26238 26243 26240 26344 26349
subst 26238 26240 26230 26241 26350
refl 26234
law 26352
subst 26237 26233 26230 26351 26353
+ 26220 1
+ 5 26345
= 26355 26356
spec 22 26203 13508
spec 26357 51 26358
subst 26229 26234 26231 26354 26359
subst 26229 26231 26205 26232 26360
refl 26225
law 26362
subst 26228 26224 26205 26361 26363
+ 26221 1
+ 51 26355
= 26365 26366
spec 14157 26204 14158
spec 26367 51 26368
subst 26223 26225 26206 26364 26369
s 26205
= 1 26222
+ 26205 0
s 26373
+ 26221 0
s 26375
= 26376 208
add0 26205
law 26378
refl 26374
law 26380
subst 26377 26373 26205 26379 26381
addS 26205 0
law 26383
subst 26223 26374 26371 26382 26384
refl 26214
law 26386
subst 26372 26214 26371 26385 26387
= 26211 208
= 26210 1
+ 1 26190
+ 1 26391
+ 51 26392
* 246 26393
+ 5 414
+ 5 26395
+ 51 26396
* 11470 26397
= 26398 1
+ 1 26200
+ 26393 26400
+ 5 26216
+ 26397 26402
= 26403 1
+ 26392 26400
+ 51 26405
+ 26396 26402
+ 51 26407
= 26408 246
= 26407 1
+ 26391 26400
+ 1 26411
+ 26395 26402
+ 5 26413
= 26414 8
= 26413 1
+ 26190 26400
+ 1 26417
+ 414 26402
+ 5 26419
= 26420 8
+ 414 8
+ 5 423
= 26422 26423
spec 26265 1 26266
spec 26424 26200 26425
refl 26418
law 26427
subst 26421 26417 26202 26426 26428
+ 26395 1
= 26430 26423
spec 22 26190 13508
spec 26431 26400 26432
subst 26416 26418 26203 26429 26433
refl 26412
law 26435
subst 26415 26411 26203 26434 26436
+ 26396 1
+ 5 26430
= 26438 26439
spec 22 26391 13508
spec 26440 26400 26441
subst 26410 26412 26204 26437 26442
refl 26406
law 26444
subst 26409 26405 26204 26443 26445
+ 26397 1
+ 51 26438
= 26447 26448
spec 14157 26392 14158
spec 26449 26400 26450
subst 26404 26406 26205 26446 26451
* 51 26393
* 1 26393
+ 26453 26454
* 51 26397
* 5 26397
+ 26456 26457
= 26458 1
+ 26393 26454
+ 26397 26457
= 26461 26447
= 26457 1
* 1 26392
+ 52 26464
* 5 26396
+ 14174 26466
= 26467 1
+ 1 26464
+ 5 26466
= 26470 8
= 26466 1
* 1 26391
+ 26190 26473
* 5 26395
+ 414 26475
= 26476 423
* 5 8
+ 414 59
= 26478 26479
spec 73 1 14183
spec 26480 26190 26481
refl 26474
law 26483
subst 26477 26473 26199 26482 26484
spec 26480 26391 26481
subst 26472 26474 26200 26485 26486
refl 26469
law 26488
subst 26471 26464 26200 26487 26489
+ 1 26466
= 26467 26491
refl 26465
law 26493
subst 26492 52 1 10056 26494
subst 26468 26469 26400 26490 26495
spec 14182 26392 14184
subst 26463 26465 26400 26496 26497
refl 26460
law 26499
subst 26462 26454 26400 26498 26500
+ 1 26457
= 26458 26502
= 26456 1
* 51 26392
+ 399 26505
* 51 26396
+ 399 26507
= 26508 1
+ 51 26505
+ 51 26507
= 26511 246
= 26507 1
* 51 26391
+ 55 26514
* 51 26395
+ 994 26516
= 26517 1
+ 1 26514
+ 5 26516
= 26520 8
= 26516 1
* 51 26190
+ 55 26523
* 51 414
+ 994 26525
= 26526 1
+ 1 26523
+ 5 26525
= 26529 8
spec 56 26190 3114
refl 26528
law 26532
subst 26530 26523 26190 26531 26533
+ 1 26525
= 26526 26535
refl 26524
law 26537
subst 26536 55 1 10058 26538
subst 26527 26528 26391 26534 26539
spec 14215 1 14216
spec 14214 26190 26541
subst 26522 26524 26391 26540 26542
refl 26519
law 26544
subst 26521 26514 26391 26543 26545
+ 1 26516
= 26517 26547
refl 26515
law 26549
subst 26548 55 1 10058 26550
subst 26518 26519 26392 26546 26551
spec 14214 26391 26541
subst 26513 26515 26392 26552 26553
refl 26510
law 26555
subst 26512 26505 26392 26554 26556
+ 1 26507
= 26508 26558
refl 26506
law 26560
subst 26559 399 51 14204 26561
subst 26509 26510 26393 26557 26562
spec 14211 26392 14217
subst 26504 26506 26393 26563 26564
refl 26455
law 26566
subst 26503 26453 26393 26565 26567
subst 26459 26460 26401 26501 26568
spec 11495 26393 12374
subst 26399 26455 26401 26569 26570
subst 26399 26401 26205 26452 26571
* 246 26207
* 11470 417
= 26574 11493
= 417 1
* 246 246
* 11470 11470
= 26578 1
+ 246 26391
spec 14156 26391 15234
* 1 246
+ 14209 26582
* 5 11470
+ 14162 26584
= 26585 1
+ 246 26582
+ 11470 26584
= 26588 14155
= 26584 1
+ 52 26190
+ 14174 414
+ 1 414
= 26592 26593
refl 26591
law 26595
subst 26594 52 1 10056 26596
spec 14182 1 14184
subst 26590 26591 26391 26597 26598
refl 26587
law 26600
subst 26589 26582 26391 26599 26601
+ 1 26584
= 26585 26603
= 14162 1
= 14193 1
+ 51 55
= 14196 246
refl 26607
law 26609
subst 26608 55 1 10058 26610
+ 1 994
= 14193 26612
refl 14210
law 26614
subst 26613 399 51 14204 26615
subst 26606 26607 246 26611 26616
spec 14211 1 14217
subst 26605 14210 246 26617 26618
refl 26583
law 26620
subst 26604 14209 246 26619 26621
subst 26586 26587 26580 26602 26622
spec 11495 246 12374
subst 26579 26583 26580 26623 26624
subst 26579 26580 26393 26581 26625
* 246 208
* 11470 6
= 26628 11493
refl 26627
law 26630
subst 26629 208 246 12399 26631
* 1 6
= 417 26633
refl 26207
law 26635
subst 26634 208 246 12399 26636
subst 26576 26627 26577 26632 26637
subst 26576 26577 26393 26626 26638
refl 26573
law 26640
subst 26575 26207 26393 26639 26641
* 1 417
= 26210 26643
refl 26208
law 26645
subst 26644 208 246 12399 26646
subst 26390 26573 26394 26642 26647
subst 26390 26394 26205 26572 26648
refl 26209
law 26650
subst 26389 26208 26205 26649 26651
subst 26213 26371 26214 26388 26652
subst 26213 26214 26206 26370 26653
subst 26212 26209 26206 26654 26651
+ 51 26391
* 15181 26656
+ 51 26395
* 15183 26658
= 26659 1
+ 1 26400
+ 51 26661
+ 26656 26662
+ 5 26402
+ 51 26664
+ 26658 26665
= 26666 1
+ 26391 26662
+ 51 26668
+ 26395 26665
+ 51 26670
= 26671 246
= 26670 1
+ 26190 26662
+ 1 26674
+ 414 26665
+ 5 26676
= 26677 8
= 26676 1
+ 26190 26661
+ 51 26680
+ 414 26664
+ 51 26682
= 26683 246
= 26682 1
spec 26424 26400 26425
subst 26685 26418 26203 26429 26686
refl 26681
law 26688
subst 26684 26680 26203 26687 26689
spec 26261 26661 26267
subst 26679 26681 26230 26690 26691
refl 26675
law 26693
subst 26678 26674 26230 26692 26694
spec 26431 26662 26432
subst 26673 26675 26231 26695 26696
subst 26673 26231 26205 26232 26697
refl 26669
law 26699
subst 26672 26668 26205 26698 26700
+ 26658 1
+ 51 26430
= 26702 26703
spec 14157 26391 14158
spec 26704 26662 26705
subst 26667 26669 26206 26701 26706
* 51 26656
* 246 26656
+ 26708 26709
* 51 26658
* 11470 26658
+ 26711 26712
= 26713 1
+ 26656 26709
+ 26658 26712
= 26716 26702
= 26712 1
+ 1 26199
+ 26656 26719
+ 5 26215
+ 26658 26721
= 26722 1
+ 26391 26719
+ 51 26724
+ 26395 26721
+ 51 26726
= 26727 246
= 26726 1
+ 26190 26719
+ 1 26730
+ 414 26721
+ 5 26732
= 26733 8
spec 26424 26199 26425
refl 26731
law 26736
subst 26734 26730 26400 26735 26737
spec 26431 26719 26432
subst 26729 26731 26661 26738 26739
refl 26725
law 26741
subst 26728 26724 26661 26740 26742
spec 26704 26719 26705
subst 26723 26725 26662 26743 26744
* 1 26656
+ 26708 26746
* 5 26658
+ 26711 26748
= 26749 1
+ 26656 26746
+ 26658 26748
= 26752 26702
= 26748 1
+ 52 26473
+ 14174 26475
= 26756 1
+ 1 26473
+ 5 26475
= 26759 8
refl 26758
law 26761
subst 26760 26473 26199 26482 26762
+ 1 26475
= 26756 26764
refl 26755
law 26766
subst 26765 52 1 10056 26767
subst 26757 26758 26719 26763 26768
spec 14182 26391 14184
subst 26754 26755 26719 26769 26770
refl 26751
law 26772
subst 26753 26746 26719 26771 26773
+ 1 26748
= 26749 26775
= 26711 1
+ 399 26514
+ 399 26516
= 26779 1
+ 51 26514
+ 51 26516
= 26782 246
refl 26781
law 26784
subst 26783 26514 26391 26543 26785
= 26779 26547
refl 26778
law 26788
subst 26787 399 51 14204 26789
subst 26780 26781 26656 26786 26790
spec 14211 26391 14217
subst 26777 26778 26656 26791 26792
refl 26747
law 26794
subst 26776 26708 26656 26793 26795
subst 26750 26751 26720 26774 26796
spec 11495 26656 12374
subst 26718 26747 26720 26797 26798
subst 26718 26720 26662 26745 26799
refl 26715
law 26801
subst 26717 26709 26662 26800 26802
+ 1 26712
= 26713 26804
refl 26710
law 26806
subst 26805 26708 26656 26793 26807
subst 26714 26715 26663 26803 26808
* 15183 1
+ 55 11493
= 26810 26811
spec 11496 246 11497
spec 26812 26656 26813
subst 26660 26710 26663 26809 26814
subst 26660 26663 26206 26707 26815
* 208 1
s 26817
* 15181 26818
* 15183 26196
= 26820 26810
= 26196 1
+ 26391 51
+ 26395 51
= 26824 1
+ 51 26190
+ 1 26826
spec 13495 26190 13497
+ 26190 51
+ 1 26829
+ 414 51
+ 5 26831
= 26832 8
= 423 26593
spec 15 26190 3114
spec 26834 51 26835
refl 26830
law 26837
subst 26833 26829 26826 26836 26838
spec 26431 51 26432
subst 26825 26830 26827 26839 26840
subst 26825 26827 26656 26828 26841
s 26391
= 1 26824
+ 26391 0
s 26845
+ 26395 0
s 26847
= 26848 208
add0 26391
law 26850
refl 26846
law 26852
subst 26849 26845 26391 26851 26853
addS 26391 0
law 26855
subst 26825 26846 26843 26854 26856
refl 26823
law 26858
subst 26844 26823 26843 26857 26859
= 26196 208
= 26195 1
* 246 1
* 11470 5
= 26864 1
+ 55 26190
+ 994 414
= 26867 26593
refl 26866
law 26869
subst 26868 55 1 10058 26870
spec 11495 1 12374
subst 26865 26866 26391 26871 26872
= 26195 64
refl 26817
law 26875
subst 26874 208 246 12399 26876
subst 26862 26863 26391 26873 26877
refl 26818
law 26879
subst 26861 26817 26391 26878 26880
subst 26822 26843 26823 26860 26881
subst 26822 26823 26656 26842 26882
refl 26819
law 26884
subst 26821 26818 26656 26883 26885
* 1 26196
= 26197 26887
* 15171 26818
refl 26889
law 26890
subst 26888 15171 15181 15260 26891
subst 26198 26819 26657 26886 26892
subst 26198 26657 26206 26816 26893
subst 26198 26206 26209 26655 26894
subst 26193 208 5 26194 26895
mp 26186 26187 26896
intro 26897
mp 26183 3114 26898
intro 26899
gen 26900
mp 211 26176 26901
intro 26902
dne 26903
intro 26904
gen 26905
mp 1150 26174 26906
intro 26907
imp 1131 89
all 26909
= 22082 17
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
imp 1359 26915
imp 26916 89
imp 26917 89
all 26918
imp 26919 89
spec 640 12446 3114
spec 26920 17 26921
imp 1367 89
all 26923
imp 26924 89
spec 26923 1 3114
imp 22089 1367
* 1166 1
+ 26928 5
= 26929 1028
imp 26930 89
all 26931
imp 26932 89
imp 26933 89
imp 19593 26934
imp 26935 89
imp 26936 19602
all 26937
= 1124 1287
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 1018 26943
imp 26944 89
= 1287 1020
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 1018 26950
imp 26951 89
imp 26945 26952
all 26953
all 26954
spec 1135 127 3114
spec 26955 17 26956
spec 26938 5 26957
spec 26927 1 26958
mp 1131 26959 3114
mp 1027 26926 26960
intro 26961
mp 26925 3114 26962
intro 26963
gen 26964
mp 26910 26922 26965
intro 26966
dne 26967
gen 26968
gen 26969
gen 26970
mp 1142 26908 26971
intro 26972
mp 1130 3114 22228
intro 26974
dne 26975
mp 1018 3114 26976
mp 1128 3114 3114
intro 26978
intro 26979
mp 1130 3114 26980
intro 26981
dne 26982
spec 1241 1 3114
= 288 1
= 1 22241
subst 26986 1124 142 3114 22249
subst 26985 1124 1020 22250 26987
mp 1021 26984 26988
intro 26989
mp 1243 3114 26990
intro 26991
gen 26992
mp 1127 26983 26993
intro 26994
dne 26995
mp 1024 26977 26996
intro 26997
intro 26998
gen 26999
gen 27000
gen 27001
gen 27002
mp 1136 26973 27003
intro 27004
= 8 443
imp 27006 89
all 27007
imp 27008 89
imp 27009 275
imp 250 27010
all 27011
imp 27012 1112
imp 27013 89
imp 27014 89
imp 250 27015
imp 27016 89
imp 27017 89
all 27018
imp 27019 89
imp 1120 27020
all 27021
imp 604 275
imp 250 27023
all 27024
imp 27025 215
imp 27026 89
imp 27027 89
imp 250 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
ind 1120
= 59 183
imp 27035 89
all 27036
imp 27037 89
imp 604 27038
imp 250 27039
all 27040
imp 117 89
imp 27041 27042
imp 27043 89
imp 27044 89
imp 622 27045
imp 27046 89
spec 27031 208 3114
mp 622 3114 25460
= 246 0
imp 27050 89
all 27051
imp 27052 89
spec 196 0 3114
spec 4598 1 4599
spec 4597 0 27055
mp 250 27056 3114
mp 604 27057 3114
mp 27053 27054 27058
intro 27059
dne 27060
intro 27061
intro 27062
gen 27063
mp 27041 3114 27064
mp 117 27065 15745
intro 27066
mp 27044 27049 27067
intro 27068
mp 27047 27048 27069
intro 27070
mp 27033 27034 27071
= 8 483
imp 27073 89
all 27074
imp 27075 89
imp 27076 275
imp 250 27077
all 27078
imp 1378 89
imp 27079 27080
imp 27081 89
imp 27082 89
imp 250 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
* 5 183
= 246 27089
imp 27090 89
all 27091
imp 27092 89
* 17 443
= 59 27094
imp 27095 89
all 27096
imp 27097 89
imp 27009 27098
imp 250 27099
all 27100
= 128 27089
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 27101 27106
imp 27107 89
imp 27108 89
imp 27093 27109
imp 27110 89
spec 27086 26633 3114
= 246 183
imp 27113 89
all 27114
imp 27115 89
spec 1095 1 3114
spec 1094 6 27117
mp 250 27118 3114
spec 622 5 3114
mp 27116 27119 27120
mp 27093 3114 27121
imp 11464 89
spec 17491 183 17493
imp 1161 300
imp 250 27125
spec 27126 1 3114
mp 250 27127 3114
spec 325 17 24842
spec 224 183 24840
mp 27009 27130 3114
mp 27123 27131 3114
mp 627 27129 27132
mp 1108 27128 27133
mp 275 27124 27134
mp 27098 3114 27135
intro 27136
= 64 27089
spec 27096 5 3114
= 9485 27094
subst 336 1 183 3114 9996
* 1 443
= 628 27142
spec 66 183 3114
spec 27143 5 27144
subst 27140 183 1 27141 27145
mp 27138 27139 27146
intro 27147
mp 27098 3114 27148
intro 27149
mp 27123 27137 27150
intro 27151
dne 27152
intro 27153
intro 27154
gen 27155
mp 27101 3114 27156
= 8 27089
imp 27158 89
all 27159
imp 27160 89
spec 21222 1 21223
spec 22617 26633 27162
mp 136 27163 3114
spec 256 1 3114
spec 255 6 27165
mp 27116 27166 27120
mp 27161 27164 27167
mp 27105 27157 27168
intro 27169
mp 27108 27122 27170
intro 27171
mp 27111 27112 27172
intro 27173
intro 27174
mp 136 3114 3114
intro 27176
intro 27177
mp 1113 3114 27178
intro 27179
dne 27180
mp 136 27175 27181
intro 27182
mp 1111 3114 3114
intro 27184
intro 27185
mp 1113 3114 27186
intro 27187
dne 27188
mp 1111 27183 27189
intro 27190
mp 1114 3114 3114
intro 27192
intro 27193
mp 1116 3114 27194
intro 27195
dne 27196
mp 1114 27191 27197
intro 27198
mp 1116 3114 21378
intro 27200
dne 27201
mp 250 27199 27202
intro 27203
mp 1117 27204 3114
mp 27088 3114 27205
intro 27206
gen 27207
mp 1119 3114 27208
intro 27209
dne 27210
intro 27211
gen 27212
mp 27022 27072 27213
gen 27214
mp 1122 27005 27215
intro 27216
= 784 847
imp 27218 89
all 27219
imp 27220 89
* 127 64
= 27222 69
spec 27219 64 3114
* 142 5120
= 27225 1
* 379 5
* 782 17
= 27228 9485
refl 27227
law 27230
subst 27229 379 17 3114 27231
= 1 27228
spec 7196 5 9657
subst 27233 27227 27222 27234 27231
subst 27226 27227 69 27232 27235
mp 27223 27224 27236
intro 27237
mp 27221 3114 27238
intro 27239
gen 27240
mp 382 3114 27241
intro 27242
dne 27243
intro 27244
gen 27245
gen 27246
gen 27247
mp 1104 27217 27248
intro 27249
+ 399 1
= 27251 69
imp 27252 89
all 27253
imp 27254 89
= 27251 5
imp 27256 89
all 27257
imp 27258 89
imp 27259 250
imp 403 27260
spec 4598 399 4599
spec 27261 59 27262
= 51 399
imp 16843 250
spec 125 51 3114
spec 27265 399 27266
= 1 399
refl 399
law 27269
subst 27268 399 51 14204 27270
mp 27264 27267 27271
mp 403 27263 27272
= 27251 163
imp 27274 89
all 27275
imp 27276 89
imp 250 27277
imp 666 27278
= 22686 782
imp 27280 89
all 27281
imp 27282 89
imp 123 27283
imp 958 27284
all 27285
spec 22701 5 22702
spec 27286 51 27287
spec 27279 1 27288
mp 492 27289 3114
mp 250 27290 3114
mp 27255 27273 27291
intro 27292
intro 27293
gen 27294
gen 27295
mp 1096 27250 27296
intro 27297
= 0 1001
imp 27299 89
all 27300
imp 27301 89
imp 27302 89
imp 999 27303
imp 27304 89
= 0 1046
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 1044 27310
imp 27311 89
imp 2137 27312
imp 2137 89
= 0 1060
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
imp 1059 27319
imp 27320 89
imp 27314 27321
imp 27322 89
imp 27313 27323
imp 27324 89
imp 21445 27325
imp 1012 27326
all 27327
all 27328
imp 27305 89
imp 27329 27330
imp 27331 89
imp 27332 89
imp 27305 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
spec 1085 0 3114
* 51 0
s 27340
= 246 27341
imp 27342 89
all 27343
imp 27344 89
* 1 27341
+ 27346 0
= 0 27347
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 27345 27352
imp 27353 89
* 183 0
s 27355
= 7 27356
imp 27357 89
all 27358
imp 27359 89
* 1 27356
+ 27361 5
= 0 27362
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
imp 27360 27367
imp 27368 89
* 1038 0
s 27370
= 1037 27371
imp 27372 89
all 27373
imp 27374 89
* 1 27371
+ 27376 6
= 0 27377
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
imp 27375 27382
imp 27383 89
imp 1529 27384
= 7 27371
imp 27386 89
all 27387
imp 27388 89
+ 27376 5
= 0 27390
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
imp 27389 27395
imp 27396 89
imp 1530 27397
imp 27398 89
imp 27385 27399
imp 27400 89
imp 27369 27401
imp 1012 27402
all 27403
all 27404
imp 27354 89
imp 27405 27406
imp 27407 89
imp 27408 89
imp 27354 27409
imp 27410 89
spec 27336 0 3114
+ 51 0
= 27413 27341
spec 27343 0 3114
= 27413 1
= 1 27341
= 27341 208
mul0 51
law 27419
refl 27341
law 27421
subst 27418 27340 0 27420 27422
subst 27417 27341 51 27423 27422
add0 51
law 27425
subst 27416 51 27341 27424 27426
mp 27414 27415 27427
intro 27428
mp 27345 3114 27429
* 0 27341
+ 27431 0
= 0 27432
spec 27349 0 3114
= 1 27432
= 27432 1
+ 0 0
add0 0
law 27438
= 27432 12385
= 27431 1
* 0 51
spec 49 51 3114
= 27431 48
refl 27431
law 27445
subst 27444 27341 51 27423 27446
subst 27441 27442 0 27443 27447
refl 27432
law 27449
subst 27440 27431 0 27448 27450
subst 27436 27437 0 27439 27451
subst 27435 27432 0 27452 27450
mp 27433 27434 27453
intro 27454
mp 27351 27430 27455
intro 27456
mp 27354 3114 27457
mp 27405 3114 21473
mp 27354 27459 27457
intro 27460
mp 27408 27458 27461
intro 27462
mp 27411 27412 27463
intro 27464
mp 27338 27339 27465
intro 27466
gen 27467
mp 1088 27298 27468
intro 27469
imp 292 702
all 27471
imp 27472 89
imp 275 27473
imp 27474 89
imp 27475 89
imp 296 27476
imp 27477 89
imp 27478 89
all 27479
imp 27480 89
imp 24659 27481
imp 22605 987
all 27483
spec 990 5 3114
spec 27484 5 27485
spec 27482 1 27486
mp 21409 27487 21411
gen 27488
gen 27489
mp 993 27470 27490
intro 27491
= 25 443
imp 27493 89
all 27494
imp 27495 89
imp 27496 987
all 27497
all 27498
imp 990 27499
all 27500
= 25 0
imp 27502 89
all 27503
imp 27504 89
imp 27505 987
all 27506
all 27507
ind 990
imp 300 607
all 27510
imp 27511 89
imp 92 27512
imp 27513 89
imp 27514 89
imp 275 27515
imp 27516 89
spec 985 1 3114
= 70 17
imp 27519 89
all 27520
imp 27521 89
imp 300 300
imp 275 27523
all 27524
imp 27525 89
imp 27522 27526
imp 27527 89
imp 27528 89
imp 261 27529
imp 27530 89
spec 605 5 3114
mp 27505 27532 3114
subst 560 5 0 27533 10028
spec 615 1 3114
subst 27531 0 5 27534 27535
mp 27517 27518 27536
intro 27537
intro 27538
gen 27539
gen 27540
mp 27508 27509 27541
imp 660 336
= 667 17
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
imp 645 27548
imp 27549 89
imp 666 27550
imp 27551 89
imp 27543 27552
imp 27553 89
imp 27554 89
all 27555
spec 700 1 3114
spec 699 5 27557
imp 318 89
all 27559
imp 27560 89
imp 835 89
all 27562
imp 21671 987
imp 21805 987
all 27565
spec 27566 1 3114
spec 27564 17 27567
spec 325 127 24842
= 128 483
imp 27570 89
all 27571
imp 27572 89
spec 25467 443 25468
mp 27551 3114 3114
intro 27575
intro 27576
mp 27553 3114 27577
intro 27578
dne 27579
imp 13994 89
= 2 127
imp 27582 89
all 27583
imp 27584 89
imp 4582 250
imp 112 27586
spec 225 0 3114
spec 27587 17 27588
spec 112 17 3114
mp 27585 27589 27590
refl 0
law 27592
subst 206 0 17 3114 27593
mp 660 3114 27594
intro 27595
mp 27581 27591 27596
mp 666 27580 27597
mp 645 3114 3114
intro 27599
intro 27600
mp 27549 27598 27601
intro 27602
dne 27603
mp 645 27574 27604
mp 27573 27605 3114
mp 24638 27569 27606
mp 1161 27568 27607
imp 1032 819
all 27609
imp 27610 89
imp 296 27611
imp 27612 89
imp 27613 89
imp 292 27614
imp 27615 89
imp 27616 89
all 27617
imp 27618 89
spec 27617 1 3114
= 17 127
imp 18834 27621
+ 751 127
= 27623 142
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
imp 898 27628
imp 27629 89
imp 21541 27630
imp 27631 89
imp 27622 27632
imp 27633 89
imp 1032 275
imp 296 27635
all 27636
imp 27637 89
imp 292 27638
imp 27639 89
imp 27640 89
imp 300 27641
imp 27642 89
imp 27643 27616
imp 27634 27644
= 5 142
imp 19215 27646
+ 3013 17
= 27648 288
imp 27649 89
all 27650
imp 27651 89
imp 27652 89
imp 1425 27653
imp 27654 89
imp 21590 27655
imp 27656 89
imp 27647 27657
imp 27658 89
imp 1703 275
imp 300 27660
all 27661
imp 27662 89
imp 1032 27663
imp 27664 89
imp 27665 89
imp 275 27666
imp 27667 89
imp 1703 27635
all 27669
imp 27670 89
imp 292 27671
imp 27672 89
imp 27673 89
imp 1032 27674
imp 27675 89
imp 27668 27676
imp 27659 27677
all 27678
= 1028 0
imp 27680 953
+ 3031 17
= 27682 127
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
imp 1746 27687
imp 27688 89
imp 24692 27689
imp 27690 89
imp 27681 27691
imp 27692 89
imp 300 3004
all 27694
imp 27695 89
imp 1703 27696
imp 27697 89
imp 27698 89
imp 275 27699
imp 27700 89
imp 1503 310
all 27702
imp 27703 89
imp 300 27704
imp 27705 89
imp 27706 89
imp 1703 27707
imp 27708 89
imp 27701 27709
imp 27693 27710
all 27711
all 27712
spec 979 127 3114
spec 27713 17 27714
spec 27679 5 27715
spec 27645 1 27716
mp 974 27717 3114
mp 835 27718 3114
mp 318 27620 27719
intro 27720
mp 27619 3114 27721
intro 27722
gen 27723
mp 27563 27608 27724
intro 27725
dne 27726
mp 27561 3114 27727
intro 27728
gen 27729
mp 27556 27558 27730
intro 27731
dne 27732
mp 987 3114 27733
intro 27734
subst 27531 0 5 19016 27535
mp 27517 27518 27736
intro 27737
mp 987 3114 27738
intro 27739
mp 358 27735 27740
intro 27741
dne 27742
intro 27743
gen 27744
gen 27745
intro 27746
gen 27747
mp 27501 27542 27748
mp 991 27492 27749
intro 27750
imp 292 27635
all 27752
imp 27753 89
imp 292 27754
imp 27755 89
imp 27756 89
imp 296 27757
imp 27758 89
imp 27759 27616
imp 1032 702
all 27761
imp 27762 89
imp 275 27763
imp 27764 89
imp 27765 89
imp 292 27766
imp 27767 89
imp 300 27635
all 27769
imp 27770 89
imp 292 27771
imp 27772 89
imp 27773 89
imp 275 27774
imp 27775 89
imp 27768 27776
all 27777
spec 721 17 3114
spec 27778 127 27779
spec 27760 1 27780
+ 142 751
= 760 27782
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
+ 142 5175
+ 288 3013
= 27790 27791
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 27643 27759
imp 27798 27799
+ 288 5307
+ 127 3031
= 27801 27802
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
imp 292 27660
all 27810
imp 27811 89
imp 1032 27812
imp 27813 89
imp 27814 89
imp 296 27815
imp 27816 89
imp 27817 27668
imp 27809 27818
all 27819
+ 142 26021
+ 127 3398
= 27821 27822
imp 27823 89
all 27824
imp 27825 89
imp 27826 89
all 27827
imp 27828 89
imp 296 3004
all 27830
imp 27831 89
imp 1703 27832
imp 27833 89
imp 27834 89
imp 300 27835
imp 27836 89
imp 27837 27701
imp 27829 27838
all 27839
all 27840
spec 840 127 3114
spec 27841 5 27842
spec 27820 17 27843
spec 27800 1 27844
imp 18834 661
+ 751 5
= 27847 142
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
imp 908 27852
imp 27853 89
imp 21541 27854
imp 27855 89
imp 27846 27856
imp 27857 89
+ 17 5175
= 27859 27791
imp 27860 89
all 27861
imp 27862 89
imp 27863 89
all 27864
imp 27865 89
imp 27858 27866
imp 357 2568
= 685 288
imp 27869 89
all 27870
imp 27871 89
imp 27872 89
imp 366 27873
imp 27874 89
imp 492 27875
imp 27876 89
imp 27868 27877
imp 27878 89
+ 1028 379
= 737 27880
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 27879 27887
all 27888
spec 950 17 3114
spec 27889 127 27890
spec 27867 5 27891
mp 974 27892 3114
mp 27789 27845 27893
mp 835 27894 3114
mp 827 27781 27895
intro 27896
intro 27897
gen 27898
gen 27899
gen 27900
gen 27901
mp 980 27751 27902
intro 27903
imp 660 206
+ 163 1
= 27906 142
imp 27907 89
imp 846 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 666 27913
imp 27914 89
imp 27905 27915
imp 27916 89
imp 27917 89
all 27918
= 646 288
imp 27920 89
imp 645 27921
imp 27922 89
imp 27923 89
all 27924
imp 27925 89
imp 492 27926
imp 27927 89
imp 865 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
spec 873 17 3114
spec 27933 5 27934
+ 288 784
= 783 27936
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
spec 27941 1 3114
+ 5 70
+ 127 13939
= 27945 27946
spec 942 0 3114
= 737 1
+ 163 17
= 27950 1
* 127 0
+ 142 27952
= 1 27953
= 27953 1
= 27953 143
mul0 17
law 27957
refl 27946
law 27959
subst 27956 13939 0 27958 27960
subst 27955 12834 127 24048 27961
subst 27954 27946 127 27962 27960
= 5 127
imp 660 27964
+ 379 17
= 27966 142
imp 27967 89
all 27968
imp 27969 89
imp 27970 89
imp 1482 27971
imp 27972 89
imp 666 27973
imp 27974 89
imp 27965 27975
imp 27976 89
imp 952 357
= 162 288
imp 27979 89
imp 908 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 958 27985
imp 27986 89
imp 27978 27987
imp 27988 89
imp 952 2568
+ 784 5
= 27991 288
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
imp 846 27996
imp 27997 89
imp 958 27998
imp 27999 89
imp 27990 28000
imp 28001 89
imp 28002 27907
imp 27989 28003
imp 18834 357
+ 8016 1
= 28006 1028
imp 28007 89
imp 14458 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
imp 21541 28013
imp 28014 89
imp 28005 28015
imp 28016 89
imp 18834 1665
= 27847 1028
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
imp 908 28023
imp 28024 89
imp 21541 28025
imp 28026 89
imp 28018 28027
imp 28028 89
imp 28029 910
imp 28017 28030
all 28031
= 848 1287
imp 28033 89
imp 846 28034
imp 28035 89
imp 28036 89
all 28037
imp 28038 89
imp 666 28039
imp 28040 89
imp 842 28041
imp 28042 89
imp 660 7307
= 667 1287
imp 28045 89
all 28046
imp 28047 89
imp 28048 89
imp 645 28049
imp 28050 89
imp 666 28051
imp 28052 89
imp 28044 28053
imp 28054 89
= 646 1028
imp 28055 28056
imp 28043 28057
all 28058
all 28059
spec 938 127 3114
spec 28060 17 28061
spec 28032 1 28062
spec 28004 5 28063
mp 27917 28064 3114
mp 27977 28065 3114
subst 27951 127 27946 27963 28066
+ 9485 5
= 1 27950
= 27950 42
refl 685
law 28071
subst 28070 70 9485 14857 28072
subst 28069 685 28068 28073 28072
+ 5 9485
spec 11505 9485 11506
= 737 25
refl 27945
law 28078
subst 28077 70 9485 14857 28079
subst 27949 28075 28068 28076 28080
subst 27949 28068 685 28074 28081
subst 27949 685 27946 28067 28082
mp 27947 27948 28083
intro 28084
mp 944 27944 28085
intro 28086
mp 27943 3114 28087
intro 28088
gen 28089
mp 27919 27935 28090
intro 28091
dne 28092
intro 28093
gen 28094
gen 28095
gen 28096
mp 951 27904 28097
intro 28098
imp 952 660
+ 899 1
= 28101 288
imp 28102 89
imp 908 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
imp 958 28108
imp 28109 89
imp 28100 28110
imp 28111 89
imp 28002 852
imp 28112 28113
imp 958 28114
imp 28029 913
imp 28017 28116
imp 21541 28117
all 28118
imp 28056 89
imp 645 28120
imp 28121 89
imp 28055 28122
imp 28043 28123
imp 666 28124
all 28125
all 28126
spec 932 127 3114
spec 28127 17 28128
spec 28119 5 28129
spec 28115 1 28130
mp 666 28131 27597
mp 859 28132 3114
mp 678 28133 3114
mp 647 3114 3114
intro 28135
intro 28136
mp 649 28134 28137
intro 28138
dne 28139
mp 647 3114 28140
intro 28141
= 1222 1
mp 662 3114 3114
intro 28144
intro 28145
mp 677 3114 28146
intro 28147
dne 28148
mp 660 28149 3114
= 1222 13
= 847 1
= 847 9485
subst 28153 17 0 3114 8160
subst 28152 10294 0 12314 28154
refl 646
law 28156
subst 28151 69 0 28155 28157
subst 28143 2 1 13978 28158
subst 28143 1 127 28150 28159
mp 647 3114 28160
intro 28161
mp 1606 28142 28162
intro 28163
dne 28164
intro 28165
intro 28166
gen 28167
gen 28168
gen 28169
gen 28170
mp 939 28099 28171
intro 28172
mp 856 3114 3114
intro 28174
intro 28175
mp 858 3114 28176
intro 28177
dne 28178
mp 666 28179 3114
= 1222 142
imp 28181 89
imp 962 28182
imp 28183 89
= 963 288
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
imp 962 28189
imp 28190 89
imp 898 28186
imp 28192 89
+ 1672 1
= 28194 1028
imp 28195 89
imp 14458 28196
imp 28197 89
imp 953 89
imp 10172 28199
+ 899 5
= 28201 288
imp 28202 89
imp 1280 28203
imp 28204 89
= 529 1028
imp 28206 89
all 28207
imp 28208 89
+ 1672 17
= 28210 1028
imp 28211 89
imp 28209 28212
imp 28213 89
+ 749 1
= 28215 1028
imp 28216 89
imp 14458 28217
imp 28218 89
= 142 5
imp 28220 916
imp 28221 89
imp 28219 28222
imp 28214 28223
= 484 1287
imp 28225 89
all 28226
imp 28227 89
+ 1677 127
= 28229 1287
imp 28230 89
imp 28228 28231
imp 28232 89
+ 5175 1
= 28234 1287
imp 28235 89
imp 14552 28236
imp 28237 89
imp 10172 89
imp 22277 28239
imp 28240 89
imp 28238 28241
imp 28233 28242
all 28243
+ 4557 17
= 28245 1432
imp 28246 89
imp 18312 28247
imp 28248 89
= 7 1432
imp 28250 89
all 28251
imp 28252 89
+ 5307 1
= 28254 1432
imp 28255 89
imp 28253 28256
imp 28257 89
= 1028 5
imp 28259 916
imp 28260 89
imp 28258 28261
imp 28249 28262
all 28263
all 28264
+ 11243 17
= 28266 1465
imp 28267 89
imp 19902 28268
imp 28269 89
= 7 1465
imp 28271 89
all 28272
imp 28273 89
+ 26021 1
= 28275 1465
imp 28276 89
imp 28274 28277
imp 28278 89
imp 28279 918
imp 28270 28280
all 28281
all 28282
all 28283
= 900 1982
imp 28285 89
imp 898 28286
imp 28287 89
= 909 1982
imp 28289 89
imp 908 28290
imp 28291 89
imp 28292 918
imp 28288 28293
all 28294
all 28295
all 28296
all 28297
spec 925 288 3114
spec 28298 142 28299
spec 28284 127 28300
spec 28265 5 28301
spec 28244 1 28302
spec 28224 17 28303
mp 28205 28304 3114
mp 28193 28305 3114
mp 953 3114 3114
intro 28307
intro 28308
mp 28200 28306 28309
intro 28310
dne 28311
subst 28198 5 17 28312 3114
intro 28313
mp 898 3114 3114
mp 28185 28315 3114
intro 28316
mp 28193 28314 28317
mp 904 3114 28318
intro 28319
gen 28320
mp 28187 3114 28321
intro 28322
dne 28323
intro 28324
mp 28188 3114 3114
intro 28326
intro 28327
mp 28190 3114 28328
intro 28329
dne 28330
mp 28188 28325 28331
intro 28332
mp 962 3114 3114
intro 28334
intro 28335
mp 28190 3114 28336
intro 28337
dne 28338
mp 962 28333 28339
intro 28340
imp 952 27646
imp 958 28191
imp 28343 89
imp 28342 28344
mp 28343 3114 3114
intro 28346
intro 28347
mp 28345 3114 28348
intro 28349
dne 28350
mp 958 28351 3114
mp 28191 28341 28352
intro 28353
mp 849 3114 3114
intro 28355
intro 28356
mp 851 3114 28357
intro 28358
dne 28359
mp 849 28354 28360
intro 28361
mp 846 3114 3114
intro 28363
intro 28364
mp 851 3114 28365
intro 28366
dne 28367
mp 846 28362 28368
intro 28369
mp 852 28370 3114
mp 28184 3114 28371
intro 28372
gen 28373
mp 854 28180 28374
intro 28375
dne 28376
intro 28377
intro 28378
intro 28379
gen 28380
gen 28381
gen 28382
gen 28383
mp 933 28173 28384
intro 28385
= 288 208
imp 28387 89
all 28388
spec 617 142 3114
imp 18327 250
imp 22675 28391
spec 4598 183 4599
spec 28392 142 28393
imp 112 622
spec 190 0 3114
spec 28395 17 28396
mp 27585 28397 27590
mp 22671 28394 28398
intro 28315
intro 28400
mp 903 3114 28401
intro 28402
dne 28403
mp 898 28399 28404
mp 21541 28390 28405
= 142 17
imp 914 89
imp 28407 28408
imp 28409 89
= 484 6
imp 28411 89
all 28412
imp 28413 89
* 208 142
+ 28415 127
= 28416 1028
imp 28417 89
imp 28414 28418
imp 28419 89
+ 12356 5
= 28421 1028
imp 28422 89
imp 188 28423
imp 28424 89
= 13151 127
imp 28426 89
all 28427
imp 28428 89
imp 21114 26985
imp 15633 28430
spec 229 142 3114
spec 28431 17 28432
= 529 183
imp 28434 89
all 28435
imp 28436 89
+ 12360 17
= 28438 1287
+ 58 142
= 28440 1287
imp 28441 1161
imp 28439 28442
imp 28437 28443
= 484 443
imp 28445 89
all 28446
imp 28447 89
+ 25689 127
= 28449 1432
+ 26177 288
= 28451 1432
imp 28452 219
imp 28450 28453
imp 28448 28454
all 28455
= 2865 483
imp 28457 89
all 28458
imp 28459 89
+ 6318 142
= 28461 1465
= 1330 1465
imp 28463 219
imp 28462 28464
imp 28460 28465
all 28466
all 28467
= 881 2142
= 884 2142
imp 28470 219
imp 28469 28471
imp 879 28472
all 28473
all 28474
all 28475
all 28476
spec 893 1028 3114
spec 28477 1 28478
spec 22357 5 28479
spec 28468 127 28480
spec 28456 17 28481
spec 28444 142 28482
mp 188 28483 3114
mp 28422 28484 3114
mp 28417 28485 3114
mp 28429 28433 28486
= 2865 183
imp 28488 89
all 28489
imp 28490 89
+ 22499 142
= 28492 1287
+ 58 17
= 28494 1287
imp 28495 21114
imp 28493 28496
imp 28491 28497
= 2815 443
imp 28499 89
all 28500
imp 28501 89
+ 25689 288
= 28503 1432
+ 26177 127
= 28505 1432
imp 28506 219
imp 28504 28507
imp 28502 28508
all 28509
= 3219 483
imp 28511 89
all 28512
imp 28513 89
+ 6318 1028
= 28515 1465
imp 28516 28464
imp 28514 28517
all 28518
all 28519
spec 22357 127 28479
spec 28520 5 28521
spec 28510 142 28522
spec 28498 17 28523
mp 28414 28524 3114
mp 28417 28525 3114
mp 28422 28526 3114
mp 22609 28487 28527
mp 28407 3114 28528
+ 28415 5
= 28416 28530
= 13464 42
imp 28532 28407
spec 22279 5 22280
spec 28533 28415 28534
= 28492 1
= 28438 28494
subst 1665 142 17 28528 10052
refl 28421
law 28539
subst 28537 17 142 28538 28540
= 1 28438
subst 28542 28421 1028 3114 28540
subst 4765 28421 28530 28541 28543
subst 28536 1028 28530 28544 3114
mp 28531 28535 28545
mp 914 28529 28546
intro 28547
intro 28548
mp 28422 3114 3114
intro 28550
intro 28551
mp 28424 3114 28552
intro 28553
dne 28554
mp 28422 28549 28555
intro 28556
mp 188 3114 3114
intro 28558
intro 28559
mp 28424 3114 28560
intro 28561
dne 28562
mp 188 28557 28563
intro 28564
+ 6060 17
= 28566 1287
imp 28567 89
imp 4255 28568
imp 28569 89
subst 28570 288 208 3114 3114
mp 28425 28565 28571
intro 28572
mp 28417 3114 3114
intro 28574
intro 28575
mp 28419 3114 28576
intro 28577
dne 28578
mp 28417 28573 28579
intro 28580
mp 28414 3114 3114
intro 28582
intro 28583
mp 28419 3114 28584
intro 28585
dne 28586
mp 28414 28581 28587
intro 28588
= 2865 5
imp 28590 89
all 28591
imp 28592 89
+ 7303 142
= 28594 1287
imp 28595 89
imp 28593 28596
imp 28597 89
subst 28598 288 208 3114 3114
mp 28420 28589 28599
mp 28410 3114 28600
intro 28601
gen 28602
mp 28389 28406 28603
intro 28604
dne 28605
intro 28606
intro 28607
gen 28608
gen 28609
gen 28610
gen 28611
gen 28612
gen 28613
mp 926 28386 28614
intro 28615
s 22283
+ 28617 1
= 28618 22283
imp 28619 89
all 28620
imp 28621 89
spec 196 881 3114
+ 22301 1
= 28624 22283
imp 28625 89
all 28626
imp 28627 89
= 28618 22301
imp 28629 89
all 28630
imp 28631 89
+ 18504 288
s 28633
+ 28634 1
* 1531 17
+ 28636 142
= 28635 28637
imp 28638 89
all 28639
imp 28640 89
+ 28637 1
= 28642 5
imp 28643 89
all 28644
imp 28645 89
= 28635 5
imp 28647 89
all 28648
imp 28649 89
imp 28646 28650
imp 28641 28651
* 1839 142
+ 28653 1028
s 28654
+ 28655 1
= 28656 17
imp 28657 89
all 28658
imp 28659 89
= 28656 5
imp 28661 89
all 28662
imp 28663 89
imp 123 28664
imp 28660 28665
all 28666
s 881
spec 140 28668 3114
spec 28667 884 28669
spec 28652 881 28670
+ 18056 875
+ 28672 1
= 28673 22301
imp 28674 89
all 28675
imp 28676 89
= 28618 28672
imp 28678 89
all 28679
imp 28680 89
+ 18504 1531
= 28635 28682
imp 28683 89
all 28684
imp 28685 89
+ 28682 1
= 28687 5
imp 28688 89
all 28689
imp 28690 89
imp 28691 28650
imp 28686 28692
+ 880 483
spec 28667 28694 28669
spec 28693 884 28695
+ 18056 483
+ 28697 1
= 28698 28672
imp 28699 89
all 28700
imp 28701 89
= 28618 28697
imp 28703 89
all 28704
imp 28705 89
+ 18504 875
= 28635 28707
imp 28708 89
all 28709
imp 28710 89
+ 28707 1
= 28712 5
imp 28713 89
all 28714
imp 28715 89
imp 28716 28650
imp 28711 28717
+ 880 443
spec 28667 28719 28669
spec 28718 28694 28720
= 28668 28719
= 28617 1
imp 28723 28650
spec 125 28668 3114
spec 28724 28719 28725
= 1 28697
addS 880 127
law 28728
refl 28719
law 28730
subst 28727 28719 28668 28729 28731
mp 28722 28726 28732
mp 28706 28721 28733
+ 18056 1
= 28735 18056
imp 28736 89
all 28737
imp 28738 89
+ 18504 1
= 28740 18504
imp 28741 89
all 28742
imp 28743 89
+ 18504 5
= 28712 28745
imp 28746 89
all 28747
imp 28748 89
imp 28593 28749
imp 28744 28750
+ 28653 1
= 28752 28653
imp 28753 89
all 28754
imp 28755 89
+ 28653 17
+ 28757 1
+ 28653 5
= 28758 28759
imp 28760 89
all 28761
imp 28762 89
imp 123 28763
imp 28756 28764
all 28765
+ 20379 1
= 28767 127
imp 28768 89
all 28769
imp 28770 89
+ 20379 17
+ 28772 1
= 28773 150
imp 28774 89
all 28775
imp 28776 89
imp 123 28777
imp 28771 28778
all 28779
all 28780
spec 159 880 3114
spec 28781 880 28782
spec 28766 443 28783
spec 28751 483 28784
spec 107 880 3114
mp 28739 28785 28786
mp 879 28787 3114
mp 28702 28734 28788
mp 28681 28696 28789
+ 1763 1
= 28791 22301
imp 28792 89
all 28793
imp 28794 89
= 28673 1763
imp 28796 89
all 28797
imp 28798 89
= 28687 28636
imp 28800 89
all 28801
imp 28802 89
+ 28636 1
= 28804 5
imp 28805 89
all 28806
imp 28807 89
imp 28808 28691
imp 28803 28809
+ 28653 1839
+ 28811 1
= 28812 17
imp 28813 89
all 28814
imp 28815 89
= 28812 5
imp 28817 89
all 28818
imp 28819 89
imp 123 28820
imp 28816 28821
all 28822
spec 140 28694 3114
spec 28823 883 28824
spec 28810 884 28825
* 875 183
+ 28827 1
= 28828 1763
imp 28829 89
all 28830
imp 28831 89
= 28673 28827
imp 28833 89
all 28834
imp 28835 89
* 1531 443
= 28687 28837
imp 28838 89
all 28839
imp 28840 89
+ 28837 1
= 28842 5
imp 28843 89
all 28844
imp 28845 89
imp 28846 28691
imp 28841 28847
* 483 6
spec 28823 28849 28824
spec 28848 883 28850
= 28694 28849
= 28672 1
imp 28853 28691
spec 125 28694 3114
spec 28854 28849 28855
= 1 28827
mulS 483 5
law 28858
refl 28849
law 28860
subst 28857 28849 28694 28859 28861
mp 28852 28856 28862
mp 28836 28851 28863
= 28842 2160
imp 28865 89
all 28866
imp 28867 89
imp 4255 28868
imp 18503 28869
= 3219 1839
imp 28871 89
all 28872
imp 28873 89
* 1839 17
+ 28875 1
= 28876 2816
imp 28877 89
all 28878
imp 28879 89
imp 123 28880
imp 28874 28881
all 28882
= 3244 127
imp 28884 89
all 28885
imp 28886 89
* 2245 17
+ 28888 1
= 28889 163
imp 28890 89
all 28891
imp 28892 89
imp 123 28893
imp 28887 28894
all 28895
all 28896
spec 172 483 3114
spec 28897 483 28898
spec 28883 6 28899
spec 28870 1 28900
mp 18499 28901 18542
mp 201 28902 3114
mp 28832 28864 28903
mp 28799 28826 28904
= 884 884
spec 28793 17 3114
mp 28906 28907 22415
intro 28908
mp 28795 28905 28909
mp 28677 28790 28910
mp 28632 28671 28911
= 884 881
= 22301 1
imp 28914 28646
spec 125 884 3114
spec 28915 881 28916
= 1 22283
refl 881
law 28919
subst 28918 881 288 3114 28920
subst 28914 288 881 28921 3114
mp 28913 28917 28922
mp 28628 28912 28923
mp 28622 28623 28924
intro 28925
imp 219 89
spec 408 1 3114
spec 407 5 28928
mp 28927 28929 3114
mp 201 28926 28930
intro 28931
dne 28932
intro 28933
intro 28934
intro 28935
gen 28936
gen 28937
gen 28938
gen 28939
gen 28940
gen 28941
mp 894 28616 28942
intro 28943
= 646 142
imp 28945 89
imp 645 28946
imp 28947 89
imp 28948 89
all 28949
imp 28950 89
imp 28951 89
all 28952
imp 28953 89
imp 250 28954
spec 658 5 3114
spec 28955 1 28956
spec 27587 1 27588
mp 112 28958 4263
subst 206 0 1 3114 27593
mp 206 3114 28960
intro 28961
mp 4582 28959 28962
mp 250 28957 28963
imp 27919 89
imp 952 206
imp 913 89
all 28967
imp 28968 89
imp 958 28969
imp 28970 89
imp 28966 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
spec 28974 5 3114
imp 852 28112
imp 913 28017
all 28979
imp 28122 28043
all 28981
all 28982
spec 863 127 3114
spec 28983 17 28984
spec 28980 5 28985
spec 28978 1 28986
mp 650 28987 3114
mp 859 28977 28988
intro 28989
mp 28976 3114 28990
intro 28991
gen 28992
mp 652 3114 28993
intro 28994
dne 28995
mp 28965 3114 28996
intro 28997
gen 28998
mp 655 28964 28999
intro 29000
dne 29001
mp 872 3114 29002
intro 29003
= 0 0
imp 206 29005
+ 13938 1
= 29007 17
imp 29008 89
imp 366 29009
imp 29010 89
imp 29011 89
all 29012
imp 29013 89
imp 250 29014
imp 29015 89
imp 29006 29016
imp 29017 89
spec 870 0 3114
intro 27593
mp 29006 3114 29020
spec 4583 1 4584
mp 250 29022 3114
mp 4581 29023 10265
intro 29024
dne 29025
intro 29026
mp 29015 29021 29027
intro 29028
mp 29018 29019 29029
intro 29030
mp 872 3114 29031
intro 29032
mp 207 29004 29033
intro 29034
dne 29035
gen 29036
gen 29037
mp 874 28944 29038
intro 29039
imp 201 250
imp 27116 29041
spec 4598 208 4599
spec 29042 17 29043
spec 28395 1 28396
mp 112 29045 4263
mp 622 29044 29046
mp 649 3114 27601
intro 29048
dne 29049
mp 645 29047 29050
mp 666 13995 29051
mp 13994 29052 14006
intro 29053
dne 29054
intro 29055
mp 842 3114 29056
spec 853 1 3114
mp 650 29058 3114
intro 29059
intro 29060
mp 856 29057 29061
intro 29062
intro 29063
gen 29064
gen 29065
gen 29066
gen 29067
mp 864 29040 29068
intro 29069
+ 127 69
+ 0 70
= 29071 29072
imp 29073 89
all 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
spec 747 1 3114
spec 746 5 29080
+ 142 69
= 29082 29072
imp 29083 89
all 29084
imp 29085 89
imp 29086 89
all 29087
imp 29088 89
+ 142 70
= 29071 29090
imp 29091 89
all 29092
imp 29093 89
imp 29094 89
all 29095
imp 29096 89
+ 142 163
+ 288 379
= 29098 29099
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
+ 288 163
+ 17 379
= 29107 29108
imp 29109 89
all 29110
imp 29111 89
imp 29112 89
all 29113
imp 29114 89
= 29098 29108
imp 29116 89
all 29117
imp 29118 89
imp 29119 89
all 29120
imp 29121 89
imp 29115 29122
imp 29106 29123
+ 288 782
= 29125 794
imp 29126 89
all 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
= 29125 785
imp 29133 89
all 29134
imp 29135 89
imp 29136 89
all 29137
imp 29138 89
imp 792 29139
imp 29132 29140
all 29141
spec 780 1 3114
spec 779 5 29143
spec 29142 17 29144
spec 29124 0 29145
+ 127 70
= 29082 29147
imp 29148 89
all 29149
imp 29150 89
imp 29151 89
all 29152
imp 29153 89
= 737 29099
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
imp 29115 29161
spec 804 1 3114
spec 803 17 29163
spec 29162 5 29164
+ 288 5175
+ 17 3013
= 29166 29167
imp 29168 89
all 29169
imp 29170 89
imp 29171 89
all 29172
imp 29173 89
imp 29174 29115
imp 17653 29175
= 379 1028
imp 29177 89
all 29178
imp 29179 89
+ 127 5307
+ 17 3031
= 29181 29182
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
all 29187
imp 29188 89
imp 29189 792
imp 29180 29190
all 29191
spec 814 1 3114
spec 813 127 29193
spec 29192 17 29194
spec 29176 5 29195
mp 824 3114 3114
intro 29197
intro 29198
mp 826 3114 29199
intro 29200
dne 29201
mp 296 3114 3114
intro 29203
intro 29204
mp 823 29202 29205
intro 29206
dne 29207
mp 296 29196 29208
mp 759 29209 3114
mp 29154 29165 29210
mp 29097 29146 29211
spec 817 1 3114
spec 816 17 29213
mp 300 3114 3114
intro 29215
intro 29216
mp 826 3114 29217
intro 29218
dne 29219
mp 300 29214 29220
mp 29089 29212 29221
mp 29079 29081 29222
mp 275 3114 29223
mp 296 3114 29208
imp 1032 300
imp 292 29226
all 29227
imp 29228 89
imp 17653 29229
imp 29230 89
imp 29231 89
imp 283 29232
mp 29231 3114 3114
intro 29234
intro 29235
mp 29233 3114 29236
intro 29237
dne 29238
mp 29228 3114 3114
intro 29240
intro 29241
mp 29230 29239 29242
intro 29243
dne 29244
spec 29227 1 29245
+ 288 69
= 29247 29072
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
spec 746 127 29080
= 29247 29090
imp 29256 89
all 29257
imp 29258 89
imp 29259 89
all 29260
imp 29261 89
+ 1028 163
= 29263 29099
imp 29264 89
all 29265
imp 29266 89
imp 29267 89
all 29268
imp 29269 89
= 29263 29108
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
all 29275
imp 29276 89
imp 29115 29277
imp 29270 29278
+ 1287 782
= 29280 794
imp 29281 89
all 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
= 29280 785
imp 29288 89
all 29289
imp 29290 89
imp 29291 89
all 29292
imp 29293 89
imp 792 29294
imp 29287 29295
all 29296
spec 779 127 29143
spec 29297 17 29298
spec 29279 0 29299
+ 288 70
= 29082 29301
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
all 29306
imp 29307 89
spec 29162 127 29164
= 70 1028
imp 29310 89
all 29311
imp 29312 89
= 27801 29182
imp 29314 89
all 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
imp 29320 29115
imp 29313 29321
+ 127 26021
+ 17 3398
= 29323 29324
imp 29325 89
all 29326
imp 29327 89
imp 29328 89
all 29329
imp 29330 89
imp 29331 792
imp 18911 29332
all 29333
spec 813 142 29193
spec 29334 17 29335
spec 29322 127 29336
mp 292 29337 3114
+ 142 3013
= 29166 29339
imp 29340 89
all 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
+ 1028 5307
= 29347 29182
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
+ 17 5307
+ 1028 3031
= 29355 29356
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
all 29361
imp 29362 89
imp 29354 29363
+ 17 26021
= 29365 27822
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
imp 29331 29372
all 29373
spec 804 142 3114
spec 29374 127 29375
spec 29364 17 29376
mp 29346 29377 3114
mp 27798 29338 29378
mp 29308 29309 29379
mp 29262 29300 29380
mp 300 29214 3114
mp 29089 29381 29382
mp 29254 29255 29383
mp 296 29246 29384
mp 292 29385 3114
intro 29386
intro 29387
gen 29388
mp 829 29225 29389
intro 29390
mp 832 29224 29391
intro 29392
intro 29393
intro 29394
gen 29395
gen 29396
gen 29397
gen 29398
mp 841 29070 29399
intro 29400
+ 0 784
= 783 29402
imp 29403 89
all 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
+ 17 27952
= 29410 738
imp 29411 89
all 29412
imp 29413 89
spec 29407 0 3114
+ 5 13939
= 29416 29072
spec 29412 1 3114
= 29410 1
= 163 1
+ 0 163
= 1 29421
= 29421 1
+ 0 9485
spec 3 9485 3114
= 29421 2
refl 29072
law 29427
subst 29426 70 9485 14857 29428
subst 29423 29424 9485 29425 29429
subst 29422 29072 9485 29430 29428
subst 29420 9485 29072 29431 14857
subst 915 70 29072 29432 18858
= 29410 25
refl 29416
law 29435
subst 29434 13939 0 27958 29436
subst 29419 11511 5 11517 29437
subst 29419 5 29072 29433 29438
mp 29417 29418 29439
intro 29440
mp 29414 29415 29441
intro 29442
mp 29409 3114 29443
intro 29444
gen 29445
mp 260 3114 29446
intro 29447
dne 29448
intro 29449
gen 29450
gen 29451
mp 818 29401 29452
intro 29453
+ 127 3013
= 27790 29455
imp 29456 89
all 29457
imp 29458 89
imp 29459 89
all 29460
imp 29461 89
+ 142 3031
= 27801 29463
imp 29464 89
all 29465
imp 29466 89
imp 29467 89
all 29468
imp 29469 89
+ 1028 26021
+ 288 3398
= 29471 29472
imp 29473 89
all 29474
imp 29475 89
imp 29476 89
all 29477
imp 29478 89
* 1287 847
+ 288 29480
= 29481 29463
imp 29482 89
all 29483
imp 29484 89
spec 29477 69 3114
* 1028 69
+ 142 29487
* 1028 70
+ 127 29489
= 29488 29490
spec 29483 70 3114
= 29481 1
* 5631 5
+ 142 29494
* 1287 127
* 29496 17
+ 288 29497
= 29498 1
+ 288 5631
= 29500 1
= 27790 1
+ 127 19188
* 29496 5
+ 142 29504
= 29505 1
* 1 4639
+ 29507 127
* 1287 163
+ 142 29509
= 1 29510
= 29510 1
+ 127 29507
spec 13465 29507 13466
= 29510 143
= 29509 1
* 1028 9485
* 1287 9636
= 29518 1
* 1 5631
* 5 29496
= 29521 59
spec 16100 17 16101
refl 29520
law 29524
subst 29522 5631 4639 29523 29525
* 4637 17
* 5 1287
* 29528 1
* 5 3031
= 29529 29530
spec 85 1028 5248
spec 29531 17 29532
* 3013 17
* 5307 127
= 29535 6060
spec 16100 1 16101
refl 29534
law 29538
subst 29536 3013 4637 29537 29539
= 1 29535
spec 26025 1 26026
spec 5310 17 29542
subst 29541 29534 29517 29543 29539
subst 29519 29534 29527 29540 29544
subst 29519 29527 29520 29533 29545
subst 29519 29520 29507 29526 29546
= 29509 3031
refl 29489
law 29549
subst 29548 70 9485 14857 29550
subst 29516 29517 29507 29547 29551
refl 29490
law 29553
subst 29515 29489 29507 29552 29554
subst 29512 29513 29508 29514 29555
subst 29511 29490 29508 29556 29554
= 29505 143
= 29504 1
* 6357 5
= 29560 1
* 17 4637
* 127 29528
= 29563 1
* 9485 1028
spec 19317 1028 19318
* 70 1028
* 163 1287
= 29568 8164
refl 29567
law 29570
subst 29569 70 9485 14857 29571
= 1 29568
spec 5217 1028 19327
subst 29573 29567 29562 29574 29571
subst 29564 29567 29565 29572 29575
subst 29564 29565 29507 29566 29576
* 127 5307
= 29578 379
refl 5264
law 29580
subst 29579 3013 4637 29537 29581
* 6357 1
* 127 3031
= 29583 29584
spec 7197 1028 7198
spec 29585 1 29586
subst 29561 5264 29562 29582 29587
subst 29561 29562 29507 29577 29588
= 29504 64
refl 19188
law 29591
subst 29590 5631 4639 29523 29592
subst 29559 5263 29507 29589 29593
refl 29503
law 29595
subst 29558 19188 29507 29594 29596
subst 29506 29513 29508 29514 29597
subst 29506 29508 29490 29557 29598
+ 142 64
= 27790 29600
= 1 29496
refl 5631
law 29603
subst 29602 5631 288 3114 29604
refl 752
law 29606
subst 29601 288 5631 29605 29607
subst 29502 29503 29490 29599 29608
subst 29501 752 29490 29609 3114
+ 288 9485
= 29498 29611
refl 29495
law 29613
subst 29612 5631 288 3114 29614
subst 29499 750 29490 29610 29615
+ 5276 142
= 1 29498
+ 142 5276
spec 13153 5276 13154
= 29498 13151
= 29497 1
* 4639 5
* 6357 17
= 29624 1
* 17 22993
* 127 18891
= 29627 1
spec 9153 1028 9154
* 69 1028
* 847 1287
= 29631 8164
refl 29630
law 29633
subst 29632 69 5120 9136 29634
= 1 29631
spec 9164 1028 9165
subst 29636 29630 29626 29637 29634
subst 29628 29630 5121 29635 29638
subst 29628 5121 5276 29629 29639
* 17 5175
* 127 3736
= 29642 379
spec 16100 5 16101
refl 29641
law 29645
subst 29643 5175 22993 29644 29646
spec 29585 5 29586
subst 29625 29641 29626 29647 29648
subst 29625 29626 5276 29640 29649
= 29497 9485
refl 29494
law 29652
subst 29651 5631 4639 29523 29653
subst 29622 29623 5276 29650 29654
subst 29621 29494 5276 29655 29614
subst 29499 29619 29617 29620 29656
subst 29618 29495 29617 29657 29614
= 29481 13151
= 29480 1
* 1028 5120
* 1287 1648
= 29662 1
* 5 5631
* 17 29496
= 29665 70
refl 29664
law 29667
subst 29666 5631 4639 29523 29668
* 22993 17
* 18891 1
* 17 3031
= 29671 29672
spec 5218 1028 5219
spec 29673 17 29674
* 5175 17
* 3736 127
= 29677 6060
refl 29676
law 29679
subst 29678 5175 22993 29644 29680
= 1 29677
* 3736 1
* 1287 70
= 29683 29684
spec 26025 5 26026
spec 29685 17 29686
subst 29682 29676 29661 29687 29680
subst 29663 29676 29670 29681 29688
subst 29663 29670 29664 29675 29689
subst 29663 29664 5276 29669 29690
= 29480 3031
refl 29487
law 29693
subst 29692 69 5120 9136 29694
subst 29660 29661 5276 29691 29695
refl 29488
law 29697
subst 29659 29487 5276 29696 29698
subst 29493 29619 29617 29620 29699
subst 29493 29617 29495 29658 29700
subst 29493 29495 29490 29616 29701
mp 29491 29492 29702
intro 29703
mp 29485 29486 29704
intro 29705
mp 29479 3114 29706
intro 29707
gen 29708
mp 755 3114 29709
intro 29710
dne 29711
mp 29470 3114 29712
intro 29713
gen 29714
mp 758 3114 29715
intro 29716
dne 29717
mp 29462 3114 29718
intro 29719
gen 29720
mp 808 3114 29721
intro 29722
dne 29723
intro 29724
intro 29725
gen 29726
gen 29727
gen 29728
gen 29729
mp 815 29454 29730
intro 29731
spec 27796 1 3114
= 785 783
spec 27784 5 3114
+ 142 8016
= 1 29736
refl 783
law 29738
subst 29737 783 785 3114 29739
mp 29734 29735 29740
intro 29741
mp 27786 29733 29742
intro 29743
mp 27798 3114 29744
intro 29745
gen 29746
mp 788 3114 29747
intro 29748
dne 29749
mp 27789 3114 29750
intro 29751
gen 29752
mp 791 3114 29753
intro 29754
dne 29755
intro 29756
gen 29757
gen 29758
gen 29759
mp 805 29732 29760
intro 29761
= 29166 29455
imp 29763 89
all 29764
imp 29765 89
imp 29766 89
all 29767
imp 29768 89
= 29347 29463
imp 29770 89
all 29771
imp 29772 89
imp 29773 89
all 29774
imp 29775 89
+ 1287 26021
= 29777 29472
imp 29778 89
all 29779
imp 29780 89
imp 29781 89
all 29782
imp 29783 89
* 1465 5
+ 1432 29785
+ 1028 3571
= 29786 29787
imp 29788 89
all 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
* 1432 148
+ 1287 29795
= 29796 29472
imp 29797 89
all 29798
imp 29799 89
spec 29792 150 3114
* 1287 150
+ 1028 29802
* 1287 25
+ 142 29804
= 29803 29805
spec 29798 25 3114
= 29796 1
+ 1028 29496
+ 29809 5307
* 1432 142
+ 1287 29811
* 1432 17
+ 29812 29813
= 29814 1
+ 288 3736
+ 29816 5307
+ 1028 11243
+ 29818 29813
= 29819 1
+ 27801 3736
+ 1028 29813
+ 29822 11243
= 29823 1
+ 29463 3736
+ 288 26021
+ 29826 11243
= 29827 1
+ 18891 142
+ 8164 29829
* 1432 150
+ 288 29831
= 1 29832
= 29832 1
+ 8164 18891
+ 142 29835
* 5 1432
+ 29837 8538
+ 288 29838
= 29839 1
+ 142 18891
+ 8164 29841
+ 288 8538
+ 29837 29843
+ 29837 1
= 29844 29845
spec 13153 18891 13154
refl 29842
law 29848
subst 29846 29841 29829 29847 29849
+ 288 29845
+ 29837 13151
= 29851 29852
spec 13166 8164 13167
spec 29853 18891 29854
subst 29840 29842 29830 29850 29855
= 29832 13151
= 29831 1
* 1287 42
* 1432 11460
= 29860 1
+ 3031 3736
+ 26021 11243
= 29863 1
+ 8164 3736
+ 29837 11243
= 29866 29845
= 3398 6058
spec 66 1287 3114
spec 29868 17 29869
refl 29865
law 29871
subst 29867 3736 18891 29870 29872
+ 1 11243
= 29863 29874
spec 29868 1 29869
refl 29862
law 29877
subst 29875 3031 8164 29876 29878
subst 29864 29865 29835 29873 29879
* 1432 8
+ 26021 3398
= 29881 29882
* 1465 8
+ 29785 3571
= 29884 29885
all 29886
spec 74 1287 3114
spec 29887 1 29888
spec 29883 17 29889
subst 29861 29862 29835 29880 29890
= 29831 3398
spec 11477 1 11478
refl 29804
law 29894
subst 29892 25 42 29893 29895
subst 29858 29859 29835 29891 29896
refl 29805
law 29898
subst 29857 29804 29835 29897 29899
subst 29834 29836 29830 29856 29900
subst 29833 29805 29830 29901 29899
+ 8164 142
+ 29903 18891
+ 29837 288
+ 29905 8538
= 29906 1
+ 29905 1
= 29908 29852
+ 18943 5
+ 29910 1
+ 18943 8
= 29911 29912
all 29913
spec 23 8164 3114
spec 29914 142 29915
spec 29909 18891 29916
subst 29907 29842 29830 29850 29917
+ 29903 3736
+ 29905 11243
= 29920 29908
refl 29919
law 29922
subst 29921 3736 18891 29870 29923
= 29827 29874
= 29826 1
+ 142 8164
spec 13153 8164 13154
= 29826 13151
refl 29463
law 29930
subst 29929 3031 8164 29876 29931
subst 29926 29927 29903 29928 29932
refl 29825
law 29934
subst 29925 29463 29903 29933 29935
subst 29828 29919 29904 29924 29936
subst 29828 29904 29830 29918 29937
subst 29828 29830 29805 29902 29938
= 29823 29874
refl 29821
law 29941
subst 29940 27801 29463 3114 29942
subst 29824 29825 29805 29939 29943
+ 18891 288
+ 29528 29945
= 1 29823
+ 29528 288
+ 29948 18891
+ 18921 1028
+ 29950 8538
= 29951 1
+ 288 18891
+ 29528 29953
+ 1028 8538
+ 18921 29955
+ 18921 1
= 29956 29957
spec 23240 18891 23241
refl 29954
law 29960
subst 29958 29953 29945 29959 29961
+ 29950 1
+ 18921 13163
= 29963 29964
* 127 1465
+ 29966 5
+ 29967 1
+ 29966 8
= 29968 29969
all 29970
spec 23 29528 3114
spec 29971 288 29972
spec 29965 18891 29973
subst 29952 29954 29946 29962 29974
+ 29948 3736
+ 29950 11243
= 29977 29963
refl 29976
law 29979
subst 29978 3736 18891 29870 29980
= 29822 1
+ 288 29528
spec 23240 29528 23241
= 29822 13163
spec 29868 5 29869
refl 27801
law 29987
subst 29985 5307 29528 29986 29988
subst 29982 29983 29948 29984 29989
subst 29940 27801 29948 29990 29942
subst 29824 29976 29949 29981 29991
subst 29824 29949 29946 29975 29992
subst 29947 29821 29946 29993 29942
+ 29945 29528
+ 8538 1028
+ 29996 18921
= 29997 1
+ 18891 29948
+ 8538 29957
+ 8538 1
+ 18921 30001
= 30000 30002
* 142 1465
+ 30004 8
+ 30004 1
+ 5 30006
= 30005 30007
all 30008
spec 34 18891 3114
spec 30009 29528 30010
spec 30003 288 30011
+ 18891 29983
+ 1028 18921
+ 8538 30014
= 30015 30001
refl 30013
law 30017
subst 30016 29983 29948 29984 30018
+ 29996 1
+ 8538 13163
= 30020 30021
+ 30004 5
+ 30023 1
= 30024 30005
all 30025
spec 23 18891 3114
spec 30026 288 30027
spec 30022 29528 30028
subst 29998 30013 29999 30019 30029
subst 29998 29999 29946 30012 30030
+ 29945 5307
+ 29996 29813
= 30033 30020
refl 30032
law 30035
subst 30034 5307 29528 29986 30036
+ 1 29813
= 29819 30038
= 29818 1
= 29818 13163
refl 29816
law 30042
subst 30041 3736 18891 29870 30043
subst 30040 29953 29945 29959 30044
refl 29817
law 30046
subst 30039 29816 29945 30045 30047
subst 29820 30032 29995 30037 30048
subst 29820 29995 29946 30031 30049
subst 29820 29946 29821 29994 30050
subst 29820 29821 29805 29944 30051
= 29814 30038
refl 29810
law 30054
subst 30053 29809 29816 3114 30055
subst 29815 29817 29805 30052 30056
+ 6357 1028
+ 29528 30058
= 1 29814
+ 30058 29528
* 142 1432
+ 30062 1287
+ 30063 18921
= 30064 1
+ 29528 1028
+ 6357 30066
+ 30062 29957
+ 30062 1
+ 18921 30069
= 30068 30070
+ 8471 8
+ 8471 1
+ 5 30073
= 30072 30074
all 30075
spec 34 6357 3114
spec 30076 29528 30077
spec 30071 1028 30078
+ 1028 29528
+ 6357 30080
+ 1287 18921
+ 30062 30082
= 30083 30069
+ 1 1287
= 18304 30085
spec 15 1028 3114
spec 30086 29528 30087
refl 30081
law 30089
subst 30084 30080 30066 30088 30090
+ 30063 1
+ 30062 18304
= 30092 30093
+ 8471 5
+ 30095 1
= 30096 30072
all 30097
spec 23 6357 3114
spec 30098 1028 30099
spec 30094 29528 30100
subst 30065 30081 30067 30091 30101
subst 30065 30067 30059 30079 30102
+ 30058 5307
+ 30063 29813
= 30105 30092
refl 30104
law 30107
subst 30106 5307 29528 29986 30108
= 29812 1
+ 1028 6357
spec 30086 6357 30087
= 29812 18304
spec 29868 127 29869
refl 29809
law 30115
subst 30113 29496 6357 30114 30116
subst 30110 30111 30058 30112 30117
subst 30053 29809 30058 30118 30055
subst 29815 30104 30061 30109 30119
subst 29815 30061 30059 30103 30120
subst 30060 29810 30059 30121 30055
+ 29528 6357
+ 1028 30123
+ 18921 30062
+ 1287 30125
= 30126 1
+ 29528 30111
+ 1287 30062
+ 18921 30129
= 30130 29957
refl 30128
law 30132
subst 30131 30111 30058 30112 30133
+ 1287 29957
+ 18921 18304
= 30135 30136
+ 1432 8
+ 5 18313
= 30138 30139
all 30140
spec 34 1028 3114
spec 30141 29528 30142
spec 30137 6357 30143
subst 30127 30128 30059 30134 30144
= 29796 18304
= 29795 1
* 1287 11460
* 1432 13139
= 30149 1
+ 5307 29496
+ 29813 29811
= 30152 1
+ 29528 29496
+ 18921 29811
= 30155 29957
refl 30154
law 30157
subst 30156 29496 6357 30114 30158
+ 1 29811
= 30152 30160
refl 30151
law 30162
subst 30161 5307 29528 29986 30163
subst 30153 30154 30123 30159 30164
* 1432 25
+ 29813 3398
= 30166 30167
spec 29887 5 29888
spec 30168 127 30169
subst 30150 30151 30123 30165 30170
= 29795 3398
spec 13465 5 13466
refl 29802
law 30174
subst 30172 150 11460 30173 30175
subst 30147 30148 30123 30171 30176
refl 29803
law 30178
subst 30146 29802 30123 30177 30179
subst 29808 30124 30059 30145 30180
subst 29808 30059 29810 30122 30181
subst 29808 29810 29805 30057 30182
mp 29806 29807 30183
intro 30184
mp 29800 29801 30185
intro 30186
mp 29794 3114 30187
intro 30188
gen 30189
mp 29466 3114 30190
intro 30191
dne 30192
mp 29784 3114 30193
intro 30194
gen 30195
mp 29469 3114 30196
intro 30197
dne 30198
mp 29776 3114 30199
intro 30200
gen 30201
mp 755 3114 30202
intro 30203
dne 30204
mp 29769 3114 30205
intro 30206
gen 30207
mp 758 3114 30208
intro 30209
dne 30210
intro 30211
intro 30212
gen 30213
gen 30214
gen 30215
gen 30216
mp 781 29762 30217
intro 30218
+ 127 161
= 784 30220
imp 30221 89
all 30222
imp 30223 89
= 784 161
imp 30225 89
all 30226
imp 30227 89
= 751 13222
imp 30229 89
all 30230
imp 30231 89
imp 30232 11272
imp 12043 30233
= 3013 18
imp 30235 89
all 30236
imp 30237 89
imp 30238 11150
imp 6429 30239
all 30240
spec 735 127 3114
spec 30241 17 30242
spec 30234 163 30243
= 163 163
spec 30226 5 3114
refl 163
law 30247
mp 30245 30246 30248
intro 30249
mp 30228 30244 30250
= 379 737
spec 30222 1 3114
= 782 1
= 1 30220
refl 737
law 30256
subst 30255 737 738 3114 30257
+ 0 782
= 1 30259
= 30259 1
+ 0 6060
spec 3 6060 3114
= 30259 2
refl 738
law 30265
subst 30264 379 6060 9651 30266
subst 30261 30262 6060 30263 30267
subst 30260 738 6060 30268 30266
subst 30254 6060 738 30269 9651
subst 30254 738 737 30258 30270
mp 30252 30253 30271
intro 30272
mp 30224 30251 30273
mp 809 3114 30274
intro 30275
gen 30276
mp 741 3114 30277
intro 30278
dne 30279
mp 383 3114 30280
intro 30281
gen 30282
mp 744 3114 30283
intro 30284
dne 30285
intro 30286
gen 30287
gen 30288
mp 748 30219 30289
intro 30290
= 379 11795
imp 30292 89
all 30293
imp 30294 89
= 784 18
imp 30296 89
all 30297
imp 30298 89
imp 30299 19130
imp 17356 30300
= 751 18
imp 30302 89
all 30303
imp 30304 89
imp 30305 12043
imp 15042 30306
all 30307
spec 730 17 3114
spec 30308 1 30309
spec 30301 5 30310
mp 387 30311 3114
subst 19130 8 13 14280 3114
mp 30295 30312 30313
intro 30314
intro 30315
gen 30316
gen 30317
gen 30318
mp 736 30291 30319
intro 30320
= 751 127
imp 30322 89
all 30323
imp 30324 89
+ 2032 1
= 30326 142
imp 30327 89
all 30328
imp 30329 89
spec 102 142 3114
subst 6429 0 17 14006 30331
intro 30332
= 128 0
imp 30334 89
all 30335
imp 30336 89
spec 605 17 3114
+ 11727 1
+ 0 142
= 30339 30340
imp 30341 89
all 30342
imp 30343 89
+ 0 5
= 13223 30345
imp 30346 89
all 30347
imp 30348 89
= 143 0
imp 30350 89
all 30351
imp 30352 89
imp 30349 30353
+ 1252 1
= 30355 18
imp 30356 89
all 30357
imp 30358 89
imp 30359 21219
all 30360
spec 181 17 3114
spec 30361 0 30362
spec 30354 127 30363
= 30326 30340
imp 30365 89
all 30366
imp 30367 89
= 30339 2032
imp 30369 89
all 30370
imp 30371 89
+ 11757 1
= 30373 15799
imp 30374 89
all 30375
imp 30376 89
+ 15799 1
= 30378 5
imp 30379 89
all 30380
imp 30381 89
= 30373 5
imp 30383 89
all 30384
imp 30385 89
imp 30382 30386
imp 30377 30387
+ 0 127
+ 288 1028
+ 30390 1
= 30391 17
imp 30392 89
all 30393
imp 30394 89
= 30391 5
imp 30396 89
all 30397
imp 30398 89
imp 123 30399
imp 30395 30400
all 30401
+ 17 127
spec 140 30403 3114
spec 30402 2431 30404
spec 30388 30389 30405
= 30403 2431
= 11727 1
imp 30408 30386
spec 125 30403 3114
spec 30409 2431 30410
= 1 2032
spec 13465 17 13466
refl 2431
law 30414
subst 30412 2431 30403 30413 30415
mp 30407 30411 30416
mp 30372 30406 30417
= 143 30340
imp 30419 89
all 30420
imp 30421 89
= 30378 288
imp 30423 89
all 30424
imp 30425 89
imp 20970 30382
imp 30426 30427
+ 16528 1
= 30429 17
imp 30430 89
all 30431
imp 30432 89
= 30429 5
imp 30434 89
all 30435
imp 30436 89
imp 123 30437
imp 30433 30438
all 30439
spec 140 2431 3114
spec 30440 127 30441
spec 30428 30389 30442
mp 30330 30443 3114
= 127 30389
spec 22654 30389 22655
= 1 30340
spec 3 127 3114
refl 30389
law 30449
subst 30447 30389 127 30448 30450
mp 30445 30446 30451
mp 30422 30444 30452
mp 30368 30418 30453
mp 30344 30364 30454
mp 30337 30338 30455
mp 660 30333 30456
intro 30457
= 28215 142
imp 30459 89
all 30460
imp 30461 89
= 30326 749
imp 30463 89
all 30464
imp 30465 89
= 30378 5631
imp 30467 89
all 30468
imp 30469 89
+ 5631 1
= 30471 5
imp 30472 89
all 30473
imp 30474 89
imp 30475 30382
imp 30470 30476
spec 30440 784 30441
spec 30477 127 30478
= 2431 784
= 2032 1
imp 30481 30382
spec 125 2431 3114
spec 30482 784 30483
= 1 749
refl 784
law 30486
subst 30485 784 2431 3114 30487
mp 30480 30484 30488
mp 30466 30479 30489
= 28006 142
imp 30491 89
all 30492
imp 30493 89
= 28215 8016
imp 30495 89
all 30496
imp 30497 89
= 30471 18813
imp 30499 89
all 30500
imp 30501 89
+ 18813 1
= 30503 5
imp 30504 89
all 30505
imp 30506 89
imp 30507 30475
imp 30502 30508
+ 29496 1
= 30510 17
imp 30511 89
all 30512
imp 30513 89
= 30510 5
imp 30515 89
all 30516
imp 30517 89
imp 123 30518
imp 30514 30519
all 30520
spec 140 784 3114
spec 30521 782 30522
spec 30509 127 30523
= 13151 288
imp 30525 89
all 30526
imp 30527 89
= 13163 1028
imp 30529 89
all 30530
imp 30531 89
= 30471 5175
imp 30533 89
all 30534
imp 30535 89
imp 123 30536
imp 30532 30537
= 18304 1287
imp 30539 89
all 30540
imp 30541 89
+ 3736 1
= 30543 5307
imp 30544 89
all 30545
imp 30546 89
imp 123 30547
imp 30542 30548
all 30549
= 18313 127
imp 30551 89
all 30552
imp 30553 89
+ 29813 1
= 30555 163
imp 30556 89
all 30557
imp 30558 89
imp 123 30559
imp 30554 30560
all 30561
all 30562
spec 172 142 3114
spec 30563 142 30564
spec 30550 1 30565
spec 30538 5 30566
spec 107 142 3114
mp 30528 30567 30568
imp 1112 1108
spec 221 5 3114
spec 30570 1 30571
mp 215 30572 3114
mp 219 30569 30573
mp 30498 30524 30574
= 782 127
= 8016 1
imp 30577 30507
spec 125 782 3114
spec 30578 127 30579
mp 30576 30580 3114
mp 30494 30575 30581
mp 30462 30490 30582
mp 30330 30458 30583
mp 30325 3114 30584
intro 30585
= 3013 142
imp 30587 89
all 30588
imp 30589 89
spec 30588 1 3114
= 27782 2032
= 23590 13464
= 5175 142
imp 30593 30594
+ 1 3736
= 30596 13
= 3736 5
imp 30597 30598
all 30599
spec 46 751 3114
spec 30600 127 30601
spec 30595 142 30602
= 29166 1
+ 18813 5175
= 30605 1
* 1028 150
= 30607 1
= 30607 3013
refl 13728
law 30610
subst 30609 25 5 3114 30611
subst 30608 749 2032 3114 30612
= 1 30607
* 1028 128
+ 18813 3013
= 30615 30616
* 1287 8
+ 5307 3031
= 30618 30619
all 30620
spec 74 288 3114
spec 30621 17 30622
spec 30617 1 30623
subst 30614 13728 13729 30624 30611
subst 30606 13728 2032 30613 30625
= 29166 23590
subst 19003 8016 142 3114 19005
refl 27782
law 30629
subst 30627 142 8016 30628 30630
subst 30604 13729 2032 30626 30631
mp 30592 30603 30632
mp 30322 30591 30633
intro 30634
mp 30590 3114 30635
intro 30636
gen 30637
mp 122 3114 30638
intro 30639
dne 30640
mp 30325 3114 30641
intro 30642
mp 215 30586 30643
intro 30644
dne 30645
mp 30325 3114 30646
intro 30647
gen 30648
mp 13701 3114 30649
intro 30650
dne 30651
mp 17356 3114 30652
intro 30653
gen 30654
mp 382 3114 30655
intro 30656
dne 30657
intro 30658
intro 30659
gen 30660
gen 30661
gen 30662
mp 731 30321 30663
intro 30664
mp 707 3114 3114
intro 30666
intro 30667
mp 709 3114 30668
intro 30669
dne 30670
mp 706 30671 9972
intro 30672
dne 30673
mp 275 3114 30674
mp 709 3114 29217
intro 30676
dne 30677
mp 300 3114 30678
mp 303 3114 3114
intro 30680
intro 30681
mp 305 18804 30682
intro 30683
dne 30684
spec 302 1 30685
mp 296 30686 3114
mp 300 30687 3114
intro 30688
intro 30689
gen 30690
mp 712 30679 30691
intro 30692
mp 715 30675 30693
intro 30694
intro 30695
gen 30696
gen 30697
gen 30698
mp 722 30665 30699
intro 30700
imp 678 89
all 30702
imp 30703 89
imp 28002 89
all 30705
imp 30706 89
spec 30705 1 3114
imp 852 28002
imp 913 28029
all 30710
imp 28122 28055
all 30712
all 30713
spec 682 127 3114
spec 30714 17 30715
spec 30711 5 30716
spec 30709 1 30717
mp 650 30718 3114
mp 678 30708 30719
intro 30720
mp 30707 3114 30721
intro 30722
gen 30723
mp 652 3114 30724
intro 30725
dne 30726
mp 30704 3114 30727
intro 30728
gen 30729
mp 655 28964 30730
intro 30731
dne 30732
mp 699 3114 30733
intro 30734
= 5 5
imp 206 30736
+ 59 17
= 30738 17
imp 30739 89
all 30740
imp 30741 89
imp 30742 89
imp 201 30743
imp 30744 89
imp 250 30745
imp 30746 89
imp 30737 30747
imp 30748 89
spec 697 5 3114
intro 10028
mp 30737 3114 30751
mp 30746 30752 29027
intro 30753
mp 30749 30750 30754
intro 30755
mp 699 3114 30756
intro 30757
mp 207 30735 30758
intro 30759
dne 30760
gen 30761
gen 30762
mp 701 30701 30763
intro 30764
mp 662 3114 29056
mp 645 3114 29050
spec 669 5 3114
mp 649 3114 28137
intro 30769
dne 30770
mp 647 30768 30771
intro 30772
mp 671 30767 30773
intro 30774
intro 30775
mp 675 30766 30776
intro 30777
intro 30778
gen 30779
gen 30780
gen 30781
gen 30782
mp 683 30765 30783
intro 30784
imp 27913 89
all 30786
imp 30787 89
imp 27926 89
all 30789
imp 30790 89
+ 26177 5
= 30792 142
imp 30793 89
all 30794
imp 30795 89
imp 30796 89
imp 4227 30797
imp 30798 89
imp 30799 89
all 30800
spec 640 1 3114
spec 639 17 30802
+ 6318 1
= 30804 288
imp 30805 89
imp 24638 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
+ 880 1
= 30815 1028
imp 30816 89
imp 24724 30817
imp 30818 89
imp 30819 89
all 30820
imp 30821 89
imp 30822 89
all 30823
imp 30824 89
spec 30823 1 3114
imp 1329 30794
imp 30827 89
spec 30809 5 3114
mp 30793 22459 3114
intro 30830
mp 30828 30829 30831
intro 30832
mp 30811 30826 30833
intro 30834
mp 30825 3114 30835
intro 30836
gen 30837
mp 30795 3114 30838
intro 30839
dne 30840
intro 30841
mp 30796 3114 3114
intro 30843
intro 30844
mp 30798 3114 30845
intro 30846
dne 30847
mp 30796 30842 30848
intro 30849
mp 4227 3114 3114
intro 30851
intro 30852
mp 30798 3114 30853
intro 30854
dne 30855
mp 4227 30850 30856
intro 30857
mp 30799 30858 3114
mp 30814 3114 30859
intro 30860
gen 30861
mp 30801 30803 30862
intro 30863
dne 30864
subst 30791 208 5 26194 30865
mp 30788 3114 30866
intro 30867
gen 30868
mp 211 26176 30869
intro 30870
dne 30871
intro 30872
gen 30873
gen 30874
mp 659 30785 30875
intro 30876
= 629 183
imp 30878 89
all 30879
imp 30880 89
imp 30881 89
imp 627 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
imp 639 30887
all 30888
= 30792 0
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
imp 4227 30894
imp 30895 89
imp 30896 89
all 30897
imp 30898 89
ind 639
+ 58 0
= 30901 0
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
imp 622 30906
imp 30907 89
spec 30897 0 3114
* 208 0
+ 30910 0
= 30911 0
spec 30903 0 3114
* 6 0
+ 30914 0
= 30915 1
mul0 208
law 30917
add0 30910
law 30919
subst 30916 30910 0 30918 30920
mp 30912 30913 30921
intro 30922
mp 30905 27049 30923
intro 30924
mp 30908 30909 30925
intro 30926
mp 30899 30900 30927
+ 883 5
= 30929 443
imp 30930 89
all 30931
imp 30932 89
imp 30933 89
imp 24638 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
mp 633 3114 3114
intro 30940
intro 30941
mp 635 3114 30942
intro 30943
dne 30944
+ 22285 5
= 30946 483
imp 30947 89
all 30948
imp 30949 89
imp 30950 89
imp 24724 30951
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
= 6 443
imp 30957 89
= 15612 483
imp 30959 89
all 30960
imp 30961 89
+ 883 183
= 30963 443
imp 30964 89
all 30965
imp 30966 89
imp 30967 89
imp 30962 30968
imp 30969 89
spec 30954 6 3114
imp 11503 89
imp 30972 15637
imp 4255 30973
spec 225 6 3114
spec 30974 443 30975
mp 21417 30976 3114
mp 30958 30977 3114
mp 30962 3114 30978
+ 628 6
= 30980 183
spec 30965 1 3114
+ 880 183
= 30983 1
s 629
s 22271
= 30986 208
refl 30985
law 30988
subst 30987 629 17 3114 30989
addS 628 5
law 30991
subst 30984 30985 183 30990 30992
mp 30981 30982 30993
intro 30994
mp 30967 30979 30995
intro 30996
mp 30970 30971 30997
intro 30998
mp 30956 3114 30999
intro 31000
+ 883 0
= 31002 443
imp 31003 89
all 31004
imp 31005 89
imp 31006 89
imp 22675 31007
imp 31008 89
spec 30954 0 3114
spec 622 127 3114
mp 22675 3114 31011
* 443 208
+ 31013 0
= 31014 183
spec 31004 208 3114
+ 28849 0
= 31017 1
+ 628 443
= 28694 1
+ 64 1
+ 64 183
= 31021 31022
= 1 483
subst 11464 6 443 3114 11466
refl 443
law 31026
subst 31024 443 6 31025 31027
+ 58 6
refl 31029
law 31030
subst 31023 6 443 31028 31031
subst 31020 30980 183 30993 31032
mulS 443 1
law 31034
add0 31013
law 31036
subst 31018 31013 31019 31035 31037
subst 31018 31019 183 31033 31038
mp 31015 31016 31039
intro 31040
mp 31006 31012 31041
intro 31042
mp 31009 31010 31043
intro 31044
mp 30956 3114 31045
intro 31046
mp 30958 31001 31047
intro 31048
dne 31049
mp 30956 3114 31050
intro 31051
gen 31052
mp 632 30945 31053
intro 31054
dne 31055
intro 31056
mp 635 3114 22443
intro 31058
dne 31059
mp 627 31057 31060
mp 30939 3114 31061
intro 31062
gen 31063
mp 638 3114 31064
intro 31065
dne 31066
intro 31067
gen 31068
mp 30889 30928 31069
gen 31070
mp 641 30877 31071
intro 31072
gen 29046
mp 623 31073 31074
intro 31075
spec 213 1 3114
mp 207 31077 29025
intro 31078
gen 31079
mp 618 31076 31080
intro 31081
mp 102 3114 19275
spec 92 1 3114
mp 92 3114 31084
gen 10611
mp 609 31085 31086
intro 31087
mp 612 31083 31088
intro 31089
gen 31090
mp 616 31082 31091
intro 31092
spec 229 1 3114
spec 228 0 31094
mp 604 31095 3114
mp 112 31096 4263
intro 31097
gen 31098
mp 606 31093 31099
intro 31100
+ 995 1
= 31102 69
imp 31103 89
all 31104
imp 31105 89
= 7 995
imp 31107 89
all 31108
imp 31109 89
= 184 18159
imp 31111 89
all 31112
imp 31113 89
+ 18159 1
= 31115 5
imp 31116 89
all 31117
imp 31118 89
imp 31119 201
imp 31114 31120
s 55
spec 4258 31122 4259
spec 31121 59 31123
= 208 31122
spec 14649 31122 14650
= 1 995
= 995 1
= 995 208
refl 31122
law 31130
subst 31129 55 1 10058 31131
subst 31128 208 12380 12398 31132
subst 31128 12380 246 12382 31133
subst 31127 31122 246 31134 31131
subst 12379 246 31122 31135 12399
mp 31125 31126 31136
mp 31110 31124 31137
= 646 69
imp 31139 89
all 31140
imp 31141 89
= 31115 847
imp 31143 89
all 31144
imp 31145 89
= 848 5
imp 31147 89
all 31148
imp 31149 89
imp 31150 31119
imp 31146 31151
+ 18656 1
= 31153 17
imp 31154 89
all 31155
imp 31156 89
= 31153 5
imp 31158 89
all 31159
imp 31160 89
imp 123 31161
imp 31157 31162
all 31163
spec 140 31122 3114
spec 31164 59 31165
spec 31152 59 31166
= 31115 163
imp 31168 89
all 31169
imp 31170 89
imp 123 31171
imp 492 31172
imp 1969 31173
= 31115 782
imp 31175 89
all 31176
imp 31177 89
imp 123 31178
imp 492 31179
imp 2567 31180
all 31181
all 31174
all 31183
spec 504 51 3114
spec 31184 5 31185
spec 31182 1 31186
spec 31174 1 31187
mp 477 3114 3114
intro 31189
intro 31190
mp 565 3114 31191
intro 31192
dne 31193
mp 477 31188 31194
mp 250 31195 28963
mp 107 31196 24598
mp 31106 31167 31197
= 59 59
= 69 1
imp 31200 31150
spec 125 59 3114
spec 31201 59 31202
mp 31199 31203 9955
mp 31142 31198 31204
mp 31106 31138 31205
intro 31206
intro 31207
gen 31208
gen 31209
mp 601 31101 31210
intro 31211
imp 366 592
all 31213
all 31214
imp 4227 592
spec 31214 208 3114
spec 31216 1 31217
mp 4223 31218 4231
gen 31219
intro 31220
all 31216
imp 31214 31222
all 31223
imp 4241 592
all 31225
ind 31214
mp 31226 31227 4269
spec 377 1 3114
imp 16844 333
imp 250 31230
spec 225 51 3114
spec 31231 1 31232
mp 250 31233 28963
refl 51
law 31235
subst 334 51 1 3114 31236
mp 334 3114 31237
intro 31238
mp 16844 31234 31239
mp 333 31229 31240
mp 343 31241 3114
imp 342 556
imp 31243 89
imp 31244 89
all 31245
imp 31246 89
imp 645 592
spec 31248 1 3114
mp 366 31249 3114
spec 16845 1 16846
mp 333 31251 3114
mp 16843 31252 9997
intro 31253
mp 335 31250 31254
imp 296 89
imp 342 31256
imp 31257 89
imp 31258 89
all 31259
imp 31260 89
spec 31259 1 3114
imp 387 261
imp 287 31263
spec 390 5 17656
spec 31264 17 31265
mp 275 31266 3114
mp 287 31267 3114
mp 300 9978 31268
intro 31269
mp 31244 31262 31270
intro 31271
intro 31272
mp 275 31273 9975
intro 31274
mp 342 31275 9983
intro 31276
mp 588 31277 3114
mp 31261 3114 31278
intro 31279
gen 31280
mp 590 31255 31281
intro 31282
dne 31283
intro 31284
mp 366 3114 3114
intro 31286
intro 31287
mp 368 3114 31288
intro 31289
dne 31290
mp 366 31285 31291
intro 31292
mp 333 3114 3114
intro 31294
intro 31295
mp 368 3114 31296
intro 31297
dne 31298
mp 333 31293 31299
intro 31300
mp 369 3114 3114
intro 31302
intro 31303
mp 371 3114 31304
intro 31305
dne 31306
mp 369 31301 31307
intro 31308
mp 371 3114 9972
intro 31310
dne 31311
mp 275 31309 31312
intro 31313
mp 372 31314 3114
mp 31247 3114 31315
intro 31316
gen 31317
mp 374 31242 31318
intro 31319
dne 31320
mp 591 3114 31321
intro 31322
imp 92 89
imp 342 31324
imp 31325 89
spec 589 1 3114
mp 92 9978 31084
intro 31328
mp 31326 31327 31329
intro 31330
mp 591 3114 31331
intro 31332
mp 343 31323 31333
intro 31334
dne 31335
mp 591 3114 31336
intro 31337
* 328 1
= 31339 5
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
imp 586 31344
imp 31345 89
spec 589 328 3114
mp 586 3114 3114
spec 102 328 3114
subst 31343 0 1 10265 31349
mp 31343 31348 31350
intro 31351
mp 31346 31347 31352
intro 31353
mp 591 3114 31354
intro 31355
mp 207 31338 31356
intro 31357
dne 31358
intro 31359
intro 31360
imp 846 592
spec 31362 1 3114
mp 645 31363 10374
intro 31364
gen 31365
mp 31214 31361 31366
intro 31367
gen 31368
intro 31369
gen 31370
mp 31224 31228 31371
mp 31215 31221 31372
mp 593 31212 31373
intro 31374
= 8 51
imp 31376 89
all 31377
imp 31378 89
imp 579 89
imp 31379 31380
imp 333 31381
all 31382
s 328
+ 31384 1
* 328 328
= 31385 31386
imp 31387 89
all 31388
imp 31389 89
= 31385 417
imp 31391 89
all 31392
imp 31393 89
imp 219 31380
imp 333 31395
all 31396
imp 31397 586
imp 31394 31398
imp 575 31399
spec 570 328 3114
spec 31400 51 31401
+ 328 0
= 31403 328
spec 573 0 3114
= 31403 1
+ 51 51
= 1 31407
= 31407 1
s 27413
= 31410 208
refl 31410
law 31412
subst 31411 27413 51 27426 31413
addS 51 0
law 31415
subst 31409 31410 328 31414 31416
refl 31407
law 31418
subst 31408 31407 328 31417 31419
refl 328
law 31421
subst 580 328 31407 31420 31422
+ 31407 0
add0 31407
law 31425
= 31403 12385
refl 31403
law 31428
subst 31427 328 31407 31420 31429
subst 31406 31424 31407 31426 31430
subst 31406 31407 328 31423 31431
mp 31404 31405 31432
intro 31433
mp 575 31402 31434
+ 31384 51
= 31436 31386
spec 31388 51 3114
= 31436 1
+ 51 31407
+ 51 31440
= 1 31386
= 31386 1
* 31407 31407
= 31444 1
+ 31407 31407
+ 31407 1
= 31447 15181
spec 14157 51 14158
spec 31448 31407 31449
* 51 31407
+ 31451 31451
= 31452 1
+ 31407 31451
= 31454 31447
= 31451 1
+ 399 399
= 31457 1
+ 51 399
= 31459 246
refl 31459
law 31461
subst 31460 399 51 14204 31462
+ 1 399
= 31457 31464
refl 31457
law 31466
subst 31465 399 51 14204 31467
subst 31458 31459 31407 31463 31468
spec 14211 51 14217
subst 31456 31457 31407 31469 31470
refl 31454
law 31472
subst 31455 31451 31407 31471 31473
+ 1 31451
= 31452 31475
refl 31452
law 31477
subst 31476 31451 31407 31471 31478
subst 31453 31454 31446 31474 31479
* 31407 1
+ 55 55
= 31481 31482
spec 11496 51 11497
spec 31483 31407 31484
subst 31445 31452 31446 31480 31485
subst 31445 31446 31441 31450 31486
* 31407 328
= 31488 31481
refl 31488
law 31490
subst 31489 328 31407 31420 31491
* 1 328
= 31386 31493
refl 31386
law 31495
subst 31494 328 31407 31420 31496
subst 31443 31488 31444 31492 31497
subst 31443 31444 31441 31487 31498
subst 31442 31386 31441 31499 31496
+ 31440 51
= 31501 1
+ 31407 51
+ 51 31503
= 31504 246
spec 31448 51 31449
refl 31504
law 31507
subst 31505 31503 31440 31506 31508
+ 31440 1
+ 51 31447
= 31510 31511
spec 14157 31407 14158
spec 31512 51 31513
subst 31502 31504 31441 31509 31514
= 31436 12380
= 31384 1
s 31407
= 1 31503
= 31503 1
s 31424
= 31521 208
refl 31521
law 31523
subst 31522 31424 31407 31426 31524
addS 31407 0
law 31526
subst 31520 31521 31518 31525 31527
refl 31503
law 31529
subst 31519 31503 31518 31528 31530
= 31384 208
refl 31384
law 31533
subst 31532 328 31407 31420 31534
subst 31517 31518 31503 31531 31535
subst 31517 31503 31440 31506 31536
refl 31436
law 31538
subst 31516 31384 31440 31537 31539
subst 31439 31501 31441 31515 31540
subst 31439 31441 31386 31500 31541
mp 31437 31438 31542
intro 31543
mp 31390 31435 31544
= 329 51
imp 31546 89
all 31547
imp 31548 89
spec 196 51 3114
imp 123 333
imp 477 31551
all 31552
spec 140 328 3114
spec 31553 1 31554
spec 31552 51 31555
mp 333 31556 3114
mp 31379 31557 3114
mp 31549 31550 31558
intro 31559
intro 31560
intro 31561
gen 31562
mp 31383 31545 31563
mp 586 31375 31564
intro 31565
= 423 142
imp 31567 89
all 31568
imp 31569 89
= 484 417
imp 31571 89
all 31572
imp 31573 89
imp 31574 89
imp 31570 31575
imp 31576 89
imp 31577 123
all 31578
imp 31579 556
imp 333 31580
all 31581
imp 31582 89
imp 477 31583
imp 31584 89
imp 566 31585
imp 31585 566
imp 31587 89
imp 31586 31588
spec 554 5 3114
mp 31587 3114 3114
intro 31591
intro 31592
mp 31589 31590 31593
intro 31594
dne 31595
imp 1108 31256
imp 333 31597
spec 31598 1 3114
mp 333 31599 3114
imp 4255 89
imp 31601 1108
spec 412 5 3114
spec 31602 1 31603
imp 31577 89
all 31605
spec 465 17 3114
= 484 142
imp 31608 89
all 31609
imp 31610 89
spec 196 127 3114
* 443 443
+ 31613 1
= 31614 142
imp 31615 89
all 31616
imp 31617 89
= 484 31613
imp 31619 89
all 31620
imp 31621 89
* 483 483
= 2865 31623
imp 31624 89
all 31625
imp 31626 89
+ 31623 1
= 31628 5
imp 31629 89
all 31630
imp 31631 89
imp 31632 28593
imp 31627 31633
= 2815 17
imp 31635 89
all 31636
imp 31637 89
= 2815 5
imp 31639 89
all 31640
imp 31641 89
imp 123 31642
imp 31638 31643
all 31644
* 183 183
spec 140 443 3114
spec 31645 31646 31647
spec 31634 127 31648
mp 31622 31649 3114
= 31614 414
imp 31651 89
all 31652
imp 31653 89
= 31628 519
imp 31655 89
all 31656
imp 31657 89
= 520 5
imp 31659 89
all 31660
imp 31661 89
imp 31662 31632
imp 31658 31663
* 875 875
+ 31665 1
= 31666 17
imp 31667 89
all 31668
imp 31669 89
= 31666 5
imp 31671 89
all 31672
imp 31673 89
imp 123 31674
imp 31670 31675
all 31676
spec 140 31646 3114
spec 31677 26190 31678
spec 31664 127 31679
= 31628 69
imp 31681 89
all 31682
imp 31683 89
imp 18327 31684
imp 18323 31685
= 2865 127
imp 31687 89
all 31688
imp 31689 89
= 28735 163
imp 31691 89
all 31692
imp 31693 89
imp 123 31694
imp 31690 31695
all 31696
= 2815 127
imp 31698 89
all 31699
imp 31700 89
= 28804 163
imp 31702 89
all 31703
imp 31704 89
imp 123 31705
imp 31701 31706
all 31707
all 31708
spec 172 183 3114
spec 31709 1 31710
spec 31697 183 31711
spec 31686 1 31712
imp 136 18327
imp 488 31714
= 2865 17
imp 31716 89
all 31717
imp 31718 89
imp 123 28593
imp 31719 31720
all 31721
spec 140 183 3114
spec 31722 5 31723
spec 31715 1 31724
mp 4251 31725 3114
= 423 288
imp 31727 89
all 31728
imp 31729 89
= 2865 417
imp 31731 89
all 31732
imp 31733 89
imp 31734 89
imp 31730 31735
imp 31736 89
imp 31737 136
spec 31738 1 3114
mp 31577 31739 3114
mp 123 31726 31740
mp 4255 31713 31741
mp 4255 31742 31741
mp 31654 31680 31743
mp 31570 3114 3114
intro 31745
intro 31746
mp 31576 3114 31747
intro 31748
dne 31749
mp 31570 31744 31750
mp 31618 31650 31751
mp 31611 31612 31752
mp 89 3114 31753
intro 31754
gen 31755
mp 31606 31607 31756
intro 31757
dne 31758
intro 31759
mp 410 31604 31760
mp 219 31600 31761
mp 300 31762 3114
intro 31763
intro 31764
intro 31765
gen 31766
mp 31582 31189 31767
intro 31768
mp 31585 31596 31769
intro 31770
intro 31771
intro 31772
gen 31773
gen 31774
mp 571 31566 31775
intro 31776
mp 341 3114 31296
intro 31778
dne 31779
mp 333 3114 31780
imp 536 89
all 31782
spec 465 5 3114
imp 4255 343
imp 1969 31785
imp 387 31786
spec 481 5 3114
spec 31787 17 31788
mp 287 31789 3114
mp 477 31790 3114
imp 201 4255
imp 28437 31792
spec 18330 208 18331
spec 31793 17 31794
spec 22595 1 22596
imp 31577 136
spec 31797 1 3114
mp 536 31798 3114
mp 123 31796 31799
mp 188 31795 31800
imp 31577 846
spec 517 17 3114
mp 1969 31803 14003
spec 31802 1 31804
mp 536 31805 3114
mp 645 31801 31806
mp 1482 31791 31807
mp 1975 31808 3114
mp 89 3114 31809
intro 31810
gen 31811
mp 31783 31784 31812
intro 31813
dne 31814
intro 31815
intro 31816
intro 31817
gen 31818
mp 546 31781 31819
intro 31820
intro 31821
mp 550 3114 31822
mp 333 31229 3114
mp 343 31824 3114
imp 31737 123
all 31826
imp 31827 31256
imp 333 31828
spec 31829 1 3114
mp 1969 13997 3114
mp 666 13995 31831
mp 13994 31832 14006
intro 31833
mp 1606 9960 31834
mp 206 31835 28960
intro 31836
mp 4582 28959 31837
mp 250 31233 31838
imp 4255 916
spec 204 5 3114
spec 31840 17 31841
mp 1482 31842 3114
subst 27519 51 1 9997 23162
subst 9950 59 5 31844 9955
subst 915 59 17 3114 31845
mp 953 31843 31846
intro 31847
mp 334 31848 31237
intro 31849
mp 16844 31839 31850
mp 333 31830 31851
= 520 142
imp 31853 89
all 31854
imp 31855 89
+ 23708 1
= 31857 288
imp 31858 89
all 31859
imp 31860 89
imp 31861 31738
= 520 1028
imp 31863 89
all 31864
imp 31865 89
= 423 1028
imp 31867 89
all 31868
imp 31869 89
= 2815 417
imp 31871 89
all 31872
imp 31873 89
imp 31874 89
imp 31870 31875
imp 31876 89
imp 31877 123
imp 31866 31878
all 31879
spec 540 127 3114
spec 31880 5 31881
spec 31862 1 31882
all 850
imp 31884 89
= 520 847
imp 31886 89
all 31887
imp 31888 89
= 31857 899
imp 31890 89
all 31891
imp 31892 89
= 28101 5
imp 31894 89
all 31895
imp 31896 89
= 31857 5
imp 31898 89
all 31899
imp 31900 89
imp 31897 31901
imp 31893 31902
+ 23729 1
= 31904 17
imp 31905 89
all 31906
imp 31907 89
= 31904 5
imp 31909 89
all 31910
imp 31911 89
imp 123 31912
imp 31908 31913
all 31914
spec 140 414 3114
spec 31915 69 31916
spec 31903 127 31917
= 31857 782
imp 31919 89
all 31920
imp 31921 89
imp 136 31922
imp 25465 31923
= 143 288
imp 31925 89
all 31926
imp 31927 89
= 162 749
imp 31929 89
all 31930
imp 31931 89
imp 123 31932
imp 31928 31933
all 31934
= 28006 163
imp 31936 89
all 31937
imp 31938 89
imp 123 31939
imp 28429 31940
all 31941
all 31942
spec 172 5 3114
spec 31943 17 31944
spec 31935 5 31945
spec 31924 5 31946
imp 132 89
imp 27080 1161
spec 221 17 3114
spec 31949 5 31950
mp 31948 31951 3114
mp 984 31947 31952
mp 21409 31953 21411
mp 31889 31918 31954
= 69 127
imp 28152 31897
spec 125 69 3114
spec 31957 127 31958
mp 31956 31959 3114
mp 31885 31955 31960
mp 31856 31883 31961
mp 31577 31962 3114
intro 31963
gen 31964
mp 31579 31852 31965
mp 300 31966 9959
mp 89 3114 31967
intro 31968
all 31797
spec 31829 5 3114
mp 477 31971 3114
= 31857 142
imp 31973 89
all 31974
imp 31975 89
= 31904 288
imp 31977 89
all 31978
imp 31979 89
imp 31737 1378
imp 31980 31981
spec 31880 17 31881
spec 31982 1 31983
= 31857 847
imp 31985 89
all 31986
imp 31987 89
= 31904 899
imp 31989 89
all 31990
imp 31991 89
imp 31897 31912
imp 31992 31993
+ 23798 1
= 31995 17
imp 31996 89
all 31997
imp 31998 89
= 31995 5
imp 32000 89
all 32001
imp 32002 89
imp 123 32003
imp 31999 32004
all 32005
spec 140 519 3114
spec 32006 69 32007
spec 31994 127 32008
= 31904 782
imp 32010 89
all 32011
imp 32012 89
imp 1378 32013
imp 22667 32014
= 28006 749
imp 32016 89
all 32017
imp 32018 89
imp 123 32019
imp 30528 32020
all 32021
= 13163 127
imp 32023 89
all 32024
imp 32025 89
= 30471 163
imp 32027 89
all 32028
imp 32029 89
imp 123 32030
imp 32026 32031
all 32032
all 32033
spec 172 17 3114
spec 32034 17 32035
spec 32022 17 32036
spec 32015 5 32037
mp 24659 32038 24718
mp 132 32039 3114
mp 31988 32009 32040
mp 31885 32041 31960
mp 31976 31984 32042
mp 31577 32043 3114
intro 32044
gen 32045
mp 31970 31972 32046
mp 287 32047 3114
mp 89 3114 32048
intro 32049
mp 215 31969 32050
intro 32051
dne 32052
mp 89 3114 32053
intro 32054
gen 32055
mp 274 3114 32056
intro 32057
dne 32058
intro 32059
mp 366 32060 31291
intro 32061
mp 333 32062 31299
intro 32063
mp 369 32064 31307
intro 32065
mp 275 32066 31312
intro 32067
mp 372 32068 3114
mp 89 3114 32069
intro 32070
gen 32071
mp 374 31825 32072
intro 32073
dne 32074
intro 32075
dne 32076
intro 32077
mp 546 3114 3114
intro 32079
intro 32080
mp 548 3114 32081
intro 32082
dne 32083
mp 546 32078 32084
intro 32085
mp 548 3114 31296
intro 32087
dne 32088
mp 333 32086 32089
intro 32090
mp 549 32091 3114
intro 32092
mp 551 31823 32093
intro 32094
gen 32095
mp 555 31777 32096
intro 32097
spec 412 1 3114
spec 411 5 32099
= 529 127
imp 32101 89
all 32102
imp 32103 89
spec 196 17 3114
+ 417 1
= 32106 127
imp 32107 89
all 32108
imp 32109 89
= 484 31646
imp 32111 89
all 32112
imp 32113 89
+ 31646 1
= 32115 5
imp 32116 89
all 32117
imp 32118 89
imp 32119 18327
imp 32114 32120
spec 31722 26207 31723
spec 32121 17 32122
mp 533 3114 3114
intro 32124
intro 32125
mp 535 3114 32126
intro 32127
dne 32128
mp 533 32123 32129
= 32106 519
imp 32131 89
all 32132
imp 32133 89
= 32115 23708
imp 32135 89
all 32136
imp 32137 89
imp 31901 32119
imp 32138 32139
= 31614 17
imp 32141 89
all 32142
imp 32143 89
= 31614 5
imp 32145 89
all 32146
imp 32147 89
imp 123 32148
imp 32144 32149
all 32150
spec 140 26207 3114
spec 32151 414 32152
spec 32140 17 32153
= 32115 163
imp 32155 89
all 32156
imp 32157 89
imp 201 32158
imp 1482 32159
+ 25691 1
= 32161 782
imp 32162 89
all 32163
imp 32164 89
imp 123 32165
imp 20881 32166
all 32167
+ 25535 1
= 32169 163
imp 32170 89
all 32171
imp 32172 89
imp 123 32173
imp 488 32174
all 32175
all 32176
spec 172 208 3114
spec 32177 5 32178
spec 32168 208 32179
spec 32160 5 32180
mp 366 32181 3114
mp 366 32182 3114
mp 32134 32154 32183
mp 524 32184 3114
mp 32110 32130 32185
mp 32104 32105 32186
intro 32187
mp 367 32100 32188
intro 32189
intro 32190
gen 32191
gen 32192
gen 32193
mp 541 32098 32194
intro 32195
imp 536 645
imp 1969 32197
spec 514 5 3114
spec 32198 1 32199
mp 477 32200 3114
mp 442 32201 3114
intro 32202
gen 32203
intro 32204
gen 32205
mp 518 32196 32206
intro 32207
imp 1112 645
spec 408 5 3114
spec 32209 1 32210
= 520 17
imp 32212 89
all 32213
imp 32214 89
= 184 519
imp 32216 89
all 32217
imp 32218 89
= 529 23708
imp 32220 89
all 32221
imp 32222 89
imp 31901 4255
imp 32223 32224
spec 18330 414 18331
spec 32225 5 32226
spec 510 5 3114
mp 477 32228 3114
mp 32219 32227 32229
= 520 414
imp 32231 89
all 32232
imp 32233 89
= 31857 519
imp 32235 89
all 32236
imp 32237 89
imp 31662 31901
imp 32238 32239
spec 31915 26190 31916
spec 32240 5 32241
= 31857 69
imp 32243 89
all 32244
imp 32245 89
imp 136 32246
imp 132 32247
spec 31943 1 31944
spec 170 5 32249
spec 32248 1 32250
mp 123 32251 3114
mp 123 32252 3114
mp 32234 32242 32253
mp 435 3114 3114
intro 32255
intro 32256
mp 441 3114 32257
intro 32258
dne 32259
mp 435 32254 32260
mp 32215 32230 32261
mp 21454 21455 32262
intro 32263
mp 215 32211 32264
intro 32265
intro 32266
gen 32267
gen 32268
mp 515 32208 32269
intro 32270
= 31102 414
imp 32272 89
all 32273
imp 32274 89
spec 31121 26190 31123
mp 31110 32276 31137
= 31115 519
imp 32278 89
all 32279
imp 32280 89
imp 31662 31119
imp 32281 32282
spec 31164 26190 31165
spec 32283 26190 32284
= 31115 69
imp 32286 89
all 32287
imp 32288 89
imp 123 32289
imp 492 32290
imp 477 32291
spec 31184 1 31185
spec 31183 1 32293
spec 32292 1 32294
mp 333 32295 3114
spec 4595 1 4600
mp 4593 32297 4602
mp 333 32298 3114
mp 250 32296 32299
mp 107 32300 24598
mp 32275 32285 32301
= 26190 26190
= 414 1
imp 32304 31662
spec 125 26190 3114
spec 32305 26190 32306
refl 26190
law 32308
mp 32303 32307 32309
mp 427 32302 32310
mp 32275 32277 32311
intro 32312
gen 32313
mp 511 32271 32314
intro 32315
= 494 25535
imp 32317 89
all 32318
imp 32319 89
s 11546
+ 32321 1
= 32322 21070
imp 32323 89
all 32324
imp 32325 89
+ 21070 1
= 32327 5
imp 32328 89
all 32329
imp 32330 89
= 32322 5
imp 32332 89
all 32333
imp 32334 89
imp 32331 32335
imp 32326 32336
= 11702 17
imp 32338 89
all 32339
imp 32340 89
= 11702 5
imp 32342 89
all 32343
imp 32344 89
imp 123 32345
imp 32341 32346
all 32347
spec 140 14845 3114
spec 32348 6318 32349
spec 32337 70 32350
+ 161 51
+ 32352 1
= 32353 25535
imp 32354 89
all 32355
imp 32356 89
= 494 32352
imp 32358 89
all 32359
imp 32360 89
+ 11546 51
= 32322 32362
imp 32363 89
all 32364
imp 32365 89
+ 32362 1
= 32367 5
imp 32368 89
all 32369
imp 32370 89
imp 32371 32335
imp 32366 32372
spec 32348 14848 32349
spec 32373 6318 32374
= 14845 14848
= 493 1
imp 32377 32335
spec 125 14845 3114
spec 32378 14848 32379
= 1 32352
= 32352 1
= 32352 12380
refl 14848
law 32384
subst 32383 163 9636 15266 32385
subst 32382 14864 15284 15291 32386
subst 32381 14848 15284 32387 32385
s 9636
= 1 15288
= 15288 1
+ 1643 0
s 32392
= 32393 208
add0 9636
law 32395
refl 14870
law 32397
subst 32394 14869 9636 32396 32398
addS 9636 0
law 32400
subst 32391 14870 32389 32399 32401
refl 14864
law 32403
subst 32390 14864 32389 32402 32404
= 493 208
refl 14845
law 32407
subst 32406 163 9636 15266 32408
subst 32377 32389 14864 32405 32409
subst 32377 14864 15284 15291 32410
subst 32377 15284 14848 32388 32411
mp 32376 32380 32412
mp 32361 32375 32413
+ 161 17
+ 32415 1
= 32416 25535
imp 32417 89
all 32418
imp 32419 89
= 32353 32415
imp 32421 89
all 32422
imp 32423 89
+ 11546 127
= 32367 32425
imp 32426 89
all 32427
imp 32428 89
+ 32425 1
= 32430 5
imp 32431 89
all 32432
imp 32433 89
imp 32434 32371
imp 32429 32435
+ 11700 51
+ 32437 1
= 32438 17
imp 32439 89
all 32440
imp 32441 89
= 32438 5
imp 32443 89
all 32444
imp 32445 89
imp 123 32446
imp 32442 32447
all 32448
+ 163 5
spec 140 14848 3114
spec 32449 32450 32451
spec 32436 6318 32452
= 162 161
imp 32454 89
all 32455
imp 32456 89
+ 11546 1
= 32458 11546
imp 32459 89
all 32460
imp 32461 89
+ 11546 5
= 32367 32463
imp 32464 89
all 32465
imp 32466 89
imp 250 32467
imp 32462 32468
+ 11700 1
= 32470 11700
imp 32471 89
all 32472
imp 32473 89
+ 11700 17
+ 32475 1
= 32476 15674
imp 32477 89
all 32478
imp 32479 89
imp 123 32480
imp 32474 32481
all 32482
+ 2000 1
= 32484 127
imp 32485 89
all 32486
imp 32487 89
+ 2000 17
+ 32489 1
= 32490 150
imp 32491 89
all 32492
imp 32493 89
imp 123 32494
imp 32488 32495
all 32496
all 32497
spec 159 163 3114
spec 32498 163 32499
spec 32483 51 32500
spec 32469 5 32501
spec 107 163 3114
mp 32457 32502 32503
mp 492 32504 3114
mp 32424 32453 32505
= 32450 6318
= 32415 1
imp 32508 32434
spec 125 32450 3114
spec 32509 6318 32510
= 1 25535
subst 32512 6318 25845 25989 25987
+ 9636 5
spec 15198 5 15199
= 32415 42
refl 32450
law 32517
subst 32516 163 9636 15266 32518
subst 32508 32514 25845 32515 32519
subst 32508 25845 6318 32513 32520
mp 32507 32511 32521
mp 32420 32506 32522
mp 32357 32414 32523
mp 32320 32351 32524
= 2865 142
imp 32526 89
all 32527
imp 32528 89
= 32327 782
imp 32530 89
all 32531
imp 32532 89
imp 136 32533
imp 32529 32534
= 2815 288
imp 32536 89
all 32537
imp 32538 89
= 28804 749
imp 32540 89
all 32541
imp 32542 89
imp 123 32543
imp 32539 32544
all 32545
= 3219 127
imp 32547 89
all 32548
imp 32549 89
= 28876 163
imp 32551 89
all 32552
imp 32553 89
imp 123 32554
imp 32550 32555
all 32556
all 32557
spec 172 443 3114
spec 32558 17 32559
spec 32546 5 32560
spec 32535 1 32561
mp 488 32562 3114
mp 123 32563 3114
mp 32173 32525 32564
intro 32565
intro 32566
intro 32567
gen 32568
gen 32569
gen 32570
gen 32571
mp 505 32316 32572
intro 32573
= 17 51
imp 32575 89
imp 916 343
imp 32576 32577
imp 387 32578
spec 472 5 3114
spec 32579 1 32580
mp 261 32581 3114
= 51 5
spec 16845 5 16846
mp 477 32584 3114
subst 560 5 51 3114 10028
mp 32583 32585 32586
intro 32587
mp 468 32582 32588
spec 31840 1 31841
mp 201 32590 3114
mp 202 32589 32591
intro 32592
intro 32593
intro 32594
gen 32595
gen 32596
mp 482 32574 32597
intro 32598
mp 339 3114 3114
intro 32600
intro 32601
mp 341 3114 32602
intro 32603
dne 32604
spec 338 5 32605
mp 261 32606 3114
mp 468 32607 3114
mp 119 3114 32608
intro 32609
intro 32610
intro 32611
intro 32612
gen 32613
gen 32614
mp 473 32599 32615
intro 32616
= 423 183
imp 32618 89
all 32619
imp 32620 89
= 15612 417
imp 32622 89
all 32623
imp 32624 89
imp 32625 89
imp 32621 32626
imp 32627 89
imp 32628 89
all 32629
imp 32630 89
imp 465 32631
all 32632
= 423 0
imp 32634 89
all 32635
imp 32636 89
= 246 417
imp 32638 89
all 32639
imp 32640 89
imp 32641 89
imp 32637 32642
imp 32643 89
imp 32644 89
all 32645
imp 32646 89
ind 465
spec 32645 0 3114
mp 406 32649 3114
intro 32650
mp 32647 32648 32651
= 423 483
imp 32653 89
all 32654
imp 32655 89
= 15640 417
imp 32657 89
all 32658
imp 32659 89
imp 32660 89
imp 32656 32661
imp 32662 89
imp 32663 89
all 32664
imp 32665 89
imp 536 32666
spec 461 5 3114
spec 32667 1 32668
mp 442 32669 3114
mp 459 3114 32670
intro 32671
gen 32672
mp 464 3114 32673
intro 32674
dne 32675
intro 32676
gen 32677
mp 32633 32652 32678
mp 466 32617 32679
intro 32680
= 32106 183
imp 32682 89
all 32683
imp 32684 89
* 1036 1036
= 15612 32686
imp 32687 89
all 32688
imp 32689 89
imp 32690 89
imp 32685 32691
imp 32692 89
spec 457 208 3114
* 1038 1038
= 7 32695
imp 32696 89
all 32697
imp 32698 89
imp 32699 89
imp 32119 32700
imp 32701 89
= 8 31646
imp 32703 89
all 32704
imp 32705 89
imp 32706 26576
imp 32119 32707
spec 229 26207 3114
spec 32708 6 32709
imp 15637 89
imp 32711 27009
spec 412 6 3114
spec 32712 26207 32713
mp 32626 32714 3114
mp 32685 32710 32715
mp 439 3114 3114
intro 32717
intro 32718
mp 441 3114 32719
intro 32720
dne 32721
mp 439 32716 32722
spec 430 208 3114
subst 32702 26207 6 32723 32724
mp 32693 32694 32725
intro 32726
mp 459 3114 32727
intro 32728
spec 457 1 3114
imp 136 31662
imp 524 32731
= 31857 17
imp 32733 89
all 32734
imp 32735 89
imp 123 31901
imp 32736 32737
all 32738
spec 140 26190 3114
spec 32739 5 32740
spec 32732 6 32741
mp 435 32742 32260
spec 117 5 3114
mp 22060 32743 32744
mp 32621 3114 32745
mp 32625 32746 3114
intro 32747
mp 32628 32730 32748
intro 32749
mp 459 3114 32750
intro 32751
mp 32626 32729 32752
intro 32753
dne 32754
intro 32755
gen 32756
gen 32757
mp 462 32681 32758
intro 32759
spec 107 26190 3114
mp 427 3114 32761
spec 421 1 3114
mp 421 32762 32763
intro 32764
gen 32765
mp 431 32760 32766
intro 32767
s 26190
+ 1 1
+ 32769 32770
= 32771 26207
spec 419 32770 3114
+ 5 5
+ 415 32774
= 32775 1
= 1 417
subst 32777 26207 26393 26639 26636
+ 26826 32770
+ 51 414
+ 32780 32774
= 32781 1
+ 26190 32770
+ 51 32783
+ 414 32774
+ 51 32785
= 32786 246
= 32785 1
+ 26190 1
+ 1 32789
+ 414 5
+ 5 32791
= 32792 8
spec 26834 1 26835
refl 32790
law 32795
subst 32793 32789 26391 32794 32796
spec 26424 1 26425
subst 32788 32790 26392 32797 32798
refl 32784
law 32800
subst 32787 32783 26392 32799 32801
+ 32780 1
= 32803 26260
spec 14157 26190 14158
spec 32804 32770 32805
subst 32782 32784 26393 32802 32806
+ 1 32774
= 32775 32808
= 415 1
= 1 26831
= 26831 1
+ 26190 0
s 32813
+ 414 0
s 32815
= 32816 208
add0 26190
law 32818
refl 32814
law 32820
subst 32817 32813 26190 32819 32821
addS 26190 0
law 32823
subst 32812 32814 32769 32822 32824
refl 26829
law 32826
subst 32811 26829 32769 32825 32827
subst 32810 26829 26826 26836 32828
refl 32771
law 32830
subst 32809 32769 26826 32829 32831
subst 32776 32779 26393 32807 32832
subst 32776 26393 26207 32778 32833
mp 32772 32773 32834
intro 32835
gen 32836
mp 422 32768 32837
intro 32838
mp 201 3114 28930
intro 32840
dne 32841
intro 32842
gen 32843
gen 32844
mp 413 32839 32845
intro 32846
spec 224 5 24840
mp 219 32848 30573
imp 915 136
spec 125 5 3114
spec 32850 1 32851
subst 336 1 5 3114 9996
mp 119 32852 32853
mp 123 3114 32854
intro 32855
mp 344 32849 32856
intro 32857
gen 32858
gen 32859
mp 409 32847 32860
intro 32861
+ 393 0
= 32863 0
spec 396 0 3114
= 32863 1
= 32863 12385
mul0 0
law 32868
refl 32863
law 32870
subst 32867 393 0 32869 32871
subst 32866 27437 0 27439 32872
mp 32864 32865 32873
intro 32874
mp 398 3114 32875
= 27413 399
spec 401 0 3114
subst 27416 51 399 27271 27426
mp 32877 32878 32879
intro 32880
mp 403 32876 32881
intro 32882
mp 406 32862 32883
intro 32884
= 7195 17
spec 30323 59 3114
* 288 69
= 32888 1
* 8016 5
= 32890 1
= 32890 64
refl 7194
law 32893
subst 32892 782 127 3114 32894
subst 32891 379 17 3114 32895
= 1 32890
* 288 70
= 18836 32898
spec 5179 5 5180
spec 32899 1 32900
subst 32897 7194 7195 32901 32894
subst 32889 7194 17 32896 32902
mp 32886 32887 32903
intro 32904
mp 30325 3114 32905
intro 32906
gen 32907
mp 382 3114 32908
intro 32909
dne 32910
mp 17356 3114 32911
intro 32912
gen 32913
mp 382 3114 32914
intro 32915
dne 32916
intro 32917
intro 32918
gen 32919
gen 32920
gen 32921
mp 392 32885 32922
intro 32923
spec 355 1 3114
mp 333 32925 3114
mp 343 32926 3114
imp 645 89
imp 333 32928
imp 32929 89
imp 32930 89
imp 300 32931
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
spec 32934 1 3114
spec 360 5 9945
mp 275 32938 3114
= 0 5
spec 4583 5 4584
spec 4595 5 4600
mp 4593 32942 4602
mp 477 32943 3114
mp 492 32941 32944
mp 32940 32945 19016
intro 32946
mp 358 32939 32947
mp 206 32948 28960
intro 32949
mp 4582 28959 32950
mp 250 31233 32951
mp 16844 32952 31239
mp 333 3114 32953
spec 264 1 3114
spec 263 5 32955
mp 275 32956 3114
mp 358 32957 32947
mp 219 32848 32958
mp 344 32959 3114
mp 366 32954 32960
intro 32961
mp 369 9970 32962
intro 32963
mp 372 32937 32964
intro 32965
intro 32966
mp 344 3114 3114
intro 32968
intro 32969
mp 346 3114 32970
intro 32971
dne 32972
mp 344 32967 32973
intro 32974
mp 335 3114 3114
intro 32976
intro 32977
mp 346 3114 32978
intro 32979
dne 32980
mp 335 32975 32981
intro 32982
mp 347 3114 3114
intro 32984
intro 32985
mp 349 3114 32986
intro 32987
dne 32988
mp 347 32983 32989
intro 32990
mp 349 3114 9972
intro 32992
dne 32993
mp 275 32991 32994
intro 32995
mp 350 32996 3114
mp 32936 3114 32997
intro 32998
gen 32999
mp 352 32927 33000
intro 33001
dne 33002
intro 33003
intro 33004
gen 33005
mp 378 32924 33006
intro 33007
subst 275 5 0 3114 3114
mp 269 19017 33009
mp 206 3114 33010
intro 33011
intro 33012
intro 33013
gen 33014
gen 33015
mp 362 33008 33016
intro 33017
imp 560 89
imp 33019 89
imp 335 33020
imp 33021 89
imp 33022 89
imp 300 33023
imp 33024 89
imp 33025 89
all 33026
imp 33027 89
spec 33026 1 3114
mp 344 32976 3114
intro 33030
mp 347 9970 33031
intro 33032
mp 350 33029 33033
intro 33034
mp 33028 3114 33035
intro 33036
dne 33037
intro 33038
intro 33039
gen 33040
mp 339 31294 33041
intro 33042
mp 342 3114 33043
intro 33044
dne 33045
intro 33046
intro 33047
gen 33048
mp 356 33018 33049
intro 33050
+ 11508 1
= 33052 11504
imp 33053 89
all 33054
imp 33055 89
= 13223 18
imp 33057 89
all 33058
imp 33059 89
imp 33060 22615
all 33061
spec 181 5 3114
spec 33062 1 33063
spec 179 51 33064
= 184 11504
imp 33066 89
all 33067
imp 33068 89
= 33052 183
imp 33070 89
all 33071
imp 33072 89
+ 13174 1
= 33074 443
imp 33075 89
all 33076
imp 33077 89
= 33074 5
imp 33079 89
all 33080
imp 33081 89
imp 4255 33082
imp 33078 33083
+ 13210 1
= 33085 17
imp 33086 89
all 33087
imp 33088 89
= 33085 5
imp 33090 89
all 33091
imp 33092 89
imp 123 33093
imp 33089 33094
all 33095
spec 140 11504 3114
spec 33096 6 33097
spec 33084 12380 33098
= 11504 6
imp 11510 33082
spec 125 11504 3114
spec 33101 6 33102
subst 11464 6 11470 11527 11466
subst 11510 11470 6 33104 11507
mp 33100 33103 33105
mp 33073 33099 33106
= 7 11504
imp 33108 89
all 33109
imp 33110 89
spec 31793 12380 31794
mp 188 33112 3114
= 208 12380
spec 14649 12380 14650
subst 12383 12380 246 12382 12397
subst 12379 246 12380 33116 12399
mp 33114 33115 33117
mp 33111 33113 33118
mp 33069 33107 33119
mp 33056 33065 33120
intro 33121
gen 33122
gen 33123
mp 327 33051 33124
intro 33125
imp 300 915
imp 387 33127
spec 278 5 3114
spec 33128 1 33129
mp 315 3114 3114
intro 33131
intro 33132
mp 317 3114 33133
intro 33134
dne 33135
mp 312 3114 3114
intro 33137
intro 33138
mp 314 33136 33139
intro 33140
dne 33141
spec 311 5 33142
mp 283 33143 18795
mp 287 33144 18810
mp 261 33130 33145
mp 317 3114 29205
intro 33147
dne 33148
mp 296 30686 33149
mp 314 33136 29217
intro 33151
dne 33152
mp 300 33150 33153
mp 275 33146 33154
intro 33155
intro 33156
gen 33157
gen 33158
gen 33159
gen 33160
mp 324 33126 33161
intro 33162
imp 207 136
imp 387 33164
spec 264 5 3114
spec 33165 1 33166
mp 261 33167 3114
mp 207 33168 3114
mp 123 22292 33169
mp 358 32957 3114
mp 219 33170 33171
mp 119 3114 33172
intro 33173
subst 119 0 5 19016 3114
intro 33175
= 48 17
imp 33177 89
all 33178
imp 33179 89
spec 270 5 3114
subst 300 1 0 3114 3114
mp 33180 33181 33182
mp 357 33176 33183
subst 336 1 5 33184 9996
mp 119 3114 33185
intro 33186
mp 207 33174 33187
intro 33188
dne 33189
mp 119 3114 33190
intro 33191
subst 915 0 1 10265 3114
intro 33193
mp 206 33194 33010
mp 119 3114 33195
intro 33196
mp 358 33192 33197
intro 33198
dne 33199
intro 33200
intro 33201
gen 33202
gen 33203
mp 279 33163 33204
intro 33205
subst 12318 48 5 3114 12320
subst 915 48 0 10300 33207
mp 357 3114 33208
intro 33209
gen 33210
mp 268 3114 33211
intro 33212
dne 33213
intro 33214
gen 33215
mp 271 33206 33216
intro 33217
= 27906 17
imp 33219 89
all 33220
imp 33221 89
= 128 163
imp 33223 89
all 33224
imp 33225 89
= 143 161
imp 33227 89
all 33228
imp 33229 89
= 162 5
imp 33231 89
all 33232
imp 33233 89
imp 33234 1378
imp 33230 33235
spec 21222 70 21223
spec 33236 5 33237
= 143 782
imp 33239 89
all 33240
imp 33241 89
imp 250 33242
spec 256 17 3114
spec 33243 1 33244
mp 250 33245 28963
mp 33226 33238 33246
imp 29420 33234
spec 125 70 3114
spec 33248 5 33249
mp 258 33250 3114
mp 33222 33247 33251
intro 33252
= 163 379
subst 33254 1 0 3114 17590
subst 29420 13939 0 27958 33255
subst 915 70 0 33256 18858
mp 357 3114 33257
intro 33258
mp 207 33253 33259
mp 132 3114 33260
intro 33261
gen 33262
mp 260 3114 33263
intro 33264
dne 33265
intro 33266
intro 33267
gen 33268
gen 33269
mp 265 33218 33270
intro 33271
+ 17506 1
= 33273 69
imp 33274 89
all 33275
imp 33276 89
= 25 17506
imp 33278 89
all 33279
imp 33280 89
= 128 23899
imp 33282 89
all 33283
imp 33284 89
+ 23899 1
= 33286 5
imp 33287 89
all 33288
imp 33289 89
imp 33290 136
imp 33285 33291
spec 22618 14174 22619
spec 33292 59 33293
= 5 14174
spec 32850 14174 32851
= 1 17506
refl 14174
law 33298
subst 33297 14174 5 23162 33299
mp 33295 33296 33300
mp 33281 33294 33301
= 33286 163
imp 33303 89
all 33304
imp 33305 89
imp 250 33306
imp 24659 33307
= 162 782
imp 33309 89
all 33310
imp 33311 89
imp 123 33312
imp 22667 33313
all 33314
spec 31943 5 31944
spec 33315 51 33316
spec 33308 1 33317
mp 21409 33318 21411
mp 250 33319 3114
mp 33277 33302 33320
intro 33321
gen 33322
gen 33323
mp 257 33272 33324
intro 33325
= 236 235
= 235 19370
imp 33328 27621
imp 25465 33329
= 19370 236
imp 33331 914
imp 22615 33332
all 33333
spec 241 5 3114
spec 33334 17 33335
spec 33330 1 33336
mp 984 33337 31952
= 1 14108
refl 235
law 33340
subst 33339 235 236 3114 33341
mp 33327 33338 33342
subst 560 5 17 33343 10028
mp 37 3114 33344
intro 33345
= 19370 235
imp 33347 17923
imp 147 33348
* 142 208
= 33350 236
imp 33351 28220
imp 21219 33352
all 33353
spec 241 17 3114
spec 33354 5 33355
spec 33349 1 33356
mp 132 33357 3114
mp 237 33358 3114
mp 37 3114 33359
intro 33360
mp 31948 33346 33361
intro 33362
dne 33363
intro 33364
gen 33365
gen 33366
gen 33367
mp 245 33326 33368
intro 33369
= 26633 0
= 142 143
= 1 23302
refl 12834
law 33374
subst 33373 12834 127 24048 33375
subst 33372 0 1 10265 33376
subst 17924 128 17 3114 33377
intro 33378
= 31021 0
= 14254 0
imp 33381 206
spec 233 64 3114
spec 33382 1 33383
+ 5120 5
= 33385 1
= 1 27089
mulS 1 5
law 33388
refl 26633
law 33390
subst 33387 26633 31021 33389 33391
subst 33386 26633 0 3114 33392
mp 33380 33384 33393
mp 206 33379 33394
intro 33395
+ 14108 26633
+ 14108 0
= 33397 33398
+ 1 27089
= 33400 12385
= 27089 0
imp 33401 33402
+ 1 27094
= 33404 13
= 27094 5
imp 33405 33406
all 33407
spec 46 26633 3114
spec 33408 0 33409
spec 33403 14108 33410
* 142 183
+ 33412 27089
= 33413 1
* 128 6
* 13222 183
= 33416 1
* 17 6
* 127 183
= 33419 1
+ 33412 0
= 1 33421
add0 14108
law 33423
refl 33398
law 33425
subst 33422 33398 14108 33424 33426
= 1 33412
refl 14108
law 33429
subst 33428 14108 33418 3114 33430
subst 33420 14108 33398 33427 33431
= 33416 14110
refl 33415
law 33434
subst 33433 128 17 3114 33435
subst 33417 33418 33398 33432 33436
+ 9636 127
+ 64 33438
+ 1 33439
= 1 33416
* 11476 11470
* 13489 11472
= 33443 1
+ 14124 33438
+ 14126 1
= 33446 14255
spec 22 64 13508
spec 33447 33438 33448
* 127 11470
+ 14163 33450
* 142 11472
+ 14166 33452
= 33453 1
+ 14124 33450
+ 14126 33452
= 33456 33446
= 33452 1
spec 13465 9636 13466
+ 23899 163
+ 17534 161
= 33461 1
+ 127 163
+ 142 161
= 33464 143
refl 33463
law 33466
subst 33465 163 9636 15266 33467
= 33461 25977
spec 53 127 3114
refl 33460
law 33471
subst 33469 23899 127 33470 33472
subst 33462 33463 12357 33468 33473
* 142 246
+ 17534 784
= 33475 33476
spec 25768 51 25769
spec 33477 5 33478
subst 33458 33460 12357 33474 33479
subst 33458 12357 33438 33459 33480
refl 33455
law 33482
subst 33457 33450 33438 33481 33483
+ 1 33452
= 33453 33485
refl 33451
law 33487
subst 33486 14163 14124 14186 33488
subst 33454 33455 33445 33484 33489
* 13489 1
+ 59 784
= 33491 33492
spec 79 127 23210
spec 33493 11470 33494
subst 33444 33451 33445 33490 33495
subst 33444 33445 33440 33449 33496
* 11476 6
* 13489 183
= 33499 33491
refl 33498
law 33501
subst 33500 6 11470 11527 33502
subst 33433 128 11476 13467 33435
subst 33417 33498 33442 33503 33504
subst 33417 33442 33440 33497 33505
subst 33441 33415 33440 33506 33435
+ 33438 14124
+ 1643 142
+ 33509 14126
= 33510 1
+ 64 127
+ 1 33512
+ 9636 33513
+ 5120 142
+ 5 33515
+ 1643 33516
= 33517 1
+ 9636 33512
+ 1 33519
+ 1643 33515
+ 5 33521
= 33522 8
+ 1643 14254
+ 5120 15196
= 33524 33525
spec 15211 64 15212
spec 33526 127 33527
refl 33520
law 33529
subst 33523 33519 33439 33528 33530
spec 15211 1 15212
spec 24989 33512 33532
subst 33518 33520 33440 33531 33533
+ 127 14124
+ 9636 33535
+ 142 14126
+ 1643 33537
= 33538 15196
= 33537 1
+ 127 64
+ 1 33541
+ 142 5120
+ 5 33543
= 33544 8
spec 13465 64 13466
refl 33542
law 33547
subst 33545 33541 33512 33546 33548
spec 13205 64 23525
subst 33540 33542 33513 33549 33550
refl 33536
law 33552
subst 33539 33535 33513 33551 33553
+ 33509 1
+ 1643 143
= 33555 33556
+ 2531 5
+ 33558 1
= 33559 15207
all 33560
spec 23 9636 3114
spec 33561 127 33562
spec 33557 14124 33563
subst 33511 33536 33514 33554 33564
subst 33511 33514 33440 33534 33565
+ 33438 26633
+ 33509 27089
= 33568 33555
= 27089 1
= 27089 59
subst 33571 6 11470 11527 33391
subst 33570 14163 14124 14186 33572
refl 33567
law 33574
subst 33569 26633 14124 33573 33575
= 33413 33400
= 33412 1
= 33412 784
subst 33579 6 11470 11527 33430
subst 33578 33450 33438 33481 33580
refl 33397
law 33582
subst 33577 14108 33438 33581 33583
subst 33414 33567 33508 33576 33584
subst 33414 33508 33440 33566 33585
subst 33414 33440 33415 33507 33586
subst 33414 33415 33398 33437 33587
mp 33399 33411 33588
mp 33371 33396 33589
mp 17923 3114 33590
intro 33591
gen 33592
mp 131 3114 33593
intro 33594
dne 33595
intro 33596
intro 33597
gen 33598
gen 33599
gen 33600
mp 242 33370 33601
intro 33602
= 17112 0
= 208 0
imp 33604 33605
imp 232 33606
all 33607
= 12385 0
imp 33609 29005
ind 232
mp 33610 33611 29020
= 9 0
nz 8
law 33614
addS 5 1
law 33616
subst 17114 17112 9 33617 17118
subst 17111 17112 0 3114 33618
mp 33613 33615 33619
intro 33620
dne 33621
intro 33622
intro 33623
gen 33624
mp 33608 33612 33625
gen 33626
mp 234 33603 33627
intro 33628
spec 18330 1 18331
spec 4257 5 33630
spec 20171 1 20172
mp 123 33632 3114
mp 202 33633 3114
mp 201 33631 33634
mp 219 33635 3114
mp 21454 21455 33636
intro 33637
dne 33638
intro 33639
intro 33640
gen 33641
gen 33642
mp 230 33629 33643
intro 33644
mp 207 31077 3114
spec 486 1 3114
+ 483 5
= 33648 1
= 1 148
refl 150
law 33651
subst 33650 150 17 3114 33652
subst 661 17 150 33653 10241
= 33648 143
+ 13145 1
+ 13198 5
= 33657 1
+ 13198 1
= 33659 13472
spec 14157 127 14158
spec 33660 1 33661
subst 33658 13201 13456 13470 33662
= 33648 13
refl 529
law 33665
subst 33664 443 13145 24058 33666
subst 33649 33656 13456 33663 33667
subst 33649 13456 13453 13487 33668
subst 33655 208 5 26194 33669
subst 33649 150 17 33654 33670
mp 4248 33647 33671
intro 33672
mp 488 3114 33673
intro 33674
gen 33675
mp 211 33646 33676
intro 33677
dne 33678
mp 4251 3114 33679
intro 33680
= 127 128
subst 33682 0 1 10265 12840
subst 10172 25 5 3114 33683
mp 37 3114 33684
intro 33685
dne 33686
mp 4251 3114 33687
intro 33688
mp 207 33681 33689
intro 33690
dne 33691
mp 4251 3114 33692
intro 33693
gen 33694
mp 122 3114 33695
intro 33696
dne 33697
intro 33698
intro 33699
gen 33700
gen 33701
mp 226 33645 33702
intro 33703
= 8 183
imp 33705 89
all 33706
imp 33707 89
imp 410 33708
all 33709
imp 221 33710
all 33711
imp 112 89
imp 33713 604
all 33714
ind 221
mp 112 3114 4263
intro 33717
dne 33718
intro 33719
gen 33720
mp 33715 33716 33721
spec 189 17 15743
spec 31949 1 3114
imp 1378 28414
spec 190 17 3114
spec 33725 1 33726
mp 136 33727 3114
subst 18327 208 5 26194 33728
mp 4251 3114 33729
intro 33730
mp 1112 33724 33731
mp 1108 33723 33732
subst 27076 208 5 26194 33733
mp 27496 3114 33734
intro 33735
gen 33736
mp 211 33646 33737
intro 33738
dne 33739
mp 33708 3114 33740
intro 33741
spec 112 6 3114
subst 27009 0 1 10265 33743
mp 33708 3114 33744
intro 33745
mp 207 33742 33746
intro 33747
dne 33748
intro 33749
gen 33750
intro 33751
gen 33752
mp 33712 33722 33753
mp 222 33704 33754
intro 33755
imp 33605 89
= 6 208
imp 33758 89
all 33759
imp 33760 89
imp 33757 33761
imp 213 33762
all 33763
imp 29005 89
= 0 208
imp 33766 89
all 33767
imp 33768 89
imp 33765 33769
ind 213
mp 29005 3114 27593
intro 33772
dne 33773
intro 33774
mp 33770 33771 33775
= 208 208
spec 33759 1 3114
refl 208
law 33779
mp 33777 33778 33780
intro 33781
intro 33782
intro 33783
gen 33784
mp 33764 33776 33785
mp 214 33756 33786
intro 33787
mp 201 33631 3114
spec 125 1 3114
spec 124 5 33790
subst 560 5 1 3114 10028
mp 336 33791 33792
mp 219 33789 33793
mp 21454 21455 33794
intro 33795
intro 33796
gen 33797
gen 33798
mp 205 33788 33799
intro 33800
nz 1
law 33802
= 17112 11511
= 14310 12385
imp 33805 15656
+ 1 183
= 33807 13
= 183 5
imp 33808 33809
all 33810
spec 46 208 3114
spec 33811 0 33812
spec 33806 5 33813
subst 25474 5 11511 12844 3114
subst 17115 14243 7 25484 17120
subst 17115 7 11511 33815 33816
mp 33804 33814 33817
mp 33605 33803 33818
mp 89 3114 33819
intro 33820
gen 33821
mp 194 3114 33822
intro 33823
dne 33824
intro 33825
gen 33826
mp 197 33801 33827
intro 33828
spec 28435 1 3114
+ 443 5
= 33831 208
= 1 150
refl 25
law 33834
subst 33833 25 5 3114 33835
subst 560 5 25 33836 10028
= 33831 1
+ 51 42
s 25
s 150
= 1 33841
= 33841 1
+ 42 51
+ 11460 51
= 33845 1
+ 1 11472
spec 13495 17 13497
+ 1 11508
+ 5 13174
= 33850 8
refl 33849
law 33852
subst 33851 11508 11472 13173 33853
+ 11460 1
= 33855 14142
spec 22 17 13508
spec 33856 51 33857
subst 33846 33849 33847 33854 33858
subst 33846 33847 33839 33848 33859
s 42
= 1 33845
+ 42 0
s 33863
+ 11460 0
s 33865
= 33866 208
add0 42
law 33868
refl 33864
law 33870
subst 33867 33863 42 33869 33871
addS 42 0
law 33873
subst 33846 33864 33861 33872 33874
refl 33844
law 33876
subst 33862 33844 33861 33875 33877
= 33841 208
refl 33840
law 33880
subst 33879 25 42 29893 33881
subst 33843 33861 33844 33878 33882
subst 33843 33844 33839 33860 33883
subst 33842 33840 33839 33884 33881
+ 13145 5
= 33886 1
+ 51 150
= 33888 246
refl 14153
law 33890
subst 33889 25 42 29893 33891
= 33656 13201
spec 14157 17 14158
spec 33893 1 33894
subst 33887 14153 33839 33892 33895
= 33831 13
refl 184
law 33898
subst 33897 183 11472 13188 33899
subst 33838 14152 33839 33896 33900
subst 33838 33839 33840 33885 33901
subst 33832 25 5 33837 33902
mp 185 33830 33903
intro 33904
mp 28437 3114 33905
intro 33906
gen 33907
mp 122 3114 33908
intro 33909
dne 33910
intro 33911
gen 33912
gen 33913
mp 191 33829 33914
intro 33915
spec 145 1 3114
+ 128 5
= 33918 18
= 13223 128
= 13222 127
imp 33920 33921
= 20919 8
= 20918 5
imp 33923 33924
all 33925
spec 40 128 3114
spec 33926 17 33927
spec 33922 5 33928
+ 13222 17
= 33930 1
+ 1 11460
+ 148 5
= 1 33933
= 33933 1
+ 13139 5
= 33936 1
+ 5 11476
spec 32 127 14146
+ 17 13222
= 33940 25
refl 14142
law 33942
subst 33941 128 11476 13467 33943
+ 13139 1
+ 17 143
= 33945 33946
spec 23047 127 23048
spec 33947 1 33948
subst 33937 14142 33938 33944 33949
subst 33937 33938 33932 33939 33950
= 33933 13
refl 174
law 33953
subst 33952 150 11460 30173 33954
subst 33935 33855 33932 33951 33955
subst 33934 174 33932 33956 33954
+ 11476 5
+ 13489 17
= 33959 1
+ 1 150
+ 5 148
= 33962 8
refl 33961
law 33964
subst 33963 150 11460 30173 33965
spec 13507 5 13509
subst 33960 33961 33932 33966 33967
= 33930 42
refl 33918
law 33970
subst 33969 128 11476 13467 33971
subst 33931 33958 33932 33968 33972
subst 33931 33932 174 33957 33973
subst 33931 174 18 3114 33974
mp 33919 33929 33975
mp 129 33917 33976
intro 33977
mp 147 3114 33978
intro 33979
gen 33980
mp 177 3114 33981
intro 33982
dne 33983
intro 33984
gen 33985
gen 33986
gen 33987
mp 182 33916 33988
intro 33989
= 32458 161
imp 33991 89
all 33992
imp 33993 89
= 32470 11546
imp 33995 89
all 33996
imp 33997 89
+ 9636 784
+ 11546 33999
= 34000 161
spec 33996 33999 3114
+ 1643 64
+ 11700 34003
= 34004 6060
= 1 22943
refl 1252
law 34007
subst 34006 1252 142 3114 34008
subst 1665 142 1252 34009 10052
* 22943 5
+ 1643 34011
+ 11700 34012
* 22943 1
= 34013 34014
= 1 13222
subst 34016 128 17 3114 13295
subst 661 17 128 34017 10241
= 34013 1
+ 9636 2531
+ 7303 34020
+ 64 34021
* 1252 128
* 22943 13222
= 1 34024
= 34024 1
+ 5 288
* 34027 11476
+ 17 1028
* 34029 13489
= 34030 1
+ 64 9636
+ 7303 2531
+ 34032 34033
+ 5120 1643
+ 22993 12415
+ 34035 34036
= 34037 1
+ 9636 34033
+ 64 34039
+ 1643 34036
+ 5120 34041
= 34042 14254
+ 1643 23018
+ 22993 15196
= 34044 34045
spec 15211 7303 15212
spec 34046 2531 34047
refl 34040
law 34049
subst 34043 34039 34021 34048 34050
+ 34035 1
= 34052 33525
spec 14298 9636 14299
spec 34053 34033 34054
subst 34038 34040 34022 34051 34055
* 5 11476
* 288 11476
+ 34057 34058
* 17 13489
* 1028 13489
+ 34060 34061
= 34062 1
+ 34032 34058
+ 34035 34061
= 34065 34052
= 34061 1
+ 751 11546
+ 5175 11700
= 34069 1
+ 7303 11546
+ 22993 11700
= 34072 23018
refl 34071
law 34074
subst 34073 11546 2531 18975 34075
+ 1 11700
= 34069 34077
refl 34068
law 34079
subst 34078 751 7303 23586 34080
subst 34070 34071 34033 34076 34081
spec 30621 1 30622
spec 13733 127 34083
subst 34067 34068 34033 34082 34084
refl 34064
law 34086
subst 34066 34058 34033 34085 34087
+ 1 34061
= 34062 34089
= 34060 1
+ 59 9636
+ 69 1643
= 34093 15197
refl 34092
law 34095
subst 34094 59 64 9953 34096
spec 23153 1 23154
spec 72 127 34098
subst 34091 34092 34032 34097 34099
refl 34059
law 34101
subst 34090 34057 34032 34100 34102
subst 34063 34064 34034 34088 34103
* 34029 1
+ 70 3013
= 34105 34106
* 150 1
+ 379 59
= 34108 34109
all 34110
spec 80 5 3114
spec 34111 288 34112
spec 34107 11476 34113
subst 34031 34059 34034 34104 34114
subst 34031 34034 34022 34056 34115
* 34027 128
* 34029 13222
= 34118 34105
refl 34117
law 34120
subst 34119 128 11476 13467 34121
* 1 13222
= 34024 34123
spec 23240 5 23241
refl 34023
law 34126
subst 34124 1252 34027 34125 34127
subst 34026 34117 34028 34122 34128
subst 34026 34028 34022 34116 34129
subst 34025 34023 34022 34130 34127
+ 7303 9636
+ 64 34132
+ 2531 34133
+ 22993 1643
+ 5120 34135
+ 12415 34136
= 34137 1
+ 2531 34132
+ 64 34139
+ 12415 34135
+ 5120 34141
= 34142 14254
= 34141 1
+ 2531 9636
+ 7303 34145
+ 12415 1643
+ 22993 34147
= 34148 23018
+ 12415 1
+ 1 12415
= 34150 34151
spec 15 2531 3114
spec 34152 9636 34153
refl 34146
law 34155
subst 34149 34145 34020 34154 34156
+ 12415 23018
+ 22993 34150
= 34158 34159
+ 2520 8
+ 2520 1
+ 5 34162
= 34161 34163
all 34164
spec 34 2531 3114
spec 34165 7303 34166
spec 34160 9636 34167
subst 34144 34146 34021 34157 34168
refl 34140
law 34170
subst 34143 34139 34021 34169 34171
+ 12415 14254
+ 5120 34150
= 34173 34174
spec 34165 64 34166
spec 34175 34132 34176
subst 34138 34140 34022 34172 34177
* 1252 1
+ 9636 34179
+ 2531 34180
+ 12415 34012
= 34182 34150
= 34012 1
+ 64 7303
+ 9636 34185
+ 5120 22993
+ 1643 34187
= 34188 1
+ 9636 7303
+ 64 34190
+ 1643 22993
+ 5120 34192
= 34193 14254
spec 15198 7303 15199
refl 34191
law 34196
subst 34194 34190 34132 34195 34197
spec 33526 7303 33527
subst 34189 34191 34133 34198 34199
= 34012 15196
= 34011 1
* 34027 1
* 34029 5
= 34204 1
+ 59 751
+ 69 5175
= 34207 1
+ 64 751
+ 5120 5175
= 34210 14254
refl 34209
law 34212
subst 34211 751 7303 23586 34213
= 34207 23590
refl 34206
law 34216
subst 34215 59 64 9953 34217
subst 34208 34209 34185 34214 34218
spec 34107 1 34113
subst 34205 34206 34185 34219 34220
= 34011 64
refl 34179
law 34223
subst 34222 1252 34027 34125 34224
subst 34202 34203 34185 34221 34225
refl 34180
law 34227
subst 34201 34179 34185 34226 34228
subst 34184 34186 34133 34200 34229
refl 34181
law 34231
subst 34183 34180 34133 34230 34232
+ 1 34012
= 34013 34234
+ 11546 34180
refl 34236
law 34237
subst 34235 11546 2531 18975 34238
subst 34019 34181 34134 34233 34239
subst 34019 34134 34022 34178 34240
subst 34019 34022 34023 34131 34241
subst 34015 128 17 34018 34242
subst 34005 1252 142 34010 34243
mp 34001 34002 34244
intro 34245
mp 33998 3114 34246
intro 34247
gen 34248
mp 131 3114 34249
intro 34250
dne 34251
mp 33994 3114 34252
intro 34253
gen 34254
mp 146 3114 34255
intro 34256
dne 34257
intro 34258
intro 34259
gen 34260
gen 34261
gen 34262
gen 34263
mp 173 33990 34264
intro 34265
+ 2482 1
= 34267 148
imp 34268 89
all 34269
imp 34270 89
+ 2485 1
= 34272 2482
imp 34273 89
all 34274
imp 34275 89
+ 2482 8
= 34277 148
spec 34274 8 3114
+ 2485 18
= 34280 11476
+ 22943 1
= 34280 34282
= 34280 1
+ 5 13195
+ 1 34285
+ 1252 128
+ 22943 13222
= 1 34288
= 34288 1
+ 34027 11476
+ 34029 13489
= 34292 1
+ 1 13195
+ 5 34294
spec 32 13195 14146
+ 288 11476
+ 5 34297
+ 1028 13489
+ 17 34299
= 34300 25
= 34299 1
+ 1 2482
+ 5 2485
= 34304 8
spec 23240 127 23241
refl 34303
law 34307
subst 34305 2482 13195 34306 34308
+ 1287 8
+ 5 18304
= 34310 34311
all 34312
spec 34 288 3114
spec 34313 1 34314
spec 13165 127 34315
subst 34302 34303 34294 34309 34316
refl 34298
law 34318
subst 34301 34297 34294 34317 34319
+ 34029 1
+ 17 13163
= 34321 34322
spec 23047 288 23048
spec 34323 11476 34324
subst 34293 34298 34295 34320 34325
subst 34293 34295 34286 34296 34326
+ 34027 128
+ 34029 13222
= 34329 34321
refl 34328
law 34331
subst 34330 128 11476 13467 34332
+ 1 13222
= 34288 34334
refl 34287
law 34336
subst 34335 1252 34027 34125 34337
subst 34290 34328 34291 34333 34338
subst 34290 34291 34286 34327 34339
subst 34289 34287 34286 34340 34337
+ 13195 13
+ 142 1028
+ 34343 11795
= 34344 1
+ 1 34027
+ 127 34346
+ 5 34029
+ 142 34348
= 34349 1
+ 127 34027
+ 1 34351
+ 142 34029
+ 5 34353
= 34354 8
+ 142 25
= 34356 33946
spec 13477 5 13478
spec 34357 288 34358
refl 34352
law 34360
subst 34355 34351 34285 34359 34361
spec 13205 34027 23525
subst 34350 34352 34286 34362 34363
+ 288 13
+ 127 34365
+ 1028 11795
+ 142 34367
= 34368 143
= 34367 1
+ 1 1252
+ 5 22943
= 34372 8
refl 34371
law 34374
subst 34373 1252 34027 34125 34375
spec 13165 5 34315
subst 34370 34371 34346 34376 34377
refl 34366
law 34379
subst 34369 34365 34346 34378 34380
+ 34343 1
+ 142 13163
= 34382 34383
= 30355 13474
all 34385
spec 23 127 3114
spec 34386 288 34387
spec 34384 13 34388
subst 34345 34366 34347 34381 34389
subst 34345 34347 34286 34364 34390
+ 13195 8
+ 34343 18
= 34393 34382
refl 34392
law 34395
subst 34394 8 13 14280 34396
+ 1 18
= 34280 34398
refl 34277
law 34400
subst 34399 2482 13195 34306 34401
subst 34284 34392 34342 34397 34402
subst 34284 34342 34286 34391 34403
subst 34284 34286 34287 34341 34404
subst 34283 128 17 34018 34405
subst 34281 1252 142 34010 34406
mp 34278 34279 34407
intro 34408
mp 34276 3114 34409
intro 34410
gen 34411
mp 131 3114 34412
intro 34413
dne 34414
mp 34271 3114 34415
intro 34416
gen 34417
mp 146 3114 34418
intro 34419
dne 34420
intro 34421
intro 34422
gen 34423
gen 34424
gen 34425
gen 34426
mp 160 34266 34427
intro 34428
= 13203 17
spec 28427 8 3114
+ 288 18
= 34432 1
= 34432 13
= 1 20918
subst 34435 13222 127 3114 21051
subst 2568 127 13222 34436 10122
+ 1 13489
+ 20918 5
= 1 34439
= 34439 1
+ 21226 5
= 34442 1
+ 5 13464
spec 32 142 14146
+ 17 1252
= 34446 25
spec 13153 1 13154
refl 13204
law 34449
subst 34447 143 13464 34448 34450
+ 21226 1
+ 17 13151
= 34452 34453
spec 23047 142 23048
spec 34454 1 34455
subst 34443 13204 34444 34451 34456
subst 34443 34444 34438 34445 34457
= 34439 13
spec 13153 5 13154
refl 13223
law 34461
subst 34459 13222 13489 34460 34462
subst 34441 13506 34438 34458 34463
subst 34440 13223 34438 34464 34462
+ 142 13
+ 288 11795
= 34467 1
+ 5 20918
= 34469 8
refl 34334
law 34471
subst 34470 13222 13489 34460 34472
spec 13166 1 13167
spec 13476 5 34474
subst 34468 34334 34438 34473 34475
= 34432 13151
refl 13203
law 34478
subst 34477 8 13 14280 34479
subst 34433 34466 34438 34476 34480
subst 34433 34438 13223 34465 34481
subst 34434 13222 127 34437 34482
subst 34433 128 17 34018 34483
mp 34430 34431 34484
intro 34485
mp 28429 3114 34486
intro 34487
gen 34488
mp 131 3114 34489
intro 34490
dne 34491
mp 22615 3114 34492
intro 34493
gen 34494
mp 131 3114 34495
intro 34496
dne 34497
intro 34498
intro 34499
gen 34500
gen 34501
gen 34502
mp 141 34429 34503
intro 34504
= 11511 1
spec 121 0 3114
= 11513 1
subst 34508 5 1 3114 11517
mp 34506 34507 34509
intro 34510
intro 34511
gen 34512
gen 34513
mp 126 34505 34514
intro 34515
= 12380 208
spec 115 51 3114
subst 1875 208 246 12399 33780
subst 12384 246 208 34519 12382
mp 34517 34518 34520
intro 34521
gen 34522
mp 118 34516 34523
intro 34524
spec 110 1 3114
mp 3 34526 13978
intro 34527
gen 34528
mp 113 34525 34529
intro 34530
= 12385 1
spec 105 0 3114
mp 34532 34533 12389
intro 34534
gen 34535
mp 108 34531 34536
intro 34537
* 1 0
= 34539 0
spec 100 0 3114
mul0 1
law 34542
mp 34540 34541 34543
intro 34544
gen 34545
mp 103 34538 34546
intro 34547
spec 95 1 3114
mp 56 34549 10058
intro 34550
gen 34551
mp 98 34548 34552
intro 34553
spec 90 51 3114
mp 53 34555 10056
intro 34556
gen 34557
mp 93 34554 34558
intro 34559
* 69 208
* 17 236
= 34561 34562
imp 84 34563
all 34564
* 59 0
* 5 34539
= 34566 34567
ind 84
* 69 0
= 34570 1
= 13939 70
= 1 13938
refl 34539
law 34574
subst 34573 34539 0 34543 34575
subst 34572 0 34539 34576 13944
subst 4581 13938 34567 34577 13945
mul0 59
law 34579
subst 34571 0 34567 34578 34580
mp 34568 34569 34581
* 847 6
= 34583 1
+ 82 69
* 847 5
+ 34586 847
= 34587 1
+ 83 69
+ 26116 847
= 34590 1
+ 59 5
* 17 34592
+ 69 17
* 127 34594
= 34595 379
= 1 33418
mulS 5 1
law 34598
refl 236
law 34600
subst 34597 236 34592 34599 34601
refl 34593
law 34603
subst 34596 34592 236 34602 34604
= 1 34595
* 127 646
+ 26116 379
= 34607 34608
spec 23909 59 23910
spec 34609 5 34610
subst 34606 34593 34589 34611 34604
subst 34591 34593 34562 34605 34612
= 34587 25284
refl 34585
law 34615
subst 34614 82 83 3114 34616
subst 34588 34589 34562 34613 34617
mulS 69 1
law 34619
subst 34584 34585 34562 34618 34620
intro 34621
gen 34622
mp 34565 34582 34623
gen 34624
gen 34625
mp 87 34560 34626
intro 34627
* 2431 5
= 34629 1
* 1 18
* 5 2431
= 34632 1
+ 9485 64
+ 9636 5120
= 34635 1
+ 70 64
+ 163 5120
= 34638 27906
spec 66 1 3114
spec 65 5 34640
refl 34637
law 34642
subst 34639 64 59 34641 34643
= 34635 12455
spec 65 17 34640
refl 34634
law 34647
subst 34645 9485 70 34646 34648
subst 34636 34637 77 34644 34649
* 5 128
+ 9636 59
= 34651 34652
spec 73 17 14183
spec 34653 5 34654
subst 34633 34634 77 34650 34655
* 2431 1
* 1 2431
= 34657 34658
spec 66 18 3114
spec 34659 1 34660
subst 34630 34631 77 34656 34661
gen 34662
gen 34663
gen 34664
mp 81 34628 34665
intro 34666
* 17 17112
+ 69 235
= 34668 34669
imp 72 34670
all 34671
* 5 12385
+ 59 13938
= 34673 34674
ind 72
* 17 11511
= 34677 1
+ 59 0
+ 69 0
= 34680 646
refl 34679
law 34682
subst 34681 0 13938 13945 34683
= 1 34680
add0 59
law 34686
subst 34685 34679 59 34687 34683
subst 31200 34679 34674 34684 34688
= 34677 70
refl 34673
law 34691
subst 34690 12385 1 12389 34692
subst 34678 59 34674 34689 34693
mp 34675 34676 34694
* 127 17113
= 34696 1
* 17 9
* 127 17100
= 34699 1
+ 68 17
* 127 18
+ 34702 127
= 34703 1
+ 71 17
+ 847 163
+ 34706 127
= 34707 1
+ 70 17
+ 69 34709
+ 163 127
+ 847 34711
= 34712 848
mulS 17 1
law 34714
subst 33339 235 34709 34715 33341
refl 34710
law 34717
subst 34713 34709 235 34716 34718
+ 34706 1
+ 847 27906
= 34720 34721
+ 28201 1
+ 899 8
= 34723 34724
all 34725
spec 23 69 3114
spec 34726 70 34727
spec 34722 17 34728
subst 34708 34710 34669 34719 34729
= 34703 11476
refl 34701
law 34732
subst 34731 68 71 3114 34733
subst 34704 34705 34669 34730 34734
mulS 17 8
law 34736
subst 34700 34701 34669 34735 34737
= 34696 379
refl 34668
law 34740
subst 34739 17112 9 33617 34741
subst 34697 34698 34669 34738 34742
intro 34743
gen 34744
mp 34672 34695 34745
gen 34746
gen 34747
mp 75 34667 34748
intro 34749
= 236 12446
imp 65 34751
all 34752
= 34539 48
ind 65
= 13938 1
subst 34756 0 48 12321 34543
mp 34754 34755 34757
= 33418 1
= 34594 1
spec 62 1 3114
spec 61 5 34761
subst 12449 12446 12448 34762 12466
= 34594 42
refl 34592
law 34765
subst 34764 59 64 3114 34766
subst 34760 12448 12446 34763 34767
subst 34759 34592 12446 34768 34599
intro 34769
gen 34770
mp 34753 34758 34771
gen 34772
mp 67 34750 34773
intro 34774
* 6 208
+ 236 208
= 34776 34777
imp 61 34778
all 34779
+ 34539 0
= 30910 34781
ind 61
= 30914 1
+ 13938 0
= 1 34785
add0 34539
law 34787
refl 34781
law 34789
subst 34786 34781 34539 34788 34790
subst 4581 34539 34781 34791 34576
subst 34784 0 34781 34792 30918
mp 34782 34783 34793
* 183 6
= 34795 1
+ 25689 183
= 34797 1
+ 60 6
+ 69 5
+ 34800 183
= 34801 1
+ 60 5
s 34803
+ 34800 17
s 34805
= 34806 1
+ 34592 1
s 34808
+ 34594 5
s 34810
= 34811 1
+ 34592 208
+ 34594 6
= 34814 14310
refl 34813
law 34816
subst 34815 34592 236 34602 34817
= 1 34814
addS 34592 1
law 34820
subst 34819 34813 34809 34821 34817
subst 34812 34813 34777 34818 34822
= 34806 208
+ 34800 1
+ 646 5
= 34825 34826
+ 1222 1
+ 848 5
= 34828 34829
all 34830
spec 29 59 3114
spec 34831 1 34832
spec 34827 5 34833
refl 34804
law 34835
subst 34824 34803 34808 34834 34836
subst 34807 34809 34777 34823 34837
addS 60 5
law 34839
subst 34802 34804 34777 34838 34840
= 34797 33807
subst 34842 58 60 3114 31031
subst 34798 34799 34777 34841 34843
mulS 6 1
law 34845
subst 34796 31029 34777 34844 34846
intro 34847
gen 34848
mp 34780 34794 34849
gen 34850
mp 63 34775 34851
intro 34852
* 51 208
= 34854 208
imp 56 34855
all 34856
= 27340 0
ind 56
mp 34858 34859 27420
* 51 6
= 34861 1
+ 55 51
+ 994 51
= 34864 1
+ 55 0
s 34866
+ 994 0
s 34868
= 34869 1
subst 31129 55 1 3114 31131
= 34869 208
add0 55
law 34873
refl 34867
law 34875
subst 34872 34866 55 34874 34876
subst 34870 31122 208 34871 34877
addS 55 0
law 34879
subst 34865 34867 208 34878 34880
mulS 51 1
law 34882
subst 34862 34863 208 34881 34883
intro 34884
gen 34885
mp 34857 34860 34886
mp 57 34853 34887
intro 34888
= 14174 1
+ 34539 1
+ 13938 5
= 34892 1
= 34892 13
refl 34891
law 34895
subst 34894 34539 0 34543 34896
subst 34893 2 1 13978 34897
mulS 1 0
law 34899
subst 34890 34891 1 34898 34900
gen 34901
mp 54 34889 34902
intro 34903
* 0 208
= 34905 0
imp 49 34906
all 34907
= 393 0
ind 49
mp 34909 34910 32869
* 0 6
= 34912 1
+ 48 0
+ 10294 0
= 34915 1
add0 48
law 34917
subst 34916 48 0 3114 34918
mulS 0 1
law 34920
subst 34913 34914 0 34919 34921
intro 34922
gen 34923
mp 34908 34911 34924
mp 50 34904 34925
intro 34926
= 128 25
imp 34928 17923
= 143 8
imp 34930 28220
all 34931
spec 40 17 3114
spec 34932 5 34933
spec 34929 1 34934
= 150 1
spec 14 5 12381
subst 11461 13 8 34937 3114
subst 34936 42 8 34938 29893
mp 36 34935 34939
intro 34940
gen 34941
gen 34942
gen 34943
mp 47 34927 34944
intro 34945
+ 17 208
= 34947 17112
imp 34948 37
imp 38 34949
all 34950
= 11511 12385
imp 34952 119
ind 38
subst 34508 12385 1 12389 3114
subst 915 11511 1 34955 12844
intro 34956
mp 34953 34954 34957
= 33840 9
inj 25 8
law 34960
+ 127 6
= 34962 1
subst 34963 17112 9 33617 3114
= 1 34962
addS 17 1
law 34966
refl 34947
law 34968
subst 34965 34947 33840 34967 34969
subst 33843 34947 9 34964 34970
mp 34959 34961 34971
mp 36 3114 34972
intro 34973
intro 34974
gen 34975
mp 34951 34958 34976
gen 34977
gen 34978
mp 41 34946 34979
intro 34980
+ 127 18
= 34982 1
+ 2431 5
= 34984 1
+ 30403 1
= 34986 23769
spec 23047 17 23048
spec 34987 1 34988
= 34984 13
spec 11477 5 11478
refl 19
law 34992
subst 34990 18 11795 34991 34993
subst 34985 16254 31 34989 34994
= 1 34984
+ 2431 1
= 34997 23768
spec 13225 5 13226
spec 34998 1 34999
subst 34996 19 20 35000 34993
subst 34983 19 31 34995 35001
gen 35002
gen 35003
gen 35004
mp 35 34981 35005
intro 35006
+ 17 13
+ 150 17
= 1 35009
spec 13225 1 13226
spec 23046 5 35011
refl 26
law 35013
subst 35010 26 35008 35012 35014
= 34982 128
refl 20
law 35017
subst 35016 8 13 14280 35018
subst 34983 35008 26 35015 35019
subst 34985 20 26 35020 35000
gen 35021
gen 35022
gen 35023
mp 30 35007 35024
intro 35025
+ 18 208
+ 17 17112
= 35027 35028
imp 21 35029
all 35030
+ 8 0
+ 5 12385
= 35032 35033
ind 21
+ 18 0
= 35036 1
= 1 11511
refl 12385
law 35039
subst 35038 12385 1 12389 35040
subst 16905 1 12385 35041 13981
add0 8
law 35043
subst 35037 8 35033 35042 35044
mp 35034 35035 35045
+ 2431 6
= 35047 1
s 19
s 34984
= 35050 1
s 20
s 34982
= 35053 1
+ 17 9
+ 127 17100
= 35056 128
refl 35055
law 35058
subst 35057 9 17112 33618 35059
= 1 35056
addS 17 8
law 35062
subst 35061 35055 35052 35063 35059
subst 35054 35055 35028 35060 35064
= 35050 208
refl 35049
law 35067
subst 35066 19 20 3114 35068
subst 35051 35052 35028 35065 35069
addS 18 1
law 35071
subst 35048 35049 35028 35070 35072
intro 35073
gen 35074
mp 35031 35046 35075
gen 35076
gen 35077
mp 24 35026 35078
intro 35079
= 17112 16231
imp 14 35081
all 35082
= 12385 2
ind 14
= 1 30345
refl 2
law 35087
subst 35086 2 1 13978 35088
subst 34506 1 2 35089 12389
mp 35084 35085 35090
spec 11 1 3114
spec 10 5 35092
subst 16233 16231 16175 35093 16239
subst 17122 8 13 3114 17124
subst 17111 16175 16231 35094 35095
subst 17115 9 16231 35096 33617
intro 35097
gen 35098
mp 35083 35091 35099
gen 35100
mp 16 35080 35101
intro 35102
+ 6 208
s 17112
= 35104 35105
imp 10 35106
all 35107
+ 208 0
= 35109 12386
ind 10
+ 6 0
= 35112 1
subst 33758 1 12385 35041 33780
add0 208
law 35115
subst 35113 208 12386 35114 35116
mp 35110 35111 35117
+ 183 6
= 35119 1
s 7
s 25472
= 35122 1
s 9
s 17100
= 35125 208
refl 35124
law 35127
subst 35126 9 17112 33618 35128
= 35122 208
refl 35121
law 35131
subst 35130 7 9 3114 35132
subst 35123 35124 35105 35129 35133
addS 6 1
law 35135
subst 35120 35121 35105 35134 35136
intro 35137
gen 35138
mp 35108 35118 35139
gen 35140
mp 12 35103 35141
intro 35142
+ 0 208
= 35144 208
imp 3 35145
all 35146
= 27437 0
ind 3
mp 35148 35149 27439
+ 0 6
= 35151 1
s 2
s 30345
= 35154 208
refl 35153
law 35156
subst 35155 2 1 3114 35157
addS 0 1
law 35159
subst 35152 35153 208 35158 35160
intro 35161
gen 35162
mp 35147 35150 35163
mp 4 35143 35164"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 15
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 11
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 10
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 15 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 11 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 10 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((n2 * n8) = n0) → False)) → False) → (((((∀ n8 : Nat, (((n2 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n2) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 * n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 * n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (n0 * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 * n1)) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = ((n5 * n6) * n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, ((n2 * n8) = n0)) ∧ ((∃ n8 : Nat, ((n2 * n8) = n1)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (∃ n9 : Nat, ((n8 * n9) = n2))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n2)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n3)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 * n1))) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 * n1))) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (n0 * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 * n1)) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) → (((∃ n8 : Nat, ((n7 * n8) = n0)) ∧ ((∃ n8 : Nat, ((n7 * n8) = n1)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (∃ n9 : Nat, ((n8 * n9) = n7))))))) → ((n3 * n4) = ((n5 * n6) * n7)))))))))))))))) :=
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
