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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
+ 15 1
* 15 0
s 21
= 20 22
imp 23 5
all 24
imp 25 5
* 1 22
+ 27 14
= 9 28
imp 29 5
all 30
imp 31 5
imp 32 5
imp 26 33
imp 34 5
s 9
+ 36 1
v n9
v n8
* 38 39
= 37 40
imp 41 5
all 42
imp 43 5
s 0
+ 45 1
* 36 3
s 47
= 46 48
imp 49 5
all 50
imp 51 5
v n4
* 1 48
+ 54 0
= 53 55
imp 56 5
all 57
imp 58 5
imp 59 5
imp 52 60
imp 61 5
v n10
* 63 38
= 2 64
imp 65 5
all 66
imp 67 5
imp 8 16
imp 68 69
all 70
s 45
+ 72 1
s 36
* 74 3
s 75
= 73 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 45
= 53 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
imp 71 89
imp 71 5
= 46 76
imp 92 5
all 93
imp 94 5
+ 81 0
= 53 96
imp 97 5
all 98
imp 99 5
imp 100 5
imp 95 101
imp 102 5
imp 91 103
imp 104 5
imp 90 105
imp 106 5
imp 62 107
imp 44 108
all 109
all 110
v n5
s 112
+ 113 1
v n7
v n6
* 115 116
s 117
* 118 0
s 119
= 114 120
imp 121 5
all 122
imp 123 5
* 1 120
+ 125 112
= 9 126
imp 127 5
all 128
imp 129 5
imp 130 5
imp 124 131
imp 132 5
imp 133 5
imp 111 134
imp 135 5
imp 136 5
imp 35 137
imp 138 5
imp 139 5
all 140
imp 141 5
imp 142 5
all 143
imp 144 5
= 37 38
imp 146 5
all 147
imp 148 5
= 2 63
imp 150 5
all 151
imp 152 5
imp 153 69
all 154
imp 155 89
imp 155 5
imp 157 103
imp 158 5
imp 156 159
imp 160 5
imp 62 161
imp 149 162
all 163
all 164
s 53
+ 166 1
s 115
* 168 0
s 169
= 167 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 53
= 9 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 35 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
= 37 39
imp 196 5
all 197
imp 198 5
= 2 38
imp 200 5
all 201
imp 202 5
imp 203 69
all 204
imp 205 89
imp 205 5
imp 207 103
imp 208 5
imp 206 209
imp 210 5
imp 62 211
imp 199 212
all 213
all 214
s 3
+ 216 1
s 116
* 218 0
s 219
= 217 220
imp 221 5
all 222
imp 223 5
* 1 220
+ 225 3
= 9 226
imp 227 5
all 228
imp 229 5
imp 230 5
imp 224 231
imp 232 5
imp 233 5
imp 215 234
imp 235 5
imp 236 5
imp 35 237
imp 238 5
imp 239 5
all 240
imp 241 5
imp 242 5
all 243
imp 244 5
= 9 2
imp 245 246
imp 195 247
imp 145 248
all 249
all 250
all 251
imp 19 252
all 253
all 254"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
imp 188 123
all 656
all 657
s 51
+ 659 1
= 660 5
imp 661 89
all 662
imp 663 89
= 59 17
imp 665 89
all 666
imp 667 89
imp 400 89
= 1 5
imp 669 670
imp 668 671
all 672
imp 673 89
imp 664 674
imp 675 89
imp 676 89
imp 670 89
imp 678 89
imp 669 679
imp 680 89
imp 681 89
imp 668 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 677 687
imp 664 688
all 689
= 48 5
imp 691 89
all 692
imp 693 89
imp 694 206
all 695
= 70 5
imp 697 89
all 698
imp 699 89
= 5 0
imp 701 89
imp 207 702
imp 700 703
all 704
all 705
= 371 5
imp 707 89
all 708
imp 709 89
= 25 69
imp 711 89
all 712
imp 713 89
imp 710 714
all 715
all 716
imp 207 123
imp 700 718
all 719
all 720
imp 249 89
imp 664 722
imp 723 89
imp 724 89
imp 668 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 677 730
imp 664 731
all 732
* 127 1
= 734 17
imp 735 89
all 736
imp 737 89
= 734 5
imp 739 89
all 740
imp 741 89
imp 700 742
imp 738 743
all 744
all 745
all 746
* 0 0
+ 748 1
= 749 0
imp 750 89
all 751
imp 752 89
* 51 51
= 371 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 753 759
imp 760 89
imp 201 89
imp 762 219
all 763
all 764
* 5 5
s 766
+ 767 1
* 6 6
= 768 769
imp 770 89
all 771
imp 772 89
all 773
+ 766 1
= 775 766
imp 776 89
all 777
imp 778 89
imp 773 89
imp 779 780
imp 781 89
all 782
= 775 17
imp 784 89
all 785
imp 786 89
= 184 769
imp 788 89
all 789
imp 790 89
imp 791 89
imp 787 792
imp 793 89
= 775 276
imp 795 89
all 796
imp 797 89
s 276
+ 799 1
= 800 769
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 794 810
all 811
all 812
imp 794 89
all 814
imp 815 89
all 816
= 5 51
imp 818 89
imp 202 677
imp 819 820
imp 700 821
all 822
all 823
= 660 17
imp 825 89
all 826
imp 827 89
imp 201 677
imp 828 829
imp 700 830
all 831
all 832
= 254 127
imp 834 89
all 835
imp 836 89
= 371 17
imp 838 89
all 839
imp 840 89
s 161
+ 842 1
= 843 163
imp 844 89
all 845
imp 846 89
imp 123 847
imp 841 848
imp 837 849
all 850
all 851
all 852
all 853
= 7 766
imp 855 89
all 856
imp 857 89
imp 664 858
all 859
imp 794 249
imp 828 861
all 862
all 863
all 861
imp 664 865
all 866
* 17 17
+ 868 1
= 869 127
imp 870 89
all 871
imp 872 89
= 775 127
imp 874 89
all 875
imp 876 89
= 444 769
imp 878 89
all 879
imp 880 89
imp 881 89
imp 877 882
imp 883 89
imp 884 123
imp 873 885
all 886
all 887
all 888
all 885
imp 668 89
imp 890 891
imp 664 892
all 893
imp 894 89
imp 664 895
imp 896 89
imp 676 897
imp 897 676
imp 899 89
imp 898 900
imp 901 89
all 902
imp 399 89
imp 219 904
imp 664 905
all 906
= 1 17
imp 669 908
imp 399 909
all 910
imp 911 89
imp 828 912
imp 913 89
imp 907 914
imp 791 915
imp 828 916
all 917
all 918
= 660 659
imp 920 89
all 921
imp 922 89
= 59 659
imp 924 89
all 925
imp 926 89
= 1 659
imp 669 928
imp 927 929
all 930
imp 931 89
imp 923 932
imp 933 89
imp 676 891
imp 935 89
imp 936 89
all 937
imp 938 89
imp 669 939
all 940
= 7 69
imp 942 89
all 943
imp 944 89
imp 207 945
imp 914 946
all 947
all 948
= 59 500
imp 950 89
all 951
imp 952 89
imp 953 401
all 954
imp 955 421
imp 955 89
imp 957 435
imp 958 89
imp 956 959
imp 960 89
imp 322 961
imp 390 962
all 963
all 964
imp 386 89
imp 965 966
imp 967 89
imp 968 89
imp 386 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
all 977
= 371 69
imp 979 89
all 980
imp 981 89
imp 710 982
imp 841 983
all 984
all 985
= 734 69
imp 987 89
all 988
imp 989 89
imp 738 990
all 991
all 992
all 993
= 8 127
imp 995 89
all 996
imp 997 89
imp 998 668
imp 710 999
all 1000
imp 136 89
imp 1001 1002
imp 1003 89
imp 1004 89
imp 710 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
all 1010
all 1011
imp 710 212
all 1013
* 5 766
s 1015
= 58 1016
imp 1017 89
all 1018
imp 1019 89
imp 710 1020
all 1021
* 127 17
* 1023 59
* 163 70
= 1024 1025
all 1026
all 1027
all 1028
all 1029
= 371 142
imp 1031 89
all 1032
imp 1033 89
= 8 142
imp 1035 89
all 1036
imp 1037 89
imp 1038 602
imp 710 1039
all 1040
= 25 127
imp 1042 89
all 1043
imp 1044 89
* 183 255
s 1046
* 1047 5
* 276 255
s 1049
* 1050 1
s 1051
= 1048 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 249 1059
imp 1045 1060
imp 1041 1061
imp 1034 1062
all 1063
all 1064
all 1065
all 1066
s 70
* 5 1068
+ 1069 1
* 17 1070
s 1071
s 69
* 1073 1068
= 1072 1074
all 1075
all 1076
all 1077
imp 219 399
imp 710 1079
all 1080
= 7 127
imp 1082 89
all 1083
imp 1084 89
* 6 142
s 1086
* 1087 1
* 338 17
s 1089
= 1088 1090
imp 1091 89
all 1092
imp 1093 89
imp 1085 1094
all 1095
imp 1096 89
all 1097
imp 1098 89
imp 1081 1099
imp 841 1100
all 1101
all 1102
s 281
+ 1023 5
* 1104 1105
+ 17 1106
* 1 1105
+ 1108 17
* 1109 276
+ 1110 5
= 1107 1111
all 1112
all 1113
all 1114
all 1115
* 338 1
= 1117 5
imp 1118 89
all 1119
imp 1120 89
+ 255 5
= 1122 344
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 342 1127
imp 1128 89
imp 1121 1129
imp 351 1130
all 1131
all 1132
all 1133
all 1134
all 1135
= 371 127
imp 1137 89
all 1138
imp 1139 89
imp 998 606
imp 710 1141
all 1142
= 5 344
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 342 1148
imp 1149 89
= 184 255
imp 1151 89
all 1152
imp 1153 89
* 183 500
s 1155
= 7 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 5
= 391 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
= 127 1162
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1160 1174
imp 1175 89
imp 1169 1176
imp 1154 1177
all 1178
all 1179
imp 1180 89
imp 1150 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 998 1186
imp 1143 1187
imp 1140 1188
all 1189
all 1190
all 1191
all 1192
imp 322 1038
all 1194
all 1195
all 1196
all 1197
= 143 5
imp 1199 89
all 1200
imp 1201 89
* 183 142
s 1203
= 7 1204
imp 1205 89
all 1206
imp 1207 89
* 1 1204
+ 1209 5
= 127 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1208 1215
imp 1216 89
imp 1169 1217
imp 1154 1218
all 1219
all 1220
imp 1221 89
all 1222
imp 1223 89
imp 1202 1224
imp 1001 1225
imp 710 1226
all 1227
all 1228
all 1229
all 1230
s 261
= 444 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
= 184 500
imp 1246 89
all 1247
imp 1248 89
* 183 391
s 1250
= 7 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 5
= 506 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 322
imp 1249 1265
all 1266
all 1267
imp 1268 89
imp 1245 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
all 1277
all 1278
all 1279
all 1280
* 183 506
s 1282
= 7 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 5
= 555 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 1169
imp 1154 1297
all 1298
all 1299
= 184 127
imp 1301 89
all 1302
imp 1303 89
= 255 1210
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1208 1309
imp 1310 89
imp 1311 1169
imp 1304 1312
imp 1300 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
imp 1249 519
all 1322
all 1323
imp 1245 89
imp 1324 1325
imp 1326 89
imp 1327 89
imp 386 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 606 401
all 1337
imp 1338 89
imp 1339 550
imp 1336 1340
all 1341
all 1342
all 1343
= 800 525
imp 1345 89
all 1346
imp 1347 89
+ 530 276
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 522 1357
imp 1358 89
imp 1359 89
imp 386 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1338 1368
imp 1336 1369
all 1370
all 1371
all 1372
imp 1336 89
all 1374
imp 1375 89
all 1376
all 1377
s 391
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 568
all 1384
all 1385
s 256
* 1387 5
s 1388
= 444 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 127
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1386 1403
imp 1404 89
imp 1405 89
imp 386 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 1 6
imp 609 1415
imp 611 670
imp 1417 89
imp 1416 1418
imp 1419 89
imp 1414 1420
imp 649 1421
all 1422
all 1423
all 1424
all 1425
imp 668 400
imp 399 1427
all 1428
imp 606 1427
all 1430
imp 1429 1431
imp 738 1432
all 1433
all 1434
all 1435
imp 668 401
all 1437
imp 1429 1438
all 1439
all 1440
imp 231 89
all 1442
imp 1443 89
imp 1444 206
all 1445
imp 668 668
imp 102 1447
all 1448
imp 1449 89
imp 92 1450
imp 1451 89
imp 1452 89
imp 102 1453
imp 1454 89
all 1455
+ 69 1
= 1457 127
imp 1458 89
imp 1085 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 710 1467
all 1468
all 1469
= 17 0
= 1 127
imp 1471 1472
+ 734 5
= 1474 142
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1085 1479
imp 1480 89
imp 1140 1481
imp 1482 89
imp 1473 1483
imp 1484 89
imp 1461 1485
all 1486
all 1487
all 1488
all 1489
imp 701 908
+ 70 5
= 1492 127
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 249 1497
imp 1498 89
imp 841 1499
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
imp 399 668
imp 606 1509
all 1510
imp 1511 89
imp 668 1512
imp 1513 89
imp 1514 89
imp 399 1515
imp 1516 89
imp 606 668
imp 399 1518
all 1519
imp 1520 89
imp 399 1521
imp 1522 89
imp 1523 89
imp 668 1524
imp 1525 89
imp 1517 1526
all 1527
all 1528
all 1529
= 734 18
imp 1531 89
all 1532
imp 1533 89
imp 1534 742
imp 738 1535
all 1536
all 1537
all 1538
imp 1534 738
imp 742 1540
all 1541
all 1542
all 1543
+ 17 163
+ 0 734
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 700
all 1554
all 1555
* 255 5
+ 142 1557
* 255 1
+ 127 1559
= 1558 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 127 1557
+ 17 1559
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 1558 1569
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1576 1583
imp 1567 1584
all 1585
all 1586
all 1587
all 1588
* 142 5
+ 127 1590
* 142 1
+ 17 1592
= 1591 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 17 1590
+ 127 1592
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1600 1609
all 1610
all 1611
all 1612
= 1592 127
imp 1614 89
all 1615
imp 1616 89
imp 1600 1576
imp 1617 1618
all 1619
all 1620
all 1621
all 1622
imp 700 1553
all 1624
all 1625
imp 602 668
imp 606 1627
all 1628
imp 1629 89
imp 606 1630
imp 1631 89
imp 1632 89
imp 399 1633
imp 1634 89
imp 399 1627
all 1636
imp 1637 89
imp 606 1638
imp 1639 89
imp 1640 89
imp 668 1641
imp 1642 89
imp 1635 1643
imp 1567 1644
all 1645
all 1646
all 1647
all 1648
imp 1471 701
= 7 142
imp 1651 89
all 1652
imp 1653 89
+ 1023 1
= 1655 142
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1140 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1461 1666
all 1667
all 1668
all 1669
all 1670
imp 701 206
imp 841 1464
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
all 1679
all 1680
= 444 255
imp 1682 89
all 1683
imp 1684 89
* 142 127
+ 1686 17
= 1687 255
imp 1688 89
imp 1685 1689
imp 1690 89
= 7 255
imp 1692 89
all 1693
imp 1694 89
+ 1590 1
= 1696 255
imp 1697 89
imp 1695 1698
imp 1699 89
= 127 5
= 17 1
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1700 1705
imp 1691 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
imp 1485 1461
imp 1666 1714
imp 1140 1715
all 1716
all 1717
all 1718
all 1719
imp 1485 1458
imp 1666 1721
all 1722
all 1723
all 1724
all 1725
+ 142 734
= 1545 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1503 1734
all 1735
all 1736
all 1737
= 127 0
= 5 17
imp 1739 1740
= 184 142
imp 1742 89
all 1743
imp 1744 89
+ 1592 17
= 1746 127
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 1034 1753
imp 1754 89
imp 1741 1755
imp 1756 89
imp 602 1518
all 1758
imp 1759 89
imp 399 1760
imp 1761 89
imp 1762 89
imp 606 1763
imp 1764 89
imp 1643 1765
imp 1757 1766
all 1767
all 1768
all 1769
all 1770
imp 1517 89
all 1772
imp 1773 89
imp 1045 1774
all 1775
all 1776
all 1777
all 1774
all 1779
* 1023 1
= 1781 163
imp 1782 89
all 1783
imp 1784 89
imp 700 1785
all 1786
all 1787
all 1788
imp 1471 89
imp 1785 700
imp 1790 1791
all 1792
all 1793
all 1794
= 734 255
imp 1796 89
all 1797
imp 1798 89
= 734 142
imp 1800 89
all 1801
imp 1802 89
imp 602 606
imp 953 1804
all 1805
imp 1806 89
imp 1803 1807
imp 1808 89
imp 1809 89
imp 1799 1810
imp 1811 89
* 17 255
= 59 1813
imp 1814 89
all 1815
imp 1816 89
* 17 142
= 59 1818
imp 1819 89
all 1820
imp 1821 89
* 17 127
= 59 1823
imp 1824 89
all 1825
imp 1826 89
imp 1822 1827
imp 1817 1828
imp 1812 1829
all 1830
all 1831
all 1832
all 1833
all 1834
imp 119 700
all 1836
all 1837
= 55 17
imp 1839 89
all 1840
imp 1841 89
= 59 51
imp 1843 89
all 1844
imp 1845 89
imp 668 1846
imp 399 1847
all 1848
imp 1849 89
imp 97 1850
imp 1851 89
imp 1852 89
imp 1842 1853
imp 1854 89
imp 1429 1855
all 1856
all 1857
= 59 1023
imp 1859 89
all 1860
imp 1861 89
imp 1862 399
imp 399 1862
imp 1864 89
imp 1863 1865
imp 1866 89
imp 1438 1867
all 1868
all 1869
all 1870
imp 668 607
all 1872
imp 1862 668
imp 668 1862
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1873 1878
all 1879
all 1880
all 1881
= 59 1686
imp 1883 89
all 1884
imp 1885 89
imp 1886 1427
all 1887
imp 1429 89
imp 1431 1889
imp 1890 89
imp 1888 1891
imp 1891 1888
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
all 1898
= 660 127
imp 1900 89
all 1901
imp 1902 89
imp 669 1472
imp 606 1904
all 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 738 89
* 555 391
= 184 1911
imp 1912 89
all 1913
imp 1914 89
v n10
* 1916 555
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 401
all 1922
imp 1923 421
imp 1923 89
imp 1925 435
imp 1926 89
imp 1924 1927
imp 1928 89
imp 322 1929
imp 1915 1930
all 1931
all 1932
* 391 255
s 1934
* 1935 5
s 1936
= 254 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1933 1951
imp 1952 89
imp 1953 89
imp 386 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1915 568
all 1963
all 1964
+ 142 127
s 1966
+ 1967 1
= 1968 1937
imp 1969 89
all 1970
imp 1971 89
+ 1942 1966
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 89
imp 1965 1981
imp 1982 89
imp 1983 89
imp 386 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 598 1992
imp 1962 1993
all 1994
all 1995
s 1911
= 184 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 1930
all 2002
all 2003
s 1935
* 2005 5
s 2006
= 254 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 142
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2004 2021
imp 2022 89
imp 2023 89
imp 386 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2001 568
all 2033
all 2034
= 1968 2007
imp 2036 89
all 2037
imp 2038 89
+ 2012 1966
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 2035 2048
imp 2049 89
imp 2050 89
imp 386 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1414 2059
imp 2032 2060
all 2061
all 2062
imp 1996 2063
imp 1910 2064
imp 1909 2065
all 2066
all 2067
all 2068
imp 602 401
all 2070
= 184 506
imp 2072 89
all 2073
imp 2074 89
v n11
* 2076 1916
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 401
all 2082
imp 2083 421
imp 2083 89
imp 2085 435
imp 2086 89
imp 2084 2087
imp 2088 89
imp 322 2089
imp 2075 2090
all 2091
all 2092
* 501 5
s 2094
= 254 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 142
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
imp 2093 2109
imp 2110 89
imp 2111 89
imp 386 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
= 59 1916
imp 2121 89
all 2122
imp 2123 89
imp 2124 401
all 2125
imp 2126 421
imp 2126 89
imp 2128 435
imp 2129 89
imp 2127 2130
imp 2131 89
imp 322 2132
imp 554 2133
all 2134
all 2135
imp 2136 587
imp 2137 89
imp 2138 89
imp 386 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2075 2133
all 2148
all 2149
= 1968 2095
imp 2151 89
all 2152
imp 2153 89
+ 2100 1966
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 386 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2147 2174
imp 2120 2175
all 2176
all 2177
s 506
= 184 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 2090
all 2184
all 2185
s 501
* 2187 5
s 2188
= 254 2189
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
imp 2186 2203
imp 2204 89
imp 2205 89
imp 386 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2183 2133
all 2215
all 2216
= 1968 2189
imp 2218 89
all 2219
imp 2220 89
+ 2194 1966
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2217 2230
imp 2231 89
imp 2232 89
imp 386 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2147 2241
imp 2214 2242
all 2243
all 2244
imp 2178 2245
imp 2071 2246
all 2247
all 2248
all 2249
all 2250
* 1916 506
+ 2252 1379
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2090
all 2258
all 2259
* 506 500
+ 2261 256
s 2262
* 2263 5
s 2264
= 254 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 142
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2260 2279
imp 2280 89
imp 2281 89
imp 386 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 444 2189
imp 2291 89
all 2292
imp 2293 89
+ 2194 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2217 2303
imp 2304 89
imp 2305 89
imp 386 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2257 2133
all 2315
all 2316
= 1968 2265
imp 2318 89
all 2319
imp 2320 89
+ 2270 1966
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2332 89
imp 386 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2314 2341
imp 2290 2342
all 2343
all 2344
imp 1654 2345
all 2346
imp 1996 2347
imp 1910 2348
imp 1909 2349
all 2350
all 2351
all 2352
imp 700 89
all 1996
imp 2354 2355
imp 914 2356
all 2357
all 2358
imp 742 1534
imp 738 2360
all 2361
all 2362
all 2363
+ 127 17
= 59 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 400
imp 399 2370
all 2371
imp 2372 1429
imp 1429 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
imp 1249 440
all 2380
all 2381
imp 2382 1325
imp 2383 89
imp 2384 89
imp 386 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1249 568
all 2394
all 2395
imp 2396 1325
imp 2397 89
imp 2398 89
imp 386 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 506 500
= 184 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 568
all 2413
all 2414
+ 255 127
s 2416
+ 2417 1
+ 500 142
s 2419
* 2420 5
s 2421
= 2418 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 2416
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2415 2436
imp 2437 89
imp 2438 89
imp 386 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2407 2447
all 2448
all 2449
imp 2393 2450
all 2451
all 2452
* 255 391
= 184 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 519
all 2459
all 2460
* 127 142
s 2462
+ 2463 1
* 127 255
s 2465
* 2466 5
s 2467
= 2464 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 2462
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2461 2482
imp 2483 89
imp 2484 89
imp 386 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
all 2493
imp 2393 2494
all 2495
all 2496
= 660 142
imp 2498 89
all 2499
imp 2500 89
= 1 142
imp 669 2502
imp 602 2503
all 2504
imp 2505 89
imp 2501 2506
imp 2507 89
imp 1617 89
imp 554 519
all 2510
all 2511
imp 2512 638
imp 2513 89
imp 2514 89
imp 386 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 506 391
= 184 2524
imp 2525 89
all 2526
imp 2527 89
* 555 506
= 59 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 401
all 2534
imp 2535 421
imp 2535 89
imp 2537 435
imp 2538 89
imp 2536 2539
imp 2540 89
imp 322 2541
imp 2528 2542
all 2543
all 2544
* 500 255
s 2546
* 2547 5
s 2548
= 444 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 2545 2563
imp 2564 89
imp 2565 89
imp 386 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 13 163
imp 2574 2575
imp 2523 2576
imp 2509 2577
imp 2508 2578
all 2579
all 2580
all 2581
all 2582
= 208 127
= 2464 2549
imp 2585 89
all 2586
imp 2587 89
+ 2554 2462
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2545 2597
imp 2598 89
imp 2599 89
imp 386 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2584 2608
imp 2523 2609
imp 2509 2610
imp 2508 2611
all 2612
all 2613
all 2614
all 2615
imp 742 89
imp 990 89
imp 2617 2618
imp 1910 2619
imp 1909 2620
all 2621
all 2622
all 2623
imp 1249 2542
all 2625
all 2626
imp 2627 1325
imp 2628 89
imp 2629 89
imp 386 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 1336 2638
all 2639
all 2640
imp 700 2641
all 2642
all 2643
imp 668 119
imp 700 2645
all 2646
all 2647
imp 1846 400
all 2649
imp 1846 1427
all 2651
imp 89 89
imp 2652 2653
imp 2653 2652
imp 2655 89
imp 2654 2656
imp 2657 89
all 2658
= 184 51
imp 2660 89
all 2661
imp 2662 89
imp 1846 401
all 2664
imp 2665 421
imp 2665 89
imp 2667 435
imp 2668 89
imp 2666 2669
imp 2670 89
imp 322 2671
imp 2663 2672
all 2673
all 2674
* 659 5
s 2676
= 444 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 127
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2675 2691
imp 2692 89
imp 2693 89
imp 386 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 400
all 2703
imp 102 401
all 2705
imp 2706 421
imp 2706 89
imp 2708 435
imp 2709 89
imp 2707 2710
imp 2711 89
imp 322 2712
imp 390 2713
all 2714
all 2715
imp 2716 457
imp 2717 89
imp 2718 89
imp 386 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 206
all 2728
imp 2075 568
all 2730
all 2731
imp 2732 2109
imp 2733 89
imp 2734 89
imp 386 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2512 587
imp 2744 89
imp 2745 89
imp 386 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
s 1686
+ 2755 1
= 2756 2549
imp 2757 89
all 2758
imp 2759 89
+ 2554 1686
= 17 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 2768 89
imp 2545 2769
imp 2770 89
imp 2771 89
imp 386 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2754 2780
imp 2743 2781
imp 609 2782
all 2783
all 2784
all 2785
all 2786
= 184 2529
imp 2788 89
all 2789
imp 2790 89
imp 2791 1930
all 2792
all 2793
* 391 500
s 2795
* 2796 5
s 2797
= 2756 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 1686
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2794 2812
imp 2813 89
imp 2814 89
imp 386 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
+ 256 1
= 2824 2798
imp 2825 89
all 2826
imp 2827 89
+ 2803 255
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 2794 2837
imp 2838 89
imp 2839 89
imp 386 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
= 184 1917
imp 2849 89
all 2850
imp 2851 89
imp 2852 2090
all 2853
all 2854
+ 501 1
s 2524
* 2857 5
s 2858
= 2856 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 500
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2855 2873
imp 2874 89
imp 2875 89
imp 386 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 444 2859
imp 2885 89
all 2886
imp 2887 89
+ 2864 127
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
imp 2855 2897
imp 2898 89
imp 2899 89
imp 386 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
= 127 1
imp 2908 2909
imp 2884 2910
= 184 2077
imp 2912 89
all 2913
imp 2914 89
v n12
* 2916 2076
= 59 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 401
all 2922
imp 2923 421
imp 2923 89
imp 2925 435
imp 2926 89
imp 2924 2927
imp 2928 89
imp 322 2929
imp 2915 2930
all 2931
all 2932
s 2529
* 2934 5
s 2935
= 254 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 142
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2949 89
imp 2933 2950
imp 2951 89
imp 2952 89
imp 386 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
= 444 2936
imp 2962 89
all 2963
imp 2964 89
+ 2941 127
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2933 2974
imp 2975 89
imp 2976 89
imp 386 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 119
imp 2961 2986
all 2987
v n13
* 2989 2916
= 59 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 401
all 2995
imp 2996 421
imp 2996 89
imp 2998 435
imp 2999 89
imp 2997 3000
imp 3001 89
imp 322 3002
imp 554 3003
all 3004
all 3005
imp 3006 638
imp 3007 89
imp 3008 89
imp 386 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3006 587
imp 3018 89
imp 3019 89
imp 386 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 119
imp 3017 3029
all 3030
all 3031
hyp
spec 654 1686 3033
spec 3032 1686 3034
spec 2988 17 3035
spec 2911 59 3036
mp 2848 3037 3033
= 444 2095
imp 3039 89
all 3040
imp 3041 89
+ 2100 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 2732 3051
imp 3052 89
imp 3053 89
imp 386 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
= 184 555
imp 3063 89
all 3064
imp 3065 89
imp 3066 2133
all 3067
all 3068
* 1379 5
s 3070
= 254 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 142
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 3084 89
imp 3069 3085
imp 3086 89
imp 3087 89
imp 386 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 602 400
imp 953 3097
all 3098
imp 953 400
imp 395 3100
all 3101
= 184 1916
imp 3103 89
all 3104
imp 3105 89
= 59 2076
imp 3107 89
all 3108
imp 3109 89
imp 3110 401
all 3111
imp 3112 421
imp 3112 89
imp 3114 435
imp 3115 89
imp 3113 3116
imp 3117 89
imp 322 3118
imp 3106 3119
all 3120
all 3121
* 2179 5
s 3123
= 2824 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 255
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
imp 3137 89
imp 3122 3138
imp 3139 89
imp 3140 89
imp 386 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 444 3071
imp 3150 89
all 3151
imp 3152 89
+ 3076 127
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 3161 89
imp 3069 3162
imp 3163 89
imp 3164 89
imp 386 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
* 255 127
s 3174
+ 3175 1
= 3176 2859
imp 3177 89
all 3178
imp 3179 89
+ 2864 3174
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
imp 3188 89
imp 2855 3189
imp 3190 89
imp 3191 89
imp 386 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3173 3200
imp 3149 3201
imp 3102 3202
imp 395 400
imp 510 3204
all 3205
= 184 2076
imp 3207 89
all 3208
imp 3209 89
= 59 2916
imp 3211 89
all 3212
imp 3213 89
imp 3214 401
all 3215
imp 3216 421
imp 3216 89
imp 3218 435
imp 3219 89
imp 3217 3220
imp 3221 89
imp 322 3222
imp 3210 3223
all 3224
all 3225
s 555
* 3227 5
s 3228
= 254 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 142
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
imp 3242 89
imp 3226 3243
imp 3244 89
imp 3245 89
imp 386 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 444 3124
imp 3255 89
all 3256
imp 3257 89
+ 3129 127
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
imp 3266 89
imp 3122 3267
imp 3268 89
imp 3269 89
imp 386 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
= 2756 2936
imp 3279 89
all 3280
imp 3281 89
+ 2941 1686
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 2933 3291
imp 3292 89
imp 3293 89
imp 386 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3278 3302
imp 3254 3303
imp 3206 3304
all 3305
imp 559 607
all 3307
= 184 2916
imp 3309 89
all 3310
imp 3311 89
= 59 2989
imp 3313 89
all 3314
imp 3315 89
imp 3316 401
all 3317
imp 3318 421
imp 3318 89
imp 3320 435
imp 3321 89
imp 3319 3322
imp 3323 89
imp 322 3324
imp 3312 3325
all 3326
all 3327
s 1916
* 3329 5
s 3330
= 254 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 142
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3328 3345
imp 3346 89
imp 3347 89
imp 386 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
* 2916 391
= 184 3357
imp 3358 89
all 3359
imp 3360 89
* 2989 506
= 59 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 401
all 3367
imp 3368 421
imp 3368 89
imp 3370 435
imp 3371 89
imp 3369 3372
imp 3373 89
imp 322 3374
imp 3361 3375
all 3376
all 3377
* 1916 255
s 3379
* 3380 5
s 3381
= 2756 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 1686
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
imp 3378 3396
imp 3397 89
imp 3398 89
imp 386 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 2754 3407
imp 3356 3408
imp 3308 3409
all 3410
all 3411
spec 2786 142 3033
spec 3412 127 3413
spec 3306 5 3414
spec 3203 1 3415
mp 3099 3416 3033
mp 3096 3417 3033
mp 3062 3418 3033
mp 2823 3038 3419
intro 3420
intro 3421
intro 3422
gen 3423
gen 3424
gen 3425
intro 3426
gen 3427
gen 3428
intro 3429
imp 249 2786
all 3431
all 3432
= 7 6
imp 3434 89
all 3435
imp 3436 89
= 7 183
imp 3438 89
all 3439
imp 3440 89
imp 3441 2786
spec 3432 208 3033
spec 3442 1 3443
spec 107 208 3033
mp 3437 3444 3445
gen 3446
intro 3447
all 3442
imp 3432 3449
all 3450
= 7 0
imp 3452 89
all 3453
imp 3454 89
imp 3455 2786
all 3456
ind 3432
spec 196 1 3033
imp 112 201
imp 390 3460
= 444 17
imp 3462 89
all 3463
imp 3464 89
= 444 5
imp 3466 89
all 3467
imp 3468 89
imp 123 3469
imp 3465 3470
all 3471
spec 140 208 3033
spec 3472 0 3473
spec 3461 1 3474
mp 3455 3475 3033
spec 112 1 3033
mp 112 3476 3477
mp 195 3459 3478
intro 3479
dne 3480
intro 3481
gen 3482
mp 3457 3458 3483
spec 940 1 3033
mp 669 3485 3033
imp 953 607
all 3487
= 59 2252
imp 3489 89
all 3490
imp 3491 89
imp 3492 401
all 3493
imp 3494 421
imp 3494 89
imp 3496 435
imp 3497 89
imp 3495 3498
imp 3499 89
imp 322 3500
imp 1915 3501
all 3502
all 3503
= 2756 1937
imp 3505 89
all 3506
imp 3507 89
+ 1942 1686
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3508 3514
imp 3515 89
imp 3516 89
imp 3504 3517
imp 3518 89
imp 3519 89
imp 386 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 2754 3528
imp 3096 3529
imp 3488 3530
all 3531
all 3532
all 3533
imp 395 607
all 3535
= 254 3124
imp 3537 89
all 3538
imp 3539 89
+ 3129 142
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
imp 3122 3549
imp 3550 89
imp 3551 89
imp 386 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
* 1916 391
= 184 3561
imp 3562 89
all 3563
imp 3564 89
* 2076 506
= 59 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 401
all 3571
imp 3572 421
imp 3572 89
imp 3574 435
imp 3575 89
imp 3573 3576
imp 3577 89
imp 322 3578
imp 3565 3579
all 3580
all 3581
* 506 255
s 3583
* 3584 5
s 3585
= 2756 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 1686
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 3599 89
imp 3582 3600
imp 3601 89
imp 3602 89
imp 386 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 2754 3611
imp 3560 3612
imp 3536 3613
all 3614
all 3615
all 3616
imp 3173 89
all 3618
imp 1249 3119
all 3620
all 3621
imp 3622 1325
imp 3623 89
imp 3624 89
imp 386 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
spec 1377 127 3033
spec 3636 127 3637
* 1917 506
= 184 3639
imp 3640 89
all 3641
imp 3642 89
* 2077 555
= 59 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 401
all 3649
imp 3650 421
imp 3650 89
imp 3652 435
imp 3653 89
imp 3651 3654
imp 3655 89
imp 322 3656
imp 3643 3657
all 3658
all 3659
* 255 142
s 3661
+ 3662 1
* 2524 500
s 3664
* 3665 5
s 3666
= 3663 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 3661
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
imp 3680 89
imp 3660 3681
imp 3682 89
imp 3683 89
imp 386 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
* 500 1
= 3693 255
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
= 500 208
imp 3699 89
all 3700
= 255 0
imp 3702 89
spec 213 255 3033
= 0 255
= 371 500
imp 3706 89
all 3707
imp 3708 89
= 0 1
imp 3710 89
imp 710 3711
spec 204 0 3033
spec 3712 255 3713
= 660 500
imp 3715 89
all 3716
imp 3717 89
= 371 659
imp 3719 89
all 3720
imp 3721 89
imp 664 710
imp 3722 3723
imp 123 710
imp 841 3725
all 3726
spec 140 51 3033
spec 3727 659 3728
spec 3724 255 3729
spec 117 51 3033
mp 3722 3730 3731
= 1 500
imp 669 3733
imp 395 3734
all 3735
imp 3736 89
imp 3718 3737
mp 3718 3033 3033
intro 3739
intro 3740
mp 3738 3033 3741
intro 3742
dne 3743
mp 3718 3732 3744
mp 3709 3714 3745
refl 255
law 3747
subst 3733 255 0 3033 3748
mp 3705 3746 3749
intro 3750
mp 3703 3704 3751
= 184 3644
imp 3753 89
all 3754
imp 3755 89
* 2917 1916
= 59 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 401
all 3762
imp 3763 421
imp 3763 89
imp 3765 435
imp 3766 89
imp 3764 3767
imp 3768 89
imp 322 3769
imp 3756 3770
all 3771
all 3772
+ 2547 1
* 2529 391
s 3775
* 3776 5
s 3777
= 3774 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 2546
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3791 89
imp 3773 3792
imp 3793 89
imp 3794 89
imp 386 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 1154 962
all 3804
all 3805
+ 2796 1
* 276 5
s 3808
= 3807 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 2795
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3806 3823
imp 3824 89
imp 3825 89
imp 386 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
* 500 3661
* 2546 142
* 391 2546
= 3837 1
* 255 500
* 142 3839
* 2795 255
= 1 3841
= 3841 1
* 3839 142
* 500 391
* 3845 255
= 3846 1
* 142 500
* 255 3848
* 500 2454
= 3850 1
* 142 255
* 3852 500
* 3839 1
* 255 3693
= 3854 3855
* 500 5
* 3857 1
* 500 59
= 3858 3859
all 3860
spec 86 142 3033
spec 3861 255 3862
spec 3856 500 3863
* 3661 500
* 2546 391
* 1 391
= 3866 3867
* 1 500
= 3693 3869
spec 66 255 3033
spec 3870 142 3871
refl 3865
law 3873
subst 3868 3661 3852 3872 3874
= 1 3866
* 2546 1
* 500 1559
= 3877 3878
* 391 5
* 3880 1
* 391 59
= 3881 3882
all 3883
spec 86 255 3033
spec 3884 142 3885
spec 3879 500 3886
subst 3876 3865 3849 3887 3874
subst 3851 3865 3853 3875 3888
subst 3851 3853 3840 3864 3889
* 500 142
* 255 3891
* 500 1934
= 3893 3693
* 391 1
= 3895 3867
spec 66 500 3033
spec 3896 142 3897
refl 3892
law 3899
subst 3894 3891 3848 3898 3900
* 3845 1
* 500 3895
= 3902 3903
spec 3884 500 3885
spec 3904 142 3905
subst 3847 3892 3849 3901 3906
subst 3847 3849 3840 3890 3907
* 1 255
= 3841 3909
spec 3896 255 3897
refl 3836
law 3912
subst 3910 2546 3839 3911 3913
subst 3843 3844 3840 3908 3914
subst 3842 3836 3840 3915 3913
* 500 3852
* 391 3839
= 3918 1
* 142 2546
* 255 2795
= 3921 1559
refl 3920
law 3923
subst 3922 2546 3839 3911 3924
* 3848 255
* 2454 1
* 255 3895
= 3927 3928
spec 3861 500 3862
spec 3929 255 3930
* 3891 255
* 1934 500
= 3933 3869
refl 3932
law 3935
subst 3934 3891 3848 3898 3936
= 1 3933
* 1934 1
* 391 1559
= 3939 3940
* 506 5
* 3942 1
* 506 59
= 3943 3944
all 3945
spec 86 500 3033
spec 3946 142 3947
spec 3941 255 3948
subst 3938 3932 3917 3949 3936
subst 3919 3932 3926 3937 3950
subst 3919 3926 3920 3931 3951
subst 3919 3920 3840 3925 3952
= 3837 3895
refl 3835
law 3955
subst 3954 3661 3852 3872 3956
subst 3838 3917 3840 3953 3957
subst 3838 3840 3836 3916 3958
* 2916 2077
= 184 3960
imp 3961 89
all 3962
imp 3963 89
* 2989 2917
= 59 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 401
all 3970
imp 3971 421
imp 3971 89
imp 3973 435
imp 3974 89
imp 3972 3975
imp 3976 89
imp 322 3977
imp 3964 3978
all 3979
all 3980
* 1916 2529
s 3982
* 3983 5
s 3984
= 444 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 127
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
imp 3998 89
imp 3981 3999
imp 4000 89
imp 4001 89
imp 386 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
* 5 17
* 1 4011
= 1 1686
* 1 127
* 5 1823
= 4014 4015
= 2464 2936
imp 4017 89
all 4018
imp 4019 89
+ 2941 2462
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 2933 4029
imp 4030 89
imp 4031 89
imp 386 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 2856 2936
imp 4041 89
all 4042
imp 4043 89
+ 2941 500
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 2933 4053
imp 4054 89
imp 4055 89
imp 386 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 184 2917
imp 4065 89
all 4066
imp 4067 89
imp 4068 3003
all 4069
all 4070
+ 1379 1
s 1917
* 4073 5
s 4074
= 4072 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 391
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4071 4089
imp 4090 89
imp 4091 89
imp 386 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 444 4075
imp 4101 89
all 4102
imp 4103 89
+ 4080 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 89
imp 4071 4113
imp 4114 89
imp 4115 89
imp 386 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
= 142 1
imp 4124 4125
imp 4100 4126
= 184 2990
imp 4128 89
all 4129
imp 4130 89
v n14
* 4132 2989
= 59 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 401
all 4138
imp 4139 421
imp 4139 89
imp 4141 435
imp 4142 89
imp 4140 4143
imp 4144 89
imp 322 4145
imp 4131 4146
all 4147
all 4148
s 2077
* 4150 5
s 4151
= 254 4152
imp 4153 89
all 4154
imp 4155 89
* 1 4152
+ 4157 142
= 17 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4156 4163
imp 4164 89
imp 4165 89
imp 4149 4166
imp 4167 89
imp 4168 89
imp 386 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 444 4152
imp 4178 89
all 4179
imp 4180 89
+ 4157 127
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
imp 4149 4190
imp 4191 89
imp 4192 89
imp 386 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 119
imp 4177 4202
all 4203
v n15
* 4205 4132
= 59 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 401
all 4211
imp 4212 421
imp 4212 89
imp 4214 435
imp 4215 89
imp 4213 4216
imp 4217 89
imp 322 4218
imp 554 4219
all 4220
all 4221
imp 4222 638
imp 4223 89
imp 4224 89
imp 386 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4222 587
imp 4234 89
imp 4235 89
imp 386 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 119
imp 4233 4245
all 4246
all 4247
spec 654 2546 3033
spec 4248 2546 4249
spec 4204 127 4250
spec 4127 64 4251
mp 4064 4252 3033
= 208 500
= 3895 500
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
= 660 391
imp 4260 89
all 4261
imp 4262 89
= 1 391
imp 669 4264
imp 510 4265
all 4266
imp 4267 89
imp 4263 4268
imp 4269 89
= 660 506
imp 4271 89
all 4272
imp 4273 89
= 1 506
imp 669 4275
imp 559 4276
all 4277
imp 4278 89
imp 4274 4279
imp 4280 89
* 506 1
= 4282 391
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
= 2824 3229
imp 4288 89
all 4289
imp 4290 89
+ 3234 255
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 89
imp 3226 4300
imp 4301 89
imp 4302 89
imp 386 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
= 208 391
+ 2466 1
= 4313 4075
imp 4314 89
all 4315
imp 4316 89
+ 4080 2465
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 4071 4326
imp 4327 89
imp 4328 89
imp 386 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4312 4337
imp 4311 4338
imp 4287 4339
imp 4281 4340
= 660 555
imp 4342 89
all 4343
imp 4344 89
= 1 555
imp 669 4346
imp 2124 4347
all 4348
imp 4349 89
imp 4345 4350
imp 4351 89
* 555 1
= 4353 506
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
= 208 506
= 2464 4152
imp 4360 89
all 4361
imp 4362 89
+ 4157 2462
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 89
imp 4149 4372
imp 4373 89
imp 4374 89
imp 386 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4359 4383
imp 3356 4384
imp 4358 4385
imp 4352 4386
all 4387
= 660 1916
imp 4389 89
all 4390
imp 4391 89
= 1 1916
imp 669 4393
imp 3110 4394
all 4395
imp 4396 89
imp 4392 4397
imp 4398 89
* 1916 1
= 4400 127
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
= 208 555
* 4132 391
= 184 4407
imp 4408 89
all 4409
imp 4410 89
* 4205 506
= 59 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 401
all 4417
imp 4418 421
imp 4418 89
imp 4420 435
imp 4421 89
imp 4419 4422
imp 4423 89
imp 322 4424
imp 4411 4425
all 4426
all 4427
* 2916 255
s 4429
* 4430 5
s 4431
= 2464 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 2462
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4445 89
imp 4428 4446
imp 4447 89
imp 4448 89
imp 386 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4406 4457
imp 2523 4458
imp 4405 4459
imp 4399 4460
all 4461
all 4462
spec 2615 500 3033
spec 4463 255 4464
spec 4388 5 4465
spec 4341 1 4466
mp 4270 4467 3033
mp 4259 4468 3033
mp 3560 4469 3033
refl 500
law 4471
subst 4264 500 208 3033 4472
mp 4254 4470 4473
mp 4040 4253 4474
refl 127
law 4476
subst 2502 127 64 4475 4477
* 4011 1
* 5 70
= 4479 4480
spec 86 1 3033
spec 85 5 4482
spec 4481 17 4483
subst 4016 64 127 4478 4484
refl 1023
law 4486
subst 4013 1023 4012 4485 4487
s 3852
+ 4489 1
= 4490 2859
imp 4491 89
all 4492
imp 4493 89
+ 2864 3852
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 2855 4503
imp 4504 89
imp 4505 89
imp 386 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
= 3895 2546
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
= 4282 2795
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
s 3839
+ 4525 1
= 4526 2936
imp 4527 89
all 4528
imp 4529 89
+ 2941 3839
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 89
imp 2933 4539
imp 4540 89
imp 4541 89
imp 386 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
* 127 3839
s 4551
+ 4552 1
= 4553 3985
imp 4554 89
all 4555
imp 4556 89
+ 3990 4551
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 89
imp 3981 4566
imp 4567 89
imp 4568 89
imp 386 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4312 4577
imp 4550 4578
imp 4524 4579
imp 4281 4580
= 4353 2524
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
= 254 4075
imp 4587 89
all 4588
imp 4589 89
+ 4080 142
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 4071 4599
imp 4600 89
imp 4601 89
imp 386 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
= 184 3965
imp 4611 89
all 4612
imp 4613 89
* 4132 2990
= 59 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 401
all 4620
imp 4621 421
imp 4621 89
imp 4623 435
imp 4624 89
imp 4622 4625
imp 4626 89
imp 322 4627
imp 4614 4628
all 4629
all 4630
* 2076 1917
s 4632
* 4633 5
s 4634
= 2464 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 2462
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4631 4649
imp 4650 89
imp 4651 89
imp 386 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4359 4660
imp 4610 4661
imp 4586 4662
imp 4352 4663
all 4664
spec 4463 3661 4464
spec 4665 4011 4666
spec 4581 1 4667
mp 4270 4668 3033
= 3895 255
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
= 4282 5
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
= 4282 3880
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4679 4684
imp 4287 4685
imp 4281 4686
= 4353 17
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
= 4353 5
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
= 4353 69
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4697 4702
imp 4692 4703
imp 4352 4704
all 4705
spec 2623 500 3033
spec 4706 255 4707
spec 4687 142 4708
mp 4270 4709 3033
mp 4259 4710 3033
= 500 51
= 51 500
= 51 1
imp 4714 89
imp 664 4715
spec 204 51 3033
spec 4716 500 4717
mp 4263 3033 3033
intro 4719
intro 4720
mp 4269 3033 4721
intro 4722
dne 4723
mp 4263 4718 4724
subst 4264 500 51 3033 4472
mp 4713 4725 4726
intro 4727
= 3895 391
imp 4729 89
all 4730
imp 4731 89
imp 510 3100
= 59 2524
imp 4734 89
all 4735
imp 4736 89
imp 4737 3100
all 4738
= 3895 2795
imp 4740 89
all 4741
imp 4742 89
= 4282 2524
imp 4744 89
all 4745
imp 4746 89
imp 2533 1427
all 4748
imp 559 1427
all 4750
imp 4749 4751
imp 4747 4752
imp 2124 1427
all 4754
imp 1429 4755
imp 4691 4756
all 4757
spec 1435 500 3033
spec 4758 2546 4759
spec 4753 142 4760
= 2546 2546
spec 4741 255 3033
refl 2546
law 4764
mp 4762 4763 4765
intro 4766
mp 4743 4761 4767
mp 4739 4768 3033
spec 4733 500 4769
spec 92 500 3033
mp 4732 4770 4771
mp 4673 4772 3033
mp 4712 4728 4773
intro 4774
mp 4674 4711 4775
mp 4519 4669 4776
= 2824 3071
imp 4778 89
all 4779
imp 4780 89
+ 3076 255
= 17 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4781 4787
imp 4788 89
imp 4789 89
imp 3069 4790
imp 4791 89
imp 4792 89
imp 386 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 3176 2936
imp 4802 89
all 4803
imp 4804 89
+ 2941 3174
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 2933 4814
imp 4815 89
imp 4816 89
imp 386 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 3278 4825
imp 4311 4826
imp 3206 4827
imp 510 400
imp 559 4829
all 4830
= 444 3229
imp 4832 89
all 4833
imp 4834 89
+ 3234 127
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 3226 4844
imp 4845 89
imp 4846 89
imp 386 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
= 2756 4075
imp 4856 89
all 4857
imp 4858 89
+ 4080 1686
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 89
imp 4071 4868
imp 4869 89
imp 4870 89
imp 386 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4855 4879
imp 3356 4880
imp 4831 4881
all 4882
imp 2124 607
all 4884
= 184 2989
imp 4886 89
all 4887
imp 4888 89
= 59 4132
imp 4890 89
all 4891
imp 4892 89
imp 4893 401
all 4894
imp 4895 421
imp 4895 89
imp 4897 435
imp 4898 89
imp 4896 4899
imp 4900 89
imp 322 4901
imp 4889 4902
all 4903
all 4904
s 2076
* 4906 5
s 4907
= 254 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 142
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
imp 4921 89
imp 4905 4922
imp 4923 89
imp 4924 89
imp 386 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
* 2989 391
= 184 4934
imp 4935 89
all 4936
imp 4937 89
* 4132 506
= 59 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 401
all 4944
imp 4945 421
imp 4945 89
imp 4947 435
imp 4948 89
imp 4946 4949
imp 4950 89
imp 322 4951
imp 4938 4952
all 4953
all 4954
* 2076 255
s 4956
* 4957 5
s 4958
= 2756 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 1686
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4955 4973
imp 4974 89
imp 4975 89
imp 386 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 2754 4984
imp 4933 4985
imp 4885 4986
all 4987
all 4988
spec 4989 142 3033
spec 4883 5 4990
spec 4828 17 4991
= 3693 2795
imp 4993 89
all 4994
imp 4995 89
= 3895 2524
imp 4997 89
all 4998
imp 4999 89
imp 510 1427
all 5001
imp 4749 5002
imp 5000 5003
= 4282 17
imp 5005 89
all 5006
imp 5007 89
imp 1429 4751
imp 5008 5009
all 5010
spec 1435 255 3033
spec 5011 2546 5012
spec 5004 142 5013
= 3839 2546
spec 4994 500 3033
= 1 2795
subst 5017 2546 3839 3911 4765
mp 5015 5016 5018
intro 5019
mp 4996 5014 5020
mp 4739 5021 3033
mp 3102 4992 5022
mp 3560 5023 3033
mp 4801 5024 3033
mp 4514 4777 5025
mp 4254 5026 4473
subst 4010 4012 1023 4488 5027
subst 3834 3835 3836 3959 5028
mp 3803 3033 5029
intro 5030
gen 5031
mp 3701 3752 5032
intro 5033
dne 5034
mp 3692 3033 5035
intro 5036
= 3774 3809
imp 5038 89
all 5039
imp 5040 89
+ 3814 2546
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 3806 5050
imp 5051 89
imp 5052 89
imp 386 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
* 255 1686
* 3661 127
= 3835 1
* 127 3852
= 1 3836
= 3836 1
* 3852 127
= 3844 1
* 142 2465
= 3849 1
* 2462 255
* 3852 1
* 142 1559
= 5073 5074
* 1557 1
* 255 59
= 5076 5077
all 5078
spec 86 127 3033
spec 5079 142 5080
spec 5075 255 5081
* 1686 255
= 3865 3869
= 1559 3909
spec 66 142 3033
spec 5085 127 5086
refl 5083
law 5088
subst 5084 1686 2462 5087 5089
= 1 3865
* 3661 1
* 255 1592
= 5092 5093
spec 3861 127 3862
spec 5094 255 5095
subst 5091 5083 5070 5096 5089
subst 5071 5083 5072 5090 5097
subst 5071 5072 5065 5082 5098
* 142 3174
= 3892 1559
spec 3870 127 3871
refl 5100
law 5103
subst 5101 3174 2465 5102 5104
spec 3856 127 3863
subst 5069 5100 5070 5105 5106
subst 5069 5070 5065 5099 5107
* 1 142
= 3836 5109
refl 5063
law 5111
subst 5110 3661 3852 3872 5112
subst 5067 5068 5065 5108 5113
subst 5066 5063 5065 5114 5112
* 255 2462
= 3917 1
* 127 3661
= 3920 1592
refl 5118
law 5120
subst 5119 3661 3852 3872 5121
* 2465 142
* 3848 1
* 142 3693
= 5124 5125
spec 5079 255 5080
spec 5126 142 5127
* 3174 142
= 3932 3909
refl 5129
law 5131
subst 5130 3174 2465 5102 5132
= 1 3932
* 3891 1
* 500 1592
= 5135 5136
spec 3884 127 3885
spec 5137 142 5138
subst 5134 5129 5116 5139 5132
subst 5117 5129 5123 5133 5140
subst 5117 5123 5118 5128 5141
subst 5117 5118 5065 5122 5142
= 3835 3693
refl 5062
law 5145
subst 5144 1686 2462 5087 5146
subst 5064 5116 5065 5143 5147
subst 5064 5065 5063 5115 5148
= 184 4632
imp 5150 89
all 5151
imp 5152 89
= 59 3960
imp 5154 89
all 5155
imp 5156 89
imp 5157 401
all 5158
imp 5159 421
imp 5159 89
imp 5161 435
imp 5162 89
imp 5160 5163
imp 5164 89
imp 322 5165
imp 5153 5166
all 5167
all 5168
* 555 2524
s 5170
* 5171 5
s 5172
= 444 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 127
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 89
imp 5169 5187
imp 5188 89
imp 5189 89
imp 386 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
* 255 64
= 1 1023
* 1 17
* 500 4011
= 5201 5202
* 506 127
s 5204
+ 5205 1
= 5206 2859
imp 5207 89
all 5208
imp 5209 89
+ 2864 5204
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 89
imp 2855 5219
imp 5220 89
imp 5221 89
imp 386 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
= 2824 2859
imp 5231 89
all 5232
imp 5233 89
+ 2864 255
= 17 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 2855 5243
imp 5244 89
imp 5245 89
imp 386 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 2985 2909
imp 4064 5255
imp 4124 119
imp 4610 5257
all 5258
imp 554 4146
all 5260
all 5261
imp 5262 638
imp 5263 89
imp 5264 89
imp 386 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5262 587
imp 5274 89
imp 5275 89
imp 386 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 119
imp 5273 5285
all 5286
all 5287
spec 654 3661 3033
spec 5288 3661 5289
spec 5259 17 5290
spec 5256 1559 5291
mp 5254 5292 3033
imp 2852 2133
all 5294
all 5295
imp 5296 5219
imp 5297 89
imp 5298 89
imp 386 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 2915 3119
all 5308
all 5309
imp 5310 2974
imp 5311 89
imp 5312 89
imp 386 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 2985
imp 1249 3223
all 5323
all 5324
imp 5325 1325
imp 5326 89
imp 5327 89
imp 386 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 1249 3003
all 5337
all 5338
imp 5339 1325
imp 5340 89
imp 5341 89
imp 386 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5336 5350
all 5351
= 3895 5
imp 5353 89
all 5354
imp 5355 89
imp 1249 4952
all 5357
all 5358
imp 5359 1325
imp 5360 89
imp 5361 89
imp 386 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 1336 5370
all 5371
all 5372
imp 5356 5373
spec 2643 255 3033
spec 5374 142 5375
mp 3697 5376 3033
spec 5352 3661 5377
spec 5322 1559 5378
* 255 1916
= 184 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 3119
all 5385
all 5386
* 127 506
s 5388
* 5389 5
s 5390
= 2464 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 2462
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 5404 89
imp 5387 5405
imp 5406 89
imp 5407 89
imp 386 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
* 255 2076
= 184 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 3223
all 5422
all 5423
* 127 555
s 5425
* 5426 5
s 5427
= 2464 5428
imp 5429 89
all 5430
imp 5431 89
* 1 5428
+ 5433 2462
= 17 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5432 5439
imp 5440 89
imp 5441 89
imp 5424 5442
imp 5443 89
imp 5444 89
imp 386 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
all 5453
imp 3278 5454
spec 2496 142 3033
spec 5455 1 5456
mp 3173 5457 3033
spec 5416 255 5458
mp 5307 5379 5459
mp 5230 5293 5460
refl 17
law 5462
subst 1472 17 1559 5461 5463
* 3857 17
= 5465 1
* 5 255
* 1 5467
= 1 5202
= 5202 1
* 1 1557
* 500 17
* 5 5472
= 5473 59
spec 3870 5 3871
refl 5471
law 5476
subst 5474 1557 5467 5475 5477
* 3909 5
* 5 500
* 5480 1
* 5 3693
= 5481 5482
spec 85 255 4482
spec 5483 5 5484
* 1559 5
= 5465 5201
spec 3870 1 3871
refl 5486
law 5489
subst 5487 1559 3909 5488 5490
= 1 5465
spec 3884 1 3885
spec 3860 5 5493
subst 5492 5486 5199 5494 5490
subst 5470 5486 5479 5491 5495
subst 5470 5479 5471 5485 5496
subst 5470 5471 5468 5478 5497
refl 5199
law 5499
subst 5469 5199 5468 5498 5500
* 5480 17
= 5502 1
subst 5503 5471 5468 5478 5485
subst 5466 5479 5468 5504 5491
subst 5466 5468 5199 5501 5505
subst 5203 1559 17 5464 5506
refl 69
law 5508
subst 5200 69 5199 5507 5509
= 184 3982
imp 5511 89
all 5512
imp 5513 89
imp 5514 1930
all 5515
all 5516
* 506 2462
s 5518
+ 5519 1
* 506 2795
s 5521
* 5522 5
s 5523
= 5520 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 5518
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
imp 5537 89
imp 5517 5538
imp 5539 89
imp 5540 89
imp 386 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5153 2090
all 5550
all 5551
imp 5552 5187
imp 5553 89
imp 5554 89
imp 386 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 5198
imp 1249 2930
all 5565
all 5566
imp 5567 1325
imp 5568 89
imp 5569 89
imp 386 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 1249 3978
all 5579
all 5580
imp 5581 1325
imp 5582 89
imp 5583 89
imp 386 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5578 5592
all 5593
= 3693 3661
imp 5595 89
all 5596
imp 5597 89
spec 5374 1686 5375
= 3895 3857
imp 5600 89
all 5601
imp 5602 89
imp 4258 5603
= 4282 69
imp 5605 89
all 5606
imp 5607 89
imp 5008 5608
all 5609
spec 993 255 3033
spec 5610 142 5611
spec 5604 127 5612
mp 3697 5613 3033
mp 5598 5599 5614
spec 5594 5062 5615
spec 5564 5199 5616
* 255 1917
= 184 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 2090
all 5623
all 5624
s 5065
+ 5626 1
* 127 2524
s 5628
* 5629 5
s 5630
= 5627 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 5065
= 17 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
imp 5644 89
imp 5625 5645
imp 5646 89
imp 5647 89
imp 386 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
= 2464 2798
imp 5657 89
all 5658
imp 5659 89
+ 2803 2462
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 89
imp 2794 5669
imp 5670 89
imp 5671 89
imp 386 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
* 255 2077
= 184 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 2930
all 5686
all 5687
* 127 2529
s 5689
* 5690 5
s 5691
= 2464 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 2462
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 89
imp 5688 5706
imp 5707 89
imp 5708 89
imp 386 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
all 5717
imp 2908 5718
spec 2496 1686 3033
spec 5719 64 5720
= 2756 2859
imp 5722 89
all 5723
imp 5724 89
+ 2864 1686
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 5733 89
imp 2855 5734
imp 5735 89
imp 5736 89
imp 386 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 3173 5745
imp 3560 5746
imp 3102 5747
spec 3412 127 3033
spec 3306 1 5749
spec 5748 5 5750
= 59 2795
imp 5752 89
all 5753
imp 5754 89
imp 5755 3097
all 5756
= 1559 2546
imp 5758 89
all 5759
imp 5760 89
imp 4737 1427
all 5762
imp 395 1427
all 5764
imp 5763 5765
imp 4996 5766
= 3895 17
imp 5768 89
all 5769
imp 5770 89
imp 1429 5002
imp 5771 5772
all 5773
spec 1435 142 3033
spec 5774 3661 5775
spec 5767 127 5776
= 3852 3661
spec 5759 255 3033
= 1 2546
refl 3661
law 5781
subst 5780 3661 3852 3872 5782
mp 5778 5779 5783
intro 5784
mp 5761 5777 5785
mp 5757 5786 3033
mp 3099 5751 5787
mp 3173 5788 3033
mp 2743 5789 3033
mp 5680 5721 5790
spec 5656 255 5791
mp 5549 5617 5792
subst 5198 5199 69 5510 5793
subst 5061 5062 5063 5149 5794
mp 3692 3033 5795
intro 5796
mp 3698 5037 5797
intro 5798
dne 5799
mp 3692 3033 5800
intro 5801
gen 5802
mp 3619 3638 5803
intro 5804
dne 5805
intro 5806
intro 5807
intro 5808
gen 5809
gen 5810
gen 5811
subst 2786 59 17 3033 5812
intro 5813
imp 1654 2786
spec 5815 1 3033
= 7 163
imp 5817 89
all 5818
imp 5819 89
imp 207 5820
imp 1909 5821
spec 948 5 3033
spec 5822 1 5823
mp 914 5824 3033
mp 207 5825 3033
subst 201 59 17 3033 5826
mp 1085 5816 5827
mp 2786 5814 5828
intro 5829
spec 705 1 3033
spec 704 17 5831
= 64 17
spec 397 5 3033
= 4011 1
= 1 69
= 70 5201
spec 66 5 3033
spec 5837 1 5838
refl 59
law 5840
subst 5836 59 64 5839 5841
subst 5835 59 17 3033 5842
mp 5833 5834 5843
intro 5844
mp 399 5832 5845
mp 1790 5846 3033
mp 207 5830 5847
mp 3617 3033 5848
intro 5849
gen 5850
mp 667 3033 5851
intro 5852
dne 5853
intro 5854
mp 668 3033 3033
intro 5856
intro 5857
mp 935 3033 5858
intro 5859
dne 5860
mp 668 5855 5861
intro 5862
mp 676 3033 3033
intro 5864
intro 5865
mp 935 3033 5866
intro 5867
dne 5868
mp 676 5863 5869
intro 5870
mp 936 5871 3033
mp 3534 3033 5872
intro 5873
gen 5874
mp 938 3486 5875
intro 5876
dne 5877
mp 2786 3033 5878
intro 5879
refl 1
law 5881
subst 670 1 51 3033 5882
= 3663 3809
imp 5884 89
all 5885
imp 5886 89
+ 3814 3661
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 5895 89
imp 3806 5896
imp 5897 89
imp 5898 89
imp 386 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
* 51 17
* 51 127
= 1 5909
spec 56 17 3033
refl 5908
law 5912
subst 5910 5908 17 5911 5913
= 64 5
= 254 2677
imp 5916 89
all 5917
imp 5918 89
+ 2682 142
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 2675 5928
imp 5929 89
imp 5930 89
imp 386 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
spec 2703 5 3033
mp 5939 5940 3033
refl 5
law 5942
subst 908 5 51 5941 5943
spec 56 1 3033
subst 5915 51 5 5944 5945
subst 5836 59 1 5946 5841
subst 3062 1 59 5947 3033
subst 5907 17 5908 5914 5948
intro 5949
intro 5950
intro 5951
gen 5952
gen 5953
gen 5954
subst 2786 51 1 5883 5955
mp 2786 3033 5956
intro 5957
mp 669 5880 5958
intro 5959
dne 5960
mp 2786 3033 5961
intro 5962
subst 670 1 0 3033 5882
* 0 17
* 0 127
= 1 5966
spec 49 17 3033
refl 5965
law 5969
subst 5967 5965 0 5968 5970
= 64 0
= 254 373
imp 5973 89
all 5974
imp 5975 89
+ 378 142
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 2716 5985
imp 5986 89
imp 5987 89
imp 386 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
spec 2728 5 3033
mp 5996 5997 3033
subst 908 5 0 5998 5943
spec 49 1 3033
subst 5972 0 5 5999 6000
subst 5836 59 0 6001 5841
spec 977 0 3033
subst 2727 0 59 6002 6003
subst 5907 0 5965 5971 6004
intro 6005
intro 6006
intro 6007
gen 6008
gen 6009
gen 6010
subst 2786 0 1 5964 6011
mp 2786 3033 6012
intro 6013
mp 207 5963 6014
intro 6015
dne 6016
intro 6017
imp 136 201
imp 1304 6019
spec 3472 5 3473
spec 6020 17 6021
mp 249 6022 3033
= 444 6
imp 6024 89
all 6025
imp 6026 89
imp 6027 136
spec 657 5 3033
spec 6028 17 6029
mp 280 6030 3033
mp 1045 6023 6031
mp 1085 5816 6032
intro 6033
gen 6034
mp 3432 6018 6035
intro 6036
gen 6037
intro 6038
gen 6039
mp 3451 3484 6040
mp 3433 3448 6041
mp 2787 3430 6042
intro 6043
imp 2716 966
imp 6045 89
imp 6046 89
imp 386 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 2727 119
imp 5996 6056
all 6057
imp 554 2713
all 6059
all 6060
imp 6061 638
imp 6062 89
imp 6063 89
imp 386 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6061 587
imp 6073 89
imp 6074 89
imp 386 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 119
imp 6072 6084
all 6085
all 6086
spec 654 0 3033
spec 6087 0 6088
spec 6058 1 6089
spec 6057 0 6090
mp 2727 6091 3033
mp 6055 6092 6003
intro 6093
gen 6094
mp 2729 6044 6095
intro 6096
= 660 2677
imp 6098 89
all 6099
imp 6100 89
+ 2682 51
= 17 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6101 6107
imp 6108 89
imp 6109 89
imp 2675 6110
imp 6111 89
imp 6112 89
imp 386 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 2702 119
imp 5939 6122
all 6123
imp 554 2672
all 6125
all 6126
imp 6127 638
imp 6128 89
imp 6129 89
imp 386 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6127 587
imp 6139 89
imp 6140 89
imp 386 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 119
imp 6138 6150
all 6151
all 6152
spec 654 51 3033
spec 6153 51 6154
spec 6124 1 6155
spec 6123 51 6156
mp 2702 6157 3033
imp 102 400
imp 1846 6159
all 6160
imp 390 2672
all 6162
all 6163
imp 6164 966
imp 6165 89
imp 6166 89
imp 386 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6164 457
imp 6176 89
imp 6177 89
imp 386 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
= 800 2677
imp 6187 89
all 6188
imp 6189 89
+ 2682 276
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 2675 6199
imp 6200 89
imp 6201 89
imp 386 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6161 6210
imp 6186 6211
imp 1249 2672
all 6213
all 6214
imp 6215 1325
imp 6216 89
imp 6217 89
imp 386 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 505 2672
all 6227
all 6228
imp 6229 1357
imp 6230 89
imp 6231 89
imp 386 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 2665 6240
imp 6226 6241
all 6242
spec 1372 51 3033
spec 6243 0 6244
spec 6212 0 6245
spec 977 51 3033
mp 6175 6246 6247
imp 6161 2653
imp 2653 6161
imp 6250 89
imp 6249 6251
spec 2658 0 3033
mp 6250 3033 3033
intro 6254
intro 6255
mp 6252 6253 6256
intro 6257
dne 6258
intro 3033
mp 2653 6259 6260
mp 6161 6248 6261
mp 6121 6158 6262
intro 6263
gen 6264
mp 2704 6097 6265
intro 6266
intro 6260
mp 2654 3033 6268
spec 2649 1 3033
mp 1846 6270 3033
intro 6271
intro 6272
gen 6273
intro 6274
mp 2655 6269 6275
intro 6276
gen 6277
mp 2659 6267 6278
intro 6279
spec 2647 1 3033
spec 2646 51 6281
mp 1846 6282 3033
spec 97 1 3033
mp 97 6283 6284
intro 6285
gen 6286
mp 2650 6280 6287
intro 6288
imp 998 1702
imp 136 6290
spec 229 5 3033
spec 6291 1 6292
imp 207 136
imp 742 6294
spec 720 5 3033
spec 6295 1 6296
mp 700 6297 3033
mp 207 6298 3033
mp 123 6293 6299
spec 720 1 3033
spec 719 5 6301
mp 668 6302 3033
mp 702 6303 3033
mp 219 6300 6304
mp 119 3033 6305
intro 6306
subst 908 5 0 3033 5943
subst 119 0 5 6308 3033
intro 6309
= 48 17
imp 6311 89
all 6312
imp 6313 89
spec 695 5 3033
subst 399 1 0 3033 3033
mp 6314 6315 6316
mp 701 6310 6317
subst 670 1 5 6318 5882
mp 119 3033 6319
intro 6320
mp 207 6307 6321
intro 6322
dne 6323
mp 119 3033 6324
intro 6325
subst 1702 0 1 5964 3033
intro 6327
spec 695 1 3033
subst 668 5 0 3033 3033
mp 694 6329 6330
mp 206 6328 6331
mp 119 3033 6332
intro 6333
mp 702 6326 6334
intro 6335
dne 6336
intro 6337
intro 6338
gen 6339
gen 6340
mp 2648 6289 6341
intro 6342
imp 505 2542
all 6344
all 6345
imp 6346 539
imp 6347 89
imp 6348 89
imp 386 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 550 6357
all 6358
imp 2640 6359
all 6360
imp 4737 401
all 6362
imp 6363 421
imp 6363 89
imp 6365 435
imp 6366 89
imp 6364 6367
imp 6368 89
imp 322 6369
imp 390 6370
all 6371
all 6372
imp 6373 457
imp 6374 89
imp 6375 89
imp 386 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 468 6384
all 6385
ind 2640
imp 390 2542
all 6388
all 6389
imp 6390 457
imp 6391 89
imp 6392 89
imp 386 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 443 966
imp 6402 89
imp 6403 89
imp 386 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 390 519
all 6413
all 6414
imp 6415 966
imp 6416 89
imp 6417 89
imp 386 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6415 457
imp 6427 89
imp 6428 89
imp 386 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 3710
imp 6426 6438
imp 390 568
all 6440
all 6441
imp 6442 5985
imp 6443 89
imp 6444 89
imp 386 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6442 457
imp 6454 89
imp 6455 89
imp 386 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 119
imp 6453 6465
all 6466
imp 2136 638
imp 6468 89
imp 6469 89
imp 386 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 2147 119
imp 6478 6479
all 6480
all 6481
spec 654 5 3033
spec 6482 0 6483
spec 6467 0 6484
spec 6439 1 6485
spec 977 5 3033
mp 6412 6486 6487
mp 468 6488 3033
spec 977 69 3033
subst 6401 0 1 6489 6490
intro 6491
gen 6492
mp 6386 6387 6493
imp 598 89
all 6495
imp 1249 2133
all 6497
all 6498
imp 6499 1325
imp 6500 89
imp 6501 89
imp 386 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
spec 1377 17 3033
spec 6513 5 6514
imp 1383 1930
all 6516
all 6517
= 254 1389
imp 6519 89
all 6520
imp 6521 89
+ 1394 142
= 17 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6522 6528
imp 6529 89
imp 6530 89
imp 6518 6531
imp 6532 89
imp 6533 89
imp 386 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 554 1930
all 6543
all 6544
imp 6545 587
imp 6546 89
imp 6547 89
imp 386 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 2186 2303
imp 6557 89
imp 6558 89
imp 386 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 1386 6531
imp 6568 89
imp 6569 89
imp 386 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 2150 2109
imp 6579 89
imp 6580 89
imp 386 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 3099 1415
imp 3099 89
imp 6591 670
imp 6592 89
imp 6590 6593
imp 6594 89
imp 2314 6595
imp 6589 6596
imp 3066 3119
all 6598
all 6599
imp 6600 3085
imp 6601 89
imp 6602 89
imp 386 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
= 184 3227
imp 6612 89
all 6613
imp 6614 89
imp 6615 3119
all 6616
all 6617
s 1379
* 6619 5
s 6620
= 444 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 127
= 17 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
imp 6634 89
imp 6618 6635
imp 6636 89
imp 6637 89
imp 386 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 3102 1415
imp 3102 89
imp 6648 670
imp 6649 89
imp 6647 6650
imp 6651 89
imp 6646 6652
imp 6611 6653
all 6654
imp 554 3223
all 6656
all 6657
imp 6658 638
imp 6659 89
imp 6660 89
imp 386 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 1383 3223
all 6670
all 6671
imp 6672 1403
imp 6673 89
imp 6674 89
imp 386 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 510 607
all 6684
imp 6685 1415
imp 6685 89
imp 6687 670
imp 6688 89
imp 6686 6689
imp 6690 89
imp 6683 6691
imp 6669 6692
all 6693
all 6694
spec 1425 127 3033
spec 6695 17 6696
spec 6655 1 6697
spec 6597 5 6698
mp 598 6699 3033
mp 6578 6700 3033
mp 612 3033 3033
intro 6702
intro 6703
mp 614 6701 6704
intro 6705
dne 6706
mp 611 6707 3033
subst 908 5 1 6708 5943
= 59 2546
imp 6710 89
all 6711
imp 6712 89
imp 6713 607
all 6714
imp 6715 89
imp 2093 3051
imp 6717 89
imp 6718 89
imp 386 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 5757 89
imp 6728 6567
imp 6727 6729
imp 505 2930
all 6731
all 6732
imp 6733 539
imp 6734 89
imp 6735 89
imp 386 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6365 6744
imp 5578 6745
all 6746
spec 1343 1686 3033
spec 6747 17 6748
spec 6730 1 6749
mp 6556 6750 3033
= 1592 3661
imp 6752 89
all 6753
imp 6754 89
imp 5755 1427
all 6756
imp 953 1427
all 6758
imp 6757 6759
imp 5761 6760
= 3693 17
imp 6762 89
all 6763
imp 6764 89
imp 1429 5765
imp 6765 6766
all 6767
spec 1435 127 3033
spec 6768 1686 6769
spec 6761 17 6770
= 2462 1686
spec 6753 142 3033
= 1 3661
refl 1686
law 6775
subst 6774 1686 2462 5087 6776
mp 6772 6773 6777
intro 6778
mp 6755 6771 6779
mp 6715 6780 3033
mp 609 3033 6781
intro 6782
mp 6716 6751 6783
subst 6567 1 5 6709 6784
mp 6542 3033 6785
intro 6786
mp 610 3033 3033
intro 6788
intro 6789
mp 614 6701 6790
intro 6791
dne 6792
mp 609 6793 3033
subst 908 5 208 6794 5943
= 800 2189
imp 6796 89
all 6797
imp 6798 89
+ 2194 276
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 89
imp 2186 6808
imp 6809 89
imp 6810 89
imp 386 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 5757 6819
imp 6727 6820
imp 6733 1357
imp 6822 89
imp 6823 89
imp 386 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6363 6832
imp 5578 6833
all 6834
spec 1372 1686 3033
spec 6835 17 6836
spec 6821 1 6837
mp 6556 6838 3033
imp 3488 611
imp 6840 89
imp 6715 6841
imp 6841 6715
imp 6843 89
imp 6842 6844
imp 6759 89
imp 5765 6846
imp 6847 89
imp 6757 6848
imp 6848 6757
imp 6850 89
imp 6849 6851
imp 6852 89
= 59 5204
imp 6854 89
all 6855
imp 6856 89
imp 6857 1427
all 6858
imp 5002 1889
imp 6860 89
imp 6859 6861
imp 6861 6859
imp 6863 89
imp 6862 6864
imp 6865 89
all 6866
spec 1898 142 3033
spec 6867 127 6868
spec 6853 17 6869
mp 6843 3033 3033
intro 6871
intro 6872
mp 6845 6870 6873
intro 6874
dne 6875
= 1559 142
imp 6877 89
all 6878
imp 6879 89
imp 6759 5765
imp 3697 6881
spec 5774 127 5775
spec 6882 17 6883
mp 6880 6884 3033
mp 609 6885 3033
mp 3488 3033 6886
mp 609 6887 3033
intro 6888
mp 6841 6876 6889
mp 6715 6839 6890
subst 6567 208 5 6795 6891
mp 6542 3033 6892
intro 6893
mp 611 6787 6894
intro 6895
dne 6896
intro 6897
imp 2150 3051
imp 6899 89
imp 6900 89
imp 386 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 6727
spec 6910 1 3033
mp 598 6911 3033
mp 6556 6898 6912
mp 6542 3033 6913
intro 6914
gen 6915
mp 6496 6515 6916
intro 6917
dne 6918
intro 6919
gen 6920
intro 6921
gen 6922
mp 6361 6494 6923
intro 6924
gen 6925
gen 6926
mp 2644 6343 6927
intro 6928
imp 990 742
imp 742 990
imp 6931 89
imp 6930 6932
imp 668 3097
all 6934
= 59 161
imp 6936 89
all 6937
imp 6938 89
imp 6939 668
imp 668 6939
imp 6941 89
imp 6940 6942
imp 6943 89
imp 6935 6944
all 6945
spec 1881 5 3033
spec 6946 1 6947
spec 1879 17 6948
mp 2505 3033 3033
intro 6950
intro 6951
mp 2507 3033 6952
intro 6953
dne 6954
spec 2504 1 6955
mp 606 6956 3033
mp 669 6957 3033
subst 606 1 127 6958 3033
mp 1617 3033 6959
intro 6960
dne 6961
intro 6962
intro 6963
gen 6964
mp 1338 6949 6965
mp 6930 3033 3033
intro 6967
intro 6968
mp 6933 6966 6969
intro 6970
dne 6971
mp 990 6972 3033
mp 742 3033 6973
intro 6974
intro 6975
intro 6976
intro 6977
gen 6978
gen 6979
gen 6980
mp 2624 6929 6981
intro 6982
= 444 2798
imp 6984 89
all 6985
imp 6986 89
+ 2803 127
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
imp 6995 89
imp 2794 6996
imp 6997 89
imp 6998 89
imp 386 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 1249 2090
all 7010
all 7011
imp 7012 1325
imp 7013 89
imp 7014 89
imp 386 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
spec 1377 1023 3033
spec 7026 1023 7027
= 4490 2798
imp 7029 89
all 7030
imp 7031 89
+ 2803 3852
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
imp 7040 89
imp 2794 7041
imp 7042 89
imp 7043 89
imp 386 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 4011 17
= 42 7053
+ 1823 1
= 8 7055
= 5 1823
imp 7056 7057
spec 40 1 3033
spec 39 4011 7059
spec 7058 17 7060
+ 5 127
= 7062 1
+ 1823 127
= 4014 7064
= 1 255
= 1 183
refl 6
law 7068
subst 7067 6 142 3033 7069
refl 142
law 7071
subst 7066 142 6 7070 7072
= 308 1
+ 51 5
* 7075 17
+ 51 17
* 7077 127
= 7078 1
+ 17 4011
+ 1 127
= 128 7081
spec 15 17 3033
spec 7082 4011 7083
+ 5908 4011
+ 5909 1823
+ 1 1823
= 7086 7087
refl 7085
law 7089
subst 7088 5908 17 5911 7090
* 7077 1
+ 55 70
= 7092 7093
* 7075 1
+ 55 59
= 7095 7096
all 7097
spec 80 51 3033
spec 7098 5 7099
spec 7094 17 7100
subst 7079 7085 7080 7091 7101
subst 7079 7080 7053 7084 7102
= 308 4014
= 183 1
+ 5 51
= 25 42
spec 15 5 3033
spec 7107 51 7108
+ 17 51
= 1 7110
= 7110 1
+ 5 0
s 7113
+ 17 0
s 7115
= 7116 208
add0 5
law 7118
refl 7114
law 7120
subst 7117 7113 5 7119 7121
addS 5 0
law 7123
subst 7112 7114 6 7122 7124
refl 7106
law 7126
subst 7111 7106 6 7125 7127
subst 7105 7106 7075 7109 7128
* 6 17
refl 7130
law 7131
subst 7104 6 7075 7129 7132
subst 7074 7076 7053 7103 7133
subst 7065 6 142 7073 7134
= 2824 2095
imp 7136 89
all 7137
imp 7138 89
+ 2100 255
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
imp 7147 89
imp 2732 7148
imp 7149 89
imp 7150 89
imp 386 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 6880 89
= 660 255
imp 7161 89
all 7162
imp 7163 89
imp 669 7066
imp 953 7165
all 7166
imp 7167 89
imp 7164 7168
imp 7169 89
imp 3738 89
= 2856 3071
imp 7172 89
all 7173
imp 7174 89
+ 3076 500
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 3069 7184
imp 7185 89
imp 7186 89
imp 386 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
= 7081 3174
imp 2908 7196
imp 7195 7197
imp 3698 7198
imp 7171 7199
= 13 3857
imp 2985 7201
imp 3560 7202
imp 4259 7203
imp 4270 7204
all 7205
= 4282 127
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
= 444 3382
imp 7212 89
all 7213
imp 7214 89
+ 3387 127
= 17 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 89
imp 3378 7224
imp 7225 89
imp 7226 89
imp 386 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
= 13 3880
imp 7235 7236
imp 2523 7237
imp 7211 7238
imp 4281 7239
all 7240
all 7241
spec 2582 142 3033
spec 7242 127 7243
spec 7206 17 7244
spec 7200 1 7245
mp 7170 7246 3033
mp 7160 7247 3033
mp 7159 7248 3033
mp 7007 7249 3033
subst 7063 161 7053 7135 7250
mp 7054 7061 7251
subst 2908 1 4011 7252 3033
mp 7052 3033 7253
intro 7254
gen 7255
mp 7009 7028 7256
intro 7257
dne 7258
intro 7259
intro 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
mp 2616 6983 7267
intro 7268
imp 2528 519
all 7270
all 7271
s 3891
+ 7273 1
= 7274 2549
imp 7275 89
all 7276
imp 7277 89
+ 2554 3891
= 17 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 89
imp 7272 7287
imp 7288 89
imp 7289 89
imp 386 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
+ 127 142
s 7299
+ 7300 1
= 7301 2549
imp 7302 89
all 7303
imp 7304 89
+ 2554 7299
= 17 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 89
imp 7272 7314
imp 7315 89
imp 7316 89
imp 386 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 2791 568
all 7326
all 7327
+ 142 255
s 7329
+ 7330 1
= 7331 2798
imp 7332 89
all 7333
imp 7334 89
+ 2803 7329
= 17 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 89
imp 7328 7344
imp 7345 89
imp 7346 89
imp 386 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7328 6996
imp 7356 89
imp 7357 89
imp 386 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
+ 5 17
= 7367 1
imp 7366 7368
imp 7355 7369
= 254 2859
imp 7371 89
all 7372
imp 7373 89
+ 2864 142
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 7382 89
imp 5296 7383
imp 7384 89
imp 7385 89
imp 386 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 5296 2897
imp 7395 89
imp 7396 89
imp 386 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 119
imp 7394 7406
all 7407
imp 554 3119
all 7409
all 7410
imp 7411 638
imp 7412 89
imp 7413 89
imp 386 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7411 587
imp 7423 89
imp 7424 89
imp 386 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 119
imp 7422 7434
all 7435
all 7436
spec 654 17 3033
spec 7437 1023 7438
spec 7408 13 7439
spec 7370 163 7440
= 254 2798
imp 7442 89
all 7443
imp 7444 89
+ 2803 142
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 2794 7454
imp 7455 89
imp 7456 89
imp 386 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 1968 2798
imp 7466 89
all 7467
imp 7468 89
+ 2803 1966
= 17 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
imp 7477 89
imp 7328 7478
imp 7479 89
imp 7480 89
imp 386 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 3062 7489
imp 7465 7490
imp 2855 7383
imp 7492 89
imp 7493 89
imp 386 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
= 1968 2859
imp 7503 89
all 7504
imp 7505 89
+ 2864 1966
= 17 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 7514 89
imp 5296 7515
imp 7516 89
imp 7517 89
imp 386 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 3173 7526
imp 7502 7527
all 7528
* 2076 391
= 184 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 2930
all 7535
all 7536
* 555 255
s 7538
* 7539 5
s 7540
= 254 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 142
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
imp 7554 89
imp 7537 7555
imp 7556 89
imp 7557 89
imp 386 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7534 3119
all 7567
all 7568
= 1968 7541
imp 7570 89
all 7571
imp 7572 89
+ 7546 1966
= 17 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7573 7579
imp 7580 89
imp 7581 89
imp 7569 7582
imp 7583 89
imp 7584 89
imp 386 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7433 7593
imp 7566 7594
all 7595
all 7596
= 1559 5
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
* 2989 555
= 59 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 401
all 7608
imp 7609 421
imp 7609 89
imp 7611 435
imp 7612 89
imp 7610 7613
imp 7614 89
imp 322 7615
imp 3361 7616
all 7617
all 7618
= 254 3382
imp 7620 89
all 7621
imp 7622 89
+ 3387 142
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 7619 7632
imp 7633 89
imp 7634 89
imp 386 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 3361 568
all 7644
all 7645
= 1968 3382
imp 7647 89
all 7648
imp 7649 89
+ 3387 1966
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7658 89
imp 7646 7659
imp 7660 89
imp 7661 89
imp 386 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 598 7670
imp 7643 7671
all 7672
all 7673
all 7674
imp 7602 7675
imp 7170 7676
spec 2358 127 3033
spec 7677 17 7678
mp 2508 7679 3033
mp 2509 7680 3033
spec 7597 17 7681
spec 7529 1 7682
spec 7491 5 7683
mp 2574 7684 3033
mp 2523 7685 3033
mp 7325 7441 7686
* 255 506
= 184 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 568
all 7693
all 7694
* 127 500
s 7696
* 7697 5
s 7698
= 4313 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 2465
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
imp 7695 7713
imp 7714 89
imp 7715 89
imp 386 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
* 255 555
= 184 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 2133
all 7730
all 7731
* 127 391
s 7733
* 7734 5
s 7735
= 2464 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 2462
= 17 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
imp 7749 89
imp 7732 7750
imp 7751 89
imp 7752 89
imp 386 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
all 7761
imp 3062 7762
spec 2496 17 3033
spec 7763 5 7764
mp 2523 7765 3033
spec 7724 127 7766
mp 7298 7687 7767
intro 7768
intro 7769
intro 7770
intro 7771
gen 7772
gen 7773
gen 7774
gen 7775
mp 2583 7269 7776
intro 7777
* 256 391
= 184 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 519
all 7784
all 7785
+ 338 1
* 1050 5
s 7788
= 7787 7789
imp 7790 89
all 7791
imp 7792 89
* 1 7789
+ 7794 337
= 17 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7793 7800
imp 7801 89
imp 7802 89
imp 7786 7803
imp 7804 89
imp 7805 89
imp 386 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 2493 7814
all 7815
* 0 500
= 184 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 440
all 7822
all 7823
s 5966
+ 7825 1
* 0 142
s 7827
* 7828 5
s 7829
= 7826 7830
imp 7831 89
all 7832
imp 7833 89
* 1 7830
+ 7835 5966
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7834 7841
imp 7842 89
imp 7843 89
imp 7824 7844
imp 7845 89
imp 7846 89
imp 386 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
ind 2493
imp 1154 519
all 7857
all 7858
+ 7828 1
= 7860 3809
imp 7861 89
all 7862
imp 7863 89
+ 3814 7827
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7872 89
imp 7859 7873
imp 7874 89
imp 7875 89
imp 386 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
* 0 5
= 1 5965
spec 49 5 3033
refl 7885
law 7888
subst 7886 7885 0 7887 7889
= 1 7885
refl 48
law 7892
subst 7891 48 0 6000 7893
subst 6437 0 48 7894 6487
subst 7884 0 7885 7890 7895
mp 7855 7856 7896
imp 1154 568
all 7898
all 7899
* 253 255
s 7901
+ 7902 1
= 7903 3809
imp 7904 89
all 7905
imp 7906 89
+ 3814 7901
= 17 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7907 7913
imp 7914 89
imp 7915 89
imp 7900 7916
imp 7917 89
imp 7918 89
imp 386 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
+ 17 5201
* 208 17
* 5 127
+ 127 7930
= 7931 1
+ 5201 17
* 6 127
= 1 7934
= 7934 1
* 371 17
* 7075 127
= 7938 1
spec 7082 5201 7083
+ 5908 5201
+ 5909 7930
+ 1 7930
= 7942 7943
refl 7941
law 7945
subst 7944 5908 17 5911 7946
spec 7098 1 7099
spec 7097 17 7948
subst 7939 7941 7928 7947 7949
subst 7939 7928 7933 7940 7950
= 7934 4014
= 6 1
+ 1 51
spec 15 1 3033
spec 14 51 7955
= 1 7106
= 7106 1
+ 1 0
s 7959
= 7114 208
add0 1
law 7962
refl 7960
law 7964
subst 7961 7959 1 7963 7965
addS 1 0
law 7967
subst 7958 7960 208 7966 7968
refl 7954
law 7970
subst 7957 7954 208 7969 7971
subst 7953 7954 371 7956 7972
refl 7929
law 7974
subst 7952 208 371 7973 7975
subst 7936 7937 7933 7951 7976
subst 7935 7929 7933 7977 7975
subst 7932 7933 7929 7978 7940
* 500 506
+ 506 7980
= 184 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 568
all 7986
all 7987
+ 500 3848
s 7989
* 7990 5
s 7991
= 444 7992
imp 7993 89
all 7994
imp 7995 89
* 1 7992
+ 7997 127
= 17 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7996 8003
imp 8004 89
imp 8005 89
imp 7988 8006
imp 8007 89
imp 8008 89
imp 386 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
+ 5 64
* 208 5
= 7080 1
+ 64 5
= 1 7130
= 7130 1
* 371 5
= 7076 1
spec 7107 64 7108
+ 372 64
+ 1 4011
= 7085 8028
spec 56 5 3033
refl 8027
law 8031
subst 8029 372 5 8030 8032
spec 7097 5 7948
subst 8025 8027 8018 8033 8034
subst 8025 8018 8021 8026 8035
= 7130 5201
refl 8019
law 8038
subst 8037 208 371 7973 8039
subst 8023 8024 8021 8036 8040
subst 8022 8019 8021 8041 8039
subst 8020 8021 8019 8042 8026
= 184 7980
imp 8044 89
all 8045
imp 8046 89
imp 8047 568
all 8048
all 8049
s 3848
* 8051 5
s 8052
= 444 8053
imp 8054 89
all 8055
imp 8056 89
* 1 8053
+ 8058 127
= 17 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8057 8064
imp 8065 89
imp 8066 89
imp 8050 8067
imp 8068 89
imp 8069 89
imp 386 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
= 2418 7992
imp 8079 89
all 8080
imp 8081 89
+ 7997 2416
= 17 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8082 8088
imp 8089 89
imp 8090 89
imp 7988 8091
imp 8092 89
imp 8093 89
imp 386 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8078 8102
+ 555 500
= 184 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 2133
all 8109
all 8110
+ 500 127
s 8112
+ 8113 1
+ 391 142
s 8115
* 8116 5
s 8117
= 8114 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 8112
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 89
imp 8111 8132
imp 8133 89
imp 8134 89
imp 386 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 6510 8143
all 8144
+ 1916 500
= 184 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 3119
all 8151
all 8152
+ 506 142
s 8154
* 8155 5
s 8156
= 2418 8157
imp 8158 89
all 8159
imp 8160 89
* 1 8157
+ 8162 2416
= 17 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8161 8168
imp 8169 89
imp 8170 89
imp 8153 8171
imp 8172 89
imp 8173 89
imp 386 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 3633 8182
all 8183
all 8184
imp 3062 8185
spec 2452 17 3033
spec 8186 5 8187
mp 2523 8188 3033
spec 8145 5201 8189
spec 8103 64 8190
mp 2493 8191 3033
subst 8017 8018 8019 8043 8192
subst 7927 7928 7929 7979 8193
intro 8194
gen 8195
mp 7816 7897 8196
intro 8197
gen 8198
gen 8199
mp 2497 7778 8200
intro 8201
imp 505 568
all 8203
all 8204
imp 8205 539
imp 8206 89
imp 8207 89
imp 386 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
+ 506 501
= 184 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 568
all 8222
all 8223
+ 500 253
s 8225
* 8226 5
s 8227
= 2418 8228
imp 8229 89
all 8230
imp 8231 89
* 1 8228
+ 8233 2416
= 17 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8232 8239
imp 8240 89
imp 8241 89
imp 8224 8242
imp 8243 89
imp 8244 89
imp 386 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8216 8253
all 8254
imp 2449 8255
all 8256
+ 391 0
= 184 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 519
all 8263
all 8264
+ 255 0
s 8266
* 8267 5
s 8268
= 1968 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 1966
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
imp 8282 89
imp 8265 8283
imp 8284 89
imp 8285 89
imp 386 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 6437 8294
all 8295
ind 2449
+ 506 0
= 184 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 568
all 8303
all 8304
+ 500 0
s 8306
* 8307 5
s 8308
= 2418 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 2416
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8305 8323
imp 8324 89
imp 8325 89
imp 386 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 6442 966
imp 8335 89
imp 8336 89
imp 386 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 6464 3710
imp 8345 8346
imp 390 2133
all 8348
all 8349
imp 8350 5985
imp 8351 89
imp 8352 89
imp 386 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8350 457
imp 8362 89
imp 8363 89
imp 386 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 119
imp 8361 8373
all 8374
spec 7437 0 7438
spec 8375 0 8376
spec 8347 1 8377
spec 977 17 3033
mp 6426 8378 8379
mp 6437 8380 3033
+ 8267 1
= 8382 3809
imp 8383 89
all 8384
imp 8385 89
+ 3814 8266
= 17 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 89
imp 7900 8395
imp 8396 89
imp 8397 89
imp 386 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
+ 127 0
= 1 8407
add0 17
law 8409
refl 7115
law 8411
subst 8408 7115 17 8410 8412
= 1 7115
refl 7113
law 8415
subst 8414 7113 5 7119 8416
subst 3062 5 7113 8417 3033
subst 8406 17 7115 8413 8418
subst 8334 0 1 8381 8419
intro 8420
gen 8421
mp 8296 8297 8422
imp 2147 89
all 8424
spec 3636 5 3637
+ 555 1379
= 184 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 2133
all 8432
all 8433
+ 2420 1
+ 391 256
s 8436
* 8437 5
s 8438
= 8435 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 2419
= 17 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
imp 8452 89
imp 8434 8453
imp 8454 89
imp 8455 89
imp 386 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
+ 555 391
= 184 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 2133
all 8470
all 8471
+ 391 255
s 8473
* 8474 5
s 8475
= 8114 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 8112
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
imp 8489 89
imp 8472 8490
imp 8491 89
imp 8492 89
imp 386 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 3488 89
+ 1916 2179
= 184 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 3119
all 8508
all 8509
+ 391 127
s 8511
+ 8512 1
s 8217
* 8514 5
s 8515
= 8513 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 8511
= 17 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
imp 8529 89
imp 8510 8530
imp 8531 89
imp 8532 89
imp 386 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 3488 209
imp 8502 119
imp 8543 89
imp 8542 8544
imp 1383 2133
all 8546
all 8547
imp 8548 6531
imp 8549 89
imp 8550 89
imp 386 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 2075 3119
all 8560
all 8561
imp 8562 2109
imp 8563 89
imp 8564 89
imp 386 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 2183 3119
all 8574
all 8575
imp 8576 2303
imp 8577 89
imp 8578 89
imp 386 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 395 3097
all 8588
imp 8589 1415
imp 8589 89
imp 8591 670
imp 8592 89
imp 8590 8593
imp 8594 89
imp 8587 8595
imp 8573 8596
imp 3066 3223
all 8598
all 8599
imp 8600 3085
imp 8601 89
imp 8602 89
imp 386 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 6615 3223
all 8612
all 8613
imp 8614 6635
imp 8615 89
imp 8616 89
imp 386 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
all 4733
imp 8626 1415
imp 8626 89
imp 8628 670
imp 8629 89
imp 8627 8630
imp 8631 89
imp 8625 8632
imp 8611 8633
all 8634
imp 554 3325
all 8636
all 8637
imp 8638 638
imp 8639 89
imp 8640 89
imp 386 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 1383 3325
all 8650
all 8651
imp 8652 1403
imp 8653 89
imp 8654 89
imp 386 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 3308 1415
imp 3308 89
imp 8665 670
imp 8666 89
imp 8664 8667
imp 8668 89
imp 8663 8669
imp 8649 8670
all 8671
all 8672
spec 1425 142 3033
spec 8673 17 8674
spec 8635 1 8675
spec 8597 5 8676
mp 2147 8677 3033
mp 8559 8678 3033
mp 8543 3033 3033
intro 8680
intro 8681
mp 8545 8679 8682
intro 8683
dne 8684
mp 8502 8685 3033
subst 908 5 1 8686 5943
imp 1154 3119
all 8688
all 8689
+ 8116 1
= 8691 3809
imp 8692 89
all 8693
imp 8694 89
+ 3814 8115
= 17 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8695 8701
imp 8702 89
imp 8703 89
imp 8690 8704
imp 8705 89
imp 8706 89
imp 386 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
s 148
+ 142 183
= 2417 1
+ 17 142
+ 51 8719
+ 255 276
= 1 8721
= 8721 1
+ 142 7077
+ 51 127
+ 255 8725
= 8726 1
+ 51 148
+ 51 2416
= 8729 371
+ 255 1
+ 1 255
= 8731 8732
spec 15 142 3033
spec 8733 17 8734
refl 8728
law 8736
subst 8730 148 8719 8735 8737
+ 255 371
+ 51 8731
= 8739 8740
+ 500 8
+ 500 1
+ 5 8743
= 8742 8744
all 8745
spec 34 142 3033
spec 8746 51 8747
spec 8741 17 8748
subst 8727 8728 8720 8738 8749
= 8721 8731
= 276 1
spec 7082 51 7083
+ 127 51
= 1 8754
= 8754 1
s 8407
= 8757 208
refl 7116
law 8759
subst 8758 7115 17 8410 8760
addS 17 0
law 8762
subst 8756 7116 183 8761 8763
refl 7110
law 8765
subst 8755 7110 183 8764 8766
subst 8752 7110 7077 8753 8767
refl 8717
law 8769
subst 8751 183 7077 8768 8770
subst 8723 8724 8720 8750 8771
subst 8722 8717 8720 8772 8770
+ 8719 51
+ 127 255
+ 8775 51
= 8776 1
+ 51 142
+ 17 8778
+ 127 371
+ 51 128
= 8780 8781
+ 142 8
+ 5 143
= 8783 8784
all 8785
spec 34 17 3033
spec 8786 51 8787
spec 8782 142 8788
+ 142 51
+ 17 8790
+ 255 51
+ 127 8792
= 8793 128
spec 8733 51 8734
refl 8791
law 8796
subst 8794 8790 8778 8795 8797
+ 8775 1
+ 127 8731
= 8799 8800
+ 142 5
+ 8802 1
= 8803 8783
all 8804
spec 23 17 3033
spec 8805 142 8806
spec 8801 51 8807
subst 8777 8791 8779 8798 8808
subst 8777 8779 8720 8789 8809
s 8719
= 1 8776
+ 8719 0
s 8813
+ 8775 0
s 8815
= 8816 208
add0 8719
law 8818
refl 8814
law 8820
subst 8817 8813 8719 8819 8821
addS 8719 0
law 8823
subst 8777 8814 8811 8822 8824
refl 8774
law 8826
subst 8812 8774 8811 8825 8827
= 2417 208
refl 8716
law 8830
subst 8829 148 8719 8735 8831
subst 8718 8811 8774 8828 8832
subst 8718 8774 8720 8810 8833
subst 8718 8720 8717 8773 8834
+ 1916 506
s 8836
= 184 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 3119
all 8842
all 8843
s 2408
s 8845
* 8846 5
s 8847
= 444 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 127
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
imp 386 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
refl 128
law 8874
= 59 2419
imp 8876 89
all 8877
imp 8878 89
imp 8879 400
imp 953 8880
all 8881
imp 8882 89
= 184 8836
imp 8884 89
all 8885
imp 8886 89
imp 8887 3119
all 8888
all 8889
* 8845 5
s 8891
= 444 8892
imp 8893 89
all 8894
imp 8895 89
* 1 8892
+ 8897 127
= 17 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8896 8903
imp 8904 89
imp 8905 89
imp 8890 8906
imp 8907 89
imp 8908 89
imp 386 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
= 59 8473
imp 8918 89
all 8919
imp 8920 89
imp 8921 400
imp 395 8922
all 8923
imp 8924 89
imp 8925 8873
imp 8917 8926
imp 505 3223
all 8928
all 8929
imp 8930 539
imp 8931 89
imp 8932 89
imp 386 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 514 8941
imp 5336 8942
all 8943
spec 1343 142 3033
spec 8944 148 8945
spec 8927 128 8946
mp 8501 8947 3033
imp 8882 3488
imp 3488 8882
imp 8950 89
imp 8949 8951
+ 391 17
= 59 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 400
imp 395 8958
all 8959
imp 8960 5765
imp 5765 8960
imp 8962 89
imp 8961 8963
imp 8964 89
spec 2378 142 3033
spec 8965 17 8966
mp 8949 3033 3033
intro 8968
intro 8969
mp 8952 8967 8970
intro 8971
dne 8972
mp 8882 8973 3033
mp 3488 3033 8974
intro 8975
mp 8883 8948 8976
subst 8873 128 128 8875 8977
subst 8715 8716 8717 8835 8978
subst 8541 1 5 8687 8979
mp 8464 3033 8980
intro 8981
mp 8542 3033 3033
intro 8983
intro 8984
mp 8545 8679 8985
intro 8986
dne 8987
mp 3488 8988 3033
subst 908 5 208 8989 5943
+ 391 253
s 8991
+ 8992 1
= 8993 3809
imp 8994 89
all 8995
imp 8996 89
+ 3814 8991
= 17 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8997 9003
imp 9004 89
imp 9005 89
imp 8690 9006
imp 9007 89
imp 9008 89
imp 386 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
s 128
+ 127 208
s 8802
= 9020 1
+ 51 7081
+ 142 6
= 1 9023
= 9023 1
+ 142 7075
= 9026 1
+ 51 8802
= 9028 371
+ 1 142
= 143 9030
spec 15 127 3033
spec 9031 1 9032
refl 8781
law 9034
subst 9029 128 7081 9033 9035
+ 142 371
+ 51 143
= 9037 9038
+ 255 8
+ 5 8731
= 9040 9041
all 9042
spec 34 127 3033
spec 9043 51 9044
spec 9039 1 9045
subst 9027 8781 9022 9036 9046
= 9023 143
refl 9019
law 9049
subst 9048 208 371 7973 9050
subst 9025 8780 9022 9047 9051
subst 9024 9019 9022 9052 9050
+ 7081 51
+ 5 142
+ 9055 51
= 9056 1
+ 1 8725
+ 5 371
+ 51 8
= 9059 9060
spec 34 1 3033
spec 33 51 9062
spec 9061 127 9063
+ 1 8754
+ 5 8790
= 9066 8
spec 9031 51 9032
refl 9065
law 9069
subst 9067 8754 8725 9068 9070
+ 9055 1
= 9072 8784
spec 23 1 3033
spec 22 127 9074
spec 9073 51 9075
subst 9057 9065 9058 9071 9076
subst 9057 9058 9022 9064 9077
s 7081
= 1 9056
+ 7081 0
s 9081
+ 9055 0
s 9083
= 9084 208
add0 7081
law 9086
refl 9082
law 9088
subst 9085 9081 7081 9087 9089
addS 7081 0
law 9091
subst 9057 9082 9079 9090 9092
refl 9054
law 9094
subst 9080 9054 9079 9093 9095
= 9020 208
refl 9018
law 9098
subst 9097 128 7081 9033 9099
subst 9021 9079 9054 9096 9100
subst 9021 9054 9022 9078 9101
subst 9021 9022 9019 9053 9102
= 800 8848
imp 9104 89
all 9105
imp 9106 89
+ 8853 276
= 17 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9107 9113
imp 9114 89
imp 9115 89
imp 8844 9116
imp 9117 89
imp 9118 89
imp 386 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 8924 9127
imp 8917 9128
imp 8930 1357
imp 9130 89
imp 9131 89
imp 386 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 512 9140
imp 5336 9141
all 9142
spec 1372 142 3033
spec 9143 148 9144
spec 9129 128 9145
mp 8501 9146 3033
mp 8950 3033 3033
intro 9148
intro 9149
mp 8952 8967 9150
intro 9151
dne 9152
mp 3488 9153 3033
mp 8882 9147 9154
subst 8873 9018 9019 9103 9155
subst 9017 8716 8717 8835 9156
subst 8541 208 5 8990 9157
mp 8464 3033 9158
intro 9159
mp 8502 8982 9160
intro 9161
dne 9162
intro 9163
imp 8562 3051
imp 9165 89
imp 9166 89
imp 386 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
= 8513 8892
imp 9176 89
all 9177
imp 9178 89
+ 8897 8511
= 17 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 89
imp 8890 9188
imp 9189 89
imp 9190 89
imp 386 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9175 9199
spec 9200 1 3033
mp 2147 9201 3033
mp 8501 9164 9202
mp 8464 3033 9203
intro 9204
gen 9205
mp 8425 8426 9206
intro 9207
dne 9208
intro 9209
gen 9210
intro 9211
gen 9212
mp 8257 8423 9213
intro 9214
gen 9215
gen 9216
mp 2453 8202 9217
intro 9218
= 59 1966
imp 9220 89
all 9221
imp 9222 89
imp 9223 400
imp 606 9224
spec 9225 1 3033
mp 399 9226 3033
= 70 142
imp 9228 89
all 9229
imp 9230 89
= 70 8802
imp 9232 89
all 9233
imp 9234 89
imp 700 9235
imp 9231 9236
spec 2363 1 3033
spec 2362 17 9238
spec 9237 5 9239
mp 399 9240 3033
mp 668 9241 3033
mp 2369 9227 9242
intro 9243
intro 9244
gen 9245
intro 9246
mp 2373 3033 9247
spec 1337 1 3033
mp 399 9249 3033
imp 9235 700
imp 9231 9251
spec 1538 1 3033
spec 1537 17 9253
spec 9252 5 9254
mp 399 9255 3033
mp 2369 9256 3033
mp 668 9250 9257
intro 9258
intro 9259
gen 9260
intro 9261
mp 2374 9248 9262
intro 9263
gen 9264
gen 9265
mp 2379 9219 9266
intro 9267
= 1592 2365
imp 9269 89
all 9270
imp 9271 89
= 1592 17
imp 9273 89
all 9274
= 1559 1966
imp 9276 89
all 9277
imp 9278 89
* 142 8
= 9280 2365
spec 9277 8 3033
* 255 18
= 9283 1
+ 1590 1592
* 255 17
+ 9286 1557
= 9287 1
= 1558 143
refl 1602
law 9290
subst 9289 1592 17 3033 9291
+ 1 1557
= 9287 9293
refl 9285
law 9295
subst 9294 1590 127 3033 9296
subst 9288 1602 2365 9292 9297
* 255 25
+ 9286 1559
= 9299 9300
* 500 8
+ 3857 3693
= 9302 9303
all 9304
spec 74 142 3033
spec 9305 5 9306
spec 9301 1 9307
subst 9284 9285 2365 9298 9308
mp 9281 9282 9309
intro 9310
mp 9279 3033 9311
intro 9312
gen 9313
mp 9275 3033 9314
intro 9315
dne 9316
mp 9272 3033 9317
intro 9318
gen 9319
mp 737 3033 9320
intro 9321
dne 9322
intro 9323
intro 9324
gen 9325
gen 9326
gen 9327
mp 2364 9268 9328
intro 9329
* 555 1379
= 184 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 1930
all 9336
all 9337
* 391 256
s 9339
* 9340 5
s 9341
= 254 9342
imp 9343 89
all 9344
imp 9345 89
* 1 9342
+ 9347 142
= 17 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9346 9353
imp 9354 89
imp 9355 89
imp 9338 9356
imp 9357 89
imp 9358 89
imp 386 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9335 568
all 9368
all 9369
= 1968 9342
imp 9371 89
all 9372
imp 9373 89
+ 9347 1966
= 17 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
imp 9382 89
imp 9370 9383
imp 9384 89
imp 9385 89
imp 386 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 1414 9394
imp 9367 9395
all 9396
all 9397
imp 1996 9398
all 9399
* 506 0
= 184 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 2542
all 9406
all 9407
* 500 0
s 9409
* 9410 5
s 9411
= 254 9412
imp 9413 89
all 9414
imp 9415 89
* 1 9412
+ 9417 142
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9416 9423
imp 9424 89
imp 9425 89
imp 9408 9426
imp 9427 89
imp 9428 89
imp 386 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9405 519
all 9438
all 9439
= 1968 9412
imp 9441 89
all 9442
imp 9443 89
+ 9417 1966
= 17 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9444 9450
imp 9451 89
imp 9452 89
imp 9440 9453
imp 9454 89
imp 9455 89
imp 386 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 6437 9464
imp 9437 9465
all 9466
all 9467
ind 1996
imp 6545 638
imp 9470 89
imp 9471 89
imp 386 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
= 1968 573
imp 9481 89
all 9482
imp 9483 89
+ 578 1966
= 17 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 9484 9490
imp 9491 89
imp 9492 89
imp 571 9493
imp 9494 89
imp 9495 89
imp 386 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 6464 9504
imp 9480 9505
all 9506
all 9507
* 5 0
* 17 0
= 1 9510
mul0 5
law 9512
refl 9509
law 9514
subst 9511 9509 0 9513 9515
= 1 18
= 13 5
imp 6390 5985
imp 9519 89
imp 9520 89
imp 386 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 390 1930
all 9530
all 9531
imp 9532 457
imp 9533 89
imp 9534 89
imp 386 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 206
spec 470 1023 3033
spec 9544 5 9545
mp 9529 9546 3033
subst 908 5 0 9547 5943
spec 3 1 3033
subst 9518 0 5 9548 9549
refl 8
law 9551
subst 9517 8 1 9550 9552
subst 6464 1 8 9553 3033
intro 9554
intro 9555
gen 9556
gen 9557
subst 9508 0 9509 9516 9558
mp 9468 9469 9559
= 127 208
imp 9561 89
all 9562
spec 213 17 3033
= 0 17
spec 3712 17 3713
spec 3724 17 3729
mp 3722 9567 3731
mp 1903 3033 3033
intro 9569
intro 9570
mp 1908 3033 9571
intro 9572
dne 9573
mp 1903 9568 9574
mp 1140 9566 9575
subst 1472 17 0 3033 5463
mp 9565 9576 9577
intro 9578
mp 1790 9564 9579
* 1916 2179
= 184 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 2090
all 9586
all 9587
* 506 501
s 9589
* 9590 5
s 9591
= 254 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 142
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 89
imp 9588 9606
imp 9607 89
imp 9608 89
imp 386 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9585 2133
all 9618
all 9619
= 1968 9592
imp 9621 89
all 9622
imp 9623 89
+ 9597 1966
= 17 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9624 9630
imp 9631 89
imp 9632 89
imp 9620 9633
imp 9634 89
imp 9635 89
imp 386 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 2314 9644
imp 9617 9645
all 9646
all 9647
imp 554 2930
all 9649
all 9650
imp 9651 638
imp 9652 89
imp 9653 89
imp 386 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 7411 9493
imp 9663 89
imp 9664 89
imp 386 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 6646 9673
imp 9662 9674
all 9675
all 9676
+ 163 208
* 127 6
+ 5201 6
* 1 183
= 9680 9681
subst 2502 127 208 3033 4477
+ 7130 6
= 9684 1
+ 1 8021
+ 51 9686
* 208 6
* 6 183
= 1 9689
= 9689 1
* 371 7075
* 7075 7077
= 9693 1
+ 1 64
+ 7075 9695
+ 5 4011
+ 7077 9697
= 9698 1
+ 5 9695
+ 51 9700
+ 17 9697
+ 51 9702
= 9703 371
= 9702 1
+ 1 8018
+ 5 7080
= 9707 8
refl 9706
law 9709
subst 9708 8018 8021 8026 9710
+ 127 8
+ 5 128
= 9712 9713
all 9714
spec 34 5 3033
spec 9715 1 9716
spec 32 64 9717
subst 9705 9706 9686 9711 9718
refl 9701
law 9720
subst 9704 9700 9686 9719 9721
+ 7077 1
+ 51 25
= 9723 9724
+ 7075 1
= 9726 9060
all 9727
spec 23 51 3033
spec 9728 5 9729
spec 9725 9695 9730
subst 9699 9701 9687 9722 9731
* 51 7075
* 1 7075
+ 9733 9734
* 51 7077
* 5 7077
+ 9736 9737
= 9738 1
+ 7075 9734
+ 7077 9737
= 9741 9723
= 9737 1
+ 52 64
* 5 51
+ 9745 4011
= 9746 8028
spec 53 1 3033
refl 9744
law 9749
subst 9747 52 1 9748 9750
* 5 371
+ 9745 59
= 9752 9753
spec 74 1 3033
spec 73 51 9755
spec 9754 5 9756
subst 9743 9744 9695 9751 9757
refl 9740
law 9759
subst 9742 9734 9695 9758 9760
+ 1 9737
= 9738 9762
= 9736 1
+ 754 372
+ 754 5908
= 9766 1
+ 51 372
+ 51 5908
= 9769 371
refl 9768
law 9771
subst 9770 372 5 8030 9772
+ 1 5908
= 9766 9774
spec 56 51 3033
refl 9765
law 9777
subst 9775 754 51 9776 9778
subst 9767 9768 7075 9773 9779
* 51 371
+ 754 55
= 9781 9782
* 51 8
+ 372 55
= 9784 9785
all 9786
spec 74 51 3033
spec 9787 51 9788
spec 9783 5 9789
subst 9764 9765 7075 9780 9790
refl 9735
law 9792
subst 9763 9733 7075 9791 9793
subst 9739 9740 9696 9761 9794
spec 7097 7075 7948
subst 9694 9735 9696 9795 9796
subst 9694 9696 9687 9732 9797
* 371 6
* 7075 183
= 9800 7095
refl 9799
law 9802
subst 9801 6 7075 7129 9803
= 9689 9681
refl 9688
law 9806
subst 9805 208 371 7973 9807
subst 9691 9799 9692 9804 9808
subst 9691 9692 9687 9798 9809
subst 9690 9688 9687 9810 9807
+ 8021 371
+ 7053 7075
= 9813 1
+ 51 13
+ 64 9815
+ 51 7367
+ 4011 9817
= 9818 1
+ 64 13
+ 51 9820
+ 4011 7367
+ 51 9822
= 9823 371
+ 4011 8
+ 4011 1
+ 5 9826
= 9825 9827
+ 1823 8
+ 5 7055
= 9829 9830
all 9831
spec 34 64 3033
spec 9832 1 9833
spec 9828 5 9834
refl 9821
law 9836
subst 9824 9820 9686 9835 9837
+ 4011 371
+ 51 9826
= 9839 9840
spec 9832 51 9833
spec 9841 13 9842
subst 9819 9821 9687 9838 9843
+ 64 9059
+ 17 7075
+ 4011 9846
= 9847 9826
= 9846 1
+ 51 18
= 9850 371
spec 7107 1 7108
refl 9060
law 9853
subst 9851 8 13 9852 9854
+ 17 371
= 9856 9724
spec 9715 51 9716
spec 9857 1 9858
subst 9849 9060 9815 9855 9859
refl 9845
law 9861
subst 9848 9059 9815 9860 9862
+ 7053 1
+ 4011 25
= 9864 9865
+ 1823 5
+ 9867 1
= 9868 9829
all 9869
spec 23 64 3033
spec 9870 5 9871
spec 9866 371 9872
subst 9814 9845 9816 9863 9873
subst 9814 9816 9687 9844 9874
+ 8021 208
+ 7053 6
= 9877 9864
refl 9876
law 9879
subst 9878 208 371 7973 9880
+ 1 6
= 9684 9882
+ 8019 208
refl 9884
law 9885
subst 9883 8019 8021 8041 9886
subst 9685 9876 9812 9881 9887
subst 9685 9812 9687 9875 9888
subst 9685 9687 9688 9811 9889
subst 9682 208 127 9683 9890
* 2076 555
+ 9892 1379
= 184 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 2930
all 9898
all 9899
+ 1911 256
s 9901
* 9902 5
s 9903
= 254 9904
imp 9905 89
all 9906
imp 9907 89
* 1 9904
+ 9909 142
= 17 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9908 9915
imp 9916 89
imp 9917 89
imp 9900 9918
imp 9919 89
imp 9920 89
imp 386 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9897 3119
all 9930
all 9931
= 1968 9904
imp 9933 89
all 9934
imp 9935 89
+ 9909 1966
= 17 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9936 9942
imp 9943 89
imp 9944 89
imp 9932 9945
imp 9946 89
imp 9947 89
imp 386 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 6646 9956
imp 9929 9957
all 9958
all 9959
imp 1695 9960
= 184 2252
imp 9962 89
all 9963
imp 9964 89
imp 9965 2090
all 9966
all 9967
s 2261
* 9969 5
s 9970
= 254 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 142
= 17 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
imp 9984 89
imp 9968 9985
imp 9986 89
imp 9987 89
imp 386 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9965 2133
all 9997
all 9998
= 1968 9971
imp 10000 89
all 10001
imp 10002 89
+ 9976 1966
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10003 10009
imp 10010 89
imp 10011 89
imp 9999 10012
imp 10013 89
imp 10014 89
imp 386 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 6909 10023
imp 9996 10024
all 10025
all 10026
= 7 500
imp 10028 89
all 10029
imp 10030 89
* 2916 506
+ 10032 1379
= 184 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 3003
all 10038
all 10039
* 1916 500
+ 10041 256
s 10042
* 10043 5
s 10044
= 254 10045
imp 10046 89
all 10047
imp 10048 89
* 1 10045
+ 10050 142
= 17 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10049 10056
imp 10057 89
imp 10058 89
imp 10040 10059
imp 10060 89
imp 10061 89
imp 386 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 2183 3223
all 10071
all 10072
imp 10073 2303
imp 10074 89
imp 10075 89
imp 386 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10037 3223
all 10085
all 10086
= 1968 10045
imp 10088 89
all 10089
imp 10090 89
+ 10050 1966
= 17 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10091 10097
imp 10098 89
imp 10099 89
imp 10087 10100
imp 10101 89
imp 10102 89
imp 386 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10084 10111
imp 10070 10112
all 10113
all 10114
imp 10031 10115
all 10116
imp 7597 10117
imp 7160 10118
imp 7170 10119
imp 6765 89
= 7 391
imp 10122 89
all 10123
imp 10124 89
+ 3362 1379
= 184 10126
imp 10127 89
all 10128
imp 10129 89
* 4132 1916
= 59 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 401
all 10136
imp 10137 421
imp 10137 89
imp 10139 435
imp 10140 89
imp 10138 10141
imp 10142 89
imp 322 10143
imp 10130 10144
all 10145
all 10146
* 2076 500
+ 10148 256
s 10149
* 10150 5
s 10151
= 254 10152
imp 10153 89
all 10154
imp 10155 89
* 1 10152
+ 10157 142
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 89
imp 10147 10166
imp 10167 89
imp 10168 89
imp 386 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10130 2133
all 10178
all 10179
= 1968 10152
imp 10181 89
all 10182
imp 10183 89
+ 10157 1966
= 17 10185
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
imp 10184 10190
imp 10191 89
imp 10192 89
imp 10180 10193
imp 10194 89
imp 10195 89
imp 386 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 2314 10204
imp 10177 10205
all 10206
all 10207
imp 10125 10208
all 10209
imp 7674 10210
imp 10121 10211
imp 7171 10212
all 10213
spec 2352 127 3033
spec 10214 17 10215
spec 10120 5 10216
mp 2508 10217 3033
mp 2509 10218 3033
mp 10027 10219 3033
spec 9961 1 10220
imp 7953 201
spec 125 208 3033
spec 10222 127 10223
mp 2584 10224 9683
mp 1654 10221 10225
subst 9677 9678 9679 9891 10226
mp 9648 3033 10227
intro 10228
gen 10229
mp 9563 9580 10230
intro 10231
dne 10232
intro 10233
gen 10234
mp 9400 9560 10235
intro 10236
intro 10237
gen 10238
gen 10239
mp 2359 9330 10240
intro 10241
= 405 142
imp 10243 89
all 10244
imp 10245 89
+ 2252 6619
= 184 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 2090
all 10252
all 10253
+ 2261 1387
s 10255
* 10256 5
s 10257
= 254 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 142
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
imp 10271 89
imp 10254 10272
imp 10273 89
imp 10274 89
imp 386 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10251 2133
all 10284
all 10285
= 1968 10258
imp 10287 89
all 10288
imp 10289 89
+ 10263 1966
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 10286 10299
imp 10300 89
imp 10301 89
imp 386 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 2314 10310
imp 10283 10311
all 10312
all 10313
imp 10246 10314
imp 2346 10315
all 10316
+ 1911 51
= 184 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 1930
all 10323
all 10324
+ 1934 51
s 10326
* 10327 5
s 10328
= 254 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 142
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 10342 89
imp 10325 10343
imp 10344 89
imp 10345 89
imp 386 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10322 568
all 10355
all 10356
= 1968 10329
imp 10358 89
all 10359
imp 10360 89
+ 10334 1966
= 17 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10361 10367
imp 10368 89
imp 10369 89
imp 10357 10370
imp 10371 89
imp 10372 89
imp 386 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 1414 10381
imp 10354 10382
all 10383
all 10384
imp 1140 10385
ind 2346
imp 554 2090
all 10388
all 10389
imp 10390 638
imp 10391 89
imp 10392 89
imp 386 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 2136 9493
imp 10402 89
imp 10403 89
imp 386 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 2314 10412
imp 10401 10413
all 10414
all 10415
+ 70 51
s 163
= 10418 1
+ 51 5201
+ 163 51
= 1 10421
= 10421 1
+ 5201 51
+ 7930 1
= 10425 7943
spec 15 5201 3033
spec 10426 51 10427
= 10421 7954
= 734 4014
spec 66 17 3033
spec 10430 1 10431
refl 10417
law 10433
subst 10429 70 5201 10432 10434
subst 10423 10424 10420 10428 10435
subst 10422 10417 10420 10436 10434
s 5201
+ 7930 51
= 1 10439
= 10439 1
+ 5201 0
s 10442
+ 7930 0
s 10444
= 10445 208
add0 5201
law 10447
refl 10443
law 10449
subst 10446 10442 5201 10448 10450
addS 5201 0
law 10452
subst 10441 10443 10438 10451 10453
refl 10424
law 10455
subst 10440 10424 10438 10454 10456
= 10418 208
refl 1068
law 10459
subst 10458 70 5201 10432 10460
subst 10419 10438 10424 10457 10461
subst 10419 10424 10420 10428 10462
subst 10419 10420 10417 10437 10463
imp 3565 2090
all 10465
all 10466
= 254 3586
imp 10468 89
all 10469
imp 10470 89
+ 3591 142
= 17 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
imp 10479 89
imp 10467 10480
imp 10481 89
imp 10482 89
imp 386 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 3565 2133
all 10492
all 10493
= 1968 3586
imp 10495 89
all 10496
imp 10497 89
+ 3591 1966
= 17 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10498 10504
imp 10505 89
imp 10506 89
imp 10494 10507
imp 10508 89
imp 10509 89
imp 386 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 2147 10518
imp 10491 10519
all 10520
all 10521
s 3561
= 184 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 2090
all 10528
all 10529
s 3584
* 10531 5
s 10532
= 254 10533
imp 10534 89
all 10535
imp 10536 89
* 1 10533
+ 10538 142
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10537 10544
imp 10545 89
imp 10546 89
imp 10530 10547
imp 10548 89
imp 10549 89
imp 386 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 8548 1403
imp 10559 89
imp 10560 89
imp 386 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10527 2133
all 10570
all 10571
= 1968 10533
imp 10573 89
all 10574
imp 10575 89
+ 10538 1966
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
imp 10584 89
imp 10572 10585
imp 10586 89
imp 10587 89
imp 386 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10569 10596
imp 10558 10597
all 10598
all 10599
imp 10522 10600
imp 2509 10601
imp 2508 10602
= 1559 17
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
* 2916 555
= 59 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 401
all 10614
imp 10615 421
imp 10615 89
imp 10617 435
imp 10618 89
imp 10616 10619
imp 10620 89
imp 322 10621
imp 7534 10622
all 10623
all 10624
imp 10625 7555
imp 10626 89
imp 10627 89
imp 386 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 7534 568
all 10637
all 10638
imp 10639 7582
imp 10640 89
imp 10641 89
imp 386 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 598 10650
imp 10636 10651
all 10652
all 10653
s 7530
= 184 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 10622
all 10660
all 10661
s 7539
* 10663 5
s 10664
= 254 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 142
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 10678 89
imp 10662 10679
imp 10680 89
imp 10681 89
imp 386 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10659 568
all 10691
all 10692
= 1968 10665
imp 10694 89
all 10695
imp 10696 89
+ 10670 1966
= 17 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10705 89
imp 10693 10706
imp 10707 89
imp 10708 89
imp 386 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 1414 10717
imp 10690 10718
all 10719
all 10720
imp 10654 10721
imp 10608 10722
imp 7170 10723
all 10724
spec 2068 17 3033
spec 10725 5 10726
spec 10603 1 10727
mp 1909 10728 3033
mp 1910 10729 3033
mp 1996 10730 3033
subst 10416 1068 10417 10464 10731
intro 10732
mp 10386 10387 10733
s 9678
s 208
+ 163 10736
+ 161 6
s 10738
= 10739 1
+ 51 7943
+ 51 10741
+ 161 404
= 1 10743
= 10743 1
+ 51 371
+ 7930 10746
+ 51 7075
+ 1818 10748
= 10749 1
+ 7930 371
+ 51 10751
+ 1818 7075
+ 51 10753
= 10754 371
= 10753 1
+ 51 10425
+ 1818 5
+ 51 10758
= 10759 371
+ 1818 1
+ 1 1818
= 10761 10762
spec 15 7930 3033
spec 10763 1 10764
refl 10757
law 10766
subst 10760 10425 7943 10765 10767
+ 1818 371
+ 51 10761
= 10769 10770
+ 2465 8
+ 2465 1
+ 5 10773
= 10772 10774
all 10775
spec 34 7930 3033
spec 10776 51 10777
spec 10771 1 10778
subst 10756 10757 10741 10768 10779
refl 10752
law 10781
subst 10755 10751 10741 10780 10782
spec 10771 371 10778
subst 10750 10752 10742 10783 10784
+ 7930 10736
+ 1818 404
= 10787 10761
= 404 1
+ 371 51
+ 7075 51
= 10791 1
+ 51 7954
+ 51 7106
= 10794 371
refl 10793
law 10796
subst 10795 7954 371 7956 10797
spec 9728 1 9729
spec 9727 51 10799
subst 10792 10793 10746 10798 10800
s 371
= 1 10791
+ 371 0
s 10804
+ 7075 0
s 10806
= 10807 208
add0 371
law 10809
refl 10805
law 10811
subst 10808 10804 371 10810 10812
addS 371 0
law 10814
subst 10792 10805 10802 10813 10815
refl 10790
law 10817
subst 10803 10790 10802 10816 10818
= 404 208
refl 10736
law 10821
subst 10820 208 371 7973 10822
subst 10789 10802 10790 10819 10823
subst 10789 10790 10746 10801 10824
refl 10786
law 10826
subst 10788 10736 10746 10825 10827
+ 1 404
= 10743 10829
= 1592 5109
spec 66 127 3033
spec 10831 5 10832
refl 10737
law 10834
subst 10830 163 7930 10833 10835
subst 10745 10786 10747 10828 10836
subst 10745 10747 10742 10785 10837
subst 10744 10737 10742 10838 10835
+ 10741 51
+ 5 1818
+ 51 10841
+ 10842 51
= 10843 1
+ 7943 51
+ 51 10845
+ 10841 51
+ 51 10847
= 10848 371
= 10847 1
+ 51 7930
+ 1 10851
spec 9061 7930 9063
+ 1 10439
+ 1818 51
+ 5 10855
= 10856 8
spec 10763 51 10764
refl 10854
law 10859
subst 10857 10439 10851 10858 10860
+ 10841 1
+ 5 10761
= 10862 10863
spec 22 7930 9074
spec 10864 51 10865
subst 10850 10854 10852 10861 10866
subst 10850 10852 10741 10853 10867
refl 10846
law 10869
subst 10849 10845 10741 10868 10870
+ 10842 1
+ 51 10862
= 10872 10873
spec 9728 7943 9729
spec 10874 51 10875
subst 10844 10846 10742 10871 10876
s 10741
= 1 10843
+ 10741 0
s 10880
+ 10842 0
s 10882
= 10883 208
add0 10741
law 10885
refl 10881
law 10887
subst 10884 10880 10741 10886 10888
addS 10741 0
law 10890
subst 10844 10881 10878 10889 10891
refl 10840
law 10893
subst 10879 10840 10878 10892 10894
= 10739 208
= 10738 1
+ 7930 208
+ 1818 6
= 10899 10761
refl 10898
law 10901
subst 10900 208 371 7973 10902
= 10738 9882
refl 9678
law 10905
subst 10904 163 7930 10833 10906
subst 10897 10898 10751 10903 10907
subst 10897 10751 10741 10780 10908
refl 10735
law 10910
subst 10896 9678 10741 10909 10911
subst 10740 10878 10840 10895 10912
subst 10740 10840 10742 10877 10913
subst 10740 10742 10737 10839 10914
+ 3174 183
= 59 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 400
imp 602 10921
all 10922
+ 3891 276
= 59 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 400
imp 953 10929
all 10930
+ 9892 2179
= 184 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 2930
all 10937
all 10938
+ 1911 501
s 10940
* 10941 5
s 10942
= 254 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 142
= 17 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
imp 10956 89
imp 10939 10957
imp 10958 89
imp 10959 89
imp 386 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10936 3119
all 10969
all 10970
= 1968 10943
imp 10972 89
all 10973
imp 10974 89
+ 10948 1966
= 17 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 89
imp 10971 10984
imp 10985 89
imp 10986 89
imp 386 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 7433 10995
imp 10968 10996
all 10997
all 10998
s 10932
= 184 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 2930
all 11005
all 11006
s 10941
* 11008 5
s 11009
= 254 11010
imp 11011 89
all 11012
imp 11013 89
* 1 11010
+ 11015 142
= 17 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11014 11021
imp 11022 89
imp 11023 89
imp 11007 11024
imp 11025 89
imp 11026 89
imp 386 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11004 3119
all 11036
all 11037
= 1968 11010
imp 11039 89
all 11040
imp 11041 89
+ 11015 1966
= 17 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 11050 89
imp 11038 11051
imp 11052 89
imp 11053 89
imp 386 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 7433 11062
imp 11035 11063
all 11064
all 11065
imp 10999 11066
imp 10931 11067
imp 2075 3003
all 11069
all 11070
imp 11071 2109
imp 11072 89
imp 11073 89
imp 386 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 6658 587
imp 11083 89
imp 11084 89
imp 386 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 2075 3223
all 11094
all 11095
imp 11096 2163
imp 11097 89
imp 11098 89
imp 386 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11093 11107
imp 11082 11108
all 11109
all 11110
imp 2183 3003
all 11112
all 11113
imp 11114 2203
imp 11115 89
imp 11116 89
imp 386 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 10073 2230
imp 11126 89
imp 11127 89
imp 386 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11093 11136
imp 11125 11137
all 11138
all 11139
imp 11111 11140
imp 403 11141
all 11142
imp 2075 10144
all 11144
all 11145
imp 11146 2109
imp 11147 89
imp 11148 89
imp 386 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 2175
all 11158
all 11159
imp 2183 10144
all 11161
all 11162
imp 11163 2203
imp 11164 89
imp 11165 89
imp 386 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 2242
all 11175
all 11176
imp 11160 11177
imp 512 11178
all 11179
all 11180
spec 2250 127 3033
spec 11181 17 11182
spec 11143 9678 11183
spec 11068 6 11184
= 1559 10916
imp 11186 89
all 11187
imp 11188 89
+ 406 1
= 11190 183
imp 11191 89
all 11192
imp 11193 89
spec 196 6 3033
= 8731 183
imp 11196 89
all 11197
imp 11198 89
= 11190 255
imp 11200 89
all 11201
imp 11202 89
= 800 500
imp 11204 89
all 11205
imp 11206 89
= 8743 5
imp 11208 89
all 11209
imp 11210 89
= 800 5
imp 11212 89
all 11213
imp 11214 89
imp 11211 11215
imp 11207 11216
+ 523 1
= 11218 17
imp 11219 89
all 11220
imp 11221 89
= 11218 5
imp 11223 89
all 11224
imp 11225 89
imp 123 11226
imp 11222 11227
all 11228
spec 140 404 3033
spec 11229 142 11230
spec 11217 6 11231
mp 11203 11232 3033
= 6 0
imp 11234 89
= 1559 183
imp 11236 89
all 11237
imp 11238 89
= 3693 5
imp 11240 89
all 11241
imp 11242 89
imp 207 11211
imp 11243 11244
spec 720 142 3033
spec 11245 6 11246
= 1559 3174
imp 11248 89
all 11249
imp 11250 89
= 3693 3891
imp 11252 89
all 11253
imp 11254 89
+ 3891 5
= 3693 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 11243
imp 11255 11261
= 3895 18
imp 11263 89
all 11264
imp 11265 89
imp 11266 5356
imp 5771 11267
all 11268
spec 1538 142 3033
spec 11269 161 11270
spec 11262 6 11271
= 161 161
spec 11249 17 3033
refl 161
law 11275
mp 11273 11274 11276
intro 11277
mp 11251 11272 11278
mp 11189 11279 3033
mp 11239 11247 11280
nz 5
law 11282
mp 11235 11281 11283
mp 11199 11233 11284
mp 11194 11195 11285
intro 11286
mp 7167 3033 3033
intro 11288
intro 11289
mp 7169 3033 11290
intro 11291
dne 11292
spec 7166 1 11293
mp 602 11294 3033
mp 669 11295 3033
subst 10928 1 142 11296 3033
mp 11189 11287 11297
intro 11298
dne 11299
intro 11300
intro 11301
gen 11302
mp 10923 11185 11303
= 7 404
imp 11305 89
all 11306
imp 11307 89
= 184 406
imp 11309 89
all 11310
imp 11311 89
= 11190 5
imp 11313 89
all 11314
imp 11315 89
imp 11316 201
imp 11312 11317
spec 3472 10736 3473
spec 11318 127 11319
spec 190 1 3033
spec 189 208 11321
spec 117 1 3033
mp 117 11322 11323
mp 11308 11320 11324
mp 10246 11325 3033
mp 1654 3033 11326
mp 2345 11304 11327
subst 9677 10735 10737 10915 11328
intro 11329
intro 11330
gen 11331
mp 10317 10734 11332
intro 11333
intro 11334
intro 11335
gen 11336
gen 11337
gen 11338
mp 2353 10242 11339
intro 11340
imp 3066 2930
all 11342
all 11343
imp 11344 3162
imp 11345 89
imp 11346 89
imp 386 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 5350 89
all 11358
imp 11359 89
spec 1377 3661 3033
spec 11360 127 11361
+ 255 142
s 11363
+ 11364 1
= 11365 6621
imp 11366 89
all 11367
imp 11368 89
+ 6626 11363
= 17 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 11369 11375
imp 11376 89
imp 11377 89
imp 6618 11378
imp 11379 89
imp 11380 89
imp 386 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
= 7301 3071
imp 11390 89
all 11391
imp 11392 89
+ 3076 7299
= 17 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11393 11399
imp 11400 89
imp 11401 89
imp 6600 11402
imp 11403 89
imp 11404 89
imp 386 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
= 184 3329
imp 11414 89
all 11415
imp 11416 89
imp 11417 3223
all 11418
all 11419
s 2179
* 11421 5
s 11422
= 444 11423
imp 11424 89
all 11425
imp 11426 89
* 1 11423
+ 11428 127
= 17 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11427 11434
imp 11435 89
imp 11436 89
imp 11420 11437
imp 11438 89
imp 11439 89
imp 386 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
= 7367 42
imp 4739 89
= 17 208
imp 4739 11451
imp 11450 1702
imp 11453 89
imp 11452 11454
imp 6615 2930
all 11456
all 11457
= 2824 6621
imp 11459 89
all 11460
imp 11461 89
+ 6626 255
= 17 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
imp 11458 11471
imp 11472 89
imp 11473 89
imp 386 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 3106 3003
all 11483
all 11484
imp 11485 3549
imp 11486 89
imp 11487 89
imp 386 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11417 3003
all 11497
all 11498
imp 11499 11437
imp 11500 89
imp 11501 89
imp 386 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 2533 3204
all 11511
imp 11512 1415
imp 11512 89
imp 11514 670
imp 11515 89
imp 11513 11516
imp 11517 89
imp 11510 11518
imp 11496 11519
imp 3210 4146
all 11521
all 11522
imp 11523 3243
imp 11524 89
imp 11525 89
imp 386 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
= 184 4906
imp 11535 89
all 11536
imp 11537 89
imp 11538 4146
all 11539
all 11540
s 3227
* 11542 5
s 11543
= 444 11544
imp 11545 89
all 11546
imp 11547 89
* 1 11544
+ 11549 127
= 17 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11548 11555
imp 11556 89
imp 11557 89
imp 11541 11558
imp 11559 89
imp 11560 89
imp 386 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 1921 4829
all 11570
imp 11571 1415
imp 11571 89
imp 11573 670
imp 11574 89
imp 11572 11575
imp 11576 89
imp 11569 11577
imp 11534 11578
all 11579
imp 1383 4219
all 11581
all 11582
imp 11583 1403
imp 11584 89
imp 11585 89
imp 386 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 2081 607
all 11595
imp 11596 1415
imp 11596 89
imp 11598 670
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11594 11602
imp 4233 11603
all 11604
all 11605
spec 1425 2546 3033
spec 11606 142 11607
spec 11580 1 11608
spec 11520 17 11609
mp 11355 11610 3033
mp 11482 11611 3033
mp 11453 3033 3033
intro 11613
intro 11614
mp 11455 11612 11615
intro 11616
dne 11617
mp 3102 3033 5022
intro 11619
mp 11450 11618 11620
subst 1472 17 1 11621 5463
refl 13
law 11623
subst 11449 1 17 11622 11624
imp 3106 3223
all 11626
all 11627
imp 11628 3267
imp 11629 89
imp 11630 89
imp 386 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 3206 89
imp 11640 11448
imp 11639 11641
imp 1249 3325
all 11643
all 11644
imp 11645 1325
imp 11646 89
imp 11647 89
imp 386 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 505 3325
all 11657
all 11658
imp 11659 539
imp 11660 89
imp 11661 89
imp 386 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 563 11670
imp 11656 11671
all 11672
spec 1343 255 3033
spec 11673 142 11674
spec 11642 13 11675
mp 11413 11676 3033
mp 6648 11677 3033
subst 11448 13 18 11625 11678
mp 11389 3033 11679
intro 11680
s 13
s 7367
= 11683 42
mp 11452 3033 3033
intro 11685
intro 11686
mp 11455 11612 11687
intro 11688
dne 11689
imp 8626 6648
imp 11691 89
imp 4739 11692
imp 11692 4739
imp 11694 89
imp 11693 11695
imp 5002 89
imp 4751 11697
imp 11698 89
imp 4749 11699
imp 11699 4749
imp 11701 89
imp 11700 11702
imp 11703 89
* 1916 127
= 59 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 1427
all 11710
imp 4755 1889
imp 11712 89
imp 11711 11713
imp 11713 11711
imp 11715 89
imp 11714 11716
imp 11717 89
all 11718
spec 1898 500 3033
spec 11719 255 11720
spec 11704 142 11721
mp 11694 3033 3033
intro 11723
intro 11724
mp 11696 11722 11725
intro 11726
dne 11727
mp 8626 3033 3033
mp 3102 11729 3033
intro 11730
mp 11692 11728 11731
mp 4739 11690 11732
subst 1472 17 208 11733 5463
= 11683 1
+ 208 5
+ 6 17
= 1 11737
= 11737 1
+ 371 5
spec 9727 5 10799
= 11737 42
refl 11736
law 11743
subst 11742 208 371 7973 11744
subst 11739 11740 9815 11741 11745
subst 11738 11736 9815 11746 11744
+ 13 51
+ 7367 51
= 11749 1
+ 1 7075
spec 9061 5 9063
+ 1 7106
+ 5 7110
= 11754 8
refl 11753
law 11756
subst 11755 7106 7075 7109 11757
+ 7367 1
= 11759 31
spec 22 5 9074
spec 11760 51 11761
subst 11750 11753 11751 11758 11762
subst 11750 11751 9815 11752 11763
= 1 11749
+ 13 0
s 11766
+ 7367 0
s 11768
= 11769 208
add0 13
law 11771
refl 11767
law 11773
subst 11770 11766 13 11772 11774
addS 13 0
law 11776
subst 11750 11767 11682 11775 11777
refl 11748
law 11779
subst 11765 11748 11682 11778 11780
subst 11735 11748 9815 11764 11781
subst 11735 9815 11736 11747 11782
subst 11684 208 17 11734 11783
= 800 11423
imp 11785 89
all 11786
imp 11787 89
+ 11428 276
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 11420 11797
imp 11798 89
imp 11799 89
imp 386 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 3206 11808
imp 11639 11809
imp 11659 1357
imp 11811 89
imp 11812 89
imp 386 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 561 11821
imp 11656 11822
all 11823
spec 1372 255 3033
spec 11824 142 11825
spec 11810 13 11826
mp 11413 11827 3033
mp 3102 11828 3033
subst 11448 11682 18 11784 11829
mp 11389 3033 11830
intro 11831
mp 6648 11681 11832
intro 11833
dne 11834
intro 11835
imp 8600 3162
imp 11837 89
imp 11838 89
imp 386 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
= 1968 3124
imp 11848 89
all 11849
imp 11850 89
+ 3129 1966
= 17 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11851 11857
imp 11858 89
imp 11859 89
imp 11628 11860
imp 11861 89
imp 11862 89
imp 386 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11847 11871
imp 11496 11872
imp 3106 3325
all 11874
all 11875
imp 11876 3267
imp 11877 89
imp 11878 89
imp 386 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 3210 3325
all 11888
all 11889
= 1968 3229
imp 11891 89
all 11892
imp 11893 89
+ 3234 1966
= 17 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11894 11900
imp 11901 89
imp 11902 89
imp 11890 11903
imp 11904 89
imp 11905 89
imp 386 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11887 11914
imp 11534 11915
all 11916
spec 11917 1 3033
spec 11873 5 11918
mp 11355 11919 3033
mp 8573 11920 3033
mp 11413 11836 11921
mp 11389 3033 11922
intro 11923
gen 11924
mp 11357 11362 11925
intro 11926
dne 11927
intro 11928
intro 11929
gen 11930
gen 11931
intro 11932
intro 11933
gen 11934
gen 11935
gen 11936
gen 11937
mp 2251 11341 11938
intro 11939
= 444 9971
imp 11941 89
all 11942
imp 11943 89
+ 9976 127
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11944 11950
imp 11951 89
imp 11952 89
imp 9968 11953
imp 11954 89
imp 11955 89
imp 386 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 5578 89
all 11967
imp 11968 89
spec 1377 1686 3033
spec 11969 161 11970
s 2252
= 184 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 2133
all 11977
all 11978
s 9969
* 11980 5
s 11981
= 11365 11982
imp 11983 89
all 11984
imp 11985 89
* 1 11982
+ 11987 11363
= 17 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11986 11993
imp 11994 89
imp 11995 89
imp 11979 11996
imp 11997 89
imp 11998 89
imp 386 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 6600 3162
imp 12008 89
imp 12009 89
imp 386 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 5336 89
all 12021
imp 12022 89
spec 1377 142 3033
spec 12023 127 12024
s 9892
= 184 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 3119
all 12031
all 12032
+ 500 255
s 12034
+ 12035 1
s 1997
* 12037 5
s 12038
= 12036 12039
imp 12040 89
all 12041
imp 12042 89
* 1 12039
+ 12044 12034
= 17 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 12043 12050
imp 12051 89
imp 12052 89
imp 12033 12053
imp 12054 89
imp 12055 89
imp 386 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
= 184 9892
imp 12065 89
all 12066
imp 12067 89
imp 12068 3119
all 12069
all 12070
* 1997 5
s 12072
= 1968 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 1966
= 17 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
imp 12086 89
imp 12071 12087
imp 12088 89
imp 12089 89
imp 386 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
* 2916 1916
s 12099
= 184 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 3223
all 12105
all 12106
s 11972
* 12108 5
s 12109
= 444 12110
imp 12111 89
all 12112
imp 12113 89
* 1 12110
+ 12115 127
= 17 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12114 12121
imp 12122 89
imp 12123 89
imp 12107 12124
imp 12125 89
imp 12126 89
imp 386 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
= 18 7081
= 59 2261
imp 12137 89
all 12138
imp 12139 89
imp 12140 400
imp 4737 12141
all 12142
imp 12143 89
= 127 6
imp 12143 12145
imp 12144 1701
imp 12147 89
imp 12146 12148
imp 12030 2930
all 12150
all 12151
= 2856 12039
imp 12153 89
all 12154
imp 12155 89
+ 12044 500
= 17 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12156 12162
imp 12163 89
imp 12164 89
imp 12152 12165
imp 12166 89
imp 12167 89
imp 386 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12068 2930
all 12177
all 12178
= 254 12073
imp 12180 89
all 12181
imp 12182 89
+ 12078 142
= 17 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 12183 12189
imp 12190 89
imp 12191 89
imp 12179 12192
imp 12193 89
imp 12194 89
imp 386 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
= 184 12099
imp 12204 89
all 12205
imp 12206 89
imp 12207 3003
all 12208
all 12209
* 11972 5
s 12211
= 2824 12212
imp 12213 89
all 12214
imp 12215 89
* 1 12212
+ 12217 255
= 17 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
imp 12225 89
imp 12210 12226
imp 12227 89
imp 12228 89
imp 386 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12104 3003
all 12238
all 12239
imp 12240 12124
imp 12241 89
imp 12242 89
imp 386 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
= 59 1911
imp 12252 89
all 12253
imp 12254 89
imp 12255 400
imp 2533 12256
all 12257
imp 12258 7067
imp 12258 89
imp 12260 908
imp 12261 89
imp 12259 12262
imp 12263 89
imp 12251 12264
imp 12237 12265
* 2989 2076
= 184 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 4146
all 12272
all 12273
* 12026 5
s 12275
= 254 12276
imp 12277 89
all 12278
imp 12279 89
* 1 12276
+ 12281 142
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
imp 12289 89
imp 12274 12290
imp 12291 89
imp 12292 89
imp 386 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
s 12267
= 184 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 4146
all 12307
all 12308
s 12026
* 12310 5
s 12311
= 444 12312
imp 12313 89
all 12314
imp 12315 89
* 1 12312
+ 12317 127
= 17 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12316 12323
imp 12324 89
imp 12325 89
imp 12309 12326
imp 12327 89
imp 12328 89
imp 386 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 3492 400
imp 1921 12338
all 12339
imp 12340 1415
imp 12340 89
imp 12342 670
imp 12343 89
imp 12341 12344
imp 12345 89
imp 12337 12346
imp 12301 12347
all 12348
spec 11606 3891 11607
spec 12349 5 12350
spec 12266 127 12351
mp 12203 12352 3033
mp 12176 12353 3033
mp 12147 3033 3033
intro 12355
intro 12356
mp 12149 12354 12357
intro 12358
dne 12359
= 3895 1934
imp 12361 89
all 12362
imp 12363 89
imp 510 12141
spec 4753 3891 4760
mp 4743 12366 4767
mp 12143 12367 3033
spec 12365 500 12368
mp 4732 12369 4771
mp 12364 12370 3033
mp 4712 4728 12371
intro 12372
= 3891 3891
spec 12362 142 3033
refl 3891
law 12376
mp 12374 12375 12377
intro 12378
mp 12364 12373 12379
intro 12380
mp 12144 12360 12381
subst 2502 127 5 12382 4477
= 18 25
imp 3102 11451
imp 6648 1702
imp 12386 89
imp 12385 12387
imp 6618 11471
imp 12389 89
imp 12390 89
imp 386 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 11628 3549
imp 12400 89
imp 12401 89
imp 386 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 3206 1415
imp 11640 670
imp 12412 89
imp 12411 12413
imp 12414 89
imp 11448 12415
imp 12410 12416
imp 11890 3243
imp 12418 89
imp 12419 89
imp 386 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 11538 3325
all 12429
all 12430
imp 12431 11558
imp 12432 89
imp 12433 89
imp 386 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 4831 1415
imp 4831 89
imp 12444 670
imp 12445 89
imp 12443 12446
imp 12447 89
imp 12442 12448
imp 12428 12449
all 12450
imp 554 4902
all 12452
all 12453
imp 12454 638
imp 12455 89
imp 12456 89
imp 386 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 1383 4902
all 12466
all 12467
imp 12468 1403
imp 12469 89
imp 12470 89
imp 386 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 4885 1415
imp 4885 89
imp 12481 670
imp 12482 89
imp 12480 12483
imp 12484 89
imp 12479 12485
imp 12465 12486
all 12487
all 12488
spec 1425 255 3033
spec 12489 142 12490
spec 12451 1 12491
spec 12417 17 12492
mp 12018 12493 3033
mp 12399 12494 3033
mp 12386 3033 3033
intro 12496
intro 12497
mp 12388 12495 12498
intro 12499
dne 12500
mp 6648 12501 3033
subst 1472 17 1 12502 5463
subst 12384 1 17 12503 9552
subst 12136 5 127 12383 12504
imp 395 12141
all 12506
imp 12507 89
imp 12207 3223
all 12509
all 12510
= 444 12212
imp 12512 89
all 12513
imp 12514 89
+ 12217 127
= 17 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 89
imp 12511 12524
imp 12525 89
imp 12526 89
imp 386 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 510 12256
all 12536
imp 12537 89
imp 12538 12135
imp 12535 12539
spec 11673 3891 11674
spec 12540 8 12541
mp 12098 12542 3033
imp 953 3204
all 12544
imp 668 3204
all 12546
imp 5765 12547
spec 1440 142 3033
spec 12548 255 12549
imp 12140 3204
all 12551
= 1559 1934
imp 12553 89
all 12554
imp 12555 89
= 3693 2261
imp 12557 89
all 12558
imp 12559 89
imp 12255 1427
all 12561
imp 12562 5765
imp 12560 12563
spec 5774 3891 5775
spec 12564 255 12565
= 3848 3891
spec 12554 500 3033
= 1 1934
subst 12569 3891 3848 3898 12377
mp 12567 12568 12570
intro 12571
mp 12556 12566 12572
imp 668 4829
all 12574
imp 5002 12575
spec 1440 255 3033
spec 12576 3891 12577
mp 12507 12578 3033
mp 12552 12573 12579
mp 12545 12550 12580
mp 3102 3033 12581
intro 12582
mp 12508 12543 12583
subst 12135 8 2365 12505 12584
mp 12064 3033 12585
intro 12586
s 18
= 12588 7081
= 12588 25
mp 12385 3033 3033
intro 12591
intro 12592
mp 12388 12495 12593
intro 12594
dne 12595
mp 3102 12596 3033
subst 1472 17 208 12597 5463
= 12588 1
+ 5 208
+ 17 6
= 1 12601
= 12601 1
= 12601 25
refl 12600
law 12605
subst 12604 208 371 7973 12606
subst 12603 9059 9815 9860 12607
subst 12602 12600 9815 12608 12606
= 12588 208
refl 9
law 12611
subst 12610 8 13 9852 12612
subst 12599 11682 11748 11781 12613
subst 12599 11748 9815 11764 12614
subst 12599 9815 12600 12609 12615
subst 12590 208 17 12598 12616
subst 12589 5 127 12383 12617
= 800 12110
imp 12619 89
all 12620
imp 12621 89
+ 12115 276
= 17 12623
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 12622 12628
imp 12629 89
imp 12630 89
imp 12107 12631
imp 12632 89
imp 12633 89
imp 386 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12537 12642
imp 12535 12643
spec 11824 3891 11825
spec 12644 8 12645
mp 12098 12646 3033
imp 668 12256
all 12648
imp 12562 12649
spec 1440 3891 3033
spec 12650 255 12651
imp 12545 89
imp 3206 12653
imp 12654 89
imp 12552 12655
imp 12655 12552
imp 12657 89
imp 12656 12658
imp 5765 89
imp 4751 12660
imp 12661 89
imp 12562 12662
imp 12662 12562
imp 12664 89
imp 12663 12665
imp 12666 89
spec 11719 142 11720
spec 12667 255 12668
mp 12657 3033 3033
intro 12670
intro 12671
mp 12659 12669 12672
intro 12673
dne 12674
mp 4278 3033 3033
intro 12676
intro 12677
mp 4280 3033 12678
intro 12679
dne 12680
spec 4277 1 12681
mp 510 12682 3033
mp 669 12683 3033
subst 510 1 391 12684 3033
mp 4286 3033 12685
intro 12686
dne 12687
intro 12688
intro 12689
gen 12690
mp 3206 3033 12691
spec 12576 142 12577
mp 3102 12693 3033
mp 12545 12692 12694
intro 12695
mp 12655 12675 12696
mp 12552 12652 12697
mp 12507 12647 12698
subst 12135 9 2365 12618 12699
mp 12064 3033 12700
intro 12701
mp 6648 12587 12702
intro 12703
dne 12704
intro 12705
= 2418 12212
imp 12707 89
all 12708
imp 12709 89
+ 12217 2416
= 17 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 12710 12716
imp 12717 89
imp 12718 89
imp 12511 12719
imp 12720 89
imp 12721 89
imp 386 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 11639 12730
imp 12237 12731
imp 11890 4844
imp 12733 89
imp 12734 89
imp 386 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12271 3325
all 12744
all 12745
= 1968 12276
imp 12747 89
all 12748
imp 12749 89
+ 12281 1966
= 17 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12750 12756
imp 12757 89
imp 12758 89
imp 12746 12759
imp 12760 89
imp 12761 89
imp 386 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12743 12770
imp 12301 12771
all 12772
spec 12773 5 3033
spec 12732 1 12774
mp 12203 12775 3033
mp 12018 12776 3033
mp 12098 12706 12777
mp 12064 3033 12778
intro 12779
gen 12780
mp 12020 12025 12781
intro 12782
dne 12783
mp 12007 3033 12784
intro 12785
gen 12786
mp 11966 11971 12787
intro 12788
dne 12789
intro 12790
intro 12791
gen 12792
gen 12793
intro 12794
intro 12795
intro 12796
gen 12797
gen 12798
gen 12799
mp 2069 11940 12800
intro 12801
= 734 1023
imp 12803 89
all 12804
imp 12805 89
= 1592 1686
imp 12807 89
all 12808
imp 12809 89
= 59 3661
imp 12811 89
all 12812
imp 12813 89
imp 12814 1427
all 12815
imp 602 1427
all 12817
imp 12816 12818
imp 12810 12819
imp 1429 6759
imp 10607 12821
all 12822
spec 1435 17 3033
spec 12823 69 12824
spec 12820 1 12825
= 69 69
spec 12804 5 3033
mp 12827 12828 5509
intro 12829
mp 12806 12826 12830
mp 1888 12831 3033
mp 1431 3033 12832
= 70 1023
imp 12834 89
all 12835
imp 12836 89
= 734 1686
imp 12838 89
all 12839
imp 12840 89
imp 12816 1431
imp 12841 12842
imp 9275 89
imp 1429 12818
imp 12844 12845
all 12846
spec 1435 5 3033
spec 12847 69 12848
spec 12843 1 12849
= 4011 69
spec 12835 17 3033
spec 10430 5 10431
subst 5200 69 4011 12853 5509
mp 12851 12852 12854
intro 12855
mp 12837 12850 12856
mp 1888 12857 3033
mp 1429 12833 12858
intro 12859
intro 12860
mp 1892 3033 12861
imp 1886 399
imp 399 1886
imp 12864 89
imp 12863 12865
imp 668 3100
all 12867
imp 12814 606
imp 606 12814
imp 12870 89
imp 12869 12871
imp 12872 89
imp 12868 12873
= 59 5472
imp 12875 89
all 12876
imp 12877 89
imp 12878 668
imp 668 12878
imp 12880 89
imp 12879 12881
imp 12882 89
imp 12547 12883
all 12884
spec 1881 127 3033
spec 12885 17 12886
spec 12874 1 12887
imp 399 3097
all 12889
= 70 127
imp 12891 89
all 12892
imp 12893 89
imp 1431 1429
imp 12894 12895
spec 1435 1 3033
spec 1434 5 12897
spec 12896 127 12898
mp 668 12899 3033
imp 6759 12868
spec 1440 127 3033
spec 12901 5 12902
mp 2071 12903 3033
mp 12890 12900 12904
mp 6935 12888 12905
mp 12863 3033 3033
intro 12907
intro 12908
mp 12866 12906 12909
intro 12910
dne 12911
mp 1886 12912 3033
mp 399 9249 12913
mp 668 12914 3033
intro 12915
intro 12916
gen 12917
intro 12918
mp 1429 3033 3033
intro 12920
intro 12921
mp 1890 3033 12922
intro 12923
dne 12924
mp 1429 12919 12925
intro 12926
mp 1431 3033 3033
intro 12928
intro 12929
mp 1890 3033 12930
intro 12931
dne 12932
mp 1431 12927 12933
intro 12934
mp 1891 12935 3033
intro 12936
mp 1893 12862 12937
intro 12938
gen 12939
gen 12940
gen 12941
mp 1899 12802 12942
intro 12943
imp 1827 668
imp 668 1827
imp 12946 89
imp 12945 12947
= 59 2462
imp 12949 89
all 12950
imp 12951 89
imp 12952 399
imp 399 12952
imp 12954 89
imp 12953 12955
imp 12956 89
imp 6935 12957
imp 6939 606
imp 606 6939
imp 12960 89
imp 12959 12961
imp 12962 89
imp 1438 12963
all 12964
spec 1870 5 3033
spec 12965 17 12966
spec 12958 1 12967
mp 1873 12968 3033
mp 12945 3033 3033
intro 12970
intro 12971
mp 12948 12969 12972
intro 12973
dne 12974
subst 700 69 4011 12853 3033
mp 1827 12975 12976
intro 12977
mp 1874 3033 12978
= 70 163
imp 12980 89
all 12981
imp 12982 89
imp 12894 12983
spec 993 1 3033
spec 992 5 12985
spec 12984 17 12986
mp 668 12987 3033
subst 700 4011 69 12854 12988
intro 12989
mp 1875 12979 12990
intro 12991
intro 12992
gen 12993
gen 12994
gen 12995
mp 1882 12944 12996
intro 12997
* 17 51
spec 53 17 3033
= 59 163
imp 13001 89
all 13002
imp 13003 89
imp 399 1846
imp 668 13005
all 13006
imp 13007 89
imp 1842 13008
imp 13009 89
imp 13010 89
imp 97 13011
imp 13012 89
= 55 127
imp 13014 89
all 13015
imp 13016 89
imp 606 1846
imp 399 13018
all 13019
imp 13020 89
imp 13017 13021
imp 13022 89
imp 13023 89
imp 1842 13024
imp 13025 89
* 142 51
= 59 13027
imp 13028 89
all 13029
imp 13030 89
imp 1886 13031
imp 6939 13032
imp 13026 13033
= 55 142
imp 13035 89
all 13036
imp 13037 89
imp 602 1846
imp 606 13039
all 13040
imp 13041 89
imp 13038 13042
imp 13043 89
imp 13044 89
imp 13017 13045
imp 13046 89
= 59 12999
imp 13048 89
all 13049
imp 13050 89
imp 1822 13051
imp 1827 13052
imp 13047 13053
all 13054
imp 953 606
imp 602 13056
all 13057
imp 13058 89
imp 1799 13059
imp 13060 89
imp 13061 89
imp 1803 13062
imp 13063 89
imp 1817 1827
imp 1822 13065
imp 13064 13066
all 13067
all 13068
spec 1834 1 3033
spec 1833 5 13070
spec 13069 51 13071
spec 13055 17 13072
spec 13034 1 13073
spec 1857 1 3033
spec 1856 5 13075
mp 1438 13076 3033
mp 13013 13074 13077
= 5201 70
spec 13002 17 3033
= 1 163
refl 70
law 13082
subst 13081 70 5201 10432 13083
mp 13079 13080 13084
intro 13085
mp 13004 13078 13086
mp 1862 13087 3033
subst 700 12999 17 13000 13088
intro 13089
mp 1863 3033 13090
= 70 1590
imp 13092 89
all 13093
imp 13094 89
imp 9231 13095
spec 992 17 12985
spec 13096 5 13097
mp 399 13098 3033
intro 13099
mp 1864 13091 13100
intro 13101
intro 13102
gen 13103
gen 13104
gen 13105
mp 1871 12998 13106
intro 13107
spec 97 5 3033
mp 1842 3033 13109
mp 97 3033 6284
spec 1837 1 3033
spec 1836 51 13112
mp 668 9250 3033
mp 400 13113 13114
intro 13115
intro 13116
gen 13117
mp 1849 13111 13118
intro 13119
mp 1852 13110 13120
intro 13121
intro 13122
gen 13123
gen 13124
mp 1858 13108 13125
intro 13126
spec 92 5 3033
subst 742 5 1 3033 13128
intro 13129
gen 13130
gen 13131
mp 1838 13127 13132
intro 13133
= 59 7696
imp 13135 89
all 13136
imp 13137 89
= 59 2465
imp 13139 89
all 13140
imp 13141 89
* 142 391
= 59 13143
imp 13144 89
all 13145
imp 13146 89
= 59 3848
imp 13148 89
all 13149
imp 13150 89
imp 13151 668
imp 13147 13152
all 13153
imp 13154 89
imp 13142 13155
imp 13156 89
imp 13157 89
imp 13138 13158
imp 13159 89
imp 13160 89
all 13161
= 59 7688
imp 13163 89
all 13164
imp 13165 89
imp 13166 1509
all 13167
imp 13168 89
imp 668 13169
imp 13170 89
imp 13171 89
imp 13147 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
* 5 142
spec 1779 13178 3033
spec 13177 7930 13179
= 70 2462
imp 13181 89
all 13182
imp 13183 89
= 734 2465
imp 13185 89
all 13186
imp 13187 89
= 734 7696
imp 13189 89
all 13190
imp 13191 89
mp 13157 3033 3033
intro 13193
intro 13194
mp 13159 3033 13195
intro 13196
dne 13197
mp 13154 3033 3033
intro 13199
intro 13200
mp 13156 13198 13201
intro 13202
dne 13203
spec 13153 17 13204
= 1813 1813
spec 13190 255 3033
refl 1813
law 13208
mp 13206 13207 13209
intro 13210
mp 13192 13205 13211
= 1818 1818
spec 13186 142 3033
refl 1818
law 13215
mp 13213 13214 13216
intro 13217
mp 13188 13212 13218
= 734 3852
imp 13220 89
all 13221
imp 13222 89
= 70 3852
imp 13224 89
all 13225
imp 13226 89
= 1592 5
imp 13228 89
all 13229
imp 13230 89
imp 742 13231
imp 1617 13232
imp 700 7601
imp 10607 13234
all 13235
spec 746 17 3033
spec 13236 5 13237
spec 13233 2462 13238
= 734 3848
imp 13240 89
all 13241
imp 13242 89
= 734 13143
imp 13244 89
all 13245
imp 13246 89
= 59 2454
imp 13248 89
all 13249
imp 13250 89
imp 13251 399
imp 13166 13252
= 70 3848
imp 13254 89
all 13255
imp 13256 89
all 13253
imp 13258 89
imp 13257 13259
= 70 13143
imp 13261 89
all 13262
imp 13263 89
imp 13260 89
imp 13265 89
imp 13264 13266
mp 13265 3033 3033
intro 13268
intro 13269
mp 13267 3033 13270
intro 13271
dne 13272
mp 13258 3033 3033
intro 13274
intro 13275
mp 13260 13273 13276
intro 13277
dne 13278
spec 13253 17 13279
mp 13247 13280 3033
mp 13243 13281 3033
mp 738 13239 13282
= 59 3839
imp 13284 89
all 13285
imp 13286 89
* 9286 1
= 13288 1557
imp 13289 89
all 13290
imp 13291 89
imp 700 13292
* 5472 1
= 13294 3857
imp 13295 89
all 13296
imp 13297 89
imp 700 13298
all 13299
spec 1788 127 3033
spec 13300 1 13301
spec 13293 142 13302
imp 395 953
imp 510 13304
= 1559 500
imp 13306 89
all 13307
imp 13308 89
all 13305
imp 13310 89
imp 13309 13311
= 1559 391
imp 13313 89
all 13314
imp 13315 89
imp 13312 89
imp 13317 89
imp 13316 13318
mp 13317 3033 3033
intro 13320
intro 13321
mp 13319 3033 13322
intro 13323
dne 13324
mp 13310 3033 3033
intro 13326
intro 13327
mp 13312 13325 13328
intro 13329
dne 13330
spec 13305 1 13331
* 1590 1
= 13333 13143
imp 13334 89
all 13335
imp 13336 89
imp 1739 89
= 142 0
imp 13339 89
imp 13292 700
imp 13340 13341
imp 13298 700
imp 3703 13343
all 13344
spec 1794 127 3033
spec 13345 1 13346
spec 13342 500 13347
mp 13338 13348 3033
= 1 1590
refl 734
law 13351
subst 13350 734 5 3033 13352
mp 13264 3033 3033
intro 13354
intro 13355
mp 13267 3033 13356
intro 13357
dne 13358
subst 13166 5 734 13353 13359
mp 13337 13349 13360
mp 395 13332 13361
= 13333 3848
imp 13363 89
all 13364
imp 13365 89
spec 13342 255 13347
mp 13338 13367 3033
mp 13257 3033 3033
intro 13369
intro 13370
mp 13260 13273 13371
intro 13372
dne 13373
subst 13251 5 734 13353 13374
mp 13366 13368 13375
mp 953 13362 13376
mp 602 13303 13377
subst 13287 734 5 3033 13378
mp 13227 13283 13379
mp 13223 3033 13380
intro 13381
gen 13382
mp 741 13219 13383
intro 13384
dne 13385
mp 13184 3033 13386
intro 13387
gen 13388
mp 13162 13180 13389
intro 13390
dne 13391
mp 1827 3033 13392
intro 13393
= 1 1823
= 4014 0
subst 13396 0 5 6308 5968
refl 4011
law 13398
subst 13395 4011 0 13397 13399
spec 102 1 3033
subst 700 0 4011 13400 13401
mp 1827 3033 13402
intro 13403
mp 702 13394 13404
intro 13405
dne 13406
intro 13407
intro 13408
intro 13409
gen 13410
gen 13411
gen 13412
gen 13413
gen 13414
mp 1835 13134 13415
intro 13416
spec 736 1 3033
= 142 208
imp 13419 89
all 13420
spec 213 127 3033
mp 13338 13422 3033
= 163 17
* 163 208
= 13425 235
* 161 208
* 127 208
= 13427 13428
= 161 127
imp 13429 13430
* 3174 208
= 13432 236
= 3174 5
imp 13433 13434
all 13435
spec 244 163 3033
spec 13436 17 13437
spec 13431 1 13438
* 161 1
= 13440 734
* 161 255
= 13442 1
* 1686 5
* 3661 17
= 13445 1
spec 5085 17 5086
subst 13446 161 1818 13447 3033
* 5 2462
= 1 13445
* 2462 5
* 3852 17
= 13452 1
* 127 13178
* 142 1813
= 13455 1
* 7930 142
* 1818 1
* 17 1592
= 13458 13459
* 163 1
* 127 59
= 13461 13462
all 13463
spec 86 5 3033
spec 13464 127 13465
spec 13460 142 13466
* 163 142
= 13442 3909
refl 13468
law 13470
subst 13469 163 7930 10833 13471
= 1 13442
* 142 70
= 13440 13474
spec 5079 5 5080
spec 13475 142 13476
subst 13473 13468 13454 13477 13471
subst 13456 13468 13457 13472 13478
subst 13456 13457 13449 13467 13479
* 127 1590
* 142 9286
= 13482 1592
spec 5085 5 5086
refl 13481
law 13485
subst 13483 1590 13178 13484 13486
spec 5075 5 5081
subst 13453 13481 13454 13487 13488
subst 13453 13454 13449 13480 13489
= 13445 5201
refl 13444
law 13492
subst 13491 1686 2462 5087 13493
subst 13446 13451 13449 13490 13494
subst 13450 13444 13449 13495 13493
subst 13443 13457 13449 13467 13472
subst 13443 13449 13444 13496 13497
subst 13443 13444 1818 13448 13498
subst 13441 142 208 3033 13499
mp 13426 13439 13500
mp 13424 3033 13501
intro 13502
gen 13503
mp 13421 13423 13504
intro 13505
dne 13506
mp 697 13418 13507
intro 13508
mp 738 3033 13509
intro 13510
gen 13511
mp 1784 3033 13512
intro 13513
dne 13514
intro 13515
intro 13516
gen 13517
gen 13518
gen 13519
mp 1795 13417 13520
intro 13521
* 1686 1
= 13523 161
imp 13524 89
all 13525
imp 13526 89
spec 13525 1 3033
= 13444 1
* 127 70
* 142 163
= 13531 1592
refl 13530
law 13533
subst 13532 70 5 3033 13534
* 1 1823
= 1 13531
= 13531 1
* 127 5201
* 142 7930
= 13540 1
* 1 1023
* 5 1686
= 13543 59
spec 10831 17 10832
refl 13542
law 13546
subst 13544 1023 1823 13545 13547
* 4014 17
* 13178 1
* 5 1592
= 13550 13551
spec 85 127 4482
spec 13552 17 13553
* 734 17
* 1590 127
= 13556 4014
spec 10831 1 10832
refl 13555
law 13559
subst 13557 734 4014 13558 13560
= 1 13556
* 142 59
= 13333 13563
spec 5079 1 5080
spec 13564 17 13565
subst 13562 13555 13539 13566 13560
subst 13541 13555 13549 13561 13567
subst 13541 13549 13542 13554 13568
subst 13541 13542 13536 13548 13569
subst 13532 70 5201 10432 13534
subst 13538 13539 13536 13570 13571
subst 13537 13530 13536 13572 13534
* 1823 1
= 13451 1
* 17 4014
= 13454 1
* 5201 127
* 7930 1
* 5 734
= 13579 13580
spec 85 17 4482
spec 13581 127 13582
* 70 127
= 13468 5109
refl 13584
law 13586
subst 13585 70 5201 10432 13587
= 1 13468
all 13564
spec 86 17 3033
spec 13590 1 13591
spec 13463 127 13592
subst 13589 13584 13576 13593 13587
subst 13577 13584 13578 13588 13594
subst 13577 13578 13536 13583 13595
* 17 734
= 13481 734
refl 13597
law 13599
subst 13598 734 4014 13558 13600
* 2462 1
* 127 1592
= 13602 13603
spec 13590 127 13591
spec 13604 1 13605
subst 13575 13597 13576 13601 13606
subst 13575 13576 13536 13596 13607
= 13444 64
refl 1781
law 13610
subst 13609 1023 1823 13545 13611
subst 13529 13574 13536 13608 13612
subst 13529 13536 13530 13573 13613
subst 13529 13530 163 13535 13614
mp 1782 13528 13615
intro 13616
mp 13527 3033 13617
intro 13618
gen 13619
mp 699 3033 13620
intro 13621
dne 13622
intro 13623
gen 13624
gen 13625
gen 13626
mp 1789 13522 13627
intro 13628
= 25 17
imp 13630 89
all 13631
imp 13632 89
= 128 127
imp 13634 89
all 13635
imp 13636 89
imp 602 1509
all 13638
imp 13639 89
imp 668 13640
imp 13641 89
imp 13642 89
imp 606 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13637 13648
= 25 142
imp 13650 89
all 13651
imp 13652 89
imp 13653 1774
all 13654
spec 1777 5 3033
spec 13655 5 13656
spec 13649 1 13657
spec 107 5 3033
mp 13633 13658 13659
gen 13660
gen 13661
mp 1780 13629 13662
intro 13663
= 25 276
imp 13665 89
all 13666
imp 13667 89
imp 13668 1774
all 13669
all 13670
imp 1777 13671
all 13672
= 25 0
imp 13674 89
all 13675
imp 13676 89
imp 13677 1774
all 13678
all 13679
ind 1777
imp 399 1447
all 13682
imp 13683 89
imp 92 13684
imp 13685 89
imp 13686 89
imp 668 13687
imp 13688 89
spec 1772 1 3033
= 70 17
imp 13691 89
all 13692
imp 13693 89
imp 399 399
imp 668 13695
all 13696
imp 13697 89
imp 13694 13698
imp 13699 89
imp 13700 89
imp 700 13701
imp 13702 89
spec 1445 5 3033
mp 13677 13704 3033
subst 908 5 0 13705 5943
spec 1455 1 3033
subst 13703 0 5 13706 13707
mp 13689 13690 13708
intro 13709
intro 13710
gen 13711
gen 13712
mp 13680 13681 13713
imp 1471 670
= 1474 17
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 1085 13720
imp 13721 89
imp 1140 13722
imp 13723 89
imp 13715 13724
imp 13725 89
imp 13726 89
all 13727
spec 1507 1 3033
spec 1506 5 13729
imp 1765 89
all 13731
imp 13732 89
imp 1643 89
all 13734
= 25 255
imp 13736 89
all 13737
imp 13738 89
imp 13739 1774
= 25 500
imp 13741 89
all 13742
imp 13743 89
imp 13744 1774
all 13745
spec 13746 1 3033
spec 13740 17 13747
= 7 253
imp 13749 89
all 13750
imp 13751 89
spec 657 1 3033
spec 656 127 13753
= 128 253
imp 13755 89
all 13756
imp 13757 89
imp 1202 201
imp 1745 13759
spec 3472 17 3473
spec 13760 276 13761
mp 13723 3033 3033
intro 13763
intro 13764
mp 13725 3033 13765
intro 13766
dne 13767
imp 9565 89
= 2 127
imp 13770 89
all 13771
imp 13772 89
imp 3711 710
imp 112 13774
spec 225 0 3033
spec 13775 17 13776
spec 112 17 3033
mp 13773 13777 13778
refl 0
law 13780
subst 206 0 17 3033 13781
mp 1471 3033 13782
intro 13783
mp 13769 13779 13784
mp 1140 13768 13785
mp 1085 3033 3033
intro 13787
intro 13788
mp 13721 13786 13789
intro 13790
dne 13791
mp 1085 13762 13792
mp 13758 13793 3033
mp 13752 13754 13794
mp 1038 13748 13795
imp 953 1627
all 13797
imp 13798 89
imp 606 13799
imp 13800 89
imp 13801 89
imp 602 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
spec 13805 1 3033
= 17 127
imp 13339 13809
= 371 255
imp 13811 89
all 13812
imp 13813 89
+ 1559 127
= 13815 142
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 1685 13820
imp 13821 89
imp 13814 13822
imp 13823 89
imp 13810 13824
imp 13825 89
imp 953 668
imp 606 13827
all 13828
imp 13829 89
imp 602 13830
imp 13831 89
imp 13832 89
imp 399 13833
imp 13834 89
imp 13835 13804
imp 13826 13836
= 5 142
imp 3702 13838
+ 3693 17
= 13840 255
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 1249 13845
imp 13846 89
imp 3709 13847
imp 13848 89
imp 13839 13849
imp 13850 89
imp 395 668
imp 399 13852
all 13853
imp 13854 89
imp 953 13855
imp 13856 89
imp 13857 89
imp 668 13858
imp 13859 89
imp 395 13827
all 13861
imp 13862 89
imp 602 13863
imp 13864 89
imp 13865 89
imp 953 13866
imp 13867 89
imp 13860 13868
imp 13851 13869
all 13870
= 500 0
imp 13872 1740
= 371 391
imp 13874 89
all 13875
imp 13876 89
+ 3895 17
= 13878 127
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 554 13883
imp 13884 89
imp 13877 13885
imp 13886 89
imp 13873 13887
imp 13888 89
imp 510 668
imp 399 13890
all 13891
imp 13892 89
imp 395 13893
imp 13894 89
imp 13895 89
imp 668 13896
imp 13897 89
imp 510 1518
all 13899
imp 13900 89
imp 399 13901
imp 13902 89
imp 13903 89
imp 395 13904
imp 13905 89
imp 13898 13906
imp 13889 13907
all 13908
all 13909
spec 1770 127 3033
spec 13910 17 13911
spec 13871 5 13912
spec 13837 1 13913
mp 1757 13914 3033
mp 1643 13915 3033
mp 1765 13808 13916
intro 13917
mp 13807 3033 13918
intro 13919
gen 13920
mp 13735 13796 13921
intro 13922
dne 13923
mp 13733 3033 13924
intro 13925
gen 13926
mp 13728 13730 13927
intro 13928
dne 13929
mp 1774 3033 13930
intro 13931
subst 13703 0 5 6308 13707
mp 13689 13690 13933
intro 13934
mp 1774 3033 13935
intro 13936
mp 702 13932 13937
intro 13938
dne 13939
intro 13940
gen 13941
gen 13942
intro 13943
gen 13944
mp 13673 13714 13945
mp 1778 13664 13946
intro 13947
imp 602 13827
all 13949
imp 13950 89
imp 602 13951
imp 13952 89
imp 13953 89
imp 606 13954
imp 13955 89
imp 13956 13804
imp 953 1509
all 13958
imp 13959 89
imp 668 13960
imp 13961 89
imp 13962 89
imp 602 13963
imp 13964 89
imp 399 13827
all 13966
imp 13967 89
imp 602 13968
imp 13969 89
imp 13970 89
imp 668 13971
imp 13972 89
imp 13965 13973
all 13974
spec 1529 17 3033
spec 13975 127 13976
spec 13957 1 13977
+ 142 1559
= 1568 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
+ 142 3857
+ 255 3693
= 13987 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13835 13956
imp 13995 13996
+ 255 3880
+ 127 3895
= 13998 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 602 13852
all 14007
imp 14008 89
imp 953 14009
imp 14010 89
imp 14011 89
imp 606 14012
imp 14013 89
imp 14014 13860
imp 14006 14015
all 14016
+ 142 3942
+ 127 4282
= 14018 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 606 13890
all 14027
imp 14028 89
imp 395 14029
imp 14030 89
imp 14031 89
imp 399 14032
imp 14033 89
imp 14034 13898
imp 14026 14035
all 14036
all 14037
spec 1648 127 3033
spec 14038 5 14039
spec 14017 17 14040
spec 13997 1 14041
imp 13339 1472
+ 1559 5
= 14044 142
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 1695 14049
imp 14050 89
imp 13814 14051
imp 14052 89
imp 14043 14053
imp 14054 89
+ 17 3857
= 14056 13988
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14055 14063
imp 701 2502
= 1492 255
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 249 14070
imp 14071 89
imp 841 14072
imp 14073 89
imp 14065 14074
imp 14075 89
+ 500 734
= 1545 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14076 14084
all 14085
spec 1737 17 3033
spec 14086 127 14087
spec 14064 5 14088
mp 1757 14089 3033
mp 13986 14042 14090
mp 1643 14091 3033
mp 1635 13978 14092
intro 14093
intro 14094
gen 14095
gen 14096
gen 14097
gen 14098
mp 1771 13948 14099
intro 14100
imp 1471 206
+ 163 1
= 14103 142
imp 14104 89
imp 1654 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 1140 14110
imp 14111 89
imp 14102 14112
imp 14113 89
imp 14114 89
all 14115
= 1457 255
imp 14117 89
imp 1085 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 841 14123
imp 14124 89
imp 1672 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
spec 1680 17 3033
spec 14130 5 14131
+ 255 1592
= 1591 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
spec 14138 1 3033
+ 5 70
+ 127 9510
= 14142 14143
spec 1729 0 3033
= 1545 1
+ 163 17
= 14147 1
* 127 0
+ 142 14149
= 1 14150
= 14150 1
add0 127
law 14153
= 14150 143
mul0 17
law 14156
refl 14143
law 14158
subst 14155 9510 0 14157 14159
subst 14152 8407 127 14154 14160
subst 14151 14143 127 14161 14159
= 5 127
imp 1471 14163
+ 734 17
= 14165 142
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 1304 14170
imp 14171 89
imp 1140 14172
imp 14173 89
imp 14164 14174
imp 14175 89
imp 1739 701
= 162 255
imp 14178 89
imp 1695 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 1034 14184
imp 14185 89
imp 14177 14186
imp 14187 89
imp 1739 2502
+ 1592 5
= 14190 255
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 1654 14195
imp 14196 89
imp 1034 14197
imp 14198 89
imp 14189 14199
imp 14200 89
imp 14201 14104
imp 14188 14202
imp 13339 701
+ 9286 1
= 14205 500
imp 14206 89
imp 10031 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 13814 14212
imp 14213 89
imp 14204 14214
imp 14215 89
imp 13339 7066
= 14044 500
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 1695 14222
imp 14223 89
imp 13814 14224
imp 14225 89
imp 14217 14226
imp 14227 89
imp 14228 1697
imp 14216 14229
all 14230
= 1655 391
imp 14232 89
imp 1654 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 1140 14238
imp 14239 89
imp 1650 14240
imp 14241 89
imp 1471 3733
= 1474 391
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 1085 14248
imp 14249 89
imp 1140 14250
imp 14251 89
imp 14243 14252
imp 14253 89
= 1457 500
imp 14254 14255
imp 14242 14256
all 14257
all 14258
spec 1725 127 3033
spec 14259 17 14260
spec 14231 1 14261
spec 14203 5 14262
mp 14114 14263 3033
mp 14176 14264 3033
subst 14148 127 14143 14162 14265
+ 5201 5
= 1 14147
= 14147 42
refl 1492
law 14270
subst 14269 70 5201 10432 14271
subst 14268 1492 14267 14272 14271
+ 5 5201
spec 7107 5201 7108
= 1545 25
refl 14142
law 14277
subst 14276 70 5201 10432 14278
subst 14146 14274 14267 14275 14279
subst 14146 14267 1492 14273 14280
subst 14146 1492 14143 14266 14281
mp 14144 14145 14282
intro 14283
mp 1731 14141 14284
intro 14285
mp 14140 3033 14286
intro 14287
gen 14288
mp 14116 14132 14289
intro 14290
dne 14291
intro 14292
gen 14293
gen 14294
gen 14295
mp 1738 14101 14296
intro 14297
imp 1739 1471
+ 1686 1
= 14300 255
imp 14301 89
imp 1695 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 1034 14307
imp 14308 89
imp 14299 14309
imp 14310 89
imp 14201 1659
imp 14311 14312
imp 1034 14313
imp 14228 1700
imp 14216 14315
imp 13814 14316
all 14317
imp 14255 89
imp 1085 14319
imp 14320 89
imp 14254 14321
imp 14242 14322
imp 1140 14323
all 14324
all 14325
spec 1719 127 3033
spec 14326 17 14327
spec 14318 5 14328
spec 14314 1 14329
mp 1140 14330 13785
mp 1666 14331 3033
mp 1485 14332 3033
mp 1458 3033 3033
intro 14334
intro 14335
mp 1460 14333 14336
intro 14337
dne 14338
mp 1458 3033 14339
intro 14340
= 1105 1
mp 1473 3033 3033
intro 14343
intro 14344
mp 1484 3033 14345
intro 14346
dne 14347
mp 1471 14348 3033
= 1105 13
= 1023 1
= 1023 5201
subst 14352 17 0 3033 5509
subst 14351 7885 0 7887 14353
refl 1457
law 14355
subst 14350 69 0 14354 14356
subst 14342 2 1 9549 14357
subst 14342 1 127 14349 14358
mp 1458 3033 14359
intro 14360
mp 1790 14341 14361
intro 14362
dne 14363
intro 14364
intro 14365
gen 14366
gen 14367
gen 14368
gen 14369
mp 1726 14298 14370
intro 14371
mp 1663 3033 3033
intro 14373
intro 14374
mp 1665 3033 14375
intro 14376
dne 14377
mp 1140 14378 3033
= 1105 142
imp 14380 89
imp 1745 14381
imp 14382 89
= 1746 255
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 1745 14388
imp 14389 89
imp 1685 14385
imp 14391 89
+ 3661 1
= 14393 500
imp 14394 89
imp 10031 14395
imp 14396 89
imp 1740 89
imp 2909 14398
+ 1686 5
= 14400 255
imp 14401 89
imp 1154 14402
imp 14403 89
= 444 500
imp 14405 89
all 14406
imp 14407 89
+ 3661 17
= 14409 500
imp 14410 89
imp 14408 14411
imp 14412 89
+ 1557 1
= 14414 500
imp 14415 89
imp 10031 14416
imp 14417 89
= 142 5
imp 14419 1703
imp 14420 89
imp 14418 14421
imp 14413 14422
= 254 391
imp 14424 89
all 14425
imp 14426 89
+ 2546 127
= 14428 391
imp 14429 89
imp 14427 14430
imp 14431 89
+ 3857 1
= 14433 391
imp 14434 89
imp 10125 14435
imp 14436 89
= 255 5
imp 2909 89
imp 14438 14439
imp 14440 89
imp 14437 14441
imp 14432 14442
all 14443
= 444 506
imp 14445 89
all 14446
imp 14447 89
+ 2795 17
= 14449 506
imp 14450 89
imp 14448 14451
imp 14452 89
= 7 506
imp 14454 89
all 14455
imp 14456 89
+ 3880 1
= 14458 506
imp 14459 89
imp 14457 14460
imp 14461 89
= 500 5
imp 14463 1703
imp 14464 89
imp 14462 14465
imp 14453 14466
all 14467
all 14468
= 444 555
imp 14470 89
all 14471
imp 14472 89
+ 5204 17
= 14474 555
imp 14475 89
imp 14473 14476
imp 14477 89
= 7 555
imp 14479 89
all 14480
imp 14481 89
+ 3942 1
= 14483 555
imp 14484 89
imp 14482 14485
imp 14486 89
imp 14487 1705
imp 14478 14488
all 14489
all 14490
all 14491
= 1687 1916
imp 14493 89
imp 1685 14494
imp 14495 89
= 1696 1916
imp 14497 89
imp 1695 14498
imp 14499 89
imp 14500 1705
imp 14496 14501
all 14502
all 14503
all 14504
all 14505
spec 1712 255 3033
spec 14506 142 14507
spec 14492 127 14508
spec 14469 5 14509
spec 14444 1 14510
spec 14423 17 14511
mp 14404 14512 3033
mp 14392 14513 3033
mp 1740 3033 3033
intro 14515
intro 14516
mp 14399 14514 14517
intro 14518
dne 14519
subst 14397 5 17 14520 3033
intro 14521
mp 1685 3033 3033
mp 14384 14523 3033
intro 14524
mp 14392 14522 14525
mp 1691 3033 14526
intro 14527
gen 14528
mp 14386 3033 14529
intro 14530
dne 14531
intro 14532
mp 14387 3033 3033
intro 14534
intro 14535
mp 14389 3033 14536
intro 14537
dne 14538
mp 14387 14533 14539
intro 14540
mp 1745 3033 3033
intro 14542
intro 14543
mp 14389 3033 14544
intro 14545
dne 14546
mp 1745 14541 14547
intro 14548
imp 1739 13838
imp 1034 14390
imp 14551 89
imp 14550 14552
mp 14551 3033 3033
intro 14554
intro 14555
mp 14553 3033 14556
intro 14557
dne 14558
mp 1034 14559 3033
mp 14390 14549 14560
intro 14561
mp 1656 3033 3033
intro 14563
intro 14564
mp 1658 3033 14565
intro 14566
dne 14567
mp 1656 14562 14568
intro 14569
mp 1654 3033 3033
intro 14571
intro 14572
mp 1658 3033 14573
intro 14574
dne 14575
mp 1654 14570 14576
intro 14577
mp 1659 14578 3033
mp 14383 3033 14579
intro 14580
gen 14581
mp 1661 14379 14582
intro 14583
dne 14584
intro 14585
intro 14586
intro 14587
gen 14588
gen 14589
gen 14590
gen 14591
mp 1720 14372 14592
intro 14593
= 255 208
imp 14595 89
all 14596
spec 1013 142 3033
= 371 276
imp 14599 89
all 14600
imp 14601 89
= 371 253
imp 14603 89
all 14604
imp 14605 89
= 254 5
imp 14607 89
all 14608
imp 14609 89
imp 14610 710
imp 14606 14611
spec 3727 183 3728
spec 14612 142 14613
imp 112 475
spec 190 0 3033
spec 14615 17 14616
mp 13773 14617 13778
mp 14602 14614 14618
intro 14523
intro 14620
mp 1690 3033 14621
intro 14622
dne 14623
mp 1685 14619 14624
mp 13814 14598 14625
= 142 17
imp 1701 89
imp 14627 14628
imp 14629 89
= 254 6
imp 14631 89
all 14632
imp 14633 89
* 208 142
+ 14635 127
= 14636 500
imp 14637 89
imp 14634 14638
imp 14639 89
+ 7929 5
= 14641 500
imp 14642 89
imp 188 14643
imp 14644 89
= 128 255
imp 14646 89
all 14647
imp 14648 89
= 8731 127
imp 14650 89
all 14651
imp 14652 89
= 8 500
imp 14654 89
all 14655
imp 14656 89
= 255 1
imp 14657 14658
imp 11211 14659
spec 229 142 3033
spec 14660 17 14661
= 444 183
imp 14663 89
all 14664
imp 14665 89
+ 7934 17
= 14667 391
+ 58 142
= 14669 391
imp 14670 1038
imp 14668 14671
imp 14666 14672
= 254 276
imp 14674 89
all 14675
imp 14676 89
* 183 5
+ 14678 127
= 14679 506
* 183 1
+ 14681 255
= 14682 506
imp 14683 219
imp 14680 14684
imp 14677 14685
all 14686
= 2824 253
imp 14688 89
all 14689
imp 14690 89
+ 3808 142
= 14692 555
= 282 555
imp 14694 219
imp 14693 14695
imp 14691 14696
all 14697
all 14698
= 262 1916
= 265 1916
imp 14701 219
imp 14700 14702
imp 260 14703
all 14704
all 14705
all 14706
= 262 2076
= 265 2076
imp 14709 219
imp 14708 14710
imp 260 14711
all 14712
all 14713
all 14714
all 14715
spec 274 500 3033
spec 14716 1 14717
spec 14707 5 14718
spec 14699 127 14719
spec 14687 17 14720
spec 14673 142 14721
mp 188 14722 3033
mp 14642 14723 3033
mp 14637 14724 3033
mp 14653 14662 14725
= 2824 183
imp 14727 89
all 14728
imp 14729 89
* 6 255
+ 14731 142
= 14732 391
+ 58 17
= 14734 391
imp 14735 14657
imp 14733 14736
imp 14730 14737
= 2856 276
imp 14739 89
all 14740
imp 14741 89
+ 14678 255
= 14743 506
+ 14681 127
= 14745 506
imp 14746 219
imp 14744 14747
imp 14742 14748
all 14749
= 4072 253
imp 14751 89
all 14752
imp 14753 89
+ 3808 500
= 14755 555
imp 14756 14695
imp 14754 14757
all 14758
all 14759
spec 14707 127 14718
spec 14760 5 14761
spec 14750 142 14762
spec 14738 17 14763
mp 14634 14764 3033
mp 14637 14765 3033
mp 14642 14766 3033
mp 14649 14726 14767
mp 14627 3033 14768
+ 14635 5
= 14636 14770
= 9030 42
imp 14772 14627
= 8732 13
imp 14774 14438
all 14775
spec 46 127 3033
spec 14776 5 14777
spec 14773 14635 14778
= 14732 1
= 391 1
= 14667 14734
subst 7066 142 17 14768 7072
refl 14641
law 14784
subst 14782 17 142 14783 14785
= 1 14667
subst 14787 14641 500 3033 14785
subst 14781 14641 14770 14786 14788
subst 14780 500 14770 14789 3033
mp 14771 14779 14790
mp 1701 14769 14791
intro 14792
intro 14793
mp 14642 3033 3033
intro 14795
intro 14796
mp 14644 3033 14797
intro 14798
dne 14799
mp 14642 14794 14800
intro 14801
mp 188 3033 3033
intro 14803
intro 14804
mp 14644 3033 14805
intro 14806
dne 14807
mp 188 14802 14808
intro 14809
+ 4014 17
= 14811 391
imp 14812 89
imp 3469 14813
imp 14814 89
subst 14815 255 208 3033 3033
mp 14645 14810 14816
intro 14817
mp 14637 3033 3033
intro 14819
intro 14820
mp 14639 3033 14821
intro 14822
dne 14823
mp 14637 14818 14824
intro 14825
mp 14634 3033 3033
intro 14827
intro 14828
mp 14639 3033 14829
intro 14830
dne 14831
mp 14634 14826 14832
intro 14833
= 2824 5
imp 14835 89
all 14836
imp 14837 89
+ 3909 142
= 14839 391
imp 14840 89
imp 14838 14841
imp 14842 89
subst 14843 255 208 3033 3033
mp 14640 14834 14844
mp 14630 3033 14845
intro 14846
gen 14847
mp 14597 14626 14848
intro 14849
dne 14850
intro 14851
intro 14852
gen 14853
gen 14854
gen 14855
gen 14856
gen 14857
gen 14858
mp 1713 14594 14859
intro 14860
= 1457 142
imp 14862 89
imp 1085 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 710 14871
spec 1469 5 3033
spec 14872 1 14873
spec 13775 1 13776
mp 112 14875 3477
subst 206 0 1 3033 13781
mp 206 3033 14877
intro 14878
mp 3711 14876 14879
mp 710 14874 14880
imp 14116 89
imp 1739 206
imp 1700 89
all 14884
imp 14885 89
imp 1034 14886
imp 14887 89
imp 14883 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
spec 14891 5 3033
imp 1659 14311
imp 1700 14216
all 14896
imp 14321 14242
all 14898
all 14899
spec 1670 127 3033
spec 14900 17 14901
spec 14897 5 14902
spec 14895 1 14903
mp 1461 14904 3033
mp 1666 14894 14905
intro 14906
mp 14893 3033 14907
intro 14908
gen 14909
mp 1463 3033 14910
intro 14911
dne 14912
mp 14882 3033 14913
intro 14914
gen 14915
mp 1466 14881 14916
intro 14917
dne 14918
mp 1679 3033 14919
intro 14920
= 0 0
imp 206 14922
+ 9509 1
= 14924 17
imp 14925 89
imp 249 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 710 14931
imp 14932 89
imp 14923 14933
imp 14934 89
spec 1677 0 3033
intro 13781
mp 14923 3033 14937
spec 3712 1 3713
mp 710 14939 3033
mp 3710 14940 5964
intro 14941
dne 14942
intro 14943
mp 14932 14938 14944
intro 14945
mp 14935 14936 14946
intro 14947
mp 1679 3033 14948
intro 14949
mp 207 14921 14950
intro 14951
dne 14952
gen 14953
gen 14954
mp 1681 14861 14955
intro 14956
= 371 183
imp 14958 89
all 14959
imp 14960 89
imp 201 710
imp 14961 14962
spec 3727 208 3728
spec 14963 17 14964
spec 14615 1 14616
mp 112 14966 3477
mp 475 14965 14967
mp 1460 3033 13789
intro 14969
dne 14970
mp 1085 14968 14971
mp 1140 9566 14972
mp 9565 14973 9577
intro 14974
dne 14975
intro 14976
mp 1650 3033 14977
spec 1660 1 3033
mp 1461 14979 3033
intro 14980
intro 14981
mp 1663 14978 14982
intro 14983
intro 14984
gen 14985
gen 14986
gen 14987
gen 14988
mp 1671 14957 14989
intro 14990
+ 127 69
+ 0 70
= 14992 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
spec 1555 1 3033
spec 1554 5 15001
+ 142 69
= 15003 14993
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
+ 142 70
= 14992 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
+ 142 163
+ 255 734
= 15019 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
+ 255 163
+ 17 734
= 15028 15029
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
= 15019 15029
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15036 15043
imp 15027 15044
+ 255 1590
= 15046 1602
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
= 15046 1593
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 1600 15060
imp 15053 15061
all 15062
spec 1588 1 3033
spec 1587 5 15064
spec 15063 17 15065
spec 15045 0 15066
+ 127 70
= 15003 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
= 1545 15020
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15036 15082
spec 1612 1 3033
spec 1611 17 15084
spec 15083 5 15085
= 70 255
imp 15087 89
all 15088
imp 15089 89
+ 255 3857
+ 17 3693
= 15091 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 15036
imp 15090 15100
= 734 500
imp 15102 89
all 15103
imp 15104 89
+ 127 3880
+ 17 3895
= 15106 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 1600
imp 15105 15115
all 15116
spec 1622 1 3033
spec 1621 127 15118
spec 15117 17 15119
spec 15101 5 15120
mp 1632 3033 3033
intro 15122
intro 15123
mp 1634 3033 15124
intro 15125
dne 15126
mp 606 3033 3033
intro 15128
intro 15129
mp 1631 15127 15130
intro 15131
dne 15132
mp 606 15121 15133
mp 1567 15134 3033
mp 15075 15086 15135
mp 15018 15067 15136
spec 1625 1 3033
spec 1624 17 15138
mp 399 3033 3033
intro 15140
intro 15141
mp 1634 3033 15142
intro 15143
dne 15144
mp 399 15139 15145
mp 15010 15137 15146
mp 15000 15002 15147
mp 668 3033 15148
mp 606 3033 15133
imp 953 399
imp 602 15151
all 15152
imp 15153 89
imp 15090 15154
imp 15155 89
imp 15156 89
imp 9231 15157
mp 15156 3033 3033
intro 15159
intro 15160
mp 15158 3033 15161
intro 15162
dne 15163
mp 15153 3033 3033
intro 15165
intro 15166
mp 15155 15164 15167
intro 15168
dne 15169
spec 15152 1 15170
+ 255 69
= 15172 14993
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
spec 1554 127 15001
= 15172 15011
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
+ 500 163
= 15188 15020
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
= 15188 15029
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15036 15202
imp 15195 15203
+ 391 1590
= 15205 1602
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
= 15205 1593
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 1600 15219
imp 15212 15220
all 15221
spec 1587 127 15064
spec 15222 17 15223
spec 15204 0 15224
+ 255 70
= 15003 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
spec 15083 127 15085
= 70 500
imp 15235 89
all 15236
imp 15237 89
= 13998 15107
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 15036
imp 15238 15246
= 734 391
imp 15248 89
all 15249
imp 15250 89
+ 127 3942
+ 17 4282
= 15252 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 1600
imp 15251 15261
all 15262
spec 1621 142 15118
spec 15263 17 15264
spec 15247 127 15265
mp 602 15266 3033
+ 142 3693
= 15091 15268
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
+ 500 3880
= 15276 15107
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
+ 17 3880
+ 500 3895
= 15284 15285
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15283 15292
+ 17 3942
= 15294 14019
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15260 15301
all 15302
spec 1612 142 3033
spec 15303 127 15304
spec 15293 17 15305
mp 15275 15306 3033
mp 13995 15267 15307
mp 15233 15234 15308
mp 15187 15225 15309
mp 399 15139 3033
mp 15010 15310 15311
mp 15179 15180 15312
mp 606 15171 15313
mp 602 15314 3033
intro 15315
intro 15316
gen 15317
mp 1637 15150 15318
intro 15319
mp 1640 15149 15320
intro 15321
intro 15322
intro 15323
gen 15324
gen 15325
gen 15326
gen 15327
mp 1649 14991 15328
intro 15329
+ 0 1592
= 1591 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
+ 17 14149
= 15339 1546
imp 15340 89
all 15341
imp 15342 89
spec 15336 0 3033
+ 5 9510
= 15345 14993
spec 15341 1 3033
= 15339 1
= 163 1
+ 0 163
= 1 15350
= 15350 1
+ 0 5201
spec 3 5201 3033
= 15350 2
refl 14993
law 15356
subst 15355 70 5201 10432 15357
subst 15352 15353 5201 15354 15358
subst 15351 14993 5201 15359 15357
subst 15349 5201 14993 15360 10432
subst 13081 70 5 3033 13083
subst 1702 70 14993 15361 15362
= 15339 25
refl 15345
law 15365
subst 15364 9510 0 14157 15366
subst 15348 7113 5 7119 15367
subst 15348 5 14993 15363 15368
mp 15346 15347 15369
intro 15370
mp 15343 15344 15371
intro 15372
mp 15338 3033 15373
intro 15374
gen 15375
mp 699 3033 15376
intro 15377
dne 15378
intro 15379
gen 15380
gen 15381
mp 1626 15330 15382
intro 15383
+ 127 3693
= 13987 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
+ 142 3895
= 13998 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
+ 500 3942
+ 255 4282
= 15401 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
* 391 1023
+ 255 15410
= 15411 15393
imp 15412 89
all 15413
imp 15414 89
spec 15407 69 3033
* 500 69
+ 142 15417
* 500 70
+ 127 15419
= 15418 15420
spec 15413 70 3033
= 15411 1
* 5472 5
+ 142 15424
* 391 127
* 15426 17
+ 255 15427
= 15428 1
+ 255 5472
= 15430 1
= 13987 1
+ 127 13294
* 15426 5
+ 142 15434
= 15435 1
* 17 500
* 1 15437
+ 15438 127
* 391 163
+ 142 15440
= 1 15441
= 15441 1
+ 127 15438
spec 9031 15438 9032
= 15441 143
= 15440 1
* 500 5201
* 391 7930
= 15449 1
* 1 5472
* 5 15426
= 15452 59
spec 3896 17 3897
refl 15451
law 15455
subst 15453 5472 15437 15454 15456
* 3869 17
* 5 391
* 15459 1
* 5 3895
= 15460 15461
spec 85 500 4482
spec 15462 17 15463
* 3693 17
* 3880 127
= 15466 4014
spec 3896 1 3897
refl 15465
law 15469
subst 15467 3693 3869 15468 15470
= 1 15466
spec 3946 1 3947
spec 3883 17 15473
subst 15472 15465 15448 15474 15470
subst 15450 15465 15458 15471 15475
subst 15450 15458 15451 15464 15476
subst 15450 15451 15438 15457 15477
= 15440 3895
refl 15419
law 15480
subst 15479 70 5201 10432 15481
subst 15447 15448 15438 15478 15482
refl 15420
law 15484
subst 15446 15419 15438 15483 15485
subst 15443 15444 15439 15445 15486
subst 15442 15420 15439 15487 15485
= 15435 143
= 15434 1
* 15437 1
* 7733 5
= 15492 1
* 17 3869
* 127 15459
= 15495 1
* 5201 500
spec 13581 500 13582
* 70 500
* 163 391
= 15500 3867
refl 15499
law 15502
subst 15501 70 5201 10432 15503
= 1 15500
spec 13463 500 13592
subst 15505 15499 15494 15506 15503
subst 15496 15499 15497 15504 15507
subst 15496 15497 15438 15498 15508
* 17 3693
* 127 3880
= 15511 734
refl 15510
law 15513
subst 15512 3693 3869 15468 15514
* 7733 1
* 127 3895
= 15516 15517
spec 13590 500 13591
spec 15518 1 15519
subst 15493 15510 15494 15515 15520
subst 15493 15494 15438 15509 15521
= 15434 64
refl 13294
law 15524
subst 15523 5472 15437 15454 15525
subst 15490 15491 15438 15522 15526
refl 15433
law 15528
subst 15489 13294 15438 15527 15529
subst 15436 15444 15439 15445 15530
subst 15436 15439 15420 15488 15531
+ 142 64
= 13987 15533
= 1 15426
refl 5472
law 15536
subst 15535 5472 255 3033 15537
refl 1560
law 15539
subst 15534 255 5472 15538 15540
subst 15432 15433 15420 15532 15541
subst 15431 1560 15420 15542 3033
+ 255 5201
= 15428 15544
refl 15425
law 15546
subst 15545 5472 255 3033 15547
subst 15429 1558 15420 15543 15548
* 5 15437
+ 15550 142
= 1 15428
+ 142 15550
spec 8733 15550 8734
= 15428 8731
= 15427 1
* 15437 5
* 7733 17
= 15558 1
* 17 5480
* 17 391
* 127 15561
= 15562 1
* 4011 500
= 13574 13597
spec 13464 17 13465
spec 15565 500 15566
* 69 500
* 1023 391
= 15569 3867
refl 15568
law 15571
subst 15570 69 4011 12853 15572
= 1 15569
= 1781 13530
spec 13590 5 13591
spec 15575 500 15576
subst 15574 15568 15560 15577 15572
subst 15563 15568 15564 15573 15578
subst 15563 15564 15550 15567 15579
* 17 3857
* 391 17
* 127 15582
= 15583 734
spec 3896 5 3897
refl 15581
law 15586
subst 15584 3857 5480 15585 15587
spec 15518 5 15519
subst 15559 15581 15560 15588 15589
subst 15559 15560 15550 15580 15590
= 15427 5201
refl 15424
law 15593
subst 15592 5472 15437 15454 15594
subst 15556 15557 15550 15591 15595
subst 15555 15424 15550 15596 15547
subst 15429 15553 15551 15554 15597
subst 15552 15425 15551 15598 15547
= 15411 8731
= 15410 1
* 391 1823
= 15602 1
* 17 15426
= 15604 70
refl 5473
law 15606
subst 15605 5472 15437 15454 15607
* 15561 1
* 17 3895
= 15609 15610
spec 13464 500 13465
spec 15611 17 15612
* 15582 127
= 15614 4014
refl 5465
law 15616
subst 15615 3857 5480 15585 15617
= 1 15614
* 15582 1
* 391 70
= 15620 15621
spec 3946 5 3947
spec 15622 17 15623
subst 15619 5465 5202 15624 15617
subst 15603 5465 5502 15618 15625
subst 15603 5502 5473 15613 15626
subst 15603 5473 15550 15608 15627
= 15410 3895
refl 15417
law 15630
subst 15629 69 4011 12853 15631
subst 15601 5202 15550 15628 15632
refl 15418
law 15634
subst 15600 15417 15550 15633 15635
subst 15423 15553 15551 15554 15636
subst 15423 15551 15425 15599 15637
subst 15423 15425 15420 15549 15638
mp 15421 15422 15639
intro 15640
mp 15415 15416 15641
intro 15642
mp 15409 3033 15643
intro 15644
gen 15645
mp 1563 3033 15646
intro 15647
dne 15648
mp 15400 3033 15649
intro 15650
gen 15651
mp 1566 3033 15652
intro 15653
dne 15654
mp 15392 3033 15655
intro 15656
gen 15657
mp 1616 3033 15658
intro 15659
dne 15660
intro 15661
intro 15662
gen 15663
gen 15664
gen 15665
gen 15666
mp 1623 15384 15667
intro 15668
spec 13993 1 3033
= 1593 1591
spec 13981 5 3033
+ 142 9286
= 1 15673
refl 1591
law 15675
subst 15674 1591 1593 3033 15676
mp 15671 15672 15677
intro 15678
mp 13983 15670 15679
intro 15680
mp 13995 3033 15681
intro 15682
gen 15683
mp 1596 3033 15684
intro 15685
dne 15686
mp 13986 3033 15687
intro 15688
gen 15689
mp 1599 3033 15690
intro 15691
dne 15692
intro 15693
gen 15694
gen 15695
gen 15696
mp 1613 15669 15697
intro 15698
= 15091 15385
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
= 15276 15393
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
+ 391 3942
= 15714 15402
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
* 555 5
+ 506 15722
+ 500 4353
= 15723 15724
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
* 506 148
+ 391 15732
= 15733 15402
imp 15734 89
all 15735
imp 15736 89
spec 15729 150 3033
* 391 150
+ 500 15739
* 391 25
+ 142 15741
= 15740 15742
spec 15735 25 3033
= 15733 1
+ 500 15426
+ 15746 3880
* 506 142
+ 391 15748
* 506 17
+ 15749 15750
= 15751 1
+ 255 15582
+ 15753 3880
+ 500 5204
+ 15755 15750
= 15756 1
+ 13998 15582
+ 500 15750
+ 15759 5204
= 15760 1
+ 15393 15582
+ 255 3942
+ 15763 5204
= 15764 1
+ 15561 142
+ 3867 15766
* 506 150
+ 255 15768
= 1 15769
= 15769 1
+ 3867 15561
+ 142 15772
* 5 506
+ 15774 5388
+ 255 15775
= 15776 1
+ 142 15561
+ 3867 15778
+ 255 5388
+ 15774 15780
+ 15774 1
= 15781 15782
spec 8733 15561 8734
refl 15779
law 15785
subst 15783 15778 15766 15784 15786
+ 255 15782
+ 15774 8731
= 15788 15789
spec 8746 3867 8747
spec 15790 15561 15791
subst 15777 15779 15767 15787 15792
= 15769 8731
= 15768 1
* 391 42
* 506 7062
= 15797 1
+ 3895 15582
+ 3942 5204
= 15800 1
+ 3867 15582
+ 15774 5204
= 15803 15782
* 1 506
= 4282 15805
spec 66 391 3033
spec 15806 17 15807
refl 15802
law 15809
subst 15804 15582 15561 15808 15810
+ 1 5204
= 15800 15812
spec 15806 1 15807
refl 15799
law 15815
subst 15813 3895 3867 15814 15816
subst 15801 15802 15772 15811 15817
* 506 8
+ 3942 4282
= 15819 15820
* 555 8
+ 15722 4353
= 15822 15823
all 15824
spec 74 391 3033
spec 15825 1 15826
spec 15821 17 15827
subst 15798 15799 15772 15818 15828
= 15768 4282
spec 7082 1 7083
refl 15741
law 15832
subst 15830 25 42 15831 15833
subst 15795 15796 15772 15829 15834
refl 15742
law 15836
subst 15794 15741 15772 15835 15837
subst 15771 15773 15767 15793 15838
subst 15770 15742 15767 15839 15837
+ 3867 142
+ 15841 15561
+ 15774 255
+ 15843 5388
= 15844 1
+ 15843 1
= 15846 15789
* 17 555
+ 15848 5
+ 15849 1
+ 15848 8
= 15850 15851
all 15852
spec 23 3867 3033
spec 15853 142 15854
spec 15847 15561 15855
subst 15845 15779 15767 15787 15856
+ 15841 15582
+ 15843 5204
= 15859 15846
refl 15858
law 15861
subst 15860 15582 15561 15808 15862
= 15764 15812
= 15763 1
+ 142 3867
spec 8733 3867 8734
= 15763 8731
refl 15393
law 15869
subst 15868 3895 3867 15814 15870
subst 15865 15866 15841 15867 15871
refl 15762
law 15873
subst 15864 15393 15841 15872 15874
subst 15765 15858 15842 15863 15875
subst 15765 15842 15767 15857 15876
subst 15765 15767 15742 15840 15877
= 15760 15812
refl 15758
law 15880
subst 15879 13998 15393 3033 15881
subst 15761 15762 15742 15878 15882
+ 15561 255
+ 15459 15884
= 1 15760
+ 15459 255
+ 15887 15561
* 17 506
+ 15889 500
+ 15890 5388
= 15891 1
+ 255 15561
+ 15459 15893
+ 500 5388
+ 15889 15895
+ 15889 1
= 15896 15897
+ 1 500
= 8743 15899
spec 15 255 3033
spec 15900 15561 15901
refl 15894
law 15903
subst 15898 15893 15884 15902 15904
+ 15890 1
+ 15889 8743
= 15906 15907
+ 5425 5
+ 15909 1
+ 5425 8
= 15910 15911
all 15912
spec 23 15459 3033
spec 15913 255 15914
spec 15908 15561 15915
subst 15892 15894 15885 15905 15916
+ 15887 15582
+ 15890 5204
= 15919 15906
refl 15918
law 15921
subst 15920 15582 15561 15808 15922
= 15759 1
+ 255 15459
spec 15900 15459 15901
= 15759 8743
spec 15806 5 15807
refl 13998
law 15929
subst 15927 3880 15459 15928 15930
subst 15924 15925 15887 15926 15931
subst 15879 13998 15887 15932 15881
subst 15761 15918 15888 15923 15933
subst 15761 15888 15885 15917 15934
subst 15886 15758 15885 15935 15881
+ 15884 15459
+ 5388 500
+ 15938 15889
= 15939 1
+ 15561 15887
+ 5388 15897
+ 5388 1
+ 15889 15943
= 15942 15944
* 142 555
+ 15946 8
+ 15946 1
+ 5 15948
= 15947 15949
all 15950
spec 34 15561 3033
spec 15951 15459 15952
spec 15945 255 15953
+ 15561 15925
+ 500 15889
+ 5388 15956
= 15957 15943
refl 15955
law 15959
subst 15958 15925 15887 15926 15960
+ 15938 1
+ 5388 8743
= 15962 15963
+ 15946 5
+ 15965 1
= 15966 15947
all 15967
spec 23 15561 3033
spec 15968 255 15969
spec 15964 15459 15970
subst 15940 15955 15941 15961 15971
subst 15940 15941 15885 15954 15972
+ 15884 3880
+ 15938 15750
= 15975 15962
refl 15974
law 15977
subst 15976 3880 15459 15928 15978
+ 1 15750
= 15756 15980
= 15755 1
= 15755 8743
refl 15753
law 15984
subst 15983 15582 15561 15808 15985
subst 15982 15893 15884 15902 15986
refl 15754
law 15988
subst 15981 15753 15884 15987 15989
subst 15757 15974 15937 15979 15990
subst 15757 15937 15885 15973 15991
subst 15757 15885 15758 15936 15992
subst 15757 15758 15742 15883 15993
= 15751 15980
refl 15747
law 15996
subst 15995 15746 15753 3033 15997
subst 15752 15754 15742 15994 15998
+ 7733 500
+ 15459 16000
= 1 15751
+ 16000 15459
* 142 506
+ 16004 391
+ 16005 15889
= 16006 1
+ 15459 500
+ 7733 16008
+ 16004 15897
+ 16004 1
+ 15889 16011
= 16010 16012
+ 7725 8
+ 7725 1
+ 5 16015
= 16014 16016
all 16017
spec 34 7733 3033
spec 16018 15459 16019
spec 16013 500 16020
+ 500 15459
+ 7733 16022
+ 391 15889
+ 16004 16024
= 16025 16011
+ 391 1
+ 1 391
= 16027 16028
spec 15 500 3033
spec 16029 15459 16030
refl 16023
law 16032
subst 16026 16022 16008 16031 16033
+ 16005 1
+ 16004 16027
= 16035 16036
+ 7725 5
+ 16038 1
= 16039 16014
all 16040
spec 23 7733 3033
spec 16041 500 16042
spec 16037 15459 16043
subst 16007 16023 16009 16034 16044
subst 16007 16009 16001 16021 16045
+ 16000 3880
+ 16005 15750
= 16048 16035
refl 16047
law 16050
subst 16049 3880 15459 15928 16051
= 15749 1
+ 500 7733
spec 16029 7733 16030
= 15749 16027
spec 15806 127 15807
refl 15746
law 16058
subst 16056 15426 7733 16057 16059
subst 16053 16054 16000 16055 16060
subst 15995 15746 16000 16061 15997
subst 15752 16047 16003 16052 16062
subst 15752 16003 16001 16046 16063
subst 16002 15747 16001 16064 15997
+ 15459 7733
+ 500 16066
+ 15889 16004
+ 391 16068
= 16069 1
+ 15459 16054
+ 391 16004
+ 15889 16072
= 16073 15897
refl 16071
law 16075
subst 16074 16054 16000 16055 16076
+ 391 15897
+ 15889 16027
= 16078 16079
+ 506 8
+ 506 1
+ 5 16082
= 16081 16083
all 16084
spec 34 500 3033
spec 16085 15459 16086
spec 16080 7733 16087
subst 16070 16071 16001 16077 16088
= 15733 16027
= 15732 1
* 391 7062
* 506 8719
= 16093 1
+ 3880 15426
+ 15750 15748
= 16096 1
+ 15459 15426
+ 15889 15748
= 16099 15897
refl 16098
law 16101
subst 16100 15426 7733 16057 16102
+ 1 15748
= 16096 16104
refl 16095
law 16106
subst 16105 3880 15459 15928 16107
subst 16097 16098 16066 16103 16108
* 506 25
+ 15750 4282
= 16110 16111
spec 15825 5 15826
spec 16112 127 16113
subst 16094 16095 16066 16109 16114
= 15732 4282
spec 9031 5 9032
refl 15739
law 16118
subst 16116 150 7062 16117 16119
subst 16091 16092 16066 16115 16120
refl 15740
law 16122
subst 16090 15739 16066 16121 16123
subst 15745 16067 16001 16089 16124
subst 15745 16001 15747 16065 16125
subst 15745 15747 15742 15999 16126
mp 15743 15744 16127
intro 16128
mp 15737 15738 16129
intro 16130
mp 15731 3033 16131
intro 16132
gen 16133
mp 15396 3033 16134
intro 16135
dne 16136
mp 15721 3033 16137
intro 16138
gen 16139
mp 15399 3033 16140
intro 16141
dne 16142
mp 15713 3033 16143
intro 16144
gen 16145
mp 1563 3033 16146
intro 16147
dne 16148
mp 15706 3033 16149
intro 16150
gen 16151
mp 1566 3033 16152
intro 16153
dne 16154
intro 16155
intro 16156
gen 16157
gen 16158
gen 16159
gen 16160
mp 1589 15699 16161
intro 16162
+ 127 161
= 1592 16164
imp 16165 89
all 16166
imp 16167 89
= 1592 161
imp 16169 89
all 16170
imp 16171 89
= 1559 8802
imp 16173 89
all 16174
imp 16175 89
imp 16176 6880
imp 7601 16177
= 3693 18
imp 16179 89
all 16180
imp 16181 89
imp 16182 6765
imp 11243 16183
all 16184
spec 1543 127 3033
spec 16185 17 16186
spec 16178 163 16187
= 163 163
spec 16170 5 3033
refl 163
law 16191
mp 16189 16190 16192
intro 16193
mp 16172 16188 16194
= 734 1545
spec 16166 1 3033
= 1590 1
= 1 16164
refl 1545
law 16200
subst 16199 1545 1546 3033 16201
+ 0 1590
= 1 16203
= 16203 1
+ 0 4014
spec 3 4014 3033
= 16203 2
refl 1546
law 16209
subst 16208 734 4014 13558 16210
subst 16205 16206 4014 16207 16211
subst 16204 1546 4014 16212 16210
subst 16198 4014 1546 16213 13558
subst 16198 1546 1545 16202 16214
mp 16196 16197 16215
intro 16216
mp 16168 16195 16217
mp 1617 3033 16218
intro 16219
gen 16220
mp 1549 3033 16221
intro 16222
dne 16223
mp 738 3033 16224
intro 16225
gen 16226
mp 1552 3033 16227
intro 16228
dne 16229
intro 16230
gen 16231
gen 16232
mp 1556 16163 16233
intro 16234
= 734 7367
imp 16236 89
all 16237
imp 16238 89
= 1592 18
imp 16240 89
all 16241
imp 16242 89
imp 16243 13231
imp 12844 16244
= 1559 18
imp 16246 89
all 16247
imp 16248 89
imp 16249 7601
imp 10607 16250
all 16251
spec 1538 17 3033
spec 16252 1 16253
spec 16245 5 16254
mp 742 16255 3033
subst 13231 8 13 9852 3033
mp 16239 16256 16257
intro 16258
intro 16259
gen 16260
gen 16261
gen 16262
mp 1544 16235 16263
intro 16264
= 1559 127
imp 16266 89
all 16267
imp 16268 89
+ 1966 1
= 16270 142
imp 16271 89
all 16272
imp 16273 89
spec 102 142 3033
subst 11243 0 17 9577 16275
intro 16276
= 128 0
imp 16278 89
all 16279
imp 16280 89
spec 1445 17 3033
+ 7299 1
+ 0 142
= 16283 16284
imp 16285 89
all 16286
imp 16287 89
+ 0 5
= 8803 16289
imp 16290 89
all 16291
imp 16292 89
= 143 0
imp 16294 89
all 16295
imp 16296 89
imp 16293 16297
+ 1122 1
= 16299 18
imp 16300 89
all 16301
imp 16302 89
= 8731 17
imp 16304 89
all 16305
imp 16306 89
imp 16303 16307
all 16308
spec 181 17 3033
spec 16309 0 16310
spec 16298 127 16311
= 16270 16284
imp 16313 89
all 16314
imp 16315 89
= 16283 1966
imp 16317 89
all 16318
imp 16319 89
+ 7329 1
= 16321 11363
imp 16322 89
all 16323
imp 16324 89
+ 11363 1
= 16326 5
imp 16327 89
all 16328
imp 16329 89
= 16321 5
imp 16331 89
all 16332
imp 16333 89
imp 16330 16334
imp 16325 16335
+ 0 127
+ 255 500
+ 16338 1
= 16339 17
imp 16340 89
all 16341
imp 16342 89
= 16339 5
imp 16344 89
all 16345
imp 16346 89
imp 123 16347
imp 16343 16348
all 16349
+ 17 127
spec 140 16351 3033
spec 16350 2365 16352
spec 16336 16337 16353
= 16351 2365
= 7299 1
imp 16356 16334
spec 125 16351 3033
spec 16357 2365 16358
= 1 1966
spec 9031 17 9032
refl 2365
law 16362
subst 16360 2365 16351 16361 16363
mp 16355 16359 16364
mp 16320 16354 16365
= 143 16284
imp 16367 89
all 16368
imp 16369 89
= 16326 255
imp 16371 89
all 16372
imp 16373 89
= 8731 5
imp 16375 89
all 16376
imp 16377 89
imp 16378 16330
imp 16374 16379
+ 12034 1
= 16381 17
imp 16382 89
all 16383
imp 16384 89
= 16381 5
imp 16386 89
all 16387
imp 16388 89
imp 123 16389
imp 16385 16390
all 16391
spec 140 2365 3033
spec 16392 127 16393
spec 16380 16337 16394
mp 16274 16395 3033
= 127 16337
imp 4125 16378
spec 125 127 3033
spec 16398 16337 16399
= 1 16284
spec 3 127 3033
refl 16337
law 16403
subst 16401 16337 127 16402 16404
mp 16397 16400 16405
mp 16370 16396 16406
mp 16316 16366 16407
mp 16288 16312 16408
mp 16281 16282 16409
mp 1471 16277 16410
intro 16411
= 14414 142
imp 16413 89
all 16414
imp 16415 89
= 16270 1557
imp 16417 89
all 16418
imp 16419 89
= 16326 5472
imp 16421 89
all 16422
imp 16423 89
+ 5472 1
= 16425 5
imp 16426 89
all 16427
imp 16428 89
imp 16429 16330
imp 16424 16430
spec 16392 1592 16393
spec 16431 127 16432
= 2365 1592
= 1966 1
imp 16435 16330
spec 125 2365 3033
spec 16436 1592 16437
= 1 1557
refl 1592
law 16440
subst 16439 1592 2365 3033 16441
mp 16434 16438 16442
mp 16420 16433 16443
= 14205 142
imp 16445 89
all 16446
imp 16447 89
= 14414 9286
imp 16449 89
all 16450
imp 16451 89
* 500 127
= 16425 16453
imp 16454 89
all 16455
imp 16456 89
+ 16453 1
= 16458 5
imp 16459 89
all 16460
imp 16461 89
imp 16462 16429
imp 16457 16463
+ 15426 1
= 16465 17
imp 16466 89
all 16467
imp 16468 89
= 16465 5
imp 16470 89
all 16471
imp 16472 89
imp 123 16473
imp 16469 16474
all 16475
spec 140 1592 3033
spec 16476 1590 16477
spec 16464 127 16478
= 8731 255
imp 16480 89
all 16481
imp 16482 89
= 8743 500
imp 16484 89
all 16485
imp 16486 89
= 16425 3857
imp 16488 89
all 16489
imp 16490 89
imp 123 16491
imp 16487 16492
= 16027 391
imp 16494 89
all 16495
imp 16496 89
+ 15582 1
= 16498 3880
imp 16499 89
all 16500
imp 16501 89
imp 123 16502
imp 16497 16503
all 16504
= 16082 127
imp 16506 89
all 16507
imp 16508 89
+ 15750 1
= 16510 163
imp 16511 89
all 16512
imp 16513 89
imp 123 16514
imp 16509 16515
all 16516
all 16517
spec 172 142 3033
spec 16518 142 16519
spec 16505 1 16520
spec 16493 5 16521
spec 107 142 3033
mp 16483 16522 16523
imp 1002 998
spec 221 5 3033
spec 16525 1 16526
mp 215 16527 3033
mp 219 16524 16528
mp 16452 16479 16529
= 1590 127
= 9286 1
imp 16532 16462
spec 125 1590 3033
spec 16533 127 16534
mp 16531 16535 3033
mp 16448 16530 16536
mp 16416 16444 16537
mp 16274 16412 16538
mp 16269 3033 16539
intro 16540
= 3693 142
imp 16542 89
all 16543
imp 16544 89
spec 16543 1 3033
= 13979 1966
+ 1 3857
= 16548 9030
= 3857 142
imp 16549 16550
+ 1 15582
= 16552 13
= 15582 5
imp 16553 16554
all 16555
spec 46 1559 3033
spec 16556 127 16557
spec 16551 142 16558
= 15091 1
+ 16453 3857
= 16561 1
* 500 150
= 16563 1
= 16563 3693
refl 9299
law 16566
subst 16565 25 5 3033 16567
subst 16564 1557 1966 3033 16568
= 1 16563
* 500 128
+ 16453 3693
= 16571 16572
* 391 8
+ 3880 3895
= 16574 16575
all 16576
spec 74 255 3033
spec 16577 17 16578
spec 16573 1 16579
subst 16570 9299 9300 16580 16567
subst 16562 9299 1966 16569 16581
= 15091 16548
= 1 16453
refl 9286
law 16585
subst 16584 9286 142 3033 16586
refl 13979
law 16588
subst 16583 142 9286 16587 16589
subst 16560 9300 1966 16582 16590
mp 16547 16559 16591
mp 16266 16546 16592
intro 16593
mp 16545 3033 16594
intro 16595
gen 16596
mp 122 3033 16597
intro 16598
dne 16599
mp 16269 3033 16600
intro 16601
mp 215 16541 16602
intro 16603
dne 16604
mp 16269 3033 16605
intro 16606
gen 16607
mp 9271 3033 16608
intro 16609
dne 16610
mp 12844 3033 16611
intro 16612
gen 16613
mp 737 3033 16614
intro 16615
dne 16616
intro 16617
intro 16618
gen 16619
gen 16620
gen 16621
mp 1539 16265 16622
intro 16623
mp 1514 3033 3033
intro 16625
intro 16626
mp 1516 3033 16627
intro 16628
dne 16629
mp 1513 16630 5858
intro 16631
dne 16632
mp 668 3033 16633
mp 1516 3033 15142
intro 16635
dne 16636
mp 399 3033 16637
imp 606 399
imp 602 16639
all 16640
imp 16641 89
imp 12894 16642
imp 16643 89
imp 16644 89
imp 9231 16645
mp 16644 3033 3033
intro 16647
intro 16648
mp 16646 3033 16649
intro 16650
dne 16651
mp 16641 3033 3033
intro 16653
intro 16654
mp 16643 16652 16655
intro 16656
dne 16657
spec 16640 1 16658
mp 606 16659 3033
mp 399 16660 3033
intro 16661
intro 16662
gen 16663
mp 1520 16638 16664
intro 16665
mp 1523 16634 16666
intro 16667
intro 16668
gen 16669
gen 16670
gen 16671
mp 1530 16624 16672
intro 16673
imp 1485 89
all 16675
imp 16676 89
imp 14201 89
all 16678
imp 16679 89
spec 16678 1 3033
imp 1659 14201
imp 1700 14228
all 16683
imp 14321 14254
all 16685
all 16686
spec 1489 127 3033
spec 16687 17 16688
spec 16684 5 16689
spec 16682 1 16690
mp 1461 16691 3033
mp 1485 16681 16692
intro 16693
mp 16680 3033 16694
intro 16695
gen 16696
mp 1463 3033 16697
intro 16698
dne 16699
mp 16677 3033 16700
intro 16701
gen 16702
mp 1466 14881 16703
intro 16704
dne 16705
mp 1506 3033 16706
intro 16707
= 5 5
imp 206 16709
+ 59 17
= 16711 17
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
imp 201 16716
imp 16717 89
imp 710 16718
imp 16719 89
imp 16710 16720
imp 16721 89
spec 1504 5 3033
intro 5943
mp 16710 3033 16724
mp 16719 16725 14944
intro 16726
mp 16722 16723 16727
intro 16728
mp 1506 3033 16729
intro 16730
mp 207 16708 16731
intro 16732
dne 16733
gen 16734
gen 16735
mp 1508 16674 16736
intro 16737
mp 1473 3033 14977
mp 1085 3033 14971
spec 1476 5 3033
mp 1460 3033 14336
intro 16742
dne 16743
mp 1458 16741 16744
intro 16745
mp 1478 16740 16746
intro 16747
intro 16748
mp 1482 16739 16749
intro 16750
intro 16751
gen 16752
gen 16753
gen 16754
gen 16755
mp 1490 16738 16756
intro 16757
spec 1013 1 3033
mp 710 16759 3033
imp 14110 89
all 16761
imp 16762 89
imp 14123 89
all 16764
imp 16765 89
subst 908 5 208 3033 5943
+ 14681 5
= 16768 142
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 3441 16773
imp 16774 89
imp 16775 89
all 16776
spec 487 1 3033
spec 486 17 16778
+ 3808 1
= 16780 255
imp 16781 89
imp 13752 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
= 7 256
imp 16791 89
all 16792
imp 16793 89
+ 261 1
= 16795 500
imp 16796 89
imp 16794 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
spec 16803 1 3033
imp 280 16770
imp 16807 89
spec 16785 5 3033
mp 280 3033 3033
mp 16769 16810 3033
intro 16811
mp 16808 16809 16812
intro 16813
mp 16787 16806 16814
intro 16815
mp 16805 3033 16816
intro 16817
gen 16818
mp 16771 3033 16819
intro 16820
dne 16821
intro 16822
mp 16772 3033 3033
intro 16824
intro 16825
mp 16774 3033 16826
intro 16827
dne 16828
mp 16772 16823 16829
intro 16830
mp 3441 3033 3033
intro 16832
intro 16833
mp 16774 3033 16834
intro 16835
dne 16836
mp 3441 16831 16837
intro 16838
mp 16775 16839 3033
mp 16790 3033 16840
intro 16841
gen 16842
mp 16777 16779 16843
intro 16844
dne 16845
subst 16766 208 5 16767 16846
mp 16763 3033 16847
intro 16848
gen 16849
mp 211 16760 16850
intro 16851
dne 16852
intro 16853
gen 16854
gen 16855
mp 1470 16758 16856
intro 16857
mp 102 3033 13401
spec 92 1 3033
mp 92 3033 16860
gen 6268
mp 1449 16861 16862
intro 16863
mp 1452 16859 16864
intro 16865
gen 16866
mp 1456 16858 16867
intro 16868
spec 229 1 3033
spec 228 0 16870
mp 1444 16871 3033
mp 112 16872 3477
intro 16873
gen 16874
mp 1446 16869 16875
intro 16876
intro 13114
intro 16878
gen 16879
intro 16880
gen 16881
gen 16882
mp 1441 16877 16883
intro 16884
imp 7601 700
imp 15090 16886
spec 746 1 3033
spec 745 127 16888
spec 16887 17 16889
mp 606 16890 3033
mp 1617 16891 3033
mp 399 9249 16892
mp 668 16893 3033
intro 16894
intro 16895
gen 16896
intro 16897
intro 16898
gen 16899
gen 16900
gen 16901
mp 1436 16885 16902
intro 16903
= 11218 1389
imp 16905 89
all 16906
imp 16907 89
+ 1394 253
= 17 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16908 16914
imp 16915 89
imp 16916 89
imp 1386 16917
imp 16918 89
imp 16919 89
imp 386 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 2217 2203
imp 16929 89
imp 16930 89
imp 386 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 2314 119
imp 16939 16940
= 254 6621
imp 16942 89
all 16943
imp 16944 89
+ 6626 142
= 17 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
imp 16953 89
imp 6618 16954
imp 16955 89
imp 16956 89
imp 386 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 6646 119
imp 16965 16966
all 16967
imp 11093 119
imp 6669 16969
all 16970
all 16971
spec 654 127 3033
spec 16972 183 16973
spec 16968 1 16974
spec 16941 6 16975
mp 1414 16976 3033
imp 2217 6808
imp 16978 89
imp 16979 89
imp 386 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 3099 16988
imp 6909 16989
imp 505 3119
all 16991
all 16992
imp 16993 1357
imp 16994 89
imp 16995 89
imp 386 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 403 17004
imp 3633 17005
all 17006
spec 1372 127 3033
spec 17007 17 17008
spec 16990 5 17009
mp 649 17010 3033
mp 609 17011 3033
mp 16928 16977 17012
intro 17013
mp 1416 3033 17014
spec 16941 5 16975
mp 1414 17016 3033
imp 6591 2314
imp 6909 17018
imp 16993 539
imp 17020 89
imp 17021 89
imp 386 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 423 17030
imp 3633 17031
all 17032
spec 1343 127 3033
spec 17033 17 17034
spec 17019 5 17035
mp 649 17036 3033
mp 611 17037 3033
mp 6578 17017 17038
intro 17039
mp 1417 17015 17040
intro 17041
intro 17042
intro 17043
gen 17044
gen 17045
gen 17046
gen 17047
mp 1426 16904 17048
intro 17049
imp 550 89
all 17051
imp 17052 89
imp 1376 17053
all 17054
imp 468 89
all 17056
imp 17057 89
ind 1376
spec 17056 0 3033
spec 977 1 3033
mp 977 17060 17061
intro 17062
mp 17058 17059 17063
imp 1414 89
all 17065
imp 17066 89
spec 17065 1 3033
imp 611 1414
imp 598 17069
imp 505 2133
all 17071
all 17072
imp 17073 539
imp 17074 89
imp 17075 89
imp 386 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 957 17084
imp 6510 17085
all 17086
spec 1343 17 3033
spec 17087 5 17088
spec 17070 1 17089
mp 1336 17090 3033
mp 1339 17091 3033
mp 550 17068 17092
intro 17093
mp 17067 3033 17094
intro 17095
spec 17065 208 3033
= 800 1389
imp 17098 89
all 17099
imp 17100 89
+ 1394 276
= 17 17102
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 17101 17107
imp 17108 89
imp 17109 89
imp 1386 17110
imp 17111 89
imp 17112 89
imp 386 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 609 17121
imp 598 17122
imp 17073 1357
imp 17124 89
imp 17125 89
imp 386 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 955 17134
imp 6510 17135
all 17136
spec 1372 17 3033
spec 17137 5 17138
spec 17123 1 17139
mp 1336 17140 3033
mp 1338 17141 3033
mp 1368 17097 17142
intro 17143
mp 17067 3033 17144
intro 17145
mp 1339 17096 17146
intro 17147
dne 17148
mp 17067 3033 17149
intro 17150
gen 17151
mp 1375 3033 17152
intro 17153
dne 17154
intro 17155
gen 17156
mp 17055 17064 17157
gen 17158
mp 1378 17050 17159
intro 17160
+ 1387 1
= 17162 2189
imp 17163 89
all 17164
imp 17165 89
+ 2194 256
= 17 17167
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
imp 17166 17172
imp 17173 89
imp 17174 89
imp 2217 17175
imp 17176 89
imp 17177 89
imp 386 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
= 7 1047
imp 17187 89
all 17188
imp 17189 89
* 1 1047
+ 17191 5
= 500 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17190 17197
imp 17198 89
imp 17199 322
imp 2183 17200
all 17201
all 17202
imp 17203 89
imp 17174 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 1169 322
imp 6615 17212
all 17213
all 17214
imp 17215 89
imp 6634 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
= 555 1257
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 1255 17229
imp 17230 89
imp 17231 322
imp 1249 17232
all 17233
all 17234
imp 17235 89
imp 1245 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
all 17244
all 17245
spec 1280 5 3033
spec 17246 1 17247
spec 1278 276 17248
spec 17224 183 17249
+ 2187 1
= 17251 6621
imp 17252 89
all 17253
imp 17254 89
+ 6626 501
= 17 17256
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 17255 17261
imp 17262 89
imp 17263 89
imp 6618 17264
imp 17265 89
imp 17266 89
imp 386 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
+ 6619 1
= 17276 11423
imp 17277 89
all 17278
imp 17279 89
+ 11428 1379
= 17 17281
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 17280 17286
imp 17287 89
imp 17288 89
imp 11420 17289
imp 17290 89
imp 17291 89
imp 386 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 3206 17174
= 2824 2189
imp 17302 89
all 17303
imp 17304 89
+ 2194 255
= 17 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 17305 17311
imp 17312 89
imp 11640 17313
imp 17314 89
imp 17301 17315
imp 17316 89
= 127 379
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 377 17322
imp 17323 89
= 255 315
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 313 17329
imp 17330 89
= 255 414
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 412 17336
imp 17337 89
imp 3112 17338
= 255 428
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 427 17344
imp 17345 89
imp 3114 17346
imp 17347 89
imp 17339 17348
imp 17349 89
imp 17331 17350
imp 6615 17351
all 17352
all 17353
= 127 17256
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 17255 17359
imp 17360 89
imp 17361 89
imp 17354 17362
imp 17363 89
imp 17364 89
imp 17324 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
spec 17298 5 3033
spec 17368 1 3033
s 5909
= 371 17373
imp 17374 89
all 17375
imp 17376 89
* 1 17373
+ 17378 0
= 142 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17377 17384
imp 17385 89
= 371 501
imp 17387 89
all 17388
imp 17389 89
= 371 1379
imp 17391 89
all 17392
imp 17393 89
* 51 142
s 17395
= 7 17396
imp 17397 89
all 17398
imp 17399 89
* 1 17396
+ 17401 5
= 255 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
imp 17400 17407
imp 17408 89
s 5908
= 7 17410
imp 17411 89
all 17412
imp 17413 89
* 1 17410
+ 17415 5
= 127 17416
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 17414 17421
imp 17422 89
imp 17409 17423
imp 17394 17424
spec 17202 0 3033
spec 17425 0 17426
spec 475 255 3033
mp 17390 17427 17428
mp 17386 17429 3033
mp 386 3033 17430
= 5 391
imp 17432 89
* 406 255
s 17434
= 405 17435
imp 17436 89
all 17437
imp 17438 89
* 1 17435
+ 17440 6
= 500 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
= 11190 2179
imp 17449 89
all 17450
imp 17451 89
= 800 3227
imp 17453 89
all 17454
imp 17455 89
* 799 500
s 17457
= 7 17458
imp 17459 89
all 17460
imp 17461 89
* 1 17458
+ 17463 5
= 391 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 17462 17469
imp 17470 89
* 799 142
s 17472
= 7 17473
imp 17474 89
all 17475
imp 17476 89
* 1 17473
+ 17478 5
= 255 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17477 17484
imp 17485 89
imp 17471 17486
imp 17456 17487
imp 1264 17199
imp 11417 17489
all 17490
spec 17491 6 3033
spec 17488 208 17492
= 800 6
imp 17494 89
all 17495
imp 17496 89
imp 3469 17497
spec 190 6 3033
spec 17498 391 17499
mp 2075 17500 3033
mp 17452 17493 17501
imp 2126 17448
= 7 17435
imp 17504 89
all 17505
imp 17506 89
+ 17440 5
= 500 17508
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 17507 17513
imp 17514 89
imp 2128 17515
imp 17516 89
imp 17503 17517
* 276 500
s 17519
= 7 17520
imp 17521 89
all 17522
imp 17523 89
* 1 17520
+ 17525 5
= 391 17526
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
imp 17524 17531
imp 17532 89
imp 3110 607
all 17534
= 405 17458
imp 17536 89
all 17537
imp 17538 89
+ 17463 6
= 391 17540
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 17539 17545
imp 17546 89
imp 17535 17547
imp 17535 89
imp 17549 17471
imp 17550 89
imp 17548 17551
imp 17552 89
imp 17533 17553
imp 14473 17554
* 406 391
s 17556
= 405 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 6
= 506 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
imp 3216 17570
= 7 17557
imp 17572 89
all 17573
imp 17574 89
+ 17562 5
= 506 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 17575 17581
imp 17582 89
imp 3218 17583
imp 17584 89
imp 17571 17585
imp 17586 89
imp 1264 17587
imp 3106 17588
all 17589
spec 17590 5 3033
spec 17555 1 17591
mp 2075 17592 3033
all 17491
imp 11538 1297
all 17595
all 17596
= 444 3227
imp 17598 89
all 17599
imp 17600 89
imp 363 17533
imp 17601 17602
imp 17597 17603
s 2916
= 184 17605
imp 17606 89
all 17607
imp 17608 89
* 183 555
s 17610
= 7 17611
imp 17612 89
all 17613
imp 17614 89
* 1 17611
+ 17616 5
= 1916 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17615 17622
imp 17623 89
imp 17624 1264
imp 17609 17625
all 17626
all 17627
imp 17199 1264
imp 11417 17629
imp 17628 17630
all 17631
* 183 1916
s 17633
= 7 17634
imp 17635 89
all 17636
imp 17637 89
* 1 17634
+ 17639 5
= 2076 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17638 17645
imp 17646 89
imp 17647 1296
imp 1154 17648
all 17649
all 17650
imp 1169 1296
imp 1304 17652
imp 17651 17653
all 17654
all 17655
* 183 2076
s 17657
= 7 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 5
= 2916 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
= 1916 1162
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 1160 17676
imp 17677 89
imp 17671 17678
imp 1154 17679
all 17680
all 17681
= 506 1210
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 1208 17687
imp 17688 89
imp 17689 17624
imp 1304 17690
imp 17682 17691
all 17692
all 17693
all 17694
* 183 2916
s 17696
= 7 17697
imp 17698 89
all 17699
imp 17700 89
* 1 17697
+ 17702 5
= 2989 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17701 17708
imp 17709 89
imp 17710 1169
imp 1154 17711
all 17712
all 17713
imp 1311 17647
imp 1304 17715
imp 17714 17716
all 17717
all 17718
all 17719
all 17720
= 4132 1289
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 1287 17726
imp 17727 89
imp 17728 1169
imp 1154 17729
all 17730
all 17731
= 2916 1162
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 1160 17737
imp 17738 89
imp 1311 17739
imp 1304 17740
imp 17732 17741
all 17742
all 17743
all 17744
all 17745
all 17746
spec 1320 255 3033
spec 17747 142 17748
spec 17721 127 17749
spec 17695 17 17750
spec 17656 1379 17751
spec 17632 5 17752
spec 17604 1 17753
mp 17594 17754 3033
mp 2183 17755 3033
mp 322 17756 3033
mp 17199 17593 17757
mp 17503 3033 3033
intro 17759
intro 17760
mp 17518 17758 17761
intro 17762
dne 17763
mp 2126 17764 3033
mp 17448 17502 17765
intro 17766
mp 2127 3033 17767
spec 17488 1 17492
mp 17452 17769 17501
mp 17516 3033 3033
intro 17771
intro 17772
mp 17518 17758 17773
intro 17774
dne 17775
mp 2128 17776 3033
mp 17515 17770 17777
intro 17778
mp 2129 17768 17779
intro 17780
intro 17781
= 25 506
imp 17783 89
all 17784
imp 17785 89
imp 1703 3469
imp 136 17787
spec 225 5 3033
spec 17788 391 17789
spec 6028 391 6029
mp 2183 17791 3033
mp 17786 17790 17792
mp 17433 17793 3033
mp 2075 17782 17794
mp 2132 3033 17795
intro 17796
imp 3110 1427
all 17798
* 404 142
s 17800
= 11190 17801
imp 17802 89
all 17803
imp 17804 89
* 1 17801
+ 17806 183
= 255 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17805 17812
imp 17813 89
imp 17799 17814
imp 17799 89
= 184 17801
imp 17817 89
all 17818
imp 17819 89
+ 17806 17
= 255 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17820 17826
imp 17827 89
imp 17816 17828
imp 17829 89
imp 17815 17830
imp 17831 89
subst 908 5 391 3033 5943
imp 2124 400
imp 3110 17834
all 17835
* 11542 142
s 17837
= 405 17838
imp 17839 89
all 17840
imp 17841 89
* 1 17838
+ 17843 6
= 255 17844
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
imp 17842 17849
imp 17850 89
imp 17836 17851
imp 17836 89
= 7 17838
imp 17854 89
all 17855
imp 17856 89
+ 17843 5
= 255 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 17857 17863
imp 17864 89
imp 17853 17865
imp 17866 89
imp 17852 17867
imp 17868 89
* 2179 127
s 17870
= 7 17871
imp 17872 89
all 17873
imp 17874 89
* 1 17871
+ 17876 5
= 142 17877
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 17875 17882
imp 17883 89
= 4072 17871
imp 17885 89
all 17886
imp 17887 89
+ 17876 391
= 142 17889
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 17888 17894
imp 17895 89
+ 2179 1
* 3227 142
s 17898
= 17897 17899
imp 17900 89
all 17901
imp 17902 89
* 1 17899
+ 17904 506
= 255 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17903 17910
imp 17911 89
= 7 17899
imp 17913 89
all 17914
imp 17915 89
+ 17904 5
= 255 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 17916 17922
imp 17923 89
imp 17924 14781
imp 17912 17925
* 3329 255
s 17927
= 184 17928
imp 17929 89
all 17930
imp 17931 89
* 1 17928
+ 17933 17
= 500 17934
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 17932 17939
imp 17940 89
= 7 17928
imp 17942 89
all 17943
imp 17944 89
+ 17933 5
= 500 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17945 17951
imp 17952 89
imp 17953 119
imp 17941 17954
all 17955
= 184 17520
imp 17957 89
all 17958
imp 17959 89
+ 17525 17
= 391 17961
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
imp 17960 17966
imp 17967 89
imp 17533 119
imp 17968 17969
all 17970
all 17971
= 506 344
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 342 17977
imp 17978 89
= 506 356
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
imp 355 17984
imp 17985 89
imp 17986 119
imp 17979 17987
all 17988
all 17989
all 17990
spec 369 127 3033
spec 17991 17 17992
spec 17972 391 17993
spec 17956 500 17994
spec 17926 1 17995
* 2179 255
s 17997
= 4072 17998
imp 17999 89
all 18000
imp 18001 89
* 1 17998
+ 18003 391
= 500 18004
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 18002 18009
imp 18010 89
= 17897 2179
imp 18012 89
all 18013
imp 18014 89
+ 3227 1
= 18016 3227
imp 18017 89
all 18018
imp 18019 89
* 3227 500
s 18021
= 7 18022
imp 18023 89
all 18024
imp 18025 89
* 1 18022
+ 18027 5
= 391 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18026 18033
imp 18034 89
imp 18035 17924
imp 18020 18036
spec 17491 391 3033
spec 18037 500 18038
spec 107 1379 3033
mp 18015 18039 18040
mp 18011 18041 3033
mp 17896 17996 18042
= 184 1087
imp 18044 89
all 18045
imp 18046 89
* 1 1087
+ 18048 17
= 255 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 18047 18054
imp 18055 89
subst 18056 5 391 3033 3033
mp 17884 18043 18057
subst 17869 500 1 18058 3033
subst 17832 391 5 17833 18059
mp 2132 3033 18060
intro 18061
mp 17433 17797 18062
intro 18063
dne 18064
intro 18065
intro 18066
gen 18067
gen 18068
mp 2217 3033 18069
mp 17174 18070 3033
intro 18071
mp 17177 17431 18072
intro 18073
mp 17180 17372 18074
intro 18075
mp 17370 17371 18076
intro 18077
intro 18078
mp 17301 3033 6260
mp 3206 3033 3033
intro 18081
dne 18082
intro 18083
mp 17314 18080 18084
intro 18085
mp 17317 18079 18086
intro 18087
mp 17203 3033 3033
intro 18089
intro 18090
mp 17205 3033 18091
intro 18092
dne 18093
mp 17203 18088 18094
intro 18095
mp 17174 3033 3033
intro 18097
intro 18098
mp 17205 3033 18099
intro 18100
dne 18101
mp 17174 18096 18102
intro 18103
mp 17206 18104 3033
mp 17300 3033 18105
intro 18106
gen 18107
mp 17208 3033 18108
intro 18109
dne 18110
mp 17275 3033 18111
intro 18112
gen 18113
mp 17211 17250 18114
intro 18115
dne 18116
intro 18117
mp 1245 3033 3033
intro 18119
intro 18120
mp 1326 3033 18121
intro 18122
dne 18123
mp 1245 18118 18124
intro 18125
mp 1324 3033 3033
intro 18127
intro 18128
mp 1326 3033 18129
intro 18130
dne 18131
mp 1324 18126 18132
intro 18133
mp 1327 3033 3033
intro 18135
intro 18136
mp 1329 3033 18137
intro 18138
dne 18139
mp 1327 18134 18140
intro 18141
mp 386 3033 3033
intro 18143
intro 18144
mp 1329 3033 18145
intro 18146
dne 18147
mp 386 18142 18148
intro 18149
mp 1330 18150 3033
mp 17186 3033 18151
intro 18152
gen 18153
mp 1332 3033 18154
intro 18155
dne 18156
mp 16928 3033 18157
intro 18158
gen 18159
mp 1335 3033 18160
intro 18161
dne 18162
intro 18163
intro 18164
gen 18165
gen 18166
gen 18167
mp 1373 17161 18168
intro 18169
imp 17313 89
imp 2217 18171
imp 18172 89
imp 18173 89
imp 386 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 17313 17204
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
all 18188
spec 17224 17 17249
= 2856 6621
imp 18191 89
all 18192
imp 18193 89
+ 6626 500
= 17 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18194 18200
imp 18201 89
imp 18202 89
imp 6618 18203
imp 18204 89
imp 18205 89
imp 386 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
= 4072 11423
imp 18215 89
all 18216
imp 18217 89
+ 11428 391
= 17 18219
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 18218 18224
imp 18225 89
imp 18226 89
imp 11420 18227
imp 18228 89
imp 18229 89
imp 386 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
= 127 18195
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
imp 18194 18243
imp 18244 89
imp 18245 89
imp 17354 18246
imp 18247 89
imp 18248 89
imp 17324 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
spec 18236 5 3033
spec 18252 1 3033
mp 17313 18070 3033
intro 18257
mp 18173 17431 18258
intro 18259
mp 18176 18256 18260
intro 18261
mp 18254 18255 18262
intro 18263
intro 18264
mp 17301 3033 18084
mp 17314 18266 6260
intro 18267
mp 17317 18265 18268
intro 18269
mp 18183 3033 18091
intro 18271
dne 18272
mp 17203 18270 18273
intro 18274
mp 17313 3033 3033
intro 18276
intro 18277
mp 18183 3033 18278
intro 18279
dne 18280
mp 17313 18275 18281
intro 18282
mp 18184 18283 3033
mp 18238 3033 18284
intro 18285
gen 18286
mp 18186 3033 18287
intro 18288
dne 18289
mp 18214 3033 18290
intro 18291
gen 18292
mp 18189 18190 18293
intro 18294
dne 18295
intro 18296
mp 1245 18297 18124
intro 18298
mp 1324 18299 18132
intro 18300
mp 1327 18301 18140
intro 18302
mp 386 18303 18148
intro 18304
mp 1330 18305 3033
mp 18182 3033 18306
intro 18307
gen 18308
mp 1332 3033 18309
intro 18310
dne 18311
mp 6578 3033 18312
intro 18313
gen 18314
mp 1335 3033 18315
intro 18316
dne 18317
intro 18318
intro 18319
gen 18320
gen 18321
gen 18322
mp 1344 18170 18323
intro 18324
* 276 391
s 18326
= 7 18327
imp 18328 89
all 18329
imp 18330 89
* 1 18327
+ 18332 5
= 506 18333
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 18331 18338
imp 18339 89
imp 18340 89
all 18341
imp 1296 89
all 18343
imp 18344 89
= 1916 315
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 313 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
all 18355
spec 498 500 3033
spec 18356 255 18357
spec 18345 5 18358
= 184 18327
imp 18360 89
all 18361
imp 18362 89
+ 18332 17
= 506 18364
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18363 18369
imp 18370 89
* 253 506
s 18372
= 7 18373
imp 18374 89
all 18375
imp 18376 89
* 1 18373
+ 18378 5
= 555 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18377 18384
imp 18385 89
= 184 1050
imp 18387 89
all 18388
imp 18389 89
* 1 1050
+ 18391 17
= 500 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18390 18397
imp 18398 89
= 7 1050
imp 18400 89
all 18401
imp 18402 89
+ 18391 5
= 500 18404
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
imp 18403 18409
imp 18410 89
* 253 500
s 18412
= 184 18413
imp 18414 89
all 18415
imp 18416 89
* 1 18413
+ 18418 17
= 391 18419
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 18417 18424
imp 18425 89
= 7 18413
imp 18427 89
all 18428
imp 18429 89
+ 18418 5
= 391 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18430 18436
imp 18437 89
imp 18438 119
imp 18426 18439
s 7779
= 184 18441
imp 18442 89
all 18443
imp 18444 89
* 1 18441
+ 18446 17
= 506 18447
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 18445 18452
imp 18453 89
= 7 18441
imp 18455 89
all 18456
imp 18457 89
+ 18446 5
= 506 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18458 18464
imp 18465 89
imp 18466 119
imp 18454 18467
all 18468
* 276 506
s 18470
= 184 18471
imp 18472 89
all 18473
imp 18474 89
* 1 18471
+ 18476 17
= 555 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 18475 18482
imp 18483 89
= 7 18471
imp 18485 89
all 18486
imp 18487 89
+ 18476 5
= 555 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 18488 18494
imp 18495 89
imp 18496 119
imp 18484 18497
all 18498
all 18499
= 1916 344
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
imp 342 18505
imp 18506 89
= 1916 356
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 355 18512
imp 18513 89
imp 18514 119
imp 18507 18515
all 18516
all 18517
all 18518
spec 369 255 3033
spec 18519 142 18520
spec 18500 17 18521
spec 18469 1 18522
spec 18440 5 18523
= 444 142
imp 18525 89
all 18526
imp 18527 89
= 254 255
imp 18529 89
all 18530
imp 18531 89
imp 18386 18438
imp 18532 18533
imp 1249 17625
all 18535
spec 18536 17 3033
spec 18534 1 18537
mp 18528 18538 3033
mp 18340 18539 3033
mp 18411 18524 18540
mp 18399 18541 3033
subst 18386 1 5 18542 3033
mp 18371 3033 18543
intro 18544
gen 18545
mp 18342 18359 18546
intro 18547
dne 18548
intro 18549
intro 18550
intro 18551
gen 18552
gen 18553
gen 18554
gen 18555
gen 18556
gen 18557
gen 18558
mp 1321 18325 18559
intro 18560
imp 1038 668
imp 710 18562
all 18563
+ 255 17
+ 18565 1
= 18566 5
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18564 18571
imp 18572 89
imp 18573 89
imp 710 18574
imp 18575 89
imp 18576 89
all 18577
+ 8112 1
= 18579 5
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 1001 18584
imp 18585 89
imp 18586 89
imp 710 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
spec 1011 128 3033
spec 18592 5 18593
imp 1296 322
imp 554 18595
all 18596
all 18597
imp 18598 89
imp 637 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 1264 1217
imp 1249 18608
all 18609
all 18610
imp 18611 89
all 18612
= 8 255
imp 18614 89
all 18615
imp 18616 89
imp 18617 668
imp 710 18618
all 18619
imp 1296 1217
imp 554 18621
all 18622
all 18623
imp 18624 89
all 18625
imp 18626 89
imp 11211 18627
imp 18620 18628
imp 710 18629
= 16027 5
imp 18631 89
all 18632
imp 18633 89
imp 17624 1217
imp 1154 18635
all 18636
all 18637
imp 18638 89
all 18639
imp 18640 89
imp 18634 18641
imp 1001 18642
imp 710 18643
all 18644
= 16082 5
imp 18646 89
all 18647
imp 18648 89
= 2076 1162
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 1160 18654
imp 18655 89
imp 18656 1217
imp 1154 18657
all 18658
all 18659
imp 18660 89
all 18661
imp 18662 89
imp 18649 18663
imp 1001 18664
imp 710 18665
all 18666
all 18667
spec 1230 142 3033
spec 18668 127 18669
spec 18645 17 18670
spec 18630 1 18671
mp 710 18672 3033
mp 18564 18673 3033
= 8731 18565
imp 18675 89
all 18676
imp 18677 89
= 8743 8112
imp 18679 89
all 18680
imp 18681 89
imp 18583 11211
imp 18682 18683
= 16027 17
imp 18685 89
all 18686
imp 18687 89
imp 123 18634
imp 18688 18689
all 18690
spec 140 142 3033
spec 18691 8802 18692
spec 18684 1 18693
= 8802 8802
spec 18676 5 3033
refl 8802
law 18697
mp 18695 18696 18698
intro 18699
mp 18678 18694 18700
mp 18570 18701 3033
mp 16378 18674 18702
imp 17624 322
imp 2075 18704
all 18705
all 18706
imp 18707 89
imp 7147 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
* 256 127
s 18717
= 254 18718
imp 18719 89
all 18720
imp 18721 89
* 1 18718
+ 18723 142
= 5 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18722 18729
imp 18730 89
= 142 17192
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 17190 18736
imp 18737 89
= 127 17192
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 17190 18743
imp 18744 89
imp 18738 18745
imp 554 18746
all 18747
all 18748
imp 18749 89
imp 18731 18750
imp 18751 89
imp 18752 89
all 18753
imp 18617 399
imp 710 18755
all 18756
imp 14657 606
imp 710 18758
all 18759
* 501 142
s 18761
= 184 18762
imp 18763 89
all 18764
imp 18765 89
* 1 18762
+ 18767 17
= 5 18768
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 18766 18773
imp 18774 89
= 255 1162
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 1160 18780
imp 18781 89
imp 18782 1176
imp 2075 18783
all 18784
all 18785
imp 18786 89
imp 18775 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 998 18792
imp 18760 18793
imp 1140 18794
imp 998 602
imp 710 18796
all 18797
= 5 18392
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18390 18803
imp 18804 89
= 500 1257
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
imp 1255 18810
imp 18811 89
= 127 1257
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
imp 1255 18817
imp 18818 89
imp 18812 18819
imp 1154 18820
all 18821
all 18822
imp 18823 89
imp 18805 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 1038 18829
imp 18798 18830
imp 1034 18831
all 18832
spec 1192 1 3033
spec 1191 5 18834
spec 18833 127 18835
spec 18795 17 18836
mp 841 18837 3033
mp 18757 18838 3033
= 18579 17
imp 18840 89
all 18841
imp 18842 89
= 128 8112
imp 18844 89
all 18845
imp 18846 89
= 143 8115
imp 18848 89
all 18849
imp 18850 89
+ 8115 1
= 18852 5
imp 18853 89
all 18854
imp 18855 89
imp 18856 1202
imp 18851 18857
imp 123 16378
imp 16307 18859
all 18860
spec 140 17 3033
spec 18861 18565 18862
spec 18858 5 18863
+ 17 255
= 18865 18565
spec 18845 255 3033
spec 7082 255 7083
mp 18866 18867 18868
intro 18869
mp 18847 18864 18870
mp 18843 18871 3033
mp 132 18839 18872
imp 17647 322
imp 3066 18874
all 18875
all 18876
imp 18877 89
imp 7183 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
spec 18884 1 3033
imp 1296 18745
imp 554 18888
all 18889
all 18890
imp 18891 89
imp 18731 18892
imp 18893 89
spec 18711 17 3033
mp 18731 3033 3033
= 255 17526
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 17524 18901
imp 18902 89
= 142 17526
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
imp 17524 18908
imp 18909 89
imp 18903 18910
imp 14448 18911
= 255 1257
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
imp 1255 18917
imp 18918 89
imp 18812 18919
imp 3066 18920
all 18921
spec 18922 5 3033
spec 18912 1 18923
mp 554 18924 3033
* 276 555
s 18926
= 7 18927
imp 18928 89
all 18929
imp 18930 89
* 1 18927
+ 18932 5
= 1916 18933
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 18931 18938
imp 18939 89
imp 18940 18903
imp 14448 18941
imp 17647 18812
imp 3066 18943
all 18944
spec 18945 5 3033
spec 18942 1 18946
mp 554 18947 3033
mp 1296 18948 3033
mp 18738 18925 18949
intro 18950
intro 18951
gen 18952
gen 18953
mp 18891 18896 18954
intro 18955
mp 18894 18895 18956
intro 18957
mp 18713 18887 18958
intro 18959
intro 18960
mp 18749 3033 3033
intro 18962
intro 18963
mp 18751 3033 18964
intro 18965
dne 18966
mp 18749 18961 18967
intro 18968
intro 18896
intro 18970
mp 18751 3033 18971
intro 18972
dne 18973
mp 18731 18969 18974
intro 18975
mp 18752 18976 3033
mp 18886 3033 18977
intro 18978
gen 18979
mp 18754 18873 18980
intro 18981
dne 18982
mp 18716 3033 18983
intro 18984
gen 18985
mp 18613 18703 18986
intro 18987
dne 18988
intro 18989
mp 18570 3033 3033
intro 18991
intro 18992
mp 18572 3033 18993
intro 18994
dne 18995
mp 18570 18990 18996
intro 18997
mp 18564 3033 3033
intro 18999
intro 19000
mp 18572 3033 19001
intro 19002
dne 19003
mp 18564 18998 19004
intro 19005
mp 18573 3033 3033
intro 19007
intro 19008
mp 18575 3033 19009
intro 19010
dne 19011
mp 18573 19006 19012
intro 19013
mp 710 3033 3033
intro 19015
intro 19016
mp 18575 3033 19017
intro 19018
dne 19019
mp 710 19014 19020
intro 19021
mp 18576 19022 3033
mp 18607 3033 19023
intro 19024
gen 19025
mp 18578 18594 19026
intro 19027
dne 19028
gen 19029
gen 19030
gen 19031
gen 19032
mp 1281 18561 19033
intro 19034
imp 1264 18745
imp 1745 19036
all 19037
all 19038
imp 19039 89
all 19040
imp 19041 89
imp 998 19042
all 19043
spec 19043 5 3033
mp 13633 19045 13659
intro 19046
= 184 253
imp 19048 89
all 19049
imp 19050 89
imp 19051 19036
all 19052
all 19053
imp 19054 89
all 19055
imp 19056 89
imp 1085 19057
imp 19043 19058
all 19059
= 2 17
imp 19061 89
all 19062
imp 19063 89
imp 390 1218
all 19065
all 19066
imp 19067 89
all 19068
imp 19069 89
imp 19064 19070
ind 19043
= 0 315
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
imp 313 19077
imp 19078 89
imp 17199 19079
imp 390 19080
all 19081
all 19082
spec 19068 0 3033
= 184 17
imp 19085 89
all 19086
imp 19087 89
spec 196 5 3033
= 444 0
imp 19090 89
all 19091
imp 19092 89
imp 112 3469
imp 19093 19094
= 254 17
imp 19096 89
all 19097
imp 19098 89
imp 123 14610
imp 19099 19100
all 19101
spec 140 6 3033
spec 19102 0 19103
spec 19095 5 19104
mp 390 19105 3033
spec 112 5 3033
mp 19064 19106 19107
mp 19088 19089 19108
intro 19109
dne 19110
intro 19111
intro 19112
gen 19113
gen 19114
mp 19083 19084 19115
intro 19116
intro 19117
mp 19071 19072 19118
mp 998 3033 3033
= 184 256
imp 19121 89
all 19122
imp 19123 89
imp 1296 1176
imp 19124 19125
all 19126
all 19127
imp 19128 89
all 19129
imp 19130 89
imp 17533 89
all 19132
imp 1264 89
all 19134
imp 19135 89
= 555 315
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 313 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
all 19146
spec 498 255 3033
spec 19147 142 19148
spec 19136 5 19149
imp 17624 18819
imp 505 19151
all 19152
all 19153
imp 19154 89
all 19155
imp 19156 89
= 184 7902
imp 19158 89
all 19159
imp 19160 89
* 1 7902
+ 19162 17
= 5 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19161 19168
imp 19169 89
imp 18919 18819
imp 1249 19171
all 19172
all 19173
imp 19174 89
imp 19170 19175
imp 19176 89
imp 19177 89
all 19178
imp 18617 953
imp 710 19180
all 19181
* 256 500
s 19183
= 184 19184
imp 19185 89
all 19186
imp 19187 89
* 1 19184
+ 19189 17
= 5 19190
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
imp 19188 19195
imp 19196 89
= 500 1289
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 1287 19202
imp 19203 89
= 127 1289
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 1287 19209
imp 19210 89
imp 19204 19211
imp 554 19212
all 19213
all 19214
imp 19215 89
imp 19197 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 18617 19221
imp 19182 19222
imp 13814 19223
imp 998 395
imp 710 19225
all 19226
= 5 18364
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
imp 18363 19232
imp 19233 89
= 391 17617
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 17615 19239
imp 19240 89
= 127 17617
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 17615 19246
imp 19247 89
imp 19241 19248
imp 1154 19249
all 19250
all 19251
imp 19252 89
imp 19234 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 14657 19258
imp 19227 19259
imp 3709 19260
all 19261
= 506 1162
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 1160 19267
imp 19268 89
imp 19269 1176
imp 1154 19270
all 19271
all 19272
imp 19273 89
imp 1150 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 998 19279
imp 1143 19280
imp 1140 19281
all 19282
all 19283
spec 1192 5 3033
spec 19284 127 19285
spec 19262 17 19286
spec 19224 1 19287
mp 1034 19288 3033
= 8 391
imp 19290 89
all 19291
imp 19292 89
imp 19293 953
imp 710 19294
spec 19295 1 3033
mp 710 19296 3033
= 143 500
imp 19298 89
all 19299
imp 19300 89
imp 16378 123
imp 13739 19302
spec 140 1 3033
spec 139 127 19304
spec 19303 255 19305
mp 1038 19306 3033
mp 19301 19307 3033
mp 14657 19297 19308
intro 19309
intro 19310
gen 19311
mp 1041 19289 19312
= 16027 142
imp 19314 89
all 19315
imp 19316 89
imp 18649 123
imp 17786 19318
spec 139 500 19304
spec 19319 127 19320
* 253 391
s 19322
= 7 19323
imp 19324 89
all 19325
imp 19326 89
* 1 19323
+ 19328 5
= 506 19329
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 19327 19334
imp 19335 89
= 8 506
imp 19337 89
all 19338
imp 19339 89
imp 19336 19340
= 8 555
imp 19342 89
all 19343
imp 19344 89
imp 1296 19345
all 19346
= 8 1916
imp 19348 89
all 19349
imp 19350 89
imp 18352 19351
all 19352
all 19353
spec 1197 500 3033
spec 19354 255 19355
spec 19347 17 19356
spec 19341 1 19357
mp 17533 19358 3033
mp 19293 19321 19359
mp 19317 19360 3033
mp 1038 19313 19361
imp 17647 19211
imp 1383 19363
all 19364
all 19365
imp 19366 89
all 19367
imp 19368 89
spec 19367 1 3033
= 5 255
imp 19371 89
= 444 391
imp 19373 89
all 19374
imp 19375 89
= 500 18489
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 18488 19381
imp 19382 89
= 142 18489
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
imp 18488 19388
imp 19389 89
imp 19383 19390
imp 19376 19391
= 255 17617
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 17615 19397
imp 19398 89
imp 19241 19399
imp 2075 19400
all 19401
spec 19402 5 3033
spec 19392 1 19403
mp 1249 19404 3033
* 276 1916
s 19406
= 7 19407
imp 19408 89
all 19409
imp 19410 89
* 1 19407
+ 19412 5
= 2076 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 19411 19418
imp 19419 89
imp 19420 19383
imp 19376 19421
imp 17671 19241
imp 2075 19423
all 19424
spec 19425 5 3033
spec 19422 1 19426
mp 1249 19427 3033
mp 17624 19428 3033
mp 18919 19405 19429
intro 19430
spec 17788 255 17789
spec 6028 255 6029
mp 505 19433 3033
mp 13744 19432 19434
mp 19372 19435 3033
mp 1249 19431 19436
mp 18819 3033 19437
intro 19438
* 6 506
s 19440
= 184 19441
imp 19442 89
all 19443
imp 19444 89
* 1 19441
+ 19446 17
= 142 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 19445 19452
imp 19453 89
subst 908 5 255 3033 5943
* 501 555
s 19456
= 7 19457
imp 19458 89
all 19459
imp 19460 89
* 1 19457
+ 19462 5
= 1916 19463
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 19461 19468
imp 19469 89
* 1379 506
s 19471
= 7 19472
imp 19473 89
all 19474
imp 19475 89
* 1 19472
+ 19477 5
= 142 19478
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 19476 19483
imp 19484 89
= 254 19457
imp 19486 89
all 19487
imp 19488 89
+ 19462 142
= 1916 19490
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 19489 19495
imp 19496 89
* 1379 1916
s 19498
= 2824 19499
imp 19500 89
all 19501
imp 19502 89
* 1 19499
+ 19504 255
= 2076 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19503 19510
imp 19511 89
= 7 19499
imp 19513 89
all 19514
imp 19515 89
+ 19504 5
= 2076 19517
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 19516 19522
imp 19523 89
imp 19524 4125
imp 19512 19525
* 2179 2076
s 19527
= 184 19528
imp 19529 89
all 19530
imp 19531 89
* 1 19528
+ 19533 17
= 2916 19534
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 19532 19539
imp 19540 89
= 7 19528
imp 19542 89
all 19543
imp 19544 89
+ 19533 5
= 2916 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19545 19551
imp 19552 89
imp 19553 119
imp 19541 19554
all 19555
* 276 2916
s 19557
= 184 19558
imp 19559 89
all 19560
imp 19561 89
* 1 19558
+ 19563 17
= 2989 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19562 19569
imp 19570 89
= 7 19558
imp 19572 89
all 19573
imp 19574 89
+ 19563 5
= 2989 19576
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 19575 19581
imp 19582 89
imp 19583 119
imp 19571 19584
all 19585
all 19586
= 4132 344
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
imp 342 19592
imp 19593 89
= 4132 356
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 355 19599
imp 19600 89
imp 19601 119
imp 19594 19602
all 19603
all 19604
all 19605
spec 369 555 3033
spec 19606 506 19607
spec 19587 255 19608
spec 19556 127 19609
spec 19526 1 19610
mp 19497 19611 3033
mp 19470 19612 3033
subst 19485 127 1 19613 3033
intro 19614
* 6 1916
s 19616
= 184 19617
imp 19618 89
all 19619
imp 19620 89
* 1 19617
+ 19622 17
= 2076 19623
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
imp 19621 19628
imp 19629 89
subst 3733 255 5 19455 3748
subst 19630 5 255 19631 3033
mp 19470 19615 19632
subst 19454 255 5 19455 19633
mp 18819 3033 19634
intro 19635
mp 19372 19439 19636
intro 19637
dne 19638
intro 19639
intro 19640
gen 19641
gen 19642
mp 19154 19370 19643
intro 19644
intro 19645
mp 19174 3033 3033
intro 19647
intro 19648
mp 19176 3033 19649
intro 19650
dne 19651
mp 19174 19646 19652
intro 19653
mp 19170 3033 3033
intro 19655
intro 19656
mp 19176 3033 19657
intro 19658
dne 19659
mp 19170 19654 19660
intro 19661
mp 19177 19662 3033
mp 19369 3033 19663
intro 19664
gen 19665
mp 19179 19362 19666
intro 19667
dne 19668
mp 19157 3033 19669
intro 19670
gen 19671
mp 19133 19150 19672
intro 19673
dne 19674
mp 19131 3033 19675
intro 19676
gen 19677
mp 19041 19120 19678
intro 19679
dne 19680
intro 19681
= 25 183
imp 19683 89
all 19684
imp 19685 89
imp 201 123
imp 19686 19687
spec 139 208 19304
spec 19688 17 19689
mp 117 19690 11323
mp 1085 19691 3033
mp 998 19682 19692
intro 19693
intro 19694
gen 19695
mp 19060 19119 19696
mp 19044 19047 19697
intro 19698
intro 19699
intro 19700
gen 19701
gen 19702
gen 19703
gen 19704
mp 1231 19035 19705
intro 19706
mp 319 3033 3033
intro 19708
intro 19709
mp 321 3033 19710
intro 19711
dne 19712
+ 5 314
= 19714 142
spec 13737 314 3033
* 5 338
+ 17 19717
= 19718 1
subst 7066 142 315 3033 7072
spec 7107 314 7108
subst 19719 315 142 19720 19721
mp 19715 19716 19722
intro 19723
mp 13739 3033 19724
intro 19725
gen 19726
mp 318 19713 19727
intro 19728
dne 19729
intro 19730
gen 19731
gen 19732
gen 19733
gen 19734
mp 1198 19707 19735
intro 19736
s 14731
* 19738 1
* 7902 17
s 19740
= 19739 19741
imp 19742 89
all 19743
imp 19744 89
imp 1654 19745
all 19746
imp 19747 89
all 19748
imp 219 602
imp 710 19750
all 19751
* 6 500
s 19753
* 19754 1
* 17520 17
s 19756
= 19755 19757
imp 19758 89
all 19759
imp 19760 89
imp 1085 19761
all 19762
imp 19763 89
all 19764
imp 19765 89
imp 19752 19766
imp 1034 19767
spec 1102 17 3033
spec 19768 5 19769
mp 1140 19770 3033
mp 1143 19771 3033
= 444 7902
imp 19773 89
all 19774
imp 19775 89
+ 19162 127
= 5 19777
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19776 19782
imp 19783 89
imp 1264 18819
imp 1249 19785
all 19786
all 19787
imp 19788 89
imp 19784 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
* 338 5
s 19795
* 337 255
+ 19797 17
* 19796 19798
+ 255 19799
= 19800 344
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 342 19805
imp 19806 89
* 19184 127
s 19808
* 19183 391
+ 19810 142
* 19809 19811
+ 391 19812
= 19813 1162
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 1160 19818
imp 19819 89
imp 1169 19820
imp 1154 19821
all 19822
all 19823
imp 19824 89
imp 19807 19825
imp 19826 89
s 323
* 308 142
+ 19829 5
* 19828 19830
+ 142 19831
spec 19792 19832 3033
= 25 337
imp 19834 89
all 19835
imp 19836 89
imp 136 6027
spec 190 5 3033
spec 19838 308 19839
= 143 337
imp 19841 89
all 19842
imp 19843 89
imp 16378 136
imp 14649 19845
= 143 17
imp 19847 89
all 19848
imp 19849 89
imp 123 1202
imp 19850 19851
all 19852
spec 140 5 3033
spec 19853 127 19854
spec 19846 308 19855
mp 13653 19856 3033
+ 17395 1
= 19858 337
imp 19859 89
all 19860
imp 19861 89
= 143 17395
imp 19863 89
all 19864
imp 19865 89
* 51 255
= 8731 19867
imp 19868 89
all 19869
imp 19870 89
+ 19867 1
= 19872 5
imp 19873 89
all 19874
imp 19875 89
imp 19876 16378
imp 19871 19877
= 8743 17
imp 19879 89
all 19880
imp 19881 89
imp 123 11211
imp 19882 19883
all 19884
spec 140 127 3033
spec 19885 5909 19886
spec 19878 308 19887
= 127 5909
spec 16398 5909 16399
= 1 17395
spec 56 127 3033
refl 5909
law 19893
subst 19891 5909 127 19892 19894
mp 19889 19890 19895
mp 19866 19888 19896
= 143 142
imp 19898 89
all 19899
imp 19900 89
= 19872 261
imp 19902 89
all 19903
imp 19904 89
imp 16378 19905
imp 14606 19906
= 371 256
imp 19908 89
all 19909
imp 19910 89
+ 5908 1
= 19912 572
imp 19913 89
all 19914
imp 19915 89
imp 123 19916
imp 19911 19917
all 19918
= 19912 163
imp 19920 89
all 19921
imp 19922 89
imp 123 19923
imp 1140 19924
all 19925
all 19926
spec 172 51 3033
spec 19927 183 19928
spec 19919 127 19929
spec 19907 127 19930
spec 475 17 3033
mp 14602 19931 19932
spec 107 127 3033
mp 19901 19933 19934
mp 19862 19897 19935
mp 19844 19857 19936
mp 19837 19840 19937
mp 342 3033 19938
* 1 19830
+ 19940 142
* 19941 309
+ 19942 5
= 19832 19943
spec 19802 19941 3033
s 1117
* 19946 19798
+ 255 19947
* 1 19798
+ 19949 255
* 19950 338
+ 19951 17
= 19948 19952
* 7902 1
s 19954
* 7901 500
+ 19956 5
* 19955 19957
+ 500 19958
* 1 19957
+ 19960 500
* 19961 7902
+ 19962 5
= 19959 19963
all 19964
* 19184 1
s 19966
* 19183 17
+ 19968 5
* 19967 19969
+ 17 19970
* 1 19969
+ 19972 17
* 19973 19184
+ 19974 5
= 19971 19975
all 19976
all 19977
spec 1115 308 3033
spec 19978 142 19979
spec 19965 5 19980
spec 19953 1 19981
mp 19944 19945 19982
intro 19983
mp 19804 19939 19984
intro 19985
mp 19807 3033 19986
* 1156 1
= 19988 19812
imp 19989 89
all 19990
imp 19991 89
* 18327 1
= 19993 5
imp 19994 89
all 19995
imp 19996 89
+ 506 5
= 19998 18364
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 18363 20003
imp 20004 89
imp 19997 20005
imp 18371 20006
+ 19956 127
* 19741 20008
= 184 18373
imp 20010 89
all 20011
imp 20012 89
+ 18378 17
= 555 20014
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20013 20019
imp 20020 89
* 18373 1
= 20022 5
imp 20023 89
all 20024
imp 20025 89
+ 555 5
= 20027 20014
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 20013 20032
imp 20033 89
imp 20026 20034
imp 20021 20035
all 20036
= 184 18927
imp 20038 89
all 20039
imp 20040 89
+ 18932 17
= 1916 20042
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20041 20047
imp 20048 89
* 18927 1
= 20050 5
imp 20051 89
all 20052
imp 20053 89
+ 1916 5
= 20055 20042
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 20041 20060
imp 20061 89
imp 20054 20062
imp 20049 20063
all 20064
all 20065
= 2076 344
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 342 20071
imp 20072 89
+ 2076 5
= 20074 344
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
imp 342 20079
imp 20080 89
imp 1121 20081
imp 20073 20082
all 20083
all 20084
all 20085
spec 1135 500 3033
spec 20086 255 20087
spec 20066 5 20088
spec 20037 1 20089
spec 20007 20009 20090
mp 1169 20091 3033
= 19988 19809
imp 20093 89
all 20094
imp 20095 89
* 501 391
s 20097
* 20098 142
s 20099
= 19993 20100
imp 20101 89
all 20102
imp 20103 89
* 20100 5
= 19993 20105
imp 20106 89
all 20107
imp 20108 89
imp 20104 20109
= 20022 17
imp 20111 89
all 20112
imp 20113 89
= 20022 69
imp 20115 89
all 20116
imp 20117 89
imp 20114 20118
all 20119
spec 993 19738 3033
spec 20120 19741 20121
spec 20110 20008 20122
* 6 391
s 20124
* 20125 1
= 20126 20100
imp 20127 89
all 20128
imp 20129 89
imp 10031 20130
spec 20131 5 3033
mp 1154 20132 3033
mp 20096 20123 20133
mp 19992 20092 20134
intro 20135
intro 20136
gen 20137
gen 20138
mp 19824 19987 20139
intro 20140
mp 19827 19833 20141
intro 20142
mp 19794 3033 20143
intro 20144
gen 20145
mp 19749 19772 20146
intro 20147
dne 20148
intro 20149
intro 20150
intro 20151
gen 20152
gen 20153
gen 20154
gen 20155
mp 1193 19737 20156
intro 20157
mp 342 3033 3033
intro 20159
intro 20160
mp 350 3033 20161
intro 20162
dne 20163
mp 342 3033 20164
mp 348 3033 3033
intro 20166
intro 20167
mp 350 3033 20168
intro 20169
dne 20170
+ 500 17
= 20172 19777
imp 20173 89
all 20174
imp 20175 89
= 19954 17
imp 20177 89
all 20178
+ 19189 142
= 8511 20180
imp 20181 89
all 20182
imp 20183 89
* 8 7902
+ 20185 127
= 20172 20186
spec 20182 8 3033
* 18 19184
+ 20189 142
= 7081 20190
* 5 7902
+ 20192 127
subst 4264 500 20193 3033 4472
* 17 19184
+ 20195 142
+ 20196 1
= 20197 20190
* 19184 5
= 1 20199
refl 19954
law 20201
subst 20200 19954 17 3033 20202
subst 1472 17 19954 20203 5463
+ 20196 20199
= 20205 1
* 1 3852
* 5 3852
+ 5467 127
+ 20208 20209
+ 5 20210
+ 3909 20211
+ 20207 20212
+ 1 20213
= 1 20190
= 20190 1
+ 20208 5467
+ 5 20217
+ 3909 20218
+ 20207 20219
+ 1 20220
+ 20221 127
* 5 3839
* 17 3839
+ 20224 15437
+ 17 20225
+ 5480 20226
+ 20223 20227
+ 5 20228
+ 20229 142
= 20230 1
+ 20220 127
+ 1 20232
+ 20228 142
+ 5 20234
= 20235 8
= 20234 1
+ 20219 127
+ 20207 20238
+ 20227 142
+ 20223 20240
+ 20223 1
= 20241 20242
= 20240 1
+ 20218 127
+ 3909 20245
+ 20226 142
+ 5480 20247
+ 5480 1
= 20248 20249
= 20247 1
+ 20217 127
+ 5 20252
+ 20225 142
+ 17 20254
= 20255 25
+ 20225 1
+ 15437 1
+ 20224 20258
= 20257 20259
* 127 3845
+ 20261 5
+ 20262 1
+ 20261 8
= 20263 20264
all 20265
spec 23 20208 3033
spec 20266 5467 20267
spec 20260 127 20268
refl 20253
law 20270
subst 20256 20252 20210 20269 20271
+ 20226 1
+ 17 20257
= 20273 20274
= 174 9712
all 20276
spec 23 5 3033
spec 20277 20217 20278
spec 20275 127 20279
subst 20251 20253 20211 20272 20280
refl 20246
law 20282
subst 20250 20245 20211 20281 20283
+ 20227 1
+ 5480 20273
= 20285 20286
+ 15561 5
+ 20288 1
+ 15561 8
= 20289 20290
all 20291
spec 23 3909 3033
spec 20292 20218 20293
spec 20287 127 20294
subst 20244 20246 20212 20284 20295
refl 20239
law 20297
subst 20243 20238 20212 20296 20298
+ 20228 1
+ 20223 20285
= 20300 20301
* 17 3845
+ 20303 5
+ 20304 1
+ 20303 8
= 20305 20306
all 20307
spec 23 20207 3033
spec 20308 20219 20309
spec 20302 127 20310
subst 20237 20239 20213 20299 20311
refl 20233
law 20313
subst 20236 20232 20213 20312 20314
+ 20229 1
+ 5 20300
= 20316 20317
spec 22 20220 9074
spec 20318 127 20319
subst 20231 20233 20214 20315 20320
= 20190 9030
= 20189 1
+ 3852 255
+ 51 20324
* 13 20325
+ 3839 500
+ 51 20327
* 7367 20328
= 20329 1
+ 20207 3909
+ 1 20331
+ 20332 20218
+ 20223 5480
+ 5 20334
+ 20335 20226
= 20336 1
+ 20331 20218
+ 1 20338
+ 20334 20226
+ 5 20340
= 20341 8
+ 20334 1
+ 20223 20249
= 20343 20344
spec 20308 3909 20309
spec 20345 20218 20346
refl 20339
law 20348
subst 20342 20338 20220 20347 20349
+ 20335 1
+ 5 20343
= 20351 20352
spec 22 20331 9074
spec 20353 20218 20354
subst 20337 20339 20221 20350 20355
* 1 20325
* 5 20325
+ 20357 20358
* 5 20328
* 17 20328
+ 20360 20361
= 20362 1
+ 20332 20358
+ 20335 20361
= 20365 20351
= 20361 1
* 5 20324
+ 9745 20368
* 17 20327
+ 12999 20370
= 20371 1
+ 5 20368
+ 17 20370
= 20374 25
+ 3839 1
* 17 20376
+ 20224 70
= 20377 20378
* 127 8
+ 163 734
= 20380 20381
all 20382
spec 74 5 3033
spec 20383 3852 20384
spec 20379 255 20385
refl 20373
law 20387
subst 20375 20368 20217 20386 20388
+ 1 20370
= 20371 20390
spec 53 5 3033
refl 20369
law 20393
subst 20391 9745 5 20392 20394
subst 20372 20373 20218 20389 20395
* 17 371
+ 12999 70
= 20397 20398
spec 20383 51 20384
spec 20399 20324 20400
subst 20367 20369 20218 20396 20401
refl 20364
law 20403
subst 20366 20358 20218 20402 20404
+ 1 20361
= 20362 20406
= 20360 1
* 1 20324
+ 52 20409
* 5 20327
+ 9745 20411
= 20412 1
+ 1 20409
+ 5 20411
= 20415 8
* 5 20376
+ 20223 59
= 20417 20418
spec 73 3852 9755
spec 20419 255 20420
refl 20414
law 20422
subst 20416 20409 20331 20421 20423
+ 1 20411
= 20412 20425
refl 20410
law 20427
subst 20426 52 1 9748 20428
subst 20413 20414 20332 20424 20429
spec 9754 20324 9756
subst 20408 20410 20332 20430 20431
refl 20359
law 20433
subst 20407 20357 20332 20432 20434
subst 20363 20364 20333 20405 20435
* 7367 1
+ 59 70
= 20437 20438
spec 80 1 3033
spec 79 5 20440
spec 20439 20325 20441
subst 20330 20359 20333 20436 20442
subst 20330 20333 20221 20356 20443
* 13 7902
* 7367 19184
= 20446 20437
= 19184 1
+ 20324 51
+ 20327 51
= 20450 1
+ 51 255
+ 3852 20452
+ 3839 371
+ 51 20376
= 20454 20455
+ 3845 8
+ 3845 1
+ 5 20458
= 20457 20459
all 20460
spec 34 3852 3033
spec 20461 51 20462
spec 20456 255 20463
+ 3852 8792
+ 500 51
+ 3839 20466
= 20467 20376
spec 15900 51 15901
refl 20465
law 20470
subst 20468 8792 20452 20469 20471
+ 20327 1
+ 3839 8743
= 20473 20474
+ 3845 5
+ 20476 1
= 20477 20457
all 20478
spec 23 3852 3033
spec 20479 255 20480
spec 20475 51 20481
subst 20451 20465 20453 20472 20482
subst 20451 20453 20325 20464 20483
s 20324
= 1 20450
+ 20324 0
s 20487
+ 20327 0
s 20489
= 20490 208
add0 20324
law 20492
refl 20488
law 20494
subst 20491 20487 20324 20493 20495
addS 20324 0
law 20497
subst 20451 20488 20485 20496 20498
refl 20449
law 20500
subst 20486 20449 20485 20499 20501
= 19184 208
= 19183 1
* 8778 255
* 20452 500
= 20506 1
+ 255 3852
spec 15900 3852 15901
+ 19867 3852
* 51 500
+ 20511 3839
+ 1 3839
= 20512 20513
spec 56 255 3033
refl 20510
law 20516
subst 20514 19867 255 20515 20517
* 20452 1
+ 55 1559
= 20519 20520
spec 7098 142 7099
spec 20521 255 20522
subst 20507 20510 20508 20518 20523
subst 20507 20508 20324 20509 20524
= 19183 3869
= 256 1
= 1 8792
= 8792 1
+ 142 0
s 20530
= 8267 208
add0 142
law 20533
refl 20531
law 20535
subst 20532 20530 142 20534 20536
addS 142 0
law 20538
subst 20529 20531 253 20537 20539
refl 8790
law 20541
subst 20528 8790 253 20540 20542
subst 20527 8790 8778 8795 20543
refl 7901
law 20545
subst 20526 253 8778 20544 20546
subst 20504 20505 20324 20525 20547
refl 7902
law 20549
subst 20503 7901 20324 20548 20550
subst 20448 20485 20449 20502 20551
subst 20448 20449 20325 20484 20552
refl 20445
law 20554
subst 20447 7902 20325 20553 20555
= 20189 19189
refl 20185
law 20558
subst 20557 8 13 9852 20559
subst 20323 20445 20326 20556 20560
subst 20323 20326 20221 20444 20561
refl 20186
law 20563
subst 20322 20185 20221 20562 20564
subst 20216 20222 20214 20321 20565
subst 20215 20186 20214 20566 20564
+ 20211 20332
+ 15437 142
+ 20224 20569
+ 17 20570
+ 20571 20335
= 20572 1
+ 3909 20210
+ 20207 20574
+ 1 20575
+ 5 20576
+ 5480 20570
+ 20223 20578
+ 5 20579
+ 17 20580
= 20581 1
+ 5 20575
+ 1 20583
+ 17 20579
+ 5 20585
= 20586 8
= 20585 1
+ 5 20574
+ 20207 20589
+ 17 20578
+ 20223 20591
= 20592 20242
+ 17 20249
+ 5480 25
= 20594 20595
spec 9715 3909 9716
spec 20596 20210 20597
refl 20590
law 20599
subst 20593 20589 20212 20598 20600
+ 17 20242
+ 20223 25
= 20602 20603
spec 9715 20207 9716
spec 20604 20574 20605
subst 20588 20590 20213 20601 20606
refl 20584
law 20608
subst 20587 20583 20213 20607 20609
spec 32 20575 9717
subst 20582 20584 20214 20610 20611
+ 20210 20332
+ 5 20613
+ 20570 20335
+ 17 20615
= 20616 25
= 20615 1
+ 3909 20209
+ 20207 20619
+ 1 20620
+ 20208 20621
+ 5480 20569
+ 20223 20623
+ 5 20624
+ 20224 20625
= 20626 1
+ 20208 20620
+ 1 20628
+ 20224 20624
+ 5 20630
= 20631 8
= 20630 1
+ 20208 20619
+ 20207 20634
+ 20224 20623
+ 20223 20636
= 20637 20242
+ 20224 20249
+ 20224 1
+ 5480 20640
= 20639 20641
+ 20261 1
+ 5 20643
= 20264 20644
all 20645
spec 34 20208 3033
spec 20646 3909 20647
spec 20642 20209 20648
refl 20635
law 20650
subst 20638 20634 20574 20649 20651
+ 20224 20242
+ 20223 20640
= 20653 20654
spec 20646 20207 20647
spec 20655 20619 20656
subst 20633 20635 20575 20652 20657
refl 20629
law 20659
subst 20632 20628 20575 20658 20660
+ 20224 8
+ 5 20640
= 20662 20663
spec 20646 1 20647
spec 20664 20620 20665
subst 20627 20629 20576 20661 20666
+ 20209 20332
+ 20208 20668
+ 20569 20335
+ 20224 20670
= 20671 20640
= 20670 1
+ 3909 127
+ 20207 20674
+ 1 20675
+ 5467 20676
+ 5480 142
+ 20223 20678
+ 5 20679
+ 15437 20680
= 20681 1
+ 5467 20675
+ 1 20683
+ 15437 20679
+ 5 20685
= 20686 8
= 20685 1
+ 5467 20674
+ 20207 20689
+ 15437 20678
+ 20223 20691
= 20692 20242
+ 15437 20249
+ 5480 20258
= 20694 20695
+ 7733 8
+ 7733 1
+ 5 20698
= 20697 20699
all 20700
spec 34 5467 3033
spec 20701 3909 20702
spec 20696 127 20703
refl 20690
law 20705
subst 20693 20689 20619 20704 20706
+ 15437 20242
+ 20223 20258
= 20708 20709
spec 20701 20207 20702
spec 20710 20674 20711
subst 20688 20690 20620 20707 20712
refl 20684
law 20714
subst 20687 20683 20620 20713 20715
+ 15437 8
+ 5 20258
= 20717 20718
spec 20701 1 20702
spec 20719 20675 20720
subst 20682 20684 20621 20716 20721
+ 127 20332
+ 5467 20723
+ 142 20335
+ 15437 20725
= 20726 20258
= 20725 1
+ 127 20331
+ 1 20729
+ 142 20334
+ 5 20731
= 20732 8
= 20731 1
+ 127 3909
+ 20207 20735
+ 142 5480
+ 20223 20737
= 20738 20242
spec 9031 3909 9032
refl 20736
law 20741
subst 20739 20735 20674 20740 20742
+ 142 20242
+ 20223 143
= 20744 20745
spec 9043 20207 9044
spec 20746 3909 20747
subst 20734 20736 20675 20743 20748
refl 20730
law 20750
subst 20733 20729 20675 20749 20751
spec 9043 1 9044
spec 8785 20331 20753
subst 20728 20730 20676 20752 20754
refl 20724
law 20756
subst 20727 20723 20676 20755 20757
+ 20569 1
+ 15437 143
= 20759 20760
+ 7733 5
+ 20762 1
= 20763 20697
all 20764
spec 23 5467 3033
spec 20765 127 20766
spec 20761 20332 20767
subst 20673 20724 20677 20758 20768
subst 20673 20677 20621 20722 20769
refl 20669
law 20771
subst 20672 20668 20621 20770 20772
+ 20570 1
+ 20224 20759
= 20774 20775
spec 20266 20209 20267
spec 20776 20332 20777
subst 20618 20669 20622 20773 20778
subst 20618 20622 20576 20667 20779
refl 20614
law 20781
subst 20617 20613 20576 20780 20782
+ 20571 1
+ 17 20774
= 20784 20785
spec 20277 20210 20278
spec 20786 20332 20787
subst 20573 20614 20577 20783 20788
subst 20573 20577 20214 20612 20789
+ 20211 19954
+ 20571 20199
= 20792 20784
= 20199 1
* 20325 1
* 20328 5
= 20796 1
* 20324 1
+ 55 20798
* 20327 5
+ 372 20800
= 20801 1
+ 1 20798
+ 5 20800
= 20804 8
= 20800 1
+ 5073 1559
* 3839 5
+ 20808 3857
= 20809 1
+ 20207 1559
+ 20223 3857
= 20812 20242
refl 20811
law 20814
subst 20813 1559 3909 5488 20815
= 20809 16548
= 20808 1
* 142 3909
* 255 5480
= 20820 1
* 5109 255
* 5467 1
* 5 1559
= 20823 20824
spec 85 142 4482
spec 20825 255 20826
* 1592 255
* 1557 500
= 20829 3869
spec 5085 1 5086
refl 20828
law 20832
subst 20830 1592 5109 20831 20833
= 1 20829
spec 3861 1 3862
spec 5078 255 20836
subst 20835 20828 20819 20837 20833
subst 20821 20828 20822 20834 20838
subst 20821 20822 20207 20827 20839
* 255 3857
= 20841 1559
refl 5074
law 20843
subst 20842 1559 3909 5488 20844
spec 3856 1 3863
subst 20818 5074 20819 20845 20846
subst 20818 20819 20207 20840 20847
refl 20807
law 20849
subst 20817 5073 20207 20848 20850
subst 20810 20811 20331 20816 20851
* 20327 1
+ 3854 3693
= 20853 20854
* 20476 1
+ 3902 59
= 20856 20857
all 20858
spec 80 3852 3033
spec 20859 255 20860
spec 20855 1 20861
subst 20806 20807 20331 20852 20862
refl 20803
law 20864
subst 20805 20798 20331 20863 20865
+ 1 20800
= 20801 20867
refl 20799
law 20869
subst 20868 55 1 5945 20870
subst 20802 20803 20332 20866 20871
* 20328 1
+ 55 20853
= 20873 20874
spec 7098 20324 7099
spec 20875 1 20876
subst 20797 20799 20332 20872 20877
= 20199 64
subst 20879 7902 20325 20553 20202
subst 20794 20795 20332 20878 20880
refl 20791
law 20882
subst 20793 19954 20332 20881 20883
+ 1 20199
= 20205 20885
= 20196 1
= 20196 9030
= 20195 1
= 20195 70
refl 20192
law 20891
subst 20890 7902 20325 20553 20892
subst 20889 20358 20218 20402 20893
refl 20193
law 20895
subst 20888 20192 20218 20894 20896
subst 20887 20245 20211 20281 20897
+ 20193 19954
refl 20899
law 20900
subst 20886 20193 20211 20898 20901
subst 20206 20791 20568 20884 20902
subst 20206 20568 20214 20790 20903
subst 20206 20214 20186 20567 20904
subst 20198 19954 17 20204 20905
subst 20191 20193 500 20194 20906
mp 20187 20188 20907
intro 20908
mp 20184 3033 20909
intro 20910
gen 20911
mp 20179 3033 20912
intro 20913
dne 20914
mp 20176 3033 20915
intro 20916
gen 20917
mp 347 20171 20918
intro 20919
dne 20920
mp 1126 20165 20921
intro 20922
intro 20923
intro 20924
gen 20925
gen 20926
gen 20927
gen 20928
gen 20929
mp 1136 20158 20930
intro 20931
* 1232 1687
+ 127 20933
= 20934 1
* 1 7930
* 127 127
* 17 20937
* 1 20938
+ 17 1823
+ 5 20940
+ 20939 20941
+ 13536 20942
+ 20936 20943
+ 64 20944
* 5 1687
+ 20946 127
* 20947 253
+ 20948 17
= 1 20949
= 20949 1
+ 20939 20940
+ 13536 20952
+ 20936 20953
+ 64 20954
+ 20955 5
* 5 1818
* 142 142
* 127 20958
* 5 20959
+ 127 2462
+ 20960 20961
+ 13449 20962
+ 20957 20963
+ 4011 20964
+ 20965 17
= 20966 1
+ 20954 5
+ 64 20968
+ 20964 17
+ 4011 20970
= 20971 9826
= 20970 1
+ 20953 5
+ 20936 20974
+ 20963 17
+ 20957 20976
+ 20957 1
= 20977 20978
= 20976 1
+ 20952 5
+ 13536 20981
+ 20962 17
+ 13449 20983
+ 13449 1
= 20984 20985
= 20983 1
+ 20940 5
+ 20939 20988
+ 20961 17
+ 20960 20990
+ 20960 1
= 20991 20992
= 20990 1
+ 5 1823
+ 17 20995
+ 127 25
+ 17 128
= 20997 20998
spec 8786 5 8787
spec 20999 1823 21000
+ 17 9867
+ 2462 17
+ 127 21003
= 21004 128
+ 2462 1
+ 1 2462
= 21006 21007
spec 15 1823 3033
spec 21008 5 21009
refl 21002
law 21011
subst 21005 9867 20995 21010 21012
+ 20961 1
+ 127 21006
= 21014 21015
spec 8805 1823 8806
spec 21016 5 21017
subst 20994 21002 20996 21013 21018
subst 20994 20996 20941 21001 21019
refl 20989
law 21021
subst 20993 20988 20941 21020 21022
+ 20962 1
+ 20960 21014
= 21024 21025
* 255 255
* 142 21027
* 17 21028
+ 21029 5
+ 21030 1
+ 21029 8
= 21031 21032
all 21033
spec 23 20939 3033
spec 21034 20940 21035
spec 21026 5 21036
subst 20987 20989 20942 21023 21037
refl 20982
law 21039
subst 20986 20981 20942 21038 21040
+ 20963 1
+ 13449 21024
= 21042 21043
* 17 3852
+ 21045 5
+ 21046 1
+ 21045 8
= 21047 21048
all 21049
spec 23 13536 3033
spec 21050 20952 21051
spec 21044 5 21052
subst 20980 20982 20943 21041 21053
refl 20975
law 21055
subst 20979 20974 20943 21054 21056
+ 20964 1
+ 20957 21042
= 21058 21059
* 17 2465
+ 21061 5
+ 21062 1
+ 21061 8
= 21063 21064
all 21065
spec 23 20936 3033
spec 21066 20953 21067
spec 21060 5 21068
subst 20973 20975 20944 21057 21069
refl 20969
law 21071
subst 20972 20968 20944 21070 21072
+ 20965 1
+ 4011 21058
= 21074 21075
spec 9870 20954 9871
spec 21076 5 21077
subst 20967 20969 20945 21073 21078
= 20949 42
= 20948 1
+ 13536 17
+ 64 21082
* 21083 8725
+ 13449 127
+ 4011 21085
* 21086 8778
= 21087 1
+ 64 20936
+ 21089 20953
+ 4011 20957
+ 21091 1
+ 4011 20978
= 21092 21093
spec 9870 20936 9871
spec 21094 20953 21095
* 64 8725
* 21082 8725
+ 21097 21098
* 4011 8778
* 21085 8778
+ 21100 21101
= 21102 1
+ 21089 21098
+ 21091 21101
= 21105 21092
= 21101 1
+ 13536 20939
+ 21108 20940
+ 13449 20960
+ 21110 1
+ 13449 20992
= 21111 21112
spec 21050 20939 21051
spec 21113 20940 21114
* 13536 8725
* 17 8725
+ 21116 21117
* 13449 8778
* 127 8778
+ 21119 21120
= 21121 1
+ 21108 21117
+ 21110 21120
= 21124 21111
= 21120 1
+ 12999 1823
* 127 51
+ 21128 2462
= 21129 21007
refl 21127
law 21131
subst 21130 12999 17 13000 21132
* 127 371
+ 21128 734
= 21134 21135
= 9280 9285
all 21137
spec 74 17 3033
spec 21138 51 21139
spec 21136 127 21140
subst 21126 21127 20940 21133 21141
refl 21123
law 21143
subst 21125 21117 20940 21142 21144
+ 1 21120
= 21121 21146
= 21119 1
* 13536 51
* 13536 127
+ 21149 21150
* 13449 51
* 13449 142
+ 21152 21153
= 21154 1
+ 13536 21150
+ 13449 21153
= 21157 20985
= 21153 1
* 1823 127
* 1 21160
* 2462 142
* 5 21162
= 21163 59
spec 13604 127 13605
refl 21161
law 21166
subst 21164 21160 20938 21165 21167
* 13449 1
* 5 13602
= 21169 21170
spec 85 1823 4482
spec 21171 127 21172
subst 21159 21161 20939 21168 21173
refl 21156
law 21175
subst 21158 21150 20939 21174 21176
+ 1 21153
= 21154 21178
spec 53 13536 3033
refl 21151
law 21181
subst 21179 21149 13536 21180 21182
subst 21155 21156 21108 21177 21183
* 13449 371
+ 21152 21169
= 21185 21186
* 21045 8
* 21045 5
* 21045 1
+ 21189 21190
= 21188 21191
all 21192
spec 74 13536 3033
spec 21193 51 21194
spec 21187 127 21195
subst 21148 21151 21108 21184 21196
refl 21118
law 21198
subst 21147 21116 21108 21197 21199
subst 21122 21123 21109 21145 21200
* 21085 1
+ 21169 734
= 21202 21203
* 21046 1
+ 21190 59
= 21205 21206
all 21207
spec 80 13536 3033
spec 21208 17 21209
spec 21204 8725 21210
subst 21107 21118 21109 21201 21211
subst 21107 21109 20953 21115 21212
refl 21104
law 21214
subst 21106 21098 20953 21213 21215
+ 1 21101
= 21102 21217
= 21100 1
* 64 51
* 64 127
+ 21220 21221
* 4011 51
* 4011 142
+ 21223 21224
= 21225 1
+ 64 21221
+ 4011 21224
= 21228 9826
spec 4481 127 4483
refl 21227
law 21231
subst 21229 21221 20936 21230 21232
+ 1 21224
= 21225 21234
spec 53 64 3033
refl 21222
law 21237
subst 21235 21220 64 21236 21238
subst 21226 21227 21089 21233 21239
* 4011 371
+ 21223 4479
= 21241 21242
* 1823 8
* 1823 5
+ 21245 13574
= 21244 21246
all 21247
spec 74 64 3033
spec 21248 51 21249
spec 21243 127 21250
subst 21219 21222 21089 21240 21251
refl 21099
law 21253
subst 21218 21097 21089 21252 21254
subst 21103 21104 21090 21216 21255
* 21086 1
+ 4479 21202
= 21257 21258
* 9867 1
+ 13574 59
= 21260 21261
all 21262
spec 80 64 3033
spec 21263 21082 21264
spec 21259 8725 21265
subst 21088 21099 21090 21256 21266
subst 21088 21090 20955 21096 21267
* 21083 276
* 21086 253
= 21270 21257
= 253 1
= 1 8790
= 8790 1
= 20531 208
refl 8757
law 21276
subst 21275 8407 127 14154 21277
addS 127 0
law 21279
subst 21274 8757 276 21278 21280
refl 8754
law 21282
subst 21273 8754 276 21281 21283
subst 21272 8754 8725 9068 21284
refl 21269
law 21286
subst 21271 276 8725 21285 21287
* 1 253
= 20948 21289
= 20947 1
+ 64 13536
+ 21292 17
+ 4011 13449
+ 21294 1
+ 4011 20985
= 21295 21296
spec 9870 13536 9871
spec 21297 17 21298
= 20947 7081
= 20946 1
* 1 20995
* 5 25
+ 4011 59
= 21303 21304
spec 73 5 9755
spec 21305 1823 21306
= 20946 59
= 1687 1
= 1687 42
refl 1105
law 21311
subst 21310 1023 1823 13545 21312
subst 21309 9867 20995 21010 21313
refl 1108
law 21315
subst 21308 1105 20995 21314 21316
subst 21301 21302 21292 21307 21317
refl 1109
law 21319
subst 21300 1108 21292 21318 21320
subst 21291 21293 21083 21299 21321
refl 1110
law 21323
subst 21290 1109 21083 21322 21324
subst 21081 21269 21084 21288 21325
subst 21081 21084 20955 21268 21326
refl 1111
law 21328
subst 21080 1110 20955 21327 21329
subst 20951 20956 20945 21079 21330
subst 20950 1111 20945 21331 21329
+ 20939 20995
+ 13536 21333
+ 20936 21334
+ 64 21335
+ 17 21336
+ 17 2462
+ 20960 21338
+ 13449 21339
+ 20957 21340
+ 4011 21341
+ 127 21342
= 21343 1
+ 17 21335
+ 64 21345
+ 127 21341
+ 4011 21347
= 21348 9826
= 21347 1
+ 17 21334
+ 20936 21351
+ 127 21340
+ 20957 21353
= 21354 20978
= 21353 1
+ 17 21333
+ 13536 21357
+ 127 21339
+ 13449 21359
= 21360 20985
= 21359 1
+ 20939 20996
+ 127 21338
+ 20960 21364
= 21365 20992
refl 21363
law 21367
subst 21366 20996 20941 21001 21368
+ 127 20992
+ 20960 128
= 21370 21371
spec 8786 20939 8787
spec 21372 20995 21373
subst 21362 21363 20942 21369 21374
refl 21358
law 21376
subst 21361 21357 20942 21375 21377
+ 127 20985
+ 13449 128
= 21379 21380
spec 8786 13536 8787
spec 21381 21333 21382
subst 21356 21358 20943 21378 21383
refl 21352
law 21385
subst 21355 21351 20943 21384 21386
+ 127 20978
+ 20957 128
= 21388 21389
spec 8786 20936 8787
spec 21390 21334 21391
subst 21350 21352 20944 21387 21392
refl 21346
law 21394
subst 21349 21345 20944 21393 21395
+ 127 9826
+ 4011 128
= 21397 21398
spec 8786 64 8787
spec 21399 21335 21400
subst 21344 21346 20945 21396 21401
= 20934 128
= 20933 1
+ 1 4014
+ 51 21405
* 21406 20995
+ 5 13178
+ 51 21408
* 21409 21338
= 21410 1
+ 20936 21108
+ 64 21412
+ 20995 21413
+ 20957 21110
+ 4011 21415
+ 21338 21416
= 21417 1
+ 20939 1823
+ 13536 21419
+ 20936 21420
+ 64 21421
+ 5 21422
+ 20960 2462
+ 13449 21424
+ 20957 21425
+ 4011 21426
+ 17 21427
= 21428 1
+ 5 21421
+ 64 21430
+ 17 21426
+ 4011 21432
= 21433 9826
= 21432 1
+ 5 21420
+ 20936 21436
+ 17 21425
+ 20957 21438
= 21439 20978
= 21438 1
+ 5 21419
+ 13536 21442
+ 17 21424
+ 13449 21444
= 21445 20985
+ 17 20992
+ 20960 25
= 21447 21448
spec 9715 20939 9716
spec 21449 1823 21450
refl 21443
law 21452
subst 21446 21442 21333 21451 21453
+ 17 20985
+ 13449 25
= 21455 21456
spec 9715 13536 9716
spec 21457 21419 21458
subst 21441 21443 21334 21454 21459
refl 21437
law 21461
subst 21440 21436 21334 21460 21462
+ 17 20978
+ 20957 25
= 21464 21465
spec 9715 20936 9716
spec 21466 21420 21467
subst 21435 21437 21335 21463 21468
refl 21431
law 21470
subst 21434 21430 21335 21469 21471
+ 17 9826
= 21473 9865
spec 9715 64 9716
spec 21474 21421 21475
subst 21429 21431 21336 21472 21476
+ 1823 21413
+ 5 21478
+ 2462 21416
+ 17 21480
= 21481 25
= 21480 1
+ 1823 21412
+ 64 21484
+ 2462 21415
+ 4011 21486
= 21487 9826
= 21486 1
+ 1823 21108
+ 20936 21490
+ 2462 21110
+ 20957 21492
= 21493 20978
= 21492 1
+ 1823 20939
+ 13536 21496
+ 2462 20960
+ 13449 21498
= 21499 20985
spec 21008 20939 21009
refl 21497
law 21502
subst 21500 21496 21419 21501 21503
+ 2462 20985
+ 13449 21006
= 21505 21506
+ 3852 8
+ 3852 1
+ 5 21509
= 21508 21510
all 21511
spec 34 1823 3033
spec 21512 13536 21513
spec 21507 20939 21514
subst 21495 21497 21420 21504 21515
refl 21491
law 21517
subst 21494 21490 21420 21516 21518
+ 2462 20978
+ 20957 21006
= 21520 21521
spec 21512 20936 21513
spec 21522 21108 21523
subst 21489 21491 21421 21519 21524
refl 21485
law 21526
subst 21488 21484 21421 21525 21527
+ 2462 9826
+ 4011 21006
= 21529 21530
spec 21512 64 21513
spec 21531 21412 21532
subst 21483 21485 21422 21528 21533
refl 21479
law 21535
subst 21482 21478 21422 21534 21536
+ 21338 1
+ 17 21006
= 21538 21539
spec 20277 1823 20278
spec 21540 21413 21541
subst 21418 21479 21423 21537 21542
subst 21418 21423 21336 21477 21543
* 51 20995
* 21405 20995
+ 21545 21546
* 51 21338
* 21408 21338
+ 21548 21549
= 21550 1
+ 20995 21546
+ 21338 21549
= 21553 21538
= 21549 1
+ 20936 20939
+ 21292 21556
+ 20957 20960
+ 21294 21558
= 21559 1
+ 13536 21556
+ 64 21561
+ 13449 21558
+ 4011 21563
= 21564 9826
+ 13449 20978
+ 20957 20985
= 21566 21567
+ 21045 1
+ 5 21569
= 21048 21570
all 21571
spec 34 13536 3033
spec 21572 20936 21573
spec 21568 20939 21574
refl 21562
law 21576
subst 21565 21561 21412 21575 21577
spec 21297 21556 21298
subst 21560 21562 21413 21578 21579
* 4014 20995
+ 21302 21581
* 5 21338
* 13178 21338
+ 21583 21584
= 21585 1
+ 21292 21581
+ 21294 21584
= 21588 21295
= 21584 1
* 4014 5
* 4014 1823
+ 21591 21592
* 13178 17
* 13178 2462
+ 21594 21595
= 21596 1
+ 20936 21592
+ 20957 21595
= 21599 20978
= 21595 1
* 127 1823
* 1 21602
* 142 2462
* 5 21604
= 21605 59
= 21604 1
* 1023 127
* 1686 142
= 21609 5109
refl 21608
law 21611
subst 21610 1023 1823 13545 21612
= 1 21609
* 142 734
= 13523 21615
spec 5079 17 5080
spec 21616 127 21617
subst 21614 21608 21602 21618 21612
subst 21607 21608 21160 21613 21619
subst 21607 21160 20938 21165 21620
refl 21603
law 21622
subst 21606 21602 20938 21621 21623
spec 13552 1823 13553
subst 21601 21603 20939 21624 21625
refl 21598
law 21627
subst 21600 21592 20939 21626 21628
+ 1 21595
= 21596 21630
= 21594 1
* 1 163
* 5 161
= 21634 59
refl 21633
law 21636
subst 21635 163 7930 10833 21637
spec 13552 5 13553
subst 21632 21633 20936 21638 21639
refl 21593
law 21641
subst 21631 21591 20936 21640 21642
subst 21597 21598 21556 21629 21643
* 13178 25
+ 21594 13550
= 21645 21646
* 1813 8
* 1813 5
* 1813 1
+ 21649 21650
= 21648 21651
all 21652
spec 74 4014 3033
spec 21653 5 21654
spec 21647 1823 21655
subst 21590 21593 21556 21644 21656
refl 21587
law 21658
subst 21589 21581 21556 21657 21659
+ 1 21584
= 21585 21661
refl 21582
law 21663
subst 21662 21302 21292 21307 21664
subst 21586 21587 21557 21660 21665
* 21408 1
+ 59 13550
= 21667 21668
spec 79 4014 20440
spec 21669 20995 21670
subst 21555 21582 21557 21666 21671
subst 21555 21557 21413 21580 21672
refl 21552
law 21674
subst 21554 21546 21413 21673 21675
+ 1 21549
= 21550 21677
= 21548 1
* 51 1823
+ 372 21680
* 51 2462
+ 5908 21682
= 21683 1
+ 5 21680
+ 17 21682
= 21686 25
spec 56 1823 3033
refl 21685
law 21689
subst 21687 21680 1823 21688 21690
+ 1 21682
= 21683 21692
refl 21681
law 21694
subst 21693 372 5 8030 21695
subst 21684 21685 20995 21691 21696
* 51 25
+ 5908 55
= 21698 21699
spec 9787 5 9788
spec 21700 1823 21701
subst 21679 21681 20995 21697 21702
refl 21547
law 21704
subst 21678 21545 20995 21703 21705
subst 21551 21552 21414 21676 21706
* 21409 1
+ 55 21667
= 21708 21709
spec 7098 21405 7099
spec 21710 20995 21711
subst 21411 21547 21414 21707 21712
subst 21411 21414 21336 21544 21713
* 21406 1105
* 21409 1687
= 21716 21708
refl 21715
law 21718
subst 21717 1105 20995 21314 21719
* 1 1687
= 20933 21721
= 1232 1
+ 21405 51
+ 21408 51
= 21725 1
+ 51 4014
+ 1 21727
spec 9061 4014 9063
+ 4014 51
+ 1 21730
+ 13178 51
+ 5 21732
= 21733 8
+ 13178 1
+ 1 13178
= 21735 21736
spec 15 4014 3033
spec 21737 51 21738
refl 21731
law 21740
subst 21734 21730 21727 21739 21741
+ 21408 1
+ 5 21735
= 21743 21744
spec 22 4014 9074
spec 21745 51 21746
subst 21726 21731 21728 21742 21747
subst 21726 21728 21406 21729 21748
s 21405
= 1 21725
+ 21405 0
s 21752
+ 21408 0
s 21754
= 21755 208
add0 21405
law 21757
refl 21753
law 21759
subst 21756 21752 21405 21758 21760
addS 21405 0
law 21762
subst 21726 21753 21750 21761 21763
refl 21724
law 21765
subst 21751 21724 21750 21764 21766
= 1232 208
= 261 1
* 8725 1
* 8778 5
= 21771 1
+ 55 734
+ 372 1590
= 21774 1
+ 1 734
+ 5 1590
= 21777 8
refl 21776
law 21779
subst 21778 734 4014 13558 21780
+ 1 1590
= 21774 21782
refl 21773
law 21784
subst 21783 55 1 5945 21785
subst 21775 21776 21405 21781 21786
* 8778 1
+ 55 1592
= 21788 21789
spec 7098 127 7099
spec 21790 1 21791
subst 21772 21773 21405 21787 21792
= 261 64
refl 281
law 21795
subst 21794 276 8725 21285 21796
subst 21769 21770 21405 21793 21797
refl 1104
law 21799
subst 21768 281 21405 21798 21800
subst 21723 21750 21724 21767 21801
subst 21723 21724 21406 21749 21802
refl 1106
law 21804
subst 21722 1104 21406 21803 21805
subst 21404 21715 21407 21720 21806
subst 21404 21407 21336 21714 21807
refl 1107
law 21809
subst 21403 1106 21336 21808 21810
subst 20935 21337 20945 21402 21811
subst 20935 20945 1111 21332 21812
gen 21813
gen 21814
gen 21815
gen 21816
mp 1116 20932 21817
intro 21818
imp 1085 19745
all 21820
imp 21821 89
all 21822
imp 21823 89
imp 219 21824
all 21825
spec 21825 1 3033
spec 107 1 3033
mp 107 21827 21828
intro 21829
imp 293 19745
all 21831
imp 21832 89
all 21833
imp 21834 89
imp 249 21835
imp 21825 21836
all 21837
imp 3455 1094
all 21839
imp 21840 89
all 21841
imp 21842 89
imp 112 21843
ind 21825
s 7934
* 21846 1
* 309 0
s 21848
= 21847 21849
imp 21850 89
all 21851
imp 21852 89
imp 3455 21853
all 21854
spec 21841 0 3033
mp 21855 21856 3483
intro 21857
intro 21858
mp 21844 21845 21859
spec 19688 5 19689
mp 117 21861 11323
mp 249 21862 3033
mp 219 3033 21863
* 19184 17
s 21865
= 19755 21866
imp 21867 89
all 21868
imp 21869 89
imp 13752 21870
all 21871
imp 21872 89
all 21873
imp 21874 89
= 7788 19955
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
all 21880
* 1156 5
= 21882 19967
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 1654 21889
imp 19901 21890
imp 19182 21891
imp 13814 21892
imp 14657 395
imp 710 21894
all 21895
* 1251 5
s 19993
= 21897 21898
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 249 21905
imp 13739 21906
imp 21896 21907
imp 3709 21908
all 21909
imp 1038 510
imp 710 21911
all 21912
* 1283 5
* 18471 1
s 21915
= 21914 21916
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 249 21923
imp 1045 21924
imp 21913 21925
imp 13877 21926
all 21927
all 21928
spec 1066 127 3033
spec 21929 17 21930
spec 21910 17 21931
spec 21893 5 21932
mp 1034 21933 3033
mp 1041 21934 3033
spec 107 17 3033
mp 13637 21935 21936
mp 1304 21937 3033
* 20098 17
s 21939
= 20126 21940
imp 21941 89
all 21942
imp 21943 89
imp 16794 21944
all 21945
imp 21946 89
all 21947
imp 21948 89
= 7 501
imp 21950 89
all 21951
imp 21952 89
* 19441 1
* 19472 17
s 21955
= 21954 21956
imp 21957 89
all 21958
imp 21959 89
imp 21953 21960
all 21961
imp 21962 89
all 21963
imp 21964 89
* 142 21940
+ 21966 17
* 20098 21967
s 21968
= 20126 21969
imp 21970 89
all 21971
imp 21972 89
imp 16794 21973
all 21974
* 17 19955
+ 21976 1
spec 21963 21977 3033
* 1283 1
= 21979 5
imp 21980 89
all 21981
imp 21982 89
s 20199
* 19809 21984
* 127 21984
+ 21986 5
* 19184 21987
s 21988
= 1 21969
* 20098 1
s 21991
* 142 21992
+ 21993 1
* 20098 21994
s 21995
* 20100 21992
= 21996 21997
* 19472 1
s 21999
* 5 22000
+ 22001 1
* 19472 22002
s 22003
* 19472 5
s 22005
* 22006 22000
= 22004 22007
all 22008
spec 1077 19184 3033
spec 22009 127 22010
spec 21998 5 22011
refl 21989
law 22013
subst 21990 21989 21985 22012 22014
imp 2502 89
* 20100 21940
= 20126 22017
imp 22018 89
all 22019
imp 22020 89
* 19472 255
s 22022
= 21979 22023
imp 22024 89
all 22025
imp 22026 89
* 22023 5
= 21979 22028
imp 22029 89
all 22030
imp 22031 89
imp 22027 22032
= 20050 17
imp 22034 89
all 22035
imp 22036 89
= 20050 69
imp 22038 89
all 22039
imp 22040 89
imp 22037 22041
all 22042
* 208 500
s 22044
spec 993 22045 3033
spec 22043 19809 22046
spec 22033 21984 22047
= 21954 22023
imp 22049 89
all 22050
imp 22051 89
imp 10031 22052
spec 22053 1 3033
spec 225 1 3033
spec 224 142 22055
spec 656 142 13753
mp 16794 22057 3033
mp 18617 22056 22058
mp 22016 22059 3033
mp 1695 22054 22060
mp 20130 22048 22061
mp 22021 3033 22062
intro 22063
* 19472 127
s 22065
* 22023 22066
= 21954 22067
imp 22068 89
all 22069
imp 22070 89
subst 670 1 142 3033 5882
* 501 506
s 22073
* 22074 1
= 22075 5
imp 22076 89
all 22077
imp 22078 89
* 21984 19809
= 1 22017
* 20100 1
* 1 20100
= 22082 22083
spec 66 19809 3033
spec 22084 21984 22085
refl 21985
law 22087
subst 22081 21985 22080 22086 22088
* 18441 1
= 22090 21940
imp 22091 89
all 22092
imp 22093 89
= 22075 22066
imp 22095 89
all 22096
imp 22097 89
* 22066 5
= 22075 22099
imp 22100 89
all 22101
imp 22102 89
imp 22098 22103
* 1379 555
s 22105
* 22106 1
= 22107 17
imp 22108 89
all 22109
imp 22110 89
= 22107 69
imp 22112 89
all 22113
imp 22114 89
imp 22111 22115
all 22116
spec 993 18413 3033
spec 22117 21984 22118
spec 22104 19809 22119
* 18413 17
= 22121 21984
spec 22092 17 3033
mp 22122 22123 3033
intro 22124
mp 22094 22120 22125
subst 22079 22080 21985 22089 22126
subst 22071 142 1 22072 22127
mp 22021 3033 22128
intro 22129
mp 22016 22064 22130
intro 22131
dne 22132
subst 21983 21985 21989 22015 22133
intro 22134
gen 22135
mp 21975 21978 22136
intro 22137
mp 21965 3033 22138
intro 22139
gen 22140
mp 21878 3033 22141
intro 22142
dne 22143
mp 21949 3033 22144
intro 22145
gen 22146
mp 21881 21938 22147
intro 22148
dne 22149
mp 21875 3033 22150
intro 22151
gen 22152
mp 21823 21864 22153
intro 22154
dne 22155
intro 22156
intro 22157
gen 22158
mp 21838 21860 22159
mp 21826 21830 22160
intro 22161
intro 22162
gen 22163
gen 22164
mp 1103 21819 22165
intro 22166
* 17 10418
+ 22168 5
* 127 22169
s 22170
= 22171 1
* 5 868
* 1 22173
+ 5201 4011
+ 22174 22175
+ 51 22176
s 1023
* 22178 10418
= 1 22179
= 22179 1
+ 51 4011
* 22182 10420
+ 51 1823
* 22184 10851
= 22185 1
+ 22174 4011
+ 10420 22187
* 5 20938
+ 22189 1823
+ 10851 22190
= 22191 1
+ 5201 22187
+ 51 22193
+ 7930 22190
+ 51 22195
= 22196 371
+ 22189 1
+ 7930 22198
+ 22189 10425
= 22199 22200
+ 1818 8
= 22202 10863
all 22203
spec 34 5201 3033
spec 22204 22174 22205
spec 22201 4011 22206
refl 22194
law 22208
subst 22197 22193 22176 22207 22209
+ 10851 1
= 22211 10757
spec 9728 5201 9729
spec 22212 22187 22213
subst 22192 22194 22177 22210 22214
* 51 10420
* 4011 10420
+ 22216 22217
* 51 10851
* 1823 10851
+ 22219 22220
= 22221 1
+ 10420 22217
+ 10851 22220
= 22224 22211
= 22220 1
+ 4011 22174
= 7055 7087
spec 15 4011 3033
spec 22228 22174 22229
* 4011 5201
+ 21223 22231
* 1823 51
* 1823 7930
+ 22233 22234
= 22235 1
+ 4011 22231
+ 1823 22234
= 22238 7055
= 22234 1
* 1 868
* 5 22241
* 5 20937
* 17 22243
= 22244 1
* 64 868
spec 4481 868 4483
* 59 868
* 69 20937
* 1 20937
= 22249 22250
refl 22248
law 22252
subst 22251 59 64 5839 22253
= 1 22249
spec 13464 1 13465
spec 84 868 22256
subst 22255 22248 22242 22257 22253
subst 22245 22248 22246 22254 22258
subst 22245 22246 22174 22247 22259
* 17 5201
* 5 22261
* 127 7930
* 17 22263
= 22264 70
= 22263 1
* 5201 17
spec 13581 17 13582
* 70 17
* 163 127
= 22270 4014
refl 22269
law 22272
subst 22271 70 5201 10432 22273
= 1 22270
spec 13463 17 13592
subst 22275 22269 22261 22276 22273
subst 22266 22269 22267 22274 22277
subst 22266 22267 22241 22268 22278
refl 22262
law 22280
subst 22265 22261 22241 22279 22281
spec 15565 5201 15566
subst 22240 22262 22242 22282 22283
subst 22240 22242 22174 22260 22284
refl 22237
law 22286
subst 22239 22231 22174 22285 22287
+ 1 22234
= 22235 22289
spec 53 4011 3033
refl 22232
law 22292
subst 22290 21223 4011 22291 22293
subst 22236 22237 22227 22288 22294
* 1823 371
+ 22233 13574
= 22296 22297
* 2462 8
+ 13451 13602
= 22299 22300
all 22301
spec 74 4011 3033
spec 22302 51 22303
spec 22298 5201 22304
subst 22226 22232 22227 22295 22305
subst 22226 22227 22187 22230 22306
refl 22223
law 22308
subst 22225 22217 22187 22307 22309
+ 1 22220
= 22221 22311
= 22219 1
* 51 5201
+ 754 22314
* 51 7930
+ 754 22316
= 22317 1
+ 51 22314
+ 51 22316
= 22320 371
spec 56 5201 3033
refl 22319
law 22323
subst 22321 22314 5201 22322 22324
+ 1 22316
= 22317 22326
refl 22315
law 22328
subst 22327 754 51 9776 22329
subst 22318 22319 10420 22325 22330
spec 9783 5201 9789
subst 22313 22315 10420 22331 22332
refl 22218
law 22334
subst 22312 22216 10420 22333 22335
subst 22222 22223 22188 22310 22336
* 22184 1
+ 55 13574
= 22338 22339
spec 7098 4011 7099
spec 22340 10420 22341
subst 22186 22218 22188 22337 22342
subst 22186 22188 22177 22215 22343
* 22182 1068
* 22184 10418
= 22346 22338
refl 22345
law 22348
subst 22347 1068 10420 10463 22349
* 1 10418
= 22179 22351
= 22178 1
+ 4011 51
spec 22228 51 22229
s 4011
+ 1823 51
= 1 22357
= 22357 1
+ 4011 0
s 22360
+ 1823 0
s 22362
= 22363 208
add0 4011
law 22365
refl 22361
law 22367
subst 22364 22360 4011 22366 22368
addS 4011 0
law 22370
subst 22359 22361 22356 22369 22371
refl 22354
law 22373
subst 22358 22354 22356 22372 22374
= 22178 208
refl 1073
law 22377
subst 22376 69 4011 12853 22378
subst 22353 22356 22354 22375 22379
subst 22353 22354 22182 22355 22380
refl 1074
law 22382
subst 22352 1073 22182 22381 22383
subst 22181 22345 22183 22350 22384
subst 22181 22183 22177 22344 22385
subst 22180 1074 22177 22386 22383
+ 22176 51
+ 7930 1823
+ 22189 22389
+ 22390 51
= 22391 1
+ 51 22175
+ 22174 22393
+ 22189 371
+ 51 22198
= 22395 22396
* 17 20959
+ 22398 8
+ 22398 1
+ 5 22400
= 22399 22401
all 22402
spec 34 22174 3033
spec 22403 51 22404
spec 22397 22175 22405
+ 22175 51
+ 22174 22407
+ 22389 51
+ 22189 22409
= 22410 22198
= 22409 1
+ 5201 22182
= 10751 10757
spec 22204 51 22205
spec 22414 4011 22415
+ 5201 22354
+ 7930 22357
= 22418 10425
refl 22417
law 22420
subst 22419 22354 22182 22355 22421
+ 22389 1
+ 7930 7055
= 22423 22424
+ 10758 1
= 22426 22202
all 22427
spec 23 5201 3033
spec 22428 4011 22429
spec 22425 51 22430
subst 22412 22417 22413 22422 22431
subst 22412 22413 22393 22416 22432
refl 22408
law 22434
subst 22411 22407 22393 22433 22435
+ 22390 1
+ 22189 22423
= 22437 22438
+ 22398 5
+ 22440 1
= 22441 22399
all 22442
spec 23 22174 3033
spec 22443 22175 22444
spec 22439 51 22445
subst 22392 22408 22394 22436 22446
subst 22392 22394 22177 22406 22447
s 22176
= 1 22391
+ 22176 0
s 22451
+ 22390 0
s 22453
= 22454 208
add0 22176
law 22456
refl 22452
law 22458
subst 22455 22451 22176 22457 22459
addS 22176 0
law 22461
subst 22392 22452 22449 22460 22462
refl 22388
law 22464
subst 22450 22388 22449 22463 22465
= 22171 208
= 22170 1
+ 4012 5
+ 1 22469
* 17 22470
+ 4015 17
+ 5 22472
* 127 22473
= 22474 1
* 17 22469
+ 70 22476
* 127 22472
+ 163 22478
= 22479 1
+ 5201 22476
+ 7930 22478
= 22482 10425
= 22478 1
* 17 4012
+ 22485 69
* 127 4015
+ 22487 1023
= 22488 1
+ 22174 69
+ 22189 1023
= 22491 22198
refl 22490
law 22493
subst 22492 69 4011 12853 22494
+ 1 1023
= 22488 22496
= 22487 1
* 17 4011
* 1 22499
* 5 21602
= 22501 59
= 21602 1
* 4011 17
spec 15565 17 15566
* 69 17
= 21608 4014
refl 22506
law 22508
subst 22507 69 4011 12853 22509
= 1 21608
spec 15575 17 15576
subst 22511 22506 22499 22512 22509
subst 22503 22506 22504 22510 22513
subst 22503 22504 22173 22505 22514
refl 22500
law 22516
subst 22502 22499 22173 22515 22517
* 5201 4011
spec 13581 4011 13582
* 70 4011
* 163 1823
= 22522 13536
refl 22521
law 22524
subst 22523 70 5201 10432 22525
= 1 22522
spec 13463 4011 13592
subst 22527 22521 22485 22528 22525
subst 22498 22521 22519 22526 22529
subst 22498 22519 22500 22520 22530
subst 22498 22500 22174 22518 22531
refl 22486
law 22533
subst 22497 22485 22174 22532 22534
subst 22489 22490 22187 22495 22535
+ 4015 1
* 127 22537
+ 22487 734
= 22538 22539
spec 21138 4012 21139
spec 22540 5 22541
subst 22484 22486 22187 22536 22542
refl 22481
law 22544
subst 22483 22476 22187 22543 22545
+ 1 22478
= 22479 22547
refl 22477
law 22549
subst 22548 70 5201 10432 22550
subst 22480 22481 22193 22546 22551
spec 21138 1 21139
spec 20382 22469 22553
subst 22475 22477 22193 22552 22554
subst 22475 22193 22176 22207 22555
= 22170 734
= 22169 1
+ 22469 1
+ 22472 5
= 22560 1
+ 4012 13
+ 4015 8
+ 5 22537
= 22563 22564
* 17 2462
+ 22566 8
+ 22566 1
+ 5 22568
= 22567 22569
all 22570
spec 34 4012 3033
spec 22571 1 22572
spec 22565 5 22573
+ 4012 8
+ 4015 18
= 22576 22537
refl 22575
law 22578
subst 22577 8 13 9852 22579
+ 22472 1
+ 4015 25
= 22581 22582
+ 22566 5
+ 22584 1
= 22585 22567
all 22586
spec 23 4012 3033
spec 22587 5 22588
spec 22583 1 22589
subst 22561 22575 22562 22580 22590
subst 22561 22562 22470 22574 22591
= 22169 13
= 22168 1
* 5 10420
* 17 10851
= 22596 1
+ 5 4012
spec 7107 4012 7108
* 5 5201
+ 9745 22600
* 17 7930
+ 12999 22602
= 22603 1
+ 5 22600
+ 17 22602
= 22606 25
= 22602 1
* 64 17
* 59 17
* 69 127
= 22611 4014
refl 22610
law 22613
subst 22612 59 64 5839 22614
= 1 22611
spec 84 17 22256
subst 22616 22610 22600 22617 22614
subst 22608 22610 22609 22615 22618
subst 22608 22609 4012 4484 22619
refl 22605
law 22621
subst 22607 22600 4012 22620 22622
+ 1 22602
= 22603 22624
refl 22601
law 22626
subst 22625 9745 5 20392 22627
subst 22604 22605 22598 22623 22628
spec 20399 5201 20400
subst 22597 22601 22598 22629 22630
subst 22597 22598 22469 22599 22631
= 22168 70
refl 1069
law 22634
subst 22633 1068 10420 10463 22635
subst 22594 22595 22469 22632 22636
refl 1070
law 22638
subst 22593 1069 22469 22637 22639
subst 22558 22559 22470 22592 22640
refl 1071
law 22642
subst 22557 1070 22470 22641 22643
subst 22468 22471 22176 22556 22644
refl 1072
law 22646
subst 22467 1071 22176 22645 22647
subst 22172 22449 22388 22466 22648
subst 22172 22388 22177 22448 22649
subst 22172 22177 1074 22387 22650
gen 22651
gen 22652
gen 22653
mp 1078 22167 22654
intro 22655
* 17520 5
* 18413 1
s 22658
= 22657 22659
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
= 58 255
imp 22667 89
all 22668
spec 19181 208 3033
spec 475 1 3033
mp 475 22670 22671
= 128 142
imp 22673 89
all 22674
imp 22675 89
spec 13760 127 13761
= 11736 17
spec 1083 5 3033
+ 183 5
= 1 22680
= 22680 1
+ 7077 5
= 22683 1
spec 9725 1 9730
subst 22684 9060 9815 9855 22685
= 22680 13
refl 7
law 22688
subst 22687 6 7075 7129 22689
subst 22682 9726 9815 22686 22690
subst 22681 7 9815 22691 22689
subst 11739 9815 7 22692 11746
subst 11739 7 17 3033 22693
mp 22678 22679 22694
intro 22695
mp 1085 22677 22696
mp 22676 22697 3033
mp 1654 22672 22698
* 19323 5
s 22090
= 22700 22701
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
* 17520 1
* 17519 17519
* 17519 22710
s 22711
= 22709 22712
imp 22713 89
all 22714
= 371 17519
imp 22716 89
all 22717
imp 22718 89
spec 1021 1046 3033
= 371 261
imp 22721 89
all 22722
imp 22723 89
imp 710 22724
imp 14606 22725
spec 985 183 3033
spec 22726 255 22727
mp 14602 22728 19932
mp 3709 22729 3033
mp 22719 22720 22730
* 256 506
s 22732
* 22733 5
s 22075
= 22734 22735
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
* 253 17
* 253 19322
* 22743 22744
+ 22745 5
* 19323 22746
= 22747 22701
imp 22748 89
all 22749
imp 22750 89
* 276 17519
* 3808 22752
+ 22753 1
spec 22740 22754 3033
* 17520 22754
* 18413 22753
s 22757
= 22756 22758
spec 22749 22753 3033
= 22747 1
* 17520 22753
+ 22762 22709
* 19323 22745
+ 22764 22700
= 22765 1
+ 22762 22712
* 19322 19322
* 19322 22768
s 22769
+ 22764 22770
= 22771 1
* 1155 22753
s 22773
+ 22762 22774
* 18326 22745
s 22776
+ 22764 22777
= 22778 1
+ 17520 1155
* 22780 22753
s 22781
+ 19323 18326
* 22783 22745
s 22784
* 1 22745
s 22786
= 22785 22787
= 1 18441
= 18441 1
+ 276 183
* 22791 500
s 22792
+ 253 276
* 22794 391
s 22795
= 22796 1
+ 17519 1155
s 22798
= 1 22783
+ 19323 1
+ 19322 1
s 22802
= 22801 22803
spec 11 17519 3033
spec 22804 1155 22805
refl 22780
law 22807
subst 22800 22780 22799 22806 22808
= 22796 208
* 22794 1
+ 264 281
= 22811 22812
+ 256 5
* 22814 1
* 256 1
+ 22816 59
= 22815 22817
all 22818
spec 80 276 3033
spec 22819 183 22820
spec 22813 500 22821
refl 22793
law 22823
subst 22810 22792 22798 22822 22824
subst 22797 22799 22780 22809 22825
s 3867
= 18441 22827
+ 276 17
s 22829
= 1 22794
addS 276 17
law 22832
refl 22791
law 22834
subst 22831 22791 22830 22833 22835
= 256 208
+ 253 127
= 1 22838
refl 22829
law 22840
subst 22839 22829 142 3033 22841
refl 253
law 22843
subst 22837 142 22829 22842 22844
subst 20527 22830 22791 22836 22845
refl 18413
law 22847
subst 22828 253 22791 22846 22848
subst 22790 22793 22780 22826 22849
subst 22789 18413 22780 22850 22848
refl 22782
law 22852
subst 22788 22780 18413 22851 22853
+ 22762 22773
s 22855
+ 22764 22776
s 22857
= 22858 208
= 1 22784
* 22783 1
* 19323 1
* 18326 1
+ 22862 22863
= 22861 22864
+ 22733 5
* 22866 1
* 22733 1
+ 22868 59
= 22867 22869
all 22870
spec 80 17520 3033
spec 22871 1155 22872
spec 22865 22753 22873
refl 22781
law 22875
subst 22860 22781 22855 22874 22876
refl 22856
law 22878
subst 22859 22855 22781 22877 22879
addS 22762 22773
law 22881
subst 22779 22856 22782 22880 22882
subst 22779 22782 22758 22854 22883
+ 22764 208
= 22771 22885
= 1 22776
= 22776 1
* 183 3808
* 500 22752
* 22889 22890
* 391 22744
* 1 22892
= 22893 22769
* 276 22743
= 1 22895
= 22895 1
* 276 14678
* 276 17
* 253 22899
= 22900 264
refl 22898
law 22902
subst 22901 14678 500 3033 22903
+ 4015 7930
+ 4011 22905
+ 5 22906
= 1 22900
= 22900 1
* 8725 9697
* 8778 20940
= 22911 1
+ 9697 22905
+ 20940 1
+ 17 7055
= 22914 22915
spec 20277 4011 20278
spec 22916 22905 22917
* 51 9697
* 127 9697
+ 22919 22920
* 51 20940
* 142 20940
+ 22922 22923
= 22924 1
+ 9697 22920
+ 20940 22923
= 22927 22914
= 22923 1
+ 7930 4015
spec 10763 4015 10764
* 127 4011
+ 163 22932
* 142 1823
+ 161 22934
= 22935 1
+ 7930 22932
+ 1818 22934
= 22938 10761
= 22934 1
* 5 1023
* 17 1686
= 22942 70
refl 22941
law 22944
subst 22943 1023 1823 13545 22945
* 7930 17
spec 13460 17 13466
* 163 17
* 161 127
= 22950 4014
refl 22949
law 22952
subst 22951 163 7930 10833 22953
= 1 22950
spec 13475 17 13476
subst 22955 22949 22932 22956 22953
subst 22940 22949 22947 22954 22957
subst 22940 22947 22941 22948 22958
subst 22940 22941 4015 22946 22959
refl 22937
law 22961
subst 22939 22932 4015 22960 22962
+ 1 22934
= 22935 22964
refl 22933
law 22966
subst 22965 163 7930 10833 22967
subst 22936 22937 22930 22963 22968
* 142 25
+ 161 1592
= 22970 22971
* 255 8
+ 1557 1559
= 22973 22974
all 22975
spec 74 127 3033
spec 22976 5 22977
spec 22972 4011 22978
subst 22929 22933 22930 22969 22979
subst 22929 22930 22905 22931 22980
refl 22926
law 22982
subst 22928 22920 22905 22981 22983
+ 1 22923
= 22924 22985
= 22922 1
* 51 4011
+ 372 22988
+ 5908 21680
= 22990 1
+ 5 22988
+ 17 21680
= 22993 25
spec 56 4011 3033
refl 22992
law 22996
subst 22994 22988 4011 22995 22997
+ 1 21680
= 22990 22999
refl 22989
law 23001
subst 23000 372 5 8030 23002
subst 22991 22992 9697 22998 23003
spec 21700 4011 21701
subst 22987 22989 9697 23004 23005
refl 22921
law 23007
subst 22986 22919 9697 23006 23008
subst 22925 22926 22913 22984 23009
spec 21790 9697 21791
subst 22912 22921 22913 23010 23011
subst 22912 22913 22907 22918 23012
* 8725 14678
* 8778 22899
= 23015 21788
= 22899 1
* 7077 5
* 8725 17
= 23019 1
+ 372 69
+ 5908 1023
= 23022 1
+ 5 69
+ 17 1023
= 23025 25
refl 23024
law 23027
subst 23026 69 4011 12853 23028
= 23022 22496
refl 23021
law 23031
subst 23030 372 5 8030 23032
subst 23023 23024 9697 23029 23033
= 21770 21773
spec 7098 17 7099
spec 23035 5 23036
subst 23020 23021 9697 23034 23037
= 22899 5201
refl 14678
law 23040
subst 23039 183 7077 8768 23041
subst 23017 23018 9697 23038 23042
refl 23014
law 23044
subst 23016 14678 9697 23043 23045
* 1 22899
= 22900 23047
subst 23048 276 8725 21285 22903
subst 22909 23014 22910 23046 23049
subst 22909 22910 22907 23013 23050
subst 22908 22898 22907 23051 22903
+ 5 7930
* 7077 23053
+ 17 1818
* 8725 23055
= 23056 1
+ 4011 4015
+ 23053 23058
+ 1823 22566
+ 23055 23060
= 23061 1
+ 7930 23058
+ 5 23063
+ 1818 23060
+ 17 23065
= 23066 25
= 23065 1
+ 4011 22930
+ 1818 22566
+ 1823 23070
= 23071 7055
refl 23069
law 23073
subst 23072 22930 22905 22931 23074
+ 1818 7055
+ 1823 10761
= 23076 23077
spec 10776 4011 10777
spec 23078 4015 23079
subst 23068 23069 22906 23075 23080
refl 23064
law 23082
subst 23067 23063 22906 23081 23083
+ 23055 1
+ 17 10761
= 23085 23086
spec 20277 7930 20278
spec 23087 23058 23088
subst 23062 23064 22907 23084 23089
* 51 23053
* 17 23053
+ 23091 23092
* 51 23055
* 127 23055
+ 23094 23095
= 23096 1
+ 23053 23092
+ 23055 23095
= 23099 23085
= 23095 1
+ 69 22602
* 127 1818
+ 1023 23103
= 23104 1
+ 4011 22602
+ 1823 23103
= 23107 7055
= 23103 1
* 4011 127
spec 15565 127 15566
* 1023 142
= 23112 5109
refl 22611
law 23114
subst 23113 69 4011 12853 23115
= 1 23112
spec 15575 127 15576
subst 23117 22611 22602 23118 23115
subst 23109 22611 23110 23116 23119
subst 23109 23110 4015 23111 23120
refl 23106
law 23122
subst 23108 22602 4015 23121 23123
+ 1 23103
= 23104 23125
refl 23102
law 23127
subst 23126 69 4011 12853 23128
subst 23105 23106 23058 23124 23129
* 127 25
+ 1023 734
= 23131 23132
spec 21138 5 21139
spec 23133 7930 23134
subst 23101 23102 23058 23130 23135
refl 23098
law 23137
subst 23100 23092 23058 23136 23138
+ 1 23095
= 23096 23140
= 23094 1
+ 372 22316
* 51 1818
+ 5908 23144
= 23145 1
+ 5 22316
+ 17 23144
= 23148 25
spec 56 7930 3033
refl 23147
law 23151
subst 23149 22316 7930 23150 23152
+ 1 23144
= 23145 23154
refl 23143
law 23156
subst 23155 372 5 8030 23157
subst 23146 23147 23053 23153 23158
spec 21700 7930 21701
subst 23142 23143 23053 23159 23160
refl 23093
law 23162
subst 23141 23091 23053 23161 23163
subst 23097 23098 23059 23139 23164
spec 23035 23053 23036
subst 23057 23093 23059 23165 23166
subst 23057 23059 22907 23090 23167
* 7077 3808
* 8725 22743
= 23170 21770
= 22743 1
* 8725 5
* 8778 17
= 23174 1
+ 372 163
+ 5908 161
= 23177 1
+ 5 163
+ 17 161
= 23180 25
refl 23179
law 23182
subst 23181 163 7930 10833 23183
+ 1 161
= 23177 23185
refl 23176
law 23187
subst 23186 372 5 8030 23188
subst 23178 23179 23053 23184 23189
spec 21790 5 21791
subst 23175 23176 23053 23190 23191
= 22743 5201
refl 3808
law 23194
subst 23193 276 8725 21285 23195
subst 23172 23173 23053 23192 23196
refl 23169
law 23198
subst 23171 3808 23053 23197 23199
* 1 22743
= 22895 23201
refl 22889
law 23203
subst 23202 183 7077 8768 23204
subst 22897 23169 23054 23200 23205
subst 22897 23054 22907 23168 23206
subst 22897 22907 22898 23052 23207
subst 22897 22898 17519 22904 23208
subst 22896 22889 17519 23209 23204
* 19322 1
= 23211 22769
= 1 22892
= 22892 1
* 500 276
* 23215 17519
* 391 253
* 23217 19322
* 1 19322
= 23218 23219
spec 3896 276 3897
refl 23216
law 23222
subst 23220 23215 17519 23221 23223
= 1 23218
* 23217 1
* 391 264
= 23226 23227
spec 3946 276 3947
spec 23228 17519 23229
subst 23225 23216 22890 23230 23223
subst 23214 23216 22710 23224 23231
refl 22890
law 23233
subst 23213 22890 22710 23232 23234
refl 22711
law 23236
subst 23212 22710 22890 23235 23237
subst 22894 17519 22889 23210 23238
* 22743 1
* 18326 23240
* 22895 3895
= 23241 23242
* 18372 59
* 261 4282
= 23244 23245
all 23246
* 256 17
* 23248 59
* 572 70
= 23249 23250
all 23251
all 23252
spec 1029 183 3033
spec 23253 500 23254
spec 23247 3808 23255
spec 23243 22752 23256
subst 22888 22891 22711 23239 23257
refl 22773
law 23259
subst 22887 22773 22711 23258 23260
refl 22767
law 23262
subst 22886 22711 22773 23261 23263
subst 22772 22775 22758 22884 23264
+ 22764 1
= 22765 23266
refl 22763
law 23268
subst 23267 22709 22712 3033 23269
subst 22766 22767 22758 23265 23270
+ 22745 1
* 19323 23272
+ 22764 22862
= 23273 23274
* 22733 8
+ 22734 22868
= 23276 23277
all 23278
spec 74 17520 3033
spec 23279 22753 23280
spec 23275 1 23281
subst 22761 22763 22758 23271 23282
mp 22759 22760 23283
intro 23284
mp 22751 22755 23285
intro 23286
mp 22742 3033 23287
intro 23288
gen 23289
mp 22715 22731 23290
intro 23291
dne 23292
mp 22708 3033 23293
intro 23294
gen 23295
mp 22669 22699 23296
intro 23297
dne 23298
mp 22666 3033 23299
intro 23300
gen 23301
mp 248 3033 23302
intro 23303
dne 23304
intro 23305
intro 23306
intro 23307
intro 23308
gen 23309
gen 23310
gen 23311
gen 23312
mp 1067 22656 23313
intro 23314
* 1686 69
= 23316 1
* 127 83
* 127 69
* 142 23319
= 23320 1
* 127 4480
* 161 163
= 1 23323
spec 13475 70 13476
refl 1025
law 23326
subst 23324 1025 23322 23325 23327
= 23320 1592
= 23319 1
* 17 163
= 1 23331
= 23331 1
= 23331 70
refl 4480
law 23335
subst 23334 70 5201 10432 23336
subst 23333 22600 4012 22620 23337
subst 23332 4480 4012 23338 23336
* 17 64
= 22932 1
* 1 69
= 22941 59
refl 23342
law 23344
subst 23343 69 4011 12853 23345
* 5201 5
spec 13581 5 13582
* 70 5
= 22949 5201
refl 23349
law 23351
subst 23350 70 5201 10432 23352
= 1 22949
spec 13463 5 13592
subst 23354 23349 23340 23355 23352
subst 23341 23349 23347 23353 23356
subst 23341 23347 23342 23348 23357
subst 23341 23342 4012 23346 23358
= 23319 734
refl 83
law 23361
subst 23360 59 64 5839 23362
subst 23330 23340 4012 23359 23363
subst 23330 4012 4480 23339 23364
refl 23318
law 23366
subst 23329 83 4480 23365 23367
subst 23321 23322 1025 23328 23368
spec 21616 59 21617
subst 23317 23318 1025 23369 23370
gen 23371
gen 23372
gen 23373
gen 23374
mp 1030 23315 23375
intro 23376
* 17 868
s 23378
= 14681 23379
imp 23380 89
all 23381
imp 23382 89
s 59
* 6 23384
= 23385 1016
spec 23381 23384 3033
s 64
* 208 23388
* 1 1
* 1 23390
s 23391
= 23389 23392
* 6 5
s 23394
* 404 23395
= 23396 1
+ 23390 23391
+ 23390 23398
+ 23390 23399
+ 1 23400
+ 1 23401
+ 1 23402
+ 51 23403
+ 51 23404
* 208 208
* 208 23406
s 23407
* 6 769
s 23409
= 1 23410
= 23410 1
+ 23404 51
+ 766 1015
+ 766 23414
+ 766 23415
+ 5 23416
+ 5 23417
+ 5 23418
+ 51 23419
+ 23420 51
= 23421 1
+ 23403 51
+ 51 23423
+ 23419 51
+ 51 23425
= 23426 371
= 23425 1
+ 51 23402
+ 1 23429
spec 9061 23402 9063
+ 23402 51
+ 1 23432
+ 23418 51
+ 5 23434
= 23435 8
= 23434 1
+ 51 23401
+ 1 23438
spec 9061 23401 9063
+ 23401 51
+ 1 23441
+ 23417 51
+ 5 23443
= 23444 8
= 23443 1
+ 51 23400
+ 1 23447
spec 9061 23400 9063
+ 23400 51
+ 1 23450
+ 23416 51
+ 5 23452
= 23453 8
= 23452 1
+ 51 23399
+ 23390 23456
+ 766 371
+ 51 775
= 23458 23459
+ 868 8
+ 5 869
= 23461 23462
all 23463
spec 34 23390 3033
spec 23464 51 23465
spec 23460 23399 23466
+ 23399 51
+ 23390 23468
+ 23415 51
+ 766 23470
= 23471 775
= 23470 1
+ 51 23398
+ 23390 23474
spec 23460 23398 23466
+ 23398 51
+ 23390 23477
+ 23414 51
+ 766 23479
= 23480 775
= 23479 1
+ 51 23391
+ 23390 23483
spec 23460 23391 23466
+ 23391 51
+ 23390 23486
+ 1015 51
+ 766 23488
= 23489 775
+ 1015 1
+ 1 1015
= 23491 23492
spec 15 23391 3033
spec 23493 51 23494
refl 23487
law 23496
subst 23490 23486 23483 23495 23497
+ 23414 1
+ 766 23491
= 23499 23500
+ 868 5
+ 23502 1
= 23503 23461
all 23504
spec 23 23390 3033
spec 23505 23391 23506
spec 23501 51 23507
subst 23482 23487 23484 23498 23508
subst 23482 23484 23474 23485 23509
refl 23478
law 23511
subst 23481 23477 23474 23510 23512
+ 23415 1
+ 766 23499
= 23514 23515
spec 23505 23398 23506
spec 23516 51 23517
subst 23473 23478 23475 23513 23518
subst 23473 23475 23456 23476 23519
refl 23469
law 23521
subst 23472 23468 23456 23520 23522
+ 23416 1
+ 766 23514
= 23524 23525
spec 23505 23399 23506
spec 23526 51 23527
subst 23455 23469 23457 23523 23528
subst 23455 23457 23447 23467 23529
refl 23451
law 23531
subst 23454 23450 23447 23530 23532
+ 23417 1
+ 5 23524
= 23534 23535
spec 22 23400 9074
spec 23536 51 23537
subst 23446 23451 23448 23533 23538
subst 23446 23448 23438 23449 23539
refl 23442
law 23541
subst 23445 23441 23438 23540 23542
+ 23418 1
+ 5 23534
= 23544 23545
spec 22 23401 9074
spec 23546 51 23547
subst 23437 23442 23439 23543 23548
subst 23437 23439 23429 23440 23549
refl 23433
law 23551
subst 23436 23432 23429 23550 23552
+ 23419 1
+ 5 23544
= 23554 23555
spec 22 23402 9074
spec 23556 51 23557
subst 23428 23433 23430 23553 23558
subst 23428 23430 23404 23431 23559
refl 23424
law 23561
subst 23427 23423 23404 23560 23562
+ 23420 1
+ 51 23554
= 23564 23565
spec 9728 23403 9729
spec 23566 51 23567
subst 23422 23424 23405 23563 23568
s 23404
= 1 23421
+ 23404 0
s 23572
+ 23420 0
s 23574
= 23575 208
add0 23404
law 23577
refl 23573
law 23579
subst 23576 23572 23404 23578 23580
addS 23404 0
law 23582
subst 23422 23573 23570 23581 23583
refl 23413
law 23585
subst 23571 23413 23570 23584 23586
= 23410 208
= 23409 1
+ 1 23390
+ 1 23590
+ 51 23591
* 371 23592
+ 5 766
+ 5 23594
+ 51 23595
* 7075 23596
= 23597 1
+ 1 23399
+ 23592 23599
+ 5 23415
+ 23596 23601
= 23602 1
+ 23591 23599
+ 51 23604
+ 23595 23601
+ 51 23606
= 23607 371
= 23606 1
+ 23590 23599
+ 1 23610
+ 23594 23601
+ 5 23612
= 23613 8
= 23612 1
+ 23390 23599
+ 1 23616
+ 766 23601
+ 5 23618
= 23619 8
+ 766 8
+ 5 775
= 23621 23622
spec 23464 1 23465
spec 23623 23399 23624
refl 23617
law 23626
subst 23620 23616 23401 23625 23627
+ 23594 1
= 23629 23622
spec 22 23390 9074
spec 23630 23599 23631
subst 23615 23617 23402 23628 23632
refl 23611
law 23634
subst 23614 23610 23402 23633 23635
+ 23595 1
+ 5 23629
= 23637 23638
spec 22 23590 9074
spec 23639 23599 23640
subst 23609 23611 23403 23636 23641
refl 23605
law 23643
subst 23608 23604 23403 23642 23644
+ 23596 1
+ 51 23637
= 23646 23647
spec 9728 23591 9729
spec 23648 23599 23649
subst 23603 23605 23404 23645 23650
* 51 23592
* 1 23592
+ 23652 23653
* 51 23596
* 5 23596
+ 23655 23656
= 23657 1
+ 23592 23653
+ 23596 23656
= 23660 23646
= 23656 1
* 1 23591
+ 52 23663
* 5 23595
+ 9745 23665
= 23666 1
+ 1 23663
+ 5 23665
= 23669 8
= 23665 1
* 1 23590
+ 23390 23672
* 5 23594
+ 766 23674
= 23675 775
* 5 8
+ 766 59
= 23677 23678
spec 73 1 9755
spec 23679 23390 23680
refl 23673
law 23682
subst 23676 23672 23398 23681 23683
spec 23679 23590 23680
subst 23671 23673 23399 23684 23685
refl 23668
law 23687
subst 23670 23663 23399 23686 23688
+ 1 23665
= 23666 23690
refl 23664
law 23692
subst 23691 52 1 9748 23693
subst 23667 23668 23599 23689 23694
spec 9754 23591 9756
subst 23662 23664 23599 23695 23696
refl 23659
law 23698
subst 23661 23653 23599 23697 23699
+ 1 23656
= 23657 23701
= 23655 1
* 51 23591
+ 754 23704
* 51 23595
+ 754 23706
= 23707 1
+ 51 23704
+ 51 23706
= 23710 371
= 23706 1
* 51 23590
+ 55 23713
* 51 23594
+ 372 23715
= 23716 1
+ 1 23713
+ 5 23715
= 23719 8
= 23715 1
* 51 23390
+ 55 23722
* 51 766
+ 372 23724
= 23725 1
+ 1 23722
+ 5 23724
= 23728 8
spec 56 23390 3033
refl 23727
law 23731
subst 23729 23722 23390 23730 23732
+ 1 23724
= 23725 23734
refl 23723
law 23736
subst 23735 55 1 5945 23737
subst 23726 23727 23590 23733 23738
spec 9787 1 9788
spec 9786 23390 23740
subst 23721 23723 23590 23739 23741
refl 23718
law 23743
subst 23720 23713 23590 23742 23744
+ 1 23715
= 23716 23746
refl 23714
law 23748
subst 23747 55 1 5945 23749
subst 23717 23718 23591 23745 23750
spec 9786 23590 23740
subst 23712 23714 23591 23751 23752
refl 23709
law 23754
subst 23711 23704 23591 23753 23755
+ 1 23706
= 23707 23757
refl 23705
law 23759
subst 23758 754 51 9776 23760
subst 23708 23709 23592 23756 23761
spec 9783 23591 9789
subst 23703 23705 23592 23762 23763
refl 23654
law 23765
subst 23702 23652 23592 23764 23766
subst 23658 23659 23600 23700 23767
spec 7097 23592 7948
subst 23598 23654 23600 23768 23769
subst 23598 23600 23404 23651 23770
* 371 23406
* 7075 769
= 23773 7095
= 769 1
* 371 371
* 7075 7075
= 23777 1
+ 371 23590
spec 9727 23590 10799
* 1 371
+ 9781 23781
* 5 7075
+ 9733 23783
= 23784 1
+ 371 23781
+ 7075 23783
= 23787 9726
= 23783 1
+ 52 23390
+ 9745 766
+ 1 766
= 23791 23792
refl 23790
law 23794
subst 23793 52 1 9748 23795
spec 9754 1 9756
subst 23789 23790 23590 23796 23797
refl 23786
law 23799
subst 23788 23781 23590 23798 23800
+ 1 23783
= 23784 23802
= 9733 1
= 9765 1
+ 51 55
= 9768 371
refl 23806
law 23808
subst 23807 55 1 5945 23809
+ 1 372
= 9765 23811
refl 9782
law 23813
subst 23812 754 51 9776 23814
subst 23805 23806 371 23810 23815
spec 9783 1 9789
subst 23804 9782 371 23816 23817
refl 23782
law 23819
subst 23803 9781 371 23818 23820
subst 23785 23786 23779 23801 23821
spec 7097 371 7948
subst 23778 23782 23779 23822 23823
subst 23778 23779 23592 23780 23824
* 371 208
* 7075 6
= 23827 7095
refl 23826
law 23829
subst 23828 208 371 7973 23830
* 1 6
= 769 23832
refl 23406
law 23834
subst 23833 208 371 7973 23835
subst 23775 23826 23776 23831 23836
subst 23775 23776 23592 23825 23837
refl 23772
law 23839
subst 23774 23406 23592 23838 23840
* 1 769
= 23409 23842
refl 23407
law 23844
subst 23843 208 371 7973 23845
subst 23589 23772 23593 23841 23846
subst 23589 23593 23404 23771 23847
refl 23408
law 23849
subst 23588 23407 23404 23848 23850
subst 23412 23570 23413 23587 23851
subst 23412 23413 23405 23569 23852
subst 23411 23408 23405 23853 23850
+ 51 23590
* 10746 23855
+ 51 23594
* 10748 23857
= 23858 1
+ 1 23599
+ 51 23860
+ 23855 23861
+ 5 23601
+ 51 23863
+ 23857 23864
= 23865 1
+ 23590 23861
+ 51 23867
+ 23594 23864
+ 51 23869
= 23870 371
= 23869 1
+ 23390 23861
+ 1 23873
+ 766 23864
+ 5 23875
= 23876 8
= 23875 1
+ 23390 23860
+ 51 23879
+ 766 23863
+ 51 23881
= 23882 371
= 23881 1
spec 23623 23599 23624
subst 23884 23617 23402 23628 23885
refl 23880
law 23887
subst 23883 23879 23402 23886 23888
spec 23460 23860 23466
subst 23878 23880 23429 23889 23890
refl 23874
law 23892
subst 23877 23873 23429 23891 23893
spec 23630 23861 23631
subst 23872 23874 23430 23894 23895
subst 23872 23430 23404 23431 23896
refl 23868
law 23898
subst 23871 23867 23404 23897 23899
+ 23857 1
+ 51 23629
= 23901 23902
spec 9728 23590 9729
spec 23903 23861 23904
subst 23866 23868 23405 23900 23905
* 51 23855
* 371 23855
+ 23907 23908
* 51 23857
* 7075 23857
+ 23910 23911
= 23912 1
+ 23855 23908
+ 23857 23911
= 23915 23901
= 23911 1
+ 1 23398
+ 23855 23918
+ 5 23414
+ 23857 23920
= 23921 1
+ 23590 23918
+ 51 23923
+ 23594 23920
+ 51 23925
= 23926 371
= 23925 1
+ 23390 23918
+ 1 23929
+ 766 23920
+ 5 23931
= 23932 8
spec 23623 23398 23624
refl 23930
law 23935
subst 23933 23929 23599 23934 23936
spec 23630 23918 23631
subst 23928 23930 23860 23937 23938
refl 23924
law 23940
subst 23927 23923 23860 23939 23941
spec 23903 23918 23904
subst 23922 23924 23861 23942 23943
* 1 23855
+ 23907 23945
* 5 23857
+ 23910 23947
= 23948 1
+ 23855 23945
+ 23857 23947
= 23951 23901
= 23947 1
+ 52 23672
+ 9745 23674
= 23955 1
+ 1 23672
+ 5 23674
= 23958 8
refl 23957
law 23960
subst 23959 23672 23398 23681 23961
+ 1 23674
= 23955 23963
refl 23954
law 23965
subst 23964 52 1 9748 23966
subst 23956 23957 23918 23962 23967
spec 9754 23590 9756
subst 23953 23954 23918 23968 23969
refl 23950
law 23971
subst 23952 23945 23918 23970 23972
+ 1 23947
= 23948 23974
= 23910 1
+ 754 23713
+ 754 23715
= 23978 1
+ 51 23713
+ 51 23715
= 23981 371
refl 23980
law 23983
subst 23982 23713 23590 23742 23984
= 23978 23746
refl 23977
law 23987
subst 23986 754 51 9776 23988
subst 23979 23980 23855 23985 23989
spec 9783 23590 9789
subst 23976 23977 23855 23990 23991
refl 23946
law 23993
subst 23975 23907 23855 23992 23994
subst 23949 23950 23919 23973 23995
spec 7097 23855 7948
subst 23917 23946 23919 23996 23997
subst 23917 23919 23861 23944 23998
refl 23914
law 24000
subst 23916 23908 23861 23999 24001
+ 1 23911
= 23912 24003
refl 23909
law 24005
subst 24004 23907 23855 23992 24006
subst 23913 23914 23862 24002 24007
* 10748 1
+ 55 7095
= 24009 24010
spec 7098 371 7099
spec 24011 23855 24012
subst 23859 23909 23862 24008 24013
subst 23859 23862 23405 23906 24014
* 208 1
s 24016
* 10746 24017
* 10748 23395
= 24019 24009
= 23395 1
+ 23590 51
+ 23594 51
= 24023 1
+ 51 23390
+ 1 24025
spec 9061 23390 9063
+ 23390 51
+ 1 24028
+ 766 51
+ 5 24030
= 24031 8
= 775 23792
spec 15 23390 3033
spec 24033 51 24034
refl 24029
law 24036
subst 24032 24028 24025 24035 24037
spec 23630 51 23631
subst 24024 24029 24026 24038 24039
subst 24024 24026 23855 24027 24040
s 23590
= 1 24023
+ 23590 0
s 24044
+ 23594 0
s 24046
= 24047 208
add0 23590
law 24049
refl 24045
law 24051
subst 24048 24044 23590 24050 24052
addS 23590 0
law 24054
subst 24024 24045 24042 24053 24055
refl 24022
law 24057
subst 24043 24022 24042 24056 24058
= 23395 208
= 23394 1
* 371 1
* 7075 5
= 24063 1
+ 55 23390
+ 372 766
= 24066 23792
refl 24065
law 24068
subst 24067 55 1 5945 24069
spec 7097 1 7948
subst 24064 24065 23590 24070 24071
= 23394 64
refl 24016
law 24074
subst 24073 208 371 7973 24075
subst 24061 24062 23590 24072 24076
refl 24017
law 24078
subst 24060 24016 23590 24077 24079
subst 24021 24042 24022 24059 24080
subst 24021 24022 23855 24041 24081
refl 24018
law 24083
subst 24020 24017 23855 24082 24084
* 1 23395
= 23396 24086
* 10736 24017
refl 24088
law 24089
subst 24087 10736 10746 10825 24090
subst 23397 24018 23856 24085 24091
subst 23397 23856 23405 24015 24092
subst 23397 23405 23408 23854 24093
subst 23393 208 5 16767 24094
mp 23386 23387 24095
intro 24096
mp 23383 3033 24097
intro 24098
gen 24099
mp 211 16760 24100
intro 24101
dne 24102
intro 24103
gen 24104
mp 1022 23377 24105
intro 24106
spec 213 1 3033
mp 207 24108 14942
intro 24109
gen 24110
mp 1014 24107 24111
intro 24112
= 8 276
imp 24114 89
all 24115
imp 24116 89
imp 24117 668
imp 710 24118
all 24119
imp 24120 1002
imp 24121 89
imp 24122 89
imp 710 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 1010 24128
all 24129
imp 1444 668
imp 710 24131
all 24132
imp 24133 215
imp 24134 89
imp 24135 89
imp 710 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
ind 1010
= 59 183
imp 24143 89
all 24144
imp 24145 89
imp 1444 24146
imp 710 24147
all 24148
imp 117 89
imp 24149 24150
imp 24151 89
imp 24152 89
imp 475 24153
imp 24154 89
spec 24139 208 3033
mp 475 3033 22671
= 371 0
imp 24158 89
all 24159
imp 24160 89
spec 196 0 3033
spec 3727 1 3728
spec 3726 0 24163
mp 710 24164 3033
mp 1444 24165 3033
mp 24161 24162 24166
intro 24167
dne 24168
intro 24169
intro 24170
gen 24171
mp 24149 3033 24172
mp 117 24173 11323
intro 24174
mp 24152 24157 24175
intro 24176
mp 24155 24156 24177
intro 24178
mp 24141 24142 24179
= 8 253
imp 24181 89
all 24182
imp 24183 89
imp 24184 668
imp 710 24185
all 24186
imp 1202 89
imp 24187 24188
imp 24189 89
imp 24190 89
imp 710 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
* 5 183
= 371 24197
imp 24198 89
all 24199
imp 24200 89
* 17 276
= 59 24202
imp 24203 89
all 24204
imp 24205 89
imp 24117 24206
imp 710 24207
all 24208
= 128 24197
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
imp 24209 24214
imp 24215 89
imp 24216 89
imp 24201 24217
imp 24218 89
spec 24194 23832 3033
spec 985 1 3033
spec 984 6 24221
mp 710 24222 3033
spec 475 5 3033
mp 14961 24223 24224
mp 24201 3033 24225
imp 7067 89
spec 12984 183 12986
imp 1038 399
imp 710 24229
spec 24230 1 3033
mp 710 24231 3033
spec 656 17 13753
spec 224 183 22055
mp 24117 24234 3033
mp 24227 24235 3033
mp 293 24233 24236
mp 998 24232 24237
mp 668 24228 24238
mp 24206 3033 24239
intro 24240
= 64 24197
spec 24204 5 3033
= 5201 24202
subst 670 1 183 3033 5882
* 1 276
= 281 24246
spec 66 183 3033
spec 24247 5 24248
subst 24244 183 1 24245 24249
mp 24242 24243 24250
intro 24251
mp 24206 3033 24252
intro 24253
mp 24227 24241 24254
intro 24255
dne 24256
intro 24257
intro 24258
gen 24259
mp 24209 3033 24260
= 8 24197
imp 24262 89
all 24263
imp 24264 89
spec 18861 1 18862
spec 19852 23832 24266
mp 136 24267 3033
spec 716 1 3033
spec 715 6 24269
mp 14961 24270 24224
mp 24265 24268 24271
mp 24213 24261 24272
intro 24273
mp 24216 24226 24274
intro 24275
mp 24219 24220 24276
intro 24277
intro 24278
mp 136 3033 3033
intro 24280
intro 24281
mp 1003 3033 24282
intro 24283
dne 24284
mp 136 24279 24285
intro 24286
mp 1001 3033 3033
intro 24288
intro 24289
mp 1003 3033 24290
intro 24291
dne 24292
mp 1001 24287 24293
intro 24294
mp 1004 3033 3033
intro 24296
intro 24297
mp 1006 3033 24298
intro 24299
dne 24300
mp 1004 24295 24301
intro 24302
mp 1006 3033 19017
intro 24304
dne 24305
mp 710 24303 24306
intro 24307
mp 1007 24308 3033
mp 24196 3033 24309
intro 24310
gen 24311
mp 1009 3033 24312
intro 24313
dne 24314
intro 24315
gen 24316
mp 24130 24180 24317
gen 24318
mp 1012 24113 24319
intro 24320
= 1592 1023
imp 24322 89
all 24323
imp 24324 89
* 127 64
= 24326 69
spec 24323 64 3033
* 142 4011
= 24329 1
* 734 5
* 1590 17
= 24332 5201
refl 24331
law 24334
subst 24333 734 17 3033 24335
= 1 24332
spec 13564 5 13565
subst 24337 24331 24326 24338 24335
subst 24330 24331 69 24336 24339
mp 24327 24328 24340
intro 24341
mp 24325 3033 24342
intro 24343
gen 24344
mp 737 3033 24345
intro 24346
dne 24347
intro 24348
gen 24349
gen 24350
gen 24351
mp 994 24321 24352
intro 24353
+ 754 1
= 24355 69
imp 24356 89
all 24357
imp 24358 89
= 24355 5
imp 24360 89
all 24361
imp 24362 89
imp 24363 710
imp 758 24364
spec 3727 754 3728
spec 24365 59 24366
= 51 754
imp 4714 710
spec 125 51 3033
spec 24369 754 24370
= 1 754
refl 754
law 24373
subst 24372 754 51 9776 24374
mp 24368 24371 24375
mp 758 24367 24376
= 24355 163
imp 24378 89
all 24379
imp 24380 89
imp 710 24381
imp 1140 24382
= 19912 1590
imp 24384 89
all 24385
imp 24386 89
imp 123 24387
imp 1034 24388
all 24389
spec 19927 5 19928
spec 24390 51 24391
spec 24383 1 24392
mp 841 24393 3033
mp 710 24394 3033
mp 24359 24377 24395
intro 24396
intro 24397
gen 24398
gen 24399
mp 986 24354 24400
intro 24401
= 0 379
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 377 24407
imp 24408 89
= 0 414
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
imp 412 24414
imp 24415 89
imp 2071 24416
imp 2071 89
= 0 428
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 427 24423
imp 24424 89
imp 24418 24425
imp 24426 89
imp 24417 24427
imp 24428 89
imp 19079 24429
imp 390 24430
all 24431
all 24432
imp 24409 89
imp 24433 24434
imp 24435 89
imp 24436 89
imp 24409 24437
imp 24438 89
imp 24439 89
all 24440
imp 24441 89
spec 975 0 3033
* 51 0
s 24444
= 371 24445
imp 24446 89
all 24447
imp 24448 89
* 1 24445
+ 24450 0
= 0 24451
imp 24452 89
all 24453
imp 24454 89
imp 24455 89
imp 24449 24456
imp 24457 89
* 183 0
s 24459
= 7 24460
imp 24461 89
all 24462
imp 24463 89
* 1 24460
+ 24465 5
= 0 24466
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
imp 24464 24471
imp 24472 89
* 406 0
s 24474
= 405 24475
imp 24476 89
all 24477
imp 24478 89
* 1 24475
+ 24480 6
= 0 24481
imp 24482 89
all 24483
imp 24484 89
imp 24485 89
imp 24479 24486
imp 24487 89
imp 1338 24488
= 7 24475
imp 24490 89
all 24491
imp 24492 89
+ 24480 5
= 0 24494
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
imp 24493 24499
imp 24500 89
imp 1339 24501
imp 24502 89
imp 24489 24503
imp 24504 89
imp 24473 24505
imp 390 24506
all 24507
all 24508
imp 24458 89
imp 24509 24510
imp 24511 89
imp 24512 89
imp 24458 24513
imp 24514 89
spec 24440 0 3033
+ 51 0
= 24517 24445
spec 24447 0 3033
= 24517 1
= 1 24445
= 24445 208
mul0 51
law 24523
refl 24445
law 24525
subst 24522 24444 0 24524 24526
subst 24521 24445 51 24527 24526
add0 51
law 24529
subst 24520 51 24445 24528 24530
mp 24518 24519 24531
intro 24532
mp 24449 3033 24533
* 0 24445
+ 24535 0
= 0 24536
spec 24453 0 3033
= 1 24536
= 24536 1
+ 0 0
add0 0
law 24542
= 24536 7959
= 24535 1
* 0 51
spec 49 51 3033
= 24535 48
refl 24535
law 24549
subst 24548 24445 51 24527 24550
subst 24545 24546 0 24547 24551
refl 24536
law 24553
subst 24544 24535 0 24552 24554
subst 24540 24541 0 24543 24555
subst 24539 24536 0 24556 24554
mp 24537 24538 24557
intro 24558
mp 24455 24534 24559
intro 24560
mp 24458 3033 24561
mp 24509 3033 19115
mp 24458 24563 24561
intro 24564
mp 24512 24562 24565
intro 24566
mp 24515 24516 24567
intro 24568
mp 24442 24443 24569
intro 24570
gen 24571
mp 978 24402 24572
intro 24573
+ 373 1
= 24575 69
imp 24576 89
all 24577
imp 24578 89
= 7 373
imp 24580 89
all 24581
imp 24582 89
= 184 17410
imp 24584 89
all 24585
imp 24586 89
+ 17410 1
= 24588 5
imp 24589 89
all 24590
imp 24591 89
imp 24592 201
imp 24587 24593
s 55
spec 3472 24595 3473
spec 24594 59 24596
= 208 24595
spec 10222 24595 10223
= 1 373
= 373 1
= 373 208
refl 24595
law 24603
subst 24602 55 1 5945 24604
subst 24601 208 7954 7972 24605
subst 24601 7954 371 7956 24606
subst 24600 24595 371 24607 24604
subst 7953 371 24595 24608 7973
mp 24598 24599 24609
mp 24583 24597 24610
= 1457 69
imp 24612 89
all 24613
imp 24614 89
= 24588 1023
imp 24616 89
all 24617
imp 24618 89
= 1655 5
imp 24620 89
all 24621
imp 24622 89
imp 24623 24592
imp 24619 24624
+ 17373 1
= 24626 17
imp 24627 89
all 24628
imp 24629 89
= 24626 5
imp 24631 89
all 24632
imp 24633 89
imp 123 24634
imp 24630 24635
all 24636
spec 140 24595 3033
spec 24637 59 24638
spec 24625 59 24639
= 24588 163
imp 24641 89
all 24642
imp 24643 89
imp 123 24644
imp 841 24645
imp 1903 24646
= 24588 1590
imp 24648 89
all 24649
imp 24650 89
imp 123 24651
imp 841 24652
imp 2501 24653
all 24654
all 24647
all 24656
spec 853 51 3033
spec 24657 5 24658
spec 24655 1 24659
spec 24647 1 24660
mp 828 3033 3033
intro 24662
intro 24663
mp 913 3033 24664
intro 24665
dne 24666
mp 828 24661 24667
mp 710 24668 14880
mp 107 24669 21828
mp 24579 24640 24670
= 59 59
= 69 1
imp 24673 24623
spec 125 59 3033
spec 24674 59 24675
mp 24672 24676 5841
mp 24615 24671 24677
mp 24579 24611 24678
intro 24679
intro 24680
gen 24681
gen 24682
mp 949 24574 24683
intro 24684
imp 249 940
all 24686
all 24687
imp 3441 940
spec 24687 208 3033
spec 24689 1 24690
mp 3437 24691 3445
gen 24692
intro 24693
all 24689
imp 24687 24695
all 24696
imp 3455 940
all 24698
ind 24687
mp 24699 24700 3483
spec 732 1 3033
imp 4715 664
imp 710 24703
spec 225 51 3033
spec 24704 1 24705
mp 710 24706 14880
refl 51
law 24708
subst 400 51 1 3033 24709
mp 400 3033 24710
intro 24711
mp 4715 24707 24712
mp 664 24702 24713
mp 677 24714 3033
imp 676 904
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 1085 940
spec 24721 1 3033
mp 249 24722 3033
spec 4716 1 4717
mp 664 24724 3033
mp 4714 24725 5883
intro 24726
mp 669 24723 24727
imp 606 89
imp 676 24729
imp 24730 89
imp 24731 89
all 24732
imp 24733 89
spec 24732 1 3033
imp 742 700
imp 12894 24736
spec 745 5 16888
spec 24737 17 24738
mp 668 24739 3033
mp 12894 24740 3033
mp 399 5864 24741
intro 24742
mp 24717 24735 24743
intro 24744
intro 24745
mp 668 24746 5861
intro 24747
mp 676 24748 5869
intro 24749
mp 936 24750 3033
mp 24734 3033 24751
intro 24752
gen 24753
mp 938 24728 24754
intro 24755
dne 24756
intro 24757
mp 249 3033 3033
intro 24759
intro 24760
mp 723 3033 24761
intro 24762
dne 24763
mp 249 24758 24764
intro 24765
mp 664 3033 3033
intro 24767
intro 24768
mp 723 3033 24769
intro 24770
dne 24771
mp 664 24766 24772
intro 24773
mp 724 3033 3033
intro 24775
intro 24776
mp 726 3033 24777
intro 24778
dne 24779
mp 724 24774 24780
intro 24781
mp 726 3033 5858
intro 24783
dne 24784
mp 668 24782 24785
intro 24786
mp 727 24787 3033
mp 24720 3033 24788
intro 24789
gen 24790
mp 729 24715 24791
intro 24792
dne 24793
mp 939 3033 24794
intro 24795
imp 92 89
imp 676 24797
imp 24798 89
spec 937 1 3033
mp 92 5864 16860
intro 24801
mp 24799 24800 24802
intro 24803
mp 939 3033 24804
intro 24805
mp 677 24796 24806
intro 24807
dne 24808
mp 939 3033 24809
intro 24810
* 659 1
= 24812 5
imp 24813 89
all 24814
imp 24815 89
imp 24816 89
imp 934 24817
imp 24818 89
spec 937 659 3033
mp 934 3033 3033
spec 102 659 3033
subst 24816 0 1 5964 24822
mp 24816 24821 24823
intro 24824
mp 24819 24820 24825
intro 24826
mp 939 3033 24827
intro 24828
mp 207 24811 24829
intro 24830
dne 24831
intro 24832
intro 24833
imp 1654 940
spec 24835 1 3033
mp 1085 24836 6032
intro 24837
gen 24838
mp 24687 24834 24839
intro 24840
gen 24841
intro 24842
gen 24843
mp 24697 24701 24844
mp 24688 24694 24845
mp 941 24685 24846
intro 24847
= 8 51
imp 24849 89
all 24850
imp 24851 89
imp 927 89
imp 24852 24853
imp 664 24854
all 24855
s 659
+ 24857 1
* 659 659
= 24858 24859
imp 24860 89
all 24861
imp 24862 89
= 24858 769
imp 24864 89
all 24865
imp 24866 89
imp 219 24853
imp 664 24868
all 24869
imp 24870 934
imp 24867 24871
imp 923 24872
spec 918 659 3033
spec 24873 51 24874
+ 659 0
= 24876 659
spec 921 0 3033
= 24876 1
+ 51 51
= 1 24880
= 24880 1
s 24517
= 24883 208
refl 24883
law 24885
subst 24884 24517 51 24530 24886
addS 51 0
law 24888
subst 24882 24883 659 24887 24889
refl 24880
law 24891
subst 24881 24880 659 24890 24892
refl 659
law 24894
subst 928 659 24880 24893 24895
+ 24880 0
add0 24880
law 24898
= 24876 7959
refl 24876
law 24901
subst 24900 659 24880 24893 24902
subst 24879 24897 24880 24899 24903
subst 24879 24880 659 24896 24904
mp 24877 24878 24905
intro 24906
mp 923 24875 24907
+ 24857 51
= 24909 24859
spec 24861 51 3033
= 24909 1
+ 51 24880
+ 51 24913
= 1 24859
= 24859 1
* 24880 24880
= 24917 1
+ 24880 24880
+ 24880 1
= 24920 10746
spec 9728 51 9729
spec 24921 24880 24922
* 51 24880
+ 24924 24924
= 24925 1
+ 24880 24924
= 24927 24920
= 24924 1
+ 754 754
= 24930 1
+ 51 754
= 24932 371
refl 24932
law 24934
subst 24933 754 51 9776 24935
+ 1 754
= 24930 24937
refl 24930
law 24939
subst 24938 754 51 9776 24940
subst 24931 24932 24880 24936 24941
spec 9783 51 9789
subst 24929 24930 24880 24942 24943
refl 24927
law 24945
subst 24928 24924 24880 24944 24946
+ 1 24924
= 24925 24948
refl 24925
law 24950
subst 24949 24924 24880 24944 24951
subst 24926 24927 24919 24947 24952
* 24880 1
+ 55 55
= 24954 24955
spec 7098 51 7099
spec 24956 24880 24957
subst 24918 24925 24919 24953 24958
subst 24918 24919 24914 24923 24959
* 24880 659
= 24961 24954
refl 24961
law 24963
subst 24962 659 24880 24893 24964
* 1 659
= 24859 24966
refl 24859
law 24968
subst 24967 659 24880 24893 24969
subst 24916 24961 24917 24965 24970
subst 24916 24917 24914 24960 24971
subst 24915 24859 24914 24972 24969
+ 24913 51
= 24974 1
+ 24880 51
+ 51 24976
= 24977 371
spec 24921 51 24922
refl 24977
law 24980
subst 24978 24976 24913 24979 24981
+ 24913 1
+ 51 24920
= 24983 24984
spec 9728 24880 9729
spec 24985 51 24986
subst 24975 24977 24914 24982 24987
= 24909 7954
= 24857 1
s 24880
= 1 24976
= 24976 1
s 24897
= 24994 208
refl 24994
law 24996
subst 24995 24897 24880 24899 24997
addS 24880 0
law 24999
subst 24993 24994 24991 24998 25000
refl 24976
law 25002
subst 24992 24976 24991 25001 25003
= 24857 208
refl 24857
law 25006
subst 25005 659 24880 24893 25007
subst 24990 24991 24976 25004 25008
subst 24990 24976 24913 24979 25009
refl 24909
law 25011
subst 24989 24857 24913 25010 25012
subst 24912 24974 24914 24988 25013
subst 24912 24914 24859 24973 25014
mp 24910 24911 25015
intro 25016
mp 24863 24908 25017
= 660 51
imp 25019 89
all 25020
imp 25021 89
spec 196 51 3033
imp 123 664
imp 828 25024
all 25025
spec 140 659 3033
spec 25026 1 25027
spec 25025 51 25028
mp 664 25029 3033
mp 24852 25030 3033
mp 25022 25023 25031
intro 25032
intro 25033
intro 25034
gen 25035
mp 24856 25018 25036
mp 934 24848 25037
intro 25038
= 775 142
imp 25040 89
all 25041
imp 25042 89
= 254 769
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 25043 25048
imp 25049 89
imp 25050 123
all 25051
imp 25052 904
imp 664 25053
all 25054
imp 25055 89
imp 828 25056
imp 25057 89
imp 914 25058
imp 25058 914
imp 25060 89
imp 25059 25061
spec 902 5 3033
mp 25060 3033 3033
intro 25064
intro 25065
mp 25062 25063 25066
intro 25067
dne 25068
imp 998 24729
imp 664 25070
spec 25071 1 3033
mp 664 25072 3033
imp 3469 89
imp 25074 998
spec 764 5 3033
spec 25075 1 25076
imp 25050 89
all 25078
spec 816 17 3033
= 254 142
imp 25081 89
all 25082
imp 25083 89
spec 196 127 3033
* 276 276
+ 25086 1
= 25087 142
imp 25088 89
all 25089
imp 25090 89
= 254 25086
imp 25092 89
all 25093
imp 25094 89
* 253 253
= 2824 25096
imp 25097 89
all 25098
imp 25099 89
+ 25096 1
= 25101 5
imp 25102 89
all 25103
imp 25104 89
imp 25105 14838
imp 25100 25106
= 2856 17
imp 25108 89
all 25109
imp 25110 89
= 2856 5
imp 25112 89
all 25113
imp 25114 89
imp 123 25115
imp 25111 25116
all 25117
* 183 183
spec 140 276 3033
spec 25118 25119 25120
spec 25107 127 25121
mp 25095 25122 3033
= 25087 766
imp 25124 89
all 25125
imp 25126 89
= 25101 868
imp 25128 89
all 25129
imp 25130 89
= 869 5
imp 25132 89
all 25133
imp 25134 89
imp 25135 25105
imp 25131 25136
* 256 256
+ 25138 1
= 25139 17
imp 25140 89
all 25141
imp 25142 89
= 25139 5
imp 25144 89
all 25145
imp 25146 89
imp 123 25147
imp 25143 25148
all 25149
spec 140 25119 3033
spec 25150 23390 25151
spec 25137 127 25152
= 25101 69
imp 25154 89
all 25155
imp 25156 89
imp 14610 25157
imp 19099 25158
= 2824 127
imp 25160 89
all 25161
imp 25162 89
+ 23248 1
= 25164 163
imp 25165 89
all 25166
imp 25167 89
imp 123 25168
imp 25163 25169
all 25170
= 2856 127
imp 25172 89
all 25173
imp 25174 89
* 501 17
+ 25176 1
= 25177 163
imp 25178 89
all 25179
imp 25180 89
imp 123 25181
imp 25175 25182
all 25183
all 25184
spec 172 183 3033
spec 25185 1 25186
spec 25171 183 25187
spec 25159 1 25188
imp 136 14610
imp 837 25190
= 2824 17
imp 25192 89
all 25193
imp 25194 89
imp 123 14838
imp 25195 25196
all 25197
spec 140 183 3033
spec 25198 5 25199
spec 25191 1 25200
mp 3465 25201 3033
= 775 255
imp 25203 89
all 25204
imp 25205 89
= 2824 769
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 25206 25211
imp 25212 89
imp 25213 136
spec 25214 1 3033
mp 25050 25215 3033
mp 123 25202 25216
mp 3469 25189 25217
mp 3469 25218 25217
mp 25127 25153 25219
mp 25043 3033 3033
intro 25221
intro 25222
mp 25049 3033 25223
intro 25224
dne 25225
mp 25043 25220 25226
mp 25091 25123 25227
mp 25084 25085 25228
mp 89 3033 25229
intro 25230
gen 25231
mp 25079 25080 25232
intro 25233
dne 25234
intro 25235
mp 762 25077 25236
mp 219 25073 25237
mp 399 25238 3033
intro 25239
intro 25240
intro 25241
gen 25242
mp 25055 24662 25243
intro 25244
mp 25058 25069 25245
intro 25246
intro 25247
intro 25248
gen 25249
gen 25250
mp 919 25039 25251
intro 25252
mp 675 3033 24769
intro 25254
dne 25255
mp 664 3033 25256
imp 884 89
all 25258
spec 816 5 3033
imp 3469 677
imp 1903 25261
imp 742 25262
spec 832 5 3033
spec 25263 17 25264
mp 12894 25265 3033
mp 828 25266 3033
imp 201 3469
imp 14666 25268
spec 19102 208 19103
spec 25269 17 25270
spec 19838 1 19839
imp 25050 136
spec 25273 1 3033
mp 884 25274 3033
mp 123 25272 25275
mp 188 25271 25276
imp 25050 1654
spec 866 17 3033
mp 1903 25279 9574
spec 25278 1 25280
mp 884 25281 3033
mp 1085 25277 25282
mp 1304 25267 25283
mp 1909 25284 3033
mp 89 3033 25285
intro 25286
gen 25287
mp 25259 25260 25288
intro 25289
dne 25290
intro 25291
intro 25292
intro 25293
gen 25294
mp 894 25257 25295
intro 25296
intro 25297
mp 898 3033 25298
mp 664 24702 3033
mp 677 25300 3033
imp 25213 123
all 25302
imp 25303 24729
imp 664 25304
spec 25305 1 3033
mp 1903 9568 3033
mp 1140 9566 25307
mp 9565 25308 9577
intro 25309
mp 1790 5846 25310
mp 206 25311 14877
intro 25312
mp 3711 14876 25313
mp 710 24706 25314
imp 3469 1703
spec 204 5 3033
spec 25316 17 25317
mp 1304 25318 3033
subst 13691 51 1 5883 20392
subst 5836 59 5 25320 5841
subst 1702 59 17 3033 25321
mp 1740 25319 25322
intro 25323
mp 400 25324 24710
intro 25325
mp 4715 25315 25326
mp 664 25306 25327
= 869 142
imp 25329 89
all 25330
imp 25331 89
+ 20937 1
= 25333 255
imp 25334 89
all 25335
imp 25336 89
imp 25337 25214
= 869 500
imp 25339 89
all 25340
imp 25341 89
= 775 500
imp 25343 89
all 25344
imp 25345 89
= 2856 769
imp 25347 89
all 25348
imp 25349 89
imp 25350 89
imp 25346 25351
imp 25352 89
imp 25353 123
imp 25342 25354
all 25355
spec 888 127 3033
spec 25356 5 25357
spec 25338 1 25358
all 1657
imp 25360 89
= 869 1023
imp 25362 89
all 25363
imp 25364 89
= 25333 1686
imp 25366 89
all 25367
imp 25368 89
= 14300 5
imp 25370 89
all 25371
imp 25372 89
= 25333 5
imp 25374 89
all 25375
imp 25376 89
imp 25373 25377
imp 25369 25378
+ 20958 1
= 25380 17
imp 25381 89
all 25382
imp 25383 89
= 25380 5
imp 25385 89
all 25386
imp 25387 89
imp 123 25388
imp 25384 25389
all 25390
spec 140 766 3033
spec 25391 69 25392
spec 25379 127 25393
= 25333 1590
imp 25395 89
all 25396
imp 25397 89
imp 136 25398
imp 22676 25399
= 143 255
imp 25401 89
all 25402
imp 25403 89
= 162 1557
imp 25405 89
all 25406
imp 25407 89
imp 123 25408
imp 25404 25409
all 25410
= 14205 163
imp 25412 89
all 25413
imp 25414 89
imp 123 25415
imp 14653 25416
all 25417
all 25418
spec 172 5 3033
spec 25419 17 25420
spec 25411 5 25421
spec 25400 5 25422
imp 132 89
imp 24188 1038
spec 221 17 3033
spec 25425 5 25426
mp 25424 25427 3033
mp 1045 25423 25428
mp 13633 25429 13659
mp 25365 25394 25430
= 69 127
imp 14351 25373
spec 125 69 3033
spec 25433 127 25434
mp 25432 25435 3033
mp 25361 25431 25436
mp 25332 25359 25437
mp 25050 25438 3033
intro 25439
gen 25440
mp 25052 25328 25441
mp 399 25442 5845
mp 89 3033 25443
intro 25444
all 25273
spec 25305 5 3033
mp 828 25447 3033
= 25333 142
imp 25449 89
all 25450
imp 25451 89
= 25380 255
imp 25453 89
all 25454
imp 25455 89
imp 25213 1202
imp 25456 25457
spec 25356 17 25357
spec 25458 1 25459
= 25333 1023
imp 25461 89
all 25462
imp 25463 89
= 25380 1686
imp 25465 89
all 25466
imp 25467 89
imp 25373 25388
imp 25468 25469
+ 21027 1
= 25471 17
imp 25472 89
all 25473
imp 25474 89
= 25471 5
imp 25476 89
all 25477
imp 25478 89
imp 123 25479
imp 25475 25480
all 25481
spec 140 868 3033
spec 25482 69 25483
spec 25470 127 25484
= 25380 1590
imp 25486 89
all 25487
imp 25488 89
imp 1202 25489
imp 19901 25490
= 14205 1557
imp 25492 89
all 25493
imp 25494 89
imp 123 25495
imp 16483 25496
all 25497
= 8743 127
imp 25499 89
all 25500
imp 25501 89
= 16425 163
imp 25503 89
all 25504
imp 25505 89
imp 123 25506
imp 25502 25507
all 25508
all 25509
spec 172 17 3033
spec 25510 17 25511
spec 25498 17 25512
spec 25491 5 25513
mp 13637 25514 21936
mp 132 25515 3033
mp 25464 25485 25516
mp 25361 25517 25436
mp 25452 25460 25518
mp 25050 25519 3033
intro 25520
gen 25521
mp 25446 25448 25522
mp 12894 25523 3033
mp 89 3033 25524
intro 25525
mp 215 25445 25526
intro 25527
dne 25528
mp 89 3033 25529
intro 25530
gen 25531
mp 667 3033 25532
intro 25533
dne 25534
intro 25535
mp 249 25536 24764
intro 25537
mp 664 25538 24772
intro 25539
mp 724 25540 24780
intro 25541
mp 668 25542 24785
intro 25543
mp 727 25544 3033
mp 89 3033 25545
intro 25546
gen 25547
mp 729 25301 25548
intro 25549
dne 25550
intro 25551
dne 25552
intro 25553
mp 894 3033 3033
intro 25555
intro 25556
mp 896 3033 25557
intro 25558
dne 25559
mp 894 25554 25560
intro 25561
mp 896 3033 24769
intro 25563
dne 25564
mp 664 25562 25565
intro 25566
mp 897 25567 3033
intro 25568
mp 899 25299 25569
intro 25570
gen 25571
mp 903 25253 25572
intro 25573
spec 764 1 3033
spec 763 5 25575
= 444 127
imp 25577 89
all 25578
imp 25579 89
spec 196 17 3033
+ 769 1
= 25582 127
imp 25583 89
all 25584
imp 25585 89
= 254 25119
imp 25587 89
all 25588
imp 25589 89
+ 25119 1
= 25591 5
imp 25592 89
all 25593
imp 25594 89
imp 25595 14610
imp 25590 25596
spec 25198 23406 25199
spec 25597 17 25598
mp 881 3033 3033
intro 25600
intro 25601
mp 883 3033 25602
intro 25603
dne 25604
mp 881 25599 25605
= 25582 868
imp 25607 89
all 25608
imp 25609 89
= 25591 20937
imp 25611 89
all 25612
imp 25613 89
imp 25377 25595
imp 25614 25615
= 25087 17
imp 25617 89
all 25618
imp 25619 89
= 25087 5
imp 25621 89
all 25622
imp 25623 89
imp 123 25624
imp 25620 25625
all 25626
spec 140 23406 3033
spec 25627 766 25628
spec 25616 17 25629
= 25591 163
imp 25631 89
all 25632
imp 25633 89
imp 201 25634
imp 1304 25635
+ 22899 1
= 25637 1590
imp 25638 89
all 25639
imp 25640 89
imp 123 25641
imp 18528 25642
all 25643
+ 22743 1
= 25645 163
imp 25646 89
all 25647
imp 25648 89
imp 123 25649
imp 837 25650
all 25651
all 25652
spec 172 208 3033
spec 25653 5 25654
spec 25644 208 25655
spec 25636 5 25656
mp 249 25657 3033
mp 249 25658 3033
mp 25610 25630 25659
mp 873 25660 3033
mp 25586 25606 25661
mp 25580 25581 25662
intro 25663
mp 722 25576 25664
intro 25665
intro 25666
gen 25667
gen 25668
gen 25669
mp 889 25574 25670
intro 25671
imp 884 1085
imp 1903 25673
spec 863 5 3033
spec 25674 1 25675
mp 828 25676 3033
mp 794 25677 3033
intro 25678
gen 25679
intro 25680
gen 25681
mp 867 25672 25682
intro 25683
imp 1002 1085
spec 251 5 3033
spec 25685 1 25686
= 869 17
imp 25688 89
all 25689
imp 25690 89
= 184 868
imp 25692 89
all 25693
imp 25694 89
= 444 20937
imp 25696 89
all 25697
imp 25698 89
imp 25377 3469
imp 25699 25700
spec 19102 766 19103
spec 25701 5 25702
spec 859 5 3033
mp 828 25704 3033
mp 25695 25703 25705
= 869 766
imp 25707 89
all 25708
imp 25709 89
= 25333 868
imp 25711 89
all 25712
imp 25713 89
imp 25135 25377
imp 25714 25715
spec 25391 23390 25392
spec 25716 5 25717
= 25333 69
imp 25719 89
all 25720
imp 25721 89
imp 136 25722
imp 132 25723
spec 25419 1 25420
spec 170 5 25725
spec 25724 1 25726
mp 123 25727 3033
mp 123 25728 3033
mp 25710 25718 25729
mp 787 3033 3033
intro 25731
intro 25732
mp 793 3033 25733
intro 25734
dne 25735
mp 787 25730 25736
mp 25691 25706 25737
mp 19088 19089 25738
intro 25739
mp 215 25687 25740
intro 25741
intro 25742
gen 25743
gen 25744
mp 864 25684 25745
intro 25746
= 24575 766
imp 25748 89
all 25749
imp 25750 89
spec 24594 23390 24596
mp 24583 25752 24610
= 24588 868
imp 25754 89
all 25755
imp 25756 89
imp 25135 24592
imp 25757 25758
spec 24637 23390 24638
spec 25759 23390 25760
= 24588 69
imp 25762 89
all 25763
imp 25764 89
imp 123 25765
imp 841 25766
imp 828 25767
spec 24657 1 24658
spec 24656 1 25769
spec 25768 1 25770
mp 664 25771 3033
spec 3724 1 3729
mp 3722 25773 3731
mp 664 25774 3033
mp 710 25772 25775
mp 107 25776 21828
mp 25751 25761 25777
= 23390 23390
= 766 1
imp 25780 25135
spec 125 23390 3033
spec 25781 23390 25782
refl 23390
law 25784
mp 25779 25783 25785
mp 779 25778 25786
mp 25751 25753 25787
intro 25788
gen 25789
mp 860 25747 25790
intro 25791
= 843 22743
imp 25793 89
all 25794
imp 25795 89
= 3176 18717
imp 25797 89
all 25798
imp 25799 89
+ 18717 1
= 25801 5
imp 25802 89
all 25803
imp 25804 89
= 3176 5
imp 25806 89
all 25807
imp 25808 89
imp 25805 25809
imp 25800 25810
= 7274 17
imp 25812 89
all 25813
imp 25814 89
= 7274 5
imp 25816 89
all 25817
imp 25818 89
imp 123 25819
imp 25815 25820
all 25821
spec 140 10418 3033
spec 25822 3808 25823
spec 25811 70 25824
+ 161 51
+ 25826 1
= 25827 22743
imp 25828 89
all 25829
imp 25830 89
= 843 25826
imp 25832 89
all 25833
imp 25834 89
+ 3174 51
= 3176 25836
imp 25837 89
all 25838
imp 25839 89
+ 25836 1
= 25841 5
imp 25842 89
all 25843
imp 25844 89
imp 25845 25809
imp 25840 25846
spec 25822 10421 25823
spec 25847 3808 25848
= 10418 10421
= 842 1
imp 25851 25809
spec 125 10418 3033
spec 25852 10421 25853
= 1 25826
= 25826 1
= 25826 7954
refl 10421
law 25858
subst 25857 163 7930 10833 25859
subst 25856 10439 10851 10858 25860
subst 25855 10421 10851 25861 25859
s 7930
= 1 10855
= 10855 1
+ 1818 0
s 25866
= 25867 208
add0 7930
law 25869
refl 10445
law 25871
subst 25868 10444 7930 25870 25872
addS 7930 0
law 25874
subst 25865 10445 25863 25873 25875
refl 10439
law 25877
subst 25864 10439 25863 25876 25878
= 842 208
refl 10418
law 25881
subst 25880 163 7930 10833 25882
subst 25851 25863 10439 25879 25883
subst 25851 10439 10851 10858 25884
subst 25851 10851 10421 25862 25885
mp 25850 25854 25886
mp 25835 25849 25887
+ 161 17
+ 25889 1
= 25890 22743
imp 25891 89
all 25892
imp 25893 89
= 25827 25889
imp 25895 89
all 25896
imp 25897 89
+ 3174 127
= 25841 25899
imp 25900 89
all 25901
imp 25902 89
+ 25899 1
= 25904 5
imp 25905 89
all 25906
imp 25907 89
imp 25908 25845
imp 25903 25909
+ 3891 51
+ 25911 1
= 25912 17
imp 25913 89
all 25914
imp 25915 89
= 25912 5
imp 25917 89
all 25918
imp 25919 89
imp 123 25920
imp 25916 25921
all 25922
+ 163 5
spec 140 10421 3033
spec 25923 25924 25925
spec 25910 3808 25926
= 162 161
imp 25928 89
all 25929
imp 25930 89
+ 3174 1
= 25932 3174
imp 25933 89
all 25934
imp 25935 89
+ 3174 5
= 25841 25937
imp 25938 89
all 25939
imp 25940 89
imp 710 25941
imp 25936 25942
+ 3891 1
= 25944 3891
imp 25945 89
all 25946
imp 25947 89
+ 3891 17
+ 25949 1
= 25950 11256
imp 25951 89
all 25952
imp 25953 89
imp 123 25954
imp 25948 25955
all 25956
+ 1934 1
= 25958 127
imp 25959 89
all 25960
imp 25961 89
+ 1934 17
+ 25963 1
= 25964 150
imp 25965 89
all 25966
imp 25967 89
imp 123 25968
imp 25962 25969
all 25970
all 25971
spec 159 163 3033
spec 25972 163 25973
spec 25957 51 25974
spec 25943 5 25975
spec 107 163 3033
mp 25931 25976 25977
mp 841 25978 3033
mp 25898 25927 25979
= 25924 3808
= 25889 1
imp 25982 25908
spec 125 25924 3033
spec 25983 3808 25984
= 1 22743
subst 25986 3808 23053 23197 23195
+ 7930 5
spec 10763 5 10764
= 25889 42
refl 25924
law 25991
subst 25990 163 7930 10833 25992
subst 25982 25988 23053 25989 25993
subst 25982 23053 3808 25987 25994
mp 25981 25985 25995
mp 25894 25980 25996
mp 25831 25888 25997
mp 25796 25825 25998
= 2824 142
imp 26000 89
all 26001
imp 26002 89
= 25801 1590
imp 26004 89
all 26005
imp 26006 89
imp 136 26007
imp 26003 26008
= 2856 255
imp 26010 89
all 26011
imp 26012 89
= 25177 1557
imp 26014 89
all 26015
imp 26016 89
imp 123 26017
imp 26013 26018
all 26019
= 4072 127
imp 26021 89
all 26022
imp 26023 89
* 1379 17
+ 26025 1
= 26026 163
imp 26027 89
all 26028
imp 26029 89
imp 123 26030
imp 26024 26031
all 26032
all 26033
spec 172 276 3033
spec 26034 17 26035
spec 26020 5 26036
spec 26009 1 26037
mp 837 26038 3033
mp 123 26039 3033
mp 25649 25999 26040
intro 26041
intro 26042
intro 26043
gen 26044
gen 26045
gen 26046
gen 26047
mp 854 25792 26048
intro 26049
= 17 51
imp 26051 89
imp 1703 677
imp 26052 26053
imp 742 26054
spec 823 5 3033
spec 26055 1 26056
mp 700 26057 3033
= 51 5
spec 4716 5 4717
mp 828 26060 3033
subst 908 5 51 3033 5943
mp 26059 26061 26062
intro 26063
mp 819 26058 26064
spec 25316 1 25317
mp 201 26066 3033
mp 202 26065 26067
intro 26068
intro 26069
intro 26070
gen 26071
gen 26072
mp 833 26050 26073
intro 26074
mp 673 3033 3033
intro 26076
intro 26077
mp 675 3033 26078
intro 26079
dne 26080
spec 672 5 26081
mp 700 26082 3033
mp 819 26083 3033
mp 119 3033 26084
intro 26085
intro 26086
intro 26087
intro 26088
gen 26089
gen 26090
mp 824 26075 26091
intro 26092
= 775 183
imp 26094 89
all 26095
imp 26096 89
= 11190 769
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 26097 26102
imp 26103 89
imp 26104 89
all 26105
imp 26106 89
imp 816 26107
all 26108
= 775 0
imp 26110 89
all 26111
imp 26112 89
= 371 769
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
imp 26113 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
ind 816
spec 26121 0 3033
mp 761 26125 3033
intro 26126
mp 26123 26124 26127
= 775 253
imp 26129 89
all 26130
imp 26131 89
= 11218 769
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
imp 26132 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
imp 884 26142
spec 812 5 3033
spec 26143 1 26144
mp 794 26145 3033
mp 810 3033 26146
intro 26147
gen 26148
mp 815 3033 26149
intro 26150
dne 26151
intro 26152
gen 26153
mp 26109 26128 26154
mp 817 26093 26155
intro 26156
= 25582 183
imp 26158 89
all 26159
imp 26160 89
* 404 404
= 11190 26162
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26161 26167
imp 26168 89
spec 808 208 3033
* 406 406
= 7 26171
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 25595 26176
imp 26177 89
= 8 25119
imp 26179 89
all 26180
imp 26181 89
imp 26182 23775
imp 25595 26183
spec 229 23406 3033
spec 26184 6 26185
imp 11215 89
imp 26187 24117
spec 764 6 3033
spec 26188 23406 26189
mp 26102 26190 3033
mp 26161 26186 26191
mp 791 3033 3033
intro 26193
intro 26194
mp 793 3033 26195
intro 26196
dne 26197
mp 791 26192 26198
spec 782 208 3033
subst 26178 23406 6 26199 26200
mp 26169 26170 26201
intro 26202
mp 810 3033 26203
intro 26204
spec 808 1 3033
imp 136 25135
imp 873 26207
= 25333 17
imp 26209 89
all 26210
imp 26211 89
imp 123 25377
imp 26212 26213
all 26214
spec 140 23390 3033
spec 26215 5 26216
spec 26208 6 26217
mp 787 26218 25736
spec 117 5 3033
mp 19686 26219 26220
mp 26097 3033 26221
mp 26101 26222 3033
intro 26223
mp 26104 26206 26224
intro 26225
mp 810 3033 26226
intro 26227
mp 26102 26205 26228
intro 26229
dne 26230
intro 26231
gen 26232
gen 26233
mp 813 26157 26234
intro 26235
spec 107 23390 3033
mp 779 3033 26237
spec 773 1 3033
mp 773 26238 26239
intro 26240
gen 26241
mp 783 26236 26242
intro 26243
s 23390
+ 1 1
+ 26245 26246
= 26247 23406
spec 771 26246 3033
+ 5 5
+ 767 26250
= 26251 1
= 1 769
subst 26253 23406 23592 23838 23835
+ 24025 26246
+ 51 766
+ 26256 26250
= 26257 1
+ 23390 26246
+ 51 26259
+ 766 26250
+ 51 26261
= 26262 371
= 26261 1
+ 23390 1
+ 1 26265
+ 766 5
+ 5 26267
= 26268 8
spec 24033 1 24034
refl 26266
law 26271
subst 26269 26265 23590 26270 26272
spec 23623 1 23624
subst 26264 26266 23591 26273 26274
refl 26260
law 26276
subst 26263 26259 23591 26275 26277
+ 26256 1
= 26279 23459
spec 9728 23390 9729
spec 26280 26246 26281
subst 26258 26260 23592 26278 26282
+ 1 26250
= 26251 26284
= 767 1
= 1 24030
= 24030 1
+ 23390 0
s 26289
+ 766 0
s 26291
= 26292 208
add0 23390
law 26294
refl 26290
law 26296
subst 26293 26289 23390 26295 26297
addS 23390 0
law 26299
subst 26288 26290 26245 26298 26300
refl 24028
law 26302
subst 26287 24028 26245 26301 26303
subst 26286 24028 24025 24035 26304
refl 26247
law 26306
subst 26285 26245 24025 26305 26307
subst 26252 26255 23592 26283 26308
subst 26252 23592 23406 26254 26309
mp 26248 26249 26310
intro 26311
gen 26312
mp 774 26244 26313
intro 26314
imp 219 89
spec 251 1 3033
spec 250 5 26317
mp 26316 26318 3033
mp 201 3033 26319
intro 26320
dne 26321
intro 26322
gen 26323
gen 26324
mp 765 26315 26325
intro 26326
+ 748 0
= 26328 0
spec 751 0 3033
= 26328 1
= 26328 7959
mul0 0
law 26333
refl 26328
law 26335
subst 26332 748 0 26334 26336
subst 26331 24541 0 24543 26337
mp 26329 26330 26338
intro 26339
mp 753 3033 26340
= 24517 754
spec 756 0 3033
subst 24520 51 754 24375 24530
mp 26342 26343 26344
intro 26345
mp 758 26341 26346
intro 26347
mp 761 26327 26348
intro 26349
= 13563 17
spec 16267 59 3033
* 255 69
= 26353 1
* 9286 5
= 26355 1
= 26355 64
refl 13333
law 26358
subst 26357 1590 127 3033 26359
subst 26356 734 17 3033 26360
= 1 26355
* 255 70
= 13288 26363
spec 3861 5 3862
spec 26364 1 26365
subst 26362 13333 13563 26366 26359
subst 26354 13333 17 26361 26367
mp 26351 26352 26368
intro 26369
mp 16269 3033 26370
intro 26371
gen 26372
mp 737 3033 26373
intro 26374
dne 26375
mp 12844 3033 26376
intro 26377
gen 26378
mp 737 3033 26379
intro 26380
dne 26381
intro 26382
intro 26383
gen 26384
gen 26385
gen 26386
mp 747 26350 26387
intro 26388
spec 689 1 3033
mp 664 26390 3033
mp 677 26391 3033
imp 1085 89
imp 664 26393
imp 26394 89
imp 26395 89
imp 399 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
spec 26399 1 3033
spec 704 5 5831
mp 668 26403 3033
= 0 5
spec 3712 5 3713
spec 3724 5 3729
mp 3722 26407 3731
mp 828 26408 3033
mp 841 26406 26409
mp 26405 26410 6308
intro 26411
mp 702 26404 26412
mp 206 26413 14877
intro 26414
mp 3711 14876 26415
mp 710 24706 26416
mp 4715 26417 24712
mp 664 3033 26418
spec 224 5 22055
mp 702 6303 26412
mp 219 26420 26421
mp 678 26422 3033
mp 249 26419 26423
intro 26424
mp 724 5856 26425
intro 26426
mp 727 26402 26427
intro 26428
intro 26429
mp 678 3033 3033
intro 26431
intro 26432
mp 680 3033 26433
intro 26434
dne 26435
mp 678 26430 26436
intro 26437
mp 669 3033 3033
intro 26439
intro 26440
mp 680 3033 26441
intro 26442
dne 26443
mp 669 26438 26444
intro 26445
mp 681 3033 3033
intro 26447
intro 26448
mp 683 3033 26449
intro 26450
dne 26451
mp 681 26446 26452
intro 26453
mp 683 3033 5858
intro 26455
dne 26456
mp 668 26454 26457
intro 26458
mp 684 26459 3033
mp 26401 3033 26460
intro 26461
gen 26462
mp 686 26392 26463
intro 26464
dne 26465
intro 26466
intro 26467
gen 26468
mp 733 26389 26469
intro 26470
= 14103 17
imp 26472 89
all 26473
imp 26474 89
= 128 163
imp 26476 89
all 26477
imp 26478 89
= 143 161
imp 26480 89
all 26481
imp 26482 89
= 162 5
imp 26484 89
all 26485
imp 26486 89
imp 26487 1202
imp 26483 26488
spec 18861 70 18862
spec 26489 5 26490
= 143 1590
imp 26492 89
all 26493
imp 26494 89
imp 710 26495
spec 716 17 3033
spec 26496 1 26497
mp 710 26498 14880
mp 26479 26491 26499
imp 15349 26487
spec 125 70 3033
spec 26501 5 26502
mp 697 26503 3033
mp 26475 26500 26504
intro 26505
= 163 734
subst 26507 1 0 3033 13083
subst 15349 9510 0 14157 26508
subst 1702 70 0 26509 15362
mp 701 3033 26510
intro 26511
mp 207 26506 26512
mp 132 3033 26513
intro 26514
gen 26515
mp 699 3033 26516
intro 26517
dne 26518
intro 26519
intro 26520
gen 26521
gen 26522
mp 721 26471 26523
intro 26524
+ 12999 1
= 26526 69
imp 26527 89
all 26528
imp 26529 89
= 25 12999
imp 26531 89
all 26532
imp 26533 89
= 128 21128
imp 26535 89
all 26536
imp 26537 89
+ 21128 1
= 26539 5
imp 26540 89
all 26541
imp 26542 89
imp 26543 136
imp 26538 26544
spec 19853 9745 19854
spec 26545 59 26546
= 5 9745
imp 1702 136
spec 125 5 3033
spec 26549 9745 26550
= 1 12999
refl 9745
law 26553
subst 26552 9745 5 20392 26554
mp 26548 26551 26555
mp 26534 26547 26556
= 26539 163
imp 26558 89
all 26559
imp 26560 89
imp 710 26561
imp 13637 26562
= 162 1590
imp 26564 89
all 26565
imp 26566 89
imp 123 26567
imp 19901 26568
all 26569
spec 25419 5 25420
spec 26570 51 26571
spec 26563 1 26572
mp 13633 26573 13659
mp 710 26574 3033
mp 26530 26557 26575
intro 26576
gen 26577
gen 26578
mp 717 26525 26579
intro 26580
mp 206 3033 6331
intro 26582
intro 26583
intro 26584
gen 26585
gen 26586
mp 706 26581 26587
intro 26588
subst 7891 48 5 3033 7893
subst 1702 48 0 6000 26590
mp 701 3033 26591
intro 26592
gen 26593
mp 693 3033 26594
intro 26595
dne 26596
intro 26597
gen 26598
mp 696 26589 26599
intro 26600
imp 908 89
imp 26602 89
imp 669 26603
imp 26604 89
imp 26605 89
imp 399 26606
imp 26607 89
imp 26608 89
all 26609
imp 26610 89
spec 26609 1 3033
mp 678 26439 3033
intro 26613
mp 681 5856 26614
intro 26615
mp 684 26612 26616
intro 26617
mp 26611 3033 26618
intro 26619
dne 26620
intro 26621
intro 26622
gen 26623
mp 673 24767 26624
intro 26625
mp 676 3033 26626
intro 26627
dne 26628
intro 26629
intro 26630
gen 26631
mp 690 26601 26632
intro 26633
+ 7110 1
= 26635 7106
imp 26636 89
all 26637
imp 26638 89
= 8803 18
imp 26640 89
all 26641
imp 26642 89
imp 26643 19850
all 26644
spec 181 5 3033
spec 26645 1 26646
spec 179 51 26647
= 184 7106
imp 26649 89
all 26650
imp 26651 89
= 26635 183
imp 26653 89
all 26654
imp 26655 89
+ 8754 1
= 26657 276
imp 26658 89
all 26659
imp 26660 89
= 26657 5
imp 26662 89
all 26663
imp 26664 89
imp 3469 26665
imp 26661 26666
+ 8790 1
= 26668 17
imp 26669 89
all 26670
imp 26671 89
= 26668 5
imp 26673 89
all 26674
imp 26675 89
imp 123 26676
imp 26672 26677
all 26678
spec 140 7106 3033
spec 26679 6 26680
spec 26667 7954 26681
= 7106 6
imp 7112 26665
spec 125 7106 3033
spec 26684 6 26685
subst 7067 6 7075 7129 7069
subst 7112 7075 6 26687 7109
mp 26683 26686 26688
mp 26656 26682 26689
= 7 7106
imp 26691 89
all 26692
imp 26693 89
spec 25269 7954 25270
mp 188 26695 3033
= 208 7954
spec 10222 7954 10223
subst 7957 7954 371 7956 7971
subst 7953 371 7954 26699 7973
mp 26697 26698 26700
mp 26694 26696 26701
mp 26652 26690 26702
mp 26639 26648 26703
intro 26704
gen 26705
gen 26706
mp 658 26634 26707
intro 26708
imp 1414 119
imp 6578 26710
all 26711
all 26712
imp 653 26713
all 26714
imp 6415 5985
imp 26716 89
imp 26717 89
imp 386 26718
imp 26719 89
imp 26720 89
all 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 6437 119
imp 26726 26727
all 26728
all 26729
ind 653
imp 6464 206
spec 470 17 3033
spec 26732 1 26733
mp 6437 26734 3033
subst 670 1 0 26735 5882
spec 26732 5 26733
mp 26726 26737 3033
subst 1702 0 1 26736 26738
intro 26739
intro 26740
gen 26741
gen 26742
mp 26730 26731 26743
imp 3099 11451
imp 6591 1702
imp 26746 89
imp 26745 26747
imp 26748 89
imp 26749 89
imp 6909 26750
imp 26751 89
imp 26752 89
all 26753
imp 3102 209
imp 6648 119
imp 26756 89
imp 26755 26757
imp 26758 89
imp 26759 89
imp 12018 26760
imp 26761 89
imp 26762 89
all 26763
imp 26764 89
imp 2314 26765
imp 6685 209
imp 6687 119
imp 26768 89
imp 26767 26769
imp 26770 89
imp 26771 89
imp 11093 26772
imp 26773 89
imp 26774 89
all 26775
imp 26776 89
imp 17030 26777
all 26778
spec 624 127 3033
spec 26779 17 26780
spec 26766 5 26781
mp 6578 26782 3033
imp 12388 89
imp 26784 89
imp 12018 26785
imp 26786 89
imp 26787 89
all 26788
imp 3206 209
imp 11640 119
imp 26791 89
imp 26790 26792
imp 26793 89
imp 26794 89
imp 11639 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
imp 6646 26800
imp 8638 587
imp 26802 89
imp 26803 89
imp 386 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 26809 89
all 26810
imp 26811 89
imp 3308 209
imp 8665 119
imp 26814 89
imp 26813 26815
imp 26816 89
imp 26817 89
imp 26812 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
imp 8941 26823
all 26824
spec 624 142 3033
spec 26825 127 26826
spec 26801 5 26827
mp 16939 26828 3033
= 127 17
mp 12388 3033 12498
intro 26831
dne 26832
mp 6648 26833 3033
subst 1472 17 1 26834 5463
imp 11628 3138
imp 26836 89
imp 26837 89
imp 386 26838
imp 26839 89
imp 26840 89
all 26841
imp 26842 89
imp 26843 89
all 26844
imp 26845 89
imp 11639 1702
imp 26846 26847
imp 12743 119
imp 12428 26849
all 26850
spec 26851 5 3033
spec 26848 1 26852
mp 6611 26853 3033
mp 12018 26854 3033
subst 1702 1 17 26835 26855
imp 3102 12145
imp 6648 1701
imp 26858 89
imp 26857 26859
mp 26858 3033 3033
intro 26861
intro 26862
mp 26860 3033 26863
intro 26864
dne 26865
mp 6648 26866 3033
subst 4125 5 17 26856 26867
mp 26830 3033 26868
intro 26869
mp 12388 3033 12593
intro 26871
dne 26872
mp 3102 26873 3033
subst 1472 17 208 26874 5463
= 183 208
subst 26876 5 1 26855 7069
subst 7105 208 17 26875 26877
mp 26857 3033 3033
intro 26879
intro 26880
mp 26860 3033 26881
intro 26882
dne 26883
mp 3102 26884 3033
subst 4125 6 17 26878 26885
mp 26830 3033 26886
intro 26887
mp 6648 26870 26888
intro 26889
dne 26890
intro 26891
mp 26784 3033 3033
intro 26893
intro 26894
mp 26786 3033 26895
intro 26896
dne 26897
mp 26784 26892 26898
intro 26899
mp 12018 3033 3033
intro 26901
intro 26902
mp 26786 3033 26903
intro 26904
dne 26905
mp 12018 26900 26906
intro 26907
mp 26787 26908 3033
mp 26830 3033 26909
intro 26910
gen 26911
mp 26789 26829 26912
intro 26913
dne 26914
intro 26915
mp 26749 3033 3033
intro 26917
intro 26918
mp 26751 3033 26919
intro 26920
dne 26921
mp 26749 26916 26922
intro 26923
mp 6909 3033 3033
intro 26925
intro 26926
mp 26751 3033 26927
intro 26928
dne 26929
mp 6909 26924 26930
intro 26931
mp 26752 26932 3033
mp 37 3033 26933
intro 26934
gen 26935
mp 26754 26783 26936
intro 26937
dne 26938
intro 26939
intro 26940
gen 26941
gen 26942
intro 26943
gen 26944
mp 26715 26744 26945
gen 26946
mp 655 26709 26947
intro 26948
imp 26754 89
imp 3102 9561
imp 6648 2909
imp 26952 89
imp 26951 26953
imp 26954 89
imp 26955 89
imp 12018 26956
imp 26957 89
imp 26958 89
all 26959
imp 26960 89
s 23248
= 7 26962
imp 26963 89
all 26964
imp 26965 89
* 1 26962
+ 26967 5
= 127 26968
imp 26969 89
all 26970
imp 26971 89
imp 26972 89
imp 26966 26973
imp 26974 89
imp 26975 89
all 26976
imp 17331 89
all 26978
imp 26979 89
all 26980
spec 498 5 3033
spec 26981 1 26982
spec 496 127 26983
imp 3206 13419
imp 11640 4125
imp 26986 89
imp 26985 26987
imp 26988 89
imp 26989 89
imp 11639 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
spec 26993 1 3033
= 142 379
imp 26997 89
all 26998
imp 26999 89
imp 27000 89
imp 377 27001
imp 27002 89
= 500 315
imp 27004 89
all 27005
imp 27006 89
imp 27007 89
imp 313 27008
imp 27009 89
= 500 414
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
imp 412 27015
imp 27016 89
imp 2126 27017
= 500 428
imp 27019 89
all 27020
imp 27021 89
imp 27022 89
imp 427 27023
imp 27024 89
imp 2128 27025
imp 27026 89
imp 27018 27027
imp 27028 89
imp 27010 27029
imp 2075 27030
all 27031
all 27032
= 184 2095
imp 27034 89
all 27035
imp 27036 89
+ 2100 17
= 142 27038
imp 27039 89
all 27040
imp 27041 89
imp 27042 89
imp 27037 27043
imp 27044 89
imp 27045 89
imp 27033 27046
imp 27047 89
imp 27048 89
imp 27003 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
spec 12016 17 3033
= 371 17410
imp 27056 89
all 27057
imp 27058 89
+ 17415 0
= 127 27060
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
imp 27059 27065
imp 27066 89
* 406 142
s 27068
= 405 27069
imp 27070 89
all 27071
imp 27072 89
* 1 27069
+ 27074 6
= 255 27075
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 27073 27080
imp 27081 89
imp 561 27082
= 7 27069
imp 27084 89
all 27085
imp 27086 89
+ 27074 5
= 255 27088
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
imp 27087 27093
imp 27094 89
imp 563 27095
imp 27096 89
imp 27083 27097
imp 27098 89
imp 1311 27099
imp 554 27100
all 27101
all 27102
imp 27103 26976
imp 27104 89
imp 27105 89
imp 27067 27106
imp 27107 89
spec 27052 5 3033
mp 27067 3033 3033
= 444 2179
imp 27111 89
all 27112
imp 27113 89
* 799 255
s 27115
= 405 27116
imp 27117 89
all 27118
imp 27119 89
* 1 27116
+ 27121 6
= 500 27122
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
imp 27120 27127
imp 27128 89
imp 4885 27129
= 7 27116
imp 27131 89
all 27132
imp 27133 89
+ 27121 5
= 500 27135
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
imp 27134 27140
imp 27141 89
imp 12481 27142
imp 27143 89
imp 27130 27144
imp 27145 89
imp 18411 27146
imp 27114 27147
* 406 500
s 27149
= 405 27150
imp 27151 89
all 27152
imp 27153 89
* 1 27150
+ 27155 6
= 391 27156
imp 27157 89
all 27158
imp 27159 89
imp 27160 89
imp 27154 27161
imp 27162 89
imp 3112 27163
= 7 27150
imp 27165 89
all 27166
imp 27167 89
+ 27155 5
= 391 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 27168 27174
imp 27175 89
imp 3114 27176
imp 27177 89
imp 27164 27178
imp 27179 89
imp 1169 27180
imp 6615 27181
all 27182
spec 27183 5 3033
spec 27148 1 27184
= 16027 1379
imp 27186 89
all 27187
imp 27188 89
imp 18649 3469
imp 14448 27190
spec 19102 500 19103
spec 27191 501 27192
mp 554 27193 3033
spec 117 500 3033
mp 27189 27194 27195
mp 1383 27185 27196
mp 1311 27197 3033
intro 27198
intro 27199
gen 27200
gen 27201
mp 27103 3033 27202
mp 26975 27203 3033
intro 27204
mp 27105 27110 27205
intro 27206
mp 27108 27109 27207
intro 27208
mp 27054 27055 27209
intro 27210
mp 12018 3033 27211
* 1387 17
s 27213
= 405 27214
imp 27215 89
all 27216
imp 27217 89
* 1 27214
+ 27219 6
= 127 27220
imp 27221 89
all 27222
imp 27223 89
imp 27224 89
imp 27218 27225
imp 27226 89
= 254 27214
imp 27228 89
all 27229
imp 27230 89
+ 27219 142
= 127 27232
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
imp 27231 27237
imp 27238 89
* 2187 127
s 27240
= 2824 27241
imp 27242 89
all 27243
imp 27244 89
* 1 27241
+ 27246 255
= 142 27247
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
imp 27245 27252
imp 27253 89
= 7 27241
imp 27255 89
all 27256
imp 27257 89
+ 27246 5
= 142 27259
imp 27260 89
all 27261
imp 27262 89
imp 27263 89
imp 27258 27264
imp 27265 89
imp 27266 4125
imp 27254 27267
* 6619 142
s 27269
= 184 27270
imp 27271 89
all 27272
imp 27273 89
* 1 27270
+ 27275 17
= 255 27276
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 27274 27281
imp 27282 89
= 7 27270
imp 27284 89
all 27285
imp 27286 89
+ 27275 5
= 255 27288
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
imp 27287 27293
imp 27294 89
imp 27295 119
imp 27283 27296
all 27297
imp 18411 119
imp 18399 27299
all 27300
all 27301
= 391 344
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
imp 342 27307
imp 27308 89
= 391 356
imp 27310 89
all 27311
imp 27312 89
imp 27313 89
imp 355 27314
imp 27315 89
imp 27316 119
imp 27309 27317
all 27318
all 27319
all 27320
spec 369 17 3033
spec 27321 5 27322
spec 27302 253 27323
spec 27298 127 27324
spec 27268 208 27325
mp 27239 27326 3033
imp 3102 27227
= 7 27214
imp 27329 89
all 27330
imp 27331 89
+ 27219 5
= 127 27333
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
imp 27332 27338
imp 27339 89
imp 6648 27340
imp 27341 89
imp 27328 27342
= 2824 256
imp 27344 89
all 27345
imp 27346 89
= 2856 501
imp 27348 89
all 27349
imp 27350 89
* 501 127
s 27352
= 7 27353
imp 27354 89
all 27355
imp 27356 89
* 1 27353
+ 27358 5
= 142 27359
imp 27360 89
all 27361
imp 27362 89
imp 27363 89
imp 27357 27364
imp 27365 89
= 405 27241
imp 27367 89
all 27368
imp 27369 89
+ 27246 6
= 142 27371
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 27370 27376
imp 27377 89
imp 3206 27378
imp 11640 27266
imp 27380 89
imp 27379 27381
imp 27382 89
imp 27366 27383
imp 27351 27384
imp 1383 27100
all 27386
spec 27387 142 3033
spec 27385 1 27388
spec 107 253 3033
mp 27347 27389 27390
mp 26975 27391 3033
mp 27328 3033 3033
intro 27393
intro 27394
mp 27343 27392 27395
intro 27396
dne 27397
mp 3102 27398 3033
mp 27227 27327 27399
intro 27400
mp 26951 3033 27401
spec 27268 1 27325
mp 27239 27403 3033
mp 27341 3033 3033
intro 27405
intro 27406
mp 27343 27392 27407
intro 27408
dne 27409
mp 6648 27410 3033
mp 27340 27404 27411
intro 27412
mp 26952 27402 27413
intro 27414
mp 26955 27212 27415
intro 27416
mp 26958 26996 27417
intro 27418
mp 26995 3033 27419
intro 27420
gen 27421
mp 26977 26984 27422
intro 27423
dne 27424
intro 27425
mp 538 3033 3033
intro 27427
intro 27428
mp 540 3033 27429
intro 27430
dne 27431
mp 538 27426 27432
intro 27433
mp 522 3033 3033
intro 27435
intro 27436
mp 540 3033 27437
intro 27438
dne 27439
mp 522 27434 27440
intro 27441
mp 541 3033 3033
intro 27443
intro 27444
mp 543 3033 27445
intro 27446
dne 27447
mp 541 27442 27448
intro 27449
mp 543 3033 18145
intro 27451
dne 27452
mp 386 27450 27453
intro 27454
mp 544 27455 3033
mp 26961 3033 27456
intro 27457
gen 27458
mp 546 3033 27459
intro 27460
dne 27461
mp 26950 3033 27462
intro 27463
gen 27464
mp 549 3033 27465
intro 27466
dne 27467
intro 27468
gen 27469
gen 27470
gen 27471
mp 625 26949 27472
intro 27473
imp 331 89
all 27475
+ 1117 5
= 27477 17
imp 27478 89
all 27479
imp 27480 89
imp 27481 89
imp 355 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
spec 487 8019 3033
spec 27487 17 27488
imp 363 89
all 27490
imp 27491 89
spec 27490 1 3033
= 27477 255
imp 27494 89
all 27495
imp 27496 89
imp 27497 89
imp 355 27498
imp 27499 89
imp 27500 363
* 1047 1
+ 27502 5
= 27503 500
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
imp 17190 27508
imp 27509 89
imp 27510 17199
all 27511
= 324 391
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
imp 313 27517
imp 27518 89
= 391 315
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
imp 313 27524
imp 27525 89
imp 27519 27526
all 27527
all 27528
spec 492 127 3033
spec 27529 17 27530
spec 27512 5 27531
spec 27501 1 27532
mp 331 27533 3033
mp 322 27493 27534
intro 27535
mp 27492 3033 27536
intro 27537
gen 27538
mp 27476 27489 27539
intro 27540
dne 27541
gen 27542
gen 27543
gen 27544
mp 499 27474 27545
intro 27546
mp 313 3033 3033
intro 27548
intro 27549
mp 330 3033 27550
intro 27551
dne 27552
mp 313 3033 27553
mp 328 3033 3033
intro 27555
intro 27556
mp 330 3033 27557
intro 27558
dne 27559
spec 346 1 3033
+ 19795 17
= 27562 42
= 1117 343
spec 66 309 3033
spec 27564 1 27565
refl 324
law 27567
subst 27563 323 314 27566 27568
= 1 27562
subst 27570 324 142 3033 27568
subst 14658 324 315 27569 27571
mp 316 27561 27572
intro 27573
mp 348 3033 27574
intro 27575
gen 27576
mp 327 27560 27577
intro 27578
dne 27579
mp 319 27554 27580
intro 27581
intro 27582
gen 27583
gen 27584
gen 27585
gen 27586
mp 493 27547 27587
intro 27588
= 294 183
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
imp 293 27594
imp 27595 89
imp 27596 89
all 27597
imp 27598 89
imp 486 27599
all 27600
= 16768 0
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 3441 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
ind 486
+ 58 0
= 27613 0
imp 27614 89
all 27615
imp 27616 89
imp 27617 89
imp 475 27618
imp 27619 89
spec 27609 0 3033
* 208 0
+ 27622 0
= 27623 0
spec 27615 0 3033
* 6 0
+ 27626 0
= 27627 1
mul0 208
law 27629
add0 27622
law 27631
subst 27628 27622 0 27630 27632
mp 27624 27625 27633
intro 27634
mp 27617 24157 27635
intro 27636
mp 27620 27621 27637
intro 27638
mp 27611 27612 27639
+ 264 5
= 27641 276
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 13752 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
mp 480 3033 3033
intro 27652
intro 27653
mp 482 3033 27654
intro 27655
dne 27656
+ 22816 5
= 27658 253
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
imp 16794 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
= 6 276
imp 27669 89
= 11190 253
imp 27671 89
all 27672
imp 27673 89
+ 264 183
= 27675 276
imp 27676 89
all 27677
imp 27678 89
imp 27679 89
imp 27674 27680
imp 27681 89
spec 27666 6 3033
imp 7105 89
imp 27684 11215
imp 3469 27685
spec 225 6 3033
spec 27686 276 27687
mp 19051 27688 3033
mp 27670 27689 3033
mp 27674 3033 27690
+ 281 6
= 27692 183
spec 27677 1 3033
+ 261 183
= 27695 1
s 294
+ 261 17
s 27698
= 27699 208
refl 27697
law 27701
subst 27700 294 17 3033 27702
addS 281 5
law 27704
subst 27696 27697 183 27703 27705
mp 27693 27694 27706
intro 27707
mp 27679 27691 27708
intro 27709
mp 27682 27683 27710
intro 27711
mp 27668 3033 27712
intro 27713
+ 264 0
= 27715 276
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 14606 27720
imp 27721 89
spec 27666 0 3033
spec 475 127 3033
mp 14606 3033 27724
* 276 208
+ 27726 0
= 27727 183
spec 27717 208 3033
* 253 6
+ 27730 0
= 27731 1
+ 281 276
+ 261 253
= 27734 1
+ 64 1
+ 64 183
= 27736 27737
= 1 253
subst 7067 6 276 3033 7069
refl 276
law 27741
subst 27739 276 6 27740 27742
+ 58 6
refl 27744
law 27745
subst 27738 6 276 27743 27746
subst 27735 27692 183 27706 27747
mulS 276 1
law 27749
add0 27726
law 27751
subst 27732 27726 27733 27750 27752
subst 27732 27733 183 27748 27753
mp 27728 27729 27754
intro 27755
mp 27719 27725 27756
intro 27757
mp 27722 27723 27758
intro 27759
mp 27668 3033 27760
intro 27761
mp 27670 27714 27762
intro 27763
dne 27764
mp 27668 3033 27765
intro 27766
gen 27767
mp 479 27657 27768
intro 27769
dne 27770
intro 27771
mp 293 3033 3033
intro 27773
intro 27774
mp 482 3033 27775
intro 27776
dne 27777
mp 293 27772 27778
mp 27651 3033 27779
intro 27780
gen 27781
mp 485 3033 27782
intro 27783
dne 27784
intro 27785
gen 27786
mp 27601 27640 27787
gen 27788
mp 488 27589 27789
intro 27790
gen 14967
mp 476 27791 27792
intro 27793
= 254 17410
imp 27795 89
all 27796
imp 27797 89
+ 17415 142
= 127 27799
imp 27800 89
all 27801
imp 27802 89
imp 27803 89
imp 27798 27804
imp 27805 89
imp 17423 2909
imp 27806 27807
= 184 17373
imp 27809 89
all 27810
imp 27811 89
+ 17378 17
= 142 27813
imp 27814 89
all 27815
imp 27816 89
imp 27817 89
imp 27812 27818
imp 27819 89
= 7 17373
imp 27821 89
all 27822
imp 27823 89
+ 17378 5
= 142 27825
imp 27826 89
all 27827
imp 27828 89
imp 27829 89
imp 27824 27830
imp 27831 89
imp 27832 119
imp 27820 27833
all 27834
= 500 344
imp 27836 89
all 27837
imp 27838 89
imp 27839 89
imp 342 27840
imp 27841 89
= 500 356
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
imp 355 27847
imp 27848 89
imp 27849 119
imp 27842 27850
all 27851
all 27852
all 27853
spec 369 5 3033
spec 27854 1 27855
spec 367 0 27856
spec 27835 17 27857
spec 27808 0 27858
mp 456 27859 3033
mp 386 27860 3033
intro 27861
mp 456 3033 3033
intro 27863
intro 27864
mp 458 3033 27865
intro 27866
dne 27867
mp 456 27862 27868
intro 27869
mp 443 3033 3033
intro 27871
intro 27872
mp 458 3033 27873
intro 27874
dne 27875
mp 443 27870 27876
intro 27877
mp 459 3033 3033
intro 27879
intro 27880
mp 461 3033 27881
intro 27882
dne 27883
mp 459 27878 27884
intro 27885
mp 461 3033 18145
intro 27887
dne 27888
mp 386 27886 27889
intro 27890
mp 462 27891 3033
mp 1471 3033 27892
intro 27893
gen 27894
mp 464 3033 27895
intro 27896
dne 27897
mp 701 3033 27898
intro 27899
gen 27900
mp 467 3033 27901
intro 27902
dne 27903
intro 27904
gen 27905
gen 27906
mp 471 27794 27907
intro 27908
+ 1117 17
= 27910 255
imp 27911 89
all 27912
imp 27913 89
imp 27914 89
imp 342 27915
imp 27916 89
+ 19954 127
= 27918 500
imp 27919 89
all 27920
imp 27921 89
imp 27922 89
imp 19776 27923
imp 27924 89
= 7 7902
imp 27926 89
all 27927
imp 27928 89
+ 19954 5
= 27930 500
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
imp 27929 27935
imp 27936 89
imp 27937 1702
imp 27925 27938
+ 19966 17
= 27940 391
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
imp 19188 27945
imp 27946 89
= 7 19184
imp 27948 89
all 27949
imp 27950 89
+ 19966 5
= 27952 391
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 27951 27957
imp 27958 89
imp 27959 119
imp 27947 27960
all 27961
= 282 506
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
imp 280 27967
imp 27968 89
= 294 506
imp 27970 89
all 27971
imp 27972 89
imp 27973 89
imp 293 27974
imp 27975 89
imp 27976 119
imp 27969 27977
all 27978
all 27979
spec 306 142 3033
spec 27980 308 27981
spec 27962 5 27982
spec 27939 1 27983
+ 19162 5
= 500 27985
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
imp 27929 27990
imp 27991 89
imp 27992 27937
+ 19988 5
= 27994 391
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
imp 1160 27999
imp 28000 89
imp 1169 28001
all 28002
= 506 315
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 313 28008
imp 28009 89
= 324 506
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
imp 313 28015
imp 28016 89
imp 28010 28017
all 28018
all 28019
spec 335 142 3033
spec 28020 127 28021
spec 28003 17 28022
spec 27993 5 28023
mp 351 28024 3033
mp 27917 27984 28025
spec 27993 1 28023
mp 363 28027 3033
mp 27500 28026 28028
intro 28029
intro 28030
gen 28031
gen 28032
gen 28033
gen 28034
gen 28035
mp 370 27909 28036
intro 28037
mp 321 3033 27550
intro 28039
dne 28040
mp 313 3033 28041
spec 27912 1 3033
= 27562 1
subst 28044 315 142 19720 27569
mp 325 28043 28045
intro 28046
mp 27914 3033 28047
intro 28048
gen 28049
mp 318 19713 28050
intro 28051
dne 28052
mp 328 28042 28053
intro 28054
intro 28055
gen 28056
gen 28057
gen 28058
gen 28059
mp 336 28038 28060
intro 28061
imp 266 89
all 28063
= 262 27698
= 9030 7081
= 142 127
imp 28066 28067
spec 14776 17 14777
spec 28068 261 28069
+ 23248 142
= 28071 1
= 500 1
+ 22816 127
+ 23248 127
= 28074 28075
= 444 256
imp 28077 89
all 28078
imp 28079 89
= 254 501
imp 28081 89
all 28082
imp 28083 89
+ 572 127
= 28085 500
+ 22816 142
= 28087 500
imp 28088 219
imp 28086 28089
imp 28084 28090
= 2824 1379
imp 28092 89
all 28093
imp 28094 89
+ 2094 142
= 28096 391
* 501 1
+ 28098 255
= 28099 391
imp 28100 219
imp 28097 28101
imp 28095 28102
all 28103
= 2856 2179
imp 28105 89
all 28106
imp 28107 89
+ 3070 255
= 28109 506
* 1379 1
+ 28111 17
= 28112 506
imp 28113 219
imp 28110 28114
imp 28108 28115
all 28116
all 28117
= 254 3227
imp 28119 89
all 28120
imp 28121 89
+ 3123 127
= 28123 555
* 2179 1
+ 28125 17
= 28126 555
imp 28127 219
imp 28124 28128
imp 28122 28129
all 28130
all 28131
all 28132
all 14707
spec 274 255 3033
spec 28134 142 28135
spec 28133 17 28136
spec 28118 127 28137
spec 28104 1 28138
spec 28091 5 28139
mp 28080 28140 3033
mp 266 28141 3033
mp 263 28142 3033
mp 123 6293 28143
= 2824 501
imp 28145 89
all 28146
imp 28147 89
= 28071 500
= 28074 500
imp 28150 998
imp 28149 28151
imp 28148 28152
= 2856 1379
imp 28154 89
all 28155
imp 28156 89
+ 2094 255
= 28158 391
+ 28098 142
= 28160 391
imp 28161 219
imp 28159 28162
imp 28157 28163
all 28164
= 4072 2179
imp 28166 89
all 28167
imp 28168 89
+ 3070 500
= 28170 506
imp 28171 28114
imp 28169 28172
all 28173
all 28174
spec 28133 127 28136
spec 28175 17 28176
spec 28165 5 28177
spec 28153 1 28178
mp 260 28179 3033
mp 263 28180 3033
mp 266 28181 3033
mp 219 28144 28182
subst 908 5 1 28183 5943
subst 670 1 5 28184 5882
refl 27698
law 28186
subst 28076 5 1 28185 28187
= 1 28085
refl 265
law 28190
subst 28189 265 255 3033 28191
subst 28073 265 27698 28188 28192
subst 28072 255 27698 28193 3033
mp 28065 28070 28194
mp 26830 3033 28195
intro 28196
gen 28197
mp 28064 3033 28198
intro 28199
dne 28200
mp 37 3033 28201
intro 28202
gen 28203
mp 285 3033 28204
intro 28205
dne 28206
intro 28207
mp 298 3033 3033
intro 28209
intro 28210
mp 300 3033 28211
intro 28212
dne 28213
mp 298 28208 28214
intro 28215
mp 300 3033 27775
intro 28217
dne 28218
mp 293 28216 28219
intro 28220
mp 301 28221 3033
intro 28222
mp 286 3033 3033
intro 28224
intro 28225
mp 288 3033 28226
intro 28227
dne 28228
mp 286 28223 28229
intro 28230
intro 16810
intro 28232
mp 288 3033 28233
intro 28234
dne 28235
mp 280 28231 28236
intro 28237
mp 289 28238 3033
intro 28239
intro 28240
gen 28241
gen 28242
gen 28243
gen 28244
mp 307 28062 28245
intro 28246
s 28071
+ 28248 1
= 28249 28071
imp 28250 89
all 28251
imp 28252 89
spec 196 262 3033
+ 28085 1
= 28255 28071
imp 28256 89
all 28257
imp 28258 89
= 28249 28085
imp 28260 89
all 28261
imp 28262 89
+ 27352 255
s 28264
+ 28265 1
+ 25176 142
= 28266 28267
imp 28268 89
all 28269
imp 28270 89
+ 28267 1
= 28272 5
imp 28273 89
all 28274
imp 28275 89
= 28266 5
imp 28277 89
all 28278
imp 28279 89
imp 28276 28280
imp 28271 28281
* 1379 142
+ 28283 500
s 28284
+ 28285 1
= 28286 17
imp 28287 89
all 28288
imp 28289 89
= 28286 5
imp 28291 89
all 28292
imp 28293 89
imp 123 28294
imp 28290 28295
all 28296
s 262
spec 140 28298 3033
spec 28297 265 28299
spec 28282 262 28300
+ 23248 256
+ 28302 1
= 28303 28085
imp 28304 89
all 28305
imp 28306 89
= 28249 28302
imp 28308 89
all 28309
imp 28310 89
+ 27352 501
= 28266 28312
imp 28313 89
all 28314
imp 28315 89
+ 28312 1
= 28317 5
imp 28318 89
all 28319
imp 28320 89
imp 28321 28280
imp 28316 28322
spec 28297 27734 28299
spec 28323 265 28324
+ 23248 253
+ 28326 1
= 28327 28302
imp 28328 89
all 28329
imp 28330 89
= 28249 28326
imp 28332 89
all 28333
imp 28334 89
+ 27352 256
= 28266 28336
imp 28337 89
all 28338
imp 28339 89
+ 28336 1
= 28341 5
imp 28342 89
all 28343
imp 28344 89
imp 28345 28280
imp 28340 28346
+ 261 276
spec 28297 28348 28299
spec 28347 27734 28349
= 28298 28348
= 28248 1
imp 28352 28280
spec 125 28298 3033
spec 28353 28348 28354
= 1 28326
addS 261 127
law 28357
refl 28348
law 28359
subst 28356 28348 28298 28358 28360
mp 28351 28355 28361
mp 28335 28350 28362
= 25164 23248
imp 28364 89
all 28365
imp 28366 89
+ 27352 1
= 28368 27352
imp 28369 89
all 28370
imp 28371 89
+ 27352 5
= 28341 28373
imp 28374 89
all 28375
imp 28376 89
imp 14838 28377
imp 28372 28378
+ 28283 1
= 28380 28283
imp 28381 89
all 28382
imp 28383 89
+ 28283 17
+ 28385 1
+ 28283 5
= 28386 28387
imp 28388 89
all 28389
imp 28390 89
imp 123 28391
imp 28384 28392
all 28393
+ 17997 1
= 28395 127
imp 28396 89
all 28397
imp 28398 89
+ 17997 17
+ 28400 1
= 28401 150
imp 28402 89
all 28403
imp 28404 89
imp 123 28405
imp 28399 28406
all 28407
all 28408
spec 159 261 3033
spec 28409 261 28410
spec 28394 276 28411
spec 28379 253 28412
spec 107 261 3033
mp 28367 28413 28414
mp 260 28415 3033
mp 28331 28363 28416
mp 28311 28325 28417
+ 572 1
= 28419 28085
imp 28420 89
all 28421
imp 28422 89
= 28303 572
imp 28424 89
all 28425
imp 28426 89
= 28317 25176
imp 28428 89
all 28429
imp 28430 89
= 25177 5
imp 28432 89
all 28433
imp 28434 89
imp 28435 28321
imp 28431 28436
+ 28283 1379
+ 28438 1
= 28439 17
imp 28440 89
all 28441
imp 28442 89
= 28439 5
imp 28444 89
all 28445
imp 28446 89
imp 123 28447
imp 28443 28448
all 28449
spec 140 27734 3033
spec 28450 264 28451
spec 28437 265 28452
* 256 183
+ 28454 1
= 28455 572
imp 28456 89
all 28457
imp 28458 89
= 28303 28454
imp 28460 89
all 28461
imp 28462 89
* 501 276
= 28317 28464
imp 28465 89
all 28466
imp 28467 89
+ 28464 1
= 28469 5
imp 28470 89
all 28471
imp 28472 89
imp 28473 28321
imp 28468 28474
spec 28450 27730 28451
spec 28475 264 28476
= 27734 27730
= 28302 1
imp 28479 28321
spec 125 27734 3033
spec 28480 27730 28481
= 1 28454
mulS 253 5
law 28484
refl 27730
law 28486
subst 28483 27730 27734 28485 28487
mp 28478 28482 28488
mp 28463 28477 28489
= 28469 2094
imp 28491 89
all 28492
imp 28493 89
imp 3469 28494
imp 27351 28495
= 4072 1379
imp 28497 89
all 28498
imp 28499 89
= 26026 3070
imp 28501 89
all 28502
imp 28503 89
imp 123 28504
imp 28500 28505
all 28506
= 17897 127
imp 28508 89
all 28509
imp 28510 89
* 2179 17
+ 28512 1
= 28513 163
imp 28514 89
all 28515
imp 28516 89
imp 123 28517
imp 28511 28518
all 28519
all 28520
spec 172 253 3033
spec 28521 253 28522
spec 28507 6 28523
spec 28496 1 28524
mp 27347 28525 27390
mp 201 28526 3033
mp 28459 28490 28527
mp 28427 28453 28528
= 265 265
spec 28421 17 3033
mp 28530 28531 28191
intro 28532
mp 28423 28529 28533
mp 28307 28418 28534
mp 28263 28301 28535
= 265 262
= 28085 1
imp 28538 28276
spec 125 265 3033
spec 28539 262 28540
= 1 28071
refl 262
law 28543
subst 28542 262 255 3033 28544
subst 28538 255 262 28545 3033
mp 28537 28541 28546
mp 28259 28536 28547
mp 28253 28254 28548
intro 28549
mp 201 28550 26319
intro 28551
dne 28552
intro 28553
intro 28554
intro 28555
gen 28556
gen 28557
gen 28558
gen 28559
gen 28560
gen 28561
mp 275 28247 28562
intro 28563
mp 219 26420 16528
spec 26549 1 26550
subst 670 1 5 3033 5882
mp 119 28566 28567
mp 123 3033 28568
intro 28569
mp 678 28565 28570
intro 28571
gen 28572
gen 28573
mp 252 28564 28574
intro 28575
= 236 235
= 235 13428
imp 28578 13809
imp 22676 28579
= 13428 236
imp 28581 1701
imp 19850 28582
all 28583
spec 241 5 3033
spec 28584 17 28585
spec 28580 1 28586
mp 1045 28587 25428
= 1 9679
refl 235
law 28590
subst 28589 235 236 3033 28591
mp 28577 28588 28592
subst 908 5 17 28593 5943
mp 37 3033 28594
intro 28595
= 13428 235
imp 28597 26830
imp 147 28598
* 142 208
= 28600 236
imp 28601 14419
imp 16307 28602
all 28603
spec 241 17 3033
spec 28604 5 28605
spec 28599 1 28606
mp 132 28607 3033
mp 237 28608 3033
mp 37 3033 28609
intro 28610
mp 25424 28596 28611
intro 28612
dne 28613
intro 28614
gen 28615
gen 28616
gen 28617
mp 245 28576 28618
intro 28619
= 23832 0
= 142 143
= 1 20530
refl 8407
law 28624
subst 28623 8407 127 14154 28625
subst 28622 0 1 5964 28626
subst 4125 128 17 3033 28627
intro 28628
= 27736 0
= 9826 0
imp 28631 206
spec 233 64 3033
spec 28632 1 28633
+ 4011 5
= 28635 1
= 1 24197
mulS 1 5
law 28638
refl 23832
law 28640
subst 28637 23832 27736 28639 28641
subst 28636 23832 0 3033 28642
mp 28630 28634 28643
mp 206 28629 28644
intro 28645
+ 9679 23832
+ 9679 0
= 28647 28648
+ 1 24197
= 28650 7959
= 24197 0
imp 28651 28652
+ 1 24202
= 28654 13
= 24202 5
imp 28655 28656
all 28657
spec 46 23832 3033
spec 28658 0 28659
spec 28653 9679 28660
* 142 183
+ 28662 24197
= 28663 1
* 128 6
* 8802 183
= 28666 1
* 17 6
* 127 183
= 28669 1
+ 28662 0
= 1 28671
add0 9679
law 28673
refl 28648
law 28675
subst 28672 28648 9679 28674 28676
= 1 28662
refl 9679
law 28679
subst 28678 9679 28668 3033 28680
subst 28670 9679 28648 28677 28681
= 28666 9681
refl 28665
law 28684
subst 28683 128 17 3033 28685
subst 28667 28668 28648 28682 28686
+ 7930 127
+ 64 28688
+ 1 28689
= 1 28666
* 7081 7075
* 9055 7077
= 28693 1
+ 9695 28688
+ 9697 1
= 28696 9827
spec 22 64 9074
spec 28697 28688 28698
* 127 7075
+ 9734 28700
* 142 7077
+ 9737 28702
= 28703 1
+ 9695 28700
+ 9697 28702
= 28706 28696
= 28702 1
spec 9031 7930 9032
+ 21128 163
+ 13027 161
= 28711 1
+ 127 163
+ 142 161
= 28714 143
refl 28713
law 28716
subst 28715 163 7930 10833 28717
= 28711 23185
spec 53 127 3033
refl 28710
law 28721
subst 28719 21128 127 28720 28722
subst 28712 28713 7931 28718 28723
* 142 371
+ 13027 1592
= 28725 28726
spec 22976 51 22977
spec 28727 5 28728
subst 28708 28710 7931 28724 28729
subst 28708 7931 28688 28709 28730
refl 28705
law 28732
subst 28707 28700 28688 28731 28733
+ 1 28702
= 28703 28735
refl 28701
law 28737
subst 28736 9734 9695 9758 28738
subst 28704 28705 28695 28734 28739
* 9055 1
+ 59 1592
= 28741 28742
spec 79 127 20440
spec 28743 7075 28744
subst 28694 28701 28695 28740 28745
subst 28694 28695 28690 28699 28746
* 7081 6
* 9055 183
= 28749 28741
refl 28748
law 28751
subst 28750 6 7075 7129 28752
subst 28683 128 7081 9033 28685
subst 28667 28748 28692 28753 28754
subst 28667 28692 28690 28747 28755
subst 28691 28665 28690 28756 28685
+ 28688 9695
+ 1818 142
+ 28759 9697
= 28760 1
+ 64 127
+ 1 28762
+ 7930 28763
+ 4011 142
+ 5 28765
+ 1818 28766
= 28767 1
+ 7930 28762
+ 1 28769
+ 1818 28765
+ 5 28771
= 28772 8
+ 1818 9826
+ 4011 10761
= 28774 28775
spec 10776 64 10777
spec 28776 127 28777
refl 28770
law 28779
subst 28773 28769 28689 28778 28780
spec 10776 1 10777
spec 22203 28762 28782
subst 28768 28770 28690 28781 28783
+ 127 9695
+ 7930 28785
+ 142 9697
+ 1818 28787
= 28788 10761
= 28787 1
+ 127 64
+ 1 28791
+ 142 4011
+ 5 28793
= 28794 8
spec 9031 64 9032
refl 28792
law 28797
subst 28795 28791 28762 28796 28798
spec 8785 64 20753
subst 28790 28792 28763 28799 28800
refl 28786
law 28802
subst 28789 28785 28763 28801 28803
+ 28759 1
+ 1818 143
= 28805 28806
+ 2465 5
+ 28808 1
= 28809 10772
all 28810
spec 23 7930 3033
spec 28811 127 28812
spec 28807 9695 28813
subst 28761 28786 28764 28804 28814
subst 28761 28764 28690 28784 28815
+ 28688 23832
+ 28759 24197
= 28818 28805
= 24197 1
= 24197 59
subst 28821 6 7075 7129 28641
subst 28820 9734 9695 9758 28822
refl 28817
law 28824
subst 28819 23832 9695 28823 28825
= 28663 28650
= 28662 1
= 28662 1592
subst 28829 6 7075 7129 28680
subst 28828 28700 28688 28731 28830
refl 28647
law 28832
subst 28827 9679 28688 28831 28833
subst 28664 28817 28758 28826 28834
subst 28664 28758 28690 28816 28835
subst 28664 28690 28665 28757 28836
subst 28664 28665 28648 28687 28837
mp 28649 28661 28838
mp 28621 28646 28839
mp 26830 3033 28840
intro 28841
gen 28842
mp 131 3033 28843
intro 28844
dne 28845
intro 28846
intro 28847
gen 28848
gen 28849
gen 28850
mp 242 28620 28851
intro 28852
= 12600 0
= 208 0
imp 28854 28855
imp 232 28856
all 28857
= 7959 0
imp 28859 14922
ind 232
mp 28860 28861 14937
= 9 0
nz 8
law 28864
addS 5 1
law 28866
subst 12602 12600 9 28867 12606
subst 12599 12600 0 3033 28868
mp 28863 28865 28869
intro 28870
dne 28871
intro 28872
intro 28873
gen 28874
mp 28858 28862 28875
gen 28876
mp 234 28853 28877
intro 28878
spec 19102 1 19103
spec 3471 5 28880
spec 17788 1 17789
mp 123 28882 3033
mp 202 28883 3033
mp 201 28881 28884
mp 219 28885 3033
mp 19088 19089 28886
intro 28887
dne 28888
intro 28889
intro 28890
gen 28891
gen 28892
mp 230 28879 28893
intro 28894
mp 207 24108 3033
spec 835 1 3033
+ 253 5
= 28898 1
= 1 148
refl 150
law 28901
subst 28900 150 17 3033 28902
subst 1472 17 150 28903 5463
= 28898 143
+ 8725 1
+ 8778 5
= 28907 1
+ 8778 1
= 28909 9038
spec 9728 127 9729
spec 28910 1 28911
subst 28908 8781 9022 9036 28912
= 28898 13
refl 444
law 28915
subst 28914 276 8725 21285 28916
subst 28899 28906 9022 28913 28917
subst 28899 9022 9019 9053 28918
subst 28905 208 5 16767 28919
subst 28899 150 17 28904 28920
mp 3462 28897 28921
intro 28922
mp 837 3033 28923
intro 28924
gen 28925
mp 211 28896 28926
intro 28927
dne 28928
mp 3465 3033 28929
intro 28930
= 127 128
subst 28932 0 1 5964 8413
subst 2909 25 5 3033 28933
mp 37 3033 28934
intro 28935
dne 28936
mp 3465 3033 28937
intro 28938
mp 207 28931 28939
intro 28940
dne 28941
mp 3465 3033 28942
intro 28943
gen 28944
mp 122 3033 28945
intro 28946
dne 28947
intro 28948
intro 28949
gen 28950
gen 28951
mp 226 28895 28952
intro 28953
= 8 183
imp 28955 89
all 28956
imp 28957 89
imp 762 28958
all 28959
imp 221 28960
all 28961
imp 112 89
imp 28963 1444
all 28964
ind 221
mp 112 3033 3477
intro 28967
dne 28968
intro 28969
gen 28970
mp 28965 28966 28971
spec 189 17 11321
spec 25425 1 3033
imp 1202 14634
spec 190 17 3033
spec 28975 1 28976
mp 136 28977 3033
subst 14610 208 5 16767 28978
mp 3465 3033 28979
intro 28980
mp 1002 28974 28981
mp 998 28973 28982
subst 24184 208 5 16767 28983
mp 13668 3033 28984
intro 28985
gen 28986
mp 211 28896 28987
intro 28988
dne 28989
mp 28958 3033 28990
intro 28991
spec 112 6 3033
subst 24117 0 1 5964 28993
mp 28958 3033 28994
intro 28995
mp 207 28992 28996
intro 28997
dne 28998
intro 28999
gen 29000
intro 29001
gen 29002
mp 28962 28972 29003
mp 222 28954 29004
intro 29005
imp 28855 89
= 6 208
imp 29008 89
all 29009
imp 29010 89
imp 29007 29011
imp 213 29012
all 29013
imp 14922 89
= 0 208
imp 29016 89
all 29017
imp 29018 89
imp 29015 29019
ind 213
mp 14922 3033 13781
intro 29022
dne 29023
intro 29024
mp 29020 29021 29025
= 208 208
spec 29009 1 3033
refl 208
law 29029
mp 29027 29028 29030
intro 29031
intro 29032
intro 29033
gen 29034
mp 29014 29026 29035
mp 214 29006 29036
intro 29037
mp 201 28881 3033
spec 125 1 3033
spec 124 5 29040
subst 908 5 1 3033 5943
mp 670 29041 29042
mp 219 29039 29043
mp 19088 19089 29044
intro 29045
intro 29046
gen 29047
gen 29048
mp 205 29038 29049
intro 29050
nz 1
law 29052
= 12600 7113
= 9882 7959
imp 29055 11234
+ 1 183
= 29057 13
= 183 5
imp 29058 29059
all 29060
spec 46 208 3033
spec 29061 0 29062
spec 29056 5 29063
subst 22682 5 7113 8417 3033
subst 12603 9815 7 22692 12608
subst 12603 7 7113 29065 29066
mp 29054 29064 29067
mp 28855 29053 29068
mp 89 3033 29069
intro 29070
gen 29071
mp 194 3033 29072
intro 29073
dne 29074
intro 29075
gen 29076
mp 197 29051 29077
intro 29078
spec 14664 1 3033
+ 276 5
= 29081 208
= 1 150
refl 25
law 29084
subst 29083 25 5 3033 29085
subst 908 5 25 29086 5943
= 29081 1
+ 51 42
s 25
s 150
= 1 29091
= 29091 1
+ 42 51
+ 7062 51
= 29095 1
+ 1 7077
spec 9061 17 9063
+ 1 7110
+ 5 8754
= 29100 8
refl 29099
law 29102
subst 29101 7110 7077 8753 29103
+ 7062 1
= 29105 9713
spec 22 17 9074
spec 29106 51 29107
subst 29096 29099 29097 29104 29108
subst 29096 29097 29089 29098 29109
s 42
= 1 29095
+ 42 0
s 29113
+ 7062 0
s 29115
= 29116 208
add0 42
law 29118
refl 29114
law 29120
subst 29117 29113 42 29119 29121
addS 42 0
law 29123
subst 29096 29114 29111 29122 29124
refl 29094
law 29126
subst 29112 29094 29111 29125 29127
= 29091 208
refl 29090
law 29130
subst 29129 25 42 15831 29131
subst 29093 29111 29094 29128 29132
subst 29093 29094 29089 29110 29133
subst 29092 29090 29089 29134 29131
+ 8725 5
= 29136 1
+ 51 150
= 29138 371
refl 9724
law 29140
subst 29139 25 42 15831 29141
= 28906 8781
spec 9728 17 9729
spec 29143 1 29144
subst 29137 9724 29089 29142 29145
= 29081 13
refl 184
law 29148
subst 29147 183 7077 8768 29149
subst 29088 9723 29089 29146 29150
subst 29088 29089 29090 29135 29151
subst 29082 25 5 29087 29152
mp 185 29080 29153
intro 29154
mp 14666 3033 29155
intro 29156
gen 29157
mp 122 3033 29158
intro 29159
dne 29160
intro 29161
gen 29162
gen 29163
mp 191 29079 29164
intro 29165
spec 145 1 3033
+ 128 5
= 29168 18
= 8803 128
= 8802 127
imp 29170 29171
= 18566 8
= 18565 5
imp 29173 29174
all 29175
spec 40 128 3033
spec 29176 17 29177
spec 29172 5 29178
+ 8802 17
= 29180 1
+ 1 7062
+ 148 5
= 1 29183
= 29183 1
+ 8719 5
= 29186 1
+ 5 7081
spec 32 127 9717
+ 17 8802
= 29190 25
refl 9713
law 29192
subst 29191 128 7081 9033 29193
+ 8719 1
+ 17 143
= 29195 29196
spec 20277 127 20278
spec 29197 1 29198
subst 29187 9713 29188 29194 29199
subst 29187 29188 29182 29189 29200
= 29183 13
refl 174
law 29203
subst 29202 150 7062 16117 29204
subst 29185 29105 29182 29201 29205
subst 29184 174 29182 29206 29204
+ 7081 5
+ 9055 17
= 29209 1
+ 1 150
+ 5 148
= 29212 8
refl 29211
law 29214
subst 29213 150 7062 16117 29215
spec 9073 5 9075
subst 29210 29211 29182 29216 29217
= 29180 42
refl 29168
law 29220
subst 29219 128 7081 9033 29221
subst 29181 29208 29182 29218 29222
subst 29181 29182 174 29207 29223
subst 29181 174 18 3033 29224
mp 29169 29179 29225
mp 129 29167 29226
intro 29227
mp 147 3033 29228
intro 29229
gen 29230
mp 177 3033 29231
intro 29232
dne 29233
intro 29234
gen 29235
gen 29236
gen 29237
mp 182 29166 29238
intro 29239
= 25932 161
imp 29241 89
all 29242
imp 29243 89
= 25944 3174
imp 29245 89
all 29246
imp 29247 89
+ 7930 1592
+ 3174 29249
= 29250 161
spec 29246 29249 3033
+ 1818 64
+ 3891 29253
= 29254 4014
= 1 20172
refl 1122
law 29257
subst 29256 1122 142 3033 29258
subst 7066 142 1122 29259 7072
* 20172 5
+ 1818 29261
+ 3891 29262
* 20172 1
= 29263 29264
= 1 8802
subst 29266 128 17 3033 8875
subst 1472 17 128 29267 5463
= 29263 1
+ 7930 2465
+ 3909 29270
+ 64 29271
* 1122 128
* 20172 8802
= 1 29274
= 29274 1
+ 5 255
* 29277 7081
+ 17 500
* 29279 9055
= 29280 1
+ 64 7930
+ 3909 2465
+ 29282 29283
+ 4011 1818
+ 5480 3848
+ 29285 29286
= 29287 1
+ 7930 29283
+ 64 29289
+ 1818 29286
+ 4011 29291
= 29292 9826
+ 1818 20249
+ 5480 10761
= 29294 29295
spec 10776 3909 10777
spec 29296 2465 29297
refl 29290
law 29299
subst 29293 29289 29271 29298 29300
+ 29285 1
= 29302 28775
spec 9870 7930 9871
spec 29303 29283 29304
subst 29288 29290 29272 29301 29305
* 5 7081
* 255 7081
+ 29307 29308
* 17 9055
* 500 9055
+ 29310 29311
= 29312 1
+ 29282 29308
+ 29285 29311
= 29315 29302
= 29311 1
+ 1559 3174
+ 3857 3891
= 29319 1
+ 3909 3174
+ 5480 3891
= 29322 20249
refl 29321
law 29324
subst 29323 3174 2465 5102 29325
+ 1 3891
= 29319 29327
refl 29318
law 29329
subst 29328 1559 3909 5488 29330
subst 29320 29321 29283 29326 29331
spec 16577 1 16578
spec 9304 127 29333
subst 29317 29318 29283 29332 29334
refl 29314
law 29336
subst 29316 29308 29283 29335 29337
+ 1 29311
= 29312 29339
= 29310 1
+ 59 7930
+ 69 1818
= 29343 10762
refl 29342
law 29345
subst 29344 59 64 5839 29346
spec 20383 1 20384
spec 72 127 29348
subst 29341 29342 29282 29347 29349
refl 29309
law 29351
subst 29340 29307 29282 29350 29352
subst 29313 29314 29284 29338 29353
* 29279 1
+ 70 3693
= 29355 29356
* 150 1
+ 734 59
= 29358 29359
all 29360
spec 80 5 3033
spec 29361 255 29362
spec 29357 7081 29363
subst 29281 29309 29284 29354 29364
subst 29281 29284 29272 29306 29365
* 29277 128
* 29279 8802
= 29368 29355
refl 29367
law 29370
subst 29369 128 7081 9033 29371
* 1 8802
= 29274 29373
spec 15900 5 15901
refl 29273
law 29376
subst 29374 1122 29277 29375 29377
subst 29276 29367 29278 29372 29378
subst 29276 29278 29272 29366 29379
subst 29275 29273 29272 29380 29377
+ 3909 7930
+ 64 29382
+ 2465 29383
+ 5480 1818
+ 4011 29385
+ 3848 29386
= 29387 1
+ 2465 29382
+ 64 29389
+ 3848 29385
+ 4011 29391
= 29392 9826
= 29391 1
+ 2465 7930
+ 3909 29395
+ 3848 1818
+ 5480 29397
= 29398 20249
+ 3848 1
+ 1 3848
= 29400 29401
spec 15 2465 3033
spec 29402 7930 29403
refl 29396
law 29405
subst 29399 29395 29270 29404 29406
+ 3848 20249
+ 5480 29400
= 29408 29409
+ 2454 8
+ 2454 1
+ 5 29412
= 29411 29413
all 29414
spec 34 2465 3033
spec 29415 3909 29416
spec 29410 7930 29417
subst 29394 29396 29271 29407 29418
refl 29390
law 29420
subst 29393 29389 29271 29419 29421
+ 3848 9826
+ 4011 29400
= 29423 29424
spec 29415 64 29416
spec 29425 29382 29426
subst 29388 29390 29272 29422 29427
* 1122 1
+ 7930 29429
+ 2465 29430
+ 3848 29262
= 29432 29400
= 29262 1
+ 64 3909
+ 7930 29435
+ 4011 5480
+ 1818 29437
= 29438 1
+ 7930 3909
+ 64 29440
+ 1818 5480
+ 4011 29442
= 29443 9826
spec 10763 3909 10764
refl 29441
law 29446
subst 29444 29440 29382 29445 29447
spec 28776 3909 28777
subst 29439 29441 29383 29448 29449
= 29262 10761
= 29261 1
* 29277 1
* 29279 5
= 29454 1
+ 59 1559
+ 69 3857
= 29457 1
+ 64 1559
+ 4011 3857
= 29460 9826
refl 29459
law 29462
subst 29461 1559 3909 5488 29463
= 29457 16548
refl 29456
law 29466
subst 29465 59 64 5839 29467
subst 29458 29459 29435 29464 29468
spec 29357 1 29363
subst 29455 29456 29435 29469 29470
= 29261 64
refl 29429
law 29473
subst 29472 1122 29277 29375 29474
subst 29452 29453 29435 29471 29475
refl 29430
law 29477
subst 29451 29429 29435 29476 29478
subst 29434 29436 29383 29450 29479
refl 29431
law 29481
subst 29433 29430 29383 29480 29482
+ 1 29262
= 29263 29484
+ 3174 29430
refl 29486
law 29487
subst 29485 3174 2465 5102 29488
subst 29269 29431 29384 29483 29489
subst 29269 29384 29272 29428 29490
subst 29269 29272 29273 29381 29491
subst 29265 128 17 29268 29492
subst 29255 1122 142 29260 29493
mp 29251 29252 29494
intro 29495
mp 29248 3033 29496
intro 29497
gen 29498
mp 131 3033 29499
intro 29500
dne 29501
mp 29244 3033 29502
intro 29503
gen 29504
mp 146 3033 29505
intro 29506
dne 29507
intro 29508
intro 29509
gen 29510
gen 29511
gen 29512
gen 29513
mp 173 29240 29514
intro 29515
+ 2416 1
= 29517 148
imp 29518 89
all 29519
imp 29520 89
+ 2419 1
= 29522 2416
imp 29523 89
all 29524
imp 29525 89
+ 2416 8
= 29527 148
spec 29524 8 3033
+ 2419 18
= 29530 7081
+ 20172 1
= 29530 29532
= 29530 1
+ 5 8775
+ 1 29535
+ 1122 128
+ 20172 8802
= 1 29538
= 29538 1
+ 29277 7081
+ 29279 9055
= 29542 1
+ 1 8775
+ 5 29544
spec 32 8775 9717
+ 255 7081
+ 5 29547
+ 500 9055
+ 17 29549
= 29550 25
= 29549 1
+ 1 2416
+ 5 2419
= 29554 8
spec 15900 127 15901
refl 29553
law 29557
subst 29555 2416 8775 29556 29558
+ 391 8
+ 5 16027
= 29560 29561
all 29562
spec 34 255 3033
spec 29563 1 29564
spec 8745 127 29565
subst 29552 29553 29544 29559 29566
refl 29548
law 29568
subst 29551 29547 29544 29567 29569
+ 29279 1
+ 17 8743
= 29571 29572
spec 20277 255 20278
spec 29573 7081 29574
subst 29543 29548 29545 29570 29575
subst 29543 29545 29536 29546 29576
+ 29277 128
+ 29279 8802
= 29579 29571
refl 29578
law 29581
subst 29580 128 7081 9033 29582
+ 1 8802
= 29538 29584
refl 29537
law 29586
subst 29585 1122 29277 29375 29587
subst 29540 29578 29541 29583 29588
subst 29540 29541 29536 29577 29589
subst 29539 29537 29536 29590 29587
+ 8775 13
+ 142 500
+ 29593 7367
= 29594 1
+ 1 29277
+ 127 29596
+ 5 29279
+ 142 29598
= 29599 1
+ 127 29277
+ 1 29601
+ 142 29279
+ 5 29603
= 29604 8
+ 142 25
= 29606 29196
spec 9043 5 9044
spec 29607 255 29608
refl 29602
law 29610
subst 29605 29601 29535 29609 29611
spec 8785 29277 20753
subst 29600 29602 29536 29612 29613
+ 255 13
+ 127 29615
+ 500 7367
+ 142 29617
= 29618 143
= 29617 1
+ 1 1122
+ 5 20172
= 29622 8
refl 29621
law 29624
subst 29623 1122 29277 29375 29625
spec 8745 5 29565
subst 29620 29621 29596 29626 29627
refl 29616
law 29629
subst 29619 29615 29596 29628 29630
+ 29593 1
+ 142 8743
= 29632 29633
= 16299 9040
all 29635
spec 23 127 3033
spec 29636 255 29637
spec 29634 13 29638
subst 29595 29616 29597 29631 29639
subst 29595 29597 29536 29614 29640
+ 8775 8
+ 29593 18
= 29643 29632
refl 29642
law 29645
subst 29644 8 13 9852 29646
+ 1 18
= 29530 29648
refl 29527
law 29650
subst 29649 2416 8775 29556 29651
subst 29534 29642 29592 29647 29652
subst 29534 29592 29536 29641 29653
subst 29534 29536 29537 29591 29654
subst 29533 128 17 29268 29655
subst 29531 1122 142 29260 29656
mp 29528 29529 29657
intro 29658
mp 29526 3033 29659
intro 29660
gen 29661
mp 131 3033 29662
intro 29663
dne 29664
mp 29521 3033 29665
intro 29666
gen 29667
mp 146 3033 29668
intro 29669
dne 29670
intro 29671
intro 29672
gen 29673
gen 29674
gen 29675
gen 29676
mp 160 29516 29677
intro 29678
= 8783 17
spec 14651 8 3033
+ 255 18
= 29682 1
= 29682 13
= 1 18565
subst 29685 8802 127 3033 18698
subst 2502 127 8802 29686 4477
+ 1 9055
+ 18565 5
= 1 29689
= 29689 1
+ 18865 5
= 29692 1
+ 5 9030
spec 32 142 9717
+ 17 1122
= 29696 25
spec 8733 1 8734
refl 8784
law 29699
subst 29697 143 9030 29698 29700
+ 18865 1
+ 17 8731
= 29702 29703
spec 20277 142 20278
spec 29704 1 29705
subst 29693 8784 29694 29701 29706
subst 29693 29694 29688 29695 29707
= 29689 13
spec 8733 5 8734
refl 8803
law 29711
subst 29709 8802 9055 29710 29712
subst 29691 9072 29688 29708 29713
subst 29690 8803 29688 29714 29712
+ 142 13
+ 255 7367
= 29717 1
+ 5 18565
= 29719 8
refl 29584
law 29721
subst 29720 8802 9055 29710 29722
spec 8746 1 8747
spec 9042 5 29724
subst 29718 29584 29688 29723 29725
= 29682 8731
refl 8783
law 29728
subst 29727 8 13 9852 29729
subst 29683 29716 29688 29726 29730
subst 29683 29688 8803 29715 29731
subst 29684 8802 127 29687 29732
subst 29683 128 17 29268 29733
mp 29680 29681 29734
intro 29735
mp 14653 3033 29736
intro 29737
gen 29738
mp 131 3033 29739
intro 29740
dne 29741
mp 19850 3033 29742
intro 29743
gen 29744
mp 131 3033 29745
intro 29746
dne 29747
intro 29748
intro 29749
gen 29750
gen 29751
gen 29752
mp 141 29679 29753
intro 29754
= 7113 1
spec 121 0 3033
= 7115 1
subst 29758 5 1 3033 7119
mp 29756 29757 29759
intro 29760
intro 29761
gen 29762
gen 29763
mp 126 29755 29764
intro 29765
= 7954 208
spec 115 51 3033
subst 1415 208 371 7973 29030
subst 7958 371 208 29769 7956
mp 29767 29768 29770
intro 29771
gen 29772
mp 118 29766 29773
intro 29774
spec 110 1 3033
mp 3 29776 9549
intro 29777
gen 29778
mp 113 29775 29779
intro 29780
= 7959 1
spec 105 0 3033
mp 29782 29783 7963
intro 29784
gen 29785
mp 108 29781 29786
intro 29787
* 1 0
= 29789 0
spec 100 0 3033
mul0 1
law 29792
mp 29790 29791 29793
intro 29794
gen 29795
mp 103 29788 29796
intro 29797
spec 95 1 3033
mp 56 29799 5945
intro 29800
gen 29801
mp 98 29798 29802
intro 29803
spec 90 51 3033
mp 53 29805 9748
intro 29806
gen 29807
mp 93 29804 29808
intro 29809
* 69 208
* 17 236
= 29811 29812
imp 84 29813
all 29814
* 59 0
* 5 29789
= 29816 29817
ind 84
* 69 0
= 29820 1
= 9510 70
= 1 9509
refl 29789
law 29824
subst 29823 29789 0 29793 29825
subst 29822 0 29789 29826 9515
subst 3710 9509 29817 29827 9516
mul0 59
law 29829
subst 29821 0 29817 29828 29830
mp 29818 29819 29831
* 1023 6
= 29833 1
+ 82 69
* 1023 5
+ 29836 1023
= 29837 1
+ 83 69
+ 23319 1023
= 29840 1
+ 59 5
* 17 29842
+ 69 17
* 127 29844
= 29845 734
= 1 28668
mulS 5 1
law 29848
refl 236
law 29850
subst 29847 236 29842 29849 29851
refl 29843
law 29853
subst 29846 29842 236 29852 29854
= 1 29845
* 127 1457
+ 23319 734
= 29857 29858
spec 21138 59 21139
spec 29859 5 29860
subst 29856 29843 29839 29861 29854
subst 29841 29843 29812 29855 29862
= 29837 22496
refl 29835
law 29865
subst 29864 82 83 3033 29866
subst 29838 29839 29812 29863 29867
mulS 69 1
law 29869
subst 29834 29835 29812 29868 29870
intro 29871
gen 29872
mp 29815 29832 29873
gen 29874
gen 29875
mp 87 29810 29876
intro 29877
* 2365 5
= 29879 1
* 1 18
* 5 2365
= 29882 1
+ 5201 64
+ 7930 4011
= 29885 1
+ 70 64
+ 163 4011
= 29888 14103
spec 66 1 3033
spec 65 5 29890
refl 29887
law 29892
subst 29889 64 59 29891 29893
= 29885 8028
spec 65 17 29890
refl 29884
law 29897
subst 29895 5201 70 29896 29898
subst 29886 29887 77 29894 29899
* 5 128
+ 7930 59
= 29901 29902
spec 73 17 9755
spec 29903 5 29904
subst 29883 29884 77 29900 29905
* 2365 1
* 1 2365
= 29907 29908
spec 66 18 3033
spec 29909 1 29910
subst 29880 29881 77 29906 29911
gen 29912
gen 29913
gen 29914
mp 81 29878 29915
intro 29916
* 17 12600
+ 69 235
= 29918 29919
imp 72 29920
all 29921
* 5 7959
+ 59 9509
= 29923 29924
ind 72
* 17 7113
= 29927 1
+ 59 0
+ 69 0
= 29930 1457
refl 29929
law 29932
subst 29931 0 9509 9516 29933
= 1 29930
add0 59
law 29936
subst 29935 29929 59 29937 29933
subst 24673 29929 29924 29934 29938
= 29927 70
refl 29923
law 29941
subst 29940 7959 1 7963 29942
subst 29928 59 29924 29939 29943
mp 29925 29926 29944
* 127 12601
= 29946 1
* 17 9
* 127 12588
= 29949 1
+ 68 17
* 127 18
+ 29952 127
= 29953 1
+ 71 17
+ 1023 163
+ 29956 127
= 29957 1
+ 70 17
+ 69 29959
+ 163 127
+ 1023 29961
= 29962 1655
mulS 17 1
law 29964
subst 28589 235 29959 29965 28591
refl 29960
law 29967
subst 29963 29959 235 29966 29968
+ 29956 1
+ 1023 14103
= 29970 29971
+ 14400 1
+ 1686 8
= 29973 29974
all 29975
spec 23 69 3033
spec 29976 70 29977
spec 29972 17 29978
subst 29958 29960 29919 29969 29979
= 29953 7081
refl 29951
law 29982
subst 29981 68 71 3033 29983
subst 29954 29955 29919 29980 29984
mulS 17 8
law 29986
subst 29950 29951 29919 29985 29987
= 29946 734
refl 29918
law 29990
subst 29989 12600 9 28867 29991
subst 29947 29948 29919 29988 29992
intro 29993
gen 29994
mp 29922 29945 29995
gen 29996
gen 29997
mp 75 29917 29998
intro 29999
= 236 8019
imp 65 30001
all 30002
= 29789 48
ind 65
= 9509 1
subst 30006 0 48 7894 29793
mp 30004 30005 30007
= 28668 1
= 29844 1
spec 62 1 3033
spec 61 5 30011
subst 8022 8019 8021 30012 8039
= 29844 42
refl 29842
law 30015
subst 30014 59 64 3033 30016
subst 30010 8021 8019 30013 30017
subst 30009 29842 8019 30018 29849
intro 30019
gen 30020
mp 30003 30008 30021
gen 30022
mp 67 30000 30023
intro 30024
* 6 208
+ 236 208
= 30026 30027
imp 61 30028
all 30029
+ 29789 0
= 27622 30031
ind 61
= 27626 1
+ 9509 0
= 1 30035
add0 29789
law 30037
refl 30031
law 30039
subst 30036 30031 29789 30038 30040
subst 3710 29789 30031 30041 29826
subst 30034 0 30031 30042 27630
mp 30032 30033 30043
* 183 6
= 30045 1
+ 14678 183
= 30047 1
+ 60 6
+ 69 5
+ 30050 183
= 30051 1
+ 60 5
s 30053
+ 30050 17
s 30055
= 30056 1
+ 29842 1
s 30058
+ 29844 5
s 30060
= 30061 1
+ 29842 208
+ 29844 6
= 30064 9882
refl 30063
law 30066
subst 30065 29842 236 29852 30067
= 1 30064
addS 29842 1
law 30070
subst 30069 30063 30059 30071 30067
subst 30062 30063 30027 30068 30072
= 30056 208
+ 30050 1
+ 1457 5
= 30075 30076
+ 1105 1
+ 1655 5
= 30078 30079
all 30080
spec 29 59 3033
spec 30081 1 30082
spec 30077 5 30083
refl 30054
law 30085
subst 30074 30053 30058 30084 30086
subst 30057 30059 30027 30073 30087
addS 60 5
law 30089
subst 30052 30054 30027 30088 30090
= 30047 29057
subst 30092 58 60 3033 27746
subst 30048 30049 30027 30091 30093
mulS 6 1
law 30095
subst 30046 27744 30027 30094 30096
intro 30097
gen 30098
mp 30030 30044 30099
gen 30100
mp 63 30025 30101
intro 30102
* 51 208
= 30104 208
imp 56 30105
all 30106
= 24444 0
ind 56
mp 30108 30109 24524
* 51 6
= 30111 1
+ 55 51
+ 372 51
= 30114 1
+ 55 0
s 30116
+ 372 0
s 30118
= 30119 1
subst 24602 55 1 3033 24604
= 30119 208
add0 55
law 30123
refl 30117
law 30125
subst 30122 30116 55 30124 30126
subst 30120 24595 208 30121 30127
addS 55 0
law 30129
subst 30115 30117 208 30128 30130
mulS 51 1
law 30132
subst 30112 30113 208 30131 30133
intro 30134
gen 30135
mp 30107 30110 30136
mp 57 30103 30137
intro 30138
= 9745 1
+ 29789 1
+ 9509 5
= 30142 1
= 30142 13
refl 30141
law 30145
subst 30144 29789 0 29793 30146
subst 30143 2 1 9549 30147
mulS 1 0
law 30149
subst 30140 30141 1 30148 30150
gen 30151
mp 54 30139 30152
intro 30153
* 0 208
= 30155 0
imp 49 30156
all 30157
= 748 0
ind 49
mp 30159 30160 26334
* 0 6
= 30162 1
+ 48 0
+ 7885 0
= 30165 1
add0 48
law 30167
subst 30166 48 0 3033 30168
mulS 0 1
law 30170
subst 30163 30164 0 30169 30171
intro 30172
gen 30173
mp 30158 30161 30174
mp 50 30154 30175
intro 30176
= 128 25
imp 30178 26830
= 143 8
imp 30180 14419
all 30181
spec 40 17 3033
spec 30182 5 30183
spec 30179 1 30184
= 150 1
spec 14 5 7955
subst 7063 13 8 30187 3033
subst 30186 42 8 30188 15831
mp 36 30185 30189
intro 30190
gen 30191
gen 30192
gen 30193
mp 47 30177 30194
intro 30195
+ 17 208
= 30197 12600
imp 30198 37
imp 38 30199
all 30200
= 7113 7959
imp 30202 119
ind 38
subst 29758 7959 1 7963 3033
subst 1702 7113 1 30205 8417
intro 30206
mp 30203 30204 30207
= 29090 9
inj 25 8
law 30210
+ 127 6
= 30212 1
subst 30213 12600 9 28867 3033
= 1 30212
addS 17 1
law 30216
refl 30197
law 30218
subst 30215 30197 29090 30217 30219
subst 29093 30197 9 30214 30220
mp 30209 30211 30221
mp 36 3033 30222
intro 30223
intro 30224
gen 30225
mp 30201 30208 30226
gen 30227
gen 30228
mp 41 30196 30229
intro 30230
+ 127 18
= 30232 1
+ 2365 5
= 30234 1
+ 16351 1
= 30236 20998
spec 20277 17 20278
spec 30237 1 30238
= 30234 13
spec 7082 5 7083
refl 19
law 30242
subst 30240 18 7367 30241 30243
subst 30235 11759 31 30239 30244
= 1 30234
+ 2365 1
= 30247 20997
spec 8805 5 8806
spec 30248 1 30249
subst 30246 19 20 30250 30243
subst 30233 19 31 30245 30251
gen 30252
gen 30253
gen 30254
mp 35 30231 30255
intro 30256
+ 17 13
+ 150 17
= 1 30259
spec 8805 1 8806
spec 20276 5 30261
refl 26
law 30263
subst 30260 26 30258 30262 30264
= 30232 128
refl 20
law 30267
subst 30266 8 13 9852 30268
subst 30233 30258 26 30265 30269
subst 30235 20 26 30270 30250
gen 30271
gen 30272
gen 30273
mp 30 30257 30274
intro 30275
+ 18 208
+ 17 12600
= 30277 30278
imp 21 30279
all 30280
+ 8 0
+ 5 7959
= 30282 30283
ind 21
+ 18 0
= 30286 1
= 1 7113
refl 7959
law 30289
subst 30288 7959 1 7963 30290
subst 12384 1 7959 30291 9552
add0 8
law 30293
subst 30287 8 30283 30292 30294
mp 30284 30285 30295
+ 2365 6
= 30297 1
s 19
s 30234
= 30300 1
s 20
s 30232
= 30303 1
+ 17 9
+ 127 12588
= 30306 128
refl 30305
law 30308
subst 30307 9 12600 28868 30309
= 1 30306
addS 17 8
law 30312
subst 30311 30305 30302 30313 30309
subst 30304 30305 30278 30310 30314
= 30300 208
refl 30299
law 30317
subst 30316 19 20 3033 30318
subst 30301 30302 30278 30315 30319
addS 18 1
law 30321
subst 30298 30299 30278 30320 30322
intro 30323
gen 30324
mp 30281 30296 30325
gen 30326
gen 30327
mp 24 30276 30328
intro 30329
= 12600 11736
imp 14 30331
all 30332
= 7959 2
ind 14
= 1 16289
refl 2
law 30337
subst 30336 2 1 9549 30338
subst 29756 1 2 30339 7963
mp 30334 30335 30340
spec 11 1 3033
spec 10 5 30342
subst 11738 11736 11682 30343 11744
subst 12610 8 13 3033 12612
subst 12599 11682 11736 30344 30345
subst 12603 9 11736 30346 28867
intro 30347
gen 30348
mp 30333 30341 30349
gen 30350
mp 16 30330 30351
intro 30352
+ 6 208
s 12600
= 30354 30355
imp 10 30356
all 30357
+ 208 0
= 30359 7960
ind 10
+ 6 0
= 30362 1
subst 29008 1 7959 30291 29030
add0 208
law 30365
subst 30363 208 7960 30364 30366
mp 30360 30361 30367
+ 183 6
= 30369 1
s 7
s 22680
= 30372 1
s 9
s 12588
= 30375 208
refl 30374
law 30377
subst 30376 9 12600 28868 30378
= 30372 208
refl 30371
law 30381
subst 30380 7 9 3033 30382
subst 30373 30374 30355 30379 30383
addS 6 1
law 30385
subst 30370 30371 30355 30384 30386
intro 30387
gen 30388
mp 30358 30368 30389
gen 30390
mp 12 30353 30391
intro 30392
+ 0 208
= 30394 208
imp 3 30395
all 30396
= 24541 0
ind 3
mp 30398 30399 24543
+ 0 6
= 30401 1
s 2
s 16289
= 30404 208
refl 30403
law 30406
subst 30405 2 1 3033 30407
addS 0 1
law 30409
subst 30402 30403 208 30408 30410
intro 30411
gen 30412
mp 30397 30400 30413
mp 4 30393 30414"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 14
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 14 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 4 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 * n4))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (n2 = (n3 * n4))))))))))) :=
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
