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
= 23 1
imp 24 8
all 25
imp 26 8
s 4
+ 28 2
v n3
* 22 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n4
* 2 32
+ 38 4
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
* 4 2
= 47 1
imp 48 8
all 49
imp 50 8
= 47 30
imp 52 8
all 53
imp 54 8
= 2 1
imp 55 56
imp 51 57
all 58
s 28
+ 60 2
s 22
* 62 30
s 63
= 61 64
imp 65 8
all 66
imp 67 8
* 2 64
+ 69 28
= 37 70
imp 71 8
all 72
imp 73 8
imp 74 8
imp 68 75
imp 76 8
imp 59 77
imp 59 8
= 29 64
imp 80 8
all 81
imp 82 8
+ 69 4
= 37 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 83 89
imp 90 8
imp 79 91
imp 92 8
imp 78 93
imp 94 8
imp 46 95
imp 27 96
all 97
all 98
s 30
+ 100 2
s 1
* 102 4
s 103
= 101 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 30
= 12 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
imp 117 8
imp 99 118
imp 119 8
imp 120 8
imp 21 121
imp 122 8
imp 123 8
all 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 56
all 130"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
+ 51 1
* 51 5
s 347
= 346 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 0
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 174 0
imp 362 89
all 363
imp 364 89
v n7
= 59 366
imp 367 89
all 368
imp 369 89
= 59 117
imp 371 89
all 372
imp 373 89
= 1 51
imp 374 375
imp 370 376
all 377
s 6
+ 379 1
s 173
* 381 117
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 6
= 132 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 378 396
imp 378 89
= 7 383
imp 399 89
all 400
imp 401 89
+ 388 5
= 132 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
imp 398 410
imp 411 89
imp 397 412
imp 413 89
imp 297 414
imp 365 415
all 416
all 417
+ 251 1
= 419 348
imp 420 89
all 421
imp 422 89
+ 353 117
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 361 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 196
all 444
all 445
= 346 6
imp 447 89
all 448
imp 449 89
all 450
= 269 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 268 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
imp 306 297
all 464
all 465
all 466
all 467
imp 297 89
all 469
imp 470 89
all 471
all 472
all 473
v n6
s 475
= 174 476
imp 477 89
all 478
imp 479 89
v n8
= 59 481
imp 482 89
all 483
imp 484 89
imp 485 376
all 486
imp 487 396
imp 487 89
imp 489 410
imp 490 89
imp 488 491
imp 492 89
imp 297 493
imp 480 494
all 495
all 496
s 228
* 498 5
s 499
= 419 500
imp 501 89
all 502
imp 503 89
* 1 500
+ 505 117
= 17 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
imp 513 89
imp 497 514
imp 515 89
imp 516 89
imp 361 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
= 174 366
imp 526 89
all 527
imp 528 89
v n9
= 59 530
imp 531 89
all 532
imp 533 89
imp 534 376
all 535
imp 536 396
imp 536 89
imp 538 410
imp 539 89
imp 537 540
imp 541 89
imp 297 542
imp 529 543
all 544
all 545
* 231 5
s 547
= 419 548
imp 549 89
all 550
imp 551 89
* 1 548
+ 553 117
= 17 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
imp 546 562
imp 563 89
imp 564 89
imp 361 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
= 59 230
imp 574 89
all 575
imp 576 89
= 59 132
imp 578 89
all 579
imp 580 89
imp 581 375
imp 577 582
all 583
imp 584 199
imp 584 89
imp 586 109
imp 587 89
imp 585 588
imp 589 89
imp 590 89
imp 573 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 525 596
all 597
all 598
all 599
= 229 548
imp 601 89
all 602
imp 603 89
+ 553 132
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
imp 612 89
imp 546 613
imp 614 89
imp 615 89
imp 361 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 573 109
imp 624 625
all 626
all 627
all 628
all 629
= 346 17
imp 631 89
all 632
imp 633 89
= 346 5
imp 635 89
all 636
imp 637 89
= 346 69
imp 639 89
all 640
imp 641 89
imp 638 642
imp 634 643
all 644
all 645
* 117 1
= 647 17
imp 648 89
all 649
imp 650 89
= 647 69
imp 652 89
all 653
imp 654 89
imp 651 655
all 656
all 657
all 658
imp 178 113
all 660
all 661
= 25 69
imp 663 89
all 664
imp 665 89
imp 638 666
all 667
all 668
= 8 117
imp 670 89
all 671
imp 672 89
= 59 17
imp 674 89
all 675
imp 676 89
imp 673 677
imp 638 678
all 679
imp 126 89
imp 680 681
imp 682 89
imp 683 89
imp 638 684
imp 685 89
imp 686 89
all 687
imp 688 89
all 689
all 690
imp 638 202
all 692
* 5 5
* 5 694
s 695
= 58 696
imp 697 89
all 698
imp 699 89
imp 638 700
all 701
* 117 17
* 703 59
* 153 70
= 704 705
all 706
all 707
all 708
all 709
= 346 132
imp 711 89
all 712
imp 713 89
= 8 132
imp 715 89
all 716
imp 717 89
imp 718 577
imp 638 719
all 720
= 25 117
imp 722 89
all 723
imp 724 89
* 173 230
s 726
* 727 5
* 251 230
s 729
* 730 1
s 731
= 728 732
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 224 739
imp 725 740
imp 721 741
imp 714 742
all 743
all 744
all 745
all 746
s 70
* 5 748
+ 749 1
* 17 750
s 751
s 69
* 753 748
= 752 754
all 755
all 756
all 757
imp 209 374
imp 638 759
all 760
= 7 117
imp 762 89
all 763
imp 764 89
* 6 132
s 766
* 767 1
* 313 17
s 769
= 768 770
imp 771 89
all 772
imp 773 89
imp 765 774
all 775
imp 776 89
all 777
imp 778 89
imp 761 779
imp 634 780
all 781
all 782
s 256
+ 703 5
* 784 785
+ 17 786
* 1 785
+ 788 17
* 789 251
+ 790 5
= 787 791
all 792
all 793
all 794
all 795
* 313 1
= 797 5
imp 798 89
all 799
imp 800 89
+ 230 5
= 802 319
imp 803 89
all 804
imp 805 89
imp 806 89
imp 317 807
imp 808 89
imp 801 809
imp 326 810
all 811
all 812
all 813
all 814
all 815
= 346 117
imp 817 89
all 818
imp 819 89
imp 673 581
imp 638 821
all 822
= 5 319
imp 824 89
all 825
imp 826 89
imp 827 89
imp 317 828
imp 829 89
= 174 230
imp 831 89
all 832
imp 833 89
* 173 475
s 835
= 7 836
imp 837 89
all 838
imp 839 89
* 1 836
+ 841 5
= 366 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
= 117 842
imp 850 89
all 851
imp 852 89
imp 853 89
imp 840 854
imp 855 89
imp 849 856
imp 834 857
all 858
all 859
imp 860 89
imp 830 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 673 866
imp 823 867
imp 820 868
all 869
all 870
all 871
all 872
imp 297 718
all 874
all 875
all 876
all 877
= 133 5
imp 879 89
all 880
imp 881 89
* 173 132
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 117 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 849 897
imp 834 898
all 899
all 900
imp 901 89
all 902
imp 903 89
imp 882 904
imp 680 905
imp 638 906
all 907
all 908
all 909
all 910
s 236
= 419 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 117
= 17 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
= 174 475
imp 926 89
all 927
imp 928 89
* 173 366
s 930
= 7 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 5
= 481 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 944 297
imp 929 945
all 946
all 947
imp 948 89
imp 925 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
all 957
all 958
all 959
all 960
* 173 481
s 962
= 7 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 5
= 530 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 849
imp 834 977
all 978
all 979
= 174 117
imp 981 89
all 982
imp 983 89
= 230 890
imp 985 89
all 986
imp 987 89
imp 988 89
imp 888 989
imp 990 89
imp 991 849
imp 984 992
imp 980 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
imp 929 494
all 1002
all 1003
imp 925 89
imp 1004 1005
imp 1006 89
imp 1007 89
imp 361 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 581 376
all 1017
s 251
+ 1019 1
= 1020 500
imp 1021 89
all 1022
imp 1023 89
+ 505 251
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 1032 89
imp 497 1033
imp 1034 89
imp 1035 89
imp 361 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1018 1044
imp 1016 1045
all 1046
all 1047
all 1048
= 59 475
imp 1050 89
all 1051
imp 1052 89
imp 1053 376
all 1054
imp 1055 396
imp 1055 89
imp 1057 410
imp 1058 89
imp 1056 1059
imp 1060 89
imp 297 1061
imp 365 1062
all 1063
all 1064
imp 361 89
imp 1065 1066
imp 1067 89
imp 1068 89
imp 361 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
all 1077
= 70 5
imp 1079 89
all 1080
imp 1081 89
imp 197 113
imp 1082 1083
all 1084
all 1085
= 48 5
imp 1087 89
all 1088
imp 1089 89
imp 1090 196
all 1091
imp 677 109
imp 1082 1093
all 1094
all 1095
= 59 51
imp 1097 89
all 1098
imp 1099 89
imp 1100 375
all 1101
imp 677 375
imp 1100 1103
all 1104
imp 89 89
imp 1105 1106
imp 1106 1105
imp 1108 89
imp 1107 1109
imp 1110 89
all 1111
= 174 51
imp 1113 89
all 1114
imp 1115 89
imp 1100 376
all 1117
imp 1118 396
imp 1118 89
imp 1120 410
imp 1121 89
imp 1119 1122
imp 1123 89
imp 297 1124
imp 1116 1125
all 1126
all 1127
s 51
+ 1129 1
* 1129 5
s 1131
= 1130 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 51
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 361 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
= 419 1132
imp 1158 89
all 1159
imp 1160 89
+ 1137 117
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 1128 1170
imp 1171 89
imp 1172 89
imp 361 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 229 1132
imp 1182 89
all 1183
imp 1184 89
+ 1137 132
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
imp 1193 89
imp 1128 1194
imp 1195 89
imp 1196 89
imp 361 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1181 109
imp 1205 1206
all 1207
imp 529 1125
all 1209
all 1210
imp 1211 613
imp 1212 89
imp 1213 89
imp 361 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1211 562
imp 1223 89
imp 1224 89
imp 361 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 109
imp 1222 1234
all 1235
all 1236
hyp
spec 629 51 1238
spec 1237 51 1239
spec 1208 1 1240
spec 1207 51 1241
mp 1181 1242 1238
= 59 0
imp 1244 89
all 1245
imp 1246 89
imp 1247 375
imp 1100 1248
all 1249
imp 365 1125
all 1251
all 1252
imp 1253 1066
imp 1254 89
imp 1255 89
imp 361 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1253 432
imp 1265 89
imp 1266 89
imp 361 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 1020 1132
imp 1276 89
all 1277
imp 1278 89
+ 1137 251
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 1287 89
imp 1128 1288
imp 1289 89
imp 1290 89
imp 361 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1250 1299
imp 1275 1300
imp 929 1125
all 1302
all 1303
imp 1304 1005
imp 1305 89
imp 1306 89
imp 361 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 480 1125
all 1316
all 1317
imp 1318 1033
imp 1319 89
imp 1320 89
imp 361 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1118 1329
imp 1315 1330
all 1331
spec 1048 51 1238
spec 1332 0 1333
spec 1301 0 1334
spec 1077 51 1238
mp 1264 1335 1336
imp 1250 1106
imp 1106 1250
imp 1339 89
imp 1338 1340
spec 1111 0 1238
mp 1339 1238 1238
intro 1343
intro 1344
mp 1341 1342 1345
intro 1346
dne 1347
intro 1238
mp 1106 1348 1349
mp 1250 1337 1350
mp 1157 1243 1351
intro 1352
gen 1353
intro 1354
intro 1349
mp 1107 1238 1356
spec 1101 1 1238
mp 1100 1358 1238
intro 1359
intro 1360
gen 1361
intro 1362
mp 1108 1357 1363
intro 1364
gen 1365
mp 1112 1355 1366
intro 1367
spec 1095 1 1238
spec 1094 51 1369
mp 1100 1370 1238
spec 92 1 1238
mp 92 1371 1372
intro 1373
gen 1374
mp 1102 1368 1375
intro 1376
= 5 0
imp 1378 89
= 17 1
imp 673 1380
imp 126 1381
spec 219 5 1238
spec 1382 1 1383
= 647 5
imp 1385 89
all 1386
imp 1387 89
imp 197 126
imp 1388 1389
spec 1085 5 1238
spec 1390 1 1391
mp 1082 1392 1238
mp 197 1393 1238
mp 113 1384 1394
spec 1085 1 1238
spec 1084 5 1396
mp 677 1397 1238
mp 1379 1398 1238
mp 209 1395 1399
mp 109 1238 1400
intro 1401
= 1 5
= 1 17
refl 5
law 1405
subst 1404 5 0 1238 1406
subst 109 0 5 1407 1238
intro 1408
= 48 17
imp 1410 89
all 1411
imp 1412 89
spec 1091 5 1238
subst 374 1 0 1238 1238
mp 1413 1414 1415
mp 1378 1409 1416
refl 1
law 1418
subst 1403 1 5 1417 1419
mp 109 1238 1420
intro 1421
mp 197 1402 1422
intro 1423
dne 1424
mp 109 1238 1425
intro 1426
subst 1403 1 0 1238 1419
subst 1380 0 1 1428 1238
intro 1429
spec 1091 1 1238
subst 677 5 0 1238 1238
mp 1090 1431 1432
mp 196 1430 1433
mp 109 1238 1434
intro 1435
mp 1379 1427 1436
intro 1437
dne 1438
intro 1439
intro 1440
gen 1441
gen 1442
mp 1096 1377 1443
intro 1444
spec 49 1 1238
* 0 5
= 1 1447
refl 48
law 1449
subst 1448 48 5 1238 1450
subst 1380 48 0 1446 1451
mp 1378 1238 1452
intro 1453
gen 1454
mp 1089 1238 1455
intro 1456
dne 1457
intro 1458
gen 1459
mp 1092 1445 1460
intro 1461
+ 153 1
= 1463 17
imp 1464 89
all 1465
imp 1466 89
= 118 153
imp 1468 89
all 1469
imp 1470 89
= 133 151
imp 1472 89
all 1473
imp 1474 89
= 152 5
imp 1476 89
all 1477
imp 1478 89
imp 1479 882
imp 1475 1480
+ 230 1
= 1482 17
imp 1483 89
all 1484
imp 1485 89
= 1482 5
imp 1487 89
all 1488
imp 1489 89
imp 113 1490
imp 1486 1491
all 1492
spec 130 17 1238
spec 1493 70 1494
spec 1481 5 1495
* 132 5
= 133 1497
imp 1498 89
all 1499
imp 1500 89
imp 638 1501
spec 668 17 1238
spec 1502 1 1503
= 0 1
imp 1505 89
imp 1506 638
imp 102 1507
spec 215 0 1238
spec 1508 1 1509
spec 102 1 1238
mp 102 1510 1511
refl 0
law 1513
subst 196 0 1 1238 1514
mp 196 1238 1515
intro 1516
mp 1506 1512 1517
mp 638 1504 1518
mp 1471 1496 1519
= 153 1
imp 1521 1479
spec 115 70 1238
spec 1522 5 1523
mp 1079 1524 1238
mp 1467 1520 1525
intro 1526
* 17 0
mul0 17
law 1529
= 153 647
refl 70
law 1532
subst 1531 1 0 1238 1533
subst 1521 1528 0 1530 1534
= 1 153
subst 1536 70 5 1238 1533
subst 1380 70 0 1535 1537
mp 1378 1238 1538
intro 1539
mp 197 1527 1540
mp 122 1238 1541
intro 1542
gen 1543
mp 1081 1238 1544
intro 1545
dne 1546
intro 1547
intro 1548
gen 1549
gen 1550
mp 1086 1462 1551
intro 1552
= 0 354
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 352 1558
imp 1559 89
= 0 290
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 288 1565
imp 1566 89
imp 577 376
all 1568
= 0 389
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 387 1574
imp 1575 89
imp 1569 1576
imp 1569 89
= 0 403
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 402 1583
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1577 1587
imp 1588 89
imp 1567 1589
imp 365 1590
all 1591
all 1592
imp 1560 89
imp 1593 1594
imp 1595 89
imp 1596 89
imp 1560 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
spec 1075 0 1238
* 51 0
s 1604
= 346 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 0
= 0 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
* 173 0
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 0 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
* 381 0
s 1634
= 380 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 6
= 0 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1018 1648
imp 1018 89
= 7 1635
imp 1651 89
all 1652
imp 1653 89
+ 1640 5
= 0 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1650 1662
imp 1663 89
imp 1649 1664
imp 1665 89
imp 1633 1666
imp 365 1667
all 1668
all 1669
imp 1618 89
imp 1670 1671
imp 1672 89
imp 1673 89
imp 1618 1674
imp 1675 89
spec 1600 0 1238
+ 51 0
= 1678 1605
spec 1607 0 1238
= 1678 1
= 1 1605
= 1605 198
mul0 51
law 1684
refl 1605
law 1686
subst 1683 1604 0 1685 1687
subst 1682 1605 51 1688 1687
add0 51
law 1690
subst 1681 51 1605 1689 1691
mp 1679 1680 1692
intro 1693
mp 1609 1238 1694
* 0 1605
+ 1696 0
= 0 1697
spec 1613 0 1238
= 1 1697
= 1697 1
+ 0 0
add0 0
law 1703
+ 1 0
= 1697 1705
= 1696 1
* 0 51
spec 49 51 1238
= 1696 48
refl 1696
law 1711
subst 1710 1605 51 1688 1712
subst 1707 1708 0 1709 1713
refl 1697
law 1715
subst 1706 1696 0 1714 1716
subst 1701 1702 0 1704 1717
subst 1700 1697 0 1718 1716
mp 1698 1699 1719
intro 1720
mp 1615 1695 1721
intro 1722
mp 1618 1238 1723
= 174 17
imp 1725 89
all 1726
imp 1727 89
spec 186 5 1238
= 2 17
imp 1730 89
all 1731
imp 1732 89
= 419 0
imp 1734 89
all 1735
imp 1736 89
= 419 5
imp 1738 89
all 1739
imp 1740 89
imp 102 1741
imp 1737 1742
= 229 17
imp 1744 89
all 1745
imp 1746 89
= 229 5
imp 1748 89
all 1749
imp 1750 89
imp 113 1751
imp 1747 1752
all 1753
spec 130 6 1238
spec 1754 0 1755
spec 1743 5 1756
mp 365 1757 1238
spec 102 5 1238
mp 1733 1758 1759
mp 1728 1729 1760
intro 1761
dne 1762
intro 1763
intro 1764
gen 1765
gen 1766
mp 1670 1238 1767
mp 1618 1768 1723
intro 1769
mp 1673 1724 1770
intro 1771
mp 1676 1677 1772
intro 1773
mp 1602 1603 1774
intro 1775
gen 1776
mp 1078 1553 1777
intro 1778
s 366
= 174 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 543
all 1785
all 1786
+ 498 1
s 231
* 1789 5
s 1790
= 1788 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 228
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
imp 1804 89
imp 1787 1805
imp 1806 89
imp 1807 89
imp 361 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
s 481
= 174 1817
imp 1818 89
all 1819
imp 1820 89
v n10
= 59 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 376
all 1827
imp 1828 396
imp 1828 89
imp 1830 410
imp 1831 89
imp 1829 1832
imp 1833 89
imp 297 1834
imp 1821 1835
all 1836
all 1837
+ 1789 1
s 476
* 1840 5
s 1841
= 1839 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 231
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
imp 1855 89
imp 1838 1856
imp 1857 89
imp 1858 89
imp 361 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
= 7 727
imp 1868 89
all 1869
imp 1870 89
* 1 727
+ 1872 5
= 475 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 297
imp 1821 1881
all 1882
all 1883
imp 1884 89
imp 1855 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
s 1780
* 1893 5
s 1894
= 419 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 117
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
s 530
= 174 1909
imp 1910 89
all 1911
imp 1912 89
imp 849 297
imp 1913 1914
all 1915
all 1916
imp 1917 89
imp 1908 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
= 530 937
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 935 1931
imp 1932 89
imp 1933 297
imp 929 1934
all 1935
all 1936
imp 1937 89
imp 925 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
all 1946
all 1947
spec 960 5 1238
spec 1948 1 1949
spec 958 251 1950
spec 1926 173 1951
v n11
= 59 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 376
all 1958
imp 1959 396
imp 1959 89
imp 1961 410
imp 1962 89
imp 1960 1963
imp 1964 89
imp 297 1965
imp 1913 1966
all 1967
all 1968
+ 1840 1
= 1970 1895
imp 1971 89
all 1972
imp 1973 89
+ 1900 476
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 1982 89
imp 1969 1983
imp 1984 89
imp 1985 89
imp 361 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
s 1822
= 174 1995
imp 1996 89
all 1997
imp 1998 89
v n12
= 59 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 376
all 2005
imp 2006 396
imp 2006 89
imp 2008 410
imp 2009 89
imp 2007 2010
imp 2011 89
imp 297 2012
imp 1999 2013
all 2014
all 2015
+ 1893 1
s 1817
* 2018 5
s 2019
= 2017 2020
imp 2021 89
all 2022
imp 2023 89
* 1 2020
+ 2025 1780
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2024 2031
imp 2032 89
imp 2033 89
imp 2016 2034
imp 2035 89
imp 2036 89
imp 361 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 370 375
imp 485 2046
all 2047
imp 2048 1855
imp 2048 89
+ 231 1
= 2051 1842
imp 2052 89
all 2053
imp 2054 89
+ 1847 230
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2050 2063
imp 2064 89
imp 2049 2065
imp 2066 89
= 117 354
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 352 2072
imp 2073 89
= 230 290
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 288 2079
imp 2080 89
= 230 389
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 387 2086
imp 2087 89
imp 1959 2088
= 230 403
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 402 2094
imp 2095 89
imp 1961 2096
imp 2097 89
imp 2089 2098
imp 2099 89
imp 2081 2100
imp 1913 2101
all 2102
all 2103
= 117 1975
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 1974 2109
imp 2110 89
imp 2111 89
imp 2104 2112
imp 2113 89
imp 2114 89
imp 2074 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
spec 2043 5 1238
spec 2118 1 1238
* 51 117
s 2123
= 346 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 0
= 132 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
= 346 476
imp 2138 89
all 2139
imp 2140 89
= 346 1780
imp 2142 89
all 2143
imp 2144 89
* 51 132
s 2146
= 7 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 5
= 230 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
* 51 17
s 2161
= 7 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 5
= 117 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2160 2175
imp 2145 2176
spec 1883 0 1238
spec 2177 0 2178
spec 450 230 1238
mp 2141 2179 2180
mp 2137 2181 1238
mp 361 1238 2182
= 5 366
imp 2184 89
= 174 481
imp 2186 89
all 2187
imp 2188 89
* 381 230
s 2190
= 380 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 6
= 475 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
+ 381 1
= 2205 1817
imp 2206 89
all 2207
imp 2208 89
= 1020 1909
imp 2210 89
all 2211
imp 2212 89
* 1019 475
s 2214
= 7 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 5
= 366 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
* 1019 132
s 2229
= 7 2230
imp 2231 89
all 2232
imp 2233 89
* 1 2230
+ 2235 5
= 230 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2234 2241
imp 2242 89
imp 2228 2243
imp 2213 2244
imp 944 1880
imp 1999 2246
all 2247
spec 2248 6 1238
spec 2245 198 2249
= 1020 6
imp 2251 89
all 2252
imp 2253 89
imp 1741 2254
spec 180 6 1238
spec 2255 366 2256
mp 2189 2257 1238
mp 2209 2250 2258
imp 1828 2204
= 7 2191
imp 2261 89
all 2262
imp 2263 89
+ 2196 5
= 475 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 1830 2272
imp 2273 89
imp 2260 2274
= 419 530
imp 2276 89
all 2277
imp 2278 89
* 251 475
s 2280
= 7 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 5
= 366 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 1957 582
all 2295
= 380 2215
imp 2297 89
all 2298
imp 2299 89
+ 2220 6
= 366 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2296 2308
imp 2296 89
imp 2310 2228
imp 2311 89
imp 2309 2312
imp 2313 89
imp 2294 2314
imp 2279 2315
= 174 1822
imp 2317 89
all 2318
imp 2319 89
* 381 366
s 2321
= 380 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 6
= 481 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2006 2335
= 7 2322
imp 2337 89
all 2338
imp 2339 89
+ 2327 5
= 481 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2008 2348
imp 2349 89
imp 2336 2350
imp 2351 89
imp 944 2352
imp 2320 2353
all 2354
spec 2355 5 1238
spec 2316 1 2356
mp 2189 2357 1238
all 2248
s 1953
= 174 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 977
all 2365
all 2366
= 419 1909
imp 2368 89
all 2369
imp 2370 89
imp 338 2294
imp 2371 2372
imp 2367 2373
s 2000
= 174 2375
imp 2376 89
all 2377
imp 2378 89
* 173 530
s 2380
= 7 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 5
= 1822 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 944
imp 2379 2395
all 2396
all 2397
imp 1880 944
imp 1999 2399
imp 2398 2400
all 2401
* 173 1822
s 2403
= 7 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 5
= 1953 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 976
imp 834 2418
all 2419
all 2420
imp 849 976
imp 984 2422
imp 2421 2423
all 2424
all 2425
* 173 1953
s 2427
= 7 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 5
= 2000 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 1822 842
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 840 2446
imp 2447 89
imp 2441 2448
imp 834 2449
all 2450
all 2451
= 481 890
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 888 2457
imp 2458 89
imp 2459 2394
imp 984 2460
imp 2452 2461
all 2462
all 2463
all 2464
* 173 2000
s 2466
= 7 2467
imp 2468 89
all 2469
imp 2470 89
v n13
* 1 2467
+ 2473 5
= 2472 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2471 2479
imp 2480 89
imp 2481 849
imp 834 2482
all 2483
all 2484
imp 991 2417
imp 984 2486
imp 2485 2487
all 2488
all 2489
all 2490
all 2491
v n14
= 2493 969
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 967 2498
imp 2499 89
imp 2500 849
imp 834 2501
all 2502
all 2503
= 2000 842
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 840 2509
imp 2510 89
imp 991 2511
imp 984 2512
imp 2504 2513
all 2514
all 2515
all 2516
all 2517
all 2518
spec 1000 230 1238
spec 2519 132 2520
spec 2492 117 2521
spec 2465 17 2522
spec 2426 1780 2523
spec 2402 5 2524
spec 2374 1 2525
mp 2359 2526 1238
mp 1821 2527 1238
mp 297 2528 1238
mp 1880 2358 2529
mp 2260 1238 1238
intro 2531
intro 2532
mp 2275 2530 2533
intro 2534
dne 2535
mp 1828 2536 1238
mp 2204 2259 2537
intro 2538
mp 1829 1238 2539
spec 2245 1 2249
mp 2209 2541 2258
mp 2273 1238 1238
intro 2543
intro 2544
mp 2275 2530 2545
intro 2546
dne 2547
mp 1830 2548 1238
mp 2272 2542 2549
intro 2550
mp 1831 2540 2551
intro 2552
intro 2553
= 25 481
imp 2555 89
all 2556
imp 2557 89
imp 1380 89
imp 2559 1741
imp 126 2560
spec 215 5 1238
spec 2561 366 2562
= 419 6
imp 2564 89
all 2565
imp 2566 89
imp 2567 126
spec 661 5 1238
spec 2568 366 2569
mp 1821 2570 1238
mp 2558 2563 2571
mp 2185 2572 1238
mp 2189 2554 2573
mp 1834 1238 2574
intro 2575
imp 1957 1103
all 2577
* 379 132
s 2579
= 2205 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 173
= 230 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2578 2593
imp 2578 89
= 174 2580
imp 2596 89
all 2597
imp 2598 89
+ 2585 17
= 230 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2595 2607
imp 2608 89
imp 2594 2609
imp 2610 89
subst 1404 5 366 1238 1406
imp 1826 375
imp 1957 2613
all 2614
s 1909
* 2616 132
s 2617
= 380 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 6
= 230 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2615 2631
imp 2615 89
= 7 2618
imp 2634 89
all 2635
imp 2636 89
+ 2623 5
= 230 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
imp 2633 2645
imp 2646 89
imp 2632 2647
imp 2648 89
* 1817 117
s 2650
= 7 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 5
= 132 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
+ 1780 1
= 2665 2651
imp 2666 89
all 2667
imp 2668 89
+ 2656 366
= 132 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
+ 1817 1
* 1909 132
s 2679
= 2678 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 481
= 230 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
= 7 2680
imp 2694 89
all 2695
imp 2696 89
+ 2685 5
= 230 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
= 366 1
imp 2705 2706
imp 2693 2707
* 1995 230
s 2709
= 174 2710
imp 2711 89
all 2712
imp 2713 89
* 1 2710
+ 2715 17
= 475 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2714 2721
imp 2722 89
= 7 2710
imp 2724 89
all 2725
imp 2726 89
+ 2715 5
= 475 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 2735 109
imp 2723 2736
all 2737
= 174 2281
imp 2739 89
all 2740
imp 2741 89
+ 2286 17
= 366 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2294 109
imp 2750 2751
all 2752
all 2753
= 481 319
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 317 2759
imp 2760 89
= 481 331
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 330 2766
imp 2767 89
imp 2768 109
imp 2761 2769
all 2770
all 2771
all 2772
spec 344 117 1238
spec 2773 17 2774
spec 2754 366 2775
spec 2738 475 2776
spec 2708 1 2777
* 1817 230
s 2779
= 2665 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 366
= 475 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
= 2678 1817
imp 2794 89
all 2795
imp 2796 89
+ 1909 1
= 2798 1909
imp 2799 89
all 2800
imp 2801 89
* 1909 475
s 2803
= 7 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 5
= 366 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 2705
imp 2802 2818
spec 2248 366 1238
spec 2819 475 2820
spec 97 1780 1238
mp 2797 2821 2822
mp 2793 2823 1238
mp 2677 2778 2824
= 174 767
imp 2826 89
all 2827
imp 2828 89
* 1 767
+ 2830 17
= 230 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
subst 2838 5 366 1238 1238
mp 2664 2825 2839
subst 2649 475 1 2840 1238
subst 2611 366 5 2612 2841
mp 1834 1238 2842
intro 2843
mp 2185 2576 2844
intro 2845
dne 2846
intro 2847
intro 2848
gen 2849
gen 2850
mp 1838 1238 2851
mp 1855 2852 1238
intro 2853
mp 1858 2183 2854
intro 2855
mp 1861 2122 2856
intro 2857
mp 2120 2121 2858
intro 2859
intro 2860
mp 2049 1238 1349
mp 2048 1238 1238
intro 2863
dne 2864
intro 2865
mp 2064 2862 2866
intro 2867
mp 2067 2861 2868
intro 2869
mp 1884 1238 1238
intro 2871
intro 2872
mp 1886 1238 2873
intro 2874
dne 2875
mp 1884 2870 2876
intro 2877
mp 1855 1238 1238
intro 2879
intro 2880
mp 1886 1238 2881
intro 2882
dne 2883
mp 1855 2878 2884
intro 2885
mp 1887 2886 1238
mp 2045 1238 2887
intro 2888
gen 2889
mp 1889 1238 2890
intro 2891
dne 2892
mp 1994 1238 2893
intro 2894
gen 2895
mp 1892 1952 2896
intro 2897
dne 2898
intro 2899
mp 925 1238 1238
intro 2901
intro 2902
mp 1006 1238 2903
intro 2904
dne 2905
mp 925 2900 2906
intro 2907
mp 1004 1238 1238
intro 2909
intro 2910
mp 1006 1238 2911
intro 2912
dne 2913
mp 1004 2908 2914
intro 2915
mp 1007 1238 1238
intro 2917
intro 2918
mp 1009 1238 2919
intro 2920
dne 2921
mp 1007 2916 2922
intro 2923
mp 361 1238 1238
intro 2925
intro 2926
mp 1009 1238 2927
intro 2928
dne 2929
mp 361 2924 2930
intro 2931
mp 1010 2932 1238
mp 1867 1238 2933
intro 2934
gen 2935
mp 1012 1238 2936
intro 2937
dne 2938
mp 1816 1238 2939
intro 2940
gen 2941
mp 1015 1238 2942
intro 2943
dne 2944
intro 2945
intro 2946
gen 2947
gen 2948
gen 2949
mp 1049 1779 2950
intro 2951
* 251 366
s 2953
= 7 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 5
= 481 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 89
all 2968
imp 976 89
all 2970
imp 2971 89
= 1822 290
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 288 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
all 2982
spec 473 475 1238
spec 2983 230 2984
spec 2972 5 2985
= 174 2954
imp 2987 89
all 2988
imp 2989 89
+ 2959 17
= 481 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
* 228 481
s 2999
= 7 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 5
= 530 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
= 174 730
imp 3014 89
all 3015
imp 3016 89
* 1 730
+ 3018 17
= 475 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
= 7 730
imp 3027 89
all 3028
imp 3029 89
+ 3018 5
= 475 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
* 228 475
s 3039
= 174 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 17
= 366 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
= 7 3040
imp 3054 89
all 3055
imp 3056 89
+ 3045 5
= 366 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 109
imp 3053 3066
* 231 366
s 3068
= 174 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 17
= 481 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 7 3069
imp 3083 89
all 3084
imp 3085 89
+ 3074 5
= 481 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 109
imp 3082 3095
all 3096
* 251 481
s 3098
= 174 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 17
= 530 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
= 7 3099
imp 3113 89
all 3114
imp 3115 89
+ 3104 5
= 530 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 109
imp 3112 3125
all 3126
all 3127
= 1822 319
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 317 3133
imp 3134 89
= 1822 331
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 330 3140
imp 3141 89
imp 3142 109
imp 3135 3143
all 3144
all 3145
all 3146
spec 344 230 1238
spec 3147 132 3148
spec 3128 17 3149
spec 3097 1 3150
spec 3067 5 3151
= 419 132
imp 3153 89
all 3154
imp 3155 89
= 229 230
imp 3157 89
all 3158
imp 3159 89
imp 3013 3065
imp 3160 3161
imp 929 2395
all 3163
spec 3164 17 1238
spec 3162 1 3165
mp 3156 3166 1238
mp 2967 3167 1238
mp 3038 3152 3168
mp 3026 3169 1238
subst 3013 1 5 3170 1238
mp 2998 1238 3171
intro 3172
gen 3173
mp 2969 2986 3174
intro 3175
dne 3176
intro 3177
intro 3178
intro 3179
gen 3180
gen 3181
gen 3182
gen 3183
gen 3184
gen 3185
gen 3186
mp 1001 2952 3187
intro 3188
imp 718 677
imp 638 3190
all 3191
+ 230 17
+ 3193 1
= 3194 5
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
imp 638 3202
imp 3203 89
imp 3204 89
all 3205
+ 475 117
+ 3207 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 680 3213
imp 3214 89
imp 3215 89
imp 638 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
spec 690 118 1238
spec 3221 5 3222
imp 976 297
imp 529 3224
all 3225
all 3226
imp 3227 89
imp 612 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 944 897
imp 929 3237
all 3238
all 3239
imp 3240 89
all 3241
= 8 230
imp 3243 89
all 3244
imp 3245 89
imp 3246 677
imp 638 3247
all 3248
+ 475 1
= 3250 5
imp 3251 89
all 3252
imp 3253 89
imp 976 897
imp 529 3255
all 3256
all 3257
imp 3258 89
all 3259
imp 3260 89
imp 3254 3261
imp 3249 3262
imp 638 3263
+ 366 1
= 3265 5
imp 3266 89
all 3267
imp 3268 89
imp 2394 897
imp 834 3270
all 3271
all 3272
imp 3273 89
all 3274
imp 3275 89
imp 3269 3276
imp 680 3277
imp 638 3278
all 3279
+ 481 1
= 3281 5
imp 3282 89
all 3283
imp 3284 89
= 1953 842
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 840 3290
imp 3291 89
imp 3292 897
imp 834 3293
all 3294
all 3295
imp 3296 89
all 3297
imp 3298 89
imp 3285 3299
imp 680 3300
imp 638 3301
all 3302
all 3303
spec 910 132 1238
spec 3304 117 3305
spec 3280 17 3306
spec 3264 1 3307
mp 638 3308 1238
mp 3192 3309 1238
= 1482 3193
imp 3311 89
all 3312
imp 3313 89
= 3250 3207
imp 3315 89
all 3316
imp 3317 89
imp 3212 3254
imp 3318 3319
= 3265 17
imp 3321 89
all 3322
imp 3323 89
imp 113 3269
imp 3324 3325
all 3326
+ 132 5
spec 130 132 1238
spec 3327 3328 3329
spec 3320 1 3330
= 3328 3328
spec 3312 5 1238
refl 3328
law 3334
mp 3332 3333 3335
intro 3336
mp 3314 3331 3337
mp 3198 3338 1238
mp 1490 3310 3339
* 476 5
s 3341
= 2051 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 230
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 2394 297
imp 2189 3356
all 3357
all 3358
imp 3359 89
imp 3355 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
* 231 117
s 3369
= 229 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 132
= 5 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
= 132 1873
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 1871 3388
imp 3389 89
= 117 1873
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 1871 3395
imp 3396 89
imp 3390 3397
imp 529 3398
all 3399
all 3400
imp 3401 89
imp 3383 3402
imp 3403 89
imp 3404 89
all 3405
imp 3246 374
imp 638 3407
all 3408
= 8 475
imp 3410 89
all 3411
imp 3412 89
imp 3413 581
imp 638 3414
all 3415
* 476 132
s 3417
= 174 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 17
= 5 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
= 230 842
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 840 3436
imp 3437 89
imp 3438 856
imp 2189 3439
all 3440
all 3441
imp 3442 89
imp 3431 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 673 3448
imp 3416 3449
imp 820 3450
imp 673 577
imp 638 3452
all 3453
= 5 3019
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3017 3459
imp 3460 89
= 475 937
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 935 3466
imp 3467 89
= 117 937
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 935 3473
imp 3474 89
imp 3468 3475
imp 834 3476
all 3477
all 3478
imp 3479 89
imp 3461 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 718 3485
imp 3454 3486
imp 714 3487
all 3488
spec 872 1 1238
spec 871 5 3490
spec 3489 117 3491
spec 3451 17 3492
mp 634 3493 1238
mp 3409 3494 1238
= 3208 17
imp 3496 89
all 3497
imp 3498 89
= 118 3207
imp 3500 89
all 3501
imp 3502 89
+ 366 132
= 133 3504
imp 3505 89
all 3506
imp 3507 89
+ 3504 1
= 3509 5
imp 3510 89
all 3511
imp 3512 89
imp 3513 882
imp 3508 3514
spec 1493 3193 1494
spec 3515 5 3516
+ 17 230
= 3518 3193
spec 3501 230 1238
+ 1 117
= 118 3521
spec 15 17 1238
spec 3522 230 3523
mp 3519 3520 3524
intro 3525
mp 3503 3517 3526
mp 3499 3527 1238
mp 122 3495 3528
+ 476 1
* 1780 5
s 3531
= 3530 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 475
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
= 174 530
imp 3546 89
all 3547
imp 3548 89
imp 2417 297
imp 3549 3550
all 3551
all 3552
imp 3553 89
imp 3545 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
spec 3560 1 1238
imp 976 3397
imp 529 3564
all 3565
all 3566
imp 3567 89
imp 3383 3568
imp 3569 89
spec 3363 17 1238
mp 3383 1238 1238
= 419 481
imp 3573 89
all 3574
imp 3575 89
= 230 2287
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 2285 3581
imp 3582 89
= 132 2287
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 2285 3588
imp 3589 89
imp 3583 3590
imp 3576 3591
= 230 937
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 935 3597
imp 3598 89
imp 3468 3599
imp 3549 3600
all 3601
spec 3602 5 1238
spec 3592 1 3603
mp 529 3604 1238
* 251 530
s 3606
= 7 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 5
= 1822 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 3583
imp 3576 3621
imp 2417 3468
imp 3549 3623
all 3624
spec 3625 5 1238
spec 3622 1 3626
mp 529 3627 1238
mp 976 3628 1238
mp 3390 3605 3629
intro 3630
intro 3631
gen 3632
gen 3633
mp 3567 3572 3634
intro 3635
mp 3570 3571 3636
intro 3637
mp 3365 3563 3638
intro 3639
intro 3640
mp 3401 1238 1238
intro 3642
intro 3643
mp 3403 1238 3644
intro 3645
dne 3646
mp 3401 3641 3647
intro 3648
intro 3572
intro 3650
mp 3403 1238 3651
intro 3652
dne 3653
mp 3383 3649 3654
intro 3655
mp 3404 3656 1238
mp 3562 1238 3657
intro 3658
gen 3659
mp 3406 3529 3660
intro 3661
dne 3662
mp 3368 1238 3663
intro 3664
gen 3665
mp 3242 3340 3666
intro 3667
dne 3668
intro 3669
mp 3198 1238 1238
intro 3671
intro 3672
mp 3200 1238 3673
intro 3674
dne 3675
mp 3198 3670 3676
intro 3677
mp 3192 1238 1238
intro 3679
intro 3680
mp 3200 1238 3681
intro 3682
dne 3683
mp 3192 3678 3684
intro 3685
mp 3201 1238 1238
intro 3687
intro 3688
mp 3203 1238 3689
intro 3690
dne 3691
mp 3201 3686 3692
intro 3693
mp 638 1238 1238
intro 3695
intro 3696
mp 3203 1238 3697
intro 3698
dne 3699
mp 638 3694 3700
intro 3701
mp 3204 3702 1238
mp 3236 1238 3703
intro 3704
gen 3705
mp 3206 3223 3706
intro 3707
dne 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 961 3189 3713
intro 3714
= 174 132
imp 3716 89
all 3717
imp 3718 89
imp 944 3397
imp 3719 3720
all 3721
all 3722
imp 3723 89
all 3724
imp 3725 89
imp 673 3726
all 3727
= 25 17
imp 3729 89
all 3730
imp 3731 89
spec 3727 5 1238
spec 97 5 1238
mp 3732 3733 3734
intro 3735
= 174 228
imp 3737 89
all 3738
imp 3739 89
imp 3740 3720
all 3741
all 3742
imp 3743 89
all 3744
imp 3745 89
imp 765 3746
imp 3727 3747
all 3748
imp 365 898
all 3750
all 3751
imp 3752 89
all 3753
imp 3754 89
imp 1733 3755
ind 3727
imp 1880 1567
imp 365 3758
all 3759
all 3760
spec 3753 0 1238
mp 3761 3762 1767
intro 3763
intro 3764
mp 3756 3757 3765
mp 673 1238 1238
= 174 231
imp 3768 89
all 3769
imp 3770 89
imp 976 856
imp 3771 3772
all 3773
all 3774
imp 3775 89
all 3776
imp 3777 89
imp 2294 89
all 3779
imp 944 89
all 3781
imp 3782 89
= 530 290
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 288 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
all 3793
spec 473 230 1238
spec 3794 132 3795
spec 3783 5 3796
imp 2394 3475
imp 480 3798
all 3799
all 3800
imp 3801 89
all 3802
imp 3803 89
* 228 230
s 3805
= 174 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 17
= 5 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3599 3475
imp 929 3820
all 3821
all 3822
imp 3823 89
imp 3819 3824
imp 3825 89
imp 3826 89
all 3827
= 346 230
imp 3829 89
all 3830
imp 3831 89
imp 3246 1053
imp 638 3833
all 3834
* 231 475
s 3836
= 174 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 17
= 5 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
= 475 969
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 967 3855
imp 3856 89
= 117 969
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 967 3862
imp 3863 89
imp 3857 3864
imp 529 3865
all 3866
all 3867
imp 3868 89
imp 3850 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3246 3874
imp 3835 3875
imp 3832 3876
= 346 475
imp 3878 89
all 3879
imp 3880 89
imp 673 370
imp 638 3882
all 3883
= 5 2991
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 2990 3889
imp 3890 89
= 366 2387
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 2385 3896
imp 3897 89
= 117 2387
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 2385 3903
imp 3904 89
imp 3898 3905
imp 834 3906
all 3907
all 3908
imp 3909 89
imp 3891 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3413 3915
imp 3884 3916
imp 3881 3917
all 3918
= 481 842
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 840 3924
imp 3925 89
imp 3926 856
imp 834 3927
all 3928
all 3929
imp 3930 89
imp 830 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 673 3936
imp 823 3937
imp 820 3938
all 3939
all 3940
spec 872 5 1238
spec 3941 117 3942
spec 3919 17 3943
spec 3877 1 3944
mp 714 3945 1238
= 8 366
imp 3947 89
all 3948
imp 3949 89
imp 3950 1053
imp 638 3951
spec 3952 1 1238
mp 638 3953 1238
= 133 475
imp 3955 89
all 3956
imp 3957 89
= 25 230
imp 3959 89
all 3960
imp 3961 89
imp 1490 113
imp 3962 3963
spec 130 1 1238
spec 129 117 3965
spec 3964 230 3966
mp 718 3967 1238
mp 3958 3968 1238
mp 3413 3954 3969
intro 3970
intro 3971
gen 3972
mp 721 3946 3973
= 3265 132
imp 3975 89
all 3976
imp 3977 89
imp 3285 113
imp 2558 3979
spec 129 475 3965
spec 3980 117 3981
* 228 366
s 3983
= 7 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 5
= 481 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
= 8 481
imp 3998 89
all 3999
imp 4000 89
imp 3997 4001
= 8 530
imp 4003 89
all 4004
imp 4005 89
imp 976 4006
all 4007
= 8 1822
imp 4009 89
all 4010
imp 4011 89
imp 2979 4012
all 4013
all 4014
spec 877 475 1238
spec 4015 230 4016
spec 4008 17 4017
spec 4002 1 4018
mp 2294 4019 1238
mp 3950 3982 4020
mp 3978 4021 1238
mp 718 3974 4022
imp 2417 3864
imp 1784 4024
all 4025
all 4026
imp 4027 89
all 4028
imp 4029 89
spec 4028 1 1238
= 5 230
imp 4032 89
= 419 366
imp 4034 89
all 4035
imp 4036 89
= 475 3117
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 3116 4042
imp 4043 89
= 132 3117
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 3116 4049
imp 4050 89
imp 4044 4051
imp 4037 4052
= 230 2387
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 2385 4058
imp 4059 89
imp 3898 4060
imp 2189 4061
all 4062
spec 4063 5 1238
spec 4053 1 4064
mp 929 4065 1238
* 251 1822
s 4067
= 7 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 5
= 1953 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 4081 4044
imp 4037 4082
imp 2441 3898
imp 2189 4084
all 4085
spec 4086 5 1238
spec 4083 1 4087
mp 929 4088 1238
mp 2394 4089 1238
mp 3599 4066 4090
intro 4091
= 25 475
imp 4093 89
all 4094
imp 4095 89
spec 2561 230 2562
spec 2568 230 2569
mp 480 4098 1238
mp 4096 4097 4099
mp 4033 4100 1238
mp 929 4092 4101
mp 3475 1238 4102
intro 4103
* 6 481
s 4105
= 174 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 17
= 132 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
subst 1404 5 230 1238 1406
* 476 530
s 4121
= 7 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 5
= 1822 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
* 1780 481
s 4136
= 7 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 5
= 132 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
= 229 4122
imp 4151 89
all 4152
imp 4153 89
+ 4127 132
= 1822 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
* 1780 1822
s 4163
= 2051 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 230
= 1953 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
= 7 4164
imp 4178 89
all 4179
imp 4180 89
+ 4169 5
= 1953 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
= 132 1
imp 4189 4190
imp 4177 4191
* 1817 1953
s 4193
= 174 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 17
= 2000 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
= 7 4194
imp 4208 89
all 4209
imp 4210 89
+ 4199 5
= 2000 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 109
imp 4207 4220
all 4221
* 251 2000
s 4223
= 174 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 17
= 2472 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
= 7 4224
imp 4238 89
all 4239
imp 4240 89
+ 4229 5
= 2472 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4241 4247
imp 4248 89
imp 4249 109
imp 4237 4250
all 4251
all 4252
= 2493 319
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 317 4258
imp 4259 89
= 2493 331
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 330 4265
imp 4266 89
imp 4267 109
imp 4260 4268
all 4269
all 4270
all 4271
spec 344 530 1238
spec 4272 481 4273
spec 4253 230 4274
spec 4222 117 4275
spec 4192 1 4276
mp 4162 4277 1238
mp 4135 4278 1238
subst 4150 117 1 4279 1238
intro 4280
* 6 1822
s 4282
= 174 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 17
= 1953 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
= 1 475
refl 230
law 4298
subst 4297 230 5 4120 4299
subst 4296 5 230 4300 1238
mp 4135 4281 4301
subst 4119 230 5 4120 4302
mp 3475 1238 4303
intro 4304
mp 4033 4104 4305
intro 4306
dne 4307
intro 4308
intro 4309
gen 4310
gen 4311
mp 3801 4031 4312
intro 4313
intro 4314
mp 3823 1238 1238
intro 4316
intro 4317
mp 3825 1238 4318
intro 4319
dne 4320
mp 3823 4315 4321
intro 4322
mp 3819 1238 1238
intro 4324
intro 4325
mp 3825 1238 4326
intro 4327
dne 4328
mp 3819 4323 4329
intro 4330
mp 3826 4331 1238
mp 4030 1238 4332
intro 4333
gen 4334
mp 3828 4023 4335
intro 4336
dne 4337
mp 3804 1238 4338
intro 4339
gen 4340
mp 3780 3797 4341
intro 4342
dne 4343
mp 3778 1238 4344
intro 4345
gen 4346
mp 3725 3767 4347
intro 4348
dne 4349
intro 4350
= 25 173
imp 4352 89
all 4353
imp 4354 89
imp 191 113
imp 4355 4356
spec 129 198 3965
spec 4357 17 4358
spec 107 1 1238
mp 107 4359 4360
mp 765 4361 1238
mp 673 4351 4362
intro 4363
intro 4364
gen 4365
mp 3749 3766 4366
mp 3728 3736 4367
intro 4368
intro 4369
intro 4370
gen 4371
gen 4372
gen 4373
gen 4374
mp 911 3715 4375
intro 4376
mp 294 1238 1238
intro 4378
intro 4379
mp 296 1238 4380
intro 4381
dne 4382
+ 5 289
= 4384 132
spec 3960 289 1238
* 5 313
+ 17 4387
= 4388 1
= 1 230
refl 132
law 4391
subst 4390 132 290 1238 4392
= 25 42
spec 15 5 1238
spec 4394 289 4395
subst 4389 290 132 4393 4396
mp 4385 4386 4397
intro 4398
mp 3962 1238 4399
intro 4400
gen 4401
mp 293 4383 4402
intro 4403
dne 4404
intro 4405
gen 4406
gen 4407
gen 4408
gen 4409
mp 878 4377 4410
intro 4411
= 7 132
imp 4413 89
all 4414
imp 4415 89
* 6 230
s 4417
* 4418 1
* 3806 17
s 4420
= 4419 4421
imp 4422 89
all 4423
imp 4424 89
imp 4416 4425
all 4426
imp 4427 89
all 4428
imp 209 577
imp 638 4430
all 4431
* 6 475
s 4433
* 4434 1
* 2281 17
s 4436
= 4435 4437
imp 4438 89
all 4439
imp 4440 89
imp 765 4441
all 4442
imp 4443 89
all 4444
imp 4445 89
imp 4432 4446
imp 714 4447
spec 782 17 1238
spec 4448 5 4449
mp 820 4450 1238
mp 823 4451 1238
= 419 3806
imp 4453 89
all 4454
imp 4455 89
+ 3811 117
= 5 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 944 3475
imp 929 4465
all 4466
all 4467
imp 4468 89
imp 4464 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
* 313 5
s 4475
* 312 230
+ 4477 17
* 4476 4478
+ 230 4479
= 4480 319
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 317 4485
imp 4486 89
* 3837 117
s 4488
* 3836 366
+ 4490 132
* 4489 4491
+ 366 4492
= 4493 842
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 840 4498
imp 4499 89
imp 849 4500
imp 834 4501
all 4502
all 4503
imp 4504 89
imp 4487 4505
imp 4506 89
s 298
* 283 132
+ 4509 5
* 4508 4510
+ 132 4511
spec 4472 4512 1238
= 25 312
imp 4514 89
all 4515
imp 4516 89
imp 126 2567
spec 180 5 1238
spec 4518 283 4519
= 133 312
imp 4521 89
all 4522
imp 4523 89
= 25 132
imp 4525 89
all 4526
imp 4527 89
= 118 230
imp 4529 89
all 4530
imp 4531 89
imp 1490 126
imp 4532 4533
= 133 17
imp 4535 89
all 4536
imp 4537 89
imp 113 882
imp 4538 4539
all 4540
spec 130 5 1238
spec 4541 117 4542
spec 4534 283 4543
mp 4528 4544 1238
+ 2146 1
= 4546 312
imp 4547 89
all 4548
imp 4549 89
= 133 2146
imp 4551 89
all 4552
imp 4553 89
* 51 230
= 1482 4555
imp 4556 89
all 4557
imp 4558 89
+ 4555 1
= 4560 5
imp 4561 89
all 4562
imp 4563 89
imp 4564 1490
imp 4559 4565
= 3250 17
imp 4567 89
all 4568
imp 4569 89
imp 113 3254
imp 4570 4571
all 4572
spec 130 117 1238
spec 4573 2123 4574
spec 4566 283 4575
= 117 2123
imp 4190 1490
spec 115 117 1238
spec 4578 2123 4579
= 1 2146
spec 56 117 1238
refl 2123
law 4583
subst 4581 2123 117 4582 4584
mp 4577 4580 4585
mp 4554 4576 4586
= 133 132
imp 4588 89
all 4589
imp 4590 89
= 346 251
imp 4592 89
all 4593
imp 4594 89
= 346 228
imp 4596 89
all 4597
imp 4598 89
= 4560 236
imp 4600 89
all 4601
imp 4602 89
imp 1490 4603
imp 4599 4604
= 346 231
imp 4606 89
all 4607
imp 4608 89
+ 2161 1
= 4610 547
imp 4611 89
all 4612
imp 4613 89
imp 113 4614
imp 4609 4615
all 4616
= 4610 153
imp 4618 89
all 4619
imp 4620 89
imp 113 4621
imp 820 4622
all 4623
all 4624
spec 162 51 1238
spec 4625 173 4626
spec 4617 117 4627
spec 4605 117 4628
spec 450 17 1238
mp 4595 4629 4630
spec 97 117 1238
mp 4591 4631 4632
mp 4550 4587 4633
mp 4524 4545 4634
mp 4517 4520 4635
mp 317 1238 4636
* 1 4510
+ 4638 132
* 4639 284
+ 4640 5
= 4512 4641
spec 4482 4639 1238
s 797
* 4644 4478
+ 230 4645
* 1 4478
+ 4647 230
* 4648 313
+ 4649 17
= 4646 4650
* 3806 1
s 4652
* 3805 475
+ 4654 5
* 4653 4655
+ 475 4656
* 1 4655
+ 4658 475
* 4659 3806
+ 4660 5
= 4657 4661
all 4662
* 3837 1
s 4664
* 3836 17
+ 4666 5
* 4665 4667
+ 17 4668
* 1 4667
+ 4670 17
* 4671 3837
+ 4672 5
= 4669 4673
all 4674
all 4675
spec 795 283 1238
spec 4676 132 4677
spec 4663 5 4678
spec 4651 1 4679
mp 4642 4643 4680
intro 4681
mp 4484 4637 4682
intro 4683
mp 4487 1238 4684
* 836 1
= 4686 4492
imp 4687 89
all 4688
imp 4689 89
* 2954 1
= 4691 5
imp 4692 89
all 4693
imp 4694 89
+ 481 5
= 4696 2991
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 2990 4701
imp 4702 89
imp 4695 4703
imp 2998 4704
+ 4654 117
* 4421 4706
= 174 3000
imp 4708 89
all 4709
imp 4710 89
+ 3005 17
= 530 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
* 3000 1
= 4720 5
imp 4721 89
all 4722
imp 4723 89
+ 530 5
= 4725 4712
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4711 4730
imp 4731 89
imp 4724 4732
imp 4719 4733
all 4734
= 174 3607
imp 4736 89
all 4737
imp 4738 89
+ 3612 17
= 1822 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
* 3607 1
= 4748 5
imp 4749 89
all 4750
imp 4751 89
+ 1822 5
= 4753 4740
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4739 4758
imp 4759 89
imp 4752 4760
imp 4747 4761
all 4762
all 4763
= 1953 319
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 317 4769
imp 4770 89
+ 1953 5
= 4772 319
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 317 4777
imp 4778 89
imp 801 4779
imp 4771 4780
all 4781
all 4782
all 4783
spec 815 475 1238
spec 4784 230 4785
spec 4764 5 4786
spec 4735 1 4787
spec 4705 4707 4788
mp 849 4789 1238
= 4686 4489
imp 4791 89
all 4792
imp 4793 89
* 476 366
s 4795
* 4796 132
s 4797
= 4691 4798
imp 4799 89
all 4800
imp 4801 89
* 4798 5
= 4691 4803
imp 4804 89
all 4805
imp 4806 89
imp 4802 4807
= 4720 17
imp 4809 89
all 4810
imp 4811 89
= 4720 69
imp 4813 89
all 4814
imp 4815 89
imp 4812 4816
all 4817
spec 658 4418 1238
spec 4818 4421 4819
spec 4808 4706 4820
= 7 475
imp 4822 89
all 4823
imp 4824 89
* 6 366
s 4826
* 4827 1
= 4828 4798
imp 4829 89
all 4830
imp 4831 89
imp 4825 4832
spec 4833 5 1238
mp 834 4834 1238
mp 4794 4821 4835
mp 4690 4790 4836
intro 4837
intro 4838
gen 4839
gen 4840
mp 4504 4685 4841
intro 4842
mp 4507 4513 4843
intro 4844
mp 4474 1238 4845
intro 4846
gen 4847
mp 4429 4452 4848
intro 4849
dne 4850
intro 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 873 4412 4858
intro 4859
mp 317 1238 1238
intro 4861
intro 4862
mp 325 1238 4863
intro 4864
dne 4865
mp 317 1238 4866
mp 323 1238 1238
intro 4868
intro 4869
mp 325 1238 4870
intro 4871
dne 4872
+ 475 17
= 4874 4457
imp 4875 89
all 4876
imp 4877 89
= 4652 17
imp 4879 89
all 4880
+ 366 117
+ 3842 132
= 4882 4883
imp 4884 89
all 4885
imp 4886 89
* 8 3806
+ 4888 117
= 4874 4889
spec 4885 8 1238
* 18 3837
+ 4892 132
= 3521 4893
* 5 3806
+ 4895 117
= 1 366
refl 475
law 4898
subst 4897 475 4896 1238 4899
* 17 3837
+ 4901 132
+ 4902 1
= 4903 4893
= 1 117
* 3837 5
= 1 4906
refl 4652
law 4908
subst 4907 4652 17 1238 4909
refl 17
law 4911
subst 4905 17 4652 4910 4912
+ 4902 4906
= 4914 1
* 132 230
* 1 4916
* 1 230
* 5 4916
* 5 230
+ 4920 117
+ 4919 4921
+ 5 4922
+ 4918 4923
+ 4917 4924
+ 1 4925
= 1 4893
= 4893 1
+ 4919 4920
+ 5 4929
+ 4918 4930
+ 4917 4931
+ 1 4932
+ 4933 117
* 230 475
* 5 4935
* 5 475
* 17 4935
* 17 475
+ 4938 4939
+ 17 4940
+ 4937 4941
+ 4936 4942
+ 5 4943
+ 4944 132
= 4945 1
+ 4932 117
+ 1 4947
+ 4943 132
+ 5 4949
= 4950 8
= 4949 1
+ 4931 117
+ 4917 4953
+ 4942 132
+ 4936 4955
+ 4936 1
= 4956 4957
= 4955 1
+ 4930 117
+ 4918 4960
+ 4941 132
+ 4937 4962
+ 4937 1
= 4963 4964
= 4962 1
+ 4929 117
+ 5 4967
+ 4940 132
+ 17 4969
= 4970 25
+ 4940 1
+ 4939 1
+ 4938 4973
= 4972 4974
* 475 366
* 117 4976
+ 4977 5
+ 4978 1
+ 4977 8
= 4979 4980
all 4981
spec 23 4919 1238
spec 4982 4920 4983
spec 4975 117 4984
refl 4968
law 4986
subst 4971 4967 4922 4985 4987
+ 4941 1
+ 17 4972
= 4989 4990
+ 117 8
= 164 4992
all 4993
spec 23 5 1238
spec 4994 4929 4995
spec 4991 117 4996
subst 4966 4968 4923 4988 4997
refl 4961
law 4999
subst 4965 4960 4923 4998 5000
+ 4942 1
+ 4937 4989
= 5002 5003
* 17 366
+ 5005 5
+ 5006 1
+ 5005 8
= 5007 5008
all 5009
spec 23 4918 1238
spec 5010 4930 5011
spec 5004 117 5012
subst 4959 4961 4924 5001 5013
refl 4954
law 5015
subst 4958 4953 4924 5014 5016
+ 4943 1
+ 4936 5002
= 5018 5019
* 17 4976
+ 5021 5
+ 5022 1
+ 5021 8
= 5023 5024
all 5025
spec 23 4917 1238
spec 5026 4931 5027
spec 5020 117 5028
subst 4952 4954 4925 5017 5029
refl 4948
law 5031
subst 4951 4947 4925 5030 5032
+ 4944 1
+ 5 5018
= 5034 5035
spec 23 1 1238
spec 22 4932 5037
spec 5036 117 5038
subst 4946 4948 4926 5033 5039
+ 1 132
= 4893 5041
= 4892 1
+ 4916 230
+ 51 5044
* 13 5045
+ 5 17
+ 4935 475
+ 51 5048
* 5047 5049
= 5050 1
+ 4917 4918
+ 1 5052
+ 5053 4930
+ 4936 4937
+ 5 5055
+ 5056 4941
= 5057 1
+ 5052 4930
+ 1 5059
+ 5055 4941
+ 5 5061
= 5062 8
+ 5055 1
+ 4936 4964
= 5064 5065
spec 5026 4918 5027
spec 5066 4930 5067
refl 5060
law 5069
subst 5063 5059 4932 5068 5070
+ 5056 1
+ 5 5064
= 5072 5073
spec 22 5052 5037
spec 5074 4930 5075
subst 5058 5060 4933 5071 5076
* 1 5045
* 5 5045
+ 5078 5079
* 5 5049
* 17 5049
+ 5081 5082
= 5083 1
+ 5053 5079
+ 5056 5082
= 5086 5072
= 5082 1
* 5 51
* 5 5044
+ 5089 5090
* 17 51
* 17 5048
+ 5092 5093
= 5094 1
+ 5 5090
+ 17 5093
= 5097 25
+ 4935 1
* 17 5099
+ 4938 70
= 5100 5101
* 117 8
+ 153 647
= 5103 5104
all 5105
spec 74 5 1238
spec 5106 4916 5107
spec 5102 230 5108
refl 5096
law 5110
subst 5098 5090 4929 5109 5111
+ 1 5093
= 5094 5113
spec 53 5 1238
refl 5091
law 5116
subst 5114 5089 5 5115 5117
subst 5095 5096 4930 5112 5118
* 17 346
+ 5092 70
= 5120 5121
spec 5106 51 5107
spec 5122 5044 5123
subst 5088 5091 4930 5119 5124
refl 5085
law 5126
subst 5087 5079 4930 5125 5127
+ 1 5082
= 5083 5129
= 5081 1
* 1 5044
+ 52 5132
* 5 5048
+ 5089 5134
= 5135 1
+ 1 5132
+ 5 5134
= 5138 8
* 5 5099
+ 4936 59
= 5140 5141
spec 74 1 1238
spec 73 4916 5143
spec 5142 230 5144
refl 5137
law 5146
subst 5139 5132 5052 5145 5147
+ 1 5134
= 5135 5149
spec 53 1 1238
refl 5133
law 5152
subst 5150 52 1 5151 5153
subst 5136 5137 5053 5148 5154
* 5 346
+ 5089 59
= 5156 5157
spec 73 51 5143
spec 5158 5044 5159
subst 5131 5133 5053 5155 5160
refl 5080
law 5162
subst 5130 5078 5053 5161 5163
subst 5084 5085 5054 5128 5164
* 5047 1
+ 59 70
= 5166 5167
spec 80 1 1238
spec 79 5 5169
spec 5168 5045 5170
subst 5051 5080 5054 5165 5171
subst 5051 5054 4933 5077 5172
* 13 3806
* 5047 3837
= 5175 5166
= 3837 1
+ 5044 51
+ 5048 51
= 5179 1
+ 51 230
+ 4916 5181
+ 4935 346
+ 51 5099
= 5183 5184
+ 4976 8
+ 4976 1
+ 5 5187
= 5186 5188
all 5189
spec 34 4916 1238
spec 5190 51 5191
spec 5185 230 5192
+ 230 51
+ 4916 5194
+ 475 51
+ 4935 5196
= 5197 5099
+ 1 475
= 3250 5199
spec 15 230 1238
spec 5200 51 5201
refl 5195
law 5203
subst 5198 5194 5181 5202 5204
+ 5048 1
+ 4935 3250
= 5206 5207
+ 4976 5
+ 5209 1
= 5210 5186
all 5211
spec 23 4916 1238
spec 5212 230 5213
spec 5208 51 5214
subst 5180 5195 5182 5205 5215
subst 5180 5182 5045 5193 5216
s 5044
= 1 5179
+ 5044 0
s 5220
+ 5048 0
s 5222
= 5223 198
add0 5044
law 5225
refl 5221
law 5227
subst 5224 5220 5044 5226 5228
addS 5044 0
law 5230
subst 5180 5221 5218 5229 5231
refl 5178
law 5233
subst 5219 5178 5218 5232 5234
= 3837 198
= 3836 1
+ 51 132
* 5238 230
* 5181 475
= 5240 1
+ 230 4916
spec 5200 4916 5201
+ 4555 4916
* 51 475
+ 5245 4935
+ 1 4935
= 5246 5247
spec 56 230 1238
refl 5244
law 5250
subst 5248 4555 230 5249 5251
* 5181 1
* 230 1
+ 55 5254
= 5253 5255
+ 51 5
* 5257 1
+ 55 59
= 5258 5259
all 5260
spec 80 51 1238
spec 5261 132 5262
spec 5256 230 5263
subst 5241 5244 5242 5252 5264
subst 5241 5242 5044 5243 5265
* 1 475
= 3836 5267
= 231 1
+ 132 51
+ 1 230
= 1482 5271
spec 15 132 1238
spec 5272 51 5273
= 1 5194
= 5194 1
+ 132 0
s 5277
+ 230 0
s 5279
= 5280 198
add0 132
law 5282
refl 5278
law 5284
subst 5281 5277 132 5283 5285
addS 132 0
law 5287
subst 5276 5278 228 5286 5288
refl 5270
law 5290
subst 5275 5270 228 5289 5291
subst 5269 5270 5238 5274 5292
refl 3805
law 5294
subst 5268 228 5238 5293 5295
subst 5237 5239 5044 5266 5296
refl 3806
law 5298
subst 5236 3805 5044 5297 5299
subst 5177 5218 5178 5235 5300
subst 5177 5178 5045 5217 5301
refl 5174
law 5303
subst 5176 3806 5045 5302 5304
= 4892 3842
spec 4394 1 4395
refl 4888
law 5308
subst 5306 8 13 5307 5309
subst 5043 5174 5046 5305 5310
subst 5043 5046 4933 5173 5311
refl 4889
law 5313
subst 5042 4888 4933 5312 5314
subst 4928 4934 4926 5040 5315
subst 4927 4889 4926 5316 5314
+ 4923 5053
+ 4939 132
+ 4938 5319
+ 17 5320
+ 5321 5056
= 5322 1
+ 4918 4922
+ 4917 5324
+ 1 5325
+ 5 5326
+ 4937 5320
+ 4936 5328
+ 5 5329
+ 17 5330
= 5331 1
+ 5 5325
+ 1 5333
+ 17 5329
+ 5 5335
= 5336 8
= 5335 1
+ 5 5324
+ 4917 5339
+ 17 5328
+ 4936 5341
= 5342 4957
+ 17 4964
+ 4937 25
= 5344 5345
+ 5 118
= 4992 5347
all 5348
spec 34 5 1238
spec 5349 4918 5350
spec 5346 4922 5351
refl 5340
law 5353
subst 5343 5339 4924 5352 5354
+ 17 4957
+ 4936 25
= 5356 5357
spec 5349 4917 5350
spec 5358 5324 5359
subst 5338 5340 4925 5355 5360
refl 5334
law 5362
subst 5337 5333 4925 5361 5363
spec 5349 1 5350
spec 32 5325 5365
subst 5332 5334 4926 5364 5366
+ 4922 5053
+ 5 5368
+ 5320 5056
+ 17 5370
= 5371 25
= 5370 1
+ 4918 4921
+ 4917 5374
+ 1 5375
+ 4919 5376
+ 4937 5319
+ 4936 5378
+ 5 5379
+ 4938 5380
= 5381 1
+ 4919 5375
+ 1 5383
+ 4938 5379
+ 5 5385
= 5386 8
= 5385 1
+ 4919 5374
+ 4917 5389
+ 4938 5378
+ 4936 5391
= 5392 4957
+ 4938 4964
+ 4938 1
+ 4937 5395
= 5394 5396
+ 4977 1
+ 5 5398
= 4980 5399
all 5400
spec 34 4919 1238
spec 5401 4918 5402
spec 5397 4921 5403
refl 5390
law 5405
subst 5393 5389 5324 5404 5406
+ 4938 4957
+ 4936 5395
= 5408 5409
spec 5401 4917 5402
spec 5410 5374 5411
subst 5388 5390 5325 5407 5412
refl 5384
law 5414
subst 5387 5383 5325 5413 5415
+ 4938 8
+ 5 5395
= 5417 5418
spec 5401 1 5402
spec 5419 5375 5420
subst 5382 5384 5326 5416 5421
+ 4921 5053
+ 4919 5423
+ 5319 5056
+ 4938 5425
= 5426 5395
= 5425 1
+ 4918 117
+ 4917 5429
+ 1 5430
+ 4920 5431
+ 4937 132
+ 4936 5433
+ 5 5434
+ 4939 5435
= 5436 1
+ 4920 5430
+ 1 5438
+ 4939 5434
+ 5 5440
= 5441 8
= 5440 1
+ 4920 5429
+ 4917 5444
+ 4939 5433
+ 4936 5446
= 5447 4957
+ 4939 4964
+ 4937 4973
= 5449 5450
* 117 366
+ 5452 8
+ 5452 1
+ 5 5454
= 5453 5455
all 5456
spec 34 4920 1238
spec 5457 4918 5458
spec 5451 117 5459
refl 5445
law 5461
subst 5448 5444 5374 5460 5462
+ 4939 4957
+ 4936 4973
= 5464 5465
spec 5457 4917 5458
spec 5466 5429 5467
subst 5443 5445 5375 5463 5468
refl 5439
law 5470
subst 5442 5438 5375 5469 5471
+ 4939 8
+ 5 4973
= 5473 5474
spec 5457 1 5458
spec 5475 5430 5476
subst 5437 5439 5376 5472 5477
+ 117 5053
+ 4920 5479
+ 132 5056
+ 4939 5481
= 5482 4973
= 5481 1
+ 117 5052
+ 1 5485
+ 132 5055
+ 5 5487
= 5488 8
= 5487 1
+ 117 4918
+ 4917 5491
+ 132 4937
+ 4936 5493
= 5494 4957
= 133 5041
spec 15 117 1238
spec 5496 4918 5497
refl 5492
law 5499
subst 5495 5491 5429 5498 5500
+ 132 4957
+ 4936 133
= 5502 5503
+ 230 8
+ 5 1482
= 5505 5506
all 5507
spec 34 117 1238
spec 5508 4917 5509
spec 5504 4918 5510
subst 5490 5492 5430 5501 5511
refl 5486
law 5513
subst 5489 5485 5430 5512 5514
+ 132 8
+ 5 133
= 5516 5517
spec 5508 1 5509
spec 5518 5052 5519
subst 5484 5486 5431 5515 5520
refl 5480
law 5522
subst 5483 5479 5431 5521 5523
+ 5319 1
+ 4939 133
= 5525 5526
+ 5452 5
+ 5528 1
= 5529 5453
all 5530
spec 23 4920 1238
spec 5531 117 5532
spec 5527 5053 5533
subst 5428 5480 5432 5524 5534
subst 5428 5432 5376 5478 5535
refl 5424
law 5537
subst 5427 5423 5376 5536 5538
+ 5320 1
+ 4938 5525
= 5540 5541
spec 4982 4921 4983
spec 5542 5053 5543
subst 5373 5424 5377 5539 5544
subst 5373 5377 5326 5422 5545
refl 5369
law 5547
subst 5372 5368 5326 5546 5548
+ 5321 1
+ 17 5540
= 5550 5551
spec 4994 4922 4995
spec 5552 5053 5553
subst 5323 5369 5327 5549 5554
subst 5323 5327 4926 5367 5555
+ 4923 4652
+ 5321 4906
= 5558 5550
= 4906 1
* 5045 1
* 5049 5
= 5562 1
* 5044 1
+ 55 5564
* 5048 5
+ 347 5566
= 5567 1
+ 1 5564
+ 5 5566
= 5570 8
= 5566 1
* 4916 1
+ 5573 5254
* 4935 5
* 475 5
+ 5575 5576
= 5577 1
+ 4917 5254
+ 4936 5576
= 5580 4957
* 475 1
= 5582 5267
spec 66 230 1238
spec 5583 1 5584
refl 5579
law 5586
subst 5581 5254 4918 5585 5587
+ 1 5576
= 5577 5589
= 5575 1
* 132 4918
* 230 4937
= 5593 1
* 1 132
* 5595 230
* 4920 1
* 5 5254
= 5597 5598
spec 86 1 1238
spec 85 132 5600
spec 5599 230 5601
* 132 1
* 5603 230
* 230 5
* 5605 475
= 5606 5267
= 5254 4918
spec 66 132 1238
spec 5608 1 5609
refl 5604
law 5611
subst 5607 5603 5595 5610 5612
= 1 5606
* 5605 1
* 230 59
= 5615 5616
* 5576 1
* 475 59
= 5618 5619
all 5620
spec 86 132 1238
spec 5621 1 5622
spec 5617 230 5623
subst 5614 5604 5592 5624 5612
subst 5594 5604 5596 5613 5625
subst 5594 5596 4917 5602 5626
* 132 5254
* 230 5576
= 5629 5254
refl 5628
law 5631
subst 5630 5254 4918 5585 5632
* 4935 1
* 230 5582
= 5634 5635
spec 5621 230 5622
spec 5636 1 5637
subst 5591 5628 5592 5633 5638
subst 5591 5592 4917 5627 5639
refl 5574
law 5641
subst 5590 5573 4917 5640 5642
subst 5578 5579 5052 5588 5643
* 5048 1
+ 5634 5582
= 5645 5646
* 5209 1
* 4976 1
+ 5649 59
= 5648 5650
all 5651
spec 80 4916 1238
spec 5652 230 5653
spec 5647 1 5654
subst 5572 5574 5052 5644 5655
refl 5569
law 5657
subst 5571 5564 5052 5656 5658
+ 1 5566
= 5567 5660
spec 56 1 1238
refl 5565
law 5663
subst 5661 55 1 5662 5664
subst 5568 5569 5053 5659 5665
* 5049 1
+ 55 5645
= 5667 5668
spec 5261 5044 5262
spec 5669 1 5670
subst 5563 5565 5053 5666 5671
= 4906 64
subst 5673 3806 5045 5302 4909
subst 5560 5561 5053 5672 5674
refl 5557
law 5676
subst 5559 4652 5053 5675 5677
+ 1 4906
= 4914 5679
= 4902 1
= 4902 5041
= 4901 1
= 4901 70
refl 4895
law 5685
subst 5684 3806 5045 5302 5686
subst 5683 5079 4930 5125 5687
refl 4896
law 5689
subst 5682 4895 4930 5688 5690
subst 5681 4960 4923 4998 5691
+ 4896 4652
refl 5693
law 5694
subst 5680 4896 4923 5692 5695
subst 4915 5557 5318 5678 5696
subst 4915 5318 4926 5556 5697
subst 4915 4926 4889 5317 5698
subst 4904 4652 17 4913 5699
subst 4894 4896 475 4900 5700
mp 4890 4891 5701
intro 5702
mp 4887 1238 5703
intro 5704
gen 5705
mp 4881 1238 5706
intro 5707
dne 5708
mp 4878 1238 5709
intro 5710
gen 5711
mp 322 4873 5712
intro 5713
dne 5714
mp 806 4867 5715
intro 5716
intro 5717
intro 5718
gen 5719
gen 5720
gen 5721
gen 5722
gen 5723
mp 816 4860 5724
intro 5725
* 132 117
+ 5727 17
* 912 5728
+ 117 5729
= 5730 1
* 5 117
* 1 5732
* 17 117
* 1 5734
* 117 117
* 17 5736
* 1 5737
+ 17 5734
+ 5 5739
+ 5738 5740
+ 5735 5741
+ 5733 5742
+ 64 5743
* 5 5728
+ 5745 117
* 5746 228
+ 5747 17
= 1 5748
= 5748 1
+ 5738 5739
+ 5735 5751
+ 5733 5752
+ 64 5753
+ 5754 5
* 5 17
* 17 132
* 5 5757
* 117 132
* 5 5759
* 132 132
* 117 5761
* 5 5762
+ 117 5759
+ 5763 5764
+ 5760 5765
+ 5758 5766
+ 5756 5767
+ 5768 17
= 5769 1
+ 5753 5
+ 64 5771
+ 5767 17
+ 5756 5773
+ 5756 1
= 5774 5775
= 5773 1
+ 5752 5
+ 5733 5778
+ 5766 17
+ 5758 5780
+ 5758 1
= 5781 5782
= 5780 1
+ 5751 5
+ 5735 5785
+ 5765 17
+ 5760 5787
+ 5760 1
= 5788 5789
= 5787 1
+ 5739 5
+ 5738 5792
+ 5764 17
+ 5763 5794
+ 5763 1
= 5795 5796
= 5794 1
+ 5 5734
+ 17 5799
+ 117 25
+ 17 118
= 5801 5802
all 5518
spec 34 17 1238
spec 5804 5 5805
spec 5803 5734 5806
+ 5734 5
+ 17 5808
+ 5759 17
+ 117 5810
= 5811 118
+ 5759 1
+ 1 5759
= 5813 5814
spec 15 5734 1238
spec 5815 5 5816
refl 5809
law 5818
subst 5812 5808 5799 5817 5819
+ 5764 1
+ 117 5813
= 5821 5822
+ 3328 1
= 5824 5516
all 5825
spec 23 17 1238
spec 5826 5734 5827
spec 5823 5 5828
subst 5798 5809 5800 5820 5829
subst 5798 5800 5740 5807 5830
refl 5793
law 5832
subst 5797 5792 5740 5831 5833
+ 5765 1
+ 5763 5821
= 5835 5836
* 230 230
* 132 5838
* 17 5839
+ 5840 5
+ 5841 1
+ 5840 8
= 5842 5843
all 5844
spec 23 5738 1238
spec 5845 5739 5846
spec 5837 5 5847
subst 5791 5793 5741 5834 5848
refl 5786
law 5850
subst 5790 5785 5741 5849 5851
+ 5766 1
+ 5760 5835
= 5853 5854
* 17 4916
+ 5856 5
+ 5857 1
+ 5856 8
= 5858 5859
all 5860
spec 23 5735 1238
spec 5861 5751 5862
spec 5855 5 5863
subst 5784 5786 5742 5852 5864
refl 5779
law 5866
subst 5783 5778 5742 5865 5867
+ 5767 1
+ 5758 5853
= 5869 5870
* 117 230
* 17 5872
+ 5873 5
+ 5874 1
+ 5873 8
= 5875 5876
all 5877
spec 23 5733 1238
spec 5878 5752 5879
spec 5871 5 5880
subst 5777 5779 5743 5868 5881
refl 5772
law 5883
subst 5776 5771 5743 5882 5884
+ 5768 1
+ 5756 5869
= 5886 5887
+ 5808 1
+ 5734 8
= 5889 5890
all 5891
spec 23 64 1238
spec 5892 5753 5893
spec 5888 5 5894
subst 5770 5772 5744 5885 5895
= 5748 42
= 5747 1
+ 5735 17
+ 64 5899
+ 51 117
* 5900 5901
+ 5760 117
+ 5756 5903
* 5904 5238
= 5905 1
+ 64 5733
+ 5907 5752
+ 5756 5758
+ 5909 1
+ 5756 5782
= 5910 5911
spec 5892 5733 5893
spec 5912 5752 5913
* 64 5901
* 5899 5901
+ 5915 5916
* 5756 5238
* 5903 5238
+ 5918 5919
= 5920 1
+ 5907 5916
+ 5909 5919
= 5923 5910
= 5919 1
+ 5735 5738
+ 5926 5739
+ 5760 5763
+ 5928 1
+ 5760 5796
= 5929 5930
spec 5861 5738 5862
spec 5931 5739 5932
* 5735 5901
* 17 5901
+ 5934 5935
* 5760 5238
* 117 5238
+ 5937 5938
= 5939 1
+ 5926 5935
+ 5928 5938
= 5942 5929
= 5938 1
+ 5092 5734
* 117 51
+ 5946 5759
= 5947 5814
spec 53 17 1238
refl 5945
law 5950
subst 5948 5092 17 5949 5951
* 117 346
+ 5946 647
= 5953 5954
* 132 8
+ 1497 5603
= 5956 5957
all 5958
spec 74 17 1238
spec 5959 51 5960
spec 5955 117 5961
subst 5944 5945 5739 5952 5962
refl 5941
law 5964
subst 5943 5935 5739 5963 5965
+ 1 5938
= 5939 5967
= 5937 1
* 5735 51
* 5735 117
+ 5970 5971
* 5760 51
* 5760 132
+ 5973 5974
= 5975 1
+ 5735 5971
+ 5760 5974
= 5978 5789
= 5974 1
* 5734 117
* 1 5981
* 5759 132
* 5 5983
= 5984 59
* 5759 1
* 117 5603
= 5986 5987
* 1497 1
* 132 59
= 5989 5990
all 5991
spec 86 17 1238
spec 5992 117 5993
spec 5988 117 5994
refl 5982
law 5996
subst 5985 5981 5737 5995 5997
* 5760 1
* 5 5986
= 5999 6000
spec 85 5734 5600
spec 6001 117 6002
subst 5980 5982 5738 5998 6003
refl 5977
law 6005
subst 5979 5971 5738 6004 6006
+ 1 5974
= 5975 6008
spec 53 5735 1238
refl 5972
law 6011
subst 6009 5970 5735 6010 6012
subst 5976 5977 5926 6007 6013
* 5760 346
+ 5973 5999
= 6015 6016
* 5856 8
* 5856 5
* 5856 1
+ 6019 6020
= 6018 6021
all 6022
spec 74 5735 1238
spec 6023 51 6024
spec 6017 117 6025
subst 5969 5972 5926 6014 6026
refl 5936
law 6028
subst 5968 5934 5926 6027 6029
subst 5940 5941 5927 5966 6030
* 5903 1
+ 5999 647
= 6032 6033
* 5857 1
+ 6020 59
= 6035 6036
all 6037
spec 80 5735 1238
spec 6038 17 6039
spec 6034 5901 6040
subst 5925 5936 5927 6031 6041
subst 5925 5927 5752 5933 6042
refl 5922
law 6044
subst 5924 5916 5752 6043 6045
+ 1 5919
= 5920 6047
= 5918 1
* 64 51
* 64 117
+ 6050 6051
* 5756 51
* 5756 132
+ 6053 6054
= 6055 1
+ 64 6051
+ 5756 6054
= 6058 5775
* 5756 1
* 5 70
= 6060 6061
spec 85 5 5600
spec 6062 117 6063
refl 6057
law 6065
subst 6059 6051 5733 6064 6066
+ 1 6054
= 6055 6068
spec 53 64 1238
refl 6052
law 6071
subst 6069 6050 64 6070 6072
subst 6056 6057 5907 6067 6073
* 5756 346
+ 6053 6060
= 6075 6076
* 5734 8
* 5734 5
* 5734 1
+ 6079 6080
= 6078 6081
all 6082
spec 74 64 1238
spec 6083 51 6084
spec 6077 117 6085
subst 6049 6052 5907 6074 6086
refl 5917
law 6088
subst 6048 5915 5907 6087 6089
subst 5921 5922 5908 6046 6090
* 5904 1
+ 6060 6032
= 6092 6093
* 5808 1
+ 6080 59
= 6095 6096
all 6097
spec 80 64 1238
spec 6098 5899 6099
spec 6094 5901 6100
subst 5906 5917 5908 6091 6101
subst 5906 5908 5754 5914 6102
* 5900 251
* 5904 228
= 6105 6092
= 228 1
+ 117 51
spec 5496 51 5497
= 1 5270
= 5270 1
+ 117 0
s 6112
= 5278 198
add0 117
law 6115
refl 6113
law 6117
subst 6114 6112 117 6116 6118
addS 117 0
law 6120
subst 6111 6113 251 6119 6121
refl 6108
law 6123
subst 6110 6108 251 6122 6124
subst 6107 6108 5901 6109 6125
refl 6104
law 6127
subst 6106 251 5901 6126 6128
* 1 228
= 5747 6130
= 5746 1
+ 64 5735
+ 6133 17
+ 5756 5760
+ 6135 1
+ 5756 5789
= 6136 6137
spec 5892 5735 5893
spec 6138 17 6139
= 5746 3521
= 5745 1
* 1 5799
* 5 25
+ 5756 59
= 6144 6145
spec 73 5 5143
spec 6146 5734 6147
= 5745 59
= 5728 1
= 5728 42
= 5603 5595
spec 66 117 1238
spec 6152 17 6153
refl 785
law 6155
subst 6151 703 5734 6154 6156
subst 6150 5808 5799 5817 6157
refl 788
law 6159
subst 6149 785 5799 6158 6160
subst 6142 6143 6133 6148 6161
refl 789
law 6163
subst 6141 788 6133 6162 6164
subst 6132 6134 5900 6140 6165
refl 790
law 6167
subst 6131 789 5900 6166 6168
subst 5898 6104 5902 6129 6169
subst 5898 5902 5754 6103 6170
refl 791
law 6172
subst 5897 790 5754 6171 6173
subst 5750 5755 5744 5896 6174
subst 5749 791 5744 6175 6173
+ 5738 5799
+ 5735 6177
+ 5733 6178
+ 64 6179
+ 17 6180
+ 17 5759
+ 5763 6182
+ 5760 6183
+ 5758 6184
+ 5756 6185
+ 117 6186
= 6187 1
+ 17 6179
+ 64 6189
+ 117 6185
+ 5756 6191
= 6192 5775
= 6191 1
+ 17 6178
+ 5733 6195
+ 117 6184
+ 5758 6197
= 6198 5782
= 6197 1
+ 17 6177
+ 5735 6201
+ 117 6183
+ 5760 6203
= 6204 5789
= 6203 1
+ 5738 5800
+ 117 6182
+ 5763 6208
= 6209 5796
refl 6207
law 6211
subst 6210 5800 5740 5807 6212
+ 117 5796
+ 5763 118
= 6214 6215
spec 5804 5738 5805
spec 6216 5799 6217
subst 6206 6207 5741 6213 6218
refl 6202
law 6220
subst 6205 6201 5741 6219 6221
+ 117 5789
+ 5760 118
= 6223 6224
spec 5804 5735 5805
spec 6225 6177 6226
subst 6200 6202 5742 6222 6227
refl 6196
law 6229
subst 6199 6195 5742 6228 6230
+ 117 5782
+ 5758 118
= 6232 6233
spec 5804 5733 5805
spec 6234 6178 6235
subst 6194 6196 5743 6231 6236
refl 6190
law 6238
subst 6193 6189 5743 6237 6239
+ 117 5775
+ 5756 118
= 6241 6242
spec 5804 64 5805
spec 6243 6179 6244
subst 6188 6190 5744 6240 6245
= 5730 118
= 5729 1
* 1 117
+ 1 6249
+ 51 6250
* 6251 5799
* 5 132
+ 5 6253
+ 51 6254
* 6255 6182
= 6256 1
+ 5733 5926
+ 64 6258
+ 5799 6259
+ 5758 5928
+ 5756 6261
+ 6182 6262
= 6263 1
+ 5738 5734
+ 5735 6265
+ 5733 6266
+ 64 6267
+ 5 6268
+ 5763 5759
+ 5760 6270
+ 5758 6271
+ 5756 6272
+ 17 6273
= 6274 1
+ 5 6267
+ 64 6276
+ 17 6272
+ 5756 6278
= 6279 5775
= 6278 1
+ 5 6266
+ 5733 6282
+ 17 6271
+ 5758 6284
= 6285 5782
= 6284 1
+ 5 6265
+ 5735 6288
+ 17 6270
+ 5760 6290
= 6291 5789
+ 17 5796
+ 5763 25
= 6293 6294
spec 5349 5738 5350
spec 6295 5734 6296
refl 6289
law 6298
subst 6292 6288 6177 6297 6299
+ 17 5789
+ 5760 25
= 6301 6302
spec 5349 5735 5350
spec 6303 6265 6304
subst 6287 6289 6178 6300 6305
refl 6283
law 6307
subst 6286 6282 6178 6306 6308
+ 17 5782
+ 5758 25
= 6310 6311
spec 5349 5733 5350
spec 6312 6266 6313
subst 6281 6283 6179 6309 6314
refl 6277
law 6316
subst 6280 6276 6179 6315 6317
+ 17 5775
+ 5756 25
= 6319 6320
spec 5349 64 5350
spec 6321 6267 6322
subst 6275 6277 6180 6318 6323
+ 5734 6259
+ 5 6325
+ 5759 6262
+ 17 6327
= 6328 25
= 6327 1
+ 5734 6258
+ 64 6331
+ 5759 6261
+ 5756 6333
= 6334 5775
= 6333 1
+ 5734 5926
+ 5733 6337
+ 5759 5928
+ 5758 6339
= 6340 5782
= 6339 1
+ 5734 5738
+ 5735 6343
+ 5759 5763
+ 5760 6345
= 6346 5789
spec 5815 5738 5816
refl 6344
law 6349
subst 6347 6343 6265 6348 6350
+ 5759 5789
+ 5760 5813
= 6352 6353
+ 4916 8
+ 4916 1
+ 5 6356
= 6355 6357
all 6358
spec 34 5734 1238
spec 6359 5735 6360
spec 6354 5738 6361
subst 6342 6344 6266 6351 6362
refl 6338
law 6364
subst 6341 6337 6266 6363 6365
+ 5759 5782
+ 5758 5813
= 6367 6368
spec 6359 5733 6360
spec 6369 5926 6370
subst 6336 6338 6267 6366 6371
refl 6332
law 6373
subst 6335 6331 6267 6372 6374
+ 5759 5775
+ 5756 5813
= 6376 6377
spec 6359 64 6360
spec 6378 6258 6379
subst 6330 6332 6268 6375 6380
refl 6326
law 6382
subst 6329 6325 6268 6381 6383
+ 6182 1
+ 17 5813
= 6385 6386
spec 4994 5734 4995
spec 6387 6259 6388
subst 6264 6326 6269 6384 6389
subst 6264 6269 6180 6324 6390
* 51 5799
* 6250 5799
+ 6392 6393
* 51 6182
* 6254 6182
+ 6395 6396
= 6397 1
+ 5799 6393
+ 6182 6396
= 6400 6385
= 6396 1
+ 5733 5738
+ 6133 6403
+ 5758 5763
+ 6135 6405
= 6406 1
+ 5735 6403
+ 64 6408
+ 5760 6405
+ 5756 6410
= 6411 5775
+ 5760 5782
+ 5758 5789
= 6413 6414
+ 5856 1
+ 5 6416
= 5859 6417
all 6418
spec 34 5735 1238
spec 6419 5733 6420
spec 6415 5738 6421
refl 6409
law 6423
subst 6412 6408 6258 6422 6424
spec 6138 6403 6139
subst 6407 6409 6259 6425 6426
* 6249 5799
+ 6143 6428
* 5 6182
* 6253 6182
+ 6430 6431
= 6432 1
+ 6133 6428
+ 6135 6431
= 6435 6136
= 6431 1
* 6249 5
* 6249 5734
+ 6438 6439
* 6253 17
* 6253 5759
+ 6441 6442
= 6443 1
+ 5733 6439
+ 5758 6442
= 6446 5782
= 6442 1
* 117 5734
* 1 6449
* 132 5759
* 5 6451
= 6452 59
= 6451 1
* 703 117
* 5727 132
= 6456 5595
refl 6455
law 6458
subst 6457 703 5734 6154 6459
= 1 6456
* 5727 1
* 132 647
= 6462 6463
all 5617
spec 86 117 1238
spec 6465 17 6466
spec 6464 117 6467
subst 6461 6455 6449 6468 6459
subst 6454 6455 5981 6460 6469
subst 6454 5981 5737 5995 6470
refl 6450
law 6472
subst 6453 6449 5737 6471 6473
* 6253 1
* 5 5603
= 6475 6476
spec 85 117 5600
spec 6477 5734 6478
subst 6448 6450 5738 6474 6479
refl 6445
law 6481
subst 6447 6439 5738 6480 6482
+ 1 6442
= 6443 6484
= 6441 1
* 1 153
* 5 151
= 6488 59
spec 6152 5 6153
refl 6487
law 6491
subst 6489 153 5732 6490 6492
spec 6477 5 6478
subst 6486 6487 5733 6493 6494
refl 6440
law 6496
subst 6485 6438 5733 6495 6497
subst 6444 6445 6403 6483 6498
* 6253 25
+ 6441 6475
= 6500 6501
* 17 230
* 6503 8
* 6503 5
* 6503 1
+ 6505 6506
= 6504 6507
all 6508
spec 74 6249 1238
spec 6509 5 6510
spec 6502 5734 6511
subst 6437 6440 6403 6499 6512
refl 6434
law 6514
subst 6436 6428 6403 6513 6515
+ 1 6431
= 6432 6517
refl 6429
law 6519
subst 6518 6143 6133 6148 6520
subst 6433 6434 6404 6516 6521
* 6254 1
+ 59 6475
= 6523 6524
spec 79 6249 5169
spec 6525 5799 6526
subst 6402 6429 6404 6522 6527
subst 6402 6404 6259 6427 6528
refl 6399
law 6530
subst 6401 6393 6259 6529 6531
+ 1 6396
= 6397 6533
= 6395 1
* 51 5734
+ 347 6536
* 51 5759
+ 2161 6538
= 6539 1
+ 5 6536
+ 17 6538
= 6542 25
spec 56 5734 1238
refl 6541
law 6545
subst 6543 6536 5734 6544 6546
+ 1 6538
= 6539 6548
spec 56 5 1238
refl 6537
law 6551
subst 6549 347 5 6550 6552
subst 6540 6541 5799 6547 6553
* 51 25
+ 2161 55
= 6555 6556
* 51 8
+ 347 55
= 6558 6559
all 6560
spec 74 51 1238
spec 6561 5 6562
spec 6557 5734 6563
subst 6535 6537 5799 6554 6564
refl 6394
law 6566
subst 6534 6392 5799 6565 6567
subst 6398 6399 6260 6532 6568
* 6255 1
+ 55 6523
= 6570 6571
spec 5261 6250 5262
spec 6572 5799 6573
subst 6257 6394 6260 6569 6574
subst 6257 6260 6180 6391 6575
* 6251 785
* 6255 5728
= 6578 6570
refl 6577
law 6580
subst 6579 785 5799 6158 6581
* 1 5728
= 5729 6583
= 912 1
+ 6250 51
+ 6254 51
= 6587 1
+ 51 6249
+ 1 6589
+ 5 346
+ 51 8
= 6591 6592
spec 34 1 1238
spec 33 51 6594
spec 6593 6249 6595
+ 6249 51
+ 1 6597
+ 6253 51
+ 5 6599
= 6600 8
+ 6253 1
+ 1 6253
= 6602 6603
spec 15 6249 1238
spec 6604 51 6605
refl 6598
law 6607
subst 6601 6597 6589 6606 6608
+ 6254 1
+ 5 6602
= 6610 6611
spec 22 6249 5037
spec 6612 51 6613
subst 6588 6598 6590 6609 6614
subst 6588 6590 6251 6596 6615
s 6250
= 1 6587
+ 6250 0
s 6619
+ 6254 0
s 6621
= 6622 198
add0 6250
law 6624
refl 6620
law 6626
subst 6623 6619 6250 6625 6627
addS 6250 0
law 6629
subst 6588 6620 6617 6628 6630
refl 6586
law 6632
subst 6618 6586 6617 6631 6633
= 912 198
= 236 1
* 5901 1
* 5238 5
= 6638 1
+ 55 647
+ 347 1497
= 6641 1
+ 1 647
+ 5 1497
= 6644 8
spec 6152 1 6153
refl 6643
law 6647
subst 6645 647 6249 6646 6648
+ 1 1497
= 6641 6650
refl 6640
law 6652
subst 6651 55 1 5662 6653
subst 6642 6643 6250 6649 6654
* 5238 1
+ 55 5603
= 6656 6657
spec 5261 117 5262
spec 6658 1 6659
subst 6639 6640 6250 6655 6660
= 236 64
refl 256
law 6663
subst 6662 251 5901 6126 6664
subst 6636 6637 6250 6661 6665
refl 784
law 6667
subst 6635 256 6250 6666 6668
subst 6585 6617 6586 6634 6669
subst 6585 6586 6251 6616 6670
refl 786
law 6672
subst 6584 784 6251 6671 6673
subst 6248 6577 6252 6582 6674
subst 6248 6252 6180 6576 6675
refl 787
law 6677
subst 6247 786 6180 6676 6678
subst 5731 6181 5744 6246 6679
subst 5731 5744 791 6176 6680
gen 6681
gen 6682
gen 6683
gen 6684
mp 796 5726 6685
intro 6686
imp 765 4425
all 6688
imp 6689 89
all 6690
imp 6691 89
imp 209 6692
all 6693
spec 6693 1 1238
spec 97 1 1238
mp 97 6695 6696
intro 6697
imp 268 4425
all 6699
imp 6700 89
all 6701
imp 6702 89
imp 224 6703
imp 6693 6704
all 6705
= 7 0
imp 6707 89
all 6708
imp 6709 89
imp 6710 774
all 6711
imp 6712 89
all 6713
imp 6714 89
imp 102 6715
ind 6693
* 6 117
s 6718
* 6719 1
* 284 0
s 6721
= 6720 6722
imp 6723 89
all 6724
imp 6725 89
imp 6710 6726
all 6727
spec 6713 0 1238
spec 186 1 1238
imp 102 191
imp 365 6731
= 419 17
imp 6733 89
all 6734
imp 6735 89
imp 113 1741
imp 6736 6737
all 6738
spec 130 198 1238
spec 6739 0 6740
spec 6732 1 6741
mp 6710 6742 1238
mp 102 6743 1511
mp 185 6730 6744
intro 6745
dne 6746
intro 6747
gen 6748
mp 6728 6729 6749
intro 6750
intro 6751
mp 6716 6717 6752
spec 4357 5 4358
mp 107 6754 4360
mp 224 6755 1238
mp 209 1238 6756
= 7 228
imp 6758 89
all 6759
imp 6760 89
* 3837 17
s 6762
= 4435 6763
imp 6764 89
all 6765
imp 6766 89
imp 6761 6767
all 6768
imp 6769 89
all 6770
imp 6771 89
* 730 5
= 6773 4653
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
= 118 117
imp 6780 89
all 6781
imp 6782 89
* 836 5
= 6784 4665
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 4416 6791
imp 4591 6792
imp 3835 6793
imp 3832 6794
imp 3413 370
imp 638 6796
all 6797
* 931 5
s 4691
= 6799 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 224 6807
imp 3962 6808
imp 6798 6809
imp 3881 6810
all 6811
= 346 366
imp 6813 89
all 6814
imp 6815 89
imp 718 485
imp 638 6817
all 6818
* 963 5
* 3099 1
s 6821
= 6820 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 224 6829
imp 725 6830
imp 6819 6831
imp 6816 6832
all 6833
all 6834
spec 746 117 1238
spec 6835 17 6836
spec 6812 17 6837
spec 6795 5 6838
mp 714 6839 1238
mp 721 6840 1238
spec 97 17 1238
mp 6783 6841 6842
mp 984 6843 1238
= 7 231
imp 6845 89
all 6846
imp 6847 89
* 4796 17
s 6849
= 4828 6850
imp 6851 89
all 6852
imp 6853 89
imp 6848 6854
all 6855
imp 6856 89
all 6857
imp 6858 89
= 7 476
imp 6860 89
all 6861
imp 6862 89
* 4106 1
* 4137 17
s 6865
= 6864 6866
imp 6867 89
all 6868
imp 6869 89
imp 6863 6870
all 6871
imp 6872 89
all 6873
imp 6874 89
* 132 6850
+ 6876 17
* 4796 6877
s 6878
= 4828 6879
imp 6880 89
all 6881
imp 6882 89
imp 6848 6883
all 6884
* 17 4653
+ 6886 1
spec 6873 6887 1238
* 963 1
= 6889 5
imp 6890 89
all 6891
imp 6892 89
s 4906
* 4489 6894
* 117 6894
+ 6896 5
* 3837 6897
s 6898
= 1 6879
* 4796 1
s 6901
* 132 6902
+ 6903 1
* 4796 6904
s 6905
* 4798 6902
= 6906 6907
* 4137 1
s 6909
* 5 6910
+ 6911 1
* 4137 6912
s 6913
* 4137 5
s 6915
* 6916 6910
= 6914 6917
all 6918
spec 757 3837 1238
spec 6919 117 6920
spec 6908 5 6921
refl 6899
law 6923
subst 6900 6899 6895 6922 6924
= 1 132
imp 6926 89
* 4798 6850
= 4828 6928
imp 6929 89
all 6930
imp 6931 89
* 4137 230
s 6933
= 6889 6934
imp 6935 89
all 6936
imp 6937 89
* 6934 5
= 6889 6939
imp 6940 89
all 6941
imp 6942 89
imp 6938 6943
= 4748 17
imp 6945 89
all 6946
imp 6947 89
= 4748 69
imp 6949 89
all 6950
imp 6951 89
imp 6948 6952
all 6953
* 198 475
s 6955
spec 658 6956 1238
spec 6954 4489 6957
spec 6944 6894 6958
= 7 230
imp 6960 89
all 6961
imp 6962 89
= 6864 6934
imp 6964 89
all 6965
imp 6966 89
imp 4825 6967
spec 6968 1 1238
spec 215 1 1238
spec 214 132 6970
spec 661 1 1238
spec 660 132 6972
mp 6848 6973 1238
mp 3246 6971 6974
mp 6927 6975 1238
mp 6963 6969 6976
mp 4832 6959 6977
mp 6932 1238 6978
intro 6979
* 4137 117
s 6981
* 6934 6982
= 6864 6983
imp 6984 89
all 6985
imp 6986 89
subst 1403 1 132 1238 1419
* 476 481
s 6989
* 6990 1
= 6991 5
imp 6992 89
all 6993
imp 6994 89
* 6894 4489
= 1 6928
* 4798 1
* 1 4798
= 6998 6999
spec 66 4489 1238
spec 7000 6894 7001
refl 6895
law 7003
subst 6997 6895 6996 7002 7004
* 3069 1
= 7006 6850
imp 7007 89
all 7008
imp 7009 89
= 6991 6982
imp 7011 89
all 7012
imp 7013 89
* 6982 5
= 6991 7015
imp 7016 89
all 7017
imp 7018 89
imp 7014 7019
* 1780 530
s 7021
* 7022 1
= 7023 17
imp 7024 89
all 7025
imp 7026 89
= 7023 69
imp 7028 89
all 7029
imp 7030 89
imp 7027 7031
all 7032
spec 658 3040 1238
spec 7033 6894 7034
spec 7020 4489 7035
* 3040 17
= 7037 6894
spec 7008 17 1238
mp 7038 7039 1238
intro 7040
mp 7010 7036 7041
subst 6995 6996 6895 7005 7042
subst 6987 132 1 6988 7043
mp 6932 1238 7044
intro 7045
mp 6927 6980 7046
intro 7047
dne 7048
subst 6893 6895 6899 6925 7049
intro 7050
gen 7051
mp 6885 6888 7052
intro 7053
mp 6875 1238 7054
intro 7055
gen 7056
mp 6776 1238 7057
intro 7058
dne 7059
mp 6859 1238 7060
intro 7061
gen 7062
mp 6779 6844 7063
intro 7064
dne 7065
mp 6772 1238 7066
intro 7067
gen 7068
mp 6691 6757 7069
intro 7070
dne 7071
intro 7072
intro 7073
gen 7074
mp 6706 6753 7075
mp 6694 6698 7076
intro 7077
intro 7078
gen 7079
gen 7080
mp 783 6687 7081
intro 7082
s 153
* 17 7084
+ 7085 5
* 117 7086
s 7087
= 7088 1
* 17 17
* 5 7090
* 1 7091
* 1 17
+ 7093 5756
+ 7092 7094
+ 51 7095
s 703
* 7097 7084
= 1 7098
= 7098 1
+ 51 5756
+ 51 7093
* 7101 7102
+ 51 5734
+ 51 5732
* 7104 7105
= 7106 1
+ 7092 5756
+ 7102 7108
* 5 5737
+ 7110 5734
+ 7105 7111
= 7112 1
+ 7093 7108
+ 51 7114
+ 5732 7111
+ 51 7116
= 7117 346
+ 7110 1
+ 5732 7119
+ 5732 1
+ 7110 7121
= 7120 7122
+ 5757 8
+ 5757 1
+ 5 7125
= 7124 7126
all 7127
spec 34 7093 1238
spec 7128 7092 7129
spec 7123 5756 7130
refl 7115
law 7132
subst 7118 7114 7095 7131 7133
+ 7105 1
+ 51 7121
= 7135 7136
+ 5257 1
= 7138 6592
all 7139
spec 23 51 1238
spec 7140 7093 7141
spec 7137 7108 7142
subst 7113 7115 7096 7134 7143
* 51 7102
* 5756 7102
+ 7145 7146
* 51 7105
* 5734 7105
+ 7148 7149
= 7150 1
+ 7102 7146
+ 7105 7149
= 7153 7135
= 7149 1
+ 5756 7092
+ 5734 1
+ 1 5734
= 7157 7158
spec 15 5756 1238
spec 7159 7092 7160
* 5756 7093
+ 6053 7162
* 5734 51
* 5734 5732
+ 7164 7165
= 7166 1
+ 5756 7162
+ 5734 7165
= 7169 7157
= 7165 1
* 1 7090
* 5 7172
* 5 5736
* 17 7174
= 7175 1
* 64 7090
spec 6062 7090 6063
* 59 7090
* 69 5736
* 1 5736
= 7180 7181
= 70 7093
spec 66 5 1238
spec 7183 1 7184
refl 7179
law 7186
subst 7182 59 64 7185 7187
= 1 7180
* 153 1
* 117 59
= 7190 7191
all 7192
spec 86 5 1238
spec 7193 1 7194
spec 84 7090 7195
subst 7189 7179 7173 7196 7187
subst 7176 7179 7177 7188 7197
subst 7176 7177 7092 7178 7198
* 17 7093
* 5 7200
* 117 5732
* 17 7202
= 7203 70
= 7202 1
* 7093 17
* 5732 1
* 5 647
= 7207 7208
spec 85 17 5600
spec 7209 17 7210
* 70 17
* 153 117
= 7213 6249
= 647 6249
spec 66 17 1238
spec 7215 1 7216
refl 7212
law 7218
subst 7214 70 7093 7217 7219
= 1 7213
spec 5992 1 5993
spec 7192 17 7222
subst 7221 7212 7200 7223 7219
subst 7205 7212 7206 7220 7224
subst 7205 7206 7172 7211 7225
refl 7201
law 7227
subst 7204 7200 7172 7226 7228
* 17 647
= 6080 7230
spec 7193 17 7194
spec 7231 7093 7232
subst 7171 7201 7173 7229 7233
subst 7171 7173 7092 7199 7234
refl 7168
law 7236
subst 7170 7162 7092 7235 7237
+ 1 7165
= 7166 7239
spec 53 5756 1238
refl 7163
law 7242
subst 7240 6053 5756 7241 7243
subst 7167 7168 7156 7238 7244
* 5734 346
+ 7164 6080
= 7246 7247
* 5759 8
* 5759 5
+ 7250 5986
= 7249 7251
all 7252
spec 74 5756 1238
spec 7253 51 7254
spec 7248 7093 7255
subst 7155 7163 7156 7245 7256
subst 7155 7156 7108 7161 7257
refl 7152
law 7259
subst 7154 7146 7108 7258 7260
+ 1 7149
= 7150 7262
= 7148 1
* 51 51
* 51 7093
+ 7265 7266
* 51 5732
+ 7265 7268
= 7269 1
+ 51 7266
+ 51 7268
= 7272 346
spec 56 7093 1238
refl 7271
law 7275
subst 7273 7266 7093 7274 7276
+ 1 7268
= 7269 7278
spec 56 51 1238
refl 7267
law 7281
subst 7279 7265 51 7280 7282
subst 7270 7271 7102 7277 7283
* 51 346
+ 7265 55
= 7285 7286
spec 6561 51 6562
spec 7287 7093 7288
subst 7264 7267 7102 7284 7289
refl 7147
law 7291
subst 7263 7145 7102 7290 7292
subst 7151 7152 7109 7261 7293
* 7104 1
+ 55 6080
= 7295 7296
spec 5261 5756 5262
spec 7297 7102 7298
subst 7107 7147 7109 7294 7299
subst 7107 7109 7096 7144 7300
* 7101 748
* 7104 7084
= 7303 7295
= 7084 1
+ 7093 51
+ 1 5732
= 7121 7307
spec 15 7093 1238
spec 7308 51 7309
s 7093
+ 5732 51
= 1 7312
= 7312 1
+ 7093 0
s 7315
+ 5732 0
s 7317
= 7318 198
add0 7093
law 7320
refl 7316
law 7322
subst 7319 7315 7093 7321 7323
addS 7093 0
law 7325
subst 7314 7316 7311 7324 7326
refl 7306
law 7328
subst 7313 7306 7311 7327 7329
= 7084 198
refl 748
law 7332
subst 7331 70 7093 7217 7333
subst 7305 7311 7306 7330 7334
subst 7305 7306 7102 7310 7335
refl 7302
law 7337
subst 7304 748 7102 7336 7338
* 1 7084
= 7098 7340
= 7097 1
+ 5756 51
spec 7159 51 7160
s 5756
+ 5734 51
= 1 7346
= 7346 1
+ 5756 0
s 7349
+ 5734 0
s 7351
= 7352 198
add0 5756
law 7354
refl 7350
law 7356
subst 7353 7349 5756 7355 7357
addS 5756 0
law 7359
subst 7348 7350 7345 7358 7360
refl 7343
law 7362
subst 7347 7343 7345 7361 7363
= 7097 198
spec 7215 5 7216
refl 753
law 7367
subst 7365 69 5756 7366 7368
subst 7342 7345 7343 7364 7369
subst 7342 7343 7101 7344 7370
refl 754
law 7372
subst 7341 753 7101 7371 7373
subst 7100 7302 7103 7339 7374
subst 7100 7103 7096 7301 7375
subst 7099 754 7096 7376 7373
+ 7095 51
+ 5732 5734
+ 7110 7379
+ 7380 51
= 7381 1
+ 51 7094
+ 7092 7383
+ 7110 346
+ 51 7119
= 7385 7386
* 17 5762
+ 7388 8
+ 7388 1
+ 5 7390
= 7389 7391
all 7392
spec 34 7092 1238
spec 7393 51 7394
spec 7387 7094 7395
+ 7094 51
+ 7092 7397
+ 7379 51
+ 7110 7399
= 7400 7119
= 7399 1
+ 7093 7101
+ 5732 346
= 7404 7136
spec 7128 51 7129
spec 7405 5756 7406
+ 7093 7343
+ 5732 7346
= 7409 7121
refl 7408
law 7411
subst 7410 7343 7101 7344 7412
+ 7379 1
+ 5732 7157
= 7414 7415
+ 5757 5
+ 7417 1
= 7418 7124
all 7419
spec 23 7093 1238
spec 7420 5756 7421
spec 7416 51 7422
subst 7402 7408 7403 7413 7423
subst 7402 7403 7383 7407 7424
refl 7398
law 7426
subst 7401 7397 7383 7425 7427
+ 7380 1
+ 7110 7414
= 7429 7430
+ 7388 5
+ 7432 1
= 7433 7389
all 7434
spec 23 7092 1238
spec 7435 7094 7436
spec 7431 51 7437
subst 7382 7398 7384 7428 7438
subst 7382 7384 7096 7396 7439
s 7095
= 1 7381
+ 7095 0
s 7443
+ 7380 0
s 7445
= 7446 198
add0 7095
law 7448
refl 7444
law 7450
subst 7447 7443 7095 7449 7451
addS 7095 0
law 7453
subst 7382 7444 7441 7452 7454
refl 7378
law 7456
subst 7442 7378 7441 7455 7457
= 7088 198
= 7087 1
* 1 5756
+ 7461 5
+ 1 7462
* 17 7463
* 5 5734
+ 7465 17
+ 5 7466
* 117 7467
= 7468 1
* 17 7462
+ 70 7470
* 117 7466
+ 153 7472
= 7473 1
+ 7093 7470
+ 5732 7472
= 7476 7121
= 7472 1
* 17 7461
+ 7479 69
* 117 7465
+ 7481 703
= 7482 1
+ 7092 69
+ 7110 703
= 7485 7119
refl 7484
law 7487
subst 7486 69 5756 7366 7488
+ 1 703
= 7482 7490
= 7481 1
* 17 5756
* 1 7493
* 5 6449
= 7495 59
= 6449 1
* 5756 17
spec 7231 17 7232
* 69 17
= 6455 6249
refl 7500
law 7502
subst 7501 69 5756 7366 7503
= 1 6455
* 703 1
* 117 70
= 7506 7507
spec 5992 5 5993
spec 7508 17 7509
subst 7505 7500 7493 7510 7503
subst 7497 7500 7498 7504 7511
subst 7497 7498 7091 7499 7512
refl 7494
law 7514
subst 7496 7493 7091 7513 7515
* 7093 5756
spec 7209 5756 7210
* 70 5756
* 153 5734
= 7520 5735
refl 7519
law 7522
subst 7521 70 7093 7217 7523
= 1 7520
spec 7192 5756 7222
subst 7525 7519 7479 7526 7523
subst 7492 7519 7517 7524 7527
subst 7492 7517 7494 7518 7528
subst 7492 7494 7092 7516 7529
refl 7480
law 7531
subst 7491 7479 7092 7530 7532
subst 7483 7484 7108 7489 7533
+ 7465 1
* 117 7535
+ 7481 647
= 7536 7537
spec 5959 7461 5960
spec 7538 5 7539
subst 7478 7480 7108 7534 7540
refl 7475
law 7542
subst 7477 7470 7108 7541 7543
+ 1 7472
= 7473 7545
refl 7471
law 7547
subst 7546 70 7093 7217 7548
subst 7474 7475 7114 7544 7549
spec 5959 1 5960
spec 5105 7462 7551
subst 7469 7471 7114 7550 7552
subst 7469 7114 7095 7131 7553
= 7087 647
= 7086 1
+ 7462 1
+ 7466 5
= 7558 1
+ 7461 13
+ 7465 8
+ 5 7535
= 7561 7562
* 17 5759
+ 7564 8
+ 7564 1
+ 5 7566
= 7565 7567
all 7568
spec 34 7461 1238
spec 7569 1 7570
spec 7563 5 7571
+ 7461 8
+ 7465 18
= 7574 7535
refl 7573
law 7576
subst 7575 8 13 5307 7577
+ 7466 1
+ 7465 25
= 7579 7580
+ 7564 5
+ 7582 1
= 7583 7565
all 7584
spec 23 7461 1238
spec 7585 5 7586
spec 7581 1 7587
subst 7559 7573 7560 7578 7588
subst 7559 7560 7463 7572 7589
= 7086 13
= 7085 1
* 5 7102
* 17 7105
= 7594 1
+ 5 7461
spec 4394 7461 4395
* 5 7093
+ 5089 7598
* 17 5732
+ 5092 7600
= 7601 1
+ 5 7598
+ 17 7600
= 7604 25
= 7600 1
* 64 17
spec 6062 17 6063
* 59 17
* 69 117
= 7610 6249
refl 7609
law 7612
subst 7611 59 64 7185 7613
= 1 7610
spec 84 17 7195
subst 7615 7609 7598 7616 7613
subst 7606 7609 7607 7614 7617
subst 7606 7607 7461 7608 7618
refl 7603
law 7620
subst 7605 7598 7461 7619 7621
+ 1 7600
= 7601 7623
refl 7599
law 7625
subst 7624 5089 5 5115 7626
subst 7602 7603 7596 7622 7627
spec 5122 7093 5123
subst 7595 7599 7596 7628 7629
subst 7595 7596 7462 7597 7630
= 7085 70
refl 749
law 7633
subst 7632 748 7102 7336 7634
subst 7592 7593 7462 7631 7635
refl 750
law 7637
subst 7591 749 7462 7636 7638
subst 7556 7557 7463 7590 7639
refl 751
law 7641
subst 7555 750 7463 7640 7642
subst 7460 7464 7095 7554 7643
refl 752
law 7645
subst 7459 751 7095 7644 7646
subst 7089 7441 7378 7458 7647
subst 7089 7378 7096 7440 7648
subst 7089 7096 754 7377 7649
gen 7650
gen 7651
gen 7652
mp 758 7083 7653
intro 7654
* 2281 5
* 3040 1
s 7657
= 7656 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
= 58 230
imp 7666 89
all 7667
spec 3834 198 1238
spec 450 1 1238
mp 450 7669 7670
= 118 132
imp 7672 89
all 7673
imp 7674 89
imp 882 191
imp 3719 7676
spec 6739 17 6740
spec 7677 117 7678
+ 198 5
= 7680 17
spec 763 5 1238
+ 6 17
= 7683 1
+ 51 13
+ 173 5
= 1 7686
= 7686 1
+ 51 17
+ 7689 5
= 7690 1
+ 51 18
= 7692 346
refl 6592
law 7694
subst 7693 8 13 5307 7695
+ 7689 1
+ 51 25
= 7697 7698
spec 7140 5 7141
spec 7699 1 7700
subst 7691 6592 7685 7696 7701
= 7686 13
= 173 1
+ 5 51
spec 4394 51 4395
+ 17 51
= 1 7707
= 7707 1
+ 5 0
s 7710
+ 17 0
s 7712
= 7713 198
add0 5
law 7715
refl 7711
law 7717
subst 7714 7710 5 7716 7718
addS 5 0
law 7720
subst 7709 7711 6 7719 7721
refl 7705
law 7723
subst 7708 7705 6 7722 7724
subst 7704 7705 5257 7706 7725
refl 7
law 7727
subst 7703 6 5257 7726 7728
subst 7688 7138 7685 7702 7729
subst 7687 7 7685 7730 7728
+ 346 5
spec 7140 1 7141
spec 7139 5 7733
= 7683 42
= 6 1
+ 1 51
spec 15 1 1238
spec 14 51 7738
= 1 7705
= 7705 1
s 1705
= 7711 198
add0 1
law 7744
refl 7742
law 7746
subst 7743 1705 1 7745 7747
addS 1 0
law 7749
subst 7741 7742 198 7748 7750
refl 7737
law 7752
subst 7740 7737 198 7751 7753
subst 7736 7737 346 7739 7754
refl 7680
law 7756
subst 7735 198 346 7755 7757
subst 7684 7732 7685 7734 7758
subst 7684 7685 7 7731 7759
subst 7684 7 17 1238 7760
mp 7681 7682 7761
intro 7762
mp 765 7679 7763
mp 7675 7764 1238
mp 4416 7671 7765
* 3984 5
s 7006
= 7767 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
* 2281 1
* 2280 2280
* 2280 7777
s 7778
= 7776 7779
imp 7780 89
all 7781
= 346 2280
imp 7783 89
all 7784
imp 7785 89
spec 701 726 1238
= 346 236
imp 7788 89
all 7789
imp 7790 89
imp 638 7791
imp 4599 7792
spec 645 173 1238
spec 7793 230 7794
mp 4595 7795 4630
mp 3881 7796 1238
mp 7786 7787 7797
* 231 481
s 7799
* 7800 5
s 6991
= 7801 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
* 228 17
* 228 3983
* 7810 7811
+ 7812 5
* 3984 7813
= 7814 7768
imp 7815 89
all 7816
imp 7817 89
* 251 5
* 251 2280
* 7819 7820
+ 7821 1
spec 7807 7822 1238
* 2281 7822
* 3040 7821
s 7825
= 7824 7826
spec 7816 7821 1238
= 7814 1
* 2281 7821
+ 7830 7776
* 3984 7812
+ 7832 7767
= 7833 1
+ 7830 7779
* 3983 3983
* 3983 7836
s 7837
+ 7832 7838
= 7839 1
* 835 7821
s 7841
+ 7830 7842
* 2953 7812
s 7844
+ 7832 7845
= 7846 1
+ 2281 835
* 7848 7821
s 7849
+ 3984 2953
* 7851 7812
s 7852
* 1 7812
s 7854
= 7853 7855
= 1 3069
= 3069 1
+ 251 173
* 7859 475
s 7860
+ 228 251
* 7862 366
s 7863
= 7864 1
+ 2280 835
s 7866
= 1 7851
+ 3984 1
+ 3983 1
s 7870
= 7869 7871
spec 11 2280 1238
spec 7872 835 7873
refl 7848
law 7875
subst 7868 7848 7867 7874 7876
= 7864 198
* 7862 1
+ 239 256
= 7879 7880
+ 231 5
* 7882 1
* 231 1
+ 7884 59
= 7883 7885
all 7886
spec 80 251 1238
spec 7887 173 7888
spec 7881 475 7889
refl 7861
law 7891
subst 7878 7860 7866 7890 7892
subst 7865 7867 7848 7877 7893
* 1 366
s 7895
= 3069 7896
+ 251 17
s 7898
= 1 7862
addS 251 17
law 7901
refl 7859
law 7903
subst 7900 7859 7899 7902 7904
= 231 198
+ 228 117
= 1 7907
refl 7898
law 7909
subst 7908 7898 132 1238 7910
refl 228
law 7912
subst 7906 132 7898 7911 7913
subst 5269 7899 7859 7905 7914
refl 3040
law 7916
subst 7897 228 7859 7915 7917
subst 7858 7861 7848 7894 7918
subst 7857 3040 7848 7919 7917
refl 7850
law 7921
subst 7856 7848 3040 7920 7922
+ 7830 7841
s 7924
+ 7832 7844
s 7926
= 7927 198
= 1 7852
* 7851 1
* 3984 1
* 2953 1
+ 7931 7932
= 7930 7933
+ 7800 5
* 7935 1
* 7800 1
+ 7937 59
= 7936 7938
all 7939
spec 80 2281 1238
spec 7940 835 7941
spec 7934 7821 7942
refl 7849
law 7944
subst 7929 7849 7924 7943 7945
refl 7925
law 7947
subst 7928 7924 7849 7946 7948
addS 7830 7841
law 7950
subst 7847 7925 7850 7949 7951
subst 7847 7850 7826 7923 7952
+ 7832 198
= 7839 7954
= 1 7844
= 7844 1
* 173 7819
* 475 7820
* 7958 7959
* 366 7811
* 1 7961
= 7962 7837
* 251 7810
= 1 7964
= 7964 1
* 173 5
* 251 7967
* 251 17
* 228 7969
= 7970 239
refl 7968
law 7972
subst 7971 7967 475 1238 7973
+ 7465 5732
+ 5756 7975
+ 5 7976
= 1 7970
= 7970 1
+ 5 5756
* 5901 7980
* 5238 5739
= 7982 1
+ 7980 7975
+ 5739 1
+ 17 7157
= 7985 7986
spec 4994 5756 4995
spec 7987 7975 7988
* 51 7980
* 117 7980
+ 7990 7991
* 51 5739
* 132 5739
+ 7993 7994
= 7995 1
+ 7980 7991
+ 5739 7994
= 7998 7985
= 7994 1
+ 5732 7465
+ 1 5757
= 7125 8002
spec 15 5732 1238
spec 8003 7465 8004
* 117 5756
+ 153 8006
* 132 5734
+ 151 8008
= 8009 1
+ 5732 8006
+ 5757 8008
= 8012 7125
= 8008 1
* 5 703
* 17 5727
= 8016 70
refl 8015
law 8018
subst 8017 703 5734 6154 8019
* 5732 17
* 5757 1
* 17 5603
= 8022 8023
spec 7193 117 7194
spec 8024 17 8025
* 153 17
* 151 117
= 8028 6249
refl 8027
law 8030
subst 8029 153 5732 6490 8031
= 1 8028
* 151 1
* 132 70
= 8034 8035
spec 6465 5 6466
spec 8036 17 8037
subst 8033 8027 8006 8038 8031
subst 8014 8027 8021 8032 8039
subst 8014 8021 8015 8026 8040
subst 8014 8015 7465 8020 8041
refl 8011
law 8043
subst 8013 8006 7465 8042 8044
+ 1 8008
= 8009 8046
refl 8007
law 8048
subst 8047 153 5732 6490 8049
subst 8010 8011 8001 8045 8050
* 132 25
+ 151 5603
= 8052 8053
* 230 8
+ 5605 5254
= 8055 8056
all 8057
spec 74 117 1238
spec 8058 5 8059
spec 8054 5756 8060
subst 8000 8007 8001 8051 8061
subst 8000 8001 7975 8005 8062
refl 7997
law 8064
subst 7999 7991 7975 8063 8065
+ 1 7994
= 7995 8067
= 7993 1
* 51 5756
+ 347 8070
+ 2161 6536
= 8072 1
+ 5 8070
+ 17 6536
= 8075 25
spec 56 5756 1238
refl 8074
law 8078
subst 8076 8070 5756 8077 8079
+ 1 6536
= 8072 8081
refl 8071
law 8083
subst 8082 347 5 6550 8084
subst 8073 8074 7980 8080 8085
spec 6557 5756 6563
subst 8069 8071 7980 8086 8087
refl 7992
law 8089
subst 8068 7990 7980 8088 8090
subst 7996 7997 7984 8066 8091
spec 6658 7980 6659
subst 7983 7992 7984 8092 8093
subst 7983 7984 7977 7989 8094
* 5901 7967
* 5238 7969
= 8097 6656
= 7969 1
* 7689 5
* 5901 17
= 8101 1
+ 347 69
+ 2161 703
= 8104 1
+ 5 69
+ 17 703
= 8107 25
refl 8106
law 8109
subst 8108 69 5756 7366 8110
= 8104 7490
refl 8103
law 8113
subst 8112 347 5 6550 8114
subst 8105 8106 7980 8111 8115
= 6637 6640
spec 5261 17 5262
spec 8117 5 8118
subst 8102 8103 7980 8116 8119
= 7969 7093
= 251 1
spec 3522 51 3523
= 1 6108
= 6108 1
= 6113 198
add0 17
law 8127
refl 7713
law 8129
subst 8126 7712 17 8128 8130
addS 17 0
law 8132
subst 8125 7713 173 8131 8133
refl 7707
law 8135
subst 8124 7707 173 8134 8136
subst 8122 7707 7689 8123 8137
refl 7967
law 8139
subst 8121 173 7689 8138 8140
subst 8099 8100 7980 8120 8141
refl 8096
law 8143
subst 8098 7967 7980 8142 8144
* 1 7969
= 7970 8146
subst 8147 251 5901 6126 7973
subst 7979 8096 7981 8145 8148
subst 7979 7981 7977 8095 8149
subst 7978 7968 7977 8150 7973
+ 5 5732
* 7689 8152
+ 17 5757
* 5901 8154
= 8155 1
+ 5756 7465
+ 8152 8157
+ 5734 7564
+ 8154 8159
= 8160 1
+ 5732 8157
+ 5 8162
+ 5757 8159
+ 17 8164
= 8165 25
= 8164 1
+ 5756 8001
+ 5757 7564
+ 5734 8169
= 8170 7157
refl 8168
law 8172
subst 8171 8001 7975 8005 8173
+ 5757 7157
+ 5734 7125
= 8175 8176
+ 5872 8
+ 5872 1
+ 5 8179
= 8178 8180
all 8181
spec 34 5732 1238
spec 8182 5756 8183
spec 8177 7465 8184
subst 8167 8168 7976 8174 8185
refl 8163
law 8187
subst 8166 8162 7976 8186 8188
+ 8154 1
+ 17 7125
= 8190 8191
spec 4994 5732 4995
spec 8192 8157 8193
subst 8161 8163 7977 8189 8194
* 51 8152
* 17 8152
+ 8196 8197
* 51 8154
* 117 8154
+ 8199 8200
= 8201 1
+ 8152 8197
+ 8154 8200
= 8204 8190
= 8200 1
+ 69 7600
* 117 5757
+ 703 8208
= 8209 1
+ 5756 7600
+ 5734 8208
= 8212 7157
= 8208 1
* 5756 117
spec 7231 117 7232
* 703 132
= 8217 5595
refl 7610
law 8219
subst 8218 69 5756 7366 8220
= 1 8217
spec 7508 117 7509
subst 8222 7610 7600 8223 8220
subst 8214 7610 8215 8221 8224
subst 8214 8215 7465 8216 8225
refl 8211
law 8227
subst 8213 7600 7465 8226 8228
+ 1 8208
= 8209 8230
refl 8207
law 8232
subst 8231 69 5756 7366 8233
subst 8210 8211 8157 8229 8234
* 117 25
+ 703 647
= 8236 8237
spec 5959 5 5960
spec 8238 5732 8239
subst 8206 8207 8157 8235 8240
refl 8203
law 8242
subst 8205 8197 8157 8241 8243
+ 1 8200
= 8201 8245
= 8199 1
+ 347 7268
* 51 5757
+ 2161 8249
= 8250 1
+ 5 7268
+ 17 8249
= 8253 25
spec 56 5732 1238
refl 8252
law 8256
subst 8254 7268 5732 8255 8257
+ 1 8249
= 8250 8259
refl 8248
law 8261
subst 8260 347 5 6550 8262
subst 8251 8252 8152 8258 8263
spec 6557 5732 6563
subst 8247 8248 8152 8264 8265
refl 8198
law 8267
subst 8246 8196 8152 8266 8268
subst 8202 8203 8158 8244 8269
spec 8117 8152 8118
subst 8156 8198 8158 8270 8271
subst 8156 8158 7977 8195 8272
* 7689 7819
* 5901 7810
= 8275 6637
= 7810 1
* 5901 5
* 5238 17
= 8279 1
+ 347 153
+ 2161 151
= 8282 1
+ 5 153
+ 17 151
= 8285 25
refl 8284
law 8287
subst 8286 153 5732 6490 8288
+ 1 151
= 8282 8290
refl 8281
law 8292
subst 8291 347 5 6550 8293
subst 8283 8284 8152 8289 8294
spec 6658 5 6659
subst 8280 8281 8152 8295 8296
= 7810 7093
refl 7819
law 8299
subst 8298 251 5901 6126 8300
subst 8277 8278 8152 8297 8301
refl 8274
law 8303
subst 8276 7819 8152 8302 8304
* 1 7810
= 7964 8306
refl 7958
law 8308
subst 8307 173 7689 8138 8309
subst 7966 8274 8153 8305 8310
subst 7966 8153 7977 8273 8311
subst 7966 7977 7968 8151 8312
subst 7966 7968 2280 7974 8313
subst 7965 7958 2280 8314 8309
* 3983 1
= 8316 7837
= 1 7961
= 7961 1
* 475 251
* 8320 2280
* 366 228
* 8322 3983
* 1 3983
= 8323 8324
* 366 1
= 8326 7895
spec 66 475 1238
spec 8327 251 8328
refl 8321
law 8330
subst 8325 8320 2280 8329 8331
= 1 8323
* 8322 1
* 366 239
= 8334 8335
* 481 5
* 8337 1
* 481 59
= 8338 8339
all 8340
spec 86 475 1238
spec 8341 251 8342
spec 8336 2280 8343
subst 8333 8321 7959 8344 8331
subst 8319 8321 7777 8332 8345
refl 7959
law 8347
subst 8318 7959 7777 8346 8348
refl 7778
law 8350
subst 8317 7777 7959 8349 8351
subst 7963 2280 7958 8315 8352
* 7810 1
* 2953 8354
* 7964 8326
= 8355 8356
* 2999 59
* 481 1
* 236 8359
= 8358 8360
all 8361
* 231 17
* 8363 59
* 547 70
= 8364 8365
all 8366
all 8367
spec 709 173 1238
spec 8368 475 8369
spec 8362 7819 8370
spec 8357 7820 8371
subst 7957 7960 7778 8353 8372
refl 7841
law 8374
subst 7956 7841 7778 8373 8375
refl 7835
law 8377
subst 7955 7778 7841 8376 8378
subst 7840 7843 7826 7953 8379
+ 7832 1
= 7833 8381
refl 7831
law 8383
subst 8382 7776 7779 1238 8384
subst 7834 7835 7826 8380 8385
+ 7812 1
* 3984 8387
+ 7832 7931
= 8388 8389
* 7800 8
+ 7801 7937
= 8391 8392
all 8393
spec 74 2281 1238
spec 8394 7821 8395
spec 8390 1 8396
subst 7829 7831 7826 8386 8397
mp 7827 7828 8398
intro 8399
mp 7818 7823 8400
intro 8401
mp 7809 1238 8402
intro 8403
gen 8404
mp 7782 7798 8405
intro 8406
dne 8407
mp 7775 1238 8408
intro 8409
gen 8410
mp 7668 7766 8411
intro 8412
dne 8413
mp 7665 1238 8414
intro 8415
gen 8416
mp 223 1238 8417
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
mp 747 7655 8428
intro 8429
* 5727 69
= 8431 1
* 117 83
* 117 69
* 132 8434
= 8435 1
* 117 6061
* 151 153
= 1 8438
spec 8036 70 8037
refl 705
law 8441
subst 8439 705 8437 8440 8442
= 8435 5603
= 8434 1
* 17 153
= 1 8446
= 8446 1
= 8446 70
refl 6061
law 8450
subst 8449 70 7093 7217 8451
subst 8448 7598 7461 7619 8452
subst 8447 6061 7461 8453 8451
* 17 64
= 8006 1
* 1 69
= 8015 59
refl 8457
law 8459
subst 8458 69 5756 7366 8460
* 7093 5
spec 7209 5 7210
* 70 5
= 8027 7093
refl 8464
law 8466
subst 8465 70 7093 7217 8467
= 1 8027
spec 7192 5 7222
subst 8469 8464 8455 8470 8467
subst 8456 8464 8462 8468 8471
subst 8456 8462 8457 8463 8472
subst 8456 8457 7461 8461 8473
= 8434 647
refl 83
law 8476
subst 8475 59 64 7185 8477
subst 8445 8455 7461 8474 8478
subst 8445 7461 6061 8454 8479
refl 8433
law 8481
subst 8444 83 6061 8480 8482
subst 8436 8437 705 8443 8483
spec 6464 59 6467
subst 8432 8433 705 8484 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 710 8430 8490
intro 8491
spec 692 1 1238
mp 638 8493 1238
* 173 1
* 17 7090
s 8496
= 8495 8497
imp 8498 89
all 8499
imp 8500 89
s 59
* 6 8502
= 8503 696
spec 8499 8502 1238
s 64
* 198 8506
* 1 1
* 1 8508
s 8509
= 8507 8510
subst 1404 5 198 1238 1406
* 6 5
s 8513
* 379 8514
= 8515 1
+ 8508 8509
+ 8508 8517
+ 8508 8518
+ 1 8519
+ 1 8520
+ 1 8521
+ 51 8522
+ 51 8523
* 198 198
* 198 8525
s 8526
* 6 6
* 6 8528
s 8529
= 1 8530
= 8530 1
+ 8523 51
+ 694 695
+ 694 8534
+ 694 8535
+ 5 8536
+ 5 8537
+ 5 8538
+ 51 8539
+ 8540 51
= 8541 1
+ 8522 51
+ 51 8543
+ 8539 51
+ 51 8545
= 8546 346
= 8545 1
+ 51 8521
+ 1 8549
spec 6593 8521 6595
+ 8521 51
+ 1 8552
+ 8538 51
+ 5 8554
= 8555 8
= 8554 1
+ 51 8520
+ 1 8558
spec 6593 8520 6595
+ 8520 51
+ 1 8561
+ 8537 51
+ 5 8563
= 8564 8
= 8563 1
+ 51 8519
+ 1 8567
spec 6593 8519 6595
+ 8519 51
+ 1 8570
+ 8536 51
+ 5 8572
= 8573 8
= 8572 1
+ 51 8518
+ 8508 8576
+ 694 346
+ 694 1
+ 51 8579
= 8578 8580
+ 7090 8
+ 7090 1
+ 5 8583
= 8582 8584
all 8585
spec 34 8508 1238
spec 8586 51 8587
spec 8581 8518 8588
+ 8518 51
+ 8508 8590
+ 8535 51
+ 694 8592
= 8593 8579
= 8592 1
+ 51 8517
+ 8508 8596
spec 8581 8517 8588
+ 8517 51
+ 8508 8599
+ 8534 51
+ 694 8601
= 8602 8579
= 8601 1
+ 51 8509
+ 8508 8605
spec 8581 8509 8588
+ 8509 51
+ 8508 8608
+ 695 51
+ 694 8610
= 8611 8579
+ 695 1
+ 1 695
= 8613 8614
spec 15 8509 1238
spec 8615 51 8616
refl 8609
law 8618
subst 8612 8608 8605 8617 8619
+ 8534 1
+ 694 8613
= 8621 8622
+ 7090 5
+ 8624 1
= 8625 8582
all 8626
spec 23 8508 1238
spec 8627 8509 8628
spec 8623 51 8629
subst 8604 8609 8606 8620 8630
subst 8604 8606 8596 8607 8631
refl 8600
law 8633
subst 8603 8599 8596 8632 8634
+ 8535 1
+ 694 8621
= 8636 8637
spec 8627 8517 8628
spec 8638 51 8639
subst 8595 8600 8597 8635 8640
subst 8595 8597 8576 8598 8641
refl 8591
law 8643
subst 8594 8590 8576 8642 8644
+ 8536 1
+ 694 8636
= 8646 8647
spec 8627 8518 8628
spec 8648 51 8649
subst 8575 8591 8577 8645 8650
subst 8575 8577 8567 8589 8651
refl 8571
law 8653
subst 8574 8570 8567 8652 8654
+ 8537 1
+ 5 8646
= 8656 8657
spec 22 8519 5037
spec 8658 51 8659
subst 8566 8571 8568 8655 8660
subst 8566 8568 8558 8569 8661
refl 8562
law 8663
subst 8565 8561 8558 8662 8664
+ 8538 1
+ 5 8656
= 8666 8667
spec 22 8520 5037
spec 8668 51 8669
subst 8557 8562 8559 8665 8670
subst 8557 8559 8549 8560 8671
refl 8553
law 8673
subst 8556 8552 8549 8672 8674
+ 8539 1
+ 5 8666
= 8676 8677
spec 22 8521 5037
spec 8678 51 8679
subst 8548 8553 8550 8675 8680
subst 8548 8550 8523 8551 8681
refl 8544
law 8683
subst 8547 8543 8523 8682 8684
+ 8540 1
+ 51 8676
= 8686 8687
spec 7140 8522 7141
spec 8688 51 8689
subst 8542 8544 8524 8685 8690
s 8523
= 1 8541
+ 8523 0
s 8694
+ 8540 0
s 8696
= 8697 198
add0 8523
law 8699
refl 8695
law 8701
subst 8698 8694 8523 8700 8702
addS 8523 0
law 8704
subst 8542 8695 8692 8703 8705
refl 8533
law 8707
subst 8693 8533 8692 8706 8708
= 8530 198
= 8529 1
+ 1 8508
+ 1 8712
+ 51 8713
* 346 8714
+ 5 694
+ 5 8716
+ 51 8717
* 5257 8718
= 8719 1
+ 1 8518
+ 8714 8721
+ 5 8535
+ 8718 8723
= 8724 1
+ 8713 8721
+ 51 8726
+ 8717 8723
+ 51 8728
= 8729 346
= 8728 1
+ 8712 8721
+ 1 8732
+ 8716 8723
+ 5 8734
= 8735 8
= 8734 1
+ 8508 8721
+ 1 8738
+ 694 8723
+ 5 8740
= 8741 8
+ 694 8
+ 5 8579
= 8743 8744
spec 8586 1 8587
spec 8745 8518 8746
refl 8739
law 8748
subst 8742 8738 8520 8747 8749
+ 8716 1
= 8751 8744
spec 22 8508 5037
spec 8752 8721 8753
subst 8737 8739 8521 8750 8754
refl 8733
law 8756
subst 8736 8732 8521 8755 8757
+ 8717 1
+ 5 8751
= 8759 8760
spec 22 8712 5037
spec 8761 8721 8762
subst 8731 8733 8522 8758 8763
refl 8727
law 8765
subst 8730 8726 8522 8764 8766
+ 8718 1
+ 51 8759
= 8768 8769
spec 7140 8713 7141
spec 8770 8721 8771
subst 8725 8727 8523 8767 8772
* 51 8714
* 1 8714
+ 8774 8775
* 51 8718
* 5 8718
+ 8777 8778
= 8779 1
+ 8714 8775
+ 8718 8778
= 8782 8768
= 8778 1
* 1 8713
+ 52 8785
* 5 8717
+ 5089 8787
= 8788 1
+ 1 8785
+ 5 8787
= 8791 8
= 8787 1
* 1 8712
+ 8508 8794
* 5 8716
+ 694 8796
= 8797 8579
* 5 8
+ 694 59
= 8799 8800
spec 73 1 5143
spec 8801 8508 8802
refl 8795
law 8804
subst 8798 8794 8517 8803 8805
spec 8801 8712 8802
subst 8793 8795 8518 8806 8807
refl 8790
law 8809
subst 8792 8785 8518 8808 8810
+ 1 8787
= 8788 8812
refl 8786
law 8814
subst 8813 52 1 5151 8815
subst 8789 8790 8721 8811 8816
spec 5158 8713 5159
subst 8784 8786 8721 8817 8818
refl 8781
law 8820
subst 8783 8775 8721 8819 8821
+ 1 8778
= 8779 8823
= 8777 1
* 51 8713
+ 7265 8826
* 51 8717
+ 7265 8828
= 8829 1
+ 51 8826
+ 51 8828
= 8832 346
= 8828 1
* 51 8712
+ 55 8835
* 51 8716
+ 347 8837
= 8838 1
+ 1 8835
+ 5 8837
= 8841 8
= 8837 1
* 51 8508
+ 55 8844
* 51 694
+ 347 8846
= 8847 1
+ 1 8844
+ 5 8846
= 8850 8
spec 56 8508 1238
refl 8849
law 8853
subst 8851 8844 8508 8852 8854
+ 1 8846
= 8847 8856
refl 8845
law 8858
subst 8857 55 1 5662 8859
subst 8848 8849 8712 8855 8860
spec 6561 1 6562
spec 6560 8508 8862
subst 8843 8845 8712 8861 8863
refl 8840
law 8865
subst 8842 8835 8712 8864 8866
+ 1 8837
= 8838 8868
refl 8836
law 8870
subst 8869 55 1 5662 8871
subst 8839 8840 8713 8867 8872
spec 6560 8712 8862
subst 8834 8836 8713 8873 8874
refl 8831
law 8876
subst 8833 8826 8713 8875 8877
+ 1 8828
= 8829 8879
refl 8827
law 8881
subst 8880 7265 51 7280 8882
subst 8830 8831 8714 8878 8883
spec 7287 8713 7288
subst 8825 8827 8714 8884 8885
refl 8776
law 8887
subst 8824 8774 8714 8886 8888
subst 8780 8781 8722 8822 8889
spec 5261 1 5262
spec 5260 8714 8891
subst 8720 8776 8722 8890 8892
subst 8720 8722 8523 8773 8893
* 346 8525
* 5257 8528
= 8896 5258
= 8528 1
* 346 346
* 5257 5257
= 8900 1
+ 346 8712
spec 7139 8712 7733
* 1 346
+ 7285 8904
* 51 5257
* 5 5257
+ 8906 8907
= 8908 1
+ 346 8904
+ 5257 8907
= 8911 7138
= 8907 1
+ 52 8508
+ 5089 694
+ 1 694
= 8915 8916
refl 8914
law 8918
subst 8917 52 1 5151 8919
spec 5158 1 5159
subst 8913 8914 8712 8920 8921
refl 8910
law 8923
subst 8912 8904 8712 8922 8924
+ 1 8907
= 8908 8926
= 8906 1
+ 7265 347
= 8929 1
+ 51 55
+ 51 347
= 8932 346
refl 8931
law 8934
subst 8933 55 1 5662 8935
+ 1 347
= 8929 8937
refl 7286
law 8939
subst 8938 7265 51 7280 8940
subst 8930 8931 346 8936 8941
spec 7287 1 7288
subst 8928 7286 346 8942 8943
refl 8905
law 8945
subst 8927 7285 346 8944 8946
subst 8909 8910 8902 8925 8947
spec 5260 346 8891
subst 8901 8905 8902 8948 8949
subst 8901 8902 8714 8903 8950
* 346 198
* 5257 6
= 8953 5258
refl 8952
law 8955
subst 8954 198 346 7755 8956
* 1 6
= 8528 8958
refl 8525
law 8960
subst 8959 198 346 7755 8961
subst 8898 8952 8899 8957 8962
subst 8898 8899 8714 8951 8963
refl 8895
law 8965
subst 8897 8525 8714 8964 8966
* 1 8528
= 8529 8968
refl 8526
law 8970
subst 8969 198 346 7755 8971
subst 8711 8895 8715 8967 8972
subst 8711 8715 8523 8894 8973
refl 8527
law 8975
subst 8710 8526 8523 8974 8976
subst 8532 8692 8533 8709 8977
subst 8532 8533 8524 8691 8978
subst 8531 8527 8524 8979 8976
+ 51 346
+ 51 8712
* 8981 8982
+ 51 5257
+ 51 8716
* 8984 8985
= 8986 1
+ 1 8721
+ 51 8988
+ 8982 8989
+ 5 8723
+ 51 8991
+ 8985 8992
= 8993 1
+ 8712 8989
+ 51 8995
+ 8716 8992
+ 51 8997
= 8998 346
= 8997 1
+ 8508 8989
+ 1 9001
+ 694 8992
+ 5 9003
= 9004 8
= 9003 1
+ 8508 8988
+ 51 9007
+ 694 8991
+ 51 9009
= 9010 346
= 9009 1
spec 8745 8721 8746
subst 9012 8739 8521 8750 9013
refl 9008
law 9015
subst 9011 9007 8521 9014 9016
spec 8581 8988 8588
subst 9006 9008 8549 9017 9018
refl 9002
law 9020
subst 9005 9001 8549 9019 9021
spec 8752 8989 8753
subst 9000 9002 8550 9022 9023
subst 9000 8550 8523 8551 9024
refl 8996
law 9026
subst 8999 8995 8523 9025 9027
+ 8985 1
+ 51 8751
= 9029 9030
spec 7140 8712 7141
spec 9031 8989 9032
subst 8994 8996 8524 9028 9033
* 51 8982
* 346 8982
+ 9035 9036
* 51 8985
* 5257 8985
+ 9038 9039
= 9040 1
+ 8982 9036
+ 8985 9039
= 9043 9029
= 9039 1
+ 1 8517
+ 8982 9046
+ 5 8534
+ 8985 9048
= 9049 1
+ 8712 9046
+ 51 9051
+ 8716 9048
+ 51 9053
= 9054 346
= 9053 1
+ 8508 9046
+ 1 9057
+ 694 9048
+ 5 9059
= 9060 8
spec 8745 8517 8746
refl 9058
law 9063
subst 9061 9057 8721 9062 9064
spec 8752 9046 8753
subst 9056 9058 8988 9065 9066
refl 9052
law 9068
subst 9055 9051 8988 9067 9069
spec 9031 9046 9032
subst 9050 9052 8989 9070 9071
* 1 8982
+ 9035 9073
* 5 8985
+ 9038 9075
= 9076 1
+ 8982 9073
+ 8985 9075
= 9079 9029
= 9075 1
+ 52 8794
+ 5089 8796
= 9083 1
+ 1 8794
+ 5 8796
= 9086 8
refl 9085
law 9088
subst 9087 8794 8517 8803 9089
+ 1 8796
= 9083 9091
refl 9082
law 9093
subst 9092 52 1 5151 9094
subst 9084 9085 9046 9090 9095
spec 5158 8712 5159
subst 9081 9082 9046 9096 9097
refl 9078
law 9099
subst 9080 9073 9046 9098 9100
+ 1 9075
= 9076 9102
= 9038 1
+ 7265 8835
+ 7265 8837
= 9106 1
+ 51 8835
+ 51 8837
= 9109 346
refl 9108
law 9111
subst 9110 8835 8712 8864 9112
= 9106 8868
refl 9105
law 9115
subst 9114 7265 51 7280 9116
subst 9107 9108 8982 9113 9117
spec 7287 8712 7288
subst 9104 9105 8982 9118 9119
refl 9074
law 9121
subst 9103 9035 8982 9120 9122
subst 9077 9078 9047 9101 9123
spec 5260 8982 8891
subst 9045 9074 9047 9124 9125
subst 9045 9047 8989 9072 9126
refl 9042
law 9128
subst 9044 9036 8989 9127 9129
+ 1 9039
= 9040 9131
refl 9037
law 9133
subst 9132 9035 8982 9120 9134
subst 9041 9042 8990 9130 9135
* 8984 1
+ 55 5258
= 9137 9138
spec 5261 346 5262
spec 9139 8982 9140
subst 8987 9037 8990 9136 9141
subst 8987 8990 8524 9034 9142
* 198 1
s 9144
* 8981 9145
* 8984 8514
= 9147 9137
= 8514 1
+ 8712 51
+ 8716 51
= 9151 1
+ 51 8508
+ 1 9153
spec 6593 8508 6595
+ 8508 51
+ 1 9156
+ 694 51
+ 5 9158
= 9159 8
= 8579 8916
spec 15 8508 1238
spec 9161 51 9162
refl 9157
law 9164
subst 9160 9156 9153 9163 9165
spec 8752 51 8753
subst 9152 9157 9154 9166 9167
subst 9152 9154 8982 9155 9168
s 8712
= 1 9151
+ 8712 0
s 9172
+ 8716 0
s 9174
= 9175 198
add0 8712
law 9177
refl 9173
law 9179
subst 9176 9172 8712 9178 9180
addS 8712 0
law 9182
subst 9152 9173 9170 9181 9183
refl 9150
law 9185
subst 9171 9150 9170 9184 9186
= 8514 198
= 8513 1
* 346 1
* 5257 5
= 9191 1
+ 55 8508
+ 347 694
= 9194 8916
refl 9193
law 9196
subst 9195 55 1 5662 9197
spec 5260 1 8891
subst 9192 9193 8712 9198 9199
= 8513 64
refl 9144
law 9202
subst 9201 198 346 7755 9203
subst 9189 9190 8712 9200 9204
refl 9145
law 9206
subst 9188 9144 8712 9205 9207
subst 9149 9170 9150 9187 9208
subst 9149 9150 8982 9169 9209
refl 9146
law 9211
subst 9148 9145 8982 9210 9212
* 1 8514
= 8515 9214
s 198
= 379 1
+ 346 51
+ 5257 51
= 9219 1
+ 51 7737
+ 51 7705
= 9222 346
refl 9221
law 9224
subst 9223 7737 346 7739 9225
spec 7139 51 7733
subst 9220 9221 8981 9226 9227
s 346
= 1 9219
+ 346 0
s 9231
+ 5257 0
s 9233
= 9234 198
add0 346
law 9236
refl 9232
law 9238
subst 9235 9231 346 9237 9239
addS 346 0
law 9241
subst 9220 9232 9229 9240 9242
refl 9218
law 9244
subst 9230 9218 9229 9243 9245
= 379 198
refl 9216
law 9248
subst 9247 198 346 7755 9249
subst 9217 9229 9218 9246 9250
subst 9217 9218 8981 9228 9251
* 9216 9145
refl 9253
law 9254
subst 9215 9216 8981 9252 9255
subst 8516 9146 8983 9213 9256
subst 8516 8983 8524 9143 9257
subst 8516 8524 8527 8980 9258
subst 8511 198 5 8512 9259
mp 8504 8505 9260
intro 9261
mp 8501 1238 9262
intro 9263
gen 9264
mp 201 8494 9265
intro 9266
dne 9267
intro 9268
gen 9269
mp 702 8492 9270
intro 9271
spec 203 1 1238
imp 638 1506
spec 194 0 1238
spec 9274 1 9275
mp 638 9276 1238
mp 1505 9277 1428
intro 9278
mp 197 9273 9279
intro 9280
gen 9281
mp 693 9272 9282
intro 9283
= 8 251
imp 9285 89
all 9286
imp 9287 89
imp 9288 677
imp 638 9289
all 9290
imp 9291 681
imp 9292 89
imp 9293 89
imp 638 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 689 9299
all 9300
= 8 0
imp 9302 89
all 9303
imp 9304 89
imp 9305 677
imp 638 9306
all 9307
imp 9308 205
imp 9309 89
imp 9310 89
imp 638 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
ind 689
= 59 173
imp 9318 89
all 9319
imp 9320 89
imp 9305 9321
imp 638 9322
all 9323
imp 107 89
imp 9324 9325
imp 9326 89
imp 9327 89
imp 450 9328
imp 9329 89
spec 9314 198 1238
mp 450 1238 7670
= 346 0
imp 9333 89
all 9334
imp 9335 89
spec 186 0 1238
imp 113 638
imp 634 9338
all 9339
spec 130 51 1238
spec 9340 1 9341
spec 9339 0 9342
mp 638 9343 1238
mp 9305 9344 1238
mp 9336 9337 9345
intro 9346
dne 9347
intro 9348
intro 9349
gen 9350
mp 9324 1238 9351
mp 107 9352 4360
intro 9353
mp 9327 9332 9354
intro 9355
mp 9330 9331 9356
intro 9357
mp 9316 9317 9358
= 8 228
imp 9360 89
all 9361
imp 9362 89
imp 9363 677
imp 638 9364
all 9365
imp 882 89
imp 9366 9367
imp 9368 89
imp 9369 89
imp 638 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
* 5 173
= 346 9376
imp 9377 89
all 9378
imp 9379 89
* 17 251
= 59 9381
imp 9382 89
all 9383
imp 9384 89
imp 9288 9385
imp 638 9386
all 9387
= 118 9376
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9388 9393
imp 9394 89
imp 9395 89
imp 9380 9396
imp 9397 89
spec 9373 8958 1238
= 346 173
imp 9400 89
all 9401
imp 9402 89
spec 645 1 1238
spec 644 6 9404
mp 638 9405 1238
spec 450 5 1238
mp 9403 9406 9407
mp 9380 1238 9408
= 1 173
imp 9410 89
= 70 117
imp 9412 89
all 9413
imp 9414 89
= 70 153
imp 9416 89
all 9417
imp 9418 89
imp 9415 9419
spec 658 1 1238
spec 657 5 9421
spec 9420 173 9422
imp 718 374
imp 638 9424
spec 9425 1 1238
mp 638 9426 1238
spec 660 17 6972
spec 214 173 6970
mp 9288 9429 1238
mp 9411 9430 1238
mp 268 9428 9431
mp 673 9427 9432
mp 677 9423 9433
mp 9385 1238 9434
intro 9435
= 64 9376
spec 9383 5 1238
= 7093 9381
subst 1403 1 173 1238 1419
* 1 251
= 256 9441
spec 66 173 1238
spec 9442 5 9443
subst 9439 173 1 9440 9444
mp 9437 9438 9445
intro 9446
mp 9385 1238 9447
intro 9448
mp 9411 9436 9449
intro 9450
dne 9451
intro 9452
intro 9453
gen 9454
mp 9388 1238 9455
= 8 9376
imp 9457 89
all 9458
imp 9459 89
spec 1493 1 1494
spec 4540 8958 9461
mp 126 9462 1238
spec 668 1 1238
spec 667 6 9464
mp 9403 9465 9407
mp 9460 9463 9466
mp 9392 9456 9467
intro 9468
mp 9395 9409 9469
intro 9470
mp 9398 9399 9471
intro 9472
intro 9473
mp 126 1238 1238
intro 9475
intro 9476
mp 682 1238 9477
intro 9478
dne 9479
mp 126 9474 9480
intro 9481
mp 680 1238 1238
intro 9483
intro 9484
mp 682 1238 9485
intro 9486
dne 9487
mp 680 9482 9488
intro 9489
mp 683 1238 1238
intro 9491
intro 9492
mp 685 1238 9493
intro 9494
dne 9495
mp 683 9490 9496
intro 9497
mp 685 1238 3697
intro 9499
dne 9500
mp 638 9498 9501
intro 9502
mp 686 9503 1238
mp 9375 1238 9504
intro 9505
gen 9506
mp 688 1238 9507
intro 9508
dne 9509
intro 9510
gen 9511
mp 9301 9359 9512
gen 9513
mp 691 9284 9514
intro 9515
+ 5092 1
= 9517 69
imp 9518 89
all 9519
imp 9520 89
= 25 5092
imp 9522 89
all 9523
imp 9524 89
= 118 5946
imp 9526 89
all 9527
imp 9528 89
+ 5946 1
= 9530 5
imp 9531 89
all 9532
imp 9533 89
imp 9534 126
imp 9529 9535
spec 4541 5089 4542
spec 9536 59 9537
= 5 5089
imp 1380 126
spec 115 5 1238
spec 9540 5089 9541
= 1 5092
refl 5089
law 9544
subst 9543 5089 5 5115 9545
mp 9539 9542 9546
mp 9525 9538 9547
= 9530 153
imp 9549 89
all 9550
imp 9551 89
imp 638 9552
imp 6783 9553
= 152 1497
imp 9555 89
all 9556
imp 9557 89
imp 113 9558
imp 4591 9559
all 9560
= 1482 117
imp 9562 89
all 9563
imp 9564 89
* 230 17
+ 9566 1
= 9567 153
imp 9568 89
all 9569
imp 9570 89
imp 113 9571
imp 9565 9572
all 9573
all 9574
spec 162 5 1238
spec 9575 5 9576
spec 9561 51 9577
spec 9554 1 9578
mp 3732 9579 3734
mp 638 9580 1238
mp 9521 9548 9581
intro 9582
gen 9583
gen 9584
mp 669 9516 9585
intro 9586
+ 7707 1
= 9588 7705
imp 9589 89
all 9590
imp 9591 89
= 5824 18
imp 9593 89
all 9594
imp 9595 89
imp 9596 4538
all 9597
spec 171 5 1238
spec 9598 1 9599
spec 169 51 9600
= 174 7705
imp 9602 89
all 9603
imp 9604 89
= 9588 173
imp 9606 89
all 9607
imp 9608 89
+ 6108 1
= 9610 251
imp 9611 89
all 9612
imp 9613 89
= 9610 5
imp 9615 89
all 9616
imp 9617 89
imp 1741 9618
imp 9614 9619
+ 5270 1
= 9621 17
imp 9622 89
all 9623
imp 9624 89
= 9621 5
imp 9626 89
all 9627
imp 9628 89
imp 113 9629
imp 9625 9630
all 9631
spec 130 7705 1238
spec 9632 6 9633
spec 9620 7737 9634
= 7705 6
imp 7709 9618
spec 115 7705 1238
spec 9637 6 9638
refl 6
law 9640
subst 9410 6 5257 7726 9641
subst 7709 5257 6 9642 7706
mp 9636 9639 9643
mp 9609 9635 9644
= 7 7705
imp 9646 89
all 9647
imp 9648 89
= 419 173
imp 9650 89
all 9651
imp 9652 89
imp 191 1741
imp 9653 9654
spec 1754 198 1755
spec 9655 7737 9656
mp 178 9657 1238
= 198 7737
imp 7736 191
spec 115 198 1238
spec 9660 7737 9661
subst 7740 7737 346 7739 7753
subst 7736 346 7737 9663 7755
mp 9659 9662 9664
mp 9649 9658 9665
mp 9605 9645 9666
mp 9592 9601 9667
intro 9668
gen 9669
gen 9670
mp 662 9587 9671
intro 9672
= 5603 703
imp 9674 89
all 9675
imp 9676 89
* 117 64
= 9678 69
spec 9675 64 1238
* 132 5756
= 9681 1
* 647 5
* 1497 17
= 9684 7093
refl 9683
law 9686
subst 9685 647 17 1238 9687
= 1 9684
spec 6465 1 6466
spec 5991 5 9690
subst 9689 9683 9678 9691 9687
subst 9682 9683 69 9688 9692
mp 9679 9680 9693
intro 9694
mp 9677 1238 9695
intro 9696
gen 9697
mp 650 1238 9698
intro 9699
dne 9700
intro 9701
gen 9702
gen 9703
gen 9704
mp 659 9673 9705
intro 9706
+ 7265 1
= 9708 69
imp 9709 89
all 9710
imp 9711 89
= 346 7265
imp 9713 89
all 9714
imp 9715 89
= 9708 5
imp 9717 89
all 9718
imp 9719 89
imp 9720 638
imp 9716 9721
spec 9340 7265 9341
spec 9722 59 9723
= 51 7265
= 51 1
imp 9726 638
spec 115 51 1238
spec 9727 7265 9728
= 1 7265
refl 7265
law 9731
subst 9730 7265 51 7280 9732
mp 9725 9729 9733
mp 9716 9724 9734
= 9708 153
imp 9736 89
all 9737
imp 9738 89
imp 638 9739
imp 820 9740
= 4610 1497
imp 9742 89
all 9743
imp 9744 89
imp 113 9745
imp 714 9746
all 9747
spec 4625 5 4626
spec 9748 51 9749
spec 9741 1 9750
mp 634 9751 1238
mp 638 9752 1238
mp 9712 9735 9753
intro 9754
intro 9755
gen 9756
gen 9757
mp 646 9707 9758
intro 9759
= 229 1791
imp 9761 89
all 9762
imp 9763 89
+ 1796 132
= 17 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9764 9770
imp 9771 89
imp 9772 89
imp 1787 9773
imp 9774 89
imp 9775 89
imp 361 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
= 419 1791
imp 9785 89
all 9786
imp 9787 89
+ 1796 117
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 9796 89
imp 1787 9797
imp 9798 89
imp 9799 89
imp 361 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 109
imp 9784 9809
all 9810
all 9811
imp 628 9812
all 9813
imp 365 494
all 9815
all 9816
= 229 348
imp 9818 89
all 9819
imp 9820 89
+ 353 132
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
imp 9817 9830
imp 9831 89
imp 9832 89
imp 361 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9817 432
imp 9842 89
imp 9843 89
imp 361 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 109
imp 9841 9853
all 9854
all 9855
ind 628
imp 365 543
all 9858
all 9859
imp 9860 432
imp 9861 89
imp 9862 89
imp 361 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 196
spec 445 17 1238
spec 9872 1 9873
mp 9852 9874 1238
subst 1403 1 0 9875 1419
spec 9872 5 9873
mp 9841 9877 1238
subst 1380 0 1 9876 9878
intro 9879
intro 9880
gen 9881
gen 9882
mp 9856 9857 9883
imp 2189 1835
all 9885
all 9886
= 419 3342
imp 9888 89
all 9889
imp 9890 89
+ 3347 117
= 17 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9891 9897
imp 9898 89
imp 9899 89
imp 9887 9900
imp 9901 89
imp 9902 89
imp 361 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 577 375
imp 1053 9912
all 9913
= 17 198
imp 9914 9915
imp 9914 89
imp 9917 1380
imp 9918 89
imp 9916 9919
imp 9920 89
imp 9921 89
imp 9911 9922
imp 9923 89
imp 9924 89
all 9925
= 419 1842
imp 9927 89
all 9928
imp 9929 89
+ 1847 117
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 1838 9939
imp 9940 89
imp 9941 89
imp 361 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 3549 1966
all 9951
all 9952
= 419 3532
imp 9954 89
all 9955
imp 9956 89
+ 3537 117
= 17 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9957 9963
imp 9964 89
imp 9965 89
imp 9953 9966
imp 9967 89
imp 9968 89
imp 361 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 1053 375
imp 370 9978
all 9979
imp 9980 199
imp 9980 89
imp 9982 109
imp 9983 89
imp 9981 9984
imp 9985 89
imp 9986 89
imp 9977 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9950 9992
imp 480 1966
all 9994
all 9995
imp 9996 514
imp 9997 89
imp 9998 89
imp 361 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 529 2013
all 10008
all 10009
imp 10010 562
imp 10011 89
imp 10012 89
imp 361 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 485 582
all 10022
imp 10023 199
imp 10023 89
imp 10025 109
imp 10026 89
imp 10024 10027
imp 10028 89
imp 10029 89
imp 10021 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10007 10035
all 10036
spec 599 117 1238
spec 10037 17 10038
spec 9993 5 10039
mp 9784 10040 1238
imp 9980 9915
imp 9982 1380
imp 10043 89
imp 10042 10044
imp 10045 89
imp 10046 89
imp 9977 10047
imp 10048 89
imp 10049 89
all 10050
= 229 1842
imp 10052 89
all 10053
imp 10054 89
+ 1847 132
= 17 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10055 10061
imp 10062 89
imp 10063 89
imp 1838 10064
imp 10065 89
imp 10066 89
imp 361 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 1908 89
imp 1969 10076
imp 10077 89
imp 10078 89
imp 361 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 2320 2013
all 10088
all 10089
* 1817 5
s 10091
= 419 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 117
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
imp 10105 89
imp 10090 10106
imp 10107 89
imp 10108 89
imp 361 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 2048 199
imp 2050 109
imp 10119 89
imp 10118 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10087 10128
imp 480 2013
all 10130
all 10131
imp 10132 514
imp 10133 89
imp 10134 89
imp 361 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
= 59 2472
imp 10144 89
all 10145
imp 10146 89
imp 10147 376
all 10148
imp 10149 396
imp 10149 89
imp 10151 410
imp 10152 89
imp 10150 10153
imp 10154 89
imp 297 10155
imp 529 10156
all 10157
all 10158
imp 10159 562
imp 10160 89
imp 10161 89
imp 361 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 534 582
all 10171
imp 10172 199
imp 10172 89
imp 10174 109
imp 10175 89
imp 10173 10176
imp 10177 89
imp 10178 89
imp 10170 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10143 10184
all 10185
spec 599 132 1238
spec 10186 117 10187
spec 10129 5 10188
mp 10075 10189 1238
= 117 17
mp 10043 1238 1238
intro 10192
intro 10193
mp 10045 1238 10194
intro 10195
dne 10196
mp 9982 10197 1238
subst 4905 17 1 10198 4912
= 229 3532
imp 10200 89
all 10201
imp 10202 89
+ 3537 132
= 17 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
imp 9953 10212
imp 10213 89
imp 10214 89
imp 361 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
= 2051 10092
imp 10224 89
all 10225
imp 10226 89
+ 10097 230
= 17 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10227 10233
imp 10234 89
imp 10235 89
imp 10090 10236
imp 10237 89
imp 10238 89
imp 361 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10117 1380
imp 10247 10248
= 174 1953
imp 10250 89
all 10251
imp 10252 89
imp 10253 10156
all 10254
all 10255
* 1909 5
s 10257
= 229 10258
imp 10259 89
all 10260
imp 10261 89
* 1 10258
+ 10263 132
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10262 10269
imp 10270 89
imp 10271 89
imp 10256 10272
imp 10273 89
imp 10274 89
imp 361 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
= 419 10258
imp 10284 89
all 10285
imp 10286 89
+ 10263 117
= 17 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 10295 89
imp 10256 10296
imp 10297 89
imp 10298 89
imp 361 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 109
imp 10283 10308
all 10309
spec 10310 5 1238
spec 10249 1 10311
mp 10223 10312 1238
mp 9977 10313 1238
subst 1380 1 17 10199 10314
= 117 6
imp 9980 10316
= 117 5
imp 9982 10318
imp 10319 89
imp 10317 10320
mp 10319 1238 1238
intro 10322
intro 10323
mp 10321 1238 10324
intro 10325
dne 10326
mp 9982 10327 1238
subst 4190 5 17 10315 10328
mp 10191 1238 10329
intro 10330
mp 10042 1238 1238
intro 10332
intro 10333
mp 10045 1238 10334
intro 10335
dne 10336
mp 9980 10337 1238
subst 4905 17 198 10338 4912
= 173 198
subst 10340 5 1 10314 9641
subst 7704 198 17 10339 10341
mp 10317 1238 1238
intro 10343
intro 10344
mp 10321 1238 10345
intro 10346
dne 10347
mp 9980 10348 1238
subst 4190 6 17 10342 10349
mp 10191 1238 10350
intro 10351
mp 9982 10331 10352
intro 10353
dne 10354
intro 10355
mp 10046 1238 1238
intro 10357
intro 10358
mp 10048 1238 10359
intro 10360
dne 10361
mp 10046 10356 10362
intro 10363
mp 9977 1238 1238
intro 10365
intro 10366
mp 10048 1238 10367
intro 10368
dne 10369
mp 9977 10364 10370
intro 10371
mp 10049 10372 1238
mp 10191 1238 10373
intro 10374
gen 10375
mp 10051 10190 10376
intro 10377
dne 10378
intro 10379
mp 9921 1238 1238
intro 10381
intro 10382
mp 9923 1238 10383
intro 10384
dne 10385
mp 9921 10380 10386
intro 10387
mp 9911 1238 1238
intro 10389
intro 10390
mp 9923 1238 10391
intro 10392
dne 10393
mp 9911 10388 10394
intro 10395
mp 9924 10396 1238
mp 37 1238 10397
intro 10398
gen 10399
mp 9926 10041 10400
intro 10401
dne 10402
intro 10403
intro 10404
gen 10405
gen 10406
intro 10407
gen 10408
mp 9814 9884 10409
gen 10410
mp 630 9760 10411
intro 10412
imp 9926 89
= 117 198
imp 9980 10415
= 117 1
imp 9982 10417
imp 10418 89
imp 10416 10419
imp 10420 89
imp 10421 89
imp 9977 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
s 8363
= 7 10428
imp 10429 89
all 10430
imp 10431 89
* 1 10428
+ 10433 5
= 117 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10432 10439
imp 10440 89
imp 10441 89
all 10442
imp 2081 89
all 10444
imp 10445 89
all 10446
spec 473 5 1238
spec 10447 1 10448
spec 471 117 10449
= 132 198
imp 2048 10451
imp 2050 4190
imp 10453 89
imp 10452 10454
imp 10455 89
imp 10456 89
imp 10117 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
spec 10460 1 1238
= 132 354
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 352 10468
imp 10469 89
= 475 290
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 288 10475
imp 10476 89
= 475 389
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 387 10482
imp 10483 89
imp 1828 10484
= 475 403
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 402 10490
imp 10491 89
imp 1830 10492
imp 10493 89
imp 10485 10494
imp 10495 89
imp 10477 10496
imp 2189 10497
all 10498
all 10499
= 174 3342
imp 10501 89
all 10502
imp 10503 89
+ 3347 17
= 132 10505
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 10504 10510
imp 10511 89
imp 10512 89
imp 10500 10513
imp 10514 89
imp 10515 89
imp 10470 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
spec 9975 17 1238
= 346 2162
imp 10523 89
all 10524
imp 10525 89
+ 2167 0
= 117 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10526 10532
imp 10533 89
* 381 132
s 10535
= 380 10536
imp 10537 89
all 10538
imp 10539 89
* 1 10536
+ 10541 6
= 230 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10540 10547
imp 10548 89
imp 536 10549
= 7 10536
imp 10551 89
all 10552
imp 10553 89
+ 10541 5
= 230 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 538 10562
imp 10563 89
imp 10550 10564
imp 10565 89
imp 991 10566
imp 529 10567
all 10568
all 10569
imp 10570 10442
imp 10571 89
imp 10572 89
imp 10534 10573
imp 10574 89
spec 10519 5 1238
mp 10534 1238 1238
= 419 1817
imp 10578 89
all 10579
imp 10580 89
imp 1826 582
all 10582
* 1019 230
s 10584
= 380 10585
imp 10586 89
all 10587
imp 10588 89
* 1 10585
+ 10590 6
= 475 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10589 10596
imp 10597 89
imp 10583 10598
imp 10583 89
= 7 10585
imp 10601 89
all 10602
imp 10603 89
+ 10590 5
= 475 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10604 10610
imp 10611 89
imp 10600 10612
imp 10613 89
imp 10599 10614
imp 10615 89
imp 3038 10616
imp 10581 10617
* 381 475
s 10619
= 380 10620
imp 10621 89
all 10622
imp 10623 89
* 1 10620
+ 10625 6
= 366 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10624 10631
imp 10632 89
imp 1959 10633
= 7 10620
imp 10635 89
all 10636
imp 10637 89
+ 10625 5
= 366 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10638 10644
imp 10645 89
imp 1961 10646
imp 10647 89
imp 10634 10648
imp 10649 89
imp 849 10650
imp 1913 10651
all 10652
spec 10653 5 1238
spec 10618 1 10654
= 3265 1780
imp 10656 89
all 10657
imp 10658 89
imp 3285 1741
imp 3576 10660
spec 1754 475 1755
spec 10661 476 10662
mp 529 10663 1238
spec 107 475 1238
mp 10659 10664 10665
mp 1784 10655 10666
mp 991 10667 1238
intro 10668
intro 10669
gen 10670
gen 10671
mp 10570 1238 10672
mp 10441 10673 1238
intro 10674
mp 10572 10577 10675
intro 10676
mp 10575 10576 10677
intro 10678
mp 10521 10522 10679
intro 10680
mp 9977 1238 10681
* 1789 17
s 10683
= 380 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 6
= 117 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
= 229 10684
imp 10698 89
all 10699
imp 10700 89
+ 10689 132
= 117 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
* 1840 117
s 10710
= 2051 10711
imp 10712 89
all 10713
imp 10714 89
* 1 10711
+ 10716 230
= 132 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10715 10722
imp 10723 89
= 7 10711
imp 10725 89
all 10726
imp 10727 89
+ 10716 5
= 132 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10728 10734
imp 10735 89
imp 10736 4190
imp 10724 10737
* 1893 132
s 10739
= 174 10740
imp 10741 89
all 10742
imp 10743 89
* 1 10740
+ 10745 17
= 230 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10744 10751
imp 10752 89
= 7 10740
imp 10754 89
all 10755
imp 10756 89
+ 10745 5
= 230 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10757 10763
imp 10764 89
imp 10765 109
imp 10753 10766
all 10767
imp 3038 109
imp 3026 10769
all 10770
all 10771
= 366 319
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 317 10777
imp 10778 89
= 366 331
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 330 10784
imp 10785 89
imp 10786 109
imp 10779 10787
all 10788
all 10789
all 10790
spec 344 17 1238
spec 10791 5 10792
spec 10772 228 10793
spec 10768 117 10794
spec 10738 198 10795
mp 10709 10796 1238
imp 9980 10697
= 7 10684
imp 10799 89
all 10800
imp 10801 89
+ 10689 5
= 117 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10802 10808
imp 10809 89
imp 9982 10810
imp 10811 89
imp 10798 10812
= 2051 231
imp 10814 89
all 10815
imp 10816 89
= 3530 476
imp 10818 89
all 10819
imp 10820 89
* 476 117
s 10822
= 7 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 5
= 132 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
= 380 10711
imp 10837 89
all 10838
imp 10839 89
+ 10716 6
= 132 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10840 10846
imp 10847 89
imp 2048 10848
imp 2050 10736
imp 10850 89
imp 10849 10851
imp 10852 89
imp 10836 10853
imp 10821 10854
imp 1784 10567
all 10856
spec 10857 132 1238
spec 10855 1 10858
spec 97 228 1238
mp 10817 10859 10860
mp 10441 10861 1238
mp 10798 1238 1238
intro 10863
intro 10864
mp 10813 10862 10865
intro 10866
dne 10867
mp 9980 10868 1238
mp 10697 10797 10869
intro 10870
mp 10416 1238 10871
spec 10738 1 10795
mp 10709 10873 1238
mp 10811 1238 1238
intro 10875
intro 10876
mp 10813 10862 10877
intro 10878
dne 10879
mp 9982 10880 1238
mp 10810 10874 10881
intro 10882
mp 10418 10872 10883
intro 10884
mp 10421 10682 10885
intro 10886
mp 10424 10463 10887
intro 10888
mp 10462 1238 10889
intro 10890
gen 10891
mp 10443 10450 10892
intro 10893
dne 10894
intro 10895
mp 513 1238 1238
intro 10897
intro 10898
mp 515 1238 10899
intro 10900
dne 10901
mp 513 10896 10902
intro 10903
mp 497 1238 1238
intro 10905
intro 10906
mp 515 1238 10907
intro 10908
dne 10909
mp 497 10904 10910
intro 10911
mp 516 1238 1238
intro 10913
intro 10914
mp 518 1238 10915
intro 10916
dne 10917
mp 516 10912 10918
intro 10919
mp 518 1238 2927
intro 10921
dne 10922
mp 361 10920 10923
intro 10924
mp 519 10925 1238
mp 10427 1238 10926
intro 10927
gen 10928
mp 521 1238 10929
intro 10930
dne 10931
mp 10414 1238 10932
intro 10933
gen 10934
mp 524 1238 10935
intro 10936
dne 10937
intro 10938
gen 10939
gen 10940
gen 10941
mp 600 10413 10942
intro 10943
imp 306 89
all 10945
+ 797 5
= 10947 17
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 330 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
* 198 5
spec 462 10958 1238
spec 10957 17 10959
imp 338 89
all 10961
imp 10962 89
spec 10961 1 1238
= 10947 230
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 330 10969
imp 10970 89
imp 10971 338
* 727 1
+ 10973 5
= 10974 475
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 1871 10979
imp 10980 89
imp 10981 1880
all 10982
= 299 366
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 288 10988
imp 10989 89
= 366 290
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
imp 288 10995
imp 10996 89
imp 10990 10997
all 10998
all 10999
spec 467 117 1238
spec 11000 17 11001
spec 10983 5 11002
spec 10972 1 11003
mp 306 11004 1238
mp 297 10964 11005
intro 11006
mp 10963 1238 11007
intro 11008
gen 11009
mp 10946 10960 11010
intro 11011
dne 11012
gen 11013
gen 11014
gen 11015
mp 474 10944 11016
intro 11017
mp 288 1238 1238
intro 11019
intro 11020
mp 305 1238 11021
intro 11022
dne 11023
mp 288 1238 11024
mp 303 1238 1238
intro 11026
intro 11027
mp 305 1238 11028
intro 11029
dne 11030
spec 321 1 1238
= 230 1
+ 4475 17
= 11034 42
= 797 318
spec 66 284 1238
spec 11036 1 11037
refl 299
law 11039
subst 11035 298 289 11038 11040
= 1 11034
subst 11042 299 132 1238 11040
subst 11033 299 290 11041 11043
mp 291 11032 11044
intro 11045
mp 323 1238 11046
intro 11047
gen 11048
mp 302 11031 11049
intro 11050
dne 11051
mp 294 11025 11052
intro 11053
intro 11054
gen 11055
gen 11056
gen 11057
gen 11058
mp 468 11018 11059
intro 11060
= 269 173
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 268 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 461 11071
all 11072
= 7 173
imp 11074 89
all 11075
imp 11076 89
+ 8495 5
= 11078 0
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
ind 461
+ 58 0
= 11090 0
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 450 11095
imp 11096 89
spec 11086 0 1238
* 198 0
+ 11099 0
= 11100 0
spec 11092 0 1238
* 6 0
+ 11103 0
= 11104 1
mul0 198
law 11106
add0 11099
law 11108
subst 11105 11099 0 11107 11109
mp 11101 11102 11110
intro 11111
mp 11094 9332 11112
intro 11113
mp 11097 11098 11114
intro 11115
mp 11088 11089 11116
+ 239 5
= 11118 251
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 6761 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
mp 455 1238 1238
intro 11129
intro 11130
mp 457 1238 11131
intro 11132
dne 11133
+ 7884 5
= 11135 228
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 6848 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
= 6 251
imp 11146 89
= 2205 228
imp 11148 89
all 11149
imp 11150 89
+ 239 173
= 11152 251
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11151 11157
imp 11158 89
spec 11143 6 1238
imp 7704 89
= 1020 5
imp 11162 89
all 11163
imp 11164 89
imp 11161 11165
imp 1741 11166
spec 215 6 1238
spec 11167 251 11168
mp 3740 11169 1238
mp 11147 11170 1238
mp 11151 1238 11171
+ 256 6
= 11173 173
spec 11154 1 1238
+ 236 173
= 11176 1
s 269
+ 236 17
s 11179
= 11180 198
refl 11178
law 11182
subst 11181 269 17 1238 11183
addS 256 5
law 11185
subst 11177 11178 173 11184 11186
mp 11174 11175 11187
intro 11188
mp 11156 11172 11189
intro 11190
mp 11159 11160 11191
intro 11192
mp 11145 1238 11193
intro 11194
+ 239 0
= 11196 251
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 4599 11201
imp 11202 89
spec 11143 0 1238
spec 450 117 1238
mp 4599 1238 11205
* 251 198
+ 11207 0
= 11208 173
spec 11198 198 1238
* 228 6
+ 11211 0
= 11212 1
+ 256 251
+ 236 228
= 11215 1
+ 64 1
+ 64 173
= 11217 11218
= 1 228
subst 9410 6 251 1238 9641
refl 251
law 11222
subst 11220 251 6 11221 11223
+ 58 6
refl 11225
law 11226
subst 11219 6 251 11224 11227
subst 11216 11173 173 11187 11228
mulS 251 1
law 11230
add0 11207
law 11232
subst 11213 11207 11214 11231 11233
subst 11213 11214 173 11229 11234
mp 11209 11210 11235
intro 11236
mp 11200 11206 11237
intro 11238
mp 11203 11204 11239
intro 11240
mp 11145 1238 11241
intro 11242
mp 11147 11195 11243
intro 11244
dne 11245
mp 11145 1238 11246
intro 11247
gen 11248
mp 454 11134 11249
intro 11250
dne 11251
intro 11252
mp 268 1238 1238
intro 11254
intro 11255
mp 457 1238 11256
intro 11257
dne 11258
mp 268 11253 11259
mp 11128 1238 11260
intro 11261
gen 11262
mp 460 1238 11263
intro 11264
dne 11265
intro 11266
gen 11267
mp 11073 11117 11268
gen 11269
mp 463 11061 11270
intro 11271
imp 102 450
spec 180 0 1238
spec 11273 1 11274
mp 102 11275 1511
gen 11276
mp 451 11272 11277
intro 11278
= 17 0
= 229 2162
imp 11281 89
all 11282
imp 11283 89
+ 2167 132
= 117 11285
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11284 11290
imp 11291 89
imp 2175 10417
imp 11292 11293
= 174 2124
imp 11295 89
all 11296
imp 11297 89
+ 2129 17
= 132 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
= 7 2124
imp 11307 89
all 11308
imp 11309 89
+ 2129 5
= 132 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11310 11316
imp 11317 89
imp 11318 109
imp 11306 11319
all 11320
= 475 319
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 317 11326
imp 11327 89
= 475 331
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 330 11333
imp 11334 89
imp 11335 109
imp 11328 11336
all 11337
all 11338
all 11339
spec 344 5 1238
spec 11340 1 11341
spec 342 0 11342
spec 11321 17 11343
spec 11294 0 11344
mp 431 11345 1238
mp 361 11346 1238
intro 11347
mp 431 1238 1238
intro 11349
intro 11350
mp 433 1238 11351
intro 11352
dne 11353
mp 431 11348 11354
intro 11355
mp 418 1238 1238
intro 11357
intro 11358
mp 433 1238 11359
intro 11360
dne 11361
mp 418 11356 11362
intro 11363
mp 434 1238 1238
intro 11365
intro 11366
mp 436 1238 11367
intro 11368
dne 11369
mp 434 11364 11370
intro 11371
mp 436 1238 2927
intro 11373
dne 11374
mp 361 11372 11375
intro 11376
mp 437 11377 1238
mp 11280 1238 11378
intro 11379
gen 11380
mp 439 1238 11381
intro 11382
dne 11383
mp 1378 1238 11384
intro 11385
gen 11386
mp 442 1238 11387
intro 11388
dne 11389
intro 11390
gen 11391
gen 11392
mp 446 11279 11393
intro 11394
+ 797 17
= 11396 230
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 317 11401
imp 11402 89
+ 4652 117
= 11404 475
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 4456 11409
imp 11410 89
= 7 3806
imp 11412 89
all 11413
imp 11414 89
+ 4652 5
= 11416 475
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
imp 11423 1380
imp 11411 11424
+ 4664 17
= 11426 366
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 3841 11431
imp 11432 89
= 7 3837
imp 11434 89
all 11435
imp 11436 89
+ 4664 5
= 11438 366
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 109
imp 11433 11446
all 11447
= 257 481
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 255 11453
imp 11454 89
= 269 481
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 268 11460
imp 11461 89
imp 11462 109
imp 11455 11463
all 11464
all 11465
spec 281 132 1238
spec 11466 283 11467
spec 11448 5 11468
spec 11425 1 11469
+ 3811 5
= 475 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11415 11476
imp 11477 89
imp 11478 11423
+ 4686 5
= 11480 366
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 840 11485
imp 11486 89
imp 849 11487
all 11488
= 481 290
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 288 11494
imp 11495 89
= 299 481
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 288 11501
imp 11502 89
imp 11496 11503
all 11504
all 11505
spec 310 132 1238
spec 11506 117 11507
spec 11489 17 11508
spec 11479 5 11509
mp 326 11510 1238
mp 11403 11470 11511
spec 11479 1 11509
mp 338 11513 1238
mp 10971 11512 11514
intro 11515
intro 11516
gen 11517
gen 11518
gen 11519
gen 11520
gen 11521
mp 345 11395 11522
intro 11523
mp 296 1238 11021
intro 11525
dne 11526
mp 288 1238 11527
spec 11398 1 1238
= 11034 1
subst 11530 290 132 4393 11041
mp 300 11529 11531
intro 11532
mp 11400 1238 11533
intro 11534
gen 11535
mp 293 4383 11536
intro 11537
dne 11538
mp 303 11528 11539
intro 11540
intro 11541
gen 11542
gen 11543
gen 11544
gen 11545
mp 311 11524 11546
intro 11547
imp 241 89
all 11549
= 237 11179
= 5041 3521
= 132 117
imp 11552 11553
= 5271 13
= 230 5
imp 11555 11556
all 11557
spec 46 117 1238
spec 11558 17 11559
spec 11554 236 11560
+ 8363 132
= 11562 1
= 475 1
+ 7884 117
+ 8363 117
= 11565 11566
= 419 231
imp 11568 89
all 11569
imp 11570 89
= 229 476
imp 11572 89
all 11573
imp 11574 89
+ 547 117
= 11576 475
+ 7884 132
= 11578 475
imp 11579 209
imp 11577 11580
imp 11575 11581
= 2051 1780
imp 11583 89
all 11584
imp 11585 89
+ 3341 132
= 11587 366
* 476 1
+ 11589 230
= 11590 366
imp 11591 209
imp 11588 11592
imp 11586 11593
all 11594
= 3530 1817
imp 11596 89
all 11597
imp 11598 89
+ 3531 230
= 11600 481
* 1780 1
+ 11602 17
= 11603 481
imp 11604 209
imp 11601 11605
imp 11599 11606
all 11607
all 11608
= 229 1909
imp 11610 89
all 11611
imp 11612 89
+ 10091 117
= 11614 530
* 1817 1
+ 11616 17
= 11617 530
imp 11618 209
imp 11615 11619
imp 11613 11620
all 11621
all 11622
all 11623
= 237 1822
= 240 1822
imp 11626 209
imp 11625 11627
imp 235 11628
all 11629
all 11630
all 11631
all 11632
spec 249 230 1238
spec 11633 132 11634
spec 11624 17 11635
spec 11609 117 11636
spec 11595 1 11637
spec 11582 5 11638
mp 11571 11639 1238
mp 241 11640 1238
mp 238 11641 1238
mp 113 1384 11642
= 2051 476
imp 11644 89
all 11645
imp 11646 89
= 11562 475
= 11565 475
imp 11649 673
imp 11648 11650
imp 11647 11651
= 3530 1780
imp 11653 89
all 11654
imp 11655 89
+ 3341 230
= 11657 366
+ 11589 132
= 11659 366
imp 11660 209
imp 11658 11661
imp 11656 11662
all 11663
= 2665 1817
imp 11665 89
all 11666
imp 11667 89
+ 3531 475
= 11669 481
imp 11670 11605
imp 11668 11671
all 11672
all 11673
spec 11624 117 11635
spec 11674 17 11675
spec 11664 5 11676
spec 11652 1 11677
mp 235 11678 1238
mp 238 11679 1238
mp 241 11680 1238
mp 209 11643 11681
subst 1404 5 1 11682 1406
subst 1403 1 5 11683 1419
refl 11179
law 11685
subst 11567 5 1 11684 11686
= 1 11576
refl 240
law 11689
subst 11688 240 230 1238 11690
subst 11564 240 11179 11687 11691
subst 11563 230 11179 11692 1238
mp 11551 11561 11693
mp 10191 1238 11694
intro 11695
gen 11696
mp 11550 1238 11697
intro 11698
dne 11699
mp 37 1238 11700
intro 11701
gen 11702
mp 260 1238 11703
intro 11704
dne 11705
intro 11706
mp 273 1238 1238
intro 11708
intro 11709
mp 275 1238 11710
intro 11711
dne 11712
mp 273 11707 11713
intro 11714
mp 275 1238 11256
intro 11716
dne 11717
mp 268 11715 11718
intro 11719
mp 276 11720 1238
intro 11721
mp 261 1238 1238
intro 11723
intro 11724
mp 263 1238 11725
intro 11726
dne 11727
mp 261 11722 11728
intro 11729
mp 255 1238 1238
intro 11731
intro 11732
mp 263 1238 11733
intro 11734
dne 11735
mp 255 11730 11736
intro 11737
mp 264 11738 1238
intro 11739
intro 11740
gen 11741
gen 11742
gen 11743
gen 11744
mp 282 11548 11745
intro 11746
s 11562
+ 11748 1
= 11749 11562
imp 11750 89
all 11751
imp 11752 89
spec 186 237 1238
+ 11576 1
= 11755 11562
imp 11756 89
all 11757
imp 11758 89
= 11749 11576
imp 11760 89
all 11761
imp 11762 89
+ 10822 230
s 11764
+ 11765 1
* 476 17
+ 11767 132
= 11766 11768
imp 11769 89
all 11770
imp 11771 89
+ 11768 1
= 11773 5
imp 11774 89
all 11775
imp 11776 89
= 11766 5
imp 11778 89
all 11779
imp 11780 89
imp 11777 11781
imp 11772 11782
* 1780 132
+ 11784 475
s 11785
+ 11786 1
= 11787 17
imp 11788 89
all 11789
imp 11790 89
= 11787 5
imp 11792 89
all 11793
imp 11794 89
imp 113 11795
imp 11791 11796
all 11797
s 237
spec 130 11799 1238
spec 11798 240 11800
spec 11783 237 11801
+ 8363 231
+ 11803 1
= 11804 11576
imp 11805 89
all 11806
imp 11807 89
= 11749 11803
imp 11809 89
all 11810
imp 11811 89
+ 10822 476
= 11766 11813
imp 11814 89
all 11815
imp 11816 89
+ 11813 1
= 11818 5
imp 11819 89
all 11820
imp 11821 89
imp 11822 11781
imp 11817 11823
spec 11798 11215 11800
spec 11824 240 11825
+ 8363 228
+ 11827 1
= 11828 11803
imp 11829 89
all 11830
imp 11831 89
= 11749 11827
imp 11833 89
all 11834
imp 11835 89
+ 10822 231
= 11766 11837
imp 11838 89
all 11839
imp 11840 89
+ 11837 1
= 11842 5
imp 11843 89
all 11844
imp 11845 89
imp 11846 11781
imp 11841 11847
+ 236 251
spec 11798 11849 11800
spec 11848 11215 11850
= 11799 11849
= 11748 1
imp 11853 11781
spec 115 11799 1238
spec 11854 11849 11855
= 1 11827
addS 236 117
law 11858
refl 11849
law 11860
subst 11857 11849 11799 11859 11861
mp 11852 11856 11862
mp 11836 11851 11863
+ 8363 1
= 11865 8363
imp 11866 89
all 11867
imp 11868 89
+ 10822 1
= 11870 10822
imp 11871 89
all 11872
imp 11873 89
= 2051 5
imp 11875 89
all 11876
imp 11877 89
+ 10822 5
= 11842 11879
imp 11880 89
all 11881
imp 11882 89
imp 11878 11883
imp 11874 11884
+ 11784 1
= 11886 11784
imp 11887 89
all 11888
imp 11889 89
+ 11784 17
+ 11891 1
+ 11784 5
= 11892 11893
imp 11894 89
all 11895
imp 11896 89
imp 113 11897
imp 11890 11898
all 11899
+ 2779 1
= 11901 117
imp 11902 89
all 11903
imp 11904 89
+ 2779 17
+ 11906 1
= 11907 140
imp 11908 89
all 11909
imp 11910 89
imp 113 11911
imp 11905 11912
all 11913
all 11914
spec 149 236 1238
spec 11915 236 11916
spec 11900 251 11917
spec 11885 228 11918
spec 97 236 1238
mp 11869 11919 11920
mp 235 11921 1238
mp 11832 11864 11922
mp 11812 11826 11923
+ 547 1
= 11925 11576
imp 11926 89
all 11927
imp 11928 89
= 11804 547
imp 11930 89
all 11931
imp 11932 89
= 11818 11767
imp 11934 89
all 11935
imp 11936 89
+ 11767 1
= 11938 5
imp 11939 89
all 11940
imp 11941 89
imp 11942 11822
imp 11937 11943
+ 11784 1780
+ 11945 1
= 11946 17
imp 11947 89
all 11948
imp 11949 89
= 11946 5
imp 11951 89
all 11952
imp 11953 89
imp 113 11954
imp 11950 11955
all 11956
spec 130 11215 1238
spec 11957 239 11958
spec 11944 240 11959
* 231 173
+ 11961 1
= 11962 547
imp 11963 89
all 11964
imp 11965 89
= 11804 11961
imp 11967 89
all 11968
imp 11969 89
* 476 251
= 11818 11971
imp 11972 89
all 11973
imp 11974 89
+ 11971 1
= 11976 5
imp 11977 89
all 11978
imp 11979 89
imp 11980 11822
imp 11975 11981
spec 11957 11211 11958
spec 11982 239 11983
= 11215 11211
= 11803 1
imp 11986 11822
spec 115 11215 1238
spec 11987 11211 11988
= 1 11961
mulS 228 5
law 11991
refl 11211
law 11993
subst 11990 11211 11215 11992 11994
mp 11985 11989 11995
mp 11970 11984 11996
= 11976 3341
imp 11998 89
all 11999
imp 12000 89
imp 1741 12001
imp 10821 12002
= 2665 1780
imp 12004 89
all 12005
imp 12006 89
* 1780 17
+ 12008 1
= 12009 3531
imp 12010 89
all 12011
imp 12012 89
imp 113 12013
imp 12007 12014
all 12015
= 2678 117
imp 12017 89
all 12018
imp 12019 89
* 1817 17
+ 12021 1
= 12022 153
imp 12023 89
all 12024
imp 12025 89
imp 113 12026
imp 12020 12027
all 12028
all 12029
spec 162 228 1238
spec 12030 228 12031
spec 12016 6 12032
spec 12003 1 12033
mp 10817 12034 10860
mp 191 12035 1238
mp 11966 11997 12036
mp 11933 11960 12037
= 240 240
spec 11927 17 1238
mp 12039 12040 11690
intro 12041
mp 11929 12038 12042
mp 11808 11924 12043
mp 11763 11802 12044
= 240 237
= 11576 1
imp 12047 11777
spec 115 240 1238
spec 12048 237 12049
= 1 11562
refl 237
law 12052
subst 12051 237 230 1238 12053
subst 12047 230 237 12054 1238
mp 12046 12050 12055
mp 11759 12045 12056
mp 11753 11754 12057
intro 12058
imp 209 89
spec 226 1 1238
spec 225 5 12061
mp 12060 12062 1238
mp 191 12059 12063
intro 12064
dne 12065
intro 12066
intro 12067
intro 12068
gen 12069
gen 12070
gen 12071
gen 12072
gen 12073
gen 12074
mp 250 11747 12075
intro 12076
imp 1403 89
spec 214 5 6970
imp 681 673
spec 211 5 1238
spec 12080 1 12081
mp 205 12082 1238
mp 209 12079 12083
spec 9540 1 9541
subst 1403 1 5 1238 1419
mp 109 12085 12086
mp 113 1238 12087
intro 12088
mp 12078 12084 12089
intro 12090
gen 12091
gen 12092
mp 227 12077 12093
intro 12094
spec 1754 1 1755
spec 6738 5 12096
spec 2561 1 2562
mp 113 12098 1238
mp 192 12099 1238
mp 191 12097 12100
mp 209 12101 1238
mp 1728 1729 12102
intro 12103
dne 12104
intro 12105
intro 12106
gen 12107
gen 12108
mp 220 12095 12109
intro 12110
mp 197 9273 1238
= 229 117
imp 12113 89
all 12114
imp 12115 89
spec 12114 1 1238
+ 228 5
= 12118 1
= 1 138
refl 140
law 12121
subst 12120 140 17 1238 12122
subst 4905 17 140 12123 4912
= 12118 133
+ 51 3521
+ 117 198
+ 132 6
= 1 12128
= 12128 1
+ 117 346
+ 132 5257
= 12132 1
+ 51 118
+ 51 3328
= 12135 346
spec 5496 1 5497
refl 12134
law 12138
subst 12136 118 3521 12137 12139
+ 132 346
+ 51 133
= 12141 12142
spec 5508 51 5509
spec 12143 1 12144
subst 12133 12134 12126 12140 12145
= 12128 133
refl 12127
law 12148
subst 12147 198 346 7755 12149
subst 12130 12131 12126 12146 12150
subst 12129 12127 12126 12151 12149
+ 5901 1
+ 5238 5
= 12154 1
+ 5238 1
= 12156 12142
spec 7140 117 7141
spec 12157 1 12158
subst 12155 12134 12126 12140 12159
= 12118 13
refl 419
law 12162
subst 12161 251 5901 6126 12163
subst 12119 12153 12126 12160 12164
subst 12119 12126 12127 12152 12165
subst 12125 198 5 8512 12166
subst 12119 140 17 12124 12167
mp 6733 12117 12168
intro 12169
mp 12116 1238 12170
intro 12171
gen 12172
mp 201 12112 12173
intro 12174
dne 12175
mp 6736 1238 12176
intro 12177
= 117 118
= 1 6112
refl 7712
law 12181
subst 12180 7712 17 8128 12182
subst 12179 0 1 1428 12183
subst 10417 25 5 1238 12184
mp 37 1238 12185
intro 12186
dne 12187
mp 6736 1238 12188
intro 12189
mp 197 12178 12190
intro 12191
dne 12192
mp 6736 1238 12193
intro 12194
gen 12195
mp 112 1238 12196
intro 12197
dne 12198
intro 12199
intro 12200
gen 12201
gen 12202
mp 216 12111 12203
intro 12204
imp 191 89
= 8 173
imp 12207 89
all 12208
imp 12209 89
imp 12206 12210
all 12211
imp 211 12212
all 12213
imp 102 89
imp 12215 9305
all 12216
ind 211
mp 102 1238 1511
intro 12219
dne 12220
intro 12221
gen 12222
mp 12217 12218 12223
= 25 251
imp 12225 89
all 12226
imp 12227 89
spec 180 1 1238
spec 179 17 12229
imp 9367 718
spec 12231 1 1238
= 229 6
imp 12233 89
all 12234
imp 12235 89
imp 882 12236
spec 180 17 1238
spec 12237 1 12238
mp 126 12239 1238
subst 1751 198 5 8512 12240
mp 6736 1238 12241
intro 12242
mp 681 12232 12243
mp 673 12230 12244
subst 9363 198 5 8512 12245
mp 12228 1238 12246
intro 12247
gen 12248
mp 201 12112 12249
intro 12250
dne 12251
mp 12210 1238 12252
intro 12253
spec 102 6 1238
subst 9288 0 1 1428 12255
mp 12210 1238 12256
intro 12257
mp 197 12254 12258
intro 12259
dne 12260
intro 12261
gen 12262
intro 12263
gen 12264
mp 12214 12224 12265
mp 212 12205 12266
intro 12267
= 198 0
imp 12269 89
= 6 198
imp 12271 89
all 12272
imp 12273 89
imp 12270 12274
imp 203 12275
all 12276
= 0 0
imp 12278 89
= 0 198
imp 12280 89
all 12281
imp 12282 89
imp 12279 12283
ind 203
mp 12278 1238 1514
intro 12286
dne 12287
intro 12288
mp 12284 12285 12289
= 198 198
spec 12272 1 1238
refl 198
law 12293
mp 12291 12292 12294
intro 12295
intro 12296
intro 12297
gen 12298
mp 12277 12290 12299
mp 204 12268 12300
intro 12301
mp 191 12097 1238
spec 115 1 1238
spec 114 5 12304
subst 1404 5 1 1238 1406
mp 1403 12305 12306
mp 209 12303 12307
mp 1728 1729 12308
intro 12309
intro 12310
gen 12311
gen 12312
mp 195 12302 12313
intro 12314
nz 1
law 12316
+ 5 198
= 12318 7710
+ 1 6
= 12320 1705
= 6 0
imp 12321 12322
+ 1 173
= 12324 13
= 173 5
imp 12325 12326
all 12327
spec 46 198 1238
spec 12328 0 12329
spec 12323 5 12330
+ 17 6
= 12332 1
= 1 7712
refl 7710
law 12335
subst 12334 7710 5 7716 12336
subst 7688 5 7710 12337 1238
+ 17 5257
= 12339 1
+ 17 346
= 12341 7698
spec 5349 51 5350
spec 12342 1 12343
subst 12340 6592 7685 7696 12344
= 12332 25
refl 12318
law 12347
subst 12346 198 346 7755 12348
subst 12333 6591 7685 12345 12349
subst 12333 7685 7 7731 12350
subst 12333 7 7710 12338 12351
mp 12319 12331 12352
mp 12269 12317 12353
mp 89 1238 12354
intro 12355
gen 12356
mp 184 1238 12357
intro 12358
dne 12359
intro 12360
gen 12361
mp 187 12315 12362
intro 12363
spec 9651 1 1238
+ 251 5
= 12366 198
= 1 140
refl 25
law 12369
subst 12368 25 5 1238 12370
subst 1404 5 25 12371 1406
= 12366 1
+ 51 42
s 25
s 140
= 1 12376
= 12376 1
+ 42 51
+ 5 117
+ 12380 51
= 12381 1
+ 1 7689
spec 6593 17 6595
+ 1 7707
+ 5 6108
= 12386 8
refl 12385
law 12388
subst 12387 7707 7689 8123 12389
+ 12380 1
= 12391 5347
spec 22 17 5037
spec 12392 51 12393
subst 12382 12385 12383 12390 12394
subst 12382 12383 12374 12384 12395
s 42
= 1 12381
+ 42 0
s 12399
+ 12380 0
s 12401
= 12402 198
add0 42
law 12404
refl 12400
law 12406
subst 12403 12399 42 12405 12407
addS 42 0
law 12409
subst 12382 12400 12397 12408 12410
refl 12379
law 12412
subst 12398 12379 12397 12411 12413
= 12376 198
spec 3522 1 3523
refl 12375
law 12417
subst 12415 25 42 12416 12418
subst 12378 12397 12379 12414 12419
subst 12378 12379 12374 12396 12420
subst 12377 12375 12374 12421 12418
+ 5901 5
= 12423 1
+ 51 140
= 12425 346
refl 7698
law 12427
subst 12426 25 42 12416 12428
= 12153 12134
spec 7140 17 7141
spec 12430 1 12431
subst 12424 7698 12374 12429 12432
= 12366 13
refl 174
law 12435
subst 12434 173 7689 8138 12436
subst 12373 7697 12374 12433 12437
subst 12373 12374 12375 12422 12438
subst 12367 25 5 12372 12439
mp 175 12365 12440
intro 12441
mp 9653 1238 12442
intro 12443
gen 12444
mp 112 1238 12445
intro 12446
dne 12447
intro 12448
gen 12449
gen 12450
mp 181 12364 12451
intro 12452
spec 135 1 1238
+ 118 5
= 12455 18
= 5824 118
= 3328 117
imp 12457 12458
= 3194 8
= 3193 5
imp 12460 12461
all 12462
spec 40 118 1238
spec 12463 17 12464
spec 12459 5 12465
+ 3328 17
= 12467 1
+ 1 12380
+ 138 5
= 1 12470
= 12470 1
+ 17 132
+ 12473 5
= 12474 1
+ 5 3521
spec 32 117 5365
+ 17 3328
= 12478 25
refl 5347
law 12480
subst 12479 118 3521 12137 12481
+ 12473 1
+ 17 133
= 12483 12484
spec 4994 117 4995
spec 12485 1 12486
subst 12475 5347 12476 12482 12487
subst 12475 12476 12469 12477 12488
= 12470 13
spec 5496 5 5497
refl 164
law 12492
subst 12490 140 12380 12491 12493
subst 12472 12391 12469 12489 12494
subst 12471 164 12469 12495 12493
+ 3521 5
+ 5 132
+ 12498 17
= 12499 1
+ 1 140
+ 5 138
= 12502 8
refl 12501
law 12504
subst 12503 140 12380 12491 12505
+ 12498 1
= 12507 5517
spec 22 117 5037
spec 12508 5 12509
subst 12500 12501 12469 12506 12510
= 12467 42
refl 12455
law 12513
subst 12512 118 3521 12137 12514
subst 12468 12497 12469 12511 12515
subst 12468 12469 164 12496 12516
subst 12468 164 18 1238 12517
mp 12456 12466 12518
mp 119 12454 12519
intro 12520
mp 137 1238 12521
intro 12522
gen 12523
mp 167 1238 12524
intro 12525
dne 12526
intro 12527
gen 12528
gen 12529
gen 12530
mp 172 12453 12531
intro 12532
* 230 117
+ 12534 1
= 12535 151
imp 12536 89
all 12537
imp 12538 89
* 475 132
+ 12540 1
= 12541 12534
imp 12542 89
all 12543
imp 12544 89
+ 5732 5603
+ 12534 12546
= 12547 151
spec 12543 12546 1238
+ 5757 64
+ 12540 12550
= 12551 6249
= 1 4874
refl 802
law 12554
subst 12553 802 132 1238 12555
subst 4390 132 802 12556 4392
* 4874 5
+ 5757 12558
+ 12540 12559
* 4874 1
= 12560 12561
= 1 3328
refl 118
law 12564
subst 12563 118 17 1238 12565
subst 4905 17 118 12566 4912
= 12560 1
+ 5732 5872
+ 4918 12569
+ 64 12570
* 802 118
* 4874 3328
= 1 12573
= 12573 1
+ 5 230
* 12576 3521
+ 17 475
* 12578 12498
= 12579 1
+ 64 5732
+ 4918 5872
+ 12581 12582
+ 5756 5757
* 132 475
+ 4937 12585
+ 12584 12586
= 12587 1
+ 5732 12582
+ 64 12589
+ 5757 12586
+ 5756 12591
= 12592 5775
+ 5757 4964
+ 4937 7125
= 12594 12595
spec 8182 4918 8183
spec 12596 5872 12597
refl 12590
law 12599
subst 12593 12589 12570 12598 12600
+ 12584 1
+ 5756 7125
= 12602 12603
spec 5892 5732 5893
spec 12604 12582 12605
subst 12588 12590 12571 12601 12606
* 5 3521
* 230 3521
+ 12608 12609
* 17 12498
* 475 12498
+ 12611 12612
= 12613 1
+ 12581 12609
+ 12584 12612
= 12616 12602
= 12612 1
+ 5254 12534
+ 5576 12540
= 12620 1
+ 4918 12534
+ 4937 12540
= 12623 4964
spec 5583 117 5584
refl 12622
law 12626
subst 12624 12534 5872 12625 12627
+ 1 12540
= 12620 12629
refl 12619
law 12631
subst 12630 5254 4918 5585 12632
subst 12621 12622 12582 12628 12633
* 475 8
+ 5576 5582
= 12635 12636
* 366 8
* 366 5
+ 12639 8326
= 12638 12640
all 12641
spec 74 230 1238
spec 12642 1 12643
spec 12637 117 12644
subst 12618 12619 12582 12634 12645
refl 12615
law 12647
subst 12617 12609 12582 12646 12648
+ 1 12612
= 12613 12650
= 12611 1
+ 59 5732
+ 69 5757
= 12654 8002
refl 12653
law 12656
subst 12655 59 64 7185 12657
spec 5106 1 5107
spec 72 117 12659
subst 12652 12653 12581 12658 12660
refl 12610
law 12662
subst 12651 12608 12581 12661 12663
subst 12614 12615 12583 12649 12664
* 12578 1
+ 70 5582
= 12666 12667
* 140 1
+ 647 59
= 12669 12670
all 12671
spec 80 5 1238
spec 12672 230 12673
spec 12668 3521 12674
subst 12580 12610 12583 12665 12675
subst 12580 12583 12571 12607 12676
* 12576 118
* 12578 3328
= 12679 12666
refl 12678
law 12681
subst 12680 118 3521 12137 12682
* 1 3328
= 12573 12684
spec 5200 5 5201
refl 12572
law 12687
subst 12685 802 12576 12686 12688
subst 12575 12678 12577 12683 12689
subst 12575 12577 12571 12677 12690
subst 12574 12572 12571 12691 12688
+ 4918 5732
+ 64 12693
+ 5872 12694
+ 4937 5757
+ 5756 12696
+ 12585 12697
= 12698 1
+ 5872 12693
+ 64 12700
+ 12585 12696
+ 5756 12702
= 12703 5775
= 12702 1
+ 5872 5732
+ 4918 12706
+ 12585 5757
+ 4937 12708
= 12709 4964
+ 12585 1
+ 1 12585
= 12711 12712
spec 15 5872 1238
spec 12713 5732 12714
refl 12707
law 12716
subst 12710 12706 12569 12715 12717
+ 12585 4964
+ 4937 12711
= 12719 12720
* 230 366
+ 12722 8
+ 12722 1
+ 5 12724
= 12723 12725
all 12726
spec 34 5872 1238
spec 12727 4918 12728
spec 12721 5732 12729
subst 12705 12707 12570 12718 12730
refl 12701
law 12732
subst 12704 12700 12570 12731 12733
+ 12585 5775
+ 5756 12711
= 12735 12736
spec 12727 64 12728
spec 12737 12693 12738
subst 12699 12701 12571 12734 12739
* 802 1
+ 5732 12741
+ 5872 12742
+ 12585 12559
= 12744 12711
= 12559 1
+ 64 4918
+ 5732 12747
+ 5756 4937
+ 5757 12749
= 12750 1
+ 5732 4918
+ 64 12752
+ 5757 4937
+ 5756 12754
= 12755 5775
spec 8003 4918 8004
refl 12753
law 12758
subst 12756 12752 12693 12757 12759
+ 5757 5775
= 12761 12603
spec 8182 64 8183
spec 12762 4918 12763
subst 12751 12753 12694 12760 12764
= 12559 7125
= 12558 1
* 12576 1
* 12578 5
= 12769 1
+ 59 5254
+ 69 5576
= 12772 1
+ 64 5254
+ 5756 5576
= 12775 5775
refl 12774
law 12777
subst 12776 5254 4918 5585 12778
= 12772 5589
refl 12771
law 12781
subst 12780 59 64 7185 12782
subst 12773 12774 12747 12779 12783
spec 12668 1 12674
subst 12770 12771 12747 12784 12785
= 12558 64
refl 12741
law 12788
subst 12787 802 12576 12686 12789
subst 12767 12768 12747 12786 12790
refl 12742
law 12792
subst 12766 12741 12747 12791 12793
subst 12746 12748 12694 12765 12794
refl 12743
law 12796
subst 12745 12742 12694 12795 12797
+ 1 12559
= 12560 12799
+ 12534 12742
refl 12801
law 12802
subst 12800 12534 5872 12625 12803
subst 12568 12743 12695 12798 12804
subst 12568 12695 12571 12740 12805
subst 12568 12571 12572 12692 12806
subst 12562 118 17 12567 12807
subst 12552 802 132 12557 12808
mp 12548 12549 12809
intro 12810
mp 12545 1238 12811
intro 12812
gen 12813
mp 121 1238 12814
intro 12815
dne 12816
mp 12539 1238 12817
intro 12818
gen 12819
mp 136 1238 12820
intro 12821
dne 12822
intro 12823
intro 12824
gen 12825
gen 12826
gen 12827
gen 12828
mp 163 12533 12829
intro 12830
+ 230 117
+ 12832 1
= 12833 138
imp 12834 89
all 12835
imp 12836 89
+ 475 132
+ 12838 1
= 12839 12832
imp 12840 89
all 12841
imp 12842 89
+ 12832 8
= 12844 138
spec 12841 8 1238
+ 12838 18
= 12847 3521
+ 4874 1
= 12847 12849
= 12847 1
+ 117 230
+ 5 12852
+ 1 12853
+ 802 118
+ 4874 3328
= 1 12856
= 12856 1
+ 12576 3521
+ 12578 12498
= 12860 1
+ 1 12852
+ 5 12862
spec 32 12852 5365
+ 230 3521
+ 5 12865
+ 475 12498
+ 17 12867
= 12868 25
= 12867 1
+ 1 12832
+ 5 12838
= 12872 8
spec 5200 117 5201
refl 12871
law 12875
subst 12873 12832 12852 12874 12876
+ 475 8
+ 5 3250
= 12878 12879
+ 366 8
+ 5 3265
= 12881 12882
all 12883
spec 34 230 1238
spec 12884 1 12885
spec 12880 117 12886
subst 12870 12871 12862 12877 12887
refl 12866
law 12889
subst 12869 12865 12862 12888 12890
+ 12578 1
+ 17 3250
= 12892 12893
spec 4994 230 4995
spec 12894 3521 12895
subst 12861 12866 12863 12891 12896
subst 12861 12863 12854 12864 12897
+ 12576 118
+ 12578 3328
= 12900 12892
refl 12899
law 12902
subst 12901 118 3521 12137 12903
+ 1 3328
= 12856 12905
refl 12855
law 12907
subst 12906 802 12576 12686 12908
subst 12858 12899 12859 12904 12909
subst 12858 12859 12854 12898 12910
subst 12857 12855 12854 12911 12908
+ 12852 13
+ 132 475
+ 12914 5047
= 12915 1
+ 1 12576
+ 117 12917
+ 5 12578
+ 132 12919
= 12920 1
+ 117 12576
+ 1 12922
+ 132 12578
+ 5 12924
= 12925 8
+ 132 25
= 12927 12484
spec 5508 5 5509
spec 12928 230 12929
refl 12923
law 12931
subst 12926 12922 12853 12930 12932
spec 5518 12576 5519
subst 12921 12923 12854 12933 12934
+ 230 13
+ 117 12936
+ 475 5047
+ 132 12938
= 12939 133
= 12938 1
+ 1 802
+ 5 4874
= 12943 8
refl 12942
law 12945
subst 12944 802 12576 12686 12946
spec 12880 5 12886
subst 12941 12942 12917 12947 12948
refl 12937
law 12950
subst 12940 12936 12917 12949 12951
+ 12914 1
+ 132 3250
= 12953 12954
+ 802 1
= 12956 5505
all 12957
spec 23 117 1238
spec 12958 230 12959
spec 12955 13 12960
subst 12916 12937 12918 12952 12961
subst 12916 12918 12854 12935 12962
+ 12852 8
+ 12914 18
= 12965 12953
refl 12964
law 12967
subst 12966 8 13 5307 12968
+ 1 18
= 12847 12970
refl 12844
law 12972
subst 12971 12832 12852 12874 12973
subst 12851 12964 12913 12969 12974
subst 12851 12913 12854 12963 12975
subst 12851 12854 12855 12912 12976
subst 12850 118 17 12567 12977
subst 12848 802 132 12557 12978
mp 12845 12846 12979
intro 12980
mp 12843 1238 12981
intro 12982
gen 12983
mp 121 1238 12984
intro 12985
dne 12986
mp 12837 1238 12987
intro 12988
gen 12989
mp 136 1238 12990
intro 12991
dne 12992
intro 12993
intro 12994
gen 12995
gen 12996
gen 12997
gen 12998
mp 150 12831 12999
intro 13000
= 5516 17
spec 9563 8 1238
+ 230 18
= 13004 1
= 13004 13
= 1 3193
subst 13007 3328 117 1238 3335
refl 117
law 13009
subst 6926 117 3328 13008 13010
+ 1 12498
+ 3193 5
= 1 13013
= 13013 1
+ 3518 5
= 13016 1
+ 5 5041
spec 32 132 5365
+ 17 802
= 13020 25
spec 5272 1 5273
refl 5517
law 13023
subst 13021 133 5041 13022 13024
+ 3518 1
+ 17 1482
= 13026 13027
spec 4994 132 4995
spec 13028 1 13029
subst 13017 5517 13018 13025 13030
subst 13017 13018 13012 13019 13031
= 13013 13
spec 5272 5 5273
refl 5824
law 13035
subst 13033 3328 12498 13034 13036
subst 13015 12507 13012 13032 13037
subst 13014 5824 13012 13038 13036
+ 132 13
+ 230 5047
= 13041 1
+ 5 3193
= 13043 8
refl 12905
law 13045
subst 13044 3328 12498 13034 13046
all 12880
spec 34 132 1238
spec 13048 1 13049
spec 5507 5 13050
subst 13042 12905 13012 13047 13051
= 13004 1482
refl 5516
law 13054
subst 13053 8 13 5307 13055
subst 13005 13040 13012 13052 13056
subst 13005 13012 5824 13039 13057
subst 13006 3328 117 13011 13058
subst 13005 118 17 12567 13059
mp 13002 13003 13060
intro 13061
mp 9565 1238 13062
intro 13063
gen 13064
mp 121 1238 13065
intro 13066
dne 13067
mp 4538 1238 13068
intro 13069
gen 13070
mp 121 1238 13071
intro 13072
dne 13073
intro 13074
intro 13075
gen 13076
gen 13077
gen 13078
mp 131 13001 13079
intro 13080
= 7710 1
spec 111 0 1238
= 7712 1
subst 13084 5 1 1238 7716
mp 13082 13083 13085
intro 13086
intro 13087
gen 13088
gen 13089
mp 116 13081 13090
intro 13091
= 7737 198
spec 105 51 1238
= 1 6
subst 13095 198 346 7755 12294
subst 7741 346 198 13096 7739
mp 13093 13094 13097
intro 13098
gen 13099
mp 108 13092 13100
intro 13101
spec 100 1 1238
spec 3 1 1238
mp 3 13103 13104
intro 13105
gen 13106
mp 103 13102 13107
intro 13108
= 1705 1
spec 95 0 1238
mp 13110 13111 7745
intro 13112
gen 13113
mp 98 13109 13114
intro 13115
spec 90 1 1238
mp 56 13117 5662
intro 13118
gen 13119
mp 93 13116 13120
intro 13121
* 69 198
* 5 198
* 17 13124
= 13123 13125
imp 84 13126
all 13127
* 59 0
* 1 0
* 5 13130
= 13129 13131
ind 84
* 69 0
= 13134 1
* 5 0
= 1528 70
= 1 13136
mul0 1
law 13139
refl 13130
law 13141
subst 13138 13130 0 13140 13142
refl 13136
law 13144
subst 13137 0 13130 13143 13145
= 1 1528
mul0 5
law 13148
subst 13147 13136 0 13149 13145
subst 1505 13136 13131 13146 13150
mul0 59
law 13152
subst 13135 0 13131 13151 13153
mp 13132 13133 13154
* 703 6
= 13156 1
+ 82 69
* 703 5
+ 13159 703
= 13160 1
+ 83 69
+ 8434 703
= 13163 1
+ 59 5
* 17 13165
+ 69 17
* 117 13167
= 13168 647
* 17 6
= 1 13170
mulS 5 1
law 13172
refl 13124
law 13174
subst 13171 13124 13165 13173 13175
refl 13166
law 13177
subst 13169 13165 13124 13176 13178
= 1 13168
+ 69 1
* 117 13181
+ 8434 647
= 13182 13183
spec 5959 59 5960
spec 13184 5 13185
subst 13180 13166 13162 13186 13178
subst 13164 13166 13125 13179 13187
= 13160 7490
refl 13158
law 13190
subst 13189 82 83 1238 13191
subst 13161 13162 13125 13188 13192
mulS 69 1
law 13194
subst 13157 13158 13125 13193 13195
intro 13196
gen 13197
mp 13128 13155 13198
gen 13199
gen 13200
mp 87 13122 13201
intro 13202
+ 117 17
* 13204 5
= 13205 1
* 1 18
* 5 13204
= 13208 1
+ 7093 64
+ 5732 5756
= 13211 1
+ 70 64
+ 153 5756
= 13214 1463
spec 66 1 1238
spec 65 5 13216
refl 13213
law 13218
subst 13215 64 59 13217 13219
+ 1 5756
= 13211 13221
spec 65 17 13216
refl 13210
law 13224
subst 13222 7093 70 13223 13225
subst 13212 13213 77 13220 13226
* 5 118
+ 5732 59
= 13228 13229
spec 73 17 5143
spec 13230 5 13231
subst 13209 13210 77 13227 13232
* 13204 1
* 1 13204
= 13234 13235
spec 66 18 1238
spec 13236 1 13237
subst 13206 13207 77 13233 13238
gen 13239
gen 13240
gen 13241
mp 81 13203 13242
intro 13243
* 17 12318
* 17 198
+ 69 13246
= 13245 13247
imp 72 13248
all 13249
* 5 1705
+ 59 13136
= 13251 13252
ind 72
* 17 7710
= 13255 1
= 69 1
+ 59 0
+ 69 0
= 13259 13181
refl 13258
law 13261
subst 13260 0 13136 13150 13262
= 1 13259
add0 59
law 13265
subst 13264 13258 59 13266 13262
subst 13257 13258 13252 13263 13267
= 13255 70
refl 13251
law 13270
subst 13269 1705 1 7745 13271
subst 13256 59 13252 13268 13272
mp 13253 13254 13273
* 117 12332
= 13275 1
* 17 9
s 18
* 117 13278
= 13279 1
+ 68 17
* 117 18
+ 13282 117
= 13283 1
+ 71 17
+ 703 153
+ 13286 117
= 13287 1
+ 70 17
+ 69 13289
+ 153 117
+ 703 13291
+ 703 1
= 13292 13293
* 117 6
= 1 13295
mulS 17 1
law 13297
refl 13246
law 13299
subst 13296 13246 13289 13298 13300
refl 13290
law 13302
subst 13294 13289 13246 13301 13303
+ 13286 1
+ 703 1463
= 13305 13306
+ 5727 5
+ 13308 1
+ 5727 8
= 13309 13310
all 13311
spec 23 69 1238
spec 13312 70 13313
spec 13307 17 13314
subst 13288 13290 13247 13304 13315
= 13283 3521
refl 13281
law 13318
subst 13317 68 71 1238 13319
subst 13284 13285 13247 13316 13320
mulS 17 8
law 13322
subst 13280 13281 13247 13321 13323
= 13275 647
addS 5 1
law 13326
refl 13245
law 13328
subst 13325 12318 9 13327 13329
subst 13276 13277 13247 13324 13330
intro 13331
gen 13332
mp 13250 13274 13333
gen 13334
gen 13335
mp 75 13244 13336
intro 13337
= 13124 10958
imp 65 13339
all 13340
= 13130 48
ind 65
= 13136 1
subst 1448 48 0 1446 1450
subst 13344 0 48 13345 13140
mp 13342 13343 13346
= 13170 1
= 13167 1
+ 64 5
* 6 17
= 1 13351
spec 62 1 1238
spec 61 5 13353
refl 10958
law 13355
subst 13352 10958 13350 13354 13356
= 13167 42
refl 13165
law 13359
subst 13358 59 64 1238 13360
subst 13349 13350 10958 13357 13361
subst 13348 13165 10958 13362 13173
intro 13363
gen 13364
mp 13341 13347 13365
gen 13366
mp 67 13338 13367
intro 13368
* 6 198
+ 13124 198
= 13370 13371
imp 61 13372
all 13373
+ 13130 0
= 11099 13375
ind 61
= 11103 1
+ 13136 0
= 1 13379
add0 13130
law 13381
refl 13375
law 13383
subst 13380 13375 13130 13382 13384
subst 1505 13130 13375 13385 13143
subst 13378 0 13375 13386 11107
mp 13376 13377 13387
* 173 6
= 13389 1
+ 7967 173
= 13391 1
+ 60 6
+ 69 5
+ 13394 173
= 13395 1
+ 60 5
s 13397
+ 13394 17
s 13399
= 13400 1
+ 13165 1
s 13402
+ 13167 5
s 13404
= 13405 1
+ 13165 198
+ 13167 6
= 13408 12320
refl 13407
law 13410
subst 13409 13165 13124 13176 13411
= 1 13408
addS 13165 1
law 13414
subst 13413 13407 13403 13415 13411
subst 13406 13407 13371 13412 13416
= 13400 198
+ 13394 1
+ 13181 5
= 13419 13420
+ 785 1
+ 13293 5
= 13422 13423
all 13424
spec 29 59 1238
spec 13425 1 13426
spec 13421 5 13427
refl 13398
law 13429
subst 13418 13397 13402 13428 13430
subst 13401 13403 13371 13417 13431
addS 60 5
law 13433
subst 13396 13398 13371 13432 13434
= 13391 12324
subst 13436 58 60 1238 11227
subst 13392 13393 13371 13435 13437
mulS 6 1
law 13439
subst 13390 11225 13371 13438 13440
intro 13441
gen 13442
mp 13374 13388 13443
gen 13444
mp 63 13369 13445
intro 13446
* 51 198
= 13448 198
imp 56 13449
all 13450
= 1604 0
ind 56
mp 13452 13453 1685
* 51 6
= 13455 1
+ 55 51
+ 347 51
= 13458 1
+ 55 0
s 13460
+ 347 0
s 13462
= 13463 1
s 55
= 348 198
refl 13465
law 13467
subst 13466 55 1 1238 13468
= 13463 198
add0 55
law 13471
refl 13461
law 13473
subst 13470 13460 55 13472 13474
subst 13464 13465 198 13469 13475
addS 55 0
law 13477
subst 13459 13461 198 13476 13478
mulS 51 1
law 13480
subst 13456 13457 198 13479 13481
intro 13482
gen 13483
mp 13451 13454 13484
mp 57 13447 13485
intro 13486
= 5089 1
+ 13130 1
+ 13136 5
= 13490 1
= 13490 13
refl 13489
law 13493
subst 13492 13130 0 13140 13494
subst 13491 2 1 13104 13495
mulS 1 0
law 13497
subst 13488 13489 1 13496 13498
gen 13499
mp 54 13487 13500
intro 13501
* 0 198
= 13503 0
imp 49 13504
all 13505
* 0 0
= 13507 0
ind 49
mul0 0
law 13510
mp 13508 13509 13511
* 0 6
= 13513 1
+ 48 0
+ 1447 0
= 13516 1
add0 48
law 13518
subst 13517 48 0 1238 13519
mulS 0 1
law 13521
subst 13514 13515 0 13520 13522
intro 13523
gen 13524
mp 13506 13512 13525
mp 50 13502 13526
intro 13527
= 118 25
imp 13529 10191
= 133 8
= 132 5
imp 13531 13532
all 13533
spec 40 17 1238
spec 13534 5 13535
spec 13530 1 13536
= 140 1
= 12380 1
spec 14 5 7738
subst 13539 13 8 13540 1238
subst 13538 42 8 13541 12416
mp 36 13537 13542
intro 13543
gen 13544
gen 13545
gen 13546
mp 47 13528 13547
intro 13548
+ 17 198
= 13550 12318
imp 13551 37
imp 38 13552
all 13553
= 7710 1705
imp 13555 109
ind 38
subst 13084 1705 1 7745 1238
subst 1380 7710 1 13558 12337
intro 13559
mp 13556 13557 13560
= 12375 9
inj 25 8
law 13563
+ 117 6
= 13565 1
subst 13566 12318 9 13327 1238
= 1 13565
addS 17 1
law 13569
refl 13550
law 13571
subst 13568 13550 12375 13570 13572
subst 12378 13550 9 13567 13573
mp 13562 13564 13574
mp 36 1238 13575
intro 13576
intro 13577
gen 13578
mp 13554 13561 13579
gen 13580
gen 13581
mp 41 13549 13582
intro 13583
+ 117 18
= 13585 1
+ 13204 5
= 13587 1
+ 5047 1
+ 17 117
+ 13590 1
= 13591 5802
spec 4994 17 4995
spec 13592 1 13593
= 13587 13
spec 3522 5 3523
refl 19
law 13597
subst 13595 18 5047 13596 13598
subst 13588 13589 31 13594 13599
= 1 13587
+ 13204 1
= 13602 5801
spec 5826 5 5827
spec 13603 1 13604
subst 13601 19 20 13605 13598
subst 13586 19 31 13600 13606
gen 13607
gen 13608
gen 13609
mp 35 13584 13610
intro 13611
+ 17 13
+ 140 17
= 1 13614
spec 5826 1 5827
spec 4993 5 13616
refl 26
law 13618
subst 13615 26 13613 13617 13619
= 13585 118
refl 20
law 13622
subst 13621 8 13 5307 13623
subst 13586 13613 26 13620 13624
subst 13588 20 26 13625 13605
gen 13626
gen 13627
gen 13628
mp 30 13612 13629
intro 13630
+ 18 198
+ 17 12318
= 13632 13633
imp 21 13634
all 13635
+ 8 0
+ 5 1705
= 13637 13638
ind 21
+ 18 0
= 13641 1
= 18 25
= 1 7710
refl 1705
law 13645
subst 13644 1705 1 7745 13646
refl 8
law 13648
subst 13643 1 1705 13647 13649
add0 8
law 13651
subst 13642 8 13638 13650 13652
mp 13639 13640 13653
+ 13204 6
= 13655 1
s 19
s 13587
= 13658 1
s 20
s 13585
= 13661 1
+ 17 9
+ 117 13278
= 13664 118
= 1 12332
subst 13666 12318 9 13327 12348
refl 13663
law 13668
subst 13665 9 12318 13667 13669
= 1 13664
addS 17 8
law 13672
subst 13671 13663 13660 13673 13669
subst 13662 13663 13633 13670 13674
= 13658 198
refl 13657
law 13677
subst 13676 19 20 1238 13678
subst 13659 13660 13633 13675 13679
addS 18 1
law 13681
subst 13656 13657 13633 13680 13682
intro 13683
gen 13684
mp 13636 13654 13685
gen 13686
gen 13687
mp 24 13631 13688
intro 13689
= 12318 7680
imp 14 13691
all 13692
= 1705 2
ind 14
+ 0 5
= 1 13696
refl 2
law 13698
subst 13697 2 1 13104 13699
subst 13082 1 2 13700 7745
mp 13694 13695 13701
= 13278 1
s 13
= 1 7683
spec 11 1 1238
spec 10 5 13706
subst 13705 7680 13704 13707 7757
= 13278 198
refl 9
law 13710
subst 13709 8 13 1238 13711
subst 13703 13704 7680 13708 13712
subst 12333 9 7680 13713 13327
intro 13714
gen 13715
mp 13693 13702 13716
gen 13717
mp 16 13690 13718
intro 13719
+ 6 198
s 12318
= 13721 13722
imp 10 13723
all 13724
+ 198 0
= 13726 7742
ind 10
+ 6 0
= 13729 1
subst 12271 1 1705 13647 12294
add0 198
law 13732
subst 13730 198 7742 13731 13733
mp 13727 13728 13734
+ 173 6
= 13736 1
s 7
s 7686
= 13739 1
s 9
s 13278
= 13742 198
refl 13741
law 13744
subst 13743 9 12318 13667 13745
= 13739 198
refl 13738
law 13748
subst 13747 7 9 1238 13749
subst 13740 13741 13722 13746 13750
addS 6 1
law 13752
subst 13737 13738 13722 13751 13753
intro 13754
gen 13755
mp 13725 13735 13756
gen 13757
mp 12 13720 13758
intro 13759
+ 0 198
= 13761 198
imp 3 13762
all 13763
= 1702 0
ind 3
mp 13765 13766 1704
+ 0 6
= 13768 1
s 2
s 13696
= 13771 198
refl 13770
law 13773
subst 13772 2 1 1238 13774
addS 0 1
law 13776
subst 13769 13770 198 13775 13777
intro 13778
gen 13779
mp 13764 13767 13780
mp 4 13760 13781"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ 0)) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ (((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ 0))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) :=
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
