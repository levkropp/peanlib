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
v n9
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
v n10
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
v n5
s 102
+ 103 2
v n7
s 105
* 106 4
s 107
= 104 108
imp 109 8
all 110
imp 111 8
* 2 108
+ 113 102
= 12 114
imp 115 8
all 116
imp 117 8
imp 118 8
imp 112 119
imp 120 8
imp 121 8
imp 101 122
imp 123 8
imp 124 8
imp 21 125
imp 126 8
imp 127 8
all 128
imp 129 8
imp 130 8
all 131
imp 132 8
v n8
= 23 134
imp 135 8
all 136
imp 137 8
= 48 24
imp 139 8
all 140
imp 141 8
imp 142 59
all 143
imp 144 79
imp 144 8
imp 146 93
imp 147 8
imp 145 148
imp 149 8
imp 47 150
imp 138 151
all 152
all 153
s 38
+ 155 2
v n6
s 157
* 158 4
s 159
= 156 160
imp 161 8
all 162
imp 163 8
* 2 160
+ 165 38
= 12 166
imp 167 8
all 168
imp 169 8
imp 170 8
imp 164 171
imp 172 8
imp 173 8
imp 154 174
imp 175 8
imp 176 8
imp 21 177
imp 178 8
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
* 24 134
= 23 186
imp 187 8
all 188
imp 189 8
* 49 24
= 48 191
imp 192 8
all 193
imp 194 8
imp 195 59
all 196
imp 197 79
imp 197 8
imp 199 93
imp 200 8
imp 198 201
imp 202 8
imp 47 203
imp 190 204
all 205
all 206
s 31
+ 208 2
* 105 157
s 210
* 211 4
s 212
= 209 213
imp 214 8
all 215
imp 216 8
* 2 213
+ 218 31
= 12 219
imp 220 8
all 221
imp 222 8
imp 223 8
imp 217 224
imp 225 8
imp 226 8
imp 207 227
imp 228 8
imp 229 8
imp 21 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 235 8
all 236
imp 237 8
* 31 12
+ 239 2
= 240 4
imp 241 8
all 242
imp 243 8
imp 238 244
imp 185 245
imp 133 246
all 247
all 248
all 249
all 250
all 251"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
= 7 69
imp 549 89
all 550
imp 551 89
imp 207 552
imp 521 553
all 554
all 555
* 51 5
s 557
= 298 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 0
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
= 184 0
imp 572 89
all 573
imp 574 89
* 183 127
s 576
= 7 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 5
= 142 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
v n6
= 59 591
imp 592 89
all 593
imp 594 89
imp 510 259
imp 595 596
all 597
s 6
+ 599 1
s 183
* 601 127
s 602
= 600 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 6
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 598 616
imp 598 89
= 7 603
imp 619 89
all 620
imp 621 89
+ 608 5
= 142 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 618 630
imp 631 89
imp 617 632
imp 633 89
imp 590 634
imp 575 635
all 636
all 637
imp 571 89
imp 638 639
imp 640 89
imp 641 89
imp 571 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 298 6
imp 652 89
all 653
imp 654 89
all 655
= 298 69
imp 657 89
all 658
imp 659 89
imp 302 660
imp 443 661
all 662
all 663
= 330 69
imp 665 89
all 666
imp 667 89
imp 334 668
all 669
all 670
all 671
= 8 127
imp 673 89
all 674
imp 675 89
imp 676 258
imp 302 677
all 678
imp 136 89
imp 679 680
imp 681 89
imp 682 89
imp 302 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
= 7 394
imp 691 89
all 692
imp 693 89
* 394 1
+ 695 5
= 696 17
imp 697 89
all 698
imp 699 89
imp 700 89
imp 694 701
imp 702 89
imp 703 89
all 704
imp 705 89
all 706
all 707
* 577 1
+ 709 5
= 710 142
imp 711 89
all 712
imp 713 89
imp 714 89
imp 581 715
imp 716 89
imp 717 590
all 718
all 719
all 720
all 721
imp 590 89
all 723
imp 724 89
all 725
all 726
all 727
imp 302 212
all 729
* 5 365
s 731
= 58 732
imp 733 89
all 734
imp 735 89
imp 302 736
all 737
* 127 17
* 739 59
* 163 70
= 740 741
all 742
all 743
all 744
all 745
= 298 142
imp 747 89
all 748
imp 749 89
= 8 142
imp 751 89
all 752
imp 753 89
v n5
= 59 755
imp 756 89
all 757
imp 758 89
imp 754 759
imp 302 760
all 761
= 25 127
imp 763 89
all 764
imp 765 89
* 183 755
s 767
* 768 5
* 394 755
s 770
* 771 1
s 772
= 769 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 317 780
imp 766 781
imp 762 782
imp 750 783
all 784
all 785
all 786
all 787
s 70
* 5 789
+ 790 1
* 17 791
s 792
s 69
* 794 789
= 793 795
all 796
all 797
all 798
imp 219 510
imp 302 800
all 801
= 7 127
imp 803 89
all 804
imp 805 89
* 6 142
s 807
* 808 1
* 394 142
s 810
* 811 17
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 806 817
all 818
imp 819 89
all 820
imp 821 89
imp 802 822
imp 443 823
all 824
all 825
s 695
+ 739 5
* 827 828
+ 17 829
* 1 828
+ 831 17
* 832 394
+ 833 5
= 830 834
all 835
all 836
all 837
all 838
= 184 811
imp 840 89
all 841
imp 842 89
* 1 811
+ 844 17
= 755 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
* 811 1
= 853 5
imp 854 89
all 855
imp 856 89
+ 755 5
= 858 845
imp 859 89
all 860
imp 861 89
imp 862 89
imp 843 863
imp 864 89
imp 857 865
imp 852 866
all 867
all 868
all 869
all 870
all 871
= 298 127
imp 873 89
all 874
imp 875 89
= 59 142
imp 877 89
all 878
imp 879 89
imp 676 880
imp 302 881
all 882
= 5 845
imp 884 89
all 885
imp 886 89
imp 887 89
imp 843 888
imp 889 89
= 184 755
imp 891 89
all 892
imp 893 89
* 183 591
s 895
= 7 896
imp 897 89
all 898
imp 899 89
v n7
* 1 896
+ 902 5
= 901 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 900 908
imp 909 89
= 127 903
imp 911 89
all 912
imp 913 89
imp 914 89
imp 900 915
imp 916 89
imp 910 917
imp 894 918
all 919
all 920
imp 921 89
imp 890 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 676 927
imp 883 928
imp 876 929
all 930
all 931
all 932
all 933
imp 590 754
all 935
all 936
all 937
all 938
s 755
= 435 940
imp 941 89
all 942
imp 943 89
* 434 5
+ 945 127
= 946 755
* 434 1
+ 948 17
= 949 755
imp 950 219
imp 947 951
imp 944 952
all 953
all 954
all 955
all 956
all 957
all 958
= 184 394
imp 960 89
all 961
imp 962 89
+ 695 17
= 964 142
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
= 696 142
imp 972 89
all 973
imp 974 89
imp 975 89
imp 694 976
imp 977 89
imp 978 119
imp 971 979
all 980
all 981
all 982
all 983
imp 590 717
all 985
all 986
all 987
all 988
= 7 811
imp 990 89
all 991
imp 992 89
+ 844 5
= 755 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 119
imp 852 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 143 5
imp 1009 89
all 1010
imp 1011 89
* 183 142
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 910 1027
imp 894 1028
all 1029
all 1030
imp 1031 89
all 1032
imp 1033 89
imp 1012 1034
imp 679 1035
imp 302 1036
all 1037
all 1038
all 1039
all 1040
s 945
= 480 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 127
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
= 184 591
imp 1056 89
all 1057
imp 1058 89
* 183 901
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
v n8
* 1 1061
+ 1067 5
= 1066 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1065 1073
imp 1074 89
imp 1075 590
imp 1059 1076
all 1077
all 1078
imp 1079 89
imp 1055 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
all 1088
all 1089
all 1090
all 1091
* 183 1066
s 1093
= 7 1094
imp 1095 89
all 1096
imp 1097 89
v n9
* 1 1094
+ 1100 5
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1098 1106
imp 1107 89
imp 1108 910
imp 894 1109
all 1110
all 1111
= 184 127
imp 1113 89
all 1114
imp 1115 89
= 755 1020
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1018 1121
imp 1122 89
imp 1123 910
imp 1116 1124
imp 1112 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
= 59 1066
imp 1134 89
all 1135
imp 1136 89
imp 1137 596
all 1138
imp 1139 616
imp 1139 89
imp 1141 630
imp 1142 89
imp 1140 1143
imp 1144 89
imp 590 1145
imp 1059 1146
all 1147
all 1148
imp 1055 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 571 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 880 596
all 1162
imp 1163 89
s 591
= 184 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 1146
all 1170
all 1171
s 434
* 1173 5
s 1174
= 480 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1172 1189
imp 1190 89
imp 1191 89
imp 571 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1164 1200
imp 1161 1201
all 1202
all 1203
all 1204
= 400 1175
imp 1206 89
all 1207
imp 1208 89
+ 1180 394
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1172 1218
imp 1219 89
imp 1220 89
imp 571 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1163 1229
imp 1161 1230
all 1231
all 1232
all 1233
imp 1161 89
all 1235
imp 1236 89
all 1237
all 1238
= 59 901
imp 1240 89
all 1241
imp 1242 89
imp 1243 596
all 1244
imp 1245 616
imp 1245 89
imp 1247 630
imp 1248 89
imp 1246 1249
imp 1250 89
imp 590 1251
imp 575 1252
all 1253
all 1254
= 480 558
imp 1256 89
all 1257
imp 1258 89
+ 563 127
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1255 1268
imp 1269 89
imp 1270 89
imp 571 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 206
all 1280
all 1281
= 184 901
imp 1283 89
all 1284
imp 1285 89
= 59 1099
imp 1287 89
all 1288
imp 1289 89
imp 1290 596
all 1291
imp 1292 616
imp 1292 89
imp 1294 630
imp 1295 89
imp 1293 1296
imp 1297 89
imp 590 1298
imp 1286 1299
all 1300
all 1301
* 940 5
s 1303
= 480 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 127
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1302 1318
imp 1319 89
imp 1320 89
imp 571 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 880 259
imp 759 1330
all 1331
imp 1332 209
imp 1332 89
imp 1334 119
imp 1335 89
imp 1333 1336
imp 1337 89
imp 1338 89
imp 1329 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1200 1344
all 1345
all 1346
all 1347
= 435 1304
imp 1349 89
all 1350
imp 1351 89
+ 1309 142
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1302 1361
imp 1362 89
imp 1363 89
imp 571 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1329 119
imp 1372 1373
all 1374
all 1375
all 1376
all 1377
s 901
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 1299
all 1384
all 1385
s 940
* 1387 5
s 1388
= 480 1389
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
imp 571 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 1 6
imp 1332 1415
imp 1334 261
imp 1417 89
imp 1416 1418
imp 1419 89
imp 1414 1420
imp 1372 1421
all 1422
all 1423
all 1424
all 1425
imp 258 259
imp 510 1427
all 1428
imp 880 1427
all 1430
imp 1429 1431
imp 334 1432
all 1433
all 1434
all 1435
imp 258 596
all 1437
imp 1429 1438
all 1439
all 1440
imp 231 89
all 1442
imp 1443 89
imp 1444 206
all 1445
imp 258 258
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
imp 806 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 302 1467
all 1468
all 1469
= 17 0
= 1 127
imp 1471 1472
+ 330 5
= 1474 142
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 806 1479
imp 1480 89
imp 876 1481
imp 1482 89
imp 1473 1483
imp 1484 89
imp 1461 1485
all 1486
all 1487
all 1488
all 1489
imp 292 515
+ 70 5
= 1492 127
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 317 1497
imp 1498 89
imp 443 1499
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
imp 510 258
imp 880 1509
all 1510
imp 1511 89
imp 258 1512
imp 1513 89
imp 1514 89
imp 510 1515
imp 1516 89
imp 880 258
imp 510 1518
all 1519
imp 1520 89
imp 510 1521
imp 1522 89
imp 1523 89
imp 258 1524
imp 1525 89
imp 1517 1526
all 1527
all 1528
all 1529
= 330 18
imp 1531 89
all 1532
imp 1533 89
imp 1534 338
imp 334 1535
all 1536
all 1537
all 1538
imp 1534 334
imp 338 1540
all 1541
all 1542
all 1543
+ 17 163
+ 0 330
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 291
all 1554
all 1555
* 755 5
+ 142 1557
* 755 1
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
imp 291 1553
all 1624
all 1625
imp 759 258
imp 880 1627
all 1628
imp 1629 89
imp 880 1630
imp 1631 89
imp 1632 89
imp 510 1633
imp 1634 89
imp 510 1627
all 1636
imp 1637 89
imp 880 1638
imp 1639 89
imp 1640 89
imp 258 1641
imp 1642 89
imp 1635 1643
imp 1567 1644
all 1645
all 1646
all 1647
all 1648
imp 1471 292
= 7 142
imp 1651 89
all 1652
imp 1653 89
+ 739 1
= 1655 142
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 876 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1461 1666
all 1667
all 1668
all 1669
all 1670
imp 292 206
imp 443 1464
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
all 1679
all 1680
= 480 755
imp 1682 89
all 1683
imp 1684 89
* 142 127
+ 1686 17
= 1687 755
imp 1688 89
imp 1685 1689
imp 1690 89
= 7 755
imp 1692 89
all 1693
imp 1694 89
+ 1590 1
= 1696 755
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
imp 876 1715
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
+ 142 330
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
imp 750 1753
imp 1754 89
imp 1741 1755
imp 1756 89
imp 759 1518
all 1758
imp 1759 89
imp 510 1760
imp 1761 89
imp 1762 89
imp 880 1763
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
imp 766 1774
all 1775
all 1776
all 1777
all 1774
all 1779
* 739 1
= 1781 163
imp 1782 89
all 1783
imp 1784 89
imp 291 1785
all 1786
all 1787
all 1788
imp 1471 89
imp 1785 291
imp 1790 1791
all 1792
all 1793
all 1794
= 330 755
imp 1796 89
all 1797
imp 1798 89
= 330 142
imp 1800 89
all 1801
imp 1802 89
imp 759 880
imp 595 1804
all 1805
imp 1806 89
imp 1803 1807
imp 1808 89
imp 1809 89
imp 1799 1810
imp 1811 89
* 17 755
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
imp 119 291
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
imp 258 1846
imp 510 1847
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
= 59 739
imp 1859 89
all 1860
imp 1861 89
imp 1862 510
imp 510 1862
imp 1864 89
imp 1863 1865
imp 1866 89
imp 1438 1867
all 1868
all 1869
all 1870
imp 258 1330
all 1872
imp 1862 258
imp 258 1862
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
= 250 127
imp 1900 89
all 1901
imp 1902 89
imp 260 1472
imp 880 1904
all 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 334 89
* 1099 901
= 184 1911
imp 1912 89
all 1913
imp 1914 89
v n10
* 1916 1099
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 596
all 1922
imp 1923 616
imp 1923 89
imp 1925 630
imp 1926 89
imp 1924 1927
imp 1928 89
imp 590 1929
imp 1915 1930
all 1931
all 1932
* 901 755
s 1934
* 1935 5
s 1936
= 435 1937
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
imp 571 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1915 1299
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
imp 571 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1329 1992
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
= 435 2007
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
imp 571 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2001 1299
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
imp 571 2051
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
imp 759 596
all 2070
= 184 1066
imp 2072 89
all 2073
imp 2074 89
v n11
* 2076 1916
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 596
all 2082
imp 2083 616
imp 2083 89
imp 2085 630
imp 2086 89
imp 2084 2087
imp 2088 89
imp 590 2089
imp 2075 2090
all 2091
all 2092
* 1165 5
s 2094
= 435 2095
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
imp 571 2112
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
imp 2124 596
all 2125
imp 2126 616
imp 2126 89
imp 2128 630
imp 2129 89
imp 2127 2130
imp 2131 89
imp 590 2132
imp 1286 2133
all 2134
all 2135
imp 2136 1318
imp 2137 89
imp 2138 89
imp 571 2139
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
imp 571 2166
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
s 1066
= 184 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 2090
all 2184
all 2185
s 1165
* 2187 5
s 2188
= 435 2189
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
imp 571 2206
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
imp 571 2233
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
* 1916 1066
+ 2252 1379
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2090
all 2258
all 2259
* 1066 591
+ 2261 940
s 2262
* 2263 5
s 2264
= 435 2265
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
imp 571 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 480 2189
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
imp 571 2306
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
imp 571 2333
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
imp 291 89
all 1996
imp 2354 2355
imp 521 2356
all 2357
all 2358
imp 338 1534
imp 334 2360
all 2361
all 2362
all 2363
+ 127 17
= 59 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 259
imp 510 2370
all 2371
imp 2372 1429
imp 1429 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
imp 1059 1252
all 2380
all 2381
imp 2382 1150
imp 2383 89
imp 2384 89
imp 571 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1059 1299
all 2394
all 2395
imp 2396 1150
imp 2397 89
imp 2398 89
imp 571 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 1066 591
= 184 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 1299
all 2413
all 2414
+ 755 127
s 2416
+ 2417 1
+ 591 142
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
imp 571 2439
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
* 755 901
= 184 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 1146
all 2459
all 2460
* 127 142
s 2462
+ 2463 1
* 127 755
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
imp 571 2485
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
= 250 142
imp 2498 89
all 2499
imp 2500 89
= 1 142
imp 260 2502
imp 759 2503
all 2504
imp 2505 89
imp 2501 2506
imp 2507 89
imp 1617 89
imp 1286 1146
all 2510
all 2511
imp 2512 1361
imp 2513 89
imp 2514 89
imp 571 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 1066 901
= 184 2524
imp 2525 89
all 2526
imp 2527 89
* 1099 1066
= 59 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 596
all 2534
imp 2535 616
imp 2535 89
imp 2537 630
imp 2538 89
imp 2536 2539
imp 2540 89
imp 590 2541
imp 2528 2542
all 2543
all 2544
* 591 755
s 2546
* 2547 5
s 2548
= 480 2549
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
imp 571 2566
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
imp 571 2600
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
imp 1059 2542
all 2617
all 2618
imp 2619 1150
imp 2620 89
imp 2621 89
imp 571 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 1161 2630
all 2631
all 2632
imp 291 2633
all 2634
all 2635
imp 258 119
imp 291 2637
all 2638
all 2639
imp 1846 259
all 2641
imp 1846 1427
all 2643
imp 89 89
imp 2644 2645
imp 2645 2644
imp 2647 89
imp 2646 2648
imp 2649 89
all 2650
= 184 51
imp 2652 89
all 2653
imp 2654 89
imp 1846 596
all 2656
imp 2657 616
imp 2657 89
imp 2659 630
imp 2660 89
imp 2658 2661
imp 2662 89
imp 590 2663
imp 2655 2664
all 2665
all 2666
* 249 5
s 2668
= 480 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 127
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
imp 2682 89
imp 2667 2683
imp 2684 89
imp 2685 89
imp 571 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 259
all 2695
imp 102 596
all 2697
imp 2698 616
imp 2698 89
imp 2700 630
imp 2701 89
imp 2699 2702
imp 2703 89
imp 590 2704
imp 575 2705
all 2706
all 2707
imp 2708 1268
imp 2709 89
imp 2710 89
imp 571 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 206
all 2720
= 184 1099
imp 2722 89
all 2723
imp 2724 89
imp 2725 2133
all 2726
all 2727
+ 940 1
* 1379 5
s 2730
= 2729 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 755
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
imp 2747 89
imp 571 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2075 1299
all 2757
all 2758
imp 2759 2109
imp 2760 89
imp 2761 89
imp 571 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 184 2529
imp 2771 89
all 2772
imp 2773 89
imp 2774 1930
all 2775
all 2776
* 901 591
s 2778
* 2779 5
s 2780
= 480 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 127
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2777 2795
imp 2796 89
imp 2797 89
imp 571 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 1655 5
imp 2807 89
all 2808
imp 2809 89
imp 2806 2810
imp 2770 2811
imp 2756 2812
all 2813
all 2814
all 2815
all 2816
imp 317 2817
all 2818
all 2819
= 7 6
imp 2821 89
all 2822
imp 2823 89
= 7 183
imp 2825 89
all 2826
imp 2827 89
imp 2828 2817
hyp
spec 2819 208 2830
spec 2829 1 2831
spec 107 208 2830
mp 2824 2832 2833
gen 2834
intro 2835
all 2829
imp 2819 2837
all 2838
= 7 0
imp 2840 89
all 2841
imp 2842 89
imp 2843 2817
all 2844
ind 2819
spec 196 1 2830
imp 112 201
imp 575 2848
= 480 17
imp 2850 89
all 2851
imp 2852 89
= 480 5
imp 2854 89
all 2855
imp 2856 89
imp 123 2857
imp 2853 2858
all 2859
spec 140 208 2830
spec 2860 0 2861
spec 2849 1 2862
mp 2843 2863 2830
spec 112 1 2830
mp 112 2864 2865
mp 195 2847 2866
intro 2867
dne 2868
intro 2869
gen 2870
mp 2845 2846 2871
spec 547 1 2830
mp 260 2873 2830
= 184 1916
imp 2875 89
all 2876
imp 2877 89
= 59 2076
imp 2879 89
all 2880
imp 2881 89
imp 2882 596
all 2883
imp 2884 616
imp 2884 89
imp 2886 630
imp 2887 89
imp 2885 2888
imp 2889 89
imp 590 2890
imp 2878 2891
all 2892
all 2893
* 2179 5
s 2895
= 2729 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 755
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 89
imp 2894 2910
imp 2911 89
imp 2912 89
imp 571 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
= 184 2252
imp 2922 89
all 2923
imp 2924 89
* 2076 1099
= 59 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 596
all 2931
imp 2932 616
imp 2932 89
imp 2934 630
imp 2935 89
imp 2933 2936
imp 2937 89
imp 590 2938
imp 2925 2939
all 2940
all 2941
s 2261
* 2943 5
s 2944
= 480 2945
imp 2946 89
all 2947
imp 2948 89
* 1 2945
+ 2950 127
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2949 2956
imp 2957 89
imp 2958 89
imp 2942 2959
imp 2960 89
imp 2961 89
imp 571 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 2810
imp 2770 2971
imp 2921 2972
all 2973
all 2974
all 2975
all 2976
= 184 2076
imp 2978 89
all 2979
imp 2980 89
v n12
= 59 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 596
all 2987
imp 2988 616
imp 2988 89
imp 2990 630
imp 2991 89
imp 2989 2992
imp 2993 89
imp 590 2994
imp 2981 2995
all 2996
all 2997
s 1099
* 2999 5
s 3000
= 2729 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 755
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
imp 3014 89
imp 2998 3015
imp 3016 89
imp 3017 89
imp 571 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
* 2076 1066
= 184 3027
imp 3028 89
all 3029
imp 3030 89
* 2982 1099
= 59 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 596
all 3037
imp 3038 616
imp 3038 89
imp 3040 630
imp 3041 89
imp 3039 3042
imp 3043 89
imp 590 3044
imp 3031 3045
all 3046
all 3047
* 1099 591
s 3049
* 3050 5
s 3051
= 480 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 127
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3065 89
imp 3048 3066
imp 3067 89
imp 3068 89
imp 571 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 2810
imp 2770 3078
imp 3026 3079
all 3080
all 3081
all 3082
all 3083
= 480 2896
imp 3085 89
all 3086
imp 3087 89
+ 2901 127
= 17 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 3096 89
imp 2894 3097
imp 3098 89
imp 3099 89
imp 571 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 1059 2995
all 3111
all 3112
imp 3113 1150
imp 3114 89
imp 3115 89
imp 571 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
spec 1238 142 2830
spec 3127 142 3128
+ 1686 1
= 3130 17
imp 3131 89
all 3132
imp 3133 89
= 184 2077
imp 3135 89
all 3136
imp 3137 89
* 2982 2076
= 59 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 596
all 3144
imp 3145 616
imp 3145 89
imp 3147 630
imp 3148 89
imp 3146 3149
imp 3150 89
imp 590 3151
imp 3138 3152
all 3153
all 3154
s 2529
* 3156 5
s 3157
= 480 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3155 3172
imp 3173 89
imp 3174 89
imp 571 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
v n13
* 3186 2982
= 59 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 596
all 3192
imp 3193 616
imp 3193 89
imp 3195 630
imp 3196 89
imp 3194 3197
imp 3198 89
imp 590 3199
imp 1059 3200
all 3201
all 3202
imp 3203 1150
imp 3204 89
imp 3205 89
imp 571 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
* 755 142
spec 1238 3218 2830
spec 3217 3218 3219
+ 3218 1
= 3221 127
imp 3222 89
all 3223
imp 3224 89
* 1066 1
= 3226 901
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
= 1066 208
imp 3232 89
all 3233
= 901 0
imp 3235 89
spec 213 901 2830
= 0 901
= 298 1066
imp 3239 89
all 3240
imp 3241 89
= 0 1
imp 3243 89
imp 302 3244
spec 204 0 2830
spec 3245 901 3246
= 250 1066
imp 3248 89
all 3249
imp 3250 89
= 298 249
imp 3252 89
all 3253
imp 3254 89
imp 254 302
imp 3255 3256
imp 123 302
imp 443 3258
all 3259
spec 140 51 2830
spec 3260 249 3261
spec 3257 901 3262
spec 117 51 2830
mp 3255 3263 3264
= 1 1066
imp 260 3266
imp 1290 3267
all 3268
imp 3269 89
imp 3251 3270
mp 3251 2830 2830
intro 3272
intro 3273
mp 3271 2830 3274
intro 3275
dne 3276
mp 3251 3265 3277
mp 3242 3247 3278
refl 901
law 3280
subst 3266 901 0 2830 3281
mp 3238 3279 3282
intro 3283
mp 3236 3237 3284
+ 2546 1
= 3286 142
imp 3287 89
all 3288
imp 3289 89
* 1099 1
= 3291 2524
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
* 5 2465
+ 3297 1
= 3298 142
imp 3299 89
all 3300
imp 3301 89
= 3286 3297
imp 3303 89
all 3304
imp 3305 89
+ 2778 1
* 142 591
* 17 3308
= 3307 3309
imp 3310 89
all 3311
imp 3312 89
+ 3309 1
= 3314 5
imp 3315 89
all 3316
imp 3317 89
= 3307 5
imp 3319 89
all 3320
imp 3321 89
imp 3318 3322
imp 3313 3323
+ 2524 1
= 3325 17
imp 3326 89
all 3327
imp 3328 89
= 3325 5
imp 3330 89
all 3331
imp 3332 89
imp 123 3333
imp 3329 3334
all 3335
* 1 1818
spec 140 3218 2830
spec 3336 3337 3338
spec 3324 127 3339
= 3218 3337
= 2546 1
imp 3342 3322
spec 125 3218 2830
spec 3343 3337 3344
* 1 755
= 3346 3297
* 1 17
= 1 591
= 184 3187
imp 3350 89
all 3351
imp 3352 89
v n14
* 3354 3186
= 59 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 596
all 3360
imp 3361 616
imp 3361 89
imp 3363 630
imp 3364 89
imp 3362 3365
imp 3366 89
imp 590 3367
imp 3353 3368
all 3369
all 3370
+ 2466 1
s 2077
* 3373 5
s 3374
= 3372 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 2465
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3388 89
imp 3371 3389
imp 3390 89
imp 3391 89
imp 571 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
+ 2179 1
= 3401 3375
imp 3402 89
all 3403
imp 3404 89
+ 3380 1066
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 3371 3414
imp 3415 89
imp 3416 89
imp 571 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 184 3355
imp 3426 89
all 3427
imp 3428 89
v n15
* 3430 3354
= 59 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 596
all 3436
imp 3437 616
imp 3437 89
imp 3439 630
imp 3440 89
imp 3438 3441
imp 3442 89
imp 590 3443
imp 3429 3444
all 3445
all 3446
+ 2999 1
s 3139
* 3449 5
s 3450
= 3448 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 1099
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3464 89
imp 3447 3465
imp 3466 89
imp 3467 89
imp 571 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 480 3451
imp 3477 89
all 3478
imp 3479 89
+ 3456 127
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 3447 3489
imp 3490 89
imp 3491 89
imp 571 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
= 591 1
imp 3500 3501
imp 3476 3502
= 184 3431
imp 3504 89
all 3505
imp 3506 89
v n16
* 3508 3430
= 59 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 596
all 3514
imp 3515 616
imp 3515 89
imp 3517 630
imp 3518 89
imp 3516 3519
imp 3520 89
imp 590 3521
imp 3507 3522
all 3523
all 3524
s 3187
* 3526 5
s 3527
= 435 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 142
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 3525 3542
imp 3543 89
imp 3544 89
imp 571 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 480 3528
imp 3554 89
all 3555
imp 3556 89
+ 3533 127
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3565 89
imp 3525 3566
imp 3567 89
imp 3568 89
imp 571 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 119
imp 3553 3578
all 3579
v n17
* 3581 3508
= 59 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 596
all 3587
imp 3588 616
imp 3588 89
imp 3590 630
imp 3591 89
imp 3589 3592
imp 3593 89
imp 590 3594
imp 1286 3595
all 3596
all 3597
imp 3598 1361
imp 3599 89
imp 3600 89
imp 571 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3598 1318
imp 3610 89
imp 3611 89
imp 571 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 119
imp 3609 3621
all 3622
all 3623
spec 1377 2524 2830
spec 3624 2524 3625
spec 3580 755 3626
spec 3503 3348 3627
mp 3425 3628 2830
= 208 1066
= 184 2982
imp 3631 89
all 3632
imp 3633 89
= 59 3186
imp 3635 89
all 3636
imp 3637 89
imp 3638 596
all 3639
imp 3640 616
imp 3640 89
imp 3642 630
imp 3643 89
imp 3641 3644
imp 3645 89
imp 590 3646
imp 3634 3647
all 3648
all 3649
s 1916
* 3651 5
s 3652
= 2729 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 755
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 571 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
= 3291 1066
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
= 250 1099
imp 3684 89
all 3685
imp 3686 89
= 1 1099
imp 260 3688
imp 2124 3689
all 3690
imp 3691 89
imp 3687 3692
imp 3693 89
= 250 1916
imp 3695 89
all 3696
imp 3697 89
= 1 1916
imp 260 3699
imp 2882 3700
all 3701
imp 3702 89
imp 3698 3703
imp 3704 89
* 1916 1
= 3706 1099
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
= 184 3186
imp 3712 89
all 3713
imp 3714 89
= 59 3354
imp 3716 89
all 3717
imp 3718 89
imp 3719 596
all 3720
imp 3721 616
imp 3721 89
imp 3723 630
imp 3724 89
imp 3722 3725
imp 3726 89
imp 590 3727
imp 3715 3728
all 3729
all 3730
+ 1165 1
s 2076
* 3733 5
s 3734
= 3732 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 591
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
imp 3748 89
imp 3731 3749
imp 3750 89
imp 3751 89
imp 571 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
= 208 1099
* 127 591
s 3762
+ 3763 1
= 3764 3451
imp 3765 89
all 3766
imp 3767 89
+ 3456 3762
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 3447 3777
imp 3778 89
imp 3779 89
imp 571 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3761 3788
imp 3760 3789
imp 3711 3790
imp 3705 3791
= 250 2076
imp 3793 89
all 3794
imp 3795 89
= 1 2076
imp 260 3797
imp 2986 3798
all 3799
imp 3800 89
imp 3796 3801
imp 3802 89
* 2076 1
= 3804 1916
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
= 184 3354
imp 3810 89
all 3811
imp 3812 89
= 59 3430
imp 3814 89
all 3815
imp 3816 89
imp 3817 596
all 3818
imp 3819 616
imp 3819 89
imp 3821 630
imp 3822 89
imp 3820 3823
imp 3824 89
imp 590 3825
imp 3813 3826
all 3827
all 3828
s 2982
* 3830 5
s 3831
= 435 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 142
= 17 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
imp 3845 89
imp 3829 3846
imp 3847 89
imp 3848 89
imp 571 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
= 208 1916
= 2464 3528
imp 3859 89
all 3860
imp 3861 89
+ 3533 2462
= 17 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 3525 3871
imp 3872 89
imp 3873 89
imp 571 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3858 3882
imp 3857 3883
imp 3809 3884
imp 3803 3885
all 3886
= 250 2982
imp 3888 89
all 3889
imp 3890 89
= 1 2982
imp 260 3892
imp 3638 3893
all 3894
imp 3895 89
imp 3891 3896
imp 3897 89
* 2982 1
= 3899 127
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
= 208 2076
* 3508 901
= 184 3906
imp 3907 89
all 3908
imp 3909 89
* 3581 1066
= 59 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 596
all 3916
imp 3917 616
imp 3917 89
imp 3919 630
imp 3920 89
imp 3918 3921
imp 3922 89
imp 590 3923
imp 3910 3924
all 3925
all 3926
* 3354 755
s 3928
* 3929 5
s 3930
= 2464 3931
imp 3932 89
all 3933
imp 3934 89
* 1 3931
+ 3936 2462
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3935 3942
imp 3943 89
imp 3944 89
imp 3927 3945
imp 3946 89
imp 3947 89
imp 571 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3905 3956
imp 2523 3957
imp 3904 3958
imp 3898 3959
all 3960
all 3961
spec 2615 1066 2830
spec 3962 901 3963
spec 3887 17 3964
spec 3792 1 3965
mp 3694 3966 2830
mp 3683 3967 2830
mp 3678 3968 2830
refl 1066
law 3970
subst 3688 1066 208 2830 3971
mp 3630 3969 3972
mp 3400 3629 3973
refl 755
law 3975
subst 3349 755 3348 3974 3976
* 5 127
* 3978 1
* 5 330
= 3979 3980
spec 86 1 2830
spec 85 17 3982
spec 3981 142 3983
subst 3347 3348 755 3977 3984
mp 3341 3345 3985
mp 3306 3340 3986
* 5 17
+ 3988 1
= 3989 142
imp 3990 89
all 3991
imp 3992 89
= 3298 3988
imp 3994 89
all 3995
imp 3996 89
= 3314 1823
imp 3998 89
all 3999
imp 4000 89
+ 1823 1
= 4002 5
imp 4003 89
all 4004
imp 4005 89
imp 4006 3318
imp 4001 4007
* 127 2454
+ 4009 1
= 4010 17
imp 4011 89
all 4012
imp 4013 89
= 4010 5
imp 4015 89
all 4016
imp 4017 89
imp 123 4018
imp 4014 4019
all 4020
spec 140 3337 2830
spec 4021 64 4022
spec 4008 127 4023
+ 2465 1
= 4025 17
imp 4026 89
all 4027
imp 4028 89
= 25 17
imp 4030 89
all 4031
imp 4032 89
+ 3308 1
= 4034 5
imp 4035 89
all 4036
imp 4037 89
= 3314 69
imp 4039 89
all 4040
imp 4041 89
imp 4038 4042
imp 4033 4043
= 128 127
imp 4045 89
all 4046
imp 4047 89
= 1655 163
imp 4049 89
all 4050
imp 4051 89
imp 123 4052
imp 4048 4053
all 4054
spec 172 1 2830
spec 171 1 4056
spec 4055 1818 4057
spec 4044 5 4058
spec 107 1 2830
mp 107 4059 4060
= 184 3139
imp 4062 89
all 4063
imp 4064 89
imp 4065 3200
all 4066
all 4067
s 1917
* 4069 5
s 4070
= 435 4071
imp 4072 89
all 4073
imp 4074 89
* 1 4071
+ 4076 142
= 17 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4075 4082
imp 4083 89
imp 4084 89
imp 4068 4085
imp 4086 89
imp 4087 89
imp 571 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
+ 1379 1
= 4097 3001
imp 4098 89
all 4099
imp 4100 89
+ 3006 901
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 2998 4110
imp 4111 89
imp 4112 89
imp 571 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
= 3401 3653
imp 4122 89
all 4123
imp 4124 89
+ 3658 1066
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
imp 4133 89
imp 3650 4134
imp 4135 89
imp 4136 89
imp 571 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 480 3375
imp 4146 89
all 4147
imp 4148 89
+ 3380 127
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 89
imp 3371 4158
imp 4159 89
imp 4160 89
imp 571 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 4038
imp 4145 4170
imp 3760 4171
= 4097 3832
imp 4173 89
all 4174
imp 4175 89
+ 3837 901
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 3829 4185
imp 4186 89
imp 4187 89
imp 571 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 435 3735
imp 4197 89
all 4198
imp 4199 89
+ 3740 142
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 3731 4209
imp 4210 89
imp 4211 89
imp 571 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
* 755 17
+ 4221 1
= 4222 5
imp 4223 89
all 4224
imp 4225 89
imp 3500 4226
imp 4220 4227
imp 4196 4228
all 4229
= 184 3430
imp 4231 89
all 4232
imp 4233 89
= 59 3508
imp 4235 89
all 4236
imp 4237 89
imp 4238 596
all 4239
imp 4240 616
imp 4240 89
imp 4242 630
imp 4243 89
imp 4241 4244
imp 4245 89
imp 590 4246
imp 4234 4247
all 4248
all 4249
s 3186
* 4251 5
s 4252
= 2729 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 755
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 89
imp 4250 4267
imp 4268 89
imp 4269 89
imp 571 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 3577 2810
imp 3857 4279
imp 4278 4280
all 4281
all 4282
= 184 3508
imp 4284 89
all 4285
imp 4286 89
= 59 3581
imp 4288 89
all 4289
imp 4290 89
imp 4291 596
all 4292
imp 4293 616
imp 4293 89
imp 4295 630
imp 4296 89
imp 4294 4297
imp 4298 89
imp 590 4299
imp 4287 4300
all 4301
all 4302
s 3354
* 4304 5
s 4305
= 2729 4306
imp 4307 89
all 4308
imp 4309 89
* 1 4306
+ 4311 755
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4310 4317
imp 4318 89
imp 4319 89
imp 4303 4320
imp 4321 89
imp 4322 89
imp 571 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
* 3508 1066
= 184 4332
imp 4333 89
all 4334
imp 4335 89
* 3581 1099
= 59 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 596
all 4342
imp 4343 616
imp 4343 89
imp 4345 630
imp 4346 89
imp 4344 4347
imp 4348 89
imp 590 4349
imp 4336 4350
all 4351
all 4352
* 3354 591
s 4354
* 4355 5
s 4356
= 480 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4373 89
imp 571 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 2810
imp 2770 4383
imp 4331 4384
all 4385
all 4386
all 4387
spec 4388 591 2830
spec 4283 17 4389
spec 4230 142 4390
spec 4172 5 4391
mp 3678 4392 2830
mp 4121 4393 2830
mp 4096 4394 2830
mp 4029 4061 4395
mp 3997 4024 4396
= 64 127
= 3988 1
imp 4399 4006
spec 125 64 2830
spec 4400 127 4401
* 3186 3139
= 184 4403
imp 4404 89
all 4405
imp 4406 89
* 3354 3187
= 59 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 596
all 4413
imp 4414 616
imp 4414 89
imp 4416 630
imp 4417 89
imp 4415 4418
imp 4419 89
imp 590 4420
imp 4407 4421
all 4422
all 4423
* 2076 1917
s 4425
* 4426 5
s 4427
= 3732 4428
imp 4429 89
all 4430
imp 4431 89
* 1 4428
+ 4433 591
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4432 4439
imp 4440 89
imp 4441 89
imp 4424 4442
imp 4443 89
imp 4444 89
imp 571 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
= 2464 4428
imp 4454 89
all 4455
imp 4456 89
+ 4433 2462
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 4424 4466
imp 4467 89
imp 4468 89
imp 571 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
= 184 4408
imp 4478 89
all 4479
imp 4480 89
* 3430 3355
= 59 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 596
all 4487
imp 4488 616
imp 4488 89
imp 4490 630
imp 4491 89
imp 4489 4492
imp 4493 89
imp 590 4494
imp 4481 4495
all 4496
all 4497
* 142 755
s 4499
+ 4500 1
* 2982 2077
s 4502
* 4503 5
s 4504
= 4501 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 4499
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 89
imp 4498 4519
imp 4520 89
imp 4521 89
imp 571 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
= 480 4505
imp 4531 89
all 4532
imp 4533 89
+ 4510 127
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 4542 89
imp 4498 4543
imp 4544 89
imp 4545 89
imp 571 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 4399
imp 4530 4555
= 184 4482
imp 4557 89
all 4558
imp 4559 89
* 3508 3431
= 59 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 596
all 4566
imp 4567 616
imp 4567 89
imp 4569 630
imp 4570 89
imp 4568 4571
imp 4572 89
imp 590 4573
imp 4560 4574
all 4575
all 4576
s 4403
* 4578 5
s 4579
= 435 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 142
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 89
imp 4577 4594
imp 4595 89
imp 4596 89
imp 571 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
= 480 4580
imp 4606 89
all 4607
imp 4608 89
+ 4585 127
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4577 4618
imp 4619 89
imp 4620 89
imp 571 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 119
imp 4605 4630
all 4631
* 3581 3509
= 59 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 596
all 4638
imp 4639 616
imp 4639 89
imp 4641 630
imp 4642 89
imp 4640 4643
imp 4644 89
imp 590 4645
imp 1286 4646
all 4647
all 4648
imp 4649 1361
imp 4650 89
imp 4651 89
imp 571 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4649 1318
imp 4661 89
imp 4662 89
imp 571 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 119
imp 4660 4672
all 4673
all 4674
* 1066 2778
spec 1377 4676 2830
spec 4675 4676 4677
spec 4632 64 4678
spec 4556 127 4679
= 3706 2529
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
= 2729 3375
imp 4686 89
all 4687
imp 4688 89
+ 3380 755
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 3371 4698
imp 4699 89
imp 4700 89
imp 571 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
= 3372 4505
imp 4710 89
all 4711
imp 4712 89
+ 4510 2465
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 4498 4722
imp 4723 89
imp 4724 89
imp 571 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 3761 4733
imp 4709 4734
imp 4685 4735
imp 3705 4736
= 3804 1917
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
= 435 3451
imp 4743 89
all 4744
imp 4745 89
+ 3456 142
= 17 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 89
imp 3447 4755
imp 4756 89
imp 4757 89
imp 571 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
= 2464 4580
imp 4767 89
all 4768
imp 4769 89
+ 4585 2462
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
imp 4778 89
imp 4577 4779
imp 4780 89
imp 4781 89
imp 571 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 3858 4790
imp 4766 4791
imp 4742 4792
imp 3803 4793
all 4794
spec 3962 2778 3963
spec 4795 5 4796
spec 4737 1 4797
mp 3694 4798 2830
mp 3296 4799 2830
mp 4096 4800 2830
mp 3630 4801 3972
mp 4477 4680 4802
imp 894 635
all 4804
all 4805
* 394 5
s 4807
= 4097 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 901
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
imp 4821 89
imp 4806 4822
imp 4823 89
imp 4824 89
imp 571 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
* 2524 591
* 2529 901
= 4835 1
* 901 1066
* 591 4837
* 1099 2524
= 1 4839
= 4839 1
* 591 901
* 1066 4842
* 1099 4837
= 4844 1
* 591 2524
* 901 2529
* 901 1
= 4847 4848
* 1 1099
= 3291 4850
spec 66 1066 2830
spec 4851 901 4852
refl 4846
law 4854
subst 4849 2524 4837 4853 4855
* 591 1066
* 4857 901
* 901 1099
* 4859 1
* 901 3291
= 4860 4861
* 1066 5
* 4863 1
* 1066 59
= 4864 4865
all 4866
spec 86 591 2830
spec 4867 1066 4868
spec 4862 901 4869
* 2261 901
* 1911 1066
* 1 1066
= 4872 4873
spec 4851 591 4852
refl 4871
law 4876
subst 4874 2261 4857 4875 4877
= 1 4872
* 1911 1
* 1099 4848
= 4880 4881
* 1916 5
* 4883 1
* 1916 59
= 4884 4885
all 4886
spec 86 1066 2830
spec 4887 591 4888
spec 4882 901 4889
subst 4879 4871 4843 4890 4877
subst 4845 4871 4858 4878 4891
subst 4845 4858 4846 4870 4892
subst 4845 4846 4838 4856 4893
= 4839 3291
= 3226 4873
spec 66 901 2830
spec 4896 591 4897
refl 4676
law 4899
subst 4895 2778 4842 4898 4900
subst 4841 4843 4838 4894 4901
subst 4840 4676 4838 4902 4900
* 4837 591
* 1066 1099
* 4905 901
= 4906 1
* 901 4857
* 1066 4859
= 4909 1
* 4842 1066
* 4837 1
* 901 3226
= 4912 4913
spec 4867 901 4868
spec 4914 1066 4915
* 2778 1066
* 2524 1099
= 4918 4850
refl 4917
law 4920
subst 4919 2778 4842 4898 4921
= 1 4918
* 2524 1
* 1066 4848
= 4924 4925
* 1099 5
* 4927 1
* 1099 59
= 4928 4929
all 4930
spec 86 901 2830
spec 4931 591 4932
spec 4926 1066 4933
subst 4923 4917 4908 4934 4921
subst 4910 4917 4911 4922 4935
subst 4910 4911 4838 4916 4936
* 901 2261
* 1066 1911
= 4939 3226
refl 4938
law 4941
subst 4940 2261 4857 4875 4942
* 4905 1
* 1066 3291
= 4944 4945
spec 4931 1066 4932
spec 4946 591 4947
subst 4907 4938 4908 4943 4948
subst 4907 4908 4838 4937 4949
* 1 901
= 4835 4951
refl 4834
law 4953
subst 4952 2524 4837 4853 4954
subst 4836 4904 4838 4950 4955
subst 4836 4838 4676 4903 4956
subst 4833 4834 4676 4957 2830
mp 4453 4803 4958
mp 4398 4402 4959
mp 3993 4397 4960
mp 3302 3987 4961
mp 3290 2830 4962
intro 4963
* 1099 17
+ 4965 1
= 4966 142
imp 4967 89
all 4968
imp 4969 89
= 3298 4965
imp 4971 89
all 4972
imp 4973 89
* 1916 127
= 3314 4975
imp 4976 89
all 4977
imp 4978 89
+ 4975 1
= 4980 5
imp 4981 89
all 4982
imp 4983 89
imp 4984 3318
imp 4979 4985
spec 4021 4863 4022
spec 4986 127 4987
= 8 1099
imp 4989 89
all 4990
imp 4991 89
= 25 1916
imp 4993 89
all 4994
imp 4995 89
= 3314 4883
imp 4997 89
all 4998
imp 4999 89
imp 4038 5000
imp 4996 5001
= 128 2076
imp 5003 89
all 5004
imp 5005 89
* 2076 5
= 1655 5007
imp 5008 89
all 5009
imp 5010 89
imp 123 5011
imp 5006 5012
all 5013
spec 171 1066 4056
spec 5014 1818 5015
spec 5002 5 5016
= 7 1099
imp 5018 89
all 5019
imp 5020 89
= 25 183
imp 5022 89
all 5023
imp 5024 89
imp 201 123
imp 5025 5026
spec 140 1 2830
spec 139 208 5028
spec 5027 1066 5029
spec 117 1 2830
mp 117 5030 5031
= 6 1
imp 5033 201
spec 125 208 2830
spec 5034 1066 5035
mp 3630 5036 3972
mp 5021 5032 5037
mp 4992 5017 5038
mp 4029 5039 4395
mp 4974 4988 5040
= 4863 127
= 4965 1
imp 5043 4984
spec 125 4863 2830
spec 5044 127 5045
* 2076 142
s 5047
+ 5048 1
= 5049 4428
imp 5050 89
all 5051
imp 5052 89
+ 4433 5047
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 89
imp 4424 5062
imp 5063 89
imp 5064 89
imp 571 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
* 2982 755
s 5074
+ 5075 1
= 5076 4505
imp 5077 89
all 5078
imp 5079 89
+ 4510 5074
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
imp 5088 89
imp 4498 5089
imp 5090 89
imp 5091 89
imp 571 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 4554 5043
imp 5100 5101
spec 4632 4863 4678
spec 5102 127 5103
imp 4407 3200
all 5105
all 5106
imp 5107 5062
imp 5108 89
imp 5109 89
imp 571 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 4481 3368
all 5119
all 5120
imp 5121 4543
imp 5122 89
imp 5123 89
imp 571 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 4554
imp 1059 3444
all 5134
all 5135
imp 5136 1150
imp 5137 89
imp 5138 89
imp 571 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 1059 4574
all 5148
all 5149
imp 5150 1150
imp 5151 89
imp 5152 89
imp 571 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5147 5161
all 5162
= 3706 5
imp 5164 89
all 5165
imp 5166 89
imp 1059 3924
all 5168
all 5169
imp 5170 1150
imp 5171 89
imp 5172 89
imp 571 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 1161 5181
all 5182
all 5183
imp 5167 5184
spec 2635 1066 2830
spec 5185 2778 5186
mp 3295 5187 2830
spec 5163 4676 5188
spec 5133 4863 5189
* 755 3187
= 184 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 3368
all 5196
all 5197
* 127 2077
s 5199
* 5200 5
s 5201
= 3372 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 2465
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
imp 5215 89
imp 5198 5216
imp 5217 89
imp 5218 89
imp 571 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
* 755 3355
= 184 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 3444
all 5233
all 5234
* 127 3139
s 5236
* 5237 5
s 5238
= 2464 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 2462
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5235 5253
imp 5254 89
imp 5255 89
imp 571 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
all 5264
imp 4169 5265
spec 2496 2778 2830
spec 5266 5 5267
mp 4096 5268 2830
spec 5227 1066 5269
mp 5118 5190 5270
mp 5073 5104 5271
mp 4453 5272 4958
mp 5042 5046 5273
mp 4970 5041 5274
mp 3302 3987 5275
mp 3290 2830 5276
intro 5277
mp 3296 4964 5278
intro 5279
dne 5280
mp 3290 2830 5281
intro 5282
gen 5283
mp 3234 3285 5284
intro 5285
dne 5286
mp 3225 2830 5287
intro 5288
* 1066 1818
+ 5290 1
= 5291 127
imp 5292 89
all 5293
imp 5294 89
= 3221 5290
imp 5296 89
all 5297
imp 5298 89
* 1099 2465
= 3286 5300
imp 5301 89
all 5302
imp 5303 89
+ 5300 1
= 5305 5
imp 5306 89
all 5307
imp 5308 89
= 3286 5
imp 5310 89
all 5311
imp 5312 89
imp 5309 5313
imp 5304 5314
= 3307 17
imp 5316 89
all 5317
imp 5318 89
imp 123 3322
imp 5319 5320
all 5321
* 901 3978
spec 140 1686 2830
spec 5322 5323 5324
spec 5315 17 5325
= 1686 5323
= 3218 1
imp 5328 5313
spec 125 1686 2830
spec 5329 5323 5330
* 1 142
= 5332 5290
* 901 5
= 1 755
* 1916 142
s 5336
+ 5337 1
= 5338 4071
imp 5339 89
all 5340
imp 5341 89
+ 4076 5336
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 89
imp 4068 5351
imp 5352 89
imp 5353 89
imp 571 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
= 4097 4071
imp 5363 89
all 5364
imp 5365 89
+ 4076 901
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
imp 5374 89
imp 4068 5375
imp 5376 89
imp 5377 89
imp 571 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
= 755 1
imp 4169 5387
imp 3425 5388
imp 3500 119
imp 4766 5390
all 5391
imp 1286 3522
all 5393
all 5394
imp 5395 1361
imp 5396 89
imp 5397 89
imp 571 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5395 1318
imp 5407 89
imp 5408 89
imp 571 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 119
imp 5406 5418
all 5419
all 5420
spec 1377 2778 2830
spec 5421 2778 5422
spec 5392 142 5423
spec 5389 5334 5424
mp 5386 5425 2830
imp 4065 2995
all 5427
all 5428
imp 5429 5351
imp 5430 89
imp 5431 89
imp 571 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 3353 3647
all 5441
all 5442
imp 5443 4158
imp 5444 89
imp 5445 89
imp 571 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 4169
imp 1059 3728
all 5456
all 5457
imp 5458 1150
imp 5459 89
imp 5460 89
imp 571 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 5147
all 5470
= 3291 5
imp 5472 89
all 5473
imp 5474 89
= 59 4332
imp 5476 89
all 5477
imp 5478 89
imp 5479 596
all 5480
imp 5481 616
imp 5481 89
imp 5483 630
imp 5484 89
imp 5482 5485
imp 5486 89
imp 590 5487
imp 1059 5488
all 5489
all 5490
imp 5491 1150
imp 5492 89
imp 5493 89
imp 571 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 1161 5502
all 5503
all 5504
imp 5475 5505
spec 2635 901 2830
spec 5506 591 5507
mp 3230 5508 2830
spec 5471 2778 5509
spec 5455 5334 5510
* 755 2982
= 184 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 3647
all 5517
all 5518
* 127 1916
s 5520
* 5521 5
s 5522
= 3372 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 2465
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
imp 5536 89
imp 5519 5537
imp 5538 89
imp 5539 89
imp 571 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
= 435 3001
imp 5549 89
all 5550
imp 5551 89
+ 3006 142
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
imp 5560 89
imp 2998 5561
imp 5562 89
imp 5563 89
imp 571 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
= 480 3653
imp 5573 89
all 5574
imp 5575 89
+ 3658 127
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 3650 5585
imp 5586 89
imp 5587 89
imp 571 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
* 755 3186
= 184 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 3728
all 5602
all 5603
* 127 2076
s 5605
* 5606 5
s 5607
= 2464 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 2462
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5604 5622
imp 5623 89
imp 5624 89
imp 571 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
all 5633
imp 5596 5634
spec 2496 591 2830
spec 5635 5 5636
mp 5572 5637 2830
spec 5548 901 5638
mp 5440 5511 5639
mp 5362 5426 5640
refl 142
law 5642
subst 5335 142 5334 5641 5643
* 1066 17
* 5645 142
= 5646 1
* 127 901
* 5 5648
= 1 5290
= 5290 1
* 901 127
* 5 5652
* 1066 142
* 17 5654
= 5655 70
spec 4896 127 4897
refl 5653
law 5658
subst 5656 5652 5648 5657 5659
* 5 901
* 5661 127
* 17 1066
* 5663 1
* 17 3226
= 5664 5665
* 163 1
* 127 59
= 5667 5668
all 5669
spec 86 5 2830
spec 5670 901 5671
spec 5666 127 5672
* 5334 127
= 5646 5332
spec 4896 5 4897
refl 5674
law 5677
subst 5675 5334 5661 5676 5678
= 1 5646
* 5645 1
* 1066 70
= 5681 5682
spec 4931 5 4932
spec 5683 127 5684
subst 5680 5674 5323 5685 5678
subst 5651 5674 5662 5679 5686
subst 5651 5662 5653 5673 5687
subst 5651 5653 5649 5660 5688
refl 5323
law 5690
subst 5650 5323 5649 5689 5691
* 5663 142
= 5693 1
subst 5694 5653 5649 5660 5673
subst 5647 5662 5649 5695 5679
subst 5647 5649 5323 5692 5696
subst 5333 5334 142 5644 5697
mp 5327 5331 5698
mp 5299 5326 5699
+ 4863 1
= 5701 127
imp 5702 89
all 5703
imp 5704 89
= 5291 4863
imp 5706 89
all 5707
imp 5708 89
= 5305 4965
imp 5710 89
all 5711
imp 5712 89
= 4966 5
imp 5714 89
all 5715
imp 5716 89
imp 5717 5309
imp 5713 5718
* 1916 3308
+ 5720 1
= 5721 17
imp 5722 89
all 5723
imp 5724 89
= 5721 5
imp 5726 89
all 5727
imp 5728 89
imp 123 5729
imp 5725 5730
all 5731
spec 140 5323 2830
spec 5732 4848 5733
spec 5719 17 5734
+ 1818 1
= 5736 5
imp 5737 89
all 5738
imp 5739 89
+ 1066 1
= 5741 1066
imp 5742 89
all 5743
imp 5744 89
+ 1099 1
= 5746 1099
imp 5747 89
all 5748
imp 5749 89
= 4025 5
imp 5751 89
all 5752
imp 5753 89
= 5305 4927
imp 5755 89
all 5756
imp 5757 89
imp 5754 5758
imp 5750 5759
+ 1916 1
= 5761 1916
imp 5762 89
all 5763
imp 5764 89
* 1916 17
+ 5766 1
= 5767 4883
imp 5768 89
all 5769
imp 5770 89
imp 123 5771
imp 5765 5772
all 5773
+ 2076 1
= 5775 127
imp 5776 89
all 5777
imp 5778 89
* 2076 17
+ 5780 1
= 5781 163
imp 5782 89
all 5783
imp 5784 89
imp 123 5785
imp 5779 5786
all 5787
all 5788
spec 172 901 2830
spec 5789 901 5790
spec 5774 3978 5791
spec 5760 1 5792
spec 107 901 2830
mp 5745 5793 5794
= 3732 2896
imp 5796 89
all 5797
imp 5798 89
+ 2901 591
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
imp 5807 89
imp 2894 5808
imp 5809 89
imp 5810 89
imp 571 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
= 480 4071
imp 5820 89
all 5821
imp 5822 89
+ 4076 127
= 17 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5831 89
imp 4068 5832
imp 5833 89
imp 5834 89
imp 571 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 5754
imp 4121 5844
imp 3678 5845
= 435 3653
imp 5847 89
all 5848
imp 5849 89
+ 3658 142
= 17 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
imp 3650 5859
imp 5860 89
imp 5861 89
imp 571 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
= 162 5
imp 5871 89
all 5872
imp 5873 89
imp 4169 5874
imp 5870 5875
imp 3760 5876
all 5877
= 2729 3832
imp 5879 89
all 5880
imp 5881 89
+ 3837 755
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 89
imp 3829 5891
imp 5892 89
imp 5893 89
imp 571 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 3500 2810
imp 4220 5903
imp 5902 5904
all 5905
all 5906
* 3430 1066
= 184 5908
imp 5909 89
all 5910
imp 5911 89
* 3508 1099
= 59 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 596
all 5918
imp 5919 616
imp 5919 89
imp 5921 630
imp 5922 89
imp 5920 5923
imp 5924 89
imp 590 5925
imp 5912 5926
all 5927
all 5928
* 3186 591
s 5930
* 5931 5
s 5932
= 480 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 127
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5929 5947
imp 5948 89
imp 5949 89
imp 571 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 2810
imp 2770 5959
imp 4278 5960
all 5961
all 5962
all 5963
spec 5964 755 2830
spec 5907 5 5965
spec 5878 127 5966
spec 5846 1 5967
mp 5572 5968 2830
mp 5819 5969 2830
mp 3183 5970 2830
mp 5740 5795 5971
mp 5709 5735 5972
= 4848 17
= 4863 1
imp 5975 5717
spec 125 4848 2830
spec 5976 17 5977
= 184 4502
imp 5979 89
all 5980
imp 5981 89
= 59 4403
imp 5983 89
all 5984
imp 5985 89
imp 5986 596
all 5987
imp 5988 616
imp 5988 89
imp 5990 630
imp 5991 89
imp 5989 5992
imp 5993 89
imp 590 5994
imp 5982 5995
all 5996
all 5997
* 1916 2529
s 5999
* 6000 5
s 6001
= 2729 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 755
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 89
imp 5998 6016
imp 6017 89
imp 6018 89
imp 571 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
s 4975
+ 6028 1
= 6029 6002
imp 6030 89
all 6031
imp 6032 89
+ 6007 4975
= 17 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6033 6039
imp 6040 89
imp 6041 89
imp 5998 6042
imp 6043 89
imp 6044 89
imp 571 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
= 480 4428
imp 6054 89
all 6055
imp 6056 89
+ 4433 127
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 4424 6066
imp 6067 89
imp 6068 89
imp 571 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 5975
imp 5073 6078
= 435 4505
imp 6080 89
all 6081
imp 6082 89
+ 4510 142
= 17 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
imp 6091 89
imp 4498 6092
imp 6093 89
imp 6094 89
imp 571 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 4554 119
imp 6103 6104
all 6105
imp 1286 4574
all 6107
all 6108
imp 6109 1361
imp 6110 89
imp 6111 89
imp 571 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6109 1318
imp 6121 89
imp 6122 89
imp 571 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 119
imp 6120 6132
all 6133
all 6134
* 901 2546
spec 1377 6136 2830
spec 6135 6136 6137
spec 6106 4848 6138
spec 6079 17 6139
imp 5982 3152
all 6141
all 6142
imp 6143 6042
imp 6144 89
imp 6145 89
imp 571 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 5107 6066
imp 6155 89
imp 6156 89
imp 571 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 6077
imp 1059 3368
all 6167
all 6168
imp 6169 1150
imp 6170 89
imp 6171 89
imp 571 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 1059 4495
all 6181
all 6182
imp 6183 1150
imp 6184 89
imp 6185 89
imp 571 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6180 6194
all 6195
= 3226 2778
imp 6197 89
all 6198
imp 6199 89
spec 5506 2546 5507
= 3291 4863
imp 6202 89
all 6203
imp 6204 89
imp 3682 6205
= 3706 17
imp 6207 89
all 6208
imp 6209 89
= 3706 69
imp 6211 89
all 6212
imp 6213 89
imp 6210 6214
all 6215
spec 671 901 2830
spec 6216 591 6217
spec 6206 755 6218
mp 3230 6219 2830
mp 6200 6201 6220
spec 6196 6136 6221
spec 6166 4848 6222
* 755 3139
= 184 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 3200
all 6229
all 6230
* 127 1917
s 6232
* 6233 5
s 6234
= 2464 6235
imp 6236 89
all 6237
imp 6238 89
* 1 6235
+ 6240 2462
= 17 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6239 6246
imp 6247 89
imp 6248 89
imp 6231 6249
imp 6250 89
imp 6251 89
imp 571 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 2464 5202
imp 6261 89
all 6262
imp 6263 89
+ 5207 2462
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
imp 6272 89
imp 5198 6273
imp 6274 89
imp 6275 89
imp 571 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
all 6284
imp 5843 6285
spec 2496 2546 2830
spec 6286 1 6287
mp 3183 6288 2830
spec 6260 901 6289
mp 6154 6223 6290
mp 6053 6140 6291
= 3732 4808
imp 6293 89
all 6294
imp 6295 89
+ 4813 591
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 4806 6305
imp 6306 89
imp 6307 89
imp 571 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
* 2778 755
= 4834 1
* 755 4842
= 1 4676
= 4676 1
* 755 591
* 901 6322
= 4843 1
* 755 2778
* 591 1
= 4846 6326
refl 6325
law 6328
subst 6327 2778 4842 4898 6329
* 2454 591
* 4857 1
* 591 3226
= 6332 6333
* 5334 1
* 901 59
= 6335 6336
all 6337
spec 86 755 2830
spec 6338 901 6339
spec 6334 591 6340
* 1934 591
= 4871 4951
spec 4896 755 4897
refl 6342
law 6345
subst 6343 1934 2454 6344 6346
= 1 4871
* 2261 1
* 1066 6326
= 6349 6350
spec 4931 755 4932
spec 6351 591 6352
subst 6348 6342 6323 6353 6346
subst 6324 6342 6331 6347 6354
subst 6324 6331 6325 6341 6355
subst 6324 6325 6319 6330 6356
= 4676 3226
= 4848 4951
spec 66 591 2830
spec 6359 755 6360
refl 6136
law 6362
subst 6358 2546 6322 6361 6363
subst 6321 6323 6319 6357 6364
subst 6320 6136 6319 6365 6363
* 4842 755
= 4904 1
* 591 2454
= 4908 1
* 6322 901
* 4842 1
* 591 4848
= 6372 6373
spec 6338 591 6339
spec 6374 901 6375
* 2546 901
= 4917 4873
refl 6377
law 6379
subst 6378 2546 6322 6361 6380
= 1 4917
* 2778 1
* 901 6326
= 6383 6384
spec 4867 755 4868
spec 6385 901 6386
subst 6382 6377 6369 6387 6380
subst 6370 6377 6371 6381 6388
subst 6370 6371 6319 6376 6389
* 591 1934
= 4938 4848
refl 6391
law 6393
subst 6392 1934 2454 6344 6394
spec 4914 755 4915
subst 6368 6391 6369 6395 6396
subst 6368 6369 6319 6390 6397
* 1 591
= 4834 6399
refl 6317
law 6401
subst 6400 2778 4842 4898 6402
subst 6318 6367 6319 6398 6403
subst 6318 6319 6136 6366 6404
subst 6316 6317 6136 6405 2830
mp 6027 6292 6406
mp 5974 5978 6407
mp 5705 5973 6408
mp 5295 5700 6409
mp 3225 2830 6410
intro 6411
mp 3231 5289 6412
intro 6413
dne 6414
mp 3225 2830 6415
intro 6416
gen 6417
mp 3185 3220 6418
intro 6419
dne 6420
mp 3134 2830 6421
intro 6422
gen 6423
mp 3110 3129 6424
intro 6425
dne 6426
intro 6427
intro 6428
intro 6429
gen 6430
gen 6431
gen 6432
gen 6433
subst 2817 59 17 2830 6434
intro 6435
imp 1654 2817
spec 6437 1 2830
= 7 163
imp 6439 89
all 6440
imp 6441 89
imp 207 6442
imp 1909 6443
spec 555 5 2830
spec 6444 1 6445
mp 521 6446 2830
mp 207 6447 2830
subst 201 59 17 2830 6448
mp 806 6438 6449
mp 2817 6436 6450
intro 6451
spec 296 1 2830
spec 295 17 6453
= 64 17
spec 508 5 2830
= 1 69
= 70 3348
spec 66 5 2830
spec 6458 1 6459
refl 59
law 6461
subst 6457 59 64 6460 6462
subst 4399 59 17 2830 6463
mp 6455 6456 6464
intro 6465
mp 510 6454 6466
mp 1790 6467 2830
mp 207 6452 6468
mp 3084 2830 6469
intro 6470
gen 6471
mp 257 2830 6472
intro 6473
dne 6474
intro 6475
mp 258 2830 2830
intro 6477
intro 6478
mp 542 2830 6479
intro 6480
dne 6481
mp 258 6476 6482
intro 6483
mp 267 2830 2830
intro 6485
intro 6486
mp 542 2830 6487
intro 6488
dne 6489
mp 267 6484 6490
intro 6491
mp 543 6492 2830
mp 2977 2830 6493
intro 6494
gen 6495
mp 545 2874 6496
intro 6497
dne 6498
mp 2817 2830 6499
intro 6500
refl 1
law 6502
subst 261 1 51 2830 6503
= 69 1
= 739 1
= 3130 5
imp 6507 89
all 6508
imp 6509 89
imp 6506 6510
spec 125 69 2830
spec 6511 1 6512
= 480 2095
imp 6514 89
all 6515
imp 6516 89
+ 2100 127
= 17 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6517 6523
imp 6524 89
imp 6525 89
imp 2759 6526
imp 6527 89
imp 6528 89
imp 571 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
= 480 2731
imp 6538 89
all 6539
imp 6540 89
+ 2736 127
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 89
imp 2728 6550
imp 6551 89
imp 6552 89
imp 571 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 1702
imp 2756 6562
= 435 2896
imp 6564 89
all 6565
imp 6566 89
+ 2901 142
= 17 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
imp 6575 89
imp 2894 6576
imp 6577 89
imp 6578 89
imp 571 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 3108 119
imp 6587 6588
all 6589
imp 1286 2995
all 6591
all 6592
imp 6593 1361
imp 6594 89
imp 6595 89
imp 571 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6593 1318
imp 6605 89
imp 6606 89
imp 571 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 119
imp 6604 6616
all 6617
all 6618
spec 1377 127 2830
spec 6619 127 6620
spec 6590 5 6621
spec 6563 1 6622
mp 2770 6623 2830
= 435 4808
imp 6625 89
all 6626
imp 6627 89
+ 4813 142
= 17 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 6636 89
imp 4806 6637
imp 6638 89
imp 6639 89
imp 571 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
* 51 127
spec 56 127 2830
subst 6648 6649 127 6650 2830
mp 6537 6624 6651
= 3348 17
= 2729 2669
imp 6654 89
all 6655
imp 6656 89
+ 2674 755
= 17 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6657 6663
imp 6664 89
imp 6665 89
imp 2667 6666
imp 6667 89
imp 6668 89
imp 571 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
spec 2695 17 2830
mp 6677 6678 2830
refl 17
law 6680
subst 1472 17 51 6679 6681
spec 56 5 2830
subst 6653 51 17 6682 6683
subst 6506 5 1 6652 6684
mp 6505 6513 6685
intro 6686
intro 6687
intro 6688
gen 6689
gen 6690
gen 6691
gen 6692
subst 2817 51 1 6504 6693
mp 2817 2830 6694
intro 6695
mp 260 6501 6696
intro 6697
dne 6698
mp 2817 2830 6699
intro 6700
subst 261 1 0 2830 6503
imp 2708 639
imp 6703 89
imp 6704 89
imp 571 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 2719 3243
imp 6713 6714
= 435 558
imp 6716 89
all 6717
imp 6718 89
+ 563 142
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 2708 6728
imp 6729 89
imp 6730 89
imp 571 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 2719 119
imp 6739 6740
all 6741
imp 1286 2705
all 6743
all 6744
imp 6745 1361
imp 6746 89
imp 6747 89
imp 571 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6745 1318
imp 6757 89
imp 6758 89
imp 571 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 119
imp 6756 6768
all 6769
all 6770
spec 1377 0 2830
spec 6771 0 6772
spec 6742 0 6773
spec 6715 1 6774
spec 650 0 2830
mp 6713 6775 6776
* 0 127
spec 49 127 2830
subst 6648 6778 0 6779 2830
mp 2719 6777 6780
= 3348 0
= 2729 558
imp 6783 89
all 6784
imp 6785 89
+ 563 755
= 17 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6786 6792
imp 6793 89
imp 6794 89
imp 2708 6795
imp 6796 89
imp 6797 89
imp 571 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
spec 2720 17 2830
mp 6806 6807 2830
subst 1472 17 0 6808 6681
spec 49 5 2830
subst 6782 0 17 6809 6810
subst 6506 0 1 6781 6811
mp 6505 6513 6812
intro 6813
intro 6814
intro 6815
gen 6816
gen 6817
gen 6818
gen 6819
subst 2817 0 1 6702 6820
mp 2817 2830 6821
intro 6822
mp 207 6701 6823
intro 6824
dne 6825
intro 6826
imp 136 201
imp 1116 6828
spec 2860 5 2861
spec 6829 17 6830
mp 317 6831 2830
= 480 6
imp 6833 89
all 6834
imp 6835 89
imp 6836 136
spec 247 5 2830
spec 6837 17 6838
mp 963 6839 2830
mp 766 6832 6840
mp 806 6438 6841
intro 6842
gen 6843
mp 2819 6827 6844
intro 6845
gen 6846
intro 6847
gen 6848
mp 2839 2872 6849
mp 2820 2836 6850
intro 6851
spec 6742 1 6773
spec 6741 0 6853
mp 2719 6854 2830
mp 6713 6855 6776
intro 6856
gen 6857
mp 2721 6852 6858
intro 6859
= 250 2669
imp 6861 89
all 6862
imp 6863 89
+ 2674 51
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6872 89
imp 2667 6873
imp 6874 89
imp 6875 89
imp 571 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
= 435 2669
imp 6885 89
all 6886
imp 6887 89
+ 2674 142
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 89
imp 2667 6897
imp 6898 89
imp 6899 89
imp 571 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 2694 119
imp 6908 6909
all 6910
imp 1286 2664
all 6912
all 6913
imp 6914 1361
imp 6915 89
imp 6916 89
imp 571 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6914 1318
imp 6926 89
imp 6927 89
imp 571 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 119
imp 6925 6937
all 6938
all 6939
spec 1377 51 2830
spec 6940 51 6941
spec 6911 1 6942
spec 6910 51 6943
mp 2694 6944 2830
imp 102 259
imp 1846 6946
all 6947
imp 575 2664
all 6949
all 6950
imp 6951 639
imp 6952 89
imp 6953 89
imp 571 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6951 1268
imp 6963 89
imp 6964 89
imp 571 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
= 400 2669
imp 6974 89
all 6975
imp 6976 89
+ 2674 394
= 17 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6977 6983
imp 6984 89
imp 6985 89
imp 2667 6986
imp 6987 89
imp 6988 89
imp 571 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6948 6997
imp 6973 6998
imp 1059 2664
all 7000
all 7001
imp 7002 1150
imp 7003 89
imp 7004 89
imp 571 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 1169 2664
all 7014
all 7015
imp 7016 1218
imp 7017 89
imp 7018 89
imp 571 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 2657 7027
imp 7013 7028
all 7029
spec 1233 51 2830
spec 7030 0 7031
spec 6999 0 7032
spec 650 51 2830
mp 6962 7033 7034
imp 6948 2645
imp 2645 6948
imp 7037 89
imp 7036 7038
spec 2650 0 2830
mp 7037 2830 2830
intro 7041
intro 7042
mp 7039 7040 7043
intro 7044
dne 7045
intro 2830
mp 2645 7046 7047
mp 6948 7035 7048
mp 6884 6945 7049
intro 7050
gen 7051
mp 2696 6860 7052
intro 7053
intro 7047
mp 2646 2830 7055
spec 2641 1 2830
mp 1846 7057 2830
intro 7058
intro 7059
gen 7060
intro 7061
mp 2647 7056 7062
intro 7063
gen 7064
mp 2651 7054 7065
intro 7066
spec 2639 1 2830
spec 2638 51 7068
mp 1846 7069 2830
spec 97 1 2830
mp 97 7070 7071
intro 7072
gen 7073
mp 2642 7067 7074
intro 7075
imp 676 1702
imp 136 7077
spec 229 5 2830
spec 7078 1 7079
imp 207 136
imp 338 7081
spec 312 5 2830
spec 7082 1 7083
mp 291 7084 2830
mp 207 7085 2830
mp 123 7080 7086
spec 312 1 2830
spec 311 5 7088
mp 258 7089 2830
mp 293 7090 2830
mp 219 7087 7091
mp 119 2830 7092
intro 7093
refl 5
law 7095
subst 515 5 0 2830 7096
subst 119 0 5 7097 2830
intro 7098
= 48 17
imp 7100 89
all 7101
imp 7102 89
spec 286 5 2830
subst 510 1 0 2830 2830
mp 7103 7104 7105
mp 292 7099 7106
subst 261 1 5 7107 6503
mp 119 2830 7108
intro 7109
mp 207 7094 7110
intro 7111
dne 7112
mp 119 2830 7113
intro 7114
subst 1702 0 1 6702 2830
intro 7116
spec 286 1 2830
subst 258 5 0 2830 2830
mp 285 7118 7119
mp 206 7117 7120
mp 119 2830 7121
intro 7122
mp 293 7115 7123
intro 7124
dne 7125
intro 7126
intro 7127
gen 7128
gen 7129
mp 2640 7076 7130
intro 7131
imp 1169 2542
all 7133
all 7134
imp 7135 1189
imp 7136 89
imp 7137 89
imp 571 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 1200 7146
all 7147
imp 2632 7148
all 7149
= 59 2524
imp 7151 89
all 7152
imp 7153 89
imp 7154 596
all 7155
imp 7156 616
imp 7156 89
imp 7158 630
imp 7159 89
imp 7157 7160
imp 7161 89
imp 590 7162
imp 575 7163
all 7164
all 7165
imp 7166 1268
imp 7167 89
imp 7168 89
imp 571 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 1279 7177
all 7178
ind 2632
imp 575 2542
all 7181
all 7182
imp 7183 1268
imp 7184 89
imp 7185 89
imp 571 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 1255 639
imp 7195 89
imp 7196 89
imp 571 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 575 1146
all 7206
all 7207
imp 7208 639
imp 7209 89
imp 7210 89
imp 571 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7208 1268
imp 7220 89
imp 7221 89
imp 571 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 3243
imp 7219 7231
imp 575 1299
all 7233
all 7234
imp 7235 6728
imp 7236 89
imp 7237 89
imp 571 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7235 1268
imp 7247 89
imp 7248 89
imp 571 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 119
imp 7246 7258
all 7259
imp 2136 1361
imp 7261 89
imp 7262 89
imp 571 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 2147 119
imp 7271 7272
all 7273
all 7274
spec 1377 5 2830
spec 7275 0 7276
spec 7260 0 7277
spec 7232 1 7278
spec 650 5 2830
mp 7205 7279 7280
mp 1279 7281 2830
spec 650 69 2830
subst 7194 0 1 7282 7283
intro 7284
gen 7285
mp 7179 7180 7286
imp 1329 89
all 7288
imp 1059 2133
all 7290
all 7291
imp 7292 1150
imp 7293 89
imp 7294 89
imp 571 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
spec 1238 17 2830
spec 7306 5 7307
imp 1383 1930
all 7309
all 7310
= 435 1389
imp 7312 89
all 7313
imp 7314 89
+ 1394 142
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
imp 7311 7324
imp 7325 89
imp 7326 89
imp 571 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 1286 1930
all 7336
all 7337
imp 7338 1318
imp 7339 89
imp 7340 89
imp 571 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 2186 2303
imp 7350 89
imp 7351 89
imp 571 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 1386 7324
imp 7361 89
imp 7362 89
imp 571 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 2150 2109
imp 7372 89
imp 7373 89
imp 571 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 759 259
imp 595 7383
all 7384
imp 7385 1415
imp 7385 89
imp 7387 261
imp 7388 89
imp 7386 7389
imp 7390 89
imp 2314 7391
imp 7382 7392
imp 2725 2891
all 7394
all 7395
= 435 2731
imp 7397 89
all 7398
imp 7399 89
+ 2736 142
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 89
imp 7396 7409
imp 7410 89
imp 7411 89
imp 571 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
= 184 2999
imp 7421 89
all 7422
imp 7423 89
imp 7424 2891
all 7425
all 7426
s 1379
* 7428 5
s 7429
= 480 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 127
= 17 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
imp 7443 89
imp 7427 7444
imp 7445 89
imp 7446 89
imp 571 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 595 259
imp 1243 7456
all 7457
imp 7458 1415
imp 7458 89
imp 7460 261
imp 7461 89
imp 7459 7462
imp 7463 89
imp 7455 7464
imp 7420 7465
all 7466
imp 1383 2995
all 7468
all 7469
imp 7470 1403
imp 7471 89
imp 7472 89
imp 571 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 1137 1330
all 7482
imp 7483 1415
imp 7483 89
imp 7485 261
imp 7486 89
imp 7484 7487
imp 7488 89
imp 7481 7489
imp 6604 7490
all 7491
all 7492
spec 1425 127 2830
spec 7493 17 7494
spec 7467 1 7495
spec 7393 5 7496
mp 1329 7497 2830
mp 7371 7498 2830
mp 1335 2830 2830
intro 7500
intro 7501
mp 1337 7499 7502
intro 7503
dne 7504
mp 1334 7505 2830
subst 515 5 1 7506 7096
= 59 2546
imp 7508 89
all 7509
imp 7510 89
imp 7511 1330
all 7512
imp 7513 89
imp 2093 6526
imp 7515 89
imp 7516 89
imp 571 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
= 59 2778
imp 7526 89
all 7527
imp 7528 89
imp 7529 7383
all 7530
imp 7531 89
imp 7532 7360
imp 7525 7533
imp 1059 3152
all 7535
all 7536
imp 7537 1150
imp 7538 89
imp 7539 89
imp 571 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 1169 3152
all 7549
all 7550
imp 7551 1189
imp 7552 89
imp 7553 89
imp 571 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7158 7562
imp 7548 7563
all 7564
spec 1204 1686 2830
spec 7565 17 7566
spec 7534 1 7567
mp 7349 7568 2830
= 1592 3218
imp 7570 89
all 7571
imp 7572 89
= 1559 2546
imp 7574 89
all 7575
imp 7576 89
imp 7529 1427
all 7578
imp 595 1427
all 7580
imp 7579 7581
imp 7577 7582
= 6326 17
imp 7584 89
all 7585
imp 7586 89
imp 1243 1427
all 7588
imp 1429 7589
imp 7587 7590
all 7591
spec 1435 127 2830
spec 7592 1686 7593
spec 7583 17 7594
= 2462 1686
spec 7571 142 2830
= 1 3218
= 1559 3346
spec 66 142 2830
spec 7599 127 7600
refl 1686
law 7602
subst 7598 1686 2462 7601 7603
mp 7596 7597 7604
intro 7605
mp 7573 7595 7606
mp 7513 7607 2830
mp 1332 2830 7608
intro 7609
mp 7514 7569 7610
subst 7360 1 5 7507 7611
mp 7335 2830 7612
intro 7613
mp 1333 2830 2830
intro 7615
intro 7616
mp 1337 7499 7617
intro 7618
dne 7619
mp 1332 7620 2830
subst 515 5 208 7621 7096
= 400 2189
imp 7623 89
all 7624
imp 7625 89
+ 2194 394
= 17 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 89
imp 2186 7635
imp 7636 89
imp 7637 89
imp 571 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7531 7646
imp 7525 7647
imp 7551 1218
imp 7649 89
imp 7650 89
imp 571 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7156 7659
imp 7548 7660
all 7661
spec 1233 1686 2830
spec 7662 17 7663
spec 7648 1 7664
mp 7349 7665 2830
imp 595 1330
all 7667
imp 7668 1334
imp 7669 89
imp 7513 7670
imp 7670 7513
imp 7672 89
imp 7671 7673
imp 7581 89
imp 7589 7675
imp 7676 89
imp 7579 7677
imp 7677 7579
imp 7679 89
imp 7678 7680
imp 7681 89
* 1066 127
= 59 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 1427
all 7688
imp 1137 1427
all 7690
imp 7691 1889
imp 7692 89
imp 7689 7693
imp 7693 7689
imp 7695 89
imp 7694 7696
imp 7697 89
all 7698
spec 1898 142 2830
spec 7699 127 7700
spec 7682 17 7701
mp 7672 2830 2830
intro 7703
intro 7704
mp 7674 7702 7705
intro 7706
dne 7707
= 1559 142
imp 7709 89
all 7710
imp 7711 89
= 6326 755
imp 7713 89
all 7714
imp 7715 89
imp 7581 7589
imp 7716 7717
imp 5974 89
all 7719
imp 7720 89
imp 1429 7691
imp 7721 7722
all 7723
spec 1435 142 2830
spec 7724 127 7725
spec 7718 17 7726
mp 7712 7727 2830
mp 1332 7728 2830
mp 7668 2830 7729
mp 1332 7730 2830
intro 7731
mp 7670 7708 7732
mp 7513 7666 7733
subst 7360 208 5 7622 7734
mp 7335 2830 7735
intro 7736
mp 1334 7614 7737
intro 7738
dne 7739
intro 7740
imp 2150 6526
imp 7742 89
imp 7743 89
imp 571 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 7525
spec 7753 1 2830
mp 1329 7754 2830
mp 7349 7741 7755
mp 7335 2830 7756
intro 7757
gen 7758
mp 7289 7308 7759
intro 7760
dne 7761
intro 7762
gen 7763
intro 7764
gen 7765
mp 7150 7287 7766
intro 7767
gen 7768
gen 7769
mp 2636 7132 7770
intro 7771
imp 2806 89
all 7773
imp 1059 2090
all 7775
all 7776
imp 7777 1150
imp 7778 89
imp 7779 89
imp 571 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
spec 1238 739 2830
spec 7791 739 7792
= 4501 2781
imp 7794 89
all 7795
imp 7796 89
+ 2786 4499
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7797 7803
imp 7804 89
imp 7805 89
imp 2777 7806
imp 7807 89
imp 7808 89
imp 571 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
= 184 1917
imp 7818 89
all 7819
imp 7820 89
imp 7821 2090
all 7822
all 7823
s 2524
* 7825 5
s 7826
= 480 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 127
= 17 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
imp 7840 89
imp 7824 7841
imp 7842 89
imp 7843 89
imp 571 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
+ 3988 17
= 42 7853
= 8 4002
= 5 1823
imp 7855 7856
spec 40 1 2830
spec 39 3988 7858
spec 7857 17 7859
+ 5 127
= 7861 1
* 1 127
+ 1823 127
= 7863 7864
= 1 183
refl 6
law 7867
subst 7866 6 142 2830 7868
subst 5335 142 6 7869 5643
= 576 1
+ 51 5
* 7872 17
+ 51 17
* 7874 127
= 7875 1
+ 17 3988
+ 1 127
= 128 7878
spec 15 17 2830
spec 7879 3988 7880
* 51 17
+ 7882 3988
+ 6649 1823
+ 1 1823
= 7884 7885
spec 56 17 2830
refl 7883
law 7888
subst 7886 7882 17 7887 7889
* 7874 1
+ 55 70
= 7891 7892
* 7872 1
+ 55 59
= 7894 7895
all 7896
spec 80 51 2830
spec 7897 5 7898
spec 7893 17 7899
subst 7876 7883 7877 7890 7900
subst 7876 7877 7853 7881 7901
= 576 7863
= 183 1
+ 5 51
= 25 42
spec 15 5 2830
spec 7906 51 7907
+ 17 51
= 1 7909
= 7909 1
+ 5 0
s 7912
+ 17 0
s 7914
= 7915 208
add0 5
law 7917
refl 7913
law 7919
subst 7916 7912 5 7918 7920
addS 5 0
law 7922
subst 7911 7913 6 7921 7923
refl 7905
law 7925
subst 7910 7905 6 7924 7926
subst 7904 7905 7872 7908 7927
* 6 17
refl 7929
law 7930
subst 7903 6 7872 7928 7931
subst 7871 7873 7853 7902 7932
subst 7865 6 142 7870 7933
= 2729 2095
imp 7935 89
all 7936
imp 7937 89
+ 2100 755
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 89
imp 2759 7947
imp 7948 89
imp 7949 89
imp 571 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7712 89
= 250 755
imp 7960 89
all 7961
imp 7962 89
imp 260 5335
imp 595 7964
all 7965
imp 7966 89
imp 7963 7967
imp 7968 89
= 250 591
imp 7970 89
all 7971
imp 7972 89
imp 260 3349
imp 1243 7974
all 7975
imp 7976 89
imp 7973 7977
imp 7978 89
imp 7716 89
= 3732 2731
imp 7981 89
all 7982
imp 7983 89
+ 2736 591
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7984 7990
imp 7991 89
imp 7992 89
imp 2728 7993
imp 7994 89
imp 7995 89
imp 571 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
* 755 127
= 7878 8005
imp 7852 8006
imp 8004 8007
imp 7980 8008
imp 7979 8009
= 250 901
imp 8011 89
all 8012
imp 8013 89
= 1 901
imp 260 8015
imp 1137 8016
all 8017
imp 8018 89
imp 8014 8019
imp 8020 89
= 4848 591
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
* 591 5
= 13 8027
imp 3183 8028
imp 6587 8029
imp 8026 8030
imp 8021 8031
all 8032
imp 3271 89
= 3226 127
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
* 2982 901
= 184 8040
imp 8041 89
all 8042
imp 8043 89
* 3186 1066
= 59 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 596
all 8050
imp 8051 616
imp 8051 89
imp 8053 630
imp 8054 89
imp 8052 8055
imp 8056 89
imp 590 8057
imp 8044 8058
all 8059
all 8060
* 1916 755
s 8062
* 8063 5
s 8064
= 480 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 127
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
imp 8078 89
imp 8061 8079
imp 8080 89
imp 8081 89
imp 571 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 13 5334
imp 8090 8091
imp 2523 8092
imp 8039 8093
imp 8034 8094
all 8095
all 8096
spec 2582 142 2830
spec 8097 127 8098
spec 8033 17 8099
spec 8010 1 8100
mp 7969 8101 2830
mp 7959 8102 2830
mp 7958 8103 2830
mp 2806 8104 2830
subst 7862 161 7853 7934 8105
mp 7854 7860 8106
subst 7852 1 3988 8107 2830
mp 7817 2830 8108
intro 8109
gen 8110
mp 7774 7793 8111
intro 8112
dne 8113
intro 8114
intro 8115
intro 8116
intro 8117
gen 8118
gen 8119
gen 8120
gen 8121
mp 2616 7772 8122
intro 8123
imp 2528 1146
all 8125
all 8126
* 591 142
s 8128
+ 8129 1
= 8130 2549
imp 8131 89
all 8132
imp 8133 89
+ 2554 8128
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 89
imp 8127 8143
imp 8144 89
imp 8145 89
imp 571 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
+ 127 142
s 8155
+ 8156 1
= 8157 2549
imp 8158 89
all 8159
imp 8160 89
+ 2554 8155
= 17 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 89
imp 8127 8170
imp 8171 89
imp 8172 89
imp 571 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 2774 1299
all 8182
all 8183
+ 142 755
s 8185
+ 8186 1
= 8187 2781
imp 8188 89
all 8189
imp 8190 89
+ 2786 8185
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 89
imp 8184 8200
imp 8201 89
imp 8202 89
imp 571 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8184 2795
imp 8212 89
imp 8213 89
imp 571 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
+ 5 17
= 8223 1
imp 8222 8224
imp 8211 8225
imp 7821 2133
all 8227
all 8228
= 435 7827
imp 8230 89
all 8231
imp 8232 89
+ 7832 142
= 17 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
imp 8241 89
imp 8229 8242
imp 8243 89
imp 8244 89
imp 571 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8229 7841
imp 8254 89
imp 8255 89
imp 571 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 119
imp 8253 8265
all 8266
imp 1286 2891
all 8268
all 8269
imp 8270 1361
imp 8271 89
imp 8272 89
imp 571 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8270 1318
imp 8282 89
imp 8283 89
imp 571 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 119
imp 8281 8293
all 8294
all 8295
spec 1377 17 2830
spec 8296 739 8297
spec 8267 13 8298
spec 8226 163 8299
= 435 2781
imp 8301 89
all 8302
imp 8303 89
+ 2786 142
= 17 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8304 8310
imp 8311 89
imp 8312 89
imp 2777 8313
imp 8314 89
imp 8315 89
imp 571 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
= 1968 2781
imp 8325 89
all 8326
imp 8327 89
+ 2786 1966
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
imp 8336 89
imp 8184 8337
imp 8338 89
imp 8339 89
imp 571 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 6537 8348
imp 8324 8349
imp 7824 8242
imp 8351 89
imp 8352 89
imp 571 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
= 1968 7827
imp 8362 89
all 8363
imp 8364 89
+ 7832 1966
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
imp 8373 89
imp 8229 8374
imp 8375 89
imp 8376 89
imp 571 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 6561 8385
imp 8361 8386
all 8387
* 2076 901
= 184 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 3152
all 8394
all 8395
* 1099 755
s 8397
* 8398 5
s 8399
= 435 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 142
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 89
imp 8396 8414
imp 8415 89
imp 8416 89
imp 571 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8393 2891
all 8426
all 8427
= 1968 8400
imp 8429 89
all 8430
imp 8431 89
+ 8405 1966
= 17 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
imp 8440 89
imp 8428 8441
imp 8442 89
imp 8443 89
imp 571 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8292 8452
imp 8425 8453
all 8454
all 8455
= 1559 5
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
* 3186 1099
= 59 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 596
all 8467
imp 8468 616
imp 8468 89
imp 8470 630
imp 8471 89
imp 8469 8472
imp 8473 89
imp 590 8474
imp 8044 8475
all 8476
all 8477
= 435 8065
imp 8479 89
all 8480
imp 8481 89
+ 8070 142
= 17 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8482 8488
imp 8489 89
imp 8490 89
imp 8478 8491
imp 8492 89
imp 8493 89
imp 571 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8044 1299
all 8503
all 8504
= 1968 8065
imp 8506 89
all 8507
imp 8508 89
+ 8070 1966
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
imp 8505 8518
imp 8519 89
imp 8520 89
imp 571 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 1329 8529
imp 8502 8530
all 8531
all 8532
all 8533
imp 8461 8534
imp 7969 8535
spec 2358 127 2830
spec 8536 17 8537
mp 2508 8538 2830
mp 2509 8539 2830
spec 8456 17 8540
spec 8388 1 8541
spec 8350 5 8542
mp 2574 8543 2830
mp 2523 8544 2830
mp 8181 8300 8545
* 755 1066
= 184 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 1299
all 8552
all 8553
* 3763 5
s 8555
= 3372 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 2465
= 17 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
imp 8569 89
imp 8554 8570
imp 8571 89
imp 8572 89
imp 571 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
* 755 1099
= 184 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 2133
all 8587
all 8588
s 5648
* 8590 5
s 8591
= 2464 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 2462
= 17 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
imp 8605 89
imp 8589 8606
imp 8607 89
imp 8608 89
imp 571 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
all 8617
imp 6537 8618
spec 2496 17 2830
spec 8619 5 8620
mp 2523 8621 2830
spec 8581 127 8622
mp 8154 8546 8623
intro 8624
intro 8625
intro 8626
intro 8627
gen 8628
gen 8629
gen 8630
gen 8631
mp 2583 8124 8632
intro 8633
* 940 901
= 184 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 1146
all 8640
all 8641
+ 811 1
* 771 5
s 8644
= 8643 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 810
= 17 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
imp 8658 89
imp 8642 8659
imp 8660 89
imp 8661 89
imp 571 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 2493 8670
all 8671
* 0 591
= 184 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 1252
all 8678
all 8679
s 6778
+ 8681 1
* 0 142
s 8683
* 8684 5
s 8685
= 8682 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 6778
= 17 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 89
imp 8680 8700
imp 8701 89
imp 8702 89
imp 571 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
ind 2493
imp 894 1146
all 8713
all 8714
+ 8684 1
= 8716 4808
imp 8717 89
all 8718
imp 8719 89
+ 4813 8683
= 17 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
imp 8728 89
imp 8715 8729
imp 8730 89
imp 8731 89
imp 571 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
* 0 5
* 0 17
= 1 8742
refl 8741
law 8744
subst 8743 8741 0 6810 8745
= 1 8741
spec 49 1 2830
refl 48
law 8749
subst 8747 48 0 8748 8750
subst 7230 0 48 8751 7280
subst 8740 0 8741 8746 8752
mp 8711 8712 8753
imp 894 1299
all 8755
all 8756
* 434 755
s 8758
+ 8759 1
= 8760 4808
imp 8761 89
all 8762
imp 8763 89
+ 4813 8758
= 17 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8764 8770
imp 8771 89
imp 8772 89
imp 8757 8773
imp 8774 89
imp 8775 89
imp 571 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
+ 17 3348
* 208 17
+ 127 3978
= 8787 1
+ 3348 17
* 6 127
= 1 8790
= 8790 1
* 298 17
* 7872 127
= 8794 1
spec 7879 3348 7880
+ 7882 3348
+ 6649 3978
+ 1 3978
= 8798 8799
refl 8797
law 8801
subst 8800 7882 17 7887 8802
spec 7897 1 7898
spec 7896 17 8804
subst 8795 8797 8785 8803 8805
subst 8795 8785 8789 8796 8806
= 8790 7863
+ 1 51
spec 15 1 2830
spec 14 51 8810
= 1 7905
= 7905 1
+ 1 0
s 8814
= 7913 208
add0 1
law 8817
refl 8815
law 8819
subst 8816 8814 1 8818 8820
addS 1 0
law 8822
subst 8813 8815 208 8821 8823
refl 8809
law 8825
subst 8812 8809 208 8824 8826
subst 5033 8809 298 8811 8827
refl 8786
law 8829
subst 8808 208 298 8828 8830
subst 8792 8793 8789 8807 8831
subst 8791 8786 8789 8832 8830
subst 8788 8789 8786 8833 8796
+ 1066 4857
= 184 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 1299
all 8840
all 8841
+ 591 3308
s 8843
* 8844 5
s 8845
= 480 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 127
= 17 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
imp 8859 89
imp 8842 8860
imp 8861 89
imp 8862 89
imp 571 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
+ 5 64
* 208 5
= 7877 1
+ 64 5
= 1 7929
= 7929 1
* 298 5
= 7873 1
spec 7906 64 7907
+ 557 64
+ 1 3988
= 7883 8882
refl 8881
law 8884
subst 8883 557 5 6683 8885
spec 7896 5 8804
subst 8879 8881 8872 8886 8887
subst 8879 8872 8875 8880 8888
= 7929 3348
refl 8873
law 8891
subst 8890 208 298 8828 8892
subst 8877 8878 8875 8889 8893
subst 8876 8873 8875 8894 8892
subst 8874 8875 8873 8895 8880
= 184 4857
imp 8897 89
all 8898
imp 8899 89
imp 8900 1299
all 8901
all 8902
s 3308
* 8904 5
s 8905
= 480 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 127
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
imp 8919 89
imp 8903 8920
imp 8921 89
imp 8922 89
imp 571 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 2418 8846
imp 8932 89
all 8933
imp 8934 89
+ 8851 2416
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 8842 8944
imp 8945 89
imp 8946 89
imp 571 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8931 8955
+ 1099 591
= 184 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 2133
all 8962
all 8963
+ 591 127
s 8965
+ 8966 1
+ 901 142
s 8968
* 8969 5
s 8970
= 8967 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 8965
= 17 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
imp 8984 89
imp 8964 8985
imp 8986 89
imp 8987 89
imp 571 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 7303 8996
all 8997
imp 1059 2891
all 8999
all 9000
imp 9001 1150
imp 9002 89
imp 9003 89
imp 571 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
+ 1916 591
= 184 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 2891
all 9018
all 9019
+ 1066 142
s 9021
* 9022 5
s 9023
= 2418 9024
imp 9025 89
all 9026
imp 9027 89
* 1 9024
+ 9029 2416
= 17 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9028 9035
imp 9036 89
imp 9037 89
imp 9020 9038
imp 9039 89
imp 9040 89
imp 571 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9012 9049
all 9050
all 9051
imp 6537 9052
spec 2452 17 2830
spec 9053 5 9054
mp 2523 9055 2830
spec 8998 3348 9056
spec 8956 64 9057
mp 2493 9058 2830
subst 8871 8872 8873 8896 9059
subst 8784 8785 8786 8834 9060
intro 9061
gen 9062
mp 8672 8754 9063
intro 9064
gen 9065
gen 9066
mp 2497 8634 9067
intro 9068
imp 1169 1299
all 9070
all 9071
imp 9072 1189
imp 9073 89
imp 9074 89
imp 571 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
+ 1066 1165
= 184 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 1299
all 9089
all 9090
+ 591 434
s 9092
* 9093 5
s 9094
= 2418 9095
imp 9096 89
all 9097
imp 9098 89
* 1 9095
+ 9100 2416
= 17 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9099 9106
imp 9107 89
imp 9108 89
imp 9091 9109
imp 9110 89
imp 9111 89
imp 571 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9083 9120
all 9121
imp 2449 9122
all 9123
+ 901 0
= 184 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 1146
all 9130
all 9131
+ 755 0
s 9133
* 9134 5
s 9135
= 1968 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 1966
= 17 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9149 89
imp 9132 9150
imp 9151 89
imp 9152 89
imp 571 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 7230 9161
all 9162
ind 2449
+ 1066 0
= 184 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 1299
all 9170
all 9171
+ 591 0
s 9173
* 9174 5
s 9175
= 2418 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 2416
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 9172 9190
imp 9191 89
imp 9192 89
imp 571 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 7235 639
imp 9202 89
imp 9203 89
imp 571 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 7257 3243
imp 9212 9213
imp 575 2133
all 9215
all 9216
imp 9217 6728
imp 9218 89
imp 9219 89
imp 571 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9217 1268
imp 9229 89
imp 9230 89
imp 571 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 119
imp 9228 9240
all 9241
spec 8296 0 8297
spec 9242 0 9243
spec 9214 1 9244
spec 650 17 2830
mp 7219 9245 9246
mp 7230 9247 2830
+ 9134 1
= 9249 4808
imp 9250 89
all 9251
imp 9252 89
+ 4813 9133
= 17 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9253 9259
imp 9260 89
imp 9261 89
imp 8757 9262
imp 9263 89
imp 9264 89
imp 571 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
+ 127 0
= 1 9274
add0 17
law 9276
refl 7914
law 9278
subst 9275 7914 17 9277 9279
= 1 7914
refl 7912
law 9282
subst 9281 7912 5 7918 9283
subst 6537 5 7912 9284 2830
subst 9273 17 7914 9280 9285
subst 9201 0 1 9248 9286
intro 9287
gen 9288
mp 9163 9164 9289
imp 2147 89
all 9291
imp 9012 89
all 9293
imp 9294 89
spec 1238 127 2830
spec 9295 5 9296
+ 1099 1379
= 184 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 2133
all 9303
all 9304
+ 2420 1
+ 901 940
s 9307
* 9308 5
s 9309
= 9306 9310
imp 9311 89
all 9312
imp 9313 89
* 1 9310
+ 9315 2419
= 17 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9314 9321
imp 9322 89
imp 9323 89
imp 9305 9324
imp 9325 89
imp 9326 89
imp 571 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
+ 1099 901
= 184 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 2133
all 9341
all 9342
+ 901 755
s 9344
* 9345 5
s 9346
= 8967 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 8965
= 17 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
imp 9360 89
imp 9343 9361
imp 9362 89
imp 9363 89
imp 571 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 7668 89
+ 1916 2179
= 184 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 2891
all 9379
all 9380
+ 901 127
s 9382
+ 9383 1
s 9084
* 9385 5
s 9386
= 9384 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 9382
= 17 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
imp 9400 89
imp 9381 9401
imp 9402 89
imp 9403 89
imp 571 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 7668 209
imp 9373 119
imp 9414 89
imp 9413 9415
imp 1383 2133
all 9417
all 9418
imp 9419 7324
imp 9420 89
imp 9421 89
imp 571 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 2075 2891
all 9431
all 9432
imp 9433 2109
imp 9434 89
imp 9435 89
imp 571 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 2183 2891
all 9445
all 9446
imp 9447 2303
imp 9448 89
imp 9449 89
imp 571 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 1243 7383
all 9459
imp 9460 1415
imp 9460 89
imp 9462 261
imp 9463 89
imp 9461 9464
imp 9465 89
imp 9458 9466
imp 9444 9467
imp 2725 2995
all 9469
all 9470
imp 9471 7409
imp 9472 89
imp 9473 89
imp 571 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 7424 2995
all 9483
all 9484
imp 9485 7444
imp 9486 89
imp 9487 89
imp 571 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 1137 7456
all 9497
imp 9498 1415
imp 9498 89
imp 9500 261
imp 9501 89
imp 9499 9502
imp 9503 89
imp 9496 9504
imp 9482 9505
all 9506
imp 1286 3647
all 9508
all 9509
imp 9510 1361
imp 9511 89
imp 9512 89
imp 571 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 1383 3647
all 9522
all 9523
imp 9524 1403
imp 9525 89
imp 9526 89
imp 571 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 1290 1330
all 9536
imp 9537 1415
imp 9537 89
imp 9539 261
imp 9540 89
imp 9538 9541
imp 9542 89
imp 9535 9543
imp 9521 9544
all 9545
all 9546
spec 1425 142 2830
spec 9547 17 9548
spec 9507 1 9549
spec 9468 5 9550
mp 2147 9551 2830
mp 9430 9552 2830
mp 9414 2830 2830
intro 9554
intro 9555
mp 9416 9553 9556
intro 9557
dne 9558
mp 9373 9559 2830
subst 515 5 1 9560 7096
imp 894 2891
all 9562
all 9563
+ 8969 1
= 9565 4808
imp 9566 89
all 9567
imp 9568 89
+ 4813 8968
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
imp 9577 89
imp 9564 9578
imp 9579 89
imp 9580 89
imp 571 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
s 148
+ 142 183
= 2417 1
+ 17 142
+ 51 9593
+ 755 394
= 1 9595
= 9595 1
+ 142 7874
+ 51 127
+ 755 9599
= 9600 1
+ 51 148
+ 51 2416
= 9603 298
+ 755 1
+ 1 755
= 9605 9606
spec 15 142 2830
spec 9607 17 9608
refl 9602
law 9610
subst 9604 148 9593 9609 9611
+ 755 298
+ 51 9605
= 9613 9614
+ 591 8
+ 591 1
+ 5 9617
= 9616 9618
all 9619
spec 34 142 2830
spec 9620 51 9621
spec 9615 17 9622
subst 9601 9602 9594 9612 9623
= 9595 9605
= 394 1
spec 7879 51 7880
+ 127 51
= 1 9628
= 9628 1
s 9274
= 9631 208
refl 7915
law 9633
subst 9632 7914 17 9277 9634
addS 17 0
law 9636
subst 9630 7915 183 9635 9637
refl 7909
law 9639
subst 9629 7909 183 9638 9640
subst 9626 7909 7874 9627 9641
refl 9591
law 9643
subst 9625 183 7874 9642 9644
subst 9597 9598 9594 9624 9645
subst 9596 9591 9594 9646 9644
+ 9593 51
+ 127 755
+ 9649 51
= 9650 1
+ 51 142
+ 17 9652
+ 127 298
+ 51 128
= 9654 9655
+ 142 8
+ 5 143
= 9657 9658
all 9659
spec 34 17 2830
spec 9660 51 9661
spec 9656 142 9662
+ 142 51
+ 17 9664
+ 755 51
+ 127 9666
= 9667 128
spec 9607 51 9608
refl 9665
law 9670
subst 9668 9664 9652 9669 9671
+ 9649 1
+ 127 9605
= 9673 9674
+ 142 5
+ 9676 1
= 9677 9657
all 9678
spec 23 17 2830
spec 9679 142 9680
spec 9675 51 9681
subst 9651 9665 9653 9672 9682
subst 9651 9653 9594 9663 9683
s 9593
= 1 9650
+ 9593 0
s 9687
+ 9649 0
s 9689
= 9690 208
add0 9593
law 9692
refl 9688
law 9694
subst 9691 9687 9593 9693 9695
addS 9593 0
law 9697
subst 9651 9688 9685 9696 9698
refl 9648
law 9700
subst 9686 9648 9685 9699 9701
= 2417 208
refl 9590
law 9704
subst 9703 148 9593 9609 9705
subst 9592 9685 9648 9702 9706
subst 9592 9648 9594 9684 9707
subst 9592 9594 9591 9647 9708
+ 1916 1066
s 9710
= 184 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 2891
all 9716
all 9717
s 2408
s 9719
* 9720 5
s 9721
= 480 9722
imp 9723 89
all 9724
imp 9725 89
* 1 9722
+ 9727 127
= 17 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9726 9733
imp 9734 89
imp 9735 89
imp 9718 9736
imp 9737 89
imp 9738 89
imp 571 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
refl 128
law 9748
= 59 2419
imp 9750 89
all 9751
imp 9752 89
imp 9753 259
imp 595 9754
all 9755
imp 9756 89
= 184 9710
imp 9758 89
all 9759
imp 9760 89
imp 9761 2891
all 9762
all 9763
* 9719 5
s 9765
= 480 9766
imp 9767 89
all 9768
imp 9769 89
* 1 9766
+ 9771 127
= 17 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9770 9777
imp 9778 89
imp 9779 89
imp 9764 9780
imp 9781 89
imp 9782 89
imp 571 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
= 59 9344
imp 9792 89
all 9793
imp 9794 89
imp 9795 259
imp 1243 9796
all 9797
imp 9798 89
imp 9799 9747
imp 9791 9800
imp 1169 2995
all 9802
all 9803
imp 9804 1189
imp 9805 89
imp 9806 89
imp 571 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 1141 9815
imp 3124 9816
all 9817
spec 1204 142 2830
spec 9818 148 9819
spec 9801 128 9820
mp 9372 9821 2830
imp 9756 7668
imp 7668 9756
imp 9824 89
imp 9823 9825
+ 901 17
= 59 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 259
imp 1243 9832
all 9833
imp 9834 7589
imp 7589 9834
imp 9836 89
imp 9835 9837
imp 9838 89
spec 2378 142 2830
spec 9839 17 9840
mp 9823 2830 2830
intro 9842
intro 9843
mp 9826 9841 9844
intro 9845
dne 9846
mp 9756 9847 2830
mp 7668 2830 9848
intro 9849
mp 9757 9822 9850
subst 9747 128 128 9749 9851
subst 9589 9590 9591 9709 9852
subst 9412 1 5 9561 9853
mp 9335 2830 9854
intro 9855
mp 9413 2830 2830
intro 9857
intro 9858
mp 9416 9553 9859
intro 9860
dne 9861
mp 7668 9862 2830
subst 515 5 208 9863 7096
+ 901 434
s 9865
+ 9866 1
= 9867 4808
imp 9868 89
all 9869
imp 9870 89
+ 4813 9865
= 17 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9871 9877
imp 9878 89
imp 9879 89
imp 9564 9880
imp 9881 89
imp 9882 89
imp 571 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
s 128
+ 127 208
s 9676
= 9894 1
+ 51 7878
+ 142 6
= 1 9897
= 9897 1
+ 142 7872
= 9900 1
+ 51 9676
= 9902 298
+ 1 142
= 143 9904
spec 15 127 2830
spec 9905 1 9906
refl 9655
law 9908
subst 9903 128 7878 9907 9909
+ 142 298
+ 51 143
= 9911 9912
+ 755 8
+ 5 9605
= 9914 9915
all 9916
spec 34 127 2830
spec 9917 51 9918
spec 9913 1 9919
subst 9901 9655 9896 9910 9920
= 9897 143
refl 9893
law 9923
subst 9922 208 298 8828 9924
subst 9899 9654 9896 9921 9925
subst 9898 9893 9896 9926 9924
+ 7878 51
+ 5 142
+ 9929 51
= 9930 1
+ 1 9599
+ 5 298
+ 51 8
= 9933 9934
spec 34 1 2830
spec 33 51 9936
spec 9935 127 9937
+ 1 9628
+ 5 9664
= 9940 8
spec 9905 51 9906
refl 9939
law 9943
subst 9941 9628 9599 9942 9944
+ 9929 1
= 9946 9658
spec 23 1 2830
spec 22 127 9948
spec 9947 51 9949
subst 9931 9939 9932 9945 9950
subst 9931 9932 9896 9938 9951
s 7878
= 1 9930
+ 7878 0
s 9955
+ 9929 0
s 9957
= 9958 208
add0 7878
law 9960
refl 9956
law 9962
subst 9959 9955 7878 9961 9963
addS 7878 0
law 9965
subst 9931 9956 9953 9964 9966
refl 9928
law 9968
subst 9954 9928 9953 9967 9969
= 9894 208
refl 9892
law 9972
subst 9971 128 7878 9907 9973
subst 9895 9953 9928 9970 9974
subst 9895 9928 9896 9952 9975
subst 9895 9896 9893 9927 9976
= 400 9722
imp 9978 89
all 9979
imp 9980 89
+ 9727 394
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
imp 9989 89
imp 9718 9990
imp 9991 89
imp 9992 89
imp 571 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 9798 10001
imp 9791 10002
imp 9804 1218
imp 10004 89
imp 10005 89
imp 571 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 1139 10014
imp 3124 10015
all 10016
spec 1233 142 2830
spec 10017 148 10018
spec 10003 128 10019
mp 9372 10020 2830
mp 9824 2830 2830
intro 10022
intro 10023
mp 9826 9841 10024
intro 10025
dne 10026
mp 7668 10027 2830
mp 9756 10021 10028
subst 9747 9892 9893 9977 10029
subst 9891 9590 9591 9709 10030
subst 9412 208 5 9864 10031
mp 9335 2830 10032
intro 10033
mp 9373 9856 10034
intro 10035
dne 10036
intro 10037
imp 9433 6526
imp 10039 89
imp 10040 89
imp 571 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
= 9384 9766
imp 10050 89
all 10051
imp 10052 89
+ 9771 9382
= 17 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10053 10059
imp 10060 89
imp 10061 89
imp 9764 10062
imp 10063 89
imp 10064 89
imp 571 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10049 10073
spec 10074 1 2830
mp 2147 10075 2830
mp 9372 10038 10076
mp 9335 2830 10077
intro 10078
gen 10079
mp 9292 9297 10080
intro 10081
dne 10082
intro 10083
gen 10084
intro 10085
gen 10086
mp 9124 9290 10087
intro 10088
gen 10089
gen 10090
mp 2453 9069 10091
intro 10092
= 59 1966
imp 10094 89
all 10095
imp 10096 89
imp 10097 259
imp 880 10098
spec 10099 1 2830
mp 510 10100 2830
= 70 142
imp 10102 89
all 10103
imp 10104 89
= 70 9676
imp 10106 89
all 10107
imp 10108 89
imp 291 10109
imp 10105 10110
spec 2363 1 2830
spec 2362 17 10112
spec 10111 5 10113
mp 510 10114 2830
mp 258 10115 2830
mp 2369 10101 10116
intro 10117
intro 10118
gen 10119
intro 10120
mp 2373 2830 10121
spec 1162 1 2830
mp 510 10123 2830
imp 10109 291
imp 10105 10125
spec 1538 1 2830
spec 1537 17 10127
spec 10126 5 10128
mp 510 10129 2830
mp 2369 10130 2830
mp 258 10124 10131
intro 10132
intro 10133
gen 10134
intro 10135
mp 2374 10122 10136
intro 10137
gen 10138
gen 10139
mp 2379 10093 10140
intro 10141
= 1592 2365
imp 10143 89
all 10144
imp 10145 89
= 1592 17
imp 10147 89
all 10148
= 1559 1966
imp 10150 89
all 10151
imp 10152 89
* 142 8
= 10154 2365
spec 10151 8 2830
* 755 18
= 10157 1
+ 1590 1592
+ 4221 1557
= 10160 1
= 1558 143
refl 1602
law 10163
subst 10162 1592 17 2830 10164
+ 1 1557
= 10160 10166
refl 10159
law 10168
subst 10167 1590 127 2830 10169
subst 10161 1602 2365 10165 10170
* 755 25
+ 4221 1559
= 10172 10173
* 591 8
+ 8027 6326
= 10175 10176
all 10177
spec 74 142 2830
spec 10178 5 10179
spec 10174 1 10180
subst 10158 10159 2365 10171 10181
mp 10155 10156 10182
intro 10183
mp 10153 2830 10184
intro 10185
gen 10186
mp 10149 2830 10187
intro 10188
dne 10189
mp 10146 2830 10190
intro 10191
gen 10192
mp 333 2830 10193
intro 10194
dne 10195
intro 10196
intro 10197
gen 10198
gen 10199
gen 10200
mp 2364 10142 10201
intro 10202
* 1099 1379
= 184 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 1930
all 10209
all 10210
* 901 940
s 10212
* 10213 5
s 10214
= 435 10215
imp 10216 89
all 10217
imp 10218 89
* 1 10215
+ 10220 142
= 17 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10219 10226
imp 10227 89
imp 10228 89
imp 10211 10229
imp 10230 89
imp 10231 89
imp 571 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10208 1299
all 10241
all 10242
= 1968 10215
imp 10244 89
all 10245
imp 10246 89
+ 10220 1966
= 17 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10255 89
imp 10243 10256
imp 10257 89
imp 10258 89
imp 571 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 1414 10267
imp 10240 10268
all 10269
all 10270
imp 1996 10271
all 10272
* 1066 0
= 184 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 2542
all 10279
all 10280
* 591 0
s 10282
* 10283 5
s 10284
= 435 10285
imp 10286 89
all 10287
imp 10288 89
* 1 10285
+ 10290 142
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10289 10296
imp 10297 89
imp 10298 89
imp 10281 10299
imp 10300 89
imp 10301 89
imp 571 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10278 1146
all 10311
all 10312
= 1968 10285
imp 10314 89
all 10315
imp 10316 89
+ 10290 1966
= 17 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10317 10323
imp 10324 89
imp 10325 89
imp 10313 10326
imp 10327 89
imp 10328 89
imp 571 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 7230 10337
imp 10310 10338
all 10339
all 10340
ind 1996
imp 7338 1361
imp 10343 89
imp 10344 89
imp 571 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 1968 1304
imp 10354 89
all 10355
imp 10356 89
+ 1309 1966
= 17 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 10365 89
imp 1302 10366
imp 10367 89
imp 10368 89
imp 571 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 7257 10377
imp 10353 10378
all 10379
all 10380
* 5 0
* 17 0
= 1 10383
mul0 5
law 10385
refl 10382
law 10387
subst 10384 10382 0 10386 10388
= 1 18
= 13 5
imp 7183 6728
imp 10392 89
imp 10393 89
imp 571 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 575 1930
all 10403
all 10404
imp 10405 1268
imp 10406 89
imp 10407 89
imp 571 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 206
spec 1281 739 2830
spec 10417 5 10418
mp 10402 10419 2830
subst 515 5 0 10420 7096
spec 3 1 2830
subst 10391 0 5 10421 10422
refl 8
law 10424
subst 10390 8 1 10423 10425
subst 7257 1 8 10426 2830
intro 10427
intro 10428
gen 10429
gen 10430
subst 10381 0 10382 10389 10431
mp 10341 10342 10432
= 127 208
imp 10434 89
all 10435
spec 213 17 2830
= 0 17
spec 3245 17 3246
spec 3257 17 3262
mp 3255 10440 3264
mp 1903 2830 2830
intro 10442
intro 10443
mp 1908 2830 10444
intro 10445
dne 10446
mp 1903 10441 10447
mp 876 10439 10448
subst 1472 17 0 2830 6681
mp 10438 10449 10450
intro 10451
mp 1790 10437 10452
* 1916 2179
= 184 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 2090
all 10459
all 10460
* 1066 1165
s 10462
* 10463 5
s 10464
= 435 10465
imp 10466 89
all 10467
imp 10468 89
* 1 10465
+ 10470 142
= 17 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10469 10476
imp 10477 89
imp 10478 89
imp 10461 10479
imp 10480 89
imp 10481 89
imp 571 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10458 2133
all 10491
all 10492
= 1968 10465
imp 10494 89
all 10495
imp 10496 89
+ 10470 1966
= 17 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10497 10503
imp 10504 89
imp 10505 89
imp 10493 10506
imp 10507 89
imp 10508 89
imp 571 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 2314 10517
imp 10490 10518
all 10519
all 10520
imp 1286 3152
all 10522
all 10523
imp 10524 1361
imp 10525 89
imp 10526 89
imp 571 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 8270 10366
imp 10536 89
imp 10537 89
imp 571 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 7455 10546
imp 10535 10547
all 10548
all 10549
+ 163 208
* 127 6
+ 3348 6
* 1 183
= 10553 10554
refl 127
law 10556
subst 2502 127 208 2830 10557
+ 7929 6
= 10559 1
+ 1 8875
+ 51 10561
* 208 6
* 6 183
= 1 10564
= 10564 1
* 298 7872
* 7872 7874
= 10568 1
+ 1 64
+ 7872 10570
+ 5 3988
+ 7874 10572
= 10573 1
+ 5 10570
+ 51 10575
+ 17 10572
+ 51 10577
= 10578 298
= 10577 1
+ 1 8872
+ 5 7877
= 10582 8
refl 10581
law 10584
subst 10583 8872 8875 8880 10585
+ 127 8
+ 5 128
= 10587 10588
all 10589
spec 34 5 2830
spec 10590 1 10591
spec 32 64 10592
subst 10580 10581 10561 10586 10593
refl 10576
law 10595
subst 10579 10575 10561 10594 10596
+ 7874 1
+ 51 25
= 10598 10599
+ 7872 1
= 10601 9934
all 10602
spec 23 51 2830
spec 10603 5 10604
spec 10600 10570 10605
subst 10574 10576 10562 10597 10606
* 51 7872
* 1 7872
+ 10608 10609
* 51 7874
* 5 7874
+ 10611 10612
= 10613 1
+ 7872 10609
+ 7874 10612
= 10616 10598
= 10612 1
+ 52 64
* 5 51
+ 10620 3988
= 10621 8882
spec 53 1 2830
refl 10619
law 10624
subst 10622 52 1 10623 10625
* 5 298
+ 10620 59
= 10627 10628
spec 74 1 2830
spec 73 51 10630
spec 10629 5 10631
subst 10618 10619 10570 10626 10632
refl 10615
law 10634
subst 10617 10609 10570 10633 10635
+ 1 10612
= 10613 10637
= 10611 1
+ 350 557
+ 350 7882
= 10641 1
+ 51 557
+ 51 7882
= 10644 298
refl 10643
law 10646
subst 10645 557 5 6683 10647
+ 1 7882
= 10641 10649
spec 56 51 2830
refl 10640
law 10652
subst 10650 350 51 10651 10653
subst 10642 10643 7872 10648 10654
* 51 298
+ 350 55
= 10656 10657
* 51 8
+ 557 55
= 10659 10660
all 10661
spec 74 51 2830
spec 10662 51 10663
spec 10658 5 10664
subst 10639 10640 7872 10655 10665
refl 10610
law 10667
subst 10638 10608 7872 10666 10668
subst 10614 10615 10571 10636 10669
spec 7896 7872 8804
subst 10569 10610 10571 10670 10671
subst 10569 10571 10562 10607 10672
* 298 6
* 7872 183
= 10675 7894
refl 10674
law 10677
subst 10676 6 7872 7928 10678
= 10564 10554
refl 10563
law 10681
subst 10680 208 298 8828 10682
subst 10566 10674 10567 10679 10683
subst 10566 10567 10562 10673 10684
subst 10565 10563 10562 10685 10682
+ 8875 298
+ 7853 7872
= 10688 1
+ 51 13
+ 64 10690
+ 51 8223
+ 3988 10692
= 10693 1
+ 64 13
+ 51 10695
+ 3988 8223
+ 51 10697
= 10698 298
+ 3988 8
+ 5 3989
= 10700 10701
+ 1823 8
+ 5 4002
= 10703 10704
all 10705
spec 34 64 2830
spec 10706 1 10707
spec 10702 5 10708
refl 10696
law 10710
subst 10699 10695 10561 10709 10711
+ 3988 298
+ 51 3989
= 10713 10714
spec 10706 51 10707
spec 10715 13 10716
subst 10694 10696 10562 10712 10717
+ 64 9933
+ 17 7872
+ 3988 10720
= 10721 3989
= 10720 1
+ 51 18
= 10724 298
spec 7906 1 7907
refl 9934
law 10727
subst 10725 8 13 10726 10728
+ 17 298
= 10730 10599
spec 10590 51 10591
spec 10731 1 10732
subst 10723 9934 10690 10729 10733
refl 10719
law 10735
subst 10722 9933 10690 10734 10736
+ 7853 1
+ 3988 25
= 10738 10739
+ 1823 5
+ 10741 1
= 10742 10703
all 10743
spec 23 64 2830
spec 10744 5 10745
spec 10740 298 10746
subst 10689 10719 10691 10737 10747
subst 10689 10691 10562 10718 10748
+ 8875 208
+ 7853 6
= 10751 10738
refl 10750
law 10753
subst 10752 208 298 8828 10754
+ 1 6
= 10559 10756
+ 8873 208
refl 10758
law 10759
subst 10757 8873 8875 8894 10760
subst 10560 10750 10687 10755 10761
subst 10560 10687 10562 10749 10762
subst 10560 10562 10563 10686 10763
subst 10555 208 127 10558 10764
+ 2926 1379
= 184 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 3152
all 10771
all 10772
+ 1911 940
s 10774
* 10775 5
s 10776
= 435 10777
imp 10778 89
all 10779
imp 10780 89
* 1 10777
+ 10782 142
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10781 10788
imp 10789 89
imp 10790 89
imp 10773 10791
imp 10792 89
imp 10793 89
imp 571 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10770 2891
all 10803
all 10804
= 1968 10777
imp 10806 89
all 10807
imp 10808 89
+ 10782 1966
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
imp 10805 10818
imp 10819 89
imp 10820 89
imp 571 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 7455 10829
imp 10802 10830
all 10831
all 10832
imp 1695 10833
imp 2925 2090
all 10835
all 10836
= 435 2945
imp 10838 89
all 10839
imp 10840 89
+ 2950 142
= 17 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10841 10847
imp 10848 89
imp 10849 89
imp 10837 10850
imp 10851 89
imp 10852 89
imp 571 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 2925 2133
all 10862
all 10863
= 1968 2945
imp 10865 89
all 10866
imp 10867 89
+ 2950 1966
= 17 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10876 89
imp 10864 10877
imp 10878 89
imp 10879 89
imp 571 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 7752 10888
imp 10861 10889
all 10890
all 10891
= 7 591
imp 10893 89
all 10894
imp 10895 89
* 2982 1066
+ 10897 1379
= 184 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 3200
all 10903
all 10904
* 1916 591
+ 10906 940
s 10907
* 10908 5
s 10909
= 435 10910
imp 10911 89
all 10912
imp 10913 89
* 1 10910
+ 10915 142
= 17 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10914 10921
imp 10922 89
imp 10923 89
imp 10905 10924
imp 10925 89
imp 10926 89
imp 571 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 2183 2995
all 10936
all 10937
imp 10938 2303
imp 10939 89
imp 10940 89
imp 571 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10902 2995
all 10950
all 10951
= 1968 10910
imp 10953 89
all 10954
imp 10955 89
+ 10915 1966
= 17 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10956 10962
imp 10963 89
imp 10964 89
imp 10952 10965
imp 10966 89
imp 10967 89
imp 571 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10949 10976
imp 10935 10977
all 10978
all 10979
imp 10896 10980
all 10981
imp 8456 10982
imp 7959 10983
imp 7969 10984
imp 7587 89
= 7 901
imp 10987 89
all 10988
imp 10989 89
+ 8045 1379
= 184 10991
imp 10992 89
all 10993
imp 10994 89
* 3354 1916
= 59 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 596
all 11001
imp 11002 616
imp 11002 89
imp 11004 630
imp 11005 89
imp 11003 11006
imp 11007 89
imp 590 11008
imp 10995 11009
all 11010
all 11011
* 2076 591
+ 11013 940
s 11014
* 11015 5
s 11016
= 435 11017
imp 11018 89
all 11019
imp 11020 89
* 1 11017
+ 11022 142
= 17 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11021 11028
imp 11029 89
imp 11030 89
imp 11012 11031
imp 11032 89
imp 11033 89
imp 571 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 10995 2133
all 11043
all 11044
= 1968 11017
imp 11046 89
all 11047
imp 11048 89
+ 11022 1966
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 89
imp 11045 11058
imp 11059 89
imp 11060 89
imp 571 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 2314 11069
imp 11042 11070
all 11071
all 11072
imp 10990 11073
all 11074
imp 8533 11075
imp 10986 11076
imp 7979 11077
all 11078
spec 2352 127 2830
spec 11079 17 11080
spec 10985 5 11081
mp 2508 11082 2830
mp 2509 11083 2830
mp 10892 11084 2830
spec 10834 1 11085
spec 5034 127 5035
mp 2584 11087 10558
mp 1654 11086 11088
subst 10550 10551 10552 10765 11089
mp 10521 2830 11090
intro 11091
gen 11092
mp 10436 10453 11093
intro 11094
dne 11095
intro 11096
gen 11097
mp 10273 10433 11098
intro 11099
intro 11100
gen 11101
gen 11102
mp 2359 10203 11103
intro 11104
= 600 142
imp 11106 89
all 11107
imp 11108 89
+ 2252 7428
= 184 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 2090
all 11115
all 11116
+ 2261 1387
s 11118
* 11119 5
s 11120
= 435 11121
imp 11122 89
all 11123
imp 11124 89
* 1 11121
+ 11126 142
= 17 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11125 11132
imp 11133 89
imp 11134 89
imp 11117 11135
imp 11136 89
imp 11137 89
imp 571 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11114 2133
all 11147
all 11148
= 1968 11121
imp 11150 89
all 11151
imp 11152 89
+ 11126 1966
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11153 11159
imp 11160 89
imp 11161 89
imp 11149 11162
imp 11163 89
imp 11164 89
imp 571 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 2314 11173
imp 11146 11174
all 11175
all 11176
imp 11109 11177
imp 2346 11178
all 11179
+ 1911 51
= 184 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 1930
all 11186
all 11187
+ 1934 51
s 11189
* 11190 5
s 11191
= 435 11192
imp 11193 89
all 11194
imp 11195 89
* 1 11192
+ 11197 142
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
imp 11205 89
imp 11188 11206
imp 11207 89
imp 11208 89
imp 571 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11185 1299
all 11218
all 11219
= 1968 11192
imp 11221 89
all 11222
imp 11223 89
+ 11197 1966
= 17 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 89
imp 11220 11233
imp 11234 89
imp 11235 89
imp 571 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 1414 11244
imp 11217 11245
all 11246
all 11247
imp 876 11248
ind 2346
imp 1286 2090
all 11251
all 11252
imp 11253 1361
imp 11254 89
imp 11255 89
imp 571 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 2136 10366
imp 11265 89
imp 11266 89
imp 571 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 2314 11275
imp 11264 11276
all 11277
all 11278
+ 70 51
s 163
= 11281 1
+ 51 3348
+ 163 51
= 1 11284
= 11284 1
+ 3348 51
+ 3978 1
= 11288 8799
spec 15 3348 2830
spec 11289 51 11290
= 11284 8809
= 330 7863
spec 66 17 2830
spec 11293 1 11294
refl 11280
law 11296
subst 11292 70 3348 11295 11297
subst 11286 11287 11283 11291 11298
subst 11285 11280 11283 11299 11297
s 3348
+ 3978 51
= 1 11302
= 11302 1
+ 3348 0
s 11305
+ 3978 0
s 11307
= 11308 208
add0 3348
law 11310
refl 11306
law 11312
subst 11309 11305 3348 11311 11313
addS 3348 0
law 11315
subst 11304 11306 11301 11314 11316
refl 11287
law 11318
subst 11303 11287 11301 11317 11319
= 11281 208
refl 789
law 11322
subst 11321 70 3348 11295 11323
subst 11282 11301 11287 11320 11324
subst 11282 11287 11283 11291 11325
subst 11282 11283 11280 11300 11326
* 1916 901
= 184 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 2090
all 11333
all 11334
* 1066 755
s 11336
* 11337 5
s 11338
= 435 11339
imp 11340 89
all 11341
imp 11342 89
* 1 11339
+ 11344 142
= 17 11345
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 11343 11350
imp 11351 89
imp 11352 89
imp 11335 11353
imp 11354 89
imp 11355 89
imp 571 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11332 2133
all 11365
all 11366
= 1968 11339
imp 11368 89
all 11369
imp 11370 89
+ 11344 1966
= 17 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
imp 11379 89
imp 11367 11380
imp 11381 89
imp 11382 89
imp 571 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 2147 11391
imp 11364 11392
all 11393
all 11394
s 11328
= 184 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 2090
all 11401
all 11402
s 11337
* 11404 5
s 11405
= 435 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 142
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 11419 89
imp 11403 11420
imp 11421 89
imp 11422 89
imp 571 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 9419 1403
imp 11432 89
imp 11433 89
imp 571 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11400 2133
all 11443
all 11444
= 1968 11406
imp 11446 89
all 11447
imp 11448 89
+ 11411 1966
= 17 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11449 11455
imp 11456 89
imp 11457 89
imp 11445 11458
imp 11459 89
imp 11460 89
imp 571 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11442 11469
imp 11431 11470
all 11471
all 11472
imp 11395 11473
imp 2509 11474
imp 2508 11475
= 1559 17
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 8393 3045
all 11482
all 11483
imp 11484 8414
imp 11485 89
imp 11486 89
imp 571 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 8393 1299
all 11496
all 11497
imp 11498 8441
imp 11499 89
imp 11500 89
imp 571 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 1329 11509
imp 11495 11510
all 11511
all 11512
s 8389
= 184 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 3045
all 11519
all 11520
s 8398
* 11522 5
s 11523
= 435 11524
imp 11525 89
all 11526
imp 11527 89
* 1 11524
+ 11529 142
= 17 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
imp 11537 89
imp 11521 11538
imp 11539 89
imp 11540 89
imp 571 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11518 1299
all 11550
all 11551
= 1968 11524
imp 11553 89
all 11554
imp 11555 89
+ 11529 1966
= 17 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11564 89
imp 11552 11565
imp 11566 89
imp 11567 89
imp 571 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 1414 11576
imp 11549 11577
all 11578
all 11579
imp 11513 11580
imp 11481 11581
imp 7969 11582
all 11583
spec 2068 17 2830
spec 11584 5 11585
spec 11476 1 11586
mp 1909 11587 2830
mp 1910 11588 2830
mp 1996 11589 2830
subst 11279 789 11280 11327 11590
intro 11591
mp 11249 11250 11592
s 10551
s 208
+ 163 11595
+ 161 6
s 11597
= 11598 1
+ 51 8799
+ 51 11600
+ 161 599
= 1 11602
= 11602 1
+ 51 298
+ 3978 11605
+ 51 7872
+ 1818 11607
= 11608 1
+ 3978 298
+ 51 11610
+ 1818 7872
+ 51 11612
= 11613 298
= 11612 1
+ 51 11288
+ 1818 5
+ 51 11617
= 11618 298
+ 1 1818
= 5736 11620
spec 15 3978 2830
spec 11621 1 11622
refl 11616
law 11624
subst 11619 11288 8799 11623 11625
+ 1818 298
+ 51 5736
= 11627 11628
+ 2465 8
+ 5 4025
= 11630 11631
all 11632
spec 34 3978 2830
spec 11633 51 11634
spec 11629 1 11635
subst 11615 11616 11600 11626 11636
refl 11611
law 11638
subst 11614 11610 11600 11637 11639
spec 11629 298 11635
subst 11609 11611 11601 11640 11641
+ 3978 11595
+ 1818 599
= 11644 5736
= 599 1
+ 298 51
+ 7872 51
= 11648 1
+ 51 8809
+ 51 7905
= 11651 298
refl 11650
law 11653
subst 11652 8809 298 8811 11654
spec 10603 1 10604
spec 10602 51 11656
subst 11649 11650 11605 11655 11657
s 298
= 1 11648
+ 298 0
s 11661
+ 7872 0
s 11663
= 11664 208
add0 298
law 11666
refl 11662
law 11668
subst 11665 11661 298 11667 11669
addS 298 0
law 11671
subst 11649 11662 11659 11670 11672
refl 11647
law 11674
subst 11660 11647 11659 11673 11675
= 599 208
refl 11595
law 11678
subst 11677 208 298 8828 11679
subst 11646 11659 11647 11676 11680
subst 11646 11647 11605 11658 11681
refl 11643
law 11683
subst 11645 11595 11605 11682 11684
+ 1 599
= 11602 11686
= 1592 5332
spec 66 127 2830
spec 11688 5 11689
refl 11596
law 11691
subst 11687 163 3978 11690 11692
subst 11604 11643 11606 11685 11693
subst 11604 11606 11601 11642 11694
subst 11603 11596 11601 11695 11692
+ 11600 51
+ 5 1818
+ 51 11698
+ 11699 51
= 11700 1
+ 8799 51
+ 51 11702
+ 11698 51
+ 51 11704
= 11705 298
= 11704 1
+ 51 3978
+ 1 11708
spec 9935 3978 9937
+ 1 11302
+ 1818 51
+ 5 11712
= 11713 8
spec 11621 51 11622
refl 11711
law 11716
subst 11714 11302 11708 11715 11717
+ 11698 1
+ 5 5736
= 11719 11720
spec 22 3978 9948
spec 11721 51 11722
subst 11707 11711 11709 11718 11723
subst 11707 11709 11600 11710 11724
refl 11703
law 11726
subst 11706 11702 11600 11725 11727
+ 11699 1
+ 51 11719
= 11729 11730
spec 10603 8799 10604
spec 11731 51 11732
subst 11701 11703 11601 11728 11733
s 11600
= 1 11700
+ 11600 0
s 11737
+ 11699 0
s 11739
= 11740 208
add0 11600
law 11742
refl 11738
law 11744
subst 11741 11737 11600 11743 11745
addS 11600 0
law 11747
subst 11701 11738 11735 11746 11748
refl 11697
law 11750
subst 11736 11697 11735 11749 11751
= 11598 208
= 11597 1
+ 3978 208
+ 1818 6
= 11756 5736
refl 11755
law 11758
subst 11757 208 298 8828 11759
= 11597 10756
refl 10551
law 11762
subst 11761 163 3978 11690 11763
subst 11754 11755 11610 11760 11764
subst 11754 11610 11600 11637 11765
refl 11594
law 11767
subst 11753 10551 11600 11766 11768
subst 11599 11735 11697 11752 11769
subst 11599 11697 11601 11734 11770
subst 11599 11601 11596 11696 11771
+ 8005 183
= 59 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 259
imp 759 11778
all 11779
+ 8128 394
= 59 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 259
imp 595 11786
all 11787
+ 2926 2179
= 184 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 3152
all 11794
all 11795
+ 1911 1165
s 11797
* 11798 5
s 11799
= 435 11800
imp 11801 89
all 11802
imp 11803 89
* 1 11800
+ 11805 142
= 17 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11804 11811
imp 11812 89
imp 11813 89
imp 11796 11814
imp 11815 89
imp 11816 89
imp 571 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11793 2891
all 11826
all 11827
= 1968 11800
imp 11829 89
all 11830
imp 11831 89
+ 11805 1966
= 17 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11832 11838
imp 11839 89
imp 11840 89
imp 11828 11841
imp 11842 89
imp 11843 89
imp 571 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 8292 11852
imp 11825 11853
all 11854
all 11855
s 11789
= 184 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 3152
all 11862
all 11863
s 11798
* 11865 5
s 11866
= 435 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 142
= 17 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
imp 11880 89
imp 11864 11881
imp 11882 89
imp 11883 89
imp 571 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11861 2891
all 11893
all 11894
= 1968 11867
imp 11896 89
all 11897
imp 11898 89
+ 11872 1966
= 17 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 89
imp 11895 11908
imp 11909 89
imp 11910 89
imp 571 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 8292 11919
imp 11892 11920
all 11921
all 11922
imp 11856 11923
imp 11788 11924
imp 2075 3200
all 11926
all 11927
imp 11928 2109
imp 11929 89
imp 11930 89
imp 571 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 2075 2995
all 11940
all 11941
imp 11942 2163
imp 11943 89
imp 11944 89
imp 571 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 6615 11953
imp 11939 11954
all 11955
all 11956
imp 2183 3200
all 11958
all 11959
imp 11960 2203
imp 11961 89
imp 11962 89
imp 571 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 10938 2230
imp 11972 89
imp 11973 89
imp 571 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 6615 11982
imp 11971 11983
all 11984
all 11985
imp 11957 11986
imp 1245 11987
all 11988
imp 2075 11009
all 11990
all 11991
imp 11992 2109
imp 11993 89
imp 11994 89
imp 571 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 2175
all 12004
all 12005
imp 2183 11009
all 12007
all 12008
imp 12009 2203
imp 12010 89
imp 12011 89
imp 571 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 2242
all 12021
all 12022
imp 12006 12023
imp 1139 12024
all 12025
all 12026
spec 2250 127 2830
spec 12027 17 12028
spec 11989 10551 12029
spec 11925 6 12030
= 1559 11773
imp 12032 89
all 12033
imp 12034 89
+ 601 1
= 12036 183
imp 12037 89
all 12038
imp 12039 89
spec 196 6 2830
= 9605 183
imp 12042 89
all 12043
imp 12044 89
= 12036 755
imp 12046 89
all 12047
imp 12048 89
= 400 591
imp 12050 89
all 12051
imp 12052 89
= 9617 5
imp 12054 89
all 12055
imp 12056 89
= 400 5
imp 12058 89
all 12059
imp 12060 89
imp 12057 12061
imp 12053 12062
+ 1173 1
= 12064 17
imp 12065 89
all 12066
imp 12067 89
= 12064 5
imp 12069 89
all 12070
imp 12071 89
imp 123 12072
imp 12068 12073
all 12074
spec 140 599 2830
spec 12075 142 12076
spec 12063 6 12077
mp 12049 12078 2830
= 6 0
imp 12080 89
= 1559 183
imp 12082 89
all 12083
imp 12084 89
= 6326 5
imp 12086 89
all 12087
imp 12088 89
imp 207 12057
imp 12089 12090
spec 312 142 2830
spec 12091 6 12092
= 1559 8005
imp 12094 89
all 12095
imp 12096 89
= 6326 8128
imp 12098 89
all 12099
imp 12100 89
+ 8128 5
= 6326 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 12089
imp 12101 12107
= 4848 18
imp 12109 89
all 12110
imp 12111 89
= 4848 5
imp 12113 89
all 12114
imp 12115 89
imp 12112 12116
imp 7721 12117
all 12118
spec 1538 142 2830
spec 12119 161 12120
spec 12108 6 12121
= 161 161
spec 12095 17 2830
refl 161
law 12125
mp 12123 12124 12126
intro 12127
mp 12097 12122 12128
mp 12035 12129 2830
mp 12085 12093 12130
nz 5
law 12132
mp 12081 12131 12133
mp 12045 12079 12134
mp 12040 12041 12135
intro 12136
mp 7966 2830 2830
intro 12138
intro 12139
mp 7968 2830 12140
intro 12141
dne 12142
spec 7965 1 12143
mp 759 12144 2830
mp 260 12145 2830
subst 11785 1 142 12146 2830
mp 12035 12137 12147
intro 12148
dne 12149
intro 12150
intro 12151
gen 12152
mp 11780 12031 12153
= 7 599
imp 12155 89
all 12156
imp 12157 89
= 184 601
imp 12159 89
all 12160
imp 12161 89
= 12036 5
imp 12163 89
all 12164
imp 12165 89
imp 12166 201
imp 12162 12167
spec 2860 11595 2861
spec 12168 127 12169
spec 190 1 2830
spec 189 208 12171
mp 117 12172 5031
mp 12158 12170 12173
mp 11109 12174 2830
mp 1654 2830 12175
mp 2345 12154 12176
subst 10550 11594 11596 11772 12177
intro 12178
intro 12179
gen 12180
mp 11180 11593 12181
intro 12182
intro 12183
intro 12184
gen 12185
gen 12186
gen 12187
mp 2353 11105 12188
intro 12189
imp 2725 3152
all 12191
all 12192
imp 12193 6550
imp 12194 89
imp 12195 89
imp 571 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
spec 3217 127 3219
+ 755 142
s 12208
+ 12209 1
= 12210 7430
imp 12211 89
all 12212
imp 12213 89
+ 7435 12208
= 17 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12214 12220
imp 12221 89
imp 12222 89
imp 7427 12223
imp 12224 89
imp 12225 89
imp 571 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
= 8157 2731
imp 12235 89
all 12236
imp 12237 89
+ 2736 8155
= 17 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12246 89
imp 7396 12247
imp 12248 89
imp 12249 89
imp 571 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
= 184 3651
imp 12259 89
all 12260
imp 12261 89
imp 12262 2995
all 12263
all 12264
s 2179
* 12266 5
s 12267
= 480 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 127
= 17 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
imp 12281 89
imp 12265 12282
imp 12283 89
imp 12284 89
imp 571 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
= 8223 42
imp 7154 7456
all 12295
imp 12296 89
= 17 208
imp 12296 12298
imp 12297 1702
imp 12300 89
imp 12299 12301
imp 7424 3152
all 12303
all 12304
= 2729 7430
imp 12306 89
all 12307
imp 12308 89
+ 7435 755
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12317 89
imp 12305 12318
imp 12319 89
imp 12320 89
imp 571 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 2878 3200
all 12330
all 12331
imp 12332 6576
imp 12333 89
imp 12334 89
imp 571 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12262 3200
all 12344
all 12345
imp 12346 12282
imp 12347 89
imp 12348 89
imp 571 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 1243 259
imp 2533 12358
all 12359
imp 12360 1415
imp 12360 89
imp 12362 261
imp 12363 89
imp 12361 12364
imp 12365 89
imp 12357 12366
imp 12343 12367
imp 2981 3368
all 12369
all 12370
imp 12371 5561
imp 12372 89
imp 12373 89
imp 571 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
= 184 3733
imp 12383 89
all 12384
imp 12385 89
imp 12386 3368
all 12387
all 12388
s 2999
* 12390 5
s 12391
= 480 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 127
= 17 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
imp 12405 89
imp 12389 12406
imp 12407 89
imp 12408 89
imp 571 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 1137 259
imp 1921 12418
all 12419
imp 12420 1415
imp 12420 89
imp 12422 261
imp 12423 89
imp 12421 12424
imp 12425 89
imp 12417 12426
imp 12382 12427
all 12428
imp 1286 3444
all 12430
all 12431
imp 12432 1361
imp 12433 89
imp 12434 89
imp 571 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 1383 3444
all 12444
all 12445
imp 12446 1403
imp 12447 89
imp 12448 89
imp 571 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 2081 1330
all 12458
imp 12459 1415
imp 12459 89
imp 12461 261
imp 12462 89
imp 12460 12463
imp 12464 89
imp 12457 12465
imp 12443 12466
all 12467
all 12468
spec 1425 2546 2830
spec 12469 142 12470
spec 12429 1 12471
spec 12368 17 12472
mp 12204 12473 2830
mp 12329 12474 2830
mp 12300 2830 2830
intro 12476
intro 12477
mp 12302 12475 12478
intro 12479
dne 12480
= 6326 2778
imp 12482 89
all 12483
imp 12484 89
= 4848 2524
imp 12486 89
all 12487
imp 12488 89
imp 2533 1427
all 12490
imp 12491 7691
imp 12489 12492
= 3226 17
imp 12494 89
all 12495
imp 12496 89
imp 1290 1427
all 12498
imp 1429 12499
imp 12497 12500
all 12501
spec 1435 755 2830
spec 12502 2546 12503
spec 12493 142 12504
= 6322 2546
spec 12483 591 2830
= 1 2778
refl 2546
law 12509
subst 12508 2546 6322 6361 12510
mp 12506 12507 12511
intro 12512
mp 12485 12505 12513
mp 12296 12514 2830
mp 7458 2830 12515
intro 12516
mp 12297 12481 12517
subst 1472 17 1 12518 6681
refl 13
law 12520
subst 12294 1 17 12519 12521
imp 2878 2995
all 12523
all 12524
imp 12525 3097
imp 12526 89
imp 12527 89
imp 571 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 1137 12358
all 12537
imp 12538 89
imp 12539 12293
imp 12536 12540
imp 1059 3647
all 12542
all 12543
imp 12544 1150
imp 12545 89
imp 12546 89
imp 571 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 1169 3647
all 12556
all 12557
imp 12558 1189
imp 12559 89
imp 12560 89
imp 571 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 1294 12569
imp 12555 12570
all 12571
spec 1204 755 2830
spec 12572 142 12573
spec 12541 13 12574
mp 12258 12575 2830
mp 7460 12576 2830
subst 12293 13 18 12522 12577
mp 12234 2830 12578
intro 12579
s 13
s 8223
= 12582 42
mp 12299 2830 2830
intro 12584
intro 12585
mp 12302 12475 12586
intro 12587
dne 12588
imp 9498 7460
imp 12590 89
imp 12296 12591
imp 12591 12296
imp 12593 89
imp 12592 12594
imp 7691 89
imp 12499 12596
imp 12597 89
imp 12491 12598
imp 12598 12491
imp 12600 89
imp 12599 12601
imp 12602 89
= 59 4975
imp 12604 89
all 12605
imp 12606 89
imp 12607 1427
all 12608
imp 2124 1427
all 12610
imp 12611 1889
imp 12612 89
imp 12609 12613
imp 12613 12609
imp 12615 89
imp 12614 12616
imp 12617 89
all 12618
spec 1898 591 2830
spec 12619 755 12620
spec 12603 142 12621
mp 12593 2830 2830
intro 12623
intro 12624
mp 12595 12622 12625
intro 12626
dne 12627
mp 9498 2830 2830
mp 7458 12629 2830
intro 12630
mp 12591 12628 12631
mp 12296 12589 12632
subst 1472 17 208 12633 6681
= 12582 1
+ 208 5
+ 6 17
= 1 12637
= 12637 1
+ 298 5
spec 10602 5 11656
= 12637 42
refl 12636
law 12643
subst 12642 208 298 8828 12644
subst 12639 12640 10690 12641 12645
subst 12638 12636 10690 12646 12644
+ 13 51
+ 8223 51
= 12649 1
+ 1 7872
spec 9935 5 9937
+ 1 7905
+ 5 7909
= 12654 8
refl 12653
law 12656
subst 12655 7905 7872 7908 12657
+ 8223 1
= 12659 31
spec 22 5 9948
spec 12660 51 12661
subst 12650 12653 12651 12658 12662
subst 12650 12651 10690 12652 12663
= 1 12649
+ 13 0
s 12666
+ 8223 0
s 12668
= 12669 208
add0 13
law 12671
refl 12667
law 12673
subst 12670 12666 13 12672 12674
addS 13 0
law 12676
subst 12650 12667 12581 12675 12677
refl 12648
law 12679
subst 12665 12648 12581 12678 12680
subst 12635 12648 10690 12664 12681
subst 12635 10690 12636 12647 12682
subst 12583 208 17 12634 12683
= 400 12268
imp 12685 89
all 12686
imp 12687 89
+ 12273 394
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
imp 12265 12697
imp 12698 89
imp 12699 89
imp 571 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12538 12708
imp 12536 12709
imp 12558 1218
imp 12711 89
imp 12712 89
imp 571 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 1292 12721
imp 12555 12722
all 12723
spec 1233 755 2830
spec 12724 142 12725
spec 12710 13 12726
mp 12258 12727 2830
mp 7458 12728 2830
subst 12293 12581 18 12684 12729
mp 12234 2830 12730
intro 12731
mp 7460 12580 12732
intro 12733
dne 12734
intro 12735
imp 9471 6550
imp 12737 89
imp 12738 89
imp 571 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
= 1968 2896
imp 12748 89
all 12749
imp 12750 89
+ 2901 1966
= 17 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12751 12757
imp 12758 89
imp 12759 89
imp 12525 12760
imp 12761 89
imp 12762 89
imp 571 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12747 12771
imp 12343 12772
imp 2878 3647
all 12774
all 12775
imp 12776 3097
imp 12777 89
imp 12778 89
imp 571 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 2981 3647
all 12788
all 12789
= 1968 3001
imp 12791 89
all 12792
imp 12793 89
+ 3006 1966
= 17 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
imp 12802 89
imp 12790 12803
imp 12804 89
imp 12805 89
imp 571 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12787 12814
imp 12382 12815
all 12816
spec 12817 1 2830
spec 12773 5 12818
mp 12204 12819 2830
mp 9444 12820 2830
mp 12258 12736 12821
mp 12234 2830 12822
intro 12823
gen 12824
mp 12206 12207 12825
intro 12826
dne 12827
intro 12828
intro 12829
gen 12830
gen 12831
intro 12832
intro 12833
gen 12834
gen 12835
gen 12836
gen 12837
mp 2251 12190 12838
intro 12839
imp 10837 2959
imp 12841 89
imp 12842 89
imp 571 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 7548 89
all 12854
imp 12855 89
spec 1238 1686 2830
spec 12856 161 12857
s 2252
= 184 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 2133
all 12864
all 12865
s 2943
* 12867 5
s 12868
= 12210 12869
imp 12870 89
all 12871
imp 12872 89
* 1 12869
+ 12874 12208
= 17 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12873 12880
imp 12881 89
imp 12882 89
imp 12866 12883
imp 12884 89
imp 12885 89
imp 571 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 7396 6550
imp 12895 89
imp 12896 89
imp 571 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
spec 3127 127 3128
s 2926
= 184 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 2891
all 12914
all 12915
+ 591 755
s 12917
+ 12918 1
s 1997
* 12920 5
s 12921
= 12919 12922
imp 12923 89
all 12924
imp 12925 89
* 1 12922
+ 12927 12917
= 17 12928
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 12926 12933
imp 12934 89
imp 12935 89
imp 12916 12936
imp 12937 89
imp 12938 89
imp 571 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
= 184 2926
imp 12948 89
all 12949
imp 12950 89
imp 12951 2891
all 12952
all 12953
* 1997 5
s 12955
= 1968 12956
imp 12957 89
all 12958
imp 12959 89
* 1 12956
+ 12961 1966
= 17 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12960 12967
imp 12968 89
imp 12969 89
imp 12954 12970
imp 12971 89
imp 12972 89
imp 571 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
* 2982 1916
s 12982
= 184 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 2995
all 12988
all 12989
s 12859
* 12991 5
s 12992
= 480 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 127
= 17 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
imp 13006 89
imp 12990 13007
imp 13008 89
imp 13009 89
imp 571 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
= 18 7878
= 59 2261
imp 13020 89
all 13021
imp 13022 89
imp 13023 259
imp 7154 13024
all 13025
imp 13026 89
= 127 6
imp 13026 13028
imp 13027 1701
imp 13030 89
imp 13029 13031
imp 12913 3152
all 13033
all 13034
= 3732 12922
imp 13036 89
all 13037
imp 13038 89
+ 12927 591
= 17 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13039 13045
imp 13046 89
imp 13047 89
imp 13035 13048
imp 13049 89
imp 13050 89
imp 571 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 12951 3152
all 13060
all 13061
= 435 12956
imp 13063 89
all 13064
imp 13065 89
+ 12961 142
= 17 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 13074 89
imp 13062 13075
imp 13076 89
imp 13077 89
imp 571 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
= 184 12982
imp 13087 89
all 13088
imp 13089 89
imp 13090 3200
all 13091
all 13092
* 12859 5
s 13094
= 2729 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 755
= 17 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
imp 13108 89
imp 13093 13109
imp 13110 89
imp 13111 89
imp 571 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 12987 3200
all 13121
all 13122
imp 13123 13007
imp 13124 89
imp 13125 89
imp 571 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
= 59 1911
imp 13135 89
all 13136
imp 13137 89
imp 13138 259
imp 2533 13139
all 13140
imp 13141 7866
imp 13141 89
imp 13143 515
imp 13144 89
imp 13142 13145
imp 13146 89
imp 13134 13147
imp 13120 13148
* 3186 2076
= 184 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 3368
all 13155
all 13156
* 12909 5
s 13158
= 435 13159
imp 13160 89
all 13161
imp 13162 89
* 1 13159
+ 13164 142
= 17 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13163 13170
imp 13171 89
imp 13172 89
imp 13157 13173
imp 13174 89
imp 13175 89
imp 571 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
s 13150
= 184 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 3368
all 13190
all 13191
s 12909
* 13193 5
s 13194
= 480 13195
imp 13196 89
all 13197
imp 13198 89
* 1 13195
+ 13200 127
= 17 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13199 13206
imp 13207 89
imp 13208 89
imp 13192 13209
imp 13210 89
imp 13211 89
imp 571 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
= 59 2252
imp 13221 89
all 13222
imp 13223 89
imp 13224 259
imp 1921 13225
all 13226
imp 13227 1415
imp 13227 89
imp 13229 261
imp 13230 89
imp 13228 13231
imp 13232 89
imp 13220 13233
imp 13184 13234
all 13235
spec 12469 8128 12470
spec 13236 5 13237
spec 13149 127 13238
mp 13086 13239 2830
mp 13059 13240 2830
mp 13030 2830 2830
intro 13242
intro 13243
mp 13032 13241 13244
intro 13245
dne 13246
= 4848 1934
imp 13248 89
all 13249
imp 13250 89
= 591 51
= 51 591
= 51 1
imp 13254 89
imp 254 13255
spec 204 51 2830
spec 13256 591 13257
mp 8014 2830 2830
intro 13259
intro 13260
mp 8020 2830 13261
intro 13262
dne 13263
mp 8014 13258 13264
refl 591
law 13266
subst 8015 591 51 2830 13267
mp 13253 13265 13268
intro 13269
= 4848 901
imp 13271 89
all 13272
imp 13273 89
imp 1137 13024
= 4848 2778
imp 13276 89
all 13277
imp 13278 89
= 3226 2524
imp 13280 89
all 13281
imp 13282 89
imp 12491 12499
imp 13283 13284
= 3291 17
imp 13286 89
all 13287
imp 13288 89
imp 1429 12611
imp 13289 13290
all 13291
spec 1435 591 2830
spec 13292 2546 13293
spec 13285 8128 13294
= 2546 2546
spec 13277 755 2830
mp 13296 13297 12510
intro 13298
mp 13279 13295 13299
mp 13026 13300 2830
spec 13275 591 13301
spec 92 591 2830
mp 13274 13302 13303
mp 13251 13304 2830
mp 13252 13270 13305
intro 13306
= 8128 8128
spec 13249 142 2830
refl 8128
law 13310
mp 13308 13309 13311
intro 13312
mp 13251 13307 13313
intro 13314
mp 13027 13247 13315
subst 2502 127 5 13316 10557
= 18 25
imp 7458 12298
imp 7460 1702
imp 13320 89
imp 13319 13321
imp 7427 12318
imp 13323 89
imp 13324 89
imp 571 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 12525 6576
imp 13334 89
imp 13335 89
imp 571 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 12538 1415
imp 12539 261
imp 13346 89
imp 13345 13347
imp 13348 89
imp 12293 13349
imp 13344 13350
imp 12790 5561
imp 13352 89
imp 13353 89
imp 571 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 12386 3647
all 13363
all 13364
imp 13365 12406
imp 13366 89
imp 13367 89
imp 571 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 1290 12418
all 13377
imp 13378 1415
imp 13378 89
imp 13380 261
imp 13381 89
imp 13379 13382
imp 13383 89
imp 13376 13384
imp 13362 13385
all 13386
imp 1286 3728
all 13388
all 13389
imp 13390 1361
imp 13391 89
imp 13392 89
imp 571 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 1383 3728
all 13402
all 13403
imp 13404 1403
imp 13405 89
imp 13406 89
imp 571 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 2124 1330
all 13416
imp 13417 1415
imp 13417 89
imp 13419 261
imp 13420 89
imp 13418 13421
imp 13422 89
imp 13415 13423
imp 13401 13424
all 13425
all 13426
spec 1425 755 2830
spec 13427 142 13428
spec 13387 1 13429
spec 13351 17 13430
mp 12905 13431 2830
mp 13333 13432 2830
mp 13320 2830 2830
intro 13434
intro 13435
mp 13322 13433 13436
intro 13437
dne 13438
mp 7460 13439 2830
subst 1472 17 1 13440 6681
subst 13318 1 17 13441 10425
subst 13019 5 127 13317 13442
imp 1243 13024
all 13444
imp 13445 89
imp 13090 2995
all 13447
all 13448
= 480 13095
imp 13450 89
all 13451
imp 13452 89
+ 13100 127
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 89
imp 13449 13462
imp 13463 89
imp 13464 89
imp 571 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 1137 13139
all 13474
imp 13475 89
imp 13476 13018
imp 13473 13477
spec 12572 8128 12573
spec 13478 8 13479
mp 12981 13480 2830
imp 595 12358
all 13482
imp 258 12358
all 13484
imp 7589 13485
spec 1440 142 2830
spec 13486 755 13487
imp 13023 12358
all 13489
= 1559 1934
imp 13491 89
all 13492
imp 13493 89
= 6326 2261
imp 13495 89
all 13496
imp 13497 89
imp 13138 1427
all 13499
imp 13500 7589
imp 13498 13501
spec 7724 8128 7725
spec 13502 755 13503
= 3308 8128
spec 13492 591 2830
= 1 1934
spec 6359 142 6360
subst 13507 8128 3308 13508 13311
mp 13505 13506 13509
intro 13510
mp 13494 13504 13511
imp 258 12418
all 13513
imp 7691 13514
spec 1440 755 2830
spec 13515 8128 13516
mp 13445 13517 2830
mp 13490 13512 13518
mp 13483 13488 13519
mp 7458 2830 13520
intro 13521
mp 13446 13481 13522
subst 13018 8 2365 13443 13523
mp 12947 2830 13524
intro 13525
s 18
= 13527 7878
= 13527 25
mp 13319 2830 2830
intro 13530
intro 13531
mp 13322 13433 13532
intro 13533
dne 13534
mp 7458 13535 2830
subst 1472 17 208 13536 6681
= 13527 1
+ 5 208
+ 17 6
= 1 13540
= 13540 1
= 13540 25
refl 13539
law 13544
subst 13543 208 298 8828 13545
subst 13542 9933 10690 10734 13546
subst 13541 13539 10690 13547 13545
= 13527 208
refl 9
law 13550
subst 13549 8 13 10726 13551
subst 13538 12581 12648 12681 13552
subst 13538 12648 10690 12664 13553
subst 13538 10690 13539 13548 13554
subst 13529 208 17 13537 13555
subst 13528 5 127 13317 13556
= 400 12993
imp 13558 89
all 13559
imp 13560 89
+ 12998 394
= 17 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13561 13567
imp 13568 89
imp 13569 89
imp 12990 13570
imp 13571 89
imp 13572 89
imp 571 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13475 13581
imp 13473 13582
spec 12724 8128 12725
spec 13583 8 13584
mp 12981 13585 2830
imp 258 13139
all 13587
imp 13500 13588
spec 1440 8128 2830
spec 13589 755 13590
imp 13483 89
imp 12538 13592
imp 13593 89
imp 13490 13594
imp 13594 13490
imp 13596 89
imp 13595 13597
imp 7589 89
imp 12499 13599
imp 13600 89
imp 13500 13601
imp 13601 13500
imp 13603 89
imp 13602 13604
imp 13605 89
spec 12619 142 12620
spec 13606 755 13607
mp 13596 2830 2830
intro 13609
intro 13610
mp 13598 13608 13611
intro 13612
dne 13613
mp 3269 2830 2830
intro 13615
intro 13616
mp 3271 2830 13617
intro 13618
dne 13619
spec 3268 1 13620
mp 1137 13621 2830
mp 260 13622 2830
subst 1137 1 901 13623 2830
mp 3230 2830 13624
intro 13625
dne 13626
intro 13627
intro 13628
gen 13629
mp 12538 2830 13630
spec 13515 142 13516
mp 7458 13632 2830
mp 13483 13631 13633
intro 13634
mp 13594 13614 13635
mp 13490 13591 13636
mp 13445 13586 13637
subst 13018 9 2365 13557 13638
mp 12947 2830 13639
intro 13640
mp 7460 13526 13641
intro 13642
dne 13643
intro 13644
= 2418 13095
imp 13646 89
all 13647
imp 13648 89
+ 13100 2416
= 17 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 13649 13655
imp 13656 89
imp 13657 89
imp 13449 13658
imp 13659 89
imp 13660 89
imp 571 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 12536 13669
imp 13120 13670
= 480 3001
imp 13672 89
all 13673
imp 13674 89
+ 3006 127
= 17 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 13683 89
imp 12790 13684
imp 13685 89
imp 13686 89
imp 571 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13154 3647
all 13696
all 13697
= 1968 13159
imp 13699 89
all 13700
imp 13701 89
+ 13164 1966
= 17 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
imp 13710 89
imp 13698 13711
imp 13712 89
imp 13713 89
imp 571 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13695 13722
imp 13184 13723
all 13724
spec 13725 5 2830
spec 13671 1 13726
mp 13086 13727 2830
mp 12905 13728 2830
mp 12981 13645 13729
mp 12947 2830 13730
intro 13731
gen 13732
mp 12907 12908 13733
intro 13734
dne 13735
mp 12894 2830 13736
intro 13737
gen 13738
mp 12853 12858 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
gen 13745
intro 13746
intro 13747
intro 13748
gen 13749
gen 13750
gen 13751
mp 2069 12840 13752
intro 13753
= 330 739
imp 13755 89
all 13756
imp 13757 89
= 1592 1686
imp 13759 89
all 13760
imp 13761 89
= 59 3218
imp 13763 89
all 13764
imp 13765 89
imp 13766 1427
all 13767
imp 759 1427
all 13769
imp 13768 13770
imp 13762 13771
imp 1429 7581
imp 11480 13773
all 13774
spec 1435 17 2830
spec 13775 69 13776
spec 13772 1 13777
= 69 69
spec 13756 5 2830
refl 69
law 13781
mp 13779 13780 13782
intro 13783
mp 13758 13778 13784
mp 1888 13785 2830
mp 1431 2830 13786
= 70 739
imp 13788 89
all 13789
imp 13790 89
= 330 1686
imp 13792 89
all 13793
imp 13794 89
imp 13768 1431
imp 13795 13796
imp 10149 89
imp 1429 13770
imp 13798 13799
all 13800
spec 1435 5 2830
spec 13801 69 13802
spec 13797 1 13803
= 3988 69
spec 13789 17 2830
= 1 739
spec 11293 5 11294
subst 13807 69 3988 13808 13782
mp 13805 13806 13809
intro 13810
mp 13791 13804 13811
mp 1888 13812 2830
mp 1429 13787 13813
intro 13814
intro 13815
mp 1892 2830 13816
imp 1886 510
imp 510 1886
imp 13819 89
imp 13818 13820
imp 258 7383
all 13822
imp 258 7456
all 13824
imp 13766 880
imp 880 13766
imp 13827 89
imp 13826 13828
imp 13829 89
imp 13825 13830
* 591 17
= 59 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 258
imp 258 13836
imp 13838 89
imp 13837 13839
imp 13840 89
imp 13485 13841
all 13842
spec 1881 127 2830
spec 13843 17 13844
spec 13831 1 13845
imp 510 7383
all 13847
= 70 127
imp 13849 89
all 13850
imp 13851 89
imp 1431 1429
imp 13852 13853
spec 1435 1 2830
spec 1434 5 13855
spec 13854 127 13856
mp 258 13857 2830
imp 7581 13825
spec 1440 127 2830
spec 13859 5 13860
mp 2071 13861 2830
mp 13848 13858 13862
mp 13823 13846 13863
mp 13818 2830 2830
intro 13865
intro 13866
mp 13821 13864 13867
intro 13868
dne 13869
mp 1886 13870 2830
mp 510 10123 13871
mp 258 13872 2830
intro 13873
intro 13874
gen 13875
intro 13876
mp 1429 2830 2830
intro 13878
intro 13879
mp 1890 2830 13880
intro 13881
dne 13882
mp 1429 13877 13883
intro 13884
mp 1431 2830 2830
intro 13886
intro 13887
mp 1890 2830 13888
intro 13889
dne 13890
mp 1431 13885 13891
intro 13892
mp 1891 13893 2830
intro 13894
mp 1893 13817 13895
intro 13896
gen 13897
gen 13898
gen 13899
mp 1899 13754 13900
intro 13901
imp 1827 258
imp 258 1827
imp 13904 89
imp 13903 13905
= 59 2462
imp 13907 89
all 13908
imp 13909 89
imp 13910 510
imp 510 13910
imp 13912 89
imp 13911 13913
imp 13914 89
imp 13823 13915
= 59 161
imp 13917 89
all 13918
imp 13919 89
imp 13920 880
imp 880 13920
imp 13922 89
imp 13921 13923
imp 13924 89
imp 1438 13925
all 13926
spec 1870 5 2830
spec 13927 17 13928
spec 13916 1 13929
mp 1873 13930 2830
mp 13903 2830 2830
intro 13932
intro 13933
mp 13906 13931 13934
intro 13935
dne 13936
subst 291 69 3988 13808 2830
mp 1827 13937 13938
intro 13939
mp 1874 2830 13940
= 70 163
imp 13942 89
all 13943
imp 13944 89
imp 13852 13945
spec 671 1 2830
spec 670 5 13947
spec 13946 17 13948
mp 258 13949 2830
subst 291 3988 69 13809 13950
intro 13951
mp 1875 13941 13952
intro 13953
intro 13954
gen 13955
gen 13956
gen 13957
mp 1882 13902 13958
intro 13959
* 17 51
spec 53 17 2830
= 59 163
imp 13963 89
all 13964
imp 13965 89
imp 510 1846
imp 258 13967
all 13968
imp 13969 89
imp 1842 13970
imp 13971 89
imp 13972 89
imp 97 13973
imp 13974 89
= 55 127
imp 13976 89
all 13977
imp 13978 89
imp 880 1846
imp 510 13980
all 13981
imp 13982 89
imp 13979 13983
imp 13984 89
imp 13985 89
imp 1842 13986
imp 13987 89
* 142 51
= 59 13989
imp 13990 89
all 13991
imp 13992 89
imp 1886 13993
imp 13920 13994
imp 13988 13995
= 55 142
imp 13997 89
all 13998
imp 13999 89
imp 759 1846
imp 880 14001
all 14002
imp 14003 89
imp 14000 14004
imp 14005 89
imp 14006 89
imp 13979 14007
imp 14008 89
= 59 13961
imp 14010 89
all 14011
imp 14012 89
imp 1822 14013
imp 1827 14014
imp 14009 14015
all 14016
imp 595 880
imp 759 14018
all 14019
imp 14020 89
imp 1799 14021
imp 14022 89
imp 14023 89
imp 1803 14024
imp 14025 89
imp 1817 1827
imp 1822 14027
imp 14026 14028
all 14029
all 14030
spec 1834 1 2830
spec 1833 5 14032
spec 14031 51 14033
spec 14017 17 14034
spec 13996 1 14035
spec 1857 1 2830
spec 1856 5 14037
mp 1438 14038 2830
mp 13975 14036 14039
= 3348 70
spec 13964 17 2830
= 1 163
refl 70
law 14044
subst 14043 70 3348 11295 14045
mp 14041 14042 14046
intro 14047
mp 13966 14040 14048
mp 1862 14049 2830
subst 291 13961 17 13962 14050
intro 14051
mp 1863 2830 14052
= 70 1590
imp 14054 89
all 14055
imp 14056 89
imp 10105 14057
spec 670 17 13947
spec 14058 5 14059
mp 510 14060 2830
intro 14061
mp 1864 14053 14062
intro 14063
intro 14064
gen 14065
gen 14066
gen 14067
mp 1871 13960 14068
intro 14069
spec 97 5 2830
mp 1842 2830 14071
mp 97 2830 7071
spec 1837 1 2830
spec 1836 51 14074
mp 258 10124 2830
mp 259 14075 14076
intro 14077
intro 14078
gen 14079
mp 1849 14073 14080
intro 14081
mp 1852 14072 14082
intro 14083
intro 14084
gen 14085
gen 14086
mp 1858 14070 14087
intro 14088
spec 92 5 2830
subst 338 5 1 2830 14090
intro 14091
gen 14092
gen 14093
mp 1838 14089 14094
intro 14095
= 59 3762
imp 14097 89
all 14098
imp 14099 89
= 59 2465
imp 14101 89
all 14102
imp 14103 89
* 142 901
= 59 14105
imp 14106 89
all 14107
imp 14108 89
= 59 3308
imp 14110 89
all 14111
imp 14112 89
imp 14113 258
imp 14109 14114
all 14115
imp 14116 89
imp 14104 14117
imp 14118 89
imp 14119 89
imp 14100 14120
imp 14121 89
imp 14122 89
all 14123
= 59 8547
imp 14125 89
all 14126
imp 14127 89
imp 14128 1509
all 14129
imp 14130 89
imp 258 14131
imp 14132 89
imp 14133 89
imp 14109 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
* 5 142
spec 1779 14140 2830
spec 14139 3978 14141
= 70 2462
imp 14143 89
all 14144
imp 14145 89
= 330 2465
imp 14147 89
all 14148
imp 14149 89
= 330 3762
imp 14151 89
all 14152
imp 14153 89
mp 14119 2830 2830
intro 14155
intro 14156
mp 14121 2830 14157
intro 14158
dne 14159
mp 14116 2830 2830
intro 14161
intro 14162
mp 14118 14160 14163
intro 14164
dne 14165
spec 14115 17 14166
= 1813 1813
spec 14152 755 2830
refl 1813
law 14170
mp 14168 14169 14171
intro 14172
mp 14154 14167 14173
= 1818 1818
spec 14148 142 2830
refl 1818
law 14177
mp 14175 14176 14178
intro 14179
mp 14150 14174 14180
= 330 4499
imp 14182 89
all 14183
imp 14184 89
= 70 4499
imp 14186 89
all 14187
imp 14188 89
= 1592 5
imp 14190 89
all 14191
imp 14192 89
imp 338 14193
imp 1617 14194
imp 291 8460
imp 11480 14196
all 14197
spec 342 17 2830
spec 14198 5 14199
spec 14195 2462 14200
= 330 3308
imp 14202 89
all 14203
imp 14204 89
= 330 14105
imp 14206 89
all 14207
imp 14208 89
= 59 2454
imp 14210 89
all 14211
imp 14212 89
imp 14213 510
imp 14128 14214
= 70 3308
imp 14216 89
all 14217
imp 14218 89
all 14215
imp 14220 89
imp 14219 14221
= 70 14105
imp 14223 89
all 14224
imp 14225 89
imp 14222 89
imp 14227 89
imp 14226 14228
mp 14227 2830 2830
intro 14230
intro 14231
mp 14229 2830 14232
intro 14233
dne 14234
mp 14220 2830 2830
intro 14236
intro 14237
mp 14222 14235 14238
intro 14239
dne 14240
spec 14215 17 14241
mp 14209 14242 2830
mp 14205 14243 2830
mp 334 14201 14244
= 59 6322
imp 14246 89
all 14247
imp 14248 89
* 4221 1
= 14250 1557
imp 14251 89
all 14252
imp 14253 89
imp 291 14254
* 13832 1
= 14256 8027
imp 14257 89
all 14258
imp 14259 89
imp 291 14260
all 14261
spec 1788 127 2830
spec 14262 1 14263
spec 14255 142 14264
imp 1243 595
imp 1137 14266
= 1559 591
imp 14268 89
all 14269
imp 14270 89
all 14267
imp 14272 89
imp 14271 14273
= 1559 901
imp 14275 89
all 14276
imp 14277 89
imp 14274 89
imp 14279 89
imp 14278 14280
mp 14279 2830 2830
intro 14282
intro 14283
mp 14281 2830 14284
intro 14285
dne 14286
mp 14272 2830 2830
intro 14288
intro 14289
mp 14274 14287 14290
intro 14291
dne 14292
spec 14267 1 14293
* 1590 1
= 14295 14105
imp 14296 89
all 14297
imp 14298 89
imp 1739 89
= 142 0
imp 14301 89
imp 14254 291
imp 14302 14303
= 755 0
imp 14305 89
imp 14260 291
imp 14306 14307
all 14308
spec 1794 127 2830
spec 14309 1 14310
spec 14304 591 14311
mp 14300 14312 2830
= 1 1590
refl 330
law 14315
subst 14314 330 5 2830 14316
mp 14226 2830 2830
intro 14318
intro 14319
mp 14229 2830 14320
intro 14321
dne 14322
subst 14128 5 330 14317 14323
mp 14299 14313 14324
mp 1243 14294 14325
= 14295 3308
imp 14327 89
all 14328
imp 14329 89
spec 14304 755 14311
mp 14300 14331 2830
mp 14219 2830 2830
intro 14333
intro 14334
mp 14222 14235 14335
intro 14336
dne 14337
subst 14213 5 330 14317 14338
mp 14330 14332 14339
mp 595 14326 14340
mp 759 14265 14341
subst 14249 330 5 2830 14342
mp 14189 14245 14343
mp 14185 2830 14344
intro 14345
gen 14346
mp 337 14181 14347
intro 14348
dne 14349
mp 14146 2830 14350
intro 14351
gen 14352
mp 14124 14142 14353
intro 14354
dne 14355
mp 1827 2830 14356
intro 14357
= 1 1823
= 7863 0
spec 49 17 2830
subst 14360 0 5 7097 14361
refl 3988
law 14363
subst 14359 3988 0 14362 14364
spec 102 1 2830
subst 291 0 3988 14365 14366
mp 1827 2830 14367
intro 14368
mp 293 14358 14369
intro 14370
dne 14371
intro 14372
intro 14373
intro 14374
gen 14375
gen 14376
gen 14377
gen 14378
gen 14379
mp 1835 14096 14380
intro 14381
spec 332 1 2830
= 142 208
imp 14384 89
all 14385
spec 213 127 2830
mp 14300 14387 2830
= 163 17
* 163 208
= 14390 235
* 161 208
* 127 208
= 14392 14393
= 161 127
imp 14394 14395
* 8005 208
= 14397 236
= 8005 5
imp 14398 14399
all 14400
spec 244 163 2830
spec 14401 17 14402
spec 14396 1 14403
* 161 1
= 14405 330
* 161 755
= 14407 1
* 1686 5
* 3218 17
= 14410 1
spec 7599 17 7600
subst 14411 161 1818 14412 2830
* 5 2462
= 1 14410
* 2462 5
* 4499 17
= 14417 1
* 127 14140
* 142 1813
= 14420 1
* 3978 142
* 1818 1
* 17 1592
= 14423 14424
spec 5670 127 5671
spec 14425 142 14426
* 163 142
= 14407 3346
refl 14428
law 14430
subst 14429 163 3978 11690 14431
= 1 14407
* 142 70
= 14405 14434
* 1557 1
* 755 59
= 14436 14437
all 14438
spec 86 127 2830
spec 14439 5 14440
spec 14435 142 14441
subst 14433 14428 14419 14442 14431
subst 14421 14428 14422 14432 14443
subst 14421 14422 14414 14427 14444
* 127 1590
* 142 4221
= 14447 1592
spec 7599 5 7600
refl 14446
law 14450
subst 14448 1590 14140 14449 14451
* 4499 1
* 142 1559
= 14453 14454
spec 14439 142 14440
spec 14455 5 14456
subst 14418 14446 14419 14452 14457
subst 14418 14419 14414 14445 14458
= 14410 3348
refl 14409
law 14461
subst 14460 1686 2462 7601 14462
subst 14411 14416 14414 14459 14463
subst 14415 14409 14414 14464 14462
subst 14408 14422 14414 14427 14432
subst 14408 14414 14409 14465 14466
subst 14408 14409 1818 14413 14467
subst 14406 142 208 2830 14468
mp 14391 14404 14469
mp 14389 2830 14470
intro 14471
gen 14472
mp 14386 14388 14473
intro 14474
dne 14475
mp 288 14383 14476
intro 14477
mp 334 2830 14478
intro 14479
gen 14480
mp 1784 2830 14481
intro 14482
dne 14483
intro 14484
intro 14485
gen 14486
gen 14487
gen 14488
mp 1795 14382 14489
intro 14490
* 1686 1
= 14492 161
imp 14493 89
all 14494
imp 14495 89
spec 14494 1 2830
= 14409 1
* 127 70
* 142 163
= 14500 1592
refl 14499
law 14502
subst 14501 70 5 2830 14503
* 1 1823
= 1 14500
= 14500 1
* 127 3348
* 142 3978
= 14509 1
* 1 739
* 5 1686
= 14512 59
spec 11688 17 11689
refl 14511
law 14515
subst 14513 739 1823 14514 14516
* 7863 17
* 14140 1
* 5 1592
= 14519 14520
spec 85 127 3982
spec 14521 17 14522
* 330 17
* 1590 127
= 14525 7863
spec 11688 1 11689
refl 14524
law 14528
subst 14526 330 7863 14527 14529
= 1 14525
* 142 59
= 14295 14532
spec 14439 1 14440
spec 14533 17 14534
subst 14531 14524 14508 14535 14529
subst 14510 14524 14518 14530 14536
subst 14510 14518 14511 14523 14537
subst 14510 14511 14505 14517 14538
subst 14501 70 3348 11295 14503
subst 14507 14508 14505 14539 14540
subst 14506 14499 14505 14541 14503
* 1823 1
= 14416 1
* 17 7863
= 14419 1
* 3348 127
spec 3981 127 3983
* 70 127
= 14428 5332
refl 14549
law 14551
subst 14550 70 3348 11295 14552
= 1 14428
all 14533
spec 86 17 2830
spec 14555 1 14556
spec 5669 127 14557
subst 14554 14549 14545 14558 14552
subst 14546 14549 14547 14553 14559
subst 14546 14547 14505 14548 14560
* 17 330
= 14446 330
refl 14562
law 14564
subst 14563 330 7863 14527 14565
* 2462 1
* 127 1592
= 14567 14568
spec 14555 127 14556
spec 14569 1 14570
subst 14544 14562 14545 14566 14571
subst 14544 14545 14505 14561 14572
= 14409 64
refl 1781
law 14575
subst 14574 739 1823 14514 14576
subst 14498 14543 14505 14573 14577
subst 14498 14505 14499 14542 14578
subst 14498 14499 163 14504 14579
mp 1782 14497 14580
intro 14581
mp 14496 2830 14582
intro 14583
gen 14584
mp 290 2830 14585
intro 14586
dne 14587
intro 14588
gen 14589
gen 14590
gen 14591
mp 1789 14491 14592
intro 14593
imp 759 1509
all 14595
imp 14596 89
imp 258 14597
imp 14598 89
imp 14599 89
imp 880 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 4048 14605
= 25 142
imp 14607 89
all 14608
imp 14609 89
imp 14610 1774
all 14611
spec 1777 5 2830
spec 14612 5 14613
spec 14606 1 14614
spec 107 5 2830
mp 4033 14615 14616
gen 14617
gen 14618
mp 1780 14594 14619
intro 14620
= 25 394
imp 14622 89
all 14623
imp 14624 89
imp 14625 1774
all 14626
all 14627
imp 1777 14628
all 14629
= 25 0
imp 14631 89
all 14632
imp 14633 89
imp 14634 1774
all 14635
all 14636
ind 1777
imp 510 1447
all 14639
imp 14640 89
imp 92 14641
imp 14642 89
imp 14643 89
imp 258 14644
imp 14645 89
spec 1772 1 2830
= 70 17
imp 14648 89
all 14649
imp 14650 89
imp 510 510
imp 258 14652
all 14653
imp 14654 89
imp 14651 14655
imp 14656 89
imp 14657 89
imp 291 14658
imp 14659 89
spec 1445 5 2830
mp 14634 14661 2830
subst 515 5 0 14662 7096
spec 1455 1 2830
subst 14660 0 5 14663 14664
mp 14646 14647 14665
intro 14666
intro 14667
gen 14668
gen 14669
mp 14637 14638 14670
imp 1471 261
= 1474 17
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 806 14677
imp 14678 89
imp 876 14679
imp 14680 89
imp 14672 14681
imp 14682 89
imp 14683 89
all 14684
spec 1507 1 2830
spec 1506 5 14686
imp 1765 89
all 14688
imp 14689 89
imp 1643 89
all 14691
= 25 755
imp 14693 89
all 14694
imp 14695 89
imp 14696 1774
= 25 591
imp 14698 89
all 14699
imp 14700 89
imp 14701 1774
all 14702
spec 14703 1 2830
spec 14697 17 14704
= 7 434
imp 14706 89
all 14707
imp 14708 89
spec 247 1 2830
spec 246 127 14710
= 128 434
imp 14712 89
all 14713
imp 14714 89
imp 1012 201
imp 1745 14716
spec 2860 17 2861
spec 14717 394 14718
mp 14680 2830 2830
intro 14720
intro 14721
mp 14682 2830 14722
intro 14723
dne 14724
imp 10438 89
= 2 127
imp 14727 89
all 14728
imp 14729 89
imp 3244 302
imp 112 14731
spec 225 0 2830
spec 14732 17 14733
spec 112 17 2830
mp 14730 14734 14735
refl 0
law 14737
subst 206 0 17 2830 14738
mp 1471 2830 14739
intro 14740
mp 14726 14736 14741
mp 876 14725 14742
mp 806 2830 2830
intro 14744
intro 14745
mp 14678 14743 14746
intro 14747
dne 14748
mp 806 14719 14749
mp 14715 14750 2830
mp 14709 14711 14751
mp 754 14705 14752
imp 595 1627
all 14754
imp 14755 89
imp 880 14756
imp 14757 89
imp 14758 89
imp 759 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
spec 14762 1 2830
= 17 127
imp 14301 14766
= 298 755
imp 14768 89
all 14769
imp 14770 89
+ 1559 127
= 14772 142
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 1685 14777
imp 14778 89
imp 14771 14779
imp 14780 89
imp 14767 14781
imp 14782 89
imp 595 258
imp 880 14784
all 14785
imp 14786 89
imp 759 14787
imp 14788 89
imp 14789 89
imp 510 14790
imp 14791 89
imp 14792 14761
imp 14783 14793
= 5 142
imp 14305 14795
= 298 591
imp 14797 89
all 14798
imp 14799 89
+ 6326 17
= 14801 755
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 1059 14806
imp 14807 89
imp 14800 14808
imp 14809 89
imp 14796 14810
imp 14811 89
imp 1243 258
imp 510 14813
all 14814
imp 14815 89
imp 595 14816
imp 14817 89
imp 14818 89
imp 258 14819
imp 14820 89
imp 1243 14784
all 14822
imp 14823 89
imp 759 14824
imp 14825 89
imp 14826 89
imp 595 14827
imp 14828 89
imp 14821 14829
imp 14812 14830
all 14831
= 591 0
imp 14833 1740
= 298 901
imp 14835 89
all 14836
imp 14837 89
+ 4848 17
= 14839 127
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 1286 14844
imp 14845 89
imp 14838 14846
imp 14847 89
imp 14834 14848
imp 14849 89
imp 1137 258
imp 510 14851
all 14852
imp 14853 89
imp 1243 14854
imp 14855 89
imp 14856 89
imp 258 14857
imp 14858 89
imp 1137 1518
all 14860
imp 14861 89
imp 510 14862
imp 14863 89
imp 14864 89
imp 1243 14865
imp 14866 89
imp 14859 14867
imp 14850 14868
all 14869
all 14870
spec 1770 127 2830
spec 14871 17 14872
spec 14832 5 14873
spec 14794 1 14874
mp 1757 14875 2830
mp 1643 14876 2830
mp 1765 14765 14877
intro 14878
mp 14764 2830 14879
intro 14880
gen 14881
mp 14692 14753 14882
intro 14883
dne 14884
mp 14690 2830 14885
intro 14886
gen 14887
mp 14685 14687 14888
intro 14889
dne 14890
mp 1774 2830 14891
intro 14892
subst 14660 0 5 7097 14664
mp 14646 14647 14894
intro 14895
mp 1774 2830 14896
intro 14897
mp 293 14893 14898
intro 14899
dne 14900
intro 14901
gen 14902
gen 14903
intro 14904
gen 14905
mp 14630 14671 14906
mp 1778 14621 14907
intro 14908
imp 759 14784
all 14910
imp 14911 89
imp 759 14912
imp 14913 89
imp 14914 89
imp 880 14915
imp 14916 89
imp 14917 14761
imp 595 1509
all 14919
imp 14920 89
imp 258 14921
imp 14922 89
imp 14923 89
imp 759 14924
imp 14925 89
imp 510 14784
all 14927
imp 14928 89
imp 759 14929
imp 14930 89
imp 14931 89
imp 258 14932
imp 14933 89
imp 14926 14934
all 14935
spec 1529 17 2830
spec 14936 127 14937
spec 14918 1 14938
+ 142 1559
= 1568 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
+ 142 8027
+ 755 6326
= 14948 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14792 14917
imp 14956 14957
+ 755 5334
+ 127 4848
= 14959 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 759 14813
all 14968
imp 14969 89
imp 595 14970
imp 14971 89
imp 14972 89
imp 880 14973
imp 14974 89
imp 14975 14821
imp 14967 14976
all 14977
+ 142 4863
+ 127 3226
= 14979 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 880 14851
all 14988
imp 14989 89
imp 1243 14990
imp 14991 89
imp 14992 89
imp 510 14993
imp 14994 89
imp 14995 14859
imp 14987 14996
all 14997
all 14998
spec 1648 127 2830
spec 14999 5 15000
spec 14978 17 15001
spec 14958 1 15002
imp 14301 1472
+ 1559 5
= 15005 142
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 1695 15010
imp 15011 89
imp 14771 15012
imp 15013 89
imp 15004 15014
imp 15015 89
+ 17 8027
= 15017 14949
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15016 15024
imp 292 2502
= 1492 755
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 317 15031
imp 15032 89
imp 443 15033
imp 15034 89
imp 15026 15035
imp 15036 89
+ 591 330
= 1545 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15037 15045
all 15046
spec 1737 17 2830
spec 15047 127 15048
spec 15025 5 15049
mp 1757 15050 2830
mp 14947 15003 15051
mp 1643 15052 2830
mp 1635 14939 15053
intro 15054
intro 15055
gen 15056
gen 15057
gen 15058
gen 15059
mp 1771 14909 15060
intro 15061
imp 1471 206
+ 163 1
= 15064 142
imp 15065 89
imp 1654 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 876 15071
imp 15072 89
imp 15063 15073
imp 15074 89
imp 15075 89
all 15076
= 1457 755
imp 15078 89
imp 806 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 443 15084
imp 15085 89
imp 1672 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
spec 1680 17 2830
spec 15091 5 15092
+ 755 1592
= 1591 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
spec 15099 1 2830
+ 5 70
+ 127 10383
= 15103 15104
spec 1729 0 2830
= 1545 1
+ 163 17
= 15108 1
* 127 0
+ 142 15110
= 1 15111
= 15111 1
add0 127
law 15114
= 15111 143
mul0 17
law 15117
refl 15104
law 15119
subst 15116 10383 0 15118 15120
subst 15113 9274 127 15115 15121
subst 15112 15104 127 15122 15120
= 5 127
imp 1471 15124
+ 330 17
= 15126 142
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 1116 15131
imp 15132 89
imp 876 15133
imp 15134 89
imp 15125 15135
imp 15136 89
imp 1739 292
= 162 755
imp 15139 89
imp 1695 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 750 15145
imp 15146 89
imp 15138 15147
imp 15148 89
imp 1739 2502
+ 1592 5
= 15151 755
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 1654 15156
imp 15157 89
imp 750 15158
imp 15159 89
imp 15150 15160
imp 15161 89
imp 15162 15065
imp 15149 15163
imp 14301 292
= 4222 591
imp 15166 89
imp 10896 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 14771 15172
imp 15173 89
imp 15165 15174
imp 15175 89
imp 14301 5335
= 15005 591
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 1695 15182
imp 15183 89
imp 14771 15184
imp 15185 89
imp 15177 15186
imp 15187 89
imp 15188 1697
imp 15176 15189
all 15190
= 1655 901
imp 15192 89
imp 1654 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 876 15198
imp 15199 89
imp 1650 15200
imp 15201 89
imp 1471 3349
= 1474 901
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 806 15208
imp 15209 89
imp 876 15210
imp 15211 89
imp 15203 15212
imp 15213 89
= 1457 591
imp 15214 15215
imp 15202 15216
all 15217
all 15218
spec 1725 127 2830
spec 15219 17 15220
spec 15191 1 15221
spec 15164 5 15222
mp 15075 15223 2830
mp 15137 15224 2830
subst 15109 127 15104 15123 15225
+ 3348 5
= 1 15108
= 15108 42
refl 1492
law 15230
subst 15229 70 3348 11295 15231
subst 15228 1492 15227 15232 15231
+ 5 3348
spec 7906 3348 7907
= 1545 25
refl 15103
law 15237
subst 15236 70 3348 11295 15238
subst 15107 15234 15227 15235 15239
subst 15107 15227 1492 15233 15240
subst 15107 1492 15104 15226 15241
mp 15105 15106 15242
intro 15243
mp 1731 15102 15244
intro 15245
mp 15101 2830 15246
intro 15247
gen 15248
mp 15077 15093 15249
intro 15250
dne 15251
intro 15252
gen 15253
gen 15254
gen 15255
mp 1738 15062 15256
intro 15257
imp 1739 1471
= 3130 755
imp 15260 89
imp 1695 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 750 15266
imp 15267 89
imp 15259 15268
imp 15269 89
imp 15162 1659
imp 15270 15271
imp 750 15272
imp 15188 1700
imp 15176 15274
imp 14771 15275
all 15276
imp 15215 89
imp 806 15278
imp 15279 89
imp 15214 15280
imp 15202 15281
imp 876 15282
all 15283
all 15284
spec 1719 127 2830
spec 15285 17 15286
spec 15277 5 15287
spec 15273 1 15288
mp 876 15289 14742
mp 1666 15290 2830
mp 1485 15291 2830
mp 1458 2830 2830
intro 15293
intro 15294
mp 1460 15292 15295
intro 15296
dne 15297
mp 1458 2830 15298
intro 15299
= 828 1
mp 1473 2830 2830
intro 15302
intro 15303
mp 1484 2830 15304
intro 15305
dne 15306
mp 1471 15307 2830
= 828 13
= 739 3348
subst 15310 17 0 2830 13782
subst 6506 8741 0 6810 15311
refl 1457
law 15313
subst 15309 69 0 15312 15314
subst 15301 2 1 10422 15315
subst 15301 1 127 15308 15316
mp 1458 2830 15317
intro 15318
mp 1790 15300 15319
intro 15320
dne 15321
intro 15322
intro 15323
gen 15324
gen 15325
gen 15326
gen 15327
mp 1726 15258 15328
intro 15329
mp 1663 2830 2830
intro 15331
intro 15332
mp 1665 2830 15333
intro 15334
dne 15335
mp 876 15336 2830
= 828 142
imp 15338 89
imp 1745 15339
imp 15340 89
= 1746 755
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 1745 15346
imp 15347 89
imp 1685 15343
imp 15349 89
= 3221 591
imp 15351 89
imp 10896 15352
imp 15353 89
= 127 1
imp 1740 89
imp 15355 15356
+ 1686 5
= 15358 755
imp 15359 89
imp 894 15360
imp 15361 89
= 480 591
imp 15363 89
all 15364
imp 15365 89
+ 3218 17
= 15367 591
imp 15368 89
imp 15366 15369
imp 15370 89
+ 1557 1
= 15372 591
imp 15373 89
imp 10896 15374
imp 15375 89
= 142 5
imp 15377 1703
imp 15378 89
imp 15376 15379
imp 15371 15380
= 435 901
imp 15382 89
all 15383
imp 15384 89
+ 2546 127
= 15386 901
imp 15387 89
imp 15385 15388
imp 15389 89
+ 8027 1
= 15391 901
imp 15392 89
imp 10990 15393
imp 15394 89
= 755 5
imp 15355 89
imp 15396 15397
imp 15398 89
imp 15395 15399
imp 15390 15400
all 15401
= 480 1066
imp 15403 89
all 15404
imp 15405 89
+ 2778 17
= 15407 1066
imp 15408 89
imp 15406 15409
imp 15410 89
= 7 1066
imp 15412 89
all 15413
imp 15414 89
+ 5334 1
= 15416 1066
imp 15417 89
imp 15415 15418
imp 15419 89
= 591 5
imp 15421 1703
imp 15422 89
imp 15420 15423
imp 15411 15424
all 15425
all 15426
= 480 1099
imp 15428 89
all 15429
imp 15430 89
+ 7683 17
= 15432 1099
imp 15433 89
imp 15431 15434
imp 15435 89
= 5701 1099
imp 15437 89
imp 5021 15438
imp 15439 89
imp 15440 1705
imp 15436 15441
all 15442
all 15443
all 15444
= 1687 1916
imp 15446 89
imp 1685 15447
imp 15448 89
= 1696 1916
imp 15450 89
imp 1695 15451
imp 15452 89
imp 15453 1705
imp 15449 15454
all 15455
all 15456
all 15457
all 15458
spec 1712 755 2830
spec 15459 142 15460
spec 15445 127 15461
spec 15427 5 15462
spec 15402 1 15463
spec 15381 17 15464
mp 15362 15465 2830
mp 15350 15466 2830
mp 1740 2830 2830
intro 15468
intro 15469
mp 15357 15467 15470
intro 15471
dne 15472
subst 15354 5 17 15473 2830
intro 15474
mp 1685 2830 2830
mp 15342 15476 2830
intro 15477
mp 15350 15475 15478
mp 1691 2830 15479
intro 15480
gen 15481
mp 15344 2830 15482
intro 15483
dne 15484
intro 15485
mp 15345 2830 2830
intro 15487
intro 15488
mp 15347 2830 15489
intro 15490
dne 15491
mp 15345 15486 15492
intro 15493
mp 1745 2830 2830
intro 15495
intro 15496
mp 15347 2830 15497
intro 15498
dne 15499
mp 1745 15494 15500
intro 15501
imp 1739 14795
imp 750 15348
imp 15504 89
imp 15503 15505
mp 15504 2830 2830
intro 15507
intro 15508
mp 15506 2830 15509
intro 15510
dne 15511
mp 750 15512 2830
mp 15348 15502 15513
intro 15514
mp 1656 2830 2830
intro 15516
intro 15517
mp 1658 2830 15518
intro 15519
dne 15520
mp 1656 15515 15521
intro 15522
mp 1654 2830 2830
intro 15524
intro 15525
mp 1658 2830 15526
intro 15527
dne 15528
mp 1654 15523 15529
intro 15530
mp 1659 15531 2830
mp 15341 2830 15532
intro 15533
gen 15534
mp 1661 15337 15535
intro 15536
dne 15537
intro 15538
intro 15539
intro 15540
gen 15541
gen 15542
gen 15543
gen 15544
mp 1720 15330 15545
intro 15546
= 755 208
imp 15548 89
all 15549
spec 729 142 2830
= 298 394
imp 15552 89
all 15553
imp 15554 89
= 298 434
imp 15556 89
all 15557
imp 15558 89
= 435 5
imp 15560 89
all 15561
imp 15562 89
imp 15563 302
imp 15559 15564
spec 3260 183 3261
spec 15565 142 15566
imp 112 655
spec 190 0 2830
spec 15568 17 15569
mp 14730 15570 14735
mp 15555 15567 15571
intro 15476
intro 15573
mp 1690 2830 15574
intro 15575
dne 15576
mp 1685 15572 15577
mp 14771 15551 15578
= 142 17
imp 1701 89
imp 15580 15581
imp 15582 89
= 435 6
imp 15584 89
all 15585
imp 15586 89
* 208 142
+ 15588 127
= 15589 591
imp 15590 89
imp 15587 15591
imp 15592 89
+ 8786 5
= 15594 591
imp 15595 89
imp 188 15596
imp 15597 89
= 128 755
imp 15599 89
all 15600
imp 15601 89
= 9605 127
imp 15603 89
all 15604
imp 15605 89
= 8 591
imp 15607 89
all 15608
imp 15609 89
imp 15610 5387
imp 12057 15611
spec 229 142 2830
spec 15612 17 15613
= 480 183
imp 15615 89
all 15616
imp 15617 89
+ 8790 17
= 15619 901
+ 58 142
= 15621 901
imp 15622 754
imp 15620 15623
imp 15618 15624
= 435 394
imp 15626 89
all 15627
imp 15628 89
* 183 5
+ 15630 127
= 15631 1066
* 183 1
+ 15633 755
= 15634 1066
imp 15635 219
imp 15632 15636
imp 15629 15637
all 15638
= 2729 434
imp 15640 89
all 15641
imp 15642 89
+ 4807 142
= 15644 1099
= 964 1099
imp 15646 219
imp 15645 15647
imp 15643 15648
all 15649
all 15650
= 946 1916
= 949 1916
imp 15653 219
imp 15652 15654
imp 944 15655
all 15656
all 15657
all 15658
= 946 2076
= 949 2076
imp 15661 219
imp 15660 15662
imp 944 15663
all 15664
all 15665
all 15666
all 15667
spec 958 591 2830
spec 15668 1 15669
spec 15659 5 15670
spec 15651 127 15671
spec 15639 17 15672
spec 15625 142 15673
mp 188 15674 2830
mp 15595 15675 2830
mp 15590 15676 2830
mp 15606 15614 15677
= 2729 183
imp 15679 89
all 15680
imp 15681 89
* 6 755
+ 15683 142
= 15684 901
+ 58 17
= 15686 901
imp 15687 15610
imp 15685 15688
imp 15682 15689
= 3732 394
imp 15691 89
all 15692
imp 15693 89
+ 15630 755
= 15695 1066
+ 15633 127
= 15697 1066
imp 15698 219
imp 15696 15699
imp 15694 15700
all 15701
= 4097 434
imp 15703 89
all 15704
imp 15705 89
+ 4807 591
= 15707 1099
imp 15708 15647
imp 15706 15709
all 15710
all 15711
spec 15659 127 15670
spec 15712 5 15713
spec 15702 142 15714
spec 15690 17 15715
mp 15587 15716 2830
mp 15590 15717 2830
mp 15595 15718 2830
mp 15602 15678 15719
mp 15580 2830 15720
+ 15588 5
= 15589 15722
= 9904 42
imp 15724 15580
= 9606 13
imp 15726 15396
all 15727
spec 46 127 2830
spec 15728 5 15729
spec 15725 15588 15730
= 15684 1
= 901 1
= 15619 15686
subst 5335 142 17 15720 5643
refl 15594
law 15736
subst 15734 17 142 15735 15737
= 1 15619
subst 15739 15594 591 2830 15737
subst 15733 15594 15722 15738 15740
subst 15732 591 15722 15741 2830
mp 15723 15731 15742
mp 1701 15721 15743
intro 15744
intro 15745
mp 15595 2830 2830
intro 15747
intro 15748
mp 15597 2830 15749
intro 15750
dne 15751
mp 15595 15746 15752
intro 15753
mp 188 2830 2830
intro 15755
intro 15756
mp 15597 2830 15757
intro 15758
dne 15759
mp 188 15754 15760
intro 15761
+ 7863 17
= 15763 901
imp 15764 89
imp 2857 15765
imp 15766 89
subst 15767 755 208 2830 2830
mp 15598 15762 15768
intro 15769
mp 15590 2830 2830
intro 15771
intro 15772
mp 15592 2830 15773
intro 15774
dne 15775
mp 15590 15770 15776
intro 15777
mp 15587 2830 2830
intro 15779
intro 15780
mp 15592 2830 15781
intro 15782
dne 15783
mp 15587 15778 15784
intro 15785
= 2729 5
imp 15787 89
all 15788
imp 15789 89
+ 3346 142
= 15791 901
imp 15792 89
imp 15790 15793
imp 15794 89
subst 15795 755 208 2830 2830
mp 15593 15786 15796
mp 15583 2830 15797
intro 15798
gen 15799
mp 15550 15579 15800
intro 15801
dne 15802
intro 15803
intro 15804
gen 15805
gen 15806
gen 15807
gen 15808
gen 15809
gen 15810
mp 1713 15547 15811
intro 15812
= 1457 142
imp 15814 89
imp 806 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 302 15823
spec 1469 5 2830
spec 15824 1 15825
spec 14732 1 14733
mp 112 15827 2865
subst 206 0 1 2830 14738
mp 206 2830 15829
intro 15830
mp 3244 15828 15831
mp 302 15826 15832
imp 15077 89
imp 1739 206
imp 1700 89
all 15836
imp 15837 89
imp 750 15838
imp 15839 89
imp 15835 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
spec 15843 5 2830
imp 1659 15270
imp 1700 15176
all 15848
imp 15280 15202
all 15850
all 15851
spec 1670 127 2830
spec 15852 17 15853
spec 15849 5 15854
spec 15847 1 15855
mp 1461 15856 2830
mp 1666 15846 15857
intro 15858
mp 15845 2830 15859
intro 15860
gen 15861
mp 1463 2830 15862
intro 15863
dne 15864
mp 15834 2830 15865
intro 15866
gen 15867
mp 1466 15833 15868
intro 15869
dne 15870
mp 1679 2830 15871
intro 15872
= 0 0
imp 206 15874
+ 10382 1
= 15876 17
imp 15877 89
imp 317 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 302 15883
imp 15884 89
imp 15875 15885
imp 15886 89
spec 1677 0 2830
intro 14738
mp 15875 2830 15889
spec 3245 1 3246
mp 302 15891 2830
mp 3243 15892 6702
intro 15893
dne 15894
intro 15895
mp 15884 15890 15896
intro 15897
mp 15887 15888 15898
intro 15899
mp 1679 2830 15900
intro 15901
mp 207 15873 15902
intro 15903
dne 15904
gen 15905
gen 15906
mp 1681 15813 15907
intro 15908
= 298 183
imp 15910 89
all 15911
imp 15912 89
imp 201 302
imp 15913 15914
spec 3260 208 3261
spec 15915 17 15916
spec 15568 1 15569
mp 112 15918 2865
mp 655 15917 15919
mp 1460 2830 14746
intro 15921
dne 15922
mp 806 15920 15923
mp 876 10439 15924
mp 10438 15925 10450
intro 15926
dne 15927
intro 15928
mp 1650 2830 15929
spec 1660 1 2830
mp 1461 15931 2830
intro 15932
intro 15933
mp 1663 15930 15934
intro 15935
intro 15936
gen 15937
gen 15938
gen 15939
gen 15940
mp 1671 15909 15941
intro 15942
+ 127 69
+ 0 70
= 15944 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
spec 1555 1 2830
spec 1554 5 15953
+ 142 69
= 15955 15945
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
+ 142 70
= 15944 15963
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
+ 142 163
+ 755 330
= 15971 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
+ 755 163
+ 17 330
= 15980 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
= 15971 15981
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15988 15995
imp 15979 15996
+ 755 1590
= 15998 1602
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
= 15998 1593
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 1600 16012
imp 16005 16013
all 16014
spec 1588 1 2830
spec 1587 5 16016
spec 16015 17 16017
spec 15997 0 16018
+ 127 70
= 15955 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
= 1545 15972
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 15988 16034
spec 1612 1 2830
spec 1611 17 16036
spec 16035 5 16037
= 70 755
imp 16039 89
all 16040
imp 16041 89
+ 755 8027
+ 17 6326
= 16043 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 16051 15988
imp 16042 16052
= 330 591
imp 16054 89
all 16055
imp 16056 89
+ 127 5334
+ 17 4848
= 16058 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 1600
imp 16057 16067
all 16068
spec 1622 1 2830
spec 1621 127 16070
spec 16069 17 16071
spec 16053 5 16072
mp 1632 2830 2830
intro 16074
intro 16075
mp 1634 2830 16076
intro 16077
dne 16078
mp 880 2830 2830
intro 16080
intro 16081
mp 1631 16079 16082
intro 16083
dne 16084
mp 880 16073 16085
mp 1567 16086 2830
mp 16027 16038 16087
mp 15970 16019 16088
spec 1625 1 2830
spec 1624 17 16090
mp 510 2830 2830
intro 16092
intro 16093
mp 1634 2830 16094
intro 16095
dne 16096
mp 510 16091 16097
mp 15962 16089 16098
mp 15952 15954 16099
mp 258 2830 16100
mp 880 2830 16085
imp 595 510
imp 759 16103
all 16104
imp 16105 89
imp 16042 16106
imp 16107 89
imp 16108 89
imp 10105 16109
mp 16108 2830 2830
intro 16111
intro 16112
mp 16110 2830 16113
intro 16114
dne 16115
mp 16105 2830 2830
intro 16117
intro 16118
mp 16107 16116 16119
intro 16120
dne 16121
spec 16104 1 16122
+ 755 69
= 16124 15945
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
spec 1554 127 15953
= 16124 15963
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
+ 591 163
= 16140 15972
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
= 16140 15981
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 15988 16154
imp 16147 16155
+ 901 1590
= 16157 1602
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
= 16157 1593
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 1600 16171
imp 16164 16172
all 16173
spec 1587 127 16016
spec 16174 17 16175
spec 16156 0 16176
+ 755 70
= 15955 16178
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
spec 16035 127 16037
= 70 591
imp 16187 89
all 16188
imp 16189 89
= 14959 16059
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 15988
imp 16190 16198
= 330 901
imp 16200 89
all 16201
imp 16202 89
+ 127 4863
+ 17 3226
= 16204 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 1600
imp 16203 16213
all 16214
spec 1621 142 16070
spec 16215 17 16216
spec 16199 127 16217
mp 759 16218 2830
+ 142 6326
= 16043 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
+ 591 5334
= 16228 16059
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
+ 17 5334
+ 591 4848
= 16236 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16235 16244
+ 17 4863
= 16246 14980
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16212 16253
all 16254
spec 1612 142 2830
spec 16255 127 16256
spec 16245 17 16257
mp 16227 16258 2830
mp 14956 16219 16259
mp 16185 16186 16260
mp 16139 16177 16261
mp 510 16091 2830
mp 15962 16262 16263
mp 16131 16132 16264
mp 880 16123 16265
mp 759 16266 2830
intro 16267
intro 16268
gen 16269
mp 1637 16102 16270
intro 16271
mp 1640 16101 16272
intro 16273
intro 16274
intro 16275
gen 16276
gen 16277
gen 16278
gen 16279
mp 1649 15943 16280
intro 16281
+ 0 1592
= 1591 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
+ 17 15110
= 16291 1546
imp 16292 89
all 16293
imp 16294 89
spec 16288 0 2830
+ 5 10383
= 16297 15945
spec 16293 1 2830
= 16291 1
= 163 1
+ 0 163
= 1 16302
= 16302 1
+ 0 3348
spec 3 3348 2830
= 16302 2
refl 15945
law 16308
subst 16307 70 3348 11295 16309
subst 16304 16305 3348 16306 16310
subst 16303 15945 3348 16311 16309
subst 16301 3348 15945 16312 11295
subst 14043 70 5 2830 14045
subst 1702 70 15945 16313 16314
= 16291 25
refl 16297
law 16317
subst 16316 10383 0 15118 16318
subst 16300 7912 5 7918 16319
subst 16300 5 15945 16315 16320
mp 16298 16299 16321
intro 16322
mp 16295 16296 16323
intro 16324
mp 16290 2830 16325
intro 16326
gen 16327
mp 290 2830 16328
intro 16329
dne 16330
intro 16331
gen 16332
gen 16333
mp 1626 16282 16334
intro 16335
+ 127 6326
= 14948 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
+ 142 4848
= 14959 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
+ 591 4863
+ 755 3226
= 16353 16354
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
* 901 739
+ 755 16362
= 16363 16345
imp 16364 89
all 16365
imp 16366 89
spec 16359 69 2830
* 591 69
+ 142 16369
* 591 70
+ 127 16371
= 16370 16372
spec 16365 70 2830
= 16363 1
* 13832 5
+ 142 16376
* 5652 17
+ 755 16378
= 16379 1
+ 755 13832
= 16381 1
= 14948 1
+ 127 14256
* 5652 5
+ 142 16385
= 16386 1
* 17 591
* 1 16388
+ 16389 127
* 901 163
+ 142 16391
= 1 16392
= 16392 1
+ 127 16389
spec 9905 16389 9906
= 16392 143
= 16391 1
* 591 3348
= 5323 1
* 1 13832
= 5653 59
spec 6359 17 6360
refl 16401
law 16404
subst 16402 13832 16388 16403 16405
* 6399 17
* 5661 1
* 5 4848
= 16408 16409
spec 85 591 3982
spec 16410 17 16411
* 6326 17
= 5674 7863
spec 6359 1 6360
refl 16413
law 16416
subst 16414 6326 6399 16415 16417
= 1 5674
spec 4867 1 4868
spec 6337 17 16420
subst 16419 16413 16399 16421 16417
subst 16400 16413 16407 16418 16422
subst 16400 16407 16401 16412 16423
subst 16400 16401 16389 16406 16424
= 16391 4848
refl 16371
law 16427
subst 16426 70 3348 11295 16428
subst 16398 16399 16389 16425 16429
refl 16372
law 16431
subst 16397 16371 16389 16430 16432
subst 16394 16395 16390 16396 16433
subst 16393 16372 16390 16434 16432
= 16386 143
= 16385 1
* 16388 1
* 5648 5
= 16439 1
* 17 6399
* 127 5661
= 16442 1
* 3348 591
spec 3981 591 3983
* 70 591
* 163 901
= 16447 4951
refl 16446
law 16449
subst 16448 70 3348 11295 16450
= 1 16447
spec 5669 591 14557
subst 16452 16446 16441 16453 16450
subst 16443 16446 16444 16451 16454
subst 16443 16444 16389 16445 16455
* 17 6326
* 127 5334
= 16458 330
refl 16457
law 16460
subst 16459 6326 6399 16415 16461
* 5648 1
* 127 4848
= 16463 16464
spec 14555 591 14556
spec 16465 1 16466
subst 16440 16457 16441 16462 16467
subst 16440 16441 16389 16456 16468
= 16385 64
refl 14256
law 16471
subst 16470 13832 16388 16403 16472
subst 16437 16438 16389 16469 16473
refl 16384
law 16475
subst 16436 14256 16389 16474 16476
subst 16387 16395 16390 16396 16477
subst 16387 16390 16372 16435 16478
+ 142 64
= 14948 16480
= 1 5652
refl 13832
law 16483
subst 16482 13832 755 2830 16484
refl 1560
law 16486
subst 16481 755 13832 16485 16487
subst 16383 16384 16372 16479 16488
subst 16382 1560 16372 16489 2830
+ 755 3348
= 16379 16491
refl 16377
law 16493
subst 16492 13832 755 2830 16494
subst 16380 1558 16372 16490 16495
* 5 16388
+ 16497 142
= 1 16379
+ 142 16497
spec 9607 16497 9608
= 16379 9605
= 16378 1
* 16388 5
* 5648 17
= 16505 1
* 5 591
* 17 16507
* 17 901
* 127 16509
= 16510 1
* 3988 591
= 14543 14562
spec 5670 17 5671
spec 16513 591 16514
* 69 591
* 739 901
= 16517 4951
refl 16516
law 16519
subst 16518 69 3988 13808 16520
= 1 16517
= 1781 14499
spec 14555 5 14556
spec 16523 591 16524
subst 16522 16516 16508 16525 16520
subst 16511 16516 16512 16521 16526
subst 16511 16512 16497 16515 16527
* 17 8027
* 901 17
* 127 16530
= 16531 330
spec 6359 5 6360
refl 16529
law 16534
subst 16532 8027 16507 16533 16535
spec 16465 5 16466
subst 16506 16529 16508 16536 16537
subst 16506 16508 16497 16528 16538
= 16378 3348
refl 16376
law 16541
subst 16540 13832 16388 16403 16542
subst 16503 16504 16497 16539 16543
subst 16502 16376 16497 16544 16494
subst 16380 16500 16498 16501 16545
subst 16499 16377 16498 16546 16494
= 16363 9605
= 16362 1
* 591 3988
* 901 1823
= 16551 1
* 5 13832
* 17 5652
= 16554 70
refl 16553
law 16556
subst 16555 13832 16388 16403 16557
* 16507 17
* 16509 1
* 17 4848
= 16560 16561
spec 5670 591 5671
spec 16562 17 16563
* 8027 17
* 16530 127
= 16566 7863
refl 16565
law 16568
subst 16567 8027 16507 16533 16569
= 1 16566
* 16530 1
* 901 70
= 16572 16573
spec 4867 5 4868
spec 16574 17 16575
subst 16571 16565 16550 16576 16569
subst 16552 16565 16559 16570 16577
subst 16552 16559 16553 16564 16578
subst 16552 16553 16497 16558 16579
= 16362 4848
refl 16369
law 16582
subst 16581 69 3988 13808 16583
subst 16549 16550 16497 16580 16584
refl 16370
law 16586
subst 16548 16369 16497 16585 16587
subst 16375 16500 16498 16501 16588
subst 16375 16498 16377 16547 16589
subst 16375 16377 16372 16496 16590
mp 16373 16374 16591
intro 16592
mp 16367 16368 16593
intro 16594
mp 16361 2830 16595
intro 16596
gen 16597
mp 1563 2830 16598
intro 16599
dne 16600
mp 16352 2830 16601
intro 16602
gen 16603
mp 1566 2830 16604
intro 16605
dne 16606
mp 16344 2830 16607
intro 16608
gen 16609
mp 1616 2830 16610
intro 16611
dne 16612
intro 16613
intro 16614
gen 16615
gen 16616
gen 16617
gen 16618
mp 1623 16336 16619
intro 16620
spec 14954 1 2830
= 1593 1591
spec 14942 5 2830
+ 142 4221
= 1 16625
refl 1591
law 16627
subst 16626 1591 1593 2830 16628
mp 16623 16624 16629
intro 16630
mp 14944 16622 16631
intro 16632
mp 14956 2830 16633
intro 16634
gen 16635
mp 1596 2830 16636
intro 16637
dne 16638
mp 14947 2830 16639
intro 16640
gen 16641
mp 1599 2830 16642
intro 16643
dne 16644
intro 16645
gen 16646
gen 16647
gen 16648
mp 1613 16621 16649
intro 16650
= 16043 16337
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
= 16228 16345
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
+ 901 4863
= 16666 16354
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
+ 1066 4927
+ 591 3291
= 16674 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
* 1066 148
+ 901 16683
= 16684 16354
imp 16685 89
all 16686
imp 16687 89
spec 16680 150 2830
* 901 150
+ 591 16690
* 901 25
+ 142 16692
= 16691 16693
spec 16686 25 2830
= 16684 1
+ 591 5652
+ 16697 5334
+ 901 5654
+ 16699 5645
= 16700 1
+ 755 16530
+ 16702 5334
+ 591 7683
+ 16704 5645
= 16705 1
+ 14959 16530
+ 591 5645
+ 16708 7683
= 16709 1
+ 16345 16530
+ 755 4863
+ 16712 7683
= 16713 1
+ 16509 142
+ 4951 16715
* 1066 150
+ 755 16717
= 1 16718
= 16718 1
+ 4951 16509
+ 142 16721
* 5 1066
* 127 1066
+ 16723 16724
+ 755 16725
= 16726 1
+ 142 16509
+ 4951 16728
+ 755 16724
+ 16723 16730
+ 16723 1
= 16731 16732
spec 9607 16509 9608
refl 16729
law 16735
subst 16733 16728 16715 16734 16736
+ 755 16732
+ 16723 9605
= 16738 16739
spec 9620 4951 9621
spec 16740 16509 16741
subst 16727 16729 16716 16737 16742
= 16718 9605
= 16717 1
* 901 42
* 1066 7861
= 16747 1
+ 4848 16530
+ 4863 7683
= 16750 1
+ 4951 16530
+ 16723 7683
= 16753 16732
spec 4896 17 4897
refl 16752
law 16756
subst 16754 16530 16509 16755 16757
+ 1 7683
= 16750 16759
spec 4896 1 4897
refl 16749
law 16762
subst 16760 4848 4951 16761 16763
subst 16751 16752 16721 16758 16764
* 1066 8
+ 4863 3226
= 16766 16767
* 1099 8
+ 4927 3291
= 16769 16770
all 16771
spec 74 901 2830
spec 16772 1 16773
spec 16768 17 16774
subst 16748 16749 16721 16765 16775
= 16717 3226
spec 7879 1 7880
refl 16692
law 16779
subst 16777 25 42 16778 16780
subst 16745 16746 16721 16776 16781
refl 16693
law 16783
subst 16744 16692 16721 16782 16784
subst 16720 16722 16716 16743 16785
subst 16719 16693 16716 16786 16784
+ 4951 142
+ 16788 16509
+ 16723 755
+ 16790 16724
= 16791 1
+ 16790 1
= 16793 16739
* 17 1099
+ 16795 5
+ 16796 1
+ 16795 8
= 16797 16798
all 16799
spec 23 4951 2830
spec 16800 142 16801
spec 16794 16509 16802
subst 16792 16729 16716 16737 16803
+ 16788 16530
+ 16790 7683
= 16806 16793
refl 16805
law 16808
subst 16807 16530 16509 16755 16809
= 16713 16759
= 16712 1
+ 142 4951
spec 9607 4951 9608
= 16712 9605
refl 16345
law 16816
subst 16815 4848 4951 16761 16817
subst 16812 16813 16788 16814 16818
refl 16711
law 16820
subst 16811 16345 16788 16819 16821
subst 16714 16805 16789 16810 16822
subst 16714 16789 16716 16804 16823
subst 16714 16716 16693 16787 16824
= 16709 16759
refl 16707
law 16827
subst 16826 14959 16345 2830 16828
subst 16710 16711 16693 16825 16829
+ 16509 755
+ 5661 16831
= 1 16709
+ 5661 755
+ 16834 16509
+ 5663 591
+ 16836 16724
= 16837 1
+ 755 16509
+ 5661 16839
+ 591 16724
+ 5663 16841
+ 5663 1
= 16842 16843
+ 1 591
= 9617 16845
spec 15 755 2830
spec 16846 16509 16847
refl 16840
law 16849
subst 16844 16839 16831 16848 16850
+ 16836 1
+ 5663 9617
= 16852 16853
* 127 1099
+ 16855 5
+ 16856 1
+ 16855 8
= 16857 16858
all 16859
spec 23 5661 2830
spec 16860 755 16861
spec 16854 16509 16862
subst 16838 16840 16832 16851 16863
+ 16834 16530
+ 16836 7683
= 16866 16852
refl 16865
law 16868
subst 16867 16530 16509 16755 16869
= 16708 1
+ 755 5661
spec 16846 5661 16847
= 16708 9617
refl 14959
law 16875
subst 16874 5334 5661 5676 16876
subst 16871 16872 16834 16873 16877
subst 16826 14959 16834 16878 16828
subst 16710 16865 16835 16870 16879
subst 16710 16835 16832 16864 16880
subst 16833 16707 16832 16881 16828
+ 16831 5661
+ 16724 591
+ 16884 5663
= 16885 1
+ 16509 16834
+ 16724 16843
+ 16724 1
+ 5663 16889
= 16888 16890
* 142 1099
+ 16892 8
+ 16892 1
+ 5 16894
= 16893 16895
all 16896
spec 34 16509 2830
spec 16897 5661 16898
spec 16891 755 16899
+ 16509 16872
+ 591 5663
+ 16724 16902
= 16903 16889
refl 16901
law 16905
subst 16904 16872 16834 16873 16906
+ 16884 1
+ 16724 9617
= 16908 16909
+ 16892 5
+ 16911 1
= 16912 16893
all 16913
spec 23 16509 2830
spec 16914 755 16915
spec 16910 5661 16916
subst 16886 16901 16887 16907 16917
subst 16886 16887 16832 16900 16918
+ 16831 5334
+ 16884 5645
= 16921 16908
refl 16920
law 16923
subst 16922 5334 5661 5676 16924
+ 1 5645
= 16705 16926
= 16704 1
= 16704 9617
refl 16702
law 16930
subst 16929 16530 16509 16755 16931
subst 16928 16839 16831 16848 16932
refl 16703
law 16934
subst 16927 16702 16831 16933 16935
subst 16706 16920 16883 16925 16936
subst 16706 16883 16832 16919 16937
subst 16706 16832 16707 16882 16938
subst 16706 16707 16693 16830 16939
= 16700 16926
refl 16698
law 16942
subst 16941 16697 16702 2830 16943
subst 16701 16703 16693 16940 16944
+ 5648 591
+ 5661 16946
= 1 16700
+ 16946 5661
* 142 1066
+ 16950 901
+ 16951 5663
= 16952 1
+ 5661 591
+ 5648 16954
+ 16950 16843
+ 16950 1
+ 5663 16957
= 16956 16958
+ 8582 8
+ 8582 1
+ 5 16961
= 16960 16962
all 16963
spec 34 5648 2830
spec 16964 5661 16965
spec 16959 591 16966
+ 591 5661
+ 5648 16968
+ 901 5663
+ 16950 16970
= 16971 16957
+ 901 1
+ 1 901
= 16973 16974
spec 15 591 2830
spec 16975 5661 16976
refl 16969
law 16978
subst 16972 16968 16954 16977 16979
+ 16951 1
+ 16950 16973
= 16981 16982
+ 8582 5
+ 16984 1
= 16985 16960
all 16986
spec 23 5648 2830
spec 16987 591 16988
spec 16983 5661 16989
subst 16953 16969 16955 16980 16990
subst 16953 16955 16947 16967 16991
+ 16946 5334
+ 16951 5645
= 16994 16981
refl 16993
law 16996
subst 16995 5334 5661 5676 16997
= 16699 1
+ 591 5648
spec 16975 5648 16976
= 16699 16973
refl 16697
law 17003
subst 17002 5652 5648 5657 17004
subst 16999 17000 16946 17001 17005
subst 16941 16697 16946 17006 16943
subst 16701 16993 16949 16998 17007
subst 16701 16949 16947 16992 17008
subst 16948 16698 16947 17009 16943
+ 5661 5648
+ 591 17011
+ 5663 16950
+ 901 17013
= 17014 1
+ 5661 17000
+ 901 16950
+ 5663 17017
= 17018 16843
refl 17016
law 17020
subst 17019 17000 16946 17001 17021
+ 901 16843
+ 5663 16973
= 17023 17024
+ 1066 8
+ 5 5741
= 17026 17027
all 17028
spec 34 591 2830
spec 17029 5661 17030
spec 17025 5648 17031
subst 17015 17016 16947 17022 17032
= 16684 16973
= 16683 1
* 901 7861
* 1066 9593
= 17037 1
+ 5334 5652
+ 5645 5654
= 17040 1
+ 5661 5652
+ 5663 5654
= 17043 16843
refl 17042
law 17045
subst 17044 5652 5648 5657 17046
+ 1 5654
= 17040 17048
refl 17039
law 17050
subst 17049 5334 5661 5676 17051
subst 17041 17042 17011 17047 17052
* 1066 25
+ 5645 3226
= 17054 17055
spec 16772 5 16773
spec 17056 127 17057
subst 17038 17039 17011 17053 17058
= 16683 3226
spec 9905 5 9906
refl 16690
law 17062
subst 17060 150 7861 17061 17063
subst 17035 17036 17011 17059 17064
refl 16691
law 17066
subst 17034 16690 17011 17065 17067
subst 16696 17012 16947 17033 17068
subst 16696 16947 16698 17010 17069
subst 16696 16698 16693 16945 17070
mp 16694 16695 17071
intro 17072
mp 16688 16689 17073
intro 17074
mp 16682 2830 17075
intro 17076
gen 17077
mp 16348 2830 17078
intro 17079
dne 17080
mp 16673 2830 17081
intro 17082
gen 17083
mp 16351 2830 17084
intro 17085
dne 17086
mp 16665 2830 17087
intro 17088
gen 17089
mp 1563 2830 17090
intro 17091
dne 17092
mp 16658 2830 17093
intro 17094
gen 17095
mp 1566 2830 17096
intro 17097
dne 17098
intro 17099
intro 17100
gen 17101
gen 17102
gen 17103
gen 17104
mp 1589 16651 17105
intro 17106
+ 127 161
= 1592 17108
imp 17109 89
all 17110
imp 17111 89
= 1592 161
imp 17113 89
all 17114
imp 17115 89
= 1559 9676
imp 17117 89
all 17118
imp 17119 89
imp 17120 7712
imp 8460 17121
= 6326 18
imp 17123 89
all 17124
imp 17125 89
imp 17126 7587
imp 12089 17127
all 17128
spec 1543 127 2830
spec 17129 17 17130
spec 17122 163 17131
= 163 163
spec 17114 5 2830
refl 163
law 17135
mp 17133 17134 17136
intro 17137
mp 17116 17132 17138
= 330 1545
spec 17110 1 2830
= 1590 1
= 1 17108
refl 1545
law 17144
subst 17143 1545 1546 2830 17145
+ 0 1590
= 1 17147
= 17147 1
+ 0 7863
spec 3 7863 2830
= 17147 2
refl 1546
law 17153
subst 17152 330 7863 14527 17154
subst 17149 17150 7863 17151 17155
subst 17148 1546 7863 17156 17154
subst 17142 7863 1546 17157 14527
subst 17142 1546 1545 17146 17158
mp 17140 17141 17159
intro 17160
mp 17112 17139 17161
mp 1617 2830 17162
intro 17163
gen 17164
mp 1549 2830 17165
intro 17166
dne 17167
mp 334 2830 17168
intro 17169
gen 17170
mp 1552 2830 17171
intro 17172
dne 17173
intro 17174
gen 17175
gen 17176
mp 1556 17107 17177
intro 17178
= 330 8223
imp 17180 89
all 17181
imp 17182 89
= 1592 18
imp 17184 89
all 17185
imp 17186 89
imp 17187 14193
imp 13798 17188
= 1559 18
imp 17190 89
all 17191
imp 17192 89
imp 17193 8460
imp 11480 17194
all 17195
spec 1538 17 2830
spec 17196 1 17197
spec 17189 5 17198
mp 338 17199 2830
subst 14193 8 13 10726 2830
mp 17183 17200 17201
intro 17202
intro 17203
gen 17204
gen 17205
gen 17206
mp 1544 17179 17207
intro 17208
= 1559 127
imp 17210 89
all 17211
imp 17212 89
+ 1966 1
= 17214 142
imp 17215 89
all 17216
imp 17217 89
spec 102 142 2830
subst 12089 0 17 10450 17219
intro 17220
= 128 0
imp 17222 89
all 17223
imp 17224 89
spec 1445 17 2830
+ 8155 1
+ 0 142
= 17227 17228
imp 17229 89
all 17230
imp 17231 89
+ 0 5
= 9677 17233
imp 17234 89
all 17235
imp 17236 89
= 143 0
imp 17238 89
all 17239
imp 17240 89
imp 17237 17241
+ 858 1
= 17243 18
imp 17244 89
all 17245
imp 17246 89
= 9605 17
imp 17248 89
all 17249
imp 17250 89
imp 17247 17251
all 17252
spec 181 17 2830
spec 17253 0 17254
spec 17242 127 17255
= 17214 17228
imp 17257 89
all 17258
imp 17259 89
= 17227 1966
imp 17261 89
all 17262
imp 17263 89
+ 8185 1
= 17265 12208
imp 17266 89
all 17267
imp 17268 89
+ 12208 1
= 17270 5
imp 17271 89
all 17272
imp 17273 89
= 17265 5
imp 17275 89
all 17276
imp 17277 89
imp 17274 17278
imp 17269 17279
+ 0 127
+ 755 591
+ 17282 1
= 17283 17
imp 17284 89
all 17285
imp 17286 89
= 17283 5
imp 17288 89
all 17289
imp 17290 89
imp 123 17291
imp 17287 17292
all 17293
+ 17 127
spec 140 17295 2830
spec 17294 2365 17296
spec 17280 17281 17297
= 17295 2365
= 8155 1
imp 17300 17278
spec 125 17295 2830
spec 17301 2365 17302
= 1 1966
spec 9905 17 9906
refl 2365
law 17306
subst 17304 2365 17295 17305 17307
mp 17299 17303 17308
mp 17264 17298 17309
= 143 17228
imp 17311 89
all 17312
imp 17313 89
= 17270 755
imp 17315 89
all 17316
imp 17317 89
= 9605 5
imp 17319 89
all 17320
imp 17321 89
imp 17322 17274
imp 17318 17323
+ 12917 1
= 17325 17
imp 17326 89
all 17327
imp 17328 89
= 17325 5
imp 17330 89
all 17331
imp 17332 89
imp 123 17333
imp 17329 17334
all 17335
spec 140 2365 2830
spec 17336 127 17337
spec 17324 17281 17338
mp 17218 17339 2830
= 127 17281
= 142 1
imp 17342 17322
spec 125 127 2830
spec 17343 17281 17344
= 1 17228
spec 3 127 2830
refl 17281
law 17348
subst 17346 17281 127 17347 17349
mp 17341 17345 17350
mp 17314 17340 17351
mp 17260 17310 17352
mp 17232 17256 17353
mp 17225 17226 17354
mp 1471 17221 17355
intro 17356
= 15372 142
imp 17358 89
all 17359
imp 17360 89
= 17214 1557
imp 17362 89
all 17363
imp 17364 89
= 17270 13832
imp 17366 89
all 17367
imp 17368 89
+ 13832 1
= 17370 5
imp 17371 89
all 17372
imp 17373 89
imp 17374 17274
imp 17369 17375
spec 17336 1592 17337
spec 17376 127 17377
= 2365 1592
= 1966 1
imp 17380 17274
spec 125 2365 2830
spec 17381 1592 17382
= 1 1557
refl 1592
law 17385
subst 17384 1592 2365 2830 17386
mp 17379 17383 17387
mp 17365 17378 17388
= 4222 142
imp 17390 89
all 17391
imp 17392 89
= 15372 4221
imp 17394 89
all 17395
imp 17396 89
* 591 127
= 17370 17398
imp 17399 89
all 17400
imp 17401 89
+ 17398 1
= 17403 5
imp 17404 89
all 17405
imp 17406 89
imp 17407 17374
imp 17402 17408
+ 5652 1
= 17410 17
imp 17411 89
all 17412
imp 17413 89
= 17410 5
imp 17415 89
all 17416
imp 17417 89
imp 123 17418
imp 17414 17419
all 17420
spec 140 1592 2830
spec 17421 1590 17422
spec 17409 127 17423
= 9605 755
imp 17425 89
all 17426
imp 17427 89
= 9617 591
imp 17429 89
all 17430
imp 17431 89
= 17370 8027
imp 17433 89
all 17434
imp 17435 89
imp 123 17436
imp 17432 17437
= 16973 901
imp 17439 89
all 17440
imp 17441 89
+ 16530 1
= 17443 5334
imp 17444 89
all 17445
imp 17446 89
imp 123 17447
imp 17442 17448
all 17449
= 5741 127
imp 17451 89
all 17452
imp 17453 89
+ 5645 1
= 17455 163
imp 17456 89
all 17457
imp 17458 89
imp 123 17459
imp 17454 17460
all 17461
all 17462
spec 172 142 2830
spec 17463 142 17464
spec 17450 1 17465
spec 17438 5 17466
spec 107 142 2830
mp 17428 17467 17468
imp 680 676
spec 221 5 2830
spec 17470 1 17471
mp 215 17472 2830
mp 219 17469 17473
mp 17397 17424 17474
= 1590 127
= 4221 1
imp 17477 17407
spec 125 1590 2830
spec 17478 127 17479
mp 17476 17480 2830
mp 17393 17475 17481
mp 17361 17389 17482
mp 17218 17357 17483
mp 17213 2830 17484
intro 17485
= 6326 142
imp 17487 89
all 17488
imp 17489 89
spec 17488 1 2830
= 14940 1966
+ 1 8027
= 17493 9904
= 8027 142
imp 17494 17495
+ 1 16530
= 17497 13
= 16530 5
imp 17498 17499
all 17500
spec 46 1559 2830
spec 17501 127 17502
spec 17496 142 17503
= 16043 1
+ 17398 8027
= 17506 1
* 591 150
= 17508 1
= 17508 6326
refl 10172
law 17511
subst 17510 25 5 2830 17512
subst 17509 1557 1966 2830 17513
= 1 17508
* 591 128
+ 17398 6326
= 17516 17517
* 901 8
+ 5334 4848
= 17519 17520
all 17521
spec 74 755 2830
spec 17522 17 17523
spec 17518 1 17524
subst 17515 10172 10173 17525 17512
subst 17507 10172 1966 17514 17526
= 16043 17493
= 1 17398
refl 4221
law 17530
subst 17529 4221 142 2830 17531
refl 14940
law 17533
subst 17528 142 4221 17532 17534
subst 17505 10173 1966 17527 17535
mp 17492 17504 17536
mp 17210 17491 17537
intro 17538
mp 17490 2830 17539
intro 17540
gen 17541
mp 122 2830 17542
intro 17543
dne 17544
mp 17213 2830 17545
intro 17546
mp 215 17486 17547
intro 17548
dne 17549
mp 17213 2830 17550
intro 17551
gen 17552
mp 10145 2830 17553
intro 17554
dne 17555
mp 13798 2830 17556
intro 17557
gen 17558
mp 333 2830 17559
intro 17560
dne 17561
intro 17562
intro 17563
gen 17564
gen 17565
gen 17566
mp 1539 17209 17567
intro 17568
mp 1514 2830 2830
intro 17570
intro 17571
mp 1516 2830 17572
intro 17573
dne 17574
mp 1513 17575 6479
intro 17576
dne 17577
mp 258 2830 17578
mp 1516 2830 16094
intro 17580
dne 17581
mp 510 2830 17582
imp 880 510
imp 759 17584
all 17585
imp 17586 89
imp 13852 17587
imp 17588 89
imp 17589 89
imp 10105 17590
mp 17589 2830 2830
intro 17592
intro 17593
mp 17591 2830 17594
intro 17595
dne 17596
mp 17586 2830 2830
intro 17598
intro 17599
mp 17588 17597 17600
intro 17601
dne 17602
spec 17585 1 17603
mp 880 17604 2830
mp 510 17605 2830
intro 17606
intro 17607
gen 17608
mp 1520 17583 17609
intro 17610
mp 1523 17579 17611
intro 17612
intro 17613
gen 17614
gen 17615
gen 17616
mp 1530 17569 17617
intro 17618
imp 1485 89
all 17620
imp 17621 89
imp 15162 89
all 17623
imp 17624 89
spec 17623 1 2830
imp 1659 15162
imp 1700 15188
all 17628
imp 15280 15214
all 17630
all 17631
spec 1489 127 2830
spec 17632 17 17633
spec 17629 5 17634
spec 17627 1 17635
mp 1461 17636 2830
mp 1485 17626 17637
intro 17638
mp 17625 2830 17639
intro 17640
gen 17641
mp 1463 2830 17642
intro 17643
dne 17644
mp 17622 2830 17645
intro 17646
gen 17647
mp 1466 15833 17648
intro 17649
dne 17650
mp 1506 2830 17651
intro 17652
= 5 5
imp 206 17654
+ 59 17
= 17656 17
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 201 17661
imp 17662 89
imp 302 17663
imp 17664 89
imp 17655 17665
imp 17666 89
spec 1504 5 2830
intro 7096
mp 17655 2830 17669
mp 17664 17670 15896
intro 17671
mp 17667 17668 17672
intro 17673
mp 1506 2830 17674
intro 17675
mp 207 17653 17676
intro 17677
dne 17678
gen 17679
gen 17680
mp 1508 17619 17681
intro 17682
mp 1473 2830 15929
mp 806 2830 15923
spec 1476 5 2830
mp 1460 2830 15295
intro 17687
dne 17688
mp 1458 17686 17689
intro 17690
mp 1478 17685 17691
intro 17692
intro 17693
mp 1482 17684 17694
intro 17695
intro 17696
gen 17697
gen 17698
gen 17699
gen 17700
mp 1490 17683 17701
intro 17702
spec 729 1 2830
mp 302 17704 2830
imp 15071 89
all 17706
imp 17707 89
imp 15084 89
all 17709
imp 17710 89
subst 515 5 208 2830 7096
+ 15633 5
= 17713 142
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 2828 17718
imp 17719 89
imp 17720 89
all 17721
spec 707 1 2830
spec 706 17 17723
+ 4807 1
= 17725 755
imp 17726 89
imp 14709 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
= 7 940
imp 17736 89
all 17737
imp 17738 89
+ 945 1
= 17740 591
imp 17741 89
imp 17739 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
spec 17748 1 2830
imp 963 17715
imp 17752 89
spec 17730 5 2830
mp 963 2830 2830
mp 17714 17755 2830
intro 17756
mp 17753 17754 17757
intro 17758
mp 17732 17751 17759
intro 17760
mp 17750 2830 17761
intro 17762
gen 17763
mp 17716 2830 17764
intro 17765
dne 17766
intro 17767
mp 17717 2830 2830
intro 17769
intro 17770
mp 17719 2830 17771
intro 17772
dne 17773
mp 17717 17768 17774
intro 17775
mp 2828 2830 2830
intro 17777
intro 17778
mp 17719 2830 17779
intro 17780
dne 17781
mp 2828 17776 17782
intro 17783
mp 17720 17784 2830
mp 17735 2830 17785
intro 17786
gen 17787
mp 17722 17724 17788
intro 17789
dne 17790
subst 17711 208 5 17712 17791
mp 17708 2830 17792
intro 17793
gen 17794
mp 211 17705 17795
intro 17796
dne 17797
intro 17798
gen 17799
gen 17800
mp 1470 17703 17801
intro 17802
mp 102 2830 14366
spec 92 1 2830
mp 92 2830 17805
gen 7055
mp 1449 17806 17807
intro 17808
mp 1452 17804 17809
intro 17810
gen 17811
mp 1456 17803 17812
intro 17813
spec 229 1 2830
spec 228 0 17815
mp 1444 17816 2830
mp 112 17817 2865
intro 17818
gen 17819
mp 1446 17814 17820
intro 17821
intro 14076
intro 17823
gen 17824
intro 17825
gen 17826
gen 17827
mp 1441 17822 17828
intro 17829
imp 8460 291
imp 16042 17831
spec 342 1 2830
spec 341 127 17833
spec 17832 17 17834
mp 880 17835 2830
mp 1617 17836 2830
mp 510 10123 17837
mp 258 17838 2830
intro 17839
intro 17840
gen 17841
intro 17842
intro 17843
gen 17844
gen 17845
gen 17846
mp 1436 17830 17847
intro 17848
= 12064 1389
imp 17850 89
all 17851
imp 17852 89
+ 1394 434
= 17 17854
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
imp 17853 17859
imp 17860 89
imp 17861 89
imp 1386 17862
imp 17863 89
imp 17864 89
imp 571 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 2217 2203
imp 17874 89
imp 17875 89
imp 571 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 2314 119
imp 17884 17885
= 435 7430
imp 17887 89
all 17888
imp 17889 89
+ 7435 142
= 17 17891
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
imp 17890 17896
imp 17897 89
imp 17898 89
imp 7427 17899
imp 17900 89
imp 17901 89
imp 571 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 7455 119
imp 17910 17911
all 17912
spec 6619 183 6620
spec 17913 1 17914
spec 17886 6 17915
mp 1414 17916 2830
imp 2217 7635
imp 17918 89
imp 17919 89
imp 571 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 7385 17928
imp 7752 17929
imp 1169 2891
all 17931
all 17932
imp 17933 1218
imp 17934 89
imp 17935 89
imp 571 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 1245 17944
imp 9012 17945
all 17946
spec 1233 127 2830
spec 17947 17 17948
spec 17930 5 17949
mp 1372 17950 2830
mp 1332 17951 2830
mp 17873 17917 17952
intro 17953
mp 1416 2830 17954
spec 17886 5 17915
mp 1414 17956 2830
imp 7387 2314
imp 7752 17958
imp 17933 1189
imp 17960 89
imp 17961 89
imp 571 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 1247 17970
imp 9012 17971
all 17972
spec 1204 127 2830
spec 17973 17 17974
spec 17959 5 17975
mp 1372 17976 2830
mp 1334 17977 2830
mp 7371 17957 17978
intro 17979
mp 1417 17955 17980
intro 17981
intro 17982
intro 17983
gen 17984
gen 17985
gen 17986
gen 17987
mp 1426 17849 17988
intro 17989
imp 1414 119
imp 7371 17991
all 17992
all 17993
imp 1376 17994
all 17995
imp 7208 6728
imp 17997 89
imp 17998 89
imp 571 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 7230 119
imp 18007 18008
all 18009
all 18010
ind 1376
imp 7257 206
spec 1281 17 2830
spec 18013 1 18014
mp 7230 18015 2830
subst 261 1 0 18016 6503
spec 18013 5 18014
mp 18007 18018 2830
subst 1702 0 1 18017 18019
intro 18020
intro 18021
gen 18022
gen 18023
mp 18011 18012 18024
imp 7385 12298
imp 7387 1702
imp 18027 89
imp 18026 18028
imp 18029 89
imp 18030 89
imp 7752 18031
imp 18032 89
imp 18033 89
all 18034
imp 7458 209
imp 7460 119
imp 18037 89
imp 18036 18038
imp 18039 89
imp 18040 89
imp 12905 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 2314 18046
imp 7483 209
imp 7485 119
imp 18049 89
imp 18048 18050
imp 18051 89
imp 18052 89
imp 6615 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 17970 18058
all 18059
spec 1347 127 2830
spec 18060 17 18061
spec 18047 5 18062
mp 7371 18063 2830
imp 13322 89
imp 18065 89
imp 12905 18066
imp 18067 89
imp 18068 89
all 18069
imp 12538 209
imp 12539 119
imp 18072 89
imp 18071 18073
imp 18074 89
imp 18075 89
imp 12536 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 7455 18081
imp 9510 1318
imp 18083 89
imp 18084 89
imp 571 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 9537 209
imp 9539 119
imp 18095 89
imp 18094 18096
imp 18097 89
imp 18098 89
imp 18093 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 9815 18104
all 18105
spec 1347 142 2830
spec 18106 127 18107
spec 18082 5 18108
mp 17884 18109 2830
= 127 17
mp 13322 2830 13436
intro 18112
dne 18113
mp 7460 18114 2830
subst 1472 17 1 18115 6681
imp 12525 2910
imp 18117 89
imp 18118 89
imp 571 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 12536 1702
imp 18127 18128
imp 13695 119
imp 13362 18130
all 18131
spec 18132 5 2830
spec 18129 1 18133
mp 7420 18134 2830
mp 12905 18135 2830
subst 1702 1 17 18116 18136
imp 7458 13028
imp 7460 1701
imp 18139 89
imp 18138 18140
mp 18139 2830 2830
intro 18142
intro 18143
mp 18141 2830 18144
intro 18145
dne 18146
mp 7460 18147 2830
subst 17342 5 17 18137 18148
mp 18111 2830 18149
intro 18150
mp 13322 2830 13532
intro 18152
dne 18153
mp 7458 18154 2830
subst 1472 17 208 18155 6681
= 183 208
subst 18157 5 1 18136 7868
subst 7904 208 17 18156 18158
mp 18138 2830 2830
intro 18160
intro 18161
mp 18141 2830 18162
intro 18163
dne 18164
mp 7458 18165 2830
subst 17342 6 17 18159 18166
mp 18111 2830 18167
intro 18168
mp 7460 18151 18169
intro 18170
dne 18171
intro 18172
mp 18065 2830 2830
intro 18174
intro 18175
mp 18067 2830 18176
intro 18177
dne 18178
mp 18065 18173 18179
intro 18180
mp 12905 2830 2830
intro 18182
intro 18183
mp 18067 2830 18184
intro 18185
dne 18186
mp 12905 18181 18187
intro 18188
mp 18068 18189 2830
mp 18111 2830 18190
intro 18191
gen 18192
mp 18070 18110 18193
intro 18194
dne 18195
intro 18196
mp 18030 2830 2830
intro 18198
intro 18199
mp 18032 2830 18200
intro 18201
dne 18202
mp 18030 18197 18203
intro 18204
mp 7752 2830 2830
intro 18206
intro 18207
mp 18032 2830 18208
intro 18209
dne 18210
mp 7752 18205 18211
intro 18212
mp 18033 18213 2830
mp 37 2830 18214
intro 18215
gen 18216
mp 18035 18064 18217
intro 18218
dne 18219
intro 18220
intro 18221
gen 18222
gen 18223
intro 18224
gen 18225
mp 17996 18025 18226
gen 18227
mp 1378 17990 18228
intro 18229
imp 18035 89
imp 7458 10434
imp 7460 15355
imp 18233 89
imp 18232 18234
imp 18235 89
imp 18236 89
imp 12905 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
* 940 17
s 18243
= 7 18244
imp 18245 89
all 18246
imp 18247 89
* 1 18244
+ 18249 5
= 127 18250
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 18248 18255
imp 18256 89
imp 18257 89
all 18258
= 755 583
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 581 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
all 18269
spec 727 5 2830
spec 18270 1 18271
spec 725 127 18272
imp 12538 14384
imp 12539 17342
imp 18275 89
imp 18274 18276
imp 18277 89
imp 18278 89
imp 12536 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
spec 18282 1 2830
= 142 564
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
imp 562 18290
imp 18291 89
= 591 583
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 581 18297
imp 18298 89
= 591 609
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 607 18304
imp 18305 89
imp 2126 18306
= 591 623
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 622 18312
imp 18313 89
imp 2128 18314
imp 18315 89
imp 18307 18316
imp 18317 89
imp 18299 18318
imp 2075 18319
all 18320
all 18321
= 184 2095
imp 18323 89
all 18324
imp 18325 89
+ 2100 17
= 142 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 18326 18332
imp 18333 89
imp 18334 89
imp 18322 18335
imp 18336 89
imp 18337 89
imp 18292 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
spec 12903 17 2830
s 7882
= 298 18345
imp 18346 89
all 18347
imp 18348 89
* 1 18345
+ 18350 0
= 127 18351
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
imp 18349 18356
imp 18357 89
* 601 142
s 18359
= 600 18360
imp 18361 89
all 18362
imp 18363 89
* 1 18360
+ 18365 6
= 755 18366
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 18364 18371
imp 18372 89
imp 1292 18373
= 7 18360
imp 18375 89
all 18376
imp 18377 89
+ 18365 5
= 755 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18378 18384
imp 18385 89
imp 1294 18386
imp 18387 89
imp 18374 18388
imp 18389 89
imp 1123 18390
imp 1286 18391
all 18392
all 18393
imp 18394 18258
imp 18395 89
imp 18396 89
imp 18358 18397
imp 18398 89
spec 18341 5 2830
mp 18358 2830 2830
= 480 2179
imp 18402 89
all 18403
imp 18404 89
= 7 771
imp 18406 89
all 18407
imp 18408 89
* 1 771
+ 18410 5
= 591 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18409 18416
imp 18417 89
* 399 755
s 18419
= 600 18420
imp 18421 89
all 18422
imp 18423 89
* 1 18420
+ 18425 6
= 591 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18424 18431
imp 18432 89
imp 13417 18433
= 7 18420
imp 18435 89
all 18436
imp 18437 89
+ 18425 5
= 591 18439
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
imp 18438 18444
imp 18445 89
imp 13419 18446
imp 18447 89
imp 18434 18448
imp 18449 89
imp 18418 18450
imp 18405 18451
* 601 591
s 18453
= 600 18454
imp 18455 89
all 18456
imp 18457 89
* 1 18454
+ 18459 6
= 901 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 18458 18465
imp 18466 89
imp 2884 18467
= 7 18454
imp 18469 89
all 18470
imp 18471 89
+ 18459 5
= 901 18473
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 18472 18478
imp 18479 89
imp 2886 18480
imp 18481 89
imp 18468 18482
imp 18483 89
imp 910 18484
imp 7424 18485
all 18486
spec 18487 5 2830
spec 18452 1 18488
= 16973 1379
imp 18490 89
all 18491
imp 18492 89
= 5741 5
imp 18494 89
all 18495
imp 18496 89
imp 18497 2857
imp 15406 18498
= 435 17
imp 18500 89
all 18501
imp 18502 89
imp 123 15563
imp 18503 18504
all 18505
spec 140 6 2830
spec 18506 591 18507
spec 18499 1165 18508
mp 1286 18509 2830
spec 117 591 2830
mp 18493 18510 18511
mp 1383 18489 18512
mp 1123 18513 2830
intro 18514
intro 18515
gen 18516
gen 18517
mp 18394 2830 18518
mp 18257 18519 2830
intro 18520
mp 18396 18401 18521
intro 18522
mp 18399 18400 18523
intro 18524
mp 18343 18344 18525
intro 18526
mp 12905 2830 18527
* 1387 17
s 18529
= 600 18530
imp 18531 89
all 18532
imp 18533 89
* 1 18530
+ 18535 6
= 127 18536
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18534 18541
imp 18542 89
= 435 18530
imp 18544 89
all 18545
imp 18546 89
+ 18535 142
= 127 18548
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
imp 18547 18553
imp 18554 89
* 2187 127
s 18556
= 2729 18557
imp 18558 89
all 18559
imp 18560 89
* 1 18557
+ 18562 755
= 142 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 18561 18568
imp 18569 89
= 7 18557
imp 18571 89
all 18572
imp 18573 89
+ 18562 5
= 142 18575
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
imp 18574 18580
imp 18581 89
imp 18582 17342
imp 18570 18583
* 7428 142
s 18585
= 184 18586
imp 18587 89
all 18588
imp 18589 89
* 1 18586
+ 18591 17
= 755 18592
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 18590 18597
imp 18598 89
= 7 18586
imp 18600 89
all 18601
imp 18602 89
+ 18591 5
= 755 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 18603 18609
imp 18610 89
imp 18611 119
imp 18599 18612
all 18613
= 184 771
imp 18615 89
all 18616
imp 18617 89
+ 18410 17
= 591 18619
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 18618 18624
imp 18625 89
imp 18418 119
imp 18626 18627
all 18628
all 18629
= 901 845
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 843 18635
imp 18636 89
= 901 994
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 993 18642
imp 18643 89
imp 18644 119
imp 18637 18645
all 18646
all 18647
all 18648
spec 1007 17 2830
spec 18649 5 18650
spec 18630 434 18651
spec 18614 127 18652
spec 18584 208 18653
mp 18555 18654 2830
imp 7458 18543
= 7 18530
imp 18657 89
all 18658
imp 18659 89
+ 18535 5
= 127 18661
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 18660 18666
imp 18667 89
imp 7460 18668
imp 18669 89
imp 18656 18670
= 2729 940
imp 18672 89
all 18673
imp 18674 89
= 3732 1165
imp 18676 89
all 18677
imp 18678 89
* 1165 127
s 18680
= 7 18681
imp 18682 89
all 18683
imp 18684 89
* 1 18681
+ 18686 5
= 142 18687
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
imp 18685 18692
imp 18693 89
= 600 18557
imp 18695 89
all 18696
imp 18697 89
+ 18562 6
= 142 18699
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
imp 18698 18704
imp 18705 89
imp 12538 18706
imp 12539 18582
imp 18708 89
imp 18707 18709
imp 18710 89
imp 18694 18711
imp 18679 18712
imp 1383 18391
all 18714
spec 18715 142 2830
spec 18713 1 18716
spec 107 434 2830
mp 18675 18717 18718
mp 18257 18719 2830
mp 18656 2830 2830
intro 18721
intro 18722
mp 18671 18720 18723
intro 18724
dne 18725
mp 7458 18726 2830
mp 18543 18655 18727
intro 18728
mp 18232 2830 18729
spec 18584 1 18653
mp 18555 18731 2830
mp 18669 2830 2830
intro 18733
intro 18734
mp 18671 18720 18735
intro 18736
dne 18737
mp 7460 18738 2830
mp 18668 18732 18739
intro 18740
mp 18233 18730 18741
intro 18742
mp 18236 18528 18743
intro 18744
mp 18239 18285 18745
intro 18746
mp 18284 2830 18747
intro 18748
gen 18749
mp 18259 18273 18750
intro 18751
dne 18752
intro 18753
mp 1188 2830 2830
intro 18755
intro 18756
mp 1190 2830 18757
intro 18758
dne 18759
mp 1188 18754 18760
intro 18761
mp 1172 2830 2830
intro 18763
intro 18764
mp 1190 2830 18765
intro 18766
dne 18767
mp 1172 18762 18768
intro 18769
mp 1191 2830 2830
intro 18771
intro 18772
mp 1193 2830 18773
intro 18774
dne 18775
mp 1191 18770 18776
intro 18777
mp 571 2830 2830
intro 18779
intro 18780
mp 1193 2830 18781
intro 18782
dne 18783
mp 571 18778 18784
intro 18785
mp 1194 18786 2830
mp 18242 2830 18787
intro 18788
gen 18789
mp 1196 2830 18790
intro 18791
dne 18792
mp 18231 2830 18793
intro 18794
gen 18795
mp 1199 2830 18796
intro 18797
dne 18798
intro 18799
gen 18800
gen 18801
gen 18802
mp 1348 18230 18803
intro 18804
= 435 18345
imp 18806 89
all 18807
imp 18808 89
+ 18350 142
= 127 18810
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 18809 18815
imp 18816 89
= 7 18345
imp 18818 89
all 18819
imp 18820 89
+ 18350 5
= 127 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18821 18827
imp 18828 89
imp 18829 15355
imp 18817 18830
s 6649
= 184 18832
imp 18833 89
all 18834
imp 18835 89
* 1 18832
+ 18837 17
= 142 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18836 18843
imp 18844 89
= 7 18832
imp 18846 89
all 18847
imp 18848 89
+ 18837 5
= 142 18850
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
imp 18849 18855
imp 18856 89
imp 18857 119
imp 18845 18858
all 18859
= 591 845
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
imp 843 18865
imp 18866 89
= 591 994
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
imp 993 18872
imp 18873 89
imp 18874 119
imp 18867 18875
all 18876
all 18877
all 18878
spec 1007 5 2830
spec 18879 1 18880
spec 1005 0 18881
spec 18860 17 18882
spec 18831 0 18883
mp 1267 18884 2830
mp 571 18885 2830
intro 18886
mp 1267 2830 2830
intro 18888
intro 18889
mp 1269 2830 18890
intro 18891
dne 18892
mp 1267 18887 18893
intro 18894
mp 1255 2830 2830
intro 18896
intro 18897
mp 1269 2830 18898
intro 18899
dne 18900
mp 1255 18895 18901
intro 18902
mp 1270 2830 2830
intro 18904
intro 18905
mp 1272 2830 18906
intro 18907
dne 18908
mp 1270 18903 18909
intro 18910
mp 1272 2830 18781
intro 18912
dne 18913
mp 571 18911 18914
intro 18915
mp 1273 18916 2830
mp 1471 2830 18917
intro 18918
gen 18919
mp 1275 2830 18920
intro 18921
dne 18922
mp 292 2830 18923
intro 18924
gen 18925
mp 1278 2830 18926
intro 18927
dne 18928
intro 18929
gen 18930
gen 18931
mp 1282 18805 18932
intro 18933
imp 1200 89
all 18935
imp 18936 89
imp 1237 18937
all 18938
imp 1279 89
all 18940
imp 18941 89
ind 1237
spec 18940 0 2830
spec 650 1 2830
mp 650 18944 18945
intro 18946
mp 18942 18943 18947
imp 1414 89
all 18949
imp 18950 89
spec 18949 1 2830
imp 1334 1414
imp 1329 18953
imp 1169 2133
all 18955
all 18956
imp 18957 1189
imp 18958 89
imp 18959 89
imp 571 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 618 18968
imp 7303 18969
all 18970
spec 1204 17 2830
spec 18971 5 18972
spec 18954 1 18973
mp 1161 18974 2830
mp 1164 18975 2830
mp 1200 18952 18976
intro 18977
mp 18951 2830 18978
intro 18979
spec 18949 208 2830
= 400 1389
imp 18982 89
all 18983
imp 18984 89
+ 1394 394
= 17 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18985 18991
imp 18992 89
imp 18993 89
imp 1386 18994
imp 18995 89
imp 18996 89
imp 571 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 1332 19005
imp 1329 19006
imp 18957 1218
imp 19008 89
imp 19009 89
imp 571 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 598 19018
imp 7303 19019
all 19020
spec 1233 17 2830
spec 19021 5 19022
spec 19007 1 19023
mp 1161 19024 2830
mp 1163 19025 2830
mp 1229 18981 19026
intro 19027
mp 18951 2830 19028
intro 19029
mp 1164 18980 19030
intro 19031
dne 19032
mp 18951 2830 19033
intro 19034
gen 19035
mp 1236 2830 19036
intro 19037
dne 19038
intro 19039
gen 19040
mp 18939 18948 19041
gen 19042
mp 1239 18934 19043
intro 19044
+ 1387 1
= 19046 2189
imp 19047 89
all 19048
imp 19049 89
+ 2194 940
= 17 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 19050 19056
imp 19057 89
imp 19058 89
imp 2217 19059
imp 19060 89
imp 19061 89
imp 571 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
= 7 768
imp 19071 89
all 19072
imp 19073 89
* 1 768
+ 19075 5
= 591 19076
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 19074 19081
imp 19082 89
imp 19083 590
imp 2183 19084
all 19085
all 19086
imp 19087 89
imp 19058 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 910 590
imp 7424 19096
all 19097
all 19098
imp 19099 89
imp 7443 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
= 1099 1068
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
imp 1065 19113
imp 19114 89
imp 19115 590
imp 1059 19116
all 19117
all 19118
imp 19119 89
imp 1055 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
all 19128
all 19129
spec 1091 5 2830
spec 19130 1 19131
spec 1089 394 19132
spec 19108 183 19133
+ 2187 1
= 19135 7430
imp 19136 89
all 19137
imp 19138 89
+ 7435 1165
= 17 19140
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
imp 19139 19145
imp 19146 89
imp 19147 89
imp 7427 19148
imp 19149 89
imp 19150 89
imp 571 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
+ 7428 1
= 19160 12268
imp 19161 89
all 19162
imp 19163 89
+ 12273 1379
= 17 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19164 19170
imp 19171 89
imp 19172 89
imp 12265 19173
imp 19174 89
imp 19175 89
imp 571 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 12538 19058
= 2729 2189
imp 19186 89
all 19187
imp 19188 89
+ 2194 755
= 17 19190
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
imp 19189 19195
imp 19196 89
imp 12539 19197
imp 19198 89
imp 19185 19199
imp 19200 89
= 127 564
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 562 19206
imp 19207 89
= 755 609
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
imp 607 19213
imp 19214 89
imp 2884 19215
= 755 623
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 622 19221
imp 19222 89
imp 2886 19223
imp 19224 89
imp 19216 19225
imp 19226 89
imp 18266 19227
imp 7424 19228
all 19229
all 19230
= 127 19140
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 19139 19236
imp 19237 89
imp 19238 89
imp 19231 19239
imp 19240 89
imp 19241 89
imp 19208 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
spec 19182 5 2830
spec 19245 1 2830
= 298 18832
imp 19250 89
all 19251
imp 19252 89
+ 18837 0
= 142 19254
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 19253 19259
imp 19260 89
= 298 1165
imp 19262 89
all 19263
imp 19264 89
= 298 1379
imp 19266 89
all 19267
imp 19268 89
* 51 142
s 19270
= 7 19271
imp 19272 89
all 19273
imp 19274 89
* 1 19271
+ 19276 5
= 755 19277
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
imp 19275 19282
imp 19283 89
imp 19284 18829
imp 19269 19285
spec 19086 0 2830
spec 19286 0 19287
spec 655 755 2830
mp 19265 19288 19289
mp 19261 19290 2830
mp 571 2830 19291
= 5 901
imp 19293 89
* 601 755
s 19295
= 600 19296
imp 19297 89
all 19298
imp 19299 89
* 1 19296
+ 19301 6
= 591 19302
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 19300 19307
imp 19308 89
= 12036 2179
imp 19310 89
all 19311
imp 19312 89
= 400 2999
imp 19314 89
all 19315
imp 19316 89
* 399 591
s 19318
= 7 19319
imp 19320 89
all 19321
imp 19322 89
* 1 19319
+ 19324 5
= 901 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19323 19330
imp 19331 89
* 399 142
s 19333
= 7 19334
imp 19335 89
all 19336
imp 19337 89
* 1 19334
+ 19339 5
= 755 19340
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
imp 19338 19345
imp 19346 89
imp 19332 19347
imp 19317 19348
imp 1075 19083
imp 12262 19350
all 19351
spec 19352 6 2830
spec 19349 208 19353
= 400 6
imp 19355 89
all 19356
imp 19357 89
imp 2857 19358
spec 190 6 2830
spec 19359 901 19360
mp 2075 19361 2830
mp 19313 19354 19362
imp 2126 19309
= 7 19296
imp 19365 89
all 19366
imp 19367 89
+ 19301 5
= 591 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19368 19374
imp 19375 89
imp 2128 19376
imp 19377 89
imp 19364 19378
* 394 591
s 19380
= 7 19381
imp 19382 89
all 19383
imp 19384 89
* 1 19381
+ 19386 5
= 901 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19385 19392
imp 19393 89
imp 2882 1330
all 19395
= 600 19319
imp 19397 89
all 19398
imp 19399 89
+ 19324 6
= 901 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19400 19406
imp 19407 89
imp 19396 19408
imp 19396 89
imp 19410 19332
imp 19411 89
imp 19409 19412
imp 19413 89
imp 19394 19414
imp 15431 19415
* 601 901
s 19417
= 600 19418
imp 19419 89
all 19420
imp 19421 89
* 1 19418
+ 19423 6
= 1066 19424
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
imp 19422 19429
imp 19430 89
imp 2988 19431
= 7 19418
imp 19433 89
all 19434
imp 19435 89
+ 19423 5
= 1066 19437
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 19436 19442
imp 19443 89
imp 2990 19444
imp 19445 89
imp 19432 19446
imp 19447 89
imp 1075 19448
imp 2878 19449
all 19450
spec 19451 5 2830
spec 19416 1 19452
mp 2075 19453 2830
all 19352
imp 12386 1109
all 19456
all 19457
= 480 2999
imp 19459 89
all 19460
imp 19461 89
imp 1001 19394
imp 19462 19463
imp 19458 19464
= 184 3830
imp 19466 89
all 19467
imp 19468 89
* 183 1099
s 19470
= 7 19471
imp 19472 89
all 19473
imp 19474 89
* 1 19471
+ 19476 5
= 1916 19477
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 19475 19482
imp 19483 89
imp 19484 1075
imp 19469 19485
all 19486
all 19487
imp 19083 1075
imp 12262 19489
imp 19488 19490
all 19491
* 183 1916
s 19493
= 7 19494
imp 19495 89
all 19496
imp 19497 89
* 1 19494
+ 19499 5
= 2076 19500
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 19498 19505
imp 19506 89
imp 19507 1108
imp 894 19508
all 19509
all 19510
imp 910 1108
imp 1116 19512
imp 19511 19513
all 19514
all 19515
* 183 2076
s 19517
= 7 19518
imp 19519 89
all 19520
imp 19521 89
* 1 19518
+ 19523 5
= 2982 19524
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 19522 19529
imp 19530 89
= 1916 903
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 900 19536
imp 19537 89
imp 19531 19538
imp 894 19539
all 19540
all 19541
= 1066 1020
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
imp 1018 19547
imp 19548 89
imp 19549 19484
imp 1116 19550
imp 19542 19551
all 19552
all 19553
all 19554
* 183 2982
s 19556
= 7 19557
imp 19558 89
all 19559
imp 19560 89
* 1 19557
+ 19562 5
= 3186 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19561 19568
imp 19569 89
imp 19570 910
imp 894 19571
all 19572
all 19573
imp 1123 19507
imp 1116 19575
imp 19574 19576
all 19577
all 19578
all 19579
all 19580
= 3354 1101
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 1098 19586
imp 19587 89
imp 19588 910
imp 894 19589
all 19590
all 19591
= 2982 903
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 900 19597
imp 19598 89
imp 1123 19599
imp 1116 19600
imp 19592 19601
all 19602
all 19603
all 19604
all 19605
all 19606
spec 1132 755 2830
spec 19607 142 19608
spec 19581 127 19609
spec 19555 17 19610
spec 19516 1379 19611
spec 19492 5 19612
spec 19465 1 19613
mp 19455 19614 2830
mp 2183 19615 2830
mp 590 19616 2830
mp 19083 19454 19617
mp 19364 2830 2830
intro 19619
intro 19620
mp 19379 19618 19621
intro 19622
dne 19623
mp 2126 19624 2830
mp 19309 19363 19625
intro 19626
mp 2127 2830 19627
spec 19349 1 19353
mp 19313 19629 19362
mp 19377 2830 2830
intro 19631
intro 19632
mp 19379 19618 19633
intro 19634
dne 19635
mp 2128 19636 2830
mp 19376 19630 19637
intro 19638
mp 2129 19628 19639
intro 19640
intro 19641
= 25 1066
imp 19643 89
all 19644
imp 19645 89
imp 1703 2857
imp 136 19647
spec 225 5 2830
spec 19648 901 19649
spec 6837 901 6838
mp 2183 19651 2830
mp 19646 19650 19652
mp 19294 19653 2830
mp 2075 19642 19654
mp 2132 2830 19655
intro 19656
imp 2882 1427
all 19658
* 599 142
s 19660
= 12036 19661
imp 19662 89
all 19663
imp 19664 89
* 1 19661
+ 19666 183
= 755 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19665 19672
imp 19673 89
imp 19659 19674
imp 19659 89
= 184 19661
imp 19677 89
all 19678
imp 19679 89
+ 19666 17
= 755 19681
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
imp 19680 19686
imp 19687 89
imp 19676 19688
imp 19689 89
imp 19675 19690
imp 19691 89
subst 515 5 901 2830 7096
imp 2124 259
imp 2882 19694
all 19695
* 12390 142
s 19697
= 600 19698
imp 19699 89
all 19700
imp 19701 89
* 1 19698
+ 19703 6
= 755 19704
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 19702 19709
imp 19710 89
imp 19696 19711
imp 19696 89
= 7 19698
imp 19714 89
all 19715
imp 19716 89
+ 19703 5
= 755 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19717 19723
imp 19724 89
imp 19713 19725
imp 19726 89
imp 19712 19727
imp 19728 89
* 2179 127
s 19730
= 7 19731
imp 19732 89
all 19733
imp 19734 89
* 1 19731
+ 19736 5
= 142 19737
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
imp 19735 19742
imp 19743 89
= 4097 19731
imp 19745 89
all 19746
imp 19747 89
+ 19736 901
= 142 19749
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19748 19754
imp 19755 89
* 2999 142
s 19757
= 3401 19758
imp 19759 89
all 19760
imp 19761 89
* 1 19758
+ 19763 1066
= 755 19764
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19762 19769
imp 19770 89
= 7 19758
imp 19772 89
all 19773
imp 19774 89
+ 19763 5
= 755 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19775 19781
imp 19782 89
imp 19783 15733
imp 19771 19784
* 3651 755
s 19786
= 184 19787
imp 19788 89
all 19789
imp 19790 89
* 1 19787
+ 19792 17
= 591 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19791 19798
imp 19799 89
= 7 19787
imp 19801 89
all 19802
imp 19803 89
+ 19792 5
= 591 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 19804 19810
imp 19811 89
imp 19812 119
imp 19800 19813
all 19814
= 184 19381
imp 19816 89
all 19817
imp 19818 89
+ 19386 17
= 901 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19819 19825
imp 19826 89
imp 19394 119
imp 19827 19828
all 19829
all 19830
= 1066 845
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 843 19836
imp 19837 89
= 1066 994
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 993 19843
imp 19844 89
imp 19845 119
imp 19838 19846
all 19847
all 19848
all 19849
spec 1007 127 2830
spec 19850 17 19851
spec 19831 901 19852
spec 19815 591 19853
spec 19785 1 19854
* 2179 755
s 19856
= 4097 19857
imp 19858 89
all 19859
imp 19860 89
* 1 19857
+ 19862 901
= 591 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
imp 19861 19868
imp 19869 89
= 3401 2179
imp 19871 89
all 19872
imp 19873 89
= 3448 2999
imp 19875 89
all 19876
imp 19877 89
* 2999 591
s 19879
= 7 19880
imp 19881 89
all 19882
imp 19883 89
* 1 19880
+ 19885 5
= 901 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 19884 19891
imp 19892 89
imp 19893 19783
imp 19878 19894
spec 19352 901 2830
spec 19895 591 19896
spec 107 1379 2830
mp 19874 19897 19898
mp 19870 19899 2830
mp 19756 19855 19900
= 184 808
imp 19902 89
all 19903
imp 19904 89
* 1 808
+ 19906 17
= 755 19907
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 19905 19912
imp 19913 89
subst 19914 5 901 2830 2830
mp 19744 19901 19915
subst 19729 591 1 19916 2830
subst 19692 901 5 19693 19917
mp 2132 2830 19918
intro 19919
mp 19294 19657 19920
intro 19921
dne 19922
intro 19923
intro 19924
gen 19925
gen 19926
mp 2217 2830 19927
mp 19058 19928 2830
intro 19929
mp 19061 19292 19930
intro 19931
mp 19064 19249 19932
intro 19933
mp 19247 19248 19934
intro 19935
intro 19936
mp 19185 2830 7047
mp 12538 2830 2830
intro 19939
dne 19940
intro 19941
mp 19198 19938 19942
intro 19943
mp 19201 19937 19944
intro 19945
mp 19087 2830 2830
intro 19947
intro 19948
mp 19089 2830 19949
intro 19950
dne 19951
mp 19087 19946 19952
intro 19953
mp 19058 2830 2830
intro 19955
intro 19956
mp 19089 2830 19957
intro 19958
dne 19959
mp 19058 19954 19960
intro 19961
mp 19090 19962 2830
mp 19184 2830 19963
intro 19964
gen 19965
mp 19092 2830 19966
intro 19967
dne 19968
mp 19159 2830 19969
intro 19970
gen 19971
mp 19095 19134 19972
intro 19973
dne 19974
intro 19975
mp 1055 2830 2830
intro 19977
intro 19978
mp 1151 2830 19979
intro 19980
dne 19981
mp 1055 19976 19982
intro 19983
mp 1149 2830 2830
intro 19985
intro 19986
mp 1151 2830 19987
intro 19988
dne 19989
mp 1149 19984 19990
intro 19991
mp 1152 2830 2830
intro 19993
intro 19994
mp 1154 2830 19995
intro 19996
dne 19997
mp 1152 19992 19998
intro 19999
mp 1154 2830 18781
intro 20001
dne 20002
mp 571 20000 20003
intro 20004
mp 1155 20005 2830
mp 19070 2830 20006
intro 20007
gen 20008
mp 1157 2830 20009
intro 20010
dne 20011
mp 17873 2830 20012
intro 20013
gen 20014
mp 1160 2830 20015
intro 20016
dne 20017
intro 20018
intro 20019
gen 20020
gen 20021
gen 20022
mp 1234 19045 20023
intro 20024
imp 19197 89
imp 2217 20026
imp 20027 89
imp 20028 89
imp 571 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 19197 19088
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
spec 19108 17 19133
= 3732 7430
imp 20046 89
all 20047
imp 20048 89
+ 7435 591
= 17 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20049 20055
imp 20056 89
imp 20057 89
imp 7427 20058
imp 20059 89
imp 20060 89
imp 571 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
= 4097 12268
imp 20070 89
all 20071
imp 20072 89
+ 12273 901
= 17 20074
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
imp 20073 20079
imp 20080 89
imp 20081 89
imp 12265 20082
imp 20083 89
imp 20084 89
imp 571 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
= 127 20050
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20049 20098
imp 20099 89
imp 20100 89
imp 19231 20101
imp 20102 89
imp 20103 89
imp 19208 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
spec 20091 5 2830
spec 20107 1 2830
mp 19197 19928 2830
intro 20112
mp 20028 19292 20113
intro 20114
mp 20031 20111 20115
intro 20116
mp 20109 20110 20117
intro 20118
intro 20119
mp 19185 2830 19942
mp 19198 20121 7047
intro 20122
mp 19201 20120 20123
intro 20124
mp 20038 2830 19949
intro 20126
dne 20127
mp 19087 20125 20128
intro 20129
mp 19197 2830 2830
intro 20131
intro 20132
mp 20038 2830 20133
intro 20134
dne 20135
mp 19197 20130 20136
intro 20137
mp 20039 20138 2830
mp 20093 2830 20139
intro 20140
gen 20141
mp 20041 2830 20142
intro 20143
dne 20144
mp 20069 2830 20145
intro 20146
gen 20147
mp 20044 20045 20148
intro 20149
dne 20150
intro 20151
mp 1055 20152 19982
intro 20153
mp 1149 20154 19990
intro 20155
mp 1152 20156 19998
intro 20157
mp 571 20158 20003
intro 20159
mp 1155 20160 2830
mp 20037 2830 20161
intro 20162
gen 20163
mp 1157 2830 20164
intro 20165
dne 20166
mp 7371 2830 20167
intro 20168
gen 20169
mp 1160 2830 20170
intro 20171
dne 20172
intro 20173
intro 20174
gen 20175
gen 20176
gen 20177
mp 1205 20025 20178
intro 20179
* 394 901
s 20181
= 7 20182
imp 20183 89
all 20184
imp 20185 89
* 1 20182
+ 20187 5
= 1066 20188
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 20186 20193
imp 20194 89
imp 20195 89
all 20196
imp 1108 89
all 20198
imp 20199 89
= 1916 583
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 581 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
all 20210
spec 727 591 2830
spec 20211 755 20212
spec 20200 5 20213
= 184 20182
imp 20215 89
all 20216
imp 20217 89
+ 20187 17
= 1066 20219
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 20218 20224
imp 20225 89
* 434 1066
s 20227
= 7 20228
imp 20229 89
all 20230
imp 20231 89
* 1 20228
+ 20233 5
= 1099 20234
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 20232 20239
imp 20240 89
* 434 591
s 20242
= 184 20243
imp 20244 89
all 20245
imp 20246 89
* 1 20243
+ 20248 17
= 901 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20247 20254
imp 20255 89
= 7 20243
imp 20257 89
all 20258
imp 20259 89
+ 20248 5
= 901 20261
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
imp 20260 20266
imp 20267 89
imp 20268 119
imp 20256 20269
s 8635
= 184 20271
imp 20272 89
all 20273
imp 20274 89
* 1 20271
+ 20276 17
= 1066 20277
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 20275 20282
imp 20283 89
= 7 20271
imp 20285 89
all 20286
imp 20287 89
+ 20276 5
= 1066 20289
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20288 20294
imp 20295 89
imp 20296 119
imp 20284 20297
all 20298
* 394 1066
s 20300
= 184 20301
imp 20302 89
all 20303
imp 20304 89
* 1 20301
+ 20306 17
= 1099 20307
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 20305 20312
imp 20313 89
= 7 20301
imp 20315 89
all 20316
imp 20317 89
+ 20306 5
= 1099 20319
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 20318 20324
imp 20325 89
imp 20326 119
imp 20314 20327
all 20328
all 20329
= 1916 845
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
imp 843 20335
imp 20336 89
= 1916 994
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
imp 993 20342
imp 20343 89
imp 20344 119
imp 20337 20345
all 20346
all 20347
all 20348
spec 1007 755 2830
spec 20349 142 20350
spec 20330 17 20351
spec 20299 1 20352
spec 20270 5 20353
= 480 142
imp 20355 89
all 20356
imp 20357 89
= 435 755
imp 20359 89
all 20360
imp 20361 89
imp 20241 20268
imp 20362 20363
imp 1059 19485
all 20365
spec 20366 17 2830
spec 20364 1 20367
mp 20358 20368 2830
mp 20195 20369 2830
mp 18418 20354 20370
mp 18626 20371 2830
subst 20241 1 5 20372 2830
mp 20226 2830 20373
intro 20374
gen 20375
mp 20197 20214 20376
intro 20377
dne 20378
intro 20379
intro 20380
intro 20381
gen 20382
gen 20383
gen 20384
gen 20385
gen 20386
gen 20387
gen 20388
mp 1133 20180 20389
intro 20390
imp 754 258
imp 302 20392
all 20393
+ 755 17
+ 20395 1
= 20396 5
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 20394 20401
imp 20402 89
imp 20403 89
imp 302 20404
imp 20405 89
imp 20406 89
all 20407
+ 8965 1
= 20409 5
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 679 20414
imp 20415 89
imp 20416 89
imp 302 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
spec 689 128 2830
spec 20422 5 20423
imp 1108 590
imp 1286 20425
all 20426
all 20427
imp 20428 89
imp 1360 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 1075 1027
imp 1059 20438
all 20439
all 20440
imp 20441 89
all 20442
= 8 755
imp 20444 89
all 20445
imp 20446 89
imp 20447 258
imp 302 20448
all 20449
imp 1108 1027
imp 1286 20451
all 20452
all 20453
imp 20454 89
all 20455
imp 20456 89
imp 12057 20457
imp 20450 20458
imp 302 20459
= 16973 5
imp 20461 89
all 20462
imp 20463 89
imp 19484 1027
imp 894 20465
all 20466
all 20467
imp 20468 89
all 20469
imp 20470 89
imp 20464 20471
imp 679 20472
imp 302 20473
all 20474
= 2076 903
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
imp 900 20480
imp 20481 89
imp 20482 1027
imp 894 20483
all 20484
all 20485
imp 20486 89
all 20487
imp 20488 89
imp 18497 20489
imp 679 20490
imp 302 20491
all 20492
all 20493
spec 1040 142 2830
spec 20494 127 20495
spec 20475 17 20496
spec 20460 1 20497
mp 302 20498 2830
mp 20394 20499 2830
= 9605 20395
imp 20501 89
all 20502
imp 20503 89
= 9617 8965
imp 20505 89
all 20506
imp 20507 89
imp 20413 12057
imp 20508 20509
= 16973 17
imp 20511 89
all 20512
imp 20513 89
imp 123 20464
imp 20514 20515
all 20516
spec 140 142 2830
spec 20517 9676 20518
spec 20510 1 20519
= 9676 9676
spec 20502 5 2830
refl 9676
law 20523
mp 20521 20522 20524
intro 20525
mp 20504 20520 20526
mp 20400 20527 2830
mp 17322 20500 20528
imp 19484 590
imp 2075 20530
all 20531
all 20532
imp 20533 89
imp 7946 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
* 940 127
s 20543
= 435 20544
imp 20545 89
all 20546
imp 20547 89
* 1 20544
+ 20549 142
= 5 20550
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
imp 20548 20555
imp 20556 89
= 142 19076
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 19074 20562
imp 20563 89
= 127 19076
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
imp 19074 20569
imp 20570 89
imp 20564 20571
imp 1286 20572
all 20573
all 20574
imp 20575 89
imp 20557 20576
imp 20577 89
imp 20578 89
all 20579
imp 20447 510
imp 302 20581
all 20582
imp 15610 880
imp 302 20584
all 20585
* 1165 142
s 20587
= 184 20588
imp 20589 89
all 20590
imp 20591 89
* 1 20588
+ 20593 17
= 5 20594
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
imp 20592 20599
imp 20600 89
= 755 903
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
imp 900 20606
imp 20607 89
imp 20608 917
imp 2075 20609
all 20610
all 20611
imp 20612 89
imp 20601 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 676 20618
imp 20586 20619
imp 876 20620
imp 676 759
imp 302 20622
all 20623
= 5 18619
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 18618 20629
imp 20630 89
= 591 1068
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 1065 20636
imp 20637 89
= 127 1068
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 1065 20643
imp 20644 89
imp 20638 20645
imp 894 20646
all 20647
all 20648
imp 20649 89
imp 20631 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 754 20655
imp 20624 20656
imp 750 20657
all 20658
spec 933 1 2830
spec 932 5 20660
spec 20659 127 20661
spec 20621 17 20662
mp 443 20663 2830
mp 20583 20664 2830
= 20409 17
imp 20666 89
all 20667
imp 20668 89
= 128 8965
imp 20670 89
all 20671
imp 20672 89
= 143 8968
imp 20674 89
all 20675
imp 20676 89
+ 8968 1
= 20678 5
imp 20679 89
all 20680
imp 20681 89
imp 20682 1012
imp 20677 20683
imp 123 17322
imp 17251 20685
all 20686
spec 140 17 2830
spec 20687 20395 20688
spec 20684 5 20689
+ 17 755
= 20691 20395
spec 20671 755 2830
spec 7879 755 7880
mp 20692 20693 20694
intro 20695
mp 20673 20690 20696
mp 20669 20697 2830
mp 132 20665 20698
imp 19507 590
imp 2725 20700
all 20701
all 20702
imp 20703 89
imp 7992 20704
imp 20705 89
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
spec 20710 1 2830
imp 1108 20571
imp 1286 20714
all 20715
all 20716
imp 20717 89
imp 20557 20718
imp 20719 89
spec 20537 17 2830
mp 20557 2830 2830
= 755 19387
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 19385 20727
imp 20728 89
= 142 19387
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 19385 20734
imp 20735 89
imp 20729 20736
imp 15406 20737
= 755 1068
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 1065 20743
imp 20744 89
imp 20638 20745
imp 2725 20746
all 20747
spec 20748 5 2830
spec 20738 1 20749
mp 1286 20750 2830
* 394 1099
s 20752
= 7 20753
imp 20754 89
all 20755
imp 20756 89
* 1 20753
+ 20758 5
= 1916 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 20757 20764
imp 20765 89
imp 20766 20729
imp 15406 20767
imp 19507 20638
imp 2725 20769
all 20770
spec 20771 5 2830
spec 20768 1 20772
mp 1286 20773 2830
mp 1108 20774 2830
mp 20564 20751 20775
intro 20776
intro 20777
gen 20778
gen 20779
mp 20717 20722 20780
intro 20781
mp 20720 20721 20782
intro 20783
mp 20539 20713 20784
intro 20785
intro 20786
mp 20575 2830 2830
intro 20788
intro 20789
mp 20577 2830 20790
intro 20791
dne 20792
mp 20575 20787 20793
intro 20794
intro 20722
intro 20796
mp 20577 2830 20797
intro 20798
dne 20799
mp 20557 20795 20800
intro 20801
mp 20578 20802 2830
mp 20712 2830 20803
intro 20804
gen 20805
mp 20580 20699 20806
intro 20807
dne 20808
mp 20542 2830 20809
intro 20810
gen 20811
mp 20443 20529 20812
intro 20813
dne 20814
intro 20815
mp 20400 2830 2830
intro 20817
intro 20818
mp 20402 2830 20819
intro 20820
dne 20821
mp 20400 20816 20822
intro 20823
mp 20394 2830 2830
intro 20825
intro 20826
mp 20402 2830 20827
intro 20828
dne 20829
mp 20394 20824 20830
intro 20831
mp 20403 2830 2830
intro 20833
intro 20834
mp 20405 2830 20835
intro 20836
dne 20837
mp 20403 20832 20838
intro 20839
mp 302 2830 2830
intro 20841
intro 20842
mp 20405 2830 20843
intro 20844
dne 20845
mp 302 20840 20846
intro 20847
mp 20406 20848 2830
mp 20437 2830 20849
intro 20850
gen 20851
mp 20408 20424 20852
intro 20853
dne 20854
gen 20855
gen 20856
gen 20857
gen 20858
mp 1092 20391 20859
intro 20860
imp 1075 20571
imp 1745 20862
all 20863
all 20864
imp 20865 89
all 20866
imp 20867 89
imp 676 20868
all 20869
spec 20869 5 2830
mp 4033 20871 14616
intro 20872
= 184 434
imp 20874 89
all 20875
imp 20876 89
imp 20877 20862
all 20878
all 20879
imp 20880 89
all 20881
imp 20882 89
imp 806 20883
imp 20869 20884
all 20885
= 2 17
imp 20887 89
all 20888
imp 20889 89
imp 575 1028
all 20891
all 20892
imp 20893 89
all 20894
imp 20895 89
imp 20890 20896
ind 20869
= 0 583
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 581 20903
imp 20904 89
imp 19083 20905
imp 575 20906
all 20907
all 20908
spec 20894 0 2830
= 184 17
imp 20911 89
all 20912
imp 20913 89
spec 196 5 2830
= 480 0
imp 20916 89
all 20917
imp 20918 89
imp 112 2857
imp 20919 20920
spec 18506 0 18507
spec 20921 5 20922
mp 575 20923 2830
spec 112 5 2830
mp 20890 20924 20925
mp 20914 20915 20926
intro 20927
dne 20928
intro 20929
intro 20930
gen 20931
gen 20932
mp 20909 20910 20933
intro 20934
intro 20935
mp 20897 20898 20936
mp 676 2830 2830
= 184 940
imp 20939 89
all 20940
imp 20941 89
imp 1108 917
imp 20942 20943
all 20944
all 20945
imp 20946 89
all 20947
imp 20948 89
imp 19394 89
all 20950
imp 1075 89
all 20952
imp 20953 89
= 1099 583
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 581 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
all 20964
spec 727 755 2830
spec 20965 142 20966
spec 20954 5 20967
imp 19484 20645
imp 1169 20969
all 20970
all 20971
imp 20972 89
all 20973
imp 20974 89
= 184 8759
imp 20976 89
all 20977
imp 20978 89
* 1 8759
+ 20980 17
= 5 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20979 20986
imp 20987 89
imp 20745 20645
imp 1059 20989
all 20990
all 20991
imp 20992 89
imp 20988 20993
imp 20994 89
imp 20995 89
all 20996
imp 20447 595
imp 302 20998
all 20999
* 940 591
s 21001
= 184 21002
imp 21003 89
all 21004
imp 21005 89
* 1 21002
+ 21007 17
= 5 21008
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
imp 21006 21013
imp 21014 89
= 591 1101
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 1098 21020
imp 21021 89
= 127 1101
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
imp 1098 21027
imp 21028 89
imp 21022 21029
imp 1286 21030
all 21031
all 21032
imp 21033 89
imp 21015 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 20447 21039
imp 21000 21040
imp 14771 21041
imp 676 1243
imp 302 21043
all 21044
= 5 20219
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
imp 20218 21050
imp 21051 89
= 901 19477
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 19475 21057
imp 21058 89
= 127 19477
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 19475 21064
imp 21065 89
imp 21059 21066
imp 894 21067
all 21068
all 21069
imp 21070 89
imp 21052 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
imp 15610 21076
imp 21045 21077
imp 14800 21078
all 21079
= 1066 903
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
imp 900 21085
imp 21086 89
imp 21087 917
imp 894 21088
all 21089
all 21090
imp 21091 89
imp 890 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 676 21097
imp 883 21098
imp 876 21099
all 21100
all 21101
spec 933 5 2830
spec 21102 127 21103
spec 21080 17 21104
spec 21042 1 21105
mp 750 21106 2830
= 8 901
imp 21108 89
all 21109
imp 21110 89
imp 21111 595
imp 302 21112
spec 21113 1 2830
mp 302 21114 2830
= 143 591
imp 21116 89
all 21117
imp 21118 89
imp 17322 123
imp 14696 21120
spec 139 127 5028
spec 21121 755 21122
mp 754 21123 2830
mp 21119 21124 2830
mp 15610 21115 21125
intro 21126
intro 21127
gen 21128
mp 762 21107 21129
= 16973 142
imp 21131 89
all 21132
imp 21133 89
imp 18497 123
imp 19646 21135
spec 139 591 5028
spec 21136 127 21137
* 434 901
s 21139
= 7 21140
imp 21141 89
all 21142
imp 21143 89
* 1 21140
+ 21145 5
= 1066 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 21144 21151
imp 21152 89
= 8 1066
imp 21154 89
all 21155
imp 21156 89
imp 21153 21157
imp 1108 4992
all 21159
= 8 1916
imp 21161 89
all 21162
imp 21163 89
imp 20207 21164
all 21165
all 21166
spec 938 591 2830
spec 21167 755 21168
spec 21160 17 21169
spec 21158 1 21170
mp 19394 21171 2830
mp 21111 21138 21172
mp 21134 21173 2830
mp 754 21130 21174
imp 19507 21029
imp 1383 21176
all 21177
all 21178
imp 21179 89
all 21180
imp 21181 89
spec 21180 1 2830
= 5 755
imp 21184 89
= 480 901
imp 21186 89
all 21187
imp 21188 89
= 591 20319
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 20318 21194
imp 21195 89
= 142 20319
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 20318 21201
imp 21202 89
imp 21196 21203
imp 21189 21204
= 755 19477
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 19475 21210
imp 21211 89
imp 21059 21212
imp 2075 21213
all 21214
spec 21215 5 2830
spec 21205 1 21216
mp 1059 21217 2830
* 394 1916
s 21219
= 7 21220
imp 21221 89
all 21222
imp 21223 89
* 1 21220
+ 21225 5
= 2076 21226
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 21224 21231
imp 21232 89
imp 21233 21196
imp 21189 21234
imp 19531 21059
imp 2075 21236
all 21237
spec 21238 5 2830
spec 21235 1 21239
mp 1059 21240 2830
mp 19484 21241 2830
mp 20745 21218 21242
intro 21243
spec 19648 755 19649
spec 6837 755 6838
mp 1169 21246 2830
mp 14701 21245 21247
mp 21185 21248 2830
mp 1059 21244 21249
mp 20645 2830 21250
intro 21251
* 6 1066
s 21253
= 184 21254
imp 21255 89
all 21256
imp 21257 89
* 1 21254
+ 21259 17
= 142 21260
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
imp 21258 21265
imp 21266 89
subst 515 5 755 2830 7096
* 1165 1099
s 21269
= 7 21270
imp 21271 89
all 21272
imp 21273 89
* 1 21270
+ 21275 5
= 1916 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21274 21281
imp 21282 89
* 1379 1066
s 21284
= 7 21285
imp 21286 89
all 21287
imp 21288 89
* 1 21285
+ 21290 5
= 142 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21289 21296
imp 21297 89
= 435 21270
imp 21299 89
all 21300
imp 21301 89
+ 21275 142
= 1916 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 21302 21308
imp 21309 89
* 1379 1916
s 21311
= 2729 21312
imp 21313 89
all 21314
imp 21315 89
* 1 21312
+ 21317 755
= 2076 21318
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
imp 21316 21323
imp 21324 89
= 7 21312
imp 21326 89
all 21327
imp 21328 89
+ 21317 5
= 2076 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 21329 21335
imp 21336 89
imp 21337 17342
imp 21325 21338
* 2179 2076
s 21340
= 184 21341
imp 21342 89
all 21343
imp 21344 89
* 1 21341
+ 21346 17
= 2982 21347
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
imp 21345 21352
imp 21353 89
= 7 21341
imp 21355 89
all 21356
imp 21357 89
+ 21346 5
= 2982 21359
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
imp 21358 21364
imp 21365 89
imp 21366 119
imp 21354 21367
all 21368
* 394 2982
s 21370
= 184 21371
imp 21372 89
all 21373
imp 21374 89
* 1 21371
+ 21376 17
= 3186 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 21375 21382
imp 21383 89
= 7 21371
imp 21385 89
all 21386
imp 21387 89
+ 21376 5
= 3186 21389
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
imp 21388 21394
imp 21395 89
imp 21396 119
imp 21384 21397
all 21398
all 21399
= 3354 845
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 843 21405
imp 21406 89
= 3354 994
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 993 21412
imp 21413 89
imp 21414 119
imp 21407 21415
all 21416
all 21417
all 21418
spec 1007 1099 2830
spec 21419 1066 21420
spec 21400 755 21421
spec 21369 127 21422
spec 21339 1 21423
mp 21310 21424 2830
mp 21283 21425 2830
subst 21298 127 1 21426 2830
intro 21427
* 6 1916
s 21429
= 184 21430
imp 21431 89
all 21432
imp 21433 89
* 1 21430
+ 21435 17
= 2076 21436
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
imp 21434 21441
imp 21442 89
subst 3349 755 5 21268 3976
subst 21443 5 755 21444 2830
mp 21283 21428 21445
subst 21267 755 5 21268 21446
mp 20645 2830 21447
intro 21448
mp 21185 21252 21449
intro 21450
dne 21451
intro 21452
intro 21453
gen 21454
gen 21455
mp 20972 21183 21456
intro 21457
intro 21458
mp 20992 2830 2830
intro 21460
intro 21461
mp 20994 2830 21462
intro 21463
dne 21464
mp 20992 21459 21465
intro 21466
mp 20988 2830 2830
intro 21468
intro 21469
mp 20994 2830 21470
intro 21471
dne 21472
mp 20988 21467 21473
intro 21474
mp 20995 21475 2830
mp 21182 2830 21476
intro 21477
gen 21478
mp 20997 21175 21479
intro 21480
dne 21481
mp 20975 2830 21482
intro 21483
gen 21484
mp 20951 20968 21485
intro 21486
dne 21487
mp 20949 2830 21488
intro 21489
gen 21490
mp 20867 20938 21491
intro 21492
dne 21493
intro 21494
spec 5027 17 5029
mp 117 21496 5031
mp 806 21497 2830
mp 676 21495 21498
intro 21499
intro 21500
gen 21501
mp 20886 20937 21502
mp 20870 20873 21503
intro 21504
intro 21505
intro 21506
gen 21507
gen 21508
gen 21509
gen 21510
mp 1041 20861 21511
intro 21512
+ 853 5
= 21514 755
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 993 21519
imp 21520 89
+ 853 17
= 21522 755
imp 21523 89
all 21524
imp 21525 89
imp 21526 89
imp 843 21527
imp 21528 89
= 480 8759
imp 21530 89
all 21531
imp 21532 89
* 8759 1
+ 21534 127
= 21535 591
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21533 21540
imp 21541 89
= 7 8759
imp 21543 89
all 21544
imp 21545 89
+ 21534 5
= 21547 591
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
imp 21546 21552
imp 21553 89
imp 21554 1702
imp 21542 21555
* 21002 1
+ 21557 17
= 21558 901
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
imp 21006 21563
imp 21564 89
= 7 21002
imp 21566 89
all 21567
imp 21568 89
+ 21557 5
= 21570 901
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
imp 21569 21575
imp 21576 89
imp 21577 119
imp 21565 21578
all 21579
= 964 1066
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 963 21585
imp 21586 89
= 696 1066
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 694 21592
imp 21593 89
imp 21594 119
imp 21587 21595
all 21596
all 21597
spec 983 142 2830
spec 21598 576 21599
spec 21580 5 21600
spec 21556 1 21601
+ 20980 5
= 591 21603
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
imp 21546 21608
imp 21609 89
imp 21610 21554
* 896 1
+ 21612 5
= 21613 901
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 900 21618
imp 21619 89
imp 910 21620
all 21621
= 1066 583
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 581 21627
imp 21628 89
= 710 1066
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 581 21634
imp 21635 89
imp 21629 21636
all 21637
all 21638
spec 988 142 2830
spec 21639 127 21640
spec 21622 17 21641
spec 21611 5 21642
mp 852 21643 2830
mp 21529 21602 21644
spec 21611 1 21642
mp 1001 21646 2830
mp 21521 21645 21647
intro 21648
intro 21649
gen 21650
gen 21651
gen 21652
gen 21653
gen 21654
mp 1008 21513 21655
intro 21656
mp 581 2830 2830
intro 21658
intro 21659
mp 589 2830 21660
intro 21661
dne 21662
mp 581 2830 21663
mp 587 2830 2830
intro 21665
intro 21666
mp 589 2830 21667
intro 21668
dne 21669
spec 21524 1 2830
* 811 5
+ 21672 17
= 21673 1
subst 5335 142 583 2830 5643
= 21673 42
= 853 844
spec 66 577 2830
spec 21677 1 21678
refl 710
law 21680
subst 21676 709 582 21679 21681
subst 21674 583 142 21675 21682
mp 711 21671 21683
intro 21684
mp 21526 2830 21685
intro 21686
gen 21687
mp 586 21670 21688
intro 21689
dne 21690
mp 714 21664 21691
intro 21692
intro 21693
gen 21694
gen 21695
gen 21696
gen 21697
mp 989 21657 21698
intro 21699
imp 950 89
all 21701
+ 945 17
= 946 21703
= 9904 7878
= 142 127
imp 21705 21706
spec 15728 17 15729
spec 21707 945 21708
+ 18243 142
= 21710 1
* 940 1
+ 21712 127
+ 18243 127
= 21713 21714
= 480 940
imp 21716 89
all 21717
imp 21718 89
= 435 1165
imp 21720 89
all 21721
imp 21722 89
+ 1303 127
= 21724 591
+ 21712 142
= 21726 591
imp 21727 219
imp 21725 21728
imp 21723 21729
= 2729 1379
imp 21731 89
all 21732
imp 21733 89
+ 2094 142
= 21735 901
* 1165 1
+ 21737 755
= 21738 901
imp 21739 219
imp 21736 21740
imp 21734 21741
all 21742
= 3732 2179
imp 21744 89
all 21745
imp 21746 89
+ 2730 755
= 21748 1066
* 1379 1
+ 21750 17
= 21751 1066
imp 21752 219
imp 21749 21753
imp 21747 21754
all 21755
all 21756
= 435 2999
imp 21758 89
all 21759
imp 21760 89
+ 2895 127
= 21762 1099
* 2179 1
+ 21764 17
= 21765 1099
imp 21766 219
imp 21763 21767
imp 21761 21768
all 21769
all 21770
all 21771
all 15659
spec 958 755 2830
spec 21773 142 21774
spec 21772 17 21775
spec 21757 127 21776
spec 21743 1 21777
spec 21730 5 21778
mp 21719 21779 2830
mp 950 21780 2830
mp 947 21781 2830
mp 123 7080 21782
= 2729 1165
imp 21784 89
all 21785
imp 21786 89
= 21710 591
= 21713 591
imp 21789 676
imp 21788 21790
imp 21787 21791
= 3732 1379
imp 21793 89
all 21794
imp 21795 89
+ 2094 755
= 21797 901
+ 21737 142
= 21799 901
imp 21800 219
imp 21798 21801
imp 21796 21802
all 21803
= 4097 2179
imp 21805 89
all 21806
imp 21807 89
+ 2730 591
= 21809 1066
imp 21810 21753
imp 21808 21811
all 21812
all 21813
spec 21772 127 21775
spec 21814 17 21815
spec 21804 5 21816
spec 21792 1 21817
mp 944 21818 2830
mp 947 21819 2830
mp 950 21820 2830
mp 219 21783 21821
subst 515 5 1 21822 7096
subst 261 1 5 21823 6503
refl 21703
law 21825
subst 21715 5 1 21824 21826
= 1 21724
refl 949
law 21829
subst 21828 949 755 2830 21830
subst 3501 949 21703 21827 21831
subst 21711 755 21703 21832 2830
mp 21704 21709 21833
mp 18111 2830 21834
intro 21835
gen 21836
mp 21702 2830 21837
intro 21838
dne 21839
mp 37 2830 21840
intro 21841
gen 21842
mp 967 2830 21843
intro 21844
dne 21845
intro 21846
mp 975 2830 2830
intro 21848
intro 21849
mp 977 2830 21850
intro 21851
dne 21852
mp 975 21847 21853
intro 21854
mp 694 2830 2830
intro 21856
intro 21857
mp 977 2830 21858
intro 21859
dne 21860
mp 694 21855 21861
intro 21862
mp 978 21863 2830
intro 21864
mp 968 2830 2830
intro 21866
intro 21867
mp 970 2830 21868
intro 21869
dne 21870
mp 968 21865 21871
intro 21872
intro 17755
intro 21874
mp 970 2830 21875
intro 21876
dne 21877
mp 963 21873 21878
intro 21879
mp 971 21880 2830
intro 21881
intro 21882
gen 21883
gen 21884
gen 21885
gen 21886
mp 984 21700 21887
intro 21888
s 21710
+ 21890 1
= 21891 21710
imp 21892 89
all 21893
imp 21894 89
spec 196 946 2830
+ 21724 1
= 21897 21710
imp 21898 89
all 21899
imp 21900 89
= 21891 21724
imp 21902 89
all 21903
imp 21904 89
+ 18680 755
s 21906
+ 21907 1
* 1165 17
+ 21909 142
= 21908 21910
imp 21911 89
all 21912
imp 21913 89
+ 21910 1
= 21915 5
imp 21916 89
all 21917
imp 21918 89
= 21908 5
imp 21920 89
all 21921
imp 21922 89
imp 21919 21923
imp 21914 21924
* 1379 142
+ 21926 591
s 21927
+ 21928 1
= 21929 17
imp 21930 89
all 21931
imp 21932 89
= 21929 5
imp 21934 89
all 21935
imp 21936 89
imp 123 21937
imp 21933 21938
all 21939
s 946
spec 140 21941 2830
spec 21940 949 21942
spec 21925 946 21943
+ 18243 940
+ 21945 1
= 21946 21724
imp 21947 89
all 21948
imp 21949 89
= 21891 21945
imp 21951 89
all 21952
imp 21953 89
+ 18680 1165
= 21908 21955
imp 21956 89
all 21957
imp 21958 89
+ 21955 1
= 21960 5
imp 21961 89
all 21962
imp 21963 89
imp 21964 21923
imp 21959 21965
+ 945 434
spec 21940 21967 21942
spec 21966 949 21968
+ 18243 434
+ 21970 1
= 21971 21945
imp 21972 89
all 21973
imp 21974 89
= 21891 21970
imp 21976 89
all 21977
imp 21978 89
+ 18680 940
= 21908 21980
imp 21981 89
all 21982
imp 21983 89
+ 21980 1
= 21985 5
imp 21986 89
all 21987
imp 21988 89
imp 21989 21923
imp 21984 21990
+ 945 394
spec 21940 21992 21942
spec 21991 21967 21993
= 21941 21992
= 21890 1
imp 21996 21923
spec 125 21941 2830
spec 21997 21992 21998
= 1 21970
addS 945 127
law 22001
refl 21992
law 22003
subst 22000 21992 21941 22002 22004
mp 21995 21999 22005
mp 21979 21994 22006
+ 18243 1
= 22008 18243
imp 22009 89
all 22010
imp 22011 89
+ 18680 1
= 22013 18680
imp 22014 89
all 22015
imp 22016 89
+ 18680 5
= 21985 22018
imp 22019 89
all 22020
imp 22021 89
imp 15790 22022
imp 22017 22023
+ 21926 1
= 22025 21926
imp 22026 89
all 22027
imp 22028 89
+ 21926 17
+ 22030 1
+ 21926 5
= 22031 22032
imp 22033 89
all 22034
imp 22035 89
imp 123 22036
imp 22029 22037
all 22038
+ 19856 1
= 22040 127
imp 22041 89
all 22042
imp 22043 89
+ 19856 17
+ 22045 1
= 22046 150
imp 22047 89
all 22048
imp 22049 89
imp 123 22050
imp 22044 22051
all 22052
all 22053
spec 159 945 2830
spec 22054 945 22055
spec 22039 394 22056
spec 22024 434 22057
spec 107 945 2830
mp 22012 22058 22059
mp 944 22060 2830
mp 21975 22007 22061
mp 21954 21969 22062
+ 1303 1
= 22064 21724
imp 22065 89
all 22066
imp 22067 89
= 21946 1303
imp 22069 89
all 22070
imp 22071 89
= 21960 21909
imp 22073 89
all 22074
imp 22075 89
+ 21909 1
= 22077 5
imp 22078 89
all 22079
imp 22080 89
imp 22081 21964
imp 22076 22082
+ 21926 1379
+ 22084 1
= 22085 17
imp 22086 89
all 22087
imp 22088 89
= 22085 5
imp 22090 89
all 22091
imp 22092 89
imp 123 22093
imp 22089 22094
all 22095
spec 140 21967 2830
spec 22096 948 22097
spec 22083 949 22098
* 940 183
+ 22100 1
= 22101 1303
imp 22102 89
all 22103
imp 22104 89
= 21946 22100
imp 22106 89
all 22107
imp 22108 89
* 1165 394
= 21960 22110
imp 22111 89
all 22112
imp 22113 89
+ 22110 1
= 22115 5
imp 22116 89
all 22117
imp 22118 89
imp 22119 21964
imp 22114 22120
* 434 6
spec 22096 22122 22097
spec 22121 948 22123
= 21967 22122
= 21945 1
imp 22126 21964
spec 125 21967 2830
spec 22127 22122 22128
= 1 22100
mulS 434 5
law 22131
refl 22122
law 22133
subst 22130 22122 21967 22132 22134
mp 22125 22129 22135
mp 22109 22124 22136
= 22115 2094
imp 22138 89
all 22139
imp 22140 89
imp 2857 22141
imp 18679 22142
= 4097 1379
imp 22144 89
all 22145
imp 22146 89
* 1379 17
+ 22148 1
= 22149 2730
imp 22150 89
all 22151
imp 22152 89
imp 123 22153
imp 22147 22154
all 22155
= 3401 127
imp 22157 89
all 22158
imp 22159 89
* 2179 17
+ 22161 1
= 22162 163
imp 22163 89
all 22164
imp 22165 89
imp 123 22166
imp 22160 22167
all 22168
all 22169
spec 172 434 2830
spec 22170 434 22171
spec 22156 6 22172
spec 22143 1 22173
mp 18675 22174 18718
mp 201 22175 2830
mp 22105 22137 22176
mp 22072 22099 22177
= 949 949
spec 22066 17 2830
mp 22179 22180 21830
intro 22181
mp 22068 22178 22182
mp 21950 22063 22183
mp 21905 21944 22184
= 949 946
= 21724 1
imp 22187 21919
spec 125 949 2830
spec 22188 946 22189
= 1 21710
refl 946
law 22192
subst 22191 946 755 2830 22193
subst 22187 755 946 22194 2830
mp 22186 22190 22195
mp 21901 22185 22196
mp 21895 21896 22197
intro 22198
imp 219 89
spec 359 1 2830
spec 358 5 22201
mp 22200 22202 2830
mp 201 22199 22203
intro 22204
dne 22205
intro 22206
intro 22207
intro 22208
gen 22209
gen 22210
gen 22211
gen 22212
gen 22213
gen 22214
mp 959 21889 22215
intro 22216
+ 5 582
= 22218 142
spec 14694 582 2830
* 5 811
+ 17 22221
= 22222 1
spec 7906 582 7907
subst 22223 583 142 21675 22224
mp 22219 22220 22225
intro 22226
mp 14696 2830 22227
intro 22228
gen 22229
mp 586 21670 22230
intro 22231
dne 22232
intro 22233
gen 22234
gen 22235
gen 22236
gen 22237
mp 939 22217 22238
intro 22239
s 15683
* 22241 1
* 8759 17
s 22243
= 22242 22244
imp 22245 89
all 22246
imp 22247 89
imp 1654 22248
all 22249
imp 22250 89
all 22251
imp 219 759
imp 302 22253
all 22254
* 6 591
s 22256
* 22257 1
* 19381 17
s 22259
= 22258 22260
imp 22261 89
all 22262
imp 22263 89
imp 806 22264
all 22265
imp 22266 89
all 22267
imp 22268 89
imp 22255 22269
imp 750 22270
spec 825 17 2830
spec 22271 5 22272
mp 876 22273 2830
mp 883 22274 2830
+ 20980 127
= 5 22276
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
imp 21533 22281
imp 22282 89
imp 1075 20645
imp 1059 22284
all 22285
all 22286
imp 22287 89
imp 22283 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
s 21672
* 810 755
+ 22295 17
* 22294 22296
+ 755 22297
= 22298 845
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
imp 843 22303
imp 22304 89
* 21002 127
s 22306
* 21001 901
+ 22308 142
* 22307 22309
+ 901 22310
= 22311 903
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 900 22316
imp 22317 89
imp 910 22318
imp 894 22319
all 22320
all 22321
imp 22322 89
imp 22305 22323
imp 22324 89
s 709
* 576 142
+ 22327 5
* 22326 22328
+ 142 22329
spec 22291 22330 2830
= 25 810
imp 22332 89
all 22333
imp 22334 89
imp 136 6836
spec 190 5 2830
spec 22336 576 22337
= 143 810
imp 22339 89
all 22340
imp 22341 89
imp 17322 136
imp 15602 22343
= 143 17
imp 22345 89
all 22346
imp 22347 89
imp 123 1012
imp 22348 22349
all 22350
spec 140 5 2830
spec 22351 127 22352
spec 22344 576 22353
mp 14610 22354 2830
+ 19270 1
= 22356 810
imp 22357 89
all 22358
imp 22359 89
= 143 19270
imp 22361 89
all 22362
imp 22363 89
* 51 755
= 9605 22365
imp 22366 89
all 22367
imp 22368 89
+ 22365 1
= 22370 5
imp 22371 89
all 22372
imp 22373 89
imp 22374 17322
imp 22369 22375
= 9617 17
imp 22377 89
all 22378
imp 22379 89
imp 123 12057
imp 22380 22381
all 22382
spec 140 127 2830
spec 22383 6649 22384
spec 22376 576 22385
= 127 6649
spec 17343 6649 17344
= 1 19270
refl 6649
law 22390
subst 22389 6649 127 6650 22391
mp 22387 22388 22392
mp 22364 22386 22393
= 143 142
imp 22395 89
all 22396
imp 22397 89
= 22370 945
imp 22399 89
all 22400
imp 22401 89
imp 17322 22402
imp 15559 22403
= 298 940
imp 22405 89
all 22406
imp 22407 89
+ 7882 1
= 22409 1303
imp 22410 89
all 22411
imp 22412 89
imp 123 22413
imp 22408 22414
all 22415
= 22409 163
imp 22417 89
all 22418
imp 22419 89
imp 123 22420
imp 876 22421
all 22422
all 22423
spec 172 51 2830
spec 22424 183 22425
spec 22416 127 22426
spec 22404 127 22427
spec 655 17 2830
mp 15555 22428 22429
spec 107 127 2830
mp 22398 22430 22431
mp 22360 22394 22432
mp 22342 22355 22433
mp 22335 22338 22434
mp 843 2830 22435
* 1 22328
+ 22437 142
* 22438 577
+ 22439 5
= 22330 22440
spec 22300 22438 2830
s 853
* 22443 22296
+ 755 22444
* 1 22296
+ 22446 755
* 22447 811
+ 22448 17
= 22445 22449
s 21534
* 8758 591
+ 22452 5
* 22451 22453
+ 591 22454
* 1 22453
+ 22456 591
* 22457 8759
+ 22458 5
= 22455 22459
all 22460
s 21557
* 21001 17
+ 22463 5
* 22462 22464
+ 17 22465
* 1 22464
+ 22467 17
* 22468 21002
+ 22469 5
= 22466 22470
all 22471
all 22472
spec 838 576 2830
spec 22473 142 22474
spec 22461 5 22475
spec 22450 1 22476
mp 22441 22442 22477
intro 22478
mp 22302 22436 22479
intro 22480
mp 22305 2830 22481
= 21612 22310
imp 22483 89
all 22484
imp 22485 89
* 20182 1
= 22487 5
imp 22488 89
all 22489
imp 22490 89
+ 1066 5
= 22492 20219
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 20218 22497
imp 22498 89
imp 22491 22499
imp 20226 22500
+ 22452 127
* 22244 22502
= 184 20228
imp 22504 89
all 22505
imp 22506 89
+ 20233 17
= 1099 22508
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
imp 22507 22513
imp 22514 89
* 20228 1
= 22516 5
imp 22517 89
all 22518
imp 22519 89
+ 1099 5
= 22521 22508
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22507 22526
imp 22527 89
imp 22520 22528
imp 22515 22529
all 22530
= 184 20753
imp 22532 89
all 22533
imp 22534 89
+ 20758 17
= 1916 22536
imp 22537 89
all 22538
imp 22539 89
imp 22540 89
imp 22535 22541
imp 22542 89
* 20753 1
= 22544 5
imp 22545 89
all 22546
imp 22547 89
+ 1916 5
= 22549 22536
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 22535 22554
imp 22555 89
imp 22548 22556
imp 22543 22557
all 22558
all 22559
= 2076 845
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
imp 843 22565
imp 22566 89
+ 2076 5
= 22568 845
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 843 22573
imp 22574 89
imp 857 22575
imp 22567 22576
all 22577
all 22578
all 22579
spec 871 591 2830
spec 22580 755 22581
spec 22560 5 22582
spec 22531 1 22583
spec 22501 22503 22584
mp 910 22585 2830
= 21612 22307
imp 22587 89
all 22588
imp 22589 89
* 1165 901
s 22591
* 22592 142
s 22593
= 22487 22594
imp 22595 89
all 22596
imp 22597 89
* 22594 5
= 22487 22599
imp 22600 89
all 22601
imp 22602 89
imp 22598 22603
= 22516 17
imp 22605 89
all 22606
imp 22607 89
= 22516 69
imp 22609 89
all 22610
imp 22611 89
imp 22608 22612
all 22613
spec 671 22241 2830
spec 22614 22244 22615
spec 22604 22502 22616
* 6 901
s 22618
* 22619 1
= 22620 22594
imp 22621 89
all 22622
imp 22623 89
imp 10896 22624
spec 22625 5 2830
mp 894 22626 2830
mp 22590 22617 22627
mp 22486 22586 22628
intro 22629
intro 22630
gen 22631
gen 22632
mp 22322 22482 22633
intro 22634
mp 22325 22331 22635
intro 22636
mp 22293 2830 22637
intro 22638
gen 22639
mp 22252 22275 22640
intro 22641
dne 22642
intro 22643
intro 22644
intro 22645
gen 22646
gen 22647
gen 22648
gen 22649
mp 934 22240 22650
intro 22651
mp 843 2830 2830
intro 22653
intro 22654
mp 851 2830 22655
intro 22656
dne 22657
mp 843 2830 22658
mp 849 2830 2830
intro 22660
intro 22661
mp 851 2830 22662
intro 22663
dne 22664
+ 591 17
= 22666 22276
imp 22667 89
all 22668
imp 22669 89
= 21534 17
imp 22671 89
all 22672
+ 21007 142
= 9382 22674
imp 22675 89
all 22676
imp 22677 89
* 8 8759
+ 22679 127
= 22666 22680
spec 22676 8 2830
* 18 21002
+ 22683 142
= 7878 22684
* 5 8759
+ 22686 127
subst 8015 591 22687 2830 13267
* 17 21002
+ 22689 142
+ 22690 1
= 22691 22684
* 21002 5
= 1 22693
refl 21534
law 22695
subst 22694 21534 17 2830 22696
subst 1472 17 21534 22697 6681
+ 22690 22693
= 22699 1
* 1 4499
* 5 4499
* 5 755
+ 22703 127
+ 22702 22704
+ 5 22705
+ 3346 22706
+ 22701 22707
+ 1 22708
= 1 22684
= 22684 1
+ 22702 22703
+ 5 22712
+ 3346 22713
+ 22701 22714
+ 1 22715
+ 22716 127
* 5 6322
* 17 6322
+ 22719 16388
+ 17 22720
+ 16507 22721
+ 22718 22722
+ 5 22723
+ 22724 142
= 22725 1
+ 22715 127
+ 1 22727
+ 22723 142
+ 5 22729
= 22730 8
= 22729 1
+ 22714 127
+ 22701 22733
+ 22722 142
+ 22718 22735
+ 22718 1
= 22736 22737
= 22735 1
+ 22713 127
+ 3346 22740
+ 22721 142
+ 16507 22742
+ 16507 1
= 22743 22744
= 22742 1
+ 22712 127
+ 5 22747
+ 22720 142
+ 17 22749
= 22750 25
+ 22720 1
+ 16388 1
+ 22719 22753
= 22752 22754
* 127 4842
+ 22756 5
+ 22757 1
+ 22756 8
= 22758 22759
all 22760
spec 23 22702 2830
spec 22761 22703 22762
spec 22755 127 22763
refl 22748
law 22765
subst 22751 22747 22705 22764 22766
+ 22721 1
+ 17 22752
= 22768 22769
= 174 10587
all 22771
spec 23 5 2830
spec 22772 22712 22773
spec 22770 127 22774
subst 22746 22748 22706 22767 22775
refl 22741
law 22777
subst 22745 22740 22706 22776 22778
+ 22722 1
+ 16507 22768
= 22780 22781
+ 16509 5
+ 22783 1
+ 16509 8
= 22784 22785
all 22786
spec 23 3346 2830
spec 22787 22713 22788
spec 22782 127 22789
subst 22739 22741 22707 22779 22790
refl 22734
law 22792
subst 22738 22733 22707 22791 22793
+ 22723 1
+ 22718 22780
= 22795 22796
* 17 4842
+ 22798 5
+ 22799 1
+ 22798 8
= 22800 22801
all 22802
spec 23 22701 2830
spec 22803 22714 22804
spec 22797 127 22805
subst 22732 22734 22708 22794 22806
refl 22728
law 22808
subst 22731 22727 22708 22807 22809
+ 22724 1
+ 5 22795
= 22811 22812
spec 22 22715 9948
spec 22813 127 22814
subst 22726 22728 22709 22810 22815
= 22684 9904
= 22683 1
+ 4499 755
+ 51 22819
* 13 22820
+ 6322 591
+ 51 22822
* 8223 22823
= 22824 1
+ 22701 3346
+ 1 22826
+ 22827 22713
+ 22718 16507
+ 5 22829
+ 22830 22721
= 22831 1
+ 22826 22713
+ 1 22833
+ 22829 22721
+ 5 22835
= 22836 8
+ 22829 1
+ 22718 22744
= 22838 22839
spec 22803 3346 22804
spec 22840 22713 22841
refl 22834
law 22843
subst 22837 22833 22715 22842 22844
+ 22830 1
+ 5 22838
= 22846 22847
spec 22 22826 9948
spec 22848 22713 22849
subst 22832 22834 22716 22845 22850
* 1 22820
* 5 22820
+ 22852 22853
* 5 22823
* 17 22823
+ 22855 22856
= 22857 1
+ 22827 22853
+ 22830 22856
= 22860 22846
= 22856 1
* 5 22819
+ 10620 22863
* 17 22822
+ 13961 22865
= 22866 1
+ 5 22863
+ 17 22865
= 22869 25
+ 6322 1
* 17 22871
+ 22719 70
= 22872 22873
* 127 8
+ 163 330
= 22875 22876
all 22877
spec 74 5 2830
spec 22878 4499 22879
spec 22874 755 22880
refl 22868
law 22882
subst 22870 22863 22712 22881 22883
+ 1 22865
= 22866 22885
spec 53 5 2830
refl 22864
law 22888
subst 22886 10620 5 22887 22889
subst 22867 22868 22713 22884 22890
* 17 298
+ 13961 70
= 22892 22893
spec 22878 51 22879
spec 22894 22819 22895
subst 22862 22864 22713 22891 22896
refl 22859
law 22898
subst 22861 22853 22713 22897 22899
+ 1 22856
= 22857 22901
= 22855 1
* 1 22819
+ 52 22904
* 5 22822
+ 10620 22906
= 22907 1
+ 1 22904
+ 5 22906
= 22910 8
* 5 22871
+ 22718 59
= 22912 22913
spec 73 4499 10630
spec 22914 755 22915
refl 22909
law 22917
subst 22911 22904 22826 22916 22918
+ 1 22906
= 22907 22920
refl 22905
law 22922
subst 22921 52 1 10623 22923
subst 22908 22909 22827 22919 22924
spec 10629 22819 10631
subst 22903 22905 22827 22925 22926
refl 22854
law 22928
subst 22902 22852 22827 22927 22929
subst 22858 22859 22828 22900 22930
* 8223 1
+ 59 70
= 22932 22933
spec 80 1 2830
spec 79 5 22935
spec 22934 22820 22936
subst 22825 22854 22828 22931 22937
subst 22825 22828 22716 22851 22938
* 13 8759
* 8223 21002
= 22941 22932
= 21002 1
+ 22819 51
+ 22822 51
= 22945 1
+ 51 755
+ 4499 22947
+ 6322 298
+ 51 22871
= 22949 22950
+ 4842 8
+ 4842 1
+ 5 22953
= 22952 22954
all 22955
spec 34 4499 2830
spec 22956 51 22957
spec 22951 755 22958
+ 4499 9666
+ 591 51
+ 6322 22961
= 22962 22871
spec 16846 51 16847
refl 22960
law 22965
subst 22963 9666 22947 22964 22966
+ 22822 1
+ 6322 9617
= 22968 22969
+ 4842 5
+ 22971 1
= 22972 22952
all 22973
spec 23 4499 2830
spec 22974 755 22975
spec 22970 51 22976
subst 22946 22960 22948 22967 22977
subst 22946 22948 22820 22959 22978
s 22819
= 1 22945
+ 22819 0
s 22982
+ 22822 0
s 22984
= 22985 208
add0 22819
law 22987
refl 22983
law 22989
subst 22986 22982 22819 22988 22990
addS 22819 0
law 22992
subst 22946 22983 22980 22991 22993
refl 22944
law 22995
subst 22981 22944 22980 22994 22996
= 21002 208
= 21001 1
* 9652 755
* 22947 591
= 23001 1
+ 755 4499
spec 16846 4499 16847
+ 22365 4499
* 51 591
+ 23006 6322
+ 1 6322
= 23007 23008
spec 56 755 2830
refl 23005
law 23011
subst 23009 22365 755 23010 23012
* 22947 1
+ 55 1559
= 23014 23015
spec 7897 142 7898
spec 23016 755 23017
subst 23002 23005 23003 23013 23018
subst 23002 23003 22819 23004 23019
= 21001 6399
= 940 1
= 1 9666
= 9666 1
+ 142 0
s 23025
= 9134 208
add0 142
law 23028
refl 23026
law 23030
subst 23027 23025 142 23029 23031
addS 142 0
law 23033
subst 23024 23026 434 23032 23034
refl 9664
law 23036
subst 23023 9664 434 23035 23037
subst 23022 9664 9652 9669 23038
refl 8758
law 23040
subst 23021 434 9652 23039 23041
subst 22999 23000 22819 23020 23042
refl 8759
law 23044
subst 22998 8758 22819 23043 23045
subst 22943 22980 22944 22997 23046
subst 22943 22944 22820 22979 23047
refl 22940
law 23049
subst 22942 8759 22820 23048 23050
= 22683 21007
refl 22679
law 23053
subst 23052 8 13 10726 23054
subst 22818 22940 22821 23051 23055
subst 22818 22821 22716 22939 23056
refl 22680
law 23058
subst 22817 22679 22716 23057 23059
subst 22711 22717 22709 22816 23060
subst 22710 22680 22709 23061 23059
+ 22706 22827
+ 16388 142
+ 22719 23064
+ 17 23065
+ 23066 22830
= 23067 1
+ 3346 22705
+ 22701 23069
+ 1 23070
+ 5 23071
+ 16507 23065
+ 22718 23073
+ 5 23074
+ 17 23075
= 23076 1
+ 5 23070
+ 1 23078
+ 17 23074
+ 5 23080
= 23081 8
= 23080 1
+ 5 23069
+ 22701 23084
+ 17 23073
+ 22718 23086
= 23087 22737
+ 17 22744
+ 16507 25
= 23089 23090
spec 10590 3346 10591
spec 23091 22705 23092
refl 23085
law 23094
subst 23088 23084 22707 23093 23095
+ 17 22737
+ 22718 25
= 23097 23098
spec 10590 22701 10591
spec 23099 23069 23100
subst 23083 23085 22708 23096 23101
refl 23079
law 23103
subst 23082 23078 22708 23102 23104
spec 32 23070 10592
subst 23077 23079 22709 23105 23106
+ 22705 22827
+ 5 23108
+ 23065 22830
+ 17 23110
= 23111 25
= 23110 1
+ 3346 22704
+ 22701 23114
+ 1 23115
+ 22702 23116
+ 16507 23064
+ 22718 23118
+ 5 23119
+ 22719 23120
= 23121 1
+ 22702 23115
+ 1 23123
+ 22719 23119
+ 5 23125
= 23126 8
= 23125 1
+ 22702 23114
+ 22701 23129
+ 22719 23118
+ 22718 23131
= 23132 22737
+ 22719 22744
+ 22719 1
+ 16507 23135
= 23134 23136
+ 22756 1
+ 5 23138
= 22759 23139
all 23140
spec 34 22702 2830
spec 23141 3346 23142
spec 23137 22704 23143
refl 23130
law 23145
subst 23133 23129 23069 23144 23146
+ 22719 22737
+ 22718 23135
= 23148 23149
spec 23141 22701 23142
spec 23150 23114 23151
subst 23128 23130 23070 23147 23152
refl 23124
law 23154
subst 23127 23123 23070 23153 23155
+ 22719 8
+ 5 23135
= 23157 23158
spec 23141 1 23142
spec 23159 23115 23160
subst 23122 23124 23071 23156 23161
+ 22704 22827
+ 22702 23163
+ 23064 22830
+ 22719 23165
= 23166 23135
= 23165 1
+ 3346 127
+ 22701 23169
+ 1 23170
+ 22703 23171
+ 16507 142
+ 22718 23173
+ 5 23174
+ 16388 23175
= 23176 1
+ 22703 23170
+ 1 23178
+ 16388 23174
+ 5 23180
= 23181 8
= 23180 1
+ 22703 23169
+ 22701 23184
+ 16388 23173
+ 22718 23186
= 23187 22737
+ 16388 22744
+ 16507 22753
= 23189 23190
+ 5648 8
+ 5648 1
+ 5 23193
= 23192 23194
all 23195
spec 34 22703 2830
spec 23196 3346 23197
spec 23191 127 23198
refl 23185
law 23200
subst 23188 23184 23114 23199 23201
+ 16388 22737
+ 22718 22753
= 23203 23204
spec 23196 22701 23197
spec 23205 23169 23206
subst 23183 23185 23115 23202 23207
refl 23179
law 23209
subst 23182 23178 23115 23208 23210
+ 16388 8
+ 5 22753
= 23212 23213
spec 23196 1 23197
spec 23214 23170 23215
subst 23177 23179 23116 23211 23216
+ 127 22827
+ 22703 23218
+ 142 22830
+ 16388 23220
= 23221 22753
= 23220 1
+ 127 22826
+ 1 23224
+ 142 22829
+ 5 23226
= 23227 8
= 23226 1
+ 127 3346
+ 22701 23230
+ 142 16507
+ 22718 23232
= 23233 22737
spec 9905 3346 9906
refl 23231
law 23236
subst 23234 23230 23169 23235 23237
+ 142 22737
+ 22718 143
= 23239 23240
spec 9917 22701 9918
spec 23241 3346 23242
subst 23229 23231 23170 23238 23243
refl 23225
law 23245
subst 23228 23224 23170 23244 23246
spec 9917 1 9918
spec 9659 22826 23248
subst 23223 23225 23171 23247 23249
refl 23219
law 23251
subst 23222 23218 23171 23250 23252
+ 23064 1
+ 16388 143
= 23254 23255
+ 5648 5
+ 23257 1
= 23258 23192
all 23259
spec 23 22703 2830
spec 23260 127 23261
spec 23256 22827 23262
subst 23168 23219 23172 23253 23263
subst 23168 23172 23116 23217 23264
refl 23164
law 23266
subst 23167 23163 23116 23265 23267
+ 23065 1
+ 22719 23254
= 23269 23270
spec 22761 22704 22762
spec 23271 22827 23272
subst 23113 23164 23117 23268 23273
subst 23113 23117 23071 23162 23274
refl 23109
law 23276
subst 23112 23108 23071 23275 23277
+ 23066 1
+ 17 23269
= 23279 23280
spec 22772 22705 22773
spec 23281 22827 23282
subst 23068 23109 23072 23278 23283
subst 23068 23072 22709 23107 23284
+ 22706 21534
+ 23066 22693
= 23287 23279
= 22693 1
* 22820 1
* 22823 5
= 23291 1
* 22819 1
+ 55 23293
* 22822 5
+ 557 23295
= 23296 1
+ 1 23293
+ 5 23295
= 23299 8
= 23295 1
+ 14453 1559
* 6322 5
+ 23303 8027
= 23304 1
+ 22701 1559
+ 22718 8027
= 23307 22737
= 6326 6399
spec 66 755 2830
spec 23309 1 23310
refl 23306
law 23312
subst 23308 1559 3346 23311 23313
= 23304 17493
= 23303 1
* 142 3346
* 755 16507
= 23318 1
* 5332 755
* 22703 1
* 5 1559
= 23321 23322
spec 85 142 3982
spec 23323 755 23324
* 1592 755
* 1557 591
= 23327 6399
spec 7599 1 7600
refl 23326
law 23330
subst 23328 1592 5332 23329 23331
= 1 23327
* 8027 1
* 591 59
= 23334 23335
all 23336
spec 86 142 2830
spec 23337 1 23338
spec 14438 755 23339
subst 23333 23326 23317 23340 23331
subst 23319 23326 23320 23332 23341
subst 23319 23320 22701 23325 23342
* 755 8027
= 23344 1559
refl 14454
law 23346
subst 23345 1559 3346 23311 23347
* 6322 1
* 755 6326
= 23349 23350
spec 23337 755 23338
spec 23351 1 23352
subst 23316 14454 23317 23348 23353
subst 23316 23317 22701 23343 23354
refl 23302
law 23356
subst 23315 14453 22701 23355 23357
subst 23305 23306 22826 23314 23358
* 22822 1
+ 23349 6326
= 23360 23361
* 22971 1
+ 6372 59
= 23363 23364
all 23365
spec 80 4499 2830
spec 23366 755 23367
spec 23362 1 23368
subst 23301 23302 22826 23359 23369
refl 23298
law 23371
subst 23300 23293 22826 23370 23372
+ 1 23295
= 23296 23374
spec 56 1 2830
refl 23294
law 23377
subst 23375 55 1 23376 23378
subst 23297 23298 22827 23373 23379
* 22823 1
+ 55 23360
= 23381 23382
spec 7897 22819 7898
spec 23383 1 23384
subst 23292 23294 22827 23380 23385
= 22693 64
subst 23387 8759 22820 23048 22696
subst 23289 23290 22827 23386 23388
refl 23286
law 23390
subst 23288 21534 22827 23389 23391
+ 1 22693
= 22699 23393
= 22690 1
= 22690 9904
= 22689 1
= 22689 70
refl 22686
law 23399
subst 23398 8759 22820 23048 23400
subst 23397 22853 22713 22897 23401
refl 22687
law 23403
subst 23396 22686 22713 23402 23404
subst 23395 22740 22706 22776 23405
+ 22687 21534
refl 23407
law 23408
subst 23394 22687 22706 23406 23409
subst 22700 23286 23063 23392 23410
subst 22700 23063 22709 23285 23411
subst 22700 22709 22680 23062 23412
subst 22692 21534 17 22698 23413
subst 22685 22687 591 22688 23414
mp 22681 22682 23415
intro 23416
mp 22678 2830 23417
intro 23418
gen 23419
mp 22673 2830 23420
intro 23421
dne 23422
mp 22670 2830 23423
intro 23424
gen 23425
mp 848 22665 23426
intro 23427
dne 23428
mp 862 22659 23429
intro 23430
intro 23431
intro 23432
gen 23433
gen 23434
gen 23435
gen 23436
gen 23437
mp 872 22652 23438
intro 23439
* 1042 1687
+ 127 23441
= 23442 1
* 1 3978
* 127 127
* 17 23445
* 1 23446
+ 17 1823
+ 5 23448
+ 23447 23449
+ 14505 23450
+ 23444 23451
+ 64 23452
* 5 1687
+ 23454 127
* 23455 434
+ 23456 17
= 1 23457
= 23457 1
+ 23447 23448
+ 14505 23460
+ 23444 23461
+ 64 23462
+ 23463 5
* 5 1818
* 142 142
* 127 23466
* 5 23467
+ 127 2462
+ 23468 23469
+ 14414 23470
+ 23465 23471
+ 3988 23472
+ 23473 17
= 23474 1
+ 23462 5
+ 64 23476
+ 23472 17
+ 3988 23478
= 23479 3989
= 23478 1
+ 23461 5
+ 23444 23482
+ 23471 17
+ 23465 23484
+ 23465 1
= 23485 23486
= 23484 1
+ 23460 5
+ 14505 23489
+ 23470 17
+ 14414 23491
+ 14414 1
= 23492 23493
= 23491 1
+ 23448 5
+ 23447 23496
+ 23469 17
+ 23468 23498
+ 23468 1
= 23499 23500
= 23498 1
+ 5 1823
+ 17 23503
+ 127 25
+ 17 128
= 23505 23506
spec 9660 5 9661
spec 23507 1823 23508
+ 17 10741
+ 2462 17
+ 127 23511
= 23512 128
+ 2462 1
+ 1 2462
= 23514 23515
spec 15 1823 2830
spec 23516 5 23517
refl 23510
law 23519
subst 23513 10741 23503 23518 23520
+ 23469 1
+ 127 23514
= 23522 23523
spec 9679 1823 9680
spec 23524 5 23525
subst 23502 23510 23504 23521 23526
subst 23502 23504 23449 23509 23527
refl 23497
law 23529
subst 23501 23496 23449 23528 23530
+ 23470 1
+ 23468 23522
= 23532 23533
* 755 755
* 142 23535
* 17 23536
+ 23537 5
+ 23538 1
+ 23537 8
= 23539 23540
all 23541
spec 23 23447 2830
spec 23542 23448 23543
spec 23534 5 23544
subst 23495 23497 23450 23531 23545
refl 23490
law 23547
subst 23494 23489 23450 23546 23548
+ 23471 1
+ 14414 23532
= 23550 23551
* 17 4499
+ 23553 5
+ 23554 1
+ 23553 8
= 23555 23556
all 23557
spec 23 14505 2830
spec 23558 23460 23559
spec 23552 5 23560
subst 23488 23490 23451 23549 23561
refl 23483
law 23563
subst 23487 23482 23451 23562 23564
+ 23472 1
+ 23465 23550
= 23566 23567
* 17 2465
+ 23569 5
+ 23570 1
+ 23569 8
= 23571 23572
all 23573
spec 23 23444 2830
spec 23574 23461 23575
spec 23568 5 23576
subst 23481 23483 23452 23565 23577
refl 23477
law 23579
subst 23480 23476 23452 23578 23580
+ 23473 1
+ 3988 23566
= 23582 23583
spec 10744 23462 10745
spec 23584 5 23585
subst 23475 23477 23453 23581 23586
= 23457 42
= 23456 1
+ 14505 17
+ 64 23590
* 23591 9599
+ 14414 127
+ 3988 23593
* 23594 9652
= 23595 1
+ 64 23444
+ 23597 23461
+ 3988 23465
+ 23599 1
+ 3988 23486
= 23600 23601
spec 10744 23444 10745
spec 23602 23461 23603
* 64 9599
* 23590 9599
+ 23605 23606
* 3988 9652
* 23593 9652
+ 23608 23609
= 23610 1
+ 23597 23606
+ 23599 23609
= 23613 23600
= 23609 1
+ 14505 23447
+ 23616 23448
+ 14414 23468
+ 23618 1
+ 14414 23500
= 23619 23620
spec 23558 23447 23559
spec 23621 23448 23622
* 14505 9599
* 17 9599
+ 23624 23625
* 14414 9652
* 127 9652
+ 23627 23628
= 23629 1
+ 23616 23625
+ 23618 23628
= 23632 23619
= 23628 1
+ 13961 1823
* 127 51
+ 23636 2462
= 23637 23515
refl 23635
law 23639
subst 23638 13961 17 13962 23640
* 127 298
+ 23636 330
= 23642 23643
= 10154 10159
all 23645
spec 74 17 2830
spec 23646 51 23647
spec 23644 127 23648
subst 23634 23635 23448 23641 23649
refl 23631
law 23651
subst 23633 23625 23448 23650 23652
+ 1 23628
= 23629 23654
= 23627 1
* 14505 51
* 14505 127
+ 23657 23658
* 14414 51
* 14414 142
+ 23660 23661
= 23662 1
+ 14505 23658
+ 14414 23661
= 23665 23493
= 23661 1
* 1823 127
* 1 23668
* 2462 142
* 5 23670
= 23671 59
spec 14569 127 14570
refl 23669
law 23674
subst 23672 23668 23446 23673 23675
* 14414 1
* 5 14567
= 23677 23678
spec 85 1823 3982
spec 23679 127 23680
subst 23667 23669 23447 23676 23681
refl 23664
law 23683
subst 23666 23658 23447 23682 23684
+ 1 23661
= 23662 23686
spec 53 14505 2830
refl 23659
law 23689
subst 23687 23657 14505 23688 23690
subst 23663 23664 23616 23685 23691
* 14414 298
+ 23660 23677
= 23693 23694
* 23553 8
* 23553 5
* 23553 1
+ 23697 23698
= 23696 23699
all 23700
spec 74 14505 2830
spec 23701 51 23702
spec 23695 127 23703
subst 23656 23659 23616 23692 23704
refl 23626
law 23706
subst 23655 23624 23616 23705 23707
subst 23630 23631 23617 23653 23708
* 23593 1
+ 23677 330
= 23710 23711
* 23554 1
+ 23698 59
= 23713 23714
all 23715
spec 80 14505 2830
spec 23716 17 23717
spec 23712 9599 23718
subst 23615 23626 23617 23709 23719
subst 23615 23617 23461 23623 23720
refl 23612
law 23722
subst 23614 23606 23461 23721 23723
+ 1 23609
= 23610 23725
= 23608 1
* 64 51
* 64 127
+ 23728 23729
* 3988 51
* 3988 142
+ 23731 23732
= 23733 1
+ 64 23729
+ 3988 23732
= 23736 3989
* 3988 1
* 5 70
= 23738 23739
spec 85 5 3982
spec 23740 127 23741
refl 23735
law 23743
subst 23737 23729 23444 23742 23744
+ 1 23732
= 23733 23746
spec 53 64 2830
refl 23730
law 23749
subst 23747 23728 64 23748 23750
subst 23734 23735 23597 23745 23751
* 3988 298
+ 23731 23738
= 23753 23754
* 1823 8
* 1823 5
+ 23757 14543
= 23756 23758
all 23759
spec 74 64 2830
spec 23760 51 23761
spec 23755 127 23762
subst 23727 23730 23597 23752 23763
refl 23607
law 23765
subst 23726 23605 23597 23764 23766
subst 23611 23612 23598 23724 23767
* 23594 1
+ 23738 23710
= 23769 23770
* 10741 1
+ 14543 59
= 23772 23773
all 23774
spec 80 64 2830
spec 23775 23590 23776
spec 23771 9599 23777
subst 23596 23607 23598 23768 23778
subst 23596 23598 23463 23604 23779
* 23591 394
* 23594 434
= 23782 23769
= 434 1
= 1 9664
= 9664 1
= 23026 208
refl 9631
law 23788
subst 23787 9274 127 15115 23789
addS 127 0
law 23791
subst 23786 9631 394 23790 23792
refl 9628
law 23794
subst 23785 9628 394 23793 23795
subst 23784 9628 9599 9942 23796
refl 23781
law 23798
subst 23783 394 9599 23797 23799
* 1 434
= 23456 23801
= 23455 1
+ 64 14505
+ 23804 17
+ 3988 14414
+ 23806 1
+ 3988 23493
= 23807 23808
spec 10744 14505 10745
spec 23809 17 23810
= 23455 7878
= 23454 1
* 1 23503
* 5 25
+ 3988 59
= 23815 23816
spec 73 5 10630
spec 23817 1823 23818
= 23454 59
= 1687 1
= 1687 42
refl 828
law 23823
subst 23822 739 1823 14514 23824
subst 23821 10741 23503 23518 23825
refl 831
law 23827
subst 23820 828 23503 23826 23828
subst 23813 23814 23804 23819 23829
refl 832
law 23831
subst 23812 831 23804 23830 23832
subst 23803 23805 23591 23811 23833
refl 833
law 23835
subst 23802 832 23591 23834 23836
subst 23589 23781 23592 23800 23837
subst 23589 23592 23463 23780 23838
refl 834
law 23840
subst 23588 833 23463 23839 23841
subst 23459 23464 23453 23587 23842
subst 23458 834 23453 23843 23841
+ 23447 23503
+ 14505 23845
+ 23444 23846
+ 64 23847
+ 17 23848
+ 17 2462
+ 23468 23850
+ 14414 23851
+ 23465 23852
+ 3988 23853
+ 127 23854
= 23855 1
+ 17 23847
+ 64 23857
+ 127 23853
+ 3988 23859
= 23860 3989
= 23859 1
+ 17 23846
+ 23444 23863
+ 127 23852
+ 23465 23865
= 23866 23486
= 23865 1
+ 17 23845
+ 14505 23869
+ 127 23851
+ 14414 23871
= 23872 23493
= 23871 1
+ 23447 23504
+ 127 23850
+ 23468 23876
= 23877 23500
refl 23875
law 23879
subst 23878 23504 23449 23509 23880
+ 127 23500
+ 23468 128
= 23882 23883
spec 9660 23447 9661
spec 23884 23503 23885
subst 23874 23875 23450 23881 23886
refl 23870
law 23888
subst 23873 23869 23450 23887 23889
+ 127 23493
+ 14414 128
= 23891 23892
spec 9660 14505 9661
spec 23893 23845 23894
subst 23868 23870 23451 23890 23895
refl 23864
law 23897
subst 23867 23863 23451 23896 23898
+ 127 23486
+ 23465 128
= 23900 23901
spec 9660 23444 9661
spec 23902 23846 23903
subst 23862 23864 23452 23899 23904
refl 23858
law 23906
subst 23861 23857 23452 23905 23907
+ 127 3989
+ 3988 128
= 23909 23910
spec 9660 64 9661
spec 23911 23847 23912
subst 23856 23858 23453 23908 23913
= 23442 128
= 23441 1
+ 1 7863
+ 51 23917
* 23918 23503
+ 5 14140
+ 51 23920
* 23921 23850
= 23922 1
+ 23444 23616
+ 64 23924
+ 23503 23925
+ 23465 23618
+ 3988 23927
+ 23850 23928
= 23929 1
+ 23447 1823
+ 14505 23931
+ 23444 23932
+ 64 23933
+ 5 23934
+ 23468 2462
+ 14414 23936
+ 23465 23937
+ 3988 23938
+ 17 23939
= 23940 1
+ 5 23933
+ 64 23942
+ 17 23938
+ 3988 23944
= 23945 3989
= 23944 1
+ 5 23932
+ 23444 23948
+ 17 23937
+ 23465 23950
= 23951 23486
= 23950 1
+ 5 23931
+ 14505 23954
+ 17 23936
+ 14414 23956
= 23957 23493
+ 17 23500
+ 23468 25
= 23959 23960
spec 10590 23447 10591
spec 23961 1823 23962
refl 23955
law 23964
subst 23958 23954 23845 23963 23965
+ 17 23493
+ 14414 25
= 23967 23968
spec 10590 14505 10591
spec 23969 23931 23970
subst 23953 23955 23846 23966 23971
refl 23949
law 23973
subst 23952 23948 23846 23972 23974
+ 17 23486
+ 23465 25
= 23976 23977
spec 10590 23444 10591
spec 23978 23932 23979
subst 23947 23949 23847 23975 23980
refl 23943
law 23982
subst 23946 23942 23847 23981 23983
+ 17 3989
= 23985 10739
spec 10590 64 10591
spec 23986 23933 23987
subst 23941 23943 23848 23984 23988
+ 1823 23925
+ 5 23990
+ 2462 23928
+ 17 23992
= 23993 25
= 23992 1
+ 1823 23924
+ 64 23996
+ 2462 23927
+ 3988 23998
= 23999 3989
= 23998 1
+ 1823 23616
+ 23444 24002
+ 2462 23618
+ 23465 24004
= 24005 23486
= 24004 1
+ 1823 23447
+ 14505 24008
+ 2462 23468
+ 14414 24010
= 24011 23493
spec 23516 23447 23517
refl 24009
law 24014
subst 24012 24008 23931 24013 24015
+ 2462 23493
+ 14414 23514
= 24017 24018
+ 4499 8
+ 4499 1
+ 5 24021
= 24020 24022
all 24023
spec 34 1823 2830
spec 24024 14505 24025
spec 24019 23447 24026
subst 24007 24009 23932 24016 24027
refl 24003
law 24029
subst 24006 24002 23932 24028 24030
+ 2462 23486
+ 23465 23514
= 24032 24033
spec 24024 23444 24025
spec 24034 23616 24035
subst 24001 24003 23933 24031 24036
refl 23997
law 24038
subst 24000 23996 23933 24037 24039
+ 2462 3989
+ 3988 23514
= 24041 24042
spec 24024 64 24025
spec 24043 23924 24044
subst 23995 23997 23934 24040 24045
refl 23991
law 24047
subst 23994 23990 23934 24046 24048
+ 23850 1
+ 17 23514
= 24050 24051
spec 22772 1823 22773
spec 24052 23925 24053
subst 23930 23991 23935 24049 24054
subst 23930 23935 23848 23989 24055
* 51 23503
* 23917 23503
+ 24057 24058
* 51 23850
* 23920 23850
+ 24060 24061
= 24062 1
+ 23503 24058
+ 23850 24061
= 24065 24050
= 24061 1
+ 23444 23447
+ 23804 24068
+ 23465 23468
+ 23806 24070
= 24071 1
+ 14505 24068
+ 64 24073
+ 14414 24070
+ 3988 24075
= 24076 3989
+ 14414 23486
+ 23465 23493
= 24078 24079
+ 23553 1
+ 5 24081
= 23556 24082
all 24083
spec 34 14505 2830
spec 24084 23444 24085
spec 24080 23447 24086
refl 24074
law 24088
subst 24077 24073 23924 24087 24089
spec 23809 24068 23810
subst 24072 24074 23925 24090 24091
* 7863 23503
+ 23814 24093
* 5 23850
* 14140 23850
+ 24095 24096
= 24097 1
+ 23804 24093
+ 23806 24096
= 24100 23807
= 24096 1
* 7863 5
* 7863 1823
+ 24103 24104
* 14140 17
* 14140 2462
+ 24106 24107
= 24108 1
+ 23444 24104
+ 23465 24107
= 24111 23486
= 24107 1
* 127 1823
* 1 24114
* 142 2462
* 5 24116
= 24117 59
= 24116 1
* 739 127
* 1686 142
= 24121 5332
refl 24120
law 24123
subst 24122 739 1823 14514 24124
= 1 24121
* 142 330
= 14492 24127
spec 14439 17 14440
spec 24128 127 24129
subst 24126 24120 24114 24130 24124
subst 24119 24120 23668 24125 24131
subst 24119 23668 23446 23673 24132
refl 24115
law 24134
subst 24118 24114 23446 24133 24135
spec 14521 1823 14522
subst 24113 24115 23447 24136 24137
refl 24110
law 24139
subst 24112 24104 23447 24138 24140
+ 1 24107
= 24108 24142
= 24106 1
* 1 163
* 5 161
= 24146 59
refl 24145
law 24148
subst 24147 163 3978 11690 24149
spec 14521 5 14522
subst 24144 24145 23444 24150 24151
refl 24105
law 24153
subst 24143 24103 23444 24152 24154
subst 24109 24110 24068 24141 24155
* 14140 25
+ 24106 14519
= 24157 24158
* 1813 8
* 1813 5
* 1813 1
+ 24161 24162
= 24160 24163
all 24164
spec 74 7863 2830
spec 24165 5 24166
spec 24159 1823 24167
subst 24102 24105 24068 24156 24168
refl 24099
law 24170
subst 24101 24093 24068 24169 24171
+ 1 24096
= 24097 24173
refl 24094
law 24175
subst 24174 23814 23804 23819 24176
subst 24098 24099 24069 24172 24177
* 23920 1
+ 59 14519
= 24179 24180
spec 79 7863 22935
spec 24181 23503 24182
subst 24067 24094 24069 24178 24183
subst 24067 24069 23925 24092 24184
refl 24064
law 24186
subst 24066 24058 23925 24185 24187
+ 1 24061
= 24062 24189
= 24060 1
* 51 1823
+ 557 24192
* 51 2462
+ 7882 24194
= 24195 1
+ 5 24192
+ 17 24194
= 24198 25
spec 56 1823 2830
refl 24197
law 24201
subst 24199 24192 1823 24200 24202
+ 1 24194
= 24195 24204
refl 24193
law 24206
subst 24205 557 5 6683 24207
subst 24196 24197 23503 24203 24208
* 51 25
+ 7882 55
= 24210 24211
spec 10662 5 10663
spec 24212 1823 24213
subst 24191 24193 23503 24209 24214
refl 24059
law 24216
subst 24190 24057 23503 24215 24217
subst 24063 24064 23926 24188 24218
* 23921 1
+ 55 24179
= 24220 24221
spec 7897 23917 7898
spec 24222 23503 24223
subst 23923 24059 23926 24219 24224
subst 23923 23926 23848 24056 24225
* 23918 828
* 23921 1687
= 24228 24220
refl 24227
law 24230
subst 24229 828 23503 23826 24231
* 1 1687
= 23441 24233
= 1042 1
+ 23917 51
+ 23920 51
= 24237 1
+ 51 7863
+ 1 24239
spec 9935 7863 9937
+ 7863 51
+ 1 24242
+ 14140 51
+ 5 24244
= 24245 8
+ 14140 1
+ 1 14140
= 24247 24248
spec 15 7863 2830
spec 24249 51 24250
refl 24243
law 24252
subst 24246 24242 24239 24251 24253
+ 23920 1
+ 5 24247
= 24255 24256
spec 22 7863 9948
spec 24257 51 24258
subst 24238 24243 24240 24254 24259
subst 24238 24240 23918 24241 24260
s 23917
= 1 24237
+ 23917 0
s 24264
+ 23920 0
s 24266
= 24267 208
add0 23917
law 24269
refl 24265
law 24271
subst 24268 24264 23917 24270 24272
addS 23917 0
law 24274
subst 24238 24265 24262 24273 24275
refl 24236
law 24277
subst 24263 24236 24262 24276 24278
= 1042 208
= 945 1
* 9599 1
* 9652 5
= 24283 1
+ 55 330
+ 557 1590
= 24286 1
+ 1 330
+ 5 1590
= 24289 8
refl 24288
law 24291
subst 24290 330 7863 14527 24292
+ 1 1590
= 24286 24294
refl 24285
law 24296
subst 24295 55 1 23376 24297
subst 24287 24288 23917 24293 24298
* 9652 1
+ 55 1592
= 24300 24301
spec 7897 127 7898
spec 24302 1 24303
subst 24284 24285 23917 24299 24304
= 945 64
refl 695
law 24307
subst 24306 394 9599 23797 24308
subst 24281 24282 23917 24305 24309
refl 827
law 24311
subst 24280 695 23917 24310 24312
subst 24235 24262 24236 24279 24313
subst 24235 24236 23918 24261 24314
refl 829
law 24316
subst 24234 827 23918 24315 24317
subst 23916 24227 23919 24232 24318
subst 23916 23919 23848 24226 24319
refl 830
law 24321
subst 23915 829 23848 24320 24322
subst 23443 23849 23453 23914 24323
subst 23443 23453 834 23844 24324
gen 24325
gen 24326
gen 24327
gen 24328
mp 839 23440 24329
intro 24330
imp 806 22248
all 24332
imp 24333 89
all 24334
imp 24335 89
imp 219 24336
all 24337
spec 24337 1 2830
mp 107 24339 4060
intro 24340
imp 694 22248
all 24342
imp 24343 89
all 24344
imp 24345 89
imp 317 24346
imp 24337 24347
all 24348
imp 2843 817
all 24350
imp 24351 89
all 24352
imp 24353 89
imp 112 24354
ind 24337
s 8790
* 24357 1
* 577 0
s 24359
= 24358 24360
imp 24361 89
all 24362
imp 24363 89
imp 2843 24364
all 24365
spec 24352 0 2830
mp 24366 24367 2871
intro 24368
intro 24369
mp 24355 24356 24370
spec 5027 5 5029
mp 117 24372 5031
mp 317 24373 2830
mp 219 2830 24374
* 21002 17
s 24376
= 22258 24377
imp 24378 89
all 24379
imp 24380 89
imp 14709 24381
all 24382
imp 24383 89
all 24384
imp 24385 89
= 8644 22451
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
all 24391
* 896 5
= 24393 22462
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 1654 24400
imp 22398 24401
imp 21000 24402
imp 14771 24403
imp 15610 1243
imp 302 24405
all 24406
* 1061 5
s 22487
= 24408 24409
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
all 24414
imp 24415 89
imp 317 24416
imp 14696 24417
imp 24407 24418
imp 14800 24419
all 24420
imp 754 1137
imp 302 24422
all 24423
* 1094 5
* 20301 1
s 24426
= 24425 24427
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 317 24434
imp 766 24435
imp 24424 24436
imp 14838 24437
all 24438
all 24439
spec 787 127 2830
spec 24440 17 24441
spec 24421 17 24442
spec 24404 5 24443
mp 750 24444 2830
mp 762 24445 2830
spec 107 17 2830
mp 4048 24446 24447
mp 1116 24448 2830
* 22592 17
s 24450
= 22620 24451
imp 24452 89
all 24453
imp 24454 89
imp 17739 24455
all 24456
imp 24457 89
all 24458
imp 24459 89
= 7 1165
imp 24461 89
all 24462
imp 24463 89
* 21254 1
* 21285 17
s 24466
= 24465 24467
imp 24468 89
all 24469
imp 24470 89
imp 24464 24471
all 24472
imp 24473 89
all 24474
imp 24475 89
* 142 24451
+ 24477 17
* 22592 24478
s 24479
= 22620 24480
imp 24481 89
all 24482
imp 24483 89
imp 17739 24484
all 24485
* 17 22451
+ 24487 1
spec 24474 24488 2830
* 1094 1
= 24490 5
imp 24491 89
all 24492
imp 24493 89
s 22693
* 22307 24495
* 127 24495
+ 24497 5
* 21002 24498
s 24499
= 1 24480
* 22592 1
s 24502
* 142 24503
+ 24504 1
* 22592 24505
s 24506
* 22594 24503
= 24507 24508
* 21285 1
s 24510
* 5 24511
+ 24512 1
* 21285 24513
s 24514
* 21285 5
s 24516
* 24517 24511
= 24515 24518
all 24519
spec 798 21002 2830
spec 24520 127 24521
spec 24509 5 24522
refl 24500
law 24524
subst 24501 24500 24496 24523 24525
imp 2502 89
* 22594 24451
= 22620 24528
imp 24529 89
all 24530
imp 24531 89
* 21285 755
s 24533
= 24490 24534
imp 24535 89
all 24536
imp 24537 89
* 24534 5
= 24490 24539
imp 24540 89
all 24541
imp 24542 89
imp 24538 24543
= 22544 17
imp 24545 89
all 24546
imp 24547 89
= 22544 69
imp 24549 89
all 24550
imp 24551 89
imp 24548 24552
all 24553
* 208 591
s 24555
spec 671 24556 2830
spec 24554 22307 24557
spec 24544 24495 24558
= 24465 24534
imp 24560 89
all 24561
imp 24562 89
imp 10896 24563
spec 24564 1 2830
spec 225 1 2830
spec 224 142 24566
spec 246 142 14710
mp 17739 24568 2830
mp 20447 24567 24569
mp 24527 24570 2830
mp 1695 24565 24571
mp 22624 24559 24572
mp 24532 2830 24573
intro 24574
* 21285 127
s 24576
* 24534 24577
= 24465 24578
imp 24579 89
all 24580
imp 24581 89
subst 261 1 142 2830 6503
* 1165 1066
s 24584
* 24585 1
= 24586 5
imp 24587 89
all 24588
imp 24589 89
* 24495 22307
= 1 24528
* 22594 1
* 1 22594
= 24593 24594
spec 66 22307 2830
spec 24595 24495 24596
refl 24496
law 24598
subst 24592 24496 24591 24597 24599
* 20271 1
= 24601 24451
imp 24602 89
all 24603
imp 24604 89
= 24586 24577
imp 24606 89
all 24607
imp 24608 89
* 24577 5
= 24586 24610
imp 24611 89
all 24612
imp 24613 89
imp 24609 24614
* 1379 1099
s 24616
* 24617 1
= 24618 17
imp 24619 89
all 24620
imp 24621 89
= 24618 69
imp 24623 89
all 24624
imp 24625 89
imp 24622 24626
all 24627
spec 671 20243 2830
spec 24628 24495 24629
spec 24615 22307 24630
* 20243 17
= 24632 24495
spec 24603 17 2830
mp 24633 24634 2830
intro 24635
mp 24605 24631 24636
subst 24590 24591 24496 24600 24637
subst 24582 142 1 24583 24638
mp 24532 2830 24639
intro 24640
mp 24527 24575 24641
intro 24642
dne 24643
subst 24494 24496 24500 24526 24644
intro 24645
gen 24646
mp 24486 24489 24647
intro 24648
mp 24476 2830 24649
intro 24650
gen 24651
mp 24389 2830 24652
intro 24653
dne 24654
mp 24460 2830 24655
intro 24656
gen 24657
mp 24392 24449 24658
intro 24659
dne 24660
mp 24386 2830 24661
intro 24662
gen 24663
mp 24335 24375 24664
intro 24665
dne 24666
intro 24667
intro 24668
gen 24669
mp 24349 24371 24670
mp 24338 24341 24671
intro 24672
intro 24673
gen 24674
gen 24675
mp 826 24331 24676
intro 24677
* 17 11281
+ 24679 5
* 127 24680
s 24681
= 24682 1
* 5 470
* 1 24684
+ 3348 3988
+ 24685 24686
+ 51 24687
s 739
* 24689 11281
= 1 24690
= 24690 1
+ 51 3988
* 24693 11283
+ 51 1823
* 24695 11708
= 24696 1
+ 24685 3988
+ 11283 24698
* 5 23446
+ 24700 1823
+ 11708 24701
= 24702 1
+ 3348 24698
+ 51 24704
+ 3978 24701
+ 51 24706
= 24707 298
+ 24700 1
+ 3978 24709
+ 24700 11288
= 24710 24711
+ 1818 8
= 24713 11720
all 24714
spec 34 3348 2830
spec 24715 24685 24716
spec 24712 3988 24717
refl 24705
law 24719
subst 24708 24704 24687 24718 24720
+ 11708 1
= 24722 11616
spec 10603 3348 10604
spec 24723 24698 24724
subst 24703 24705 24688 24721 24725
* 51 11283
* 3988 11283
+ 24727 24728
* 51 11708
* 1823 11708
+ 24730 24731
= 24732 1
+ 11283 24728
+ 11708 24731
= 24735 24722
= 24731 1
+ 3988 24685
= 4002 7885
spec 15 3988 2830
spec 24739 24685 24740
* 3988 3348
+ 23731 24742
* 1823 51
* 1823 3978
+ 24744 24745
= 24746 1
+ 3988 24742
+ 1823 24745
= 24749 4002
= 24745 1
* 1 470
* 5 24752
* 5 23445
* 17 24754
= 24755 1
* 64 470
spec 23740 470 23741
* 59 470
* 69 23445
* 1 23445
= 24760 24761
refl 24759
law 24763
subst 24762 59 64 6460 24764
= 1 24760
spec 5670 1 5671
spec 84 470 24767
subst 24766 24759 24753 24768 24764
subst 24756 24759 24757 24765 24769
subst 24756 24757 24685 24758 24770
* 17 3348
* 5 24772
* 127 3978
* 17 24774
= 24775 70
= 24774 1
* 3348 17
spec 3981 17 3983
* 70 17
* 163 127
= 24781 7863
refl 24780
law 24783
subst 24782 70 3348 11295 24784
= 1 24781
spec 5669 17 14557
subst 24786 24780 24772 24787 24784
subst 24777 24780 24778 24785 24788
subst 24777 24778 24752 24779 24789
refl 24773
law 24791
subst 24776 24772 24752 24790 24792
spec 16513 3348 16514
subst 24751 24773 24753 24793 24794
subst 24751 24753 24685 24771 24795
refl 24748
law 24797
subst 24750 24742 24685 24796 24798
+ 1 24745
= 24746 24800
spec 53 3988 2830
refl 24743
law 24803
subst 24801 23731 3988 24802 24804
subst 24747 24748 24738 24799 24805
* 1823 298
+ 24744 14543
= 24807 24808
* 2462 8
+ 14416 14567
= 24810 24811
all 24812
spec 74 3988 2830
spec 24813 51 24814
spec 24809 3348 24815
subst 24737 24743 24738 24806 24816
subst 24737 24738 24698 24741 24817
refl 24734
law 24819
subst 24736 24728 24698 24818 24820
+ 1 24731
= 24732 24822
= 24730 1
* 51 3348
+ 350 24825
* 51 3978
+ 350 24827
= 24828 1
+ 51 24825
+ 51 24827
= 24831 298
spec 56 3348 2830
refl 24830
law 24834
subst 24832 24825 3348 24833 24835
+ 1 24827
= 24828 24837
refl 24826
law 24839
subst 24838 350 51 10651 24840
subst 24829 24830 11283 24836 24841
spec 10658 3348 10664
subst 24824 24826 11283 24842 24843
refl 24729
law 24845
subst 24823 24727 11283 24844 24846
subst 24733 24734 24699 24821 24847
* 24695 1
+ 55 14543
= 24849 24850
spec 7897 3988 7898
spec 24851 11283 24852
subst 24697 24729 24699 24848 24853
subst 24697 24699 24688 24726 24854
* 24693 789
* 24695 11281
= 24857 24849
refl 24856
law 24859
subst 24858 789 11283 11326 24860
* 1 11281
= 24690 24862
= 24689 1
+ 3988 51
spec 24739 51 24740
s 3988
+ 1823 51
= 1 24868
= 24868 1
+ 3988 0
s 24871
+ 1823 0
s 24873
= 24874 208
add0 3988
law 24876
refl 24872
law 24878
subst 24875 24871 3988 24877 24879
addS 3988 0
law 24881
subst 24870 24872 24867 24880 24882
refl 24865
law 24884
subst 24869 24865 24867 24883 24885
= 24689 208
refl 794
law 24888
subst 24887 69 3988 13808 24889
subst 24864 24867 24865 24886 24890
subst 24864 24865 24693 24866 24891
refl 795
law 24893
subst 24863 794 24693 24892 24894
subst 24692 24856 24694 24861 24895
subst 24692 24694 24688 24855 24896
subst 24691 795 24688 24897 24894
+ 24687 51
+ 3978 1823
+ 24700 24900
+ 24901 51
= 24902 1
+ 51 24686
+ 24685 24904
+ 24700 298
+ 51 24709
= 24906 24907
* 17 23467
+ 24909 8
+ 24909 1
+ 5 24911
= 24910 24912
all 24913
spec 34 24685 2830
spec 24914 51 24915
spec 24908 24686 24916
+ 24686 51
+ 24685 24918
+ 24900 51
+ 24700 24920
= 24921 24709
= 24920 1
+ 3348 24693
= 11610 11616
spec 24715 51 24716
spec 24925 3988 24926
+ 3348 24865
+ 3978 24868
= 24929 11288
refl 24928
law 24931
subst 24930 24865 24693 24866 24932
+ 24900 1
+ 3978 4002
= 24934 24935
+ 11617 1
= 24937 24713
all 24938
spec 23 3348 2830
spec 24939 3988 24940
spec 24936 51 24941
subst 24923 24928 24924 24933 24942
subst 24923 24924 24904 24927 24943
refl 24919
law 24945
subst 24922 24918 24904 24944 24946
+ 24901 1
+ 24700 24934
= 24948 24949
+ 24909 5
+ 24951 1
= 24952 24910
all 24953
spec 23 24685 2830
spec 24954 24686 24955
spec 24950 51 24956
subst 24903 24919 24905 24947 24957
subst 24903 24905 24688 24917 24958
s 24687
= 1 24902
+ 24687 0
s 24962
+ 24901 0
s 24964
= 24965 208
add0 24687
law 24967
refl 24963
law 24969
subst 24966 24962 24687 24968 24970
addS 24687 0
law 24972
subst 24903 24963 24960 24971 24973
refl 24899
law 24975
subst 24961 24899 24960 24974 24976
= 24682 208
= 24681 1
* 1 3988
+ 24980 5
+ 1 24981
* 17 24982
* 5 1823
+ 24984 17
+ 5 24985
* 127 24986
= 24987 1
* 17 24981
+ 70 24989
* 127 24985
+ 163 24991
= 24992 1
+ 3348 24989
+ 3978 24991
= 24995 11288
= 24991 1
* 17 24980
+ 24998 69
* 127 24984
+ 25000 739
= 25001 1
+ 24685 69
+ 24700 739
= 25004 24709
refl 25003
law 25006
subst 25005 69 3988 13808 25007
+ 1 739
= 25001 25009
= 25000 1
* 17 3988
* 1 25012
* 5 24114
= 25014 59
= 24114 1
* 3988 17
spec 16513 17 16514
* 69 17
= 24120 7863
refl 25019
law 25021
subst 25020 69 3988 13808 25022
= 1 24120
spec 16523 17 16524
subst 25024 25019 25012 25025 25022
subst 25016 25019 25017 25023 25026
subst 25016 25017 24684 25018 25027
refl 25013
law 25029
subst 25015 25012 24684 25028 25030
* 3348 3988
spec 3981 3988 3983
* 70 3988
* 163 1823
= 25035 14505
refl 25034
law 25037
subst 25036 70 3348 11295 25038
= 1 25035
spec 5669 3988 14557
subst 25040 25034 24998 25041 25038
subst 25011 25034 25032 25039 25042
subst 25011 25032 25013 25033 25043
subst 25011 25013 24685 25031 25044
refl 24999
law 25046
subst 25010 24998 24685 25045 25047
subst 25002 25003 24698 25008 25048
+ 24984 1
* 127 25050
+ 25000 330
= 25051 25052
spec 23646 24980 23647
spec 25053 5 25054
subst 24997 24999 24698 25049 25055
refl 24994
law 25057
subst 24996 24989 24698 25056 25058
+ 1 24991
= 24992 25060
refl 24990
law 25062
subst 25061 70 3348 11295 25063
subst 24993 24994 24704 25059 25064
spec 23646 1 23647
spec 22877 24981 25066
subst 24988 24990 24704 25065 25067
subst 24988 24704 24687 24718 25068
= 24681 330
= 24680 1
+ 24981 1
+ 24985 5
= 25073 1
+ 24980 13
+ 24984 8
+ 5 25050
= 25076 25077
* 17 2462
+ 25079 8
+ 25079 1
+ 5 25081
= 25080 25082
all 25083
spec 34 24980 2830
spec 25084 1 25085
spec 25078 5 25086
+ 24980 8
+ 24984 18
= 25089 25050
refl 25088
law 25091
subst 25090 8 13 10726 25092
+ 24985 1
+ 24984 25
= 25094 25095
+ 25079 5
+ 25097 1
= 25098 25080
all 25099
spec 23 24980 2830
spec 25100 5 25101
spec 25096 1 25102
subst 25074 25088 25075 25093 25103
subst 25074 25075 24982 25087 25104
= 24680 13
= 24679 1
* 5 11283
* 17 11708
= 25109 1
+ 5 24980
spec 7906 24980 7907
* 5 3348
+ 10620 25113
* 17 3978
+ 13961 25115
= 25116 1
+ 5 25113
+ 17 25115
= 25119 25
= 25115 1
* 64 17
spec 23740 17 23741
* 59 17
* 69 127
= 25125 7863
refl 25124
law 25127
subst 25126 59 64 6460 25128
= 1 25125
spec 84 17 24767
subst 25130 25124 25113 25131 25128
subst 25121 25124 25122 25129 25132
subst 25121 25122 24980 25123 25133
refl 25118
law 25135
subst 25120 25113 24980 25134 25136
+ 1 25115
= 25116 25138
refl 25114
law 25140
subst 25139 10620 5 22887 25141
subst 25117 25118 25111 25137 25142
spec 22894 3348 22895
subst 25110 25114 25111 25143 25144
subst 25110 25111 24981 25112 25145
= 24679 70
refl 790
law 25148
subst 25147 789 11283 11326 25149
subst 25107 25108 24981 25146 25150
refl 791
law 25152
subst 25106 790 24981 25151 25153
subst 25071 25072 24982 25105 25154
refl 792
law 25156
subst 25070 791 24982 25155 25157
subst 24979 24983 24687 25069 25158
refl 793
law 25160
subst 24978 792 24687 25159 25161
subst 24683 24960 24899 24977 25162
subst 24683 24899 24688 24959 25163
subst 24683 24688 795 24898 25164
gen 25165
gen 25166
gen 25167
mp 799 24678 25168
intro 25169
* 19381 5
* 20243 1
s 25172
= 25171 25173
imp 25174 89
all 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
= 58 755
imp 25181 89
all 25182
spec 20999 208 2830
spec 655 1 2830
mp 655 25184 25185
= 128 142
imp 25187 89
all 25188
imp 25189 89
spec 14717 127 14718
= 12636 17
spec 804 5 2830
+ 183 5
= 1 25194
= 25194 1
+ 7874 5
= 25197 1
spec 10600 1 10605
subst 25198 9934 10690 10729 25199
= 25194 13
refl 7
law 25202
subst 25201 6 7872 7928 25203
subst 25196 10601 10690 25200 25204
subst 25195 7 10690 25205 25203
subst 12639 10690 7 25206 12646
subst 12639 7 17 2830 25207
mp 25192 25193 25208
intro 25209
mp 806 25191 25210
mp 25190 25211 2830
mp 1654 25186 25212
* 21140 5
s 24601
= 25214 25215
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
all 25220
imp 25221 89
* 19381 1
* 19380 19380
* 19380 25224
s 25225
= 25223 25226
imp 25227 89
all 25228
= 298 19380
imp 25230 89
all 25231
imp 25232 89
spec 737 767 2830
= 298 945
imp 25235 89
all 25236
imp 25237 89
imp 302 25238
imp 15559 25239
spec 663 183 2830
spec 25240 755 25241
mp 15555 25242 22429
mp 14800 25243 2830
mp 25233 25234 25244
* 940 1066
s 25246
* 25247 5
s 24586
= 25248 25249
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
* 434 17
* 434 21139
* 25257 25258
+ 25259 5
* 21140 25260
= 25261 25215
imp 25262 89
all 25263
imp 25264 89
* 394 19380
* 4807 25266
+ 25267 1
spec 25254 25268 2830
* 19381 25268
* 20243 25267
s 25271
= 25270 25272
spec 25263 25267 2830
= 25261 1
* 19381 25267
+ 25276 25223
* 21140 25259
+ 25278 25214
= 25279 1
+ 25276 25226
* 21139 21139
* 21139 25282
s 25283
+ 25278 25284
= 25285 1
* 895 25267
s 25287
+ 25276 25288
* 20181 25259
s 25290
+ 25278 25291
= 25292 1
+ 19381 895
* 25294 25267
s 25295
+ 21140 20181
* 25297 25259
s 25298
* 1 25259
s 25300
= 25299 25301
= 1 20271
= 20271 1
+ 394 183
* 25305 591
s 25306
+ 434 394
* 25308 901
s 25309
= 25310 1
+ 19380 895
s 25312
= 1 25297
+ 21140 1
+ 21139 1
s 25316
= 25315 25317
spec 11 19380 2830
spec 25318 895 25319
refl 25294
law 25321
subst 25314 25294 25313 25320 25322
= 25310 208
* 25308 1
+ 948 695
= 25325 25326
+ 940 5
* 25328 1
+ 21712 59
= 25329 25330
all 25331
spec 80 394 2830
spec 25332 183 25333
spec 25327 591 25334
refl 25307
law 25336
subst 25324 25306 25312 25335 25337
subst 25311 25313 25294 25323 25338
s 4951
= 20271 25340
+ 394 17
s 25342
= 1 25308
addS 394 17
law 25345
refl 25305
law 25347
subst 25344 25305 25343 25346 25348
= 940 208
+ 434 127
= 1 25351
refl 25342
law 25353
subst 25352 25342 142 2830 25354
refl 434
law 25356
subst 25350 142 25342 25355 25357
subst 23022 25343 25305 25349 25358
refl 20243
law 25360
subst 25341 434 25305 25359 25361
subst 25304 25307 25294 25339 25362
subst 25303 20243 25294 25363 25361
refl 25296
law 25365
subst 25302 25294 20243 25364 25366
+ 25276 25287
s 25368
+ 25278 25290
s 25370
= 25371 208
= 1 25298
* 25297 1
* 21140 1
* 20181 1
+ 25375 25376
= 25374 25377
+ 25247 5
* 25379 1
* 25247 1
+ 25381 59
= 25380 25382
all 25383
spec 80 19381 2830
spec 25384 895 25385
spec 25378 25267 25386
refl 25295
law 25388
subst 25373 25295 25368 25387 25389
refl 25369
law 25391
subst 25372 25368 25295 25390 25392
addS 25276 25287
law 25394
subst 25293 25369 25296 25393 25395
subst 25293 25296 25272 25367 25396
+ 25278 208
= 25285 25398
= 1 25290
= 25290 1
* 183 4807
* 591 25266
* 25402 25403
* 901 25258
* 1 25405
= 25406 25283
* 394 25257
= 1 25408
= 25408 1
* 394 15630
* 394 17
* 434 25412
= 25413 948
refl 25411
law 25415
subst 25414 15630 591 2830 25416
+ 24984 3978
+ 3988 25418
+ 5 25419
= 1 25413
= 25413 1
* 9599 10572
* 9652 23448
= 25424 1
+ 10572 25418
+ 23448 1
+ 17 4002
= 25427 25428
spec 22772 3988 22773
spec 25429 25418 25430
* 51 10572
* 127 10572
+ 25432 25433
* 51 23448
* 142 23448
+ 25435 25436
= 25437 1
+ 10572 25433
+ 23448 25436
= 25440 25427
= 25436 1
+ 3978 24984
spec 11621 24984 11622
* 127 3988
+ 163 25445
* 142 1823
+ 161 25447
= 25448 1
+ 3978 25445
+ 1818 25447
= 25451 5736
= 25447 1
* 5 739
* 17 1686
= 25455 70
refl 25454
law 25457
subst 25456 739 1823 14514 25458
* 3978 17
spec 14425 17 14426
* 163 17
* 161 127
= 25463 7863
refl 25462
law 25465
subst 25464 163 3978 11690 25466
= 1 25463
spec 14435 17 14441
subst 25468 25462 25445 25469 25466
subst 25453 25462 25460 25467 25470
subst 25453 25460 25454 25461 25471
subst 25453 25454 24984 25459 25472
refl 25450
law 25474
subst 25452 25445 24984 25473 25475
+ 1 25447
= 25448 25477
refl 25446
law 25479
subst 25478 163 3978 11690 25480
subst 25449 25450 25443 25476 25481
* 142 25
+ 161 1592
= 25483 25484
* 755 8
+ 1557 1559
= 25486 25487
all 25488
spec 74 127 2830
spec 25489 5 25490
spec 25485 3988 25491
subst 25442 25446 25443 25482 25492
subst 25442 25443 25418 25444 25493
refl 25439
law 25495
subst 25441 25433 25418 25494 25496
+ 1 25436
= 25437 25498
= 25435 1
* 51 3988
+ 557 25501
+ 7882 24192
= 25503 1
+ 5 25501
+ 17 24192
= 25506 25
spec 56 3988 2830
refl 25505
law 25509
subst 25507 25501 3988 25508 25510
+ 1 24192
= 25503 25512
refl 25502
law 25514
subst 25513 557 5 6683 25515
subst 25504 25505 10572 25511 25516
spec 24212 3988 24213
subst 25500 25502 10572 25517 25518
refl 25434
law 25520
subst 25499 25432 10572 25519 25521
subst 25438 25439 25426 25497 25522
spec 24302 10572 24303
subst 25425 25434 25426 25523 25524
subst 25425 25426 25420 25431 25525
* 9599 15630
* 9652 25412
= 25528 24300
= 25412 1
* 7874 5
* 9599 17
= 25532 1
+ 557 69
+ 7882 739
= 25535 1
+ 5 69
+ 17 739
= 25538 25
refl 25537
law 25540
subst 25539 69 3988 13808 25541
= 25535 25009
refl 25534
law 25544
subst 25543 557 5 6683 25545
subst 25536 25537 10572 25542 25546
= 24282 24285
spec 7897 17 7898
spec 25548 5 25549
subst 25533 25534 10572 25547 25550
= 25412 3348
refl 15630
law 25553
subst 25552 183 7874 9642 25554
subst 25530 25531 10572 25551 25555
refl 25527
law 25557
subst 25529 15630 10572 25556 25558
* 1 25412
= 25413 25560
subst 25561 394 9599 23797 25416
subst 25422 25527 25423 25559 25562
subst 25422 25423 25420 25526 25563
subst 25421 25411 25420 25564 25416
+ 5 3978
* 7874 25566
+ 17 1818
* 9599 25568
= 25569 1
+ 3988 24984
+ 25566 25571
+ 1823 25079
+ 25568 25573
= 25574 1
+ 3978 25571
+ 5 25576
+ 1818 25573
+ 17 25578
= 25579 25
= 25578 1
+ 3988 25443
+ 1818 25079
+ 1823 25583
= 25584 4002
refl 25582
law 25586
subst 25585 25443 25418 25444 25587
+ 1818 4002
+ 1823 5736
= 25589 25590
spec 11633 3988 11634
spec 25591 24984 25592
subst 25581 25582 25419 25588 25593
refl 25577
law 25595
subst 25580 25576 25419 25594 25596
+ 25568 1
+ 17 5736
= 25598 25599
spec 22772 3978 22773
spec 25600 25571 25601
subst 25575 25577 25420 25597 25602
* 51 25566
* 17 25566
+ 25604 25605
* 51 25568
* 127 25568
+ 25607 25608
= 25609 1
+ 25566 25605
+ 25568 25608
= 25612 25598
= 25608 1
+ 69 25115
* 127 1818
+ 739 25616
= 25617 1
+ 3988 25115
+ 1823 25616
= 25620 4002
= 25616 1
* 3988 127
spec 16513 127 16514
* 739 142
= 25625 5332
refl 25125
law 25627
subst 25626 69 3988 13808 25628
= 1 25625
spec 16523 127 16524
subst 25630 25125 25115 25631 25628
subst 25622 25125 25623 25629 25632
subst 25622 25623 24984 25624 25633
refl 25619
law 25635
subst 25621 25115 24984 25634 25636
+ 1 25616
= 25617 25638
refl 25615
law 25640
subst 25639 69 3988 13808 25641
subst 25618 25619 25571 25637 25642
* 127 25
+ 739 330
= 25644 25645
spec 23646 5 23647
spec 25646 3978 25647
subst 25614 25615 25571 25643 25648
refl 25611
law 25650
subst 25613 25605 25571 25649 25651
+ 1 25608
= 25609 25653
= 25607 1
+ 557 24827
* 51 1818
+ 7882 25657
= 25658 1
+ 5 24827
+ 17 25657
= 25661 25
spec 56 3978 2830
refl 25660
law 25664
subst 25662 24827 3978 25663 25665
+ 1 25657
= 25658 25667
refl 25656
law 25669
subst 25668 557 5 6683 25670
subst 25659 25660 25566 25666 25671
spec 24212 3978 24213
subst 25655 25656 25566 25672 25673
refl 25606
law 25675
subst 25654 25604 25566 25674 25676
subst 25610 25611 25572 25652 25677
spec 25548 25566 25549
subst 25570 25606 25572 25678 25679
subst 25570 25572 25420 25603 25680
* 7874 4807
* 9599 25257
= 25683 24282
= 25257 1
* 9599 5
* 9652 17
= 25687 1
+ 557 163
+ 7882 161
= 25690 1
+ 5 163
+ 17 161
= 25693 25
refl 25692
law 25695
subst 25694 163 3978 11690 25696
+ 1 161
= 25690 25698
refl 25689
law 25700
subst 25699 557 5 6683 25701
subst 25691 25692 25566 25697 25702
spec 24302 5 24303
subst 25688 25689 25566 25703 25704
= 25257 3348
refl 4807
law 25707
subst 25706 394 9599 23797 25708
subst 25685 25686 25566 25705 25709
refl 25682
law 25711
subst 25684 4807 25566 25710 25712
* 1 25257
= 25408 25714
refl 25402
law 25716
subst 25715 183 7874 9642 25717
subst 25410 25682 25567 25713 25718
subst 25410 25567 25420 25681 25719
subst 25410 25420 25411 25565 25720
subst 25410 25411 19380 25417 25721
subst 25409 25402 19380 25722 25717
* 21139 1
= 25724 25283
= 1 25405
= 25405 1
* 591 394
* 25728 19380
* 901 434
* 25730 21139
* 1 21139
= 25731 25732
spec 6359 394 6360
refl 25729
law 25735
subst 25733 25728 19380 25734 25736
= 1 25731
* 25730 1
* 901 948
= 25739 25740
spec 4867 394 4868
spec 25741 19380 25742
subst 25738 25729 25403 25743 25736
subst 25727 25729 25224 25737 25744
refl 25403
law 25746
subst 25726 25403 25224 25745 25747
refl 25225
law 25749
subst 25725 25224 25403 25748 25750
subst 25407 19380 25402 25723 25751
* 25257 1
* 20181 25753
* 25408 4848
= 25754 25755
* 20227 59
* 945 3226
= 25757 25758
all 25759
* 18243 59
* 1303 70
= 25761 25762
all 25763
all 25764
spec 745 183 2830
spec 25765 591 25766
spec 25760 4807 25767
spec 25756 25266 25768
subst 25401 25404 25225 25752 25769
refl 25287
law 25771
subst 25400 25287 25225 25770 25772
refl 25281
law 25774
subst 25399 25225 25287 25773 25775
subst 25286 25289 25272 25397 25776
+ 25278 1
= 25279 25778
refl 25277
law 25780
subst 25779 25223 25226 2830 25781
subst 25280 25281 25272 25777 25782
+ 25259 1
* 21140 25784
+ 25278 25375
= 25785 25786
* 25247 8
+ 25248 25381
= 25788 25789
all 25790
spec 74 19381 2830
spec 25791 25267 25792
spec 25787 1 25793
subst 25275 25277 25272 25783 25794
mp 25273 25274 25795
intro 25796
mp 25265 25269 25797
intro 25798
mp 25256 2830 25799
intro 25800
gen 25801
mp 25229 25245 25802
intro 25803
dne 25804
mp 25222 2830 25805
intro 25806
gen 25807
mp 25183 25213 25808
intro 25809
dne 25810
mp 25180 2830 25811
intro 25812
gen 25813
mp 316 2830 25814
intro 25815
dne 25816
intro 25817
intro 25818
intro 25819
intro 25820
gen 25821
gen 25822
gen 25823
gen 25824
mp 788 25170 25825
intro 25826
* 1686 69
= 25828 1
* 127 83
* 127 69
* 142 25831
= 25832 1
* 127 23739
* 161 163
= 1 25835
spec 14435 70 14441
refl 741
law 25838
subst 25836 741 25834 25837 25839
= 25832 1592
= 25831 1
* 17 163
= 1 25843
= 25843 1
= 25843 70
refl 23739
law 25847
subst 25846 70 3348 11295 25848
subst 25845 25113 24980 25134 25849
subst 25844 23739 24980 25850 25848
* 17 64
= 25445 1
* 1 69
= 25454 59
refl 25854
law 25856
subst 25855 69 3988 13808 25857
* 3348 5
spec 3981 5 3983
* 70 5
= 25462 3348
refl 25861
law 25863
subst 25862 70 3348 11295 25864
= 1 25462
spec 5669 5 14557
subst 25866 25861 25852 25867 25864
subst 25853 25861 25859 25865 25868
subst 25853 25859 25854 25860 25869
subst 25853 25854 24980 25858 25870
= 25831 330
refl 83
law 25873
subst 25872 59 64 6460 25874
subst 25842 25852 24980 25871 25875
subst 25842 24980 23739 25851 25876
refl 25830
law 25878
subst 25841 83 23739 25877 25879
subst 25833 25834 741 25840 25880
spec 24128 59 24129
subst 25829 25830 741 25881 25882
gen 25883
gen 25884
gen 25885
gen 25886
mp 746 25827 25887
intro 25888
* 17 470
s 25890
= 15633 25891
imp 25892 89
all 25893
imp 25894 89
s 59
* 6 25896
= 25897 732
spec 25893 25896 2830
s 64
* 208 25900
* 1 1
* 1 25902
s 25903
= 25901 25904
* 6 5
s 25906
* 599 25907
= 25908 1
+ 25902 25903
+ 25902 25910
+ 25902 25911
+ 1 25912
+ 1 25913
+ 1 25914
+ 51 25915
+ 51 25916
* 208 208
* 208 25918
s 25919
* 6 368
s 25921
= 1 25922
= 25922 1
+ 25916 51
+ 365 731
+ 365 25926
+ 365 25927
+ 5 25928
+ 5 25929
+ 5 25930
+ 51 25931
+ 25932 51
= 25933 1
+ 25915 51
+ 51 25935
+ 25931 51
+ 51 25937
= 25938 298
= 25937 1
+ 51 25914
+ 1 25941
spec 9935 25914 9937
+ 25914 51
+ 1 25944
+ 25930 51
+ 5 25946
= 25947 8
= 25946 1
+ 51 25913
+ 1 25950
spec 9935 25913 9937
+ 25913 51
+ 1 25953
+ 25929 51
+ 5 25955
= 25956 8
= 25955 1
+ 51 25912
+ 1 25959
spec 9935 25912 9937
+ 25912 51
+ 1 25962
+ 25928 51
+ 5 25964
= 25965 8
= 25964 1
+ 51 25911
+ 25902 25968
+ 365 298
+ 51 374
= 25970 25971
+ 470 8
+ 5 471
= 25973 25974
all 25975
spec 34 25902 2830
spec 25976 51 25977
spec 25972 25911 25978
+ 25911 51
+ 25902 25980
+ 25927 51
+ 365 25982
= 25983 374
= 25982 1
+ 51 25910
+ 25902 25986
spec 25972 25910 25978
+ 25910 51
+ 25902 25989
+ 25926 51
+ 365 25991
= 25992 374
= 25991 1
+ 51 25903
+ 25902 25995
spec 25972 25903 25978
+ 25903 51
+ 25902 25998
+ 731 51
+ 365 26000
= 26001 374
+ 731 1
+ 1 731
= 26003 26004
spec 15 25903 2830
spec 26005 51 26006
refl 25999
law 26008
subst 26002 25998 25995 26007 26009
+ 25926 1
+ 365 26003
= 26011 26012
+ 470 5
+ 26014 1
= 26015 25973
all 26016
spec 23 25902 2830
spec 26017 25903 26018
spec 26013 51 26019
subst 25994 25999 25996 26010 26020
subst 25994 25996 25986 25997 26021
refl 25990
law 26023
subst 25993 25989 25986 26022 26024
+ 25927 1
+ 365 26011
= 26026 26027
spec 26017 25910 26018
spec 26028 51 26029
subst 25985 25990 25987 26025 26030
subst 25985 25987 25968 25988 26031
refl 25981
law 26033
subst 25984 25980 25968 26032 26034
+ 25928 1
+ 365 26026
= 26036 26037
spec 26017 25911 26018
spec 26038 51 26039
subst 25967 25981 25969 26035 26040
subst 25967 25969 25959 25979 26041
refl 25963
law 26043
subst 25966 25962 25959 26042 26044
+ 25929 1
+ 5 26036
= 26046 26047
spec 22 25912 9948
spec 26048 51 26049
subst 25958 25963 25960 26045 26050
subst 25958 25960 25950 25961 26051
refl 25954
law 26053
subst 25957 25953 25950 26052 26054
+ 25930 1
+ 5 26046
= 26056 26057
spec 22 25913 9948
spec 26058 51 26059
subst 25949 25954 25951 26055 26060
subst 25949 25951 25941 25952 26061
refl 25945
law 26063
subst 25948 25944 25941 26062 26064
+ 25931 1
+ 5 26056
= 26066 26067
spec 22 25914 9948
spec 26068 51 26069
subst 25940 25945 25942 26065 26070
subst 25940 25942 25916 25943 26071
refl 25936
law 26073
subst 25939 25935 25916 26072 26074
+ 25932 1
+ 51 26066
= 26076 26077
spec 10603 25915 10604
spec 26078 51 26079
subst 25934 25936 25917 26075 26080
s 25916
= 1 25933
+ 25916 0
s 26084
+ 25932 0
s 26086
= 26087 208
add0 25916
law 26089
refl 26085
law 26091
subst 26088 26084 25916 26090 26092
addS 25916 0
law 26094
subst 25934 26085 26082 26093 26095
refl 25925
law 26097
subst 26083 25925 26082 26096 26098
= 25922 208
= 25921 1
+ 1 25902
+ 1 26102
+ 51 26103
* 298 26104
+ 5 365
+ 5 26106
+ 51 26107
* 7872 26108
= 26109 1
+ 1 25911
+ 26104 26111
+ 5 25927
+ 26108 26113
= 26114 1
+ 26103 26111
+ 51 26116
+ 26107 26113
+ 51 26118
= 26119 298
= 26118 1
+ 26102 26111
+ 1 26122
+ 26106 26113
+ 5 26124
= 26125 8
= 26124 1
+ 25902 26111
+ 1 26128
+ 365 26113
+ 5 26130
= 26131 8
+ 365 8
+ 5 374
= 26133 26134
spec 25976 1 25977
spec 26135 25911 26136
refl 26129
law 26138
subst 26132 26128 25913 26137 26139
+ 26106 1
= 26141 26134
spec 22 25902 9948
spec 26142 26111 26143
subst 26127 26129 25914 26140 26144
refl 26123
law 26146
subst 26126 26122 25914 26145 26147
+ 26107 1
+ 5 26141
= 26149 26150
spec 22 26102 9948
spec 26151 26111 26152
subst 26121 26123 25915 26148 26153
refl 26117
law 26155
subst 26120 26116 25915 26154 26156
+ 26108 1
+ 51 26149
= 26158 26159
spec 10603 26103 10604
spec 26160 26111 26161
subst 26115 26117 25916 26157 26162
* 51 26104
* 1 26104
+ 26164 26165
* 51 26108
* 5 26108
+ 26167 26168
= 26169 1
+ 26104 26165
+ 26108 26168
= 26172 26158
= 26168 1
* 1 26103
+ 52 26175
* 5 26107
+ 10620 26177
= 26178 1
+ 1 26175
+ 5 26177
= 26181 8
= 26177 1
* 1 26102
+ 25902 26184
* 5 26106
+ 365 26186
= 26187 374
* 5 8
+ 365 59
= 26189 26190
spec 73 1 10630
spec 26191 25902 26192
refl 26185
law 26194
subst 26188 26184 25910 26193 26195
spec 26191 26102 26192
subst 26183 26185 25911 26196 26197
refl 26180
law 26199
subst 26182 26175 25911 26198 26200
+ 1 26177
= 26178 26202
refl 26176
law 26204
subst 26203 52 1 10623 26205
subst 26179 26180 26111 26201 26206
spec 10629 26103 10631
subst 26174 26176 26111 26207 26208
refl 26171
law 26210
subst 26173 26165 26111 26209 26211
+ 1 26168
= 26169 26213
= 26167 1
* 51 26103
+ 350 26216
* 51 26107
+ 350 26218
= 26219 1
+ 51 26216
+ 51 26218
= 26222 298
= 26218 1
* 51 26102
+ 55 26225
* 51 26106
+ 557 26227
= 26228 1
+ 1 26225
+ 5 26227
= 26231 8
= 26227 1
* 51 25902
+ 55 26234
* 51 365
+ 557 26236
= 26237 1
+ 1 26234
+ 5 26236
= 26240 8
spec 56 25902 2830
refl 26239
law 26243
subst 26241 26234 25902 26242 26244
+ 1 26236
= 26237 26246
refl 26235
law 26248
subst 26247 55 1 23376 26249
subst 26238 26239 26102 26245 26250
spec 10662 1 10663
spec 10661 25902 26252
subst 26233 26235 26102 26251 26253
refl 26230
law 26255
subst 26232 26225 26102 26254 26256
+ 1 26227
= 26228 26258
refl 26226
law 26260
subst 26259 55 1 23376 26261
subst 26229 26230 26103 26257 26262
spec 10661 26102 26252
subst 26224 26226 26103 26263 26264
refl 26221
law 26266
subst 26223 26216 26103 26265 26267
+ 1 26218
= 26219 26269
refl 26217
law 26271
subst 26270 350 51 10651 26272
subst 26220 26221 26104 26268 26273
spec 10658 26103 10664
subst 26215 26217 26104 26274 26275
refl 26166
law 26277
subst 26214 26164 26104 26276 26278
subst 26170 26171 26112 26212 26279
spec 7896 26104 8804
subst 26110 26166 26112 26280 26281
subst 26110 26112 25916 26163 26282
* 298 25918
* 7872 368
= 26285 7894
= 368 1
* 298 298
* 7872 7872
= 26289 1
+ 298 26102
spec 10602 26102 11656
* 1 298
+ 10656 26293
* 5 7872
+ 10608 26295
= 26296 1
+ 298 26293
+ 7872 26295
= 26299 10601
= 26295 1
+ 52 25902
+ 10620 365
+ 1 365
= 26303 26304
refl 26302
law 26306
subst 26305 52 1 10623 26307
spec 10629 1 10631
subst 26301 26302 26102 26308 26309
refl 26298
law 26311
subst 26300 26293 26102 26310 26312
+ 1 26295
= 26296 26314
= 10608 1
= 10640 1
+ 51 55
= 10643 298
refl 26318
law 26320
subst 26319 55 1 23376 26321
+ 1 557
= 10640 26323
refl 10657
law 26325
subst 26324 350 51 10651 26326
subst 26317 26318 298 26322 26327
spec 10658 1 10664
subst 26316 10657 298 26328 26329
refl 26294
law 26331
subst 26315 10656 298 26330 26332
subst 26297 26298 26291 26313 26333
spec 7896 298 8804
subst 26290 26294 26291 26334 26335
subst 26290 26291 26104 26292 26336
* 298 208
* 7872 6
= 26339 7894
refl 26338
law 26341
subst 26340 208 298 8828 26342
* 1 6
= 368 26344
refl 25918
law 26346
subst 26345 208 298 8828 26347
subst 26287 26338 26288 26343 26348
subst 26287 26288 26104 26337 26349
refl 26284
law 26351
subst 26286 25918 26104 26350 26352
* 1 368
= 25921 26354
refl 25919
law 26356
subst 26355 208 298 8828 26357
subst 26101 26284 26105 26353 26358
subst 26101 26105 25916 26283 26359
refl 25920
law 26361
subst 26100 25919 25916 26360 26362
subst 25924 26082 25925 26099 26363
subst 25924 25925 25917 26081 26364
subst 25923 25920 25917 26365 26362
+ 51 26102
* 11605 26367
+ 51 26106
* 11607 26369
= 26370 1
+ 1 26111
+ 51 26372
+ 26367 26373
+ 5 26113
+ 51 26375
+ 26369 26376
= 26377 1
+ 26102 26373
+ 51 26379
+ 26106 26376
+ 51 26381
= 26382 298
= 26381 1
+ 25902 26373
+ 1 26385
+ 365 26376
+ 5 26387
= 26388 8
= 26387 1
+ 25902 26372
+ 51 26391
+ 365 26375
+ 51 26393
= 26394 298
= 26393 1
spec 26135 26111 26136
subst 26396 26129 25914 26140 26397
refl 26392
law 26399
subst 26395 26391 25914 26398 26400
spec 25972 26372 25978
subst 26390 26392 25941 26401 26402
refl 26386
law 26404
subst 26389 26385 25941 26403 26405
spec 26142 26373 26143
subst 26384 26386 25942 26406 26407
subst 26384 25942 25916 25943 26408
refl 26380
law 26410
subst 26383 26379 25916 26409 26411
+ 26369 1
+ 51 26141
= 26413 26414
spec 10603 26102 10604
spec 26415 26373 26416
subst 26378 26380 25917 26412 26417
* 51 26367
* 298 26367
+ 26419 26420
* 51 26369
* 7872 26369
+ 26422 26423
= 26424 1
+ 26367 26420
+ 26369 26423
= 26427 26413
= 26423 1
+ 1 25910
+ 26367 26430
+ 5 25926
+ 26369 26432
= 26433 1
+ 26102 26430
+ 51 26435
+ 26106 26432
+ 51 26437
= 26438 298
= 26437 1
+ 25902 26430
+ 1 26441
+ 365 26432
+ 5 26443
= 26444 8
spec 26135 25910 26136
refl 26442
law 26447
subst 26445 26441 26111 26446 26448
spec 26142 26430 26143
subst 26440 26442 26372 26449 26450
refl 26436
law 26452
subst 26439 26435 26372 26451 26453
spec 26415 26430 26416
subst 26434 26436 26373 26454 26455
* 1 26367
+ 26419 26457
* 5 26369
+ 26422 26459
= 26460 1
+ 26367 26457
+ 26369 26459
= 26463 26413
= 26459 1
+ 52 26184
+ 10620 26186
= 26467 1
+ 1 26184
+ 5 26186
= 26470 8
refl 26469
law 26472
subst 26471 26184 25910 26193 26473
+ 1 26186
= 26467 26475
refl 26466
law 26477
subst 26476 52 1 10623 26478
subst 26468 26469 26430 26474 26479
spec 10629 26102 10631
subst 26465 26466 26430 26480 26481
refl 26462
law 26483
subst 26464 26457 26430 26482 26484
+ 1 26459
= 26460 26486
= 26422 1
+ 350 26225
+ 350 26227
= 26490 1
+ 51 26225
+ 51 26227
= 26493 298
refl 26492
law 26495
subst 26494 26225 26102 26254 26496
= 26490 26258
refl 26489
law 26499
subst 26498 350 51 10651 26500
subst 26491 26492 26367 26497 26501
spec 10658 26102 10664
subst 26488 26489 26367 26502 26503
refl 26458
law 26505
subst 26487 26419 26367 26504 26506
subst 26461 26462 26431 26485 26507
spec 7896 26367 8804
subst 26429 26458 26431 26508 26509
subst 26429 26431 26373 26456 26510
refl 26426
law 26512
subst 26428 26420 26373 26511 26513
+ 1 26423
= 26424 26515
refl 26421
law 26517
subst 26516 26419 26367 26504 26518
subst 26425 26426 26374 26514 26519
* 11607 1
+ 55 7894
= 26521 26522
spec 7897 298 7898
spec 26523 26367 26524
subst 26371 26421 26374 26520 26525
subst 26371 26374 25917 26418 26526
* 208 1
s 26528
* 11605 26529
* 11607 25907
= 26531 26521
= 25907 1
+ 26102 51
+ 26106 51
= 26535 1
+ 51 25902
+ 1 26537
spec 9935 25902 9937
+ 25902 51
+ 1 26540
+ 365 51
+ 5 26542
= 26543 8
= 374 26304
spec 15 25902 2830
spec 26545 51 26546
refl 26541
law 26548
subst 26544 26540 26537 26547 26549
spec 26142 51 26143
subst 26536 26541 26538 26550 26551
subst 26536 26538 26367 26539 26552
s 26102
= 1 26535
+ 26102 0
s 26556
+ 26106 0
s 26558
= 26559 208
add0 26102
law 26561
refl 26557
law 26563
subst 26560 26556 26102 26562 26564
addS 26102 0
law 26566
subst 26536 26557 26554 26565 26567
refl 26534
law 26569
subst 26555 26534 26554 26568 26570
= 25907 208
= 25906 1
* 298 1
* 7872 5
= 26575 1
+ 55 25902
+ 557 365
= 26578 26304
refl 26577
law 26580
subst 26579 55 1 23376 26581
spec 7896 1 8804
subst 26576 26577 26102 26582 26583
= 25906 64
refl 26528
law 26586
subst 26585 208 298 8828 26587
subst 26573 26574 26102 26584 26588
refl 26529
law 26590
subst 26572 26528 26102 26589 26591
subst 26533 26554 26534 26571 26592
subst 26533 26534 26367 26553 26593
refl 26530
law 26595
subst 26532 26529 26367 26594 26596
* 1 25907
= 25908 26598
* 11595 26529
refl 26600
law 26601
subst 26599 11595 11605 11682 26602
subst 25909 26530 26368 26597 26603
subst 25909 26368 25917 26527 26604
subst 25909 25917 25920 26366 26605
subst 25905 208 5 17712 26606
mp 25898 25899 26607
intro 26608
mp 25895 2830 26609
intro 26610
gen 26611
mp 211 17705 26612
intro 26613
dne 26614
intro 26615
gen 26616
mp 738 25889 26617
intro 26618
spec 213 1 2830
mp 207 26620 15894
intro 26621
gen 26622
mp 730 26619 26623
intro 26624
imp 717 89
all 26626
= 21514 17
imp 26628 89
all 26629
imp 26630 89
imp 26631 89
imp 993 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
spec 707 8873 2830
spec 26637 17 26638
imp 1001 89
all 26640
imp 26641 89
spec 26640 1 2830
imp 21521 1001
* 768 1
+ 26645 5
= 26646 591
imp 26647 89
all 26648
imp 26649 89
imp 26650 89
imp 19074 26651
imp 26652 89
imp 26653 19083
all 26654
= 710 901
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
imp 581 26660
imp 26661 89
= 901 583
imp 26663 89
all 26664
imp 26665 89
imp 26666 89
imp 581 26667
imp 26668 89
imp 26662 26669
all 26670
all 26671
spec 721 127 2830
spec 26672 17 26673
spec 26655 5 26674
spec 26644 1 26675
mp 717 26676 2830
mp 590 26643 26677
intro 26678
mp 26642 2830 26679
intro 26680
gen 26681
mp 26627 26639 26682
intro 26683
dne 26684
gen 26685
gen 26686
gen 26687
mp 728 26625 26688
intro 26689
mp 716 2830 21660
intro 26691
dne 26692
mp 581 2830 26693
mp 714 2830 2830
intro 26695
intro 26696
mp 716 2830 26697
intro 26698
dne 26699
spec 847 1 2830
= 1 21673
subst 26702 710 142 2830 21681
subst 5387 710 583 21682 26703
mp 584 26701 26704
intro 26705
mp 849 2830 26706
intro 26707
gen 26708
mp 713 26700 26709
intro 26710
dne 26711
mp 587 26694 26712
intro 26713
intro 26714
gen 26715
gen 26716
gen 26717
gen 26718
mp 722 26690 26719
intro 26720
= 696 183
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
imp 694 26726
imp 26727 89
imp 26728 89
all 26729
imp 26730 89
imp 706 26731
all 26732
= 17713 0
imp 26734 89
all 26735
imp 26736 89
imp 26737 89
imp 2828 26738
imp 26739 89
imp 26740 89
all 26741
imp 26742 89
ind 706
+ 58 0
= 26745 0
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
imp 655 26750
imp 26751 89
spec 26741 0 2830
mp 655 2830 25185
* 208 0
+ 26755 0
= 26756 0
spec 26747 0 2830
* 6 0
+ 26759 0
= 26760 1
mul0 208
law 26762
add0 26755
law 26764
subst 26761 26755 0 26763 26765
mp 26757 26758 26766
intro 26767
mp 26749 26754 26768
intro 26769
mp 26752 26753 26770
intro 26771
mp 26743 26744 26772
+ 948 5
= 26774 394
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
imp 14709 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
mp 700 2830 2830
intro 26785
intro 26786
mp 702 2830 26787
intro 26788
dne 26789
+ 21712 5
= 26791 434
imp 26792 89
all 26793
imp 26794 89
imp 26795 89
imp 17739 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
= 6 394
imp 26802 89
= 12036 434
imp 26804 89
all 26805
imp 26806 89
+ 948 183
= 26808 394
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 26807 26813
imp 26814 89
spec 26799 6 2830
imp 7904 89
imp 26817 12061
imp 2857 26818
spec 225 6 2830
spec 26819 394 26820
mp 20877 26821 2830
mp 26803 26822 2830
mp 26807 2830 26823
+ 695 6
= 26825 183
spec 26810 1 2830
+ 945 183
= 26828 1
s 696
s 21703
= 26831 208
refl 26830
law 26833
subst 26832 696 17 2830 26834
addS 695 5
law 26836
subst 26829 26830 183 26835 26837
mp 26826 26827 26838
intro 26839
mp 26812 26824 26840
intro 26841
mp 26815 26816 26842
intro 26843
mp 26801 2830 26844
intro 26845
+ 948 0
= 26847 394
imp 26848 89
all 26849
imp 26850 89
imp 26851 89
imp 15559 26852
imp 26853 89
spec 26799 0 2830
spec 655 127 2830
mp 15559 2830 26856
* 394 208
+ 26858 0
= 26859 183
spec 26849 208 2830
+ 22122 0
= 26862 1
+ 695 394
= 21967 1
+ 64 1
+ 64 183
= 26866 26867
= 1 434
subst 7866 6 394 2830 7868
refl 394
law 26871
subst 26869 394 6 26870 26872
+ 58 6
refl 26874
law 26875
subst 26868 6 394 26873 26876
subst 26865 26825 183 26838 26877
mulS 394 1
law 26879
add0 26858
law 26881
subst 26863 26858 26864 26880 26882
subst 26863 26864 183 26878 26883
mp 26860 26861 26884
intro 26885
mp 26851 26857 26886
intro 26887
mp 26854 26855 26888
intro 26889
mp 26801 2830 26890
intro 26891
mp 26803 26846 26892
intro 26893
dne 26894
mp 26801 2830 26895
intro 26896
gen 26897
mp 699 26790 26898
intro 26899
dne 26900
intro 26901
mp 702 2830 21858
intro 26903
dne 26904
mp 694 26902 26905
mp 26784 2830 26906
intro 26907
gen 26908
mp 705 2830 26909
intro 26910
dne 26911
intro 26912
gen 26913
mp 26733 26773 26914
gen 26915
mp 708 26721 26916
intro 26917
= 8 394
imp 26919 89
all 26920
imp 26921 89
imp 26922 258
imp 302 26923
all 26924
imp 26925 680
imp 26926 89
imp 26927 89
imp 302 26928
imp 26929 89
imp 26930 89
all 26931
imp 26932 89
imp 688 26933
all 26934
imp 1444 258
imp 302 26936
all 26937
imp 26938 215
imp 26939 89
imp 26940 89
imp 302 26941
imp 26942 89
imp 26943 89
all 26944
imp 26945 89
ind 688
= 59 183
imp 26948 89
all 26949
imp 26950 89
imp 1444 26951
imp 302 26952
all 26953
imp 117 89
imp 26954 26955
imp 26956 89
imp 26957 89
imp 655 26958
imp 26959 89
spec 26944 208 2830
= 298 0
imp 26962 89
all 26963
imp 26964 89
spec 196 0 2830
spec 3260 1 3261
spec 3259 0 26967
mp 302 26968 2830
mp 1444 26969 2830
mp 26965 26966 26970
intro 26971
dne 26972
intro 26973
intro 26974
gen 26975
mp 26954 2830 26976
mp 117 26977 5031
intro 26978
mp 26957 26754 26979
intro 26980
mp 26960 26961 26981
intro 26982
mp 26946 26947 26983
= 8 434
imp 26985 89
all 26986
imp 26987 89
imp 26988 258
imp 302 26989
all 26990
imp 1012 89
imp 26991 26992
imp 26993 89
imp 26994 89
imp 302 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
* 5 183
= 298 27001
imp 27002 89
all 27003
imp 27004 89
* 17 394
= 59 27006
imp 27007 89
all 27008
imp 27009 89
imp 26922 27010
imp 302 27011
all 27012
= 128 27001
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
imp 27013 27018
imp 27019 89
imp 27020 89
imp 27005 27021
imp 27022 89
spec 26998 26344 2830
spec 663 1 2830
spec 662 6 27025
mp 302 27026 2830
spec 655 5 2830
mp 15913 27027 27028
mp 27005 2830 27029
imp 7866 89
spec 13946 183 13948
imp 754 510
imp 302 27033
spec 27034 1 2830
mp 302 27035 2830
spec 246 17 14710
spec 224 183 24566
mp 26922 27038 2830
mp 27031 27039 2830
mp 694 27037 27040
mp 676 27036 27041
mp 258 27032 27042
mp 27010 2830 27043
intro 27044
= 64 27001
spec 27008 5 2830
= 3348 27006
subst 261 1 183 2830 6503
* 1 394
= 695 27050
spec 66 183 2830
spec 27051 5 27052
subst 27048 183 1 27049 27053
mp 27046 27047 27054
intro 27055
mp 27010 2830 27056
intro 27057
mp 27031 27045 27058
intro 27059
dne 27060
intro 27061
intro 27062
gen 27063
mp 27013 2830 27064
= 8 27001
imp 27066 89
all 27067
imp 27068 89
spec 20687 1 20688
spec 22350 26344 27070
mp 136 27071 2830
spec 308 1 2830
spec 307 6 27073
mp 15913 27074 27028
mp 27069 27072 27075
mp 27017 27065 27076
intro 27077
mp 27020 27030 27078
intro 27079
mp 27023 27024 27080
intro 27081
intro 27082
mp 136 2830 2830
intro 27084
intro 27085
mp 681 2830 27086
intro 27087
dne 27088
mp 136 27083 27089
intro 27090
mp 679 2830 2830
intro 27092
intro 27093
mp 681 2830 27094
intro 27095
dne 27096
mp 679 27091 27097
intro 27098
mp 682 2830 2830
intro 27100
intro 27101
mp 684 2830 27102
intro 27103
dne 27104
mp 682 27099 27105
intro 27106
mp 684 2830 20843
intro 27108
dne 27109
mp 302 27107 27110
intro 27111
mp 685 27112 2830
mp 27000 2830 27113
intro 27114
gen 27115
mp 687 2830 27116
intro 27117
dne 27118
intro 27119
gen 27120
mp 26935 26984 27121
gen 27122
mp 690 26918 27123
intro 27124
= 1592 739
imp 27126 89
all 27127
imp 27128 89
* 127 64
= 27130 69
spec 27127 64 2830
* 142 3988
= 27133 1
* 330 5
* 1590 17
= 27136 3348
refl 27135
law 27138
subst 27137 330 17 2830 27139
= 1 27136
spec 14533 5 14534
subst 27141 27135 27130 27142 27139
subst 27134 27135 69 27140 27143
mp 27131 27132 27144
intro 27145
mp 27129 2830 27146
intro 27147
gen 27148
mp 333 2830 27149
intro 27150
dne 27151
intro 27152
gen 27153
gen 27154
gen 27155
mp 672 27125 27156
intro 27157
+ 350 1
= 27159 69
imp 27160 89
all 27161
imp 27162 89
= 27159 5
imp 27164 89
all 27165
imp 27166 89
imp 27167 302
imp 354 27168
spec 3260 350 3261
spec 27169 59 27170
= 51 350
imp 13254 302
spec 125 51 2830
spec 27173 350 27174
= 1 350
refl 350
law 27177
subst 27176 350 51 10651 27178
mp 27172 27175 27179
mp 354 27171 27180
= 27159 163
imp 27182 89
all 27183
imp 27184 89
imp 302 27185
imp 876 27186
= 22409 1590
imp 27188 89
all 27189
imp 27190 89
imp 123 27191
imp 750 27192
all 27193
spec 22424 5 22425
spec 27194 51 27195
spec 27187 1 27196
mp 443 27197 2830
mp 302 27198 2830
mp 27163 27181 27199
intro 27200
intro 27201
gen 27202
gen 27203
mp 664 27158 27204
intro 27205
gen 15919
mp 656 27206 27207
intro 27208
= 0 564
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
imp 562 27214
imp 27215 89
= 0 609
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
imp 607 27221
imp 27222 89
imp 2071 27223
imp 2071 89
= 0 623
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 622 27230
imp 27231 89
imp 27225 27232
imp 27233 89
imp 27224 27234
imp 27235 89
imp 20905 27236
imp 575 27237
all 27238
all 27239
imp 27216 89
imp 27240 27241
imp 27242 89
imp 27243 89
imp 27216 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
spec 648 0 2830
* 51 0
s 27251
= 298 27252
imp 27253 89
all 27254
imp 27255 89
* 1 27252
+ 27257 0
= 0 27258
imp 27259 89
all 27260
imp 27261 89
imp 27262 89
imp 27256 27263
imp 27264 89
* 183 0
s 27266
= 7 27267
imp 27268 89
all 27269
imp 27270 89
* 1 27267
+ 27272 5
= 0 27273
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
imp 27271 27278
imp 27279 89
* 601 0
s 27281
= 600 27282
imp 27283 89
all 27284
imp 27285 89
* 1 27282
+ 27287 6
= 0 27288
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
imp 27286 27293
imp 27294 89
imp 1163 27295
= 7 27282
imp 27297 89
all 27298
imp 27299 89
+ 27287 5
= 0 27301
imp 27302 89
all 27303
imp 27304 89
imp 27305 89
imp 27300 27306
imp 27307 89
imp 1164 27308
imp 27309 89
imp 27296 27310
imp 27311 89
imp 27280 27312
imp 575 27313
all 27314
all 27315
imp 27265 89
imp 27316 27317
imp 27318 89
imp 27319 89
imp 27265 27320
imp 27321 89
spec 27247 0 2830
+ 51 0
= 27324 27252
spec 27254 0 2830
= 27324 1
= 1 27252
= 27252 208
mul0 51
law 27330
refl 27252
law 27332
subst 27329 27251 0 27331 27333
subst 27328 27252 51 27334 27333
add0 51
law 27336
subst 27327 51 27252 27335 27337
mp 27325 27326 27338
intro 27339
mp 27256 2830 27340
* 0 27252
+ 27342 0
= 0 27343
spec 27260 0 2830
= 1 27343
= 27343 1
+ 0 0
add0 0
law 27349
= 27343 8814
= 27342 1
* 0 51
spec 49 51 2830
= 27342 48
refl 27342
law 27356
subst 27355 27252 51 27334 27357
subst 27352 27353 0 27354 27358
refl 27343
law 27360
subst 27351 27342 0 27359 27361
subst 27347 27348 0 27350 27362
subst 27346 27343 0 27363 27361
mp 27344 27345 27364
intro 27365
mp 27262 27341 27366
intro 27367
mp 27265 2830 27368
mp 27316 2830 20933
mp 27265 27370 27368
intro 27371
mp 27319 27369 27372
intro 27373
mp 27322 27323 27374
intro 27375
mp 27249 27250 27376
intro 27377
gen 27378
mp 651 27209 27379
intro 27380
+ 558 1
= 27382 69
imp 27383 89
all 27384
imp 27385 89
= 7 558
imp 27387 89
all 27388
imp 27389 89
= 184 18345
imp 27391 89
all 27392
imp 27393 89
+ 18345 1
= 27395 5
imp 27396 89
all 27397
imp 27398 89
imp 27399 201
imp 27394 27400
s 55
spec 2860 27402 2861
spec 27401 59 27403
= 208 27402
spec 5034 27402 5035
= 1 558
= 558 1
= 558 208
refl 27402
law 27410
subst 27409 55 1 23376 27411
subst 27408 208 8809 8827 27412
subst 27408 8809 298 8811 27413
subst 27407 27402 298 27414 27411
subst 5033 298 27402 27415 8828
mp 27405 27406 27416
mp 27390 27404 27417
= 1457 69
imp 27419 89
all 27420
imp 27421 89
= 27395 739
imp 27423 89
all 27424
imp 27425 89
imp 2810 27399
imp 27426 27427
+ 18832 1
= 27429 17
imp 27430 89
all 27431
imp 27432 89
= 27429 5
imp 27434 89
all 27435
imp 27436 89
imp 123 27437
imp 27433 27438
all 27439
spec 140 27402 2830
spec 27440 59 27441
spec 27428 59 27442
= 27395 163
imp 27444 89
all 27445
imp 27446 89
imp 123 27447
imp 443 27448
imp 1903 27449
= 27395 1590
imp 27451 89
all 27452
imp 27453 89
imp 123 27454
imp 443 27455
imp 2501 27456
all 27457
all 27450
all 27459
spec 455 51 2830
spec 27460 5 27461
spec 27458 1 27462
spec 27450 1 27463
mp 428 2830 2830
intro 27465
intro 27466
mp 520 2830 27467
intro 27468
dne 27469
mp 428 27464 27470
mp 302 27471 15832
mp 107 27472 4060
mp 27386 27443 27473
= 59 59
imp 6505 2810
spec 125 59 2830
spec 27476 59 27477
mp 27475 27478 6462
mp 27422 27474 27479
mp 27386 27418 27480
intro 27481
intro 27482
gen 27483
gen 27484
mp 556 27381 27485
intro 27486
imp 317 547
all 27488
all 27489
imp 2828 547
spec 27489 208 2830
spec 27491 1 27492
mp 2824 27493 2833
gen 27494
intro 27495
all 27491
imp 27489 27497
all 27498
imp 2843 547
all 27500
ind 27489
mp 27501 27502 2871
spec 328 1 2830
imp 13255 254
imp 302 27505
spec 225 51 2830
spec 27506 1 27507
mp 302 27508 15832
refl 51
law 27510
subst 259 51 1 2830 27511
mp 259 2830 27512
intro 27513
mp 13255 27509 27514
mp 254 27504 27515
mp 268 27516 2830
imp 267 511
imp 27518 89
imp 27519 89
all 27520
imp 27521 89
imp 806 547
spec 27523 1 2830
mp 317 27524 2830
spec 13256 1 13257
mp 254 27526 2830
mp 13254 27527 6504
intro 27528
mp 260 27525 27529
imp 880 89
imp 267 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
spec 27534 1 2830
imp 338 291
imp 13852 27538
spec 341 5 17833
spec 27539 17 27540
mp 258 27541 2830
mp 13852 27542 2830
mp 510 6485 27543
intro 27544
mp 27519 27537 27545
intro 27546
intro 27547
mp 258 27548 6482
intro 27549
mp 267 27550 6490
intro 27551
mp 543 27552 2830
mp 27536 2830 27553
intro 27554
gen 27555
mp 545 27530 27556
intro 27557
dne 27558
intro 27559
mp 317 2830 2830
intro 27561
intro 27562
mp 319 2830 27563
intro 27564
dne 27565
mp 317 27560 27566
intro 27567
mp 254 2830 2830
intro 27569
intro 27570
mp 319 2830 27571
intro 27572
dne 27573
mp 254 27568 27574
intro 27575
mp 320 2830 2830
intro 27577
intro 27578
mp 322 2830 27579
intro 27580
dne 27581
mp 320 27576 27582
intro 27583
mp 322 2830 6479
intro 27585
dne 27586
mp 258 27584 27587
intro 27588
mp 323 27589 2830
mp 27522 2830 27590
intro 27591
gen 27592
mp 325 27517 27593
intro 27594
dne 27595
mp 546 2830 27596
intro 27597
imp 92 89
imp 267 27599
imp 27600 89
spec 544 1 2830
mp 92 6485 17805
intro 27603
mp 27601 27602 27604
intro 27605
mp 546 2830 27606
intro 27607
mp 268 27598 27608
intro 27609
dne 27610
mp 546 2830 27611
intro 27612
* 249 1
= 27614 5
imp 27615 89
all 27616
imp 27617 89
imp 27618 89
imp 541 27619
imp 27620 89
spec 544 249 2830
mp 541 2830 2830
spec 102 249 2830
subst 27618 0 1 6702 27624
mp 27618 27623 27625
intro 27626
mp 27621 27622 27627
intro 27628
mp 546 2830 27629
intro 27630
mp 207 27613 27631
intro 27632
dne 27633
intro 27634
intro 27635
imp 1654 547
spec 27637 1 2830
mp 806 27638 6841
intro 27639
gen 27640
mp 27489 27636 27641
intro 27642
gen 27643
intro 27644
gen 27645
mp 27499 27503 27646
mp 27490 27496 27647
mp 548 27487 27648
intro 27649
= 8 51
imp 27651 89
all 27652
imp 27653 89
imp 534 89
imp 27654 27655
imp 254 27656
all 27657
s 249
+ 27659 1
* 249 249
= 27660 27661
imp 27662 89
all 27663
imp 27664 89
= 27660 368
imp 27666 89
all 27667
imp 27668 89
imp 219 27655
imp 254 27670
all 27671
imp 27672 541
imp 27669 27673
imp 530 27674
spec 525 249 2830
spec 27675 51 27676
+ 249 0
= 27678 249
spec 528 0 2830
= 27678 1
+ 51 51
= 1 27682
= 27682 1
s 27324
= 27685 208
refl 27685
law 27687
subst 27686 27324 51 27337 27688
addS 51 0
law 27690
subst 27684 27685 249 27689 27691
refl 27682
law 27693
subst 27683 27682 249 27692 27694
refl 249
law 27696
subst 535 249 27682 27695 27697
+ 27682 0
add0 27682
law 27700
= 27678 8814
refl 27678
law 27703
subst 27702 249 27682 27695 27704
subst 27681 27699 27682 27701 27705
subst 27681 27682 249 27698 27706
mp 27679 27680 27707
intro 27708
mp 530 27677 27709
+ 27659 51
= 27711 27661
spec 27663 51 2830
= 27711 1
+ 51 27682
+ 51 27715
= 1 27661
= 27661 1
* 27682 27682
= 27719 1
+ 27682 27682
+ 27682 1
= 27722 11605
spec 10603 51 10604
spec 27723 27682 27724
* 51 27682
+ 27726 27726
= 27727 1
+ 27682 27726
= 27729 27722
= 27726 1
+ 350 350
= 27732 1
+ 51 350
= 27734 298
refl 27734
law 27736
subst 27735 350 51 10651 27737
+ 1 350
= 27732 27739
refl 27732
law 27741
subst 27740 350 51 10651 27742
subst 27733 27734 27682 27738 27743
spec 10658 51 10664
subst 27731 27732 27682 27744 27745
refl 27729
law 27747
subst 27730 27726 27682 27746 27748
+ 1 27726
= 27727 27750
refl 27727
law 27752
subst 27751 27726 27682 27746 27753
subst 27728 27729 27721 27749 27754
* 27682 1
+ 55 55
= 27756 27757
spec 7897 51 7898
spec 27758 27682 27759
subst 27720 27727 27721 27755 27760
subst 27720 27721 27716 27725 27761
* 27682 249
= 27763 27756
refl 27763
law 27765
subst 27764 249 27682 27695 27766
* 1 249
= 27661 27768
refl 27661
law 27770
subst 27769 249 27682 27695 27771
subst 27718 27763 27719 27767 27772
subst 27718 27719 27716 27762 27773
subst 27717 27661 27716 27774 27771
+ 27715 51
= 27776 1
+ 27682 51
+ 51 27778
= 27779 298
spec 27723 51 27724
refl 27779
law 27782
subst 27780 27778 27715 27781 27783
+ 27715 1
+ 51 27722
= 27785 27786
spec 10603 27682 10604
spec 27787 51 27788
subst 27777 27779 27716 27784 27789
= 27711 8809
= 27659 1
s 27682
= 1 27778
= 27778 1
s 27699
= 27796 208
refl 27796
law 27798
subst 27797 27699 27682 27701 27799
addS 27682 0
law 27801
subst 27795 27796 27793 27800 27802
refl 27778
law 27804
subst 27794 27778 27793 27803 27805
= 27659 208
refl 27659
law 27808
subst 27807 249 27682 27695 27809
subst 27792 27793 27778 27806 27810
subst 27792 27778 27715 27781 27811
refl 27711
law 27813
subst 27791 27659 27715 27812 27814
subst 27714 27776 27716 27790 27815
subst 27714 27716 27661 27775 27816
mp 27712 27713 27817
intro 27818
mp 27665 27710 27819
= 250 51
imp 27821 89
all 27822
imp 27823 89
spec 196 51 2830
imp 123 254
imp 428 27826
all 27827
spec 140 249 2830
spec 27828 1 27829
spec 27827 51 27830
mp 254 27831 2830
mp 27654 27832 2830
mp 27824 27825 27833
intro 27834
intro 27835
intro 27836
gen 27837
mp 27658 27820 27838
mp 541 27650 27839
intro 27840
= 374 142
imp 27842 89
all 27843
imp 27844 89
= 435 368
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
imp 27845 27850
imp 27851 89
imp 27852 123
all 27853
imp 27854 511
imp 254 27855
all 27856
imp 27857 89
imp 428 27858
imp 27859 89
imp 521 27860
imp 27860 521
imp 27862 89
imp 27861 27863
spec 505 5 2830
mp 27862 2830 2830
intro 27866
intro 27867
mp 27864 27865 27868
intro 27869
dne 27870
imp 676 27531
imp 254 27872
spec 27873 1 2830
mp 254 27874 2830
imp 2857 89
imp 27876 676
spec 363 5 2830
spec 27877 1 27878
imp 27852 89
all 27880
spec 416 17 2830
= 435 142
imp 27883 89
all 27884
imp 27885 89
spec 196 127 2830
* 394 394
+ 27888 1
= 27889 142
imp 27890 89
all 27891
imp 27892 89
= 435 27888
imp 27894 89
all 27895
imp 27896 89
* 434 434
= 2729 27898
imp 27899 89
all 27900
imp 27901 89
+ 27898 1
= 27903 5
imp 27904 89
all 27905
imp 27906 89
imp 27907 15790
imp 27902 27908
= 3732 17
imp 27910 89
all 27911
imp 27912 89
= 3732 5
imp 27914 89
all 27915
imp 27916 89
imp 123 27917
imp 27913 27918
all 27919
* 183 183
spec 140 394 2830
spec 27920 27921 27922
spec 27909 127 27923
mp 27897 27924 2830
= 27889 365
imp 27926 89
all 27927
imp 27928 89
= 27903 470
imp 27930 89
all 27931
imp 27932 89
= 471 5
imp 27934 89
all 27935
imp 27936 89
imp 27937 27907
imp 27933 27938
* 940 940
+ 27940 1
= 27941 17
imp 27942 89
all 27943
imp 27944 89
= 27941 5
imp 27946 89
all 27947
imp 27948 89
imp 123 27949
imp 27945 27950
all 27951
spec 140 27921 2830
spec 27952 25902 27953
spec 27939 127 27954
= 27903 69
imp 27956 89
all 27957
imp 27958 89
imp 15563 27959
imp 18503 27960
= 2729 127
imp 27962 89
all 27963
imp 27964 89
= 22008 163
imp 27966 89
all 27967
imp 27968 89
imp 123 27969
imp 27965 27970
all 27971
= 3732 127
imp 27973 89
all 27974
imp 27975 89
= 22077 163
imp 27977 89
all 27978
imp 27979 89
imp 123 27980
imp 27976 27981
all 27982
all 27983
spec 172 183 2830
spec 27984 1 27985
spec 27972 183 27986
spec 27961 1 27987
imp 136 15563
imp 439 27989
= 2729 17
imp 27991 89
all 27992
imp 27993 89
imp 123 15790
imp 27994 27995
all 27996
spec 140 183 2830
spec 27997 5 27998
spec 27990 1 27999
mp 2853 28000 2830
= 374 755
imp 28002 89
all 28003
imp 28004 89
= 2729 368
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
imp 28005 28010
imp 28011 89
imp 28012 136
spec 28013 1 2830
mp 27852 28014 2830
mp 123 28001 28015
mp 2857 27988 28016
mp 2857 28017 28016
mp 27929 27955 28018
mp 27845 2830 2830
intro 28020
intro 28021
mp 27851 2830 28022
intro 28023
dne 28024
mp 27845 28019 28025
mp 27893 27925 28026
mp 27886 27887 28027
mp 89 2830 28028
intro 28029
gen 28030
mp 27881 27882 28031
intro 28032
dne 28033
intro 28034
mp 361 27879 28035
mp 219 27875 28036
mp 510 28037 2830
intro 28038
intro 28039
intro 28040
gen 28041
mp 27857 27465 28042
intro 28043
mp 27860 27871 28044
intro 28045
intro 28046
intro 28047
gen 28048
gen 28049
mp 526 27841 28050
intro 28051
mp 266 2830 27571
intro 28053
dne 28054
mp 254 2830 28055
imp 487 89
all 28057
spec 416 5 2830
imp 2857 268
imp 1903 28060
imp 338 28061
spec 432 5 2830
spec 28062 17 28063
mp 13852 28064 2830
mp 428 28065 2830
imp 201 2857
imp 15618 28067
spec 18506 208 18507
spec 28068 17 28069
spec 22336 1 22337
imp 27852 136
spec 28072 1 2830
mp 487 28073 2830
mp 123 28071 28074
mp 188 28070 28075
imp 27852 1654
spec 468 17 2830
mp 1903 28078 10447
spec 28077 1 28079
mp 487 28080 2830
mp 806 28076 28081
mp 1116 28066 28082
mp 1909 28083 2830
mp 89 2830 28084
intro 28085
gen 28086
mp 28058 28059 28087
intro 28088
dne 28089
intro 28090
intro 28091
intro 28092
gen 28093
mp 497 28056 28094
intro 28095
intro 28096
mp 501 2830 28097
mp 254 27504 2830
mp 268 28099 2830
imp 28012 123
all 28101
imp 28102 27531
imp 254 28103
spec 28104 1 2830
mp 1903 10441 2830
mp 876 10439 28106
mp 10438 28107 10450
intro 28108
mp 1790 6467 28109
mp 206 28110 15829
intro 28111
mp 3244 15828 28112
mp 302 27508 28113
imp 2857 1703
spec 204 5 2830
spec 28115 17 28116
mp 1116 28117 2830
subst 14648 51 1 6504 22887
subst 6457 59 5 28119 6462
subst 1702 59 17 2830 28120
mp 1740 28118 28121
intro 28122
mp 259 28123 27512
intro 28124
mp 13255 28114 28125
mp 254 28105 28126
= 471 142
imp 28128 89
all 28129
imp 28130 89
+ 23445 1
= 28132 755
imp 28133 89
all 28134
imp 28135 89
imp 28136 28013
= 471 591
imp 28138 89
all 28139
imp 28140 89
= 374 591
imp 28142 89
all 28143
imp 28144 89
= 3732 368
imp 28146 89
all 28147
imp 28148 89
imp 28149 89
imp 28145 28150
imp 28151 89
imp 28152 123
imp 28141 28153
all 28154
spec 491 127 2830
spec 28155 5 28156
spec 28137 1 28157
all 1657
imp 28159 89
= 471 739
imp 28161 89
all 28162
imp 28163 89
= 28132 1686
imp 28165 89
all 28166
imp 28167 89
= 28132 5
imp 28169 89
all 28170
imp 28171 89
imp 6510 28172
imp 28168 28173
+ 23466 1
= 28175 17
imp 28176 89
all 28177
imp 28178 89
= 28175 5
imp 28180 89
all 28181
imp 28182 89
imp 123 28183
imp 28179 28184
all 28185
spec 140 365 2830
spec 28186 69 28187
spec 28174 127 28188
= 28132 1590
imp 28190 89
all 28191
imp 28192 89
imp 136 28193
imp 25190 28194
= 143 755
imp 28196 89
all 28197
imp 28198 89
= 162 1557
imp 28200 89
all 28201
imp 28202 89
imp 123 28203
imp 28199 28204
all 28205
= 4222 163
imp 28207 89
all 28208
imp 28209 89
imp 123 28210
imp 15606 28211
all 28212
all 28213
spec 172 5 2830
spec 28214 17 28215
spec 28206 5 28216
spec 28195 5 28217
imp 132 89
imp 26992 754
spec 221 17 2830
spec 28220 5 28221
mp 28219 28222 2830
mp 766 28218 28223
mp 4033 28224 14616
mp 28164 28189 28225
= 69 127
spec 6511 127 6512
mp 28227 28228 2830
mp 28160 28226 28229
mp 28131 28158 28230
mp 27852 28231 2830
intro 28232
gen 28233
mp 27854 28127 28234
mp 510 28235 6466
mp 89 2830 28236
intro 28237
all 28072
spec 28104 5 2830
mp 428 28240 2830
= 28132 142
imp 28242 89
all 28243
imp 28244 89
= 28175 755
imp 28246 89
all 28247
imp 28248 89
imp 28012 1012
imp 28249 28250
spec 28155 17 28156
spec 28251 1 28252
= 28132 739
imp 28254 89
all 28255
imp 28256 89
= 28175 1686
imp 28258 89
all 28259
imp 28260 89
imp 6510 28183
imp 28261 28262
+ 23535 1
= 28264 17
imp 28265 89
all 28266
imp 28267 89
= 28264 5
imp 28269 89
all 28270
imp 28271 89
imp 123 28272
imp 28268 28273
all 28274
spec 140 470 2830
spec 28275 69 28276
spec 28263 127 28277
= 28175 1590
imp 28279 89
all 28280
imp 28281 89
imp 1012 28282
imp 22398 28283
= 4222 1557
imp 28285 89
all 28286
imp 28287 89
imp 123 28288
imp 17428 28289
all 28290
= 9617 127
imp 28292 89
all 28293
imp 28294 89
= 17370 163
imp 28296 89
all 28297
imp 28298 89
imp 123 28299
imp 28295 28300
all 28301
all 28302
spec 172 17 2830
spec 28303 17 28304
spec 28291 17 28305
spec 28284 5 28306
mp 4048 28307 24447
mp 132 28308 2830
mp 28257 28278 28309
mp 28160 28310 28229
mp 28245 28253 28311
mp 27852 28312 2830
intro 28313
gen 28314
mp 28239 28241 28315
mp 13852 28316 2830
mp 89 2830 28317
intro 28318
mp 215 28238 28319
intro 28320
dne 28321
mp 89 2830 28322
intro 28323
gen 28324
mp 257 2830 28325
intro 28326
dne 28327
intro 28328
mp 317 28329 27566
intro 28330
mp 254 28331 27574
intro 28332
mp 320 28333 27582
intro 28334
mp 258 28335 27587
intro 28336
mp 323 28337 2830
mp 89 2830 28338
intro 28339
gen 28340
mp 325 28100 28341
intro 28342
dne 28343
intro 28344
dne 28345
intro 28346
mp 497 2830 2830
intro 28348
intro 28349
mp 499 2830 28350
intro 28351
dne 28352
mp 497 28347 28353
intro 28354
mp 499 2830 27571
intro 28356
dne 28357
mp 254 28355 28358
intro 28359
mp 500 28360 2830
intro 28361
mp 502 28098 28362
intro 28363
gen 28364
mp 506 28052 28365
intro 28366
spec 363 1 2830
spec 362 5 28368
= 480 127
imp 28370 89
all 28371
imp 28372 89
spec 196 17 2830
+ 368 1
= 28375 127
imp 28376 89
all 28377
imp 28378 89
= 435 27921
imp 28380 89
all 28381
imp 28382 89
+ 27921 1
= 28384 5
imp 28385 89
all 28386
imp 28387 89
imp 28388 15563
imp 28383 28389
spec 27997 25918 27998
spec 28390 17 28391
mp 484 2830 2830
intro 28393
intro 28394
mp 486 2830 28395
intro 28396
dne 28397
mp 484 28392 28398
= 28375 470
imp 28400 89
all 28401
imp 28402 89
= 28384 23445
imp 28404 89
all 28405
imp 28406 89
imp 28172 28388
imp 28407 28408
= 27889 17
imp 28410 89
all 28411
imp 28412 89
= 27889 5
imp 28414 89
all 28415
imp 28416 89
imp 123 28417
imp 28413 28418
all 28419
spec 140 25918 2830
spec 28420 365 28421
spec 28409 17 28422
= 28384 163
imp 28424 89
all 28425
imp 28426 89
imp 201 28427
imp 1116 28428
+ 25412 1
= 28430 1590
imp 28431 89
all 28432
imp 28433 89
imp 123 28434
imp 20358 28435
all 28436
+ 25257 1
= 28438 163
imp 28439 89
all 28440
imp 28441 89
imp 123 28442
imp 439 28443
all 28444
all 28445
spec 172 208 2830
spec 28446 5 28447
spec 28437 208 28448
spec 28429 5 28449
mp 317 28450 2830
mp 317 28451 2830
mp 28403 28423 28452
mp 475 28453 2830
mp 28379 28399 28454
mp 28373 28374 28455
intro 28456
mp 318 28369 28457
intro 28458
intro 28459
gen 28460
gen 28461
gen 28462
mp 492 28367 28463
intro 28464
imp 487 806
imp 1903 28466
spec 465 5 2830
spec 28467 1 28468
mp 428 28469 2830
mp 393 28470 2830
intro 28471
gen 28472
intro 28473
gen 28474
mp 469 28465 28475
intro 28476
imp 680 806
spec 359 5 2830
spec 28478 1 28479
= 471 17
imp 28481 89
all 28482
imp 28483 89
= 184 470
imp 28485 89
all 28486
imp 28487 89
= 480 23445
imp 28489 89
all 28490
imp 28491 89
imp 28172 2857
imp 28492 28493
spec 18506 365 18507
spec 28494 5 28495
spec 461 5 2830
mp 428 28497 2830
mp 28488 28496 28498
= 471 365
imp 28500 89
all 28501
imp 28502 89
= 28132 470
imp 28504 89
all 28505
imp 28506 89
imp 27937 28172
imp 28507 28508
spec 28186 25902 28187
spec 28509 5 28510
= 28132 69
imp 28512 89
all 28513
imp 28514 89
imp 136 28515
imp 132 28516
spec 28214 1 28215
spec 170 5 28518
spec 28517 1 28519
mp 123 28520 2830
mp 123 28521 2830
mp 28503 28511 28522
mp 386 2830 2830
intro 28524
intro 28525
mp 392 2830 28526
intro 28527
dne 28528
mp 386 28523 28529
mp 28484 28499 28530
mp 20914 20915 28531
intro 28532
mp 215 28480 28533
intro 28534
intro 28535
gen 28536
gen 28537
mp 466 28477 28538
intro 28539
= 27382 365
imp 28541 89
all 28542
imp 28543 89
spec 27401 25902 27403
mp 27390 28545 27417
= 27395 470
imp 28547 89
all 28548
imp 28549 89
imp 27937 27399
imp 28550 28551
spec 27440 25902 27441
spec 28552 25902 28553
= 27395 69
imp 28555 89
all 28556
imp 28557 89
imp 123 28558
imp 443 28559
imp 428 28560
spec 27460 1 27461
spec 27459 1 28562
spec 28561 1 28563
mp 254 28564 2830
spec 3257 1 3262
mp 3255 28566 3264
mp 254 28567 2830
mp 302 28565 28568
mp 107 28569 4060
mp 28544 28554 28570
= 25902 25902
= 365 1
imp 28573 27937
spec 125 25902 2830
spec 28574 25902 28575
refl 25902
law 28577
mp 28572 28576 28578
mp 378 28571 28579
mp 28544 28546 28580
intro 28581
gen 28582
mp 462 28540 28583
intro 28584
= 445 25257
imp 28586 89
all 28587
imp 28588 89
s 8005
+ 28590 1
= 28591 20543
imp 28592 89
all 28593
imp 28594 89
+ 20543 1
= 28596 5
imp 28597 89
all 28598
imp 28599 89
= 28591 5
imp 28601 89
all 28602
imp 28603 89
imp 28600 28604
imp 28595 28605
= 8130 17
imp 28607 89
all 28608
imp 28609 89
= 8130 5
imp 28611 89
all 28612
imp 28613 89
imp 123 28614
imp 28610 28615
all 28616
spec 140 11281 2830
spec 28617 4807 28618
spec 28606 70 28619
+ 161 51
+ 28621 1
= 28622 25257
imp 28623 89
all 28624
imp 28625 89
= 445 28621
imp 28627 89
all 28628
imp 28629 89
+ 8005 51
= 28591 28631
imp 28632 89
all 28633
imp 28634 89
+ 28631 1
= 28636 5
imp 28637 89
all 28638
imp 28639 89
imp 28640 28604
imp 28635 28641
spec 28617 11284 28618
spec 28642 4807 28643
= 11281 11284
= 444 1
imp 28646 28604
spec 125 11281 2830
spec 28647 11284 28648
= 1 28621
= 28621 1
= 28621 8809
refl 11284
law 28653
subst 28652 163 3978 11690 28654
subst 28651 11302 11708 11715 28655
subst 28650 11284 11708 28656 28654
s 3978
= 1 11712
= 11712 1
+ 1818 0
s 28661
= 28662 208
add0 3978
law 28664
refl 11308
law 28666
subst 28663 11307 3978 28665 28667
addS 3978 0
law 28669
subst 28660 11308 28658 28668 28670
refl 11302
law 28672
subst 28659 11302 28658 28671 28673
= 444 208
refl 11281
law 28676
subst 28675 163 3978 11690 28677
subst 28646 28658 11302 28674 28678
subst 28646 11302 11708 11715 28679
subst 28646 11708 11284 28657 28680
mp 28645 28649 28681
mp 28630 28644 28682
+ 161 17
+ 28684 1
= 28685 25257
imp 28686 89
all 28687
imp 28688 89
= 28622 28684
imp 28690 89
all 28691
imp 28692 89
+ 8005 127
= 28636 28694
imp 28695 89
all 28696
imp 28697 89
+ 28694 1
= 28699 5
imp 28700 89
all 28701
imp 28702 89
imp 28703 28640
imp 28698 28704
+ 8128 51
+ 28706 1
= 28707 17
imp 28708 89
all 28709
imp 28710 89
= 28707 5
imp 28712 89
all 28713
imp 28714 89
imp 123 28715
imp 28711 28716
all 28717
+ 163 5
spec 140 11284 2830
spec 28718 28719 28720
spec 28705 4807 28721
= 162 161
imp 28723 89
all 28724
imp 28725 89
+ 8005 1
= 28727 8005
imp 28728 89
all 28729
imp 28730 89
+ 8005 5
= 28636 28732
imp 28733 89
all 28734
imp 28735 89
imp 302 28736
imp 28731 28737
+ 8128 1
= 28739 8128
imp 28740 89
all 28741
imp 28742 89
+ 8128 17
+ 28744 1
= 28745 12102
imp 28746 89
all 28747
imp 28748 89
imp 123 28749
imp 28743 28750
all 28751
+ 1934 1
= 28753 127
imp 28754 89
all 28755
imp 28756 89
+ 1934 17
+ 28758 1
= 28759 150
imp 28760 89
all 28761
imp 28762 89
imp 123 28763
imp 28757 28764
all 28765
all 28766
spec 159 163 2830
spec 28767 163 28768
spec 28752 51 28769
spec 28738 5 28770
spec 107 163 2830
mp 28726 28771 28772
mp 443 28773 2830
mp 28693 28722 28774
= 28719 4807
= 28684 1
imp 28777 28703
spec 125 28719 2830
spec 28778 4807 28779
= 1 25257
subst 28781 4807 25566 25710 25708
+ 3978 5
spec 11621 5 11622
= 28684 42
refl 28719
law 28786
subst 28785 163 3978 11690 28787
subst 28777 28783 25566 28784 28788
subst 28777 25566 4807 28782 28789
mp 28776 28780 28790
mp 28689 28775 28791
mp 28626 28683 28792
mp 28589 28620 28793
= 2729 142
imp 28795 89
all 28796
imp 28797 89
= 28596 1590
imp 28799 89
all 28800
imp 28801 89
imp 136 28802
imp 28798 28803
= 3732 755
imp 28805 89
all 28806
imp 28807 89
= 22077 1557
imp 28809 89
all 28810
imp 28811 89
imp 123 28812
imp 28808 28813
all 28814
= 4097 127
imp 28816 89
all 28817
imp 28818 89
= 22149 163
imp 28820 89
all 28821
imp 28822 89
imp 123 28823
imp 28819 28824
all 28825
all 28826
spec 172 394 2830
spec 28827 17 28828
spec 28815 5 28829
spec 28804 1 28830
mp 439 28831 2830
mp 123 28832 2830
mp 28442 28794 28833
intro 28834
intro 28835
intro 28836
gen 28837
gen 28838
gen 28839
gen 28840
mp 456 28585 28841
intro 28842
= 17 51
imp 28844 89
imp 1703 268
imp 28845 28846
imp 338 28847
spec 423 5 2830
spec 28848 1 28849
mp 291 28850 2830
= 51 5
spec 13256 5 13257
mp 428 28853 2830
subst 515 5 51 2830 7096
mp 28852 28854 28855
intro 28856
mp 419 28851 28857
spec 28115 1 28116
mp 201 28859 2830
mp 202 28858 28860
intro 28861
intro 28862
intro 28863
gen 28864
gen 28865
mp 433 28843 28866
intro 28867
mp 264 2830 2830
intro 28869
intro 28870
mp 266 2830 28871
intro 28872
dne 28873
spec 263 5 28874
mp 291 28875 2830
mp 419 28876 2830
mp 119 2830 28877
intro 28878
intro 28879
intro 28880
intro 28881
gen 28882
gen 28883
mp 424 28868 28884
intro 28885
= 374 183
imp 28887 89
all 28888
imp 28889 89
= 12036 368
imp 28891 89
all 28892
imp 28893 89
imp 28894 89
imp 28890 28895
imp 28896 89
imp 28897 89
all 28898
imp 28899 89
imp 416 28900
all 28901
= 374 0
imp 28903 89
all 28904
imp 28905 89
= 298 368
imp 28907 89
all 28908
imp 28909 89
imp 28910 89
imp 28906 28911
imp 28912 89
imp 28913 89
all 28914
imp 28915 89
ind 416
spec 28914 0 2830
mp 357 28918 2830
intro 28919
mp 28916 28917 28920
= 374 434
imp 28922 89
all 28923
imp 28924 89
= 12064 368
imp 28926 89
all 28927
imp 28928 89
imp 28929 89
imp 28925 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 487 28935
spec 412 5 2830
spec 28936 1 28937
mp 393 28938 2830
mp 410 2830 28939
intro 28940
gen 28941
mp 415 2830 28942
intro 28943
dne 28944
intro 28945
gen 28946
mp 28902 28921 28947
mp 417 28886 28948
intro 28949
= 28375 183
imp 28951 89
all 28952
imp 28953 89
* 599 599
= 12036 28955
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
imp 28954 28960
imp 28961 89
spec 408 208 2830
* 601 601
= 7 28964
imp 28965 89
all 28966
imp 28967 89
imp 28968 89
imp 28388 28969
imp 28970 89
= 8 27921
imp 28972 89
all 28973
imp 28974 89
imp 28975 26287
imp 28388 28976
spec 229 25918 2830
spec 28977 6 28978
imp 12061 89
imp 28980 26922
spec 363 6 2830
spec 28981 25918 28982
mp 28895 28983 2830
mp 28954 28979 28984
mp 390 2830 2830
intro 28986
intro 28987
mp 392 2830 28988
intro 28989
dne 28990
mp 390 28985 28991
spec 381 208 2830
subst 28971 25918 6 28992 28993
mp 28962 28963 28994
intro 28995
mp 410 2830 28996
intro 28997
spec 408 1 2830
imp 136 27937
imp 475 29000
= 28132 17
imp 29002 89
all 29003
imp 29004 89
imp 123 28172
imp 29005 29006
all 29007
spec 140 25902 2830
spec 29008 5 29009
spec 29001 6 29010
mp 386 29011 28529
spec 117 5 2830
mp 5025 29012 29013
mp 28890 2830 29014
mp 28894 29015 2830
intro 29016
mp 28897 28999 29017
intro 29018
mp 410 2830 29019
intro 29020
mp 28895 28998 29021
intro 29022
dne 29023
intro 29024
gen 29025
gen 29026
mp 413 28950 29027
intro 29028
spec 107 25902 2830
mp 378 2830 29030
spec 372 1 2830
mp 372 29031 29032
intro 29033
gen 29034
mp 382 29029 29035
intro 29036
s 25902
+ 1 1
+ 29038 29039
= 29040 25918
spec 370 29039 2830
+ 5 5
+ 366 29043
= 29044 1
= 1 368
subst 29046 25918 26104 26350 26347
+ 26537 29039
+ 51 365
+ 29049 29043
= 29050 1
+ 25902 29039
+ 51 29052
+ 365 29043
+ 51 29054
= 29055 298
= 29054 1
+ 25902 1
+ 1 29058
+ 365 5
+ 5 29060
= 29061 8
spec 26545 1 26546
refl 29059
law 29064
subst 29062 29058 26102 29063 29065
spec 26135 1 26136
subst 29057 29059 26103 29066 29067
refl 29053
law 29069
subst 29056 29052 26103 29068 29070
+ 29049 1
= 29072 25971
spec 10603 25902 10604
spec 29073 29039 29074
subst 29051 29053 26104 29071 29075
+ 1 29043
= 29044 29077
= 366 1
= 1 26542
= 26542 1
+ 25902 0
s 29082
+ 365 0
s 29084
= 29085 208
add0 25902
law 29087
refl 29083
law 29089
subst 29086 29082 25902 29088 29090
addS 25902 0
law 29092
subst 29081 29083 29038 29091 29093
refl 26540
law 29095
subst 29080 26540 29038 29094 29096
subst 29079 26540 26537 26547 29097
refl 29040
law 29099
subst 29078 29038 26537 29098 29100
subst 29045 29048 26104 29076 29101
subst 29045 26104 25918 29047 29102
mp 29041 29042 29103
intro 29104
gen 29105
mp 373 29037 29106
intro 29107
mp 201 2830 22203
intro 29109
dne 29110
intro 29111
gen 29112
gen 29113
mp 364 29108 29114
intro 29115
spec 224 5 24566
mp 219 29117 17473
imp 1702 136
spec 125 5 2830
spec 29119 1 29120
subst 261 1 5 2830 6503
mp 119 29121 29122
mp 123 2830 29123
intro 29124
mp 269 29118 29125
intro 29126
gen 29127
gen 29128
mp 360 29116 29129
intro 29130
+ 344 0
= 29132 0
spec 347 0 2830
= 29132 1
= 29132 8814
mul0 0
law 29137
refl 29132
law 29139
subst 29136 344 0 29138 29140
subst 29135 27348 0 27350 29141
mp 29133 29134 29142
intro 29143
mp 349 2830 29144
= 27324 350
spec 352 0 2830
subst 27327 51 350 27179 27337
mp 29146 29147 29148
intro 29149
mp 354 29145 29150
intro 29151
mp 357 29131 29152
intro 29153
= 14532 17
spec 17211 59 2830
* 755 69
= 29157 1
* 4221 5
= 29159 1
= 29159 64
refl 14295
law 29162
subst 29161 1590 127 2830 29163
subst 29160 330 17 2830 29164
= 1 29159
* 755 70
= 14250 29167
spec 23337 5 23338
spec 29168 1 29169
subst 29166 14295 14532 29170 29163
subst 29158 14295 17 29165 29171
mp 29155 29156 29172
intro 29173
mp 17213 2830 29174
intro 29175
gen 29176
mp 333 2830 29177
intro 29178
dne 29179
mp 13798 2830 29180
intro 29181
gen 29182
mp 333 2830 29183
intro 29184
dne 29185
intro 29186
intro 29187
gen 29188
gen 29189
gen 29190
mp 343 29154 29191
intro 29192
spec 280 1 2830
mp 254 29194 2830
mp 268 29195 2830
imp 806 89
imp 254 29197
imp 29198 89
imp 29199 89
imp 510 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
spec 29203 1 2830
spec 295 5 6453
mp 258 29207 2830
= 0 5
spec 3245 5 3246
spec 3257 5 3262
mp 3255 29211 3264
mp 428 29212 2830
mp 443 29210 29213
mp 29209 29214 7097
intro 29215
mp 293 29208 29216
mp 206 29217 15829
intro 29218
mp 3244 15828 29219
mp 302 27508 29220
mp 13255 29221 27514
mp 254 2830 29222
mp 293 7090 29216
mp 219 29117 29224
mp 269 29225 2830
mp 317 29223 29226
intro 29227
mp 320 6477 29228
intro 29229
mp 323 29206 29230
intro 29231
intro 29232
mp 269 2830 2830
intro 29234
intro 29235
mp 271 2830 29236
intro 29237
dne 29238
mp 269 29233 29239
intro 29240
mp 260 2830 2830
intro 29242
intro 29243
mp 271 2830 29244
intro 29245
dne 29246
mp 260 29241 29247
intro 29248
mp 272 2830 2830
intro 29250
intro 29251
mp 274 2830 29252
intro 29253
dne 29254
mp 272 29249 29255
intro 29256
mp 274 2830 6479
intro 29258
dne 29259
mp 258 29257 29260
intro 29261
mp 275 29262 2830
mp 29205 2830 29263
intro 29264
gen 29265
mp 277 29196 29266
intro 29267
dne 29268
intro 29269
intro 29270
gen 29271
mp 329 29193 29272
intro 29273
= 15064 17
imp 29275 89
all 29276
imp 29277 89
= 128 163
imp 29279 89
all 29280
imp 29281 89
= 143 161
imp 29283 89
all 29284
imp 29285 89
imp 5874 1012
imp 29286 29287
spec 20687 70 20688
spec 29288 5 29289
= 143 1590
imp 29291 89
all 29292
imp 29293 89
imp 302 29294
spec 308 17 2830
spec 29295 1 29296
mp 302 29297 15832
mp 29282 29290 29298
imp 16301 5874
spec 125 70 2830
spec 29300 5 29301
mp 288 29302 2830
mp 29278 29299 29303
intro 29304
= 163 330
subst 29306 1 0 2830 14045
subst 16301 10383 0 15118 29307
subst 1702 70 0 29308 16314
mp 292 2830 29309
intro 29310
mp 207 29305 29311
mp 132 2830 29312
intro 29313
gen 29314
mp 290 2830 29315
intro 29316
dne 29317
intro 29318
intro 29319
gen 29320
gen 29321
mp 313 29274 29322
intro 29323
+ 13961 1
= 29325 69
imp 29326 89
all 29327
imp 29328 89
= 25 13961
imp 29330 89
all 29331
imp 29332 89
= 128 23636
imp 29334 89
all 29335
imp 29336 89
+ 23636 1
= 29338 5
imp 29339 89
all 29340
imp 29341 89
imp 29342 136
imp 29337 29343
spec 22351 10620 22352
spec 29344 59 29345
= 5 10620
spec 29119 10620 29120
= 1 13961
refl 10620
law 29350
subst 29349 10620 5 22887 29351
mp 29347 29348 29352
mp 29333 29346 29353
= 29338 163
imp 29355 89
all 29356
imp 29357 89
imp 302 29358
imp 4048 29359
= 162 1590
imp 29361 89
all 29362
imp 29363 89
imp 123 29364
imp 22398 29365
all 29366
spec 28214 5 28215
spec 29367 51 29368
spec 29360 1 29369
mp 4033 29370 14616
mp 302 29371 2830
mp 29329 29354 29372
intro 29373
gen 29374
gen 29375
mp 309 29324 29376
intro 29377
mp 206 2830 7120
intro 29379
intro 29380
intro 29381
gen 29382
gen 29383
mp 297 29378 29384
intro 29385
subst 8747 48 5 2830 8750
subst 1702 48 0 8748 29387
mp 292 2830 29388
intro 29389
gen 29390
mp 284 2830 29391
intro 29392
dne 29393
intro 29394
gen 29395
mp 287 29386 29396
intro 29397
imp 515 89
imp 29399 89
imp 260 29400
imp 29401 89
imp 29402 89
imp 510 29403
imp 29404 89
imp 29405 89
all 29406
imp 29407 89
spec 29406 1 2830
mp 269 29242 2830
intro 29410
mp 272 6477 29411
intro 29412
mp 275 29409 29413
intro 29414
mp 29408 2830 29415
intro 29416
dne 29417
intro 29418
intro 29419
gen 29420
mp 264 27569 29421
intro 29422
mp 267 2830 29423
intro 29424
dne 29425
intro 29426
intro 29427
gen 29428
mp 281 29398 29429
intro 29430
+ 7909 1
= 29432 7905
imp 29433 89
all 29434
imp 29435 89
= 9677 18
imp 29437 89
all 29438
imp 29439 89
imp 29440 22348
all 29441
spec 181 5 2830
spec 29442 1 29443
spec 179 51 29444
= 184 7905
imp 29446 89
all 29447
imp 29448 89
= 29432 183
imp 29450 89
all 29451
imp 29452 89
+ 9628 1
= 29454 394
imp 29455 89
all 29456
imp 29457 89
= 29454 5
imp 29459 89
all 29460
imp 29461 89
imp 2857 29462
imp 29458 29463
+ 9664 1
= 29465 17
imp 29466 89
all 29467
imp 29468 89
= 29465 5
imp 29470 89
all 29471
imp 29472 89
imp 123 29473
imp 29469 29474
all 29475
spec 140 7905 2830
spec 29476 6 29477
spec 29464 8809 29478
= 7905 6
imp 7911 29462
spec 125 7905 2830
spec 29481 6 29482
subst 7866 6 7872 7928 7868
subst 7911 7872 6 29484 7908
mp 29480 29483 29485
mp 29453 29479 29486
= 7 7905
imp 29488 89
all 29489
imp 29490 89
spec 28068 8809 28069
mp 188 29492 2830
= 208 8809
spec 5034 8809 5035
subst 8812 8809 298 8811 8826
subst 5033 298 8809 29496 8828
mp 29494 29495 29497
mp 29491 29493 29498
mp 29449 29487 29499
mp 29436 29445 29500
intro 29501
gen 29502
gen 29503
mp 248 29431 29504
intro 29505
= 236 235
= 235 14393
imp 29508 14766
imp 25190 29509
= 14393 236
imp 29511 1701
imp 22348 29512
all 29513
spec 241 5 2830
spec 29514 17 29515
spec 29510 1 29516
mp 766 29517 28223
= 1 10552
refl 235
law 29520
subst 29519 235 236 2830 29521
mp 29507 29518 29522
subst 515 5 17 29523 7096
mp 37 2830 29524
intro 29525
= 14393 235
imp 29527 18111
imp 147 29528
* 142 208
= 29530 236
imp 29531 15377
imp 17251 29532
all 29533
spec 241 17 2830
spec 29534 5 29535
spec 29529 1 29536
mp 132 29537 2830
mp 237 29538 2830
mp 37 2830 29539
intro 29540
mp 28219 29526 29541
intro 29542
dne 29543
intro 29544
gen 29545
gen 29546
gen 29547
mp 245 29506 29548
intro 29549
= 26344 0
= 142 143
= 1 23025
refl 9274
law 29554
subst 29553 9274 127 15115 29555
subst 29552 0 1 6702 29556
subst 17342 128 17 2830 29557
intro 29558
= 26866 0
= 3989 0
imp 29561 206
spec 233 64 2830
spec 29562 1 29563
+ 3988 5
= 29565 1
= 1 27001
mulS 1 5
law 29568
refl 26344
law 29570
subst 29567 26344 26866 29569 29571
subst 29566 26344 0 2830 29572
mp 29560 29564 29573
mp 206 29559 29574
intro 29575
+ 10552 26344
+ 10552 0
= 29577 29578
+ 1 27001
= 29580 8814
= 27001 0
imp 29581 29582
+ 1 27006
= 29584 13
= 27006 5
imp 29585 29586
all 29587
spec 46 26344 2830
spec 29588 0 29589
spec 29583 10552 29590
* 142 183
+ 29592 27001
= 29593 1
* 128 6
* 9676 183
= 29596 1
* 17 6
* 127 183
= 29599 1
+ 29592 0
= 1 29601
add0 10552
law 29603
refl 29578
law 29605
subst 29602 29578 10552 29604 29606
= 1 29592
refl 10552
law 29609
subst 29608 10552 29598 2830 29610
subst 29600 10552 29578 29607 29611
= 29596 10554
refl 29595
law 29614
subst 29613 128 17 2830 29615
subst 29597 29598 29578 29612 29616
+ 3978 127
+ 64 29618
+ 1 29619
= 1 29596
* 7878 7872
* 9929 7874
= 29623 1
+ 10570 29618
+ 10572 1
= 29626 10701
spec 22 64 9948
spec 29627 29618 29628
* 127 7872
+ 10609 29630
* 142 7874
+ 10612 29632
= 29633 1
+ 10570 29630
+ 10572 29632
= 29636 29626
= 29632 1
spec 9905 3978 9906
+ 23636 163
+ 13989 161
= 29641 1
+ 127 163
+ 142 161
= 29644 143
refl 29643
law 29646
subst 29645 163 3978 11690 29647
= 29641 25698
spec 53 127 2830
refl 29640
law 29651
subst 29649 23636 127 29650 29652
subst 29642 29643 8787 29648 29653
* 142 298
+ 13989 1592
= 29655 29656
spec 25489 51 25490
spec 29657 5 29658
subst 29638 29640 8787 29654 29659
subst 29638 8787 29618 29639 29660
refl 29635
law 29662
subst 29637 29630 29618 29661 29663
+ 1 29632
= 29633 29665
refl 29631
law 29667
subst 29666 10609 10570 10633 29668
subst 29634 29635 29625 29664 29669
* 9929 1
+ 59 1592
= 29671 29672
spec 79 127 22935
spec 29673 7872 29674
subst 29624 29631 29625 29670 29675
subst 29624 29625 29620 29629 29676
* 7878 6
* 9929 183
= 29679 29671
refl 29678
law 29681
subst 29680 6 7872 7928 29682
subst 29613 128 7878 9907 29615
subst 29597 29678 29622 29683 29684
subst 29597 29622 29620 29677 29685
subst 29621 29595 29620 29686 29615
+ 29618 10570
+ 1818 142
+ 29689 10572
= 29690 1
+ 64 127
+ 1 29692
+ 3978 29693
+ 3988 142
+ 5 29695
+ 1818 29696
= 29697 1
+ 3978 29692
+ 1 29699
+ 1818 29695
+ 5 29701
= 29702 8
+ 1818 3989
+ 3988 5736
= 29704 29705
spec 11633 64 11634
spec 29706 127 29707
refl 29700
law 29709
subst 29703 29699 29619 29708 29710
spec 11633 1 11634
spec 24714 29692 29712
subst 29698 29700 29620 29711 29713
+ 127 10570
+ 3978 29715
+ 142 10572
+ 1818 29717
= 29718 5736
= 29717 1
+ 127 64
+ 1 29721
+ 142 3988
+ 5 29723
= 29724 8
spec 9905 64 9906
refl 29722
law 29727
subst 29725 29721 29692 29726 29728
spec 9659 64 23248
subst 29720 29722 29693 29729 29730
refl 29716
law 29732
subst 29719 29715 29693 29731 29733
+ 29689 1
+ 1818 143
= 29735 29736
+ 2465 5
+ 29738 1
= 29739 11630
all 29740
spec 23 3978 2830
spec 29741 127 29742
spec 29737 10570 29743
subst 29691 29716 29694 29734 29744
subst 29691 29694 29620 29714 29745
+ 29618 26344
+ 29689 27001
= 29748 29735
= 27001 1
= 27001 59
subst 29751 6 7872 7928 29571
subst 29750 10609 10570 10633 29752
refl 29747
law 29754
subst 29749 26344 10570 29753 29755
= 29593 29580
= 29592 1
= 29592 1592
subst 29759 6 7872 7928 29610
subst 29758 29630 29618 29661 29760
refl 29577
law 29762
subst 29757 10552 29618 29761 29763
subst 29594 29747 29688 29756 29764
subst 29594 29688 29620 29746 29765
subst 29594 29620 29595 29687 29766
subst 29594 29595 29578 29617 29767
mp 29579 29591 29768
mp 29551 29576 29769
mp 18111 2830 29770
intro 29771
gen 29772
mp 131 2830 29773
intro 29774
dne 29775
intro 29776
intro 29777
gen 29778
gen 29779
gen 29780
mp 242 29550 29781
intro 29782
= 13539 0
= 208 0
imp 29784 29785
imp 232 29786
all 29787
= 8814 0
imp 29789 15874
ind 232
mp 29790 29791 15889
= 9 0
nz 8
law 29794
addS 5 1
law 29796
subst 13541 13539 9 29797 13545
subst 13538 13539 0 2830 29798
mp 29793 29795 29799
intro 29800
dne 29801
intro 29802
intro 29803
gen 29804
mp 29788 29792 29805
gen 29806
mp 234 29783 29807
intro 29808
spec 18506 1 18507
spec 2859 5 29810
spec 19648 1 19649
mp 123 29812 2830
mp 202 29813 2830
mp 201 29811 29814
mp 219 29815 2830
mp 20914 20915 29816
intro 29817
dne 29818
intro 29819
intro 29820
gen 29821
gen 29822
mp 230 29809 29823
intro 29824
mp 207 26620 2830
spec 437 1 2830
+ 434 5
= 29828 1
= 1 148
refl 150
law 29831
subst 29830 150 17 2830 29832
subst 1472 17 150 29833 6681
= 29828 143
+ 9599 1
+ 9652 5
= 29837 1
+ 9652 1
= 29839 9912
spec 10603 127 10604
spec 29840 1 29841
subst 29838 9655 9896 9910 29842
= 29828 13
refl 480
law 29845
subst 29844 394 9599 23797 29846
subst 29829 29836 9896 29843 29847
subst 29829 9896 9893 9927 29848
subst 29835 208 5 17712 29849
subst 29829 150 17 29834 29850
mp 2850 29827 29851
intro 29852
mp 439 2830 29853
intro 29854
gen 29855
mp 211 29826 29856
intro 29857
dne 29858
mp 2853 2830 29859
intro 29860
= 127 128
subst 29862 0 1 6702 9280
subst 15355 25 5 2830 29863
mp 37 2830 29864
intro 29865
dne 29866
mp 2853 2830 29867
intro 29868
mp 207 29861 29869
intro 29870
dne 29871
mp 2853 2830 29872
intro 29873
gen 29874
mp 122 2830 29875
intro 29876
dne 29877
intro 29878
intro 29879
gen 29880
gen 29881
mp 226 29825 29882
intro 29883
= 8 183
imp 29885 89
all 29886
imp 29887 89
imp 361 29888
all 29889
imp 221 29890
all 29891
imp 112 89
imp 29893 1444
all 29894
ind 221
mp 112 2830 2865
intro 29897
dne 29898
intro 29899
gen 29900
mp 29895 29896 29901
spec 189 17 12171
spec 28220 1 2830
imp 1012 15587
spec 190 17 2830
spec 29905 1 29906
mp 136 29907 2830
subst 15563 208 5 17712 29908
mp 2853 2830 29909
intro 29910
mp 680 29904 29911
mp 676 29903 29912
subst 26988 208 5 17712 29913
mp 14625 2830 29914
intro 29915
gen 29916
mp 211 29826 29917
intro 29918
dne 29919
mp 29888 2830 29920
intro 29921
spec 112 6 2830
subst 26922 0 1 6702 29923
mp 29888 2830 29924
intro 29925
mp 207 29922 29926
intro 29927
dne 29928
intro 29929
gen 29930
intro 29931
gen 29932
mp 29892 29902 29933
mp 222 29884 29934
intro 29935
imp 29785 89
= 6 208
imp 29938 89
all 29939
imp 29940 89
imp 29937 29941
imp 213 29942
all 29943
imp 15874 89
= 0 208
imp 29946 89
all 29947
imp 29948 89
imp 29945 29949
ind 213
mp 15874 2830 14738
intro 29952
dne 29953
intro 29954
mp 29950 29951 29955
= 208 208
spec 29939 1 2830
refl 208
law 29959
mp 29957 29958 29960
intro 29961
intro 29962
intro 29963
gen 29964
mp 29944 29956 29965
mp 214 29936 29966
intro 29967
mp 201 29811 2830
spec 125 1 2830
spec 124 5 29970
subst 515 5 1 2830 7096
mp 261 29971 29972
mp 219 29969 29973
mp 20914 20915 29974
intro 29975
intro 29976
gen 29977
gen 29978
mp 205 29968 29979
intro 29980
nz 1
law 29982
= 13539 7912
= 10756 8814
imp 29985 12080
+ 1 183
= 29987 13
= 183 5
imp 29988 29989
all 29990
spec 46 208 2830
spec 29991 0 29992
spec 29986 5 29993
subst 25196 5 7912 9284 2830
subst 13542 10690 7 25206 13547
subst 13542 7 7912 29995 29996
mp 29984 29994 29997
mp 29785 29983 29998
mp 89 2830 29999
intro 30000
gen 30001
mp 194 2830 30002
intro 30003
dne 30004
intro 30005
gen 30006
mp 197 29981 30007
intro 30008
spec 15616 1 2830
+ 394 5
= 30011 208
= 1 150
refl 25
law 30014
subst 30013 25 5 2830 30015
subst 515 5 25 30016 7096
= 30011 1
+ 51 42
s 25
s 150
= 1 30021
= 30021 1
+ 42 51
+ 7861 51
= 30025 1
+ 1 7874
spec 9935 17 9937
+ 1 7909
+ 5 9628
= 30030 8
refl 30029
law 30032
subst 30031 7909 7874 9627 30033
+ 7861 1
= 30035 10588
spec 22 17 9948
spec 30036 51 30037
subst 30026 30029 30027 30034 30038
subst 30026 30027 30019 30028 30039
s 42
= 1 30025
+ 42 0
s 30043
+ 7861 0
s 30045
= 30046 208
add0 42
law 30048
refl 30044
law 30050
subst 30047 30043 42 30049 30051
addS 42 0
law 30053
subst 30026 30044 30041 30052 30054
refl 30024
law 30056
subst 30042 30024 30041 30055 30057
= 30021 208
refl 30020
law 30060
subst 30059 25 42 16778 30061
subst 30023 30041 30024 30058 30062
subst 30023 30024 30019 30040 30063
subst 30022 30020 30019 30064 30061
+ 9599 5
= 30066 1
+ 51 150
= 30068 298
refl 10599
law 30070
subst 30069 25 42 16778 30071
= 29836 9655
spec 10603 17 10604
spec 30073 1 30074
subst 30067 10599 30019 30072 30075
= 30011 13
refl 184
law 30078
subst 30077 183 7874 9642 30079
subst 30018 10598 30019 30076 30080
subst 30018 30019 30020 30065 30081
subst 30012 25 5 30017 30082
mp 185 30010 30083
intro 30084
mp 15618 2830 30085
intro 30086
gen 30087
mp 122 2830 30088
intro 30089
dne 30090
intro 30091
gen 30092
gen 30093
mp 191 30009 30094
intro 30095
spec 145 1 2830
+ 128 5
= 30098 18
= 9677 128
= 9676 127
imp 30100 30101
= 20396 8
= 20395 5
imp 30103 30104
all 30105
spec 40 128 2830
spec 30106 17 30107
spec 30102 5 30108
+ 9676 17
= 30110 1
+ 1 7861
+ 148 5
= 1 30113
= 30113 1
+ 9593 5
= 30116 1
+ 5 7878
spec 32 127 10592
+ 17 9676
= 30120 25
refl 10588
law 30122
subst 30121 128 7878 9907 30123
+ 9593 1
+ 17 143
= 30125 30126
spec 22772 127 22773
spec 30127 1 30128
subst 30117 10588 30118 30124 30129
subst 30117 30118 30112 30119 30130
= 30113 13
refl 174
law 30133
subst 30132 150 7861 17061 30134
subst 30115 30035 30112 30131 30135
subst 30114 174 30112 30136 30134
+ 7878 5
+ 9929 17
= 30139 1
+ 1 150
+ 5 148
= 30142 8
refl 30141
law 30144
subst 30143 150 7861 17061 30145
spec 9947 5 9949
subst 30140 30141 30112 30146 30147
= 30110 42
refl 30098
law 30150
subst 30149 128 7878 9907 30151
subst 30111 30138 30112 30148 30152
subst 30111 30112 174 30137 30153
subst 30111 174 18 2830 30154
mp 30099 30109 30155
mp 129 30097 30156
intro 30157
mp 147 2830 30158
intro 30159
gen 30160
mp 177 2830 30161
intro 30162
dne 30163
intro 30164
gen 30165
gen 30166
gen 30167
mp 182 30096 30168
intro 30169
= 28727 161
imp 30171 89
all 30172
imp 30173 89
= 28739 8005
imp 30175 89
all 30176
imp 30177 89
+ 3978 1592
+ 8005 30179
= 30180 161
spec 30176 30179 2830
+ 1818 64
+ 8128 30183
= 30184 7863
= 1 22666
refl 858
law 30187
subst 30186 858 142 2830 30188
subst 5335 142 858 30189 5643
* 22666 5
+ 1818 30191
+ 8128 30192
* 22666 1
= 30193 30194
= 1 9676
subst 30196 128 17 2830 9749
subst 1472 17 128 30197 6681
= 30193 1
+ 3978 2465
+ 3346 30200
+ 64 30201
* 858 128
* 22666 9676
= 1 30204
= 30204 1
+ 5 755
* 30207 7878
+ 17 591
* 30209 9929
= 30210 1
+ 64 3978
+ 3346 2465
+ 30212 30213
+ 3988 1818
+ 16507 3308
+ 30215 30216
= 30217 1
+ 3978 30213
+ 64 30219
+ 1818 30216
+ 3988 30221
= 30222 3989
+ 1818 22744
+ 16507 5736
= 30224 30225
spec 11633 3346 11634
spec 30226 2465 30227
refl 30220
law 30229
subst 30223 30219 30201 30228 30230
+ 30215 1
= 30232 29705
spec 10744 3978 10745
spec 30233 30213 30234
subst 30218 30220 30202 30231 30235
* 5 7878
* 755 7878
+ 30237 30238
* 17 9929
* 591 9929
+ 30240 30241
= 30242 1
+ 30212 30238
+ 30215 30241
= 30245 30232
= 30241 1
+ 1559 8005
+ 8027 8128
= 30249 1
+ 3346 8005
+ 16507 8128
= 30252 22744
spec 23309 127 23310
refl 30251
law 30255
subst 30253 8005 2465 30254 30256
+ 1 8128
= 30249 30258
refl 30248
law 30260
subst 30259 1559 3346 23311 30261
subst 30250 30251 30213 30257 30262
spec 17522 1 17523
spec 10177 127 30264
subst 30247 30248 30213 30263 30265
refl 30244
law 30267
subst 30246 30238 30213 30266 30268
+ 1 30241
= 30242 30270
= 30240 1
+ 59 3978
+ 69 1818
= 30274 11620
refl 30273
law 30276
subst 30275 59 64 6460 30277
spec 22878 1 22879
spec 72 127 30279
subst 30272 30273 30212 30278 30280
refl 30239
law 30282
subst 30271 30237 30212 30281 30283
subst 30243 30244 30214 30269 30284
* 30209 1
+ 70 6326
= 30286 30287
* 150 1
+ 330 59
= 30289 30290
all 30291
spec 80 5 2830
spec 30292 755 30293
spec 30288 7878 30294
subst 30211 30239 30214 30285 30295
subst 30211 30214 30202 30236 30296
* 30207 128
* 30209 9676
= 30299 30286
refl 30298
law 30301
subst 30300 128 7878 9907 30302
* 1 9676
= 30204 30304
spec 16846 5 16847
refl 30203
law 30307
subst 30305 858 30207 30306 30308
subst 30206 30298 30208 30303 30309
subst 30206 30208 30202 30297 30310
subst 30205 30203 30202 30311 30308
+ 3346 3978
+ 64 30313
+ 2465 30314
+ 16507 1818
+ 3988 30316
+ 3308 30317
= 30318 1
+ 2465 30313
+ 64 30320
+ 3308 30316
+ 3988 30322
= 30323 3989
= 30322 1
+ 2465 3978
+ 3346 30326
+ 3308 1818
+ 16507 30328
= 30329 22744
+ 1 3308
= 4034 30331
spec 15 2465 2830
spec 30332 3978 30333
refl 30327
law 30335
subst 30330 30326 30200 30334 30336
+ 3308 22744
+ 16507 4034
= 30338 30339
+ 2454 8
+ 2454 1
+ 5 30342
= 30341 30343
all 30344
spec 34 2465 2830
spec 30345 3346 30346
spec 30340 3978 30347
subst 30325 30327 30201 30337 30348
refl 30321
law 30350
subst 30324 30320 30201 30349 30351
+ 3308 3989
+ 3988 4034
= 30353 30354
spec 30345 64 30346
spec 30355 30313 30356
subst 30319 30321 30202 30352 30357
* 858 1
+ 3978 30359
+ 2465 30360
+ 3308 30192
= 30362 4034
= 30192 1
+ 64 3346
+ 3978 30365
+ 3988 16507
+ 1818 30367
= 30368 1
+ 3978 3346
+ 64 30370
+ 1818 16507
+ 3988 30372
= 30373 3989
spec 11621 3346 11622
refl 30371
law 30376
subst 30374 30370 30313 30375 30377
spec 29706 3346 29707
subst 30369 30371 30314 30378 30379
= 30192 5736
= 30191 1
* 30207 1
* 30209 5
= 30384 1
+ 59 1559
+ 69 8027
= 30387 1
+ 64 1559
+ 3988 8027
= 30390 3989
refl 30389
law 30392
subst 30391 1559 3346 23311 30393
= 30387 17493
refl 30386
law 30396
subst 30395 59 64 6460 30397
subst 30388 30389 30365 30394 30398
spec 30288 1 30294
subst 30385 30386 30365 30399 30400
= 30191 64
refl 30359
law 30403
subst 30402 858 30207 30306 30404
subst 30382 30383 30365 30401 30405
refl 30360
law 30407
subst 30381 30359 30365 30406 30408
subst 30364 30366 30314 30380 30409
refl 30361
law 30411
subst 30363 30360 30314 30410 30412
+ 1 30192
= 30193 30414
+ 8005 30360
refl 30416
law 30417
subst 30415 8005 2465 30254 30418
subst 30199 30361 30315 30413 30419
subst 30199 30315 30202 30358 30420
subst 30199 30202 30203 30312 30421
subst 30195 128 17 30198 30422
subst 30185 858 142 30190 30423
mp 30181 30182 30424
intro 30425
mp 30178 2830 30426
intro 30427
gen 30428
mp 131 2830 30429
intro 30430
dne 30431
mp 30174 2830 30432
intro 30433
gen 30434
mp 146 2830 30435
intro 30436
dne 30437
intro 30438
intro 30439
gen 30440
gen 30441
gen 30442
gen 30443
mp 173 30170 30444
intro 30445
+ 2416 1
= 30447 148
imp 30448 89
all 30449
imp 30450 89
+ 2419 1
= 30452 2416
imp 30453 89
all 30454
imp 30455 89
+ 2416 8
= 30457 148
spec 30454 8 2830
+ 2419 18
= 30460 7878
+ 22666 1
= 30460 30462
= 30460 1
+ 5 9649
+ 1 30465
+ 858 128
+ 22666 9676
= 1 30468
= 30468 1
+ 30207 7878
+ 30209 9929
= 30472 1
+ 1 9649
+ 5 30474
spec 32 9649 10592
+ 755 7878
+ 5 30477
+ 591 9929
+ 17 30479
= 30480 25
= 30479 1
+ 1 2416
+ 5 2419
= 30484 8
spec 16846 127 16847
refl 30483
law 30487
subst 30485 2416 9649 30486 30488
+ 901 8
+ 5 16973
= 30490 30491
all 30492
spec 34 755 2830
spec 30493 1 30494
spec 9619 127 30495
subst 30482 30483 30474 30489 30496
refl 30478
law 30498
subst 30481 30477 30474 30497 30499
+ 30209 1
+ 17 9617
= 30501 30502
spec 22772 755 22773
spec 30503 7878 30504
subst 30473 30478 30475 30500 30505
subst 30473 30475 30466 30476 30506
+ 30207 128
+ 30209 9676
= 30509 30501
refl 30508
law 30511
subst 30510 128 7878 9907 30512
+ 1 9676
= 30468 30514
refl 30467
law 30516
subst 30515 858 30207 30306 30517
subst 30470 30508 30471 30513 30518
subst 30470 30471 30466 30507 30519
subst 30469 30467 30466 30520 30517
+ 9649 13
+ 142 591
+ 30523 8223
= 30524 1
+ 1 30207
+ 127 30526
+ 5 30209
+ 142 30528
= 30529 1
+ 127 30207
+ 1 30531
+ 142 30209
+ 5 30533
= 30534 8
+ 142 25
= 30536 30126
spec 9917 5 9918
spec 30537 755 30538
refl 30532
law 30540
subst 30535 30531 30465 30539 30541
spec 9659 30207 23248
subst 30530 30532 30466 30542 30543
+ 755 13
+ 127 30545
+ 591 8223
+ 142 30547
= 30548 143
= 30547 1
+ 1 858
+ 5 22666
= 30552 8
refl 30551
law 30554
subst 30553 858 30207 30306 30555
spec 9619 5 30495
subst 30550 30551 30526 30556 30557
refl 30546
law 30559
subst 30549 30545 30526 30558 30560
+ 30523 1
+ 142 9617
= 30562 30563
= 17243 9914
all 30565
spec 23 127 2830
spec 30566 755 30567
spec 30564 13 30568
subst 30525 30546 30527 30561 30569
subst 30525 30527 30466 30544 30570
+ 9649 8
+ 30523 18
= 30573 30562
refl 30572
law 30575
subst 30574 8 13 10726 30576
+ 1 18
= 30460 30578
refl 30457
law 30580
subst 30579 2416 9649 30486 30581
subst 30464 30572 30522 30577 30582
subst 30464 30522 30466 30571 30583
subst 30464 30466 30467 30521 30584
subst 30463 128 17 30198 30585
subst 30461 858 142 30190 30586
mp 30458 30459 30587
intro 30588
mp 30456 2830 30589
intro 30590
gen 30591
mp 131 2830 30592
intro 30593
dne 30594
mp 30451 2830 30595
intro 30596
gen 30597
mp 146 2830 30598
intro 30599
dne 30600
intro 30601
intro 30602
gen 30603
gen 30604
gen 30605
gen 30606
mp 160 30446 30607
intro 30608
= 9657 17
spec 15604 8 2830
+ 755 18
= 30612 1
= 30612 13
= 1 20395
subst 30615 9676 127 2830 20524
subst 2502 127 9676 30616 10557
+ 1 9929
+ 20395 5
= 1 30619
= 30619 1
+ 20691 5
= 30622 1
+ 5 9904
spec 32 142 10592
+ 17 858
= 30626 25
spec 9607 1 9608
refl 9658
law 30629
subst 30627 143 9904 30628 30630
+ 20691 1
+ 17 9605
= 30632 30633
spec 22772 142 22773
spec 30634 1 30635
subst 30623 9658 30624 30631 30636
subst 30623 30624 30618 30625 30637
= 30619 13
spec 9607 5 9608
refl 9677
law 30641
subst 30639 9676 9929 30640 30642
subst 30621 9946 30618 30638 30643
subst 30620 9677 30618 30644 30642
+ 142 13
+ 755 8223
= 30647 1
+ 5 20395
= 30649 8
refl 30514
law 30651
subst 30650 9676 9929 30640 30652
spec 9620 1 9621
spec 9916 5 30654
subst 30648 30514 30618 30653 30655
= 30612 9605
refl 9657
law 30658
subst 30657 8 13 10726 30659
subst 30613 30646 30618 30656 30660
subst 30613 30618 9677 30645 30661
subst 30614 9676 127 30617 30662
subst 30613 128 17 30198 30663
mp 30610 30611 30664
intro 30665
mp 15606 2830 30666
intro 30667
gen 30668
mp 131 2830 30669
intro 30670
dne 30671
mp 22348 2830 30672
intro 30673
gen 30674
mp 131 2830 30675
intro 30676
dne 30677
intro 30678
intro 30679
gen 30680
gen 30681
gen 30682
mp 141 30609 30683
intro 30684
= 7912 1
spec 121 0 2830
= 7914 1
subst 30688 5 1 2830 7918
mp 30686 30687 30689
intro 30690
intro 30691
gen 30692
gen 30693
mp 126 30685 30694
intro 30695
= 8809 208
spec 115 51 2830
subst 1415 208 298 8828 29960
subst 8813 298 208 30699 8811
mp 30697 30698 30700
intro 30701
gen 30702
mp 118 30696 30703
intro 30704
spec 110 1 2830
mp 3 30706 10422
intro 30707
gen 30708
mp 113 30705 30709
intro 30710
= 8814 1
spec 105 0 2830
mp 30712 30713 8818
intro 30714
gen 30715
mp 108 30711 30716
intro 30717
* 1 0
= 30719 0
spec 100 0 2830
mul0 1
law 30722
mp 30720 30721 30723
intro 30724
gen 30725
mp 103 30718 30726
intro 30727
spec 95 1 2830
mp 56 30729 23376
intro 30730
gen 30731
mp 98 30728 30732
intro 30733
spec 90 51 2830
mp 53 30735 10623
intro 30736
gen 30737
mp 93 30734 30738
intro 30739
* 69 208
* 17 236
= 30741 30742
imp 84 30743
all 30744
* 59 0
* 5 30719
= 30746 30747
ind 84
* 69 0
= 30750 1
= 10383 70
= 1 10382
refl 30719
law 30754
subst 30753 30719 0 30723 30755
subst 30752 0 30719 30756 10388
subst 3243 10382 30747 30757 10389
mul0 59
law 30759
subst 30751 0 30747 30758 30760
mp 30748 30749 30761
* 739 6
= 30763 1
+ 82 69
* 739 5
+ 30766 739
= 30767 1
+ 83 69
+ 25831 739
= 30770 1
+ 59 5
* 17 30772
+ 69 17
* 127 30774
= 30775 330
= 1 29598
mulS 5 1
law 30778
refl 236
law 30780
subst 30777 236 30772 30779 30781
refl 30773
law 30783
subst 30776 30772 236 30782 30784
= 1 30775
* 127 1457
+ 25831 330
= 30787 30788
spec 23646 59 23647
spec 30789 5 30790
subst 30786 30773 30769 30791 30784
subst 30771 30773 30742 30785 30792
= 30767 25009
refl 30765
law 30795
subst 30794 82 83 2830 30796
subst 30768 30769 30742 30793 30797
mulS 69 1
law 30799
subst 30764 30765 30742 30798 30800
intro 30801
gen 30802
mp 30745 30762 30803
gen 30804
gen 30805
mp 87 30740 30806
intro 30807
* 2365 5
= 30809 1
* 1 18
* 5 2365
= 30812 1
+ 3348 64
+ 3978 3988
= 30815 1
+ 70 64
+ 163 3988
= 30818 15064
spec 66 1 2830
spec 65 5 30820
refl 30817
law 30822
subst 30819 64 59 30821 30823
= 30815 8882
spec 65 17 30820
refl 30814
law 30827
subst 30825 3348 70 30826 30828
subst 30816 30817 77 30824 30829
* 5 128
+ 3978 59
= 30831 30832
spec 73 17 10630
spec 30833 5 30834
subst 30813 30814 77 30830 30835
* 2365 1
* 1 2365
= 30837 30838
spec 66 18 2830
spec 30839 1 30840
subst 30810 30811 77 30836 30841
gen 30842
gen 30843
gen 30844
mp 81 30808 30845
intro 30846
* 17 13539
+ 69 235
= 30848 30849
imp 72 30850
all 30851
* 5 8814
+ 59 10382
= 30853 30854
ind 72
* 17 7912
= 30857 1
+ 59 0
+ 69 0
= 30860 1457
refl 30859
law 30862
subst 30861 0 10382 10389 30863
= 1 30860
add0 59
law 30866
subst 30865 30859 59 30867 30863
subst 6505 30859 30854 30864 30868
= 30857 70
refl 30853
law 30871
subst 30870 8814 1 8818 30872
subst 30858 59 30854 30869 30873
mp 30855 30856 30874
* 127 13540
= 30876 1
* 17 9
* 127 13527
= 30879 1
+ 68 17
* 127 18
+ 30882 127
= 30883 1
+ 71 17
+ 739 163
+ 30886 127
= 30887 1
+ 70 17
+ 69 30889
+ 163 127
+ 739 30891
= 30892 1655
mulS 17 1
law 30894
subst 29519 235 30889 30895 29521
refl 30890
law 30897
subst 30893 30889 235 30896 30898
+ 30886 1
+ 739 15064
= 30900 30901
+ 15358 1
+ 1686 8
= 30903 30904
all 30905
spec 23 69 2830
spec 30906 70 30907
spec 30902 17 30908
subst 30888 30890 30849 30899 30909
= 30883 7878
refl 30881
law 30912
subst 30911 68 71 2830 30913
subst 30884 30885 30849 30910 30914
mulS 17 8
law 30916
subst 30880 30881 30849 30915 30917
= 30876 330
refl 30848
law 30920
subst 30919 13539 9 29797 30921
subst 30877 30878 30849 30918 30922
intro 30923
gen 30924
mp 30852 30875 30925
gen 30926
gen 30927
mp 75 30847 30928
intro 30929
= 236 8873
imp 65 30931
all 30932
= 30719 48
ind 65
= 10382 1
subst 30936 0 48 8751 30723
mp 30934 30935 30937
= 29598 1
= 30774 1
spec 62 1 2830
spec 61 5 30941
subst 8876 8873 8875 30942 8892
= 30774 42
refl 30772
law 30945
subst 30944 59 64 2830 30946
subst 30940 8875 8873 30943 30947
subst 30939 30772 8873 30948 30779
intro 30949
gen 30950
mp 30933 30938 30951
gen 30952
mp 67 30930 30953
intro 30954
* 6 208
+ 236 208
= 30956 30957
imp 61 30958
all 30959
+ 30719 0
= 26755 30961
ind 61
= 26759 1
+ 10382 0
= 1 30965
add0 30719
law 30967
refl 30961
law 30969
subst 30966 30961 30719 30968 30970
subst 3243 30719 30961 30971 30756
subst 30964 0 30961 30972 26763
mp 30962 30963 30973
* 183 6
= 30975 1
+ 15630 183
= 30977 1
+ 60 6
+ 69 5
+ 30980 183
= 30981 1
+ 60 5
s 30983
+ 30980 17
s 30985
= 30986 1
+ 30772 1
s 30988
+ 30774 5
s 30990
= 30991 1
+ 30772 208
+ 30774 6
= 30994 10756
refl 30993
law 30996
subst 30995 30772 236 30782 30997
= 1 30994
addS 30772 1
law 31000
subst 30999 30993 30989 31001 30997
subst 30992 30993 30957 30998 31002
= 30986 208
+ 30980 1
+ 1457 5
= 31005 31006
+ 828 1
+ 1655 5
= 31008 31009
all 31010
spec 29 59 2830
spec 31011 1 31012
spec 31007 5 31013
refl 30984
law 31015
subst 31004 30983 30988 31014 31016
subst 30987 30989 30957 31003 31017
addS 60 5
law 31019
subst 30982 30984 30957 31018 31020
= 30977 29987
subst 31022 58 60 2830 26876
subst 30978 30979 30957 31021 31023
mulS 6 1
law 31025
subst 30976 26874 30957 31024 31026
intro 31027
gen 31028
mp 30960 30974 31029
gen 31030
mp 63 30955 31031
intro 31032
* 51 208
= 31034 208
imp 56 31035
all 31036
= 27251 0
ind 56
mp 31038 31039 27331
* 51 6
= 31041 1
+ 55 51
+ 557 51
= 31044 1
+ 55 0
s 31046
+ 557 0
s 31048
= 31049 1
subst 27409 55 1 2830 27411
= 31049 208
add0 55
law 31053
refl 31047
law 31055
subst 31052 31046 55 31054 31056
subst 31050 27402 208 31051 31057
addS 55 0
law 31059
subst 31045 31047 208 31058 31060
mulS 51 1
law 31062
subst 31042 31043 208 31061 31063
intro 31064
gen 31065
mp 31037 31040 31066
mp 57 31033 31067
intro 31068
= 10620 1
+ 30719 1
+ 10382 5
= 31072 1
= 31072 13
refl 31071
law 31075
subst 31074 30719 0 30723 31076
subst 31073 2 1 10422 31077
mulS 1 0
law 31079
subst 31070 31071 1 31078 31080
gen 31081
mp 54 31069 31082
intro 31083
* 0 208
= 31085 0
imp 49 31086
all 31087
= 344 0
ind 49
mp 31089 31090 29138
* 0 6
= 31092 1
+ 48 0
+ 8741 0
= 31095 1
add0 48
law 31097
subst 31096 48 0 2830 31098
mulS 0 1
law 31100
subst 31093 31094 0 31099 31101
intro 31102
gen 31103
mp 31088 31091 31104
mp 50 31084 31105
intro 31106
= 128 25
imp 31108 18111
= 143 8
imp 31110 15377
all 31111
spec 40 17 2830
spec 31112 5 31113
spec 31109 1 31114
= 150 1
spec 14 5 8810
subst 7862 13 8 31117 2830
subst 31116 42 8 31118 16778
mp 36 31115 31119
intro 31120
gen 31121
gen 31122
gen 31123
mp 47 31107 31124
intro 31125
+ 17 208
= 31127 13539
imp 31128 37
imp 38 31129
all 31130
= 7912 8814
imp 31132 119
ind 38
subst 30688 8814 1 8818 2830
subst 1702 7912 1 31135 9284
intro 31136
mp 31133 31134 31137
= 30020 9
inj 25 8
law 31140
+ 127 6
= 31142 1
subst 31143 13539 9 29797 2830
= 1 31142
addS 17 1
law 31146
refl 31127
law 31148
subst 31145 31127 30020 31147 31149
subst 30023 31127 9 31144 31150
mp 31139 31141 31151
mp 36 2830 31152
intro 31153
intro 31154
gen 31155
mp 31131 31138 31156
gen 31157
gen 31158
mp 41 31126 31159
intro 31160
+ 127 18
= 31162 1
+ 2365 5
= 31164 1
+ 17295 1
= 31166 23506
spec 22772 17 22773
spec 31167 1 31168
= 31164 13
spec 7879 5 7880
refl 19
law 31172
subst 31170 18 8223 31171 31173
subst 31165 12659 31 31169 31174
= 1 31164
+ 2365 1
= 31177 23505
spec 9679 5 9680
spec 31178 1 31179
subst 31176 19 20 31180 31173
subst 31163 19 31 31175 31181
gen 31182
gen 31183
gen 31184
mp 35 31161 31185
intro 31186
+ 17 13
+ 150 17
= 1 31189
spec 9679 1 9680
spec 22771 5 31191
refl 26
law 31193
subst 31190 26 31188 31192 31194
= 31162 128
refl 20
law 31197
subst 31196 8 13 10726 31198
subst 31163 31188 26 31195 31199
subst 31165 20 26 31200 31180
gen 31201
gen 31202
gen 31203
mp 30 31187 31204
intro 31205
+ 18 208
+ 17 13539
= 31207 31208
imp 21 31209
all 31210
+ 8 0
+ 5 8814
= 31212 31213
ind 21
+ 18 0
= 31216 1
= 1 7912
refl 8814
law 31219
subst 31218 8814 1 8818 31220
subst 13318 1 8814 31221 10425
add0 8
law 31223
subst 31217 8 31213 31222 31224
mp 31214 31215 31225
+ 2365 6
= 31227 1
s 19
s 31164
= 31230 1
s 20
s 31162
= 31233 1
+ 17 9
+ 127 13527
= 31236 128
refl 31235
law 31238
subst 31237 9 13539 29798 31239
= 1 31236
addS 17 8
law 31242
subst 31241 31235 31232 31243 31239
subst 31234 31235 31208 31240 31244
= 31230 208
refl 31229
law 31247
subst 31246 19 20 2830 31248
subst 31231 31232 31208 31245 31249
addS 18 1
law 31251
subst 31228 31229 31208 31250 31252
intro 31253
gen 31254
mp 31211 31226 31255
gen 31256
gen 31257
mp 24 31206 31258
intro 31259
= 13539 12636
imp 14 31261
all 31262
= 8814 2
ind 14
= 1 17233
refl 2
law 31267
subst 31266 2 1 10422 31268
subst 30686 1 2 31269 8818
mp 31264 31265 31270
spec 11 1 2830
spec 10 5 31272
subst 12638 12636 12581 31273 12644
subst 13549 8 13 2830 13551
subst 13538 12581 12636 31274 31275
subst 13542 9 12636 31276 29797
intro 31277
gen 31278
mp 31263 31271 31279
gen 31280
mp 16 31260 31281
intro 31282
+ 6 208
s 13539
= 31284 31285
imp 10 31286
all 31287
+ 208 0
= 31289 8815
ind 10
+ 6 0
= 31292 1
subst 29938 1 8814 31221 29960
add0 208
law 31295
subst 31293 208 8815 31294 31296
mp 31290 31291 31297
+ 183 6
= 31299 1
s 7
s 25194
= 31302 1
s 9
s 13527
= 31305 208
refl 31304
law 31307
subst 31306 9 13539 29798 31308
= 31302 208
refl 31301
law 31311
subst 31310 7 9 2830 31312
subst 31303 31304 31285 31309 31313
addS 6 1
law 31315
subst 31300 31301 31285 31314 31316
intro 31317
gen 31318
mp 31288 31298 31319
gen 31320
mp 12 31283 31321
intro 31322
+ 0 208
= 31324 208
imp 3 31325
all 31326
= 27348 0
ind 3
mp 31328 31329 27350
+ 0 6
= 31331 1
s 2
s 17233
= 31334 208
refl 31333
law 31336
subst 31335 2 1 2830 31337
addS 0 1
law 31339
subst 31332 31333 208 31338 31340
intro 31341
gen 31342
mp 31327 31330 31343
mp 4 31323 31344"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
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
noncomputable def part18 := take Peanis.Theory.pa part17.rest 9
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 9 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((n2 * n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 * n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n1)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((n2 * n3) + n5) = n4)))))))))) :=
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
