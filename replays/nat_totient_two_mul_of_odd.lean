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
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
+ 2 4
* 2 0
s 13
= 12 14
imp 15 8
all 16
imp 17 8
v n2
* 4 14
+ 20 1
= 19 21
imp 22 8
all 23
imp 24 8
imp 25 8
imp 18 26
imp 27 8
s 19
+ 29 4
v n7
* 3 31
= 30 32
imp 33 8
all 34
imp 35 8
s 0
+ 37 4
v n3
* 29 39
s 40
= 38 41
imp 42 8
all 43
imp 44 8
v n4
* 4 41
+ 47 0
= 46 48
imp 49 8
all 50
imp 51 8
imp 52 8
imp 45 53
imp 54 8
* 0 4
v n8
* 3 57
= 56 58
imp 59 8
all 60
imp 61 8
= 56 39
imp 63 8
all 64
imp 65 8
= 4 2
imp 66 67
imp 62 68
all 69
s 37
+ 71 4
s 29
* 73 39
s 74
= 72 75
imp 76 8
all 77
imp 78 8
* 4 75
+ 80 37
= 46 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 79 86
imp 87 8
imp 70 88
imp 70 8
= 38 75
imp 91 8
all 92
imp 93 8
+ 80 0
= 46 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 94 100
imp 101 8
imp 90 102
imp 103 8
imp 89 104
imp 105 8
imp 55 106
imp 36 107
all 108
all 109
s 46
+ 111 4
v n5
* 3 113
s 114
* 115 0
s 116
= 112 117
imp 118 8
all 119
imp 120 8
* 4 117
+ 122 46
= 19 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 110 131
imp 132 8
imp 133 8
imp 28 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
= 30 31
imp 143 8
all 144
imp 145 8
= 56 57
imp 147 8
all 148
imp 149 8
imp 150 68
all 151
imp 152 88
imp 152 8
imp 154 102
imp 155 8
imp 153 156
imp 157 8
imp 55 158
imp 146 159
all 160
all 161
s 39
+ 163 4
s 113
* 165 0
s 166
= 164 167
imp 168 8
all 169
imp 170 8
* 4 167
+ 172 39
= 19 173
imp 174 8
all 175
imp 176 8
imp 177 8
imp 171 178
imp 179 8
imp 180 8
imp 162 181
imp 182 8
imp 183 8
imp 28 184
imp 185 8
imp 186 8
all 187
imp 188 8
imp 189 8
all 190
imp 191 8
= 0 4
imp 192 193
imp 142 194
all 195
all 196
imp 11 197
all 198"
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
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 731 401
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 731 731
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 819 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 692 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 701 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 819 1229
imp 1230 89
imp 874 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 249 1249
imp 1250 89
imp 688 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 399 731
imp 606 1261
all 1262
imp 1263 89
imp 731 1264
imp 1265 89
imp 1266 89
imp 399 1267
imp 1268 89
imp 606 731
imp 399 1270
all 1271
imp 1272 89
imp 399 1273
imp 1274 89
imp 1275 89
imp 731 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 701 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 705 1287
all 1288
all 1289
all 1290
imp 1286 705
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 701
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 255 5
+ 142 1309
* 255 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 602 731
imp 606 1379
all 1380
imp 1381 89
imp 606 1382
imp 1383 89
imp 1384 89
imp 399 1385
imp 1386 89
imp 399 1379
all 1388
imp 1389 89
imp 606 1390
imp 1391 89
imp 1392 89
imp 731 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 757 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 874 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 688 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 444 255
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 255
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 255
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 255
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 874 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 701
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 768 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 602 1270
all 1510
imp 1511 89
imp 399 1512
imp 1513 89
imp 1514 89
imp 606 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 779 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 757 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 701 255
imp 1548 89
all 1549
imp 1550 89
= 701 142
imp 1552 89
all 1553
imp 1554 89
imp 602 606
imp 659 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 255
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 731 1598
imp 399 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 757
imp 1611 89
all 1612
imp 1613 89
imp 1614 399
imp 399 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 731 607
all 1624
imp 1614 731
imp 731 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 400 89
imp 1658 1222
imp 606 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 705 89
* 555 391
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 555
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 401
all 1677
imp 1678 421
imp 1678 89
imp 1680 435
imp 1681 89
imp 1679 1682
imp 1683 89
imp 322 1684
imp 1670 1685
all 1686
all 1687
* 391 255
s 1689
* 1690 5
s 1691
= 254 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 386 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 568
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 386 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 598 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 254 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 386 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 568
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 386 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 602 401
all 1825
= 184 506
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 401
all 1837
imp 1838 421
imp 1838 89
imp 1840 435
imp 1841 89
imp 1839 1842
imp 1843 89
imp 322 1844
imp 1830 1845
all 1846
all 1847
* 501 5
s 1849
= 254 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 386 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 401
all 1880
imp 1881 421
imp 1881 89
imp 1883 435
imp 1884 89
imp 1882 1885
imp 1886 89
imp 322 1887
imp 554 1888
all 1889
all 1890
imp 1891 587
imp 1892 89
imp 1893 89
imp 386 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 386 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 506
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 501
* 1942 5
s 1943
= 254 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 386 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 386 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 506
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 506 500
+ 2020 256
s 2021
* 2022 5
s 2023
= 254 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 386 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 444 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 386 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 386 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
= 1653 17
imp 2113 89
all 2114
imp 2115 89
imp 1658 1242
imp 399 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
imp 1167 89
all 1751
imp 2123 2124
imp 2122 2125
all 2126
all 2127
imp 1171 1286
imp 705 2129
all 2130
all 2131
all 2132
+ 127 17
= 59 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 400
imp 399 2139
all 2140
imp 2141 1179
imp 1179 2141
imp 2143 89
imp 2142 2144
imp 2145 89
all 2146
all 2147
imp 983 440
all 2149
all 2150
imp 2151 1059
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 983 568
all 2163
all 2164
imp 2165 1059
imp 2166 89
imp 2167 89
imp 386 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 506 500
= 184 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 568
all 2182
all 2183
+ 255 127
s 2185
+ 2186 1
+ 500 142
s 2188
* 2189 5
s 2190
= 2187 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 2185
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2184 2205
imp 2206 89
imp 2207 89
imp 386 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2176 2216
all 2217
all 2218
imp 2162 2219
all 2220
all 2221
* 255 391
= 184 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 519
all 2228
all 2229
* 127 142
s 2231
+ 2232 1
* 127 255
s 2234
* 2235 5
s 2236
= 2233 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 2231
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 2230 2251
imp 2252 89
imp 2253 89
imp 386 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
imp 2162 2263
all 2264
all 2265
= 1653 142
imp 2267 89
all 2268
imp 2269 89
= 1 142
imp 1658 2271
imp 602 2272
all 2273
imp 2274 89
imp 2270 2275
imp 2276 89
imp 1369 89
imp 554 519
all 2279
all 2280
imp 2281 638
imp 2282 89
imp 2283 89
imp 386 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 506 391
= 184 2293
imp 2294 89
all 2295
imp 2296 89
* 555 506
= 59 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 401
all 2303
imp 2304 421
imp 2304 89
imp 2306 435
imp 2307 89
imp 2305 2308
imp 2309 89
imp 322 2310
imp 2297 2311
all 2312
all 2313
* 500 255
s 2315
* 2316 5
s 2317
= 444 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 127
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2314 2332
imp 2333 89
imp 2334 89
imp 386 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 13 163
imp 2343 2344
imp 2292 2345
imp 2278 2346
imp 2277 2347
all 2348
all 2349
all 2350
all 2351
= 208 127
= 2233 2318
imp 2354 89
all 2355
imp 2356 89
+ 2323 2231
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 2314 2366
imp 2367 89
imp 2368 89
imp 386 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2353 2377
imp 2292 2378
imp 2278 2379
imp 2277 2380
all 2381
all 2382
all 2383
all 2384
* 0 0
+ 2386 1
= 2387 0
imp 2388 89
all 2389
imp 2390 89
* 51 51
= 371 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2391 2397
imp 2398 89
imp 201 89
imp 2400 219
all 2401
all 2402
s 748
+ 2404 1
* 6 6
= 2405 2406
imp 2407 89
all 2408
imp 2409 89
all 2410
+ 748 1
= 2412 748
imp 2413 89
all 2414
imp 2415 89
imp 2410 89
imp 2416 2417
imp 2418 89
all 2419
= 2412 17
imp 2421 89
all 2422
imp 2423 89
= 184 2406
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2424 2429
imp 2430 89
= 2412 276
imp 2432 89
all 2433
imp 2434 89
= 1080 2406
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2435 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2431 2445
all 2446
all 2447
imp 2431 89
all 2449
imp 2450 89
all 2451
= 5 51
imp 2453 89
= 1653 5
imp 2455 89
all 2456
imp 2457 89
imp 1658 1153
imp 731 2459
all 2460
imp 2461 89
imp 2458 2462
imp 2463 89
imp 2464 89
imp 202 2465
imp 2454 2466
imp 1167 2467
all 2468
all 2469
imp 201 2465
imp 2116 2471
imp 1167 2472
all 2473
all 2474
= 254 127
imp 2476 89
all 2477
imp 2478 89
s 161
+ 2480 1
= 2481 163
imp 2482 89
all 2483
imp 2484 89
imp 123 2485
imp 688 2486
imp 2479 2487
all 2488
all 2489
all 2490
all 2491
= 7 748
imp 2493 89
all 2494
imp 2495 89
imp 2458 2496
all 2497
imp 2431 249
imp 2116 2499
all 2500
all 2501
all 2499
imp 2458 2503
all 2504
imp 1153 89
imp 2506 89
imp 1658 2507
imp 2508 89
imp 2509 89
imp 731 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2465 2515
imp 2458 2516
all 2517
= 48 5
imp 2519 89
all 2520
imp 2521 89
imp 2522 206
all 2523
imp 1241 89
imp 207 2525
imp 1167 2526
all 2527
all 2528
imp 249 89
imp 2458 2530
imp 2531 89
imp 2532 89
imp 731 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2465 2538
imp 2458 2539
all 2540
* 17 17
+ 2542 1
= 2543 127
imp 2544 89
all 2545
imp 2546 89
= 2412 127
imp 2548 89
all 2549
imp 2550 89
= 444 2406
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2551 2556
imp 2557 89
imp 2558 123
imp 2547 2559
all 2560
all 2561
all 2562
all 2559
imp 731 89
imp 2564 2565
imp 2458 2566
all 2567
imp 2568 89
imp 2458 2569
imp 2570 89
imp 2464 2571
imp 2571 2464
imp 2573 89
imp 2572 2574
imp 2575 89
all 2576
imp 399 89
imp 219 2578
imp 2458 2579
all 2580
imp 2581 2122
imp 2428 2582
imp 2116 2583
all 2584
all 2585
= 1653 1652
imp 2587 89
all 2588
imp 2589 89
= 59 1652
imp 2591 89
all 2592
imp 2593 89
= 1 1652
imp 1658 2595
imp 2594 2596
all 2597
imp 2598 89
imp 2590 2599
imp 2600 89
= 1652 0
imp 2602 1153
= 371 1652
imp 2604 89
all 2605
imp 2606 89
= 7 1652
imp 2608 89
all 2609
imp 2610 89
* 1652 1
+ 2612 5
= 2613 17
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
imp 2607 2620
imp 2621 89
imp 2603 2622
imp 2623 89
imp 207 400
imp 2624 2625
all 2626
all 2627
+ 1 1
= 5 2629
imp 2630 89
all 2631
imp 2632 89
= 2612 5
imp 2634 89
all 2635
imp 2636 89
imp 2633 2637
imp 2637 2633
imp 2639 89
imp 2638 2640
imp 2641 89
all 2642
+ 17 142
+ 2644 1309
+ 17 127
+ 2646 1311
= 2645 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 1319
all 2655
all 2656
all 2657
all 2658
imp 1319 2654
all 2660
all 2661
all 2662
all 2663
+ 2134 1344
= 1343 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 1171
imp 1171 2672
imp 2674 89
imp 2673 2675
imp 2676 89
all 2677
all 2678
all 2679
+ 2646 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 201 2685
imp 1352 2686
all 2687
all 2688
all 2689
+ 5 127
= 184 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 123
imp 1352 2696
all 2697
all 2698
all 2699
imp 819 119
imp 1038 2701
imp 1352 2702
all 2703
all 2704
all 2705
+ 17 701
= 1297 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
all 2714
all 2715
* 0 5
+ 127 2717
+ 17 48
= 2718 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 119
imp 119 2726
imp 2728 89
imp 2727 2729
imp 2730 89
all 2731
all 2732
= 142 0
= 5 127
imp 2734 2735
= 371 255
imp 2737 89
all 2738
imp 2739 89
+ 1311 17
= 2741 142
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 888 2746
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2736 2750
imp 2751 89
imp 2734 1242
+ 1311 5
= 2754 127
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 1447 2759
imp 2760 89
imp 2740 2761
imp 2762 89
imp 2753 2763
imp 2764 89
* 500 5
+ 255 2766
* 500 1
+ 142 2768
= 2767 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 119
imp 119 2776
imp 2778 89
imp 2777 2779
imp 2780 89
imp 2765 2781
imp 2752 2782
all 2783
all 2784
all 2785
all 2786
all 2787
imp 1221 2735
+ 701 17
= 2790 142
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 1038 2795
imp 2796 89
imp 874 2797
imp 2798 89
imp 2789 2799
imp 2800 89
imp 1235 119
imp 2801 2802
all 2803
all 2804
all 2805
all 2806
= 1244 0
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 249 2812
imp 2813 89
imp 688 2814
imp 2815 89
imp 1424 2816
imp 2817 89
imp 2818 206
all 2819
all 2820
= 70 127
imp 2822 89
all 2823
imp 2824 89
imp 206 2825
imp 2825 206
imp 2827 89
imp 2826 2828
imp 2829 89
imp 1255 2830
all 2831
all 2832
all 2833
+ 142 69
+ 127 70
= 2835 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 1241 1222
= 1244 142
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 249 2849
imp 2850 89
imp 688 2851
imp 2852 89
imp 2844 2853
imp 2854 89
imp 2855 1242
all 2856
imp 201 2857
imp 2843 2858
all 2859
all 2860
all 2861
imp 2624 206
all 2863
imp 2633 2864
imp 2864 2633
imp 2866 89
imp 2865 2867
imp 2868 89
all 2869
imp 2633 89
imp 2624 400
all 2872
imp 2871 2873
imp 2873 2871
imp 2875 89
imp 2874 2876
imp 2877 89
all 2878
* 1652 5
+ 2880 51
= 2612 2881
imp 2882 89
all 2883
all 2884
imp 2884 89
imp 2886 89
all 2887
= 2881 2629
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
+ 2612 51
= 5 2895
imp 2896 89
all 2897
imp 2898 89
imp 2871 2899
imp 2899 2871
imp 2901 89
imp 2900 2902
imp 2903 89
all 2904
imp 2637 89
imp 2899 2906
all 2907
hyp
spec 56 1 2909
* 1652 391
= 184 2911
imp 2912 89
all 2913
imp 2914 89
* 1652 506
= 59 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 401
all 2921
imp 2922 421
imp 2922 89
imp 2924 435
imp 2925 89
imp 2923 2926
imp 2927 89
imp 322 2928
imp 2915 2929
all 2930
all 2931
* 51 127
s 2933
+ 2934 1
* 1652 255
s 2936
* 2937 5
s 2938
= 2935 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 2933
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2932 2953
imp 2954 89
imp 2955 89
imp 386 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
= 254 2939
imp 2965 89
all 2966
imp 2967 89
+ 2944 142
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2932 2977
imp 2978 89
imp 2979 89
imp 386 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
= 184 2916
imp 2989 89
all 2990
imp 2991 89
* 1652 555
= 59 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 401
all 2998
imp 2999 421
imp 2999 89
imp 3001 435
imp 3002 89
imp 3000 3003
imp 3004 89
imp 322 3005
imp 2992 3006
all 3007
all 3008
+ 256 1
* 1652 500
s 3011
* 3012 5
s 3013
= 3010 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 255
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
imp 3027 89
imp 3009 3028
imp 3029 89
imp 3030 89
imp 386 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
= 444 3014
imp 3040 89
all 3041
imp 3042 89
+ 3019 127
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3051 89
imp 3009 3052
imp 3053 89
imp 3054 89
imp 386 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 1454
imp 3039 3064
= 184 2993
imp 3066 89
all 3067
imp 3068 89
* 1652 1671
= 59 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 401
all 3075
imp 3076 421
imp 3076 89
imp 3078 435
imp 3079 89
imp 3077 3080
imp 3081 89
imp 322 3082
imp 3069 3083
all 3084
all 3085
s 2911
* 3087 5
s 3088
= 254 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 142
= 17 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
imp 3102 89
imp 3086 3103
imp 3104 89
imp 3105 89
imp 386 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
= 444 3089
imp 3115 89
all 3116
imp 3117 89
+ 3094 127
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 3086 3127
imp 3128 89
imp 3129 89
imp 386 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 119
imp 3114 3139
all 3140
* 1652 1831
= 59 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 401
all 3147
imp 3148 421
imp 3148 89
imp 3150 435
imp 3151 89
imp 3149 3152
imp 3153 89
imp 322 3154
imp 554 3155
all 3156
all 3157
imp 3158 638
imp 3159 89
imp 3160 89
imp 386 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3158 587
imp 3170 89
imp 3171 89
imp 386 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 119
imp 3169 3181
all 3182
all 3183
* 1652 17
spec 654 3185 2909
spec 3184 3185 3186
spec 3141 5 3187
spec 3065 55 3188
mp 2988 3189 2909
= 1652 1652
imp 2281 587
imp 3192 89
imp 3193 89
imp 386 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
= 2612 127
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
= 2612 142
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 1830 568
all 3213
all 3214
imp 3215 1864
imp 3216 89
imp 3217 89
imp 386 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 208 1652
= 2233 3014
imp 3228 89
all 3229
imp 3230 89
+ 3019 2231
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 3009 3240
imp 3241 89
imp 3242 89
imp 386 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3227 3251
imp 3226 3252
imp 3212 3253
imp 2601 3254
= 2612 255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
= 184 555
imp 3261 89
all 3262
imp 3263 89
imp 3264 1888
all 3265
all 3266
* 1115 5
s 3268
= 254 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 142
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3267 3283
imp 3284 89
imp 3285 89
imp 386 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 2233 3089
imp 3295 89
all 3296
imp 3297 89
+ 3094 2231
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 3086 3307
imp 3308 89
imp 3309 89
imp 386 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3227 3318
imp 3294 3319
imp 3260 3320
imp 2601 3321
all 3322
= 2233 2939
imp 3324 89
all 3325
imp 3326 89
+ 2944 2231
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
imp 2932 3336
imp 3337 89
imp 3338 89
imp 386 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3227 3347
imp 2292 3348
imp 3207 3349
imp 2601 3350
all 3351
all 3352
spec 2384 1652 2909
spec 3353 17 3354
spec 3323 1 3355
spec 3255 51 3356
mp 2601 3357 2909
= 127 2895
imp 3359 89
all 3360
imp 3361 89
spec 2907 17 2909
mp 3362 3363 2909
mp 3207 3358 3364
mp 3202 3365 2909
refl 1652
law 3367
mp 3191 3366 3368
mp 2964 3190 3369
subst 1454 55 1 2910 3370
intro 3371
intro 3372
gen 3373
gen 3374
intro 3375
gen 3376
intro 3377
spec 2904 1 2909
mp 2901 2909 2909
intro 3380
intro 3381
mp 2903 3379 3382
intro 3383
dne 3384
mp 2899 3385 2909
spec 2642 1 2909
mp 2639 2909 2909
intro 3388
intro 3389
mp 2641 3387 3390
intro 3391
dne 3392
mp 2637 3393 2909
mp 2633 3386 3394
intro 3395
intro 3396
gen 3397
mp 2908 3378 3398
intro 3399
imp 2602 206
+ 2880 1
= 3402 17
imp 3403 89
imp 2611 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 2607 3409
imp 3410 89
imp 3401 3411
imp 3412 89
imp 3413 89
all 3414
spec 1432 1 2909
spec 1431 1652 3416
= 17 2895
imp 3418 89
all 3419
imp 3420 89
imp 2602 1242
= 2613 127
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 2611 3427
imp 3428 89
imp 2607 3429
imp 3430 89
imp 3422 3431
imp 3432 89
imp 3433 89
all 3434
imp 2855 89
all 3436
imp 3437 89
spec 1259 5 2909
spec 3438 1652 3439
= 17 2881
spec 3360 5 2909
+ 3185 51
= 1 3443
= 3443 1
imp 2602 1241
+ 3185 1
= 3447 127
imp 3448 89
imp 2611 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 2607 3454
imp 3455 89
imp 3446 3456
imp 3457 89
imp 2602 1221
* 1652 127
+ 3460 1
= 3461 142
imp 3462 89
imp 2611 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 2607 3468
imp 3469 89
imp 3459 3470
imp 3471 89
imp 2602 1222
= 2613 142
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 2611 3478
imp 3479 89
imp 2607 3480
imp 3481 89
imp 3473 3482
imp 3483 89
imp 3484 3448
imp 3472 3485
= 3447 255
imp 3487 89
imp 2611 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 2607 3493
imp 3494 89
imp 3446 3495
imp 3496 89
imp 2602 2271
= 2613 255
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 2611 3503
imp 3504 89
imp 2607 3505
imp 3506 89
imp 3498 3507
imp 3508 89
= 3402 142
imp 3509 3510
imp 3497 3511
all 3512
= 1407 500
imp 3514 89
imp 1406 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 874 3520
imp 3521 89
imp 1402 3522
imp 3523 89
= 1 255
imp 1221 3525
= 1224 500
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 819 3531
imp 3532 89
imp 874 3533
imp 3534 89
imp 3526 3535
imp 3536 89
= 1207 255
imp 3537 3538
imp 3524 3539
all 3540
all 3541
spec 1477 17 2909
spec 3542 1652 3543
spec 3513 5 3544
spec 3486 1 3545
mp 3458 3546 2909
mp 3433 3547 2909
= 3443 3447
imp 3484 400
= 127 2629
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3550
imp 3555 3556
imp 3556 3555
imp 3558 89
imp 3557 3559
spec 2878 17 2909
mp 3557 2909 2909
intro 3562
intro 3563
mp 3560 3561 3564
intro 3565
dne 3566
mp 3555 3567 2909
spec 3550 1 3568
mp 3433 3569 2909
refl 1
law 3571
subst 1153 1 51 3570 3572
refl 2881
law 3574
subst 3549 51 1 3573 3575
subst 3445 3402 17 3548 3576
subst 3444 2881 17 3577 3575
mp 3441 3442 3578
intro 3579
mp 3362 2909 3580
intro 3581
gen 3582
mp 3435 3440 3583
intro 3584
dne 3585
mp 3421 2909 3586
intro 3587
gen 3588
mp 3415 3417 3589
intro 3590
dne 3591
intro 3592
mp 2900 2909 3593
= 17 2629
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
refl 5
law 3600
subst 1242 5 2895 2909 3601
spec 2893 1 2909
subst 2871 2895 5 3602 3603
mp 3599 2909 3604
intro 3605
gen 3606
mp 2898 2909 3607
intro 3608
dne 3609
intro 3610
mp 2901 3594 3611
intro 3612
gen 3613
mp 2905 3400 3614
intro 3615
spec 2887 1 2909
imp 2892 2886
imp 2886 2892
imp 3619 89
imp 3618 3620
spec 2642 2895 2909
mp 3618 2909 2909
intro 3623
intro 3624
mp 3621 3622 3625
intro 3626
dne 3627
mp 2892 3628 2909
mp 2886 3617 3629
intro 3630
gen 3631
mp 2894 3616 3632
intro 3633
= 2612 3443
imp 3635 89
spec 2884 5 2909
spec 3636 1 3637
mp 2882 3638 2909
mp 89 2909 3639
intro 3640
gen 3641
mp 2884 2909 3642
intro 3643
dne 3644
intro 3645
gen 3646
mp 2888 3634 3647
intro 3648
imp 219 89
s 3443
+ 3651 1
= 3652 3443
imp 3653 89
all 3654
imp 3655 89
spec 196 2881 2909
+ 3443 1
= 3658 3443
imp 3659 89
all 3660
imp 3661 89
+ 3460 51
s 3663
+ 3664 1
= 3665 3663
imp 3666 89
all 3667
imp 3668 89
+ 3663 1
= 3670 5
imp 3671 89
all 3672
imp 3673 89
= 3665 5
imp 3675 89
all 3676
imp 3677 89
imp 3674 3678
imp 3669 3679
* 1652 142
+ 3681 51
s 3682
+ 3683 1
= 3684 17
imp 3685 89
all 3686
imp 3687 89
= 3684 5
imp 3689 89
all 3690
imp 3691 89
imp 123 3692
imp 3688 3693
all 3694
s 2881
spec 140 3696 2909
spec 3695 2881 3697
spec 3680 2881 3698
* 1652 183
+ 3700 1
= 3701 3443
imp 3702 89
all 3703
imp 3704 89
= 3652 3700
imp 3706 89
all 3707
imp 3708 89
* 1652 276
= 3665 3710
imp 3711 89
all 3712
imp 3713 89
+ 3710 1
= 3715 5
imp 3716 89
all 3717
imp 3718 89
imp 3719 3678
imp 3714 3720
* 1652 6
spec 3695 3722 3697
spec 3721 2881 3723
= 3696 3722
= 3651 1
imp 3726 3678
spec 125 3696 2909
spec 3727 3722 3728
+ 5 5
+ 51 3730
+ 51 3731
= 1 3700
= 3700 1
+ 51 51
+ 51 5
* 3735 3736
+ 51 17
* 3735 3738
= 3739 1
+ 3736 3736
+ 3738 3738
= 3742 1
+ 5 3736
+ 51 3744
+ 17 3738
+ 51 3746
= 3747 371
+ 17 371
+ 51 25
= 3749 3750
+ 127 8
+ 5 128
= 3752 3753
all 3754
spec 34 5 2909
spec 3755 51 3756
spec 3751 5 3757
refl 3745
law 3759
subst 3748 3744 3731 3758 3760
+ 3738 1
= 3762 3750
+ 3736 1
+ 51 8
= 3764 3765
all 3766
spec 23 51 2909
spec 3767 5 3768
spec 3763 3736 3769
subst 3743 3745 3732 3761 3770
* 51 3736
+ 3772 3772
* 51 3738
+ 3774 3774
= 3775 1
+ 3736 3772
+ 3738 3774
= 3778 3762
= 3774 1
+ 2392 372
* 51 17
+ 2392 3782
= 3783 1
+ 51 372
+ 51 3782
= 3786 371
spec 56 5 2909
refl 3785
law 3789
subst 3787 372 5 3788 3790
+ 1 3782
= 3783 3792
spec 56 51 2909
refl 3781
law 3795
subst 3793 2392 51 3794 3796
subst 3784 3785 3736 3791 3797
* 51 371
+ 2392 55
= 3799 3800
* 51 8
+ 372 55
= 3802 3803
all 3804
spec 74 51 2909
spec 3805 51 3806
spec 3801 5 3807
subst 3780 3781 3736 3798 3808
refl 3777
law 3810
subst 3779 3772 3736 3809 3811
+ 1 3774
= 3775 3813
refl 3773
law 3815
subst 3814 3772 3736 3809 3816
subst 3776 3777 3741 3812 3817
* 3735 1
+ 55 55
= 3819 3820
* 3736 1
+ 55 59
= 3822 3823
all 3824
spec 80 51 2909
spec 3825 51 3826
spec 3821 3736 3827
subst 3740 3773 3741 3818 3828
subst 3740 3741 3732 3771 3829
* 3735 6
* 3735 183
= 3832 3819
= 183 1
+ 5 51
= 25 42
spec 15 5 2909
spec 3836 51 3837
+ 17 51
= 1 3839
= 3839 1
+ 5 0
s 3842
+ 17 0
s 3844
= 3845 208
add0 5
law 3847
refl 3843
law 3849
subst 3846 3842 5 3848 3850
addS 5 0
law 3852
subst 3841 3843 6 3851 3853
refl 3835
law 3855
subst 3840 3835 6 3854 3856
subst 3834 3835 3736 3838 3857
refl 3831
law 3859
subst 3833 6 3736 3858 3860
* 1 183
= 3700 3862
= 1 3735
= 3735 1
+ 51 0
s 3866
= 3867 208
add0 51
law 3869
refl 3867
law 3871
subst 3868 3866 51 3870 3872
addS 51 0
law 3874
subst 3865 3867 1652 3873 3875
refl 3735
law 3877
subst 3864 3735 1652 3876 3878
refl 3722
law 3880
subst 3863 1652 3735 3879 3881
subst 3734 3831 3737 3861 3882
subst 3734 3737 3732 3830 3883
subst 3733 3722 3732 3884 3881
+ 3731 51
+ 17 17
+ 51 3887
+ 3888 51
= 3889 1
+ 3730 51
+ 51 3891
+ 3887 51
+ 51 3893
= 3894 371
= 3893 1
+ 5 3835
+ 17 3839
= 3898 25
refl 3897
law 3900
subst 3899 3835 3736 3838 3901
+ 3887 1
+ 17 25
= 3903 3904
= 174 3752
all 3906
spec 23 5 2909
spec 3907 5 3908
spec 3905 51 3909
subst 3896 3897 3744 3902 3910
subst 3896 3744 3731 3758 3911
refl 3892
law 3913
subst 3895 3891 3731 3912 3914
+ 3888 1
+ 51 3903
= 3916 3917
spec 3767 3730 3768
spec 3918 51 3919
subst 3890 3892 3732 3915 3920
s 3731
= 1 3889
+ 3731 0
s 3924
+ 3888 0
s 3926
= 3927 208
add0 3731
law 3929
refl 3925
law 3931
subst 3928 3924 3731 3930 3932
addS 3731 0
law 3934
subst 3890 3925 3922 3933 3935
refl 3886
law 3937
subst 3923 3886 3922 3936 3938
= 3651 208
+ 1 51
= 3443 3941
= 3185 1
* 3735 5
* 3735 17
= 3945 1
+ 372 372
+ 3782 3782
= 3948 1
+ 5 372
+ 17 3782
= 3951 25
refl 3950
law 3953
subst 3952 372 5 3788 3954
= 3948 3792
refl 3947
law 3957
subst 3956 372 5 3788 3958
subst 3949 3950 3730 3955 3959
spec 3821 5 3827
subst 3946 3947 3730 3960 3961
* 1 17
= 3185 3963
refl 2880
law 3965
subst 3964 1652 3735 3879 3966
subst 3943 3944 3730 3962 3967
subst 3942 2880 3730 3968 3575
subst 3445 3891 3731 3912 3969
refl 3696
law 3971
subst 3940 2881 3731 3970 3972
subst 3726 3922 3886 3939 3973
subst 3726 3886 3732 3921 3974
subst 3726 3732 3722 3885 3975
mp 3725 3729 3976
mp 3709 3724 3977
= 3402 3443
imp 3979 89
all 3980
imp 3981 89
= 3701 2880
imp 3983 89
all 3984
imp 3985 89
= 3715 3185
imp 3987 89
all 3988
imp 3989 89
= 3447 5
imp 3991 89
all 3992
imp 3993 89
imp 3994 3719
imp 3990 3995
* 1652 253
+ 3997 1
= 3998 17
imp 3999 89
all 4000
imp 4001 89
= 3998 5
imp 4003 89
all 4004
imp 4005 89
imp 123 4006
imp 4002 4007
all 4008
spec 140 3722 2909
spec 4009 2612 4010
spec 3996 2881 4011
= 444 5
imp 4013 89
all 4014
imp 4015 89
= 3715 2880
imp 4017 89
all 4018
imp 4019 89
imp 4016 4020
imp 2590 4021
= 3447 2880
imp 4023 89
all 4024
imp 4025 89
imp 123 4026
imp 2590 4027
all 4028
= 3447 163
imp 4030 89
all 4031
imp 4032 89
imp 123 4033
imp 1657 4034
all 4035
all 4036
spec 172 1652 2909
spec 4037 1652 4038
spec 4029 6 4039
spec 4022 1 4040
spec 107 1652 2909
mp 2590 4041 4042
spec 251 1 2909
spec 250 5 4044
mp 3650 4045 2909
mp 201 4043 4046
mp 3986 4012 4047
= 2880 1
imp 4049 3994
spec 125 2612 2909
spec 4050 2881 4051
mp 2882 4052 2909
mp 3982 4048 4053
mp 3705 3978 4054
mp 3656 3699 4055
spec 107 2881 2909
mp 3662 4056 4057
mp 3656 3657 4058
mp 89 2909 4059
intro 4060
s 3185
+ 4062 1
= 4063 3185
imp 4064 89
all 4065
imp 4066 89
spec 196 2880 2909
= 3447 3185
imp 4069 89
all 4070
imp 4071 89
s 3460
+ 4073 1
= 4074 3460
imp 4075 89
all 4076
imp 4077 89
= 3461 5
imp 4079 89
all 4080
imp 4081 89
= 4074 5
imp 4083 89
all 4084
imp 4085 89
imp 4082 4086
imp 4078 4087
s 3681
+ 4089 1
= 4090 17
imp 4091 89
all 4092
imp 4093 89
= 4090 5
imp 4095 89
all 4096
imp 4097 89
imp 123 4098
imp 4094 4099
all 4100
s 2880
spec 140 4102 2909
spec 4101 2880 4103
spec 4088 2880 4104
= 3402 3185
imp 4106 89
all 4107
imp 4108 89
= 4063 2880
imp 4110 89
all 4111
imp 4112 89
= 4074 3185
imp 4114 89
all 4115
imp 4116 89
imp 3994 4086
imp 4117 4118
spec 4101 2612 4103
spec 4119 2880 4120
= 4102 2612
= 4062 1
imp 4123 4086
spec 125 4102 2909
spec 4124 2612 4125
= 1 2880
refl 2612
law 4128
subst 4127 2612 2881 2909 4129
subst 3444 2881 3731 3970 3575
s 3730
= 1 3893
+ 3730 0
s 4134
+ 3887 0
s 4136
= 4137 208
add0 3730
law 4139
refl 4135
law 4141
subst 4138 4134 3730 4140 4142
addS 3730 0
law 4144
subst 3896 4135 4132 4143 4145
refl 3891
law 4147
subst 4133 3891 4132 4146 4148
= 4062 208
refl 4102
law 4151
subst 4150 2880 3730 3968 4152
subst 4123 4132 3891 4149 4153
subst 4123 3891 3731 3912 4154
subst 4123 3731 2881 4131 4155
subst 4123 2881 2612 4130 4156
mp 4122 4126 4157
mp 4113 4121 4158
spec 4029 1 4039
spec 4028 5 4160
mp 2590 4161 4042
mp 219 4162 2909
mp 4109 4159 4163
mp 4067 4105 4164
spec 107 2880 2909
mp 4072 4165 4166
mp 4067 4068 4167
mp 89 2909 4168
intro 4169
mp 3650 4061 4170
intro 4171
dne 4172
intro 4173
gen 4174
gen 4175
mp 2885 3649 4176
intro 4177
imp 3433 2625
spec 2627 5 2909
spec 4179 1 4180
mp 2624 4181 2909
= 2612 17
imp 4183 89
all 4184
imp 4185 89
imp 3598 4186
imp 4186 3598
imp 4188 89
imp 4187 4189
spec 2642 5 2909
mp 4188 2909 2909
intro 4192
intro 4193
mp 4190 4191 4194
intro 4195
dne 4196
imp 206 4186
imp 4186 206
imp 4199 89
imp 4198 4200
imp 206 3206
imp 3206 206
imp 4203 89
imp 4202 4204
imp 4205 89
imp 3433 4206
= 70 142
imp 4208 89
all 4209
imp 4210 89
imp 206 4211
imp 4211 206
imp 4213 89
imp 4212 4214
imp 4215 89
imp 2855 4216
all 4217
spec 2833 5 2909
spec 4218 1652 4219
spec 4207 1 4220
mp 2624 4221 2909
mp 4198 2909 2909
intro 4223
intro 4224
mp 4201 4222 4225
intro 4226
dne 4227
mp 206 4228 2909
mp 4186 4197 4229
mp 3598 2909 4230
intro 4231
mp 207 4182 4232
intro 4233
gen 4234
intro 4235
mp 2874 2909 4236
imp 2624 89
all 4238
spec 1259 1 2909
spec 1258 1652 4240
= 0 51
= 371 51
imp 4243 89
all 4244
imp 4245 89
= 0 1
imp 4247 89
imp 692 4248
spec 204 0 2909
spec 4249 51 4250
spec 475 0 2909
mp 4246 4251 4252
imp 3433 400
spec 4254 1 2909
mp 2624 4255 2909
imp 3433 206
all 4257
imp 3598 4258
imp 4258 3598
imp 4260 89
imp 4259 4261
spec 2869 5 2909
mp 4259 2909 2909
intro 4264
intro 4265
mp 4262 4263 4266
intro 4267
dne 4268
mp 3598 4269 2909
spec 4257 1 4270
mp 2624 4271 2909
subst 1153 1 0 4272 3572
subst 4247 1 51 4256 4273
mp 4242 4253 4274
mp 89 2909 4275
intro 4276
gen 4277
mp 4239 4241 4278
intro 4279
dne 4280
intro 4281
intro 4282
mp 2875 4237 4283
intro 4284
gen 4285
mp 2879 4178 4286
intro 4287
+ 17 2880
+ 0 2612
= 4289 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
+ 127 69
+ 0 70
= 4298 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 1255 206
all 4307
imp 692 4308
imp 4306 4309
spec 2861 1 2909
spec 2860 0 4311
spec 4310 1652 4312
imp 2637 4297
spec 1377 1652 2909
spec 4314 1 4315
mp 2638 2909 2909
intro 4317
intro 4318
mp 2641 3387 4319
intro 4320
dne 4321
mp 2633 4322 2909
mp 2637 4316 4323
mp 4297 4313 4324
= 3735 1652
spec 2605 51 2909
subst 2595 1652 3735 3879 3368
mp 4326 4327 4328
intro 4329
mp 2607 4325 4330
intro 4331
mp 2865 2909 4332
imp 4297 2637
spec 1307 1652 2909
spec 4334 1 4335
+ 127 2880
= 4337 4290
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
+ 142 2880
+ 17 2612
= 4345 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
spec 4257 1 2909
mp 2624 4354 2909
+ 127 2612
= 4289 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
= 4337 4346
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 4363
all 4371
spec 1364 1652 2909
spec 4372 1 4373
spec 4371 5 4374
+ 142 2612
= 4289 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 3433 4383
+ 255 701
= 1297 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 2855 4392
all 4393
spec 1489 5 2909
spec 4394 1652 4395
spec 4384 1 4396
mp 2624 4397 2909
mp 4363 4375 4398
subst 4353 1 0 4355 4399
mp 4344 2909 4400
intro 4401
gen 4402
mp 4239 4241 4403
intro 4404
dne 4405
mp 4297 4336 4406
mp 2637 3393 4407
intro 4408
mp 2866 4333 4409
intro 4410
gen 4411
mp 2870 4288 4412
intro 4413
= 444 17
imp 4415 89
all 4416
imp 4417 89
imp 1406 119
imp 1497 4419
imp 1328 4420
all 4421
spec 2705 5 2909
spec 4422 1 4423
spec 2703 17 4424
+ 255 163
= 4426 1479
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 500 1344
= 1343 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
+ 500 1342
= 4442 1345
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 1352
imp 4441 4450
+ 142 2766
+ 127 2768
= 4452 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
+ 127 2766
+ 17 2768
= 4461 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 4452 4462
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4469 4476
imp 4460 4477
all 4478
all 4479
spec 1340 5 2909
spec 4480 1 4481
spec 1338 127 4482
spec 4451 17 4483
imp 1221 2271
= 1224 255
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 819 4490
imp 4491 89
imp 874 4492
imp 4493 89
imp 4485 4494
imp 4495 89
= 1353 4434
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4496 4503
imp 1241 3525
= 1244 500
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 249 4510
imp 4511 89
imp 688 4512
imp 4513 89
imp 4505 4514
imp 4515 89
+ 391 701
= 1297 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4516 4524
all 4525
spec 1489 127 2909
spec 4526 5 4527
spec 4504 1 4528
mp 2855 4529 2909
mp 4392 4484 4530
mp 4433 4531 2909
mp 1486 4425 4532
mp 2852 2909 2909
intro 4534
intro 4535
mp 2854 2909 4536
intro 4537
dne 4538
= 371 276
imp 4540 89
all 4541
imp 4542 89
= 371 253
imp 4544 89
all 4545
imp 4546 89
= 254 5
imp 4548 89
all 4549
imp 4550 89
imp 4551 692
imp 4547 4552
imp 123 692
imp 688 4554
all 4555
spec 140 51 2909
spec 4556 183 4557
spec 4553 5 4558
= 2 127
imp 4560 89
all 4561
imp 4562 89
imp 112 475
spec 190 0 2909
spec 4564 17 4565
spec 112 17 2909
mp 4563 4566 4567
mp 4543 4559 4568
mp 4418 4569 2909
mp 688 4539 4570
mp 249 2909 2909
intro 4572
intro 4573
mp 2850 4571 4574
intro 4575
dne 4576
mp 249 4533 4577
mp 4418 4578 2909
intro 4579
gen 4580
intro 4581
intro 4582
gen 4583
gen 4584
gen 4585
mp 2862 4414 4586
intro 4587
+ 142 163
= 4589 1298
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
+ 0 1344
= 1353 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 1171
spec 1307 5 2909
spec 4605 17 4606
+ 255 1342
= 4608 1345
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
+ 17 1309
= 4616 1312
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 1328 4623
all 4624
spec 1364 5 2909
spec 4625 1 4626
spec 1362 17 4627
+ 255 1344
= 1353 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 1235 4636
imp 1241 2271
= 1244 255
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 249 4643
imp 4644 89
imp 688 4645
imp 4646 89
imp 4638 4647
imp 4648 89
+ 500 701
= 1297 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4649 4657
all 4658
spec 1489 17 2909
spec 4659 5 4660
spec 4637 1 4661
mp 1255 4662 2909
mp 1486 4628 4663
subst 4615 1 0 2909 4664
mp 4596 4607 4665
intro 4666
mp 2826 2909 4667
imp 1221 206
= 1224 0
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 819 4674
imp 4675 89
imp 874 4676
imp 4677 89
imp 4669 4678
imp 4679 89
imp 4680 89
all 4681
imp 2818 89
all 4683
imp 4684 89
spec 1259 0 2909
spec 4685 5 4686
imp 1491 206
+ 1344 5
= 4689 0
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 1406 4694
imp 4695 89
imp 768 4696
imp 4697 89
imp 4688 4698
imp 4699 89
imp 4700 206
spec 2820 17 2909
spec 4701 1 4702
mp 4680 4703 2909
= 4608 4597
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 119
imp 119 4711
imp 4713 89
imp 4712 4714
= 17 142
imp 1491 4716
= 444 142
imp 4718 89
all 4719
imp 4720 89
+ 1344 127
= 4722 255
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4721 4727
imp 4728 89
imp 768 4729
imp 4730 89
imp 4717 4731
imp 4732 89
+ 500 1309
+ 0 1311
= 4734 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 1454
imp 1454 4742
imp 4744 89
imp 4743 4745
imp 4746 89
imp 4700 4747
imp 4733 4748
= 5 255
imp 2734 4750
= 2741 500
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 888 4756
imp 4757 89
imp 2740 4758
imp 4759 89
imp 4751 4760
imp 4761 89
imp 2734 206
= 2754 0
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 1447 4768
imp 4769 89
imp 2740 4770
imp 4771 89
imp 4763 4772
imp 4773 89
+ 391 2766
+ 0 2768
= 4775 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 119
imp 119 4783
imp 4785 89
imp 4784 4786
imp 4787 89
imp 4774 4788
imp 4762 4789
all 4790
= 255 0
= 5 500
imp 4792 4793
= 371 500
imp 4795 89
all 4796
imp 4797 89
+ 2768 17
= 4799 391
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 983 4804
imp 4805 89
imp 4798 4806
imp 4807 89
imp 4794 4808
imp 4809 89
imp 4792 1242
= 7 500
imp 4812 89
all 4813
imp 4814 89
+ 2768 5
= 4816 127
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4798 4823
imp 4824 89
imp 4811 4825
imp 4826 89
* 391 5
+ 506 4828
* 391 1
+ 142 4830
= 4829 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 119
imp 119 4838
imp 4840 89
imp 4839 4841
imp 4842 89
imp 4827 4843
imp 4810 4844
all 4845
all 4846
= 500 0
imp 4848 2735
= 371 391
imp 4850 89
all 4851
imp 4852 89
+ 4830 17
= 4854 142
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 554 4859
imp 4860 89
imp 4853 4861
imp 4862 89
imp 4849 4863
imp 4864 89
imp 4848 1242
= 7 391
imp 4867 89
all 4868
imp 4869 89
+ 4830 5
= 4871 127
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4853 4878
imp 4879 89
imp 4866 4880
imp 4881 89
* 506 5
+ 255 4883
* 506 1
+ 142 4885
= 4884 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 119
imp 119 4893
imp 4895 89
imp 4894 4896
imp 4897 89
imp 4882 4898
imp 4865 4899
all 4900
all 4901
all 4902
spec 2787 17 2909
spec 4903 127 4904
spec 4847 0 4905
spec 4791 5 4906
spec 4749 1 4907
mp 2801 4908 2909
mp 4680 4909 2909
mp 4712 2909 2909
intro 4911
intro 4912
mp 4715 4910 4913
intro 4914
dne 4915
= 1344 5
imp 4917 89
all 4918
imp 4919 89
= 4616 4735
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4920 4927
spec 1377 17 2909
spec 4928 127 4929
mp 1555 4930 2909
mp 4711 4916 4931
subst 1454 1 0 4704 4932
mp 1241 2909 4933
intro 4934
gen 4935
mp 4682 4687 4936
intro 4937
dne 4938
intro 4939
mp 2827 4668 4940
intro 4941
intro 4942
gen 4943
gen 4944
gen 4945
mp 2834 4588 4946
intro 4947
= 0 0
imp 1241 4949
+ 70 0
= 4951 0
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 688 4956
imp 4957 89
imp 688 4958
imp 4959 89
imp 4950 4960
imp 4961 89
= 2790 0
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 1038 4967
imp 4968 89
imp 874 4969
imp 4970 89
imp 1402 4971
imp 4972 89
imp 4680 119
imp 4973 4974
imp 1491 1241
= 1498 0
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 1497 4981
imp 4982 89
imp 768 4983
imp 4984 89
imp 4976 4985
imp 4986 89
imp 4700 119
imp 4987 4988
all 4989
all 4975
all 4991
spec 2806 0 2909
spec 4992 5 4993
spec 4990 1 4994
spec 4975 0 4995
mp 2818 4996 2909
refl 0
law 4998
intro 4999
mp 4950 2909 5000
mp 688 2909 2909
* 5 0
+ 5003 0
= 5004 0
spec 4953 0 2909
* 17 0
+ 5007 0
= 5008 1
+ 0 0
add0 0
law 5011
+ 1 0
= 5008 5013
mul0 5
law 5015
refl 5004
law 5017
subst 5014 5003 0 5016 5018
subst 5009 5010 0 5012 5019
mp 5005 5006 5020
intro 5021
mp 4955 5002 5022
intro 5023
intro 5024
mp 4959 5001 5025
intro 5026
mp 4962 4997 5027
intro 5028
gen 5029
gen 5030
mp 2821 4948 5031
intro 5032
imp 4721 2792
imp 5034 89
= 1498 255
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 1497 5040
imp 5041 89
= 127 17
imp 1437 5037
imp 5044 89
imp 5043 89
imp 119 5046
= 254 255
imp 5048 89
all 5049
imp 5050 89
+ 1342 127
= 5052 255
imp 5053 89
imp 5051 5054
imp 5055 89
= 3010 500
imp 5057 89
all 5058
imp 5059 89
* 255 17
+ 5061 142
= 5062 500
imp 5063 89
imp 5060 5064
imp 5065 89
+ 1309 1
= 5067 500
imp 5068 89
imp 4815 5069
imp 5070 89
= 142 1
imp 5072 89
imp 37 5073
imp 5074 89
imp 5071 5075
imp 5066 5076
+ 501 1
= 5078 391
imp 5079 89
all 5080
imp 5081 89
* 500 127
+ 5083 255
= 5084 391
imp 5085 89
imp 5082 5086
imp 5087 89
+ 2766 1
= 5089 391
imp 5090 89
imp 4870 5091
imp 5092 89
= 255 1
imp 5094 89
imp 1453 5095
imp 5096 89
imp 5093 5097
imp 5088 5098
all 5099
= 444 506
imp 5101 89
all 5102
imp 5103 89
* 391 142
+ 5105 17
= 5106 506
imp 5107 89
imp 5104 5108
imp 5109 89
= 7 506
imp 5111 89
all 5112
imp 5113 89
+ 4828 1
= 5115 506
imp 5116 89
imp 5114 5117
imp 5118 89
= 142 5
imp 5120 1455
imp 5121 89
imp 5119 5122
imp 5110 5123
all 5124
all 5125
= 444 555
imp 5127 89
all 5128
imp 5129 89
* 506 127
+ 5131 17
= 5132 555
imp 5133 89
imp 5130 5134
imp 5135 89
= 7 555
imp 5137 89
all 5138
imp 5139 89
+ 4883 1
= 5141 555
imp 5142 89
imp 5140 5143
imp 5144 89
imp 5145 1457
imp 5136 5146
all 5147
all 5148
all 5149
= 1439 1671
imp 5151 89
imp 1437 5152
imp 5153 89
= 1448 1671
imp 5155 89
imp 1447 5156
imp 5157 89
imp 5158 1457
imp 5154 5159
all 5160
all 5161
all 5162
all 5163
spec 1464 255 2909
spec 5164 142 5165
spec 5150 5 5166
spec 5126 127 5167
spec 5100 1 5168
spec 5077 17 5169
mp 5056 5170 2909
mp 5045 5171 2909
mp 5043 2909 2909
intro 5173
intro 5174
mp 5047 5172 5175
intro 5176
dne 5177
intro 5178
mp 1437 2909 2909
mp 5036 5180 2909
intro 5181
mp 5045 5179 5182
mp 5043 2909 5183
intro 5184
gen 5185
mp 5038 2909 5186
intro 5187
dne 5188
intro 5189
mp 5039 2909 2909
intro 5191
intro 5192
mp 5041 2909 5193
intro 5194
dne 5195
mp 5039 5190 5196
intro 5197
mp 1497 2909 2909
intro 5199
intro 5200
mp 5041 2909 5201
intro 5202
dne 5203
mp 1497 5198 5204
intro 5205
= 5 142
imp 1491 5207
imp 768 5042
imp 5209 89
imp 5208 5210
mp 5209 2909 2909
intro 5212
intro 5213
mp 5211 2909 5214
intro 5215
dne 5216
= 0 127
imp 5218 89
= 2 142
imp 5220 89
all 5221
imp 5222 89
imp 4248 692
imp 112 5224
spec 225 0 2909
spec 5225 127 5226
spec 112 127 2909
mp 5223 5227 5228
subst 206 0 127 2909 4999
mp 1491 2909 5230
intro 5231
mp 5219 5229 5232
mp 768 5217 5233
mp 5042 5206 5234
intro 5235
mp 4721 2909 2909
mp 2791 5237 2909
intro 5238
mp 5035 5236 5239
mp 37 2909 5240
intro 5241
gen 5242
mp 2793 2909 5243
intro 5244
dne 5245
intro 5246
mp 2794 2909 2909
intro 5248
intro 5249
mp 2796 2909 5250
intro 5251
dne 5252
mp 2794 5247 5253
intro 5254
mp 1038 2909 2909
intro 5256
intro 5257
mp 2796 2909 5258
intro 5259
dne 5260
mp 1038 5255 5261
intro 5262
mp 2798 2909 2909
intro 5264
intro 5265
mp 2800 2909 5266
intro 5267
dne 5268
= 0 17
imp 5270 89
spec 5225 17 5226
mp 4563 5272 4567
subst 206 0 17 2909 4999
mp 1221 2909 5274
intro 5275
mp 5271 5273 5276
mp 874 5269 5277
mp 2797 5263 5278
mp 119 2909 5279
intro 5280
mp 1223 2909 2909
intro 5282
intro 5283
mp 1234 2909 5284
intro 5285
dne 5286
mp 1221 5287 2909
subst 1153 1 127 5288 3572
mp 2789 2909 2909
intro 5290
intro 5291
mp 2800 2909 5292
intro 5293
dne 5294
mp 1221 5295 2909
subst 1454 127 1 5289 5296
mp 119 2909 5297
intro 5298
mp 1542 5281 5299
intro 5300
dne 5301
intro 5302
intro 5303
gen 5304
gen 5305
gen 5306
gen 5307
mp 2807 5033 5308
intro 5309
imp 2734 89
+ 142 4828
+ 17 4830
= 5312 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
= 444 500
imp 5321 89
all 5322
imp 5323 89
imp 4815 1454
imp 5324 5325
imp 5320 5326
+ 127 4883
+ 17 4885
= 5328 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 4870 119
imp 554 5337
imp 5336 5338
all 5339
spec 2705 142 2909
spec 5340 5 5341
spec 5327 1 5342
= 2767 4462
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
+ 255 2768
= 4461 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
+ 500 4830
= 5312 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
+ 500 4828
= 5367 5313
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 5320
imp 5366 5375
+ 127 4885
= 4884 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 4884 5329
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5336 5391
imp 5384 5392
all 5393
* 555 5
+ 142 5395
* 555 1
+ 127 5397
= 5396 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
+ 127 5395
+ 17 5397
= 5406 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 5396 5407
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5414 5421
imp 5405 5422
all 5423
all 5424
spec 1340 142 2909
spec 5425 5 5426
spec 5394 127 5427
spec 5376 1 5428
imp 4792 2271
= 4816 255
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 4815 5435
imp 5436 89
imp 4798 5437
imp 5438 89
imp 5430 5439
imp 5440 89
+ 17 4828
= 5442 5359
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5441 5449
spec 4526 142 4527
spec 5450 5 5451
mp 2752 5452 2909
mp 5358 5429 5453
+ 255 4830
= 5367 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
+ 255 4828
= 5463 5313
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 5374
imp 5462 5471
+ 391 4883
= 5473 5377
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
= 5473 5329
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5336 5487
imp 5480 5488
all 5489
spec 5425 127 5426
spec 5490 17 5491
spec 5472 1 5492
mp 2776 5493 2909
+ 17 2766
= 5495 2769
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
+ 127 4828
= 5503 5313
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
+ 127 4830
= 5442 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5510 5518
+ 17 4883
= 5520 5377
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5336 5527
all 5528
spec 1364 142 2909
spec 5529 1 5530
spec 5519 17 5531
imp 4792 1222
= 4816 142
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 4815 5538
imp 5539 89
imp 4798 5540
imp 5541 89
imp 5533 5542
imp 5543 89
= 5442 5455
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5544 5551
spec 4659 142 4660
spec 5552 1 5553
mp 2765 5554 2909
mp 5502 5532 5555
mp 4476 5494 5556
mp 5350 5454 5557
mp 4469 5343 5558
mp 2749 2909 2909
intro 5560
intro 5561
mp 2751 2909 5562
intro 5563
dne 5564
= 0 142
imp 5566 89
= 2 255
imp 5568 89
all 5569
imp 5570 89
spec 5225 142 5226
spec 112 142 2909
mp 5571 5572 5573
subst 206 0 142 2909 4999
mp 2734 2909 5575
intro 5576
mp 5567 5574 5577
mp 2740 5565 5578
mp 888 2909 2909
intro 5580
intro 5581
mp 2747 5579 5582
intro 5583
dne 5584
mp 888 5559 5585
mp 2762 2909 2909
intro 5587
intro 5588
mp 2764 2909 5589
intro 5590
dne 5591
mp 2740 5592 5578
mp 1447 2909 2909
intro 5594
intro 5595
mp 2760 5593 5596
intro 5597
dne 5598
mp 1447 5586 5599
mp 119 2909 5600
intro 5601
mp 2753 2909 2909
intro 5603
intro 5604
mp 2764 2909 5605
intro 5606
dne 5607
mp 2734 5608 2909
subst 1153 1 17 5609 3572
+ 255 2717
+ 142 48
= 5611 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 5043
imp 5043 5619
imp 5621 89
imp 5620 5622
+ 500 2717
= 5624 2719
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 5072
imp 5072 5631
imp 5633 89
imp 5632 5634
imp 5635 89
spec 2732 127 2909
spec 5636 17 5637
mp 5620 2909 2909
intro 5639
intro 5640
mp 5623 5638 5641
intro 5642
dne 5643
+ 500 69
+ 255 70
= 5645 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
subst 5653 142 0 2909 2909
mp 5619 5644 5654
subst 5072 17 1 5610 5655
mp 2736 2909 2909
intro 5657
intro 5658
mp 2751 2909 5659
intro 5660
dne 5661
mp 2734 5662 2909
subst 1454 127 1 5656 5663
mp 119 2909 5664
intro 5665
mp 5311 5602 5666
intro 5667
dne 5668
intro 5669
mp 2777 2909 5670
= 4461 2769
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
= 2767 4453
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
= 5367 4831
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5320 5374
imp 5692 5693
spec 5490 5 5491
spec 5694 17 5695
= 5442 4831
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5320 5703
spec 5529 5 5530
spec 5704 127 5705
mp 5358 5706 5453
mp 5685 5696 5707
subst 1242 5 1 2909 3601
subst 5551 1 5 5709 5555
mp 5678 5708 5710
intro 5711
mp 2778 5671 5712
intro 5713
intro 5714
intro 5715
gen 5716
gen 5717
gen 5718
gen 5719
gen 5720
mp 2788 5310 5721
intro 5722
* 0 17
+ 142 5724
= 5725 1
= 2718 1
add0 17
law 5728
= 2718 128
spec 49 1 2909
refl 2719
law 5732
subst 5730 48 0 5731 5733
subst 5727 3844 17 5729 5734
subst 5726 2719 17 5735 2909
= 1 5725
+ 127 0
add0 127
law 5739
= 5725 143
spec 49 5 2909
refl 2718
law 5743
subst 5741 2717 0 5742 5744
subst 5726 5738 127 5740 5745
subst 5737 2718 127 5746 5744
subst 5072 2718 17 5736 5747
mp 5043 2909 5748
intro 5749
gen 5750
mp 2722 2909 5751
intro 5752
dne 5753
mp 37 2909 5754
intro 5755
gen 5756
mp 2725 2909 5757
intro 5758
dne 5759
intro 5760
mp 2727 2909 5761
+ 142 2717
= 5763 2719
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
+ 17 2717
= 5771 2719
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
spec 2715 0 2909
spec 5778 5 5779
subst 5770 5 1 2909 5780
intro 5781
mp 2728 5762 5782
intro 5783
gen 5784
gen 5785
mp 2733 5723 5786
intro 5787
+ 5 5007
+ 5 70
= 5789 5790
imp 5791 89
all 5792
imp 5793 89
spec 2712 0 2909
+ 1 5003
= 5796 5796
spec 5792 0 2909
refl 5796
law 5799
mp 5797 5798 5800
intro 5801
mp 5794 5795 5802
intro 5803
gen 5804
gen 5805
mp 2716 5788 5806
intro 5807
imp 727 1454
imp 136 5809
spec 229 5 2909
spec 5810 1 5811
+ 5 142
= 444 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 136
imp 1335 5818
+ 5 255
= 184 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 123
imp 4469 5825
all 5826
spec 2699 17 2909
spec 5827 5 5828
spec 5819 1 5829
mp 1352 5830 2909
= 128 2691
imp 5832 89
all 5833
imp 5834 89
imp 936 4016
imp 4721 5836
= 254 17
imp 5838 89
all 5839
imp 5840 89
imp 123 4551
imp 5841 5842
all 5843
spec 140 6 2909
spec 5844 17 5845
spec 5837 42 5846
mp 1038 5847 2909
spec 5833 1 2909
+ 1 127
= 128 5850
spec 15 17 2909
spec 5851 1 5852
mp 3836 5849 5853
intro 5854
mp 5835 5848 5855
mp 2695 5831 5856
mp 123 5812 5857
= 7 2646
imp 5859 89
all 5860
imp 5861 89
= 184 5813
imp 5863 89
all 5864
imp 5865 89
imp 5866 123
imp 1328 5867
spec 5827 1 5828
spec 5868 5 5869
+ 142 1311
= 4616 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 1335 5878
= 5495 4453
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 4469 5886
all 5887
spec 1364 17 2909
spec 5888 5 5889
spec 5879 1 5890
mp 1352 5891 2909
mp 1361 5870 5892
= 128 2646
imp 5894 89
all 5895
imp 5896 89
imp 936 201
imp 1497 5898
+ 5 17
imp 123 4016
imp 4418 5901
all 5902
spec 140 208 2909
spec 5903 17 5904
spec 5899 5900 5905
mp 819 5906 2909
= 18 5900
spec 5895 5 2909
spec 5851 5 5852
mp 5908 5909 5910
intro 5911
mp 5897 5907 5912
mp 5862 5893 5913
mp 219 5858 5914
intro 5915
intro 5916
intro 5917
gen 5918
gen 5919
gen 5920
mp 2706 5808 5921
intro 5922
= 184 17
imp 5924 89
all 5925
imp 5926 89
spec 196 5 2909
+ 2691 1
= 5929 17
imp 5930 89
all 5931
imp 5932 89
= 444 2644
imp 5934 89
all 5935
imp 5936 89
+ 2644 1
= 5938 5
imp 5939 89
all 5940
imp 5941 89
imp 5942 4016
imp 5937 5943
spec 5844 42 5845
spec 5944 5 5945
mp 2695 5946 2909
imp 201 5942
imp 1328 5948
+ 17 255
+ 5950 1
= 5951 5
imp 5952 89
all 5953
imp 5954 89
imp 201 5955
imp 4469 5956
all 5957
spec 2689 17 2909
spec 5958 1 5959
spec 5949 5 5960
mp 1361 5961 5892
imp 735 819
spec 251 5 2909
spec 5963 1 5964
mp 215 5965 2909
mp 249 5962 5966
mp 5933 5947 5967
mp 5927 5928 5968
intro 5969
dne 5970
intro 5971
intro 5972
gen 5973
gen 5974
gen 5975
mp 2700 5923 5976
intro 5977
= 25 183
imp 5979 89
all 5980
imp 5981 89
= 128 276
imp 5983 89
all 5984
imp 5985 89
imp 4016 136
imp 5986 5987
= 143 17
imp 5989 89
all 5990
imp 5991 89
imp 123 936
imp 5992 5993
all 5994
spec 140 5 2909
spec 5995 6 5996
spec 5988 1 5997
spec 117 5 2909
mp 5982 5998 5999
mp 201 6000 2909
+ 127 142
+ 6002 1
= 6003 17
imp 6004 89
all 6005
imp 6006 89
= 174 17
imp 6008 89
all 6009
imp 6010 89
= 6003 150
imp 6012 89
all 6013
imp 6014 89
+ 142 255
+ 6016 1
= 6017 148
imp 6018 89
all 6019
imp 6020 89
= 149 5
imp 6022 89
all 6023
imp 6024 89
= 6017 5
imp 6026 89
all 6027
imp 6028 89
imp 6025 6029
imp 6021 6030
+ 255 500
+ 6032 1
= 6033 17
imp 6034 89
all 6035
imp 6036 89
= 6033 5
imp 6038 89
all 6039
imp 6040 89
imp 123 6041
imp 6037 6042
all 6043
spec 140 2646 2909
spec 6044 25 6045
spec 6031 5 6046
= 128 127
imp 6048 89
all 6049
imp 6050 89
= 143 142
imp 6052 89
all 6053
imp 6054 89
+ 255 1
= 6056 5
imp 6057 89
all 6058
imp 6059 89
+ 142 5
= 6017 6061
imp 6062 89
all 6063
imp 6064 89
imp 6060 6065
imp 6055 6066
= 6056 255
imp 6068 89
all 6069
imp 6070 89
+ 255 17
+ 6072 1
= 6073 856
imp 6074 89
all 6075
imp 6076 89
imp 123 6077
imp 6071 6078
all 6079
+ 500 1
= 6081 127
imp 6082 89
all 6083
imp 6084 89
+ 500 17
+ 6086 1
= 6087 150
imp 6088 89
all 6089
imp 6090 89
imp 123 6091
imp 6085 6092
all 6093
all 6094
spec 159 17 2909
spec 6095 17 6096
spec 6080 127 6097
spec 6067 1 6098
spec 107 17 2909
mp 6051 6099 6100
= 1311 5
imp 6102 89
all 6103
imp 6104 89
imp 207 6060
imp 6105 6106
spec 2009 127 2909
spec 6107 1 6108
+ 148 1311
= 1310 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 4920
imp 4920 6117
imp 6119 89
imp 6118 6120
+ 6072 2768
= 2767 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 6105
imp 6105 6129
imp 6131 89
imp 6130 6132
imp 6133 89
+ 2134 4830
= 5503 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
= 2768 5
imp 6143 89
all 6144
imp 6145 89
imp 6142 6146
imp 6146 6142
imp 6148 89
imp 6147 6149
imp 6150 89
all 6151
spec 2679 127 2909
spec 6152 17 6153
spec 6134 1 6154
mp 6118 2909 2909
intro 6156
intro 6157
mp 6121 6155 6158
intro 6159
dne 6160
= 1 150
refl 25
law 6163
subst 6162 25 5 2909 6164
subst 5350 5 25 6165 2909
mp 6117 6161 6166
mp 4920 6109 6167
mp 207 6168 2909
mp 936 6101 6169
mp 6015 6047 6170
= 150 1
imp 6172 6025
spec 125 25 2909
spec 6173 5 6174
mp 120 6175 2909
mp 6011 6171 6176
intro 6177
= 127 1
imp 6179 89
imp 4551 6180
spec 204 17 2909
spec 6181 5 6182
mp 4418 6183 2909
= 5738 1
= 5738 128
subst 1153 1 0 2909 3572
refl 3844
law 6188
subst 6186 0 1 6187 6189
subst 6185 25 5 2909 6190
= 1 5738
subst 6192 3844 17 5729 6189
subst 6179 3844 5 6191 6193
mp 37 6184 6194
intro 6195
mp 207 6178 6196
mp 6007 2909 6197
intro 6198
gen 6199
mp 122 6001 6200
intro 6201
dne 6202
intro 6203
intro 6204
gen 6205
gen 6206
gen 6207
mp 2690 5978 6208
intro 6209
imp 4927 4920
spec 1307 17 2909
spec 6211 1 6212
+ 2134 1342
+ 5738 1344
= 6214 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
+ 2646 1309
+ 3844 1311
= 6223 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
= 1320 4735
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6231 6238
+ 2644 2766
+ 2646 2768
= 6240 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 4460
all 6249
+ 2644 4828
+ 2646 4830
= 6251 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
= 5312 5511
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6259 6266
all 6267
all 6268
spec 2658 17 2909
spec 6269 1 6270
spec 6250 0 6271
spec 6239 5 6272
+ 1721 1309
= 6274 1321
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
= 1 3844
refl 3842
law 6283
subst 6282 3842 5 3848 6284
refl 8
law 6286
spec 5879 8 5890
mp 2672 6288 2909
subst 5878 8 8 6287 6289
subst 6281 5 3842 6285 6290
mp 6222 6273 6291
mp 4604 6213 6292
intro 6293
mp 2673 2909 6294
= 6214 1354
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
+ 1721 1311
= 4616 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6281 6310
spec 5888 8 5889
spec 6311 5 6312
+ 142 0
+ 6314 1311
= 4616 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6238 6231
imp 4460 6248
all 6324
imp 6266 6259
all 6326
all 6327
spec 2663 17 2909
spec 6328 1 6329
spec 6325 0 6330
spec 6323 5 6331
spec 4928 1 4929
mp 1171 6333 2909
mp 4604 6332 6334
subst 6322 8 8 6287 6335
subst 6281 3842 5 3848 6336
mp 6302 6313 6337
intro 6338
mp 2674 6295 6339
intro 6340
gen 6341
gen 6342
gen 6343
mp 2680 6210 6344
intro 6345
+ 127 255
+ 6347 2766
+ 6002 2768
= 6348 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
+ 142 500
+ 6357 4828
+ 6016 4830
= 6358 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
* 500 17
+ 6347 6367
= 6368 6349
imp 6369 89
all 6370
imp 6371 89
spec 6364 5 2909
spec 6370 1 2909
= 6368 1
+ 17 1310
+ 255 6367
+ 127 6377
= 6378 1
+ 17 1312
+ 127 4452
= 6381 1
* 1 255
+ 6383 2646
+ 6002 2766
= 1 6385
= 6385 1
+ 2646 6383
* 5 500
+ 6002 6389
= 6390 1
+ 6383 127
+ 17 6392
+ 6389 1
+ 127 6394
+ 6389 128
= 6395 6396
+ 142 8
+ 5 143
= 6398 6399
all 6400
spec 34 17 2909
spec 6401 6383 6402
spec 6397 127 6403
+ 127 6383
+ 17 6405
+ 142 6389
+ 127 6407
= 6408 128
+ 1 142
= 143 6410
spec 15 127 2909
spec 6411 6383 6412
refl 6406
law 6414
subst 6409 6405 6392 6413 6415
+ 127 143
= 6003 6417
+ 6061 1
= 6419 6398
all 6420
spec 23 17 2909
spec 6421 127 6422
spec 6418 6383 6423
subst 6391 6406 6393 6416 6424
subst 6391 6393 6384 6404 6425
= 6385 6003
* 1 500
= 2768 6428
spec 66 255 2909
spec 6429 1 6430
refl 2647
law 6432
subst 6427 1311 6383 6431 6433
subst 6387 6388 6384 6426 6434
subst 6386 2647 6384 6435 6433
= 6381 128
= 4452 1
= 4452 143
refl 1312
law 6440
subst 6439 1311 6383 6431 6441
subst 6438 6405 6392 6413 6442
refl 6380
law 6444
subst 6437 1312 6392 6443 6445
subst 6382 6393 6384 6404 6446
subst 6382 6384 2647 6436 6447
= 6378 128
refl 6376
law 6450
subst 6449 1310 1312 2909 6451
subst 6379 6380 2647 6448 6452
* 5 255
+ 6454 2644
= 1 6378
+ 6454 142
+ 17 6457
* 17 500
+ 6459 1
+ 127 6460
+ 6459 128
= 6461 6462
spec 6401 6454 6402
spec 6463 142 6464
= 6377 1
+ 142 6454
+ 1 255
= 6056 6468
spec 15 142 2909
spec 6469 6454 6470
= 6377 6056
spec 6429 5 6430
refl 1310
law 6474
subst 6472 1309 6454 6473 6475
subst 6466 6467 6457 6471 6476
subst 6449 1310 6457 6477 6451
subst 6379 6458 6455 6465 6478
subst 6456 6376 6455 6479 6451
+ 2644 6454
+ 6347 6459
= 6482 1
+ 17 6467
+ 255 6459
+ 127 6485
= 6486 128
refl 6484
law 6488
subst 6487 6467 6457 6471 6489
+ 6347 1
+ 127 6056
= 6491 6492
spec 6421 142 6422
spec 6493 6454 6494
subst 6483 6484 6458 6490 6495
subst 6483 6458 6455 6465 6496
= 6368 6491
refl 2645
law 6499
subst 6498 1309 6454 6473 6500
subst 6375 6481 6455 6497 6501
subst 6375 6455 6376 6480 6502
subst 6375 6376 2647 6453 6503
mp 2648 6374 6504
intro 6505
mp 6372 6373 6506
intro 6507
mp 6366 2909 6508
intro 6509
gen 6510
mp 1315 2909 6511
intro 6512
dne 6513
mp 6356 2909 6514
intro 6515
gen 6516
mp 1318 2909 6517
intro 6518
dne 6519
intro 6520
gen 6521
gen 6522
gen 6523
gen 6524
mp 2664 6346 6525
intro 6526
= 6377 2769
imp 6528 89
all 6529
imp 6530 89
spec 5460 5 2909
spec 6529 1 2909
= 6376 6380
+ 1 6377
+ 1 4452
= 6535 6536
= 6377 4452
imp 6537 6538
* 391 127
+ 500 6540
+ 1 6541
= 6542 13
= 6541 5
imp 6543 6544
all 6545
spec 46 1310 2909
spec 6546 1312 6547
spec 6539 17 6548
= 1 6381
subst 6550 6380 6384 6447 6445
subst 6387 6384 6380 6551 6435
subst 6375 2647 6380 6552 2909
= 1 6368
subst 6554 2645 6455 6502 6500
subst 6379 6455 2645 6555 6479
subst 6379 2645 6380 6553 6556
mp 6534 6549 6557
mp 1313 6533 6558
intro 6559
mp 6531 6532 6560
intro 6561
mp 5462 2909 6562
intro 6563
gen 6564
mp 2650 2909 6565
intro 6566
dne 6567
mp 2776 2909 6568
intro 6569
gen 6570
mp 2653 2909 6571
intro 6572
dne 6573
intro 6574
gen 6575
gen 6576
gen 6577
gen 6578
mp 2659 6527 6579
intro 6580
spec 4184 1 2909
subst 1242 5 2629 2909 3601
= 3944 1
= 3947 1
+ 1 55
= 3950 8
refl 6586
law 6588
subst 6587 55 1 2910 6589
+ 1 372
= 3947 6591
refl 3820
law 6593
subst 6592 55 1 2910 6594
subst 6585 6586 2629 6590 6595
spec 3821 1 3827
subst 6584 3820 2629 6596 6597
= 2880 64
subst 6599 1652 3735 3879 4129
subst 4049 3819 2629 6598 6600
subst 4049 2629 5 6583 6601
mp 2634 6582 6602
intro 6603
mp 4186 2909 6604
intro 6605
gen 6606
mp 2632 2909 6607
intro 6608
dne 6609
intro 6610
mp 2638 2909 6611
spec 3596 1 2909
subst 4127 2612 5 2909 4129
subst 1454 2612 2629 6601 6614
mp 2630 6613 6615
intro 6616
mp 3598 2909 6617
intro 6618
gen 6619
mp 2636 2909 6620
intro 6621
dne 6622
intro 6623
mp 2639 6612 6624
intro 6625
gen 6626
mp 2643 6581 6627
intro 6628
= 8 51
imp 6630 89
all 6631
imp 6632 89
spec 229 1 2909
spec 228 51 6634
spec 715 1 2909
spec 714 51 6636
mp 2621 2909 2909
intro 6638
intro 6639
mp 2623 2909 6640
intro 6641
dne 6642
spec 475 51 2909
mp 2607 6643 6644
mp 2611 2909 2909
intro 6646
intro 6647
mp 2619 6645 6648
intro 6649
dne 6650
mp 2611 6637 6651
mp 6633 6635 6652
spec 5225 1 5226
spec 112 1 2909
mp 112 6654 6655
subst 206 0 1 2909 4999
mp 206 2909 6657
intro 6658
mp 4248 6656 6659
mp 692 6653 6660
intro 6661
intro 6662
gen 6663
gen 6664
mp 2628 6629 6665
intro 6666
imp 2594 89
imp 6633 6668
imp 2458 6669
all 6670
s 1652
+ 6672 1
* 1652 1652
= 6673 6674
imp 6675 89
all 6676
imp 6677 89
= 6673 2406
imp 6679 89
all 6680
imp 6681 89
imp 219 6668
imp 2458 6683
all 6684
imp 6685 2601
imp 6682 6686
imp 2590 6687
spec 2585 1652 2909
spec 6688 51 6689
+ 1652 0
= 6691 1652
spec 2588 0 2909
= 6691 1
+ 3735 0
add0 3735
law 6696
= 6691 5013
refl 6691
law 6699
subst 6698 1652 3735 3879 6700
subst 6694 6695 3735 6697 6701
subst 6694 3735 1652 4328 6702
mp 6692 6693 6703
intro 6704
mp 2590 6690 6705
+ 6672 51
= 6707 6674
spec 6676 51 2909
= 6707 1
+ 51 3735
+ 51 6711
= 1 6674
= 6674 1
* 3735 3735
= 6715 1
+ 3735 3735
+ 3735 1
+ 51 371
= 6718 6719
spec 3767 51 3768
spec 6720 3735 6721
* 51 3735
+ 6723 6723
= 6724 1
+ 3735 6723
= 6726 6718
= 6723 1
+ 2392 2392
= 6729 1
+ 51 2392
= 6731 371
refl 6731
law 6733
subst 6732 2392 51 3794 6734
+ 1 2392
= 6729 6736
refl 6729
law 6738
subst 6737 2392 51 3794 6739
subst 6730 6731 3735 6735 6740
spec 3801 51 3807
subst 6728 6729 3735 6741 6742
refl 6726
law 6744
subst 6727 6723 3735 6743 6745
+ 1 6723
= 6724 6747
refl 6724
law 6749
subst 6748 6723 3735 6743 6750
subst 6725 6726 6717 6746 6751
spec 3821 3735 3827
subst 6716 6724 6717 6752 6753
subst 6716 6717 6712 6722 6754
* 3735 1652
= 6756 3819
refl 6756
law 6758
subst 6757 1652 3735 3879 6759
* 1 1652
= 6674 6761
refl 6674
law 6763
subst 6762 1652 3735 3879 6764
subst 6714 6756 6715 6760 6765
subst 6714 6715 6712 6755 6766
subst 6713 6674 6712 6767 6764
+ 6711 51
= 6769 1
+ 3735 51
+ 51 6771
= 6772 371
spec 6720 51 6721
refl 6772
law 6775
subst 6773 6771 6711 6774 6776
+ 6711 1
+ 51 6718
= 6778 6779
spec 3767 3735 3768
spec 6780 51 6781
subst 6770 6772 6712 6777 6782
= 6707 3941
= 6672 1
s 3735
= 1 6771
= 6771 1
s 6695
= 6789 208
refl 6789
law 6791
subst 6790 6695 3735 6697 6792
addS 3735 0
law 6794
subst 6788 6789 6786 6793 6795
refl 6771
law 6797
subst 6787 6771 6786 6796 6798
= 6672 208
refl 6672
law 6801
subst 6800 1652 3735 3879 6802
subst 6785 6786 6771 6799 6803
subst 6785 6771 6711 6774 6804
refl 6707
law 6806
subst 6784 6672 6711 6805 6807
subst 6710 6769 6712 6783 6808
subst 6710 6712 6674 6768 6809
mp 6708 6709 6810
intro 6811
mp 6678 6706 6812
= 1653 51
imp 6814 89
all 6815
imp 6816 89
spec 196 51 2909
imp 123 2458
imp 2116 6819
all 6820
spec 140 1652 2909
spec 6821 1 6822
spec 6820 51 6823
mp 2458 6824 2909
mp 6633 6825 2909
mp 6817 6818 6826
intro 6827
intro 6828
intro 6829
gen 6830
mp 6671 6813 6831
mp 2601 6667 6832
intro 6833
= 2412 142
imp 6835 89
all 6836
imp 6837 89
= 254 2406
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6838 6843
imp 6844 89
imp 6845 123
all 6846
imp 6847 2578
imp 2458 6848
all 6849
imp 6850 89
imp 2116 6851
imp 6852 89
imp 2122 6853
imp 6853 2122
imp 6855 89
imp 6854 6856
spec 2576 5 2909
mp 6855 2909 2909
intro 6859
intro 6860
mp 6857 6858 6861
intro 6862
dne 6863
mp 2116 2909 2909
imp 606 89
imp 727 6866
imp 2458 6867
spec 6868 1 2909
mp 2458 6869 2909
imp 4016 89
imp 6871 727
spec 2402 5 2909
spec 6872 1 6873
imp 6845 89
all 6875
spec 2451 17 2909
= 254 142
imp 6878 89
all 6879
imp 6880 89
spec 196 127 2909
* 276 276
+ 6883 1
= 6884 142
imp 6885 89
all 6886
imp 6887 89
= 254 6883
imp 6889 89
all 6890
imp 6891 89
* 253 253
= 3010 6893
imp 6894 89
all 6895
imp 6896 89
+ 6893 1
= 6898 5
imp 6899 89
all 6900
imp 6901 89
= 3010 5
imp 6903 89
all 6904
imp 6905 89
imp 6902 6906
imp 6897 6907
= 5078 17
imp 6909 89
all 6910
imp 6911 89
= 5078 5
imp 6913 89
all 6914
imp 6915 89
imp 123 6916
imp 6912 6917
all 6918
* 183 183
spec 140 276 2909
spec 6919 6920 6921
spec 6908 127 6922
mp 6892 6923 2909
= 6884 748
imp 6925 89
all 6926
imp 6927 89
= 6898 2542
imp 6929 89
all 6930
imp 6931 89
= 2543 5
imp 6933 89
all 6934
imp 6935 89
imp 6936 6902
imp 6932 6937
* 256 256
+ 6939 1
= 6940 17
imp 6941 89
all 6942
imp 6943 89
= 6940 5
imp 6945 89
all 6946
imp 6947 89
imp 123 6948
imp 6944 6949
all 6950
* 1 1
spec 140 6920 2909
spec 6951 6952 6953
spec 6938 127 6954
= 6898 69
imp 6956 89
all 6957
imp 6958 89
imp 4551 6959
imp 5841 6960
= 3010 127
imp 6962 89
all 6963
imp 6964 89
* 256 17
+ 6966 1
= 6967 163
imp 6968 89
all 6969
imp 6970 89
imp 123 6971
imp 6965 6972
all 6973
= 5078 127
imp 6975 89
all 6976
imp 6977 89
* 501 17
+ 6979 1
= 6980 163
imp 6981 89
all 6982
imp 6983 89
imp 123 6984
imp 6978 6985
all 6986
all 6987
spec 172 183 2909
spec 6988 1 6989
spec 6974 183 6990
spec 6961 1 6991
imp 136 4551
imp 2479 6993
= 3010 17
imp 6995 89
all 6996
imp 6997 89
imp 123 6906
imp 6998 6999
all 7000
spec 140 183 2909
spec 7001 5 7002
spec 6994 1 7003
mp 4418 7004 2909
= 2412 255
imp 7006 89
all 7007
imp 7008 89
= 3010 2406
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7009 7014
imp 7015 89
imp 7016 136
spec 7017 1 2909
mp 6845 7018 2909
mp 123 7005 7019
mp 4016 6992 7020
mp 4016 7021 7020
mp 6928 6955 7022
mp 6838 2909 2909
intro 7024
intro 7025
mp 6844 2909 7026
intro 7027
dne 7028
mp 6838 7023 7029
mp 6888 6924 7030
mp 6881 6882 7031
mp 89 2909 7032
intro 7033
gen 7034
mp 6876 6877 7035
intro 7036
dne 7037
intro 7038
mp 2400 6874 7039
mp 219 6870 7040
mp 399 7041 2909
intro 7042
intro 7043
intro 7044
gen 7045
mp 6850 6865 7046
intro 7047
mp 6853 6864 7048
intro 7049
intro 7050
intro 7051
gen 7052
gen 7053
mp 2586 6834 7054
intro 7055
mp 2458 2909 2909
intro 7057
intro 7058
mp 2463 2909 7059
intro 7060
dne 7061
mp 2458 2909 7062
imp 2558 89
all 7064
spec 2451 5 2909
imp 4016 2465
imp 1657 7067
imp 1171 7068
spec 2474 5 2909
spec 7069 17 7070
mp 2825 7071 2909
mp 2116 7072 2909
= 444 183
imp 7074 89
all 7075
imp 7076 89
imp 201 4016
imp 7077 7078
spec 5844 208 5845
spec 7079 17 7080
= 444 6
imp 7082 89
all 7083
imp 7084 89
imp 136 7085
spec 190 5 2909
spec 7086 1 7087
imp 6845 136
spec 7089 1 2909
mp 2558 7090 2909
mp 123 7088 7091
mp 188 7081 7092
imp 6845 1406
spec 2504 17 2909
mp 1657 2909 2909
intro 7096
intro 7097
mp 1663 2909 7098
intro 7099
dne 7100
mp 1657 7095 7101
spec 7094 1 7102
mp 2558 7103 2909
mp 819 7093 7104
mp 1038 7073 7105
mp 1664 7106 2909
mp 89 2909 7107
intro 7108
gen 7109
mp 7065 7066 7110
intro 7111
dne 7112
intro 7113
intro 7114
intro 7115
gen 7116
mp 2568 7063 7117
intro 7118
intro 7119
mp 2572 2909 7120
spec 2540 1 2909
mp 2458 7122 2909
mp 2465 7123 2909
imp 7016 123
all 7125
imp 7126 6866
imp 2458 7127
spec 7128 1 2909
= 51 1
imp 7130 89
imp 7131 2458
imp 692 7132
spec 225 51 2909
spec 7133 1 7134
spec 2528 1 2909
spec 2527 17 7136
= 64 17
spec 397 5 2909
* 5 17
= 7140 1
= 1 69
= 70 3963
spec 66 5 2909
spec 7143 1 7144
refl 59
law 7146
subst 7142 59 64 7145 7147
subst 7141 59 17 2909 7148
mp 7138 7139 7149
intro 7150
mp 399 7137 7151
spec 4249 17 4250
imp 2458 692
imp 2607 7154
spec 4556 1652 4557
spec 7155 17 7156
spec 117 51 2909
mp 2607 7157 7158
mp 1657 7159 2909
mp 874 7153 7160
refl 17
law 7162
subst 1222 17 0 2909 7163
mp 5270 7161 7164
intro 7165
mp 1542 7152 7166
mp 206 7167 6657
intro 7168
mp 4248 6656 7169
mp 692 7135 7170
imp 4016 1455
spec 204 5 2909
spec 7172 17 7173
mp 1038 7174 2909
= 70 17
subst 1153 1 51 2909 3572
spec 53 5 2909
subst 7176 51 1 7177 7178
subst 7142 59 5 7179 7147
subst 1454 59 17 2909 7180
mp 1492 7175 7181
intro 7182
refl 51
law 7184
subst 400 51 1 2909 7185
mp 400 7183 7186
intro 7187
mp 7131 7171 7188
mp 2458 7129 7189
= 2543 142
imp 7191 89
all 7192
imp 7193 89
* 127 127
+ 7195 1
= 7196 255
imp 7197 89
all 7198
imp 7199 89
imp 7200 7017
= 2543 500
imp 7202 89
all 7203
imp 7204 89
= 2412 500
imp 7206 89
all 7207
imp 7208 89
= 5078 2406
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7209 7214
imp 7215 89
imp 7216 123
imp 7205 7217
all 7218
spec 2562 127 2909
spec 7219 5 7220
spec 7201 1 7221
all 1409
imp 7223 89
= 2543 757
imp 7225 89
all 7226
imp 7227 89
= 7196 1438
imp 7229 89
all 7230
imp 7231 89
+ 1438 1
= 7233 5
imp 7234 89
all 7235
imp 7236 89
= 7196 5
imp 7238 89
all 7239
imp 7240 89
imp 7237 7241
imp 7232 7242
* 142 142
+ 7244 1
= 7245 17
imp 7246 89
all 7247
imp 7248 89
= 7245 5
imp 7250 89
all 7251
imp 7252 89
imp 123 7253
imp 7249 7254
all 7255
spec 140 748 2909
spec 7256 69 7257
spec 7243 127 7258
= 25 17
imp 7260 89
all 7261
imp 7262 89
= 128 142
imp 7264 89
all 7265
imp 7266 89
= 7196 1342
imp 7268 89
all 7269
imp 7270 89
imp 136 7271
imp 7267 7272
= 143 255
imp 7274 89
all 7275
imp 7276 89
= 162 1309
imp 7278 89
all 7279
imp 7280 89
imp 123 7281
imp 7277 7282
all 7283
= 6056 127
imp 7285 89
all 7286
imp 7287 89
+ 5061 1
= 7289 163
imp 7290 89
all 7291
imp 7292 89
imp 123 7293
imp 7288 7294
all 7295
all 7296
spec 172 5 2909
spec 7297 17 7298
spec 7284 5 7299
spec 7273 5 7300
imp 132 89
imp 936 89
imp 7303 772
spec 221 17 2909
spec 7304 5 7305
mp 7302 7306 2909
mp 779 7301 7307
spec 107 5 2909
mp 7263 7308 7309
mp 7228 7259 7310
= 69 127
= 757 1
imp 7313 7237
spec 125 69 2909
spec 7314 127 7315
mp 7312 7316 2909
mp 7224 7311 7317
mp 7194 7222 7318
mp 6845 7319 2909
intro 7320
gen 7321
mp 6847 7190 7322
mp 399 7323 7151
mp 89 2909 7324
intro 7325
all 7089
spec 7128 5 2909
mp 2116 7328 2909
= 7196 142
imp 7330 89
all 7331
imp 7332 89
= 7245 255
imp 7334 89
all 7335
imp 7336 89
imp 7016 936
imp 7337 7338
spec 7219 17 7220
spec 7339 1 7340
= 7196 757
imp 7342 89
all 7343
imp 7344 89
= 7245 1438
imp 7346 89
all 7347
imp 7348 89
imp 7237 7253
imp 7349 7350
* 255 255
+ 7352 1
= 7353 17
imp 7354 89
all 7355
imp 7356 89
= 7353 5
imp 7358 89
all 7359
imp 7360 89
imp 123 7361
imp 7357 7362
all 7363
spec 140 2542 2909
spec 7364 69 7365
spec 7351 127 7366
= 7245 1342
imp 7368 89
all 7369
imp 7370 89
imp 936 7371
imp 6055 7372
= 7289 1309
imp 7374 89
all 7375
imp 7376 89
imp 123 7377
imp 6071 7378
all 7379
+ 6367 1
= 7381 163
imp 7382 89
all 7383
imp 7384 89
imp 123 7385
imp 6085 7386
all 7387
all 7388
spec 172 17 2909
spec 7389 17 7390
spec 7380 17 7391
spec 7373 5 7392
mp 6051 7393 6100
mp 132 7394 2909
mp 7345 7367 7395
mp 7224 7396 7317
mp 7333 7341 7397
mp 6845 7398 2909
intro 7399
gen 7400
mp 7327 7329 7401
mp 2825 7402 2909
mp 89 2909 7403
intro 7404
mp 215 7326 7405
intro 7406
dne 7407
mp 89 2909 7408
intro 7409
gen 7410
mp 730 2909 7411
intro 7412
dne 7413
intro 7414
mp 2531 2909 4574
intro 7416
dne 7417
mp 249 7415 7418
intro 7419
mp 2531 2909 7059
intro 7421
dne 7422
mp 2458 7420 7423
intro 7424
mp 2532 2909 2909
intro 7426
intro 7427
mp 2534 2909 7428
intro 7429
dne 7430
mp 2532 7425 7431
intro 7432
mp 731 2909 2909
intro 7434
intro 7435
mp 2534 2909 7436
intro 7437
dne 7438
mp 731 7433 7439
intro 7440
mp 2535 7441 2909
mp 89 2909 7442
intro 7443
gen 7444
mp 2537 7124 7445
intro 7446
dne 7447
intro 7448
dne 7449
intro 7450
mp 2568 2909 2909
intro 7452
intro 7453
mp 2570 2909 7454
intro 7455
dne 7456
mp 2568 7451 7457
intro 7458
mp 2570 2909 7059
intro 7460
dne 7461
mp 2458 7459 7462
intro 7463
mp 2571 7464 2909
intro 7465
mp 2573 7121 7466
intro 7467
gen 7468
mp 2577 7056 7469
intro 7470
spec 2402 1 2909
spec 2401 5 7472
= 444 127
imp 7474 89
all 7475
imp 7476 89
spec 196 17 2909
+ 2406 1
= 7479 127
imp 7480 89
all 7481
imp 7482 89
= 254 6920
imp 7484 89
all 7485
imp 7486 89
+ 6920 1
= 7488 5
imp 7489 89
all 7490
imp 7491 89
imp 7492 4551
imp 7487 7493
* 208 208
spec 7001 7495 7002
spec 7494 17 7496
mp 2555 2909 2909
intro 7498
intro 7499
mp 2557 2909 7500
intro 7501
dne 7502
mp 2555 7497 7503
= 7479 2542
imp 7505 89
all 7506
imp 7507 89
= 7488 7195
imp 7509 89
all 7510
imp 7511 89
imp 7241 7492
imp 7512 7513
= 6884 17
imp 7515 89
all 7516
imp 7517 89
= 6884 5
imp 7519 89
all 7520
imp 7521 89
imp 123 7522
imp 7518 7523
all 7524
spec 140 7495 2909
spec 7525 748 7526
spec 7514 17 7527
= 7488 163
imp 7529 89
all 7530
imp 7531 89
imp 201 7532
imp 1038 7533
* 276 17
+ 7535 1
= 7536 1342
imp 7537 89
all 7538
imp 7539 89
imp 123 7540
imp 4721 7541
all 7542
* 253 17
+ 7544 1
= 7545 163
imp 7546 89
all 7547
imp 7548 89
imp 123 7549
imp 2479 7550
all 7551
all 7552
spec 172 208 2909
spec 7553 5 7554
spec 7543 208 7555
spec 7534 5 7556
mp 249 7557 2909
mp 249 7558 2909
mp 7508 7528 7559
mp 2547 7560 2909
mp 7483 7504 7561
mp 7477 7478 7562
intro 7563
mp 2530 7473 7564
intro 7565
intro 7566
gen 7567
gen 7568
gen 7569
mp 2563 7471 7570
intro 7571
spec 2517 1 2909
mp 2458 7573 2909
mp 2465 7574 2909
imp 819 89
imp 2458 7576
imp 7577 89
imp 7578 89
imp 399 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
spec 7582 1 2909
spec 2527 5 7136
mp 731 7586 2909
= 0 5
spec 4249 5 4250
spec 7155 5 7156
mp 2607 7590 7158
mp 2116 7591 2909
mp 688 7589 7592
subst 1242 5 0 2909 3601
mp 7588 7593 7594
intro 7595
mp 2525 7587 7596
mp 206 7597 6657
intro 7598
mp 4248 6656 7599
mp 692 7135 7600
mp 400 2909 7186
intro 7602
mp 7131 7601 7603
mp 2458 2909 7604
spec 225 1 2909
spec 224 5 7606
spec 2009 1 2909
spec 2008 5 7608
mp 731 7609 2909
mp 2525 7610 7596
mp 219 7607 7611
mp 2506 7612 2909
mp 249 7605 7613
intro 7614
mp 2532 7434 7615
intro 7616
mp 2535 7585 7617
intro 7618
intro 7619
mp 2506 2909 2909
intro 7621
intro 7622
mp 2508 2909 7623
intro 7624
dne 7625
mp 2506 7620 7626
intro 7627
mp 1658 2909 2909
intro 7629
intro 7630
mp 2508 2909 7631
intro 7632
dne 7633
mp 1658 7628 7634
intro 7635
mp 2509 2909 2909
intro 7637
intro 7638
mp 2511 2909 7639
intro 7640
dne 7641
mp 2509 7636 7642
intro 7643
mp 2511 2909 7436
intro 7645
dne 7646
mp 731 7644 7647
intro 7648
mp 2512 7649 2909
mp 7584 2909 7650
intro 7651
gen 7652
mp 2514 7575 7653
intro 7654
dne 7655
intro 7656
intro 7657
gen 7658
mp 2541 7572 7659
intro 7660
spec 2523 1 2909
subst 731 5 0 2909 2909
mp 2522 7662 7663
mp 206 2909 7664
intro 7665
intro 7666
intro 7667
gen 7668
gen 7669
mp 2529 7661 7670
intro 7671
= 1 2717
refl 48
law 7674
subst 7673 48 5 2909 7675
subst 1454 48 0 5731 7676
mp 1241 2909 7677
intro 7678
gen 7679
mp 2521 2909 7680
intro 7681
dne 7682
intro 7683
gen 7684
mp 2524 7672 7685
intro 7686
imp 1242 89
imp 7688 89
imp 1658 7689
imp 7690 89
imp 7691 89
imp 399 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
spec 7695 1 2909
mp 2506 7629 2909
intro 7699
mp 2509 7434 7700
intro 7701
mp 2512 7698 7702
intro 7703
mp 7697 2909 7704
intro 7705
dne 7706
intro 7707
intro 7708
gen 7709
mp 2461 7057 7710
intro 7711
mp 2464 2909 7712
intro 7713
dne 7714
intro 7715
intro 7716
gen 7717
mp 2518 7687 7718
intro 7719
imp 2558 819
imp 1657 7721
spec 2501 5 2909
spec 7722 1 7723
mp 2116 7724 2909
mp 2431 7725 2909
intro 7726
gen 7727
intro 7728
gen 7729
mp 2505 7720 7730
intro 7731
= 2543 17
imp 7733 89
all 7734
imp 7735 89
= 184 2542
imp 7737 89
all 7738
imp 7739 89
= 444 7195
imp 7741 89
all 7742
imp 7743 89
imp 7241 4016
imp 7744 7745
spec 5844 748 5845
spec 7746 5 7747
spec 2497 5 2909
mp 2116 7749 2909
mp 7740 7748 7750
= 2543 748
imp 7752 89
all 7753
imp 7754 89
= 7196 2542
imp 7756 89
all 7757
imp 7758 89
imp 6936 7241
imp 7759 7760
spec 7256 6952 7257
spec 7761 5 7762
= 7196 69
imp 7764 89
all 7765
imp 7766 89
imp 136 7767
imp 132 7768
spec 7297 1 7298
spec 170 5 7770
spec 7769 1 7771
mp 123 7772 2909
mp 123 7773 2909
mp 7755 7763 7774
mp 2424 2909 2909
intro 7776
intro 7777
mp 2430 2909 7778
intro 7779
dne 7780
mp 2424 7775 7781
mp 7736 7751 7782
mp 5927 5928 7783
intro 7784
mp 215 5965 7785
intro 7786
intro 7787
gen 7788
gen 7789
mp 2502 7732 7790
intro 7791
+ 373 1
= 7793 748
imp 7794 89
all 7795
imp 7796 89
= 7 373
imp 7798 89
all 7799
imp 7800 89
s 3782
= 184 7802
imp 7803 89
all 7804
imp 7805 89
+ 7802 1
= 7807 5
imp 7808 89
all 7809
imp 7810 89
imp 7811 201
imp 7806 7812
s 55
spec 5903 7814 5904
spec 7813 6952 7815
= 208 7814
= 6 1
imp 7818 201
spec 125 208 2909
spec 7819 7814 7820
= 1 373
= 373 1
spec 15 1 2909
spec 14 51 7824
= 1 3835
= 3835 1
s 5013
= 3843 208
add0 1
law 7830
refl 7828
law 7832
subst 7829 5013 1 7831 7833
addS 1 0
law 7835
subst 7827 7828 208 7834 7836
refl 3941
law 7838
subst 7826 3941 208 7837 7839
= 373 208
refl 7814
law 7842
subst 7841 55 1 2910 7843
subst 7823 208 3941 7840 7844
subst 7823 3941 371 7825 7845
subst 7822 7814 371 7846 7843
subst 7818 3941 371 7825 7840
subst 7818 371 7814 7847 7848
mp 7817 7821 7849
mp 7801 7816 7850
= 7807 2542
imp 7852 89
all 7853
imp 7854 89
imp 6936 7811
imp 7855 7856
= 2935 17
imp 7858 89
all 7859
imp 7860 89
= 2935 5
imp 7862 89
all 7863
imp 7864 89
imp 123 7865
imp 7861 7866
all 7867
spec 140 7814 2909
spec 7868 6952 7869
spec 7857 6952 7870
= 7807 69
imp 7872 89
all 7873
imp 7874 89
imp 123 7875
imp 688 7876
imp 2116 7877
= 7807 163
imp 7879 89
all 7880
imp 7881 89
imp 123 7882
imp 688 7883
imp 1657 7884
all 7885
all 7886
spec 2491 51 2909
spec 7887 1 7888
spec 7886 1 7889
spec 7878 1 7890
mp 2458 7891 2909
spec 7155 1 7156
mp 2607 7893 7158
mp 2458 7894 2909
mp 692 7892 7895
spec 107 1 2909
mp 107 7896 7897
mp 7797 7871 7898
= 6952 6952
= 748 1
imp 7901 6936
spec 125 6952 2909
spec 7902 6952 7903
refl 6952
law 7905
mp 7900 7904 7906
mp 2416 7899 7907
mp 7797 7851 7908
intro 7909
gen 7910
mp 2498 7792 7911
intro 7912
= 2481 7544
imp 7914 89
all 7915
imp 7916 89
* 255 127
s 7918
+ 7919 1
* 256 127
= 7920 7921
imp 7922 89
all 7923
imp 7924 89
+ 7921 1
= 7926 5
imp 7927 89
all 7928
imp 7929 89
= 7920 5
imp 7931 89
all 7932
imp 7933 89
imp 7930 7934
imp 7925 7935
* 500 142
s 7937
+ 7938 1
= 7939 17
imp 7940 89
all 7941
imp 7942 89
= 7939 5
imp 7944 89
all 7945
imp 7946 89
imp 123 7947
imp 7943 7948
all 7949
* 276 5
s 163
spec 140 7952 2909
spec 7950 7951 7953
spec 7936 70 7954
+ 161 51
+ 7956 1
= 7957 7544
imp 7958 89
all 7959
imp 7960 89
= 2481 7956
imp 7962 89
all 7963
imp 7964 89
+ 7918 51
= 7920 7966
imp 7967 89
all 7968
imp 7969 89
+ 7966 1
= 7971 5
imp 7972 89
all 7973
imp 7974 89
imp 7975 7934
imp 7970 7976
+ 163 51
spec 7950 7978 7953
spec 7977 7951 7979
= 7952 7978
= 2480 1
imp 7982 7934
spec 125 7952 2909
spec 7983 7978 7984
* 5 127
+ 51 7986
= 1 7956
= 7956 1
+ 7986 51
+ 1570 1
+ 1 1570
= 7991 7992
spec 15 7986 2909
spec 7993 51 7994
= 7956 3941
* 1 142
= 1344 7997
spec 66 127 2909
spec 7998 5 7999
refl 7978
law 8001
subst 7996 163 7986 8000 8002
subst 7989 7990 7987 7995 8003
subst 7988 7978 7987 8004 8002
s 7986
+ 1570 51
= 1 8007
= 8007 1
+ 7986 0
s 8010
+ 1570 0
s 8012
= 8013 208
add0 7986
law 8015
refl 8011
law 8017
subst 8014 8010 7986 8016 8018
addS 7986 0
law 8020
subst 8009 8011 8006 8019 8021
refl 7990
law 8023
subst 8008 7990 8006 8022 8024
= 2480 208
refl 7952
law 8027
subst 8026 163 7986 8000 8028
subst 7982 8006 7990 8025 8029
subst 7982 7990 7987 7995 8030
subst 7982 7987 7978 8005 8031
mp 7981 7985 8032
mp 7965 7980 8033
+ 161 17
+ 8035 1
= 8036 7544
imp 8037 89
all 8038
imp 8039 89
= 7957 8035
imp 8041 89
all 8042
imp 8043 89
+ 7918 127
= 7971 8045
imp 8046 89
all 8047
imp 8048 89
+ 8045 1
= 8050 5
imp 8051 89
all 8052
imp 8053 89
imp 8054 7975
imp 8049 8055
+ 7937 51
+ 8057 1
= 8058 17
imp 8059 89
all 8060
imp 8061 89
= 8058 5
imp 8063 89
all 8064
imp 8065 89
imp 123 8066
imp 8062 8067
all 8068
+ 163 5
spec 140 7978 2909
spec 8069 8070 8071
spec 8056 7951 8072
= 162 161
imp 8074 89
all 8075
imp 8076 89
+ 7918 1
= 8078 7918
imp 8079 89
all 8080
imp 8081 89
+ 7918 5
= 7971 8083
imp 8084 89
all 8085
imp 8086 89
imp 692 8087
imp 8082 8088
+ 7937 1
= 8090 7937
imp 8091 89
all 8092
imp 8093 89
+ 7937 17
+ 8095 1
+ 7937 5
= 8096 8097
imp 8098 89
all 8099
imp 8100 89
imp 123 8101
imp 8094 8102
all 8103
+ 1689 1
= 8105 127
imp 8106 89
all 8107
imp 8108 89
+ 1689 17
+ 8110 1
= 8111 150
imp 8112 89
all 8113
imp 8114 89
imp 123 8115
imp 8109 8116
all 8117
all 8118
spec 159 163 2909
spec 8119 163 8120
spec 8104 51 8121
spec 8089 5 8122
spec 107 163 2909
mp 8077 8123 8124
mp 688 8125 2909
mp 8044 8073 8126
= 8070 7951
= 8035 1
imp 8129 8054
spec 125 8070 2909
spec 8130 7951 8131
+ 5 7986
= 1 7544
= 7544 1
+ 51 127
* 8136 5
+ 51 142
* 8138 17
= 8139 1
+ 372 163
+ 3782 161
= 8142 1
+ 5 163
+ 17 161
= 8145 25
refl 8144
law 8147
subst 8146 163 7986 8000 8148
+ 1 161
= 8142 8150
refl 8141
law 8152
subst 8151 372 5 3788 8153
subst 8143 8144 8133 8149 8154
* 8138 1
+ 55 1344
= 8156 8157
spec 3825 127 3826
spec 8158 5 8159
subst 8140 8141 8133 8155 8160
= 7544 3963
= 253 1
+ 127 51
spec 6411 51 6412
+ 142 51
= 1 8166
= 8166 1
s 5738
s 6314
= 8170 208
refl 8169
law 8172
subst 8171 5738 127 5740 8173
addS 127 0
law 8175
subst 8168 8169 276 8174 8176
refl 8164
law 8178
subst 8167 8164 276 8177 8179
subst 8163 8164 8136 8165 8180
refl 7951
law 8182
subst 8162 276 8136 8181 8183
subst 8135 8137 8133 8161 8184
subst 8134 7951 8133 8185 8183
+ 7986 5
spec 7993 5 7994
= 8035 42
refl 8070
law 8190
subst 8189 163 7986 8000 8191
subst 8129 8187 8133 8188 8192
subst 8129 8133 7951 8186 8193
mp 8128 8132 8194
mp 8040 8127 8195
mp 7961 8034 8196
mp 7917 7955 8197
= 3010 142
imp 8199 89
all 8200
imp 8201 89
= 7926 1342
imp 8203 89
all 8204
imp 8205 89
imp 136 8206
imp 8202 8207
= 5078 255
imp 8209 89
all 8210
imp 8211 89
= 6980 1309
imp 8213 89
all 8214
imp 8215 89
imp 123 8216
imp 8212 8217
all 8218
+ 1115 1
= 8220 127
imp 8221 89
all 8222
imp 8223 89
* 1115 17
+ 8225 1
= 8226 163
imp 8227 89
all 8228
imp 8229 89
imp 123 8230
imp 8224 8231
all 8232
all 8233
spec 172 276 2909
spec 8234 17 8235
spec 8219 5 8236
spec 8208 1 8237
mp 2479 8238 2909
mp 123 8239 2909
mp 7549 8198 8240
intro 8241
intro 8242
intro 8243
gen 8244
gen 8245
gen 8246
gen 8247
mp 2492 7913 8248
intro 8249
= 17 51
imp 8251 89
imp 1455 2465
imp 8252 8253
imp 1171 8254
spec 2469 5 2909
spec 8255 1 8256
mp 1167 8257 2909
= 51 5
imp 2458 7131
spec 204 51 2909
spec 8260 5 8261
mp 2116 8262 2909
subst 1242 5 51 2909 3601
mp 8259 8263 8264
intro 8265
mp 2454 8258 8266
spec 7172 1 7173
mp 201 8268 2909
mp 202 8267 8269
intro 8270
intro 8271
intro 8272
gen 8273
gen 8274
mp 2475 8250 8275
intro 8276
mp 2461 2909 2909
intro 8278
intro 8279
mp 2463 2909 8280
intro 8281
dne 8282
spec 2460 5 8283
mp 1167 8284 2909
mp 2454 8285 2909
mp 119 2909 8286
intro 8287
intro 8288
intro 8289
intro 8290
gen 8291
gen 8292
mp 2470 8277 8293
intro 8294
= 2412 183
imp 8296 89
all 8297
imp 8298 89
+ 406 1
= 8300 2406
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8299 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 2451 8310
all 8311
= 2412 0
imp 8313 89
all 8314
imp 8315 89
= 371 2406
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8316 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
ind 2451
spec 8324 0 2909
mp 2399 8328 2909
intro 8329
mp 8326 8327 8330
= 2412 253
imp 8332 89
all 8333
imp 8334 89
+ 523 1
= 8336 2406
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 2558 8346
spec 2447 5 2909
spec 8347 1 8348
mp 2431 8349 2909
mp 2445 2909 8350
intro 8351
gen 8352
mp 2450 2909 8353
intro 8354
dne 8355
intro 8356
gen 8357
mp 8312 8331 8358
mp 2452 8295 8359
intro 8360
= 7479 183
imp 8362 89
all 8363
imp 8364 89
* 404 404
= 8300 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
spec 2443 208 2909
* 406 406
= 7 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 7492 8380
imp 8381 89
= 8 6920
imp 8383 89
all 8384
imp 8385 89
= 2406 1
imp 8386 8387
imp 7492 8388
spec 229 7495 2909
spec 8389 6 8390
= 1080 5
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
= 8 276
imp 8397 89
all 8398
imp 8399 89
imp 8396 8400
spec 2402 6 2909
spec 8401 7495 8402
mp 8305 8403 2909
mp 8365 8391 8404
mp 2428 2909 2909
intro 8406
intro 8407
mp 2430 2909 8408
intro 8409
dne 8410
mp 2428 8405 8411
spec 2419 208 2909
subst 8382 7495 6 8412 8413
mp 8373 8374 8414
intro 8415
mp 2445 2909 8416
intro 8417
spec 2443 1 2909
imp 136 6936
imp 2547 8420
= 7196 17
imp 8422 89
all 8423
imp 8424 89
imp 123 7241
imp 8425 8426
all 8427
spec 140 6952 2909
spec 8428 5 8429
spec 8421 6 8430
mp 2424 8431 7781
mp 5982 8432 5999
mp 8299 2909 8433
mp 8304 8434 2909
intro 8435
mp 8307 8419 8436
intro 8437
mp 2445 2909 8438
intro 8439
mp 8305 8418 8440
intro 8441
dne 8442
intro 8443
gen 8444
gen 8445
mp 2448 8361 8446
intro 8447
spec 107 6952 2909
mp 2416 2909 8449
spec 2410 1 2909
mp 2410 8450 8451
intro 8452
gen 8453
mp 2420 8448 8454
intro 8455
s 6952
+ 8457 2629
= 8458 7495
spec 2408 2629 2909
+ 2404 3730
= 8461 1
+ 1 6952
+ 1 8463
+ 51 8464
= 1 2406
* 371 371
* 3736 3736
= 8468 1
+ 371 8463
spec 3767 1 3768
spec 3766 8463 8471
* 1 371
+ 3799 8473
* 5 3736
+ 3772 8475
= 8476 1
+ 371 8473
+ 3736 8475
= 8479 3764
= 8475 1
+ 52 6952
* 5 51
+ 8483 748
+ 1 748
= 8484 8485
spec 53 1 2909
refl 8482
law 8488
subst 8486 52 1 8487 8489
* 5 371
+ 8483 59
= 8491 8492
spec 74 1 2909
spec 73 51 8494
spec 8493 1 8495
subst 8481 8482 8463 8490 8496
refl 8478
law 8498
subst 8480 8473 8463 8497 8499
+ 1 8475
= 8476 8501
= 3772 1
= 3781 1
+ 51 55
= 3785 371
refl 8505
law 8507
subst 8506 55 1 2910 8508
= 3781 6591
refl 3800
law 8511
subst 8510 2392 51 3794 8512
subst 8504 8505 371 8509 8513
spec 3801 1 3807
subst 8503 3800 371 8514 8515
refl 8474
law 8517
subst 8502 3799 371 8516 8518
subst 8477 8478 8470 8500 8519
spec 3825 1 3826
spec 3824 371 8521
subst 8469 8474 8470 8520 8522
subst 8469 8470 8465 8472 8523
* 371 208
* 3736 6
= 8526 3822
refl 8525
law 8528
subst 8527 208 371 7848 8529
* 1 6
= 2406 8531
refl 7495
law 8533
subst 8532 208 371 7848 8534
subst 8387 8525 8467 8530 8535
subst 8387 8467 8465 8524 8536
subst 8466 7495 8465 8537 8534
+ 51 6952
+ 8539 2629
+ 51 748
+ 8541 3730
= 8542 1
+ 6952 2629
+ 51 8544
+ 748 3730
+ 51 8546
= 8547 371
= 8546 1
+ 6952 1
+ 1 8550
+ 748 5
+ 5 8552
= 8553 8
= 2412 8485
spec 15 6952 2909
spec 8555 1 8556
refl 8551
law 8558
subst 8554 8550 8463 8557 8559
+ 748 8
+ 5 2412
= 8561 8562
+ 2542 8
+ 5 2543
= 8564 8565
all 8566
spec 34 6952 2909
spec 8567 1 8568
spec 8563 1 8569
subst 8549 8551 8464 8560 8570
refl 8545
law 8572
subst 8548 8544 8464 8571 8573
+ 8541 1
+ 51 2412
= 8575 8576
spec 3767 6952 3768
spec 8577 2629 8578
subst 8543 8545 8465 8574 8579
+ 1 3730
= 8461 8581
= 2404 1
+ 6952 51
spec 8555 51 8556
+ 748 51
= 1 8586
= 8586 1
+ 6952 0
s 8589
+ 748 0
s 8591
= 8592 208
add0 6952
law 8594
refl 8590
law 8596
subst 8593 8589 6952 8595 8597
addS 6952 0
law 8599
subst 8588 8590 8457 8598 8600
refl 8584
law 8602
subst 8587 8584 8457 8601 8603
subst 8583 8584 8539 8585 8604
refl 8458
law 8606
subst 8582 8457 8539 8605 8607
subst 8462 8540 8465 8580 8608
subst 8462 8465 7495 8538 8609
mp 8459 8460 8610
intro 8611
gen 8612
mp 2411 8456 8613
intro 8614
mp 201 2909 4046
intro 8616
dne 8617
intro 8618
gen 8619
gen 8620
mp 2403 8615 8621
intro 8622
+ 2386 0
= 8624 0
spec 2389 0 2909
= 8624 1
= 8624 5013
mul0 0
law 8629
refl 8624
law 8631
subst 8628 2386 0 8630 8632
subst 8627 5010 0 5012 8633
mp 8625 8626 8634
intro 8635
mp 2391 2909 8636
= 3866 2392
spec 2394 0 2909
= 3866 1
= 1 2392
refl 2392
law 8642
subst 8641 2392 51 3794 8643
subst 8640 51 2392 8644 3870
mp 8638 8639 8645
intro 8646
mp 2396 8637 8647
intro 8648
mp 2399 8623 8649
intro 8650
= 184 2298
imp 8652 89
all 8653
imp 8654 89
imp 8655 1685
all 8656
all 8657
* 391 500
s 8659
* 8660 5
s 8661
= 444 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 127
= 17 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
imp 8675 89
imp 8658 8676
imp 8677 89
imp 8678 89
imp 386 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 983 1845
all 8690
all 8691
imp 8692 1059
imp 8693 89
imp 8694 89
imp 386 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
spec 1113 757 2909
spec 8706 757 8707
* 142 255
s 8709
+ 8710 1
= 8711 8662
imp 8712 89
all 8713
imp 8714 89
+ 8667 8709
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
imp 8658 8724
imp 8725 89
imp 8726 89
imp 386 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
= 184 1672
imp 8736 89
all 8737
imp 8738 89
imp 8739 1845
all 8740
all 8741
s 2293
* 8743 5
s 8744
= 444 8745
imp 8746 89
all 8747
imp 8748 89
* 1 8745
+ 8750 127
= 17 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8749 8756
imp 8757 89
imp 8758 89
imp 8742 8759
imp 8760 89
imp 8761 89
imp 386 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 7140 17
= 42 8771
+ 1575 1
= 8 8773
= 5 1575
imp 8774 8775
spec 40 1 2909
spec 39 7140 8777
spec 8776 17 8778
= 2691 1
* 1 127
+ 1575 127
= 8781 8782
= 1 183
refl 6
law 8785
subst 8784 6 142 2909 8786
refl 142
law 8788
subst 3525 142 6 8787 8789
= 308 1
* 3736 17
* 3738 127
= 8793 1
+ 17 7140
spec 5851 7140 5852
+ 3782 7140
+ 2933 1575
+ 1 1575
= 8798 8799
spec 56 17 2909
refl 8797
law 8802
subst 8800 3782 17 8801 8803
* 3738 1
+ 55 70
= 8805 8806
spec 3825 5 3826
spec 8807 17 8808
subst 8794 8797 8795 8804 8809
subst 8794 8795 8771 8796 8810
= 308 8781
* 6 17
refl 8813
law 8814
subst 8812 6 3736 3858 8815
subst 8791 8792 8771 8811 8816
subst 8783 6 142 8790 8817
= 3010 1850
imp 8819 89
all 8820
imp 8821 89
+ 1855 255
= 17 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8822 8828
imp 8829 89
imp 8830 89
imp 3215 8831
imp 8832 89
imp 8833 89
imp 386 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
= 1311 142
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
= 1653 255
imp 8848 89
all 8849
imp 8850 89
imp 1658 3525
imp 659 8852
all 8853
imp 8854 89
imp 8851 8855
imp 8856 89
= 1653 500
imp 8858 89
all 8859
imp 8860 89
= 1 500
imp 1658 8862
imp 395 8863
all 8864
imp 8865 89
imp 8861 8866
imp 8867 89
= 2768 255
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
= 5078 3269
imp 8874 89
all 8875
imp 8876 89
+ 3274 500
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 8885 89
imp 3267 8886
imp 8887 89
imp 8888 89
imp 386 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 5850 7918
imp 8770 8898
imp 8897 8899
imp 8873 8900
imp 8868 8901
= 1653 391
imp 8903 89
all 8904
imp 8905 89
= 1 391
imp 1658 8907
imp 510 8908
all 8909
imp 8910 89
imp 8906 8911
imp 8912 89
= 4830 500
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
= 184 1671
imp 8919 89
all 8920
imp 8921 89
= 59 1831
imp 8923 89
all 8924
imp 8925 89
imp 8926 401
all 8927
imp 8928 421
imp 8928 89
imp 8930 435
imp 8931 89
imp 8929 8932
imp 8933 89
imp 322 8934
imp 8922 8935
all 8936
all 8937
* 1934 5
s 8939
= 254 8940
imp 8941 89
all 8942
imp 8943 89
* 1 8940
+ 8945 142
= 17 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
imp 8953 89
imp 8938 8954
imp 8955 89
imp 8956 89
imp 386 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
= 184 1832
imp 8966 89
all 8967
imp 8968 89
v n12
* 8970 1831
= 59 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 401
all 8976
imp 8977 421
imp 8977 89
imp 8979 435
imp 8980 89
imp 8978 8981
imp 8982 89
imp 322 8983
imp 8969 8984
all 8985
all 8986
s 2298
* 8988 5
s 8989
= 444 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 127
= 17 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
imp 9003 89
imp 8987 9004
imp 9005 89
imp 9006 89
imp 386 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
= 13 2766
imp 9015 9016
imp 8965 9017
imp 8918 9018
imp 8913 9019
all 9020
= 1653 506
imp 9022 89
all 9023
imp 9024 89
= 1 506
imp 1658 9026
imp 559 9027
all 9028
imp 9029 89
imp 9025 9030
imp 9031 89
= 4885 127
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
* 8970 391
= 184 9038
imp 9039 89
all 9040
imp 9041 89
v n13
* 9043 506
= 59 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 401
all 9049
imp 9050 421
imp 9050 89
imp 9052 435
imp 9053 89
imp 9051 9054
imp 9055 89
imp 322 9056
imp 9042 9057
all 9058
all 9059
* 1671 255
s 9061
* 9062 5
s 9063
= 444 9064
imp 9065 89
all 9066
imp 9067 89
* 1 9064
+ 9069 127
= 17 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9068 9075
imp 9076 89
imp 9077 89
imp 9060 9078
imp 9079 89
imp 9080 89
imp 386 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
= 13 4828
imp 9089 9090
imp 2292 9091
imp 9037 9092
imp 9032 9093
all 9094
all 9095
spec 2351 142 2909
spec 9096 127 9097
spec 9021 17 9098
spec 8902 1 9099
mp 8857 9100 2909
mp 8847 9101 2909
mp 8842 9102 2909
mp 8687 9103 2909
subst 8780 161 8771 8818 9104
mp 8772 8779 9105
subst 8770 1 7140 9106 2909
mp 8735 2909 9107
intro 9108
gen 9109
mp 8689 8708 9110
intro 9111
dne 9112
intro 9113
intro 9114
intro 9115
intro 9116
gen 9117
gen 9118
gen 9119
gen 9120
mp 2385 8651 9121
intro 9122
imp 2297 519
all 9124
all 9125
= 7939 2318
imp 9127 89
all 9128
imp 9129 89
+ 2323 7937
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 9126 9139
imp 9140 89
imp 9141 89
imp 386 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
s 6002
+ 9151 1
= 9152 2318
imp 9153 89
all 9154
imp 9155 89
+ 2323 6002
= 17 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9156 9162
imp 9163 89
imp 9164 89
imp 9126 9165
imp 9166 89
imp 9167 89
imp 386 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 8655 568
all 9177
all 9178
s 6016
+ 9180 1
= 9181 8662
imp 9182 89
all 9183
imp 9184 89
+ 8667 6016
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9193 89
imp 9179 9194
imp 9195 89
imp 9196 89
imp 386 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9179 8676
imp 9206 89
imp 9207 89
imp 386 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
= 5900 1
imp 9216 9217
imp 9205 9218
imp 8739 1888
all 9220
all 9221
= 254 8745
imp 9223 89
all 9224
imp 9225 89
+ 8750 142
= 17 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9234 89
imp 9222 9235
imp 9236 89
imp 9237 89
imp 386 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9222 8759
imp 9247 89
imp 9248 89
imp 386 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 119
imp 9246 9258
all 9259
imp 554 8935
all 9261
all 9262
imp 9263 638
imp 9264 89
imp 9265 89
imp 386 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9263 587
imp 9275 89
imp 9276 89
imp 386 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 119
imp 9274 9286
all 9287
all 9288
spec 654 17 2909
spec 9289 757 9290
spec 9260 13 9291
spec 9219 163 9292
= 254 8662
imp 9294 89
all 9295
imp 9296 89
+ 8667 142
= 17 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9297 9303
imp 9304 89
imp 9305 89
imp 8658 9306
imp 9307 89
imp 9308 89
imp 386 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
= 444 1850
imp 9318 89
all 9319
imp 9320 89
+ 1855 127
= 17 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
imp 9329 89
imp 3215 9330
imp 9331 89
imp 9332 89
imp 386 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 1723 8662
imp 9342 89
all 9343
imp 9344 89
+ 8667 1721
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 89
imp 9179 9354
imp 9355 89
imp 9356 89
imp 386 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9341 9365
imp 9317 9366
imp 8742 9235
imp 9368 89
imp 9369 89
imp 386 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
= 444 3269
imp 9379 89
all 9380
imp 9381 89
+ 3274 127
= 17 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9382 9388
imp 9389 89
imp 9390 89
imp 3267 9391
imp 9392 89
imp 9393 89
imp 386 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
= 1723 8745
imp 9403 89
all 9404
imp 9405 89
+ 8750 1721
= 17 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9406 9412
imp 9413 89
imp 9414 89
imp 9222 9415
imp 9416 89
imp 9417 89
imp 386 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9402 9426
imp 9378 9427
all 9428
* 1831 391
= 184 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 8984
all 9435
all 9436
* 555 255
s 9438
* 9439 5
s 9440
= 254 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 142
= 17 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
imp 9454 89
imp 9437 9455
imp 9456 89
imp 9457 89
imp 386 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9434 8935
all 9467
all 9468
= 1723 9441
imp 9470 89
all 9471
imp 9472 89
+ 9446 1721
= 17 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9473 9479
imp 9480 89
imp 9481 89
imp 9469 9482
imp 9483 89
imp 9484 89
imp 386 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9285 9493
imp 9466 9494
all 9495
all 9496
imp 6105 89
* 9043 555
= 59 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 401
all 9504
imp 9505 421
imp 9505 89
imp 9507 435
imp 9508 89
imp 9506 9509
imp 9510 89
imp 322 9511
imp 9042 9512
all 9513
all 9514
= 254 9064
imp 9516 89
all 9517
imp 9518 89
+ 9069 142
= 17 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9519 9525
imp 9526 89
imp 9527 89
imp 9515 9528
imp 9529 89
imp 9530 89
imp 386 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9042 568
all 9540
all 9541
= 1723 9064
imp 9543 89
all 9544
imp 9545 89
+ 9069 1721
= 17 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 9546 9552
imp 9553 89
imp 9554 89
imp 9542 9555
imp 9556 89
imp 9557 89
imp 386 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 598 9566
imp 9539 9567
all 9568
all 9569
all 9570
imp 9498 9571
imp 8857 9572
spec 2127 127 2909
spec 9573 17 9574
mp 2277 9575 2909
mp 2278 9576 2909
spec 9497 17 9577
spec 9429 1 9578
spec 9367 5 9579
mp 2343 9580 2909
mp 2292 9581 2909
mp 9176 9293 9582
* 255 506
= 184 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 568
all 9589
all 9590
+ 2235 1
* 127 500
s 9593
* 9594 5
s 9595
= 9592 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 2234
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
imp 9609 89
imp 9591 9610
imp 9611 89
imp 9612 89
imp 386 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
* 255 555
= 184 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 1888
all 9627
all 9628
* 127 391
s 9630
* 9631 5
s 9632
= 2233 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 2231
= 17 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
imp 9646 89
imp 9629 9647
imp 9648 89
imp 9649 89
imp 386 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
all 9658
imp 9341 9659
spec 2265 17 2909
spec 9660 5 9661
mp 2292 9662 2909
spec 9621 127 9663
mp 9150 9583 9664
intro 9665
intro 9666
intro 9667
intro 9668
gen 9669
gen 9670
gen 9671
gen 9672
mp 2352 9123 9673
intro 9674
* 256 391
= 184 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 519
all 9681
all 9682
+ 338 1
* 784 5
s 9685
= 9684 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 337
= 17 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
imp 9699 89
imp 9683 9700
imp 9701 89
imp 9702 89
imp 386 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 2262 9711
all 9712
* 0 500
= 184 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 440
all 9719
all 9720
* 0 127
s 9722
+ 9723 1
* 0 142
s 9725
* 9726 5
s 9727
= 9724 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 9722
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 89
imp 9721 9742
imp 9743 89
imp 9744 89
imp 386 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
ind 2262
imp 888 519
all 9755
all 9756
+ 9726 1
s 7951
= 9758 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 9725
= 17 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 9772 89
imp 9757 9773
imp 9774 89
imp 9775 89
imp 386 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
= 1 5724
refl 2717
law 9786
subst 9785 2717 0 5742 9787
imp 390 519
all 9789
all 9790
imp 9791 457
imp 9792 89
imp 9793 89
imp 386 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
subst 7673 48 0 5731 7675
spec 683 5 2909
subst 9802 0 48 9803 9804
subst 9784 0 2717 9788 9805
mp 9753 9754 9806
imp 888 568
all 9808
all 9809
* 253 255
s 9811
+ 9812 1
= 9813 9759
imp 9814 89
all 9815
imp 9816 89
+ 9764 9811
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 9810 9826
imp 9827 89
imp 9828 89
imp 386 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
+ 17 3963
* 208 17
+ 127 7986
= 9840 1
+ 3963 17
* 6 127
= 1 9843
= 9843 1
* 371 17
* 3736 127
= 9847 1
spec 5851 3963 5852
+ 3782 3963
+ 2933 7986
+ 1 7986
= 9851 9852
refl 9850
law 9854
subst 9853 3782 17 8801 9855
spec 3824 17 8521
subst 9848 9850 9838 9856 9857
subst 9848 9838 9842 9849 9858
= 9843 8781
refl 9839
law 9861
subst 9860 208 371 7848 9862
subst 9845 9846 9842 9859 9863
subst 9844 9839 9842 9864 9862
subst 9841 9842 9839 9865 9849
* 500 506
+ 506 9867
= 184 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 568
all 9873
all 9874
* 142 500
+ 500 9876
s 9877
* 9878 5
s 9879
= 444 9880
imp 9881 89
all 9882
imp 9883 89
* 1 9880
+ 9885 127
= 17 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9884 9891
imp 9892 89
imp 9893 89
imp 9875 9894
imp 9895 89
imp 9896 89
imp 386 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
+ 5 64
* 208 5
= 8795 1
+ 64 5
= 1 8813
= 8813 1
* 371 5
= 8792 1
spec 3836 64 3837
+ 372 64
+ 1 7140
= 8797 9916
refl 9915
law 9918
subst 9917 372 5 3788 9919
spec 3824 5 8521
subst 9913 9915 9906 9920 9921
subst 9913 9906 9909 9914 9922
= 8813 3963
refl 9907
law 9925
subst 9924 208 371 7848 9926
subst 9911 9912 9909 9923 9927
subst 9910 9907 9909 9928 9926
subst 9908 9909 9907 9929 9914
= 184 9867
imp 9931 89
all 9932
imp 9933 89
imp 9934 568
all 9935
all 9936
s 9876
* 9938 5
s 9939
= 444 9940
imp 9941 89
all 9942
imp 9943 89
* 1 9940
+ 9945 127
= 17 9946
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9944 9951
imp 9952 89
imp 9953 89
imp 9937 9954
imp 9955 89
imp 9956 89
imp 386 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
= 2187 9880
imp 9966 89
all 9967
imp 9968 89
+ 9885 2185
= 17 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9969 9975
imp 9976 89
imp 9977 89
imp 9875 9978
imp 9979 89
imp 9980 89
imp 386 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9965 9989
imp 983 1888
all 9991
all 9992
imp 9993 1059
imp 9994 89
imp 9995 89
imp 386 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
+ 555 500
= 184 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 1888
all 10010
all 10011
+ 500 127
s 10013
+ 10014 1
+ 391 142
s 10016
* 10017 5
s 10018
= 10015 10019
imp 10020 89
all 10021
imp 10022 89
* 1 10019
+ 10024 10013
= 17 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10023 10030
imp 10031 89
imp 10032 89
imp 10012 10033
imp 10034 89
imp 10035 89
imp 386 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10004 10044
all 10045
imp 983 8935
all 10047
all 10048
imp 10049 1059
imp 10050 89
imp 10051 89
imp 386 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
+ 1671 500
= 184 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 8935
all 10066
all 10067
+ 506 142
s 10069
* 10070 5
s 10071
= 2187 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 2185
= 17 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
imp 10085 89
imp 10068 10086
imp 10087 89
imp 10088 89
imp 386 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10060 10097
all 10098
all 10099
imp 9341 10100
spec 2221 17 2909
spec 10101 5 10102
mp 2292 10103 2909
spec 10046 3963 10104
spec 9990 64 10105
mp 2262 10106 2909
subst 9905 9906 9907 9930 10107
subst 9837 9838 9839 9866 10108
intro 10109
gen 10110
mp 9713 9807 10111
intro 10112
gen 10113
gen 10114
mp 2266 9675 10115
intro 10116
imp 505 568
all 10118
all 10119
imp 10120 539
imp 10121 89
imp 10122 89
imp 386 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
+ 506 501
= 184 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 568
all 10137
all 10138
+ 500 253
s 10140
* 10141 5
s 10142
= 2187 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 2185
= 17 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
imp 10156 89
imp 10139 10157
imp 10158 89
imp 10159 89
imp 386 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10131 10168
all 10169
imp 2218 10170
all 10171
+ 391 0
= 184 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 519
all 10178
all 10179
+ 255 0
s 10181
* 10182 5
s 10183
= 1723 10184
imp 10185 89
all 10186
imp 10187 89
* 1 10184
+ 10189 1721
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10188 10195
imp 10196 89
imp 10197 89
imp 10180 10198
imp 10199 89
imp 10200 89
imp 386 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 9802 10209
all 10210
ind 2218
+ 506 0
= 184 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 568
all 10218
all 10219
+ 500 0
s 10221
* 10222 5
s 10223
= 2187 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 2185
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
imp 10237 89
imp 10220 10238
imp 10239 89
imp 10240 89
imp 386 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 9791 672
imp 10250 89
imp 10251 89
imp 386 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 390 568
all 10261
all 10262
imp 10263 672
imp 10264 89
imp 10265 89
imp 386 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10263 457
imp 10275 89
imp 10276 89
imp 386 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 4247
imp 10274 10286
imp 390 1888
all 10288
all 10289
= 254 373
imp 10291 89
all 10292
imp 10293 89
+ 378 142
= 17 10295
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 10294 10300
imp 10301 89
imp 10302 89
imp 10290 10303
imp 10304 89
imp 10305 89
imp 386 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10290 457
imp 10315 89
imp 10316 89
imp 386 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 119
imp 10314 10326
all 10327
spec 9289 0 9290
spec 10328 0 10329
spec 10287 1 10330
spec 683 17 2909
mp 10260 10331 10332
mp 9802 10333 2909
+ 10182 1
= 10335 9759
imp 10336 89
all 10337
imp 10338 89
+ 9764 10181
= 17 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 10339 10345
imp 10346 89
imp 10347 89
imp 9810 10348
imp 10349 89
imp 10350 89
imp 386 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
subst 9341 5 3842 6285 2909
subst 10359 17 3844 6193 10360
subst 10249 0 1 10334 10361
intro 10362
gen 10363
mp 10211 10212 10364
imp 1902 89
all 10366
imp 10060 89
all 10368
imp 10369 89
spec 1113 127 2909
spec 10370 5 10371
+ 555 1115
= 184 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 1888
all 10378
all 10379
+ 2189 1
+ 391 256
s 10382
* 10383 5
s 10384
= 10381 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 2188
= 17 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
imp 10398 89
imp 10380 10399
imp 10400 89
imp 10401 89
imp 386 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
+ 555 391
= 184 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 1888
all 10416
all 10417
+ 391 255
s 10419
* 10420 5
s 10421
= 10015 10422
imp 10423 89
all 10424
imp 10425 89
* 1 10422
+ 10427 10013
= 17 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10426 10433
imp 10434 89
imp 10435 89
imp 10418 10436
imp 10437 89
imp 10438 89
imp 386 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 659 607
all 10448
imp 10449 89
+ 1671 1934
= 184 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 8935
all 10456
all 10457
+ 391 127
s 10459
+ 10460 1
s 10132
* 10462 5
s 10463
= 10461 10464
imp 10465 89
all 10466
imp 10467 89
* 1 10464
+ 10469 10459
= 17 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10468 10475
imp 10476 89
imp 10477 89
imp 10458 10478
imp 10479 89
imp 10480 89
imp 386 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10449 209
imp 10450 119
imp 10491 89
imp 10490 10492
imp 1119 1888
all 10494
all 10495
= 254 1125
imp 10497 89
all 10498
imp 10499 89
+ 1130 142
= 17 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
imp 10508 89
imp 10496 10509
imp 10510 89
imp 10511 89
imp 386 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 1830 8935
all 10521
all 10522
imp 10523 1864
imp 10524 89
imp 10525 89
imp 386 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 1938 8935
all 10535
all 10536
imp 10537 2062
imp 10538 89
imp 10539 89
imp 386 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 602 400
imp 395 10549
all 10550
imp 10551 1151
imp 10551 89
imp 10553 1153
imp 10554 89
imp 10552 10555
imp 10556 89
imp 10548 10557
imp 10534 10558
= 59 8970
imp 10560 89
all 10561
imp 10562 89
imp 10563 401
all 10564
imp 10565 421
imp 10565 89
imp 10567 435
imp 10568 89
imp 10566 10569
imp 10570 89
imp 322 10571
imp 3264 10572
all 10573
all 10574
imp 10575 3283
imp 10576 89
imp 10577 89
imp 386 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
s 555
= 184 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 10572
all 10592
all 10593
s 1115
* 10595 5
s 10596
= 444 10597
imp 10598 89
all 10599
imp 10600 89
* 1 10597
+ 10602 127
= 17 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10601 10608
imp 10609 89
imp 10610 89
imp 10594 10611
imp 10612 89
imp 10613 89
imp 386 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 659 400
imp 510 10623
all 10624
imp 10625 1151
imp 10625 89
imp 10627 1153
imp 10628 89
imp 10626 10629
imp 10630 89
imp 10622 10631
imp 10586 10632
all 10633
= 59 9043
imp 10635 89
all 10636
imp 10637 89
imp 10638 401
all 10639
imp 10640 421
imp 10640 89
imp 10642 435
imp 10643 89
imp 10641 10644
imp 10645 89
imp 322 10646
imp 554 10647
all 10648
all 10649
imp 10650 638
imp 10651 89
imp 10652 89
imp 386 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 1119 10647
all 10662
all 10663
imp 10664 1139
imp 10665 89
imp 10666 89
imp 386 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 559 607
all 10676
imp 10677 1151
imp 10677 89
imp 10679 1153
imp 10680 89
imp 10678 10681
imp 10682 89
imp 10675 10683
imp 10661 10684
all 10685
all 10686
spec 1162 142 2909
spec 10687 17 10688
spec 10634 1 10689
spec 10559 5 10690
mp 1902 10691 2909
mp 10520 10692 2909
mp 10491 2909 2909
intro 10694
intro 10695
mp 10493 10693 10696
intro 10697
dne 10698
mp 10450 10699 2909
subst 1242 5 1 10700 3601
imp 888 8935
all 10702
all 10703
+ 10017 1
= 10705 9759
imp 10706 89
all 10707
imp 10708 89
+ 9764 10016
= 17 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
imp 10717 89
imp 10704 10718
imp 10719 89
imp 10720 89
imp 386 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
s 148
+ 142 183
= 2186 1
+ 51 2644
+ 255 276
= 1 10734
= 10734 1
+ 142 3738
+ 255 8136
= 10738 1
+ 51 148
+ 51 2185
= 10741 371
spec 6469 17 6470
refl 10740
law 10744
subst 10742 148 2644 10743 10745
+ 255 371
+ 51 6056
= 10747 10748
+ 500 8
+ 5 6081
= 10750 10751
all 10752
spec 34 142 2909
spec 10753 51 10754
spec 10749 17 10755
subst 10739 10740 10733 10746 10756
= 10734 6056
= 276 1
spec 5851 51 5852
= 1 8164
= 8164 1
= 8169 208
refl 3845
law 10764
subst 10763 3844 17 5729 10765
addS 17 0
law 10767
subst 10762 3845 183 10766 10768
refl 3839
law 10770
subst 10761 3839 183 10769 10771
subst 10759 3839 3738 10760 10772
refl 10731
law 10774
subst 10758 183 3738 10773 10775
subst 10736 10737 10733 10757 10776
subst 10735 10731 10733 10777 10775
+ 2644 51
+ 6347 51
= 10780 1
+ 17 8138
+ 127 371
+ 51 128
= 10783 10784
spec 6401 51 6402
spec 10785 142 10786
+ 17 8166
+ 255 51
+ 127 10789
= 10790 128
spec 6469 51 6470
refl 10788
law 10793
subst 10791 8166 8138 10792 10794
spec 6493 51 6494
subst 10781 10788 10782 10795 10796
subst 10781 10782 10733 10787 10797
s 2644
= 1 10780
+ 2644 0
s 10801
+ 6347 0
s 10803
= 10804 208
add0 2644
law 10806
refl 10802
law 10808
subst 10805 10801 2644 10807 10809
addS 2644 0
law 10811
subst 10781 10802 10799 10810 10812
refl 10779
law 10814
subst 10800 10779 10799 10813 10815
= 2186 208
refl 10730
law 10818
subst 10817 148 2644 10743 10819
subst 10732 10799 10779 10816 10820
subst 10732 10779 10733 10798 10821
subst 10732 10733 10731 10778 10822
+ 1671 506
s 10824
= 184 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 8935
all 10830
all 10831
s 2177
s 10833
* 10834 5
s 10835
= 444 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 127
= 17 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
imp 10849 89
imp 10832 10850
imp 10851 89
imp 10852 89
imp 386 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
refl 128
law 10862
= 59 2188
imp 10864 89
all 10865
imp 10866 89
imp 10867 400
imp 659 10868
all 10869
imp 10870 89
= 184 10824
imp 10872 89
all 10873
imp 10874 89
imp 10875 8935
all 10876
all 10877
* 10833 5
s 10879
= 444 10880
imp 10881 89
all 10882
imp 10883 89
* 1 10880
+ 10885 127
= 17 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10884 10891
imp 10892 89
imp 10893 89
imp 10878 10894
imp 10895 89
imp 10896 89
imp 386 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 59 10419
imp 10906 89
all 10907
imp 10908 89
imp 10909 400
imp 395 10910
all 10911
imp 10912 89
imp 10913 10861
imp 10905 10914
imp 983 10572
all 10916
all 10917
imp 10918 1059
imp 10919 89
imp 10920 89
imp 386 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 505 10572
all 10930
all 10931
imp 10932 539
imp 10933 89
imp 10934 89
imp 386 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 514 10943
imp 10929 10944
all 10945
spec 1077 142 2909
spec 10946 148 10947
spec 10915 128 10948
mp 10447 10949 2909
imp 10870 10449
imp 10449 10870
imp 10952 89
imp 10951 10953
+ 391 17
= 59 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 400
imp 395 10960
all 10961
imp 395 1177
all 10963
imp 10962 10964
imp 10964 10962
imp 10966 89
imp 10965 10967
imp 10968 89
spec 2147 142 2909
spec 10969 17 10970
mp 10951 2909 2909
intro 10972
intro 10973
mp 10954 10971 10974
intro 10975
dne 10976
mp 10870 10977 2909
mp 10449 2909 10978
intro 10979
mp 10871 10950 10980
subst 10861 128 128 10863 10981
subst 10729 10730 10731 10823 10982
subst 10489 1 5 10701 10983
mp 10410 2909 10984
intro 10985
mp 10490 2909 2909
intro 10987
intro 10988
mp 10493 10693 10989
intro 10990
dne 10991
mp 10449 10992 2909
subst 1242 5 208 10993 3601
+ 391 253
s 10995
+ 10996 1
= 10997 9759
imp 10998 89
all 10999
imp 11000 89
+ 9764 10995
= 17 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11001 11007
imp 11008 89
imp 11009 89
imp 10704 11010
imp 11011 89
imp 11012 89
imp 386 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
s 128
+ 127 208
s 6061
= 11024 1
+ 51 5850
+ 142 6
= 1 11027
= 11027 1
+ 142 3736
= 11030 1
+ 51 6061
= 11032 371
spec 6411 1 6412
refl 10784
law 11035
subst 11033 128 5850 11034 11036
+ 142 371
+ 51 143
= 11038 11039
+ 255 8
+ 5 6056
= 11041 11042
all 11043
spec 34 127 2909
spec 11044 51 11045
spec 11040 1 11046
subst 11031 10784 11026 11037 11047
= 11027 143
refl 11023
law 11050
subst 11049 208 371 7848 11051
subst 11029 10783 11026 11048 11052
subst 11028 11023 11026 11053 11051
+ 5850 51
+ 5813 51
= 11056 1
+ 1 8136
+ 5 371
= 11059 3765
spec 34 1 2909
spec 33 51 11061
spec 11060 127 11062
+ 1 8164
+ 5 8166
= 11065 8
refl 11064
law 11067
subst 11066 8164 8136 8165 11068
+ 5813 1
= 11070 6399
spec 23 1 2909
spec 22 127 11072
spec 11071 51 11073
subst 11057 11064 11058 11069 11074
subst 11057 11058 11026 11063 11075
s 5850
= 1 11056
+ 5850 0
s 11079
+ 5813 0
s 11081
= 11082 208
add0 5850
law 11084
refl 11080
law 11086
subst 11083 11079 5850 11085 11087
addS 5850 0
law 11089
subst 11057 11080 11077 11088 11090
refl 11055
law 11092
subst 11078 11055 11077 11091 11093
= 11024 208
refl 11022
law 11096
subst 11095 128 5850 11034 11097
subst 11025 11077 11055 11094 11098
subst 11025 11055 11026 11076 11099
subst 11025 11026 11023 11054 11100
= 1080 10836
imp 11102 89
all 11103
imp 11104 89
+ 10841 276
= 17 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11105 11111
imp 11112 89
imp 11113 89
imp 10832 11114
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
imp 10912 11125
imp 10905 11126
imp 10932 1093
imp 11128 89
imp 11129 89
imp 386 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 512 11138
imp 10929 11139
all 11140
spec 1108 142 2909
spec 11141 148 11142
spec 11127 128 11143
mp 10447 11144 2909
mp 10952 2909 2909
intro 11146
intro 11147
mp 10954 10971 11148
intro 11149
dne 11150
mp 10449 11151 2909
mp 10870 11145 11152
subst 10861 11022 11023 11101 11153
subst 11021 10730 10731 10823 11154
subst 10489 208 5 10994 11155
mp 10410 2909 11156
intro 11157
mp 10450 10986 11158
intro 11159
dne 11160
intro 11161
imp 10523 9330
imp 11163 89
imp 11164 89
imp 386 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
= 10461 10880
imp 11174 89
all 11175
imp 11176 89
+ 10885 10459
= 17 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 89
imp 10878 11186
imp 11187 89
imp 11188 89
imp 386 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11173 11197
spec 11198 1 2909
mp 1902 11199 2909
mp 10447 11162 11200
mp 10410 2909 11201
intro 11202
gen 11203
mp 10367 10372 11204
intro 11205
dne 11206
intro 11207
gen 11208
intro 11209
gen 11210
mp 10172 10365 11211
intro 11212
gen 11213
gen 11214
mp 2222 10117 11215
intro 11216
= 59 1721
imp 11218 89
all 11219
imp 11220 89
imp 11221 400
imp 606 11222
spec 11223 1 2909
mp 399 11224 2909
= 70 6061
imp 11226 89
all 11227
imp 11228 89
imp 1167 11229
imp 4211 11230
spec 2132 1 2909
spec 2131 17 11232
spec 11231 5 11233
mp 399 11234 2909
mp 731 11235 2909
mp 2138 11225 11236
intro 11237
intro 11238
gen 11239
intro 11240
mp 2142 2909 11241
spec 1071 1 2909
mp 399 11243 2909
imp 11229 1167
imp 4211 11245
spec 1290 1 2909
spec 1289 17 11247
spec 11246 5 11248
mp 399 11249 2909
mp 2138 11250 2909
mp 731 11244 11251
intro 11252
intro 11253
gen 11254
intro 11255
mp 2143 11242 11256
intro 11257
gen 11258
gen 11259
mp 2148 11217 11260
intro 11261
= 1344 2134
imp 11263 89
all 11264
imp 11265 89
= 1344 17
imp 11267 89
all 11268
= 1311 1721
imp 11270 89
all 11271
imp 11272 89
* 142 8
= 11274 2134
spec 11271 8 2909
* 255 18
= 11277 1
+ 1342 1344
+ 5061 1309
= 11280 1
= 1310 143
refl 1354
law 11283
subst 11282 1344 17 2909 11284
+ 1 1309
= 11280 11286
refl 11279
law 11288
subst 11287 1342 127 2909 11289
subst 11281 1354 2134 11285 11290
* 255 25
+ 5061 1311
= 11292 11293
* 500 8
+ 2766 2768
= 11295 11296
all 11297
spec 74 142 2909
spec 11298 5 11299
spec 11294 1 11300
subst 11278 11279 2134 11291 11301
mp 11275 11276 11302
intro 11303
mp 11273 2909 11304
intro 11305
gen 11306
mp 11269 2909 11307
intro 11308
dne 11309
mp 11266 2909 11310
intro 11311
gen 11312
mp 704 2909 11313
intro 11314
dne 11315
intro 11316
intro 11317
gen 11318
gen 11319
gen 11320
mp 2133 11262 11321
intro 11322
* 555 1115
= 184 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 1685
all 11329
all 11330
* 391 256
s 11332
* 11333 5
s 11334
= 254 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 142
= 17 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 89
imp 11331 11349
imp 11350 89
imp 11351 89
imp 386 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11328 568
all 11361
all 11362
= 1723 11335
imp 11364 89
all 11365
imp 11366 89
+ 11340 1721
= 17 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11367 11373
imp 11374 89
imp 11375 89
imp 11363 11376
imp 11377 89
imp 11378 89
imp 386 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 1150 11387
imp 11360 11388
all 11389
all 11390
imp 1751 11391
all 11392
* 506 0
= 184 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 2311
all 11399
all 11400
* 500 0
s 11402
* 11403 5
s 11404
= 254 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 142
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 89
imp 11401 11419
imp 11420 89
imp 11421 89
imp 386 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11398 519
all 11431
all 11432
= 1723 11405
imp 11434 89
all 11435
imp 11436 89
+ 11410 1721
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 89
imp 11433 11446
imp 11447 89
imp 11448 89
imp 386 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 9802 11457
imp 11430 11458
all 11459
all 11460
ind 1751
imp 554 1685
all 11463
all 11464
imp 11465 638
imp 11466 89
imp 11467 89
imp 386 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
= 1723 573
imp 11477 89
all 11478
imp 11479 89
+ 578 1721
= 17 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 11480 11486
imp 11487 89
imp 11488 89
imp 571 11489
imp 11490 89
imp 11491 89
imp 386 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 10285 11500
imp 11476 11501
all 11502
all 11503
= 1 5007
refl 5003
law 11506
subst 11505 5003 0 5016 11507
= 1 18
= 13 5
imp 390 2311
all 11511
all 11512
imp 11513 10303
imp 11514 89
imp 11515 89
imp 386 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 390 1685
all 11525
all 11526
imp 11527 457
imp 11528 89
imp 11529 89
imp 386 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 206
spec 470 757 2909
spec 11539 5 11540
mp 11524 11541 2909
subst 1242 5 0 11542 3601
spec 3 1 2909
subst 11510 0 5 11543 11544
subst 11509 8 1 11545 6287
subst 10285 1 8 11546 2909
intro 11547
intro 11548
gen 11549
gen 11550
subst 11504 0 5003 11508 11551
mp 11461 11462 11552
= 127 208
imp 11554 89
all 11555
spec 213 17 2909
mp 1657 7159 7101
mp 874 7153 11558
mp 5270 11559 7164
intro 11560
mp 1542 11557 11561
* 1671 1934
= 184 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 1845
all 11568
all 11569
* 506 501
s 11571
* 11572 5
s 11573
= 254 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 142
= 17 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
imp 11587 89
imp 11570 11588
imp 11589 89
imp 11590 89
imp 386 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11567 1888
all 11600
all 11601
= 1723 11574
imp 11603 89
all 11604
imp 11605 89
+ 11579 1721
= 17 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11606 11612
imp 11613 89
imp 11614 89
imp 11602 11615
imp 11616 89
imp 11617 89
imp 386 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 2073 11626
imp 11599 11627
all 11628
all 11629
imp 554 8984
all 11631
all 11632
imp 11633 638
imp 11634 89
imp 11635 89
imp 386 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 10591 8935
all 11645
all 11646
imp 11647 10611
imp 11648 89
imp 11649 89
imp 386 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 9263 11489
imp 11659 89
imp 11660 89
imp 386 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11658 11669
imp 11644 11670
all 11671
all 11672
+ 163 208
* 127 6
+ 3963 6
= 11676 3862
refl 127
law 11678
subst 2271 127 208 2909 11679
+ 8813 6
= 11681 1
+ 1 9909
+ 51 11683
* 208 6
* 6 183
= 1 11686
= 11686 1
* 371 3736
* 3736 3738
= 11690 1
+ 1 64
+ 3736 11692
+ 5 7140
+ 3738 11694
= 11695 1
+ 5 11692
+ 51 11697
+ 17 11694
+ 51 11699
= 11700 371
= 11699 1
+ 1 9906
+ 5 8795
= 11704 8
refl 11703
law 11706
subst 11705 9906 9909 9914 11707
spec 3755 1 3756
spec 32 64 11709
subst 11702 11703 11683 11708 11710
refl 11698
law 11712
subst 11701 11697 11683 11711 11713
spec 3763 11692 3769
subst 11696 11698 11684 11714 11715
* 1 3736
+ 3772 11717
* 5 3738
+ 3774 11719
= 11720 1
+ 3736 11717
+ 3738 11719
= 11723 3762
= 11719 1
+ 52 64
+ 8483 7140
= 11727 9916
refl 11726
law 11729
subst 11728 52 1 8487 11730
spec 8493 5 8495
subst 11725 11726 11692 11731 11732
refl 11722
law 11734
subst 11724 11717 11692 11733 11735
+ 1 11719
= 11720 11737
refl 11718
law 11739
subst 11738 3772 3736 3809 11740
subst 11721 11722 11693 11736 11741
spec 3824 3736 8521
subst 11691 11718 11693 11742 11743
subst 11691 11693 11684 11716 11744
* 371 6
* 3736 183
= 11747 3822
refl 11746
law 11749
subst 11748 6 3736 3858 11750
= 11686 3862
refl 11685
law 11753
subst 11752 208 371 7848 11754
subst 11688 11746 11689 11751 11755
subst 11688 11689 11684 11745 11756
subst 11687 11685 11684 11757 11754
+ 9909 371
+ 8771 3736
= 11760 1
+ 51 13
+ 64 11762
+ 51 5900
+ 7140 11764
= 11765 1
+ 64 13
+ 51 11767
+ 7140 5900
+ 51 11769
= 11770 371
+ 7140 8
+ 7140 1
+ 5 11773
= 11772 11774
+ 1575 8
+ 5 8773
= 11776 11777
all 11778
spec 34 64 2909
spec 11779 1 11780
spec 11775 5 11781
refl 11768
law 11783
subst 11771 11767 11683 11782 11784
+ 7140 371
+ 51 11773
= 11786 11787
spec 11779 51 11780
spec 11788 13 11789
subst 11766 11768 11684 11785 11790
+ 64 11059
+ 17 3736
+ 7140 11793
= 11794 11773
= 11793 1
+ 51 18
= 11797 371
spec 3836 1 3837
refl 3765
law 11800
subst 11798 8 13 11799 11801
spec 3751 1 3757
subst 11796 3765 11762 11802 11803
refl 11792
law 11805
subst 11795 11059 11762 11804 11806
+ 8771 1
+ 7140 25
= 11808 11809
+ 1575 5
+ 11811 1
= 11812 11776
all 11813
spec 23 64 2909
spec 11814 5 11815
spec 11810 371 11816
subst 11761 11792 11763 11807 11817
subst 11761 11763 11684 11791 11818
+ 9909 208
+ 8771 6
= 11821 11808
refl 11820
law 11823
subst 11822 208 371 7848 11824
+ 1 6
= 11681 11826
+ 9907 208
refl 11828
law 11829
subst 11827 9907 9909 9928 11830
subst 11682 11820 11759 11825 11831
subst 11682 11759 11684 11819 11832
subst 11682 11684 11685 11758 11833
subst 11677 208 127 11680 11834
* 1831 555
+ 11836 1115
= 184 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 8984
all 11842
all 11843
+ 1666 256
s 11845
* 11846 5
s 11847
= 254 11848
imp 11849 89
all 11850
imp 11851 89
* 1 11848
+ 11853 142
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
imp 11861 89
imp 11844 11862
imp 11863 89
imp 11864 89
imp 386 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11841 8935
all 11874
all 11875
= 1723 11848
imp 11877 89
all 11878
imp 11879 89
+ 11853 1721
= 17 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11880 11886
imp 11887 89
imp 11888 89
imp 11876 11889
imp 11890 89
imp 11891 89
imp 386 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11658 11900
imp 11873 11901
all 11902
all 11903
imp 1447 11904
= 184 2011
imp 11906 89
all 11907
imp 11908 89
imp 11909 1845
all 11910
all 11911
s 2020
* 11913 5
s 11914
= 254 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 142
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
imp 11928 89
imp 11912 11929
imp 11930 89
imp 11931 89
imp 386 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 1905 9330
imp 11941 89
imp 11942 89
imp 386 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11909 1888
all 11952
all 11953
= 1723 11915
imp 11955 89
all 11956
imp 11957 89
+ 11920 1721
= 17 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11958 11964
imp 11965 89
imp 11966 89
imp 11954 11967
imp 11968 89
imp 11969 89
imp 386 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11951 11978
imp 11940 11979
all 11980
all 11981
* 8970 506
+ 11983 1115
= 184 11984
imp 11985 89
all 11986
imp 11987 89
* 9043 8970
= 59 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 401
all 11994
imp 11995 421
imp 11995 89
imp 11997 435
imp 11998 89
imp 11996 11999
imp 12000 89
imp 322 12001
imp 11988 12002
all 12003
all 12004
* 1671 500
+ 12006 256
s 12007
* 12008 5
s 12009
= 254 12010
imp 12011 89
all 12012
imp 12013 89
* 1 12010
+ 12015 142
= 17 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12014 12021
imp 12022 89
imp 12023 89
imp 12005 12024
imp 12025 89
imp 12026 89
imp 386 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 1938 10572
all 12036
all 12037
imp 12038 2062
imp 12039 89
imp 12040 89
imp 386 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 11988 10572
all 12050
all 12051
= 1723 12010
imp 12053 89
all 12054
imp 12055 89
+ 12015 1721
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12056 12062
imp 12063 89
imp 12064 89
imp 12052 12065
imp 12066 89
imp 12067 89
imp 386 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12049 12076
imp 12035 12077
all 12078
all 12079
imp 4815 12080
all 12081
imp 9497 12082
imp 8847 12083
imp 8857 12084
= 2768 17
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
+ 9044 1115
= 184 12091
imp 12092 89
all 12093
imp 12094 89
v n14
* 12096 1671
= 59 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 401
all 12102
imp 12103 421
imp 12103 89
imp 12105 435
imp 12106 89
imp 12104 12107
imp 12108 89
imp 322 12109
imp 12095 12110
all 12111
all 12112
* 1831 500
+ 12114 256
s 12115
* 12116 5
s 12117
= 254 12118
imp 12119 89
all 12120
imp 12121 89
* 1 12118
+ 12123 142
= 17 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12122 12129
imp 12130 89
imp 12131 89
imp 12113 12132
imp 12133 89
imp 12134 89
imp 386 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12095 1888
all 12144
all 12145
= 1723 12118
imp 12147 89
all 12148
imp 12149 89
+ 12123 1721
= 17 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 12150 12156
imp 12157 89
imp 12158 89
imp 12146 12159
imp 12160 89
imp 12161 89
imp 386 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 2073 12170
imp 12143 12171
all 12172
all 12173
imp 4870 12174
all 12175
imp 9570 12176
imp 12090 12177
imp 8868 12178
all 12179
spec 2111 127 2909
spec 12180 17 12181
spec 12085 5 12182
mp 2277 12183 2909
mp 2278 12184 2909
mp 11982 12185 2909
spec 11905 1 12186
spec 7819 127 7820
mp 2353 12188 11680
mp 1406 12187 12189
subst 11673 11674 11675 11835 12190
mp 11630 2909 12191
intro 12192
gen 12193
mp 11556 11562 12194
intro 12195
dne 12196
intro 12197
gen 12198
mp 11393 11553 12199
intro 12200
intro 12201
gen 12202
gen 12203
mp 2128 11323 12204
intro 12205
= 405 142
imp 12207 89
all 12208
imp 12209 89
+ 2011 10595
= 184 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 1845
all 12216
all 12217
+ 2020 1123
s 12219
* 12220 5
s 12221
= 254 12222
imp 12223 89
all 12224
imp 12225 89
* 1 12222
+ 12227 142
= 17 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 12226 12233
imp 12234 89
imp 12235 89
imp 12218 12236
imp 12237 89
imp 12238 89
imp 386 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12215 1888
all 12248
all 12249
= 1723 12222
imp 12251 89
all 12252
imp 12253 89
+ 12227 1721
= 17 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12254 12260
imp 12261 89
imp 12262 89
imp 12250 12263
imp 12264 89
imp 12265 89
imp 386 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 2073 12274
imp 12247 12275
all 12276
all 12277
imp 12210 12278
imp 2105 12279
all 12280
+ 1666 51
= 184 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 1685
all 12287
all 12288
+ 1689 51
s 12290
* 12291 5
s 12292
= 254 12293
imp 12294 89
all 12295
imp 12296 89
* 1 12293
+ 12298 142
= 17 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12297 12304
imp 12305 89
imp 12306 89
imp 12289 12307
imp 12308 89
imp 12309 89
imp 386 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12286 568
all 12319
all 12320
= 1723 12293
imp 12322 89
all 12323
imp 12324 89
+ 12298 1721
= 17 12326
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12325 12331
imp 12332 89
imp 12333 89
imp 12321 12334
imp 12335 89
imp 12336 89
imp 386 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 1150 12345
imp 12318 12346
all 12347
all 12348
imp 874 12349
ind 2105
imp 554 1845
all 12352
all 12353
imp 12354 638
imp 12355 89
imp 12356 89
imp 386 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 1891 11489
imp 12366 89
imp 12367 89
imp 386 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 2073 12376
imp 12365 12377
all 12378
all 12379
+ 70 51
= 7952 1
+ 51 3963
= 1 7978
= 7978 1
+ 3963 51
+ 7986 1
= 12387 9852
spec 15 3963 2909
spec 12388 51 12389
= 7978 3941
= 701 8781
spec 66 17 2909
spec 12392 1 12393
refl 12381
law 12395
subst 12391 70 3963 12394 12396
subst 12385 12386 12383 12390 12397
subst 12384 12381 12383 12398 12396
s 3963
= 1 7990
= 7990 1
+ 3963 0
s 12403
= 8011 208
add0 3963
law 12406
refl 12404
law 12408
subst 12405 12403 3963 12407 12409
addS 3963 0
law 12411
subst 12402 12404 12400 12410 12412
refl 12386
law 12414
subst 12401 12386 12400 12413 12415
= 7952 208
refl 802
law 12418
subst 12417 70 3963 12394 12419
subst 12382 12400 12386 12416 12420
subst 12382 12386 12383 12390 12421
subst 12382 12383 12381 12399 12422
* 1671 391
= 184 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 1845
all 12429
all 12430
* 506 255
s 12432
* 12433 5
s 12434
= 254 12435
imp 12436 89
all 12437
imp 12438 89
* 1 12435
+ 12440 142
= 17 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 12439 12446
imp 12447 89
imp 12448 89
imp 12431 12449
imp 12450 89
imp 12451 89
imp 386 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12428 1888
all 12461
all 12462
= 1723 12435
imp 12464 89
all 12465
imp 12466 89
+ 12440 1721
= 17 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 12475 89
imp 12463 12476
imp 12477 89
imp 12478 89
imp 386 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 1902 12487
imp 12460 12488
all 12489
all 12490
s 12424
= 184 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 1845
all 12497
all 12498
s 12433
* 12500 5
s 12501
= 254 12502
imp 12503 89
all 12504
imp 12505 89
* 1 12502
+ 12507 142
= 17 12508
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 12506 12513
imp 12514 89
imp 12515 89
imp 12499 12516
imp 12517 89
imp 12518 89
imp 386 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 10496 1139
imp 12528 89
imp 12529 89
imp 386 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12496 1888
all 12539
all 12540
= 1723 12502
imp 12542 89
all 12543
imp 12544 89
+ 12507 1721
= 17 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12553 89
imp 12541 12554
imp 12555 89
imp 12556 89
imp 386 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12538 12565
imp 12527 12566
all 12567
all 12568
imp 12491 12569
imp 2278 12570
imp 2277 12571
= 1311 17
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
* 8970 555
= 59 12578
imp 12579 89
all 12580
imp 12581 89
imp 12582 401
all 12583
imp 12584 421
imp 12584 89
imp 12586 435
imp 12587 89
imp 12585 12588
imp 12589 89
imp 322 12590
imp 9434 12591
all 12592
all 12593
imp 12594 9455
imp 12595 89
imp 12596 89
imp 386 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 9434 568
all 12606
all 12607
imp 12608 9482
imp 12609 89
imp 12610 89
imp 386 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 598 12619
imp 12605 12620
all 12621
all 12622
s 9430
= 184 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 12591
all 12629
all 12630
s 9439
* 12632 5
s 12633
= 254 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 142
= 17 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
imp 12647 89
imp 12631 12648
imp 12649 89
imp 12650 89
imp 386 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12628 568
all 12660
all 12661
= 1723 12634
imp 12663 89
all 12664
imp 12665 89
+ 12639 1721
= 17 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12666 12672
imp 12673 89
imp 12674 89
imp 12662 12675
imp 12676 89
imp 12677 89
imp 386 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 1150 12686
imp 12659 12687
all 12688
all 12689
imp 12623 12690
imp 12577 12691
imp 8857 12692
all 12693
spec 1823 17 2909
spec 12694 5 12695
spec 12572 1 12696
mp 1664 12697 2909
mp 1665 12698 2909
mp 1751 12699 2909
subst 12380 802 12381 12423 12700
intro 12701
mp 12350 12351 12702
s 11674
s 208
+ 163 12705
+ 161 6
s 12707
= 12708 1
+ 51 9852
+ 51 12710
+ 161 404
= 1 12712
= 12712 1
+ 7986 6719
+ 51 3736
+ 1570 12716
= 12717 1
+ 7986 371
+ 51 12719
+ 1570 3736
+ 51 12721
= 12722 371
= 12721 1
+ 51 12387
+ 1570 5
+ 51 12726
= 12727 371
spec 7993 1 7994
refl 12725
law 12730
subst 12728 12387 9852 12729 12731
+ 1570 371
+ 51 7991
= 12733 12734
+ 2234 8
+ 2234 1
+ 5 12737
= 12736 12738
all 12739
spec 34 7986 2909
spec 12740 51 12741
spec 12735 1 12742
subst 12724 12725 12710 12732 12743
refl 12720
law 12745
subst 12723 12719 12710 12744 12746
spec 12735 371 12742
subst 12718 12720 12711 12747 12748
+ 7986 12705
+ 1570 404
= 12751 7991
= 404 1
+ 371 51
+ 3736 51
= 12755 1
+ 51 3941
+ 51 3835
= 12758 371
refl 12757
law 12760
subst 12759 3941 371 7825 12761
spec 3766 51 8471
subst 12756 12757 6719 12762 12763
s 371
= 1 12755
+ 371 0
s 12767
+ 3736 0
s 12769
= 12770 208
add0 371
law 12772
refl 12768
law 12774
subst 12771 12767 371 12773 12775
addS 371 0
law 12777
subst 12756 12768 12765 12776 12778
refl 12754
law 12780
subst 12766 12754 12765 12779 12781
= 404 208
refl 12705
law 12784
subst 12783 208 371 7848 12785
subst 12753 12765 12754 12782 12786
subst 12753 12754 6719 12764 12787
refl 12750
law 12789
subst 12752 12705 6719 12788 12790
+ 1 404
= 12712 12792
refl 12706
law 12794
subst 12793 163 7986 8000 12795
subst 12714 12750 12715 12791 12796
subst 12714 12715 12711 12749 12797
subst 12713 12706 12711 12798 12795
+ 12710 51
+ 5 1570
+ 51 12801
+ 12802 51
= 12803 1
+ 9852 51
+ 51 12805
+ 12801 51
+ 51 12807
= 12808 371
= 12807 1
+ 1 7987
spec 11060 7986 11062
+ 1 7990
+ 5 8007
= 12814 8
refl 12813
law 12816
subst 12815 7990 7987 7995 12817
+ 12801 1
+ 5 7991
= 12819 12820
spec 22 7986 11072
spec 12821 51 12822
subst 12810 12813 12811 12818 12823
subst 12810 12811 12710 12812 12824
refl 12806
law 12826
subst 12809 12805 12710 12825 12827
+ 12802 1
+ 51 12819
= 12829 12830
spec 3767 9852 3768
spec 12831 51 12832
subst 12804 12806 12711 12828 12833
s 12710
= 1 12803
+ 12710 0
s 12837
+ 12802 0
s 12839
= 12840 208
add0 12710
law 12842
refl 12838
law 12844
subst 12841 12837 12710 12843 12845
addS 12710 0
law 12847
subst 12804 12838 12835 12846 12848
refl 12800
law 12850
subst 12836 12800 12835 12849 12851
= 12708 208
= 12707 1
+ 7986 208
+ 1570 6
= 12856 7991
refl 12855
law 12858
subst 12857 208 371 7848 12859
= 12707 11826
refl 11674
law 12862
subst 12861 163 7986 8000 12863
subst 12854 12855 12719 12860 12864
subst 12854 12719 12710 12744 12865
refl 12704
law 12867
subst 12853 11674 12710 12866 12868
subst 12709 12835 12800 12852 12869
subst 12709 12800 12711 12834 12870
subst 12709 12711 12706 12799 12871
+ 7918 183
= 59 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 400
imp 602 12878
all 12879
+ 7937 276
= 59 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 400
imp 659 12886
all 12887
+ 11836 1934
= 184 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 8984
all 12894
all 12895
+ 1666 501
s 12897
* 12898 5
s 12899
= 254 12900
imp 12901 89
all 12902
imp 12903 89
* 1 12900
+ 12905 142
= 17 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12904 12911
imp 12912 89
imp 12913 89
imp 12896 12914
imp 12915 89
imp 12916 89
imp 386 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12893 8935
all 12926
all 12927
= 1723 12900
imp 12929 89
all 12930
imp 12931 89
+ 12905 1721
= 17 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12932 12938
imp 12939 89
imp 12940 89
imp 12928 12941
imp 12942 89
imp 12943 89
imp 386 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 9285 12952
imp 12925 12953
all 12954
all 12955
s 12889
= 184 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 8984
all 12962
all 12963
s 12898
* 12965 5
s 12966
= 254 12967
imp 12968 89
all 12969
imp 12970 89
* 1 12967
+ 12972 142
= 17 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12971 12978
imp 12979 89
imp 12980 89
imp 12964 12981
imp 12982 89
imp 12983 89
imp 386 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12961 8935
all 12993
all 12994
= 1723 12967
imp 12996 89
all 12997
imp 12998 89
+ 12972 1721
= 17 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 89
imp 12995 13008
imp 13009 89
imp 13010 89
imp 386 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 9285 13019
imp 12992 13020
all 13021
all 13022
imp 12956 13023
imp 12888 13024
imp 1830 12002
all 13026
all 13027
imp 13028 1864
imp 13029 89
imp 13030 89
imp 386 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 554 10572
all 13040
all 13041
imp 13042 587
imp 13043 89
imp 13044 89
imp 386 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 1830 10572
all 13054
all 13055
imp 13056 1918
imp 13057 89
imp 13058 89
imp 386 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13053 13067
imp 13039 13068
all 13069
all 13070
imp 1938 12002
all 13072
all 13073
imp 13074 1958
imp 13075 89
imp 13076 89
imp 386 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 12038 1985
imp 13086 89
imp 13087 89
imp 386 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13053 13096
imp 13085 13097
all 13098
all 13099
imp 13071 13100
imp 403 13101
all 13102
imp 1830 12110
all 13104
all 13105
imp 13106 1864
imp 13107 89
imp 13108 89
imp 386 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 1930
all 13118
all 13119
imp 1938 12110
all 13121
all 13122
imp 13123 1958
imp 13124 89
imp 13125 89
imp 386 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 1997
all 13135
all 13136
imp 13120 13137
imp 512 13138
all 13139
all 13140
spec 2005 127 2909
spec 13141 17 13142
spec 13103 11674 13143
spec 13025 6 13144
= 1311 12873
imp 13146 89
all 13147
imp 13148 89
= 8300 183
imp 13150 89
all 13151
imp 13152 89
spec 196 6 2909
= 6056 183
imp 13155 89
all 13156
imp 13157 89
= 8300 255
imp 13159 89
all 13160
imp 13161 89
= 1080 500
imp 13163 89
all 13164
imp 13165 89
= 6081 5
imp 13167 89
all 13168
imp 13169 89
imp 13170 8395
imp 13166 13171
= 8336 17
imp 13173 89
all 13174
imp 13175 89
= 8336 5
imp 13177 89
all 13178
imp 13179 89
imp 123 13180
imp 13176 13181
all 13182
spec 140 404 2909
spec 13183 142 13184
spec 13172 6 13185
mp 13162 13186 2909
= 6 0
imp 13188 89
= 1311 183
imp 13190 89
all 13191
imp 13192 89
imp 207 13170
imp 6146 13194
spec 2009 142 2909
spec 13195 6 13196
= 1311 7918
imp 13198 89
all 13199
imp 13200 89
= 2768 7937
imp 13202 89
all 13203
imp 13204 89
= 2768 8097
imp 13206 89
all 13207
imp 13208 89
imp 13209 6146
imp 13205 13210
= 4830 17
imp 13212 89
all 13213
imp 13214 89
= 4830 18
imp 13216 89
all 13217
imp 13218 89
= 4830 5
imp 13220 89
all 13221
imp 13222 89
imp 13219 13223
imp 13215 13224
all 13225
spec 1290 142 2909
spec 13226 161 13227
spec 13211 6 13228
= 161 161
spec 13199 17 2909
refl 161
law 13232
mp 13230 13231 13233
intro 13234
mp 13201 13229 13235
mp 13149 13236 2909
mp 13193 13197 13237
nz 5
law 13239
mp 13189 13238 13240
mp 13158 13187 13241
mp 13153 13154 13242
intro 13243
mp 8854 2909 2909
intro 13245
intro 13246
mp 8856 2909 13247
intro 13248
dne 13249
spec 8853 1 13250
mp 602 13251 2909
mp 1658 13252 2909
subst 12885 1 142 13253 2909
mp 13149 13244 13254
intro 13255
dne 13256
intro 13257
intro 13258
gen 13259
mp 12880 13145 13260
= 7 404
imp 13262 89
all 13263
imp 13264 89
= 184 406
imp 13266 89
all 13267
imp 13268 89
= 8300 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 201
imp 13269 13274
spec 5903 12705 5904
spec 13275 127 13276
spec 190 1 2909
spec 189 208 13278
spec 117 1 2909
mp 117 13279 13280
mp 13265 13277 13281
mp 12210 13282 2909
mp 1406 2909 13283
mp 2104 13261 13284
subst 11673 12704 12706 12872 13285
intro 13286
intro 13287
gen 13288
mp 12281 12703 13289
intro 13290
intro 13291
intro 13292
gen 13293
gen 13294
gen 13295
mp 2112 12206 13296
intro 13297
+ 163 1
= 13299 17
imp 13300 89
all 13301
imp 13302 89
= 128 163
imp 13304 89
all 13305
imp 13306 89
= 143 161
imp 13308 89
all 13309
imp 13310 89
= 162 5
imp 13312 89
all 13313
imp 13314 89
imp 13315 936
imp 13311 13316
= 6056 17
imp 13318 89
all 13319
imp 13320 89
imp 123 6060
imp 13321 13322
all 13323
spec 140 17 2909
spec 13324 70 13325
spec 13317 5 13326
= 143 1342
imp 13328 89
all 13329
imp 13330 89
imp 692 13331
spec 722 17 2909
spec 13332 1 13333
mp 692 13334 6660
mp 13307 13327 13335
= 163 1
imp 13337 13315
spec 125 70 2909
spec 13338 5 13339
mp 1164 13340 2909
mp 13303 13336 13341
intro 13342
mul0 17
law 13344
= 163 701
refl 70
law 13347
subst 13346 1 0 2909 13348
subst 13337 5007 0 13345 13349
= 1 163
subst 13351 70 5 2909 13348
subst 1454 70 0 13350 13352
mp 1241 2909 13353
intro 13354
mp 207 13343 13355
mp 132 2909 13356
intro 13357
gen 13358
mp 1166 2909 13359
intro 13360
dne 13361
intro 13362
intro 13363
gen 13364
gen 13365
mp 2010 13298 13366
intro 13367
imp 3264 8984
all 13369
all 13370
imp 13371 9391
imp 13372 89
imp 13373 89
imp 386 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 983 12002
all 13385
all 13386
imp 13387 1059
imp 13388 89
imp 13389 89
imp 386 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
* 255 142
spec 1113 13402 2909
spec 13401 127 13403
+ 255 142
s 13405
+ 13406 1
= 13407 10597
imp 13408 89
all 13409
imp 13410 89
+ 10602 13405
= 17 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13411 13417
imp 13418 89
imp 13419 89
imp 11647 13420
imp 13421 89
imp 13422 89
imp 386 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 3264 8935
all 13432
all 13433
= 9152 3269
imp 13435 89
all 13436
imp 13437 89
+ 3274 6002
= 17 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13438 13444
imp 13445 89
imp 13446 89
imp 13434 13447
imp 13448 89
imp 13449 89
imp 386 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 395 10623
all 13459
imp 13460 89
s 1671
= 184 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 10572
all 13467
all 13468
s 1934
* 13470 5
s 13471
= 444 13472
imp 13473 89
all 13474
imp 13475 89
* 1 13472
+ 13477 127
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13476 13483
imp 13484 89
imp 13485 89
imp 13469 13486
imp 13487 89
imp 13488 89
imp 386 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
= 5900 42
= 59 2293
imp 13499 89
all 13500
imp 13501 89
imp 13502 10623
all 13503
imp 13504 89
= 17 208
imp 13504 13506
imp 13505 1454
imp 13508 89
imp 13507 13509
imp 10591 8984
all 13511
all 13512
= 3010 10597
imp 13514 89
all 13515
imp 13516 89
+ 10602 255
= 17 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
imp 13525 89
imp 13513 13526
imp 13527 89
imp 13528 89
imp 386 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 8922 12002
all 13538
all 13539
imp 13540 8954
imp 13541 89
imp 13542 89
imp 386 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13466 12002
all 13552
all 13553
imp 13554 13486
imp 13555 89
imp 13556 89
imp 386 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 395 400
imp 2302 13566
all 13567
imp 13568 1151
imp 13568 89
imp 13570 1153
imp 13571 89
imp 13569 13572
imp 13573 89
imp 13565 13574
imp 13551 13575
= 184 1831
imp 13577 89
all 13578
imp 13579 89
* 12096 9043
= 59 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 401
all 13586
imp 13587 421
imp 13587 89
imp 13589 435
imp 13590 89
imp 13588 13591
imp 13592 89
imp 322 13593
imp 13580 13594
all 13595
all 13596
* 10587 5
s 13598
= 254 13599
imp 13600 89
all 13601
imp 13602 89
* 1 13599
+ 13604 142
= 17 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13603 13610
imp 13611 89
imp 13612 89
imp 13597 13613
imp 13614 89
imp 13615 89
imp 386 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
s 1831
= 184 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 13594
all 13630
all 13631
s 10587
* 13633 5
s 13634
= 444 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 127
= 17 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
imp 13648 89
imp 13632 13649
imp 13650 89
imp 13651 89
imp 386 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 510 400
imp 1676 13661
all 13662
imp 13663 1151
imp 13663 89
imp 13665 1153
imp 13666 89
imp 13664 13667
imp 13668 89
imp 13660 13669
imp 13624 13670
all 13671
v n15
* 13673 12096
= 59 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 401
all 13679
imp 13680 421
imp 13680 89
imp 13682 435
imp 13683 89
imp 13681 13684
imp 13685 89
imp 322 13686
imp 554 13687
all 13688
all 13689
imp 13690 638
imp 13691 89
imp 13692 89
imp 386 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 1119 13687
all 13702
all 13703
imp 13704 1139
imp 13705 89
imp 13706 89
imp 386 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 1836 607
all 13716
imp 13717 1151
imp 13717 89
imp 13719 1153
imp 13720 89
imp 13718 13721
imp 13722 89
imp 13715 13723
imp 13701 13724
all 13725
all 13726
spec 1162 2315 2909
spec 13727 142 13728
spec 13672 1 13729
spec 13576 17 13730
mp 13382 13731 2909
mp 13537 13732 2909
mp 13508 2909 2909
intro 13734
intro 13735
mp 13510 13733 13736
intro 13737
dne 13738
= 2768 8659
imp 13740 89
all 13741
imp 13742 89
= 4830 2293
imp 13744 89
all 13745
imp 13746 89
imp 2302 1177
all 13748
imp 510 1177
all 13750
imp 13749 13751
imp 13747 13752
= 4885 17
imp 13754 89
all 13755
imp 13756 89
imp 559 1177
all 13758
imp 1179 13759
imp 13757 13760
all 13761
spec 1185 255 2909
spec 13762 2315 13763
spec 13753 142 13764
* 255 500
= 13766 2315
spec 13741 500 2909
= 1 8659
* 1 391
= 4830 13770
spec 66 500 2909
spec 13771 255 13772
refl 2315
law 13774
subst 13769 2315 13766 13773 13775
mp 13767 13768 13776
intro 13777
mp 13743 13765 13778
mp 13504 13779 2909
mp 13460 2909 13780
intro 13781
mp 13505 13739 13782
subst 1222 17 1 13783 7163
refl 13
law 13785
subst 13498 1 17 13784 13786
imp 8922 10572
all 13788
all 13789
= 444 8940
imp 13791 89
all 13792
imp 13793 89
+ 8945 127
= 17 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13794 13800
imp 13801 89
imp 13802 89
imp 13790 13803
imp 13804 89
imp 13805 89
imp 386 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 510 13566
all 13815
imp 13816 89
imp 13817 13497
imp 13814 13818
imp 983 10647
all 13820
all 13821
imp 13822 1059
imp 13823 89
imp 13824 89
imp 386 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 505 10647
all 13834
all 13835
imp 13836 539
imp 13837 89
imp 13838 89
imp 386 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 563 13847
imp 13833 13848
all 13849
spec 1077 255 2909
spec 13850 142 13851
spec 13819 13 13852
mp 13458 13853 2909
mp 13461 13854 2909
subst 13497 13 18 13787 13855
mp 13431 2909 13856
intro 13857
s 13
s 5900
= 13860 42
mp 13507 2909 2909
intro 13862
intro 13863
mp 13510 13733 13864
intro 13865
dne 13866
imp 10625 13461
imp 13868 89
imp 13504 13869
imp 13869 13504
imp 13871 89
imp 13870 13872
imp 13751 89
imp 13759 13874
imp 13875 89
imp 13749 13876
imp 13876 13749
imp 13878 89
imp 13877 13879
imp 13880 89
* 1671 127
= 59 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 1177
all 13887
imp 1879 1177
all 13889
imp 13890 1641
imp 13891 89
imp 13888 13892
imp 13892 13888
imp 13894 89
imp 13893 13895
imp 13896 89
all 13897
spec 1650 500 2909
spec 13898 255 13899
spec 13881 142 13900
mp 13871 2909 2909
intro 13902
intro 13903
mp 13873 13901 13904
intro 13905
dne 13906
mp 10625 2909 2909
mp 13460 13908 2909
intro 13909
mp 13869 13907 13910
mp 13504 13867 13911
subst 1222 17 208 13912 7163
= 13860 1
+ 208 5
+ 6 17
= 1 13916
= 13916 1
+ 371 5
spec 3766 5 8471
= 13916 42
refl 13915
law 13922
subst 13921 208 371 7848 13923
subst 13918 13919 11762 13920 13924
subst 13917 13915 11762 13925 13923
+ 13 51
+ 5900 51
= 13928 1
+ 1 3736
spec 11060 5 11062
+ 1 3835
+ 5 3839
= 13933 8
refl 13932
law 13935
subst 13934 3835 3736 3838 13936
+ 5900 1
= 13938 31
spec 22 5 11072
spec 13939 51 13940
subst 13929 13932 13930 13937 13941
subst 13929 13930 11762 13931 13942
= 1 13928
+ 13 0
s 13945
+ 5900 0
s 13947
= 13948 208
add0 13
law 13950
refl 13946
law 13952
subst 13949 13945 13 13951 13953
addS 13 0
law 13955
subst 13929 13946 13859 13954 13956
refl 13927
law 13958
subst 13944 13927 13859 13957 13959
subst 13914 13927 11762 13943 13960
subst 13914 11762 13915 13926 13961
subst 13861 208 17 13913 13962
= 1080 13472
imp 13964 89
all 13965
imp 13966 89
+ 13477 276
= 17 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13967 13973
imp 13974 89
imp 13975 89
imp 13469 13976
imp 13977 89
imp 13978 89
imp 386 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13816 13987
imp 13814 13988
imp 13836 1093
imp 13990 89
imp 13991 89
imp 386 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 561 14000
imp 13833 14001
all 14002
spec 1108 255 2909
spec 14003 142 14004
spec 13989 13 14005
mp 13458 14006 2909
mp 13460 14007 2909
subst 13497 13859 18 13963 14008
mp 13431 2909 14009
intro 14010
mp 13461 13858 14011
intro 14012
dne 14013
intro 14014
imp 10575 9391
imp 14016 89
imp 14017 89
imp 386 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
= 1723 8940
imp 14027 89
all 14028
imp 14029 89
+ 8945 1721
= 17 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
imp 14038 89
imp 13790 14039
imp 14040 89
imp 14041 89
imp 386 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14026 14050
imp 13551 14051
imp 8922 10647
all 14053
all 14054
imp 14055 13803
imp 14056 89
imp 14057 89
imp 386 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 13580 10647
all 14067
all 14068
= 1723 13599
imp 14070 89
all 14071
imp 14072 89
+ 13604 1721
= 17 14074
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 14073 14079
imp 14080 89
imp 14081 89
imp 14069 14082
imp 14083 89
imp 14084 89
imp 386 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14066 14093
imp 13624 14094
all 14095
spec 14096 1 2909
spec 14052 5 14097
mp 13382 14098 2909
mp 10534 14099 2909
mp 13458 14015 14100
mp 13431 2909 14101
intro 14102
gen 14103
mp 13384 13404 14104
intro 14105
dne 14106
intro 14107
intro 14108
gen 14109
gen 14110
intro 14111
intro 14112
gen 14113
gen 14114
gen 14115
gen 14116
mp 2006 13368 14117
intro 14118
= 444 11915
imp 14120 89
all 14121
imp 14122 89
+ 11920 127
= 17 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14123 14129
imp 14130 89
imp 14131 89
imp 11912 14132
imp 14133 89
imp 14134 89
imp 386 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 983 8984
all 14146
all 14147
imp 14148 1059
imp 14149 89
imp 14150 89
imp 386 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
spec 1113 1438 2909
spec 14162 161 14163
s 2011
= 184 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 1888
all 14170
all 14171
s 11913
* 14173 5
s 14174
= 13407 14175
imp 14176 89
all 14177
imp 14178 89
* 1 14175
+ 14180 13405
= 17 14181
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 14179 14186
imp 14187 89
imp 14188 89
imp 14172 14189
imp 14190 89
imp 14191 89
imp 386 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 13434 9391
imp 14201 89
imp 14202 89
imp 386 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 10929 89
all 14214
imp 14215 89
spec 1113 142 2909
spec 14216 127 14217
s 11836
= 184 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 8935
all 14224
all 14225
+ 500 255
s 14227
+ 14228 1
s 1752
* 14230 5
s 14231
= 14229 14232
imp 14233 89
all 14234
imp 14235 89
* 1 14232
+ 14237 14227
= 17 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14236 14243
imp 14244 89
imp 14245 89
imp 14226 14246
imp 14247 89
imp 14248 89
imp 386 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
= 184 11836
imp 14258 89
all 14259
imp 14260 89
imp 14261 8935
all 14262
all 14263
* 1752 5
s 14265
= 1723 14266
imp 14267 89
all 14268
imp 14269 89
* 1 14266
+ 14271 1721
= 17 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14270 14277
imp 14278 89
imp 14279 89
imp 14264 14280
imp 14281 89
imp 14282 89
imp 386 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
* 8970 1671
s 14292
= 184 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 10572
all 14298
all 14299
s 14165
* 14301 5
s 14302
= 444 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 127
= 17 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
imp 14316 89
imp 14300 14317
imp 14318 89
imp 14319 89
imp 386 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
= 18 5850
= 59 2020
imp 14330 89
all 14331
imp 14332 89
imp 14333 400
imp 13502 14334
all 14335
imp 14336 89
= 127 6
imp 14336 14338
imp 14337 1453
imp 14340 89
imp 14339 14341
imp 14223 8984
all 14343
all 14344
= 5078 14232
imp 14346 89
all 14347
imp 14348 89
+ 14237 500
= 17 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14349 14355
imp 14356 89
imp 14357 89
imp 14345 14358
imp 14359 89
imp 14360 89
imp 386 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14261 8984
all 14370
all 14371
= 254 14266
imp 14373 89
all 14374
imp 14375 89
+ 14271 142
= 17 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14384 89
imp 14372 14385
imp 14386 89
imp 14387 89
imp 386 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
= 184 14292
imp 14397 89
all 14398
imp 14399 89
imp 14400 12002
all 14401
all 14402
* 14165 5
s 14404
= 3010 14405
imp 14406 89
all 14407
imp 14408 89
* 1 14405
+ 14410 255
= 17 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14409 14416
imp 14417 89
imp 14418 89
imp 14403 14419
imp 14420 89
imp 14421 89
imp 386 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14297 12002
all 14431
all 14432
imp 14433 14317
imp 14434 89
imp 14435 89
imp 386 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
= 59 1666
imp 14445 89
all 14446
imp 14447 89
imp 14448 400
imp 2302 14449
all 14450
imp 14451 8784
imp 14451 89
imp 14453 1242
imp 14454 89
imp 14452 14455
imp 14456 89
imp 14444 14457
imp 14430 14458
* 9043 1831
= 184 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 13594
all 14465
all 14466
* 14219 5
s 14468
= 254 14469
imp 14470 89
all 14471
imp 14472 89
* 1 14469
+ 14474 142
= 17 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 14473 14480
imp 14481 89
imp 14482 89
imp 14467 14483
imp 14484 89
imp 14485 89
imp 386 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
s 14460
= 184 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 13594
all 14500
all 14501
s 14219
* 14503 5
s 14504
= 444 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 127
= 17 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
imp 14518 89
imp 14502 14519
imp 14520 89
imp 14521 89
imp 386 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
= 59 2011
imp 14531 89
all 14532
imp 14533 89
imp 14534 400
imp 1676 14535
all 14536
imp 14537 1151
imp 14537 89
imp 14539 1153
imp 14540 89
imp 14538 14541
imp 14542 89
imp 14530 14543
imp 14494 14544
all 14545
spec 13727 7937 13728
spec 14546 5 14547
spec 14459 127 14548
mp 14396 14549 2909
mp 14369 14550 2909
mp 14340 2909 2909
intro 14552
intro 14553
mp 14342 14551 14554
intro 14555
dne 14556
= 4830 1689
imp 14558 89
all 14559
imp 14560 89
= 500 51
= 51 500
spec 8260 500 8261
mp 8906 2909 2909
intro 14565
intro 14566
mp 8912 2909 14567
intro 14568
dne 14569
mp 8906 14564 14570
refl 500
law 14572
subst 8907 500 51 2909 14573
mp 14563 14571 14574
intro 14575
= 4830 391
imp 14577 89
all 14578
imp 14579 89
imp 510 14334
= 4830 8659
imp 14582 89
all 14583
imp 14584 89
= 4885 2293
imp 14586 89
all 14587
imp 14588 89
imp 13749 13759
imp 14589 14590
= 5397 17
imp 14592 89
all 14593
imp 14594 89
imp 1179 13890
imp 14595 14596
all 14597
spec 1185 500 2909
spec 14598 2315 14599
spec 14591 7937 14600
= 2315 2315
spec 14583 255 2909
mp 14602 14603 13775
intro 14604
mp 14585 14601 14605
mp 14336 14606 2909
spec 14581 500 14607
spec 92 500 2909
mp 14580 14608 14609
mp 14561 14610 2909
mp 14562 14576 14611
intro 14612
= 7937 7937
spec 14559 142 2909
refl 7937
law 14616
mp 14614 14615 14617
intro 14618
mp 14561 14613 14619
intro 14620
mp 14337 14557 14621
subst 2271 127 5 14622 11679
= 18 25
imp 13460 13506
imp 13461 1454
imp 14626 89
imp 14625 14627
imp 11647 13526
imp 14629 89
imp 14630 89
imp 386 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 13790 8954
imp 14640 89
imp 14641 89
imp 386 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 13816 1151
imp 13817 1153
imp 14652 89
imp 14651 14653
imp 14654 89
imp 13497 14655
imp 14650 14656
imp 14069 13613
imp 14658 89
imp 14659 89
imp 386 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 13629 10647
all 14669
all 14670
imp 14671 13649
imp 14672 89
imp 14673 89
imp 386 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 559 13661
all 14683
imp 14684 1151
imp 14684 89
imp 14686 1153
imp 14687 89
imp 14685 14688
imp 14689 89
imp 14682 14690
imp 14668 14691
all 14692
= 59 12096
imp 14694 89
all 14695
imp 14696 89
imp 14697 401
all 14698
imp 14699 421
imp 14699 89
imp 14701 435
imp 14702 89
imp 14700 14703
imp 14704 89
imp 322 14705
imp 554 14706
all 14707
all 14708
imp 14709 638
imp 14710 89
imp 14711 89
imp 386 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 1119 14706
all 14721
all 14722
imp 14723 1139
imp 14724 89
imp 14725 89
imp 386 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 1879 607
all 14735
imp 14736 1151
imp 14736 89
imp 14738 1153
imp 14739 89
imp 14737 14740
imp 14741 89
imp 14734 14742
imp 14720 14743
all 14744
all 14745
spec 1162 255 2909
spec 14746 142 14747
spec 14693 1 14748
spec 14657 17 14749
mp 14211 14750 2909
mp 14639 14751 2909
mp 14626 2909 2909
intro 14753
intro 14754
mp 14628 14752 14755
intro 14756
dne 14757
mp 13461 14758 2909
subst 1222 17 1 14759 7163
subst 14624 1 17 14760 6287
subst 14329 5 127 14623 14761
imp 395 14334
all 14763
imp 14764 89
imp 14400 10572
all 14766
all 14767
= 444 14405
imp 14769 89
all 14770
imp 14771 89
+ 14410 127
= 17 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14772 14778
imp 14779 89
imp 14780 89
imp 14768 14781
imp 14782 89
imp 14783 89
imp 386 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 510 14449
all 14793
imp 14794 89
imp 14795 14328
imp 14792 14796
spec 13850 7937 13851
spec 14797 8 14798
mp 14291 14799 2909
imp 659 13566
all 14801
imp 731 13566
all 14803
imp 10964 14804
spec 1190 142 2909
spec 14805 255 14806
imp 14333 13566
all 14808
= 1311 1689
imp 14810 89
all 14811
imp 14812 89
= 2768 2020
imp 14814 89
all 14815
imp 14816 89
imp 14448 1177
all 14818
imp 14819 10964
imp 14817 14820
imp 1179 13751
imp 13215 14822
all 14823
spec 1185 142 2909
spec 14824 7937 14825
spec 14821 255 14826
= 9876 7937
spec 14811 500 2909
= 1 1689
spec 13771 142 13772
subst 14830 7937 9876 14831 14617
mp 14828 14829 14832
intro 14833
mp 14813 14827 14834
imp 731 13661
all 14836
imp 13751 14837
spec 1190 255 2909
spec 14838 7937 14839
mp 14764 14840 2909
mp 14809 14835 14841
mp 14802 14807 14842
mp 13460 2909 14843
intro 14844
mp 14765 14800 14845
subst 14328 8 2134 14762 14846
mp 14257 2909 14847
intro 14848
s 18
= 14850 5850
= 14850 25
mp 14625 2909 2909
intro 14853
intro 14854
mp 14628 14752 14855
intro 14856
dne 14857
mp 13460 14858 2909
subst 1222 17 208 14859 7163
= 14850 1
+ 5 208
+ 17 6
= 1 14863
= 14863 1
= 14863 25
refl 14862
law 14867
subst 14866 208 371 7848 14868
subst 14865 11059 11762 11804 14869
subst 14864 14862 11762 14870 14868
= 14850 208
refl 9
law 14873
subst 14872 8 13 11799 14874
subst 14861 13859 13927 13960 14875
subst 14861 13927 11762 13943 14876
subst 14861 11762 14862 14871 14877
subst 14852 208 17 14860 14878
subst 14851 5 127 14623 14879
= 1080 14303
imp 14881 89
all 14882
imp 14883 89
+ 14308 276
= 17 14885
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 14884 14890
imp 14891 89
imp 14892 89
imp 14300 14893
imp 14894 89
imp 14895 89
imp 386 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14794 14904
imp 14792 14905
spec 14003 7937 14004
spec 14906 8 14907
mp 14291 14908 2909
imp 731 14449
all 14910
imp 14819 14911
spec 1190 7937 2909
spec 14912 255 14913
imp 14802 89
imp 13816 14915
imp 14916 89
imp 14809 14917
imp 14917 14809
imp 14919 89
imp 14918 14920
imp 10964 89
imp 13759 14922
imp 14923 89
imp 14819 14924
imp 14924 14819
imp 14926 89
imp 14925 14927
imp 14928 89
spec 13898 142 13899
spec 14929 255 14930
mp 14919 2909 2909
intro 14932
intro 14933
mp 14921 14931 14934
intro 14935
dne 14936
= 4885 391
imp 14938 89
all 14939
imp 14940 89
mp 9029 2909 2909
intro 14942
intro 14943
mp 9031 2909 14944
intro 14945
dne 14946
spec 9028 1 14947
mp 510 14948 2909
mp 1658 14949 2909
subst 510 1 391 14950 2909
mp 14941 2909 14951
intro 14952
dne 14953
intro 14954
intro 14955
gen 14956
mp 13816 2909 14957
spec 14838 142 14839
mp 13460 14959 2909
mp 14802 14958 14960
intro 14961
mp 14917 14937 14962
mp 14809 14914 14963
mp 14764 14909 14964
subst 14328 9 2134 14880 14965
mp 14257 2909 14966
intro 14967
mp 13461 14849 14968
intro 14969
dne 14970
intro 14971
= 2187 14405
imp 14973 89
all 14974
imp 14975 89
+ 14410 2185
= 17 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14976 14982
imp 14983 89
imp 14984 89
imp 14768 14985
imp 14986 89
imp 14987 89
imp 386 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 13814 14996
imp 14430 14997
= 444 13599
imp 14999 89
all 15000
imp 15001 89
+ 13604 127
= 17 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15002 15008
imp 15009 89
imp 15010 89
imp 14069 15011
imp 15012 89
imp 15013 89
imp 386 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 14464 10647
all 15023
all 15024
= 1723 14469
imp 15026 89
all 15027
imp 15028 89
+ 14474 1721
= 17 15030
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 15029 15035
imp 15036 89
imp 15037 89
imp 15025 15038
imp 15039 89
imp 15040 89
imp 386 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15022 15049
imp 14494 15050
all 15051
spec 15052 5 2909
spec 14998 1 15053
mp 14396 15054 2909
mp 14211 15055 2909
mp 14291 14972 15056
mp 14257 2909 15057
intro 15058
gen 15059
mp 14213 14218 15060
intro 15061
dne 15062
mp 14200 2909 15063
intro 15064
gen 15065
mp 14145 14164 15066
intro 15067
dne 15068
intro 15069
intro 15070
gen 15071
gen 15072
intro 15073
intro 15074
intro 15075
gen 15076
gen 15077
gen 15078
mp 1824 14119 15079
intro 15080
= 701 757
imp 15082 89
all 15083
imp 15084 89
= 1344 1438
imp 15086 89
all 15087
imp 15088 89
= 59 13402
imp 15090 89
all 15091
imp 15092 89
imp 15093 1177
all 15094
imp 602 1177
all 15096
imp 15095 15097
imp 15089 15098
imp 659 1177
all 15100
imp 1179 15101
imp 12576 15102
all 15103
spec 1185 17 2909
spec 15104 69 15105
spec 15099 1 15106
= 69 69
spec 15083 5 2909
refl 69
law 15110
mp 15108 15109 15111
intro 15112
mp 15085 15107 15113
mp 1640 15114 2909
mp 1181 2909 15115
= 70 757
imp 15117 89
all 15118
imp 15119 89
= 701 1438
imp 15121 89
all 15122
imp 15123 89
imp 15095 1181
imp 15124 15125
imp 11269 89
imp 1179 15097
imp 15127 15128
all 15129
spec 1185 5 2909
spec 15130 69 15131
spec 15126 1 15132
= 7140 69
spec 15118 17 2909
= 1 757
spec 12392 5 12393
subst 15136 69 7140 15137 15111
mp 15134 15135 15138
intro 15139
mp 15120 15133 15140
mp 1640 15141 2909
mp 1179 15116 15142
intro 15143
intro 15144
mp 1644 2909 15145
imp 1638 399
imp 399 1638
imp 15148 89
imp 15147 15149
imp 731 10549
all 15151
imp 731 10623
all 15153
imp 15093 606
imp 606 15093
imp 15156 89
imp 15155 15157
imp 15158 89
imp 15154 15159
= 59 6367
imp 15161 89
all 15162
imp 15163 89
imp 15164 731
imp 731 15164
imp 15166 89
imp 15165 15167
imp 15168 89
imp 14804 15169
all 15170
spec 1633 127 2909
spec 15171 17 15172
spec 15160 1 15173
imp 399 10549
all 15175
imp 1181 1179
imp 2825 15177
spec 1185 1 2909
spec 1184 5 15179
spec 15178 127 15180
mp 731 15181 2909
imp 15101 15154
spec 1190 127 2909
spec 15183 5 15184
mp 1826 15185 2909
mp 15176 15182 15186
mp 15152 15174 15187
mp 15147 2909 2909
intro 15189
intro 15190
mp 15150 15188 15191
intro 15192
dne 15193
mp 1638 15194 2909
mp 399 11243 15195
mp 731 15196 2909
intro 15197
intro 15198
gen 15199
intro 15200
mp 1179 2909 2909
intro 15202
intro 15203
mp 1642 2909 15204
intro 15205
dne 15206
mp 1179 15201 15207
intro 15208
mp 1181 2909 2909
intro 15210
intro 15211
mp 1642 2909 15212
intro 15213
dne 15214
mp 1181 15209 15215
intro 15216
mp 1643 15217 2909
intro 15218
mp 1645 15146 15219
intro 15220
gen 15221
gen 15222
gen 15223
mp 1651 15081 15224
intro 15225
imp 1579 731
imp 731 1579
imp 15228 89
imp 15227 15229
= 59 2231
imp 15231 89
all 15232
imp 15233 89
imp 15234 399
imp 399 15234
imp 15236 89
imp 15235 15237
imp 15238 89
imp 15152 15239
= 59 161
imp 15241 89
all 15242
imp 15243 89
imp 15244 606
imp 606 15244
imp 15246 89
imp 15245 15247
imp 15248 89
imp 1188 15249
all 15250
spec 1622 5 2909
spec 15251 17 15252
spec 15240 1 15253
mp 1625 15254 2909
mp 15227 2909 2909
intro 15256
intro 15257
mp 15230 15255 15258
intro 15259
dne 15260
subst 1167 69 7140 15137 2909
mp 1579 15261 15262
intro 15263
mp 1626 2909 15264
= 70 163
imp 15266 89
all 15267
imp 15268 89
imp 2825 15269
spec 712 1 2909
spec 711 5 15271
spec 15270 17 15272
mp 731 15273 2909
subst 1167 7140 69 15138 15274
intro 15275
mp 1627 15265 15276
intro 15277
intro 15278
gen 15279
gen 15280
gen 15281
mp 1634 15226 15282
intro 15283
* 17 51
spec 53 17 2909
= 59 163
imp 15287 89
all 15288
imp 15289 89
imp 399 1598
imp 731 15291
all 15292
imp 15293 89
imp 1594 15294
imp 15295 89
imp 15296 89
imp 97 15297
imp 15298 89
= 55 127
imp 15300 89
all 15301
imp 15302 89
imp 606 1598
imp 399 15304
all 15305
imp 15306 89
imp 15303 15307
imp 15308 89
imp 15309 89
imp 1594 15310
imp 15311 89
* 142 51
= 59 15313
imp 15314 89
all 15315
imp 15316 89
imp 1638 15317
imp 15244 15318
imp 15312 15319
= 55 142
imp 15321 89
all 15322
imp 15323 89
imp 602 1598
imp 606 15325
all 15326
imp 15327 89
imp 15324 15328
imp 15329 89
imp 15330 89
imp 15303 15331
imp 15332 89
= 59 15285
imp 15334 89
all 15335
imp 15336 89
imp 1574 15337
imp 1579 15338
imp 15333 15339
all 15340
imp 659 606
imp 602 15342
all 15343
imp 15344 89
imp 1551 15345
imp 15346 89
imp 15347 89
imp 1555 15348
imp 15349 89
imp 1569 1579
imp 1574 15351
imp 15350 15352
all 15353
all 15354
spec 1586 1 2909
spec 1585 5 15356
spec 15355 51 15357
spec 15341 17 15358
spec 15320 1 15359
spec 1609 1 2909
spec 1608 5 15361
mp 1188 15362 2909
mp 15299 15360 15363
= 3963 70
spec 15288 17 2909
subst 13351 70 3963 12394 13348
mp 15365 15366 15367
intro 15368
mp 15290 15364 15369
mp 1614 15370 2909
subst 1167 15285 17 15286 15371
intro 15372
mp 1615 2909 15373
= 70 1342
imp 15375 89
all 15376
imp 15377 89
imp 4211 15378
spec 711 17 15271
spec 15379 5 15380
mp 399 15381 2909
intro 15382
mp 1616 15374 15383
intro 15384
intro 15385
gen 15386
gen 15387
gen 15388
mp 1623 15284 15389
intro 15390
spec 97 5 2909
mp 1594 2909 15392
spec 97 1 2909
mp 97 2909 15394
spec 1589 1 2909
spec 1588 51 15396
mp 731 11244 2909
mp 400 15397 15398
intro 15399
intro 15400
gen 15401
mp 1601 15395 15402
intro 15403
mp 1604 15393 15404
intro 15405
intro 15406
gen 15407
gen 15408
mp 1610 15391 15409
intro 15410
spec 92 5 2909
subst 1171 5 1 2909 15412
intro 15413
gen 15414
gen 15415
mp 1590 15411 15416
intro 15417
= 59 9593
imp 15419 89
all 15420
imp 15421 89
= 59 2234
imp 15423 89
all 15424
imp 15425 89
* 142 391
= 59 15427
imp 15428 89
all 15429
imp 15430 89
= 59 9876
imp 15432 89
all 15433
imp 15434 89
imp 15435 731
imp 15431 15436
all 15437
imp 15438 89
imp 15426 15439
imp 15440 89
imp 15441 89
imp 15422 15442
imp 15443 89
imp 15444 89
all 15445
= 59 9584
imp 15447 89
all 15448
imp 15449 89
imp 15450 1261
all 15451
imp 15452 89
imp 731 15453
imp 15454 89
imp 15455 89
imp 15431 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
* 5 142
spec 1531 15462 2909
spec 15461 7986 15463
= 70 2231
imp 15465 89
all 15466
imp 15467 89
= 701 2234
imp 15469 89
all 15470
imp 15471 89
= 701 9593
imp 15473 89
all 15474
imp 15475 89
mp 15441 2909 2909
intro 15477
intro 15478
mp 15443 2909 15479
intro 15480
dne 15481
mp 15438 2909 2909
intro 15483
intro 15484
mp 15440 15482 15485
intro 15486
dne 15487
spec 15437 17 15488
= 1565 1565
spec 15474 255 2909
refl 1565
law 15492
mp 15490 15491 15493
intro 15494
mp 15476 15489 15495
= 1570 1570
spec 15470 142 2909
refl 1570
law 15499
mp 15497 15498 15500
intro 15501
mp 15472 15496 15502
= 701 8709
imp 15504 89
all 15505
imp 15506 89
= 70 8709
imp 15508 89
all 15509
imp 15510 89
imp 1171 4920
imp 1369 15512
imp 1167 6105
imp 12576 15514
all 15515
spec 1175 17 2909
spec 15516 5 15517
spec 15513 2231 15518
= 701 9876
imp 15520 89
all 15521
imp 15522 89
= 701 15427
imp 15524 89
all 15525
imp 15526 89
= 59 2223
imp 15528 89
all 15529
imp 15530 89
imp 15531 399
imp 15450 15532
= 70 9876
imp 15534 89
all 15535
imp 15536 89
all 15533
imp 15538 89
imp 15537 15539
= 70 15427
imp 15541 89
all 15542
imp 15543 89
imp 15540 89
imp 15545 89
imp 15544 15546
mp 15545 2909 2909
intro 15548
intro 15549
mp 15547 2909 15550
intro 15551
dne 15552
mp 15538 2909 2909
intro 15554
intro 15555
mp 15540 15553 15556
intro 15557
dne 15558
spec 15533 17 15559
mp 15527 15560 2909
mp 15523 15561 2909
mp 705 15519 15562
= 59 13766
imp 15564 89
all 15565
imp 15566 89
* 5061 1
= 15568 1309
imp 15569 89
all 15570
imp 15571 89
imp 1167 15572
* 6367 1
= 15574 2766
imp 15575 89
all 15576
imp 15577 89
imp 1167 15578
all 15579
spec 1540 127 2909
spec 15580 1 15581
spec 15573 142 15582
imp 395 659
imp 510 15584
= 1311 500
imp 15586 89
all 15587
imp 15588 89
all 15585
imp 15590 89
imp 15589 15591
= 1311 391
imp 15593 89
all 15594
imp 15595 89
imp 15592 89
imp 15597 89
imp 15596 15598
mp 15597 2909 2909
intro 15600
intro 15601
mp 15599 2909 15602
intro 15603
dne 15604
mp 15590 2909 2909
intro 15606
intro 15607
mp 15592 15605 15608
intro 15609
dne 15610
spec 15585 1 15611
* 1342 1
= 15613 15427
imp 15614 89
all 15615
imp 15616 89
imp 1491 89
imp 15572 1167
imp 5311 15619
imp 4792 89
imp 15578 1167
imp 15621 15622
all 15623
spec 1546 127 2909
spec 15624 1 15625
spec 15620 500 15626
mp 15618 15627 2909
= 1 1342
refl 701
law 15630
subst 15629 701 5 2909 15631
mp 15544 2909 2909
intro 15633
intro 15634
mp 15547 2909 15635
intro 15636
dne 15637
subst 15450 5 701 15632 15638
mp 15617 15628 15639
mp 395 15612 15640
= 15613 9876
imp 15642 89
all 15643
imp 15644 89
spec 15620 255 15626
mp 15618 15646 2909
mp 15537 2909 2909
intro 15648
intro 15649
mp 15540 15553 15650
intro 15651
dne 15652
subst 15531 5 701 15632 15653
mp 15645 15647 15654
mp 659 15641 15655
mp 602 15583 15656
subst 15567 701 5 2909 15657
mp 15511 15563 15658
mp 15507 2909 15659
intro 15660
gen 15661
mp 1170 15503 15662
intro 15663
dne 15664
mp 15468 2909 15665
intro 15666
gen 15667
mp 15446 15464 15668
intro 15669
dne 15670
mp 1579 2909 15671
intro 15672
= 1 1575
= 8781 0
spec 49 17 2909
subst 15675 0 5 7594 15676
refl 7140
law 15678
subst 15674 7140 0 15677 15679
spec 102 1 2909
subst 1167 0 7140 15680 15681
mp 1579 2909 15682
intro 15683
mp 2525 15673 15684
intro 15685
dne 15686
intro 15687
intro 15688
intro 15689
gen 15690
gen 15691
gen 15692
gen 15693
gen 15694
mp 1587 15418 15695
intro 15696
spec 703 1 2909
= 142 208
imp 15699 89
all 15700
spec 213 127 2909
mp 15618 15702 2909
= 163 17
* 163 208
= 15705 235
* 161 208
* 127 208
= 15707 15708
= 161 127
imp 15709 15710
* 7918 208
= 15712 236
= 7918 5
imp 15713 15714
all 15715
spec 244 163 2909
spec 15716 17 15717
spec 15711 1 15718
* 161 1
= 15720 701
* 161 255
= 15722 1
* 1438 5
* 13402 17
= 15725 1
= 1311 6383
spec 66 142 2909
spec 15727 17 15728
subst 15726 161 1570 15729 2909
* 5 2231
= 1 15725
* 2231 5
* 8709 17
= 15734 1
* 127 15462
* 142 1565
= 15737 1
* 7986 142
* 1570 1
* 17 1344
= 15740 15741
* 163 1
* 127 59
= 15743 15744
all 15745
spec 86 5 2909
spec 15746 127 15747
spec 15742 142 15748
* 163 142
= 15722 6383
refl 15750
law 15752
subst 15751 163 7986 8000 15753
= 1 15722
* 142 70
= 15720 15756
* 1309 1
* 255 59
= 15758 15759
all 15760
spec 86 127 2909
spec 15761 5 15762
spec 15757 142 15763
subst 15755 15750 15736 15764 15753
subst 15738 15750 15739 15754 15765
subst 15738 15739 15731 15749 15766
* 127 1342
* 142 5061
= 15769 1344
spec 15727 5 15728
refl 15768
law 15772
subst 15770 1342 15462 15771 15773
* 8709 1
* 142 1311
= 15775 15776
spec 15761 142 15762
spec 15777 5 15778
subst 15735 15768 15736 15774 15779
subst 15735 15736 15731 15767 15780
= 15725 3963
spec 15727 127 15728
refl 15724
law 15784
subst 15782 1438 2231 15783 15785
subst 15726 15733 15731 15781 15786
subst 15732 15724 15731 15787 15785
subst 15723 15739 15731 15749 15754
subst 15723 15731 15724 15788 15789
subst 15723 15724 1570 15730 15790
subst 15721 142 208 2909 15791
mp 15706 15719 15792
mp 15704 2909 15793
intro 15794
gen 15795
mp 15701 15703 15796
intro 15797
dne 15798
mp 1164 15698 15799
intro 15800
mp 705 2909 15801
intro 15802
gen 15803
mp 1536 2909 15804
intro 15805
dne 15806
intro 15807
intro 15808
gen 15809
gen 15810
gen 15811
mp 1547 15697 15812
intro 15813
* 1438 1
= 15815 161
imp 15816 89
all 15817
imp 15818 89
spec 15817 1 2909
= 15724 1
* 127 70
* 142 163
= 15823 1344
refl 15822
law 15825
subst 15824 70 5 2909 15826
* 1 1575
= 1 15823
= 15823 1
* 127 3963
* 142 7986
= 15832 1
* 1 757
* 5 1438
= 15835 59
spec 7998 17 7999
refl 15834
law 15838
subst 15836 757 1575 15837 15839
* 8781 17
* 15462 1
* 5 1344
= 15842 15843
spec 86 1 2909
spec 85 127 15845
spec 15844 17 15846
* 701 17
* 1342 127
= 15849 8781
spec 7998 1 7999
refl 15848
law 15852
subst 15850 701 8781 15851 15853
= 1 15849
* 142 59
= 15613 15856
spec 15761 1 15762
spec 15857 17 15858
subst 15855 15848 15831 15859 15853
subst 15833 15848 15841 15854 15860
subst 15833 15841 15834 15847 15861
subst 15833 15834 15828 15840 15862
subst 15824 70 3963 12394 15826
subst 15830 15831 15828 15863 15864
subst 15829 15822 15828 15865 15826
* 1575 1
= 15733 1
* 17 8781
= 15736 1
* 3963 127
* 7986 1
* 5 701
= 15872 15873
spec 85 17 15845
spec 15874 127 15875
* 70 127
= 15750 7997
refl 15877
law 15879
subst 15878 70 3963 12394 15880
= 1 15750
all 15857
spec 86 17 2909
spec 15883 1 15884
spec 15745 127 15885
subst 15882 15877 15869 15886 15880
subst 15870 15877 15871 15881 15887
subst 15870 15871 15828 15876 15888
* 17 701
= 15768 701
refl 15890
law 15892
subst 15891 701 8781 15851 15893
* 2231 1
* 127 1344
= 15895 15896
spec 15883 127 15884
spec 15897 1 15898
subst 15868 15890 15869 15894 15899
subst 15868 15869 15828 15889 15900
= 15724 64
refl 1533
law 15903
subst 15902 757 1575 15837 15904
subst 15821 15867 15828 15901 15905
subst 15821 15828 15822 15866 15906
subst 15821 15822 163 15827 15907
mp 1534 15820 15908
intro 15909
mp 15819 2909 15910
intro 15911
gen 15912
mp 1166 2909 15913
intro 15914
dne 15915
intro 15916
gen 15917
gen 15918
gen 15919
mp 1541 15814 15920
intro 15921
imp 602 1261
all 15923
imp 15924 89
imp 731 15925
imp 15926 89
imp 15927 89
imp 606 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 6051 15933
= 25 142
imp 15935 89
all 15936
imp 15937 89
imp 15938 1526
all 15939
spec 1529 5 2909
spec 15940 5 15941
spec 15934 1 15942
mp 7263 15943 7309
gen 15944
gen 15945
mp 1532 15922 15946
intro 15947
= 25 276
imp 15949 89
all 15950
imp 15951 89
imp 15952 1526
all 15953
all 15954
imp 1529 15955
all 15956
= 25 0
imp 15958 89
all 15959
imp 15960 89
imp 15961 1526
all 15962
all 15963
ind 1529
imp 399 1197
all 15966
imp 15967 89
imp 92 15968
imp 15969 89
imp 15970 89
imp 731 15971
imp 15972 89
spec 1524 1 2909
imp 7176 89
all 15975
imp 15976 89
imp 399 399
imp 731 15978
all 15979
imp 15980 89
imp 15977 15981
imp 15982 89
imp 15983 89
imp 1167 15984
imp 15985 89
spec 1195 5 2909
mp 15961 15987 2909
subst 1242 5 0 15988 3601
spec 1205 1 2909
subst 15986 0 5 15989 15990
mp 15973 15974 15991
intro 15992
intro 15993
gen 15994
gen 15995
mp 15964 15965 15996
imp 1221 1153
= 1224 17
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 819 16003
imp 16004 89
imp 874 16005
imp 16006 89
imp 15998 16007
imp 16008 89
imp 16009 89
all 16010
spec 1258 5 4240
imp 1517 89
all 16013
imp 16014 89
imp 1395 89
all 16016
= 25 255
imp 16018 89
all 16019
imp 16020 89
imp 16021 1526
= 25 500
imp 16023 89
all 16024
imp 16025 89
imp 16026 1526
all 16027
spec 16028 1 2909
spec 16022 17 16029
= 7 253
imp 16031 89
all 16032
imp 16033 89
spec 714 127 6636
= 128 253
imp 16036 89
all 16037
imp 16038 89
spec 5899 276 5905
mp 16006 2909 2909
intro 16041
intro 16042
mp 16008 2909 16043
intro 16044
dne 16045
mp 874 16046 5277
mp 819 2909 2909
intro 16048
intro 16049
mp 16004 16047 16050
intro 16051
dne 16052
mp 819 16040 16053
mp 16039 16054 2909
mp 16034 16035 16055
mp 772 16030 16056
imp 659 1379
all 16058
imp 16059 89
imp 606 16060
imp 16061 89
imp 16062 89
imp 602 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
spec 16066 1 2909
= 17 127
imp 2734 16070
+ 1311 127
= 16072 142
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 1437 16077
imp 16078 89
imp 2740 16079
imp 16080 89
imp 16071 16081
imp 16082 89
imp 659 731
imp 606 16084
all 16085
imp 16086 89
imp 602 16087
imp 16088 89
imp 16089 89
imp 399 16090
imp 16091 89
imp 16092 16065
imp 16083 16093
imp 4792 5207
= 4799 255
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 983 16100
imp 16101 89
imp 4798 16102
imp 16103 89
imp 16095 16104
imp 16105 89
imp 395 731
imp 399 16107
all 16108
imp 16109 89
imp 659 16110
imp 16111 89
imp 16112 89
imp 731 16113
imp 16114 89
imp 395 16084
all 16116
imp 16117 89
imp 602 16118
imp 16119 89
imp 16120 89
imp 659 16121
imp 16122 89
imp 16115 16123
imp 16106 16124
all 16125
imp 4848 1492
= 4854 127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 554 16132
imp 16133 89
imp 4853 16134
imp 16135 89
imp 16127 16136
imp 16137 89
imp 510 731
imp 399 16139
all 16140
imp 16141 89
imp 395 16142
imp 16143 89
imp 16144 89
imp 731 16145
imp 16146 89
imp 510 1270
all 16148
imp 16149 89
imp 399 16150
imp 16151 89
imp 16152 89
imp 395 16153
imp 16154 89
imp 16147 16155
imp 16138 16156
all 16157
all 16158
spec 1522 127 2909
spec 16159 17 16160
spec 16126 5 16161
spec 16094 1 16162
mp 1509 16163 2909
mp 1395 16164 2909
mp 1517 16069 16165
intro 16166
mp 16068 2909 16167
intro 16168
gen 16169
mp 16017 16057 16170
intro 16171
dne 16172
mp 16015 2909 16173
intro 16174
gen 16175
mp 16011 16012 16176
intro 16177
dne 16178
mp 1526 2909 16179
intro 16180
subst 15986 0 5 7594 15990
mp 15973 15974 16182
intro 16183
mp 1526 2909 16184
intro 16185
mp 2525 16181 16186
intro 16187
dne 16188
intro 16189
gen 16190
gen 16191
intro 16192
gen 16193
mp 15957 15997 16194
mp 1530 15948 16195
intro 16196
imp 602 16084
all 16198
imp 16199 89
imp 602 16200
imp 16201 89
imp 16202 89
imp 606 16203
imp 16204 89
imp 16205 16065
imp 659 1261
all 16207
imp 16208 89
imp 731 16209
imp 16210 89
imp 16211 89
imp 602 16212
imp 16213 89
imp 399 16084
all 16215
imp 16216 89
imp 602 16217
imp 16218 89
imp 16219 89
imp 731 16220
imp 16221 89
imp 16214 16222
all 16223
spec 1281 17 2909
spec 16224 127 16225
spec 16206 1 16226
= 1320 5871
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
= 4452 5351
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16092 16205
imp 16241 16242
= 5463 5511
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 602 16107
all 16251
imp 16252 89
imp 659 16253
imp 16254 89
imp 16255 89
imp 606 16256
imp 16257 89
imp 16258 16115
imp 16250 16259
all 16260
+ 142 4883
= 16262 5377
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 606 16139
all 16270
imp 16271 89
imp 395 16272
imp 16273 89
imp 16274 89
imp 399 16275
imp 16276 89
imp 16277 16147
imp 16269 16278
all 16279
all 16280
spec 1400 127 2909
spec 16281 5 16282
spec 16261 17 16283
spec 16243 1 16284
imp 2734 1222
= 2754 142
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 1447 16291
imp 16292 89
imp 2740 16293
imp 16294 89
imp 16286 16295
imp 16296 89
= 5495 5351
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16297 16304
spec 4659 127 4660
spec 16305 5 16306
mp 1509 16307 2909
mp 16234 16285 16308
mp 1395 16309 2909
mp 1387 16227 16310
intro 16311
intro 16312
gen 16313
gen 16314
gen 16315
gen 16316
mp 1523 16197 16317
intro 16318
= 13299 142
imp 16320 89
imp 1406 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 874 16326
imp 16327 89
imp 4669 16328
imp 16329 89
imp 16330 89
all 16331
imp 3538 89
imp 819 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 688 16338
imp 16339 89
imp 1424 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
spec 1432 17 2909
spec 16345 5 16346
= 1343 4629
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
spec 16352 1 2909
+ 127 5007
= 5790 16356
spec 1481 0 2909
= 1297 1
+ 163 17
= 16360 1
* 127 0
+ 142 16362
= 1 16363
= 16363 1
= 16363 143
refl 16356
law 16367
subst 16366 5007 0 13345 16368
subst 16365 5738 127 5740 16369
subst 16364 16356 127 16370 16368
= 162 255
imp 16372 89
imp 1447 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 768 16378
imp 16379 89
imp 4976 16380
imp 16381 89
imp 1491 2271
= 4689 255
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 1406 16388
imp 16389 89
imp 768 16390
imp 16391 89
imp 16383 16392
imp 16393 89
imp 16394 16320
imp 16382 16395
imp 2734 1241
= 7289 500
imp 16398 89
imp 4815 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 2740 16404
imp 16405 89
imp 16397 16406
imp 16407 89
imp 2734 3525
= 2754 500
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 1447 16414
imp 16415 89
imp 2740 16416
imp 16417 89
imp 16409 16418
imp 16419 89
imp 16420 1449
imp 16408 16421
all 16422
= 1407 391
imp 16424 89
imp 1406 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 874 16430
imp 16431 89
imp 1402 16432
imp 16433 89
imp 1221 8862
= 1224 391
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 819 16440
imp 16441 89
imp 874 16442
imp 16443 89
imp 16435 16444
imp 16445 89
= 1207 500
imp 16446 16447
imp 16434 16448
all 16449
all 16450
spec 1477 127 2909
spec 16451 17 16452
spec 16423 1 16453
spec 16396 5 16454
mp 16330 16455 2909
mp 2801 16456 2909
subst 16361 127 16356 16371 16457
+ 3963 5
= 1 16360
= 16360 42
refl 1244
law 16462
subst 16461 70 3963 12394 16463
subst 16460 1244 16459 16464 16463
+ 5 3963
spec 3836 3963 3837
= 1297 25
refl 5790
law 16469
subst 16468 70 3963 12394 16470
subst 16359 16466 16459 16467 16471
subst 16359 16459 1244 16465 16472
subst 16359 1244 16356 16458 16473
mp 16357 16358 16474
intro 16475
mp 1483 16355 16476
intro 16477
mp 16354 2909 16478
intro 16479
gen 16480
mp 16332 16347 16481
intro 16482
dne 16483
intro 16484
gen 16485
gen 16486
gen 16487
mp 1490 16319 16488
intro 16489
imp 1491 1221
= 7233 255
imp 16492 89
imp 1447 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 768 16498
imp 16499 89
imp 16491 16500
imp 16501 89
imp 16394 1411
imp 16502 16503
imp 768 16504
imp 16420 1452
imp 16408 16506
imp 2740 16507
all 16508
imp 16447 89
imp 819 16510
imp 16511 89
imp 16446 16512
imp 16434 16513
imp 874 16514
all 16515
all 16516
spec 1471 127 2909
spec 16517 17 16518
spec 16509 5 16519
spec 16505 1 16520
mp 874 16521 5277
mp 1418 16522 2909
mp 1235 16523 2909
mp 1208 2909 2909
intro 16525
intro 16526
mp 1210 16524 16527
intro 16528
dne 16529
mp 1208 2909 16530
intro 16531
= 839 1
= 839 13
= 757 3963
subst 16535 17 0 2909 15111
subst 7313 2717 0 5742 16536
refl 1207
law 16538
subst 16534 69 0 16537 16539
subst 16533 2 1 11544 16540
subst 16533 1 127 5288 16541
mp 1208 2909 16542
intro 16543
mp 1542 16532 16544
intro 16545
dne 16546
intro 16547
intro 16548
gen 16549
gen 16550
gen 16551
gen 16552
mp 1478 16490 16553
intro 16554
mp 1415 2909 2909
intro 16556
intro 16557
mp 1417 2909 16558
intro 16559
dne 16560
mp 874 16561 2909
= 839 142
imp 16563 89
imp 1497 16564
imp 16565 89
+ 13402 1
= 16567 500
imp 16568 89
imp 4815 16569
imp 16570 89
imp 1492 89
imp 6179 16572
+ 1438 5
= 16574 255
imp 16575 89
imp 888 16576
imp 16577 89
+ 13402 17
= 16579 500
imp 16580 89
imp 5324 16581
imp 16582 89
imp 5071 5122
imp 16583 16584
= 254 391
imp 16586 89
all 16587
imp 16588 89
+ 2315 127
= 16590 391
imp 16591 89
imp 16589 16592
imp 16593 89
= 255 5
imp 16595 6180
imp 16596 89
imp 5093 16597
imp 16594 16598
all 16599
+ 8659 17
= 16601 506
imp 16602 89
imp 5104 16603
imp 16604 89
= 500 5
imp 16606 1455
imp 16607 89
imp 5119 16608
imp 16605 16609
all 16610
all 16611
spec 5150 127 5166
spec 16612 5 16613
spec 16600 1 16614
spec 16585 17 16615
mp 16578 16616 2909
mp 5045 16617 2909
mp 1492 2909 2909
intro 16619
intro 16620
mp 16573 16618 16621
intro 16622
dne 16623
subst 16571 5 17 16624 2909
intro 16625
mp 5045 16626 5182
mp 1443 2909 16627
intro 16628
gen 16629
mp 5038 2909 16630
intro 16631
dne 16632
intro 16633
mp 5039 16634 5196
intro 16635
mp 1497 16636 5204
intro 16637
mp 768 5217 2909
mp 5042 16638 16639
intro 16640
mp 1408 2909 2909
intro 16642
intro 16643
mp 1410 2909 16644
intro 16645
dne 16646
mp 1408 16641 16647
intro 16648
mp 1406 2909 2909
intro 16650
intro 16651
mp 1410 2909 16652
intro 16653
dne 16654
mp 1406 16649 16655
intro 16656
mp 1411 16657 2909
mp 16566 2909 16658
intro 16659
gen 16660
mp 1413 16562 16661
intro 16662
dne 16663
intro 16664
intro 16665
intro 16666
gen 16667
gen 16668
gen 16669
gen 16670
mp 1472 16555 16671
intro 16672
= 255 208
imp 16674 89
all 16675
spec 746 142 2909
spec 4553 142 4558
mp 4543 16678 4568
intro 5180
intro 16680
mp 1442 2909 16681
intro 16682
dne 16683
mp 1437 16679 16684
mp 2740 16677 16685
= 142 17
imp 1453 89
imp 16687 16688
imp 16689 89
= 254 6
imp 16691 89
all 16692
imp 16693 89
* 208 142
+ 16695 127
= 16696 500
imp 16697 89
imp 16694 16698
imp 16699 89
+ 9839 5
= 16701 500
imp 16702 89
imp 188 16703
imp 16704 89
= 128 255
imp 16706 89
all 16707
imp 16708 89
= 8 500
imp 16710 89
all 16711
imp 16712 89
imp 16713 5094
imp 13170 16714
spec 229 142 2909
spec 16715 17 16716
+ 9843 17
= 16718 391
+ 58 142
= 16720 391
imp 16721 772
imp 16719 16722
imp 7077 16723
= 254 276
imp 16725 89
all 16726
imp 16727 89
* 183 5
+ 16729 127
= 16730 506
* 183 1
+ 16732 255
= 16733 506
imp 16734 219
imp 16731 16735
imp 16728 16736
all 16737
= 3010 253
imp 16739 89
all 16740
imp 16741 89
+ 7951 142
= 16743 555
= 282 555
imp 16745 219
imp 16744 16746
imp 16742 16747
all 16748
all 16749
= 262 1671
= 265 1671
imp 16752 219
imp 16751 16753
imp 260 16754
all 16755
all 16756
all 16757
= 262 1831
= 265 1831
imp 16760 219
imp 16759 16761
imp 260 16762
all 16763
all 16764
all 16765
all 16766
spec 274 500 2909
spec 16767 1 16768
spec 16758 5 16769
spec 16750 127 16770
spec 16738 17 16771
spec 16724 142 16772
mp 188 16773 2909
mp 16702 16774 2909
mp 16697 16775 2909
mp 7288 16717 16776
= 3010 183
imp 16778 89
all 16779
imp 16780 89
* 6 255
+ 16782 142
= 16783 391
+ 58 17
= 16785 391
imp 16786 16713
imp 16784 16787
imp 16781 16788
= 5078 276
imp 16790 89
all 16791
imp 16792 89
+ 16729 255
= 16794 506
+ 16732 127
= 16796 506
imp 16797 219
imp 16795 16798
imp 16793 16799
all 16800
= 8220 253
imp 16802 89
all 16803
imp 16804 89
+ 7951 500
= 16806 555
imp 16807 16746
imp 16805 16808
all 16809
all 16810
spec 16758 127 16769
spec 16811 5 16812
spec 16801 142 16813
spec 16789 17 16814
mp 16694 16815 2909
mp 16697 16816 2909
mp 16702 16817 2909
mp 16709 16777 16818
mp 16687 2909 16819
+ 16695 5
= 16696 16821
= 6410 42
imp 16823 16687
= 6468 13
imp 16825 16595
all 16826
spec 46 127 2909
spec 16827 5 16828
spec 16824 16695 16829
= 16783 1
= 391 1
= 16718 16785
subst 3525 142 17 16819 8789
refl 16701
law 16835
subst 16833 17 142 16834 16836
= 1 16718
subst 16838 16701 500 2909 16836
subst 16832 16701 16821 16837 16839
subst 16831 500 16821 16840 2909
mp 16822 16830 16841
mp 1453 16820 16842
intro 16843
intro 16844
mp 16702 2909 2909
intro 16846
intro 16847
mp 16704 2909 16848
intro 16849
dne 16850
mp 16702 16845 16851
intro 16852
mp 188 2909 2909
intro 16854
intro 16855
mp 16704 2909 16856
intro 16857
dne 16858
mp 188 16853 16859
intro 16860
+ 8781 17
= 16862 391
imp 16863 89
imp 4016 16864
imp 16865 89
subst 16866 255 208 2909 2909
mp 16705 16861 16867
intro 16868
mp 16697 2909 2909
intro 16870
intro 16871
mp 16699 2909 16872
intro 16873
dne 16874
mp 16697 16869 16875
intro 16876
mp 16694 2909 2909
intro 16878
intro 16879
mp 16699 2909 16880
intro 16881
dne 16882
mp 16694 16877 16883
intro 16884
+ 6383 142
= 16886 391
imp 16887 89
imp 6906 16888
imp 16889 89
subst 16890 255 208 2909 2909
mp 16700 16885 16891
mp 16690 2909 16892
intro 16893
gen 16894
mp 16676 16686 16895
intro 16896
dne 16897
intro 16898
intro 16899
gen 16900
gen 16901
gen 16902
gen 16903
gen 16904
gen 16905
mp 1465 16673 16906
intro 16907
= 1207 142
imp 16909 89
imp 819 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 692 16918
spec 1219 5 2909
spec 16919 1 16920
mp 692 16921 6660
imp 16332 89
imp 1452 89
all 16924
imp 16925 89
imp 768 16926
imp 16927 89
imp 4688 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
spec 16931 5 2909
imp 1411 16502
imp 1452 16408
all 16936
imp 16512 16434
all 16938
all 16939
spec 1422 127 2909
spec 16940 17 16941
spec 16937 5 16942
spec 16935 1 16943
mp 1211 16944 2909
mp 1418 16934 16945
intro 16946
mp 16933 2909 16947
intro 16948
gen 16949
mp 1213 2909 16950
intro 16951
dne 16952
mp 16923 2909 16953
intro 16954
gen 16955
mp 1216 16922 16956
intro 16957
dne 16958
mp 1431 2909 16959
intro 16960
imp 206 4949
+ 5003 1
= 16963 17
imp 16964 89
imp 249 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 692 16970
imp 16971 89
imp 16962 16972
imp 16973 89
spec 1429 0 2909
mp 16962 2909 5000
spec 4249 1 4250
mp 692 16977 2909
mp 4247 16978 6187
intro 16979
dne 16980
intro 16981
mp 16971 16976 16982
intro 16983
mp 16974 16975 16984
intro 16985
mp 1431 2909 16986
intro 16987
mp 207 16961 16988
intro 16989
dne 16990
gen 16991
gen 16992
mp 1433 16908 16993
intro 16994
= 371 183
imp 16996 89
all 16997
imp 16998 89
imp 201 692
imp 16999 17000
spec 4556 208 4557
spec 17001 17 17002
spec 4564 1 4565
mp 112 17004 6655
mp 475 17003 17005
mp 1210 2909 16050
intro 17007
dne 17008
mp 819 17006 17009
mp 874 7153 17010
mp 5270 17011 7164
intro 17012
dne 17013
intro 17014
mp 1402 2909 17015
spec 1412 1 2909
mp 1211 17017 2909
intro 17018
intro 17019
mp 1415 17016 17020
intro 17021
intro 17022
gen 17023
gen 17024
gen 17025
gen 17026
mp 1423 16995 17027
intro 17028
spec 1307 1 2909
spec 1306 5 17030
= 2835 4299
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
+ 142 70
= 4298 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
= 4589 4385
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
= 4426 2707
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
= 4589 2707
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17060 17067
imp 17053 17068
= 4608 1354
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 1352 4615
imp 17076 17077
all 17078
spec 1340 1 2909
spec 1339 5 17080
spec 17079 17 17081
spec 17069 0 17082
imp 17060 4392
spec 1364 1 2909
spec 1363 17 17085
spec 17084 5 17086
= 70 255
imp 17088 89
all 17089
imp 17090 89
imp 5350 17060
imp 17091 17092
= 701 500
imp 17094 89
all 17095
imp 17096 89
imp 5510 1352
imp 17097 17098
all 17099
spec 1374 1 2909
spec 1373 127 17101
spec 17100 17 17102
spec 17093 5 17103
mp 1384 2909 2909
intro 17105
intro 17106
mp 1386 2909 17107
intro 17108
dne 17109
mp 606 2909 2909
intro 17111
intro 17112
mp 1383 17110 17113
intro 17114
dne 17115
mp 606 17104 17116
mp 1319 17117 2909
mp 2843 17087 17118
mp 17046 17083 17119
spec 1377 1 2909
spec 1376 17 17121
mp 399 2909 2909
intro 17123
intro 17124
mp 1386 2909 17125
intro 17126
dne 17127
mp 399 17122 17128
mp 17038 17120 17129
mp 4306 17031 17130
mp 731 2909 17131
mp 606 2909 17116
imp 659 399
imp 602 17134
all 17135
imp 17136 89
imp 17091 17137
imp 17138 89
imp 17139 89
imp 4211 17140
mp 17139 2909 2909
intro 17142
intro 17143
mp 17141 2909 17144
intro 17145
dne 17146
mp 17136 2909 2909
intro 17148
intro 17149
mp 17138 17147 17150
intro 17151
dne 17152
spec 17135 1 17153
+ 255 69
= 17155 4299
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
spec 1306 127 17030
= 17155 17039
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
+ 500 163
= 17171 4385
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
= 17171 2707
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17060 17185
imp 17178 17186
+ 391 1342
= 17188 1354
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
= 17188 1345
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 1352 17202
imp 17195 17203
all 17204
spec 1339 127 17080
spec 17205 17 17206
spec 17187 0 17207
= 2835 5646
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
spec 17084 127 17086
= 70 500
imp 17217 89
all 17218
imp 17219 89
imp 5470 17060
imp 17220 17221
= 701 391
imp 17223 89
all 17224
imp 17225 89
imp 5336 1352
imp 17226 17227
all 17228
spec 1373 142 17101
spec 17229 17 17230
spec 17222 127 17231
mp 602 17232 2909
imp 5374 5449
spec 5529 127 5530
spec 17234 17 17235
mp 2776 17236 2909
mp 16241 17233 17237
mp 17215 17216 17238
mp 17170 17208 17239
mp 399 17122 2909
mp 17038 17240 17241
mp 17162 17163 17242
mp 606 17154 17243
mp 602 17244 2909
intro 17245
intro 17246
gen 17247
mp 1389 17133 17248
intro 17249
mp 1392 17132 17250
intro 17251
intro 17252
intro 17253
gen 17254
gen 17255
gen 17256
gen 17257
mp 1401 17029 17258
intro 17259
= 1343 4597
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
+ 17 16362
= 17268 1298
imp 17269 89
all 17270
imp 17271 89
spec 17265 0 2909
= 5789 4299
spec 17270 1 2909
= 17268 1
+ 0 163
= 1 17277
= 17277 1
+ 0 3963
spec 3 3963 2909
= 17277 2
refl 4299
law 17283
subst 17282 70 3963 12394 17284
subst 17279 17280 3963 17281 17285
subst 17278 4299 3963 17286 17284
subst 13337 3963 4299 17287 12394
subst 1454 70 4299 17288 13352
= 17268 25
refl 5789
law 17291
subst 17290 5007 0 13345 17292
subst 17276 3842 5 3848 17293
subst 17276 5 4299 17289 17294
mp 17274 17275 17295
intro 17296
mp 17272 17273 17297
intro 17298
mp 17267 2909 17299
intro 17300
gen 17301
mp 1166 2909 17302
intro 17303
dne 17304
intro 17305
gen 17306
gen 17307
mp 1378 17260 17308
intro 17309
= 5463 4831
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
+ 500 4883
+ 255 4885
= 17318 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
* 391 757
+ 255 17327
= 17328 4831
imp 17329 89
all 17330
imp 17331 89
spec 17324 69 2909
* 500 69
+ 142 17334
* 500 70
+ 127 17336
= 17335 17337
spec 17330 70 2909
= 17328 1
* 6367 5
+ 142 17341
* 6540 17
+ 255 17343
= 17344 1
+ 127 15574
* 6540 5
+ 142 17347
= 17348 1
* 1 6459
+ 17350 127
* 391 163
+ 142 17352
= 1 17353
= 17353 1
+ 127 17350
spec 6411 17350 6412
= 17353 143
= 17352 1
* 500 3963
* 391 7986
= 17361 1
* 1 6367
* 5 6540
= 17364 59
spec 13771 17 13772
refl 17363
law 17367
subst 17365 6367 6459 17366 17368
* 6428 17
* 5 391
* 17371 1
* 5 4830
= 17372 17373
spec 85 500 15845
spec 17374 17 17375
* 2768 17
* 4828 127
= 17378 8781
spec 13771 1 13772
refl 17377
law 17381
subst 17379 2768 6428 17380 17382
= 1 17378
* 4828 1
* 391 59
= 17385 17386
* 4883 1
* 506 59
= 17388 17389
all 17390
spec 86 500 2909
spec 17391 1 17392
spec 17387 17 17393
subst 17384 17377 17360 17394 17382
subst 17362 17377 17370 17383 17395
subst 17362 17370 17363 17376 17396
subst 17362 17363 17350 17369 17397
= 17352 4830
refl 17336
law 17400
subst 17399 70 3963 12394 17401
subst 17359 17360 17350 17398 17402
refl 17337
law 17404
subst 17358 17336 17350 17403 17405
subst 17355 17356 17351 17357 17406
subst 17354 17337 17351 17407 17405
= 17348 143
= 17347 1
* 6459 1
* 9630 5
= 17412 1
* 17 6428
* 127 17371
= 17415 1
* 3963 500
spec 15874 500 15875
* 70 500
* 163 391
= 17420 13770
refl 17419
law 17422
subst 17421 70 3963 12394 17423
= 1 17420
spec 15745 500 15885
subst 17425 17419 17414 17426 17423
subst 17416 17419 17417 17424 17427
subst 17416 17417 17350 17418 17428
* 17 2768
* 127 4828
= 17431 701
refl 17430
law 17433
subst 17432 2768 6428 17380 17434
* 9630 1
* 127 4830
= 17436 17437
spec 15883 500 15884
spec 17438 1 17439
subst 17413 17430 17414 17435 17440
subst 17413 17414 17350 17429 17441
= 17347 64
refl 15574
law 17444
subst 17443 6367 6459 17366 17445
subst 17410 17411 17350 17442 17446
refl 17346
law 17448
subst 17409 15574 17350 17447 17449
subst 17349 17356 17351 17357 17450
subst 17349 17351 17337 17408 17451
+ 142 64
= 4452 17453
= 1 6540
refl 6367
law 17456
subst 17455 6367 255 2909 17457
subst 17454 255 6367 17458 6441
subst 6438 17346 17337 17452 17459
subst 6466 1312 17337 17460 2909
+ 255 3963
= 17344 17462
refl 17342
law 17464
subst 17463 6367 255 2909 17465
subst 17345 1310 17337 17461 17466
* 5 6459
+ 17468 142
= 1 17344
+ 142 17468
spec 6469 17468 6470
= 17344 6056
= 17343 1
* 6459 5
* 9630 17
= 17476 1
* 17 6389
* 17 391
* 127 17479
= 17480 1
* 7140 500
= 15867 15890
spec 15746 17 15747
spec 17483 500 17484
* 69 500
* 757 391
= 17487 13770
refl 17486
law 17489
subst 17488 69 7140 15137 17490
= 1 17487
= 1533 15822
spec 15883 5 15884
spec 17493 500 17494
subst 17492 17486 17478 17495 17490
subst 17481 17486 17482 17491 17496
subst 17481 17482 17468 17485 17497
* 17 2766
* 391 17
* 127 17500
= 17501 701
spec 13771 5 13772
refl 17499
law 17504
subst 17502 2766 6389 17503 17505
spec 17438 5 17439
subst 17477 17499 17478 17506 17507
subst 17477 17478 17468 17498 17508
= 17343 3963
refl 17341
law 17511
subst 17510 6367 6459 17366 17512
subst 17474 17475 17468 17509 17513
subst 17473 17341 17468 17514 17465
subst 17345 17471 17469 17472 17515
subst 17470 17342 17469 17516 17465
= 17328 6056
= 17327 1
* 500 7140
* 391 1575
= 17521 1
* 5 6367
* 17 6540
= 17524 70
refl 17523
law 17526
subst 17525 6367 6459 17366 17527
* 6389 17
* 17479 1
* 17 4830
= 17530 17531
spec 15746 500 15747
spec 17532 17 17533
* 2766 17
* 17500 127
= 17536 8781
refl 17535
law 17538
subst 17537 2766 6389 17503 17539
= 1 17536
* 17500 1
* 391 70
= 17542 17543
spec 17391 5 17392
spec 17544 17 17545
subst 17541 17535 17520 17546 17539
subst 17522 17535 17529 17540 17547
subst 17522 17529 17523 17534 17548
subst 17522 17523 17468 17528 17549
= 17327 4830
refl 17334
law 17552
subst 17551 69 7140 15137 17553
subst 17519 17520 17468 17550 17554
refl 17335
law 17556
subst 17518 17334 17468 17555 17557
subst 17340 17471 17469 17472 17558
subst 17340 17469 17342 17517 17559
subst 17340 17342 17337 17467 17560
mp 17338 17339 17561
intro 17562
mp 17332 17333 17563
intro 17564
mp 17326 2909 17565
intro 17566
gen 17567
mp 1315 2909 17568
intro 17569
dne 17570
mp 17317 2909 17571
intro 17572
gen 17573
mp 1318 2909 17574
intro 17575
dne 17576
mp 4460 2909 17577
intro 17578
gen 17579
mp 1368 2909 17580
intro 17581
dne 17582
intro 17583
intro 17584
gen 17585
gen 17586
gen 17587
gen 17588
mp 1375 17310 17589
intro 17590
spec 16239 1 2909
= 1345 1343
spec 16229 5 2909
+ 142 5061
= 1 17595
refl 1343
law 17597
subst 17596 1343 1345 2909 17598
mp 17593 17594 17599
intro 17600
mp 16231 17592 17601
intro 17602
mp 16241 2909 17603
intro 17604
gen 17605
mp 1348 2909 17606
intro 17607
dne 17608
mp 16234 2909 17609
intro 17610
gen 17611
mp 1351 2909 17612
intro 17613
dne 17614
intro 17615
gen 17616
gen 17617
gen 17618
mp 1365 17591 17619
intro 17620
= 5473 17319
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
+ 506 5395
+ 500 5397
= 17629 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
* 506 148
+ 391 17638
= 17639 17319
imp 17640 89
all 17641
imp 17642 89
spec 17635 150 2909
* 391 150
+ 500 17645
* 391 25
+ 142 17647
= 17646 17648
spec 17641 25 2909
= 17639 1
+ 6541 4828
* 506 142
+ 391 17653
* 506 17
+ 17654 17655
= 17656 1
+ 255 17500
+ 17658 4828
+ 500 5131
+ 17660 17655
= 17661 1
+ 5463 17500
+ 500 17655
+ 17664 5131
= 17665 1
+ 4831 17500
+ 4884 5131
= 17668 1
+ 17479 142
+ 13770 17670
* 506 150
+ 255 17672
= 1 17673
= 17673 1
+ 13770 17479
+ 142 17676
* 5 506
* 127 506
+ 17678 17679
+ 255 17680
= 17681 1
+ 142 17479
+ 13770 17683
+ 255 17679
+ 17678 17685
+ 17678 1
= 17686 17687
spec 6469 17479 6470
refl 17684
law 17690
subst 17688 17683 17670 17689 17691
+ 255 17687
+ 17678 6056
= 17693 17694
spec 10753 13770 10754
spec 17695 17479 17696
subst 17682 17684 17671 17692 17697
= 17673 6056
= 17672 1
* 391 42
* 506 2691
= 17702 1
+ 4830 17500
+ 4883 5131
= 17705 1
+ 13770 17500
+ 17678 5131
= 17708 17687
* 1 506
= 4885 17710
spec 66 391 2909
spec 17711 17 17712
refl 17707
law 17714
subst 17709 17500 17479 17713 17715
+ 1 5131
= 17705 17717
spec 17711 1 17712
refl 17704
law 17720
subst 17718 4830 13770 17719 17721
subst 17706 17707 17676 17716 17722
* 506 8
+ 4883 4885
= 17724 17725
* 555 8
+ 5395 5397
= 17727 17728
all 17729
spec 74 391 2909
spec 17730 1 17731
spec 17726 17 17732
subst 17703 17704 17676 17723 17733
= 17672 4885
refl 17647
law 17736
subst 17735 25 42 5853 17737
subst 17700 17701 17676 17734 17738
refl 17648
law 17740
subst 17699 17647 17676 17739 17741
subst 17675 17677 17671 17698 17742
subst 17674 17648 17671 17743 17741
+ 13770 142
+ 17745 17479
+ 17678 255
+ 17747 17679
= 17748 1
+ 17747 1
= 17750 17694
* 17 555
+ 17752 5
+ 17753 1
+ 17752 8
= 17754 17755
all 17756
spec 23 13770 2909
spec 17757 142 17758
spec 17751 17479 17759
subst 17749 17684 17671 17692 17760
+ 17745 17500
+ 17747 5131
= 17763 17750
refl 17762
law 17765
subst 17764 17500 17479 17713 17766
= 17668 17717
= 4884 1
+ 142 13770
spec 6469 13770 6470
= 4884 6056
refl 4831
law 17773
subst 17772 4830 13770 17719 17774
subst 17769 17770 17745 17771 17775
refl 17667
law 17777
subst 17768 4831 17745 17776 17778
subst 17669 17762 17746 17767 17779
subst 17669 17746 17671 17761 17780
subst 17669 17671 17648 17744 17781
= 17665 17717
refl 17663
law 17784
subst 17783 5463 4831 2909 17785
subst 17666 17667 17648 17782 17786
+ 17479 255
+ 17371 17788
= 1 17665
+ 17371 255
+ 17791 17479
* 17 506
+ 17793 500
+ 17794 17679
= 17795 1
+ 255 17479
+ 17371 17797
+ 500 17679
+ 17793 17799
+ 17793 1
= 17800 17801
+ 1 500
= 6081 17803
spec 15 255 2909
spec 17804 17479 17805
refl 17798
law 17807
subst 17802 17797 17788 17806 17808
+ 17794 1
+ 17793 6081
= 17810 17811
* 127 555
+ 17813 5
+ 17814 1
+ 17813 8
= 17815 17816
all 17817
spec 23 17371 2909
spec 17818 255 17819
spec 17812 17479 17820
subst 17796 17798 17789 17809 17821
+ 17791 17500
+ 17794 5131
= 17824 17810
refl 17823
law 17826
subst 17825 17500 17479 17713 17827
= 17664 1
+ 255 17371
spec 17804 17371 17805
= 17664 6081
spec 17711 5 17712
refl 5463
law 17834
subst 17832 4828 17371 17833 17835
subst 17829 17830 17791 17831 17836
subst 17783 5463 17791 17837 17785
subst 17666 17823 17792 17828 17838
subst 17666 17792 17789 17822 17839
subst 17790 17663 17789 17840 17785
+ 17788 17371
+ 17679 500
+ 17843 17793
= 17844 1
+ 17479 17791
+ 17679 17801
+ 17679 1
+ 17793 17848
= 17847 17849
* 142 555
+ 17851 8
+ 17851 1
+ 5 17853
= 17852 17854
all 17855
spec 34 17479 2909
spec 17856 17371 17857
spec 17850 255 17858
+ 17479 17830
+ 500 17793
+ 17679 17861
= 17862 17848
refl 17860
law 17864
subst 17863 17830 17791 17831 17865
+ 17843 1
+ 17679 6081
= 17867 17868
+ 17851 5
+ 17870 1
= 17871 17852
all 17872
spec 23 17479 2909
spec 17873 255 17874
spec 17869 17371 17875
subst 17845 17860 17846 17866 17876
subst 17845 17846 17789 17859 17877
+ 17788 4828
+ 17843 17655
= 17880 17867
refl 17879
law 17882
subst 17881 4828 17371 17833 17883
+ 1 17655
= 17661 17885
= 17660 1
= 17660 6081
refl 17658
law 17889
subst 17888 17500 17479 17713 17890
subst 17887 17797 17788 17806 17891
refl 17659
law 17893
subst 17886 17658 17788 17892 17894
subst 17662 17879 17842 17884 17895
subst 17662 17842 17789 17878 17896
subst 17662 17789 17663 17841 17897
subst 17662 17663 17648 17787 17898
= 17656 17885
refl 17652
law 17901
subst 17900 6541 17658 2909 17902
subst 17657 17659 17648 17899 17903
+ 9630 500
+ 17371 17905
= 1 17656
+ 17905 17371
* 142 506
+ 17909 391
+ 17910 17793
= 17911 1
+ 17371 500
+ 9630 17913
+ 17909 17801
+ 17909 1
+ 17793 17916
= 17915 17917
+ 9622 8
+ 9622 1
+ 5 17920
= 17919 17921
all 17922
spec 34 9630 2909
spec 17923 17371 17924
spec 17918 500 17925
+ 500 17371
+ 9630 17927
+ 391 17793
+ 17909 17929
= 17930 17916
+ 391 1
+ 1 391
= 17932 17933
spec 15 500 2909
spec 17934 17371 17935
refl 17928
law 17937
subst 17931 17927 17913 17936 17938
+ 17910 1
+ 17909 17932
= 17940 17941
+ 9622 5
+ 17943 1
= 17944 17919
all 17945
spec 23 9630 2909
spec 17946 500 17947
spec 17942 17371 17948
subst 17912 17928 17914 17939 17949
subst 17912 17914 17906 17926 17950
+ 17905 4828
+ 17910 17655
= 17953 17940
refl 17952
law 17955
subst 17954 4828 17371 17833 17956
= 17654 1
+ 500 9630
spec 17934 9630 17935
= 17654 17932
spec 17711 127 17712
refl 6541
law 17963
subst 17961 6540 9630 17962 17964
subst 17958 17959 17905 17960 17965
subst 17900 6541 17905 17966 17902
subst 17657 17952 17908 17957 17967
subst 17657 17908 17906 17951 17968
subst 17907 17652 17906 17969 17902
+ 17371 9630
+ 500 17971
+ 17793 17909
+ 391 17973
= 17974 1
+ 17371 17959
+ 391 17909
+ 17793 17977
= 17978 17801
refl 17976
law 17980
subst 17979 17959 17905 17960 17981
+ 391 17801
+ 17793 17932
= 17983 17984
+ 506 8
+ 506 1
+ 5 17987
= 17986 17988
all 17989
spec 34 500 2909
spec 17990 17371 17991
spec 17985 9630 17992
subst 17975 17976 17906 17982 17993
= 17639 17932
= 17638 1
* 391 2691
* 506 2644
= 17998 1
+ 4828 6540
+ 17655 17653
= 18001 1
+ 17371 6540
+ 17793 17653
= 18004 17801
refl 18003
law 18006
subst 18005 6540 9630 17962 18007
+ 1 17653
= 18001 18009
refl 18000
law 18011
subst 18010 4828 17371 17833 18012
subst 18002 18003 17971 18008 18013
* 506 25
+ 17655 4885
= 18015 18016
spec 17730 5 17731
spec 18017 127 18018
subst 17999 18000 17971 18014 18019
= 17638 4885
spec 6411 5 6412
refl 17645
law 18023
subst 18021 150 2691 18022 18024
subst 17996 17997 17971 18020 18025
refl 17646
law 18027
subst 17995 17645 17971 18026 18028
subst 17651 17972 17906 17994 18029
subst 17651 17906 17652 17970 18030
subst 17651 17652 17648 17904 18031
mp 17649 17650 18032
intro 18033
mp 17643 17644 18034
intro 18035
mp 17637 2909 18036
intro 18037
gen 18038
mp 17313 2909 18039
intro 18040
dne 18041
mp 17628 2909 18042
intro 18043
gen 18044
mp 17316 2909 18045
intro 18046
dne 18047
mp 5692 2909 18048
intro 18049
gen 18050
mp 1315 2909 18051
intro 18052
dne 18053
mp 5685 2909 18054
intro 18055
gen 18056
mp 1318 2909 18057
intro 18058
dne 18059
intro 18060
intro 18061
gen 18062
gen 18063
gen 18064
gen 18065
mp 1341 17621 18066
intro 18067
+ 127 161
= 1344 18069
imp 18070 89
all 18071
imp 18072 89
= 1344 161
imp 18074 89
all 18075
imp 18076 89
= 1311 6061
imp 18078 89
all 18079
imp 18080 89
imp 18081 8846
imp 6105 18082
= 2768 18
imp 18084 89
all 18085
imp 18086 89
imp 18087 12089
imp 6146 18088
all 18089
spec 1295 127 2909
spec 18090 17 18091
spec 18083 163 18092
= 163 163
spec 18075 5 2909
refl 163
law 18096
mp 18094 18095 18097
intro 18098
mp 18077 18093 18099
= 701 1297
spec 18071 1 2909
= 1342 1
= 1 18069
refl 1297
law 18105
subst 18104 1297 1298 2909 18106
+ 0 1342
= 1 18108
= 18108 1
+ 0 8781
spec 3 8781 2909
= 18108 2
refl 1298
law 18114
subst 18113 701 8781 15851 18115
subst 18110 18111 8781 18112 18116
subst 18109 1298 8781 18117 18115
subst 18103 8781 1298 18118 15851
subst 18103 1298 1297 18107 18119
mp 18101 18102 18120
intro 18121
mp 18073 18100 18122
mp 1369 2909 18123
intro 18124
gen 18125
mp 1301 2909 18126
intro 18127
dne 18128
mp 705 2909 18129
intro 18130
gen 18131
mp 1304 2909 18132
intro 18133
dne 18134
intro 18135
gen 18136
gen 18137
mp 1308 18068 18138
intro 18139
= 701 5900
imp 18141 89
all 18142
imp 18143 89
= 1344 18
imp 18145 89
all 18146
imp 18147 89
imp 18148 4920
imp 15127 18149
= 1311 18
imp 18151 89
all 18152
imp 18153 89
imp 18154 6105
imp 12576 18155
all 18156
spec 1290 17 2909
spec 18157 1 18158
spec 18150 5 18159
mp 1171 18160 2909
subst 4920 8 13 11799 2909
mp 18144 18161 18162
intro 18163
intro 18164
gen 18165
gen 18166
gen 18167
mp 1296 18140 18168
intro 18169
= 1311 127
imp 18171 89
all 18172
imp 18173 89
+ 1721 1
= 18175 142
imp 18176 89
all 18177
imp 18178 89
spec 102 142 2909
subst 6146 0 17 7164 18180
intro 18181
= 128 0
imp 18183 89
all 18184
imp 18185 89
spec 1195 17 2909
+ 0 142
= 6003 18188
imp 18189 89
all 18190
imp 18191 89
+ 0 5
= 6419 18193
imp 18194 89
all 18195
imp 18196 89
= 143 0
imp 18198 89
all 18199
imp 18200 89
imp 18197 18201
+ 856 1
= 18203 18
imp 18204 89
all 18205
imp 18206 89
imp 18207 13321
all 18208
spec 181 17 2909
spec 18209 0 18210
spec 18202 127 18211
= 18175 18188
imp 18213 89
all 18214
imp 18215 89
= 6003 1721
imp 18217 89
all 18218
imp 18219 89
= 6017 13405
imp 18221 89
all 18222
imp 18223 89
+ 13405 1
= 18225 5
imp 18226 89
all 18227
imp 18228 89
imp 18229 6029
imp 18224 18230
+ 0 127
spec 6044 2134 6045
spec 18231 18232 18233
= 2646 2134
= 6002 1
imp 18236 6029
spec 125 2646 2909
spec 18237 2134 18238
= 1 1721
spec 6411 17 6412
refl 2134
law 18242
subst 18240 2134 2646 18241 18243
mp 18235 18239 18244
mp 18220 18234 18245
= 143 18188
imp 18247 89
all 18248
imp 18249 89
= 18225 255
imp 18251 89
all 18252
imp 18253 89
imp 6060 18229
imp 18254 18255
+ 14227 1
= 18257 17
imp 18258 89
all 18259
imp 18260 89
= 18257 5
imp 18262 89
all 18263
imp 18264 89
imp 123 18265
imp 18261 18266
all 18267
spec 140 2134 2909
spec 18268 127 18269
spec 18256 18232 18270
mp 18179 18271 2909
= 127 18232
imp 5072 6060
spec 125 127 2909
spec 18274 18232 18275
= 1 18188
spec 3 127 2909
refl 18232
law 18279
subst 18277 18232 127 18278 18280
mp 18273 18276 18281
mp 18250 18272 18282
mp 18216 18246 18283
mp 18192 18212 18284
mp 18186 18187 18285
mp 1221 18182 18286
intro 18287
= 5067 142
imp 18289 89
all 18290
imp 18291 89
= 18175 1309
imp 18293 89
all 18294
imp 18295 89
= 18225 6367
imp 18297 89
all 18298
imp 18299 89
= 7381 5
imp 18301 89
all 18302
imp 18303 89
imp 18304 18229
imp 18300 18305
spec 18268 1344 18269
spec 18306 127 18307
= 2134 1344
= 1721 1
imp 18310 18229
spec 125 2134 2909
spec 18311 1344 18312
= 1 1309
refl 1344
law 18315
subst 18314 1344 2134 2909 18316
mp 18309 18313 18317
mp 18296 18308 18318
= 7289 142
imp 18320 89
all 18321
imp 18322 89
= 5067 5061
imp 18324 89
all 18325
imp 18326 89
= 7381 5083
imp 18328 89
all 18329
imp 18330 89
+ 5083 1
= 18332 5
imp 18333 89
all 18334
imp 18335 89
imp 18336 18304
imp 18331 18337
+ 6540 1
= 18339 17
imp 18340 89
all 18341
imp 18342 89
= 18339 5
imp 18344 89
all 18345
imp 18346 89
imp 123 18347
imp 18343 18348
all 18349
spec 140 1344 2909
spec 18350 1342 18351
spec 18338 127 18352
= 6081 500
imp 18354 89
all 18355
imp 18356 89
= 7381 2766
imp 18358 89
all 18359
imp 18360 89
imp 123 18361
imp 18357 18362
= 17932 391
imp 18364 89
all 18365
imp 18366 89
+ 17500 1
= 18368 4828
imp 18369 89
all 18370
imp 18371 89
imp 123 18372
imp 18367 18373
all 18374
= 17987 127
imp 18376 89
all 18377
imp 18378 89
+ 17655 1
= 18380 163
imp 18381 89
all 18382
imp 18383 89
imp 123 18384
imp 18379 18385
all 18386
all 18387
spec 172 142 2909
spec 18388 142 18389
spec 18375 1 18390
spec 18363 5 18391
spec 107 142 2909
mp 6071 18392 18393
imp 735 727
spec 221 5 2909
spec 18395 1 18396
mp 215 18397 2909
mp 219 18394 18398
mp 18327 18353 18399
= 1342 127
= 5061 1
imp 18402 18336
spec 125 1342 2909
spec 18403 127 18404
mp 18401 18405 2909
mp 18323 18400 18406
mp 18292 18319 18407
mp 18179 18288 18408
mp 18174 2909 18409
intro 18410
= 2768 142
imp 18412 89
all 18413
imp 18414 89
spec 18413 1 2909
= 5871 1721
+ 1 2766
= 18418 6410
= 2766 142
imp 18419 18420
+ 1 17500
= 18422 13
= 17500 5
imp 18423 18424
all 18425
spec 46 1311 2909
spec 18426 127 18427
spec 18421 142 18428
= 2767 1
+ 5083 2766
= 18431 1
* 500 150
= 18433 1
= 18433 2768
refl 11292
law 18436
subst 18435 25 5 2909 18437
subst 18434 1309 1721 2909 18438
= 1 18433
* 500 128
+ 5083 2768
= 18441 18442
* 391 8
+ 4828 4830
= 18444 18445
all 18446
spec 74 255 2909
spec 18447 17 18448
spec 18443 1 18449
subst 18440 11292 11293 18450 18437
subst 18432 11292 1721 18439 18451
= 2767 18418
= 1 5083
refl 5061
law 18455
subst 18454 5061 142 2909 18456
refl 5871
law 18458
subst 18453 142 5061 18457 18459
subst 18430 11293 1721 18452 18460
mp 18417 18429 18461
mp 18171 18416 18462
intro 18463
mp 18415 2909 18464
intro 18465
gen 18466
mp 122 2909 18467
intro 18468
dne 18469
mp 18174 2909 18470
intro 18471
mp 215 18411 18472
intro 18473
dne 18474
mp 18174 2909 18475
intro 18476
gen 18477
mp 11265 2909 18478
intro 18479
dne 18480
mp 15127 2909 18481
intro 18482
gen 18483
mp 704 2909 18484
intro 18485
dne 18486
intro 18487
intro 18488
gen 18489
gen 18490
gen 18491
mp 1291 18170 18492
intro 18493
mp 1266 2909 2909
intro 18495
intro 18496
mp 1268 2909 18497
intro 18498
dne 18499
mp 1265 18500 7436
intro 18501
dne 18502
mp 731 2909 18503
mp 1268 2909 17125
intro 18505
dne 18506
mp 399 2909 18507
imp 606 399
imp 602 18509
all 18510
imp 18511 89
imp 2825 18512
imp 18513 89
imp 18514 89
imp 4211 18515
mp 18514 2909 2909
intro 18517
intro 18518
mp 18516 2909 18519
intro 18520
dne 18521
mp 18511 2909 2909
intro 18523
intro 18524
mp 18513 18522 18525
intro 18526
dne 18527
spec 18510 1 18528
mp 606 18529 2909
mp 399 18530 2909
intro 18531
intro 18532
gen 18533
mp 1272 18508 18534
intro 18535
mp 1275 18504 18536
intro 18537
intro 18538
gen 18539
gen 18540
gen 18541
mp 1282 18494 18542
intro 18543
imp 1235 89
all 18545
imp 18546 89
imp 16394 89
all 18548
imp 18549 89
spec 18548 1 2909
imp 1411 16394
imp 1452 16420
all 18553
imp 16512 16446
all 18555
all 18556
spec 1239 127 2909
spec 18557 17 18558
spec 18554 5 18559
spec 18552 1 18560
mp 1211 18561 2909
mp 1235 18551 18562
intro 18563
mp 18550 2909 18564
intro 18565
gen 18566
mp 1213 2909 18567
intro 18568
dne 18569
mp 18547 2909 18570
intro 18571
gen 18572
mp 1216 16922 18573
intro 18574
dne 18575
mp 1258 2909 18576
intro 18577
= 5 5
imp 206 18579
+ 59 17
= 18581 17
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
imp 201 18586
imp 18587 89
imp 692 18588
imp 18589 89
imp 18580 18590
imp 18591 89
spec 1256 5 2909
intro 3601
mp 18580 2909 18594
mp 18589 18595 16982
intro 18596
mp 18592 18593 18597
intro 18598
mp 1258 2909 18599
intro 18600
mp 207 18578 18601
intro 18602
dne 18603
gen 18604
gen 18605
mp 1260 18544 18606
intro 18607
mp 1223 2909 17015
mp 819 2909 17009
spec 1226 5 2909
mp 1210 2909 16527
intro 18612
dne 18613
mp 1208 18611 18614
intro 18615
mp 1228 18610 18616
intro 18617
intro 18618
mp 1232 18609 18619
intro 18620
intro 18621
gen 18622
gen 18623
gen 18624
gen 18625
mp 1240 18608 18626
intro 18627
spec 746 1 2909
mp 692 18629 2909
imp 16326 89
all 18631
imp 18632 89
imp 16338 89
all 18634
imp 18635 89
subst 1242 5 208 2909 3601
= 7 183
imp 18638 89
all 18639
imp 18640 89
+ 16732 5
= 18642 142
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
imp 18641 18647
imp 18648 89
imp 18649 89
all 18650
spec 487 1 2909
spec 486 17 18652
+ 7951 1
= 18654 255
imp 18655 89
imp 16034 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
= 7 256
imp 18665 89
all 18666
imp 18667 89
+ 261 1
= 18669 500
imp 18670 89
imp 18668 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
spec 18677 1 2909
imp 280 18644
imp 18681 89
spec 18659 5 2909
mp 280 2909 2909
mp 18643 18684 2909
intro 18685
mp 18682 18683 18686
intro 18687
mp 18661 18680 18688
intro 18689
mp 18679 2909 18690
intro 18691
gen 18692
mp 18645 2909 18693
intro 18694
dne 18695
intro 18696
mp 18646 2909 2909
intro 18698
intro 18699
mp 18648 2909 18700
intro 18701
dne 18702
mp 18646 18697 18703
intro 18704
mp 18641 2909 2909
intro 18706
intro 18707
mp 18648 2909 18708
intro 18709
dne 18710
mp 18641 18705 18711
intro 18712
mp 18649 18713 2909
mp 18664 2909 18714
intro 18715
gen 18716
mp 18651 18653 18717
intro 18718
dne 18719
subst 18636 208 5 18637 18720
mp 18633 2909 18721
intro 18722
gen 18723
mp 211 18630 18724
intro 18725
dne 18726
intro 18727
gen 18728
gen 18729
mp 1220 18628 18730
intro 18731
mp 102 2909 15681
spec 92 1 2909
mp 92 2909 18734
intro 2909
intro 18736
gen 18737
mp 1199 18735 18738
intro 18739
mp 1202 18733 18740
intro 18741
gen 18742
mp 1206 18732 18743
intro 18744
spec 228 0 6634
mp 1194 18746 2909
mp 112 18747 6655
intro 18748
gen 18749
mp 1196 18745 18750
intro 18751
intro 15398
intro 18753
gen 18754
intro 18755
gen 18756
gen 18757
mp 1191 18752 18758
intro 18759
imp 6105 1167
imp 17091 18761
spec 1175 1 2909
spec 1174 127 18763
spec 18762 17 18764
mp 606 18765 2909
mp 1369 18766 2909
mp 399 11243 18767
mp 731 18768 2909
intro 18769
intro 18770
gen 18771
intro 18772
intro 18773
gen 18774
gen 18775
gen 18776
mp 1186 18760 18777
intro 18778
= 15856 17
spec 18172 59 2909
* 255 69
= 18782 1
* 5061 5
= 18784 1
= 18784 64
refl 15613
law 18787
subst 18786 1342 127 2909 18788
subst 18785 701 17 2909 18789
= 1 18784
* 255 70
= 15568 18792
* 2766 1
* 500 59
= 18794 18795
all 18796
spec 86 142 2909
spec 18797 5 18798
spec 18793 1 18799
subst 18791 15613 15856 18800 18788
subst 18783 15613 17 18790 18801
mp 18780 18781 18802
intro 18803
mp 18174 2909 18804
intro 18805
gen 18806
mp 704 2909 18807
intro 18808
dne 18809
mp 15127 2909 18810
intro 18811
gen 18812
mp 704 2909 18813
intro 18814
dne 18815
intro 18816
intro 18817
gen 18818
gen 18819
gen 18820
mp 1176 18779 18821
intro 18822
= 8336 1125
imp 18824 89
all 18825
imp 18826 89
+ 1130 253
= 17 18828
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
imp 18827 18833
imp 18834 89
imp 18835 89
imp 1122 18836
imp 18837 89
imp 18838 89
imp 386 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
imp 1972 1958
imp 18848 89
imp 18849 89
imp 386 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 2073 119
imp 18858 18859
= 254 10597
imp 18861 89
all 18862
imp 18863 89
+ 10602 142
= 17 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18864 18870
imp 18871 89
imp 18872 89
imp 11647 18873
imp 18874 89
imp 18875 89
imp 386 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 11658 119
imp 18884 18885
all 18886
imp 13042 638
imp 18888 89
imp 18889 89
imp 386 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 13053 119
imp 18898 18899
all 18900
all 18901
spec 654 127 2909
spec 18902 183 18903
spec 18887 1 18904
spec 18860 6 18905
mp 1150 18906 2909
imp 659 10549
all 18908
= 1080 1944
imp 18910 89
all 18911
imp 18912 89
+ 1949 276
= 17 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18913 18919
imp 18920 89
imp 18921 89
imp 1972 18922
imp 18923 89
imp 18924 89
imp 386 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 18909 18933
imp 11951 18934
imp 505 8935
all 18936
all 18937
imp 18938 1093
imp 18939 89
imp 18940 89
imp 386 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 403 18949
imp 10060 18950
all 18951
spec 1108 127 2909
spec 18952 17 18953
spec 18935 5 18954
mp 649 18955 2909
mp 609 18956 2909
mp 18847 18907 18957
intro 18958
mp 1152 2909 18959
imp 1122 10509
imp 18961 89
imp 18962 89
imp 386 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
spec 18860 5 18905
mp 1150 18972 2909
imp 18909 89
imp 18974 2073
imp 11951 18975
imp 18938 539
imp 18977 89
imp 18978 89
imp 386 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 423 18987
imp 10060 18988
all 18989
spec 1077 127 2909
spec 18990 17 18991
spec 18976 5 18992
mp 649 18993 2909
mp 611 18994 2909
mp 18971 18973 18995
intro 18996
mp 1154 18960 18997
intro 18998
intro 18999
intro 19000
gen 19001
gen 19002
gen 19003
gen 19004
mp 1163 18823 19005
intro 19006
imp 550 89
all 19008
imp 19009 89
imp 1112 19010
all 19011
imp 468 89
all 19013
imp 19014 89
ind 1112
spec 19013 0 2909
spec 683 1 2909
mp 683 19017 19018
intro 19019
mp 19015 19016 19020
imp 1150 89
all 19022
imp 19023 89
spec 19022 1 2909
imp 611 1150
imp 598 19026
imp 505 1888
all 19028
all 19029
imp 19030 539
imp 19031 89
imp 19032 89
imp 386 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 663 19041
imp 10004 19042
all 19043
spec 1077 17 2909
spec 19044 5 19045
spec 19027 1 19046
mp 1070 19047 2909
mp 1073 19048 2909
mp 550 19025 19049
intro 19050
mp 19024 2909 19051
intro 19052
spec 19022 208 2909
= 1080 1125
imp 19055 89
all 19056
imp 19057 89
+ 1130 276
= 17 19059
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 19058 19064
imp 19065 89
imp 19066 89
imp 1122 19067
imp 19068 89
imp 19069 89
imp 386 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 609 19078
imp 598 19079
imp 19030 1093
imp 19081 89
imp 19082 89
imp 386 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 661 19091
imp 10004 19092
all 19093
spec 1108 17 2909
spec 19094 5 19095
spec 19080 1 19096
mp 1070 19097 2909
mp 1072 19098 2909
mp 1104 19054 19099
intro 19100
mp 19024 2909 19101
intro 19102
mp 1073 19053 19103
intro 19104
dne 19105
mp 19024 2909 19106
intro 19107
gen 19108
mp 1111 2909 19109
intro 19110
dne 19111
intro 19112
gen 19113
mp 19012 19021 19114
gen 19115
mp 1114 19007 19116
intro 19117
+ 1123 1
= 19119 1944
imp 19120 89
all 19121
imp 19122 89
+ 1949 256
= 17 19124
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19123 19129
imp 19130 89
imp 19131 89
imp 1972 19132
imp 19133 89
imp 19134 89
imp 386 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
= 7 781
imp 19144 89
all 19145
imp 19146 89
* 1 781
+ 19148 5
= 500 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19147 19154
imp 19155 89
imp 19156 322
imp 1938 19157
all 19158
all 19159
imp 19160 89
imp 19131 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
all 19167
imp 903 322
imp 10591 19169
all 19170
all 19171
imp 19172 89
imp 10610 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
= 555 991
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 989 19186
imp 19187 89
imp 19188 322
imp 983 19189
all 19190
all 19191
imp 19192 89
imp 979 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
all 19201
all 19202
spec 1014 5 2909
spec 19203 1 19204
spec 1012 276 19205
spec 19181 183 19206
+ 1942 1
= 19208 10597
imp 19209 89
all 19210
imp 19211 89
+ 10602 501
= 17 19213
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19212 19218
imp 19219 89
imp 19220 89
imp 11647 19221
imp 19222 89
imp 19223 89
imp 386 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
+ 10595 1
= 19233 13472
imp 19234 89
all 19235
imp 19236 89
+ 13477 1115
= 17 19238
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 19237 19243
imp 19244 89
imp 19245 89
imp 13469 19246
imp 19247 89
imp 19248 89
imp 386 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 13816 19131
= 3010 1944
imp 19259 89
all 19260
imp 19261 89
+ 1949 255
= 17 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19262 19268
imp 19269 89
imp 13817 19270
imp 19271 89
imp 19258 19272
imp 19273 89
= 127 379
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
imp 377 19279
imp 19280 89
= 255 315
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 313 19286
imp 19287 89
= 255 414
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
imp 412 19293
imp 19294 89
imp 8928 19295
= 255 428
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 427 19301
imp 19302 89
imp 8930 19303
imp 19304 89
imp 19296 19305
imp 19306 89
imp 19288 19307
imp 10591 19308
all 19309
all 19310
= 127 19213
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19212 19316
imp 19317 89
imp 19318 89
imp 19311 19319
imp 19320 89
imp 19321 89
imp 19281 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
spec 19255 5 2909
spec 19325 1 2909
= 371 2934
imp 19330 89
all 19331
imp 19332 89
* 1 2934
+ 19334 0
= 142 19335
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19333 19340
imp 19341 89
= 371 501
imp 19343 89
all 19344
imp 19345 89
= 371 1115
imp 19347 89
all 19348
imp 19349 89
* 51 142
s 19351
= 7 19352
imp 19353 89
all 19354
imp 19355 89
* 1 19352
+ 19357 5
= 255 19358
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 19356 19363
imp 19364 89
= 7 7802
imp 19366 89
all 19367
imp 19368 89
* 1 7802
+ 19370 5
= 127 19371
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 19369 19376
imp 19377 89
imp 19365 19378
imp 19350 19379
spec 19159 0 2909
spec 19380 0 19381
spec 475 255 2909
mp 19346 19382 19383
mp 19342 19384 2909
mp 386 2909 19385
= 5 391
imp 19387 89
* 406 255
s 19389
= 405 19390
imp 19391 89
all 19392
imp 19393 89
* 1 19390
+ 19395 6
= 500 19396
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
imp 19394 19401
imp 19402 89
= 8300 1934
imp 19404 89
all 19405
imp 19406 89
= 1080 10587
imp 19408 89
all 19409
imp 19410 89
* 1079 500
s 19412
= 7 19413
imp 19414 89
all 19415
imp 19416 89
* 1 19413
+ 19418 5
= 391 19419
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
imp 19417 19424
imp 19425 89
* 1079 142
s 19427
= 7 19428
imp 19429 89
all 19430
imp 19431 89
* 1 19428
+ 19433 5
= 255 19434
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
imp 19432 19439
imp 19440 89
imp 19426 19441
imp 19411 19442
imp 998 19156
imp 13466 19444
all 19445
spec 19446 6 2909
spec 19443 208 19447
= 1080 6
imp 19449 89
all 19450
imp 19451 89
imp 4016 19452
spec 190 6 2909
spec 19453 391 19454
mp 1830 19455 2909
mp 19407 19448 19456
imp 1881 19403
= 7 19390
imp 19459 89
all 19460
imp 19461 89
+ 19395 5
= 500 19463
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 19462 19468
imp 19469 89
imp 1883 19470
imp 19471 89
imp 19458 19472
* 276 500
s 19474
= 7 19475
imp 19476 89
all 19477
imp 19478 89
* 1 19475
+ 19480 5
= 391 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19479 19486
imp 19487 89
imp 8926 607
all 19489
= 405 19413
imp 19491 89
all 19492
imp 19493 89
+ 19418 6
= 391 19495
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 19494 19500
imp 19501 89
imp 19490 19502
imp 19490 89
imp 19504 19426
imp 19505 89
imp 19503 19506
imp 19507 89
imp 19488 19508
imp 5130 19509
* 406 391
s 19511
= 405 19512
imp 19513 89
all 19514
imp 19515 89
* 1 19512
+ 19517 6
= 506 19518
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19516 19523
imp 19524 89
imp 10565 19525
= 7 19512
imp 19527 89
all 19528
imp 19529 89
+ 19517 5
= 506 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 19530 19536
imp 19537 89
imp 10567 19538
imp 19539 89
imp 19526 19540
imp 19541 89
imp 998 19542
imp 8922 19543
all 19544
spec 19545 5 2909
spec 19510 1 19546
mp 1830 19547 2909
all 19446
imp 13629 1031
all 19550
all 19551
= 444 10587
imp 19553 89
all 19554
imp 19555 89
imp 363 19488
imp 19556 19557
imp 19552 19558
s 8970
= 184 19560
imp 19561 89
all 19562
imp 19563 89
* 183 555
s 19565
= 7 19566
imp 19567 89
all 19568
imp 19569 89
* 1 19566
+ 19571 5
= 1671 19572
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19570 19577
imp 19578 89
imp 19579 998
imp 19564 19580
all 19581
all 19582
imp 19156 998
imp 13466 19584
imp 19583 19585
all 19586
* 183 1671
s 19588
= 7 19589
imp 19590 89
all 19591
imp 19592 89
* 1 19589
+ 19594 5
= 1831 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
imp 19602 1030
imp 888 19603
all 19604
all 19605
imp 903 1030
imp 1038 19607
imp 19606 19608
all 19609
all 19610
* 183 1831
s 19612
= 7 19613
imp 19614 89
all 19615
imp 19616 89
* 1 19613
+ 19618 5
= 8970 19619
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 19617 19624
imp 19625 89
= 1671 896
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 894 19631
imp 19632 89
imp 19626 19633
imp 888 19634
all 19635
all 19636
= 506 944
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
imp 942 19642
imp 19643 89
imp 19644 19579
imp 1038 19645
imp 19637 19646
all 19647
all 19648
all 19649
* 183 8970
s 19651
= 7 19652
imp 19653 89
all 19654
imp 19655 89
* 1 19652
+ 19657 5
= 9043 19658
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
imp 19656 19663
imp 19664 89
imp 19665 903
imp 888 19666
all 19667
all 19668
imp 1045 19602
imp 1038 19670
imp 19669 19671
all 19672
all 19673
all 19674
all 19675
= 12096 1023
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 1021 19681
imp 19682 89
imp 19683 903
imp 888 19684
all 19685
all 19686
= 8970 896
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
imp 894 19692
imp 19693 89
imp 1045 19694
imp 1038 19695
imp 19687 19696
all 19697
all 19698
all 19699
all 19700
all 19701
spec 1054 255 2909
spec 19702 142 19703
spec 19676 127 19704
spec 19650 17 19705
spec 19611 1115 19706
spec 19587 5 19707
spec 19559 1 19708
mp 19549 19709 2909
mp 1938 19710 2909
mp 322 19711 2909
mp 19156 19548 19712
mp 19458 2909 2909
intro 19714
intro 19715
mp 19473 19713 19716
intro 19717
dne 19718
mp 1881 19719 2909
mp 19403 19457 19720
intro 19721
mp 1882 2909 19722
spec 19443 1 19447
mp 19407 19724 19456
mp 19471 2909 2909
intro 19726
intro 19727
mp 19473 19713 19728
intro 19729
dne 19730
mp 1883 19731 2909
mp 19470 19725 19732
intro 19733
mp 1884 19723 19734
intro 19735
intro 19736
= 25 506
imp 19738 89
all 19739
imp 19740 89
imp 1455 4016
imp 136 19742
spec 225 5 2909
spec 19743 391 19744
imp 7085 136
spec 715 5 2909
spec 19746 391 19747
mp 1938 19748 2909
mp 19741 19745 19749
mp 19388 19750 2909
mp 1830 19737 19751
mp 1887 2909 19752
intro 19753
imp 8926 1177
all 19755
* 404 142
s 19757
= 8300 19758
imp 19759 89
all 19760
imp 19761 89
* 1 19758
+ 19763 183
= 255 19764
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19762 19769
imp 19770 89
imp 19756 19771
imp 19756 89
= 184 19758
imp 19774 89
all 19775
imp 19776 89
+ 19763 17
= 255 19778
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 19777 19783
imp 19784 89
imp 19773 19785
imp 19786 89
imp 19772 19787
imp 19788 89
subst 1242 5 391 2909 3601
imp 1879 400
imp 8926 19791
all 19792
* 13633 142
s 19794
= 405 19795
imp 19796 89
all 19797
imp 19798 89
* 1 19795
+ 19800 6
= 255 19801
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19799 19806
imp 19807 89
imp 19793 19808
imp 19793 89
= 7 19795
imp 19811 89
all 19812
imp 19813 89
+ 19800 5
= 255 19815
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
imp 19814 19820
imp 19821 89
imp 19810 19822
imp 19823 89
imp 19809 19824
imp 19825 89
* 1934 127
s 19827
= 7 19828
imp 19829 89
all 19830
imp 19831 89
* 1 19828
+ 19833 5
= 142 19834
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 19832 19839
imp 19840 89
= 8220 19828
imp 19842 89
all 19843
imp 19844 89
+ 19833 391
= 142 19846
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 19845 19851
imp 19852 89
+ 1934 1
* 10587 142
s 19855
= 19854 19856
imp 19857 89
all 19858
imp 19859 89
* 1 19856
+ 19861 506
= 255 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 19860 19867
imp 19868 89
= 7 19856
imp 19870 89
all 19871
imp 19872 89
+ 19861 5
= 255 19874
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
imp 19873 19879
imp 19880 89
imp 19881 16832
imp 19869 19882
* 13462 255
s 19884
= 184 19885
imp 19886 89
all 19887
imp 19888 89
* 1 19885
+ 19890 17
= 500 19891
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19889 19896
imp 19897 89
= 7 19885
imp 19899 89
all 19900
imp 19901 89
+ 19890 5
= 500 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19902 19908
imp 19909 89
imp 19910 119
imp 19898 19911
all 19912
= 184 19475
imp 19914 89
all 19915
imp 19916 89
+ 19480 17
= 391 19918
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
imp 19917 19923
imp 19924 89
imp 19488 119
imp 19925 19926
all 19927
all 19928
= 506 344
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 342 19934
imp 19935 89
= 506 356
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
imp 355 19941
imp 19942 89
imp 19943 119
imp 19936 19944
all 19945
all 19946
all 19947
spec 369 127 2909
spec 19948 17 19949
spec 19929 391 19950
spec 19913 500 19951
spec 19883 1 19952
* 1934 255
s 19954
= 8220 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 391
= 500 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
= 19854 1934
imp 19969 89
all 19970
imp 19971 89
+ 10587 1
= 19973 10587
imp 19974 89
all 19975
imp 19976 89
* 10587 500
s 19978
= 7 19979
imp 19980 89
all 19981
imp 19982 89
* 1 19979
+ 19984 5
= 391 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 19983 19990
imp 19991 89
imp 19992 19881
imp 19977 19993
spec 19446 391 2909
spec 19994 500 19995
spec 107 1115 2909
mp 19972 19996 19997
mp 19968 19998 2909
mp 19853 19953 19999
= 184 821
imp 20001 89
all 20002
imp 20003 89
* 1 821
+ 20005 17
= 255 20006
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
imp 20004 20011
imp 20012 89
subst 20013 5 391 2909 2909
mp 19841 20000 20014
subst 19826 500 1 20015 2909
subst 19789 391 5 19790 20016
mp 1887 2909 20017
intro 20018
mp 19388 19754 20019
intro 20020
dne 20021
intro 20022
intro 20023
gen 20024
gen 20025
mp 1972 2909 20026
mp 19131 20027 2909
intro 20028
mp 19134 19386 20029
intro 20030
mp 19137 19329 20031
intro 20032
mp 19327 19328 20033
intro 20034
intro 20035
mp 19258 2909 18736
mp 13816 2909 2909
intro 20038
dne 20039
intro 20040
mp 19271 20037 20041
intro 20042
mp 19274 20036 20043
intro 20044
mp 19160 2909 2909
intro 20046
intro 20047
mp 19162 2909 20048
intro 20049
dne 20050
mp 19160 20045 20051
intro 20052
mp 19131 2909 2909
intro 20054
intro 20055
mp 19162 2909 20056
intro 20057
dne 20058
mp 19131 20053 20059
intro 20060
mp 19163 20061 2909
mp 19257 2909 20062
intro 20063
gen 20064
mp 19165 2909 20065
intro 20066
dne 20067
mp 19232 2909 20068
intro 20069
gen 20070
mp 19168 19207 20071
intro 20072
dne 20073
intro 20074
mp 979 2909 2909
intro 20076
intro 20077
mp 1060 2909 20078
intro 20079
dne 20080
mp 979 20075 20081
intro 20082
mp 1058 2909 2909
intro 20084
intro 20085
mp 1060 2909 20086
intro 20087
dne 20088
mp 1058 20083 20089
intro 20090
mp 1061 2909 2909
intro 20092
intro 20093
mp 1063 2909 20094
intro 20095
dne 20096
mp 1061 20091 20097
intro 20098
mp 386 2909 2909
intro 20100
intro 20101
mp 1063 2909 20102
intro 20103
dne 20104
mp 386 20099 20105
intro 20106
mp 1064 20107 2909
mp 19143 2909 20108
intro 20109
gen 20110
mp 1066 2909 20111
intro 20112
dne 20113
mp 18847 2909 20114
intro 20115
gen 20116
mp 1069 2909 20117
intro 20118
dne 20119
intro 20120
intro 20121
gen 20122
gen 20123
gen 20124
mp 1109 19118 20125
intro 20126
imp 19270 89
imp 1972 20128
imp 20129 89
imp 20130 89
imp 386 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 19270 19161
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
spec 19181 17 19206
= 5078 10597
imp 20148 89
all 20149
imp 20150 89
+ 10602 500
= 17 20152
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
imp 20151 20157
imp 20158 89
imp 20159 89
imp 11647 20160
imp 20161 89
imp 20162 89
imp 386 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
= 8220 13472
imp 20172 89
all 20173
imp 20174 89
+ 13477 391
= 17 20176
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 20175 20181
imp 20182 89
imp 20183 89
imp 13469 20184
imp 20185 89
imp 20186 89
imp 386 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
= 127 20152
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20151 20200
imp 20201 89
imp 20202 89
imp 19311 20203
imp 20204 89
imp 20205 89
imp 19281 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
spec 20193 5 2909
spec 20209 1 2909
mp 19270 20027 2909
intro 20214
mp 20130 19386 20215
intro 20216
mp 20133 20213 20217
intro 20218
mp 20211 20212 20219
intro 20220
intro 20221
mp 19258 2909 20041
mp 19271 20223 18736
intro 20224
mp 19274 20222 20225
intro 20226
mp 20140 2909 20048
intro 20228
dne 20229
mp 19160 20227 20230
intro 20231
mp 19270 2909 2909
intro 20233
intro 20234
mp 20140 2909 20235
intro 20236
dne 20237
mp 19270 20232 20238
intro 20239
mp 20141 20240 2909
mp 20195 2909 20241
intro 20242
gen 20243
mp 20143 2909 20244
intro 20245
dne 20246
mp 20171 2909 20247
intro 20248
gen 20249
mp 20146 20147 20250
intro 20251
dne 20252
intro 20253
mp 979 20254 20081
intro 20255
mp 1058 20256 20089
intro 20257
mp 1061 20258 20097
intro 20259
mp 386 20260 20105
intro 20261
mp 1064 20262 2909
mp 20139 2909 20263
intro 20264
gen 20265
mp 1066 2909 20266
intro 20267
dne 20268
mp 18971 2909 20269
intro 20270
gen 20271
mp 1069 2909 20272
intro 20273
dne 20274
intro 20275
intro 20276
gen 20277
gen 20278
gen 20279
mp 1078 20127 20280
intro 20281
* 276 391
s 20283
= 7 20284
imp 20285 89
all 20286
imp 20287 89
* 1 20284
+ 20289 5
= 506 20290
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 20288 20295
imp 20296 89
imp 20297 89
all 20298
imp 1030 89
all 20300
imp 20301 89
= 1671 315
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 313 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
all 20312
spec 498 500 2909
spec 20313 255 20314
spec 20302 5 20315
= 184 20284
imp 20317 89
all 20318
imp 20319 89
+ 20289 17
= 506 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20320 20326
imp 20327 89
* 253 506
s 20329
= 7 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 5
= 555 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
= 184 784
imp 20344 89
all 20345
imp 20346 89
* 1 784
+ 20348 17
= 500 20349
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
imp 20347 20354
imp 20355 89
= 7 784
imp 20357 89
all 20358
imp 20359 89
+ 20348 5
= 500 20361
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 20360 20366
imp 20367 89
* 253 500
s 20369
= 184 20370
imp 20371 89
all 20372
imp 20373 89
* 1 20370
+ 20375 17
= 391 20376
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20374 20381
imp 20382 89
= 7 20370
imp 20384 89
all 20385
imp 20386 89
+ 20375 5
= 391 20388
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 20387 20393
imp 20394 89
imp 20395 119
imp 20383 20396
s 9676
= 184 20398
imp 20399 89
all 20400
imp 20401 89
* 1 20398
+ 20403 17
= 506 20404
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
imp 20402 20409
imp 20410 89
= 7 20398
imp 20412 89
all 20413
imp 20414 89
+ 20403 5
= 506 20416
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
imp 20415 20421
imp 20422 89
imp 20423 119
imp 20411 20424
all 20425
* 276 506
s 20427
= 184 20428
imp 20429 89
all 20430
imp 20431 89
* 1 20428
+ 20433 17
= 555 20434
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 20432 20439
imp 20440 89
= 7 20428
imp 20442 89
all 20443
imp 20444 89
+ 20433 5
= 555 20446
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 20445 20451
imp 20452 89
imp 20453 119
imp 20441 20454
all 20455
all 20456
= 1671 344
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
imp 342 20462
imp 20463 89
= 1671 356
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 355 20469
imp 20470 89
imp 20471 119
imp 20464 20472
all 20473
all 20474
all 20475
spec 369 255 2909
spec 20476 142 20477
spec 20457 17 20478
spec 20426 1 20479
spec 20397 5 20480
imp 20343 20395
imp 5051 20482
imp 983 19580
all 20484
spec 20485 17 2909
spec 20483 1 20486
mp 4721 20487 2909
mp 20297 20488 2909
mp 20368 20481 20489
mp 20356 20490 2909
subst 20343 1 5 20491 2909
mp 20328 2909 20492
intro 20493
gen 20494
mp 20299 20316 20495
intro 20496
dne 20497
intro 20498
intro 20499
intro 20500
gen 20501
gen 20502
gen 20503
gen 20504
gen 20505
gen 20506
gen 20507
mp 1055 20282 20508
intro 20509
imp 772 731
imp 692 20511
all 20512
= 6073 5
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
imp 20513 20518
imp 20519 89
imp 20520 89
imp 692 20521
imp 20522 89
imp 20523 89
all 20524
+ 10013 1
= 20526 5
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
imp 734 20531
imp 20532 89
imp 20533 89
imp 692 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
spec 744 128 2909
spec 20539 5 20540
imp 1030 322
imp 554 20542
all 20543
all 20544
imp 20545 89
imp 637 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 998 951
imp 983 20555
all 20556
all 20557
imp 20558 89
all 20559
= 8 255
imp 20561 89
all 20562
imp 20563 89
imp 20564 731
imp 692 20565
all 20566
imp 1030 951
imp 554 20568
all 20569
all 20570
imp 20571 89
all 20572
imp 20573 89
imp 13170 20574
imp 20567 20575
imp 692 20576
= 17932 5
imp 20578 89
all 20579
imp 20580 89
imp 19579 951
imp 888 20582
all 20583
all 20584
imp 20585 89
all 20586
imp 20587 89
imp 20581 20588
imp 734 20589
imp 692 20590
all 20591
= 17987 5
imp 20593 89
all 20594
imp 20595 89
= 1831 896
imp 20597 89
all 20598
imp 20599 89
imp 20600 89
imp 894 20601
imp 20602 89
imp 20603 951
imp 888 20604
all 20605
all 20606
imp 20607 89
all 20608
imp 20609 89
imp 20596 20610
imp 734 20611
imp 692 20612
all 20613
all 20614
spec 964 142 2909
spec 20615 127 20616
spec 20592 17 20617
spec 20577 1 20618
mp 692 20619 2909
mp 20513 20620 2909
= 6056 6072
imp 20622 89
all 20623
imp 20624 89
= 6081 10013
imp 20626 89
all 20627
imp 20628 89
imp 20530 13170
imp 20629 20630
= 17932 17
imp 20632 89
all 20633
imp 20634 89
imp 123 20581
imp 20635 20636
all 20637
spec 140 142 2909
spec 20638 6061 20639
spec 20631 1 20640
= 6061 6061
spec 20623 5 2909
refl 6061
law 20644
mp 20642 20643 20645
intro 20646
mp 20625 20641 20647
mp 20517 20648 2909
mp 6060 20621 20649
imp 19579 322
imp 1830 20651
all 20652
all 20653
imp 20654 89
imp 8830 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
s 7921
= 254 20664
imp 20665 89
all 20666
imp 20667 89
* 1 20664
+ 20669 142
= 5 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 20668 20675
imp 20676 89
= 142 19149
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 19147 20682
imp 20683 89
= 127 19149
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
imp 19147 20689
imp 20690 89
imp 20684 20691
imp 554 20692
all 20693
all 20694
imp 20695 89
imp 20677 20696
imp 20697 89
imp 20698 89
all 20699
imp 20564 399
imp 692 20701
all 20702
imp 16713 606
imp 692 20704
all 20705
* 501 142
s 20707
= 184 20708
imp 20709 89
all 20710
imp 20711 89
* 1 20708
+ 20713 17
= 5 20714
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
imp 20712 20719
imp 20720 89
= 255 896
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
imp 894 20726
imp 20727 89
imp 20728 910
imp 1830 20729
all 20730
all 20731
imp 20732 89
imp 20721 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 727 20738
imp 20706 20739
imp 874 20740
imp 727 602
imp 692 20742
all 20743
= 5 20349
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20347 20749
imp 20750 89
= 500 991
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
imp 989 20756
imp 20757 89
= 127 991
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
imp 989 20763
imp 20764 89
imp 20758 20765
imp 888 20766
all 20767
all 20768
imp 20769 89
imp 20751 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 772 20775
imp 20744 20776
imp 768 20777
all 20778
spec 926 1 2909
spec 925 5 20780
spec 20779 127 20781
spec 20741 17 20782
mp 688 20783 2909
mp 20703 20784 2909
= 20526 17
imp 20786 89
all 20787
imp 20788 89
= 128 10013
imp 20790 89
all 20791
imp 20792 89
= 143 10016
imp 20794 89
all 20795
imp 20796 89
+ 10016 1
= 20798 5
imp 20799 89
all 20800
imp 20801 89
imp 20802 936
imp 20797 20803
spec 13324 6072 13325
spec 20804 5 20805
= 5950 6072
spec 20791 255 2909
spec 5851 255 5852
mp 20807 20808 20809
intro 20810
mp 20793 20806 20811
mp 20789 20812 2909
mp 132 20785 20813
imp 19602 322
imp 3264 20815
all 20816
all 20817
imp 20818 89
imp 8885 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
spec 20825 1 2909
imp 1030 20691
imp 554 20829
all 20830
all 20831
imp 20832 89
imp 20677 20833
imp 20834 89
spec 20658 17 2909
mp 20677 2909 2909
= 255 19481
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
imp 19479 20842
imp 20843 89
= 142 19481
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 19479 20849
imp 20850 89
imp 20844 20851
imp 5104 20852
= 255 991
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 989 20858
imp 20859 89
imp 20758 20860
imp 3264 20861
all 20862
spec 20863 5 2909
spec 20853 1 20864
mp 554 20865 2909
* 276 555
s 20867
= 7 20868
imp 20869 89
all 20870
imp 20871 89
* 1 20868
+ 20873 5
= 1671 20874
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20872 20879
imp 20880 89
imp 20881 20844
imp 5104 20882
imp 19602 20758
imp 3264 20884
all 20885
spec 20886 5 2909
spec 20883 1 20887
mp 554 20888 2909
mp 1030 20889 2909
mp 20684 20866 20890
intro 20891
intro 20892
gen 20893
gen 20894
mp 20832 20837 20895
intro 20896
mp 20835 20836 20897
intro 20898
mp 20660 20828 20899
intro 20900
intro 20901
mp 20695 2909 2909
intro 20903
intro 20904
mp 20697 2909 20905
intro 20906
dne 20907
mp 20695 20902 20908
intro 20909
intro 20837
intro 20911
mp 20697 2909 20912
intro 20913
dne 20914
mp 20677 20910 20915
intro 20916
mp 20698 20917 2909
mp 20827 2909 20918
intro 20919
gen 20920
mp 20700 20814 20921
intro 20922
dne 20923
mp 20663 2909 20924
intro 20925
gen 20926
mp 20560 20650 20927
intro 20928
dne 20929
intro 20930
mp 20517 2909 2909
intro 20932
intro 20933
mp 20519 2909 20934
intro 20935
dne 20936
mp 20517 20931 20937
intro 20938
mp 20513 2909 2909
intro 20940
intro 20941
mp 20519 2909 20942
intro 20943
dne 20944
mp 20513 20939 20945
intro 20946
mp 20520 2909 2909
intro 20948
intro 20949
mp 20522 2909 20950
intro 20951
dne 20952
mp 20520 20947 20953
intro 20954
mp 692 2909 2909
intro 20956
intro 20957
mp 20522 2909 20958
intro 20959
dne 20960
mp 692 20955 20961
intro 20962
mp 20523 20963 2909
mp 20554 2909 20964
intro 20965
gen 20966
mp 20525 20541 20967
intro 20968
dne 20969
gen 20970
gen 20971
gen 20972
gen 20973
mp 1015 20510 20974
intro 20975
imp 998 20691
imp 1497 20977
all 20978
all 20979
imp 20980 89
all 20981
imp 20982 89
imp 727 20983
all 20984
spec 20984 5 2909
mp 7263 20986 7309
intro 20987
= 184 253
imp 20989 89
all 20990
imp 20991 89
imp 20992 20977
all 20993
all 20994
imp 20995 89
all 20996
imp 20997 89
imp 819 20998
imp 20984 20999
all 21000
= 2 17
imp 21002 89
all 21003
imp 21004 89
imp 390 952
all 21006
all 21007
imp 21008 89
all 21009
imp 21010 89
imp 21005 21011
ind 20984
= 0 315
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 313 21018
imp 21019 89
imp 19156 21020
imp 390 21021
all 21022
all 21023
spec 21009 0 2909
= 444 0
imp 21026 89
all 21027
imp 21028 89
imp 112 4016
imp 21029 21030
spec 5844 0 5845
spec 21031 5 21032
mp 390 21033 2909
spec 112 5 2909
mp 21005 21034 21035
mp 5927 5928 21036
intro 21037
dne 21038
intro 21039
intro 21040
gen 21041
gen 21042
mp 21024 21025 21043
intro 21044
intro 21045
mp 21012 21013 21046
mp 727 2909 2909
= 184 256
imp 21049 89
all 21050
imp 21051 89
imp 1030 910
imp 21052 21053
all 21054
all 21055
imp 21056 89
all 21057
imp 21058 89
imp 19488 89
all 21060
imp 998 89
all 21062
imp 21063 89
= 555 315
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 313 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
all 21074
spec 498 255 2909
spec 21075 142 21076
spec 21064 5 21077
imp 19579 20765
imp 505 21079
all 21080
all 21081
imp 21082 89
all 21083
imp 21084 89
= 184 9812
imp 21086 89
all 21087
imp 21088 89
* 1 9812
+ 21090 17
= 5 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21089 21096
imp 21097 89
imp 20860 20765
imp 983 21099
all 21100
all 21101
imp 21102 89
imp 21098 21103
imp 21104 89
imp 21105 89
all 21106
imp 20564 659
imp 692 21108
all 21109
* 256 500
s 21111
= 184 21112
imp 21113 89
all 21114
imp 21115 89
* 1 21112
+ 21117 17
= 5 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 21116 21123
imp 21124 89
= 500 1023
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 1021 21130
imp 21131 89
= 127 1023
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 1021 21137
imp 21138 89
imp 21132 21139
imp 554 21140
all 21141
all 21142
imp 21143 89
imp 21125 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 20564 21149
imp 21110 21150
imp 2740 21151
imp 727 395
imp 692 21153
all 21154
= 5 20321
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 20320 21160
imp 21161 89
= 391 19572
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
imp 19570 21167
imp 21168 89
= 127 19572
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 19570 21174
imp 21175 89
imp 21169 21176
imp 888 21177
all 21178
all 21179
imp 21180 89
imp 21162 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
imp 16713 21186
imp 21155 21187
imp 4798 21188
all 21189
= 506 896
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
imp 894 21195
imp 21196 89
imp 21197 910
imp 888 21198
all 21199
all 21200
imp 21201 89
imp 884 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 727 21207
imp 877 21208
imp 874 21209
all 21210
all 21211
spec 926 5 2909
spec 21212 127 21213
spec 21190 17 21214
spec 21152 1 21215
mp 768 21216 2909
= 8 391
imp 21218 89
all 21219
imp 21220 89
imp 21221 659
imp 692 21222
spec 21223 1 2909
mp 692 21224 2909
= 143 500
imp 21226 89
all 21227
imp 21228 89
imp 6060 123
imp 16021 21230
spec 140 1 2909
spec 139 127 21232
spec 21231 255 21233
mp 772 21234 2909
mp 21229 21235 2909
mp 16713 21225 21236
intro 21237
intro 21238
gen 21239
mp 775 21217 21240
= 17932 142
imp 21242 89
all 21243
imp 21244 89
imp 20596 123
imp 19741 21246
spec 139 500 21232
spec 21247 127 21248
* 253 391
s 21250
= 7 21251
imp 21252 89
all 21253
imp 21254 89
* 1 21251
+ 21256 5
= 506 21257
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 21255 21262
imp 21263 89
= 8 506
imp 21265 89
all 21266
imp 21267 89
imp 21264 21268
= 8 555
imp 21270 89
all 21271
imp 21272 89
imp 1030 21273
all 21274
= 8 1671
imp 21276 89
all 21277
imp 21278 89
imp 20309 21279
all 21280
all 21281
spec 931 500 2909
spec 21282 255 21283
spec 21275 17 21284
spec 21269 1 21285
mp 19488 21286 2909
mp 21221 21249 21287
mp 21245 21288 2909
mp 772 21241 21289
imp 19602 21139
imp 1119 21291
all 21292
all 21293
imp 21294 89
all 21295
imp 21296 89
spec 21295 1 2909
imp 4750 89
= 444 391
imp 21300 89
all 21301
imp 21302 89
= 500 20446
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 20445 21308
imp 21309 89
= 142 20446
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
imp 20445 21315
imp 21316 89
imp 21310 21317
imp 21303 21318
= 255 19572
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
imp 19570 21324
imp 21325 89
imp 21169 21326
imp 1830 21327
all 21328
spec 21329 5 2909
spec 21319 1 21330
mp 983 21331 2909
* 276 1671
s 21333
= 7 21334
imp 21335 89
all 21336
imp 21337 89
* 1 21334
+ 21339 5
= 1831 21340
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
imp 21338 21345
imp 21346 89
imp 21347 21310
imp 21303 21348
imp 19626 21169
imp 1830 21350
all 21351
spec 21352 5 2909
spec 21349 1 21353
mp 983 21354 2909
mp 19579 21355 2909
mp 20860 21332 21356
intro 21357
spec 19743 255 19744
spec 19746 255 19747
mp 505 21360 2909
mp 16026 21359 21361
mp 21299 21362 2909
mp 983 21358 21363
mp 20765 2909 21364
intro 21365
* 6 506
s 21367
= 184 21368
imp 21369 89
all 21370
imp 21371 89
* 1 21368
+ 21373 17
= 142 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21372 21379
imp 21380 89
subst 1242 5 255 2909 3601
* 501 555
s 21383
= 7 21384
imp 21385 89
all 21386
imp 21387 89
* 1 21384
+ 21389 5
= 1671 21390
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
imp 21388 21395
imp 21396 89
* 1115 506
s 21398
= 7 21399
imp 21400 89
all 21401
imp 21402 89
* 1 21399
+ 21404 5
= 142 21405
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 21403 21410
imp 21411 89
= 254 21384
imp 21413 89
all 21414
imp 21415 89
+ 21389 142
= 1671 21417
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
imp 21416 21422
imp 21423 89
* 1115 1671
s 21425
= 3010 21426
imp 21427 89
all 21428
imp 21429 89
* 1 21426
+ 21431 255
= 1831 21432
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 21430 21437
imp 21438 89
= 7 21426
imp 21440 89
all 21441
imp 21442 89
+ 21431 5
= 1831 21444
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 21443 21449
imp 21450 89
imp 21451 5072
imp 21439 21452
* 1934 1831
s 21454
= 184 21455
imp 21456 89
all 21457
imp 21458 89
* 1 21455
+ 21460 17
= 8970 21461
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
imp 21459 21466
imp 21467 89
= 7 21455
imp 21469 89
all 21470
imp 21471 89
+ 21460 5
= 8970 21473
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
imp 21472 21478
imp 21479 89
imp 21480 119
imp 21468 21481
all 21482
* 276 8970
s 21484
= 184 21485
imp 21486 89
all 21487
imp 21488 89
* 1 21485
+ 21490 17
= 9043 21491
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
imp 21489 21496
imp 21497 89
= 7 21485
imp 21499 89
all 21500
imp 21501 89
+ 21490 5
= 9043 21503
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 21502 21508
imp 21509 89
imp 21510 119
imp 21498 21511
all 21512
all 21513
= 12096 344
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 342 21519
imp 21520 89
= 12096 356
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 355 21526
imp 21527 89
imp 21528 119
imp 21521 21529
all 21530
all 21531
all 21532
spec 369 555 2909
spec 21533 506 21534
spec 21514 255 21535
spec 21483 127 21536
spec 21453 1 21537
mp 21424 21538 2909
mp 21397 21539 2909
subst 21412 127 1 21540 2909
intro 21541
* 6 1671
s 21543
= 184 21544
imp 21545 89
all 21546
imp 21547 89
* 1 21544
+ 21549 17
= 1831 21550
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 21548 21555
imp 21556 89
refl 255
law 21558
subst 8862 255 5 21382 21559
subst 21557 5 255 21560 2909
mp 21397 21542 21561
subst 21381 255 5 21382 21562
mp 20765 2909 21563
intro 21564
mp 21299 21366 21565
intro 21566
dne 21567
intro 21568
intro 21569
gen 21570
gen 21571
mp 21082 21298 21572
intro 21573
intro 21574
mp 21102 2909 2909
intro 21576
intro 21577
mp 21104 2909 21578
intro 21579
dne 21580
mp 21102 21575 21581
intro 21582
mp 21098 2909 2909
intro 21584
intro 21585
mp 21104 2909 21586
intro 21587
dne 21588
mp 21098 21583 21589
intro 21590
mp 21105 21591 2909
mp 21297 2909 21592
intro 21593
gen 21594
mp 21107 21290 21595
intro 21596
dne 21597
mp 21085 2909 21598
intro 21599
gen 21600
mp 21061 21078 21601
intro 21602
dne 21603
mp 21059 2909 21604
intro 21605
gen 21606
mp 20982 21048 21607
intro 21608
dne 21609
intro 21610
imp 201 123
imp 5982 21612
spec 139 208 21232
spec 21613 17 21614
mp 117 21615 13280
mp 819 21616 2909
mp 727 21611 21617
intro 21618
intro 21619
gen 21620
mp 21001 21047 21621
mp 20985 20988 21622
intro 21623
intro 21624
intro 21625
gen 21626
gen 21627
gen 21628
gen 21629
mp 965 20976 21630
intro 21631
mp 319 2909 2909
intro 21633
intro 21634
mp 321 2909 21635
intro 21636
dne 21637
+ 5 314
= 21639 142
spec 16019 314 2909
* 5 338
+ 17 21642
= 21643 1
subst 3525 142 315 2909 8789
spec 3836 314 3837
subst 21644 315 142 21645 21646
mp 21640 21641 21647
intro 21648
mp 16021 2909 21649
intro 21650
gen 21651
mp 318 21638 21652
intro 21653
dne 21654
intro 21655
gen 21656
gen 21657
gen 21658
gen 21659
mp 932 21632 21660
intro 21661
s 16782
* 21663 1
* 9812 17
s 21665
= 21664 21666
imp 21667 89
all 21668
imp 21669 89
imp 1406 21670
all 21671
imp 21672 89
all 21673
imp 219 602
imp 692 21675
all 21676
* 6 500
s 21678
* 21679 1
* 19475 17
s 21681
= 21680 21682
imp 21683 89
all 21684
imp 21685 89
imp 819 21686
all 21687
imp 21688 89
all 21689
imp 21690 89
imp 21677 21691
imp 768 21692
spec 836 17 2909
spec 21693 5 21694
mp 874 21695 2909
mp 877 21696 2909
= 444 9812
imp 21698 89
all 21699
imp 21700 89
+ 21090 127
= 5 21702
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21701 21707
imp 21708 89
imp 998 20765
imp 983 21710
all 21711
all 21712
imp 21713 89
imp 21709 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
* 338 5
s 21720
* 337 255
+ 21722 17
* 21721 21723
+ 255 21724
= 21725 344
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 342 21730
imp 21731 89
* 21112 127
s 21733
* 21111 391
+ 21735 142
* 21734 21736
+ 391 21737
= 21738 896
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 894 21743
imp 21744 89
imp 903 21745
imp 888 21746
all 21747
all 21748
imp 21749 89
imp 21732 21750
imp 21751 89
s 323
* 308 142
+ 21754 5
* 21753 21755
+ 142 21756
spec 21717 21757 2909
= 25 337
imp 21759 89
all 21760
imp 21761 89
spec 7086 308 7087
= 143 337
imp 21764 89
all 21765
imp 21766 89
imp 6060 136
imp 16709 21768
spec 5995 127 5996
spec 21769 308 21770
mp 15938 21771 2909
+ 19351 1
= 21773 337
imp 21774 89
all 21775
imp 21776 89
= 143 19351
imp 21778 89
all 21779
imp 21780 89
* 51 255
= 6056 21782
imp 21783 89
all 21784
imp 21785 89
+ 21782 1
= 21787 5
imp 21788 89
all 21789
imp 21790 89
imp 21791 6060
imp 21786 21792
= 6081 17
imp 21794 89
all 21795
imp 21796 89
imp 123 13170
imp 21797 21798
all 21799
spec 140 127 2909
spec 21800 2933 21801
spec 21793 308 21802
= 127 2933
spec 18274 2933 18275
= 1 19351
spec 56 127 2909
refl 2933
law 21808
subst 21806 2933 127 21807 21809
mp 21804 21805 21810
mp 21781 21803 21811
= 21787 261
imp 21813 89
all 21814
imp 21815 89
imp 6060 21816
imp 4547 21817
= 371 256
imp 21819 89
all 21820
imp 21821 89
+ 3782 1
= 21823 572
imp 21824 89
all 21825
imp 21826 89
imp 123 21827
imp 21822 21828
all 21829
= 21823 163
imp 21831 89
all 21832
imp 21833 89
imp 123 21834
imp 874 21835
all 21836
all 21837
spec 172 51 2909
spec 21838 183 21839
spec 21830 127 21840
spec 21818 127 21841
spec 475 17 2909
mp 4543 21842 21843
spec 107 127 2909
mp 6055 21844 21845
mp 21777 21812 21846
mp 21767 21772 21847
mp 21762 21763 21848
mp 342 2909 21849
* 1 21755
+ 21851 142
* 21852 309
+ 21853 5
= 21757 21854
spec 21727 21852 2909
s 851
* 21857 21723
+ 255 21858
* 1 21723
+ 21860 255
* 21861 338
+ 21862 17
= 21859 21863
* 9812 1
s 21865
* 9811 500
+ 21867 5
* 21866 21868
+ 500 21869
* 1 21868
+ 21871 500
* 21872 9812
+ 21873 5
= 21870 21874
all 21875
* 21112 1
s 21877
* 21111 17
+ 21879 5
* 21878 21880
+ 17 21881
* 1 21880
+ 21883 17
* 21884 21112
+ 21885 5
= 21882 21886
all 21887
all 21888
spec 849 308 2909
spec 21889 142 21890
spec 21876 5 21891
spec 21864 1 21892
mp 21855 21856 21893
intro 21894
mp 21729 21850 21895
intro 21896
mp 21732 2909 21897
* 890 1
= 21899 21737
imp 21900 89
all 21901
imp 21902 89
* 20284 1
= 21904 5
imp 21905 89
all 21906
imp 21907 89
+ 506 5
= 21909 20321
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 20320 21914
imp 21915 89
imp 21908 21916
imp 20328 21917
+ 21867 127
* 21666 21919
= 184 20330
imp 21921 89
all 21922
imp 21923 89
+ 20335 17
= 555 21925
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 21924 21930
imp 21931 89
* 20330 1
= 21933 5
imp 21934 89
all 21935
imp 21936 89
+ 555 5
= 21938 21925
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
imp 21924 21943
imp 21944 89
imp 21937 21945
imp 21932 21946
all 21947
= 184 20868
imp 21949 89
all 21950
imp 21951 89
+ 20873 17
= 1671 21953
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 21952 21958
imp 21959 89
* 20868 1
= 21961 5
imp 21962 89
all 21963
imp 21964 89
+ 1671 5
= 21966 21953
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21952 21971
imp 21972 89
imp 21965 21973
imp 21960 21974
all 21975
all 21976
= 1831 344
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 342 21982
imp 21983 89
+ 1831 5
= 21985 344
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 342 21990
imp 21991 89
imp 855 21992
imp 21984 21993
all 21994
all 21995
all 21996
spec 869 500 2909
spec 21997 255 21998
spec 21977 5 21999
spec 21948 1 22000
spec 21918 21920 22001
mp 903 22002 2909
= 21899 21734
imp 22004 89
all 22005
imp 22006 89
* 501 391
s 22008
* 22009 142
s 22010
= 21904 22011
imp 22012 89
all 22013
imp 22014 89
* 22011 5
= 21904 22016
imp 22017 89
all 22018
imp 22019 89
imp 22015 22020
= 21933 17
imp 22022 89
all 22023
imp 22024 89
= 21933 69
imp 22026 89
all 22027
imp 22028 89
imp 22025 22029
all 22030
spec 712 21663 2909
spec 22031 21666 22032
spec 22021 21919 22033
* 6 391
s 22035
* 22036 1
= 22037 22011
imp 22038 89
all 22039
imp 22040 89
imp 4815 22041
spec 22042 5 2909
mp 888 22043 2909
mp 22007 22034 22044
mp 21903 22003 22045
intro 22046
intro 22047
gen 22048
gen 22049
mp 21749 21898 22050
intro 22051
mp 21752 21758 22052
intro 22053
mp 21719 2909 22054
intro 22055
gen 22056
mp 21674 21697 22057
intro 22058
dne 22059
intro 22060
intro 22061
intro 22062
gen 22063
gen 22064
gen 22065
gen 22066
mp 927 21662 22067
intro 22068
mp 342 2909 2909
intro 22070
intro 22071
mp 350 2909 22072
intro 22073
dne 22074
mp 342 2909 22075
mp 348 2909 2909
intro 22077
intro 22078
mp 350 2909 22079
intro 22080
dne 22081
= 6086 21702
imp 22083 89
all 22084
imp 22085 89
= 21865 17
imp 22087 89
all 22088
+ 21117 142
= 10459 22090
imp 22091 89
all 22092
imp 22093 89
* 8 9812
+ 22095 127
= 6086 22096
spec 22092 8 2909
* 18 21112
+ 22099 142
= 5850 22100
* 5 9812
+ 22102 127
subst 8907 500 22103 2909 14573
* 17 21112
+ 22105 142
+ 22106 1
= 22107 22100
* 21112 5
= 1 22109
refl 21865
law 22111
subst 22110 21865 17 2909 22112
subst 1222 17 21865 22113 7163
+ 22106 22109
= 22115 1
* 1 8709
* 5 8709
+ 6454 127
+ 22118 22119
+ 5 22120
+ 6383 22121
+ 22117 22122
+ 1 22123
= 1 22100
= 22100 1
+ 22118 6454
+ 5 22127
+ 6383 22128
+ 22117 22129
+ 1 22130
+ 22131 127
* 5 13766
* 17 13766
+ 22134 6459
+ 17 22135
+ 6389 22136
+ 22133 22137
+ 5 22138
+ 22139 142
= 22140 1
+ 22130 127
+ 1 22142
+ 22138 142
+ 5 22144
= 22145 8
= 22144 1
+ 22129 127
+ 22117 22148
+ 22137 142
+ 22133 22150
+ 22133 1
= 22151 22152
= 22150 1
+ 22128 127
+ 6383 22155
+ 22136 142
+ 6389 22157
= 22158 6394
= 22157 1
+ 22127 127
+ 5 22161
+ 22135 142
+ 17 22163
= 22164 25
+ 22135 1
+ 22134 6460
= 22166 22167
* 500 391
* 127 22169
+ 22170 5
+ 22171 1
+ 22170 8
= 22172 22173
all 22174
spec 23 22118 2909
spec 22175 6454 22176
spec 22168 127 22177
refl 22162
law 22179
subst 22165 22161 22120 22178 22180
+ 22136 1
+ 17 22166
= 22182 22183
spec 3907 22127 3908
spec 22184 127 22185
subst 22160 22162 22121 22181 22186
refl 22156
law 22188
subst 22159 22155 22121 22187 22189
+ 22137 1
+ 6389 22182
= 22191 22192
+ 17479 5
+ 22194 1
+ 17479 8
= 22195 22196
all 22197
spec 23 6383 2909
spec 22198 22128 22199
spec 22193 127 22200
subst 22154 22156 22122 22190 22201
refl 22149
law 22203
subst 22153 22148 22122 22202 22204
+ 22138 1
+ 22133 22191
= 22206 22207
* 17 22169
+ 22209 5
+ 22210 1
+ 22209 8
= 22211 22212
all 22213
spec 23 22117 2909
spec 22214 22129 22215
spec 22208 127 22216
subst 22147 22149 22123 22205 22217
refl 22143
law 22219
subst 22146 22142 22123 22218 22220
+ 22139 1
+ 5 22206
= 22222 22223
spec 22 22130 11072
spec 22224 127 22225
subst 22141 22143 22124 22221 22226
= 22100 6410
= 22099 1
+ 8709 255
+ 51 22230
* 13 22231
+ 13766 500
+ 51 22233
* 5900 22234
= 22235 1
+ 22117 6383
+ 1 22237
+ 22238 22128
+ 22133 6389
+ 5 22240
+ 22241 22136
= 22242 1
+ 22237 22128
+ 1 22244
+ 22240 22136
+ 5 22246
= 22247 8
+ 22240 1
+ 22133 6394
= 22249 22250
spec 22214 6383 22215
spec 22251 22128 22252
refl 22245
law 22254
subst 22248 22244 22130 22253 22255
+ 22241 1
+ 5 22249
= 22257 22258
spec 22 22237 11072
spec 22259 22128 22260
subst 22243 22245 22131 22256 22261
* 1 22231
* 5 22231
+ 22263 22264
* 5 22234
* 17 22234
+ 22266 22267
= 22268 1
+ 22238 22264
+ 22241 22267
= 22271 22257
= 22267 1
* 5 22230
+ 8483 22274
* 17 22233
+ 15285 22276
= 22277 1
+ 5 22274
+ 17 22276
= 22280 25
+ 13766 1
* 17 22282
+ 22134 70
= 22283 22284
* 127 8
+ 163 701
= 22286 22287
all 22288
spec 74 5 2909
spec 22289 8709 22290
spec 22285 255 22291
refl 22279
law 22293
subst 22281 22274 22127 22292 22294
+ 1 22276
= 22277 22296
refl 22275
law 22298
subst 22297 8483 5 7178 22299
subst 22278 22279 22128 22295 22300
* 17 371
+ 15285 70
= 22302 22303
spec 22289 51 22290
spec 22304 22230 22305
subst 22273 22275 22128 22301 22306
refl 22270
law 22308
subst 22272 22264 22128 22307 22309
+ 1 22267
= 22268 22311
= 22266 1
* 1 22230
+ 52 22314
* 5 22233
+ 8483 22316
= 22317 1
+ 1 22314
+ 5 22316
= 22320 8
* 5 22282
+ 22133 59
= 22322 22323
spec 73 8709 8494
spec 22324 255 22325
refl 22319
law 22327
subst 22321 22314 22237 22326 22328
+ 1 22316
= 22317 22330
refl 22315
law 22332
subst 22331 52 1 8487 22333
subst 22318 22319 22238 22329 22334
spec 8493 22230 8495
subst 22313 22315 22238 22335 22336
refl 22265
law 22338
subst 22312 22263 22238 22337 22339
subst 22269 22270 22239 22310 22340
* 5900 1
+ 59 70
= 22342 22343
spec 80 1 2909
spec 79 5 22345
spec 22344 22231 22346
subst 22236 22265 22239 22341 22347
subst 22236 22239 22131 22262 22348
* 13 9812
* 5900 21112
= 22351 22342
= 21112 1
+ 22230 51
+ 22233 51
= 22355 1
+ 51 255
+ 8709 22357
+ 13766 371
+ 51 22282
= 22359 22360
+ 22169 8
+ 22169 1
+ 5 22363
= 22362 22364
all 22365
spec 34 8709 2909
spec 22366 51 22367
spec 22361 255 22368
+ 8709 10789
+ 500 51
+ 13766 22371
= 22372 22282
spec 17804 51 17805
refl 22370
law 22375
subst 22373 10789 22357 22374 22376
+ 22233 1
+ 13766 6081
= 22378 22379
+ 22169 5
+ 22381 1
= 22382 22362
all 22383
spec 23 8709 2909
spec 22384 255 22385
spec 22380 51 22386
subst 22356 22370 22358 22377 22387
subst 22356 22358 22231 22369 22388
s 22230
= 1 22355
+ 22230 0
s 22392
+ 22233 0
s 22394
= 22395 208
add0 22230
law 22397
refl 22393
law 22399
subst 22396 22392 22230 22398 22400
addS 22230 0
law 22402
subst 22356 22393 22390 22401 22403
refl 22354
law 22405
subst 22391 22354 22390 22404 22406
= 21112 208
= 21111 1
* 8138 255
* 22357 500
= 22411 1
+ 255 8709
spec 17804 8709 17805
+ 21782 8709
* 51 500
+ 22416 13766
+ 1 13766
= 22417 22418
spec 56 255 2909
refl 22415
law 22421
subst 22419 21782 255 22420 22422
* 22357 1
+ 55 1311
= 22424 22425
spec 3825 142 3826
spec 22426 255 22427
subst 22412 22415 22413 22423 22428
subst 22412 22413 22230 22414 22429
= 21111 6428
= 256 1
= 1 10789
= 10789 1
= 10182 208
add0 142
law 22436
refl 8170
law 22438
subst 22435 6314 142 22437 22439
addS 142 0
law 22441
subst 22434 8170 253 22440 22442
refl 8166
law 22444
subst 22433 8166 253 22443 22445
subst 22432 8166 8138 10792 22446
refl 9811
law 22448
subst 22431 253 8138 22447 22449
subst 22409 22410 22230 22430 22450
refl 9812
law 22452
subst 22408 9811 22230 22451 22453
subst 22353 22390 22354 22407 22454
subst 22353 22354 22231 22389 22455
refl 22350
law 22457
subst 22352 9812 22231 22456 22458
= 22099 21117
refl 22095
law 22461
subst 22460 8 13 11799 22462
subst 22229 22350 22232 22459 22463
subst 22229 22232 22131 22349 22464
refl 22096
law 22466
subst 22228 22095 22131 22465 22467
subst 22126 22132 22124 22227 22468
subst 22125 22096 22124 22469 22467
+ 22121 22238
+ 6459 142
+ 22134 22472
+ 17 22473
+ 22474 22241
= 22475 1
+ 6383 22120
+ 22117 22477
+ 1 22478
+ 5 22479
+ 6389 22473
+ 22133 22481
+ 5 22482
+ 17 22483
= 22484 1
+ 5 22478
+ 1 22486
+ 17 22482
+ 5 22488
= 22489 8
= 22488 1
+ 5 22477
+ 22117 22492
+ 17 22481
+ 22133 22494
= 22495 22152
+ 17 6394
+ 6389 25
= 22497 22498
spec 3755 6383 3756
spec 22499 22120 22500
refl 22493
law 22502
subst 22496 22492 22122 22501 22503
+ 17 22152
+ 22133 25
= 22505 22506
spec 3755 22117 3756
spec 22507 22477 22508
subst 22491 22493 22123 22504 22509
refl 22487
law 22511
subst 22490 22486 22123 22510 22512
spec 32 22478 11709
subst 22485 22487 22124 22513 22514
+ 22120 22238
+ 5 22516
+ 22473 22241
+ 17 22518
= 22519 25
= 22518 1
+ 6383 22119
+ 22117 22522
+ 1 22523
+ 22118 22524
+ 6389 22472
+ 22133 22526
+ 5 22527
+ 22134 22528
= 22529 1
+ 22118 22523
+ 1 22531
+ 22134 22527
+ 5 22533
= 22534 8
= 22533 1
+ 22118 22522
+ 22117 22537
+ 22134 22526
+ 22133 22539
= 22540 22152
+ 22134 6394
+ 22134 1
+ 6389 22543
= 22542 22544
+ 22170 1
+ 5 22546
= 22173 22547
all 22548
spec 34 22118 2909
spec 22549 6383 22550
spec 22545 22119 22551
refl 22538
law 22553
subst 22541 22537 22477 22552 22554
+ 22134 22152
+ 22133 22543
= 22556 22557
spec 22549 22117 22550
spec 22558 22522 22559
subst 22536 22538 22478 22555 22560
refl 22532
law 22562
subst 22535 22531 22478 22561 22563
+ 22134 8
+ 5 22543
= 22565 22566
spec 22549 1 22550
spec 22567 22523 22568
subst 22530 22532 22479 22564 22569
+ 22119 22238
+ 22118 22571
+ 22472 22241
+ 22134 22573
= 22574 22543
= 22573 1
+ 22117 6392
+ 1 22577
+ 6454 22578
+ 6389 142
+ 22133 22580
+ 5 22581
+ 6459 22582
= 22583 1
+ 6454 22577
+ 1 22585
+ 6459 22581
+ 5 22587
= 22588 8
= 22587 1
+ 6454 6392
+ 22117 22591
+ 6459 22580
+ 22133 22593
= 22594 22152
+ 6459 6394
+ 6389 6460
= 22596 22597
+ 9630 8
+ 9630 1
+ 5 22600
= 22599 22601
all 22602
spec 34 6454 2909
spec 22603 6383 22604
spec 22598 127 22605
refl 22592
law 22607
subst 22595 22591 22522 22606 22608
+ 6459 22152
+ 22133 6460
= 22610 22611
spec 22603 22117 22604
spec 22612 6392 22613
subst 22590 22592 22523 22609 22614
refl 22586
law 22616
subst 22589 22585 22523 22615 22617
+ 6459 8
+ 5 6460
= 22619 22620
spec 22603 1 22604
spec 22621 22577 22622
subst 22584 22586 22524 22618 22623
+ 127 22238
+ 6454 22625
+ 142 22241
+ 6459 22627
= 22628 6460
= 22627 1
+ 127 22237
+ 1 22631
+ 142 22240
+ 5 22633
= 22634 8
= 22633 1
+ 22117 6405
+ 22133 6407
= 22638 22152
refl 22637
law 22640
subst 22639 6405 6392 6413 22641
+ 142 22152
+ 22133 143
= 22643 22644
spec 11044 22117 11045
spec 22645 6383 22646
subst 22636 22637 22577 22642 22647
refl 22632
law 22649
subst 22635 22631 22577 22648 22650
spec 11044 1 11045
spec 6400 22237 22652
subst 22630 22632 22578 22651 22653
refl 22626
law 22655
subst 22629 22625 22578 22654 22656
+ 22472 1
+ 6459 143
= 22658 22659
+ 9630 5
+ 22661 1
= 22662 22599
all 22663
spec 23 6454 2909
spec 22664 127 22665
spec 22660 22238 22666
subst 22576 22626 22579 22657 22667
subst 22576 22579 22524 22624 22668
refl 22572
law 22670
subst 22575 22571 22524 22669 22671
+ 22473 1
+ 22134 22658
= 22673 22674
spec 22175 22119 22176
spec 22675 22238 22676
subst 22521 22572 22525 22672 22677
subst 22521 22525 22479 22570 22678
refl 22517
law 22680
subst 22520 22516 22479 22679 22681
+ 22474 1
+ 17 22673
= 22683 22684
spec 3907 22120 3908
spec 22685 22238 22686
subst 22476 22517 22480 22682 22687
subst 22476 22480 22124 22515 22688
+ 22121 21865
+ 22474 22109
= 22691 22683
= 22109 1
* 22231 1
* 22234 5
= 22695 1
* 22230 1
+ 55 22697
* 22233 5
+ 372 22699
= 22700 1
+ 1 22697
+ 5 22699
= 22703 8
= 22699 1
+ 15775 1311
* 13766 5
+ 22707 2766
= 22708 1
+ 22117 1311
+ 22133 2766
= 22711 22152
refl 22710
law 22713
subst 22712 1311 6383 6431 22714
= 22708 18418
= 22707 1
* 142 6383
* 255 6389
= 22719 1
* 7997 255
* 6454 1
* 5 1311
= 22722 22723
spec 85 142 15845
spec 22724 255 22725
* 1344 255
* 1309 500
= 22728 6428
spec 15727 1 15728
refl 22727
law 22731
subst 22729 1344 7997 22730 22732
= 1 22728
spec 18797 1 18798
spec 15760 255 22735
subst 22734 22727 22718 22736 22732
subst 22720 22727 22721 22733 22737
subst 22720 22721 22117 22726 22738
* 255 2766
= 22740 1311
refl 15776
law 22742
subst 22741 1311 6383 6431 22743
* 13766 1
* 255 2768
= 22745 22746
spec 18797 255 18798
spec 22747 1 22748
subst 22717 15776 22718 22744 22749
subst 22717 22718 22117 22739 22750
refl 22706
law 22752
subst 22716 15775 22117 22751 22753
subst 22709 22710 22237 22715 22754
* 22233 1
+ 22745 2768
= 22756 22757
* 22381 1
* 22169 1
+ 22760 59
= 22759 22761
all 22762
spec 80 8709 2909
spec 22763 255 22764
spec 22758 1 22765
subst 22705 22706 22237 22755 22766
refl 22702
law 22768
subst 22704 22697 22237 22767 22769
+ 1 22699
= 22700 22771
refl 22698
law 22773
subst 22772 55 1 2910 22774
subst 22701 22702 22238 22770 22775
* 22234 1
+ 55 22756
= 22777 22778
spec 3825 22230 3826
spec 22779 1 22780
subst 22696 22698 22238 22776 22781
= 22109 64
subst 22783 9812 22231 22456 22112
subst 22693 22694 22238 22782 22784
refl 22690
law 22786
subst 22692 21865 22238 22785 22787
+ 1 22109
= 22115 22789
= 22106 1
= 22106 6410
= 22105 1
= 22105 70
refl 22102
law 22795
subst 22794 9812 22231 22456 22796
subst 22793 22264 22128 22307 22797
refl 22103
law 22799
subst 22792 22102 22128 22798 22800
subst 22791 22155 22121 22187 22801
+ 22103 21865
refl 22803
law 22804
subst 22790 22103 22121 22802 22805
subst 22116 22690 22471 22788 22806
subst 22116 22471 22124 22689 22807
subst 22116 22124 22096 22470 22808
subst 22108 21865 17 22114 22809
subst 22101 22103 500 22104 22810
mp 22097 22098 22811
intro 22812
mp 22094 2909 22813
intro 22814
gen 22815
mp 22089 2909 22816
intro 22817
dne 22818
mp 22086 2909 22819
intro 22820
gen 22821
mp 347 22082 22822
intro 22823
dne 22824
mp 860 22076 22825
intro 22826
intro 22827
intro 22828
gen 22829
gen 22830
gen 22831
gen 22832
gen 22833
mp 870 22069 22834
intro 22835
* 966 1439
+ 127 22837
= 22838 1
* 1 7986
* 17 7195
* 1 22841
+ 17 1575
+ 5 22843
+ 22842 22844
+ 15828 22845
+ 22840 22846
+ 64 22847
* 5 1439
+ 22849 127
* 22850 253
+ 22851 17
= 1 22852
= 22852 1
+ 22842 22843
+ 15828 22855
+ 22840 22856
+ 64 22857
+ 22858 5
* 5 1570
* 127 7244
* 5 22861
+ 127 2231
+ 22862 22863
+ 15731 22864
+ 22860 22865
+ 7140 22866
+ 22867 17
= 22868 1
+ 22857 5
+ 64 22870
+ 22866 17
+ 7140 22872
= 22873 11773
= 22872 1
+ 22856 5
+ 22840 22876
+ 22865 17
+ 22860 22878
+ 22860 1
= 22879 22880
= 22878 1
+ 22855 5
+ 15828 22883
+ 22864 17
+ 15731 22885
+ 15731 1
= 22886 22887
= 22885 1
+ 22843 5
+ 22842 22890
+ 22863 17
+ 22862 22892
+ 22862 1
= 22893 22894
= 22892 1
+ 5 1575
+ 17 22897
+ 127 25
+ 17 128
= 22899 22900
spec 6401 5 6402
spec 22901 1575 22902
+ 17 11811
+ 2231 17
+ 127 22905
= 22906 128
+ 2231 1
+ 1 2231
= 22908 22909
spec 15 1575 2909
spec 22910 5 22911
refl 22904
law 22913
subst 22907 11811 22897 22912 22914
+ 22863 1
+ 127 22908
= 22916 22917
spec 6421 1575 6422
spec 22918 5 22919
subst 22896 22904 22898 22915 22920
subst 22896 22898 22844 22903 22921
refl 22891
law 22923
subst 22895 22890 22844 22922 22924
+ 22864 1
+ 22862 22916
= 22926 22927
* 142 7352
* 17 22929
+ 22930 5
+ 22931 1
+ 22930 8
= 22932 22933
all 22934
spec 23 22842 2909
spec 22935 22843 22936
spec 22928 5 22937
subst 22889 22891 22845 22925 22938
refl 22884
law 22940
subst 22888 22883 22845 22939 22941
+ 22865 1
+ 15731 22926
= 22943 22944
* 17 8709
+ 22946 5
+ 22947 1
+ 22946 8
= 22948 22949
all 22950
spec 23 15828 2909
spec 22951 22855 22952
spec 22945 5 22953
subst 22882 22884 22846 22942 22954
refl 22877
law 22956
subst 22881 22876 22846 22955 22957
+ 22866 1
+ 22860 22943
= 22959 22960
* 17 2234
+ 22962 5
+ 22963 1
+ 22962 8
= 22964 22965
all 22966
spec 23 22840 2909
spec 22967 22856 22968
spec 22961 5 22969
subst 22875 22877 22847 22958 22970
refl 22871
law 22972
subst 22874 22870 22847 22971 22973
+ 22867 1
+ 7140 22959
= 22975 22976
spec 11814 22857 11815
spec 22977 5 22978
subst 22869 22871 22848 22974 22979
= 22852 42
= 22851 1
+ 15828 17
+ 64 22983
* 22984 8136
+ 15731 127
+ 7140 22986
* 22987 8138
= 22988 1
+ 64 22840
+ 22990 22856
+ 7140 22860
+ 22992 1
+ 7140 22880
= 22993 22994
spec 11814 22840 11815
spec 22995 22856 22996
* 64 8136
* 22983 8136
+ 22998 22999
* 7140 8138
* 22986 8138
+ 23001 23002
= 23003 1
+ 22990 22999
+ 22992 23002
= 23006 22993
= 23002 1
+ 15828 22842
+ 23009 22843
+ 15731 22862
+ 23011 1
+ 15731 22894
= 23012 23013
spec 22951 22842 22952
spec 23014 22843 23015
* 15828 8136
* 17 8136
+ 23017 23018
* 15731 8138
* 127 8138
+ 23020 23021
= 23022 1
+ 23009 23018
+ 23011 23021
= 23025 23012
= 23021 1
+ 15285 1575
* 127 51
+ 23029 2231
= 23030 22909
refl 23028
law 23032
subst 23031 15285 17 15286 23033
* 127 371
+ 23029 701
= 23035 23036
= 11274 11279
all 23038
spec 74 17 2909
spec 23039 51 23040
spec 23037 127 23041
subst 23027 23028 22843 23034 23042
refl 23024
law 23044
subst 23026 23018 22843 23043 23045
+ 1 23021
= 23022 23047
= 23020 1
* 15828 51
* 15828 127
+ 23050 23051
* 15731 51
* 15731 142
+ 23053 23054
= 23055 1
+ 15828 23051
+ 15731 23054
= 23058 22887
= 23054 1
* 1575 127
* 1 23061
* 2231 142
* 5 23063
= 23064 59
spec 15897 127 15898
refl 23062
law 23067
subst 23065 23061 22841 23066 23068
* 15731 1
* 5 15895
= 23070 23071
spec 85 1575 15845
spec 23072 127 23073
subst 23060 23062 22842 23069 23074
refl 23057
law 23076
subst 23059 23051 22842 23075 23077
+ 1 23054
= 23055 23079
spec 53 15828 2909
refl 23052
law 23082
subst 23080 23050 15828 23081 23083
subst 23056 23057 23009 23078 23084
* 15731 371
+ 23053 23070
= 23086 23087
* 22946 8
* 22946 5
* 22946 1
+ 23090 23091
= 23089 23092
all 23093
spec 74 15828 2909
spec 23094 51 23095
spec 23088 127 23096
subst 23049 23052 23009 23085 23097
refl 23019
law 23099
subst 23048 23017 23009 23098 23100
subst 23023 23024 23010 23046 23101
* 22986 1
+ 23070 701
= 23103 23104
* 22947 1
+ 23091 59
= 23106 23107
all 23108
spec 80 15828 2909
spec 23109 17 23110
spec 23105 8136 23111
subst 23008 23019 23010 23102 23112
subst 23008 23010 22856 23016 23113
refl 23005
law 23115
subst 23007 22999 22856 23114 23116
+ 1 23002
= 23003 23118
= 23001 1
* 64 51
* 64 127
+ 23121 23122
* 7140 51
* 7140 142
+ 23124 23125
= 23126 1
+ 64 23122
+ 7140 23125
= 23129 11773
* 7140 1
* 5 70
= 23131 23132
spec 85 5 15845
spec 23133 127 23134
refl 23128
law 23136
subst 23130 23122 22840 23135 23137
+ 1 23125
= 23126 23139
spec 53 64 2909
refl 23123
law 23142
subst 23140 23121 64 23141 23143
subst 23127 23128 22990 23138 23144
* 7140 371
+ 23124 23131
= 23146 23147
* 1575 8
* 1575 5
+ 23150 15867
= 23149 23151
all 23152
spec 74 64 2909
spec 23153 51 23154
spec 23148 127 23155
subst 23120 23123 22990 23145 23156
refl 23000
law 23158
subst 23119 22998 22990 23157 23159
subst 23004 23005 22991 23117 23160
* 22987 1
+ 23131 23103
= 23162 23163
* 11811 1
+ 15867 59
= 23165 23166
all 23167
spec 80 64 2909
spec 23168 22983 23169
spec 23164 8136 23170
subst 22989 23000 22991 23161 23171
subst 22989 22991 22858 22997 23172
* 22984 276
* 22987 253
= 23175 23162
refl 23174
law 23177
subst 23176 276 8136 8181 23178
* 1 253
= 22851 23180
= 22850 1
+ 64 15828
+ 23183 17
+ 7140 15731
+ 23185 1
+ 7140 22887
= 23186 23187
spec 11814 15828 11815
spec 23188 17 23189
= 22850 5850
= 22849 1
* 1 22897
* 5 25
+ 7140 59
= 23194 23195
spec 73 5 8494
spec 23196 1575 23197
= 22849 59
= 1439 1
= 1439 42
refl 839
law 23202
subst 23201 757 1575 15837 23203
subst 23200 11811 22897 22912 23204
refl 842
law 23206
subst 23199 839 22897 23205 23207
subst 23192 23193 23183 23198 23208
refl 843
law 23210
subst 23191 842 23183 23209 23211
subst 23182 23184 22984 23190 23212
refl 844
law 23214
subst 23181 843 22984 23213 23215
subst 22982 23174 22985 23179 23216
subst 22982 22985 22858 23173 23217
refl 845
law 23219
subst 22981 844 22858 23218 23220
subst 22854 22859 22848 22980 23221
subst 22853 845 22848 23222 23220
+ 22842 22897
+ 15828 23224
+ 22840 23225
+ 64 23226
+ 17 23227
+ 17 2231
+ 22862 23229
+ 15731 23230
+ 22860 23231
+ 7140 23232
+ 127 23233
= 23234 1
+ 17 23226
+ 64 23236
+ 127 23232
+ 7140 23238
= 23239 11773
= 23238 1
+ 17 23225
+ 22840 23242
+ 127 23231
+ 22860 23244
= 23245 22880
= 23244 1
+ 17 23224
+ 15828 23248
+ 127 23230
+ 15731 23250
= 23251 22887
= 23250 1
+ 22842 22898
+ 127 23229
+ 22862 23255
= 23256 22894
refl 23254
law 23258
subst 23257 22898 22844 22903 23259
+ 127 22894
+ 22862 128
= 23261 23262
spec 6401 22842 6402
spec 23263 22897 23264
subst 23253 23254 22845 23260 23265
refl 23249
law 23267
subst 23252 23248 22845 23266 23268
+ 127 22887
+ 15731 128
= 23270 23271
spec 6401 15828 6402
spec 23272 23224 23273
subst 23247 23249 22846 23269 23274
refl 23243
law 23276
subst 23246 23242 22846 23275 23277
+ 127 22880
+ 22860 128
= 23279 23280
spec 6401 22840 6402
spec 23281 23225 23282
subst 23241 23243 22847 23278 23283
refl 23237
law 23285
subst 23240 23236 22847 23284 23286
+ 127 11773
+ 7140 128
= 23288 23289
spec 6401 64 6402
spec 23290 23226 23291
subst 23235 23237 22848 23287 23292
= 22838 128
= 22837 1
+ 1 8781
+ 51 23296
* 23297 22897
+ 5 15462
+ 51 23299
* 23300 23229
= 23301 1
+ 22840 23009
+ 64 23303
+ 22897 23304
+ 22860 23011
+ 7140 23306
+ 23229 23307
= 23308 1
+ 22842 1575
+ 15828 23310
+ 22840 23311
+ 64 23312
+ 5 23313
+ 22862 2231
+ 15731 23315
+ 22860 23316
+ 7140 23317
+ 17 23318
= 23319 1
+ 5 23312
+ 64 23321
+ 17 23317
+ 7140 23323
= 23324 11773
= 23323 1
+ 5 23311
+ 22840 23327
+ 17 23316
+ 22860 23329
= 23330 22880
= 23329 1
+ 5 23310
+ 15828 23333
+ 17 23315
+ 15731 23335
= 23336 22887
+ 17 22894
+ 22862 25
= 23338 23339
spec 3755 22842 3756
spec 23340 1575 23341
refl 23334
law 23343
subst 23337 23333 23224 23342 23344
+ 17 22887
+ 15731 25
= 23346 23347
spec 3755 15828 3756
spec 23348 23310 23349
subst 23332 23334 23225 23345 23350
refl 23328
law 23352
subst 23331 23327 23225 23351 23353
+ 17 22880
+ 22860 25
= 23355 23356
spec 3755 22840 3756
spec 23357 23311 23358
subst 23326 23328 23226 23354 23359
refl 23322
law 23361
subst 23325 23321 23226 23360 23362
+ 17 11773
= 23364 11809
spec 3755 64 3756
spec 23365 23312 23366
subst 23320 23322 23227 23363 23367
+ 1575 23304
+ 5 23369
+ 2231 23307
+ 17 23371
= 23372 25
= 23371 1
+ 1575 23303
+ 64 23375
+ 2231 23306
+ 7140 23377
= 23378 11773
= 23377 1
+ 1575 23009
+ 22840 23381
+ 2231 23011
+ 22860 23383
= 23384 22880
= 23383 1
+ 1575 22842
+ 15828 23387
+ 2231 22862
+ 15731 23389
= 23390 22887
spec 22910 22842 22911
refl 23388
law 23393
subst 23391 23387 23310 23392 23394
+ 2231 22887
+ 15731 22908
= 23396 23397
+ 8709 8
+ 8709 1
+ 5 23400
= 23399 23401
all 23402
spec 34 1575 2909
spec 23403 15828 23404
spec 23398 22842 23405
subst 23386 23388 23311 23395 23406
refl 23382
law 23408
subst 23385 23381 23311 23407 23409
+ 2231 22880
+ 22860 22908
= 23411 23412
spec 23403 22840 23404
spec 23413 23009 23414
subst 23380 23382 23312 23410 23415
refl 23376
law 23417
subst 23379 23375 23312 23416 23418
+ 2231 11773
+ 7140 22908
= 23420 23421
spec 23403 64 23404
spec 23422 23303 23423
subst 23374 23376 23313 23419 23424
refl 23370
law 23426
subst 23373 23369 23313 23425 23427
+ 23229 1
+ 17 22908
= 23429 23430
spec 3907 1575 3908
spec 23431 23304 23432
subst 23309 23370 23314 23428 23433
subst 23309 23314 23227 23368 23434
* 51 22897
* 23296 22897
+ 23436 23437
* 51 23229
* 23299 23229
+ 23439 23440
= 23441 1
+ 22897 23437
+ 23229 23440
= 23444 23429
= 23440 1
+ 22840 22842
+ 23183 23447
+ 22860 22862
+ 23185 23449
= 23450 1
+ 15828 23447
+ 64 23452
+ 15731 23449
+ 7140 23454
= 23455 11773
+ 15731 22880
+ 22860 22887
= 23457 23458
+ 22946 1
+ 5 23460
= 22949 23461
all 23462
spec 34 15828 2909
spec 23463 22840 23464
spec 23459 22842 23465
refl 23453
law 23467
subst 23456 23452 23303 23466 23468
spec 23188 23447 23189
subst 23451 23453 23304 23469 23470
* 8781 22897
+ 23193 23472
* 5 23229
* 15462 23229
+ 23474 23475
= 23476 1
+ 23183 23472
+ 23185 23475
= 23479 23186
= 23475 1
* 8781 5
* 8781 1575
+ 23482 23483
* 15462 17
* 15462 2231
+ 23485 23486
= 23487 1
+ 22840 23483
+ 22860 23486
= 23490 22880
= 23486 1
* 127 1575
* 1 23493
* 142 2231
* 5 23495
= 23496 59
= 23495 1
* 757 127
* 1438 142
= 23500 7997
refl 23499
law 23502
subst 23501 757 1575 15837 23503
= 1 23500
* 142 701
= 15815 23506
spec 15761 17 15762
spec 23507 127 23508
subst 23505 23499 23493 23509 23503
subst 23498 23499 23061 23504 23510
subst 23498 23061 22841 23066 23511
refl 23494
law 23513
subst 23497 23493 22841 23512 23514
spec 15844 1575 15846
subst 23492 23494 22842 23515 23516
refl 23489
law 23518
subst 23491 23483 22842 23517 23519
+ 1 23486
= 23487 23521
= 23485 1
* 1 163
* 5 161
= 23525 59
refl 23524
law 23527
subst 23526 163 7986 8000 23528
spec 15844 5 15846
subst 23523 23524 22840 23529 23530
refl 23484
law 23532
subst 23522 23482 22840 23531 23533
subst 23488 23489 23447 23520 23534
* 15462 25
+ 23485 15842
= 23536 23537
* 1565 8
* 1565 5
* 1565 1
+ 23540 23541
= 23539 23542
all 23543
spec 74 8781 2909
spec 23544 5 23545
spec 23538 1575 23546
subst 23481 23484 23447 23535 23547
refl 23478
law 23549
subst 23480 23472 23447 23548 23550
+ 1 23475
= 23476 23552
refl 23473
law 23554
subst 23553 23193 23183 23198 23555
subst 23477 23478 23448 23551 23556
* 23299 1
+ 59 15842
= 23558 23559
spec 79 8781 22345
spec 23560 22897 23561
subst 23446 23473 23448 23557 23562
subst 23446 23448 23304 23471 23563
refl 23443
law 23565
subst 23445 23437 23304 23564 23566
+ 1 23440
= 23441 23568
= 23439 1
* 51 1575
+ 372 23571
* 51 2231
+ 3782 23573
= 23574 1
+ 5 23571
+ 17 23573
= 23577 25
spec 56 1575 2909
refl 23576
law 23580
subst 23578 23571 1575 23579 23581
+ 1 23573
= 23574 23583
refl 23572
law 23585
subst 23584 372 5 3788 23586
subst 23575 23576 22897 23582 23587
* 51 25
+ 3782 55
= 23589 23590
spec 3805 5 3806
spec 23591 1575 23592
subst 23570 23572 22897 23588 23593
refl 23438
law 23595
subst 23569 23436 22897 23594 23596
subst 23442 23443 23305 23567 23597
* 23300 1
+ 55 23558
= 23599 23600
spec 3825 23296 3826
spec 23601 22897 23602
subst 23302 23438 23305 23598 23603
subst 23302 23305 23227 23435 23604
* 23297 839
* 23300 1439
= 23607 23599
refl 23606
law 23609
subst 23608 839 22897 23205 23610
* 1 1439
= 22837 23612
= 966 1
+ 23296 51
+ 23299 51
= 23616 1
+ 51 8781
+ 1 23618
spec 11060 8781 11062
+ 8781 51
+ 1 23621
+ 15462 51
+ 5 23623
= 23624 8
+ 15462 1
+ 1 15462
= 23626 23627
spec 15 8781 2909
spec 23628 51 23629
refl 23622
law 23631
subst 23625 23621 23618 23630 23632
+ 23299 1
+ 5 23626
= 23634 23635
spec 22 8781 11072
spec 23636 51 23637
subst 23617 23622 23619 23633 23638
subst 23617 23619 23297 23620 23639
s 23296
= 1 23616
+ 23296 0
s 23643
+ 23299 0
s 23645
= 23646 208
add0 23296
law 23648
refl 23644
law 23650
subst 23647 23643 23296 23649 23651
addS 23296 0
law 23653
subst 23617 23644 23641 23652 23654
refl 23615
law 23656
subst 23642 23615 23641 23655 23657
= 966 208
= 261 1
* 8136 1
* 8138 5
= 23662 1
+ 55 701
+ 372 1342
= 23665 1
+ 1 701
+ 5 1342
= 23668 8
refl 23667
law 23670
subst 23669 701 8781 15851 23671
+ 1 1342
= 23665 23673
refl 23664
law 23675
subst 23674 55 1 2910 23676
subst 23666 23667 23296 23672 23677
spec 8158 1 8159
subst 23663 23664 23296 23678 23679
= 261 64
refl 281
law 23682
subst 23681 276 8136 8181 23683
subst 23660 23661 23296 23680 23684
refl 838
law 23686
subst 23659 281 23296 23685 23687
subst 23614 23641 23615 23658 23688
subst 23614 23615 23297 23640 23689
refl 840
law 23691
subst 23613 838 23297 23690 23692
subst 23295 23606 23298 23611 23693
subst 23295 23298 23227 23605 23694
refl 841
law 23696
subst 23294 840 23227 23695 23697
subst 22839 23228 22848 23293 23698
subst 22839 22848 845 23223 23699
gen 23700
gen 23701
gen 23702
gen 23703
mp 850 22836 23704
intro 23705
imp 819 21670
all 23707
imp 23708 89
all 23709
imp 23710 89
imp 219 23711
all 23712
spec 23712 1 2909
mp 107 23714 7897
intro 23715
imp 293 21670
all 23717
imp 23718 89
all 23719
imp 23720 89
imp 249 23721
imp 23712 23722
all 23723
= 7 0
imp 23725 89
all 23726
imp 23727 89
imp 23728 828
all 23729
imp 23730 89
all 23731
imp 23732 89
imp 112 23733
ind 23712
s 9843
* 23736 1
* 309 0
s 23738
= 23737 23739
imp 23740 89
all 23741
imp 23742 89
imp 23728 23743
all 23744
spec 23731 0 2909
spec 196 1 2909
imp 112 201
imp 390 23748
spec 5903 0 5904
spec 23749 1 23750
mp 23728 23751 2909
mp 112 23752 6655
mp 195 23747 23753
intro 23754
dne 23755
intro 23756
gen 23757
mp 23745 23746 23758
intro 23759
intro 23760
mp 23734 23735 23761
spec 21613 5 21614
mp 117 23763 13280
mp 249 23764 2909
mp 219 2909 23765
* 21112 17
s 23767
= 21680 23768
imp 23769 89
all 23770
imp 23771 89
imp 16034 23772
all 23773
imp 23774 89
all 23775
imp 23776 89
= 9685 21866
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
* 890 5
= 23784 21878
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
imp 1406 23791
imp 6055 23792
imp 21110 23793
imp 2740 23794
imp 16713 395
imp 692 23796
all 23797
* 985 5
s 21904
= 23799 23800
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 249 23807
imp 16021 23808
imp 23798 23809
imp 4798 23810
all 23811
imp 772 510
imp 692 23813
all 23814
* 1017 5
* 20428 1
s 23817
= 23816 23818
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 249 23825
imp 779 23826
imp 23815 23827
imp 4853 23828
all 23829
all 23830
spec 800 127 2909
spec 23831 17 23832
spec 23812 17 23833
spec 23795 5 23834
mp 768 23835 2909
mp 775 23836 2909
mp 6051 23837 6100
mp 1038 23838 2909
* 22009 17
s 23840
= 22037 23841
imp 23842 89
all 23843
imp 23844 89
imp 18668 23845
all 23846
imp 23847 89
all 23848
imp 23849 89
= 7 501
imp 23851 89
all 23852
imp 23853 89
* 21368 1
* 21399 17
s 23856
= 23855 23857
imp 23858 89
all 23859
imp 23860 89
imp 23854 23861
all 23862
imp 23863 89
all 23864
imp 23865 89
* 142 23841
+ 23867 17
* 22009 23868
s 23869
= 22037 23870
imp 23871 89
all 23872
imp 23873 89
imp 18668 23874
all 23875
* 17 21866
+ 23877 1
spec 23864 23878 2909
* 1017 1
= 23880 5
imp 23881 89
all 23882
imp 23883 89
s 22109
* 21734 23885
* 127 23885
+ 23887 5
* 21112 23888
s 23889
= 1 23870
* 22009 1
s 23892
* 142 23893
+ 23894 1
* 22009 23895
s 23896
* 22011 23893
= 23897 23898
* 21399 1
s 23900
* 5 23901
+ 23902 1
* 21399 23903
s 23904
* 21399 5
s 23906
* 23907 23901
= 23905 23908
all 23909
spec 811 21112 2909
spec 23910 127 23911
spec 23899 5 23912
refl 23890
law 23914
subst 23891 23890 23886 23913 23915
imp 2271 89
* 22011 23841
= 22037 23918
imp 23919 89
all 23920
imp 23921 89
* 21399 255
s 23923
= 23880 23924
imp 23925 89
all 23926
imp 23927 89
* 23924 5
= 23880 23929
imp 23930 89
all 23931
imp 23932 89
imp 23928 23933
= 21961 17
imp 23935 89
all 23936
imp 23937 89
= 21961 69
imp 23939 89
all 23940
imp 23941 89
imp 23938 23942
all 23943
* 208 500
s 23945
spec 712 23946 2909
spec 23944 21734 23947
spec 23934 23885 23948
= 23855 23924
imp 23950 89
all 23951
imp 23952 89
imp 4815 23953
spec 23954 1 2909
spec 224 142 7606
spec 714 142 6636
mp 18668 23957 2909
mp 20564 23956 23958
mp 23917 23959 2909
mp 1447 23955 23960
mp 22041 23949 23961
mp 23922 2909 23962
intro 23963
* 21399 127
s 23965
* 23924 23966
= 23855 23967
imp 23968 89
all 23969
imp 23970 89
subst 1153 1 142 2909 3572
* 501 506
s 23973
* 23974 1
= 23975 5
imp 23976 89
all 23977
imp 23978 89
* 23885 21734
= 1 23918
* 22011 1
* 1 22011
= 23982 23983
spec 66 21734 2909
spec 23984 23885 23985
refl 23886
law 23987
subst 23981 23886 23980 23986 23988
* 20398 1
= 23990 23841
imp 23991 89
all 23992
imp 23993 89
= 23975 23966
imp 23995 89
all 23996
imp 23997 89
* 23966 5
= 23975 23999
imp 24000 89
all 24001
imp 24002 89
imp 23998 24003
* 1115 555
s 24005
* 24006 1
= 24007 17
imp 24008 89
all 24009
imp 24010 89
= 24007 69
imp 24012 89
all 24013
imp 24014 89
imp 24011 24015
all 24016
spec 712 20370 2909
spec 24017 23885 24018
spec 24004 21734 24019
* 20370 17
= 24021 23885
spec 23992 17 2909
mp 24022 24023 2909
intro 24024
mp 23994 24020 24025
subst 23979 23980 23886 23989 24026
subst 23971 142 1 23972 24027
mp 23922 2909 24028
intro 24029
mp 23917 23964 24030
intro 24031
dne 24032
subst 23884 23886 23890 23916 24033
intro 24034
gen 24035
mp 23876 23879 24036
intro 24037
mp 23866 2909 24038
intro 24039
gen 24040
mp 23780 2909 24041
intro 24042
dne 24043
mp 23850 2909 24044
intro 24045
gen 24046
mp 23783 23839 24047
intro 24048
dne 24049
mp 23777 2909 24050
intro 24051
gen 24052
mp 23710 23766 24053
intro 24054
dne 24055
intro 24056
intro 24057
gen 24058
mp 23724 23762 24059
mp 23713 23716 24060
intro 24061
intro 24062
gen 24063
gen 24064
mp 837 23706 24065
intro 24066
* 17 7952
+ 24068 5
* 127 24069
s 24070
= 24071 1
* 5 2542
* 1 24073
+ 3963 7140
+ 24074 24075
+ 51 24076
s 757
* 24078 7952
= 1 24079
= 24079 1
+ 51 7140
* 24082 12383
+ 51 1575
* 24084 7987
= 24085 1
+ 24074 7140
+ 12383 24087
* 5 22841
+ 24089 1575
+ 7987 24090
= 24091 1
+ 3963 24087
+ 51 24093
+ 7986 24090
+ 51 24095
= 24096 371
+ 24089 1
+ 7986 24098
+ 24089 12387
= 24099 24100
+ 1570 8
= 24102 12820
all 24103
spec 34 3963 2909
spec 24104 24074 24105
spec 24101 7140 24106
refl 24094
law 24108
subst 24097 24093 24076 24107 24109
+ 7987 1
= 24111 12725
spec 3767 3963 3768
spec 24112 24087 24113
subst 24092 24094 24077 24110 24114
* 51 12383
* 7140 12383
+ 24116 24117
* 51 7987
* 1575 7987
+ 24119 24120
= 24121 1
+ 12383 24117
+ 7987 24120
= 24124 24111
= 24120 1
+ 7140 24074
= 8773 8799
spec 15 7140 2909
spec 24128 24074 24129
* 7140 3963
+ 23124 24131
* 1575 51
* 1575 7986
+ 24133 24134
= 24135 1
+ 7140 24131
+ 1575 24134
= 24138 8773
= 24134 1
* 1 2542
* 5 24141
* 5 7195
* 17 24143
= 24144 1
* 64 2542
spec 23133 2542 23134
* 59 2542
* 69 7195
* 1 7195
= 24149 24150
refl 24148
law 24152
subst 24151 59 64 7145 24153
= 1 24149
spec 15746 1 15747
spec 84 2542 24156
subst 24155 24148 24142 24157 24153
subst 24145 24148 24146 24154 24158
subst 24145 24146 24074 24147 24159
* 17 3963
* 5 24161
* 127 7986
* 17 24163
= 24164 70
= 24163 1
* 3963 17
spec 15874 17 15875
* 70 17
* 163 127
= 24170 8781
refl 24169
law 24172
subst 24171 70 3963 12394 24173
= 1 24170
spec 15745 17 15885
subst 24175 24169 24161 24176 24173
subst 24166 24169 24167 24174 24177
subst 24166 24167 24141 24168 24178
refl 24162
law 24180
subst 24165 24161 24141 24179 24181
spec 17483 3963 17484
subst 24140 24162 24142 24182 24183
subst 24140 24142 24074 24160 24184
refl 24137
law 24186
subst 24139 24131 24074 24185 24187
+ 1 24134
= 24135 24189
spec 53 7140 2909
refl 24132
law 24192
subst 24190 23124 7140 24191 24193
subst 24136 24137 24127 24188 24194
* 1575 371
+ 24133 15867
= 24196 24197
* 2231 8
+ 15733 15895
= 24199 24200
all 24201
spec 74 7140 2909
spec 24202 51 24203
spec 24198 3963 24204
subst 24126 24132 24127 24195 24205
subst 24126 24127 24087 24130 24206
refl 24123
law 24208
subst 24125 24117 24087 24207 24209
+ 1 24120
= 24121 24211
= 24119 1
* 51 3963
+ 2392 24214
* 51 7986
+ 2392 24216
= 24217 1
+ 51 24214
+ 51 24216
= 24220 371
spec 56 3963 2909
refl 24219
law 24223
subst 24221 24214 3963 24222 24224
+ 1 24216
= 24217 24226
refl 24215
law 24228
subst 24227 2392 51 3794 24229
subst 24218 24219 12383 24225 24230
spec 3801 3963 3807
subst 24213 24215 12383 24231 24232
refl 24118
law 24234
subst 24212 24116 12383 24233 24235
subst 24122 24123 24088 24210 24236
* 24084 1
+ 55 15867
= 24238 24239
spec 3825 7140 3826
spec 24240 12383 24241
subst 24086 24118 24088 24237 24242
subst 24086 24088 24077 24115 24243
* 24082 802
* 24084 7952
= 24246 24238
refl 24245
law 24248
subst 24247 802 12383 12422 24249
* 1 7952
= 24079 24251
= 24078 1
+ 7140 51
spec 24128 51 24129
s 7140
+ 1575 51
= 1 24257
= 24257 1
+ 7140 0
s 24260
+ 1575 0
s 24262
= 24263 208
add0 7140
law 24265
refl 24261
law 24267
subst 24264 24260 7140 24266 24268
addS 7140 0
law 24270
subst 24259 24261 24256 24269 24271
refl 24254
law 24273
subst 24258 24254 24256 24272 24274
= 24078 208
refl 807
law 24277
subst 24276 69 7140 15137 24278
subst 24253 24256 24254 24275 24279
subst 24253 24254 24082 24255 24280
refl 808
law 24282
subst 24252 807 24082 24281 24283
subst 24081 24245 24083 24250 24284
subst 24081 24083 24077 24244 24285
subst 24080 808 24077 24286 24283
+ 24076 51
+ 7986 1575
+ 24089 24289
+ 24290 51
= 24291 1
+ 51 24075
+ 24074 24293
+ 24089 371
+ 51 24098
= 24295 24296
* 17 22861
+ 24298 8
+ 24298 1
+ 5 24300
= 24299 24301
all 24302
spec 34 24074 2909
spec 24303 51 24304
spec 24297 24075 24305
+ 24075 51
+ 24074 24307
+ 24289 51
+ 24089 24309
= 24310 24098
= 24309 1
+ 3963 24082
= 12719 12725
spec 24104 51 24105
spec 24314 7140 24315
+ 3963 24254
+ 7986 24257
= 24318 12387
refl 24317
law 24320
subst 24319 24254 24082 24255 24321
+ 24289 1
+ 7986 8773
= 24323 24324
+ 12726 1
= 24326 24102
all 24327
spec 23 3963 2909
spec 24328 7140 24329
spec 24325 51 24330
subst 24312 24317 24313 24322 24331
subst 24312 24313 24293 24316 24332
refl 24308
law 24334
subst 24311 24307 24293 24333 24335
+ 24290 1
+ 24089 24323
= 24337 24338
+ 24298 5
+ 24340 1
= 24341 24299
all 24342
spec 23 24074 2909
spec 24343 24075 24344
spec 24339 51 24345
subst 24292 24308 24294 24336 24346
subst 24292 24294 24077 24306 24347
s 24076
= 1 24291
+ 24076 0
s 24351
+ 24290 0
s 24353
= 24354 208
add0 24076
law 24356
refl 24352
law 24358
subst 24355 24351 24076 24357 24359
addS 24076 0
law 24361
subst 24292 24352 24349 24360 24362
refl 24288
law 24364
subst 24350 24288 24349 24363 24365
= 24071 208
= 24070 1
* 1 7140
+ 24369 5
+ 1 24370
* 17 24371
* 5 1575
+ 24373 17
+ 5 24374
* 127 24375
= 24376 1
* 17 24370
+ 70 24378
* 127 24374
+ 163 24380
= 24381 1
+ 3963 24378
+ 7986 24380
= 24384 12387
= 24380 1
* 17 24369
+ 24387 69
* 127 24373
+ 24389 757
= 24390 1
+ 24074 69
+ 24089 757
= 24393 24098
refl 24392
law 24395
subst 24394 69 7140 15137 24396
+ 1 757
= 24390 24398
= 24389 1
* 17 7140
* 1 24401
* 5 23493
= 24403 59
= 23493 1
* 7140 17
spec 17483 17 17484
* 69 17
= 23499 8781
refl 24408
law 24410
subst 24409 69 7140 15137 24411
= 1 23499
spec 17493 17 17494
subst 24413 24408 24401 24414 24411
subst 24405 24408 24406 24412 24415
subst 24405 24406 24073 24407 24416
refl 24402
law 24418
subst 24404 24401 24073 24417 24419
* 3963 7140
spec 15874 7140 15875
* 70 7140
* 163 1575
= 24424 15828
refl 24423
law 24426
subst 24425 70 3963 12394 24427
= 1 24424
spec 15745 7140 15885
subst 24429 24423 24387 24430 24427
subst 24400 24423 24421 24428 24431
subst 24400 24421 24402 24422 24432
subst 24400 24402 24074 24420 24433
refl 24388
law 24435
subst 24399 24387 24074 24434 24436
subst 24391 24392 24087 24397 24437
+ 24373 1
* 127 24439
+ 24389 701
= 24440 24441
spec 23039 24369 23040
spec 24442 5 24443
subst 24386 24388 24087 24438 24444
refl 24383
law 24446
subst 24385 24378 24087 24445 24447
+ 1 24380
= 24381 24449
refl 24379
law 24451
subst 24450 70 3963 12394 24452
subst 24382 24383 24093 24448 24453
spec 23039 1 23040
spec 22288 24370 24455
subst 24377 24379 24093 24454 24456
subst 24377 24093 24076 24107 24457
= 24070 701
= 24069 1
+ 24370 1
+ 24374 5
= 24462 1
+ 24369 13
+ 24373 8
+ 5 24439
= 24465 24466
* 17 2231
+ 24468 8
+ 24468 1
+ 5 24470
= 24469 24471
all 24472
spec 34 24369 2909
spec 24473 1 24474
spec 24467 5 24475
+ 24369 8
+ 24373 18
= 24478 24439
refl 24477
law 24480
subst 24479 8 13 11799 24481
+ 24374 1
+ 24373 25
= 24483 24484
+ 24468 5
+ 24486 1
= 24487 24469
all 24488
spec 23 24369 2909
spec 24489 5 24490
spec 24485 1 24491
subst 24463 24477 24464 24482 24492
subst 24463 24464 24371 24476 24493
= 24069 13
= 24068 1
* 5 12383
* 17 7987
= 24498 1
+ 5 24369
spec 3836 24369 3837
* 5 3963
+ 8483 24502
* 17 7986
+ 15285 24504
= 24505 1
+ 5 24502
+ 17 24504
= 24508 25
= 24504 1
* 64 17
spec 23133 17 23134
* 59 17
* 69 127
= 24514 8781
refl 24513
law 24516
subst 24515 59 64 7145 24517
= 1 24514
spec 84 17 24156
subst 24519 24513 24502 24520 24517
subst 24510 24513 24511 24518 24521
subst 24510 24511 24369 24512 24522
refl 24507
law 24524
subst 24509 24502 24369 24523 24525
+ 1 24504
= 24505 24527
refl 24503
law 24529
subst 24528 8483 5 7178 24530
subst 24506 24507 24500 24526 24531
spec 22304 3963 22305
subst 24499 24503 24500 24532 24533
subst 24499 24500 24370 24501 24534
= 24068 70
refl 803
law 24537
subst 24536 802 12383 12422 24538
subst 24496 24497 24370 24535 24539
refl 804
law 24541
subst 24495 803 24370 24540 24542
subst 24460 24461 24371 24494 24543
refl 805
law 24545
subst 24459 804 24371 24544 24546
subst 24368 24372 24076 24458 24547
refl 806
law 24549
subst 24367 805 24076 24548 24550
subst 24072 24349 24288 24366 24551
subst 24072 24288 24077 24348 24552
subst 24072 24077 808 24287 24553
gen 24554
gen 24555
gen 24556
mp 812 24067 24557
intro 24558
* 19475 5
* 20370 1
s 24561
= 24560 24562
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
= 58 255
imp 24570 89
all 24571
spec 21109 208 2909
spec 475 1 2909
mp 475 24573 24574
spec 5899 127 5905
= 13915 17
spec 817 5 2909
+ 183 5
= 1 24579
= 24579 1
+ 3738 5
= 24582 1
spec 3763 1 3769
subst 24583 3765 11762 11802 24584
= 24579 13
refl 7
law 24587
subst 24586 6 3736 3858 24588
subst 24581 3764 11762 24585 24589
subst 24580 7 11762 24590 24588
subst 13918 11762 7 24591 13925
subst 13918 7 17 2909 24592
mp 24577 24578 24593
intro 24594
mp 819 24576 24595
mp 7267 24596 2909
mp 1406 24575 24597
* 21251 5
s 23990
= 24599 24600
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
* 19475 1
* 19474 19474
* 19474 24609
s 24610
= 24608 24611
imp 24612 89
all 24613
= 371 19474
imp 24615 89
all 24616
imp 24617 89
spec 755 780 2909
= 371 261
imp 24620 89
all 24621
imp 24622 89
imp 692 24623
imp 4547 24624
spec 699 183 2909
spec 24625 255 24626
mp 4543 24627 21843
mp 4798 24628 2909
mp 24618 24619 24629
* 256 506
s 24631
* 24632 5
s 23975
= 24633 24634
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
* 253 21250
* 7544 24642
+ 24643 5
* 21251 24644
= 24645 24600
imp 24646 89
all 24647
imp 24648 89
* 276 19474
* 7951 24650
+ 24651 1
spec 24639 24652 2909
* 19475 24652
* 20370 24651
s 24655
= 24654 24656
spec 24647 24651 2909
= 24645 1
* 19475 24651
+ 24660 24608
* 21251 24643
+ 24662 24599
= 24663 1
+ 24660 24611
* 21250 21250
* 21250 24666
s 24667
+ 24662 24668
= 24669 1
* 889 24651
s 24671
+ 24660 24672
* 20283 24643
s 24674
+ 24662 24675
= 24676 1
+ 19475 889
* 24678 24651
s 24679
+ 21251 20283
* 24681 24643
s 24682
* 1 24643
s 24684
= 24683 24685
= 1 20398
= 20398 1
+ 276 183
* 24689 500
s 24690
+ 253 276
* 24692 391
s 24693
= 24694 1
+ 19474 889
s 24696
= 1 24681
+ 21251 1
+ 21250 1
s 24700
= 24699 24701
spec 11 19474 2909
spec 24702 889 24703
refl 24678
law 24705
subst 24698 24678 24697 24704 24706
= 24694 208
* 24692 1
+ 264 281
= 24709 24710
+ 256 5
* 24712 1
* 256 1
+ 24714 59
= 24713 24715
all 24716
spec 80 276 2909
spec 24717 183 24718
spec 24711 500 24719
refl 24691
law 24721
subst 24708 24690 24696 24720 24722
subst 24695 24697 24678 24707 24723
s 13770
= 20398 24725
+ 276 17
s 24727
= 1 24692
addS 276 17
law 24730
refl 24689
law 24732
subst 24729 24689 24728 24731 24733
= 256 208
+ 253 127
= 1 24736
refl 24727
law 24738
subst 24737 24727 142 2909 24739
refl 253
law 24741
subst 24735 142 24727 24740 24742
subst 22432 24728 24689 24734 24743
refl 20370
law 24745
subst 24726 253 24689 24744 24746
subst 24688 24691 24678 24724 24747
subst 24687 20370 24678 24748 24746
refl 24680
law 24750
subst 24686 24678 20370 24749 24751
+ 24660 24671
s 24753
+ 24662 24674
s 24755
= 24756 208
= 1 24682
* 24681 1
* 21251 1
* 20283 1
+ 24760 24761
= 24759 24762
+ 24632 5
* 24764 1
* 24632 1
+ 24766 59
= 24765 24767
all 24768
spec 80 19475 2909
spec 24769 889 24770
spec 24763 24651 24771
refl 24679
law 24773
subst 24758 24679 24753 24772 24774
refl 24754
law 24776
subst 24757 24753 24679 24775 24777
addS 24660 24671
law 24779
subst 24677 24754 24680 24778 24780
subst 24677 24680 24656 24752 24781
+ 24662 208
= 24669 24783
= 1 24674
= 24674 1
* 183 7951
* 500 24650
* 24787 24788
* 391 24642
* 1 24790
= 24791 24667
* 276 7544
= 1 24793
= 24793 1
* 276 16729
* 253 7535
= 24797 264
refl 24796
law 24799
subst 24798 16729 500 2909 24800
+ 24373 7986
+ 7140 24802
+ 5 24803
= 1 24797
= 24797 1
* 8136 11694
* 8138 22843
= 24808 1
+ 11694 24802
+ 22843 1
+ 17 8773
= 24811 24812
spec 3907 7140 3908
spec 24813 24802 24814
* 51 11694
* 127 11694
+ 24816 24817
* 51 22843
* 142 22843
+ 24819 24820
= 24821 1
+ 11694 24817
+ 22843 24820
= 24824 24811
= 24820 1
+ 7986 24373
spec 7993 24373 7994
* 127 7140
+ 163 24829
* 142 1575
+ 161 24831
= 24832 1
+ 7986 24829
+ 1570 24831
= 24835 7991
= 24831 1
* 5 757
* 17 1438
= 24839 70
refl 24838
law 24841
subst 24840 757 1575 15837 24842
* 7986 17
spec 15742 17 15748
* 163 17
* 161 127
= 24847 8781
refl 24846
law 24849
subst 24848 163 7986 8000 24850
= 1 24847
spec 15757 17 15763
subst 24852 24846 24829 24853 24850
subst 24837 24846 24844 24851 24854
subst 24837 24844 24838 24845 24855
subst 24837 24838 24373 24843 24856
refl 24834
law 24858
subst 24836 24829 24373 24857 24859
+ 1 24831
= 24832 24861
refl 24830
law 24863
subst 24862 163 7986 8000 24864
subst 24833 24834 24827 24860 24865
* 142 25
+ 161 1344
= 24867 24868
* 255 8
+ 1309 1311
= 24870 24871
all 24872
spec 74 127 2909
spec 24873 5 24874
spec 24869 7140 24875
subst 24826 24830 24827 24866 24876
subst 24826 24827 24802 24828 24877
refl 24823
law 24879
subst 24825 24817 24802 24878 24880
+ 1 24820
= 24821 24882
= 24819 1
* 51 7140
+ 372 24885
+ 3782 23571
= 24887 1
+ 5 24885
+ 17 23571
= 24890 25
spec 56 7140 2909
refl 24889
law 24893
subst 24891 24885 7140 24892 24894
+ 1 23571
= 24887 24896
refl 24886
law 24898
subst 24897 372 5 3788 24899
subst 24888 24889 11694 24895 24900
spec 23591 7140 23592
subst 24884 24886 11694 24901 24902
refl 24818
law 24904
subst 24883 24816 11694 24903 24905
subst 24822 24823 24810 24881 24906
spec 8158 11694 8159
subst 24809 24818 24810 24907 24908
subst 24809 24810 24804 24815 24909
* 8136 16729
* 8138 7535
= 24912 8156
= 7535 1
* 3738 5
* 8136 17
= 24916 1
+ 372 69
+ 3782 757
= 24919 1
+ 5 69
+ 17 757
= 24922 25
refl 24921
law 24924
subst 24923 69 7140 15137 24925
= 24919 24398
refl 24918
law 24928
subst 24927 372 5 3788 24929
subst 24920 24921 11694 24926 24930
= 23661 23664
spec 3825 17 3826
spec 24932 5 24933
subst 24917 24918 11694 24931 24934
= 7535 3963
refl 16729
law 24937
subst 24936 183 3738 10773 24938
subst 24914 24915 11694 24935 24939
refl 24911
law 24941
subst 24913 16729 11694 24940 24942
* 1 7535
= 24797 24944
subst 24945 276 8136 8181 24800
subst 24806 24911 24807 24943 24946
subst 24806 24807 24804 24910 24947
subst 24805 24796 24804 24948 24800
* 3738 8133
+ 17 1570
* 8136 24951
= 24952 1
+ 7140 24373
+ 8133 24954
+ 1575 24468
+ 24951 24956
= 24957 1
+ 7986 24954
+ 5 24959
+ 1570 24956
+ 17 24961
= 24962 25
= 24961 1
+ 7140 24827
+ 1570 24468
+ 1575 24966
= 24967 8773
refl 24965
law 24969
subst 24968 24827 24802 24828 24970
+ 1570 8773
+ 1575 7991
= 24972 24973
spec 12740 7140 12741
spec 24974 24373 24975
subst 24964 24965 24803 24971 24976
refl 24960
law 24978
subst 24963 24959 24803 24977 24979
+ 24951 1
+ 17 7991
= 24981 24982
spec 3907 7986 3908
spec 24983 24954 24984
subst 24958 24960 24804 24980 24985
* 51 8133
* 17 8133
+ 24987 24988
* 51 24951
* 127 24951
+ 24990 24991
= 24992 1
+ 8133 24988
+ 24951 24991
= 24995 24981
= 24991 1
+ 69 24504
* 127 1570
+ 757 24999
= 25000 1
+ 7140 24504
+ 1575 24999
= 25003 8773
= 24999 1
* 7140 127
spec 17483 127 17484
* 757 142
= 25008 7997
refl 24514
law 25010
subst 25009 69 7140 15137 25011
= 1 25008
spec 17493 127 17494
subst 25013 24514 24504 25014 25011
subst 25005 24514 25006 25012 25015
subst 25005 25006 24373 25007 25016
refl 25002
law 25018
subst 25004 24504 24373 25017 25019
+ 1 24999
= 25000 25021
refl 24998
law 25023
subst 25022 69 7140 15137 25024
subst 25001 25002 24954 25020 25025
* 127 25
+ 757 701
= 25027 25028
spec 23039 5 23040
spec 25029 7986 25030
subst 24997 24998 24954 25026 25031
refl 24994
law 25033
subst 24996 24988 24954 25032 25034
+ 1 24991
= 24992 25036
= 24990 1
+ 372 24216
* 51 1570
+ 3782 25040
= 25041 1
+ 5 24216
+ 17 25040
= 25044 25
spec 56 7986 2909
refl 25043
law 25047
subst 25045 24216 7986 25046 25048
+ 1 25040
= 25041 25050
refl 25039
law 25052
subst 25051 372 5 3788 25053
subst 25042 25043 8133 25049 25054
spec 23591 7986 23592
subst 25038 25039 8133 25055 25056
refl 24989
law 25058
subst 25037 24987 8133 25057 25059
subst 24993 24994 24955 25035 25060
spec 24932 8133 24933
subst 24953 24989 24955 25061 25062
subst 24953 24955 24804 24986 25063
* 3738 7951
* 8136 7544
= 25066 23661
refl 25065
law 25068
subst 25067 7951 8133 8185 25069
* 1 7544
= 24793 25071
refl 24787
law 25073
subst 25072 183 3738 10773 25074
subst 24795 25065 24950 25070 25075
subst 24795 24950 24804 25064 25076
subst 24795 24804 24796 24949 25077
subst 24795 24796 19474 24801 25078
subst 24794 24787 19474 25079 25074
* 21250 1
= 25081 24667
= 1 24790
= 24790 1
* 500 276
* 25085 19474
* 391 253
* 25087 21250
* 1 21250
= 25088 25089
spec 13771 276 13772
refl 25086
law 25092
subst 25090 25085 19474 25091 25093
= 1 25088
* 25087 1
* 391 264
= 25096 25097
spec 17391 276 17392
spec 25098 19474 25099
subst 25095 25086 24788 25100 25093
subst 25084 25086 24609 25094 25101
refl 24788
law 25103
subst 25083 24788 24609 25102 25104
refl 24610
law 25106
subst 25082 24609 24788 25105 25107
subst 24792 19474 24787 25080 25108
* 7544 1
* 20283 25110
* 24793 4830
= 25111 25112
* 20329 59
* 261 4885
= 25114 25115
all 25116
* 6966 59
* 572 70
= 25118 25119
all 25120
all 25121
spec 763 183 2909
spec 25122 500 25123
spec 25117 7951 25124
spec 25113 24650 25125
subst 24786 24789 24610 25109 25126
refl 24671
law 25128
subst 24785 24671 24610 25127 25129
refl 24665
law 25131
subst 24784 24610 24671 25130 25132
subst 24670 24673 24656 24782 25133
+ 24662 1
= 24663 25135
refl 24661
law 25137
subst 25136 24608 24611 2909 25138
subst 24664 24665 24656 25134 25139
+ 24643 1
* 21251 25141
+ 24662 24760
= 25142 25143
* 24632 8
+ 24633 24766
= 25145 25146
all 25147
spec 74 19475 2909
spec 25148 24651 25149
spec 25144 1 25150
subst 24659 24661 24656 25140 25151
mp 24657 24658 25152
intro 25153
mp 24649 24653 25154
intro 25155
mp 24641 2909 25156
intro 25157
gen 25158
mp 24614 24630 25159
intro 25160
dne 25161
mp 24607 2909 25162
intro 25163
gen 25164
mp 24572 24598 25165
intro 25166
dne 25167
mp 24569 2909 25168
intro 25169
gen 25170
mp 248 2909 25171
intro 25172
dne 25173
intro 25174
intro 25175
intro 25176
intro 25177
gen 25178
gen 25179
gen 25180
gen 25181
mp 801 24559 25182
intro 25183
* 1438 69
= 25185 1
* 127 83
* 127 69
* 142 25188
= 25189 1
* 127 23132
* 161 163
= 1 25192
spec 15757 70 15763
refl 759
law 25195
subst 25193 759 25191 25194 25196
= 25189 1344
= 25188 1
* 17 163
= 1 25200
= 25200 1
= 25200 70
refl 23132
law 25204
subst 25203 70 3963 12394 25205
subst 25202 24502 24369 24523 25206
subst 25201 23132 24369 25207 25205
* 17 64
= 24829 1
* 1 69
= 24838 59
refl 25211
law 25213
subst 25212 69 7140 15137 25214
* 3963 5
spec 15874 5 15875
* 70 5
= 24846 3963
refl 25218
law 25220
subst 25219 70 3963 12394 25221
= 1 24846
spec 15745 5 15885
subst 25223 25218 25209 25224 25221
subst 25210 25218 25216 25222 25225
subst 25210 25216 25211 25217 25226
subst 25210 25211 24369 25215 25227
= 25188 701
refl 83
law 25230
subst 25229 59 64 7145 25231
subst 25199 25209 24369 25228 25232
subst 25199 24369 23132 25208 25233
refl 25187
law 25235
subst 25198 83 23132 25234 25236
subst 25190 25191 759 25197 25237
spec 23507 59 23508
subst 25186 25187 759 25238 25239
gen 25240
gen 25241
gen 25242
gen 25243
mp 764 25184 25244
intro 25245
* 17 2542
s 25247
= 16732 25248
imp 25249 89
all 25250
imp 25251 89
s 59
* 6 25253
= 25254 750
spec 25250 25253 2909
s 64
* 208 25257
* 1 6952
s 25259
= 25258 25260
* 6 5
s 25262
* 404 25263
= 25264 1
+ 6952 25259
+ 6952 25266
+ 6952 25267
+ 1 25268
+ 1 25269
+ 1 25270
+ 51 25271
+ 51 25272
* 208 7495
s 25274
* 6 2406
s 25276
= 1 25277
= 25277 1
+ 25272 51
+ 748 749
+ 748 25281
+ 748 25282
+ 5 25283
+ 5 25284
+ 5 25285
+ 51 25286
+ 25287 51
= 25288 1
+ 25271 51
+ 51 25290
+ 25286 51
+ 51 25292
= 25293 371
= 25292 1
+ 51 25270
+ 1 25296
spec 11060 25270 11062
+ 25270 51
+ 1 25299
+ 25285 51
+ 5 25301
= 25302 8
= 25301 1
+ 51 25269
+ 1 25305
spec 11060 25269 11062
+ 25269 51
+ 1 25308
+ 25284 51
+ 5 25310
= 25311 8
= 25310 1
+ 51 25268
+ 1 25314
spec 11060 25268 11062
+ 25268 51
+ 1 25317
+ 25283 51
+ 5 25319
= 25320 8
= 25319 1
+ 51 25267
+ 6952 25323
+ 748 371
= 25325 8576
spec 8567 51 8568
spec 25326 25267 25327
+ 25267 51
+ 6952 25329
+ 25282 51
+ 748 25331
= 25332 2412
= 25331 1
+ 51 25266
+ 6952 25335
spec 25326 25266 25327
+ 25266 51
+ 6952 25338
+ 25281 51
+ 748 25340
= 25341 2412
= 25340 1
+ 51 25259
+ 6952 25344
spec 25326 25259 25327
+ 25259 51
+ 6952 25347
+ 749 51
+ 748 25349
= 25350 2412
+ 749 1
+ 1 749
= 25352 25353
spec 15 25259 2909
spec 25354 51 25355
refl 25348
law 25357
subst 25351 25347 25344 25356 25358
+ 25281 1
+ 748 25352
= 25360 25361
+ 2542 5
+ 25363 1
= 25364 8564
all 25365
spec 23 6952 2909
spec 25366 25259 25367
spec 25362 51 25368
subst 25343 25348 25345 25359 25369
subst 25343 25345 25335 25346 25370
refl 25339
law 25372
subst 25342 25338 25335 25371 25373
+ 25282 1
+ 748 25360
= 25375 25376
spec 25366 25266 25367
spec 25377 51 25378
subst 25334 25339 25336 25374 25379
subst 25334 25336 25323 25337 25380
refl 25330
law 25382
subst 25333 25329 25323 25381 25383
+ 25283 1
+ 748 25375
= 25385 25386
spec 25366 25267 25367
spec 25387 51 25388
subst 25322 25330 25324 25384 25389
subst 25322 25324 25314 25328 25390
refl 25318
law 25392
subst 25321 25317 25314 25391 25393
+ 25284 1
+ 5 25385
= 25395 25396
spec 22 25268 11072
spec 25397 51 25398
subst 25313 25318 25315 25394 25399
subst 25313 25315 25305 25316 25400
refl 25309
law 25402
subst 25312 25308 25305 25401 25403
+ 25285 1
+ 5 25395
= 25405 25406
spec 22 25269 11072
spec 25407 51 25408
subst 25304 25309 25306 25404 25409
subst 25304 25306 25296 25307 25410
refl 25300
law 25412
subst 25303 25299 25296 25411 25413
+ 25286 1
+ 5 25405
= 25415 25416
spec 22 25270 11072
spec 25417 51 25418
subst 25295 25300 25297 25414 25419
subst 25295 25297 25272 25298 25420
refl 25291
law 25422
subst 25294 25290 25272 25421 25423
+ 25287 1
+ 51 25415
= 25425 25426
spec 3767 25271 3768
spec 25427 51 25428
subst 25289 25291 25273 25424 25429
s 25272
= 1 25288
+ 25272 0
s 25433
+ 25287 0
s 25435
= 25436 208
add0 25272
law 25438
refl 25434
law 25440
subst 25437 25433 25272 25439 25441
addS 25272 0
law 25443
subst 25289 25434 25431 25442 25444
refl 25280
law 25446
subst 25432 25280 25431 25445 25447
= 25277 208
= 25276 1
* 371 8465
+ 5 748
+ 5 25452
+ 51 25453
* 3736 25454
= 25455 1
+ 1 25267
+ 8465 25457
+ 5 25282
+ 25454 25459
= 25460 1
+ 8464 25457
+ 51 25462
+ 25453 25459
+ 51 25464
= 25465 371
= 25464 1
+ 8463 25457
+ 1 25468
+ 25452 25459
+ 5 25470
= 25471 8
= 25470 1
+ 6952 25457
+ 1 25474
+ 748 25459
+ 5 25476
= 25477 8
spec 8563 25267 8569
refl 25475
law 25480
subst 25478 25474 25269 25479 25481
+ 25452 1
= 25483 8562
spec 22 6952 11072
spec 25484 25457 25485
subst 25473 25475 25270 25482 25486
refl 25469
law 25488
subst 25472 25468 25270 25487 25489
+ 25453 1
+ 5 25483
= 25491 25492
spec 22 8463 11072
spec 25493 25457 25494
subst 25467 25469 25271 25490 25495
refl 25463
law 25497
subst 25466 25462 25271 25496 25498
+ 25454 1
+ 51 25491
= 25500 25501
spec 3767 8464 3768
spec 25502 25457 25503
subst 25461 25463 25272 25499 25504
* 51 8465
* 1 8465
+ 25506 25507
* 51 25454
* 5 25454
+ 25509 25510
= 25511 1
+ 8465 25507
+ 25454 25510
= 25514 25500
= 25510 1
* 1 8464
+ 52 25517
* 5 25453
+ 8483 25519
= 25520 1
+ 1 25517
+ 5 25519
= 25523 8
= 25519 1
* 1 8463
+ 6952 25526
* 5 25452
+ 748 25528
= 25529 2412
* 5 8
+ 748 59
= 25531 25532
spec 73 1 8494
spec 25533 6952 25534
refl 25527
law 25536
subst 25530 25526 25266 25535 25537
spec 25533 8463 25534
subst 25525 25527 25267 25538 25539
refl 25522
law 25541
subst 25524 25517 25267 25540 25542
+ 1 25519
= 25520 25544
refl 25518
law 25546
subst 25545 52 1 8487 25547
subst 25521 25522 25457 25543 25548
spec 8493 8464 8495
subst 25516 25518 25457 25549 25550
refl 25513
law 25552
subst 25515 25507 25457 25551 25553
+ 1 25510
= 25511 25555
= 25509 1
* 51 8464
+ 2392 25558
* 51 25453
+ 2392 25560
= 25561 1
+ 51 25558
+ 51 25560
= 25564 371
= 25560 1
* 51 8463
+ 55 25567
* 51 25452
+ 372 25569
= 25570 1
+ 1 25567
+ 5 25569
= 25573 8
= 25569 1
* 51 6952
+ 55 25576
* 51 748
+ 372 25578
= 25579 1
+ 1 25576
+ 5 25578
= 25582 8
spec 56 6952 2909
refl 25581
law 25585
subst 25583 25576 6952 25584 25586
+ 1 25578
= 25579 25588
refl 25577
law 25590
subst 25589 55 1 2910 25591
subst 25580 25581 8463 25587 25592
spec 3805 1 3806
spec 3804 6952 25594
subst 25575 25577 8463 25593 25595
refl 25572
law 25597
subst 25574 25567 8463 25596 25598
+ 1 25569
= 25570 25600
refl 25568
law 25602
subst 25601 55 1 2910 25603
subst 25571 25572 8464 25599 25604
spec 3804 8463 25594
subst 25566 25568 8464 25605 25606
refl 25563
law 25608
subst 25565 25558 8464 25607 25609
+ 1 25560
= 25561 25611
refl 25559
law 25613
subst 25612 2392 51 3794 25614
subst 25562 25563 8465 25610 25615
spec 3801 8464 3807
subst 25557 25559 8465 25616 25617
refl 25508
law 25619
subst 25556 25506 8465 25618 25620
subst 25512 25513 25458 25554 25621
spec 3824 8465 8521
subst 25456 25508 25458 25622 25623
subst 25456 25458 25272 25505 25624
* 371 7495
* 3736 2406
= 25627 3822
refl 25626
law 25629
subst 25628 7495 8465 8537 25630
* 1 2406
= 25276 25632
refl 25274
law 25634
subst 25633 208 371 7848 25635
subst 25450 25626 25451 25631 25636
subst 25450 25451 25272 25625 25637
refl 25275
law 25639
subst 25449 25274 25272 25638 25640
subst 25279 25431 25280 25448 25641
subst 25279 25280 25273 25430 25642
subst 25278 25275 25273 25643 25640
+ 51 8463
* 6719 25645
+ 51 25452
* 12716 25647
= 25648 1
+ 1 25457
+ 51 25650
+ 25645 25651
+ 5 25459
+ 51 25653
+ 25647 25654
= 25655 1
+ 8463 25651
+ 51 25657
+ 25452 25654
+ 51 25659
= 25660 371
= 25659 1
+ 6952 25651
+ 1 25663
+ 748 25654
+ 5 25665
= 25666 8
= 25665 1
+ 6952 25650
+ 51 25669
+ 748 25653
+ 51 25671
= 25672 371
= 25671 1
spec 8563 25457 8569
subst 25674 25475 25270 25482 25675
refl 25670
law 25677
subst 25673 25669 25270 25676 25678
spec 25326 25650 25327
subst 25668 25670 25296 25679 25680
refl 25664
law 25682
subst 25667 25663 25296 25681 25683
spec 25484 25651 25485
subst 25662 25664 25297 25684 25685
subst 25662 25297 25272 25298 25686
refl 25658
law 25688
subst 25661 25657 25272 25687 25689
+ 25647 1
+ 51 25483
= 25691 25692
spec 3767 8463 3768
spec 25693 25651 25694
subst 25656 25658 25273 25690 25695
* 51 25645
* 371 25645
+ 25697 25698
* 51 25647
* 3736 25647
+ 25700 25701
= 25702 1
+ 25645 25698
+ 25647 25701
= 25705 25691
= 25701 1
+ 1 25266
+ 25645 25708
+ 5 25281
+ 25647 25710
= 25711 1
+ 8463 25708
+ 51 25713
+ 25452 25710
+ 51 25715
= 25716 371
= 25715 1
+ 6952 25708
+ 1 25719
+ 748 25710
+ 5 25721
= 25722 8
spec 8563 25266 8569
refl 25720
law 25725
subst 25723 25719 25457 25724 25726
spec 25484 25708 25485
subst 25718 25720 25650 25727 25728
refl 25714
law 25730
subst 25717 25713 25650 25729 25731
spec 25693 25708 25694
subst 25712 25714 25651 25732 25733
* 1 25645
+ 25697 25735
* 5 25647
+ 25700 25737
= 25738 1
+ 25645 25735
+ 25647 25737
= 25741 25691
= 25737 1
+ 52 25526
+ 8483 25528
= 25745 1
+ 1 25526
+ 5 25528
= 25748 8
refl 25747
law 25750
subst 25749 25526 25266 25535 25751
+ 1 25528
= 25745 25753
refl 25744
law 25755
subst 25754 52 1 8487 25756
subst 25746 25747 25708 25752 25757
spec 8493 8463 8495
subst 25743 25744 25708 25758 25759
refl 25740
law 25761
subst 25742 25735 25708 25760 25762
+ 1 25737
= 25738 25764
= 25700 1
+ 2392 25567
+ 2392 25569
= 25768 1
+ 51 25567
+ 51 25569
= 25771 371
refl 25770
law 25773
subst 25772 25567 8463 25596 25774
= 25768 25600
refl 25767
law 25777
subst 25776 2392 51 3794 25778
subst 25769 25770 25645 25775 25779
spec 3801 8463 3807
subst 25766 25767 25645 25780 25781
refl 25736
law 25783
subst 25765 25697 25645 25782 25784
subst 25739 25740 25709 25763 25785
spec 3824 25645 8521
subst 25707 25736 25709 25786 25787
subst 25707 25709 25651 25734 25788
refl 25704
law 25790
subst 25706 25698 25651 25789 25791
+ 1 25701
= 25702 25793
refl 25699
law 25795
subst 25794 25697 25645 25782 25796
subst 25703 25704 25652 25792 25797
* 12716 1
+ 55 3822
= 25799 25800
spec 3825 371 3826
spec 25801 25645 25802
subst 25649 25699 25652 25798 25803
subst 25649 25652 25273 25696 25804
* 208 1
s 25806
* 6719 25807
* 12716 25263
= 25809 25799
= 25263 1
+ 8463 51
+ 25452 51
= 25813 1
+ 1 8539
spec 11060 6952 11062
+ 1 8584
+ 5 8586
= 25818 8
refl 25817
law 25820
subst 25819 8584 8539 8585 25821
spec 25484 51 25485
subst 25814 25817 25815 25822 25823
subst 25814 25815 25645 25816 25824
s 8463
= 1 25813
+ 8463 0
s 25828
+ 25452 0
s 25830
= 25831 208
add0 8463
law 25833
refl 25829
law 25835
subst 25832 25828 8463 25834 25836
addS 8463 0
law 25838
subst 25814 25829 25826 25837 25839
refl 25812
law 25841
subst 25827 25812 25826 25840 25842
= 25263 208
= 25262 1
* 371 1
* 3736 5
= 25847 1
+ 55 6952
+ 372 748
= 25850 8485
refl 25849
law 25852
subst 25851 55 1 2910 25853
spec 3824 1 8521
subst 25848 25849 8463 25854 25855
= 25262 64
refl 25806
law 25858
subst 25857 208 371 7848 25859
subst 25845 25846 8463 25856 25860
refl 25807
law 25862
subst 25844 25806 8463 25861 25863
subst 25811 25826 25812 25843 25864
subst 25811 25812 25645 25825 25865
refl 25808
law 25867
subst 25810 25807 25645 25866 25868
* 1 25263
= 25264 25870
* 12705 25807
refl 25872
law 25873
subst 25871 12705 6719 12788 25874
subst 25265 25808 25646 25869 25875
subst 25265 25646 25273 25805 25876
subst 25265 25273 25275 25644 25877
subst 25261 208 5 18637 25878
mp 25255 25256 25879
intro 25880
mp 25252 2909 25881
intro 25882
gen 25883
mp 211 18630 25884
intro 25885
dne 25886
intro 25887
gen 25888
mp 756 25246 25889
intro 25890
spec 213 1 2909
mp 207 25892 16980
intro 25893
gen 25894
mp 747 25891 25895
intro 25896
imp 8400 731
imp 692 25898
all 25899
imp 25900 735
imp 25901 89
imp 25902 89
imp 692 25903
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 743 25908
all 25909
imp 1194 731
imp 692 25911
all 25912
imp 25913 215
imp 25914 89
imp 25915 89
imp 692 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
ind 743
= 59 183
imp 25923 89
all 25924
imp 25925 89
imp 1194 25926
imp 692 25927
all 25928
imp 117 89
imp 25929 25930
imp 25931 89
imp 25932 89
imp 475 25933
imp 25934 89
spec 25919 208 2909
mp 475 2909 24574
= 371 0
imp 25938 89
all 25939
imp 25940 89
spec 196 0 2909
spec 4556 1 4557
spec 4555 0 25943
mp 692 25944 2909
mp 1194 25945 2909
mp 25941 25942 25946
intro 25947
dne 25948
intro 25949
intro 25950
gen 25951
mp 25929 2909 25952
mp 117 25953 13280
intro 25954
mp 25932 25937 25955
intro 25956
mp 25935 25936 25957
intro 25958
mp 25921 25922 25959
= 8 253
imp 25961 89
all 25962
imp 25963 89
imp 25964 731
imp 692 25965
all 25966
imp 25967 7303
imp 25968 89
imp 25969 89
imp 692 25970
imp 25971 89
imp 25972 89
all 25973
imp 25974 89
* 5 183
= 371 25976
imp 25977 89
all 25978
imp 25979 89
* 17 276
= 59 25981
imp 25982 89
all 25983
imp 25984 89
imp 8400 25985
imp 692 25986
all 25987
= 128 25976
imp 25989 89
all 25990
imp 25991 89
imp 25992 89
imp 25988 25993
imp 25994 89
imp 25995 89
imp 25980 25996
imp 25997 89
spec 25973 8531 2909
spec 699 1 2909
spec 698 6 26000
mp 692 26001 2909
spec 475 5 2909
mp 16999 26002 26003
mp 25980 2909 26004
imp 8784 89
spec 15270 183 15272
imp 772 399
imp 692 26008
spec 26009 1 2909
mp 692 26010 2909
spec 714 17 6636
spec 224 183 7606
mp 8400 26013 2909
mp 26006 26014 2909
mp 293 26012 26015
mp 727 26011 26016
mp 731 26007 26017
mp 25985 2909 26018
intro 26019
= 64 25976
spec 25983 5 2909
= 3963 25981
subst 1153 1 183 2909 3572
* 1 276
= 281 26025
spec 66 183 2909
spec 26026 5 26027
subst 26023 183 1 26024 26028
mp 26021 26022 26029
intro 26030
mp 25985 2909 26031
intro 26032
mp 26006 26020 26033
intro 26034
dne 26035
intro 26036
intro 26037
gen 26038
mp 25988 2909 26039
= 8 25976
imp 26041 89
all 26042
imp 26043 89
spec 13324 1 13325
spec 5994 8531 26045
mp 136 26046 2909
spec 722 1 2909
spec 721 6 26048
mp 16999 26049 26003
mp 26044 26047 26050
mp 25992 26040 26051
intro 26052
mp 25995 26005 26053
intro 26054
mp 25998 25999 26055
intro 26056
intro 26057
mp 136 2909 2909
intro 26059
intro 26060
mp 736 2909 26061
intro 26062
dne 26063
mp 136 26058 26064
intro 26065
mp 734 2909 2909
intro 26067
intro 26068
mp 736 2909 26069
intro 26070
dne 26071
mp 734 26066 26072
intro 26073
mp 737 2909 2909
intro 26075
intro 26076
mp 739 2909 26077
intro 26078
dne 26079
mp 737 26074 26080
intro 26081
mp 739 2909 20958
intro 26083
dne 26084
mp 692 26082 26085
intro 26086
mp 740 26087 2909
mp 25975 2909 26088
intro 26089
gen 26090
mp 742 2909 26091
intro 26092
dne 26093
intro 26094
gen 26095
mp 25910 25960 26096
gen 26097
mp 745 25897 26098
intro 26099
+ 15285 1
= 26101 69
imp 26102 89
all 26103
imp 26104 89
= 25 15285
imp 26106 89
all 26107
imp 26108 89
= 128 23029
imp 26110 89
all 26111
imp 26112 89
+ 23029 1
= 26114 5
imp 26115 89
all 26116
imp 26117 89
imp 26118 136
imp 26113 26119
spec 5995 8483 5996
spec 26120 59 26121
= 5 8483
imp 1454 136
spec 125 5 2909
spec 26124 8483 26125
= 1 15285
refl 8483
law 26128
subst 26127 8483 5 7178 26129
mp 26123 26126 26130
mp 26109 26122 26131
= 26114 163
imp 26133 89
all 26134
imp 26135 89
imp 692 26136
imp 6051 26137
= 162 1342
imp 26139 89
all 26140
imp 26141 89
imp 123 26142
imp 6055 26143
all 26144
spec 7297 5 7298
spec 26145 51 26146
spec 26138 1 26147
mp 7263 26148 7309
mp 692 26149 2909
mp 26105 26132 26150
intro 26151
gen 26152
gen 26153
mp 723 26100 26154
intro 26155
+ 3839 1
= 26157 3835
imp 26158 89
all 26159
imp 26160 89
= 6419 18
imp 26162 89
all 26163
imp 26164 89
imp 26165 5992
all 26166
spec 181 5 2909
spec 26167 1 26168
spec 179 51 26169
= 184 3835
imp 26171 89
all 26172
imp 26173 89
= 26157 183
imp 26175 89
all 26176
imp 26177 89
+ 8164 1
= 26179 276
imp 26180 89
all 26181
imp 26182 89
= 26179 5
imp 26184 89
all 26185
imp 26186 89
imp 4016 26187
imp 26183 26188
+ 8166 1
= 26190 17
imp 26191 89
all 26192
imp 26193 89
= 26190 5
imp 26195 89
all 26196
imp 26197 89
imp 123 26198
imp 26194 26199
all 26200
spec 140 3835 2909
spec 26201 6 26202
spec 26189 3941 26203
= 3835 6
imp 3841 26187
spec 125 3835 2909
spec 26206 6 26207
subst 8784 6 3736 3858 8786
subst 3841 3736 6 26209 3838
mp 26205 26208 26210
mp 26178 26204 26211
= 7 3835
imp 26213 89
all 26214
imp 26215 89
spec 7079 3941 7080
mp 188 26217 2909
= 208 3941
spec 7819 3941 7820
subst 7826 3941 371 7825 7839
subst 7818 371 3941 26221 7848
mp 26219 26220 26222
mp 26216 26218 26223
mp 26174 26212 26224
mp 26161 26170 26225
intro 26226
gen 26227
gen 26228
mp 716 26156 26229
intro 26230
= 1344 757
imp 26232 89
all 26233
imp 26234 89
* 127 64
= 26236 69
spec 26233 64 2909
* 142 7140
= 26239 1
* 701 5
* 1342 17
= 26242 3963
refl 26241
law 26244
subst 26243 701 17 2909 26245
= 1 26242
spec 15857 5 15858
subst 26247 26241 26236 26248 26245
subst 26240 26241 69 26246 26249
mp 26237 26238 26250
intro 26251
mp 26235 2909 26252
intro 26253
gen 26254
mp 704 2909 26255
intro 26256
dne 26257
intro 26258
gen 26259
gen 26260
gen 26261
mp 713 26231 26262
intro 26263
+ 2392 1
= 26265 69
imp 26266 89
all 26267
imp 26268 89
= 26265 5
imp 26270 89
all 26271
imp 26272 89
imp 26273 692
imp 2396 26274
spec 4556 2392 4557
spec 26275 59 26276
= 51 2392
imp 7130 692
spec 125 51 2909
spec 26279 2392 26280
mp 26278 26281 8644
mp 2396 26277 26282
= 26265 163
imp 26284 89
all 26285
imp 26286 89
imp 692 26287
imp 874 26288
= 21823 1342
imp 26290 89
all 26291
imp 26292 89
imp 123 26293
imp 768 26294
all 26295
spec 21838 5 21839
spec 26296 51 26297
spec 26289 1 26298
mp 688 26299 2909
mp 692 26300 2909
mp 26269 26283 26301
intro 26302
intro 26303
gen 26304
gen 26305
mp 700 26264 26306
intro 26307
= 0 379
imp 26309 89
all 26310
imp 26311 89
imp 26312 89
imp 377 26313
imp 26314 89
= 0 414
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
imp 412 26320
imp 26321 89
imp 1826 26322
imp 1826 89
= 0 428
imp 26325 89
all 26326
imp 26327 89
imp 26328 89
imp 427 26329
imp 26330 89
imp 26324 26331
imp 26332 89
imp 26323 26333
imp 26334 89
imp 21020 26335
imp 390 26336
all 26337
all 26338
imp 26315 89
imp 26339 26340
imp 26341 89
imp 26342 89
imp 26315 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
spec 681 0 2909
* 51 0
s 26350
= 371 26351
imp 26352 89
all 26353
imp 26354 89
* 1 26351
+ 26356 0
= 0 26357
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 26355 26362
imp 26363 89
* 183 0
s 26365
= 7 26366
imp 26367 89
all 26368
imp 26369 89
* 1 26366
+ 26371 5
= 0 26372
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
imp 26370 26377
imp 26378 89
* 406 0
s 26380
= 405 26381
imp 26382 89
all 26383
imp 26384 89
* 1 26381
+ 26386 6
= 0 26387
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
imp 26385 26392
imp 26393 89
imp 1072 26394
= 7 26381
imp 26396 89
all 26397
imp 26398 89
+ 26386 5
= 0 26400
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
imp 26399 26405
imp 26406 89
imp 1073 26407
imp 26408 89
imp 26395 26409
imp 26410 89
imp 26379 26411
imp 390 26412
all 26413
all 26414
imp 26364 89
imp 26415 26416
imp 26417 89
imp 26418 89
imp 26364 26419
imp 26420 89
spec 26346 0 2909
= 3866 26351
spec 26353 0 2909
= 1 26351
= 26351 208
mul0 51
law 26427
refl 26351
law 26429
subst 26426 26350 0 26428 26430
subst 26425 26351 51 26431 26430
subst 8640 51 26351 26432 3870
mp 26423 26424 26433
intro 26434
mp 26355 2909 26435
* 0 26351
+ 26437 0
= 0 26438
spec 26359 0 2909
= 1 26438
= 26438 1
= 26438 5013
= 26437 1
* 0 51
spec 49 51 2909
= 26437 48
refl 26437
law 26448
subst 26447 26351 51 26431 26449
subst 26444 26445 0 26446 26450
refl 26438
law 26452
subst 26443 26437 0 26451 26453
subst 26442 5010 0 5012 26454
subst 26441 26438 0 26455 26453
mp 26439 26440 26456
intro 26457
mp 26361 26436 26458
intro 26459
mp 26364 2909 26460
mp 26415 2909 21043
mp 26364 26462 26460
intro 26463
mp 26418 26461 26464
intro 26465
mp 26421 26422 26466
intro 26467
mp 26348 26349 26468
intro 26469
gen 26470
mp 684 26308 26471
intro 26472
imp 1150 119
imp 18971 26474
all 26475
all 26476
imp 653 26477
all 26478
imp 9791 10303
imp 26480 89
imp 26481 89
imp 386 26482
imp 26483 89
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
all 26488
imp 26489 89
imp 9802 119
imp 26490 26491
all 26492
all 26493
ind 653
imp 10285 206
spec 470 17 2909
spec 26496 1 26497
mp 9802 26498 2909
subst 1153 1 0 26499 3572
spec 26496 5 26497
mp 26490 26501 2909
subst 1454 0 1 26500 26502
intro 26503
intro 26504
gen 26505
gen 26506
mp 26494 26495 26507
imp 18909 13506
imp 18974 1454
imp 26510 89
imp 26509 26511
imp 26512 89
imp 26513 89
imp 11951 26514
imp 26515 89
imp 26516 89
all 26517
imp 13460 209
imp 13461 119
imp 26520 89
imp 26519 26521
imp 26522 89
imp 26523 89
imp 14211 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 2073 26529
imp 510 607
all 26531
imp 26532 209
imp 26532 89
imp 26534 119
imp 26535 89
imp 26533 26536
imp 26537 89
imp 26538 89
imp 13053 26539
imp 26540 89
imp 26541 89
all 26542
imp 26543 89
imp 18987 26544
all 26545
spec 624 127 2909
spec 26546 17 26547
spec 26530 5 26548
mp 18971 26549 2909
imp 14628 89
imp 26551 89
imp 14211 26552
imp 26553 89
imp 26554 89
all 26555
imp 13816 209
imp 13817 119
imp 26558 89
imp 26557 26559
imp 26560 89
imp 26561 89
imp 13814 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 11658 26567
imp 10650 587
imp 26569 89
imp 26570 89
imp 386 26571
imp 26572 89
imp 26573 89
all 26574
imp 26575 89
imp 26576 89
all 26577
imp 26578 89
imp 10677 209
imp 10679 119
imp 26581 89
imp 26580 26582
imp 26583 89
imp 26584 89
imp 26579 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 10943 26590
all 26591
spec 624 142 2909
spec 26592 127 26593
spec 26568 5 26594
mp 18858 26595 2909
mp 14628 2909 14755
intro 26597
dne 26598
mp 13461 26599 2909
subst 1222 17 1 26600 7163
imp 13434 3283
imp 26602 89
imp 26603 89
imp 386 26604
imp 26605 89
imp 26606 89
all 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
= 3010 8940
imp 26613 89
all 26614
imp 26615 89
+ 8945 255
= 17 26617
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 26616 26622
imp 26623 89
imp 26624 89
imp 13790 26625
imp 26626 89
imp 26627 89
imp 386 26628
imp 26629 89
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
all 26634
imp 26635 89
imp 13814 1454
imp 26636 26637
imp 15022 119
imp 14668 26639
all 26640
spec 26641 5 2909
spec 26638 1 26642
mp 26612 26643 2909
mp 14211 26644 2909
subst 1454 1 17 26601 26645
imp 13460 14338
imp 13461 1453
imp 26648 89
imp 26647 26649
mp 26648 2909 2909
intro 26651
intro 26652
mp 26650 2909 26653
intro 26654
dne 26655
mp 13461 26656 2909
subst 5072 5 17 26646 26657
mp 5043 2909 26658
intro 26659
mp 14628 2909 14855
intro 26661
dne 26662
mp 13460 26663 2909
subst 1222 17 208 26664 7163
= 183 208
subst 26666 5 1 26645 8786
subst 3834 208 17 26665 26667
mp 26647 2909 2909
intro 26669
intro 26670
mp 26650 2909 26671
intro 26672
dne 26673
mp 13460 26674 2909
subst 5072 6 17 26668 26675
mp 5043 2909 26676
intro 26677
mp 13461 26660 26678
intro 26679
dne 26680
intro 26681
mp 26551 2909 2909
intro 26683
intro 26684
mp 26553 2909 26685
intro 26686
dne 26687
mp 26551 26682 26688
intro 26689
mp 14211 2909 2909
intro 26691
intro 26692
mp 26553 2909 26693
intro 26694
dne 26695
mp 14211 26690 26696
intro 26697
mp 26554 26698 2909
mp 5043 2909 26699
intro 26700
gen 26701
mp 26556 26596 26702
intro 26703
dne 26704
intro 26705
mp 26513 2909 2909
intro 26707
intro 26708
mp 26515 2909 26709
intro 26710
dne 26711
mp 26513 26706 26712
intro 26713
mp 11951 2909 2909
intro 26715
intro 26716
mp 26515 2909 26717
intro 26718
dne 26719
mp 11951 26714 26720
intro 26721
mp 26516 26722 2909
mp 37 2909 26723
intro 26724
gen 26725
mp 26518 26550 26726
intro 26727
dne 26728
intro 26729
intro 26730
gen 26731
gen 26732
intro 26733
gen 26734
mp 26479 26508 26735
gen 26736
mp 655 26473 26737
intro 26738
imp 26518 89
imp 13460 11554
imp 13461 6179
imp 26742 89
imp 26741 26743
imp 26744 89
imp 26745 89
imp 14211 26746
imp 26747 89
imp 26748 89
all 26749
imp 26750 89
s 6966
= 7 26752
imp 26753 89
all 26754
imp 26755 89
* 1 26752
+ 26757 5
= 127 26758
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
imp 26756 26763
imp 26764 89
imp 26765 89
all 26766
imp 19288 89
all 26768
imp 26769 89
all 26770
spec 498 5 2909
spec 26771 1 26772
spec 496 127 26773
imp 13816 15699
imp 13817 5072
imp 26776 89
imp 26775 26777
imp 26778 89
imp 26779 89
imp 13814 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
spec 26783 1 2909
= 142 379
imp 26787 89
all 26788
imp 26789 89
imp 26790 89
imp 377 26791
imp 26792 89
= 500 315
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
imp 313 26798
imp 26799 89
= 500 414
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
imp 412 26805
imp 26806 89
imp 1881 26807
= 500 428
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 427 26813
imp 26814 89
imp 1883 26815
imp 26816 89
imp 26808 26817
imp 26818 89
imp 26800 26819
imp 1830 26820
all 26821
all 26822
= 184 1850
imp 26824 89
all 26825
imp 26826 89
+ 1855 17
= 142 26828
imp 26829 89
all 26830
imp 26831 89
imp 26832 89
imp 26827 26833
imp 26834 89
imp 26835 89
imp 26823 26836
imp 26837 89
imp 26838 89
imp 26793 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
spec 14209 17 2909
= 371 7802
imp 26846 89
all 26847
imp 26848 89
+ 19370 0
= 127 26850
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 26849 26855
imp 26856 89
* 406 142
s 26858
= 405 26859
imp 26860 89
all 26861
imp 26862 89
* 1 26859
+ 26864 6
= 255 26865
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 26863 26870
imp 26871 89
imp 561 26872
= 7 26859
imp 26874 89
all 26875
imp 26876 89
+ 26864 5
= 255 26878
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 26877 26883
imp 26884 89
imp 563 26885
imp 26886 89
imp 26873 26887
imp 26888 89
imp 1045 26889
imp 554 26890
all 26891
all 26892
imp 26893 26766
imp 26894 89
imp 26895 89
imp 26857 26896
imp 26897 89
spec 26842 5 2909
mp 26857 2909 2909
= 444 1934
imp 26901 89
all 26902
imp 26903 89
* 1079 255
s 26905
= 405 26906
imp 26907 89
all 26908
imp 26909 89
* 1 26906
+ 26911 6
= 500 26912
imp 26913 89
all 26914
imp 26915 89
imp 26916 89
imp 26910 26917
imp 26918 89
imp 14736 26919
= 7 26906
imp 26921 89
all 26922
imp 26923 89
+ 26911 5
= 500 26925
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
imp 26924 26930
imp 26931 89
imp 14738 26932
imp 26933 89
imp 26920 26934
imp 26935 89
imp 20368 26936
imp 26904 26937
* 406 500
s 26939
= 405 26940
imp 26941 89
all 26942
imp 26943 89
* 1 26940
+ 26945 6
= 391 26946
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
imp 26944 26951
imp 26952 89
imp 8928 26953
= 7 26940
imp 26955 89
all 26956
imp 26957 89
+ 26945 5
= 391 26959
imp 26960 89
all 26961
imp 26962 89
imp 26963 89
imp 26958 26964
imp 26965 89
imp 8930 26966
imp 26967 89
imp 26954 26968
imp 26969 89
imp 903 26970
imp 10591 26971
all 26972
spec 26973 5 2909
spec 26938 1 26974
= 17932 1115
imp 26976 89
all 26977
imp 26978 89
imp 20596 4016
imp 5104 26980
spec 5844 500 5845
spec 26981 501 26982
mp 554 26983 2909
spec 117 500 2909
mp 26979 26984 26985
mp 1119 26975 26986
mp 1045 26987 2909
intro 26988
intro 26989
gen 26990
gen 26991
mp 26893 2909 26992
mp 26765 26993 2909
intro 26994
mp 26895 26900 26995
intro 26996
mp 26898 26899 26997
intro 26998
mp 26844 26845 26999
intro 27000
mp 14211 2909 27001
* 1123 17
s 27003
= 405 27004
imp 27005 89
all 27006
imp 27007 89
* 1 27004
+ 27009 6
= 127 27010
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
imp 27008 27015
imp 27016 89
= 254 27004
imp 27018 89
all 27019
imp 27020 89
+ 27009 142
= 127 27022
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
imp 27021 27027
imp 27028 89
* 1942 127
s 27030
= 3010 27031
imp 27032 89
all 27033
imp 27034 89
* 1 27031
+ 27036 255
= 142 27037
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
imp 27035 27042
imp 27043 89
= 7 27031
imp 27045 89
all 27046
imp 27047 89
+ 27036 5
= 142 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27048 27054
imp 27055 89
imp 27056 5072
imp 27044 27057
* 10595 142
s 27059
= 184 27060
imp 27061 89
all 27062
imp 27063 89
* 1 27060
+ 27065 17
= 255 27066
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
imp 27064 27071
imp 27072 89
= 7 27060
imp 27074 89
all 27075
imp 27076 89
+ 27065 5
= 255 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27077 27083
imp 27084 89
imp 27085 119
imp 27073 27086
all 27087
imp 20368 119
imp 20356 27089
all 27090
all 27091
= 391 344
imp 27093 89
all 27094
imp 27095 89
imp 27096 89
imp 342 27097
imp 27098 89
= 391 356
imp 27100 89
all 27101
imp 27102 89
imp 27103 89
imp 355 27104
imp 27105 89
imp 27106 119
imp 27099 27107
all 27108
all 27109
all 27110
spec 369 17 2909
spec 27111 5 27112
spec 27092 253 27113
spec 27088 127 27114
spec 27058 208 27115
mp 27029 27116 2909
imp 13460 27017
= 7 27004
imp 27119 89
all 27120
imp 27121 89
+ 27009 5
= 127 27123
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27122 27128
imp 27129 89
imp 13461 27130
imp 27131 89
imp 27118 27132
= 3010 256
imp 27134 89
all 27135
imp 27136 89
= 5078 501
imp 27138 89
all 27139
imp 27140 89
* 501 127
s 27142
= 7 27143
imp 27144 89
all 27145
imp 27146 89
* 1 27143
+ 27148 5
= 142 27149
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 27147 27154
imp 27155 89
= 405 27031
imp 27157 89
all 27158
imp 27159 89
+ 27036 6
= 142 27161
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
imp 27160 27166
imp 27167 89
imp 13816 27168
imp 13817 27056
imp 27170 89
imp 27169 27171
imp 27172 89
imp 27156 27173
imp 27141 27174
imp 1119 26890
all 27176
spec 27177 142 2909
spec 27175 1 27178
spec 107 253 2909
mp 27137 27179 27180
mp 26765 27181 2909
mp 27118 2909 2909
intro 27183
intro 27184
mp 27133 27182 27185
intro 27186
dne 27187
mp 13460 27188 2909
mp 27017 27117 27189
intro 27190
mp 26741 2909 27191
spec 27058 1 27115
mp 27029 27193 2909
mp 27131 2909 2909
intro 27195
intro 27196
mp 27133 27182 27197
intro 27198
dne 27199
mp 13461 27200 2909
mp 27130 27194 27201
intro 27202
mp 26742 27192 27203
intro 27204
mp 26745 27002 27205
intro 27206
mp 26748 26786 27207
intro 27208
mp 26785 2909 27209
intro 27210
gen 27211
mp 26767 26774 27212
intro 27213
dne 27214
intro 27215
mp 538 2909 2909
intro 27217
intro 27218
mp 540 2909 27219
intro 27220
dne 27221
mp 538 27216 27222
intro 27223
mp 522 2909 2909
intro 27225
intro 27226
mp 540 2909 27227
intro 27228
dne 27229
mp 522 27224 27230
intro 27231
mp 541 2909 2909
intro 27233
intro 27234
mp 543 2909 27235
intro 27236
dne 27237
mp 541 27232 27238
intro 27239
mp 543 2909 20102
intro 27241
dne 27242
mp 386 27240 27243
intro 27244
mp 544 27245 2909
mp 26751 2909 27246
intro 27247
gen 27248
mp 546 2909 27249
intro 27250
dne 27251
mp 26740 2909 27252
intro 27253
gen 27254
mp 549 2909 27255
intro 27256
dne 27257
intro 27258
gen 27259
gen 27260
gen 27261
mp 625 26739 27262
intro 27263
imp 331 89
all 27265
+ 851 5
= 27267 17
imp 27268 89
all 27269
imp 27270 89
imp 27271 89
imp 355 27272
imp 27273 89
imp 27274 89
all 27275
imp 27276 89
spec 487 9907 2909
spec 27277 17 27278
imp 363 89
all 27280
imp 27281 89
spec 27280 1 2909
= 27267 255
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 355 27288
imp 27289 89
imp 27290 363
* 781 1
+ 27292 5
= 27293 500
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
imp 19147 27298
imp 27299 89
imp 27300 19156
all 27301
= 324 391
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
imp 313 27307
imp 27308 89
= 391 315
imp 27310 89
all 27311
imp 27312 89
imp 27313 89
imp 313 27314
imp 27315 89
imp 27309 27316
all 27317
all 27318
spec 492 127 2909
spec 27319 17 27320
spec 27302 5 27321
spec 27291 1 27322
mp 331 27323 2909
mp 322 27283 27324
intro 27325
mp 27282 2909 27326
intro 27327
gen 27328
mp 27266 27279 27329
intro 27330
dne 27331
gen 27332
gen 27333
gen 27334
mp 499 27264 27335
intro 27336
mp 313 2909 2909
intro 27338
intro 27339
mp 330 2909 27340
intro 27341
dne 27342
mp 313 2909 27343
mp 328 2909 2909
intro 27345
intro 27346
mp 330 2909 27347
intro 27348
dne 27349
spec 346 1 2909
+ 21720 17
= 27352 42
= 851 343
spec 66 309 2909
spec 27354 1 27355
refl 324
law 27357
subst 27353 323 314 27356 27358
= 1 27352
subst 27360 324 142 2909 27358
subst 5094 324 315 27359 27361
mp 316 27351 27362
intro 27363
mp 348 2909 27364
intro 27365
gen 27366
mp 327 27350 27367
intro 27368
dne 27369
mp 319 27344 27370
intro 27371
intro 27372
gen 27373
gen 27374
gen 27375
gen 27376
mp 493 27337 27377
intro 27378
= 294 183
imp 27380 89
all 27381
imp 27382 89
imp 27383 89
imp 293 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
imp 486 27389
all 27390
= 18642 0
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 18641 27396
imp 27397 89
imp 27398 89
all 27399
imp 27400 89
ind 486
+ 58 0
= 27403 0
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 475 27408
imp 27409 89
spec 27399 0 2909
* 208 0
+ 27412 0
= 27413 0
spec 27405 0 2909
* 6 0
+ 27416 0
= 27417 1
mul0 208
law 27419
add0 27412
law 27421
subst 27418 27412 0 27420 27422
mp 27414 27415 27423
intro 27424
mp 27407 25937 27425
intro 27426
mp 27410 27411 27427
intro 27428
mp 27401 27402 27429
+ 264 5
= 27431 276
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 16034 27436
imp 27437 89
imp 27438 89
all 27439
imp 27440 89
mp 480 2909 2909
intro 27442
intro 27443
mp 482 2909 27444
intro 27445
dne 27446
+ 24714 5
= 27448 253
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
imp 18668 27453
imp 27454 89
imp 27455 89
all 27456
imp 27457 89
= 6 276
imp 27459 89
= 8300 253
imp 27461 89
all 27462
imp 27463 89
+ 264 183
= 27465 276
imp 27466 89
all 27467
imp 27468 89
imp 27469 89
imp 27464 27470
imp 27471 89
spec 27456 6 2909
imp 3834 89
imp 27474 8395
imp 4016 27475
spec 225 6 2909
spec 27476 276 27477
mp 20992 27478 2909
mp 27460 27479 2909
mp 27464 2909 27480
+ 281 6
= 27482 183
spec 27467 1 2909
+ 261 183
= 27485 1
s 294
+ 261 17
s 27488
= 27489 208
refl 27487
law 27491
subst 27490 294 17 2909 27492
addS 281 5
law 27494
subst 27486 27487 183 27493 27495
mp 27483 27484 27496
intro 27497
mp 27469 27481 27498
intro 27499
mp 27472 27473 27500
intro 27501
mp 27458 2909 27502
intro 27503
+ 264 0
= 27505 276
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
imp 4547 27510
imp 27511 89
spec 27456 0 2909
spec 475 127 2909
mp 4547 2909 27514
* 276 208
+ 27516 0
= 27517 183
spec 27507 208 2909
* 253 6
+ 27520 0
= 27521 1
+ 281 276
+ 261 253
= 27524 1
+ 64 1
+ 64 183
= 27526 27527
= 1 253
subst 8784 6 276 2909 8786
refl 276
law 27531
subst 27529 276 6 27530 27532
+ 58 6
refl 27534
law 27535
subst 27528 6 276 27533 27536
subst 27525 27482 183 27496 27537
mulS 276 1
law 27539
add0 27516
law 27541
subst 27522 27516 27523 27540 27542
subst 27522 27523 183 27538 27543
mp 27518 27519 27544
intro 27545
mp 27509 27515 27546
intro 27547
mp 27512 27513 27548
intro 27549
mp 27458 2909 27550
intro 27551
mp 27460 27504 27552
intro 27553
dne 27554
mp 27458 2909 27555
intro 27556
gen 27557
mp 479 27447 27558
intro 27559
dne 27560
intro 27561
mp 293 2909 2909
intro 27563
intro 27564
mp 482 2909 27565
intro 27566
dne 27567
mp 293 27562 27568
mp 27441 2909 27569
intro 27570
gen 27571
mp 485 2909 27572
intro 27573
dne 27574
intro 27575
gen 27576
mp 27391 27430 27577
gen 27578
mp 488 27379 27579
intro 27580
gen 17005
mp 476 27581 27582
intro 27583
= 254 7802
imp 27585 89
all 27586
imp 27587 89
+ 19370 142
= 127 27589
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
imp 27588 27594
imp 27595 89
imp 19378 6179
imp 27596 27597
= 184 2934
imp 27599 89
all 27600
imp 27601 89
+ 19334 17
= 142 27603
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
imp 27602 27608
imp 27609 89
= 7 2934
imp 27611 89
all 27612
imp 27613 89
+ 19334 5
= 142 27615
imp 27616 89
all 27617
imp 27618 89
imp 27619 89
imp 27614 27620
imp 27621 89
imp 27622 119
imp 27610 27623
all 27624
= 500 344
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
imp 342 27630
imp 27631 89
= 500 356
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
imp 355 27637
imp 27638 89
imp 27639 119
imp 27632 27640
all 27641
all 27642
all 27643
spec 369 5 2909
spec 27644 1 27645
spec 367 0 27646
spec 27625 17 27647
spec 27598 0 27648
mp 456 27649 2909
mp 386 27650 2909
intro 27651
mp 456 2909 2909
intro 27653
intro 27654
mp 458 2909 27655
intro 27656
dne 27657
mp 456 27652 27658
intro 27659
mp 443 2909 2909
intro 27661
intro 27662
mp 458 2909 27663
intro 27664
dne 27665
mp 443 27660 27666
intro 27667
mp 459 2909 2909
intro 27669
intro 27670
mp 461 2909 27671
intro 27672
dne 27673
mp 459 27668 27674
intro 27675
mp 461 2909 20102
intro 27677
dne 27678
mp 386 27676 27679
intro 27680
mp 462 27681 2909
mp 1221 2909 27682
intro 27683
gen 27684
mp 464 2909 27685
intro 27686
dne 27687
mp 1241 2909 27688
intro 27689
gen 27690
mp 467 2909 27691
intro 27692
dne 27693
intro 27694
gen 27695
gen 27696
mp 471 27584 27697
intro 27698
+ 851 17
= 27700 255
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
imp 342 27705
imp 27706 89
+ 21865 127
= 27708 500
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
imp 21701 27713
imp 27714 89
= 7 9812
imp 27716 89
all 27717
imp 27718 89
+ 21865 5
= 27720 500
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
imp 27719 27725
imp 27726 89
imp 27727 1454
imp 27715 27728
+ 21877 17
= 27730 391
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
imp 21116 27735
imp 27736 89
= 7 21112
imp 27738 89
all 27739
imp 27740 89
+ 21877 5
= 27742 391
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
imp 27741 27747
imp 27748 89
imp 27749 119
imp 27737 27750
all 27751
= 282 506
imp 27753 89
all 27754
imp 27755 89
imp 27756 89
imp 280 27757
imp 27758 89
= 294 506
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
imp 293 27764
imp 27765 89
imp 27766 119
imp 27759 27767
all 27768
all 27769
spec 306 142 2909
spec 27770 308 27771
spec 27752 5 27772
spec 27729 1 27773
+ 21090 5
= 500 27775
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
imp 27719 27780
imp 27781 89
imp 27782 27727
+ 21899 5
= 27784 391
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 894 27789
imp 27790 89
imp 903 27791
all 27792
= 506 315
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
imp 313 27798
imp 27799 89
= 324 506
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
imp 313 27805
imp 27806 89
imp 27800 27807
all 27808
all 27809
spec 335 142 2909
spec 27810 127 27811
spec 27793 17 27812
spec 27783 5 27813
mp 351 27814 2909
mp 27707 27774 27815
spec 27783 1 27813
mp 363 27817 2909
mp 27290 27816 27818
intro 27819
intro 27820
gen 27821
gen 27822
gen 27823
gen 27824
gen 27825
mp 370 27699 27826
intro 27827
mp 321 2909 27340
intro 27829
dne 27830
mp 313 2909 27831
spec 27702 1 2909
= 27352 1
subst 27834 315 142 21645 27359
mp 325 27833 27835
intro 27836
mp 27704 2909 27837
intro 27838
gen 27839
mp 318 21638 27840
intro 27841
dne 27842
mp 328 27832 27843
intro 27844
intro 27845
gen 27846
gen 27847
gen 27848
gen 27849
mp 336 27828 27850
intro 27851
imp 266 89
all 27853
= 262 27488
= 6410 5850
= 142 127
imp 27856 27857
spec 16827 17 16828
spec 27858 261 27859
+ 6966 142
= 27861 1
= 500 1
+ 24714 127
+ 6966 127
= 27864 27865
= 444 256
imp 27867 89
all 27868
imp 27869 89
= 254 501
imp 27871 89
all 27872
imp 27873 89
+ 572 127
= 27875 500
+ 24714 142
= 27877 500
imp 27878 219
imp 27876 27879
imp 27874 27880
= 3010 1115
imp 27882 89
all 27883
imp 27884 89
+ 1849 142
= 27886 391
* 501 1
+ 27888 255
= 27889 391
imp 27890 219
imp 27887 27891
imp 27885 27892
all 27893
= 5078 1934
imp 27895 89
all 27896
imp 27897 89
+ 3268 255
= 27899 506
* 1115 1
+ 27901 17
= 27902 506
imp 27903 219
imp 27900 27904
imp 27898 27905
all 27906
all 27907
= 254 10587
imp 27909 89
all 27910
imp 27911 89
+ 8939 127
= 27913 555
* 1934 1
+ 27915 17
= 27916 555
imp 27917 219
imp 27914 27918
imp 27912 27919
all 27920
all 27921
all 27922
all 16758
spec 274 255 2909
spec 27924 142 27925
spec 27923 17 27926
spec 27908 127 27927
spec 27894 1 27928
spec 27881 5 27929
mp 27870 27930 2909
mp 266 27931 2909
mp 263 27932 2909
mp 123 5812 27933
= 3010 501
imp 27935 89
all 27936
imp 27937 89
= 27861 500
= 27864 500
imp 27940 727
imp 27939 27941
imp 27938 27942
= 5078 1115
imp 27944 89
all 27945
imp 27946 89
+ 1849 255
= 27948 391
+ 27888 142
= 27950 391
imp 27951 219
imp 27949 27952
imp 27947 27953
all 27954
= 8220 1934
imp 27956 89
all 27957
imp 27958 89
+ 3268 500
= 27960 506
imp 27961 27904
imp 27959 27962
all 27963
all 27964
spec 27923 127 27926
spec 27965 17 27966
spec 27955 5 27967
spec 27943 1 27968
mp 260 27969 2909
mp 263 27970 2909
mp 266 27971 2909
mp 219 27934 27972
subst 1242 5 1 27973 3601
subst 1153 1 5 27974 3572
refl 27488
law 27976
subst 27866 5 1 27975 27977
= 1 27875
refl 265
law 27980
subst 27979 265 255 2909 27981
subst 27863 265 27488 27978 27982
subst 27862 255 27488 27983 2909
mp 27855 27860 27984
mp 5043 2909 27985
intro 27986
gen 27987
mp 27854 2909 27988
intro 27989
dne 27990
mp 37 2909 27991
intro 27992
gen 27993
mp 285 2909 27994
intro 27995
dne 27996
intro 27997
mp 298 2909 2909
intro 27999
intro 28000
mp 300 2909 28001
intro 28002
dne 28003
mp 298 27998 28004
intro 28005
mp 300 2909 27565
intro 28007
dne 28008
mp 293 28006 28009
intro 28010
mp 301 28011 2909
intro 28012
mp 286 2909 2909
intro 28014
intro 28015
mp 288 2909 28016
intro 28017
dne 28018
mp 286 28013 28019
intro 28020
intro 18684
intro 28022
mp 288 2909 28023
intro 28024
dne 28025
mp 280 28021 28026
intro 28027
mp 289 28028 2909
intro 28029
intro 28030
gen 28031
gen 28032
gen 28033
gen 28034
mp 307 27852 28035
intro 28036
s 27861
+ 28038 1
= 28039 27861
imp 28040 89
all 28041
imp 28042 89
spec 196 262 2909
+ 27875 1
= 28045 27861
imp 28046 89
all 28047
imp 28048 89
= 28039 27875
imp 28050 89
all 28051
imp 28052 89
+ 27142 255
s 28054
+ 28055 1
+ 6979 142
= 28056 28057
imp 28058 89
all 28059
imp 28060 89
+ 28057 1
= 28062 5
imp 28063 89
all 28064
imp 28065 89
= 28056 5
imp 28067 89
all 28068
imp 28069 89
imp 28066 28070
imp 28061 28071
* 1115 142
+ 28073 500
s 28074
+ 28075 1
= 28076 17
imp 28077 89
all 28078
imp 28079 89
= 28076 5
imp 28081 89
all 28082
imp 28083 89
imp 123 28084
imp 28080 28085
all 28086
s 262
spec 140 28088 2909
spec 28087 265 28089
spec 28072 262 28090
+ 6966 256
+ 28092 1
= 28093 27875
imp 28094 89
all 28095
imp 28096 89
= 28039 28092
imp 28098 89
all 28099
imp 28100 89
+ 27142 501
= 28056 28102
imp 28103 89
all 28104
imp 28105 89
+ 28102 1
= 28107 5
imp 28108 89
all 28109
imp 28110 89
imp 28111 28070
imp 28106 28112
spec 28087 27524 28089
spec 28113 265 28114
+ 6966 253
+ 28116 1
= 28117 28092
imp 28118 89
all 28119
imp 28120 89
= 28039 28116
imp 28122 89
all 28123
imp 28124 89
+ 27142 256
= 28056 28126
imp 28127 89
all 28128
imp 28129 89
+ 28126 1
= 28131 5
imp 28132 89
all 28133
imp 28134 89
imp 28135 28070
imp 28130 28136
+ 261 276
spec 28087 28138 28089
spec 28137 27524 28139
= 28088 28138
= 28038 1
imp 28142 28070
spec 125 28088 2909
spec 28143 28138 28144
= 1 28116
addS 261 127
law 28147
refl 28138
law 28149
subst 28146 28138 28088 28148 28150
mp 28141 28145 28151
mp 28125 28140 28152
= 6967 6966
imp 28154 89
all 28155
imp 28156 89
+ 27142 1
= 28158 27142
imp 28159 89
all 28160
imp 28161 89
+ 27142 5
= 28131 28163
imp 28164 89
all 28165
imp 28166 89
imp 6906 28167
imp 28162 28168
+ 28073 1
= 28170 28073
imp 28171 89
all 28172
imp 28173 89
+ 28073 17
+ 28175 1
+ 28073 5
= 28176 28177
imp 28178 89
all 28179
imp 28180 89
imp 123 28181
imp 28174 28182
all 28183
+ 19954 1
= 28185 127
imp 28186 89
all 28187
imp 28188 89
+ 19954 17
+ 28190 1
= 28191 150
imp 28192 89
all 28193
imp 28194 89
imp 123 28195
imp 28189 28196
all 28197
all 28198
spec 159 261 2909
spec 28199 261 28200
spec 28184 276 28201
spec 28169 253 28202
spec 107 261 2909
mp 28157 28203 28204
mp 260 28205 2909
mp 28121 28153 28206
mp 28101 28115 28207
+ 572 1
= 28209 27875
imp 28210 89
all 28211
imp 28212 89
= 28093 572
imp 28214 89
all 28215
imp 28216 89
= 28107 6979
imp 28218 89
all 28219
imp 28220 89
= 6980 5
imp 28222 89
all 28223
imp 28224 89
imp 28225 28111
imp 28221 28226
+ 28073 1115
+ 28228 1
= 28229 17
imp 28230 89
all 28231
imp 28232 89
= 28229 5
imp 28234 89
all 28235
imp 28236 89
imp 123 28237
imp 28233 28238
all 28239
spec 140 27524 2909
spec 28240 264 28241
spec 28227 265 28242
* 256 183
+ 28244 1
= 28245 572
imp 28246 89
all 28247
imp 28248 89
= 28093 28244
imp 28250 89
all 28251
imp 28252 89
* 501 276
= 28107 28254
imp 28255 89
all 28256
imp 28257 89
+ 28254 1
= 28259 5
imp 28260 89
all 28261
imp 28262 89
imp 28263 28111
imp 28258 28264
spec 28240 27520 28241
spec 28265 264 28266
= 27524 27520
= 28092 1
imp 28269 28111
spec 125 27524 2909
spec 28270 27520 28271
= 1 28244
mulS 253 5
law 28274
refl 27520
law 28276
subst 28273 27520 27524 28275 28277
mp 28268 28272 28278
mp 28253 28267 28279
= 28259 1849
imp 28281 89
all 28282
imp 28283 89
imp 4016 28284
imp 27141 28285
= 8220 1115
imp 28287 89
all 28288
imp 28289 89
= 8226 3268
imp 28291 89
all 28292
imp 28293 89
imp 123 28294
imp 28290 28295
all 28296
= 19854 127
imp 28298 89
all 28299
imp 28300 89
* 1934 17
+ 28302 1
= 28303 163
imp 28304 89
all 28305
imp 28306 89
imp 123 28307
imp 28301 28308
all 28309
all 28310
spec 172 253 2909
spec 28311 253 28312
spec 28297 6 28313
spec 28286 1 28314
mp 27137 28315 27180
mp 201 28316 2909
mp 28249 28280 28317
mp 28217 28243 28318
= 265 265
spec 28211 17 2909
mp 28320 28321 27981
intro 28322
mp 28213 28319 28323
mp 28097 28208 28324
mp 28053 28091 28325
= 265 262
= 27875 1
imp 28328 28066
spec 125 265 2909
spec 28329 262 28330
= 1 27861
refl 262
law 28333
subst 28332 262 255 2909 28334
subst 28328 255 262 28335 2909
mp 28327 28331 28336
mp 28049 28326 28337
mp 28043 28044 28338
intro 28339
mp 201 28340 4046
intro 28341
dne 28342
intro 28343
intro 28344
intro 28345
gen 28346
gen 28347
gen 28348
gen 28349
gen 28350
gen 28351
mp 275 28037 28352
intro 28353
mp 219 7607 18398
spec 26124 1 26125
subst 1153 1 5 2909 3572
mp 119 28356 28357
mp 123 2909 28358
intro 28359
mp 2506 28355 28360
intro 28361
gen 28362
gen 28363
mp 252 28354 28364
intro 28365
= 236 235
= 235 15708
imp 28368 16070
imp 7267 28369
= 15708 236
imp 28371 1453
imp 5992 28372
all 28373
spec 241 5 2909
spec 28374 17 28375
spec 28370 1 28376
mp 779 28377 7307
= 1 11675
refl 235
law 28380
subst 28379 235 236 2909 28381
mp 28367 28378 28382
subst 1242 5 17 28383 3601
mp 37 2909 28384
intro 28385
= 15708 235
imp 28387 5043
imp 147 28388
* 142 208
= 28390 236
imp 28391 5120
imp 13321 28392
all 28393
spec 241 17 2909
spec 28394 5 28395
spec 28389 1 28396
mp 132 28397 2909
mp 237 28398 2909
mp 37 2909 28399
intro 28400
mp 7302 28386 28401
intro 28402
dne 28403
intro 28404
gen 28405
gen 28406
gen 28407
mp 245 28366 28408
intro 28409
= 8531 0
= 142 143
= 1 6314
refl 5738
law 28414
subst 28413 5738 127 5740 28415
subst 28412 0 1 6187 28416
subst 5072 128 17 2909 28417
intro 28418
= 27526 0
= 11773 0
imp 28421 206
spec 233 64 2909
spec 28422 1 28423
+ 7140 5
= 28425 1
= 1 25976
mulS 1 5
law 28428
refl 8531
law 28430
subst 28427 8531 27526 28429 28431
subst 28426 8531 0 2909 28432
mp 28420 28424 28433
mp 206 28419 28434
intro 28435
+ 11675 8531
+ 11675 0
= 28437 28438
+ 1 25976
= 28440 5013
= 25976 0
imp 28441 28442
+ 1 25981
= 28444 13
= 25981 5
imp 28445 28446
all 28447
spec 46 8531 2909
spec 28448 0 28449
spec 28443 11675 28450
* 142 183
+ 28452 25976
= 28453 1
* 128 6
* 6061 183
= 28456 1
* 17 6
* 127 183
= 28459 1
+ 28452 0
= 1 28461
add0 11675
law 28463
refl 28438
law 28465
subst 28462 28438 11675 28464 28466
= 1 28452
refl 11675
law 28469
subst 28468 11675 28458 2909 28470
subst 28460 11675 28438 28467 28471
= 28456 3862
refl 28455
law 28474
subst 28473 128 17 2909 28475
subst 28457 28458 28438 28472 28476
+ 7986 127
+ 64 28478
+ 1 28479
= 1 28456
* 5850 3736
* 5813 3738
= 28483 1
+ 11692 28478
+ 11694 1
= 28486 11774
spec 22 64 11072
spec 28487 28478 28488
* 127 3736
+ 11717 28490
* 142 3738
+ 11719 28492
= 28493 1
+ 11692 28490
+ 11694 28492
= 28496 28486
= 28492 1
spec 6411 7986 6412
+ 23029 163
+ 15313 161
= 28501 1
+ 127 163
+ 142 161
= 28504 143
refl 28503
law 28506
subst 28505 163 7986 8000 28507
= 28501 8150
spec 53 127 2909
refl 28500
law 28511
subst 28509 23029 127 28510 28512
subst 28502 28503 9840 28508 28513
* 142 371
+ 15313 1344
= 28515 28516
spec 24873 51 24874
spec 28517 5 28518
subst 28498 28500 9840 28514 28519
subst 28498 9840 28478 28499 28520
refl 28495
law 28522
subst 28497 28490 28478 28521 28523
+ 1 28492
= 28493 28525
refl 28491
law 28527
subst 28526 11717 11692 11733 28528
subst 28494 28495 28485 28524 28529
* 5813 1
+ 59 1344
= 28531 28532
spec 79 127 22345
spec 28533 3736 28534
subst 28484 28491 28485 28530 28535
subst 28484 28485 28480 28489 28536
* 5850 6
* 5813 183
= 28539 28531
refl 28538
law 28541
subst 28540 6 3736 3858 28542
subst 28473 128 5850 11034 28475
subst 28457 28538 28482 28543 28544
subst 28457 28482 28480 28537 28545
subst 28481 28455 28480 28546 28475
+ 28478 11692
+ 1570 142
+ 28549 11694
= 28550 1
+ 64 127
+ 1 28552
+ 7986 28553
+ 7140 142
+ 5 28555
+ 1570 28556
= 28557 1
+ 7986 28552
+ 1 28559
+ 1570 28555
+ 5 28561
= 28562 8
+ 1570 11773
+ 7140 7991
= 28564 28565
spec 12740 64 12741
spec 28566 127 28567
refl 28560
law 28569
subst 28563 28559 28479 28568 28570
spec 12740 1 12741
spec 24103 28552 28572
subst 28558 28560 28480 28571 28573
+ 127 11692
+ 7986 28575
+ 142 11694
+ 1570 28577
= 28578 7991
= 28577 1
+ 127 64
+ 1 28581
+ 142 7140
+ 5 28583
= 28584 8
spec 6411 64 6412
refl 28582
law 28587
subst 28585 28581 28552 28586 28588
spec 6400 64 22652
subst 28580 28582 28553 28589 28590
refl 28576
law 28592
subst 28579 28575 28553 28591 28593
+ 28549 1
+ 1570 143
= 28595 28596
+ 2234 5
+ 28598 1
= 28599 12736
all 28600
spec 23 7986 2909
spec 28601 127 28602
spec 28597 11692 28603
subst 28551 28576 28554 28594 28604
subst 28551 28554 28480 28574 28605
+ 28478 8531
+ 28549 25976
= 28608 28595
= 25976 1
= 25976 59
subst 28611 6 3736 3858 28431
subst 28610 11717 11692 11733 28612
refl 28607
law 28614
subst 28609 8531 11692 28613 28615
= 28453 28440
= 28452 1
= 28452 1344
subst 28619 6 3736 3858 28470
subst 28618 28490 28478 28521 28620
refl 28437
law 28622
subst 28617 11675 28478 28621 28623
subst 28454 28607 28548 28616 28624
subst 28454 28548 28480 28606 28625
subst 28454 28480 28455 28547 28626
subst 28454 28455 28438 28477 28627
mp 28439 28451 28628
mp 28411 28436 28629
mp 5043 2909 28630
intro 28631
gen 28632
mp 131 2909 28633
intro 28634
dne 28635
intro 28636
intro 28637
gen 28638
gen 28639
gen 28640
mp 242 28410 28641
intro 28642
= 14862 0
= 208 0
imp 28644 28645
imp 232 28646
all 28647
= 5013 0
imp 28649 4949
ind 232
mp 28650 28651 5000
= 9 0
nz 8
law 28654
addS 5 1
law 28656
subst 14864 14862 9 28657 14868
subst 14861 14862 0 2909 28658
mp 28653 28655 28659
intro 28660
dne 28661
intro 28662
intro 28663
gen 28664
mp 28648 28652 28665
gen 28666
mp 234 28643 28667
intro 28668
spec 5844 1 5845
spec 5902 5 28670
spec 19743 1 19744
mp 123 28672 2909
mp 202 28673 2909
mp 201 28671 28674
mp 219 28675 2909
mp 5927 5928 28676
intro 28677
dne 28678
intro 28679
intro 28680
gen 28681
gen 28682
mp 230 28669 28683
intro 28684
mp 207 25892 2909
spec 2477 1 2909
+ 253 5
= 28688 1
= 1 148
refl 150
law 28691
subst 28690 150 17 2909 28692
subst 1222 17 150 28693 7163
= 28688 143
+ 8136 1
+ 8138 5
= 28697 1
+ 8138 1
= 28699 11039
spec 3767 127 3768
spec 28700 1 28701
subst 28698 10784 11026 11037 28702
= 28688 13
refl 444
law 28705
subst 28704 276 8136 8181 28706
subst 28689 28696 11026 28703 28707
subst 28689 11026 11023 11054 28708
subst 28695 208 5 18637 28709
subst 28689 150 17 28694 28710
mp 4415 28687 28711
intro 28712
mp 2479 2909 28713
intro 28714
gen 28715
mp 211 28686 28716
intro 28717
dne 28718
mp 4418 2909 28719
intro 28720
= 127 128
subst 28722 0 1 6187 6193
subst 6179 25 5 2909 28723
mp 37 2909 28724
intro 28725
dne 28726
mp 4418 2909 28727
intro 28728
mp 207 28721 28729
intro 28730
dne 28731
mp 4418 2909 28732
intro 28733
gen 28734
mp 122 2909 28735
intro 28736
dne 28737
intro 28738
intro 28739
gen 28740
gen 28741
mp 226 28685 28742
intro 28743
= 8 183
imp 28745 89
all 28746
imp 28747 89
imp 2400 28748
all 28749
imp 221 28750
all 28751
imp 112 89
imp 28753 1194
all 28754
ind 221
mp 112 2909 6655
intro 28757
dne 28758
intro 28759
gen 28760
mp 28755 28756 28761
spec 189 17 13278
spec 7304 1 2909
imp 936 16694
spec 190 17 2909
spec 28765 1 28766
mp 136 28767 2909
subst 4551 208 5 18637 28768
mp 4418 2909 28769
intro 28770
mp 735 28764 28771
mp 727 28763 28772
subst 25964 208 5 18637 28773
mp 15952 2909 28774
intro 28775
gen 28776
mp 211 28686 28777
intro 28778
dne 28779
mp 28748 2909 28780
intro 28781
spec 112 6 2909
subst 8400 0 1 6187 28783
mp 28748 2909 28784
intro 28785
mp 207 28782 28786
intro 28787
dne 28788
intro 28789
gen 28790
intro 28791
gen 28792
mp 28752 28762 28793
mp 222 28744 28794
intro 28795
imp 28645 89
= 6 208
imp 28798 89
all 28799
imp 28800 89
imp 28797 28801
imp 213 28802
all 28803
imp 4949 89
= 0 208
imp 28806 89
all 28807
imp 28808 89
imp 28805 28809
ind 213
mp 4949 2909 4999
intro 28812
dne 28813
intro 28814
mp 28810 28811 28815
= 208 208
spec 28799 1 2909
refl 208
law 28819
mp 28817 28818 28820
intro 28821
intro 28822
intro 28823
gen 28824
mp 28804 28816 28825
mp 214 28796 28826
intro 28827
mp 201 28671 2909
spec 125 1 2909
spec 124 5 28830
mp 1153 28831 5709
mp 219 28829 28832
mp 5927 5928 28833
intro 28834
intro 28835
gen 28836
gen 28837
mp 205 28828 28838
intro 28839
nz 1
law 28841
= 14862 3842
= 11826 5013
imp 28844 13188
+ 1 183
= 28846 13
= 183 5
imp 28847 28848
all 28849
spec 46 208 2909
spec 28850 0 28851
spec 28845 5 28852
subst 24581 5 3842 6285 2909
subst 14865 11762 7 24591 14870
subst 14865 7 3842 28854 28855
mp 28843 28853 28856
mp 28645 28842 28857
mp 89 2909 28858
intro 28859
gen 28860
mp 194 2909 28861
intro 28862
dne 28863
intro 28864
gen 28865
mp 197 28840 28866
intro 28867
spec 7075 1 2909
+ 276 5
= 28870 208
subst 1242 5 25 6165 3601
= 28870 1
+ 51 42
s 25
s 150
= 1 28876
= 28876 1
+ 42 51
+ 2691 51
= 28880 1
+ 1 3738
spec 11060 17 11062
+ 1 3839
+ 5 8164
= 28885 8
refl 28884
law 28887
subst 28886 3839 3738 10760 28888
= 5929 3753
spec 22 17 11072
spec 28890 51 28891
subst 28881 28884 28882 28889 28892
subst 28881 28882 28874 28883 28893
s 42
= 1 28880
+ 42 0
s 28897
+ 2691 0
s 28899
= 28900 208
add0 42
law 28902
refl 28898
law 28904
subst 28901 28897 42 28903 28905
addS 42 0
law 28907
subst 28881 28898 28895 28906 28908
refl 28879
law 28910
subst 28896 28879 28895 28909 28911
= 28876 208
refl 28875
law 28914
subst 28913 25 42 5853 28915
subst 28878 28895 28879 28912 28916
subst 28878 28879 28874 28894 28917
subst 28877 28875 28874 28918 28915
+ 8136 5
= 28920 1
+ 51 150
= 28922 371
refl 3750
law 28924
subst 28923 25 42 5853 28925
= 28696 10784
spec 3767 17 3768
spec 28927 1 28928
subst 28921 3750 28874 28926 28929
= 28870 13
refl 184
law 28932
subst 28931 183 3738 10773 28933
subst 28873 3762 28874 28930 28934
subst 28873 28874 28875 28919 28935
subst 28871 25 5 28872 28936
mp 185 28869 28937
intro 28938
mp 7077 2909 28939
intro 28940
gen 28941
mp 122 2909 28942
intro 28943
dne 28944
intro 28945
gen 28946
gen 28947
mp 191 28868 28948
intro 28949
spec 145 1 2909
+ 128 5
= 28952 18
= 6419 128
= 6061 127
imp 28954 28955
= 6073 8
= 6072 5
imp 28957 28958
all 28959
spec 40 128 2909
spec 28960 17 28961
spec 28956 5 28962
+ 6061 17
= 28964 1
+ 1 2691
+ 148 5
= 1 28967
= 28967 1
+ 2644 5
= 28970 1
+ 5 5850
spec 32 127 11709
+ 17 6061
= 28974 25
refl 3753
law 28976
subst 28975 128 5850 11034 28977
+ 17 143
= 5938 28979
spec 3907 127 3908
spec 28980 1 28981
subst 28971 3753 28972 28978 28982
subst 28971 28972 28966 28973 28983
= 28967 13
refl 174
law 28986
subst 28985 150 2691 18022 28987
subst 28969 5929 28966 28984 28988
subst 28968 174 28966 28989 28987
+ 5850 5
+ 5813 17
= 28992 1
+ 1 150
+ 5 148
= 28995 8
refl 28994
law 28997
subst 28996 150 2691 18022 28998
spec 11071 5 11073
subst 28993 28994 28966 28999 29000
= 28964 42
refl 28952
law 29003
subst 29002 128 5850 11034 29004
subst 28965 28991 28966 29001 29005
subst 28965 28966 174 28990 29006
subst 28965 174 18 2909 29007
mp 28953 28963 29008
mp 129 28951 29009
intro 29010
mp 147 2909 29011
intro 29012
gen 29013
mp 177 2909 29014
intro 29015
dne 29016
intro 29017
gen 29018
gen 29019
gen 29020
mp 182 28950 29021
intro 29022
= 8078 161
imp 29024 89
all 29025
imp 29026 89
= 8090 7918
imp 29028 89
all 29029
imp 29030 89
+ 7986 1344
+ 7918 29032
= 29033 161
spec 29029 29032 2909
+ 1570 64
+ 7937 29036
= 29037 8781
= 1 6086
refl 856
law 29040
subst 29039 856 142 2909 29041
subst 3525 142 856 29042 8789
* 6086 5
+ 1570 29044
+ 7937 29045
* 6086 1
= 29046 29047
= 1 6061
subst 29049 128 17 2909 10863
subst 1222 17 128 29050 7163
= 29046 1
+ 7986 2234
+ 6383 29053
+ 64 29054
* 856 128
* 6086 6061
= 1 29057
= 29057 1
* 5820 5850
+ 17 500
* 29061 5813
= 29062 1
+ 64 7986
+ 6383 2234
+ 29064 29065
+ 7140 1570
+ 6389 9876
+ 29067 29068
= 29069 1
+ 7986 29065
+ 64 29071
+ 1570 29068
+ 7140 29073
= 29074 11773
+ 1570 6394
+ 6389 7991
= 29076 29077
spec 12740 6383 12741
spec 29078 2234 29079
refl 29072
law 29081
subst 29075 29071 29054 29080 29082
+ 29067 1
= 29084 28565
spec 11814 7986 11815
spec 29085 29065 29086
subst 29070 29072 29055 29083 29087
* 5 5850
* 255 5850
+ 29089 29090
* 17 5813
* 500 5813
+ 29092 29093
= 29094 1
+ 29064 29090
+ 29067 29093
= 29097 29084
= 29093 1
+ 1311 7918
+ 2766 7937
= 29101 1
+ 6383 7918
+ 6389 7937
= 29104 6394
spec 6429 127 6430
refl 29103
law 29107
subst 29105 7918 2234 29106 29108
+ 1 7937
= 29101 29110
refl 29100
law 29112
subst 29111 1311 6383 6431 29113
subst 29102 29103 29065 29109 29114
spec 18447 1 18448
spec 11297 127 29116
subst 29099 29100 29065 29115 29117
refl 29096
law 29119
subst 29098 29090 29065 29118 29120
+ 1 29093
= 29094 29122
= 29092 1
+ 59 7986
+ 69 1570
= 29126 7992
refl 29125
law 29128
subst 29127 59 64 7145 29129
spec 22289 1 22290
spec 72 127 29131
subst 29124 29125 29064 29130 29132
refl 29091
law 29134
subst 29123 29089 29064 29133 29135
subst 29095 29096 29066 29121 29136
* 29061 1
+ 70 2768
= 29138 29139
* 150 1
+ 701 59
= 29141 29142
all 29143
spec 80 5 2909
spec 29144 255 29145
spec 29140 5850 29146
subst 29063 29091 29066 29137 29147
subst 29063 29066 29055 29088 29148
* 5820 128
* 29061 6061
= 29151 29138
refl 29150
law 29153
subst 29152 128 5850 11034 29154
* 1 6061
= 29057 29156
spec 17804 5 17805
refl 29056
law 29159
subst 29157 856 5820 29158 29160
subst 29059 29150 29060 29155 29161
subst 29059 29060 29055 29149 29162
subst 29058 29056 29055 29163 29160
+ 6383 7986
+ 64 29165
+ 2234 29166
+ 6389 1570
+ 7140 29168
+ 9876 29169
= 29170 1
+ 2234 29165
+ 64 29172
+ 9876 29168
+ 7140 29174
= 29175 11773
= 29174 1
+ 2234 7986
+ 6383 29178
+ 9876 1570
+ 6389 29180
= 29181 6394
+ 9876 1
+ 1 9876
= 29183 29184
spec 15 2234 2909
spec 29185 7986 29186
refl 29179
law 29188
subst 29182 29178 29053 29187 29189
+ 9876 6394
+ 6389 29183
= 29191 29192
+ 2223 8
+ 2223 1
+ 5 29195
= 29194 29196
all 29197
spec 34 2234 2909
spec 29198 6383 29199
spec 29193 7986 29200
subst 29177 29179 29054 29190 29201
refl 29173
law 29203
subst 29176 29172 29054 29202 29204
+ 9876 11773
+ 7140 29183
= 29206 29207
spec 29198 64 29199
spec 29208 29165 29209
subst 29171 29173 29055 29205 29210
* 856 1
+ 7986 29212
+ 2234 29213
+ 9876 29045
= 29215 29183
= 29045 1
+ 64 6383
+ 7986 29218
+ 7140 6389
+ 1570 29220
= 29221 1
+ 7986 6383
+ 64 29223
+ 1570 6389
+ 7140 29225
= 29226 11773
spec 7993 6383 7994
refl 29224
law 29229
subst 29227 29223 29165 29228 29230
spec 28566 6383 28567
subst 29222 29224 29166 29231 29232
= 29045 7991
= 29044 1
* 5820 1
* 29061 5
= 29237 1
+ 59 1311
+ 69 2766
= 29240 1
+ 64 1311
+ 7140 2766
= 29243 11773
refl 29242
law 29245
subst 29244 1311 6383 6431 29246
= 29240 18418
refl 29239
law 29249
subst 29248 59 64 7145 29250
subst 29241 29242 29218 29247 29251
spec 29140 1 29146
subst 29238 29239 29218 29252 29253
= 29044 64
refl 29212
law 29256
subst 29255 856 5820 29158 29257
subst 29235 29236 29218 29254 29258
refl 29213
law 29260
subst 29234 29212 29218 29259 29261
subst 29217 29219 29166 29233 29262
refl 29214
law 29264
subst 29216 29213 29166 29263 29265
+ 1 29045
= 29046 29267
+ 7918 29213
refl 29269
law 29270
subst 29268 7918 2234 29106 29271
subst 29052 29214 29167 29266 29272
subst 29052 29167 29055 29211 29273
subst 29052 29055 29056 29164 29274
subst 29048 128 17 29051 29275
subst 29038 856 142 29043 29276
mp 29034 29035 29277
intro 29278
mp 29031 2909 29279
intro 29280
gen 29281
mp 131 2909 29282
intro 29283
dne 29284
mp 29027 2909 29285
intro 29286
gen 29287
mp 146 2909 29288
intro 29289
dne 29290
intro 29291
intro 29292
gen 29293
gen 29294
gen 29295
gen 29296
mp 173 29023 29297
intro 29298
+ 2185 1
= 29300 148
imp 29301 89
all 29302
imp 29303 89
+ 2188 1
= 29305 2185
imp 29306 89
all 29307
imp 29308 89
+ 2185 8
= 29310 148
spec 29307 8 2909
+ 2188 18
= 29313 5850
= 29313 6087
= 29313 1
+ 5 6347
+ 1 29317
+ 856 128
+ 6086 6061
= 1 29320
= 29320 1
+ 5820 5850
+ 29061 5813
= 29324 1
+ 1 6347
+ 5 29326
spec 32 6347 11709
+ 255 5850
+ 5 29329
+ 500 5813
+ 17 29331
= 29332 25
= 29331 1
+ 1 2185
+ 5 2188
= 29336 8
spec 17804 127 17805
refl 29335
law 29339
subst 29337 2185 6347 29338 29340
+ 391 8
+ 5 17932
= 29342 29343
all 29344
spec 34 255 2909
spec 29345 1 29346
spec 10752 127 29347
subst 29334 29335 29326 29341 29348
refl 29330
law 29350
subst 29333 29329 29326 29349 29351
+ 29061 1
+ 17 6081
= 29353 29354
spec 3907 255 3908
spec 29355 5850 29356
subst 29325 29330 29327 29352 29357
subst 29325 29327 29318 29328 29358
+ 5820 128
+ 29061 6061
= 29361 29353
refl 29360
law 29363
subst 29362 128 5850 11034 29364
+ 1 6061
= 29320 29366
refl 29319
law 29368
subst 29367 856 5820 29158 29369
subst 29322 29360 29323 29365 29370
subst 29322 29323 29318 29359 29371
subst 29321 29319 29318 29372 29369
+ 6347 13
+ 6357 5900
= 29375 1
+ 1 5820
+ 127 29377
+ 5 29061
+ 142 29379
= 29380 1
+ 127 5820
+ 1 29382
+ 142 29061
+ 5 29384
= 29385 8
+ 142 25
= 29387 28979
spec 11044 5 11045
spec 29388 255 29389
refl 29383
law 29391
subst 29386 29382 29317 29390 29392
spec 6400 5820 22652
subst 29381 29383 29318 29393 29394
+ 255 13
+ 127 29396
+ 500 5900
+ 142 29398
= 29399 143
= 29398 1
+ 1 856
+ 5 6086
= 29403 8
refl 29402
law 29405
subst 29404 856 5820 29158 29406
spec 10752 5 29347
subst 29401 29402 29377 29407 29408
refl 29397
law 29410
subst 29400 29396 29377 29409 29411
+ 6357 1
+ 142 6081
= 29413 29414
= 18203 11041
all 29416
spec 23 127 2909
spec 29417 255 29418
spec 29415 13 29419
subst 29376 29397 29378 29412 29420
subst 29376 29378 29318 29395 29421
+ 6347 8
+ 6357 18
= 29424 29413
refl 29423
law 29426
subst 29425 8 13 11799 29427
+ 1 18
= 29313 29429
refl 29310
law 29431
subst 29430 2185 6347 29338 29432
subst 29316 29423 29374 29428 29433
subst 29316 29374 29318 29422 29434
subst 29316 29318 29319 29373 29435
subst 29315 128 17 29051 29436
subst 29314 856 142 29043 29437
mp 29311 29312 29438
intro 29439
mp 29309 2909 29440
intro 29441
gen 29442
mp 131 2909 29443
intro 29444
dne 29445
mp 29304 2909 29446
intro 29447
gen 29448
mp 146 2909 29449
intro 29450
dne 29451
intro 29452
intro 29453
gen 29454
gen 29455
gen 29456
gen 29457
mp 160 29299 29458
intro 29459
= 6398 17
spec 7286 8 2909
+ 255 18
= 29463 1
= 29463 13
= 1 6072
subst 29466 6061 127 2909 20645
subst 2271 127 6061 29467 11679
+ 1 5813
+ 6072 5
= 1 29470
= 29470 1
+ 5950 5
= 29473 1
+ 5 6410
spec 32 142 11709
+ 17 856
= 29477 25
spec 6469 1 6470
refl 6399
law 29480
subst 29478 143 6410 29479 29481
+ 17 6056
= 5951 29483
spec 3907 142 3908
spec 29484 1 29485
subst 29474 6399 29475 29482 29486
subst 29474 29475 29469 29476 29487
= 29470 13
spec 6469 5 6470
refl 6419
law 29491
subst 29489 6061 5813 29490 29492
subst 29472 11070 29469 29488 29493
subst 29471 6419 29469 29494 29492
+ 142 13
+ 255 5900
= 29497 1
+ 5 6072
= 29499 8
refl 29366
law 29501
subst 29500 6061 5813 29490 29502
spec 10753 1 10754
spec 11043 5 29504
subst 29498 29366 29469 29503 29505
= 29463 6056
refl 6398
law 29508
subst 29507 8 13 11799 29509
subst 29464 29496 29469 29506 29510
subst 29464 29469 6419 29495 29511
subst 29465 6061 127 29468 29512
subst 29464 128 17 29051 29513
mp 29461 29462 29514
intro 29515
mp 7288 2909 29516
intro 29517
gen 29518
mp 131 2909 29519
intro 29520
dne 29521
mp 5992 2909 29522
intro 29523
gen 29524
mp 131 2909 29525
intro 29526
dne 29527
intro 29528
intro 29529
gen 29530
gen 29531
gen 29532
mp 141 29460 29533
intro 29534
= 3842 1
spec 121 0 2909
= 3844 1
subst 29538 5 1 2909 3848
mp 29536 29537 29539
intro 29540
intro 29541
gen 29542
gen 29543
mp 126 29535 29544
intro 29545
= 3941 208
spec 115 51 2909
subst 1151 208 371 7848 28820
subst 7827 371 208 29549 7825
mp 29547 29548 29550
intro 29551
gen 29552
mp 118 29546 29553
intro 29554
spec 110 1 2909
mp 3 29556 11544
intro 29557
gen 29558
mp 113 29555 29559
intro 29560
= 5013 1
spec 105 0 2909
mp 29562 29563 7831
intro 29564
gen 29565
mp 108 29561 29566
intro 29567
* 1 0
= 29569 0
spec 100 0 2909
mul0 1
law 29572
mp 29570 29571 29573
intro 29574
gen 29575
mp 103 29568 29576
intro 29577
spec 95 1 2909
mp 56 29579 2910
intro 29580
gen 29581
mp 98 29578 29582
intro 29583
spec 90 51 2909
mp 53 29585 8487
intro 29586
gen 29587
mp 93 29584 29588
intro 29589
* 69 208
* 17 236
= 29591 29592
imp 84 29593
all 29594
* 59 0
* 5 29569
= 29596 29597
ind 84
* 69 0
= 29600 1
= 5007 70
= 1 5003
refl 29569
law 29604
subst 29603 29569 0 29573 29605
subst 29602 0 29569 29606 11507
subst 4247 5003 29597 29607 11508
mul0 59
law 29609
subst 29601 0 29597 29608 29610
mp 29598 29599 29611
* 757 6
= 29613 1
+ 82 69
* 757 5
+ 29616 757
= 29617 1
+ 83 69
+ 25188 757
= 29620 1
+ 59 5
* 17 29622
+ 69 17
* 127 29624
= 29625 701
= 1 28458
mulS 5 1
law 29628
refl 236
law 29630
subst 29627 236 29622 29629 29631
refl 29623
law 29633
subst 29626 29622 236 29632 29634
= 1 29625
* 127 1207
+ 25188 701
= 29637 29638
spec 23039 59 23040
spec 29639 5 29640
subst 29636 29623 29619 29641 29634
subst 29621 29623 29592 29635 29642
= 29617 24398
refl 29615
law 29645
subst 29644 82 83 2909 29646
subst 29618 29619 29592 29643 29647
mulS 69 1
law 29649
subst 29614 29615 29592 29648 29650
intro 29651
gen 29652
mp 29595 29612 29653
gen 29654
gen 29655
mp 87 29590 29656
intro 29657
* 2134 5
= 29659 1
* 1 18
* 5 2134
= 29662 1
+ 3963 64
+ 7986 7140
= 29665 1
+ 70 64
+ 163 7140
= 29668 13299
spec 66 1 2909
spec 65 5 29670
refl 29667
law 29672
subst 29669 64 59 29671 29673
= 29665 9916
spec 65 17 29670
refl 29664
law 29677
subst 29675 3963 70 29676 29678
subst 29666 29667 77 29674 29679
* 5 128
+ 7986 59
= 29681 29682
spec 73 17 8494
spec 29683 5 29684
subst 29663 29664 77 29680 29685
* 2134 1
* 1 2134
= 29687 29688
spec 66 18 2909
spec 29689 1 29690
subst 29660 29661 77 29686 29691
gen 29692
gen 29693
gen 29694
mp 81 29658 29695
intro 29696
* 17 14862
+ 69 235
= 29698 29699
imp 72 29700
all 29701
* 5 5013
+ 59 5003
= 29703 29704
ind 72
* 17 3842
= 29707 1
= 69 1
+ 59 0
+ 69 0
= 29711 1207
refl 29710
law 29713
subst 29712 0 5003 11508 29714
= 1 29711
add0 59
law 29717
subst 29716 29710 59 29718 29714
subst 29709 29710 29704 29715 29719
= 29707 70
refl 29703
law 29722
subst 29721 5013 1 7831 29723
subst 29708 59 29704 29720 29724
mp 29705 29706 29725
* 127 14863
= 29727 1
* 17 9
* 127 14850
= 29730 1
+ 68 17
* 127 18
+ 29733 127
= 29734 1
+ 71 17
+ 757 163
+ 29737 127
= 29738 1
+ 70 17
+ 69 29740
+ 163 127
+ 757 29742
= 29743 1407
mulS 17 1
law 29745
subst 28379 235 29740 29746 28381
refl 29741
law 29748
subst 29744 29740 235 29747 29749
+ 29737 1
+ 757 13299
= 29751 29752
+ 16574 1
+ 1438 8
= 29754 29755
all 29756
spec 23 69 2909
spec 29757 70 29758
spec 29753 17 29759
subst 29739 29741 29699 29750 29760
= 29734 5850
refl 29732
law 29763
subst 29762 68 71 2909 29764
subst 29735 29736 29699 29761 29765
mulS 17 8
law 29767
subst 29731 29732 29699 29766 29768
= 29727 701
refl 29698
law 29771
subst 29770 14862 9 28657 29772
subst 29728 29729 29699 29769 29773
intro 29774
gen 29775
mp 29702 29726 29776
gen 29777
gen 29778
mp 75 29697 29779
intro 29780
= 236 9907
imp 65 29782
all 29783
= 29569 48
ind 65
= 5003 1
subst 29787 0 48 9803 29573
mp 29785 29786 29788
= 28458 1
= 29624 1
spec 62 1 2909
spec 61 5 29792
subst 9910 9907 9909 29793 9926
= 29624 42
refl 29622
law 29796
subst 29795 59 64 2909 29797
subst 29791 9909 9907 29794 29798
subst 29790 29622 9907 29799 29629
intro 29800
gen 29801
mp 29784 29789 29802
gen 29803
mp 67 29781 29804
intro 29805
* 6 208
+ 236 208
= 29807 29808
imp 61 29809
all 29810
+ 29569 0
= 27412 29812
ind 61
= 27416 1
= 1 5004
add0 29569
law 29817
refl 29812
law 29819
subst 29816 29812 29569 29818 29820
subst 4247 29569 29812 29821 29606
subst 29815 0 29812 29822 27420
mp 29813 29814 29823
* 183 6
= 29825 1
+ 16729 183
= 29827 1
+ 60 6
+ 69 5
+ 29830 183
= 29831 1
+ 60 5
s 29833
+ 29830 17
s 29835
= 29836 1
+ 29622 1
s 29838
+ 29624 5
s 29840
= 29841 1
+ 29622 208
+ 29624 6
= 29844 11826
refl 29843
law 29846
subst 29845 29622 236 29632 29847
= 1 29844
addS 29622 1
law 29850
subst 29849 29843 29839 29851 29847
subst 29842 29843 29808 29848 29852
= 29836 208
+ 29830 1
+ 1207 5
= 29855 29856
+ 839 1
+ 1407 5
= 29858 29859
all 29860
spec 29 59 2909
spec 29861 1 29862
spec 29857 5 29863
refl 29834
law 29865
subst 29854 29833 29838 29864 29866
subst 29837 29839 29808 29853 29867
addS 60 5
law 29869
subst 29832 29834 29808 29868 29870
= 29827 28846
subst 29872 58 60 2909 27536
subst 29828 29829 29808 29871 29873
mulS 6 1
law 29875
subst 29826 27534 29808 29874 29876
intro 29877
gen 29878
mp 29811 29824 29879
gen 29880
mp 63 29806 29881
intro 29882
* 51 208
= 29884 208
imp 56 29885
all 29886
= 26350 0
ind 56
mp 29888 29889 26428
* 51 6
= 29891 1
+ 55 51
+ 372 51
= 29894 1
+ 55 0
s 29896
+ 372 0
s 29898
= 29899 1
subst 7841 55 1 2909 7843
= 29899 208
add0 55
law 29903
refl 29897
law 29905
subst 29902 29896 55 29904 29906
subst 29900 7814 208 29901 29907
addS 55 0
law 29909
subst 29895 29897 208 29908 29910
mulS 51 1
law 29912
subst 29892 29893 208 29911 29913
intro 29914
gen 29915
mp 29887 29890 29916
mp 57 29883 29917
intro 29918
= 8483 1
+ 29569 1
+ 5003 5
= 29922 1
= 29922 13
refl 29921
law 29925
subst 29924 29569 0 29573 29926
subst 29923 2 1 11544 29927
mulS 1 0
law 29929
subst 29920 29921 1 29928 29930
gen 29931
mp 54 29919 29932
intro 29933
* 0 208
= 29935 0
imp 49 29936
all 29937
= 2386 0
ind 49
mp 29939 29940 8630
* 0 6
= 29942 1
+ 48 0
+ 2717 0
= 29945 1
add0 48
law 29947
subst 29946 48 0 2909 29948
mulS 0 1
law 29950
subst 29943 29944 0 29949 29951
intro 29952
gen 29953
mp 29938 29941 29954
mp 50 29934 29955
intro 29956
= 128 25
imp 29958 5043
= 143 8
imp 29960 5120
all 29961
spec 40 17 2909
spec 29962 5 29963
spec 29959 1 29964
spec 14 5 7824
subst 8780 13 8 29966 2909
subst 6172 42 8 29967 5853
mp 36 29965 29968
intro 29969
gen 29970
gen 29971
gen 29972
mp 47 29957 29973
intro 29974
+ 17 208
= 29976 14862
imp 29977 37
imp 38 29978
all 29979
= 3842 5013
imp 29981 119
ind 38
subst 29538 5013 1 7831 2909
subst 1454 3842 1 29984 6285
intro 29985
mp 29982 29983 29986
= 28875 9
inj 25 8
law 29989
+ 127 6
= 29991 1
subst 29992 14862 9 28657 2909
= 1 29991
addS 17 1
law 29995
refl 29976
law 29997
subst 29994 29976 28875 29996 29998
subst 28878 29976 9 29993 29999
mp 29988 29990 30000
mp 36 2909 30001
intro 30002
intro 30003
gen 30004
mp 29980 29987 30005
gen 30006
gen 30007
mp 41 29975 30008
intro 30009
+ 127 18
= 30011 1
+ 2134 5
= 30013 1
= 2681 22900
spec 3907 17 3908
spec 30015 1 30016
= 30013 13
refl 19
law 30019
subst 30018 18 5900 5910 30020
subst 30014 13938 31 30017 30021
= 1 30013
+ 2134 1
= 30024 22899
spec 6421 5 6422
spec 30025 1 30026
subst 30023 19 20 30027 30020
subst 30012 19 31 30022 30028
gen 30029
gen 30030
gen 30031
mp 35 30010 30032
intro 30033
+ 17 13
+ 150 17
= 1 30036
spec 6421 1 6422
spec 3906 5 30038
refl 26
law 30040
subst 30037 26 30035 30039 30041
= 30011 128
refl 20
law 30044
subst 30043 8 13 11799 30045
subst 30012 30035 26 30042 30046
subst 30014 20 26 30047 30027
gen 30048
gen 30049
gen 30050
mp 30 30034 30051
intro 30052
+ 18 208
+ 17 14862
= 30054 30055
imp 21 30056
all 30057
+ 8 0
+ 5 5013
= 30059 30060
ind 21
+ 18 0
= 30063 1
= 1 3842
refl 5013
law 30066
subst 30065 5013 1 7831 30067
subst 14624 1 5013 30068 6287
add0 8
law 30070
subst 30064 8 30060 30069 30071
mp 30061 30062 30072
+ 2134 6
= 30074 1
s 19
s 30013
= 30077 1
s 20
s 30011
= 30080 1
+ 17 9
+ 127 14850
= 30083 128
refl 30082
law 30085
subst 30084 9 14862 28658 30086
= 1 30083
addS 17 8
law 30089
subst 30088 30082 30079 30090 30086
subst 30081 30082 30055 30087 30091
= 30077 208
refl 30076
law 30094
subst 30093 19 20 2909 30095
subst 30078 30079 30055 30092 30096
addS 18 1
law 30098
subst 30075 30076 30055 30097 30099
intro 30100
gen 30101
mp 30058 30073 30102
gen 30103
gen 30104
mp 24 30053 30105
intro 30106
= 14862 13915
imp 14 30108
all 30109
= 5013 2
ind 14
= 1 18193
refl 2
law 30114
subst 30113 2 1 11544 30115
subst 29536 1 2 30116 7831
mp 30111 30112 30117
spec 11 1 2909
spec 10 5 30119
subst 13917 13915 13859 30120 13923
subst 14872 8 13 2909 14874
subst 14861 13859 13915 30121 30122
subst 14865 9 13915 30123 28657
intro 30124
gen 30125
mp 30110 30118 30126
gen 30127
mp 16 30107 30128
intro 30129
+ 6 208
s 14862
= 30131 30132
imp 10 30133
all 30134
+ 208 0
= 30136 7828
ind 10
+ 6 0
= 30139 1
subst 28798 1 5013 30068 28820
add0 208
law 30142
subst 30140 208 7828 30141 30143
mp 30137 30138 30144
+ 183 6
= 30146 1
s 7
s 24579
= 30149 1
s 9
s 14850
= 30152 208
refl 30151
law 30154
subst 30153 9 14862 28658 30155
= 30149 208
refl 30148
law 30158
subst 30157 7 9 2909 30159
subst 30150 30151 30132 30156 30160
addS 6 1
law 30162
subst 30147 30148 30132 30161 30163
intro 30164
gen 30165
mp 30135 30145 30166
gen 30167
mp 12 30130 30168
intro 30169
+ 0 208
= 30171 208
imp 3 30172
all 30173
= 5010 0
ind 3
mp 30175 30176 5012
+ 0 6
= 30178 1
s 2
s 18193
= 30181 208
refl 30180
law 30183
subst 30182 2 1 2909 30184
addS 0 1
law 30186
subst 30179 30180 208 30185 30187
intro 30188
gen 30189
mp 30174 30177 30190
mp 4 30170 30191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 9
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 5
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 11 result15
    (link Peanis.Theory.pa target part15.rest 10 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 9 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 5 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = ((Nat.succ (Nat.succ 0)) * n0))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2))))))) :=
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
