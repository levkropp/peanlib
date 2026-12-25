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
s 1
v n2
* 10 11
s 12
+ 13 2
= 14 11
imp 15 6
all 16
imp 17 6
= 2 0
imp 18 19
+ 11 2
= 21 12
imp 22 6
all 23
imp 24 6
v n5
v n3
+ 26 27
* 10 26
= 28 29
+ 10 2
* 1 4
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 2 33
+ 38 1
= 11 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 11
+ 47 2
v n10
* 10 49
= 48 50
imp 51 6
all 52
imp 53 6
s 4
+ 55 2
* 47 27
s 57
= 56 58
imp 59 6
all 60
imp 61 6
v n4
* 2 58
+ 64 4
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
* 47 4
s 73
+ 74 2
s 47
* 76 27
s 77
= 75 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 73
= 63 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
imp 72 91
imp 54 92
all 93
all 94
s 26
+ 96 2
v n8
* 10 98
s 99
* 100 4
s 101
= 97 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 26
= 11 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
imp 115 6
imp 95 116
imp 117 6
imp 118 6
imp 46 119
imp 120 6
imp 121 6
all 122
imp 123 6
imp 124 6
all 125
imp 126 6
= 48 49
imp 128 6
all 129
imp 130 6
imp 131 92
all 132
all 133
s 63
+ 135 2
s 98
* 137 4
s 138
= 136 139
imp 140 6
all 141
imp 142 6
* 2 139
+ 144 63
= 11 145
imp 146 6
all 147
imp 148 6
imp 149 6
imp 143 150
imp 151 6
imp 152 6
imp 134 153
imp 154 6
imp 155 6
imp 46 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
all 162
imp 163 6
= 48 98
imp 165 6
all 166
imp 167 6
imp 168 92
all 169
all 170
s 27
+ 172 2
v n6
s 174
* 175 4
s 176
= 173 177
imp 178 6
all 179
imp 180 6
* 2 177
+ 182 27
= 11 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 171 191
imp 192 6
imp 193 6
imp 46 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
* 4 2
* 203 63
= 204 11
imp 205 6
imp 202 206
imp 207 6
imp 208 6
imp 164 209
imp 210 6
imp 211 6
imp 127 212
imp 213 6
imp 214 6
imp 30 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 25 229
imp 230 6
imp 20 231
imp 232 6
* 10 2
= 234 4
imp 235 6
all 236
imp 237 6
imp 233 238
all 239
imp 9 240
all 241"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 0 0
imp 186 238
+ 127 112
v n5
= 240 241
s 51
+ 243 1
* 51 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n10
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
* 168 5
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 279 298
imp 264 299
all 300
all 301
s 241
+ 303 1
v n8
s 305
* 306 5
s 307
= 304 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 241
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 302 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
v n9
= 169 334
imp 335 89
all 336
imp 337 89
imp 338 299
all 339
all 340
s 127
+ 342 1
v n7
s 344
* 345 5
s 346
= 343 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 127
= 17 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
imp 360 89
imp 341 361
imp 362 89
imp 363 89
imp 259 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
all 370
imp 371 89
= 169 305
imp 373 89
all 374
imp 375 89
imp 376 299
all 377
all 378
s 112
+ 380 1
v n6
s 382
* 383 5
s 384
= 381 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 398 89
imp 379 399
imp 400 89
imp 401 89
imp 259 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
* 59 0
= 411 17
imp 412 89
imp 410 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
imp 333 419
imp 420 89
imp 421 89
imp 242 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 204 436
imp 437 89
imp 239 438
imp 439 89
imp 186 440
all 441
all 442
= 169 0
imp 444 89
all 445
imp 446 89
imp 447 299
all 448
all 449
imp 259 89
imp 450 451
imp 452 89
imp 453 89
imp 259 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
= 231 6
imp 463 89
all 464
imp 465 89
all 466
= 231 17
imp 468 89
all 469
imp 470 89
= 231 69
imp 472 89
all 473
imp 474 89
imp 235 475
imp 471 476
all 477
all 478
* 112 1
= 480 17
imp 481 89
all 482
imp 483 89
= 480 69
imp 485 89
all 486
imp 487 89
imp 484 488
all 489
all 490
all 491
imp 173 108
all 493
all 494
= 25 69
imp 496 89
all 497
imp 498 89
imp 235 499
all 500
all 501
= 8 112
imp 503 89
all 504
imp 505 89
= 59 17
imp 507 89
all 508
imp 509 89
imp 506 510
imp 235 511
all 512
imp 121 89
imp 513 514
imp 515 89
imp 516 89
imp 235 517
imp 518 89
imp 519 89
all 520
imp 521 89
all 522
all 523
= 7 380
imp 525 89
all 526
imp 527 89
* 380 1
+ 529 5
= 530 17
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
all 538
imp 539 89
all 540
all 541
* 266 1
+ 543 5
= 544 127
imp 545 89
all 546
imp 547 89
imp 548 89
imp 270 549
imp 550 89
imp 551 279
all 552
all 553
all 554
all 555
imp 279 89
all 557
imp 558 89
all 559
all 560
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 231 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 241
imp 588 89
all 589
imp 590 89
imp 587 591
imp 235 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 241
s 603
* 604 5
* 380 241
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 235 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 380 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 471 663
all 664
all 665
s 529
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 380
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 241 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 241 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 231 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 506 720
imp 235 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 241
imp 731 89
all 732
imp 733 89
* 168 382
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 344 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 506 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 279 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 343 303
imp 782 89
all 783
imp 784 89
* 342 5
+ 786 112
= 787 241
* 342 1
+ 789 17
= 790 241
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 380
imp 801 89
all 802
imp 803 89
+ 529 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 530 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 528 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 279 551
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 241 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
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
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 513 876
imp 235 877
all 878
all 879
all 880
all 881
s 786
= 381 883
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
= 169 382
imp 897 89
all 898
imp 899 89
* 168 344
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 305 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 279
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
* 168 305
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 334 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 241 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 299
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 259 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 383
imp 988 89
all 989
imp 990 89
imp 991 299
all 992
all 993
* 342 112
s 995
+ 996 1
s 342
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 259 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 241 112
= 1033 382
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 299
all 1040
all 1041
s 334
* 1043 5
s 1044
= 304 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 241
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
imp 259 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 343 308
imp 1071 89
all 1072
imp 1073 89
+ 313 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 302 1083
imp 1084 89
imp 1085 89
imp 259 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 345 1
= 1097 382
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 382 1
= 1104 344
imp 1105 89
all 1106
imp 1107 89
+ 334 112
= 1109 260
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 299
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 304 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 241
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
imp 259 1139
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
imp 1152 299
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 343 1159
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
imp 259 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 305
= 1185 17
imp 1186 89
imp 410 1187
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
imp 410 1215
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
= 304 347
imp 1235 89
all 1236
imp 1237 89
+ 352 241
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 341 1247
imp 1248 89
imp 1249 89
imp 259 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 343 246
imp 1259 89
all 1260
imp 1261 89
+ 251 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 450 1271
imp 1272 89
imp 1273 89
imp 259 1274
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
imp 410 1285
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
= 381 246
imp 1318 89
all 1319
imp 1320 89
+ 251 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 450 1330
imp 1331 89
imp 1332 89
imp 259 1333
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
= 381 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 259 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 344
imp 1369 89
all 1370
imp 1371 89
imp 1372 299
all 1373
all 1374
* 303 5
s 1376
= 381 1377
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
imp 259 1394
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
= 343 1377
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
imp 259 1429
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
imp 410 1096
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
+ 380 17
= 1455 127
= 304 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 241
imp 1463 89
all 1464
imp 1465 89
+ 344 112
= 1467 305
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 299
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 304 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 241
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
imp 259 1495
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
imp 1507 299
all 1508
all 1509
s 260
* 1511 5
s 1512
= 343 1513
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
imp 259 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 241
= 1539 17
imp 1540 89
imp 410 1541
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
= 304 342
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 343 241
imp 1574 89
all 1575
imp 1576 89
+ 345 112
= 1578 305
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 299
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 343 1589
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
imp 259 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 410 1615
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
s 303
+ 1643 1
= 1644 342
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 306
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 299
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 304 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 241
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
imp 259 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 241 127
* 59 1686
= 1687 17
imp 1688 89
imp 410 1689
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
imp 785 1712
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
imp 987 235
all 1725
all 1726
= 381 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 343 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 382 112
= 1771 344
= 304 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 241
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
imp 259 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 343 1045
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
imp 259 1812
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
= 240 127
imp 372 1288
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
= 343 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 381 127
imp 1908 89
all 1909
imp 1910 89
+ 383 112
= 1912 344
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 299
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 343 1923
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
imp 259 1940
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
+ 998 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 381 342
imp 1979 89
all 1980
imp 1981 89
= 1912 345
= 304 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 241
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
imp 259 1999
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
= 17 0
imp 1648 2043
* 59 382
= 2045 17
imp 2046 89
imp 410 2047
imp 2048 89
imp 2049 89
imp 1614 2050
imp 2051 89
imp 2052 89
imp 1685 2053
imp 2054 89
imp 2055 89
imp 1650 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 785 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1642 2075
imp 1568 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 18 112
= 343 17
imp 2085 89
all 2086
imp 2087 89
imp 2088 191
= 25 127
imp 2090 89
all 2091
imp 2092 89
= 1033 344
imp 1796 1735
imp 2095 89
imp 2096 89
imp 2094 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2093 2111
imp 2112 89
imp 2089 2113
imp 2114 89
imp 1869 2115
imp 2084 2116
all 2117
all 2118
all 2119
all 2120
* 243 112
s 2122
s 2123
+ 2124 1
= 2125 380
imp 2126 89
all 2127
imp 2128 89
imp 2129 1461
= 381 2123
imp 2131 89
all 2132
imp 2133 89
* 243 382
s 2135
= 1912 2136
* 243 1035
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 299
all 2144
all 2145
* 243 334
s 2147
s 2148
* 2149 5
s 2150
= 304 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 241
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2146 2165
imp 2166 89
imp 2167 89
imp 259 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1948 1544
imp 2177 89
imp 2178 89
imp 2176 2179
imp 2180 89
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2134 2196
imp 2197 89
imp 2130 2198
imp 2199 89
+ 112 51
* 243 2201
s 2202
+ 2203 1
= 2204 2201
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
+ 2201 1
= 2210 2202
imp 2211 89
all 2212
imp 2213 89
+ 382 51
+ 2215 112
* 243 2215
= 2216 2217
+ 1035 51
* 243 2219
= 169 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 299
all 2225
all 2226
+ 334 51
* 243 2228
s 2229
* 2230 5
s 2231
= 304 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 241
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2227 2246
imp 2247 89
imp 2248 89
imp 259 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 169 2219
imp 2258 89
all 2259
imp 2260 89
imp 2261 299
all 2262
all 2263
s 2228
* 2265 5
s 2266
= 343 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 127
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 259 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1618
imp 2293 89
imp 2294 89
imp 2257 2295
imp 2296 89
imp 2297 89
imp 2218 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2214 2312
imp 2313 89
imp 2209 2314
imp 2315 89
* 243 5
= 1 2317
imp 2316 2318
imp 2200 2319
all 2320
all 2321
all 2322
+ 17 51
* 243 2324
s 2325
+ 2326 1
= 2327 2324
imp 2328 89
all 2329
imp 2330 89
imp 2331 191
+ 2324 1
= 2333 2325
imp 2334 89
all 2335
imp 2336 89
+ 241 51
+ 2338 112
* 243 2338
= 2339 2340
+ 260 51
* 243 2342
= 169 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 299
all 2348
all 2349
+ 305 51
* 243 2351
s 2352
* 2353 5
s 2354
= 304 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 241
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2350 2369
imp 2370 89
imp 2371 89
imp 259 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 169 2342
imp 2381 89
all 2382
imp 2383 89
imp 2384 299
all 2385
all 2386
s 2351
* 2388 5
s 2389
= 343 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 127
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
imp 2387 2404
imp 2405 89
imp 2406 89
imp 259 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 1618
imp 2416 89
imp 2417 89
imp 2380 2418
imp 2419 89
imp 2420 89
imp 2341 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2337 2435
imp 2436 89
imp 2332 2437
imp 2438 89
* 243 1
= 2440 5
imp 2441 89
all 2442
imp 2443 89
imp 2439 2444
all 2445
all 2446
= 17 193
imp 2448 89
all 2449
hyp
spec 236 5 2451
mp 471 2452 2451
= 2440 17
imp 2454 89
all 2455
imp 2456 89
+ 5 51
* 243 2458
s 2459
+ 2460 1
= 2461 2458
imp 2462 89
all 2463
imp 2464 89
imp 2465 1461
+ 2458 1
= 2467 2459
imp 2468 89
all 2469
imp 2470 89
+ 127 51
+ 2472 112
* 243 2472
= 2473 2474
= 169 2229
imp 2476 89
all 2477
imp 2478 89
imp 2479 299
all 2480
all 2481
+ 344 51
* 243 2483
s 2484
* 2485 5
s 2486
= 304 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 241
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
imp 2500 89
imp 2482 2501
imp 2502 89
imp 2503 89
imp 259 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
= 169 2228
imp 2513 89
all 2514
imp 2515 89
imp 2516 299
all 2517
all 2518
s 2483
* 2520 5
s 2521
= 343 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2519 2536
imp 2537 89
imp 2538 89
imp 259 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 1544
imp 2548 89
imp 2549 89
imp 2512 2550
imp 2551 89
imp 2552 89
imp 2475 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2471 2567
imp 2568 89
imp 2466 2569
imp 2570 89
spec 2446 1 2451
spec 2445 5 2572
= 2327 5
imp 2574 89
all 2575
imp 2576 89
imp 2577 2043
= 8 2325
imp 2579 89
all 2580
imp 2581 89
= 240 2340
imp 372 2050
imp 2584 89
imp 2585 89
imp 2380 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2582 2603
imp 2604 89
imp 2578 2605
imp 2606 89
+ 1 51
= 112 1
= 6 1
= 1 2458
spec 15 1 2451
spec 14 51 2612
refl 2608
law 2614
subst 2611 2608 231 2613 2615
= 2458 1
+ 1 0
s 2618
+ 5 0
s 2620
= 2621 193
add0 1
law 2623
refl 2619
law 2625
subst 2622 2618 1 2624 2626
addS 1 0
law 2628
subst 2617 2619 193 2627 2629
subst 2611 2608 193 2630 2615
subst 2610 2608 231 2613 2631
subst 2610 231 2608 2616 2632
subst 2609 193 2608 2633 2451
= 7 127
imp 2635 89
all 2636
imp 2637 89
imp 2638 2043
= 1467 127
imp 1538 2050
imp 2641 89
imp 2642 89
imp 1258 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
all 2649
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
imp 853 2660
imp 2661 89
imp 2639 2662
imp 2663 89
* 243 17
* 243 2608
= 2440 2459
= 1 112
refl 17
law 2669
subst 2668 17 193 2451 2670
* 243 6
= 2672 1
+ 1 1
+ 51 2674
+ 51 2675
= 1 2459
= 2459 1
+ 51 51
* 2679 231
+ 51 5
* 2679 2681
= 2682 1
+ 231 231
+ 2681 2681
= 2685 1
+ 1 231
+ 51 2687
+ 5 2681
+ 51 2689
= 2690 231
+ 5 231
+ 51 8
= 2692 2693
spec 34 1 2451
spec 33 51 2695
spec 2694 1 2696
refl 2688
law 2698
subst 2691 2687 2675 2697 2699
+ 2681 1
= 2701 2693
all 2702
spec 23 51 2451
spec 2703 1 2704
spec 2702 231 2705
subst 2686 2688 2676 2700 2706
* 51 231
+ 2708 2708
* 51 2681
+ 2710 2710
= 2711 1
+ 231 2708
+ 2681 2710
= 2714 2701
= 2710 1
* 51 51
+ 2717 55
+ 2717 245
= 2719 1
+ 51 55
+ 51 245
= 2722 231
spec 56 1 2451
refl 2721
law 2725
subst 2723 55 1 2724 2726
+ 1 245
= 2719 2728
spec 56 51 2451
refl 2718
law 2731
subst 2729 2717 51 2730 2732
subst 2720 2721 231 2727 2733
= 2708 2718
* 51 8
+ 245 55
= 2736 2737
all 2738
spec 74 51 2451
spec 2739 51 2740
spec 2735 1 2741
subst 2716 2718 231 2734 2742
refl 2713
law 2744
subst 2715 2708 231 2743 2745
+ 1 2710
= 2711 2747
refl 2709
law 2749
subst 2748 2708 231 2743 2750
subst 2712 2713 2684 2746 2751
* 2679 1
+ 55 55
= 2753 2754
* 2681 1
+ 55 59
= 2756 2757
all 2758
spec 80 51 2451
spec 2759 51 2760
spec 2755 231 2761
subst 2683 2709 2684 2752 2762
subst 2683 2684 2676 2707 2763
* 2679 2608
* 2679 2458
= 2766 2753
refl 2765
law 2768
subst 2767 2608 231 2613 2769
* 1 2458
= 2459 2771
= 1 2679
= 2679 1
+ 51 0
s 2775
= 2776 193
add0 51
law 2778
refl 2776
law 2780
subst 2777 2775 51 2779 2781
addS 51 0
law 2783
subst 2774 2776 243 2782 2784
refl 2679
law 2786
subst 2773 2679 243 2785 2787
refl 2666
law 2789
subst 2772 243 2679 2788 2790
subst 2678 2765 2680 2770 2791
subst 2678 2680 2676 2764 2792
subst 2677 2666 2676 2793 2790
* 2679 193
* 2679 6
= 2796 2753
refl 2795
law 2798
subst 2797 193 231 2632 2799
* 1 6
= 2672 2801
* 243 193
refl 2803
law 2804
subst 2802 243 2679 2788 2805
subst 2673 2795 2680 2800 2806
subst 2673 2680 2676 2764 2807
subst 2673 2676 2666 2794 2808
subst 2667 193 17 2671 2809
subst 2664 2665 2666 2810 2451
subst 2607 17 2608 2634 2811
mp 2571 2573 2812
mp 2457 2451 2813
intro 2814
gen 2815
mp 2450 2453 2816
intro 2817
dne 2818
intro 2819
gen 2820
intro 2821
gen 2822
intro 2823
imp 2129 191
imp 2176 1951
imp 2826 89
imp 2827 89
imp 2137 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2134 2842
imp 2843 89
imp 2825 2844
imp 2845 89
imp 2846 89
all 2847
* 243 127
s 2849
s 2850
+ 2851 1
= 2852 17
imp 2853 89
all 2854
imp 2855 89
imp 2856 191
= 25 2850
imp 2858 89
all 2859
imp 2860 89
* 243 344
s 2862
= 1033 2863
* 243 1156
s 2865
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 299
all 2871
all 2872
* 243 260
s 2874
s 2875
* 2876 5
s 2877
= 304 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 241
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2873 2892
imp 2893 89
imp 2894 89
imp 259 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 1735
imp 2904 89
imp 2905 89
imp 2864 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2861 2920
imp 2921 89
imp 2857 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
s 2317
spec 2041 2928 2451
spec 2927 6 2929
spec 2455 1 2451
= 1 17
imp 2208 1461
imp 2292 1544
imp 2934 89
imp 2935 89
imp 2257 2936
imp 2937 89
imp 2938 89
imp 2218 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2214 2953
imp 2954 89
imp 2933 2955
imp 2956 89
= 2852 342
imp 2958 89
all 2959
imp 2960 89
imp 2961 1461
= 343 2850
imp 2963 89
all 2964
imp 2965 89
= 1578 2863
imp 1614 1544
imp 2968 89
imp 2969 89
imp 2903 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2966 2987
imp 2988 89
imp 2962 2989
imp 2990 89
s 2474
+ 2992 1
= 2993 2472
imp 2994 89
all 2995
imp 2996 89
imp 2997 191
+ 2472 1
= 2999 2474
imp 3000 89
all 3001
imp 3002 89
+ 2483 112
= 3004 2484
+ 1156 51
* 243 3006
= 169 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 299
all 3012
all 3013
s 2343
* 3015 5
s 3016
= 304 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 241
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3014 3031
imp 3032 89
imp 3033 89
imp 259 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 169 3006
imp 3043 89
all 3044
imp 3045 89
imp 3046 299
all 3047
all 3048
s 2342
* 3050 5
s 3051
= 343 3052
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
imp 3049 3066
imp 3067 89
imp 3068 89
imp 259 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 1618
imp 3078 89
imp 3079 89
imp 3042 3080
imp 3081 89
imp 3082 89
imp 3005 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3003 3097
imp 3098 89
imp 2998 3099
imp 3100 89
imp 3101 2318
imp 2991 3102
* 243 241
s 3104
s 3105
+ 3106 1
= 3107 303
imp 3108 89
all 3109
imp 3110 89
imp 3111 1461
= 304 3105
imp 3113 89
all 3114
imp 3115 89
+ 306 112
* 243 305
s 3118
= 3117 3119
* 243 1119
s 3121
= 169 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 299
all 3127
all 3128
s 2139
* 3130 5
s 3131
= 304 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 241
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 89
imp 3129 3146
imp 3147 89
imp 3148 89
imp 259 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
= 343 1660
imp 3158 89
all 3159
imp 3160 89
+ 1665 127
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3169 89
imp 1657 3170
imp 3171 89
imp 3172 89
imp 259 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 1544
imp 3182 89
imp 3183 89
imp 3157 3184
imp 3185 89
imp 3186 89
imp 3120 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3116 3201
imp 3202 89
imp 3112 3203
imp 3204 89
s 2340
+ 3206 1
= 3207 2338
imp 3208 89
all 3209
imp 3210 89
imp 3211 191
+ 2338 1
= 3213 2340
imp 3214 89
all 3215
imp 3216 89
+ 2351 112
= 3218 2352
+ 1119 51
* 243 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 299
all 3226
all 3227
s 2220
* 3229 5
s 3230
= 304 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 241
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
imp 3244 89
imp 3228 3245
imp 3246 89
imp 3247 89
imp 259 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 169 3220
imp 3257 89
all 3258
imp 3259 89
imp 3260 299
all 3261
all 3262
s 2219
* 3264 5
s 3265
= 343 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 127
= 17 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
imp 3279 89
imp 3263 3280
imp 3281 89
imp 3282 89
imp 259 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 1618
imp 3292 89
imp 3293 89
imp 3256 3294
imp 3295 89
imp 3296 89
imp 3219 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3217 3311
imp 3312 89
imp 3212 3313
imp 3314 89
imp 3315 2318
imp 3205 3316
all 3317
spec 2322 17 2451
spec 3318 1 3319
spec 3103 5 3320
mp 2846 3321 2451
mp 2957 3322 2451
refl 5
law 3324
subst 2932 5 2440 3323 3325
mp 2441 2931 3326
intro 3327
mp 2457 2451 3328
intro 3329
gen 3330
mp 2848 2930 3331
intro 3332
dne 3333
intro 3334
gen 3335
gen 3336
mp 2447 2824 3337
intro 3338
+ 5 5
= 1 2665
= 2665 1
* 2679 5
* 2679 17
= 3344 1
+ 245 245
* 51 17
+ 3347 3347
= 3348 1
+ 5 245
+ 17 3347
= 3351 25
spec 56 5 2451
refl 3350
law 3354
subst 3352 245 5 3353 3355
+ 1 3347
= 3348 3357
refl 3346
law 3359
subst 3358 245 5 3353 3360
subst 3349 3350 3340 3356 3361
spec 2755 5 2761
subst 3345 3346 3340 3362 3363
* 1 17
= 2665 3365
refl 2317
law 3367
subst 3366 243 2679 2788 3368
subst 3342 3343 3340 3364 3369
subst 3341 2317 3340 3370 3368
= 2125 112
imp 3372 89
all 3373
imp 3374 89
imp 3375 1461
= 113 2123
imp 3377 89
all 3378
imp 3379 89
= 1771 2136
imp 2176 1823
imp 3382 89
imp 3383 89
imp 3381 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3380 3398
imp 3399 89
imp 3376 3400
imp 3401 89
s 2124
+ 3403 1
= 3404 380
imp 3405 89
all 3406
imp 3407 89
imp 3408 191
= 381 2124
imp 3410 89
all 3411
imp 3412 89
s 2136
= 1912 3414
= 169 3130
imp 3416 89
all 3417
imp 3418 89
imp 3419 299
all 3420
all 3421
s 2149
* 3423 5
s 3424
= 304 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 241
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3438 89
imp 3422 3439
imp 3440 89
imp 3441 89
imp 259 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 1951
imp 3451 89
imp 3452 89
imp 3415 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3413 3467
imp 3468 89
imp 3409 3469
imp 3470 89
s 2851
+ 3472 1
= 3473 342
imp 3474 89
all 3475
imp 3476 89
imp 3477 1461
= 343 2851
imp 3479 89
all 3480
imp 3481 89
s 2863
= 1578 3483
s 2866
= 169 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 299
all 3490
all 3491
s 2876
* 3493 5
s 3494
= 304 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 241
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
imp 3492 3509
imp 3510 89
imp 3511 89
imp 259 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 2970
imp 3521 89
imp 3522 89
imp 3484 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3482 3537
imp 3538 89
imp 3478 3539
imp 3540 89
= 2852 127
imp 3542 89
all 3543
imp 3544 89
imp 3545 2043
= 128 2850
imp 3547 89
all 3548
imp 3549 89
= 1467 2863
imp 2903 2643
imp 3552 89
imp 3553 89
imp 3551 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3550 3568
imp 3569 89
imp 3546 3570
imp 3571 89
imp 2961 191
imp 2903 1621
imp 3574 89
imp 3575 89
imp 2967 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 2966 3590
imp 3591 89
imp 3573 3592
imp 3593 89
= 5 25
imp 3594 3595
imp 3572 3596
imp 3541 3597
s 3106
+ 3599 1
= 3600 303
imp 3601 89
all 3602
imp 3603 89
imp 3604 2043
= 304 3106
imp 3606 89
all 3607
imp 3608 89
s 3119
= 3117 3610
s 3122
= 169 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 299
all 3617
all 3618
s 3130
* 3620 5
s 3621
= 304 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 241
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3619 3636
imp 3637 89
imp 3638 89
imp 259 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3181 2050
imp 3648 89
imp 3649 89
imp 3647 3650
imp 3651 89
imp 3652 89
imp 3611 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3609 3667
imp 3668 89
imp 3605 3669
imp 3670 89
= 3107 241
imp 3672 89
all 3673
imp 3674 89
imp 3675 1461
+ 241 1
= 3677 3105
imp 3678 89
all 3679
imp 3680 89
+ 305 112
= 3682 3119
= 343 1478
imp 3684 89
all 3685
imp 3686 89
+ 1483 127
= 17 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 89
imp 1475 3696
imp 3697 89
imp 3698 89
imp 259 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 1544
imp 3708 89
imp 3709 89
imp 3157 3710
imp 3711 89
imp 3712 89
imp 3683 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3681 3727
imp 3728 89
imp 3676 3729
imp 3730 89
imp 3111 191
imp 3181 1618
imp 3733 89
imp 3734 89
imp 3157 3735
imp 3736 89
imp 3737 89
imp 3120 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3116 3752
imp 3753 89
imp 3732 3754
imp 3755 89
imp 3756 2075
imp 3731 3757
imp 3671 3758
all 3759
s 3414
+ 3761 1
= 3762 383
imp 3763 89
all 3764
imp 3765 89
imp 3766 2043
+ 383 1
= 3768 3414
imp 3769 89
all 3770
imp 3771 89
+ 1043 112
= 3773 2149
* 243 1148
s 3775
s 3776
= 169 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 299
all 3782
all 3783
s 3485
* 3785 5
s 3786
= 304 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 241
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
imp 3800 89
imp 3784 3801
imp 3802 89
imp 3803 89
imp 259 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
s 1148
= 169 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 299
all 3818
all 3819
s 1157
* 3821 5
s 3822
= 343 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 127
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 89
imp 3820 3837
imp 3838 89
imp 3839 89
imp 259 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 2050
imp 3849 89
imp 3850 89
imp 3812 3851
imp 3852 89
imp 3853 89
imp 3774 3854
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
imp 3772 3868
imp 3869 89
imp 3767 3870
imp 3871 89
+ 3414 1
= 3873 382
imp 3874 89
all 3875
imp 3876 89
imp 3877 1461
= 1104 2136
imp 3879 89
all 3880
imp 3881 89
= 1109 2148
= 169 3776
imp 3884 89
all 3885
imp 3886 89
imp 3887 299
all 3888
all 3889
* 3485 5
s 3891
= 304 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 241
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3890 3906
imp 3907 89
imp 3908 89
imp 259 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 1184 1544
imp 3918 89
imp 3919 89
imp 3917 3920
imp 3921 89
imp 3922 89
imp 3883 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3882 3937
imp 3938 89
imp 3878 3939
imp 3940 89
= 3873 383
imp 3942 89
all 3943
imp 3944 89
imp 3945 191
= 3768 2136
imp 3947 89
all 3948
imp 3949 89
= 3773 2148
imp 3848 1618
imp 3952 89
imp 3953 89
imp 3917 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3950 3971
imp 3972 89
imp 3946 3973
imp 3974 89
imp 3975 2075
imp 3941 3976
imp 3872 3977
all 3978
all 3979
s 3483
+ 3981 1
= 3982 342
imp 3983 89
all 3984
imp 3985 89
imp 3986 2043
= 343 3483
imp 3988 89
all 3989
imp 3990 89
= 1578 2876
* 243 1111
s 3993
s 3994
= 169 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 299
all 4000
all 4001
s 3612
* 4003 5
s 4004
= 304 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 241
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
imp 4018 89
imp 4002 4019
imp 4020 89
imp 4021 89
imp 259 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 2053
imp 4031 89
imp 4032 89
imp 3992 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3991 4047
imp 4048 89
imp 3987 4049
imp 4050 89
+ 3483 1
= 4052 127
imp 4053 89
all 4054
imp 4055 89
imp 4056 1461
= 128 2863
imp 4058 89
all 4059
imp 4060 89
= 1467 2875
= 169 3994
imp 4063 89
all 4064
imp 4065 89
imp 4066 299
all 4067
all 4068
* 3612 5
s 4070
= 304 4071
imp 4072 89
all 4073
imp 4074 89
* 1 4071
+ 4076 241
= 17 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4075 4082
imp 4083 89
imp 4084 89
imp 4069 4085
imp 4086 89
imp 4087 89
imp 259 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 1547
imp 4097 89
imp 4098 89
imp 4062 4099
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
imp 4110 89
all 4111
imp 4112 89
imp 4061 4113
imp 4114 89
imp 4057 4115
imp 4116 89
= 4052 342
imp 4118 89
all 4119
imp 4120 89
imp 4121 191
= 343 2863
imp 4123 89
all 4124
imp 4125 89
= 1578 2875
imp 4096 1621
imp 4128 89
imp 4129 89
imp 4127 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4126 4144
imp 4145 89
imp 4122 4146
imp 4147 89
imp 4148 2075
imp 4117 4149
imp 4051 4150
all 4151
all 4152
all 4153
s 2665
spec 2082 4155 2451
spec 4154 17 4156
spec 3980 1 4157
spec 3760 5 4158
spec 3598 5 4159
= 3473 5
imp 4161 89
all 4162
imp 4163 89
imp 4164 1461
= 8 2851
imp 4166 89
all 4167
imp 4168 89
= 240 3483
imp 372 1544
imp 4171 89
imp 4172 89
imp 3520 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4169 4190
imp 4191 89
imp 4165 4192
imp 4193 89
= 2201 1
+ 51 17
= 1 380
= 380 1
+ 1 112
= 113 4199
spec 15 17 2451
spec 4200 51 4201
= 1 2201
+ 17 0
s 4204
+ 112 0
s 4206
= 4207 193
add0 17
law 4209
refl 4205
law 4211
subst 4208 4204 17 4210 4212
addS 17 0
law 4214
subst 4195 4205 168 4213 4215
refl 2324
law 4217
subst 4203 2324 168 4216 4218
subst 4198 2324 4196 4202 4219
refl 168
law 4221
subst 4197 168 4196 4220 4222
subst 4195 4196 168 4223 4202
= 7 2472
imp 4225 89
all 4226
imp 4227 89
imp 4228 1461
= 2999 5
imp 4230 89
all 4231
imp 4232 89
= 3004 127
imp 3077 1544
imp 4235 89
imp 4236 89
imp 1258 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4233 4254
imp 4255 89
imp 4229 4256
imp 4257 89
s 4155
= 2202 1
+ 17 17
+ 51 4261
+ 51 4262
= 1 2124
= 2124 1
+ 4262 51
+ 112 112
+ 51 4267
+ 4268 51
= 4269 1
+ 4261 51
+ 51 4271
+ 4267 51
+ 51 4273
= 4274 231
= 4273 1
+ 17 4196
+ 112 231
+ 51 113
= 4278 4279
+ 127 8
+ 5 128
= 4281 4282
all 4283
spec 34 17 2451
spec 4284 51 4285
spec 4280 17 4286
+ 17 2324
+ 112 2201
= 4289 113
refl 4288
law 4291
subst 4290 2324 4196 4202 4292
+ 4267 1
+ 112 113
= 4294 4295
+ 127 5
+ 4297 1
= 4298 4281
all 4299
spec 23 17 2451
spec 4300 17 4301
spec 4296 51 4302
subst 4276 4288 4277 4293 4303
subst 4276 4277 4262 4287 4304
refl 4272
law 4306
subst 4275 4271 4262 4305 4307
+ 4268 1
+ 51 4294
= 4309 4310
spec 2703 4261 2704
spec 4311 51 4312
subst 4270 4272 4263 4308 4313
s 4262
= 1 4269
+ 4262 0
s 4317
+ 4268 0
s 4319
= 4320 193
add0 4262
law 4322
refl 4318
law 4324
subst 4321 4317 4262 4323 4325
addS 4262 0
law 4327
subst 4270 4318 4315 4326 4328
refl 4266
law 4330
subst 4316 4266 4315 4329 4331
= 2124 193
= 2123 1
s 4261
= 1 4273
+ 4261 0
s 4337
+ 4267 0
s 4339
= 4340 193
add0 4261
law 4342
refl 4338
law 4344
subst 4341 4337 4261 4343 4345
addS 4261 0
law 4347
subst 4276 4338 4335 4346 4348
refl 4271
law 4350
subst 4336 4271 4335 4349 4351
= 2123 193
= 2122 1
* 2679 112
= 4355 1
* 51 112
+ 4357 4357
= 4358 1
+ 112 4357
= 4360 113
spec 56 17 2451
refl 3351
law 4363
subst 4361 3347 17 4362 4364
+ 1 4357
= 4358 4366
refl 3348
law 4368
subst 4367 3347 17 4362 4369
subst 4359 3351 4261 4365 4370
spec 2755 17 2761
subst 4356 3348 4261 4371 4372
* 1 112
= 2122 4374
refl 2665
law 4376
subst 4375 243 2679 2788 4377
subst 4354 3344 4261 4373 4378
refl 4155
law 4380
subst 4353 2665 4261 4379 4381
subst 4334 4335 4271 4352 4382
subst 4334 4271 4262 4305 4383
refl 4259
law 4385
subst 4333 4155 4262 4384 4386
subst 4265 4315 4266 4332 4387
subst 4265 4266 4263 4314 4388
subst 4264 4259 4263 4389 4386
* 2679 4196
+ 51 112
* 2679 4392
= 4393 1
+ 4196 4196
+ 4392 4392
= 4396 1
+ 51 4277
+ 112 4392
+ 51 4399
= 4400 231
refl 4398
law 4402
subst 4401 4277 4262 4287 4403
+ 4392 1
= 4405 4279
spec 2703 17 2704
spec 4406 4196 4407
subst 4397 4398 4263 4404 4408
* 51 4196
+ 4410 4410
* 51 4392
+ 4412 4412
= 4413 1
+ 4196 4410
+ 4392 4412
= 4416 4405
= 4412 1
+ 2717 3347
+ 2717 4357
= 4420 1
+ 51 3347
+ 51 4357
= 4423 231
refl 4422
law 4425
subst 4424 3347 17 4362 4426
= 4420 4366
refl 4419
law 4429
subst 4428 2717 51 2730 4430
subst 4421 4422 4196 4427 4431
spec 2735 17 2741
subst 4418 4419 4196 4432 4433
refl 4415
law 4435
subst 4417 4410 4196 4434 4436
+ 1 4412
= 4413 4438
refl 4411
law 4440
subst 4439 4410 4196 4434 4441
subst 4414 4415 4395 4437 4442
spec 2755 4196 2761
subst 4394 4411 4395 4443 4444
subst 4394 4395 4263 4409 4445
* 2679 2324
* 2679 2201
= 4448 2753
refl 4447
law 4450
subst 4449 2324 4196 4202 4451
* 1 2201
= 2202 4453
refl 2325
law 4455
subst 4454 243 2679 2788 4456
subst 4260 4447 4391 4452 4457
subst 4260 4391 4263 4446 4458
subst 4260 4263 4259 4390 4459
subst 4258 2325 4259 4460 2451
subst 4194 2324 168 4224 4461
mp 3471 4160 4462
+ 168 17
= 4464 4155
+ 380 112
= 4466 2123
imp 3545 191
imp 1538 1618
imp 4469 89
imp 4470 89
imp 2903 4471
imp 4472 89
imp 4473 89
imp 3551 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 3550 4488
imp 4489 89
imp 4468 4490
imp 4491 89
imp 3594 4492
imp 4467 4493
+ 342 5
= 4495 2850
= 3107 17
imp 4497 89
all 4498
imp 4499 89
imp 4500 191
= 25 3105
imp 4502 89
all 4503
imp 4504 89
= 1033 3119
imp 3157 1735
imp 4507 89
imp 4508 89
imp 4506 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4505 4523
imp 4524 89
imp 4501 4525
imp 4526 89
imp 3756 4527
imp 4496 4528
all 4529
= 18 3105
= 3873 112
imp 4532 89
all 4533
imp 4534 89
imp 4535 191
= 113 2136
imp 4537 89
all 4538
imp 4539 89
= 1771 2148
imp 3917 1848
imp 4542 89
imp 4543 89
imp 4541 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4540 4558
imp 4559 89
imp 4536 4560
imp 4561 89
= 3873 17
imp 4563 89
all 4564
imp 4565 89
imp 4566 191
= 25 2136
imp 4568 89
all 4569
imp 4570 89
= 1033 2148
imp 3917 1735
imp 4573 89
imp 4574 89
imp 4572 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4571 4589
imp 4590 89
imp 4567 4591
imp 4592 89
imp 4562 4593
imp 4531 4594
all 4595
all 4596
spec 2120 4155 2451
spec 4597 168 4598
spec 4530 17 4599
spec 4494 5 4600
= 4466 1
= 1 2123
subst 4603 4155 4262 4384 4381
+ 4196 17
spec 4406 17 4407
= 4466 4199
refl 4464
law 4608
subst 4607 168 4196 4220 4609
subst 4602 4605 4262 4606 4610
subst 4602 4262 4155 4604 4611
mp 4465 4601 4612
mp 2200 4613 2451
mp 3402 4463 4614
mp 2200 4615 2451
subst 104 3340 2317 3371 4616
intro 4617
intro 4618
gen 4619
gen 4620
gen 4621
mp 2323 3339 4622
intro 4623
= 381 347
imp 4625 89
all 4626
imp 4627 89
+ 352 112
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 341 4637
imp 4638 89
imp 4639 89
imp 259 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
spec 1031 112 2451
= 304 112
imp 4652 89
all 4653
imp 4654 89
imp 4655 1461
= 113 241
imp 4657 89
all 4658
imp 4659 89
= 1771 305
imp 1503 1823
imp 4662 89
imp 4663 89
imp 4661 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4660 4678
imp 4679 89
imp 4656 4680
imp 4681 89
= 3768 127
imp 4683 89
all 4684
imp 4685 89
imp 4686 2043
= 128 382
imp 4688 89
all 4689
imp 4690 89
= 1467 334
= 304 1159
imp 4693 89
all 4694
imp 4695 89
+ 1164 241
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4704 89
imp 1155 4705
imp 4706 89
imp 4707 89
imp 259 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 2643
imp 4717 89
imp 4718 89
imp 4692 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4691 4733
imp 4734 89
imp 4687 4735
imp 4736 89
= 1097 241
imp 4738 89
all 4739
imp 4740 89
= 112 0
imp 4741 4742
= 3677 344
imp 4744 89
all 4745
imp 4746 89
= 3682 260
* 59 344
= 4749 17
imp 4750 89
imp 410 4751
imp 4752 89
imp 4753 89
imp 3707 4754
imp 4755 89
imp 4756 89
imp 1147 4757
imp 4758 89
imp 4759 89
imp 4748 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4747 4774
imp 4775 89
imp 4743 4776
imp 4777 89
* 64 112
= 4779 17
+ 127 241
= 4781 382
+ 241 382
= 4783 344
= 3768 1513
imp 4785 89
all 4786
imp 4787 89
+ 1518 382
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 1510 4797
imp 4798 89
imp 4799 89
imp 259 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
= 381 1045
imp 4809 89
all 4810
imp 4811 89
+ 1050 112
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 89
imp 1042 4821
imp 4822 89
imp 4823 89
imp 259 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
= 1095 112
+ 306 1
= 4834 382
imp 4835 89
all 4836
imp 4837 89
imp 4838 1102
= 1104 305
imp 4840 89
all 4841
imp 4842 89
= 1109 1035
v n16
= 169 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 299
all 4850
all 4851
* 3813 5
s 4853
= 304 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 241
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4867 89
imp 4852 4868
imp 4869 89
imp 4870 89
imp 259 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 1193
imp 4880 89
imp 4881 89
imp 4844 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4843 4896
imp 4897 89
imp 4839 4898
imp 4899 89
imp 4833 4900
imp 4832 4901
imp 1094 4902
imp 4808 4903
imp 4784 4904
+ 382 344
= 4906 305
= 1097 1478
imp 4908 89
all 4909
imp 4910 89
+ 1483 344
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 1475 4920
imp 4921 89
imp 4922 89
imp 259 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
= 381 1513
imp 4932 89
all 4933
imp 4934 89
+ 1518 112
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 89
imp 1510 4944
imp 4945 89
imp 4946 89
imp 259 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
= 1539 127
+ 1043 1
= 4957 344
imp 4958 89
all 4959
imp 4960 89
= 241 0
imp 4961 4962
+ 344 1
= 4964 334
imp 4965 89
all 4966
imp 4967 89
+ 260 112
= 4969 1156
v n17
= 169 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 299
all 4976
all 4977
s 1111
* 4979 5
s 4980
= 304 4981
imp 4982 89
all 4983
imp 4984 89
* 1 4981
+ 4986 241
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
imp 4994 89
imp 4978 4995
imp 4996 89
imp 4997 89
imp 259 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
= 343 1122
imp 5007 89
all 5008
imp 5009 89
+ 1127 127
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 1118 5019
imp 5020 89
imp 5021 89
imp 259 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
* 59 334
= 5031 17
imp 5032 89
imp 410 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 89
imp 5006 5039
imp 5040 89
imp 5041 89
imp 4970 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 4968 5056
imp 5057 89
imp 4963 5058
imp 5059 89
imp 4956 5060
imp 4955 5061
imp 1820 5062
imp 4931 5063
imp 4907 5064
all 5065
+ 344 305
= 5067 334
= 381 1478
imp 5069 89
all 5070
imp 5071 89
+ 1483 112
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5080 89
imp 1475 5081
imp 5082 89
imp 5083 89
imp 259 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
+ 1511 1
= 5093 305
imp 5094 89
all 5095
imp 5096 89
= 382 0
imp 5097 5098
+ 305 1
= 5100 260
imp 5101 89
all 5102
imp 5103 89
+ 1035 112
= 5105 1119
v n18
= 169 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 299
all 5112
all 5113
s 4845
* 5115 5
s 5116
= 304 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 241
= 17 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
imp 5130 89
imp 5114 5131
imp 5132 89
imp 5133 89
imp 259 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
= 343 4854
imp 5143 89
all 5144
imp 5145 89
+ 4859 127
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 4852 5155
imp 5156 89
imp 5157 89
imp 259 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
* 59 260
= 5167 17
imp 5168 89
imp 410 5169
imp 5170 89
imp 5171 89
imp 5166 5172
imp 5173 89
imp 5174 89
imp 5142 5175
imp 5176 89
imp 5177 89
imp 5106 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5104 5192
imp 5193 89
imp 5099 5194
imp 5195 89
imp 2046 5196
imp 5092 5197
imp 1538 5198
imp 4716 5199
imp 5068 5200
all 5201
all 5202
+ 1476 1
= 5204 334
imp 5205 89
all 5206
imp 5207 89
= 344 0
imp 5208 5209
+ 334 1
= 5211 1035
imp 5212 89
all 5213
imp 5214 89
+ 1156 112
= 5216 1148
v n19
= 169 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 299
all 5223
all 5224
s 4971
* 5226 5
s 5227
= 304 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 241
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
imp 5225 5242
imp 5243 89
imp 5244 89
imp 259 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
= 343 4981
imp 5254 89
all 5255
imp 5256 89
+ 4986 127
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 4978 5266
imp 5267 89
imp 5268 89
imp 259 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
* 59 1035
= 5278 17
imp 5279 89
imp 410 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 5253 5286
imp 5287 89
imp 5288 89
imp 5217 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5215 5303
imp 5304 89
imp 5210 5305
imp 5306 89
imp 4750 5307
imp 410 5308
imp 3707 5309
imp 1147 5310
imp 4748 5311
all 5312
all 5313
all 5314
+ 1157 1
= 5316 260
imp 5317 89
all 5318
imp 5319 89
imp 5320 1102
+ 260 1
= 5322 1156
imp 5323 89
all 5324
imp 5325 89
+ 1119 112
= 5327 1111
v n20
= 169 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 299
all 5334
all 5335
s 5107
* 5337 5
s 5338
= 304 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 241
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5336 5353
imp 5354 89
imp 5355 89
imp 259 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
= 343 5117
imp 5365 89
all 5366
imp 5367 89
+ 5122 127
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5376 89
imp 5114 5377
imp 5378 89
imp 5379 89
imp 259 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 1190
imp 5389 89
imp 5390 89
imp 5364 5391
imp 5392 89
imp 5393 89
imp 5328 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5326 5408
imp 5409 89
imp 5321 5410
imp 5411 89
imp 1096 5412
imp 410 5413
imp 1184 5414
imp 4879 5415
imp 4844 5416
all 5417
all 5418
all 5419
all 5420
= 1033 1156
+ 1120 1
= 5423 382
imp 5424 89
all 5425
imp 5426 89
imp 5427 1102
= 1104 1119
imp 5429 89
all 5430
imp 5431 89
= 1109 4845
v n21
= 169 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 299
all 5439
all 5440
s 5218
* 5442 5
s 5443
= 304 5444
imp 5445 89
all 5446
imp 5447 89
* 1 5444
+ 5449 241
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
imp 5457 89
imp 5441 5458
imp 5459 89
imp 5460 89
imp 259 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 1193
imp 5470 89
imp 5471 89
imp 5433 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5432 5486
imp 5487 89
imp 5428 5488
imp 5489 89
imp 1096 5490
imp 410 5491
imp 1094 5492
imp 5006 5493
imp 5422 5494
all 5495
all 5496
all 5497
all 5498
all 5499
spec 1225 382 2451
spec 5500 127 5501
spec 5421 112 5502
spec 5315 241 5503
spec 5203 17 5504
spec 5066 1 5505
spec 4905 5 5506
= 4783 1
+ 382 241
= 1 5509
+ 1 382
= 1104 5511
spec 15 241 2451
spec 5512 127 5513
refl 1686
law 5515
subst 5510 1686 4781 5514 5516
subst 5508 1686 382 2451 5517
mp 4782 5507 5518
mp 1070 5519 2451
mp 4648 5520 2451
mp 1094 5521 2451
* 5 17
* 5523 127
= 5524 1
* 59 112
= 1686 382
imp 1101 4742
imp 1184 4754
imp 5529 89
imp 5530 89
imp 1147 5531
imp 5532 89
imp 5533 89
imp 1110 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 1108 5548
imp 5549 89
imp 5528 5550
imp 5551 89
= 4834 344
imp 5553 89
all 5554
imp 5555 89
imp 5556 1102
= 4964 305
imp 5558 89
all 5559
imp 5560 89
= 4969 1035
imp 5030 1190
imp 5563 89
imp 5564 89
imp 4879 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5561 5582
imp 5583 89
imp 5557 5584
imp 5585 89
= 5509 344
= 381 308
imp 5588 89
all 5589
imp 5590 89
+ 313 112
= 17 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5591 5597
imp 5598 89
imp 5599 89
imp 302 5600
imp 5601 89
imp 5602 89
imp 259 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
* 70 127
= 5612 112
imp 5611 5613
imp 1070 5614
imp 4808 5615
imp 5587 5616
imp 5586 5617
= 4957 305
imp 5619 89
all 5620
imp 5621 89
imp 5622 4962
= 5100 334
imp 5624 89
all 5625
imp 5626 89
= 5105 1156
imp 5166 5036
imp 5629 89
imp 5630 89
imp 5006 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5627 5648
imp 5649 89
imp 5623 5650
imp 5651 89
+ 344 382
= 5653 305
imp 4832 4956
imp 1538 5655
imp 4931 5656
imp 5654 5657
imp 5652 5658
all 5659
= 5093 334
imp 5661 89
all 5662
imp 5663 89
imp 5664 5098
= 5211 260
imp 5666 89
all 5667
imp 5668 89
= 5216 1119
imp 5277 5172
imp 5671 89
imp 5672 89
imp 5142 5673
imp 5674 89
imp 5675 89
imp 5670 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5669 5690
imp 5691 89
imp 5665 5692
imp 5693 89
+ 305 344
= 5695 334
imp 4955 2046
imp 3707 5697
imp 4716 5698
imp 5696 5699
imp 5694 5700
all 5701
all 5702
= 5204 260
imp 5704 89
all 5705
imp 5706 89
imp 5707 5209
= 5322 1035
imp 5709 89
all 5710
imp 5711 89
= 5327 1148
imp 5388 5283
imp 5714 89
imp 5715 89
imp 5253 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5712 5733
imp 5734 89
imp 5708 5735
imp 5736 89
imp 410 4750
imp 1184 5738
imp 1147 5739
imp 1110 5740
imp 5737 5741
all 5742
all 5743
all 5744
= 5316 1035
imp 5746 89
all 5747
imp 5748 89
imp 5749 1102
+ 1035 1
= 5751 1156
imp 5752 89
all 5753
imp 5754 89
+ 1148 112
= 5756 1111
= 343 5228
imp 5758 89
all 5759
imp 5760 89
+ 5233 127
= 17 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5761 5767
imp 5768 89
imp 5769 89
imp 5225 5770
imp 5771 89
imp 5772 89
imp 259 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 1190
imp 5782 89
imp 5783 89
imp 5364 5784
imp 5785 89
imp 5786 89
imp 5757 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5755 5801
imp 5802 89
imp 5750 5803
imp 5804 89
imp 5030 1443
imp 4879 5806
imp 5562 5807
imp 5805 5808
all 5809
all 5810
all 5811
all 5812
imp 5006 1444
imp 5422 5814
imp 5490 5815
all 5816
all 5817
all 5818
all 5819
all 5820
spec 1453 382 2451
spec 5821 241 5822
spec 5813 112 5823
spec 5745 127 5824
spec 5703 17 5825
spec 5660 5 5826
spec 5618 1 5827
mp 5552 5828 2451
mp 5527 5829 2451
mp 1070 5830 2451
mp 1094 5831 2451
mp 4648 5832 2451
* 5 112
* 1 5834
* 69 127
= 1 5836
= 5836 1
* 5523 1
* 5 70
= 5839 5840
spec 86 1 2451
spec 85 5 5842
spec 5841 112 5843
* 1 127
= 5836 5845
= 70 3365
spec 66 5 2451
spec 5847 1 5848
refl 5526
law 5850
subst 5846 59 64 5849 5851
subst 5838 4779 5835 5844 5852
subst 5837 5526 5835 5853 5851
subst 5525 5835 5526 5854 5844
subst 5525 5526 17 5833 5855
mp 4780 5522 5856
mp 4778 2451 5857
intro 5858
gen 5859
mp 4650 4651 5860
intro 5861
dne 5862
mp 4737 2451 5863
intro 5864
gen 5865
mp 4650 4651 5866
intro 5867
dne 5868
mp 4682 2451 5869
intro 5870
gen 5871
mp 4650 4651 5872
intro 5873
dne 5874
intro 5875
intro 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 2121 4624 5881
intro 5882
s 383
+ 5884 1
= 5885 303
imp 5886 89
all 5887
imp 5888 89
imp 5889 4742
= 304 383
imp 5891 89
all 5892
imp 5893 89
= 3117 1043
= 304 3823
imp 5896 89
all 5897
imp 5898 89
+ 3828 241
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 3820 5908
imp 5909 89
imp 5910 89
imp 259 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 3181 4754
imp 5920 89
imp 5921 89
imp 5919 5922
imp 5923 89
imp 5924 89
imp 5895 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5894 5939
imp 5940 89
imp 5890 5941
imp 5942 89
imp 5889 191
imp 5919 3735
imp 5945 89
imp 5946 89
imp 5895 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5894 5961
imp 5962 89
imp 5944 5963
imp 5964 89
imp 5965 2609
imp 5943 5966
s 345
+ 5968 1
= 5969 383
imp 5970 89
all 5971
imp 5972 89
imp 5973 1461
= 3768 345
imp 5975 89
all 5976
imp 5977 89
= 3773 1511
= 169 4979
imp 5980 89
all 5981
imp 5982 89
imp 5983 299
all 5984
all 5985
s 1120
* 5987 5
s 5988
= 304 5989
imp 5990 89
all 5991
imp 5992 89
* 1 5989
+ 5994 241
= 17 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
imp 6002 89
imp 5986 6003
imp 6004 89
imp 6005 89
imp 259 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 3848 1544
imp 6015 89
imp 6016 89
imp 6014 6017
imp 6018 89
imp 6019 89
imp 5979 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 5978 6034
imp 6035 89
imp 5974 6036
imp 6037 89
imp 5973 191
imp 6014 3954
imp 6040 89
imp 6041 89
imp 5979 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 5978 6056
imp 6057 89
imp 6039 6058
imp 6059 89
imp 6060 104
imp 6038 6061
all 6062
s 306
+ 6064 1
= 6065 112
imp 6066 89
all 6067
imp 6068 89
imp 6069 1461
= 113 306
imp 6071 89
all 6072
imp 6073 89
= 1771 1476
= 169 5115
imp 6076 89
all 6077
imp 6078 89
imp 6079 299
all 6080
all 6081
s 3813
* 6083 5
s 6084
= 304 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 241
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6082 6099
imp 6100 89
imp 6101 89
imp 259 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 1823
imp 6111 89
imp 6112 89
imp 6075 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6074 6127
imp 6128 89
imp 6070 6129
imp 6130 89
imp 6069 191
imp 6110 1848
imp 6133 89
imp 6134 89
imp 6075 6135
imp 6136 89
imp 6137 89
all 6138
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
imp 6074 6149
imp 6150 89
imp 6132 6151
imp 6152 89
imp 6153 104
imp 6131 6154
all 6155
all 6156
spec 1874 342 2451
spec 6157 380 6158
spec 6063 17 6159
spec 5967 8 6160
mp 2074 6161 2451
= 3768 241
imp 6163 89
all 6164
imp 6165 89
imp 6166 2043
= 3677 382
imp 6168 89
all 6169
imp 6170 89
= 3682 334
imp 3707 2050
imp 6173 89
imp 6174 89
imp 4716 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6171 6192
imp 6193 89
imp 6167 6194
imp 6195 89
= 3768 303
imp 6197 89
all 6198
imp 6199 89
imp 6200 191
= 304 382
imp 6202 89
all 6203
imp 6204 89
= 3117 334
imp 4716 3735
imp 6207 89
imp 6208 89
imp 6206 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6205 6223
imp 6224 89
imp 6201 6225
imp 6226 89
= 25 0
imp 5889 6228
+ 382 127
* 59 6230
= 6231 17
imp 6232 89
imp 410 6233
imp 6234 89
imp 6235 89
imp 3181 6236
imp 6237 89
imp 6238 89
imp 5919 6239
imp 6240 89
imp 6241 89
imp 5895 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 5894 6256
imp 6257 89
imp 6229 6258
imp 6259 89
imp 6227 6260
imp 6196 6261
imp 1101 1461
imp 1147 3920
imp 6264 89
imp 6265 89
imp 1110 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 1108 6280
imp 6281 89
imp 6263 6282
imp 6283 89
= 1097 383
imp 6285 89
all 6286
imp 6287 89
imp 6288 191
= 3768 344
imp 6290 89
all 6291
imp 6292 89
= 3773 260
imp 1147 3954
imp 6295 89
imp 6296 89
imp 6294 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6293 6311
imp 6312 89
imp 6289 6313
imp 6314 89
imp 5973 216
imp 3848 1692
imp 6317 89
imp 6318 89
imp 6014 6319
imp 6320 89
imp 6321 89
imp 5979 6322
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
imp 6333 89
all 6334
imp 6335 89
imp 5978 6336
imp 6337 89
imp 6316 6338
imp 6339 89
imp 6315 6340
imp 6284 6341
all 6342
= 4834 112
imp 6344 89
all 6345
imp 6346 89
imp 6347 1461
= 113 305
imp 6349 89
all 6350
imp 6351 89
= 1771 1035
imp 4879 1823
imp 6354 89
imp 6355 89
imp 6353 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6352 6370
imp 6371 89
imp 6348 6372
imp 6373 89
= 4834 380
imp 6375 89
all 6376
imp 6377 89
imp 6378 191
= 381 305
imp 6380 89
all 6381
imp 6382 89
= 1912 1035
imp 4879 1951
imp 6385 89
imp 6386 89
imp 6384 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6383 6401
imp 6402 89
imp 6379 6403
imp 6404 89
= 6065 380
imp 6406 89
all 6407
imp 6408 89
imp 6409 216
= 381 306
imp 6411 89
all 6412
imp 6413 89
= 1912 1476
imp 6110 2010
imp 6416 89
imp 6417 89
imp 6415 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6414 6432
imp 6433 89
imp 6410 6434
imp 6435 89
imp 6405 6436
imp 6374 6437
all 6438
all 6439
spec 2036 127 2451
spec 6440 112 6441
spec 6343 5 6442
spec 6262 1 6443
mp 1568 6444 2451
mp 1642 6445 2451
mp 1716 6162 6446
intro 6447
intro 6448
intro 6449
gen 6450
gen 6451
gen 6452
gen 6453
gen 6454
mp 2083 5883 6455
intro 6456
s 380
+ 6458 1
= 6459 17
imp 6460 89
all 6461
imp 6462 89
imp 6463 191
= 25 380
imp 6465 89
all 6466
imp 6467 89
= 1033 383
= 304 1923
imp 6470 89
all 6471
imp 6472 89
+ 1928 241
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6473 6479
imp 6480 89
imp 6481 89
imp 1920 6482
imp 6483 89
imp 6484 89
imp 259 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 1735
imp 6494 89
imp 6495 89
imp 6469 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6468 6510
imp 6511 89
imp 6464 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
all 6517
imp 2041 6518
all 6519
imp 471 191
imp 6228 89
all 6522
imp 6523 89
= 1033 0
= 304 246
imp 6526 89
all 6527
imp 6528 89
+ 251 241
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 89
imp 450 6538
imp 6539 89
imp 6540 89
imp 259 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 1735
imp 6550 89
imp 6551 89
imp 6525 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6524 6566
imp 6567 89
imp 6521 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
all 6573
ind 2041
imp 235 238
imp 216 89
all 6577
imp 6578 89
= 240 0
imp 6549 419
imp 6581 89
imp 6582 89
imp 6580 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6579 6597
imp 6598 89
imp 6576 6599
imp 6600 89
spec 6571 0 2451
imp 235 6601
spec 442 0 2451
spec 6603 1 6604
= 0 1
imp 6606 89
imp 6607 235
imp 97 6608
spec 210 0 2451
spec 6609 1 6610
spec 97 1 2451
mp 97 6611 6612
refl 0
law 6614
subst 191 0 1 2451 6615
mp 191 2451 6616
intro 6617
mp 6607 6613 6618
mp 235 6605 6619
mp 6601 6602 6620
intro 6621
mp 6573 2451 6622
intro 6623
imp 235 1231
imp 6549 1880
imp 6626 89
imp 6627 89
imp 6580 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6579 6642
imp 6643 89
imp 6625 6644
imp 6645 89
spec 6571 51 2451
= 1 5
refl 1
law 6649
subst 6648 1 0 2451 6650
spec 1312 0 2451
subst 6646 0 1 6651 6652
mp 6646 6647 6653
intro 6654
mp 6573 2451 6655
intro 6656
mp 192 6624 6657
intro 6658
dne 6659
gen 6660
mp 6574 6575 6661
spec 198 1 2451
mp 192 6663 2451
= 1973 112
imp 6665 89
all 6666
imp 6667 89
imp 6668 191
= 113 342
imp 6670 89
all 6671
imp 6672 89
= 1771 345
imp 2007 1848
imp 6675 89
imp 6676 89
imp 6674 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6673 6691
imp 6692 89
imp 6669 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 2115 89
all 6699
= 304 17
imp 6701 89
all 6702
imp 6703 89
imp 6704 191
= 25 241
imp 6706 89
all 6707
imp 6708 89
= 1033 305
imp 1503 1735
imp 6711 89
imp 6712 89
imp 6710 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6709 6727
imp 6728 89
imp 6705 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
spec 6734 1 2451
= 1644 127
imp 6736 89
all 6737
imp 6738 89
imp 6739 191
= 128 303
imp 6741 89
all 6742
imp 6743 89
= 1467 306
imp 1685 4471
imp 6746 89
imp 6747 89
imp 6745 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6744 6762
imp 6763 89
imp 6740 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 304 380
imp 6770 89
all 6771
imp 6772 89
imp 6773 191
= 381 241
imp 6775 89
all 6776
imp 6777 89
= 1912 305
imp 1503 1951
imp 6780 89
imp 6781 89
imp 6779 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6778 6796
imp 6797 89
imp 6774 6798
imp 6799 89
imp 6800 89
all 6801
= 3768 17
imp 6803 89
all 6804
imp 6805 89
imp 6806 191
= 25 382
imp 6808 89
all 6809
imp 6810 89
= 1033 334
imp 4716 1735
imp 6813 89
imp 6814 89
imp 6812 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6811 6829
imp 6830 89
imp 6807 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
spec 6836 6 2451
= 5885 241
imp 6838 89
all 6839
imp 6840 89
imp 6841 191
= 3677 383
imp 6843 89
all 6844
imp 6845 89
= 3682 1043
imp 3707 1618
imp 6848 89
imp 6849 89
imp 5919 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6846 6867
imp 6868 89
imp 6842 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6739 216
imp 1538 1692
imp 6876 89
imp 6877 89
imp 1685 6878
imp 6879 89
imp 6880 89
imp 6745 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6744 6895
imp 6896 89
imp 6875 6897
imp 6898 89
spec 6872 8 2451
= 5885 5
imp 6901 89
all 6902
imp 6903 89
= 18 0
imp 6904 6905
= 8 383
imp 6907 89
all 6908
imp 6909 89
= 240 1043
* 59 5509
= 6912 17
imp 6913 89
imp 410 6914
imp 6915 89
imp 6916 89
imp 372 6917
imp 6918 89
imp 6919 89
imp 5919 6920
imp 6921 89
imp 6922 89
imp 6911 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6910 6937
imp 6938 89
imp 6906 6939
imp 6940 89
= 1 127
refl 112
law 6943
subst 6942 112 168 2451 6944
= 3768 342
imp 6946 89
all 6947
imp 6948 89
imp 6949 191
= 343 382
imp 6951 89
all 6952
imp 6953 89
= 1578 334
imp 4716 1621
imp 6956 89
imp 6957 89
imp 6955 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6954 6972
imp 6973 89
imp 6950 6974
imp 6975 89
= 5885 342
imp 6977 89
all 6978
imp 6979 89
imp 6980 6228
= 343 383
imp 6982 89
all 6983
imp 6984 89
= 1578 1043
imp 1614 6236
imp 6987 89
imp 6988 89
imp 5919 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 6985 7006
imp 7007 89
imp 6981 7008
imp 7009 89
imp 6976 7010
imp 4737 7011
imp 4741 1461
imp 1147 3710
imp 7014 89
imp 7015 89
imp 4748 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 4747 7030
imp 7031 89
imp 7013 7032
imp 7033 89
= 1097 303
imp 7035 89
all 7036
imp 7037 89
imp 7038 191
= 304 344
imp 7040 89
all 7041
imp 7042 89
= 3117 260
imp 1147 3735
imp 7045 89
imp 7046 89
imp 7044 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7043 7061
imp 7062 89
imp 7039 7063
imp 7064 89
= 5969 303
imp 7066 89
all 7067
imp 7068 89
imp 7069 216
= 304 345
imp 7071 89
all 7072
imp 7073 89
= 3117 1511
imp 3181 1692
imp 7076 89
imp 7077 89
imp 6014 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7074 7095
imp 7096 89
imp 7070 7097
imp 7098 89
imp 7065 7099
imp 7034 7100
all 7101
spec 6440 17 6441
spec 7102 5 7103
spec 7012 1 7104
mp 4682 7105 2451
mp 6800 7106 2451
subst 6941 168 112 6945 7107
mp 6899 6900 7108
intro 7109
mp 6874 2451 7110
intro 7111
gen 7112
mp 6802 6837 7113
intro 7114
dne 7115
mp 6769 2451 7116
intro 7117
gen 7118
mp 6700 6735 7119
intro 7120
dne 7121
mp 6698 2451 7122
intro 7123
gen 7124
mp 196 6664 7125
intro 7126
dne 7127
mp 6517 2451 7128
intro 7129
+ 283 1
= 7131 5
imp 7132 89
all 7133
imp 7134 89
imp 7135 1231
= 8 168
imp 7137 89
all 7138
imp 7139 89
= 240 303
= 169 1511
imp 7142 89
all 7143
imp 7144 89
imp 7145 299
all 7146
all 7147
* 6064 5
s 7149
= 304 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 241
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 7148 7164
imp 7165 89
imp 7166 89
imp 259 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 1880
imp 7176 89
imp 7177 89
imp 7141 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7140 7192
imp 7193 89
imp 7136 7194
imp 7195 89
spec 6515 51 2451
= 6459 5
imp 7198 89
all 7199
imp 7200 89
imp 7201 1231
= 8 380
imp 7203 89
all 7204
imp 7205 89
= 240 383
imp 6493 1880
imp 7208 89
imp 7209 89
imp 7207 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7206 7224
imp 7225 89
imp 7202 7226
imp 7227 89
spec 1312 6 2451
subst 7228 0 1 6651 7229
mp 7196 7197 7230
intro 7231
mp 6517 2451 7232
intro 7233
mp 192 7130 7234
intro 7235
dne 7236
gen 7237
intro 7238
gen 7239
mp 6520 6662 7240
mp 2042 6457 7241
intro 7242
imp 1765 89
= 112 17
imp 7245 89
= 17 112
imp 7247 89
imp 2609 89
= 343 5
imp 7250 89
all 7251
imp 7252 89
imp 7249 7253
imp 853 7254
spec 210 17 2451
spec 7255 112 7256
= 304 5
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
= 8 241
imp 7263 89
all 7264
imp 7265 89
imp 7262 7266
spec 1316 112 2451
spec 7267 17 7268
mp 7244 7269 2451
mp 1770 7257 7270
subst 2668 17 112 2451 2670
mp 7245 2451 7272
intro 7273
mp 7248 7271 7274
imp 1648 6905
imp 1614 6917
imp 7277 89
imp 7278 89
imp 1685 7279
imp 7280 89
imp 7281 89
imp 1650 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 785 7296
imp 7297 89
imp 7276 7298
imp 7299 89
imp 1572 1461
imp 1503 2970
imp 7302 89
imp 7303 89
imp 1579 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 1577 7318
imp 7319 89
imp 7301 7320
imp 7321 89
imp 1460 2043
imp 1503 2643
imp 7324 89
imp 7325 89
imp 1468 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 1466 7340
imp 7341 89
imp 7323 7342
imp 7343 89
= 4495 241
imp 6166 4742
imp 4716 4757
imp 7347 89
imp 7348 89
imp 6172 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 6171 7363
imp 7364 89
imp 7346 7365
imp 7366 89
= 113 0
imp 5889 7368
+ 344 127
* 59 7370
= 7371 17
imp 7372 89
imp 410 7373
imp 7374 89
imp 7375 89
imp 3181 7376
imp 7377 89
imp 7378 89
imp 5919 7379
imp 7380 89
imp 7381 89
imp 5895 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 5894 7396
imp 7397 89
imp 7369 7398
imp 7399 89
imp 6227 7400
imp 7367 7401
imp 7345 7402
+ 303 17
= 7404 382
imp 7405 6342
all 7406
+ 383 17
= 7408 344
imp 5556 1461
imp 5030 1544
imp 7411 89
imp 7412 89
imp 4879 7413
imp 7414 89
imp 7415 89
imp 5562 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 5561 7430
imp 7431 89
imp 7410 7432
imp 7433 89
= 4834 345
imp 7435 89
all 7436
imp 7437 89
imp 7438 191
= 1097 305
imp 7440 89
all 7441
imp 7442 89
+ 1511 112
= 7444 1035
= 343 5989
imp 7446 89
all 7447
imp 7448 89
+ 5994 127
= 17 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
imp 7457 89
imp 5986 7458
imp 7459 89
imp 7460 89
imp 259 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 1618
imp 7470 89
imp 7471 89
imp 4879 7472
imp 7473 89
imp 7474 89
imp 7445 7475
imp 7476 89
imp 7477 89
all 7478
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
imp 7443 7489
imp 7490 89
imp 7439 7491
imp 7492 89
= 6065 345
imp 7494 89
all 7495
imp 7496 89
imp 7497 216
= 1097 306
imp 7499 89
all 7500
imp 7501 89
= 7444 1476
imp 7469 1692
imp 7504 89
imp 7505 89
imp 6110 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7502 7523
imp 7524 89
imp 7498 7525
imp 7526 89
imp 7493 7527
imp 7434 7528
imp 7409 7529
all 7530
all 7531
= 1455 305
= 4957 127
imp 7534 89
all 7535
imp 7536 89
imp 7537 1461
= 128 334
imp 7539 89
all 7540
imp 7541 89
= 1467 1156
imp 5006 1547
imp 7544 89
imp 7545 89
imp 7543 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7542 7560
imp 7561 89
imp 7538 7562
imp 7563 89
= 4957 342
imp 7565 89
all 7566
imp 7567 89
imp 7568 191
= 343 334
imp 7570 89
all 7571
imp 7572 89
= 1578 1156
imp 5006 1621
imp 7575 89
imp 7576 89
imp 7574 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7573 7591
imp 7592 89
imp 7569 7593
imp 7594 89
+ 1921 1
= 7596 342
imp 7597 89
all 7598
imp 7599 89
imp 7600 216
= 343 1043
imp 7602 89
all 7603
imp 7604 89
= 1578 1157
= 169 5226
imp 7607 89
all 7608
imp 7609 89
imp 7610 299
all 7611
all 7612
s 4979
* 7614 5
s 7615
= 304 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 241
= 17 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
imp 7629 89
imp 7613 7630
imp 7631 89
imp 7632 89
imp 259 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 1695
imp 7642 89
imp 7643 89
imp 7606 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7605 7658
imp 7659 89
imp 7601 7660
imp 7661 89
imp 7595 7662
imp 7564 7663
imp 7533 7664
all 7665
all 7666
all 7667
spec 1723 127 2451
spec 7668 112 7669
spec 7532 1 7670
spec 7407 17 7671
spec 7403 5 7672
mp 1908 7673 2451
mp 7344 7674 2451
mp 7322 7675 2451
mp 7300 2451 7676
intro 7677
gen 7678
mp 1910 7275 7679
intro 7680
dne 7681
mp 2031 2451 7682
intro 7683
imp 1648 191
imp 1685 1621
imp 7686 89
imp 7687 89
imp 1650 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 785 7702
imp 7703 89
imp 7685 7704
imp 7705 89
= 1 18
= 13 51
= 381 112
imp 7709 89
all 7710
imp 7711 89
imp 7712 1231
= 113 112
imp 7714 89
all 7715
imp 7716 89
= 1771 382
imp 1820 1288
imp 7719 89
imp 7720 89
imp 1070 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7717 7738
imp 7739 89
imp 7713 7740
imp 7741 89
imp 7712 1461
imp 1070 1823
imp 7744 89
imp 7745 89
imp 7718 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7717 7760
imp 7761 89
imp 7743 7762
imp 7763 89
= 343 127
imp 7765 89
all 7766
imp 7767 89
imp 7768 2043
= 128 127
imp 7770 89
all 7771
imp 7772 89
= 1467 344
imp 1796 2643
imp 7775 89
imp 7776 89
imp 7774 7777
imp 7778 89
imp 7779 89
all 7780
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
imp 7773 7791
imp 7792 89
imp 7769 7793
imp 7794 89
imp 7768 191
imp 1796 4471
imp 7797 89
imp 7798 89
imp 7774 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7773 7813
imp 7814 89
imp 7796 7815
imp 7816 89
= 17 1
imp 7817 7818
imp 7795 7819
= 304 241
imp 7821 89
all 7822
imp 7823 89
imp 7824 1461
= 3677 241
imp 7826 89
all 7827
imp 7828 89
= 3682 305
imp 1503 3710
imp 7831 89
imp 7832 89
imp 7830 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7829 7847
imp 7848 89
imp 7825 7849
imp 7850 89
imp 7824 191
imp 1503 6850
imp 7853 89
imp 7854 89
imp 7830 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7829 7869
imp 7870 89
imp 7852 7871
imp 7872 89
imp 7873 104
imp 7851 7874
all 7875
= 3768 112
imp 7877 89
all 7878
imp 7879 89
imp 7880 1461
= 113 382
imp 7882 89
all 7883
imp 7884 89
= 1771 334
imp 4716 1823
imp 7887 89
imp 7888 89
imp 7886 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7885 7903
imp 7904 89
imp 7881 7905
imp 7906 89
imp 7880 191
imp 4716 1848
imp 7909 89
imp 7910 89
imp 7886 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7885 7925
imp 7926 89
imp 7908 7927
imp 7928 89
imp 7929 104
imp 7907 7930
all 7931
all 7932
spec 1874 17 2451
spec 7933 17 7934
spec 7876 5 7935
spec 7820 51 7936
subst 2664 112 17 2451 2451
mp 7764 7937 7938
spec 1901 17 2451
mp 7742 7939 7940
subst 2932 5 51 7941 3325
= 231 51
imp 1642 191
imp 1572 7944
imp 6833 191
imp 6806 7946
all 7947
spec 1760 112 2451
spec 7948 168 7949
spec 7945 1 7950
= 7 342
imp 7952 89
all 7953
imp 7954 89
subst 6942 112 17 2451 6944
spec 92 168 2451
subst 7955 17 112 7956 7957
mp 1906 7951 7958
mp 1972 7959 2451
subst 6648 1 0 7960 6650
subst 7943 0 1 7961 2779
subst 7708 51 5 7942 7962
refl 8
law 7964
subst 7707 8 51 7963 7965
imp 7955 1231
= 1578 127
imp 1614 1288
imp 7969 89
imp 7970 89
imp 1258 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7253 7988
imp 7989 89
imp 7967 7990
imp 7991 89
= 380 193
subst 7993 17 112 7956 4222
spec 1901 168 2451
subst 7992 168 380 7994 7995
subst 7706 51 8 7966 7996
mp 2031 2451 7997
intro 7998
mp 7246 7684 7999
intro 8000
dne 8001
mp 2031 2451 8002
intro 8003
= 13 0
imp 1460 191
imp 1503 4471
imp 8007 89
imp 8008 89
imp 1468 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 1466 8023
imp 8024 89
imp 8006 8025
imp 8026 89
imp 8027 191
imp 1460 8028
spec 7948 17 7949
spec 8029 5 8030
mp 1765 8031 2451
mp 1844 8032 2451
subst 2932 5 0 8033 3325
= 2 0
= 113 380
imp 8036 89
all 8037
imp 8038 89
imp 853 7261
imp 1460 8040
= 3768 5
imp 8042 89
all 8043
imp 8044 89
imp 108 8045
imp 6806 8046
all 8047
spec 125 380 2451
spec 8048 17 8049
spec 8041 168 8050
mp 1765 8051 2451
spec 102 17 2451
mp 8039 8052 8053
mp 1906 7951 8054
mp 1972 8055 2451
subst 6648 1 0 8056 6650
add0 0
law 8058
subst 8035 0 1 8057 8059
subst 8005 0 5 8034 8060
subst 7707 8 0 8061 7965
= 1644 5
imp 8063 89
all 8064
imp 8065 89
imp 8066 238
= 8 303
imp 8068 89
all 8069
imp 8070 89
= 240 306
imp 1685 419
imp 8073 89
imp 8074 89
imp 8072 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8071 8089
imp 8090 89
imp 8067 8091
imp 8092 89
imp 8066 8093
spec 442 380 2451
spec 8094 168 8095
= 1644 6
imp 8097 89
all 8098
imp 8099 89
imp 7261 8100
spec 175 380 2451
spec 8101 17 8102
mp 1765 8103 2451
mp 1977 8096 8104
subst 7706 0 8 8062 8105
mp 2031 2451 8106
intro 8107
mp 7244 8004 8108
intro 8109
dne 8110
intro 8111
intro 8112
gen 8113
gen 8114
gen 8115
gen 8116
mp 2037 7243 8117
intro 8118
spec 1031 1 2451
= 169 17
imp 8121 89
all 8122
imp 8123 89
imp 8124 1231
= 25 17
imp 8126 89
all 8127
imp 8128 89
= 1033 241
imp 1094 1288
imp 8131 89
imp 8132 89
imp 333 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8129 8150
imp 8151 89
imp 8125 8152
imp 8153 89
* 52 51
= 8155 1
= 2620 5
= 4204 17
= 1283 5
imp 8159 7742
imp 1341 8160
imp 1437 8161
imp 1437 8162
imp 8158 8163
= 4206 112
= 304 385
imp 8166 89
all 8167
imp 8168 89
+ 390 241
= 17 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
imp 8177 89
imp 379 8178
imp 8179 89
imp 8180 89
imp 259 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
= 343 385
imp 8190 89
all 8191
imp 8192 89
+ 390 127
= 17 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
imp 8201 89
imp 379 8202
imp 8203 89
imp 8204 89
imp 259 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 7768 1231
imp 1538 1288
imp 8215 89
imp 8216 89
imp 1796 8217
imp 8218 89
imp 8219 89
imp 7774 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 7773 8234
imp 8235 89
imp 8214 8236
imp 8237 89
imp 1284 8238
imp 1341 8239
imp 8213 8240
imp 8189 8241
imp 8165 8242
all 8243
+ 127 0
= 8245 127
imp 7824 1231
imp 3707 1288
imp 8248 89
imp 8249 89
imp 1503 8250
imp 8251 89
imp 8252 89
imp 7830 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 7829 8267
imp 8268 89
imp 8247 8269
imp 8270 89
imp 1284 8271
imp 1341 8272
imp 372 8273
imp 1258 8274
imp 8246 8275
all 8276
all 8277
= 3768 382
imp 8279 89
all 8280
imp 8281 89
imp 8282 1231
= 1104 382
imp 8284 89
all 8285
imp 8286 89
= 1109 334
imp 1184 1288
imp 8289 89
imp 8290 89
imp 4716 8291
imp 8292 89
imp 8293 89
imp 8288 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8287 8308
imp 8309 89
imp 8283 8310
imp 8311 89
imp 1284 8312
imp 410 8313
imp 1094 8314
imp 333 8315
imp 8130 8316
all 8317
all 8318
all 8319
= 1097 344
imp 8321 89
all 8322
imp 8323 89
imp 8324 1102
= 4964 344
imp 8326 89
all 8327
imp 8328 89
= 4969 260
imp 1147 5565
imp 8331 89
imp 8332 89
imp 8330 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8329 8347
imp 8348 89
imp 8325 8349
imp 8350 89
imp 1096 8351
imp 410 8352
imp 1820 8353
imp 1070 8354
imp 7718 8355
all 8356
all 8357
all 8358
all 8359
imp 1096 4900
imp 410 8361
imp 1094 8362
imp 1796 8363
imp 2094 8364
all 8365
all 8366
all 8367
all 8368
all 8369
spec 1225 5 2451
spec 8370 5 8371
spec 8360 51 8372
spec 8320 0 8373
spec 8278 1 8374
spec 8244 1 8375
spec 8164 51 8376
add0 5
law 8378
mp 8157 8377 8379
mp 987 8380 2451
mp 987 8381 2451
mp 462 8382 2451
* 5 51
* 8384 51
= 8385 1
spec 53 1 2451
= 8385 52
refl 8155
law 8389
subst 8388 52 1 8387 8390
subst 8386 52 1 8387 8391
mp 8156 8383 8392
mp 8154 2451 8393
intro 8394
gen 8395
mp 1030 8120 8396
intro 8397
dne 8398
gen 8399
mp 1902 8119 8400
intro 8401
imp 5611 89
all 8403
spec 1031 127 2451
= 127 112
imp 410 89
all 8407
spec 1031 17 2451
= 241 127
= 69 193
imp 8411 89
all 8412
= 59 0
imp 8414 89
spec 198 59 2451
= 0 59
imp 235 6607
spec 189 0 2451
spec 8418 59 8419
= 231 148
imp 8421 89
all 8422
imp 8423 89
imp 235 8424
imp 716 8425
spec 478 5 2451
spec 8426 1 8427
imp 4955 235
spec 1726 382 2451
spec 8429 5 8430
mp 1820 8431 2451
mp 471 8428 8432
imp 4648 235
spec 1726 112 2451
spec 8434 1 8435
mp 410 8436 2451
mp 235 8433 8437
mp 475 8420 8438
= 1 69
refl 59
law 8441
subst 8440 59 0 2451 8442
mp 8417 8439 8443
intro 8444
mp 8415 8416 8445
= 382 241
* 382 193
* 241 193
= 8448 8449
* 344 193
= 8451 8448
= 344 382
imp 8452 8453
* 305 193
= 8455 221
= 305 5
imp 8456 8457
all 8458
spec 229 382 2451
spec 8459 241 8460
spec 8454 1 8461
* 344 1
* 382 1
= 8463 8464
* 344 572
= 8466 1
* 69 382
* 241 69
* 572 344
= 8470 1
= 127 1
* 69 241
* 572 382
= 8474 1
* 17 241
* 5 8476
* 382 572
= 1 8478
= 8478 1
* 241 5523
* 17 112
* 382 8482
= 8483 1
* 241 17
* 5 8485
* 382 112
* 17 8487
= 8488 70
* 1 382
= 8464 8490
spec 66 241 2451
spec 8491 17 8492
refl 8486
law 8494
subst 8489 8485 8476 8493 8495
* 5 241
* 8497 17
* 17 382
* 8499 1
* 17 8464
= 8500 8501
* 148 1
* 112 59
= 8503 8504
all 8505
spec 86 5 2451
spec 8506 241 8507
spec 8502 17 8508
* 241 5
* 8510 17
* 382 17
* 8512 112
= 8513 4374
spec 8491 5 8492
refl 8511
law 8516
subst 8514 8510 8497 8515 8517
= 1 8513
* 8512 1
* 382 70
= 8520 8521
* 344 5
* 8523 1
* 344 59
= 8524 8525
all 8526
spec 86 241 2451
spec 8527 5 8528
spec 8522 17 8529
subst 8519 8511 8481 8530 8517
subst 8484 8511 8498 8518 8531
subst 8484 8498 8486 8509 8532
subst 8484 8486 8477 8496 8533
= 8478 8464
= 480 4374
spec 66 17 2451
spec 8536 5 8537
refl 8469
law 8539
subst 8535 69 5523 8538 8540
subst 8480 8481 8477 8534 8541
subst 8479 8469 8477 8542 8540
* 5523 241
* 8482 1
* 17 480
= 8545 8546
spec 8506 17 8507
spec 8547 241 8548
= 8474 8490
refl 8473
law 8551
subst 8550 69 5523 8538 8552
subst 8475 8544 8477 8549 8553
subst 8475 8477 8469 8543 8554
= 1 8474
= 3768 1478
imp 8557 89
all 8558
imp 8559 89
+ 1483 382
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 8568 89
imp 1475 8569
imp 8570 89
imp 8571 89
imp 259 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
= 7370 305
+ 305 241
= 8582 334
= 1097 1159
imp 8584 89
all 8585
imp 8586 89
+ 1164 344
= 17 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
imp 8595 89
imp 1155 8596
imp 8597 89
imp 8598 89
imp 259 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
* 480 382
= 8608 127
imp 5611 8609
imp 8580 8610
imp 8607 8611
imp 8583 8612
imp 5694 8613
+ 334 382
= 8615 260
= 4834 1122
imp 8617 89
all 8618
imp 8619 89
+ 1127 305
= 17 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
imp 8628 89
imp 1118 8629
imp 8630 89
imp 8631 89
imp 259 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
= 4749 241
imp 4832 8641
imp 1184 8642
imp 8640 8643
imp 8616 8644
imp 5737 8645
all 8646
= 305 0
imp 5749 8648
* 59 1156
= 8650 17
imp 8651 89
imp 410 8652
imp 8653 89
imp 8654 89
imp 5781 8655
imp 8656 89
imp 8657 89
imp 5364 8658
imp 8659 89
imp 8660 89
imp 5757 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 5755 8675
imp 8676 89
imp 8649 8677
imp 8678 89
+ 260 344
= 8680 1035
imp 4955 1186
imp 5030 8682
imp 4879 8683
imp 8681 8684
imp 8679 8685
all 8686
all 8687
= 5423 1156
imp 8689 89
all 8690
imp 8691 89
= 334 0
imp 8692 8693
+ 1156 1
= 8695 1119
imp 8696 89
all 8697
imp 8698 89
+ 1111 112
= 8700 4845
= 343 5339
imp 8702 89
all 8703
imp 8704 89
+ 5344 127
= 17 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
imp 8713 89
imp 5336 8714
imp 8715 89
imp 8716 89
imp 259 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
* 59 1119
= 8726 17
imp 8727 89
imp 410 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
imp 8733 89
imp 5469 8734
imp 8735 89
imp 8736 89
imp 8701 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8699 8751
imp 8752 89
imp 8694 8753
imp 8754 89
imp 410 5032
imp 5166 8756
imp 5006 8757
imp 5628 8758
imp 8755 8759
all 8760
all 8761
all 8762
+ 3813 1
= 8764 1119
imp 8765 89
all 8766
imp 8767 89
imp 8768 1102
+ 1119 1
= 8770 1148
imp 8771 89
all 8772
imp 8773 89
+ 4845 112
= 8775 4971
v n22
= 169 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 299
all 8782
all 8783
s 5329
* 8785 5
s 8786
= 304 8787
imp 8788 89
all 8789
imp 8790 89
* 1 8787
+ 8792 241
= 17 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8791 8798
imp 8799 89
imp 8800 89
imp 8784 8801
imp 8802 89
imp 8803 89
imp 259 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
= 343 5444
imp 8813 89
all 8814
imp 8815 89
+ 5449 127
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 5441 8825
imp 8826 89
imp 8827 89
imp 259 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 1190
imp 8837 89
imp 8838 89
imp 8812 8839
imp 8840 89
imp 8841 89
imp 8776 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8774 8856
imp 8857 89
imp 8769 8858
imp 8859 89
imp 5277 1443
imp 5142 8861
imp 5670 8862
imp 8860 8863
all 8864
all 8865
all 8866
all 8867
+ 4979 1
= 8869 382
imp 8870 89
all 8871
imp 8872 89
imp 8873 1102
= 1104 1111
imp 8875 89
all 8876
imp 8877 89
= 1109 5107
v n23
= 169 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 299
all 8885
all 8886
s 5434
* 8888 5
s 8889
= 304 8890
imp 8891 89
all 8892
imp 8893 89
* 1 8890
+ 8895 241
= 17 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
imp 8903 89
imp 8887 8904
imp 8905 89
imp 8906 89
imp 259 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 1193
imp 8916 89
imp 8917 89
imp 8879 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8878 8932
imp 8933 89
imp 8874 8934
imp 8935 89
= 1033 1148
imp 5253 1444
imp 8937 8938
imp 8936 8939
all 8940
all 8941
all 8942
all 8943
all 8944
spec 1453 305 2451
spec 8945 344 8946
spec 8868 241 8947
spec 8763 127 8948
spec 8688 112 8949
spec 8647 17 8950
spec 8614 5 8951
mp 5652 8952 2451
mp 8581 8953 2451
mp 8580 8954 2451
mp 1796 8955 2451
mp 372 8956 2451
subst 8556 8473 112 8957 8552
subst 8472 8473 8469 8555 8958
imp 5622 5098
imp 5006 5175
imp 8961 89
imp 8962 89
imp 5628 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 5627 8977
imp 8978 89
imp 8960 8979
imp 8980 89
imp 5664 5209
imp 5142 5286
imp 8983 89
imp 8984 89
imp 5670 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 5669 8999
imp 9000 89
imp 8982 9001
imp 9002 89
* 480 344
= 9004 127
imp 5611 9005
imp 8580 9006
imp 8607 9007
imp 8583 9008
imp 9003 9009
imp 5707 8648
imp 5388 8655
imp 9012 89
imp 9013 89
imp 5253 9014
imp 9015 89
imp 9016 89
imp 5713 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 5712 9031
imp 9032 89
imp 9011 9033
imp 9034 89
= 1185 241
imp 4832 9036
imp 1184 9037
imp 8640 9038
imp 8616 9039
imp 9035 9040
all 9041
imp 5749 8693
imp 5781 8731
imp 9044 89
imp 9045 89
imp 5364 9046
imp 9047 89
imp 9048 89
imp 5757 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 5755 9063
imp 9064 89
imp 9043 9065
imp 9066 89
imp 4955 5032
imp 5030 9068
imp 4879 9069
imp 8681 9070
imp 9067 9071
all 9072
all 9073
= 260 0
imp 8692 9075
* 59 1148
= 9077 17
imp 9078 89
imp 410 9079
imp 9080 89
imp 9081 89
imp 8725 9082
imp 9083 89
imp 9084 89
imp 5469 9085
imp 9086 89
imp 9087 89
imp 8701 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 8699 9102
imp 9103 89
imp 9076 9104
imp 9105 89
imp 410 5168
imp 5166 9107
imp 5006 9108
imp 5628 9109
imp 9106 9110
all 9111
all 9112
all 9113
spec 8868 382 8947
spec 9114 127 9115
spec 9074 112 9116
spec 9042 17 9117
spec 9010 5 9118
mp 8981 9119 2451
mp 8581 9120 2451
mp 8580 9121 2451
mp 1796 9122 2451
mp 372 9123 2451
subst 8471 112 8469 8959 9124
* 5 8499
= 1 8470
* 5523 382
spec 8547 382 8548
* 1 344
= 8470 9130
refl 8468
law 9132
subst 9131 69 5523 8538 9133
subst 8471 9128 9126 9129 9134
subst 9127 8468 9126 9135 9133
* 382 5523
* 344 8482
= 9138 1
* 5 8512
* 344 112
* 17 9141
= 9142 70
= 8463 9130
spec 66 382 2451
spec 9144 17 9145
refl 9140
law 9147
subst 9143 8512 8499 9146 9148
* 5 382
* 9150 17
* 17 344
* 9152 1
* 17 8463
= 9153 9154
spec 8506 382 8507
spec 9155 17 9156
* 382 5
* 9158 17
* 344 17
* 9160 112
= 9161 4374
spec 9144 5 9145
refl 9159
law 9164
subst 9162 9158 9150 9163 9165
= 1 9161
* 9160 1
* 344 70
= 9168 9169
* 305 5
* 9171 1
* 305 59
= 9172 9173
all 9174
spec 86 382 2451
spec 9175 5 9176
spec 9170 17 9177
subst 9167 9159 9137 9178 9165
subst 9139 9159 9151 9166 9179
subst 9139 9151 9140 9157 9180
subst 9139 9140 9126 9149 9181
= 8466 8463
* 382 69
refl 9184
law 9185
subst 9183 69 5523 8538 9186
subst 8467 9137 9126 9182 9187
subst 8467 9126 8468 9136 9188
subst 8467 8468 8469 9125 9189
subst 8465 69 193 2451 9190
mp 8450 8462 9191
mp 8447 2451 9192
intro 9193
gen 9194
mp 8413 8446 9195
intro 9196
dne 9197
mp 8410 2451 9198
intro 9199
gen 9200
mp 8408 8409 9201
intro 9202
dne 9203
mp 8406 2451 9204
intro 9205
gen 9206
mp 8404 8405 9207
intro 9208
dne 9209
mp 7245 2451 9210
intro 9211
gen 9212
mp 8404 8405 9213
intro 9214
dne 9215
mp 37 2451 9216
intro 9217
gen 9218
mp 1769 7270 9219
intro 9220
dne 9221
mp 104 2451 9222
intro 9223
spec 8029 1 8030
mp 1765 9225 2451
mp 1869 9226 2451
subst 6648 1 0 9227 6650
subst 7818 0 1 9228 8033
mp 104 2451 9229
intro 9230
mp 7244 9224 9231
intro 9232
dne 9233
intro 9234
intro 9235
gen 9236
gen 9237
gen 9238
gen 9239
mp 1875 8402 9240
intro 9241
mp 1732 2451 2451
intro 9243
intro 9244
mp 1755 2451 9245
intro 9246
dne 9247
mp 1731 9248 2451
intro 9249
intro 9250
gen 9251
gen 9252
gen 9253
mp 1761 9242 9254
intro 9255
imp 1368 235
all 9257
imp 1726 9258
all 9259
imp 1341 235
all 9261
ind 1726
spec 1343 1 2451
mp 1341 9264 2451
subst 6648 1 51 9265 6650
spec 466 0 2451
subst 235 51 1 9266 9267
intro 9268
gen 9269
mp 9262 9263 9270
= 169 345
imp 9272 89
all 9273
imp 9274 89
imp 9275 299
all 9276
all 9277
* 1643 5
s 9279
= 381 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 112
= 17 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
imp 9293 89
imp 9278 9294
imp 9295 89
imp 9296 89
imp 259 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
= 5 529
imp 9306 89
imp 410 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9305 9312
spec 1412 5 2451
spec 9313 1 9314
mp 1368 9315 2451
subst 2932 5 1403 2451 3325
= 231 380
imp 9318 89
all 9319
imp 9320 89
= 231 342
imp 9322 89
all 9323
imp 9324 89
= 231 786
imp 9326 89
all 9327
imp 9328 89
imp 235 9329
imp 9325 9330
spec 478 168 2451
spec 9331 1 9332
spec 466 17 2451
mp 9321 9333 9334
imp 410 235
spec 9336 1 2451
mp 1402 9337 2451
mp 235 9335 9338
subst 235 1403 5 9317 9339
intro 9340
mp 1404 2451 2451
intro 9342
intro 9343
mp 1406 2451 9344
intro 9345
dne 9346
mp 1404 9341 9347
intro 9348
mp 1402 2451 2451
intro 9350
intro 9351
mp 1406 2451 9352
intro 9353
dne 9354
mp 1402 9349 9355
intro 9356
mp 1407 9357 2451
mp 471 2451 9358
intro 9359
gen 9360
mp 1409 9316 9361
intro 9362
dne 9363
intro 9364
gen 9365
intro 9366
gen 9367
mp 9260 9271 9368
mp 1727 9256 9369
intro 9370
imp 5889 6905
imp 3181 6917
imp 9373 89
imp 9374 89
imp 5919 9375
imp 9376 89
imp 9377 89
imp 5895 9378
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
imp 5894 9392
imp 9393 89
imp 9372 9394
imp 9395 89
+ 112 17
= 9397 0
imp 5973 9398
* 59 5653
= 9400 17
imp 9401 89
imp 410 9402
imp 9403 89
imp 9404 89
imp 3848 9405
imp 9406 89
imp 9407 89
imp 6014 9408
imp 9409 89
imp 9410 89
imp 5979 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 5978 9425
imp 9426 89
imp 9399 9427
imp 9428 89
imp 7497 6580
* 59 5695
= 9431 17
imp 9432 89
imp 410 9433
imp 9434 89
imp 9435 89
imp 7469 9436
imp 9437 89
imp 9438 89
imp 6110 9439
imp 9440 89
imp 9441 89
imp 7503 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 7502 9456
imp 9457 89
imp 9430 9458
imp 9459 89
* 303 1
* 384 9461
* 9462 240
* 345 17
= 9463 9464
* 306 112
s 9466
+ 9467 1
= 9468 7150
imp 9469 89
all 9470
imp 9471 89
+ 7155 9466
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
imp 7148 9481
imp 9482 89
imp 9483 89
imp 259 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
* 1043 127
s 9493
+ 9494 1
= 9495 1923
imp 9496 89
all 9497
imp 9498 89
+ 1928 9493
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 89
imp 1920 9508
imp 9509 89
imp 9510 89
imp 259 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
* 1511 241
s 9520
+ 9521 1
= 9522 1589
imp 9523 89
all 9524
imp 9525 89
+ 1594 9520
= 17 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9526 9532
imp 9533 89
imp 9534 89
imp 1586 9535
imp 9536 89
imp 9537 89
imp 259 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
+ 383 303
= 9547 345
+ 345 383
= 9549 306
* 1476 382
s 9551
+ 9552 1
= 9553 1660
imp 9554 89
all 9555
imp 9556 89
+ 1665 9551
= 17 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 89
imp 1657 9566
imp 9567 89
imp 9568 89
imp 259 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
= 381 1923
imp 9578 89
all 9579
imp 9580 89
+ 1928 112
= 17 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
imp 9589 89
imp 1920 9590
imp 9591 89
imp 9592 89
imp 259 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
* 9464 1
* 9602 1686
= 9603 9466
= 7596 306
imp 9605 89
all 9606
imp 9607 89
= 1686 0
imp 9608 9609
= 4834 1043
imp 9611 89
all 9612
imp 9613 89
+ 1476 112
= 9615 1157
= 343 6085
imp 9617 89
all 9618
imp 9619 89
+ 6090 127
= 17 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9620 9626
imp 9627 89
imp 9628 89
imp 6082 9629
imp 9630 89
imp 9631 89
imp 259 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
+ 334 305
* 59 9641
= 9642 17
imp 9643 89
imp 410 9644
imp 9645 89
imp 9646 89
imp 9640 9647
imp 9648 89
imp 9649 89
imp 7641 9650
imp 9651 89
imp 9652 89
imp 9616 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9614 9667
imp 9668 89
imp 9610 9669
imp 9670 89
imp 9604 9671
imp 9601 9672
imp 9546 9673
imp 9577 9674
imp 9550 9675
+ 306 345
= 9677 1043
* 1157 344
s 9679
+ 9680 1
= 9681 3823
imp 9682 89
all 9683
imp 9684 89
+ 3828 9679
= 17 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 9693 89
imp 3820 9694
imp 9695 89
imp 9696 89
imp 259 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
= 381 1589
imp 9706 89
all 9707
imp 9708 89
+ 1594 112
= 17 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 89
imp 1586 9718
imp 9719 89
imp 9720 89
imp 259 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
= 6912 9493
+ 1587 1
= 9731 1043
imp 9732 89
all 9733
imp 9734 89
= 5509 0
imp 9735 9736
= 4957 1511
imp 9738 89
all 9739
imp 9740 89
+ 1157 112
= 9742 1120
= 169 5337
imp 9744 89
all 9745
imp 9746 89
imp 9747 299
all 9748
all 9749
s 5115
* 9751 5
s 9752
= 304 9753
imp 9754 89
all 9755
imp 9756 89
* 1 9753
+ 9758 241
= 17 9759
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 9757 9764
imp 9765 89
imp 9766 89
imp 9750 9767
imp 9768 89
imp 9769 89
imp 259 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
= 343 7616
imp 9779 89
all 9780
imp 9781 89
+ 7621 127
= 17 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
imp 9790 89
imp 7613 9791
imp 9792 89
imp 9793 89
imp 259 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
+ 260 334
* 59 9803
= 9804 17
imp 9805 89
imp 410 9806
imp 9807 89
imp 9808 89
imp 9802 9809
imp 9810 89
imp 9811 89
imp 9778 9812
imp 9813 89
imp 9814 89
imp 9743 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9741 9829
imp 9830 89
imp 9737 9831
imp 9832 89
imp 9730 9833
imp 9729 9834
imp 3181 9835
imp 9705 9836
imp 9678 9837
all 9838
+ 1043 306
= 9840 1511
= 381 1660
imp 9842 89
all 9843
imp 9844 89
+ 1665 112
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9853 89
imp 1657 9854
imp 9855 89
imp 9856 89
imp 259 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
+ 1658 1
= 9866 1511
imp 9867 89
all 9868
imp 9869 89
= 5653 0
imp 9870 9871
= 5093 1476
imp 9873 89
all 9874
imp 9875 89
+ 1120 112
= 9877 3813
= 169 5442
imp 9879 89
all 9880
imp 9881 89
imp 9882 299
all 9883
all 9884
s 5226
* 9886 5
s 9887
= 304 9888
imp 9889 89
all 9890
imp 9891 89
* 1 9888
+ 9893 241
= 17 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9892 9899
imp 9900 89
imp 9901 89
imp 9885 9902
imp 9903 89
imp 9904 89
imp 259 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
= 343 9753
imp 9914 89
all 9915
imp 9916 89
+ 9758 127
= 17 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
imp 9925 89
imp 9750 9926
imp 9927 89
imp 9928 89
imp 259 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
+ 1035 260
* 59 9938
= 9939 17
imp 9940 89
imp 410 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
imp 9946 89
imp 9913 9947
imp 9948 89
imp 9949 89
imp 9878 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9876 9964
imp 9965 89
imp 9872 9966
imp 9967 89
imp 9401 9968
imp 9865 9969
imp 3848 9970
imp 6014 9971
imp 9841 9972
all 9973
all 9974
+ 3821 1
= 9976 1476
imp 9977 89
all 9978
imp 9979 89
= 5695 0
imp 9980 9981
= 5204 1157
imp 9983 89
all 9984
imp 9985 89
+ 3813 112
= 9987 4979
= 169 8785
imp 9989 89
all 9990
imp 9991 89
imp 9992 299
all 9993
all 9994
s 5337
* 9996 5
s 9997
= 304 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 241
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
imp 10011 89
imp 9995 10012
imp 10013 89
imp 10014 89
imp 259 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
= 343 9888
imp 10024 89
all 10025
imp 10026 89
+ 9893 127
= 17 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10027 10033
imp 10034 89
imp 10035 89
imp 9885 10036
imp 10037 89
imp 10038 89
imp 259 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
+ 1156 1035
* 59 10048
= 10049 17
imp 10050 89
imp 410 10051
imp 10052 89
imp 10053 89
imp 10047 10054
imp 10055 89
imp 10056 89
imp 10023 10057
imp 10058 89
imp 10059 89
imp 9988 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 9986 10074
imp 10075 89
imp 9982 10076
imp 10077 89
imp 9432 10078
imp 410 10079
imp 7469 10080
imp 6110 10081
imp 7503 10082
all 10083
all 10084
all 10085
+ 5987 1
= 10087 1157
imp 10088 89
all 10089
imp 10090 89
imp 10091 1102
= 5316 1120
imp 10093 89
all 10094
imp 10095 89
+ 4979 112
= 10097 5115
= 169 8888
imp 10099 89
all 10100
imp 10101 89
imp 10102 299
all 10103
all 10104
s 5442
* 10106 5
s 10107
= 304 10108
imp 10109 89
all 10110
imp 10111 89
* 1 10108
+ 10113 241
= 17 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10112 10119
imp 10120 89
imp 10121 89
imp 10105 10122
imp 10123 89
imp 10124 89
imp 259 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
= 343 9998
imp 10134 89
all 10135
imp 10136 89
+ 10003 127
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 9995 10146
imp 10147 89
imp 10148 89
imp 259 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 1190
imp 10158 89
imp 10159 89
imp 10133 10160
imp 10161 89
imp 10162 89
imp 10098 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10096 10177
imp 10178 89
imp 10092 10179
imp 10180 89
imp 1096 10181
imp 410 10182
imp 9640 10183
imp 7641 10184
imp 9616 10185
all 10186
all 10187
all 10188
all 10189
= 1033 1120
+ 6083 1
= 10192 382
imp 10193 89
all 10194
imp 10195 89
imp 10196 1102
= 1104 3813
imp 10198 89
all 10199
imp 10200 89
= 1109 5226
s 8777
= 169 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 299
all 10208
all 10209
s 8785
* 10211 5
s 10212
= 304 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 241
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
imp 10226 89
imp 10210 10227
imp 10228 89
imp 10229 89
imp 259 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 1193
imp 10239 89
imp 10240 89
imp 10202 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10201 10255
imp 10256 89
imp 10197 10257
imp 10258 89
imp 1096 10259
imp 410 10260
imp 1094 10261
imp 9778 10262
imp 10191 10263
all 10264
all 10265
all 10266
all 10267
all 10268
spec 1225 345 2451
spec 10269 383 10270
spec 10190 240 10271
spec 10086 303 10272
spec 9975 9464 10273
spec 9839 384 10274
spec 9676 9461 10275
= 9549 1
+ 383 241
s 10278
+ 345 382
s 10280
= 10281 193
refl 10279
law 10283
subst 10282 10278 344 2451 10284
+ 51 4783
+ 51 10286
= 1 10281
= 10281 1
+ 10286 51
+ 51 4906
+ 10291 51
= 10292 1
+ 4783 51
+ 51 10294
+ 4906 51
+ 51 10296
= 10297 231
= 10296 1
+ 51 382
+ 241 10300
+ 382 231
+ 51 1104
= 10302 10303
+ 344 8
+ 5 4964
= 10305 10306
all 10307
spec 34 241 2451
spec 10308 51 10309
spec 10304 382 10310
+ 241 2215
+ 382 2483
= 10313 1104
+ 1 344
= 4964 10315
spec 15 382 2451
spec 10316 51 10317
refl 10312
law 10319
subst 10314 2215 10300 10318 10320
+ 4906 1
+ 382 4964
= 10322 10323
+ 344 5
+ 10325 1
= 10326 10305
all 10327
spec 23 241 2451
spec 10328 382 10329
spec 10324 51 10330
subst 10299 10312 10301 10321 10331
subst 10299 10301 10286 10311 10332
refl 10295
law 10334
subst 10298 10294 10286 10333 10335
+ 10291 1
+ 51 10322
= 10337 10338
spec 2703 4783 2704
spec 10339 51 10340
subst 10293 10295 10287 10336 10341
s 10286
= 1 10292
+ 10286 0
s 10345
+ 10291 0
s 10347
= 10348 193
add0 10286
law 10350
refl 10346
law 10352
subst 10349 10345 10286 10351 10353
addS 10286 0
law 10355
subst 10293 10346 10343 10354 10356
refl 10290
law 10358
subst 10344 10290 10343 10357 10359
= 10280 1
+ 10300 241
+ 51 344
+ 10363 382
= 10364 1
+ 51 5509
+ 51 5653
= 10367 231
spec 10316 241 10317
refl 10366
law 10370
subst 10368 5509 4783 10369 10371
+ 10363 1
+ 51 4964
= 10373 10374
spec 2703 382 2704
spec 10375 241 10376
subst 10365 10366 10286 10372 10377
= 10280 5511
= 345 1
= 1 2483
= 2483 1
+ 382 0
s 10383
+ 344 0
s 10385
= 10386 193
add0 382
law 10388
refl 10384
law 10390
subst 10387 10383 382 10389 10391
addS 382 0
law 10393
subst 10382 10384 383 10392 10394
refl 2215
law 10396
subst 10381 2215 383 10395 10397
subst 10380 2215 10300 10318 10398
refl 10278
law 10400
subst 10379 383 10300 10399 10401
subst 10361 10362 10286 10378 10402
subst 10282 10278 10286 10403 10284
subst 10289 10343 10290 10360 10404
subst 10289 10290 10287 10342 10405
subst 10288 10279 10287 10406 10284
+ 51 241
+ 10300 10408
+ 10363 10300
= 10410 1
+ 382 10408
+ 51 10412
+ 344 10300
+ 51 10414
= 10415 231
= 10414 1
+ 344 231
= 10418 10374
+ 305 8
+ 5 5100
= 10420 10421
all 10422
spec 34 382 2451
spec 10423 51 10424
spec 10419 241 10425
subst 10417 10366 10286 10372 10426
refl 10413
law 10428
subst 10416 10412 10286 10427 10429
spec 10375 10408 10376
subst 10411 10413 10287 10430 10431
+ 10300 303
+ 10363 383
= 10434 10373
= 383 1
spec 5512 51 5513
= 1 2215
= 2215 1
+ 241 0
s 10440
= 10384 193
add0 241
law 10443
refl 10441
law 10445
subst 10442 10440 241 10444 10446
addS 241 0
law 10448
subst 10439 10441 303 10447 10449
refl 2338
law 10451
subst 10438 2338 303 10450 10452
subst 10436 2338 10408 10437 10453
refl 10433
law 10455
subst 10435 303 10408 10454 10456
+ 1 383
= 9549 10458
refl 9547
law 10460
subst 10459 383 10300 10399 10461
subst 10277 10433 10409 10457 10462
subst 10277 10409 10287 10432 10463
subst 10277 10287 10279 10407 10464
subst 10277 10279 345 10285 10465
mp 9548 10276 10466
* 1476 112
s 10468
+ 10469 1
= 10470 1660
imp 10471 89
all 10472
imp 10473 89
+ 1665 10468
= 17 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10474 10480
imp 10481 89
imp 10482 89
imp 1657 10483
imp 10484 89
imp 10485 89
imp 259 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 5092 10494
spec 1027 344 2451
spec 10495 17 10496
mp 1796 10497 2451
mp 9546 10467 10498
* 1511 112
s 10500
+ 10501 1
= 10502 1589
imp 10503 89
all 10504
imp 10505 89
+ 1594 10500
= 17 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10506 10512
imp 10513 89
imp 10514 89
imp 1586 10515
imp 10516 89
imp 10517 89
imp 259 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 4955 10526
spec 1027 382 2451
spec 10527 5 10528
mp 1820 10529 2451
mp 9519 10499 10530
* 1043 112
s 10532
+ 10533 1
= 10534 1923
imp 10535 89
all 10536
imp 10537 89
+ 1928 10532
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 89
imp 1920 10547
imp 10548 89
imp 10549 89
imp 259 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 4832 10558
spec 1027 241 2451
spec 10559 1 10560
mp 5611 10561 2451
mp 9492 10531 10562
* 9464 384
* 10564 1686
= 10565 1
* 5 9461
* 10567 127
* 383 10568
* 384 1
* 10570 112
* 303 10571
+ 10569 10572
* 17 384
* 10574 241
* 345 10575
* 9464 5
* 10577 127
* 383 10578
+ 10576 10579
= 10580 1
* 383 17
* 303 17
+ 10582 10583
* 345 112
* 383 112
+ 10585 10586
* 193 112
= 10587 10588
= 1 305
= 1 10280
subst 10591 10278 344 2451 10401
refl 344
law 10593
subst 10590 344 10278 10592 10594
= 10587 1
+ 8476 8499
+ 17 10597
+ 17 10598
* 10279 17
* 10281 112
= 1 10601
= 10601 1
* 10287 17
+ 51 10291
* 10605 112
= 10606 1
* 10286 17
+ 3347 10608
* 10291 112
+ 4357 10610
= 10611 1
+ 17 10608
+ 112 10610
= 10614 113
= 10610 1
* 4783 17
+ 3347 10617
* 4906 112
+ 4357 10619
= 10620 1
+ 17 10617
+ 112 10619
= 10623 113
= 10619 1
+ 8485 8512
+ 8487 9141
= 10627 1
+ 8476 8512
* 112 382
+ 10630 9141
+ 10630 1
= 10631 10632
refl 10629
law 10634
subst 10633 8512 8499 9146 10635
+ 1 9141
= 10627 10637
refl 10626
law 10639
subst 10638 8485 8476 8493 10640
subst 10628 10629 10597 10636 10641
* 4906 1
+ 8464 8463
= 10643 10644
* 10325 1
+ 8463 59
= 10646 10647
all 10648
spec 80 241 2451
spec 10649 382 10650
spec 10645 17 10651
subst 10625 10626 10597 10642 10652
refl 10622
law 10654
subst 10624 10617 10597 10653 10655
+ 1 10619
= 10620 10657
refl 10618
law 10659
subst 10658 3347 17 4362 10660
subst 10621 10622 10598 10656 10661
* 10291 1
+ 55 10643
= 10663 10664
spec 2759 4783 2760
spec 10665 17 10666
subst 10616 10618 10598 10662 10667
refl 10613
law 10669
subst 10615 10608 10598 10668 10670
+ 1 10610
= 10611 10672
refl 10609
law 10674
subst 10673 3347 17 4362 10675
subst 10612 10613 10599 10671 10676
* 10605 1
+ 55 10663
= 10678 10679
spec 2759 10286 2760
spec 10680 17 10681
subst 10607 10609 10599 10677 10682
= 10601 4374
refl 10600
law 10685
subst 10684 10279 10287 10406 10686
subst 10603 10604 10599 10683 10687
subst 10602 10600 10599 10688 10686
+ 17 8499
+ 17 8476
+ 10690 10691
* 112 344
+ 112 10693
+ 112 10630
+ 10694 10695
= 10696 1
+ 8499 10691
+ 17 10698
+ 10693 10695
+ 112 10700
= 10701 113
= 10700 1
+ 8499 8476
+ 17 10704
+ 10693 10630
+ 112 10706
= 10707 113
+ 10693 1
+ 1 10693
= 10709 10710
spec 15 8499 2451
spec 10711 8476 10712
refl 10705
law 10714
subst 10708 10704 10597 10713 10715
+ 10693 113
+ 112 10709
= 10717 10718
* 127 305
+ 10720 8
+ 10720 1
+ 5 10722
= 10721 10723
all 10724
spec 34 8499 2451
spec 10725 17 10726
spec 10719 8476 10727
subst 10703 10705 10598 10716 10728
refl 10699
law 10730
subst 10702 10698 10598 10729 10731
+ 10694 1
= 10733 10718
spec 4300 8499 4301
spec 10734 10691 10735
subst 10697 10699 10599 10732 10736
+ 10690 10583
+ 10694 10586
= 10739 10733
= 10586 1
* 10408 17
* 10300 112
= 10743 1
+ 3347 8485
+ 4357 8487
= 10746 1
+ 17 8485
+ 112 8487
= 10749 113
refl 10748
law 10751
subst 10750 8485 8476 8493 10752
+ 1 8487
= 10746 10754
refl 10745
law 10756
subst 10755 3347 17 4362 10757
subst 10747 10748 10691 10753 10758
* 10300 1
+ 55 8464
= 10760 10761
spec 2759 241 2760
spec 10762 17 10763
subst 10744 10745 10691 10759 10764
= 10586 4374
refl 10583
law 10767
subst 10766 303 10408 10454 10768
subst 10741 10742 10691 10765 10769
refl 10738
law 10771
subst 10740 10583 10691 10770 10772
+ 1 10586
= 10587 10774
= 10585 1
* 10300 17
* 10363 112
= 10778 1
+ 3347 8512
+ 4357 9141
= 10781 1
+ 17 8512
+ 112 9141
= 10784 113
refl 10783
law 10786
subst 10785 8512 8499 9146 10787
= 10781 10637
refl 10780
law 10790
subst 10789 3347 17 4362 10791
subst 10782 10783 10690 10788 10792
* 10363 1
+ 55 8463
= 10794 10795
spec 2759 382 2760
spec 10796 17 10797
subst 10779 10780 10690 10793 10798
= 10585 4374
refl 10582
law 10801
subst 10800 383 10300 10399 10802
subst 10776 10777 10690 10799 10803
refl 10584
law 10805
subst 10775 10582 10690 10804 10806
subst 10596 10738 10692 10773 10807
subst 10596 10692 10599 10737 10808
subst 10596 10599 10600 10689 10809
subst 10589 10278 344 10595 10810
* 345 1
+ 10812 10579
= 10813 10587
= 1 10575
+ 382 303
= 10816 344
+ 344 383
= 10818 305
* 70 241
= 10820 112
imp 9601 10821
imp 1796 10822
imp 8580 10823
imp 10819 10824
imp 5652 10825
+ 305 345
= 10827 334
= 2045 127
imp 9729 10829
imp 3707 10830
imp 8607 10831
imp 10828 10832
imp 5694 10833
all 10834
+ 334 306
= 10836 260
imp 9865 4750
imp 1184 10838
imp 1147 10839
imp 10837 10840
imp 5737 10841
all 10842
all 10843
imp 410 1186
imp 5030 10845
imp 4879 10846
imp 5562 10847
imp 8679 10848
all 10849
all 10850
all 10851
imp 8692 1102
imp 8725 1190
imp 10854 89
imp 10855 89
imp 5469 10856
imp 10857 89
imp 10858 89
imp 8701 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 8699 10873
imp 10874 89
imp 10853 10875
imp 10876 89
imp 5166 1443
imp 5006 10878
imp 5628 10879
imp 10877 10880
all 10881
all 10882
all 10883
all 10884
= 8764 382
imp 10886 89
all 10887
imp 10888 89
imp 10889 1102
= 1104 1148
imp 10891 89
all 10892
imp 10893 89
= 1109 4971
imp 8812 1193
imp 10896 89
imp 10897 89
imp 10895 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10894 10912
imp 10913 89
imp 10890 10914
imp 10915 89
= 1033 1119
imp 5142 1444
imp 10917 10918
imp 10916 10919
all 10920
all 10921
all 10922
all 10923
all 10924
spec 1453 344 2451
spec 10925 382 10926
spec 10885 127 10927
spec 10852 303 10928
spec 10844 17 10929
spec 10835 5 10930
spec 10826 9461 10931
mp 5586 10932 2451
= 10818 1
subst 10591 10278 10286 10403 10401
= 10818 4964
refl 10816
law 10937
subst 10936 303 10408 10454 10938
subst 10934 10412 10286 10427 10939
subst 10934 10286 10278 10935 10940
subst 10934 10278 344 2451 10941
mp 10817 10933 10942
mp 1796 10943 2451
mp 1820 10944 2451
mp 9492 10945 10562
refl 10568
law 10947
subst 10815 10568 17 10946 10948
* 383 1
+ 10585 10950
= 10951 10587
= 1 10578
= 10278 344
imp 7438 4742
imp 7469 4754
imp 10956 89
imp 10957 89
imp 4879 10958
imp 10959 89
imp 10960 89
imp 7445 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 7443 10975
imp 10976 89
imp 10955 10977
imp 10978 89
= 4957 306
imp 10980 89
all 10981
imp 10982 89
imp 10983 1102
= 4834 334
imp 10985 89
all 10986
imp 10987 89
= 9615 1156
imp 9640 1190
imp 10990 89
imp 10991 89
imp 5006 10992
imp 10993 89
imp 10994 89
imp 10989 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 10988 11009
imp 11010 89
imp 10984 11011
imp 11012 89
= 10280 305
* 9602 127
= 11015 112
imp 4832 11016
imp 9546 11017
imp 8580 11018
imp 11014 11019
imp 11013 11020
= 5093 1043
imp 11022 89
all 11023
imp 11024 89
imp 11025 4962
= 4957 260
imp 11027 89
all 11028
imp 11029 89
= 9742 1119
imp 9802 5036
imp 11032 89
imp 11033 89
imp 5142 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11030 11051
imp 11052 89
imp 11026 11053
imp 11054 89
+ 306 344
= 11056 334
imp 4955 4956
imp 3181 11058
imp 8607 11059
imp 11057 11060
imp 11055 11061
all 11062
= 5204 1511
imp 11064 89
all 11065
imp 11066 89
imp 11067 5098
= 5093 1035
imp 11069 89
all 11070
imp 11071 89
= 9877 1148
imp 9937 5172
imp 11074 89
imp 11075 89
imp 5253 11076
imp 11077 89
imp 11078 89
imp 11073 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11072 11093
imp 11094 89
imp 11068 11095
imp 11096 89
+ 1043 305
= 11098 260
imp 5092 2046
imp 3848 11100
imp 1147 11101
imp 11099 11102
imp 11097 11103
all 11104
all 11105
= 5316 1476
imp 11107 89
all 11108
imp 11109 89
imp 11110 5209
= 5204 1156
imp 11112 89
all 11113
imp 11114 89
= 9987 1111
imp 10047 5283
imp 11117 89
imp 11118 89
imp 5364 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11115 11136
imp 11137 89
imp 11111 11138
imp 11139 89
imp 7469 5738
imp 4879 11141
imp 7445 11142
imp 11140 11143
all 11144
all 11145
all 11146
= 5423 1157
imp 11148 89
all 11149
imp 11150 89
imp 11151 1102
= 5316 1119
imp 11153 89
all 11154
imp 11155 89
= 10097 4845
imp 5469 10160
imp 11158 89
imp 11159 89
imp 11157 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11156 11174
imp 11175 89
imp 11152 11176
imp 11177 89
imp 9640 1443
imp 5006 11179
imp 10989 11180
imp 11178 11181
all 11182
all 11183
all 11184
all 11185
spec 10925 383 10926
spec 11186 112 11187
spec 11147 241 11188
spec 11106 17 11189
spec 11063 384 11190
spec 11021 1 11191
mp 10979 11192 2451
mp 10954 11193 2451
mp 1796 11194 2451
mp 9519 11195 10530
mp 5611 11196 2451
refl 10571
law 11198
subst 10953 10571 17 11197 11199
subst 10952 17 10571 11200 10806
subst 10814 17 10568 10949 11201
subst 10581 10584 9464 10811 11202
* 112 241
* 5 11204
* 1 11205
* 241 382
* 112 11207
* 5 11208
* 1 11209
* 5 10630
* 1 11211
* 5 127
* 1 11213
* 127 241
* 5 11215
* 1 11216
* 127 11207
* 5 11218
* 1 11219
* 127 382
* 5 11221
* 1 11222
+ 11220 11223
+ 11217 11224
+ 11214 11225
+ 11212 11226
+ 11210 11227
+ 11206 11228
+ 5835 11229
= 1 10580
+ 11210 11212
+ 11206 11232
+ 5835 11233
+ 11226 11234
* 17 11207
* 5 11236
* 382 344
* 241 11238
* 17 11239
* 5 11240
* 241 344
* 17 11242
* 5 11243
+ 11241 11244
+ 11237 11245
+ 8477 11246
* 17 127
* 5 11248
* 17 11221
* 5 11250
* 127 11238
* 17 11252
* 5 11253
* 127 344
* 17 11255
* 5 11256
+ 11254 11257
+ 11251 11258
+ 11249 11259
+ 11247 11260
= 11261 1
+ 11212 11225
+ 11210 11263
+ 11206 11264
+ 5835 11265
+ 11214 11266
+ 11257 11246
+ 11254 11268
+ 11251 11269
+ 11249 11270
+ 8477 11271
= 11272 1
+ 11214 11265
+ 5835 11274
+ 8477 11270
+ 11249 11276
+ 11249 1
= 11277 11278
= 11276 1
+ 11214 11264
+ 11206 11281
+ 8477 11269
+ 11251 11283
+ 11251 1
= 11284 11285
= 11283 1
+ 11214 11263
+ 11210 11288
+ 8477 11268
+ 11254 11290
+ 11254 1
= 11291 11292
+ 11257 1
+ 8477 11294
+ 8477 1
+ 11257 11296
= 11295 11297
* 17 10630
+ 11299 8
+ 11299 1
+ 5 11301
= 11300 11302
all 11303
spec 34 11214 2451
spec 11304 11212 11305
spec 11298 11225 11306
refl 11289
law 11308
subst 11293 11288 11227 11307 11309
+ 8477 11292
+ 11254 11296
= 11311 11312
spec 11304 11210 11305
spec 11313 11263 11314
subst 11287 11289 11228 11310 11315
refl 11282
law 11317
subst 11286 11281 11228 11316 11318
+ 8477 11285
+ 11251 11296
= 11320 11321
spec 11304 11206 11305
spec 11322 11264 11323
subst 11280 11282 11229 11319 11324
refl 11275
law 11326
subst 11279 11274 11229 11325 11327
+ 8477 11278
+ 11249 11296
= 11329 11330
spec 11304 5835 11305
spec 11331 11265 11332
subst 11273 11275 11230 11328 11333
+ 11225 11234
+ 11214 11335
+ 11246 11260
+ 8477 11337
= 11338 11296
= 11337 1
+ 11212 11224
+ 11210 11341
+ 11206 11342
+ 5835 11343
+ 11217 11344
+ 11257 11245
+ 11254 11346
+ 11251 11347
+ 11249 11348
+ 11237 11349
= 11350 1
+ 11217 11343
+ 5835 11352
+ 11237 11348
+ 11249 11354
= 11355 11278
= 11354 1
+ 11217 11342
+ 11206 11358
+ 11237 11347
+ 11251 11360
= 11361 11285
= 11360 1
+ 11217 11341
+ 11210 11364
+ 11237 11346
+ 11254 11366
= 11367 11292
+ 11237 11294
+ 11237 1
+ 11257 11370
= 11369 11371
* 112 11238
* 17 11373
+ 11374 8
+ 11374 1
+ 5 11376
= 11375 11377
all 11378
spec 34 11217 2451
spec 11379 11212 11380
spec 11372 11224 11381
refl 11365
law 11383
subst 11368 11364 11263 11382 11384
+ 11237 11292
+ 11254 11370
= 11386 11387
spec 11379 11210 11380
spec 11388 11341 11389
subst 11363 11365 11264 11385 11390
refl 11359
law 11392
subst 11362 11358 11264 11391 11393
+ 11237 11285
+ 11251 11370
= 11395 11396
spec 11379 11206 11380
spec 11397 11342 11398
subst 11357 11359 11265 11394 11399
refl 11353
law 11401
subst 11356 11352 11265 11400 11402
+ 11237 11278
+ 11249 11370
= 11404 11405
spec 11379 5835 11380
spec 11406 11343 11407
subst 11351 11353 11266 11403 11408
+ 11224 11234
+ 11217 11410
+ 11245 11260
+ 11237 11412
= 11413 11370
= 11412 1
+ 11212 11223
+ 11210 11416
+ 11206 11417
+ 5835 11418
+ 11220 11419
+ 11257 11244
+ 11254 11421
+ 11251 11422
+ 11249 11423
+ 11241 11424
= 11425 1
+ 11220 11418
+ 5835 11427
+ 11241 11423
+ 11249 11429
= 11430 11278
= 11429 1
+ 11220 11417
+ 11206 11433
+ 11241 11422
+ 11251 11435
= 11436 11285
= 11435 1
+ 11220 11416
+ 11210 11439
+ 11241 11421
+ 11254 11441
= 11442 11292
+ 11241 11294
+ 11241 1
+ 11257 11445
= 11444 11446
* 344 305
* 382 11448
* 112 11449
* 17 11450
+ 11451 8
+ 11451 1
+ 5 11453
= 11452 11454
all 11455
spec 34 11220 2451
spec 11456 11212 11457
spec 11447 11223 11458
refl 11440
law 11460
subst 11443 11439 11341 11459 11461
+ 11241 11292
+ 11254 11445
= 11463 11464
spec 11456 11210 11457
spec 11465 11416 11466
subst 11438 11440 11342 11462 11467
refl 11434
law 11469
subst 11437 11433 11342 11468 11470
+ 11241 11285
+ 11251 11445
= 11472 11473
spec 11456 11206 11457
spec 11474 11417 11475
subst 11432 11434 11343 11471 11476
refl 11428
law 11478
subst 11431 11427 11343 11477 11479
+ 11241 11278
+ 11249 11445
= 11481 11482
spec 11456 5835 11457
spec 11483 11418 11484
subst 11426 11428 11344 11480 11485
+ 11223 11234
+ 11220 11487
+ 11244 11260
+ 11241 11489
= 11490 11445
= 11489 1
+ 11223 11233
+ 5835 11493
+ 11244 11259
+ 11249 11495
= 11496 11278
= 11495 1
+ 11223 11232
+ 11206 11499
+ 11244 11258
+ 11251 11501
= 11502 11285
= 11501 1
+ 11223 11212
+ 11210 11505
+ 11244 11257
+ 11254 11507
= 11508 11292
+ 11244 1
+ 1 11244
= 11510 11511
spec 15 11223 2451
spec 11512 11212 11513
refl 11506
law 11515
subst 11509 11505 11416 11514 11516
+ 11244 11292
+ 11254 11510
= 11518 11519
* 382 305
* 112 11521
* 17 11522
+ 11523 8
+ 11523 1
+ 5 11525
= 11524 11526
all 11527
spec 34 11223 2451
spec 11528 11210 11529
spec 11520 11212 11530
subst 11504 11506 11417 11517 11531
refl 11500
law 11533
subst 11503 11499 11417 11532 11534
+ 11244 11285
+ 11251 11510
= 11536 11537
spec 11528 11206 11529
spec 11538 11232 11539
subst 11498 11500 11418 11535 11540
refl 11494
law 11542
subst 11497 11493 11418 11541 11543
+ 11244 11278
+ 11249 11510
= 11545 11546
spec 11528 5835 11529
spec 11547 11233 11548
subst 11492 11494 11419 11544 11549
refl 11488
law 11551
subst 11491 11487 11419 11550 11552
+ 11245 1
+ 11241 11510
= 11554 11555
+ 11451 5
+ 11557 1
= 11558 11452
all 11559
spec 23 11220 2451
spec 11560 11223 11561
spec 11556 11234 11562
subst 11415 11488 11420 11553 11563
subst 11415 11420 11344 11486 11564
refl 11411
law 11566
subst 11414 11410 11344 11565 11567
+ 11246 1
+ 11237 11554
= 11569 11570
+ 11374 5
+ 11572 1
= 11573 11375
all 11574
spec 23 11217 2451
spec 11575 11224 11576
spec 11571 11234 11577
subst 11340 11411 11345 11568 11578
subst 11340 11345 11266 11409 11579
refl 11336
law 11581
subst 11339 11335 11266 11580 11582
+ 11247 1
+ 8477 11569
= 11584 11585
+ 11299 5
+ 11587 1
= 11588 11300
all 11589
spec 23 11214 2451
spec 11590 11225 11591
spec 11586 11234 11592
subst 11262 11336 11267 11583 11593
subst 11262 11267 11230 11334 11594
+ 11226 10572
+ 11247 10579
= 11597 11584
= 10579 1
+ 5835 11212
* 10408 11600
+ 11249 11257
* 10300 11602
= 11603 1
+ 11206 11210
+ 11600 11605
+ 11251 11254
+ 11602 11607
= 11608 1
+ 11212 11605
+ 5835 11610
+ 11257 11607
+ 11249 11612
= 11613 11278
= 11612 1
+ 11212 11210
+ 11206 11616
+ 11257 11254
+ 11251 11618
= 11619 11285
+ 1 11257
= 11294 11621
spec 15 11212 2451
spec 11622 11210 11623
refl 11617
law 11625
subst 11620 11616 11232 11624 11626
+ 11257 11285
+ 11251 11294
= 11628 11629
* 241 305
* 112 11631
* 17 11632
+ 11633 8
+ 11633 1
+ 5 11635
= 11634 11636
all 11637
spec 34 11212 2451
spec 11638 11206 11639
spec 11630 11210 11640
subst 11615 11617 11233 11627 11641
refl 11611
law 11643
subst 11614 11610 11233 11642 11644
+ 11602 1
+ 11249 11294
= 11646 11647
* 17 11204
+ 11649 5
+ 11650 1
+ 11649 8
= 11651 11652
all 11653
spec 23 5835 2451
spec 11654 11212 11655
spec 11648 11605 11656
subst 11609 11611 11234 11645 11657
* 51 11600
* 241 11600
+ 11659 11660
* 51 11602
* 382 11602
+ 11662 11663
= 11664 1
+ 11600 11660
+ 11602 11663
= 11667 11646
= 11663 1
* 241 5835
* 241 11212
+ 11670 11671
* 382 11249
* 382 11257
+ 11673 11674
= 11675 1
+ 11206 11671
+ 11251 11674
= 11678 11285
= 11674 1
* 241 11211
* 1 11681
* 382 11256
* 5 11683
= 11684 59
= 11683 1
* 241 10630
* 5 11687
* 382 11255
* 17 11689
= 11690 70
= 11689 1
* 11204 382
* 11221 1
* 127 8464
= 11694 11695
* 8510 1
* 241 59
= 11697 11698
all 11699
spec 86 112 2451
spec 11700 241 11701
spec 11696 382 11702
* 241 112
* 11704 382
* 382 127
* 11706 344
= 11707 9130
spec 8491 112 8492
refl 11705
law 11710
subst 11708 11704 11204 11709 11711
= 1 11707
* 11706 1
* 127 1
* 382 11715
= 11714 11716
spec 8527 112 8528
spec 11717 382 11718
subst 11713 11705 11687 11719 11711
subst 11692 11705 11693 11712 11720
subst 11692 11693 11208 11703 11721
refl 11688
law 11723
subst 11691 11687 11208 11722 11724
* 8497 10630
spec 8502 10630 8508
* 8510 10630
* 8512 11255
* 1 11255
= 11729 11730
refl 11728
law 11732
subst 11731 8510 8497 8515 11733
= 1 11729
spec 8522 10630 8529
subst 11735 11728 11681 11736 11733
subst 11686 11728 11726 11734 11737
subst 11686 11726 11688 11727 11738
subst 11686 11688 11209 11725 11739
refl 11682
law 11741
subst 11685 11681 11209 11740 11742
* 1 241
* 11744 11211
* 9150 1
* 5 8464
= 11746 11747
spec 85 241 5842
spec 11748 11211 11749
* 241 1
* 11751 11211
* 9158 11256
* 1 11256
= 11753 11754
spec 8491 1 8492
refl 11752
law 11757
subst 11755 11751 11744 11756 11758
= 1 11753
* 9158 1
* 382 59
= 11761 11762
spec 8527 1 8528
spec 11763 11211 11764
subst 11760 11752 11671 11765 11758
subst 11680 11752 11745 11759 11766
subst 11680 11745 11682 11750 11767
subst 11680 11682 11210 11743 11768
refl 11677
law 11770
subst 11679 11671 11210 11769 11771
+ 1 11674
= 11675 11773
= 11673 1
* 241 5834
* 1 11776
* 382 11248
* 5 11778
= 11779 59
= 11778 1
* 5 11704
* 17 11706
= 11783 70
refl 11782
law 11785
subst 11784 11704 11204 11709 11786
* 8497 112
spec 8502 112 8508
* 8510 112
* 8512 127
= 11791 5845
refl 11790
law 11793
subst 11792 8510 8497 8515 11794
= 1 11791
spec 8522 112 8529
subst 11796 11790 11776 11797 11794
subst 11781 11790 11788 11795 11798
subst 11781 11788 11782 11789 11799
subst 11781 11782 11205 11787 11800
refl 11777
law 11802
subst 11780 11776 11205 11801 11803
* 11744 5834
spec 11748 5834 11749
* 11751 5834
* 9158 11248
* 1 11248
= 11808 11809
refl 11807
law 11811
subst 11810 11751 11744 11756 11812
= 1 11808
spec 11763 5834 11764
subst 11814 11807 11670 11815 11812
subst 11775 11807 11805 11813 11816
subst 11775 11805 11777 11806 11817
subst 11775 11777 11206 11804 11818
refl 11672
law 11820
subst 11774 11670 11206 11819 11821
subst 11676 11677 11605 11772 11822
* 382 11278
+ 11673 8464
= 11824 11825
* 344 8
+ 8523 8463
= 11827 11828
all 11829
spec 74 241 2451
spec 11830 5835 11831
spec 11826 11212 11832
subst 11669 11672 11605 11823 11833
refl 11666
law 11835
subst 11668 11660 11605 11834 11836
+ 1 11663
= 11664 11838
= 11662 1
* 51 5835
* 51 11212
+ 11841 11842
* 51 11249
* 51 11257
+ 11844 11845
= 11846 1
+ 5835 11842
+ 11249 11845
= 11849 11278
spec 56 11212 2451
refl 11848
law 11852
subst 11850 11842 11212 11851 11853
+ 1 11845
= 11846 11855
spec 56 5835 2451
refl 11843
law 11858
subst 11856 11841 5835 11857 11859
subst 11847 11848 11600 11854 11860
* 51 11278
+ 11844 55
= 11862 11863
spec 2739 5835 2740
spec 11864 11212 11865
subst 11840 11843 11600 11861 11866
refl 11661
law 11868
subst 11839 11659 11600 11867 11869
subst 11665 11666 11606 11837 11870
spec 10762 11600 10763
subst 11604 11661 11606 11871 11872
subst 11604 11606 11234 11658 11873
* 10408 10571
* 10300 10578
= 11876 10760
= 10578 1
* 1 9150
+ 64 11879
* 11880 112
* 5 9152
+ 5523 11882
* 11883 127
= 11884 1
* 11879 112
+ 4779 11886
* 11882 127
+ 5524 11888
= 11889 1
+ 5835 11886
+ 11249 11888
= 11892 11278
= 11888 1
* 9150 112
* 1 11895
* 9152 127
* 5 11897
= 11898 59
= 11897 1
* 5 8487
* 344 127
* 17 11902
= 11903 70
spec 9144 112 9145
refl 11901
law 11906
subst 11904 8487 10630 11905 11907
spec 9155 112 9156
subst 11900 11901 11211 11908 11909
refl 11896
law 11911
subst 11899 11895 11211 11910 11912
* 11882 1
* 5 9153
= 11914 11915
spec 85 9150 5842
spec 11916 112 11917
subst 11894 11896 11212 11913 11918
refl 11891
law 11920
subst 11893 11886 11212 11919 11921
+ 1 11888
= 11889 11923
refl 11887
law 11925
subst 11924 4779 5835 5844 11926
subst 11890 11891 11600 11922 11927
* 11883 1
+ 5839 11914
= 11929 11930
+ 8482 5
* 11932 1
+ 8545 59
= 11933 11934
all 11935
spec 80 64 2451
spec 11936 11879 11937
spec 11931 112 11938
subst 11885 11887 11600 11928 11939
= 10578 5845
= 10577 1
+ 5 9150
* 11943 1
+ 17 9152
* 11945 5
= 11946 1
+ 59 11746
* 9152 5
+ 69 11949
= 11950 1
+ 64 11746
+ 5523 11949
+ 5523 1
= 11953 11954
= 11949 1
* 5 8490
* 5 344
* 17 11958
= 11959 1
* 64 382
spec 5841 382 5843
* 69 344
= 11963 9130
refl 2045
law 11965
subst 11964 59 64 5849 11966
= 1 11963
spec 8506 1 8507
spec 84 382 11969
subst 11968 2045 11957 11970 11966
subst 11960 2045 11961 11967 11971
subst 11960 11961 11879 11962 11972
* 17 8523
= 11974 70
spec 9144 1 9145
refl 11747
law 11977
subst 11975 8464 8490 11976 11978
spec 9155 1 9156
subst 11956 11747 11957 11979 11980
subst 11956 11957 11879 11973 11981
refl 11952
law 11983
subst 11955 11746 11879 11982 11984
+ 1 11949
= 11950 11986
refl 11948
law 11988
subst 11987 59 64 5849 11989
subst 11951 11952 11880 11985 11990
* 11945 1
+ 70 9153
= 11992 11993
* 135 1
+ 480 59
= 11995 11996
all 11997
spec 80 5 2451
spec 11998 9150 11999
spec 11994 1 12000
subst 11947 11948 11880 11991 12001
= 10577 64
= 9464 1
* 10300 5
* 10363 17
= 12006 1
+ 245 9158
+ 3347 9160
= 12009 1
+ 5 9158
+ 17 9160
= 12012 25
refl 12011
law 12014
subst 12013 9158 9150 9163 12015
+ 1 9160
= 12009 12017
refl 12008
law 12019
subst 12018 245 5 3353 12020
subst 12010 12011 11943 12016 12021
spec 10796 5 10797
subst 12007 12008 11943 12022 12023
= 9464 3365
refl 384
law 12026
subst 12025 383 10300 10399 12027
subst 12004 12005 11943 12024 12028
refl 10570
law 12030
subst 12003 384 11943 12029 12031
subst 11942 11944 11880 12002 12032
subst 11941 10570 11880 12033 11199
subst 11878 11881 11600 11940 12034
refl 11875
law 12036
subst 11877 10571 11600 12035 12037
* 1 10578
= 10579 12039
refl 10572
law 12041
subst 12040 303 10408 10454 12042
subst 11599 11875 11601 12038 12043
subst 11599 11601 11234 11874 12044
refl 11596
law 12046
subst 11598 10572 11234 12045 12047
+ 1 10579
= 10580 12049
= 10576 1
+ 11214 11217
* 10300 12052
+ 8477 11237
* 10363 12054
= 12055 1
+ 12052 11224
+ 12054 1
+ 8477 11370
= 12058 12059
spec 11590 11217 11591
spec 12060 11224 12061
* 51 12052
* 382 12052
+ 12063 12064
* 51 12054
* 344 12054
+ 12066 12067
= 12068 1
+ 12052 12064
+ 12054 12067
= 12071 12058
= 12067 1
+ 11223 11220
spec 11512 11220 11513
* 382 11214
* 382 11217
+ 12076 12077
* 344 8477
* 344 11237
+ 12079 12080
= 12081 1
+ 11223 12077
+ 11244 12080
= 12084 11510
= 12080 1
* 382 11216
* 1 12087
* 344 11236
* 5 12089
= 12090 59
= 12089 1
* 382 11215
* 5 12093
* 344 11207
* 17 12095
= 12096 70
= 12095 1
* 382 241
* 127 12099
* 344 382
* 241 12101
= 12102 11751
spec 9144 241 9145
refl 12100
law 12105
subst 12103 12099 11207 12104 12106
* 11221 241
* 11242 1
* 241 8463
= 12109 12110
all 11763
spec 86 127 2451
spec 12112 382 12113
spec 12111 241 12114
* 11706 241
* 344 241
* 12117 382
= 12118 8490
spec 9144 127 9145
refl 12116
law 12121
subst 12119 11706 11221 12120 12122
= 1 12118
* 12117 1
* 344 11751
= 12125 12126
spec 9175 127 9176
spec 12127 241 12128
subst 12124 12116 12093 12129 12122
subst 12098 12116 12108 12123 12130
subst 12098 12108 12100 12115 12131
subst 12098 12100 11218 12107 12132
refl 12094
law 12134
subst 12097 12093 11218 12133 12135
* 9150 11215
spec 9155 11215 9156
* 9158 11215
* 9160 11207
* 1 11207
= 12140 12141
refl 12139
law 12143
subst 12142 9158 9150 9163 12144
= 1 12140
spec 9170 11215 9177
subst 12146 12139 12087 12147 12144
subst 12092 12139 12137 12145 12148
subst 12092 12137 12094 12138 12149
subst 12092 12094 11219 12136 12150
refl 12088
law 12152
subst 12091 12087 11219 12151 12153
* 8490 11216
* 11958 1
* 5 8463
= 12156 12157
spec 85 382 5842
spec 12158 11216 12159
* 8464 11216
* 8523 11236
* 1 11236
= 12162 12163
refl 12161
law 12165
subst 12164 8464 8490 11976 12166
= 1 12162
spec 9175 1 9176
spec 8526 11216 12169
subst 12168 12161 12077 12170 12166
subst 12086 12161 12155 12167 12171
subst 12086 12155 12088 12160 12172
subst 12086 12088 11220 12154 12173
refl 12083
law 12175
subst 12085 12077 11220 12174 12176
+ 1 12080
= 12081 12178
= 12079 1
* 382 11213
* 1 12181
* 344 8476
* 5 12183
= 12184 59
= 12183 1
* 5 11706
* 17 12117
= 12188 70
refl 12187
law 12190
subst 12189 11706 11221 12120 12191
* 9150 127
spec 9155 127 9156
* 9158 127
* 9160 241
= 12196 11744
refl 12195
law 12198
subst 12197 9158 9150 9163 12199
= 1 12196
spec 9170 127 9177
subst 12201 12195 12181 12202 12199
subst 12186 12195 12193 12200 12203
subst 12186 12193 12187 12194 12204
subst 12186 12187 11222 12192 12205
refl 12182
law 12207
subst 12185 12181 11222 12206 12208
* 8490 11213
spec 12158 11213 12159
* 8464 11213
* 8523 8476
* 1 8476
= 12213 12214
refl 12212
law 12216
subst 12215 8464 8490 11976 12217
= 1 12213
spec 8526 11213 12169
subst 12219 12212 12076 12220 12217
subst 12180 12212 12210 12218 12221
subst 12180 12210 12182 12211 12222
subst 12180 12182 11223 12209 12223
refl 12078
law 12225
subst 12179 12076 11223 12224 12226
subst 12082 12083 12074 12177 12227
* 344 11296
+ 12079 8463
= 12229 12230
* 305 8
* 305 1
+ 9171 12233
= 12232 12234
all 12235
spec 74 382 2451
spec 12236 11214 12237
spec 12231 11217 12238
subst 12073 12078 12074 12228 12239
subst 12073 12074 11224 12075 12240
refl 12070
law 12242
subst 12072 12064 11224 12241 12243
+ 1 12067
= 12068 12245
= 12066 1
* 51 11214
* 51 11217
+ 12248 12249
* 51 8477
* 51 11237
+ 12251 12252
= 12253 1
+ 11214 12249
+ 8477 12252
= 12256 11296
spec 56 11217 2451
refl 12255
law 12259
subst 12257 12249 11217 12258 12260
+ 1 12252
= 12253 12262
spec 56 11214 2451
refl 12250
law 12265
subst 12263 12248 11214 12264 12266
subst 12254 12255 12052 12261 12267
* 51 11296
+ 12251 55
= 12269 12270
spec 2739 11214 2740
spec 12271 11217 12272
subst 12247 12250 12052 12268 12273
refl 12065
law 12275
subst 12246 12063 12052 12274 12276
subst 12069 12070 12057 12244 12277
spec 10796 12052 10797
subst 12056 12065 12057 12278 12279
subst 12056 12057 11226 12062 12280
* 10300 10568
* 10363 10575
= 12283 10794
= 10575 1
* 1 8497
+ 64 12286
* 12287 127
+ 5523 9126
* 12289 241
= 12290 1
* 64 127
* 12286 127
+ 12292 12293
* 9126 241
+ 8544 12295
= 12296 1
+ 11214 12293
+ 8477 12295
= 12299 11296
= 12295 1
* 8497 127
* 1 12302
* 8499 241
* 5 12304
= 12305 59
= 12304 1
* 241 127
* 5 12308
* 17 12099
= 12310 70
spec 8491 127 8492
refl 12309
law 12313
subst 12311 12308 11215 12312 12314
spec 8502 127 8508
subst 12307 12309 11216 12315 12316
refl 12303
law 12318
subst 12306 12302 11216 12317 12319
* 9126 1
* 5 8500
= 12321 12322
spec 85 8497 5842
spec 12323 127 12324
subst 12301 12303 11217 12320 12325
refl 12298
law 12327
subst 12300 12293 11217 12326 12328
+ 1 12295
= 12296 12330
spec 5841 127 5843
refl 12294
law 12333
subst 12331 12292 11214 12332 12334
subst 12297 12298 12052 12329 12335
* 12289 1
+ 5839 12321
= 12337 12338
spec 11936 12286 11937
spec 12339 127 12340
subst 12291 12294 12052 12336 12341
= 10575 11744
= 10574 1
+ 1 11744
* 5 12345
* 17 11943
= 12347 1
* 5 11744
+ 59 12349
* 17 9150
+ 69 12351
= 12352 1
+ 64 12349
+ 5523 12351
= 12355 11954
= 12351 1
* 64 241
spec 5841 241 5843
= 8468 8490
refl 1539
law 12361
subst 12360 59 64 5849 12362
= 1 8468
spec 84 241 11969
subst 12364 1539 12349 12365 12362
subst 12357 1539 12358 12363 12366
subst 12357 12358 12286 12359 12367
refl 12354
law 12369
subst 12356 12349 12286 12368 12370
+ 1 12351
= 12352 12372
refl 12350
law 12374
subst 12373 59 64 5849 12375
subst 12353 12354 12287 12371 12376
* 112 8
+ 148 480
= 12378 12379
all 12380
spec 74 5 2451
spec 12381 1 12382
spec 72 11744 12383
subst 12348 12350 12287 12377 12384
= 10574 70
= 384 1
* 10408 1
= 12005 1
+ 55 11751
= 12008 1
+ 1 11751
= 12011 8
refl 12392
law 12394
subst 12393 11751 11744 11756 12395
+ 1 9158
= 12008 12397
refl 12390
law 12399
subst 12398 55 1 2724 12400
subst 12391 12392 12345 12396 12401
spec 10762 1 10763
subst 12389 12390 12345 12402 12403
= 384 64
refl 9461
law 12406
subst 12405 303 10408 10454 12407
subst 12387 12388 12345 12404 12408
refl 10567
law 12410
subst 12386 9461 12345 12409 12411
subst 12344 12346 12287 12385 12412
subst 12343 10567 12287 12413 10948
subst 12285 12288 12052 12342 12414
refl 12282
law 12416
subst 12284 10568 12052 12415 12417
* 1 10575
= 10576 12419
refl 10569
law 12421
subst 12420 383 10300 10399 12422
subst 12051 12282 12053 12418 12423
subst 12051 12053 11226 12281 12424
refl 10573
law 12426
subst 12050 10569 11226 12425 12427
subst 10581 11596 11235 12048 12428
subst 10581 11235 11230 11595 12429
subst 11231 10573 11230 12430 12427
* 5 11207
* 1 12432
+ 12433 11879
+ 12286 12434
+ 64 12435
+ 112 127
* 12436 12437
* 17 11238
* 5 12439
+ 12440 11882
+ 9126 12441
+ 5523 12442
* 12443 4781
= 12444 1
+ 5835 11214
+ 12446 11265
+ 11249 8477
+ 12448 11270
= 12449 1
+ 12448 1
= 12451 11330
spec 11654 11214 11655
spec 12452 11265 12453
subst 12450 11275 11230 11328 12454
* 64 12437
* 12435 12437
+ 12456 12457
* 5523 4781
* 12442 4781
+ 12459 12460
= 12461 1
+ 12446 12457
+ 12448 12460
= 12464 12451
= 12460 1
+ 11206 11217
+ 12467 11342
+ 11251 11237
+ 12469 11347
= 12470 1
+ 12469 1
= 12472 11396
* 112 11242
* 17 12474
+ 12475 5
+ 12476 1
+ 12475 8
= 12477 12478
all 12479
spec 23 11206 2451
spec 12480 11217 12481
spec 12473 11342 12482
subst 12471 11359 11265 11394 12483
* 12286 12437
* 12434 12437
+ 12485 12486
* 9126 4781
* 12441 4781
+ 12488 12489
= 12490 1
+ 12467 12486
+ 12469 12489
= 12493 12472
= 12489 1
+ 11210 11220
+ 12496 11416
+ 11254 11241
+ 12498 11421
= 12499 1
+ 12498 1
= 12501 11464
* 241 11448
* 112 12503
* 17 12504
+ 12505 5
+ 12506 1
+ 12505 8
= 12507 12508
all 12509
spec 23 11210 2451
spec 12510 11220 12511
spec 12502 11416 12512
subst 12500 11440 11342 11462 12513
* 12433 12437
* 11879 12437
+ 12515 12516
* 12440 4781
* 11882 4781
+ 12518 12519
= 12520 1
+ 12496 12516
+ 12498 12519
= 12523 12501
= 12519 1
* 11879 127
+ 11886 12526
* 11882 241
+ 11888 12528
= 12529 1
+ 11212 12526
+ 11257 12528
= 12532 11294
= 12528 1
* 1 12193
* 9152 241
* 5 12536
= 12537 59
= 12536 1
subst 12539 12187 11222 12192 12194
refl 12535
law 12541
subst 12538 12193 11222 12540 12542
spec 11916 127 11917
subst 12534 12535 11223 12543 12544
refl 12531
law 12546
subst 12533 12526 11223 12545 12547
+ 1 12528
= 12529 12549
refl 12527
law 12551
subst 12550 11886 11212 11919 12552
subst 12530 12531 11416 12548 12553
* 11882 128
+ 11888 11914
= 12555 12556
* 112 305
* 17 12558
* 12559 8
* 12559 5
* 12559 1
+ 12561 12562
= 12560 12563
all 12564
spec 74 11879 2451
spec 12565 112 12566
spec 12557 127 12567
subst 12525 12527 11416 12554 12568
refl 12522
law 12570
subst 12524 12516 11416 12569 12571
+ 1 12519
= 12520 12573
= 12518 1
* 12433 112
* 12433 127
+ 12576 12577
* 12440 127
* 12440 241
+ 12579 12580
= 12581 1
+ 11210 12577
+ 11254 12580
= 12584 11292
= 12580 1
* 12432 127
* 1 12587
* 12439 241
* 5 12589
= 12590 59
= 12589 1
* 11207 127
* 5 12593
* 11238 241
* 17 12595
= 12596 70
= 12595 1
* 241 11221
* 382 11242
= 12600 1
* 11215 382
* 11207 1
* 241 8464
= 12603 12604
spec 12112 241 12113
spec 12605 382 12606
* 12308 382
* 12099 344
= 12609 9130
refl 12608
law 12611
subst 12610 12308 11215 12312 12612
= 1 12609
* 12099 1
* 382 11751
= 12615 12616
spec 8527 127 8528
spec 12617 382 12618
subst 12614 12608 12599 12619 12612
subst 12601 12608 12602 12613 12620
subst 12601 12602 11218 12607 12621
* 241 11706
* 382 12117
= 12624 8464
refl 12623
law 12626
subst 12625 11706 11221 12120 12627
* 11238 1
* 382 8463
= 12629 12630
spec 8527 382 8528
spec 12631 127 12632
subst 12598 12623 12599 12628 12633
subst 12598 12599 11218 12622 12634
refl 12594
law 12636
subst 12597 12593 11218 12635 12637
* 12439 1
* 17 12629
= 12639 12640
spec 8506 11207 8507
spec 12641 127 12642
subst 12592 12594 11219 12638 12643
refl 12588
law 12645
subst 12591 12587 11219 12644 12646
* 12440 1
* 5 12639
= 12648 12649
spec 85 12432 5842
spec 12650 127 12651
subst 12586 12588 11220 12647 12652
refl 12583
law 12654
subst 12585 12577 11220 12653 12655
+ 1 12580
= 12581 12657
= 12579 1
* 12432 112
* 1 12660
* 12439 127
* 5 12662
= 12663 59
= 12662 1
* 11207 112
* 5 12666
* 11238 127
* 17 12668
= 12669 70
= 12668 1
* 241 8487
* 382 11902
= 12673 8464
refl 12672
law 12675
subst 12674 8487 10630 11905 12676
spec 12631 112 12632
subst 12671 12672 11687 12677 12678
subst 12671 11687 11208 11722 12679
refl 12667
law 12681
subst 12670 12666 11208 12680 12682
spec 12641 112 12642
subst 12665 12667 11209 12683 12684
refl 12661
law 12686
subst 12664 12660 11209 12685 12687
spec 12650 112 12651
subst 12659 12661 11210 12688 12689
refl 12578
law 12691
subst 12658 12576 11210 12690 12692
subst 12582 12583 12496 12656 12693
* 12440 128
+ 12579 12648
= 12695 12696
* 112 11448
* 17 12698
* 12699 8
* 12699 5
* 12699 1
+ 12701 12702
= 12700 12703
all 12704
spec 74 12433 2451
spec 12705 112 12706
spec 12697 127 12707
subst 12575 12578 12496 12694 12708
refl 12517
law 12710
subst 12574 12515 12496 12709 12711
subst 12521 12522 12497 12572 12712
* 12441 1
+ 12648 11914
= 12714 12715
+ 12699 5
* 12717 1
+ 12702 59
= 12718 12719
all 12720
spec 80 12433 2451
spec 12721 11879 12722
spec 12716 12437 12723
subst 12495 12517 12497 12713 12724
subst 12495 12497 11342 12514 12725
refl 12492
law 12727
subst 12494 12486 11342 12726 12728
+ 1 12489
= 12490 12730
= 12488 1
* 12286 112
+ 12733 12293
* 9126 127
+ 12735 12295
= 12736 1
+ 11206 12293
+ 11251 12295
= 12739 11285
refl 12738
law 12741
subst 12740 12293 11217 12326 12742
= 12736 12330
= 12735 1
* 1 11788
* 8499 127
* 5 12747
= 12748 59
= 12747 1
subst 12750 11782 11205 11787 11789
refl 12746
law 12752
subst 12749 11788 11205 12751 12753
spec 12323 112 12324
subst 12745 12746 11206 12754 12755
refl 12734
law 12757
subst 12744 12733 11206 12756 12758
subst 12737 12738 12467 12743 12759
* 9126 128
+ 12735 12321
= 12761 12762
* 17 10693
* 12764 8
* 12764 5
* 12764 1
+ 12766 12767
= 12765 12768
all 12769
spec 74 12286 2451
spec 12770 112 12771
spec 12763 127 12772
subst 12732 12734 12467 12760 12773
refl 12487
law 12775
subst 12731 12485 12467 12774 12776
subst 12491 12492 12468 12729 12777
* 12442 1
+ 12321 12714
= 12779 12780
+ 12764 5
* 12782 1
+ 12767 59
= 12783 12784
all 12785
spec 80 12286 2451
spec 12786 12434 12787
spec 12781 12437 12788
subst 12466 12487 12468 12778 12789
subst 12466 12468 11265 12484 12790
refl 12463
law 12792
subst 12465 12457 11265 12791 12793
+ 1 12460
= 12461 12795
= 12459 1
+ 4779 12292
+ 5524 8544
= 12799 1
+ 5835 12292
+ 11249 8544
= 12802 11278
refl 12801
law 12804
subst 12803 12292 11214 12332 12805
+ 1 8544
= 12799 12807
refl 12798
law 12809
subst 12808 4779 5835 5844 12810
subst 12800 12801 12446 12806 12811
* 5523 128
+ 5524 5839
= 12813 12814
* 8482 8
* 8482 5
+ 12817 8545
= 12816 12818
all 12819
spec 74 64 2451
spec 12820 112 12821
spec 12815 127 12822
subst 12797 12798 12446 12812 12823
refl 12458
law 12825
subst 12796 12456 12446 12824 12826
subst 12462 12463 12447 12794 12827
* 12443 1
+ 5839 12779
= 12829 12830
spec 11936 12435 11937
spec 12831 12437 12832
subst 12445 12458 12447 12828 12833
subst 12445 12447 11230 12455 12834
* 12436 240
* 12443 1686
= 12837 12829
+ 1 241
= 3677 12839
spec 15 127 2451
spec 12840 112 12841
refl 12836
law 12843
subst 12838 240 12437 12842 12844
* 1 1686
= 10565 12846
= 10564 1
* 11943 12345
* 11945 11943
= 12850 1
+ 12287 12434
+ 12289 1
+ 9126 1
+ 5523 12854
= 12853 12855
+ 11932 1
+ 8482 8
= 12857 12858
all 12859
spec 23 64 2451
spec 12860 12286 12861
spec 12856 12434 12862
* 9150 12345
+ 12346 12864
* 9152 11943
+ 12347 12866
= 12867 1
+ 12287 12864
+ 12289 12866
= 12870 12853
= 12866 1
+ 11879 12433
+ 11882 1
+ 1 11882
= 12874 12875
spec 15 11879 2451
spec 12876 12433 12877
* 9150 11744
+ 11746 12879
* 9152 9150
+ 11949 12881
= 12882 1
+ 11879 12879
+ 11882 12881
= 12885 12874
= 12881 1
* 5 12141
* 5 11238
* 17 12889
= 12890 1
* 64 11207
spec 5841 11207 5843
* 59 11207
* 69 11238
* 1 11238
= 12895 12896
refl 12894
law 12898
subst 12897 59 64 5849 12899
= 1 12895
spec 84 11207 11969
subst 12901 12894 12888 12902 12899
subst 12891 12894 12892 12900 12903
subst 12891 12892 12433 12893 12904
* 382 11744
* 5 12906
* 344 9150
* 17 12908
= 12909 70
= 12908 1
* 1 12099
* 5 12101
= 12913 59
refl 12912
law 12915
subst 12914 12099 11207 12104 12916
* 8490 241
spec 12158 241 12159
* 8464 241
* 8523 382
= 12921 8490
refl 12920
law 12923
subst 12922 8464 8490 11976 12924
= 1 12921
spec 8526 241 12169
subst 12926 12920 12906 12927 12924
subst 12911 12920 12918 12925 12928
subst 12911 12918 12912 12919 12929
subst 12911 12912 12141 12917 12930
refl 12907
law 12932
subst 12910 12906 12141 12931 12933
spec 9155 11744 9156
subst 12887 12907 12888 12934 12935
subst 12887 12888 12433 12905 12936
refl 12884
law 12938
subst 12886 12879 12433 12937 12939
+ 1 12881
= 12882 12941
refl 12880
law 12943
subst 12942 11746 11879 11982 12944
subst 12883 12884 12873 12940 12945
* 9152 8
+ 11949 9153
= 12947 12948
* 12558 8
* 12558 5
* 12558 1
+ 12951 12952
= 12950 12953
all 12954
spec 74 9150 2451
spec 12955 1 12956
spec 12949 11744 12957
subst 12872 12880 12873 12946 12958
subst 12872 12873 12434 12878 12959
refl 12869
law 12961
subst 12871 12864 12434 12960 12962
+ 1 12866
= 12867 12964
refl 12865
law 12966
subst 12965 12346 12287 12385 12967
subst 12868 12869 12852 12963 12968
spec 11994 12345 12000
subst 12851 12865 12852 12969 12970
subst 12851 12852 12436 12863 12971
* 11943 9461
* 11945 384
= 12974 11992
refl 12973
law 12976
subst 12975 9461 12345 12409 12977
* 1 384
= 10564 12979
refl 9462
law 12981
subst 12980 384 11943 12029 12982
subst 12848 12973 12849 12978 12983
subst 12848 12849 12436 12972 12984
refl 9463
law 12986
subst 12847 9462 12436 12985 12987
subst 10566 12836 12438 12845 12988
subst 10566 12438 11230 12835 12989
subst 10566 11230 10573 12431 12990
subst 10566 10573 9464 11203 12991
mp 9465 10563 12992
mp 9460 2451 12993
intro 12994
gen 12995
mp 8404 8405 12996
intro 12997
dne 12998
mp 9429 2451 12999
intro 13000
gen 13001
mp 8404 8405 13002
intro 13003
dne 13004
mp 9396 2451 13005
intro 13006
gen 13007
mp 8404 8405 13008
intro 13009
dne 13010
intro 13011
intro 13012
intro 13013
gen 13014
gen 13015
gen 13016
gen 13017
gen 13018
mp 1724 9371 13019
intro 13020
mp 1211 2451 2451
intro 13022
intro 13023
mp 1213 2451 13024
intro 13025
dne 13026
spec 1106 112 2451
mp 1034 13028 2451
intro 13029
mp 1108 13027 13030
= 8473 112
= 8474 127
* 127 112
* 13034 344
= 13035 241
* 12308 305
= 13037 382
* 12099 334
= 13039 1
= 1 344
= 4957 1122
imp 13042 89
all 13043
imp 13044 89
+ 1127 334
= 17 13046
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 13045 13051
imp 13052 89
imp 13053 89
imp 1118 13054
imp 13055 89
imp 13056 89
imp 259 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
= 5093 4854
imp 13066 89
all 13067
imp 13068 89
+ 4859 260
= 17 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
imp 13077 89
imp 4852 13078
imp 13079 89
imp 13080 89
imp 259 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
= 381 4854
imp 13090 89
all 13091
imp 13092 89
+ 4859 112
= 17 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13093 13099
imp 13100 89
imp 13101 89
imp 4852 13102
imp 13103 89
imp 13104 89
imp 259 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
= 344 1
imp 13113 13114
imp 13089 13115
= 381 4981
imp 13117 89
all 13118
imp 13119 89
+ 4986 112
= 17 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 89
imp 4978 13129
imp 13130 89
imp 13131 89
imp 259 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 104
imp 5277 13141
all 13142
spec 1441 260 2451
spec 13143 382 13144
spec 13116 17 13145
mp 13065 13146 2451
mp 1147 13147 2451
refl 382
law 13149
subst 13041 382 17 13148 13150
* 11744 334
= 13152 112
= 1 382
= 4834 1159
imp 13155 89
all 13156
imp 13157 89
+ 1164 305
= 17 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13158 13164
imp 13165 89
imp 13166 89
imp 1155 13167
imp 13168 89
imp 13169 89
imp 259 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 381 1122
imp 13179 89
all 13180
imp 13181 89
+ 1127 112
= 17 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13182 13188
imp 13189 89
imp 13190 89
imp 1118 13191
imp 13192 89
imp 13193 89
imp 259 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
= 382 1
imp 13202 13203
imp 13065 13204
imp 13113 104
imp 5166 13206
all 13207
spec 1441 334 2451
spec 13208 241 13209
spec 13205 5 13210
mp 13178 13211 2451
mp 1184 13212 2451
refl 241
law 13214
subst 13154 241 5 13213 13215
* 70 334
= 13217 112
= 1 241
= 1097 1513
imp 13220 89
all 13221
imp 13222 89
+ 1518 344
= 17 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13223 13229
imp 13230 89
imp 13231 89
imp 1510 13232
imp 13233 89
imp 13234 89
imp 259 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
= 4834 1478
imp 13244 89
all 13245
imp 13246 89
+ 1483 305
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
imp 1475 13256
imp 13257 89
imp 13258 89
imp 259 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
= 241 1
imp 5092 13268
imp 13267 13269
= 381 1159
imp 13271 89
all 13272
imp 13273 89
+ 1164 112
= 17 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13274 13280
imp 13281 89
imp 13282 89
imp 1155 13283
imp 13284 89
imp 13285 89
imp 259 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 104
imp 1184 13295
all 13296
spec 1441 344 2451
spec 13297 127 13298
spec 13270 1 13299
mp 13243 13300 2451
imp 734 299
all 13302
all 13303
* 380 5
s 13305
= 343 13306
imp 13307 89
all 13308
imp 13309 89
* 1 13306
+ 13311 127
= 17 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13310 13317
imp 13318 89
imp 13319 89
imp 13304 13320
imp 13321 89
imp 13322 89
imp 259 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
+ 334 344
= 1109 13332
+ 1 127
+ 1 305
= 13334 13335
= 127 305
imp 13336 13337
= 12839 13
= 241 5
imp 13339 13340
all 13341
spec 46 112 2451
spec 13342 344 13343
spec 13338 334 13344
+ 260 127
= 13346 1
+ 260 305
= 1 13348
refl 13332
law 13350
subst 13349 13332 260 2451 13351
subst 13347 260 13332 13352 2451
mp 13333 13345 13353
subst 13331 112 344 13354 2451
mp 4955 13301 13355
refl 127
law 13357
subst 13219 127 1 13356 13358
subst 13218 1 127 13359 2451
subst 13153 5 241 13216 13360
subst 13040 17 382 13151 13361
intro 13362
mp 1186 2451 2451
intro 13364
intro 13365
mp 1188 2451 13366
intro 13367
dne 13368
mp 1186 13363 13369
intro 13370
mp 410 2451 2451
intro 13372
intro 13373
mp 1188 2451 13374
intro 13375
dne 13376
mp 410 13371 13377
intro 13378
mp 1189 2451 2451
intro 13380
intro 13381
mp 1191 2451 13382
intro 13383
dne 13384
mp 1189 13379 13385
intro 13386
mp 1184 2451 2451
intro 13388
intro 13389
mp 1191 2451 13390
intro 13391
dne 13392
mp 1184 13387 13393
intro 13394
mp 1192 2451 2451
intro 13396
intro 13397
mp 1194 2451 13398
intro 13399
dne 13400
mp 1192 13395 13401
intro 13402
mp 1147 2451 2451
intro 13404
intro 13405
mp 1194 2451 13406
intro 13407
dne 13408
mp 1147 13403 13409
intro 13410
mp 1195 2451 2451
intro 13412
intro 13413
mp 1197 2451 13414
intro 13415
dne 13416
mp 1195 13411 13417
intro 13418
mp 1110 2451 2451
intro 13420
intro 13421
mp 1197 2451 13422
intro 13423
dne 13424
mp 1110 13419 13425
intro 13426
mp 1198 13427 2451
mp 13038 2451 13428
intro 13429
gen 13430
mp 1200 2451 13431
intro 13432
dne 13433
mp 13036 2451 13434
intro 13435
gen 13436
mp 1203 2451 13437
intro 13438
dne 13439
mp 13033 2451 13440
intro 13441
gen 13442
mp 1206 2451 13443
intro 13444
dne 13445
mp 13032 2451 13446
intro 13447
gen 13448
mp 1209 13031 13449
intro 13450
dne 13451
intro 13452
intro 13453
intro 13454
intro 13455
intro 13456
gen 13457
gen 13458
gen 13459
gen 13460
gen 13461
gen 13462
gen 13463
mp 1454 13021 13464
intro 13465
= 343 9280
imp 13467 89
all 13468
imp 13469 89
+ 9285 127
= 17 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13470 13476
imp 13477 89
imp 13478 89
imp 9278 13479
imp 13480 89
imp 13481 89
imp 259 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 9305 104
imp 13490 13491
all 13492
all 13493
imp 1441 13494
all 13495
imp 1341 104
imp 1282 13497
all 13498
all 13499
ind 1441
spec 1343 5 2451
mp 1282 13502 2451
subst 7818 51 1 9266 13503
intro 13504
intro 13505
gen 13506
gen 13507
mp 13500 13501 13508
= 17 529
imp 13510 89
imp 410 13511
imp 13512 89
imp 13513 89
all 13514
= 169 306
imp 13516 89
all 13517
imp 13518 89
imp 13519 299
all 13520
all 13521
* 5884 5
s 13523
= 381 13524
imp 13525 89
all 13526
imp 13527 89
* 1 13524
+ 13529 112
= 17 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13528 13535
imp 13536 89
imp 13537 89
imp 13522 13538
imp 13539 89
imp 13540 89
imp 259 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
= 5 789
imp 13550 89
imp 4648 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13549 13556
spec 1412 17 2451
spec 13557 5 13558
mp 13490 13559 2451
= 17 789
imp 13561 89
imp 4648 13562
imp 13563 89
imp 13564 89
all 13565
= 343 13524
imp 13567 89
all 13568
imp 13569 89
+ 13529 127
= 17 13571
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 13570 13576
imp 13577 89
imp 13578 89
imp 13522 13579
imp 13580 89
imp 13581 89
imp 259 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
= 169 1043
imp 13591 89
all 13592
imp 13593 89
imp 13594 299
all 13595
all 13596
* 5968 5
s 13598
= 381 13599
imp 13600 89
all 13601
imp 13602 89
* 1 13599
+ 13604 112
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
imp 259 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
= 5 9461
imp 13625 89
imp 5611 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13624 13631
spec 1412 112 2451
spec 13632 5 13633
mp 13590 13634 2451
= 10583 1
mp 13561 2451 2451
intro 13637
intro 13638
mp 13563 2451 13639
intro 13640
dne 13641
subst 2668 17 789 13642 2670
= 10583 9461
imp 5611 7818
imp 333 13645
imp 4832 104
imp 1820 13647
all 13648
spec 13649 5 2451
spec 13646 1 13650
= 112 786
imp 13652 89
imp 372 13653
mp 372 2451 2451
intro 13655
intro 13656
mp 13654 2451 13657
intro 13658
dne 13659
mp 372 13651 13660
mp 4648 2451 2451
intro 13662
intro 13663
mp 13563 2451 13664
intro 13665
dne 13666
mp 4648 13661 13667
refl 786
law 13669
subst 13644 5 1 13668 13670
subst 13636 789 17 13643 13671
mp 13652 2451 2451
intro 13673
intro 13674
mp 13654 2451 13675
intro 13676
dne 13677
subst 8472 786 17 13672 13678
mp 7245 2451 13679
intro 13680
gen 13681
mp 13566 13635 13682
intro 13683
dne 13684
mp 37 2451 13685
intro 13686
gen 13687
mp 13515 13560 13688
intro 13689
dne 13690
intro 13691
intro 13692
gen 13693
gen 13694
intro 13695
gen 13696
mp 13496 13509 13697
mp 1442 13466 13698
intro 13699
imp 13515 89
= 112 789
imp 13702 89
imp 4648 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
s 10583
= 7 13709
imp 13710 89
all 13711
imp 13712 89
* 1 13709
+ 13714 5
= 112 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13713 13720
imp 13721 89
imp 13722 89
all 13723
= 241 272
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 270 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
all 13734
spec 561 5 2451
spec 13735 1 13736
spec 559 112 13737
= 127 9461
imp 13739 89
imp 5611 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
spec 13743 1 2451
= 127 252
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 250 13751
imp 13752 89
= 382 272
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 270 13758
imp 13759 89
= 382 291
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 289 13765
imp 13766 89
imp 13760 13767
imp 376 13768
all 13769
all 13770
= 169 385
imp 13772 89
all 13773
imp 13774 89
+ 390 17
= 127 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
imp 13783 89
imp 13771 13784
imp 13785 89
imp 13786 89
imp 13753 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
spec 4646 17 2451
s 3347
= 244 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 51
= 112 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
* 283 127
s 13808
= 282 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 280
= 241 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
imp 962 13822
imp 1372 13823
all 13824
all 13825
imp 13826 13723
imp 13827 89
imp 13828 89
imp 13807 13829
imp 13830 89
spec 13790 5 2451
mp 13807 2451 2451
= 7 607
imp 13834 89
all 13835
imp 13836 89
* 1 607
+ 13838 5
= 382 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
+ 13306 1
* 6458 241
s 13848
= 13847 13849
imp 13850 89
all 13851
imp 13852 89
* 1 13849
+ 13854 13305
= 382 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13853 13860
imp 13861 89
imp 13846 13862
imp 6414 13863
* 283 382
s 13865
= 282 13866
imp 13867 89
all 13868
imp 13869 89
* 1 13866
+ 13871 280
= 344 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
imp 749 13879
imp 13594 13880
all 13881
spec 13882 5 2451
spec 13864 1 13883
= 4964 345
imp 13885 89
all 13886
imp 13887 89
= 5100 5
imp 13889 89
all 13890
imp 13891 89
= 381 5
imp 13893 89
all 13894
imp 13895 89
imp 13892 13896
imp 6383 13897
imp 108 7253
imp 2088 13899
all 13900
spec 125 6 2451
spec 13901 382 13902
spec 13898 383 13903
mp 1372 13904 2451
spec 102 382 2451
mp 13888 13905 13906
mp 9275 13884 13907
mp 962 13908 2451
intro 13909
intro 13910
gen 13911
gen 13912
mp 13826 2451 13913
mp 13722 13914 2451
intro 13915
mp 13828 13833 13916
intro 13917
mp 13831 13832 13918
intro 13919
mp 13792 13793 13920
intro 13921
mp 4648 2451 13922
+ 1377 1
* 1643 17
s 13925
= 13924 13926
imp 13927 89
all 13928
imp 13929 89
* 1 13926
+ 13931 1376
= 112 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13930 13937
imp 13938 89
= 343 13926
imp 13940 89
all 13941
imp 13942 89
+ 13931 127
= 112 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13943 13949
imp 13950 89
* 5884 112
s 13952
= 304 13953
imp 13954 89
all 13955
imp 13956 89
* 1 13953
+ 13958 241
= 127 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13957 13964
imp 13965 89
= 7 13953
imp 13967 89
all 13968
imp 13969 89
+ 13958 5
= 127 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13970 13976
imp 13977 89
imp 13978 8472
imp 13966 13979
* 5968 127
s 13981
= 169 13982
imp 13983 89
all 13984
imp 13985 89
* 1 13982
+ 13987 17
= 241 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13986 13993
imp 13994 89
= 7 13982
imp 13996 89
all 13997
imp 13998 89
+ 13987 5
= 241 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 13999 14005
imp 14006 89
imp 14007 104
imp 13995 14008
all 14009
= 169 607
imp 14011 89
all 14012
imp 14013 89
+ 13838 17
= 382 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 13846 104
imp 14022 14023
all 14024
all 14025
= 344 685
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 683 14031
imp 14032 89
= 344 835
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 834 14038
imp 14039 89
imp 14040 104
imp 14033 14041
all 14042
all 14043
all 14044
spec 848 17 2451
spec 14045 5 14046
spec 14026 342 14047
spec 14010 112 14048
spec 13980 789 14049
mp 13951 14050 2451
= 304 303
imp 14052 89
all 14053
imp 14054 89
= 3768 383
imp 14056 89
all 14057
imp 14058 89
s 10586
= 7 14060
imp 14061 89
all 14062
imp 14063 89
* 1 14060
+ 14065 5
= 127 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14064 14071
imp 14072 89
+ 385 1
= 14074 13953
imp 14075 89
all 14076
imp 14077 89
+ 13958 384
= 127 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14078 14084
imp 14085 89
imp 14073 14086
imp 14059 14087
imp 9275 13823
all 14089
spec 14090 127 2451
spec 14088 1 14091
spec 92 342 2451
mp 14055 14092 14093
mp 13722 14094 2451
mp 13939 14051 14095
mp 13702 13923 14096
intro 14097
mp 13705 13746 14098
intro 14099
mp 13745 2451 14100
intro 14101
gen 14102
mp 13724 13738 14103
intro 14104
dne 14105
intro 14106
mp 1356 2451 2451
intro 14108
intro 14109
mp 1358 2451 14110
intro 14111
dne 14112
mp 1356 14107 14113
intro 14114
mp 994 2451 2451
intro 14116
intro 14117
mp 1358 2451 14118
intro 14119
dne 14120
mp 994 14115 14121
intro 14122
mp 1359 2451 2451
intro 14124
intro 14125
mp 1361 2451 14126
intro 14127
dne 14128
mp 1359 14123 14129
intro 14130
mp 259 2451 2451
intro 14132
intro 14133
mp 1361 2451 14134
intro 14135
dne 14136
mp 259 14131 14137
intro 14138
mp 1362 14139 2451
mp 13708 2451 14140
intro 14141
gen 14142
mp 1364 2451 14143
intro 14144
dne 14145
mp 13701 2451 14146
intro 14147
gen 14148
mp 1367 2451 14149
intro 14150
dne 14151
intro 14152
gen 14153
gen 14154
mp 1413 13700 14155
intro 14156
= 5 51
= 17 51
= 343 13794
imp 14160 89
all 14161
imp 14162 89
+ 13799 127
= 112 14164
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14163 14169
imp 14170 89
= 7 13794
imp 14172 89
all 14173
imp 14174 89
+ 13799 5
= 112 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
imp 14183 2609
imp 14171 14184
s 4357
= 169 14186
imp 14187 89
all 14188
imp 14189 89
* 1 14186
+ 14191 17
= 127 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14190 14197
imp 14198 89
= 7 14186
imp 14200 89
all 14201
imp 14202 89
+ 14191 5
= 127 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14203 14209
imp 14210 89
imp 14211 104
imp 14199 14212
all 14213
= 382 685
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 683 14219
imp 14220 89
= 382 835
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 834 14226
imp 14227 89
imp 14228 104
imp 14221 14229
all 14230
all 14231
all 14232
spec 848 5 2451
spec 14233 1 14234
spec 846 0 14235
spec 14214 17 14236
spec 14185 51 14237
mp 1329 14238 2451
mp 259 14239 2451
intro 14240
mp 1329 2451 2451
intro 14242
intro 14243
mp 1331 2451 14244
intro 14245
dne 14246
mp 1329 14241 14247
intro 14248
mp 450 2451 2451
intro 14250
intro 14251
mp 1331 2451 14252
intro 14253
dne 14254
mp 450 14249 14255
intro 14256
mp 1332 2451 2451
intro 14258
intro 14259
mp 1334 2451 14260
intro 14261
dne 14262
mp 1332 14257 14263
intro 14264
mp 1334 2451 14134
intro 14266
dne 14267
mp 259 14265 14268
intro 14269
mp 1335 14270 2451
mp 14159 2451 14271
intro 14272
gen 14273
mp 1337 2451 14274
intro 14275
dne 14276
mp 14158 2451 14277
intro 14278
gen 14279
mp 1340 2451 14280
intro 14281
dne 14282
intro 14283
gen 14284
mp 1344 14157 14285
intro 14286
imp 204 89
spec 780 1 2451
spec 779 5 14289
mp 14288 14290 2451
mp 186 2451 14291
intro 14292
dne 14293
intro 14294
gen 14295
gen 14296
mp 1317 14287 14297
intro 14298
imp 447 1231
= 2 17
imp 14301 89
all 14302
imp 14303 89
= 1233 241
imp 333 1291
imp 14306 89
imp 14307 89
imp 14305 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14304 14322
imp 14323 89
imp 14300 14324
imp 14325 89
* 55 51
= 14327 1
+ 0 5
= 14329 5
+ 0 17
= 14331 17
= 14327 5
= 381 0
imp 14334 89
all 14335
imp 14336 89
imp 14337 1231
= 2 112
imp 14339 89
all 14340
imp 14341 89
= 1233 382
imp 1070 1291
imp 14344 89
imp 14345 89
imp 14343 14346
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
imp 14342 14360
imp 14361 89
imp 14338 14362
imp 14363 89
imp 14333 14364
imp 1402 14365
imp 462 14366
imp 1437 14367
imp 14332 14368
= 1233 112
= 343 0
imp 14371 89
all 14372
imp 14373 89
imp 14374 1231
= 2 127
imp 14376 89
all 14377
imp 14378 89
= 1233 344
imp 1796 1291
imp 14381 89
imp 14382 89
imp 14380 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14379 14397
imp 14398 89
imp 14375 14399
imp 14400 89
imp 1284 14401
imp 410 14402
imp 1282 14403
imp 8189 14404
imp 14370 14405
all 14406
+ 0 127
= 14408 127
= 304 0
imp 14410 89
all 14411
imp 14412 89
imp 14413 1231
= 2 241
imp 14415 89
all 14416
imp 14417 89
= 1233 305
imp 1503 1291
imp 14420 89
imp 14421 89
imp 14419 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14418 14436
imp 14437 89
imp 14414 14438
imp 14439 89
imp 1284 14440
imp 4648 14441
imp 1282 14442
imp 1258 14443
imp 14409 14444
all 14445
all 14446
= 3768 0
imp 14448 89
all 14449
imp 14450 89
imp 14451 1231
= 2 382
imp 14453 89
all 14454
imp 14455 89
= 1233 334
imp 4716 1291
imp 14458 89
imp 14459 89
imp 14457 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14456 14474
imp 14475 89
imp 14452 14476
imp 14477 89
imp 1284 14478
imp 410 14479
imp 1282 14480
imp 333 14481
imp 14305 14482
all 14483
all 14484
all 14485
= 1097 0
imp 14487 89
all 14488
imp 14489 89
imp 14490 1102
= 2 344
imp 14492 89
all 14493
imp 14494 89
= 1233 260
imp 1282 1190
imp 14497 89
imp 14498 89
imp 1147 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14495 14516
imp 14517 89
imp 14491 14518
imp 14519 89
imp 1096 14520
imp 410 14521
imp 1282 14522
imp 1070 14523
imp 14343 14524
all 14525
all 14526
all 14527
all 14528
spec 8370 0 8371
spec 14529 51 14530
spec 14486 5 14531
spec 14447 1 14532
spec 14407 51 14533
spec 14369 1 14534
spec 3 5 2451
mp 14330 14535 14536
mp 987 14537 2451
mp 462 14538 2451
mp 987 14539 2451
* 245 51
= 14541 1
= 14541 52
refl 14327
law 14544
subst 14543 55 1 2724 14545
subst 14542 52 1 8387 14546
mp 14328 14540 14547
mp 14326 2451 14548
intro 14549
gen 14550
mp 1030 8120 14551
intro 14552
dne 14553
gen 14554
mp 1313 14299 14555
intro 14556
spec 181 382 2451
= 4964 5
imp 14559 89
all 14560
imp 14561 89
= 4834 5
imp 14563 89
all 14564
imp 14565 89
imp 14562 14566
imp 5556 14567
= 4957 17
imp 14569 89
all 14570
imp 14571 89
= 4957 5
imp 14573 89
all 14574
imp 14575 89
imp 108 14576
imp 14572 14577
all 14578
spec 125 383 2451
spec 14579 241 14580
spec 14568 382 14581
mp 1101 14582 2451
mp 1108 14583 13030
mp 8324 14558 14584
intro 14585
dne 14586
intro 14587
mp 1103 2451 14588
+ 305 382
= 14590 334
imp 4832 4751
imp 14592 89
imp 14593 89
imp 3707 14594
imp 14595 89
imp 14596 89
imp 4716 14597
imp 14598 89
imp 14599 89
imp 14591 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
spec 1208 112 2451
+ 344 241
= 14613 305
imp 10829 89
imp 5611 14615
imp 14616 89
imp 14617 89
imp 1538 14618
imp 14619 89
imp 14620 89
imp 4931 14621
imp 14622 89
imp 14623 89
imp 14614 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
spec 14609 17 2451
= 6230 344
imp 10821 89
imp 4648 14635
imp 14636 89
imp 14637 89
imp 1070 14638
imp 14639 89
imp 14640 89
imp 4808 14641
imp 14642 89
imp 14643 89
imp 14634 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
spec 14630 5 2451
spec 14647 1 2451
mp 1034 2451 2451
mp 1070 2451 2451
mp 1094 2451 2451
mp 1096 13372 2451
intro 14655
mp 1617 14654 14656
intro 14657
mp 1734 14653 14658
intro 14659
mp 1737 14652 14660
intro 14661
mp 1740 14651 14662
intro 14663
mp 14649 14650 14664
intro 14665
mp 14632 14633 14666
intro 14667
mp 14611 14612 14668
intro 14669
intro 14670
mp 1211 14589 14671
intro 14672
intro 14673
intro 14674
intro 14675
intro 14676
intro 14677
gen 14678
gen 14679
gen 14680
gen 14681
gen 14682
gen 14683
gen 14684
mp 1226 14557 14685
intro 14686
imp 1368 89
all 14688
imp 14689 89
imp 1031 14690
all 14691
imp 1341 89
all 14693
imp 14694 89
ind 1031
spec 14693 51 2451
mp 462 14697 2451
intro 14698
mp 14695 14696 14699
imp 9305 89
all 14701
imp 14702 89
spec 14701 58 2451
* 303 112
s 14705
+ 14706 1
= 14707 9280
imp 14708 89
all 14709
imp 14710 89
+ 9285 14705
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 89
imp 9278 14720
imp 14721 89
imp 14722 89
imp 259 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 1402 14731
spec 1027 5 2451
spec 14732 1 14733
mp 987 14734 2451
mp 1025 14704 14735
intro 14736
mp 14703 2451 14737
intro 14738
gen 14739
mp 1030 2451 14740
intro 14741
dne 14742
intro 14743
gen 14744
mp 14692 14700 14745
mp 1032 14687 14746
intro 14747
* 303 127
s 14749
+ 14750 1
= 14751 9280
imp 14752 89
all 14753
imp 14754 89
+ 9285 14749
= 17 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
imp 14763 89
imp 9278 14764
imp 14765 89
imp 14766 89
imp 259 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
* 383 241
s 14776
+ 14777 1
= 14778 13524
imp 14779 89
all 14780
imp 14781 89
+ 13529 14776
= 17 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 89
imp 13522 14791
imp 14792 89
imp 14793 89
imp 259 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
= 7 604
imp 14803 89
all 14804
imp 14805 89
* 1 604
+ 14807 5
= 382 14808
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 14806 14813
imp 14814 89
imp 14815 279
imp 13519 14816
all 14817
all 14818
imp 14819 89
imp 14790 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 749 279
imp 13594 14828
all 14829
all 14830
imp 14831 89
imp 13612 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
* 380 17
= 334 908
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 906 14846
imp 14847 89
imp 14848 279
imp 900 14849
all 14850
all 14851
imp 14852 89
imp 896 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
all 14861
all 14862
spec 931 5 2451
spec 14863 1 14864
spec 929 380 14865
spec 14840 14841 14866
* 345 382
s 14868
+ 14869 1
= 14870 13599
imp 14871 89
all 14872
imp 14873 89
+ 13604 14868
= 17 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 89
imp 13597 14883
imp 14884 89
imp 14885 89
imp 259 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
* 306 344
s 14895
+ 14896 1
= 14897 7150
imp 14898 89
all 14899
imp 14900 89
+ 7155 14895
= 17 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14901 14907
imp 14908 89
imp 14909 89
imp 7148 14910
imp 14911 89
imp 14912 89
imp 259 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
= 112 252
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 250 14926
imp 14927 89
= 241 291
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 289 14933
imp 14934 89
imp 13731 14935
imp 13594 14936
all 14937
all 14938
= 112 14875
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14874 14944
imp 14945 89
imp 14946 89
imp 14939 14947
imp 14948 89
imp 14949 89
imp 14928 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
spec 14919 5 2451
spec 14953 1 2451
= 244 14186
imp 14958 89
all 14959
imp 14960 89
+ 14191 51
= 127 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14961 14967
imp 14968 89
= 231 383
imp 14970 89
all 14971
imp 14972 89
= 231 345
imp 14974 89
all 14975
imp 14976 89
* 51 127
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 241 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
imp 14992 14183
imp 14977 14993
spec 14818 0 2451
spec 14994 51 14995
spec 466 241 2451
mp 14973 14996 14997
mp 14969 14998 2451
mp 259 2451 14999
= 5 344
imp 15001 89
* 283 241
s 15003
= 282 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 280
= 382 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
= 7131 306
imp 15018 89
all 15019
imp 15020 89
= 6459 1043
imp 15022 89
all 15023
imp 15024 89
* 6458 382
s 15026
= 7 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 5
= 344 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
* 6458 127
s 15041
= 7 15042
imp 15043 89
all 15044
imp 15045 89
* 1 15042
+ 15047 5
= 241 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15046 15053
imp 15054 89
imp 15040 15055
imp 15025 15056
imp 915 14815
imp 7145 15058
all 15059
spec 15060 6 2451
spec 15057 58 15061
= 6459 6
imp 15063 89
all 15064
imp 15065 89
imp 13896 15066
spec 175 6 2451
spec 15067 344 15068
mp 376 15069 2451
mp 15021 15062 15070
= 381 334
imp 15072 89
all 15073
imp 15074 89
* 380 382
s 15076
= 7 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 5
= 344 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
= 13847 15027
imp 15091 89
all 15092
imp 15093 89
+ 15032 13305
= 344 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15094 15100
imp 15101 89
imp 15090 15102
imp 15075 15103
* 283 344
s 15105
= 282 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 280
= 305 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
imp 915 15119
imp 264 15120
all 15121
spec 15122 5 2451
spec 15104 1 15123
mp 376 15124 2451
all 15060
imp 1917 948
all 15127
all 15128
= 381 1043
imp 15130 89
all 15131
imp 15132 89
imp 842 15090
imp 15133 15134
imp 15129 15135
* 168 334
s 15137
= 7 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 5
= 260 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
imp 15151 915
imp 1583 15152
all 15153
all 15154
imp 14815 915
imp 7145 15156
imp 15155 15157
all 15158
* 168 260
s 15160
= 7 15161
imp 15162 89
all 15163
imp 15164 89
* 1 15161
+ 15166 5
= 1035 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15165 15172
imp 15173 89
imp 15174 947
imp 734 15175
all 15176
all 15177
imp 749 947
imp 955 15179
imp 15178 15180
all 15181
all 15182
* 168 1035
s 15184
= 7 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 5
= 1156 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
= 260 742
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 740 15203
imp 15204 89
imp 15198 15205
imp 734 15206
all 15207
all 15208
= 305 861
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 859 15214
imp 15215 89
imp 15216 15151
imp 955 15217
imp 15209 15218
all 15219
all 15220
all 15221
* 168 1156
s 15223
= 7 15224
imp 15225 89
all 15226
imp 15227 89
* 1 15224
+ 15229 5
= 1119 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15228 15235
imp 15236 89
imp 15237 749
imp 734 15238
all 15239
all 15240
imp 962 15174
imp 955 15242
imp 15241 15243
all 15244
all 15245
all 15246
all 15247
= 1148 940
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 938 15253
imp 15254 89
imp 15255 749
imp 734 15256
all 15257
all 15258
= 1156 742
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 740 15264
imp 15265 89
imp 962 15266
imp 955 15267
imp 15259 15268
all 15269
all 15270
all 15271
all 15272
all 15273
spec 971 241 2451
spec 15274 127 15275
spec 15248 112 15276
spec 15222 17 15277
spec 15183 345 15278
spec 15159 5 15279
spec 15136 1 15280
mp 15126 15281 2451
mp 13519 15282 2451
mp 279 15283 2451
mp 14815 15125 15284
mp 15017 15071 15285
intro 15286
= 25 305
imp 15288 89
all 15289
imp 15290 89
imp 7818 89
imp 15292 13896
imp 121 15293
spec 210 5 2451
spec 15294 344 15295
= 381 6
imp 15297 89
all 15298
imp 15299 89
imp 15300 121
spec 494 5 2451
spec 15301 344 15302
mp 13519 15303 2451
mp 15291 15296 15304
mp 15002 15305 2451
mp 376 15287 15306
mp 298 2451 15307
intro 15308
* 6 17
s 15310
+ 15311 1
s 6
* 15313 127
s 15314
= 15312 15315
imp 15316 89
all 15317
imp 15318 89
* 1 15315
+ 15320 15310
= 241 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 15319 15326
imp 15327 89
subst 2932 5 344 2451 3325
+ 1045 1
* 1921 127
s 15331
= 15330 15332
imp 15333 89
all 15334
imp 15335 89
* 1 15332
+ 15337 1044
= 241 15338
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 15336 15343
imp 15344 89
= 7 9467
imp 15346 89
all 15347
imp 15348 89
* 1 9467
+ 15350 5
= 127 15351
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 15349 15356
imp 15357 89
= 1097 9467
imp 15359 89
all 15360
imp 15361 89
+ 15350 344
= 127 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15362 15368
imp 15369 89
= 4834 9494
imp 15371 89
all 15372
imp 15373 89
* 1 9494
+ 15375 305
= 241 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
= 7 9494
imp 15384 89
all 15385
imp 15386 89
+ 15375 5
= 241 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
imp 15395 13114
imp 15383 15396
= 169 9521
imp 15398 89
all 15399
imp 15400 89
* 1 9521
+ 15402 17
= 382 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15401 15408
imp 15409 89
= 7 9521
imp 15411 89
all 15412
imp 15413 89
+ 15402 5
= 382 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 104
imp 15410 15423
all 15424
= 169 15077
imp 15426 89
all 15427
imp 15428 89
+ 15082 17
= 344 15430
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 15429 15435
imp 15436 89
imp 15090 104
imp 15437 15438
all 15439
all 15440
= 305 685
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 683 15446
imp 15447 89
= 305 835
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 834 15453
imp 15454 89
imp 15455 104
imp 15448 15456
all 15457
all 15458
all 15459
spec 848 112 2451
spec 15460 17 15461
spec 15441 344 15462
spec 15425 382 15463
spec 15397 1 15464
* 306 241
s 15466
= 1097 15467
imp 15468 89
all 15469
imp 15470 89
* 1 15467
+ 15472 344
= 382 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15471 15478
imp 15479 89
= 4834 306
imp 15481 89
all 15482
imp 15483 89
= 4957 1043
imp 15485 89
all 15486
imp 15487 89
* 1043 382
s 15489
= 7 15490
imp 15491 89
all 15492
imp 15493 89
* 1 15490
+ 15495 5
= 344 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 15494 15501
imp 15502 89
imp 15503 15395
imp 15488 15504
spec 15060 344 2451
spec 15505 382 15506
spec 92 345 2451
mp 15484 15507 15508
mp 15480 15509 2451
mp 15370 15465 15510
= 169 648
imp 15512 89
all 15513
imp 15514 89
* 1 648
+ 15516 17
= 241 15517
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 15515 15522
imp 15523 89
subst 15524 5 344 2451 2451
mp 15358 15511 15525
subst 15345 382 1 15526 2451
subst 15328 344 5 15329 15527
mp 298 2451 15528
intro 15529
mp 15002 15309 15530
intro 15531
dne 15532
intro 15533
intro 15534
gen 15535
gen 15536
mp 13522 2451 15537
mp 14790 15538 2451
intro 15539
mp 14793 15000 15540
intro 15541
mp 14796 14957 15542
intro 15543
mp 14955 14956 15544
intro 15545
intro 15546
mp 14819 2451 2451
intro 15548
intro 15549
mp 14821 2451 15550
intro 15551
dne 15552
mp 14819 15547 15553
intro 15554
mp 14790 2451 2451
intro 15556
intro 15557
mp 14821 2451 15558
intro 15559
dne 15560
mp 14790 15555 15561
intro 15562
mp 14822 15563 2451
mp 14921 2451 15564
intro 15565
gen 15566
mp 14824 2451 15567
intro 15568
dne 15569
mp 14894 2451 15570
intro 15571
gen 15572
mp 14827 14867 15573
intro 15574
dne 15575
intro 15576
mp 896 2451 2451
intro 15578
intro 15579
mp 977 2451 15580
intro 15581
dne 15582
mp 896 15577 15583
intro 15584
mp 975 2451 2451
intro 15586
intro 15587
mp 977 2451 15588
intro 15589
dne 15590
mp 975 15585 15591
intro 15592
mp 978 2451 2451
intro 15594
intro 15595
mp 980 2451 15596
intro 15597
dne 15598
mp 978 15593 15599
intro 15600
mp 980 2451 14134
intro 15602
dne 15603
mp 259 15601 15604
intro 15605
mp 981 15606 2451
mp 14802 2451 15607
intro 15608
gen 15609
mp 983 2451 15610
intro 15611
dne 15612
mp 14775 2451 15613
intro 15614
gen 15615
mp 986 2451 15616
intro 15617
dne 15618
intro 15619
gen 15620
gen 15621
mp 1028 14748 15622
intro 15623
* 380 344
s 15625
= 7 15626
imp 15627 89
all 15628
imp 15629 89
* 1 15626
+ 15631 5
= 305 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15630 15637
imp 15638 89
imp 15639 89
all 15640
imp 947 89
all 15642
imp 15643 89
= 260 272
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 270 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
all 15654
spec 561 382 2451
spec 15655 241 15656
spec 15644 5 15657
= 169 15626
imp 15659 89
all 15660
imp 15661 89
+ 15631 17
= 305 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15662 15668
imp 15669 89
* 342 305
s 15671
= 7 15672
imp 15673 89
all 15674
imp 15675 89
* 1 15672
+ 15677 5
= 334 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15676 15683
imp 15684 89
* 342 382
s 15686
= 169 15687
imp 15688 89
all 15689
imp 15690 89
* 1 15687
+ 15692 17
= 344 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15691 15698
imp 15699 89
= 7 15687
imp 15701 89
all 15702
imp 15703 89
+ 15692 5
= 344 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15704 15710
imp 15711 89
imp 15712 104
imp 15700 15713
* 303 344
s 15715
= 169 15716
imp 15717 89
all 15718
imp 15719 89
* 1 15716
+ 15721 17
= 305 15722
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 15720 15727
imp 15728 89
= 7 15716
imp 15730 89
all 15731
imp 15732 89
+ 15721 5
= 305 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15733 15739
imp 15740 89
imp 15741 104
imp 15729 15742
all 15743
* 380 305
s 15745
= 169 15746
imp 15747 89
all 15748
imp 15749 89
* 1 15746
+ 15751 17
= 334 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15750 15757
imp 15758 89
= 7 15746
imp 15760 89
all 15761
imp 15762 89
+ 15751 5
= 334 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 15763 15769
imp 15770 89
imp 15771 104
imp 15759 15772
all 15773
all 15774
= 260 685
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 683 15780
imp 15781 89
= 260 835
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 834 15787
imp 15788 89
imp 15789 104
imp 15782 15790
all 15791
all 15792
all 15793
spec 848 241 2451
spec 15794 127 15795
spec 15775 17 15796
spec 15744 1 15797
spec 15714 5 15798
imp 15685 15712
imp 1577 15800
imp 900 15152
all 15802
spec 15803 17 2451
spec 15801 1 15804
mp 1911 15805 2451
mp 15639 15806 2451
mp 13846 15799 15807
mp 14022 15808 2451
subst 15685 1 5 15809 2451
mp 15670 2451 15810
intro 15811
gen 15812
mp 15641 15658 15813
intro 15814
dne 15815
intro 15816
intro 15817
intro 15818
gen 15819
gen 15820
gen 15821
gen 15822
gen 15823
gen 15824
gen 15825
mp 972 15624 15826
intro 15827
imp 587 510
imp 235 15829
all 15830
+ 241 17
+ 15832 1
= 15833 5
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15831 15838
imp 15839 89
imp 15840 89
imp 235 15841
imp 15842 89
imp 15843 89
all 15844
+ 1771 1
= 15846 5
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 513 15851
imp 15852 89
imp 15853 89
imp 235 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
spec 523 113 2451
spec 15859 5 15860
imp 947 279
imp 1372 15862
all 15863
all 15864
imp 15865 89
imp 1425 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 915 868
imp 900 15875
all 15876
all 15877
imp 15878 89
all 15879
= 3677 5
imp 15881 89
all 15882
imp 15883 89
imp 7266 510
imp 235 15885
all 15886
= 1104 5
imp 15888 89
all 15889
imp 15890 89
imp 947 868
imp 1372 15892
all 15893
all 15894
imp 15895 89
all 15896
imp 15897 89
imp 15891 15898
imp 15887 15899
imp 235 15900
imp 15151 868
imp 734 15902
all 15903
all 15904
imp 15905 89
all 15906
imp 15907 89
imp 14562 15908
imp 513 15909
imp 235 15910
all 15911
= 1035 742
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 740 15917
imp 15918 89
imp 15919 868
imp 734 15920
all 15921
all 15922
imp 15923 89
all 15924
imp 15925 89
imp 13892 15926
imp 513 15927
imp 235 15928
all 15929
all 15930
spec 881 127 2451
spec 15931 112 15932
spec 15912 17 15933
spec 15901 1 15934
mp 235 15935 2451
mp 15831 15936 2451
= 3677 15832
imp 15938 89
all 15939
imp 15940 89
= 1104 1771
imp 15942 89
all 15943
imp 15944 89
imp 15850 15891
imp 15945 15946
= 4964 17
imp 15948 89
all 15949
imp 15950 89
imp 108 14562
imp 15951 15952
all 15953
spec 125 127 2451
spec 15954 4297 15955
spec 15947 1 15956
= 4297 4297
spec 15939 5 2451
refl 4297
law 15960
mp 15958 15959 15961
intro 15962
mp 15941 15957 15963
mp 15837 15964 2451
mp 15884 15937 15965
imp 15151 279
imp 376 15967
all 15968
all 15969
imp 15970 89
imp 8177 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
= 343 14706
imp 15980 89
all 15981
imp 15982 89
* 1 14706
+ 15984 127
= 5 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15983 15990
imp 15991 89
= 127 14808
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 14806 15997
imp 15998 89
= 112 14808
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 14806 16004
imp 16005 89
imp 15999 16006
imp 1372 16007
all 16008
all 16009
imp 16010 89
imp 15992 16011
imp 16012 89
imp 16013 89
all 16014
imp 7266 639
imp 235 16016
all 16017
= 8 382
imp 16019 89
all 16020
imp 16021 89
imp 16022 720
imp 235 16023
all 16024
* 383 127
s 16026
= 169 16027
imp 16028 89
all 16029
imp 16030 89
* 1 16027
+ 16032 17
= 5 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16031 16038
imp 16039 89
= 241 742
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 740 16045
imp 16046 89
imp 16047 756
imp 376 16048
all 16049
all 16050
imp 16051 89
imp 16040 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 506 16057
imp 16025 16058
imp 716 16059
imp 506 591
imp 235 16061
all 16062
= 5 14015
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 14014 16068
imp 16069 89
= 382 908
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 906 16075
imp 16076 89
= 112 908
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 906 16082
imp 16083 89
imp 16077 16084
imp 734 16085
all 16086
all 16087
imp 16088 89
imp 16070 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 587 16094
imp 16063 16095
imp 583 16096
all 16097
spec 772 1 2451
spec 771 5 16099
spec 16098 112 16100
spec 16060 17 16101
mp 471 16102 2451
mp 16018 16103 2451
= 15846 17
imp 16105 89
all 16106
imp 16107 89
= 113 1771
imp 16109 89
all 16110
imp 16111 89
= 128 7370
imp 16113 89
all 16114
imp 16115 89
+ 7370 1
= 16117 5
imp 16118 89
all 16119
imp 16120 89
imp 16121 853
imp 16116 16122
= 3677 17
imp 16124 89
all 16125
imp 16126 89
imp 108 15884
imp 16127 16128
all 16129
spec 125 17 2451
spec 16130 15832 16131
spec 16123 5 16132
+ 17 241
= 16134 15832
spec 16110 241 2451
spec 4200 241 4201
mp 16135 16136 16137
intro 16138
mp 16112 16133 16139
mp 16108 16140 2451
mp 117 16104 16141
= 3768 347
imp 16143 89
all 16144
imp 16145 89
+ 352 382
= 17 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16146 16152
imp 16153 89
imp 15174 279
imp 338 16155
all 16156
all 16157
imp 16158 89
imp 16154 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
spec 16165 1 2451
imp 947 16006
imp 1372 16169
all 16170
all 16171
imp 16172 89
imp 15992 16173
imp 16174 89
spec 15974 17 2451
mp 15992 2451 2451
= 241 15083
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 15081 16182
imp 16183 89
= 127 15083
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 15081 16189
imp 16190 89
imp 16184 16191
imp 6383 16192
= 241 908
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 906 16198
imp 16199 89
imp 16077 16200
imp 338 16201
all 16202
spec 16203 5 2451
spec 16193 1 16204
mp 1372 16205 2451
* 380 334
s 16207
= 7 16208
imp 16209 89
all 16210
imp 16211 89
* 1 16208
+ 16213 5
= 260 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16212 16219
imp 16220 89
imp 16221 16184
imp 6383 16222
imp 15174 16077
imp 338 16224
all 16225
spec 16226 5 2451
spec 16223 1 16227
mp 1372 16228 2451
mp 947 16229 2451
mp 15999 16206 16230
intro 16231
intro 16232
gen 16233
gen 16234
mp 16172 16177 16235
intro 16236
mp 16175 16176 16237
intro 16238
mp 15976 16168 16239
intro 16240
intro 16241
mp 16010 2451 2451
intro 16243
intro 16244
mp 16012 2451 16245
intro 16246
dne 16247
mp 16010 16242 16248
intro 16249
intro 16177
intro 16251
mp 16012 2451 16252
intro 16253
dne 16254
mp 15992 16250 16255
intro 16256
mp 16013 16257 2451
mp 16167 2451 16258
intro 16259
gen 16260
mp 16015 16142 16261
intro 16262
dne 16263
mp 15979 2451 16264
intro 16265
gen 16266
mp 15880 15966 16267
intro 16268
dne 16269
intro 16270
mp 15837 2451 2451
intro 16272
intro 16273
mp 15839 2451 16274
intro 16275
dne 16276
mp 15837 16271 16277
intro 16278
mp 15831 2451 2451
intro 16280
intro 16281
mp 15839 2451 16282
intro 16283
dne 16284
mp 15831 16279 16285
intro 16286
mp 15840 2451 2451
intro 16288
intro 16289
mp 15842 2451 16290
intro 16291
dne 16292
mp 15840 16287 16293
intro 16294
mp 235 2451 2451
intro 16296
intro 16297
mp 15842 2451 16298
intro 16299
dne 16300
mp 235 16295 16301
intro 16302
mp 15843 16303 2451
mp 15874 2451 16304
intro 16305
gen 16306
mp 15845 15861 16307
intro 16308
dne 16309
gen 16310
gen 16311
gen 16312
gen 16313
mp 932 15828 16314
intro 16315
= 169 127
imp 16317 89
all 16318
imp 16319 89
imp 915 16006
imp 16320 16321
all 16322
all 16323
imp 16324 89
all 16325
imp 16326 89
imp 506 16327
all 16328
spec 16328 5 2451
spec 92 5 2451
mp 8129 16330 16331
intro 16332
= 169 342
imp 16334 89
all 16335
imp 16336 89
imp 16337 16321
all 16338
all 16339
imp 16340 89
all 16341
imp 16342 89
imp 646 16343
imp 16328 16344
all 16345
imp 447 869
all 16347
all 16348
imp 16349 89
all 16350
imp 16351 89
imp 14304 16352
ind 16328
= 0 272
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 270 16359
imp 16360 89
imp 14815 16361
imp 447 16362
all 16363
all 16364
spec 16350 0 2451
spec 181 5 2451
imp 97 13896
imp 14337 16368
spec 13901 0 13902
spec 16369 5 16370
mp 447 16371 2451
spec 97 5 2451
mp 14304 16372 16373
mp 8124 16367 16374
intro 16375
dne 16376
intro 16377
intro 16378
gen 16379
gen 16380
mp 16365 16366 16381
intro 16382
intro 16383
mp 16353 16354 16384
mp 506 2451 2451
= 169 303
imp 16387 89
all 16388
imp 16389 89
imp 947 756
imp 16390 16391
all 16392
all 16393
imp 16394 89
all 16395
imp 16396 89
imp 15090 89
all 16398
imp 915 89
all 16400
imp 16401 89
= 334 272
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 270 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
all 16412
spec 561 241 2451
spec 16413 127 16414
spec 16402 5 16415
imp 15151 16084
imp 991 16417
all 16418
all 16419
imp 16420 89
all 16421
imp 16422 89
* 342 241
s 16424
= 169 16425
imp 16426 89
all 16427
imp 16428 89
* 1 16425
+ 16430 17
= 5 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16429 16436
imp 16437 89
imp 16200 16084
imp 900 16439
all 16440
all 16441
imp 16442 89
imp 16438 16443
imp 16444 89
imp 16445 89
all 16446
= 231 241
imp 16448 89
all 16449
imp 16450 89
= 59 382
imp 16452 89
all 16453
imp 16454 89
imp 7266 16455
imp 235 16456
all 16457
* 303 382
s 16459
= 169 16460
imp 16461 89
all 16462
imp 16463 89
* 1 16460
+ 16465 17
= 5 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 16464 16471
imp 16472 89
= 382 940
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 938 16478
imp 16479 89
= 112 940
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 938 16485
imp 16486 89
imp 16480 16487
imp 1372 16488
all 16489
all 16490
imp 16491 89
imp 16473 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 7266 16497
imp 16458 16498
imp 16451 16499
= 231 382
imp 16501 89
all 16502
imp 16503 89
= 59 344
imp 16505 89
all 16506
imp 16507 89
imp 506 16508
imp 235 16509
all 16510
= 5 15663
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 15662 16516
imp 16517 89
= 344 15144
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 15142 16523
imp 16524 89
= 112 15144
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 15142 16530
imp 16531 89
imp 16525 16532
imp 734 16533
all 16534
all 16535
imp 16536 89
imp 16518 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16022 16542
imp 16511 16543
imp 16504 16544
all 16545
= 305 742
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 740 16551
imp 16552 89
imp 16553 756
imp 734 16554
all 16555
all 16556
imp 16557 89
imp 730 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 506 16563
imp 723 16564
imp 716 16565
all 16566
all 16567
spec 772 5 2451
spec 16568 112 16569
spec 16546 17 16570
spec 16500 1 16571
mp 583 16572 2451
= 8 344
imp 16574 89
all 16575
imp 16576 89
imp 16577 16455
imp 235 16578
spec 16579 1 2451
mp 235 16580 2451
imp 15884 108
imp 6709 16582
spec 125 1 2451
spec 124 112 16584
spec 16583 241 16585
mp 587 16586 2451
mp 4691 16587 2451
mp 16022 16581 16588
intro 16589
intro 16590
gen 16591
mp 594 16573 16592
= 4964 127
imp 16594 89
all 16595
imp 16596 89
imp 13892 108
imp 15291 16598
spec 124 382 16584
spec 16599 112 16600
* 342 344
s 16602
= 7 16603
imp 16604 89
all 16605
imp 16606 89
* 1 16603
+ 16608 5
= 305 16609
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 16607 16614
imp 16615 89
= 8 305
imp 16617 89
all 16618
imp 16619 89
imp 16616 16620
= 8 334
imp 16622 89
all 16623
imp 16624 89
imp 947 16625
all 16626
= 8 260
imp 16628 89
all 16629
imp 16630 89
imp 15651 16631
all 16632
all 16633
spec 777 382 2451
spec 16634 241 16635
spec 16627 17 16636
spec 16621 1 16637
mp 15090 16638 2451
mp 16577 16601 16639
mp 16597 16640 2451
mp 587 16593 16641
imp 15174 16487
imp 9275 16643
all 16644
all 16645
imp 16646 89
all 16647
imp 16648 89
spec 16647 1 2451
= 5 241
imp 16651 89
= 381 344
imp 16653 89
all 16654
imp 16655 89
= 382 15764
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 15763 16661
imp 16662 89
= 127 15764
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 15763 16668
imp 16669 89
imp 16663 16670
imp 16656 16671
= 241 15144
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 15142 16677
imp 16678 89
imp 16525 16679
imp 376 16680
all 16681
spec 16682 5 2451
spec 16672 1 16683
mp 900 16684 2451
* 380 260
s 16686
= 7 16687
imp 16688 89
all 16689
imp 16690 89
* 1 16687
+ 16692 5
= 1035 16693
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 16691 16698
imp 16699 89
imp 16700 16663
imp 16656 16701
imp 15198 16525
imp 376 16703
all 16704
spec 16705 5 2451
spec 16702 1 16706
mp 900 16707 2451
mp 15151 16708 2451
mp 16200 16685 16709
intro 16710
spec 15294 241 15295
spec 15301 241 15302
mp 991 16713 2451
mp 6811 16712 16714
mp 16652 16715 2451
mp 900 16711 16716
mp 16084 2451 16717
intro 16718
* 6 305
s 16720
= 169 16721
imp 16722 89
all 16723
imp 16724 89
* 1 16721
+ 16726 17
= 127 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16725 16732
imp 16733 89
subst 2932 5 241 2451 3325
* 383 334
s 16736
= 7 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 5
= 260 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
* 345 305
s 16751
= 7 16752
imp 16753 89
all 16754
imp 16755 89
* 1 16752
+ 16757 5
= 127 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16756 16763
imp 16764 89
= 343 16737
imp 16766 89
all 16767
imp 16768 89
+ 16742 127
= 260 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16769 16775
imp 16776 89
* 345 260
s 16778
= 304 16779
imp 16780 89
all 16781
imp 16782 89
* 1 16779
+ 16784 241
= 1035 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
= 7 16779
imp 16793 89
all 16794
imp 16795 89
+ 16784 5
= 1035 16797
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 16796 16802
imp 16803 89
imp 16804 8472
imp 16792 16805
* 306 1035
s 16807
= 169 16808
imp 16809 89
all 16810
imp 16811 89
* 1 16808
+ 16813 17
= 1156 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16812 16819
imp 16820 89
= 7 16808
imp 16822 89
all 16823
imp 16824 89
+ 16813 5
= 1156 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16825 16831
imp 16832 89
imp 16833 104
imp 16821 16834
all 16835
* 380 1156
s 16837
= 169 16838
imp 16839 89
all 16840
imp 16841 89
* 1 16838
+ 16843 17
= 1119 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16842 16849
imp 16850 89
= 7 16838
imp 16852 89
all 16853
imp 16854 89
+ 16843 5
= 1119 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 16855 16861
imp 16862 89
imp 16863 104
imp 16851 16864
all 16865
all 16866
= 1148 685
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 683 16872
imp 16873 89
= 1148 835
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 834 16879
imp 16880 89
imp 16881 104
imp 16874 16882
all 16883
all 16884
all 16885
spec 848 334 2451
spec 16886 305 16887
spec 16867 241 16888
spec 16836 112 16889
spec 16806 1 16890
mp 16777 16891 2451
mp 16750 16892 2451
subst 16765 112 1 16893 2451
intro 16894
* 6 260
s 16896
= 169 16897
imp 16898 89
all 16899
imp 16900 89
* 1 16897
+ 16902 17
= 1035 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16901 16908
imp 16909 89
subst 13154 241 5 16735 13215
subst 16910 5 241 16911 2451
mp 16750 16895 16912
subst 16734 241 5 16735 16913
mp 16084 2451 16914
intro 16915
mp 16652 16719 16916
intro 16917
dne 16918
intro 16919
intro 16920
gen 16921
gen 16922
mp 16420 16650 16923
intro 16924
intro 16925
mp 16442 2451 2451
intro 16927
intro 16928
mp 16444 2451 16929
intro 16930
dne 16931
mp 16442 16926 16932
intro 16933
mp 16438 2451 2451
intro 16935
intro 16936
mp 16444 2451 16937
intro 16938
dne 16939
mp 16438 16934 16940
intro 16941
mp 16445 16942 2451
mp 16649 2451 16943
intro 16944
gen 16945
mp 16447 16642 16946
intro 16947
dne 16948
mp 16423 2451 16949
intro 16950
gen 16951
mp 16399 16416 16952
intro 16953
dne 16954
mp 16397 2451 16955
intro 16956
gen 16957
mp 16326 16386 16958
intro 16959
dne 16960
intro 16961
= 25 168
imp 16963 89
all 16964
imp 16965 89
imp 186 108
imp 16966 16967
spec 124 193 16584
spec 16968 17 16969
spec 102 1 2451
mp 102 16970 16971
mp 646 16972 2451
mp 506 16962 16973
intro 16974
intro 16975
gen 16976
mp 16346 16385 16977
mp 16329 16333 16978
intro 16979
intro 16980
intro 16981
gen 16982
gen 16983
gen 16984
gen 16985
mp 882 16316 16986
intro 16987
+ 693 5
= 16989 241
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 834 16994
imp 16995 89
+ 693 17
= 16997 241
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 683 17002
imp 17003 89
= 381 16425
imp 17005 89
all 17006
imp 17007 89
* 16425 1
+ 17009 112
= 17010 382
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17008 17015
imp 17016 89
= 7 16425
imp 17018 89
all 17019
imp 17020 89
+ 17009 5
= 17022 382
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17021 17027
imp 17028 89
imp 17029 7818
imp 17017 17030
* 16460 1
+ 17032 17
= 17033 344
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 16464 17038
imp 17039 89
= 7 16460
imp 17041 89
all 17042
imp 17043 89
+ 17032 5
= 17045 344
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17044 17050
imp 17051 89
imp 17052 104
imp 17040 17053
all 17054
= 805 305
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 804 17060
imp 17061 89
= 530 305
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 528 17067
imp 17068 89
imp 17069 104
imp 17062 17070
all 17071
all 17072
spec 824 127 2451
spec 17073 265 17074
spec 17055 5 17075
spec 17031 1 17076
+ 16430 5
= 382 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17021 17083
imp 17084 89
imp 17085 17029
* 736 1
+ 17087 5
= 17088 344
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 740 17093
imp 17094 89
imp 749 17095
all 17096
= 305 272
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 270 17102
imp 17103 89
= 544 305
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
imp 270 17109
imp 17110 89
imp 17104 17111
all 17112
all 17113
spec 829 127 2451
spec 17114 112 17115
spec 17097 17 17116
spec 17086 5 17117
mp 692 17118 2451
mp 17004 17077 17119
spec 17086 1 17117
mp 842 17121 2451
mp 16996 17120 17122
intro 17123
intro 17124
gen 17125
gen 17126
gen 17127
gen 17128
gen 17129
mp 849 16988 17130
intro 17131
mp 270 2451 2451
intro 17133
intro 17134
mp 278 2451 17135
intro 17136
dne 17137
mp 270 2451 17138
mp 276 2451 2451
intro 17140
intro 17141
mp 278 2451 17142
intro 17143
dne 17144
spec 16999 1 2451
* 651 5
+ 17147 17
= 17148 1
subst 13219 127 272 2451 13358
= 17148 42
= 693 684
spec 66 266 2451
spec 17152 1 17153
refl 544
law 17155
subst 17151 543 271 17154 17156
subst 17149 272 127 17150 17157
mp 545 17146 17158
intro 17159
mp 17001 2451 17160
intro 17161
gen 17162
mp 275 17145 17163
intro 17164
dne 17165
mp 548 17139 17166
intro 17167
intro 17168
gen 17169
gen 17170
gen 17171
gen 17172
mp 830 17132 17173
intro 17174
imp 791 89
all 17176
+ 786 17
= 787 17178
= 13334 4199
imp 17180 8406
spec 13342 17 13343
spec 17181 786 17182
+ 10583 127
= 17184 1
+ 9461 112
+ 10583 112
= 17186 17187
imp 506 7818
imp 121 17189
spec 214 5 2451
spec 17190 1 17191
= 381 303
imp 17193 89
all 17194
imp 17195 89
+ 1376 112
= 17197 382
+ 9461 127
= 17199 382
imp 17200 204
imp 17198 17201
imp 6985 17202
+ 384 127
= 17204 344
+ 10950 241
= 17206 344
imp 17207 204
imp 17205 17208
imp 7074 17209
all 17210
= 3768 306
imp 17212 89
all 17213
imp 17214 89
+ 346 241
= 17216 305
+ 10812 17
= 17218 305
imp 17219 204
imp 17217 17220
imp 17215 17221
all 17222
all 17223
+ 307 112
= 17225 334
* 306 1
+ 17227 17
= 17228 334
imp 17229 204
imp 17226 17230
imp 7605 17231
all 17232
all 17233
all 17234
= 787 260
= 790 260
imp 17237 204
imp 17236 17238
imp 785 17239
all 17240
all 17241
all 17242
all 17243
spec 799 241 2451
spec 17244 127 17245
spec 17235 17 17246
spec 17224 112 17247
spec 17211 1 17248
spec 17203 5 17249
mp 17196 17250 2451
mp 791 17251 2451
mp 788 17252 2451
mp 108 17192 17253
= 17184 382
= 17186 382
imp 17256 506
imp 17255 17257
imp 5894 17258
+ 384 241
= 17260 344
+ 10950 127
= 17262 344
imp 17263 204
imp 17261 17264
imp 5978 17265
all 17266
+ 346 382
= 17268 305
imp 17269 17220
imp 7502 17270
all 17271
all 17272
spec 17235 112 17246
spec 17273 17 17274
spec 17267 5 17275
spec 17259 1 17276
mp 785 17277 2451
mp 788 17278 2451
mp 791 17279 2451
mp 204 17254 17280
subst 2932 5 1 17281 3325
subst 6648 1 5 17282 6650
refl 17178
law 17284
subst 17188 5 1 17283 17285
= 1 17197
refl 790
law 17288
subst 17287 790 241 2451 17289
subst 13203 790 17178 17286 17290
subst 17185 241 17178 17291 2451
mp 17179 17183 17292
mp 7245 2451 17293
intro 17294
gen 17295
mp 17177 2451 17296
intro 17297
dne 17298
mp 37 2451 17299
intro 17300
gen 17301
mp 808 2451 17302
intro 17303
dne 17304
intro 17305
mp 816 2451 2451
intro 17307
intro 17308
mp 818 2451 17309
intro 17310
dne 17311
mp 816 17306 17312
intro 17313
mp 528 2451 2451
intro 17315
intro 17316
mp 818 2451 17317
intro 17318
dne 17319
mp 528 17314 17320
intro 17321
mp 819 17322 2451
intro 17323
mp 809 2451 2451
intro 17325
intro 17326
mp 811 2451 17327
intro 17328
dne 17329
mp 809 17324 17330
intro 17331
mp 804 2451 2451
intro 17333
intro 17334
mp 811 2451 17335
intro 17336
dne 17337
mp 804 17332 17338
intro 17339
mp 812 17340 2451
intro 17341
intro 17342
gen 17343
gen 17344
gen 17345
gen 17346
mp 825 17175 17347
intro 17348
s 17184
+ 17350 1
= 17351 17184
imp 17352 89
all 17353
imp 17354 89
spec 181 787 2451
+ 17197 1
= 17357 17184
imp 17358 89
all 17359
imp 17360 89
= 17351 17197
imp 17362 89
all 17363
imp 17364 89
+ 10586 241
s 17366
+ 17367 1
+ 10582 127
= 17368 17369
imp 17370 89
all 17371
imp 17372 89
+ 17369 1
= 17374 5
imp 17375 89
all 17376
imp 17377 89
= 17368 5
imp 17379 89
all 17380
imp 17381 89
imp 17378 17382
imp 17373 17383
* 345 127
+ 17385 382
s 17386
+ 17387 1
= 17388 17
imp 17389 89
all 17390
imp 17391 89
= 17388 5
imp 17393 89
all 17394
imp 17395 89
imp 108 17396
imp 17392 17397
all 17398
s 787
spec 125 17400 2451
spec 17399 790 17401
spec 17384 787 17402
+ 10583 303
+ 17404 1
= 17405 17197
imp 17406 89
all 17407
imp 17408 89
= 17351 17404
imp 17410 89
all 17411
imp 17412 89
+ 10586 383
= 17368 17414
imp 17415 89
all 17416
imp 17417 89
+ 17414 1
= 17419 5
imp 17420 89
all 17421
imp 17422 89
imp 17423 17382
imp 17418 17424
+ 786 342
spec 17399 17426 17401
spec 17425 790 17427
+ 10583 342
+ 17429 1
= 17430 17404
imp 17431 89
all 17432
imp 17433 89
= 17351 17429
imp 17435 89
all 17436
imp 17437 89
+ 10586 303
= 17368 17439
imp 17440 89
all 17441
imp 17442 89
+ 17439 1
= 17444 5
imp 17445 89
all 17446
imp 17447 89
imp 17448 17382
imp 17443 17449
+ 786 380
spec 17399 17451 17401
spec 17450 17426 17452
= 17400 17451
= 17350 1
imp 17455 17382
spec 110 17400 2451
spec 17456 17451 17457
= 1 17429
addS 786 112
law 17460
refl 17451
law 17462
subst 17459 17451 17400 17461 17463
mp 17454 17458 17464
mp 17438 17453 17465
+ 10583 1
= 17467 10583
imp 17468 89
all 17469
imp 17470 89
+ 10586 1
= 17472 10586
imp 17473 89
all 17474
imp 17475 89
+ 10586 5
= 17444 17477
imp 17478 89
all 17479
imp 17480 89
imp 7261 17481
imp 17476 17482
+ 17385 1
= 17484 17385
imp 17485 89
all 17486
imp 17487 89
+ 17385 17
+ 17489 1
+ 17385 5
= 17490 17491
imp 17492 89
all 17493
imp 17494 89
imp 108 17495
imp 17488 17496
all 17497
+ 15466 1
= 17499 112
imp 17500 89
all 17501
imp 17502 89
+ 15466 17
+ 17504 1
= 17505 135
imp 17506 89
all 17507
imp 17508 89
imp 108 17509
imp 17503 17510
all 17511
all 17512
spec 144 786 2451
spec 17513 786 17514
spec 17498 380 17515
spec 17483 342 17516
spec 92 786 2451
mp 17471 17517 17518
mp 785 17519 2451
mp 17434 17466 17520
mp 17413 17428 17521
+ 1376 1
= 17523 17197
imp 17524 89
all 17525
imp 17526 89
= 17405 1376
imp 17528 89
all 17529
imp 17530 89
= 17419 10582
imp 17532 89
all 17533
imp 17534 89
+ 10582 1
= 17536 5
imp 17537 89
all 17538
imp 17539 89
imp 17540 17423
imp 17535 17541
+ 17385 345
+ 17543 1
= 17544 17
imp 17545 89
all 17546
imp 17547 89
= 17544 5
imp 17549 89
all 17550
imp 17551 89
imp 108 17552
imp 17548 17553
all 17554
spec 125 17426 2451
spec 17555 789 17556
spec 17542 790 17557
* 303 168
+ 17559 1
= 17560 1376
imp 17561 89
all 17562
imp 17563 89
= 17405 17559
imp 17565 89
all 17566
imp 17567 89
* 383 380
= 17419 17569
imp 17570 89
all 17571
imp 17572 89
+ 17569 1
= 17574 5
imp 17575 89
all 17576
imp 17577 89
imp 17578 17423
imp 17573 17579
* 342 6
spec 17555 17581 17556
spec 17580 789 17582
= 17426 17581
= 17404 1
imp 17585 17423
spec 110 17426 2451
spec 17586 17581 17587
= 1 17559
mulS 342 5
law 17590
refl 17581
law 17592
subst 17589 17581 17426 17591 17593
mp 17584 17588 17594
mp 17568 17583 17595
= 17574 384
imp 17597 89
all 17598
imp 17599 89
imp 13896 17600
imp 14059 17601
= 1097 345
imp 17603 89
all 17604
imp 17605 89
+ 9464 1
= 17607 346
imp 17608 89
all 17609
imp 17610 89
imp 108 17611
imp 17606 17612
all 17613
* 306 17
+ 17615 1
= 17616 148
imp 17617 89
all 17618
imp 17619 89
imp 108 17620
imp 6347 17621
all 17622
all 17623
spec 157 342 2451
spec 17624 342 17625
spec 17614 6 17626
spec 17602 1 17627
mp 14055 17628 14093
mp 186 17629 2451
mp 17564 17596 17630
mp 17531 17558 17631
= 790 790
spec 17525 17 2451
mp 17633 17634 17289
intro 17635
mp 17527 17632 17636
mp 17409 17522 17637
mp 17365 17403 17638
= 790 787
= 17197 1
imp 17641 17378
spec 110 790 2451
spec 17642 787 17643
= 1 17184
refl 787
law 17646
subst 17645 787 241 2451 17647
subst 17641 241 787 17648 2451
mp 17640 17644 17649
mp 17361 17639 17650
mp 17355 17356 17651
intro 17652
mp 186 17653 14291
intro 17654
dne 17655
intro 17656
intro 17657
intro 17658
gen 17659
gen 17660
gen 17661
gen 17662
gen 17663
gen 17664
mp 800 17349 17665
intro 17666
imp 6648 89
spec 210 1 2451
spec 209 5 17669
imp 514 506
spec 206 5 2451
spec 17671 1 17672
mp 200 17673 2451
mp 204 17670 17674
imp 7818 121
spec 110 5 2451
spec 17676 1 17677
subst 6648 1 5 2451 6650
mp 104 17678 17679
mp 108 2451 17680
intro 17681
mp 17668 17675 17682
intro 17683
gen 17684
gen 17685
mp 781 17667 17686
intro 17687
+ 5 271
= 17689 127
spec 6707 271 2451
* 5 651
+ 17 17692
= 17693 1
= 25 42
spec 15 5 2451
spec 17695 271 17696
subst 17694 272 127 17150 17697
mp 17690 17691 17698
intro 17699
mp 6709 2451 17700
intro 17701
gen 17702
mp 275 17145 17703
intro 17704
dne 17705
intro 17706
gen 17707
gen 17708
gen 17709
gen 17710
mp 778 17688 17711
intro 17712
* 6 241
s 17714
* 17715 1
* 16425 17
s 17717
= 17716 17718
imp 17719 89
all 17720
imp 17721 89
imp 2638 17722
all 17723
imp 17724 89
all 17725
imp 204 591
imp 235 17727
all 17728
* 6 382
s 17730
* 17731 1
* 15077 17
s 17733
= 17732 17734
imp 17735 89
all 17736
imp 17737 89
imp 646 17738
all 17739
imp 17740 89
all 17741
imp 17742 89
imp 17729 17743
imp 583 17744
spec 665 17 2451
spec 17745 5 17746
mp 716 17747 2451
mp 723 17748 2451
+ 16430 112
= 5 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17008 17755
imp 17756 89
imp 915 16084
imp 900 17758
all 17759
all 17760
imp 17761 89
imp 17757 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
s 17147
* 650 241
+ 17769 17
* 17768 17770
+ 241 17771
= 17772 685
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 683 17777
imp 17778 89
* 16460 112
s 17780
* 16459 344
+ 17782 127
* 17781 17783
+ 344 17784
= 17785 742
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 740 17790
imp 17791 89
imp 749 17792
imp 734 17793
all 17794
all 17795
imp 17796 89
imp 17779 17797
imp 17798 89
s 543
* 265 127
+ 17801 5
* 17800 17802
+ 127 17803
spec 17765 17804 2451
= 25 650
imp 17806 89
all 17807
imp 17808 89
imp 121 15300
spec 175 5 2451
spec 17810 265 17811
= 128 650
imp 17813 89
all 17814
imp 17815 89
imp 15884 121
imp 4660 17817
= 128 17
imp 17819 89
all 17820
imp 17821 89
imp 108 853
imp 17822 17823
all 17824
spec 125 5 2451
spec 17825 112 17826
spec 17818 265 17827
mp 2093 17828 2451
+ 14978 1
= 17830 650
imp 17831 89
all 17832
imp 17833 89
= 128 14978
imp 17835 89
all 17836
imp 17837 89
* 51 241
= 3677 17839
imp 17840 89
all 17841
imp 17842 89
+ 17839 1
= 17844 5
imp 17845 89
all 17846
imp 17847 89
imp 17848 15884
imp 17843 17849
= 1104 17
imp 17851 89
all 17852
imp 17853 89
imp 108 15891
imp 17854 17855
all 17856
spec 125 112 2451
spec 17857 4357 17858
spec 17850 265 17859
= 112 4357
imp 8472 15884
spec 110 112 2451
spec 17862 4357 17863
= 1 14978
spec 56 112 2451
refl 4357
law 17867
subst 17865 4357 112 17866 17868
mp 17861 17864 17869
mp 17838 17860 17870
= 17844 786
imp 17872 89
all 17873
imp 17874 89
imp 15884 17875
imp 9325 17876
= 231 303
imp 17878 89
all 17879
imp 17880 89
+ 3347 1
= 17882 1376
imp 17883 89
all 17884
imp 17885 89
imp 108 17886
imp 17881 17887
all 17888
= 17882 148
imp 17890 89
all 17891
imp 17892 89
imp 108 17893
imp 716 17894
all 17895
all 17896
spec 157 51 2451
spec 17897 168 17898
spec 17889 112 17899
spec 17877 112 17900
mp 9321 17901 9334
spec 92 112 2451
mp 7773 17902 17903
mp 17834 17871 17904
mp 17816 17829 17905
mp 17809 17812 17906
mp 683 2451 17907
* 1 17802
+ 17909 127
* 17910 266
+ 17911 5
= 17804 17912
spec 17774 17910 2451
s 693
* 17915 17770
+ 241 17916
* 1 17770
+ 17918 241
* 17919 651
+ 17920 17
= 17917 17921
s 17009
* 16424 382
+ 17924 5
* 17923 17925
+ 382 17926
* 1 17925
+ 17928 382
* 17929 16425
+ 17930 5
= 17927 17931
all 17932
s 17032
* 16459 17
+ 17935 5
* 17934 17936
+ 17 17937
* 1 17936
+ 17939 17
* 17940 16460
+ 17941 5
= 17938 17942
all 17943
all 17944
spec 678 265 2451
spec 17945 127 17946
spec 17933 5 17947
spec 17922 1 17948
mp 17913 17914 17949
intro 17950
mp 17776 17908 17951
intro 17952
mp 17779 2451 17953
= 17087 17784
imp 17955 89
all 17956
imp 17957 89
* 15626 1
= 17959 5
imp 17960 89
all 17961
imp 17962 89
+ 305 5
= 17964 15663
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
imp 15662 17969
imp 17970 89
imp 17963 17971
imp 15670 17972
+ 17924 112
* 17718 17974
= 169 15672
imp 17976 89
all 17977
imp 17978 89
+ 15677 17
= 334 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17979 17985
imp 17986 89
* 15672 1
= 17988 5
imp 17989 89
all 17990
imp 17991 89
+ 334 5
= 17993 17980
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17979 17998
imp 17999 89
imp 17992 18000
imp 17987 18001
all 18002
= 169 16208
imp 18004 89
all 18005
imp 18006 89
+ 16213 17
= 260 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 18007 18013
imp 18014 89
* 16208 1
= 18016 5
imp 18017 89
all 18018
imp 18019 89
+ 260 5
= 18021 18008
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18007 18026
imp 18027 89
imp 18020 18028
imp 18015 18029
all 18030
all 18031
= 1035 685
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
imp 683 18037
imp 18038 89
+ 1035 5
= 18040 685
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
imp 683 18045
imp 18046 89
imp 697 18047
imp 18039 18048
all 18049
all 18050
all 18051
spec 711 382 2451
spec 18052 241 18053
spec 18032 5 18054
spec 18003 1 18055
spec 17973 17975 18056
mp 749 18057 2451
= 17087 17781
imp 18059 89
all 18060
imp 18061 89
* 383 344
s 18063
* 18064 127
s 18065
= 17959 18066
imp 18067 89
all 18068
imp 18069 89
* 18066 5
= 17959 18071
imp 18072 89
all 18073
imp 18074 89
imp 18070 18075
= 17988 17
imp 18077 89
all 18078
imp 18079 89
= 17988 69
imp 18081 89
all 18082
imp 18083 89
imp 18080 18084
all 18085
spec 491 17715 2451
spec 18086 17718 18087
spec 18076 17974 18088
= 7 382
imp 18090 89
all 18091
imp 18092 89
* 6 344
s 18094
* 18095 1
= 18096 18066
imp 18097 89
all 18098
imp 18099 89
imp 18093 18100
spec 18101 5 2451
mp 734 18102 2451
mp 18062 18089 18103
mp 17958 18058 18104
intro 18105
intro 18106
gen 18107
gen 18108
mp 17796 17954 18109
intro 18110
mp 17799 17805 18111
intro 18112
mp 17767 2451 18113
intro 18114
gen 18115
mp 17726 17749 18116
intro 18117
dne 18118
intro 18119
intro 18120
intro 18121
gen 18122
gen 18123
gen 18124
gen 18125
mp 773 17713 18126
intro 18127
mp 683 2451 2451
intro 18129
intro 18130
mp 691 2451 18131
intro 18132
dne 18133
mp 683 2451 18134
mp 689 2451 2451
intro 18136
intro 18137
mp 691 2451 18138
intro 18139
dne 18140
+ 382 17
= 18142 17750
imp 18143 89
all 18144
imp 18145 89
= 17009 17
imp 18147 89
all 18148
+ 16465 127
= 1467 18150
imp 18151 89
all 18152
imp 18153 89
* 8 16425
+ 18155 112
= 18142 18156
spec 18152 8 2451
* 18 16460
+ 18159 127
= 4199 18160
* 5 16425
+ 18162 112
subst 13041 382 18163 2451 13150
* 17 16460
+ 18165 127
+ 18166 1
= 18167 18160
* 16460 5
= 1 18169
refl 17009
law 18171
subst 18170 17009 17 2451 18172
subst 2668 17 17009 18173 2670
+ 18166 18169
= 18175 1
* 1 11215
+ 8497 112
+ 11216 18178
+ 5 18179
+ 11744 18180
+ 18177 18181
+ 1 18182
= 1 18160
= 18160 1
+ 11216 8497
+ 5 18186
+ 11744 18187
+ 18177 18188
+ 1 18189
+ 18190 112
+ 11236 8499
+ 17 18192
+ 9150 18193
+ 12432 18194
+ 5 18195
+ 18196 127
= 18197 1
+ 18189 112
+ 1 18199
+ 18195 127
+ 5 18201
= 18202 8
= 18201 1
+ 18188 112
+ 18177 18205
+ 18194 127
+ 12432 18207
+ 12432 1
= 18208 18209
= 18207 1
+ 18187 112
+ 11744 18212
+ 18193 127
+ 9150 18214
+ 9150 1
= 18215 18216
= 18214 1
+ 18186 112
+ 5 18219
+ 18192 127
+ 17 18221
= 18222 25
+ 18192 1
+ 8499 1
+ 11236 18225
= 18224 18226
+ 11373 5
+ 18228 1
+ 11373 8
= 18229 18230
all 18231
spec 23 11216 2451
spec 18232 8497 18233
spec 18227 112 18234
refl 18220
law 18236
subst 18223 18219 18179 18235 18237
+ 18193 1
+ 17 18224
= 18239 18240
+ 112 8
= 159 18242
all 18243
spec 23 5 2451
spec 18244 18186 18245
spec 18241 112 18246
subst 18218 18220 18180 18238 18247
refl 18213
law 18249
subst 18217 18212 18180 18248 18250
+ 18194 1
+ 9150 18239
= 18252 18253
+ 9152 5
+ 18255 1
+ 9152 8
= 18256 18257
all 18258
spec 23 11744 2451
spec 18259 18187 18260
spec 18254 112 18261
subst 18211 18213 18181 18251 18262
refl 18206
law 18264
subst 18210 18205 18181 18263 18265
+ 18195 1
+ 12432 18252
= 18267 18268
+ 12439 5
+ 18270 1
+ 12439 8
= 18271 18272
all 18273
spec 23 18177 2451
spec 18274 18188 18275
spec 18269 112 18276
subst 18204 18206 18182 18266 18277
refl 18200
law 18279
subst 18203 18199 18182 18278 18280
+ 18196 1
+ 5 18267
= 18282 18283
spec 23 1 2451
spec 22 18189 18285
spec 18284 112 18286
subst 18198 18200 18183 18281 18287
= 18160 13334
= 18159 1
+ 11215 241
+ 51 18291
* 13 18292
+ 5 17
+ 11207 382
+ 51 18295
* 18294 18296
= 18297 1
+ 18177 11744
+ 1 18299
+ 18300 18187
+ 12432 9150
+ 5 18302
+ 18303 18193
= 18304 1
+ 18299 18187
+ 1 18306
+ 18302 18193
+ 5 18308
= 18309 8
+ 18302 1
+ 12432 18216
= 18311 18312
spec 18274 11744 18275
spec 18313 18187 18314
refl 18307
law 18316
subst 18310 18306 18189 18315 18317
+ 18303 1
+ 5 18311
= 18319 18320
spec 22 18299 18285
spec 18321 18187 18322
subst 18305 18307 18190 18318 18323
* 1 18292
* 5 18292
+ 18325 18326
* 5 18296
* 17 18296
+ 18328 18329
= 18330 1
+ 18300 18326
+ 18303 18329
= 18333 18319
= 18329 1
* 5 18291
+ 8384 18336
* 17 51
* 17 18295
+ 18338 18339
= 18340 1
+ 5 18336
+ 17 18339
= 18343 25
+ 11207 1
* 17 18345
+ 11236 70
= 18346 18347
spec 12381 11215 12382
spec 18348 241 18349
refl 18342
law 18351
subst 18344 18336 18186 18350 18352
+ 1 18339
= 18340 18354
spec 53 5 2451
refl 18337
law 18357
subst 18355 8384 5 18356 18358
subst 18341 18342 18187 18353 18359
* 17 231
+ 18338 70
= 18361 18362
spec 12381 51 12382
spec 18363 18291 18364
subst 18335 18337 18187 18360 18365
refl 18332
law 18367
subst 18334 18326 18187 18366 18368
+ 1 18329
= 18330 18370
= 18328 1
* 1 18291
+ 52 18373
* 5 18295
+ 8384 18375
= 18376 1
+ 1 18373
+ 5 18375
= 18379 8
* 5 18345
+ 12432 59
= 18381 18382
spec 74 1 2451
spec 73 11215 18384
spec 18383 241 18385
refl 18378
law 18387
subst 18380 18373 18299 18386 18388
+ 1 18375
= 18376 18390
refl 18374
law 18392
subst 18391 52 1 8387 18393
subst 18377 18378 18300 18389 18394
* 5 231
+ 8384 59
= 18396 18397
spec 73 51 18384
spec 18398 18291 18399
subst 18372 18374 18300 18395 18400
refl 18327
law 18402
subst 18371 18325 18300 18401 18403
subst 18331 18332 18301 18369 18404
* 18294 1
+ 59 70
= 18406 18407
spec 80 1 2451
spec 79 5 18409
spec 18408 18292 18410
subst 18298 18327 18301 18405 18411
subst 18298 18301 18190 18324 18412
* 13 16425
* 18294 16460
= 18415 18406
= 16460 1
+ 18291 51
+ 18295 51
= 18419 1
+ 11215 10408
+ 11207 231
+ 51 18345
= 18422 18423
+ 11238 8
+ 11238 1
+ 5 18426
= 18425 18427
all 18428
spec 34 11215 2451
spec 18429 51 18430
spec 18424 241 18431
+ 11215 2338
+ 11207 2215
= 18434 18345
refl 18433
law 18436
subst 18435 2338 10408 10437 18437
+ 18295 1
+ 11207 1104
= 18439 18440
+ 11238 5
+ 18442 1
= 18443 18425
all 18444
spec 23 11215 2451
spec 18445 241 18446
spec 18441 51 18447
subst 18420 18433 18421 18438 18448
subst 18420 18421 18292 18432 18449
s 18291
= 1 18419
+ 18291 0
s 18453
+ 18295 0
s 18455
= 18456 193
add0 18291
law 18458
refl 18454
law 18460
subst 18457 18453 18291 18459 18461
addS 18291 0
law 18463
subst 18420 18454 18451 18462 18464
refl 18418
law 18466
subst 18452 18418 18451 18465 18467
= 16460 193
= 16459 1
+ 51 127
* 18471 241
* 10408 382
= 18473 1
+ 241 11215
spec 5512 11215 5513
+ 17839 11215
* 51 382
+ 18478 11207
+ 1 11207
= 18479 18480
spec 56 241 2451
refl 18477
law 18483
subst 18481 17839 241 18482 18484
= 12388 12390
spec 2759 127 2760
spec 18486 241 18487
subst 18474 18477 18475 18485 18488
subst 18474 18475 18291 18476 18489
= 16459 8490
= 303 1
spec 12840 51 12841
= 1 2338
= 2338 1
s 8245
= 10441 193
add0 127
law 18498
refl 18496
law 18500
subst 18497 8245 127 18499 18501
addS 127 0
law 18503
subst 18495 18496 342 18502 18504
refl 2472
law 18506
subst 18494 2472 342 18505 18507
subst 18492 2472 18471 18493 18508
refl 16424
law 18510
subst 18491 342 18471 18509 18511
subst 18470 18472 18291 18490 18512
refl 16425
law 18514
subst 18469 16424 18291 18513 18515
subst 18417 18451 18418 18468 18516
subst 18417 18418 18292 18450 18517
refl 18414
law 18519
subst 18416 16425 18292 18518 18520
= 18159 16465
spec 17695 1 17696
refl 18155
law 18524
subst 18522 8 13 18523 18525
subst 18290 18414 18293 18521 18526
subst 18290 18293 18190 18413 18527
refl 18156
law 18529
subst 18289 18155 18190 18528 18530
subst 18185 18191 18183 18288 18531
subst 18184 18156 18183 18532 18530
+ 18180 18300
+ 8499 127
+ 11236 18535
+ 17 18536
+ 18537 18303
= 18538 1
+ 11744 18179
+ 18177 18540
+ 1 18541
+ 5 18542
+ 9150 18536
+ 12432 18544
+ 5 18545
+ 17 18546
= 18547 1
+ 5 18541
+ 1 18549
+ 17 18545
+ 5 18551
= 18552 8
= 18551 1
+ 5 18540
+ 18177 18555
+ 17 18544
+ 12432 18557
= 18558 18209
+ 17 18216
+ 9150 25
= 18560 18561
+ 5 113
= 18242 18563
all 18564
spec 34 5 2451
spec 18565 11744 18566
spec 18562 18179 18567
refl 18556
law 18569
subst 18559 18555 18181 18568 18570
+ 17 18209
+ 12432 25
= 18572 18573
spec 18565 18177 18566
spec 18574 18540 18575
subst 18554 18556 18182 18571 18576
refl 18550
law 18578
subst 18553 18549 18182 18577 18579
spec 18565 1 18566
spec 32 18541 18581
subst 18548 18550 18183 18580 18582
+ 18179 18300
+ 5 18584
+ 18536 18303
+ 17 18586
= 18587 25
= 18586 1
+ 11744 18178
+ 18177 18590
+ 1 18591
+ 11216 18592
+ 9150 18535
+ 12432 18594
+ 5 18595
+ 11236 18596
= 18597 1
+ 11216 18591
+ 1 18599
+ 11236 18595
+ 5 18601
= 18602 8
= 18601 1
+ 11216 18590
+ 18177 18605
+ 11236 18594
+ 12432 18607
= 18608 18209
+ 11236 18216
+ 11236 1
+ 9150 18611
= 18610 18612
+ 11373 1
+ 5 18614
= 18230 18615
all 18616
spec 34 11216 2451
spec 18617 11744 18618
spec 18613 18178 18619
refl 18606
law 18621
subst 18609 18605 18540 18620 18622
+ 11236 18209
+ 12432 18611
= 18624 18625
spec 18617 18177 18618
spec 18626 18590 18627
subst 18604 18606 18541 18623 18628
refl 18600
law 18630
subst 18603 18599 18541 18629 18631
+ 11236 8
+ 5 18611
= 18633 18634
spec 18617 1 18618
spec 18635 18591 18636
subst 18598 18600 18542 18632 18637
+ 18178 18300
+ 11216 18639
+ 18535 18303
+ 11236 18641
= 18642 18611
= 18641 1
+ 11744 112
+ 18177 18645
+ 1 18646
+ 8497 18647
+ 9150 127
+ 12432 18649
+ 5 18650
+ 8499 18651
= 18652 1
+ 8497 18646
+ 1 18654
+ 8499 18650
+ 5 18656
= 18657 8
= 18656 1
+ 8497 18645
+ 18177 18660
+ 8499 18649
+ 12432 18662
= 18663 18209
+ 8499 18216
+ 9150 18225
= 18665 18666
+ 10693 8
+ 5 10709
= 18668 18669
all 18670
spec 34 8497 2451
spec 18671 11744 18672
spec 18667 112 18673
refl 18661
law 18675
subst 18664 18660 18590 18674 18676
+ 8499 18209
+ 12432 18225
= 18678 18679
spec 18671 18177 18672
spec 18680 18645 18681
subst 18659 18661 18591 18677 18682
refl 18655
law 18684
subst 18658 18654 18591 18683 18685
+ 8499 8
+ 5 18225
= 18687 18688
spec 18671 1 18672
spec 18689 18646 18690
subst 18653 18655 18592 18686 18691
+ 112 18300
+ 8497 18693
+ 127 18303
+ 8499 18695
= 18696 18225
= 18695 1
+ 112 18299
+ 1 18699
+ 127 18302
+ 5 18701
= 18702 8
= 18701 1
+ 112 11744
+ 18177 18705
+ 127 9150
+ 12432 18707
= 18708 18209
= 128 13334
spec 15 112 2451
spec 18710 11744 18711
refl 18706
law 18713
subst 18709 18705 18645 18712 18714
+ 127 18209
+ 12432 128
= 18716 18717
+ 241 8
+ 5 3677
= 18719 18720
all 18721
spec 34 112 2451
spec 18722 18177 18723
spec 18718 11744 18724
subst 18704 18706 18646 18715 18725
refl 18700
law 18727
subst 18703 18699 18646 18726 18728
spec 18722 1 18723
spec 4283 18299 18730
subst 18698 18700 18647 18729 18731
refl 18694
law 18733
subst 18697 18693 18647 18732 18734
+ 18535 1
+ 8499 128
= 18736 18737
+ 10693 5
+ 18739 1
= 18740 18668
all 18741
spec 23 8497 2451
spec 18742 112 18743
spec 18738 18300 18744
subst 18644 18694 18648 18735 18745
subst 18644 18648 18592 18692 18746
refl 18640
law 18748
subst 18643 18639 18592 18747 18749
+ 18536 1
+ 11236 18736
= 18751 18752
spec 18232 18178 18233
spec 18753 18300 18754
subst 18589 18640 18593 18750 18755
subst 18589 18593 18542 18638 18756
refl 18585
law 18758
subst 18588 18584 18542 18757 18759
+ 18537 1
+ 17 18751
= 18761 18762
spec 18244 18179 18245
spec 18763 18300 18764
subst 18539 18585 18543 18760 18765
subst 18539 18543 18183 18583 18766
+ 18180 17009
+ 18537 18169
= 18769 18761
= 18169 1
* 18292 1
* 18296 5
= 18773 1
* 18291 1
+ 55 18775
* 18295 5
+ 245 18777
= 18778 1
+ 1 18775
+ 5 18777
= 18781 8
= 18777 1
* 11215 1
+ 18784 11751
* 11207 5
+ 18786 9158
= 18787 1
+ 18177 11751
+ 12432 9158
= 18790 18209
refl 18789
law 18792
subst 18791 11751 11744 11756 18793
= 18787 12397
= 18786 1
* 127 11744
* 241 9150
= 18798 1
* 5845 241
* 8497 1
* 5 11751
= 18801 18802
spec 85 127 5842
spec 18803 241 18804
* 11715 241
* 8510 382
= 18807 8490
= 11751 11744
spec 66 127 2451
spec 18809 1 18810
refl 18806
law 18812
subst 18808 11715 5845 18811 18813
= 1 18807
spec 12112 1 12113
spec 11699 241 18816
subst 18815 18806 18797 18817 18813
subst 18799 18806 18800 18814 18818
subst 18799 18800 18177 18805 18819
* 127 11751
* 241 9158
= 18822 11751
refl 18821
law 18824
subst 18823 11751 11744 11756 18825
spec 12605 1 12606
subst 18796 18821 18797 18826 18827
subst 18796 18797 18177 18820 18828
refl 18785
law 18830
subst 18795 18784 18177 18829 18831
subst 18788 18789 18299 18794 18832
* 18295 1
+ 12603 8464
= 18834 18835
* 18442 1
+ 12629 59
= 18837 18838
all 18839
spec 80 11215 2451
spec 18840 241 18841
spec 18836 1 18842
subst 18783 18785 18299 18833 18843
refl 18780
law 18845
subst 18782 18775 18299 18844 18846
+ 1 18777
= 18778 18848
refl 18776
law 18850
subst 18849 55 1 2724 18851
subst 18779 18780 18300 18847 18852
* 18296 1
+ 55 18834
= 18854 18855
spec 2759 18291 2760
spec 18856 1 18857
subst 18774 18776 18300 18853 18858
= 18169 64
subst 18860 16425 18292 18518 18172
subst 18771 18772 18300 18859 18861
refl 18768
law 18863
subst 18770 17009 18300 18862 18864
+ 1 18169
= 18175 18866
= 18166 1
= 18166 13334
= 18165 1
= 18165 70
refl 18162
law 18872
subst 18871 16425 18292 18518 18873
subst 18870 18326 18187 18366 18874
refl 18163
law 18876
subst 18869 18162 18187 18875 18877
subst 18868 18212 18180 18248 18878
+ 18163 17009
refl 18880
law 18881
subst 18867 18163 18180 18879 18882
subst 18176 18768 18534 18865 18883
subst 18176 18534 18183 18767 18884
subst 18176 18183 18156 18533 18885
subst 18168 17009 17 18174 18886
subst 18161 18163 382 18164 18887
mp 18157 18158 18888
intro 18889
mp 18154 2451 18890
intro 18891
gen 18892
mp 18149 2451 18893
intro 18894
dne 18895
mp 18146 2451 18896
intro 18897
gen 18898
mp 688 18141 18899
intro 18900
dne 18901
mp 702 18135 18902
intro 18903
intro 18904
intro 18905
gen 18906
gen 18907
gen 18908
gen 18909
gen 18910
mp 712 18128 18911
intro 18912
+ 13034 17
* 883 18914
+ 112 18915
= 18916 1
* 1 8482
* 112 112
* 17 18919
* 1 18920
+ 17 8482
+ 5 18922
+ 18921 18923
+ 18918 18924
+ 5835 18925
+ 64 18926
* 5 18914
+ 18928 112
* 18929 342
+ 18930 17
= 1 18931
= 18931 1
+ 18921 18922
+ 18918 18934
+ 5835 18935
+ 64 18936
+ 18937 5
* 112 127
* 5 18939
* 127 127
* 112 18941
* 5 18942
+ 112 18939
+ 18943 18944
+ 18940 18945
+ 11249 18946
+ 5523 18947
+ 18948 17
= 18949 1
+ 18936 5
+ 64 18951
+ 18947 17
+ 5523 18953
= 18954 11954
= 18953 1
+ 18935 5
+ 5835 18957
+ 18946 17
+ 11249 18959
= 18960 11278
= 18959 1
+ 18934 5
+ 18918 18963
+ 18945 17
+ 18940 18965
+ 18940 1
= 18966 18967
= 18965 1
+ 18922 5
+ 18921 18970
+ 18944 17
+ 18943 18972
+ 18943 1
= 18973 18974
= 18972 1
+ 5 8482
+ 17 18977
+ 112 25
+ 17 113
= 18979 18980
spec 4284 5 4285
spec 18981 8482 18982
+ 17 11932
+ 18939 17
+ 112 18985
= 18986 113
+ 18939 1
+ 1 18939
= 18988 18989
spec 15 8482 2451
spec 18990 5 18991
refl 18984
law 18993
subst 18987 11932 18977 18992 18994
+ 18944 1
+ 112 18988
= 18996 18997
spec 4300 8482 4301
spec 18998 5 18999
subst 18976 18984 18978 18995 19000
subst 18976 18978 18923 18983 19001
refl 18971
law 19003
subst 18975 18970 18923 19002 19004
+ 18945 1
+ 18943 18996
= 19006 19007
* 241 241
* 127 19009
* 17 19010
+ 19011 5
+ 19012 1
+ 19011 8
= 19013 19014
all 19015
spec 23 18921 2451
spec 19016 18922 19017
spec 19008 5 19018
subst 18969 18971 18924 19005 19019
refl 18964
law 19021
subst 18968 18963 18924 19020 19022
+ 18946 1
+ 18940 19006
= 19024 19025
* 17 11215
+ 19027 5
+ 19028 1
+ 19027 8
= 19029 19030
all 19031
spec 23 18918 2451
spec 19032 18934 19033
spec 19026 5 19034
subst 18962 18964 18925 19023 19035
refl 18958
law 19037
subst 18961 18957 18925 19036 19038
+ 18947 1
+ 11249 19024
= 19040 19041
spec 11654 18935 11655
spec 19042 5 19043
subst 18956 18958 18926 19039 19044
refl 18952
law 19046
subst 18955 18951 18926 19045 19047
+ 18948 1
+ 5523 19040
= 19049 19050
spec 12860 18936 12861
spec 19051 5 19052
subst 18950 18952 18927 19048 19053
= 18931 42
= 18930 1
+ 18918 17
+ 64 19057
* 19058 4392
+ 18940 112
+ 5523 19060
* 19061 18471
= 19062 1
+ 64 5835
+ 19064 18935
+ 5523 11249
+ 19066 1
+ 5523 11278
= 19067 19068
spec 12860 5835 12861
spec 19069 18935 19070
* 64 4392
* 19057 4392
+ 19072 19073
* 5523 18471
* 19060 18471
+ 19075 19076
= 19077 1
+ 19064 19073
+ 19066 19076
= 19080 19067
= 19076 1
+ 18918 18921
+ 19083 18922
+ 18940 18943
+ 19085 1
+ 18940 18974
= 19086 19087
spec 19032 18921 19033
spec 19088 18922 19089
* 18918 4392
* 17 4392
+ 19091 19092
* 18940 18471
* 112 18471
+ 19094 19095
= 19096 1
+ 19083 19092
+ 19085 19095
= 19099 19086
= 19095 1
+ 18338 8482
* 112 51
+ 19103 18939
= 19104 18989
spec 53 17 2451
refl 19102
law 19107
subst 19105 18338 17 19106 19108
* 112 231
+ 19103 480
= 19110 19111
* 127 8
* 127 5
+ 19114 11715
= 19113 19115
all 19116
spec 74 17 2451
spec 19117 51 19118
spec 19112 112 19119
subst 19101 19102 18922 19109 19120
refl 19098
law 19122
subst 19100 19092 18922 19121 19123
+ 1 19095
= 19096 19125
= 19094 1
* 18918 51
* 18918 112
+ 19128 19129
* 18940 51
* 18940 127
+ 19131 19132
= 19133 1
+ 18918 19129
+ 18940 19132
= 19136 18967
= 19132 1
* 8482 112
* 1 19139
* 18939 127
* 5 19141
= 19142 59
* 18939 1
* 112 11715
= 19144 19145
* 19114 1
* 127 59
= 19147 19148
all 19149
spec 86 17 2451
spec 19150 112 19151
spec 19146 112 19152
refl 19140
law 19154
subst 19143 19139 18920 19153 19155
* 18940 1
* 5 19144
= 19157 19158
spec 85 8482 5842
spec 19159 112 19160
subst 19138 19140 18921 19156 19161
refl 19135
law 19163
subst 19137 19129 18921 19162 19164
+ 1 19132
= 19133 19166
spec 53 18918 2451
refl 19130
law 19169
subst 19167 19128 18918 19168 19170
subst 19134 19135 19083 19165 19171
* 18940 231
+ 19131 19157
= 19173 19174
* 19027 8
* 19027 5
* 19027 1
+ 19177 19178
= 19176 19179
all 19180
spec 74 18918 2451
spec 19181 51 19182
spec 19175 112 19183
subst 19127 19130 19083 19172 19184
refl 19093
law 19186
subst 19126 19091 19083 19185 19187
subst 19097 19098 19084 19124 19188
* 19060 1
+ 19157 480
= 19190 19191
* 19028 1
+ 19178 59
= 19193 19194
all 19195
spec 80 18918 2451
spec 19196 17 19197
spec 19192 4392 19198
subst 19082 19093 19084 19189 19199
subst 19082 19084 18935 19090 19200
refl 19079
law 19202
subst 19081 19073 18935 19201 19203
+ 1 19076
= 19077 19205
= 19075 1
* 64 51
+ 19208 4779
* 5523 51
+ 19210 5524
= 19211 1
+ 64 4779
+ 5523 5524
= 19214 11954
refl 19213
law 19216
subst 19215 4779 5835 5844 19217
+ 1 5524
= 19211 19219
spec 53 64 2451
refl 19209
law 19222
subst 19220 19208 64 19221 19223
subst 19212 19213 19064 19218 19224
* 5523 231
+ 19210 5839
= 19226 19227
spec 12820 51 12821
spec 19228 112 19229
subst 19207 19209 19064 19225 19230
refl 19074
law 19232
subst 19206 19072 19064 19231 19233
subst 19078 19079 19065 19204 19234
* 19061 1
+ 5839 19190
= 19236 19237
spec 11936 19057 11937
spec 19238 4392 19239
subst 19063 19074 19065 19235 19240
subst 19063 19065 18937 19071 19241
* 19058 380
* 19061 342
= 19244 19236
= 342 1
spec 18710 51 18711
= 1 2472
= 2472 1
= 18496 193
add0 112
law 19251
refl 4207
law 19253
subst 19250 4206 112 19252 19254
addS 112 0
law 19256
subst 19249 4207 380 19255 19257
refl 2201
law 19259
subst 19248 2201 380 19258 19260
subst 19246 2201 4392 19247 19261
refl 19243
law 19263
subst 19245 380 4392 19262 19264
* 1 342
= 18930 19266
= 18929 1
+ 64 18918
+ 19269 17
+ 5523 18940
+ 19271 1
+ 5523 18967
= 19272 19273
spec 12860 18918 12861
spec 19274 17 19275
= 18929 4199
= 18928 1
* 1 18977
* 5 25
+ 5523 59
= 19280 19281
spec 73 5 18384
spec 19282 8482 19283
= 18928 59
= 18914 1
= 18914 42
= 11715 5845
spec 66 112 2451
spec 19288 17 19289
refl 668
law 19291
subst 19287 572 8482 19290 19292
subst 19286 11932 18977 18992 19293
refl 671
law 19295
subst 19285 668 18977 19294 19296
subst 19278 19279 19269 19284 19297
refl 672
law 19299
subst 19277 671 19269 19298 19300
subst 19268 19270 19058 19276 19301
refl 673
law 19303
subst 19267 672 19058 19302 19304
subst 19056 19243 19059 19265 19305
subst 19056 19059 18937 19242 19306
refl 674
law 19308
subst 19055 673 18937 19307 19309
subst 18933 18938 18927 19054 19310
subst 18932 674 18927 19311 19309
+ 18921 18977
+ 18918 19313
+ 5835 19314
+ 64 19315
+ 17 19316
+ 17 18939
+ 18943 19318
+ 18940 19319
+ 11249 19320
+ 5523 19321
+ 112 19322
= 19323 1
+ 17 19315
+ 64 19325
+ 112 19321
+ 5523 19327
= 19328 11954
= 19327 1
+ 17 19314
+ 5835 19331
+ 112 19320
+ 11249 19333
= 19334 11278
= 19333 1
+ 17 19313
+ 18918 19337
+ 112 19319
+ 18940 19339
= 19340 18967
= 19339 1
+ 18921 18978
+ 112 19318
+ 18943 19344
= 19345 18974
refl 19343
law 19347
subst 19346 18978 18923 18983 19348
+ 112 18974
+ 18943 113
= 19350 19351
spec 4284 18921 4285
spec 19352 18977 19353
subst 19342 19343 18924 19349 19354
refl 19338
law 19356
subst 19341 19337 18924 19355 19357
+ 112 18967
+ 18940 113
= 19359 19360
spec 4284 18918 4285
spec 19361 19313 19362
subst 19336 19338 18925 19358 19363
refl 19332
law 19365
subst 19335 19331 18925 19364 19366
+ 112 11278
+ 11249 113
= 19368 19369
spec 4284 5835 4285
spec 19370 19314 19371
subst 19330 19332 18926 19367 19372
refl 19326
law 19374
subst 19329 19325 18926 19373 19375
+ 112 11954
+ 5523 113
= 19377 19378
spec 4284 64 4285
spec 19379 19315 19380
subst 19324 19326 18927 19376 19381
= 18916 113
= 18915 1
+ 1 4374
+ 51 19385
* 19386 18977
+ 5 11213
+ 51 19388
* 19389 19318
= 19390 1
+ 5835 19083
+ 64 19392
+ 18977 19393
+ 11249 19085
+ 5523 19395
+ 19318 19396
= 19397 1
+ 18921 8482
+ 18918 19399
+ 5835 19400
+ 64 19401
+ 5 19402
+ 18943 18939
+ 18940 19404
+ 11249 19405
+ 5523 19406
+ 17 19407
= 19408 1
+ 5 19401
+ 64 19410
+ 17 19406
+ 5523 19412
= 19413 11954
= 19412 1
+ 5 19400
+ 5835 19416
+ 17 19405
+ 11249 19418
= 19419 11278
= 19418 1
+ 5 19399
+ 18918 19422
+ 17 19404
+ 18940 19424
= 19425 18967
+ 17 18974
+ 18943 25
= 19427 19428
spec 18565 18921 18566
spec 19429 8482 19430
refl 19423
law 19432
subst 19426 19422 19313 19431 19433
+ 17 18967
+ 18940 25
= 19435 19436
spec 18565 18918 18566
spec 19437 19399 19438
subst 19421 19423 19314 19434 19439
refl 19417
law 19441
subst 19420 19416 19314 19440 19442
+ 17 11278
+ 11249 25
= 19444 19445
spec 18565 5835 18566
spec 19446 19400 19447
subst 19415 19417 19315 19443 19448
refl 19411
law 19450
subst 19414 19410 19315 19449 19451
+ 17 11954
+ 5523 25
= 19453 19454
spec 18565 64 18566
spec 19455 19401 19456
subst 19409 19411 19316 19452 19457
+ 8482 19393
+ 5 19459
+ 18939 19396
+ 17 19461
= 19462 25
= 19461 1
+ 8482 19392
+ 64 19465
+ 18939 19395
+ 5523 19467
= 19468 11954
= 19467 1
+ 8482 19083
+ 5835 19471
+ 18939 19085
+ 11249 19473
= 19474 11278
= 19473 1
+ 8482 18921
+ 18918 19477
+ 18939 18943
+ 18940 19479
= 19480 18967
spec 18990 18921 18991
refl 19478
law 19483
subst 19481 19477 19399 19482 19484
+ 18939 18967
+ 18940 18988
= 19486 19487
+ 11215 8
+ 11215 1
+ 5 19490
= 19489 19491
all 19492
spec 34 8482 2451
spec 19493 18918 19494
spec 19488 18921 19495
subst 19476 19478 19400 19485 19496
refl 19472
law 19498
subst 19475 19471 19400 19497 19499
+ 18939 11278
+ 11249 18988
= 19501 19502
spec 19493 5835 19494
spec 19503 19083 19504
subst 19470 19472 19401 19500 19505
refl 19466
law 19507
subst 19469 19465 19401 19506 19508
+ 18939 11954
+ 5523 18988
= 19510 19511
spec 19493 64 19494
spec 19512 19392 19513
subst 19464 19466 19402 19509 19514
refl 19460
law 19516
subst 19463 19459 19402 19515 19517
+ 19318 1
+ 17 18988
= 19519 19520
spec 18244 8482 18245
spec 19521 19393 19522
subst 19398 19460 19403 19518 19523
subst 19398 19403 19316 19458 19524
* 51 18977
* 19385 18977
+ 19526 19527
* 51 19318
* 19388 19318
+ 19529 19530
= 19531 1
+ 18977 19527
+ 19318 19530
= 19534 19519
= 19530 1
+ 5835 18921
+ 19269 19537
+ 11249 18943
+ 19271 19539
= 19540 1
+ 18918 19537
+ 64 19542
+ 18940 19539
+ 5523 19544
= 19545 11954
+ 18940 11278
+ 11249 18967
= 19547 19548
+ 19027 1
+ 5 19550
= 19030 19551
all 19552
spec 34 18918 2451
spec 19553 5835 19554
spec 19549 18921 19555
refl 19543
law 19557
subst 19546 19542 19392 19556 19558
spec 19274 19537 19275
subst 19541 19543 19393 19559 19560
* 4374 18977
+ 19279 19562
* 5 19318
* 11213 19318
+ 19564 19565
= 19566 1
+ 19269 19562
+ 19271 19565
= 19569 19272
= 19565 1
* 4374 5
* 4374 8482
+ 19572 19573
* 11213 17
* 11213 18939
+ 19575 19576
= 19577 1
+ 5835 19573
+ 11249 19576
= 19580 11278
= 19576 1
* 112 8482
* 1 19583
* 127 18939
* 5 19585
= 19586 59
= 19585 1
* 572 112
* 13034 127
= 19590 5845
refl 19589
law 19592
subst 19591 572 8482 19290 19593
= 1 19590
* 13034 1
* 127 480
= 19596 19597
spec 11700 17 11701
spec 19598 112 19599
subst 19595 19589 19583 19600 19593
subst 19588 19589 19139 19594 19601
subst 19588 19139 18920 19153 19602
refl 19584
law 19604
subst 19587 19583 18920 19603 19605
* 11213 1
* 5 11715
= 19607 19608
spec 85 112 5842
spec 19609 8482 19610
subst 19582 19584 18921 19606 19611
refl 19579
law 19613
subst 19581 19573 18921 19612 19614
+ 1 19576
= 19577 19616
= 19575 1
* 1 148
* 5 146
= 19620 59
spec 19288 5 19289
refl 19619
law 19623
subst 19621 148 5834 19622 19624
spec 19609 5 19610
subst 19618 19619 5835 19625 19626
refl 19574
law 19628
subst 19617 19572 5835 19627 19629
subst 19578 19579 19537 19615 19630
* 11213 25
+ 19575 19607
= 19632 19633
* 8476 8
* 8476 5
* 8476 1
+ 19636 19637
= 19635 19638
all 19639
spec 74 4374 2451
spec 19640 5 19641
spec 19634 8482 19642
subst 19571 19574 19537 19631 19643
refl 19568
law 19645
subst 19570 19562 19537 19644 19646
+ 1 19565
= 19566 19648
refl 19563
law 19650
subst 19649 19279 19269 19284 19651
subst 19567 19568 19538 19647 19652
* 19388 1
+ 59 19607
= 19654 19655
spec 79 4374 18409
spec 19656 18977 19657
subst 19536 19563 19538 19653 19658
subst 19536 19538 19393 19561 19659
refl 19533
law 19661
subst 19535 19527 19393 19660 19662
+ 1 19530
= 19531 19664
= 19529 1
* 51 8482
+ 245 19667
* 51 18939
+ 3347 19669
= 19670 1
+ 5 19667
+ 17 19669
= 19673 25
spec 56 8482 2451
refl 19672
law 19676
subst 19674 19667 8482 19675 19677
+ 1 19669
= 19670 19679
refl 19668
law 19681
subst 19680 245 5 3353 19682
subst 19671 19672 18977 19678 19683
* 51 25
+ 3347 55
= 19685 19686
spec 2739 5 2740
spec 19687 8482 19688
subst 19666 19668 18977 19684 19689
refl 19528
law 19691
subst 19665 19526 18977 19690 19692
subst 19532 19533 19394 19663 19693
* 19389 1
+ 55 19654
= 19695 19696
spec 2759 19385 2760
spec 19697 18977 19698
subst 19391 19528 19394 19694 19699
subst 19391 19394 19316 19525 19700
* 19386 668
* 19389 18914
= 19703 19695
refl 19702
law 19705
subst 19704 668 18977 19294 19706
* 1 18914
= 18915 19708
= 883 1
+ 19385 51
+ 19388 51
= 19712 1
+ 51 4374
+ 1 19714
spec 2694 4374 2696
+ 4374 51
+ 1 19717
+ 11213 51
+ 5 19719
= 19720 8
+ 11213 1
+ 1 11213
= 19722 19723
spec 15 4374 2451
spec 19724 51 19725
refl 19718
law 19727
subst 19721 19717 19714 19726 19728
+ 19388 1
+ 5 19722
= 19730 19731
spec 22 4374 18285
spec 19732 51 19733
subst 19713 19718 19715 19729 19734
subst 19713 19715 19386 19716 19735
s 19385
= 1 19712
+ 19385 0
s 19739
+ 19388 0
s 19741
= 19742 193
add0 19385
law 19744
refl 19740
law 19746
subst 19743 19739 19385 19745 19747
addS 19385 0
law 19749
subst 19713 19740 19737 19748 19750
refl 19711
law 19752
subst 19738 19711 19737 19751 19753
= 883 193
= 786 1
* 4392 1
* 18471 5
= 19758 1
+ 55 480
+ 245 19114
= 19761 1
+ 1 480
+ 5 19114
= 19764 8
spec 19288 1 19289
refl 19763
law 19767
subst 19765 480 4374 19766 19768
+ 1 19114
= 19761 19770
refl 19760
law 19772
subst 19771 55 1 2724 19773
subst 19762 19763 19385 19769 19774
* 18471 1
+ 55 11715
= 19776 19777
spec 2759 112 2760
spec 19778 1 19779
subst 19759 19760 19385 19775 19780
= 786 64
refl 529
law 19783
subst 19782 380 4392 19262 19784
subst 19756 19757 19385 19781 19785
refl 667
law 19787
subst 19755 529 19385 19786 19788
subst 19710 19737 19711 19754 19789
subst 19710 19711 19386 19736 19790
refl 669
law 19792
subst 19709 667 19386 19791 19793
subst 19384 19702 19387 19707 19794
subst 19384 19387 19316 19701 19795
refl 670
law 19797
subst 19383 669 19316 19796 19798
subst 18917 19317 18927 19382 19799
subst 18917 18927 674 19312 19800
gen 19801
gen 19802
gen 19803
gen 19804
mp 679 18913 19805
intro 19806
imp 646 17722
all 19808
imp 19809 89
all 19810
imp 19811 89
imp 204 19812
all 19813
spec 19813 1 2451
spec 92 1 2451
mp 92 19815 19816
intro 19817
imp 528 17722
all 19819
imp 19820 89
all 19821
imp 19822 89
imp 602 19823
imp 19813 19824
all 19825
imp 1230 657
all 19827
imp 19828 89
all 19829
imp 19830 89
imp 97 19831
ind 19813
* 6 112
s 19834
* 19835 1
* 266 0
s 19837
= 19836 19838
imp 19839 89
all 19840
imp 19841 89
imp 1230 19842
all 19843
spec 19829 0 2451
spec 181 1 2451
imp 97 186
imp 447 19847
imp 108 13896
imp 1731 19849
all 19850
spec 125 193 2451
spec 19851 0 19852
spec 19848 1 19853
mp 1230 19854 2451
mp 97 19855 6612
mp 180 19846 19856
intro 19857
dne 19858
intro 19859
gen 19860
mp 19844 19845 19861
intro 19862
intro 19863
mp 19832 19833 19864
spec 16968 5 16969
mp 102 19866 16971
mp 602 19867 2451
mp 204 2451 19868
* 16460 17
s 19870
= 17732 19871
imp 19872 89
all 19873
imp 19874 89
imp 7955 19875
all 19876
imp 19877 89
all 19878
imp 19879 89
* 607 5
= 19881 17923
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
* 736 5
= 19888 17934
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 2638 19895
imp 7773 19896
imp 16458 19897
imp 16451 19898
imp 16022 16508
imp 235 19900
all 19901
* 902 5
s 17959
= 19903 19904
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 602 19911
imp 6709 19912
imp 19902 19913
imp 16504 19914
all 19915
= 231 344
imp 19917 89
all 19918
imp 19919 89
= 59 305
imp 19921 89
all 19922
imp 19923 89
imp 587 19924
imp 235 19925
all 19926
* 934 5
* 15746 1
s 19929
= 19928 19930
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 602 19937
imp 598 19938
imp 19927 19939
imp 19920 19940
all 19941
all 19942
spec 623 112 2451
spec 19943 17 19944
spec 19916 17 19945
spec 19899 5 19946
mp 583 19947 2451
mp 594 19948 2451
spec 92 17 2451
mp 7717 19949 19950
mp 955 19951 2451
= 7 303
imp 19953 89
all 19954
imp 19955 89
* 18064 17
s 19957
= 18096 19958
imp 19959 89
all 19960
imp 19961 89
imp 19956 19962
all 19963
imp 19964 89
all 19965
imp 19966 89
= 7 383
imp 19968 89
all 19969
imp 19970 89
* 16721 1
* 16752 17
s 19973
= 19972 19974
imp 19975 89
all 19976
imp 19977 89
imp 19971 19978
all 19979
imp 19980 89
all 19981
imp 19982 89
* 127 19958
+ 19984 17
* 18064 19985
s 19986
= 18096 19987
imp 19988 89
all 19989
imp 19990 89
imp 19956 19991
all 19992
* 17 17923
+ 19994 1
spec 19981 19995 2451
* 934 1
= 19997 5
imp 19998 89
all 19999
imp 20000 89
s 18169
* 17781 20002
* 112 20002
+ 20004 5
* 16460 20005
s 20006
= 1 19987
* 18064 1
s 20009
* 127 20010
+ 20011 1
* 18064 20012
s 20013
* 18066 20010
= 20014 20015
* 16752 1
s 20017
* 5 20018
+ 20019 1
* 16752 20020
s 20021
* 16752 5
s 20023
* 20024 20018
= 20022 20025
all 20026
spec 634 16460 2451
spec 20027 112 20028
spec 20016 5 20029
refl 20007
law 20031
subst 20008 20007 20003 20030 20032
imp 6942 89
* 18066 19958
= 18096 20035
imp 20036 89
all 20037
imp 20038 89
* 16752 241
s 20040
= 19997 20041
imp 20042 89
all 20043
imp 20044 89
* 20041 5
= 19997 20046
imp 20047 89
all 20048
imp 20049 89
imp 20045 20050
= 18016 17
imp 20052 89
all 20053
imp 20054 89
= 18016 69
imp 20056 89
all 20057
imp 20058 89
imp 20055 20059
all 20060
* 193 382
s 20062
spec 491 20063 2451
spec 20061 17781 20064
spec 20051 20002 20065
= 7 241
imp 20067 89
all 20068
imp 20069 89
= 19972 20041
imp 20071 89
all 20072
imp 20073 89
imp 18093 20074
spec 20075 1 2451
spec 209 127 17669
spec 494 1 2451
spec 493 127 20078
mp 19956 20079 2451
mp 7266 20077 20080
mp 20034 20081 2451
mp 20070 20076 20082
mp 18100 20066 20083
mp 20039 2451 20084
intro 20085
* 16752 112
s 20087
* 20041 20088
= 19972 20089
imp 20090 89
all 20091
imp 20092 89
subst 6648 1 127 2451 6650
* 383 305
s 20095
* 20096 1
= 20097 5
imp 20098 89
all 20099
imp 20100 89
* 20002 17781
= 1 20035
* 18066 1
* 1 18066
= 20104 20105
spec 66 17781 2451
spec 20106 20002 20107
refl 20003
law 20109
subst 20103 20003 20102 20108 20110
* 15716 1
= 20112 19958
imp 20113 89
all 20114
imp 20115 89
= 20097 20088
imp 20117 89
all 20118
imp 20119 89
* 20088 5
= 20097 20121
imp 20122 89
all 20123
imp 20124 89
imp 20120 20125
* 345 334
s 20127
* 20128 1
= 20129 17
imp 20130 89
all 20131
imp 20132 89
= 20129 69
imp 20134 89
all 20135
imp 20136 89
imp 20133 20137
all 20138
spec 491 15687 2451
spec 20139 20002 20140
spec 20126 17781 20141
* 15687 17
= 20143 20002
spec 20114 17 2451
mp 20144 20145 2451
intro 20146
mp 20116 20142 20147
subst 20101 20102 20003 20111 20148
subst 20093 127 1 20094 20149
mp 20039 2451 20150
intro 20151
mp 20034 20086 20152
intro 20153
dne 20154
subst 20001 20003 20007 20033 20155
intro 20156
gen 20157
mp 19993 19996 20158
intro 20159
mp 19983 2451 20160
intro 20161
gen 20162
mp 19884 2451 20163
intro 20164
dne 20165
mp 19967 2451 20166
intro 20167
gen 20168
mp 19887 19952 20169
intro 20170
dne 20171
mp 19880 2451 20172
intro 20173
gen 20174
mp 19811 19869 20175
intro 20176
dne 20177
intro 20178
intro 20179
gen 20180
mp 19826 19865 20181
mp 19814 19818 20182
intro 20183
intro 20184
gen 20185
gen 20186
mp 666 19807 20187
intro 20188
s 148
* 17 20190
+ 20191 5
* 112 20192
s 20193
= 20194 1
* 17 17
* 5 20196
* 1 20197
+ 3365 5523
+ 20198 20199
+ 51 20200
s 572
* 20202 20190
= 1 20203
= 20203 1
+ 51 5523
+ 51 3365
* 20206 20207
+ 51 8482
+ 51 5834
* 20209 20210
= 20211 1
+ 20198 5523
+ 20207 20213
* 5 18920
+ 20215 8482
+ 20210 20216
= 20217 1
+ 3365 20213
+ 51 20219
+ 5834 20216
+ 51 20221
= 20222 231
+ 20215 1
+ 5834 20224
+ 5834 1
+ 20215 20226
= 20225 20227
+ 11248 8
+ 11248 1
+ 5 20230
= 20229 20231
all 20232
spec 34 3365 2451
spec 20233 20198 20234
spec 20228 5523 20235
refl 20220
law 20237
subst 20223 20219 20200 20236 20238
+ 20210 1
+ 51 20226
= 20240 20241
spec 2703 3365 2704
spec 20242 20213 20243
subst 20218 20220 20201 20239 20244
* 51 20207
* 5523 20207
+ 20246 20247
* 51 20210
* 8482 20210
+ 20249 20250
= 20251 1
+ 20207 20247
+ 20210 20250
= 20254 20240
= 20250 1
+ 5523 20198
+ 8482 1
+ 1 8482
= 20258 20259
spec 15 5523 2451
spec 20260 20198 20261
* 5523 3365
+ 19210 20263
* 8482 51
* 8482 5834
+ 20265 20266
= 20267 1
+ 5523 20263
+ 8482 20266
= 20270 20258
= 20266 1
* 1 20196
* 5 20273
* 5 18919
* 17 20275
= 20276 1
* 64 20196
spec 5841 20196 5843
* 59 20196
* 69 18919
* 1 18919
= 20281 20282
refl 20280
law 20284
subst 20283 59 64 5849 20285
= 1 20281
spec 84 20196 11969
subst 20287 20280 20274 20288 20285
subst 20277 20280 20278 20286 20289
subst 20277 20278 20198 20279 20290
* 17 3365
* 5 20292
* 112 5834
* 17 20294
= 20295 70
= 20294 1
* 3365 17
* 5834 1
* 5 480
= 20299 20300
spec 85 17 5842
spec 20301 17 20302
* 70 17
* 148 112
= 20305 4374
spec 8536 1 8537
refl 20304
law 20308
subst 20306 70 3365 20307 20309
= 1 20305
spec 19150 1 19151
spec 8505 17 20312
subst 20311 20304 20292 20313 20309
subst 20297 20304 20298 20310 20314
subst 20297 20298 20273 20303 20315
refl 20293
law 20317
subst 20296 20292 20273 20316 20318
spec 8547 3365 8548
subst 20272 20293 20274 20319 20320
subst 20272 20274 20198 20291 20321
refl 20269
law 20323
subst 20271 20263 20198 20322 20324
+ 1 20266
= 20267 20326
spec 53 5523 2451
refl 20264
law 20329
subst 20327 19210 5523 20328 20330
subst 20268 20269 20257 20325 20331
* 8482 231
+ 20265 8545
= 20333 20334
* 18939 8
* 18939 5
+ 20337 19144
= 20336 20338
all 20339
spec 74 5523 2451
spec 20340 51 20341
spec 20335 3365 20342
subst 20256 20264 20257 20332 20343
subst 20256 20257 20213 20262 20344
refl 20253
law 20346
subst 20255 20247 20213 20345 20347
+ 1 20250
= 20251 20349
= 20249 1
* 51 3365
+ 2717 20352
* 51 5834
+ 2717 20354
= 20355 1
+ 51 20352
+ 51 20354
= 20358 231
spec 56 3365 2451
refl 20357
law 20361
subst 20359 20352 3365 20360 20362
+ 1 20354
= 20355 20364
refl 20353
law 20366
subst 20365 2717 51 2730 20367
subst 20356 20357 20207 20363 20368
spec 2735 3365 2741
subst 20351 20353 20207 20369 20370
refl 20248
law 20372
subst 20350 20246 20207 20371 20373
subst 20252 20253 20214 20348 20374
* 20209 1
+ 55 8545
= 20376 20377
spec 2759 5523 2760
spec 20378 20207 20379
subst 20212 20248 20214 20375 20380
subst 20212 20214 20201 20245 20381
* 20206 625
* 20209 20190
= 20384 20376
= 20190 1
+ 3365 51
+ 1 5834
= 20226 20388
spec 15 3365 2451
spec 20389 51 20390
s 3365
+ 5834 51
= 1 20393
= 20393 1
+ 3365 0
s 20396
+ 5834 0
s 20398
= 20399 193
add0 3365
law 20401
refl 20397
law 20403
subst 20400 20396 3365 20402 20404
addS 3365 0
law 20406
subst 20395 20397 20392 20405 20407
refl 20387
law 20409
subst 20394 20387 20392 20408 20410
= 20190 193
refl 625
law 20413
subst 20412 70 3365 20307 20414
subst 20386 20392 20387 20411 20415
subst 20386 20387 20207 20391 20416
refl 20383
law 20418
subst 20385 625 20207 20417 20419
* 1 20190
= 20203 20421
= 20202 1
+ 5523 51
spec 20260 51 20261
s 5523
+ 8482 51
= 1 20427
= 20427 1
+ 5523 0
s 20430
+ 8482 0
s 20432
= 20433 193
add0 5523
law 20435
refl 20431
law 20437
subst 20434 20430 5523 20436 20438
addS 5523 0
law 20440
subst 20429 20431 20426 20439 20441
refl 20424
law 20443
subst 20428 20424 20426 20442 20444
= 20202 193
refl 630
law 20447
subst 20446 69 5523 8538 20448
subst 20423 20426 20424 20445 20449
subst 20423 20424 20206 20425 20450
refl 631
law 20452
subst 20422 630 20206 20451 20453
subst 20205 20383 20208 20420 20454
subst 20205 20208 20201 20382 20455
subst 20204 631 20201 20456 20453
+ 20200 51
+ 5834 8482
+ 20215 20459
+ 20460 51
= 20461 1
+ 51 20199
+ 20198 20463
+ 20215 231
+ 51 20224
= 20465 20466
* 17 18942
+ 20468 8
+ 20468 1
+ 5 20470
= 20469 20471
all 20472
spec 34 20198 2451
spec 20473 51 20474
spec 20467 20199 20475
+ 20199 51
+ 20198 20477
+ 20459 51
+ 20215 20479
= 20480 20224
= 20479 1
+ 3365 20206
+ 5834 231
= 20484 20241
spec 20233 51 20234
spec 20485 5523 20486
+ 3365 20424
+ 5834 20427
= 20489 20226
refl 20488
law 20491
subst 20490 20424 20206 20425 20492
+ 20459 1
+ 5834 20258
= 20494 20495
+ 11248 5
+ 20497 1
= 20498 20229
all 20499
spec 23 3365 2451
spec 20500 5523 20501
spec 20496 51 20502
subst 20482 20488 20483 20493 20503
subst 20482 20483 20463 20487 20504
refl 20478
law 20506
subst 20481 20477 20463 20505 20507
+ 20460 1
+ 20215 20494
= 20509 20510
+ 20468 5
+ 20512 1
= 20513 20469
all 20514
spec 23 20198 2451
spec 20515 20199 20516
spec 20511 51 20517
subst 20462 20478 20464 20508 20518
subst 20462 20464 20201 20476 20519
s 20200
= 1 20461
+ 20200 0
s 20523
+ 20460 0
s 20525
= 20526 193
add0 20200
law 20528
refl 20524
law 20530
subst 20527 20523 20200 20529 20531
addS 20200 0
law 20533
subst 20462 20524 20521 20532 20534
refl 20458
law 20536
subst 20522 20458 20521 20535 20537
= 20194 193
= 20193 1
* 1 5523
+ 20541 5
+ 1 20542
* 17 20543
* 5 8482
+ 20545 17
+ 5 20546
* 112 20547
= 20548 1
* 17 20542
+ 70 20550
* 112 20546
+ 148 20552
= 20553 1
+ 3365 20550
+ 5834 20552
= 20556 20226
= 20552 1
* 17 20541
+ 20559 69
* 112 20545
+ 20561 572
= 20562 1
+ 20198 69
+ 20215 572
= 20565 20224
refl 20564
law 20567
subst 20566 69 5523 8538 20568
+ 1 572
= 20562 20570
= 20561 1
* 17 5523
* 1 20573
* 5 19583
= 20575 59
= 19583 1
* 5523 17
spec 8547 17 8548
* 69 17
= 19589 4374
refl 20580
law 20582
subst 20581 69 5523 8538 20583
= 1 19589
* 572 1
* 112 70
= 20586 20587
spec 19150 5 19151
spec 20588 17 20589
subst 20585 20580 20573 20590 20583
subst 20577 20580 20578 20584 20591
subst 20577 20578 20197 20579 20592
refl 20574
law 20594
subst 20576 20573 20197 20593 20595
* 3365 5523
spec 20301 5523 20302
* 70 5523
* 148 8482
= 20600 18918
refl 20599
law 20602
subst 20601 70 3365 20307 20603
= 1 20600
spec 8505 5523 20312
subst 20605 20599 20559 20606 20603
subst 20572 20599 20597 20604 20607
subst 20572 20597 20574 20598 20608
subst 20572 20574 20198 20596 20609
refl 20560
law 20611
subst 20571 20559 20198 20610 20612
subst 20563 20564 20213 20569 20613
+ 20545 1
* 112 20615
+ 20561 480
= 20616 20617
spec 19117 20541 19118
spec 20618 5 20619
subst 20558 20560 20213 20614 20620
refl 20555
law 20622
subst 20557 20550 20213 20621 20623
+ 1 20552
= 20553 20625
refl 20551
law 20627
subst 20626 70 3365 20307 20628
subst 20554 20555 20219 20624 20629
spec 19117 1 19118
spec 12380 20542 20631
subst 20549 20551 20219 20630 20632
subst 20549 20219 20200 20236 20633
= 20193 480
= 20192 1
+ 20542 1
+ 20546 5
= 20638 1
+ 20541 13
+ 20545 8
+ 5 20615
= 20641 20642
* 17 18939
+ 20644 8
+ 20644 1
+ 5 20646
= 20645 20647
all 20648
spec 34 20541 2451
spec 20649 1 20650
spec 20643 5 20651
+ 20541 8
+ 20545 18
= 20654 20615
refl 20653
law 20656
subst 20655 8 13 18523 20657
+ 20546 1
+ 20545 25
= 20659 20660
+ 20644 5
+ 20662 1
= 20663 20645
all 20664
spec 23 20541 2451
spec 20665 5 20666
spec 20661 1 20667
subst 20639 20653 20640 20658 20668
subst 20639 20640 20543 20652 20669
= 20192 13
= 20191 1
* 5 20207
* 17 20210
= 20674 1
+ 5 20541
spec 17695 20541 17696
* 5 3365
+ 8384 20678
* 17 5834
+ 18338 20680
= 20681 1
+ 5 20678
+ 17 20680
= 20684 25
= 20680 1
* 64 17
spec 5841 17 5843
* 59 17
* 69 112
= 20690 4374
refl 20689
law 20692
subst 20691 59 64 5849 20693
= 1 20690
spec 84 17 11969
subst 20695 20689 20678 20696 20693
subst 20686 20689 20687 20694 20697
subst 20686 20687 20541 20688 20698
refl 20683
law 20700
subst 20685 20678 20541 20699 20701
+ 1 20680
= 20681 20703
refl 20679
law 20705
subst 20704 8384 5 18356 20706
subst 20682 20683 20676 20702 20707
spec 18363 3365 18364
subst 20675 20679 20676 20708 20709
subst 20675 20676 20542 20677 20710
= 20191 70
refl 626
law 20713
subst 20712 625 20207 20417 20714
subst 20672 20673 20542 20711 20715
refl 627
law 20717
subst 20671 626 20542 20716 20718
subst 20636 20637 20543 20670 20719
refl 628
law 20721
subst 20635 627 20543 20720 20722
subst 20540 20544 20200 20634 20723
refl 629
law 20725
subst 20539 628 20200 20724 20726
subst 20195 20521 20458 20538 20727
subst 20195 20458 20201 20520 20728
subst 20195 20201 631 20457 20729
gen 20730
gen 20731
gen 20732
mp 635 20189 20733
intro 20734
* 15077 5
* 15687 1
s 20737
= 20736 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
= 58 241
imp 20746 89
all 20747
spec 16457 193 2451
spec 466 1 2451
mp 466 20749 20750
imp 853 186
imp 16320 20752
spec 19851 17 19852
spec 20753 112 20754
+ 193 5
= 20756 17
spec 644 5 2451
+ 6 17
= 20759 1
+ 51 13
+ 168 5
= 1 20762
= 20762 1
+ 4196 5
= 20765 1
+ 51 18
= 20767 231
refl 2693
law 20769
subst 20768 8 13 18523 20770
+ 4196 1
+ 51 25
= 20772 20773
spec 2703 5 2704
spec 20774 1 20775
subst 20766 2693 20761 20771 20776
= 20762 13
= 168 1
spec 17695 51 17696
= 1 2324
= 2324 1
= 4205 193
refl 2621
law 20784
subst 20783 2620 5 8379 20785
addS 5 0
law 20787
subst 20782 2621 6 20786 20788
refl 2458
law 20790
subst 20781 2458 6 20789 20791
subst 20779 2458 2681 20780 20792
refl 7
law 20794
subst 20778 6 2681 20793 20795
subst 20764 2701 20761 20777 20796
subst 20763 7 20761 20797 20795
+ 231 5
spec 2702 5 2705
= 20759 42
refl 20756
law 20802
subst 20801 193 231 2632 20803
subst 20760 20799 20761 20800 20804
subst 20760 20761 7 20798 20805
subst 20760 7 17 2451 20806
mp 20757 20758 20807
intro 20808
mp 646 20755 20809
mp 1770 20810 2451
mp 2638 20751 20811
* 16603 5
s 20112
= 20813 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
* 15077 1
* 15076 15076
* 15076 20823
s 20824
= 20822 20825
imp 20826 89
all 20827
= 231 15076
imp 20829 89
all 20830
imp 20831 89
spec 570 603 2451
spec 9331 241 9332
mp 9321 20834 9334
mp 16504 20835 2451
mp 20832 20833 20836
* 303 305
s 20838
* 20839 5
s 20097
= 20840 20841
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
* 342 17
* 342 16602
* 20849 20850
+ 20851 5
* 16603 20852
= 20853 20814
imp 20854 89
all 20855
imp 20856 89
* 380 15076
* 13305 20858
+ 20859 1
spec 20846 20860 2451
* 15077 20860
* 15687 20859
s 20863
= 20862 20864
spec 20855 20859 2451
= 20853 1
* 15077 20859
+ 20868 20822
* 16603 20851
+ 20870 20813
= 20871 1
+ 20868 20825
* 16602 16602
* 16602 20874
s 20875
+ 20870 20876
= 20877 1
* 735 20859
s 20879
+ 20868 20880
* 15625 20851
s 20882
+ 20870 20883
= 20884 1
+ 15077 735
* 20886 20859
s 20887
+ 16603 15625
* 20889 20851
s 20890
* 1 20851
s 20892
= 20891 20893
= 1 15716
= 15716 1
+ 380 168
* 20897 382
s 20898
+ 342 380
* 20900 344
s 20901
= 20902 1
+ 15076 735
s 20904
= 1 20889
+ 16603 1
+ 16602 1
s 20908
= 20907 20909
spec 11 15076 2451
spec 20910 735 20911
refl 20886
law 20913
subst 20906 20886 20905 20912 20914
= 20902 193
* 20900 1
+ 789 529
= 20917 20918
+ 303 5
* 20920 1
+ 9461 59
= 20921 20922
all 20923
spec 80 380 2451
spec 20924 168 20925
spec 20919 382 20926
refl 20899
law 20928
subst 20916 20898 20904 20927 20929
subst 20903 20905 20886 20915 20930
s 9130
= 15716 20932
s 1455
= 1 20900
addS 380 17
law 20936
refl 20897
law 20938
subst 20935 20897 20934 20937 20939
= 303 193
+ 342 112
= 1 20942
refl 1455
law 20944
subst 20943 1455 127 2451 20945
refl 342
law 20947
subst 20941 127 1455 20946 20948
subst 18492 20934 20897 20940 20949
refl 15687
law 20951
subst 20933 342 20897 20950 20952
subst 20896 20899 20886 20931 20953
subst 20895 15687 20886 20954 20952
refl 20888
law 20956
subst 20894 20886 15687 20955 20957
+ 20868 20879
s 20959
+ 20870 20882
s 20961
= 20962 193
= 1 20890
* 20889 1
* 16603 1
* 15625 1
+ 20966 20967
= 20965 20968
+ 20839 5
* 20970 1
* 20839 1
+ 20972 59
= 20971 20973
all 20974
spec 80 15077 2451
spec 20975 735 20976
spec 20969 20859 20977
refl 20887
law 20979
subst 20964 20887 20959 20978 20980
refl 20960
law 20982
subst 20963 20959 20887 20981 20983
addS 20868 20879
law 20985
subst 20885 20960 20888 20984 20986
subst 20885 20888 20864 20958 20987
+ 20870 193
= 20877 20989
= 1 20882
= 20882 1
* 168 13305
* 382 20858
* 20993 20994
* 344 20850
* 1 20996
= 20997 20875
* 380 20849
= 1 20999
= 20999 1
* 380 280
* 342 14841
= 21003 789
refl 21002
law 21005
subst 21004 280 382 2451 21006
+ 20545 5834
+ 5523 21008
+ 5 21009
= 1 21003
= 21003 1
+ 5 5523
* 4392 21013
* 18471 18922
= 21015 1
+ 21013 21008
+ 18922 1
+ 17 20258
= 21018 21019
spec 18244 5523 18245
spec 21020 21008 21021
* 51 21013
* 112 21013
+ 21023 21024
* 51 18922
* 127 18922
+ 21026 21027
= 21028 1
+ 21013 21024
+ 18922 21027
= 21031 21018
= 21027 1
+ 5834 20545
+ 1 11248
= 20230 21035
spec 15 5834 2451
spec 21036 20545 21037
* 112 5523
+ 148 21039
* 127 8482
+ 146 21041
= 21042 1
+ 5834 21039
+ 11248 21041
= 21045 20230
= 21041 1
* 5 572
* 17 13034
= 21049 70
refl 21048
law 21051
subst 21050 572 8482 19290 21052
* 5834 17
* 11248 1
* 17 11715
= 21055 21056
spec 8506 112 8507
spec 21057 17 21058
* 148 17
* 146 112
= 21061 4374
refl 21060
law 21063
subst 21062 148 5834 19622 21064
= 1 21061
* 146 1
* 127 70
= 21067 21068
spec 11700 5 11701
spec 21069 17 21070
subst 21066 21060 21039 21071 21064
subst 21047 21060 21054 21065 21072
subst 21047 21054 21048 21059 21073
subst 21047 21048 20545 21053 21074
refl 21044
law 21076
subst 21046 21039 20545 21075 21077
+ 1 21041
= 21042 21079
refl 21040
law 21081
subst 21080 148 5834 19622 21082
subst 21043 21044 21034 21078 21083
* 127 25
+ 146 11715
= 21085 21086
* 241 8
+ 8510 11751
= 21088 21089
all 21090
spec 74 112 2451
spec 21091 5 21092
spec 21087 5523 21093
subst 21033 21040 21034 21084 21094
subst 21033 21034 21008 21038 21095
refl 21030
law 21097
subst 21032 21024 21008 21096 21098
+ 1 21027
= 21028 21100
= 21026 1
* 51 5523
+ 245 21103
+ 3347 19667
= 21105 1
+ 5 21103
+ 17 19667
= 21108 25
spec 56 5523 2451
refl 21107
law 21111
subst 21109 21103 5523 21110 21112
+ 1 19667
= 21105 21114
refl 21104
law 21116
subst 21115 245 5 3353 21117
subst 21106 21107 21013 21113 21118
spec 19687 5523 19688
subst 21102 21104 21013 21119 21120
refl 21025
law 21122
subst 21101 21023 21013 21121 21123
subst 21029 21030 21017 21099 21124
spec 19778 21013 19779
subst 21016 21025 21017 21125 21126
subst 21016 21017 21010 21022 21127
* 4392 280
* 18471 14841
= 21130 19776
= 14841 1
* 4196 5
* 4392 17
= 21134 1
+ 245 69
+ 3347 572
= 21137 1
+ 5 69
+ 17 572
= 21140 25
refl 21139
law 21142
subst 21141 69 5523 8538 21143
= 21137 20570
refl 21136
law 21146
subst 21145 245 5 3353 21147
subst 21138 21139 21013 21144 21148
= 19757 19760
spec 2759 17 2760
spec 21150 5 21151
subst 21135 21136 21013 21149 21152
= 14841 3365
refl 280
law 21155
subst 21154 168 4196 4220 21156
subst 21132 21133 21013 21153 21157
refl 21129
law 21159
subst 21131 280 21013 21158 21160
* 1 14841
= 21003 21162
subst 21163 380 4392 19262 21006
subst 21012 21129 21014 21161 21164
subst 21012 21014 21010 21128 21165
subst 21011 21002 21010 21166 21006
+ 5 5834
* 4196 21168
+ 17 11248
* 4392 21170
= 21171 1
+ 5523 20545
+ 21168 21173
+ 8482 20644
+ 21170 21175
= 21176 1
+ 5834 21173
+ 5 21178
+ 11248 21175
+ 17 21180
= 21181 25
= 21180 1
+ 5523 21034
+ 11248 20644
+ 8482 21185
= 21186 20258
refl 21184
law 21188
subst 21187 21034 21008 21038 21189
+ 11248 20258
+ 8482 20230
= 21191 21192
+ 11204 8
+ 11204 1
+ 5 21195
= 21194 21196
all 21197
spec 34 5834 2451
spec 21198 5523 21199
spec 21193 20545 21200
subst 21183 21184 21009 21190 21201
refl 21179
law 21203
subst 21182 21178 21009 21202 21204
+ 21170 1
+ 17 20230
= 21206 21207
spec 18244 5834 18245
spec 21208 21173 21209
subst 21177 21179 21010 21205 21210
* 51 21168
* 17 21168
+ 21212 21213
* 51 21170
* 112 21170
+ 21215 21216
= 21217 1
+ 21168 21213
+ 21170 21216
= 21220 21206
= 21216 1
+ 69 20680
* 112 11248
+ 572 21224
= 21225 1
+ 5523 20680
+ 8482 21224
= 21228 20258
= 21224 1
* 5523 112
spec 8547 112 8548
* 572 127
= 21233 5845
refl 20690
law 21235
subst 21234 69 5523 8538 21236
= 1 21233
spec 20588 112 20589
subst 21238 20690 20680 21239 21236
subst 21230 20690 21231 21237 21240
subst 21230 21231 20545 21232 21241
refl 21227
law 21243
subst 21229 20680 20545 21242 21244
+ 1 21224
= 21225 21246
refl 21223
law 21248
subst 21247 69 5523 8538 21249
subst 21226 21227 21173 21245 21250
* 112 25
+ 572 480
= 21252 21253
spec 19117 5 19118
spec 21254 5834 21255
subst 21222 21223 21173 21251 21256
refl 21219
law 21258
subst 21221 21213 21173 21257 21259
+ 1 21216
= 21217 21261
= 21215 1
+ 245 20354
* 51 11248
+ 3347 21265
= 21266 1
+ 5 20354
+ 17 21265
= 21269 25
spec 56 5834 2451
refl 21268
law 21272
subst 21270 20354 5834 21271 21273
+ 1 21265
= 21266 21275
refl 21264
law 21277
subst 21276 245 5 3353 21278
subst 21267 21268 21168 21274 21279
spec 19687 5834 19688
subst 21263 21264 21168 21280 21281
refl 21214
law 21283
subst 21262 21212 21168 21282 21284
subst 21218 21219 21174 21260 21285
spec 21150 21168 21151
subst 21172 21214 21174 21286 21287
subst 21172 21174 21010 21211 21288
* 4196 13305
* 4392 20849
= 21291 19757
= 20849 1
* 4392 5
* 18471 17
= 21295 1
+ 245 148
+ 3347 146
= 21298 1
+ 5 148
+ 17 146
= 21301 25
refl 21300
law 21303
subst 21302 148 5834 19622 21304
+ 1 146
= 21298 21306
refl 21297
law 21308
subst 21307 245 5 3353 21309
subst 21299 21300 21168 21305 21310
spec 19778 5 19779
subst 21296 21297 21168 21311 21312
= 20849 3365
refl 13305
law 21315
subst 21314 380 4392 19262 21316
subst 21293 21294 21168 21313 21317
refl 21290
law 21319
subst 21292 13305 21168 21318 21320
* 1 20849
= 20999 21322
refl 20993
law 21324
subst 21323 168 4196 4220 21325
subst 21001 21290 21169 21321 21326
subst 21001 21169 21010 21289 21327
subst 21001 21010 21002 21167 21328
subst 21001 21002 15076 21007 21329
subst 21000 20993 15076 21330 21325
* 16602 1
= 21332 20875
= 1 20996
= 20996 1
* 382 380
* 21336 15076
* 344 342
* 21338 16602
* 1 16602
= 21339 21340
spec 9144 380 9145
refl 21337
law 21343
subst 21341 21336 15076 21342 21344
= 1 21339
* 21338 1
* 344 789
= 21347 21348
spec 9175 380 9176
spec 21349 15076 21350
subst 21346 21337 20994 21351 21344
subst 21335 21337 20823 21345 21352
refl 20994
law 21354
subst 21334 20994 20823 21353 21355
refl 20824
law 21357
subst 21333 20823 20994 21356 21358
subst 20998 15076 20993 21331 21359
* 20849 1
* 15625 21361
* 20999 8463
= 21362 21363
* 15671 59
* 786 12233
= 21365 21366
all 21367
* 10583 59
* 1376 70
= 21369 21370
all 21371
all 21372
spec 578 168 2451
spec 21373 382 21374
spec 21368 13305 21375
spec 21364 20858 21376
subst 20992 20995 20824 21360 21377
refl 20879
law 21379
subst 20991 20879 20824 21378 21380
refl 20873
law 21382
subst 20990 20824 20879 21381 21383
subst 20878 20881 20864 20988 21384
+ 20870 1
= 20871 21386
refl 20869
law 21388
subst 21387 20822 20825 2451 21389
subst 20872 20873 20864 21385 21390
+ 20851 1
* 16603 21392
+ 20870 20966
= 21393 21394
* 20839 8
+ 20840 20972
= 21396 21397
all 21398
spec 74 15077 2451
spec 21399 20859 21400
spec 21395 1 21401
subst 20867 20869 20864 21391 21402
mp 20865 20866 21403
intro 21404
mp 20857 20861 21405
intro 21406
mp 20848 2451 21407
intro 21408
gen 21409
mp 20828 20837 21410
intro 21411
dne 21412
mp 20821 2451 21413
intro 21414
gen 21415
mp 20748 20812 21416
intro 21417
dne 21418
mp 20745 2451 21419
intro 21420
gen 21421
mp 601 2451 21422
intro 21423
dne 21424
intro 21425
intro 21426
intro 21427
intro 21428
gen 21429
gen 21430
gen 21431
gen 21432
mp 624 20735 21433
intro 21434
* 13034 69
= 21436 1
* 112 83
* 112 69
* 127 21439
= 21440 1
* 112 5840
* 146 148
= 1 21443
spec 21069 70 21070
refl 574
law 21446
subst 21444 574 21442 21445 21447
= 21440 11715
= 21439 1
* 17 148
= 1 21451
= 21451 1
= 21451 70
refl 5840
law 21455
subst 21454 70 3365 20307 21456
subst 21453 20678 20541 20699 21457
subst 21452 5840 20541 21458 21456
* 17 64
= 21039 1
* 1 69
= 21048 59
refl 21462
law 21464
subst 21463 69 5523 8538 21465
* 3365 5
spec 20301 5 20302
* 70 5
= 21060 3365
refl 21469
law 21471
subst 21470 70 3365 20307 21472
= 1 21060
spec 8505 5 20312
subst 21474 21469 21460 21475 21472
subst 21461 21469 21467 21473 21476
subst 21461 21467 21462 21468 21477
subst 21461 21462 20541 21466 21478
= 21439 480
refl 83
law 21481
subst 21480 59 64 5849 21482
subst 21450 21460 20541 21479 21483
subst 21450 20541 5840 21459 21484
refl 21438
law 21486
subst 21449 83 5840 21485 21487
subst 21441 21442 574 21448 21488
spec 19598 59 19599
subst 21437 21438 574 21489 21490
gen 21491
gen 21492
gen 21493
gen 21494
mp 579 21435 21495
intro 21496
spec 236 1 2451
mp 235 21498 2451
* 17 20196
s 21500
= 1403 21501
imp 21502 89
all 21503
imp 21504 89
s 59
* 6 21506
= 21507 565
spec 21503 21506 2451
s 64
* 193 21510
* 1 1
* 1 21512
s 21513
= 21511 21514
subst 2932 5 193 2451 3325
* 6 5
s 21517
* 15313 21518
= 21519 1
+ 21512 21513
+ 21512 21521
+ 21512 21522
+ 1 21523
+ 1 21524
+ 1 21525
+ 51 21526
+ 51 21527
* 193 193
* 193 21529
s 21530
* 6 6
* 6 21532
s 21533
= 1 21534
= 21534 1
+ 21527 51
+ 563 564
+ 563 21538
+ 563 21539
+ 5 21540
+ 5 21541
+ 5 21542
+ 51 21543
+ 21544 51
= 21545 1
+ 21526 51
+ 51 21547
+ 21543 51
+ 51 21549
= 21550 231
= 21549 1
+ 51 21525
+ 1 21553
spec 2694 21525 2696
+ 21525 51
+ 1 21556
+ 21542 51
+ 5 21558
= 21559 8
= 21558 1
+ 51 21524
+ 1 21562
spec 2694 21524 2696
+ 21524 51
+ 1 21565
+ 21541 51
+ 5 21567
= 21568 8
= 21567 1
+ 51 21523
+ 1 21571
spec 2694 21523 2696
+ 21523 51
+ 1 21574
+ 21540 51
+ 5 21576
= 21577 8
= 21576 1
+ 51 21522
+ 21512 21580
+ 563 231
+ 563 1
+ 51 21583
= 21582 21584
+ 20196 8
+ 20196 1
+ 5 21587
= 21586 21588
all 21589
spec 34 21512 2451
spec 21590 51 21591
spec 21585 21522 21592
+ 21522 51
+ 21512 21594
+ 21539 51
+ 563 21596
= 21597 21583
= 21596 1
+ 51 21521
+ 21512 21600
spec 21585 21521 21592
+ 21521 51
+ 21512 21603
+ 21538 51
+ 563 21605
= 21606 21583
= 21605 1
+ 51 21513
+ 21512 21609
spec 21585 21513 21592
+ 21513 51
+ 21512 21612
+ 564 51
+ 563 21614
= 21615 21583
+ 564 1
+ 1 564
= 21617 21618
spec 15 21513 2451
spec 21619 51 21620
refl 21613
law 21622
subst 21616 21612 21609 21621 21623
+ 21538 1
+ 563 21617
= 21625 21626
+ 20196 5
+ 21628 1
= 21629 21586
all 21630
spec 23 21512 2451
spec 21631 21513 21632
spec 21627 51 21633
subst 21608 21613 21610 21624 21634
subst 21608 21610 21600 21611 21635
refl 21604
law 21637
subst 21607 21603 21600 21636 21638
+ 21539 1
+ 563 21625
= 21640 21641
spec 21631 21521 21632
spec 21642 51 21643
subst 21599 21604 21601 21639 21644
subst 21599 21601 21580 21602 21645
refl 21595
law 21647
subst 21598 21594 21580 21646 21648
+ 21540 1
+ 563 21640
= 21650 21651
spec 21631 21522 21632
spec 21652 51 21653
subst 21579 21595 21581 21649 21654
subst 21579 21581 21571 21593 21655
refl 21575
law 21657
subst 21578 21574 21571 21656 21658
+ 21541 1
+ 5 21650
= 21660 21661
spec 22 21523 18285
spec 21662 51 21663
subst 21570 21575 21572 21659 21664
subst 21570 21572 21562 21573 21665
refl 21566
law 21667
subst 21569 21565 21562 21666 21668
+ 21542 1
+ 5 21660
= 21670 21671
spec 22 21524 18285
spec 21672 51 21673
subst 21561 21566 21563 21669 21674
subst 21561 21563 21553 21564 21675
refl 21557
law 21677
subst 21560 21556 21553 21676 21678
+ 21543 1
+ 5 21670
= 21680 21681
spec 22 21525 18285
spec 21682 51 21683
subst 21552 21557 21554 21679 21684
subst 21552 21554 21527 21555 21685
refl 21548
law 21687
subst 21551 21547 21527 21686 21688
+ 21544 1
+ 51 21680
= 21690 21691
spec 2703 21526 2704
spec 21692 51 21693
subst 21546 21548 21528 21689 21694
s 21527
= 1 21545
+ 21527 0
s 21698
+ 21544 0
s 21700
= 21701 193
add0 21527
law 21703
refl 21699
law 21705
subst 21702 21698 21527 21704 21706
addS 21527 0
law 21708
subst 21546 21699 21696 21707 21709
refl 21537
law 21711
subst 21697 21537 21696 21710 21712
= 21534 193
= 21533 1
+ 1 21512
+ 1 21716
+ 51 21717
* 231 21718
+ 5 563
+ 5 21720
+ 51 21721
* 2681 21722
= 21723 1
+ 1 21522
+ 21718 21725
+ 5 21539
+ 21722 21727
= 21728 1
+ 21717 21725
+ 51 21730
+ 21721 21727
+ 51 21732
= 21733 231
= 21732 1
+ 21716 21725
+ 1 21736
+ 21720 21727
+ 5 21738
= 21739 8
= 21738 1
+ 21512 21725
+ 1 21742
+ 563 21727
+ 5 21744
= 21745 8
+ 563 8
+ 5 21583
= 21747 21748
spec 21590 1 21591
spec 21749 21522 21750
refl 21743
law 21752
subst 21746 21742 21524 21751 21753
+ 21720 1
= 21755 21748
spec 22 21512 18285
spec 21756 21725 21757
subst 21741 21743 21525 21754 21758
refl 21737
law 21760
subst 21740 21736 21525 21759 21761
+ 21721 1
+ 5 21755
= 21763 21764
spec 22 21716 18285
spec 21765 21725 21766
subst 21735 21737 21526 21762 21767
refl 21731
law 21769
subst 21734 21730 21526 21768 21770
+ 21722 1
+ 51 21763
= 21772 21773
spec 2703 21717 2704
spec 21774 21725 21775
subst 21729 21731 21527 21771 21776
* 51 21718
* 1 21718
+ 21778 21779
* 51 21722
* 5 21722
+ 21781 21782
= 21783 1
+ 21718 21779
+ 21722 21782
= 21786 21772
= 21782 1
* 1 21717
+ 52 21789
* 5 21721
+ 8384 21791
= 21792 1
+ 1 21789
+ 5 21791
= 21795 8
= 21791 1
* 1 21716
+ 21512 21798
* 5 21720
+ 563 21800
= 21801 21583
* 5 8
+ 563 59
= 21803 21804
spec 73 1 18384
spec 21805 21512 21806
refl 21799
law 21808
subst 21802 21798 21521 21807 21809
spec 21805 21716 21806
subst 21797 21799 21522 21810 21811
refl 21794
law 21813
subst 21796 21789 21522 21812 21814
+ 1 21791
= 21792 21816
refl 21790
law 21818
subst 21817 52 1 8387 21819
subst 21793 21794 21725 21815 21820
spec 18398 21717 18399
subst 21788 21790 21725 21821 21822
refl 21785
law 21824
subst 21787 21779 21725 21823 21825
+ 1 21782
= 21783 21827
= 21781 1
* 51 21717
+ 2717 21830
* 51 21721
+ 2717 21832
= 21833 1
+ 51 21830
+ 51 21832
= 21836 231
= 21832 1
* 51 21716
+ 55 21839
* 51 21720
+ 245 21841
= 21842 1
+ 1 21839
+ 5 21841
= 21845 8
= 21841 1
* 51 21512
+ 55 21848
* 51 563
+ 245 21850
= 21851 1
+ 1 21848
+ 5 21850
= 21854 8
spec 56 21512 2451
refl 21853
law 21857
subst 21855 21848 21512 21856 21858
+ 1 21850
= 21851 21860
refl 21849
law 21862
subst 21861 55 1 2724 21863
subst 21852 21853 21716 21859 21864
spec 2739 1 2740
spec 2738 21512 21866
subst 21847 21849 21716 21865 21867
refl 21844
law 21869
subst 21846 21839 21716 21868 21870
+ 1 21841
= 21842 21872
refl 21840
law 21874
subst 21873 55 1 2724 21875
subst 21843 21844 21717 21871 21876
spec 2738 21716 21866
subst 21838 21840 21717 21877 21878
refl 21835
law 21880
subst 21837 21830 21717 21879 21881
+ 1 21832
= 21833 21883
refl 21831
law 21885
subst 21884 2717 51 2730 21886
subst 21834 21835 21718 21882 21887
spec 2735 21717 2741
subst 21829 21831 21718 21888 21889
refl 21780
law 21891
subst 21828 21778 21718 21890 21892
subst 21784 21785 21726 21826 21893
spec 2759 1 2760
spec 2758 21718 21895
subst 21724 21780 21726 21894 21896
subst 21724 21726 21527 21777 21897
* 231 21529
* 2681 21532
= 21900 2756
= 21532 1
* 231 231
* 2681 2681
= 21904 1
+ 231 21716
spec 2702 21716 2705
* 1 231
+ 2708 21908
* 5 2681
+ 2710 21910
= 21911 1
+ 231 21908
+ 2681 21910
= 21914 2701
= 21910 1
+ 52 21512
+ 8384 563
+ 1 563
= 21918 21919
refl 21917
law 21921
subst 21920 52 1 8387 21922
spec 18398 1 18399
subst 21916 21917 21716 21923 21924
refl 21913
law 21926
subst 21915 21908 21716 21925 21927
+ 1 21910
= 21911 21929
refl 21909
law 21931
subst 21930 2708 231 2743 21932
subst 21912 21913 21906 21928 21933
spec 2758 231 21895
subst 21905 21909 21906 21934 21935
subst 21905 21906 21718 21907 21936
* 231 193
* 2681 6
= 21939 2756
refl 21938
law 21941
subst 21940 193 231 2632 21942
= 21532 2801
refl 21529
law 21945
subst 21944 193 231 2632 21946
subst 21902 21938 21903 21943 21947
subst 21902 21903 21718 21937 21948
refl 21899
law 21950
subst 21901 21529 21718 21949 21951
* 1 21532
= 21533 21953
refl 21530
law 21955
subst 21954 193 231 2632 21956
subst 21715 21899 21719 21952 21957
subst 21715 21719 21527 21898 21958
refl 21531
law 21960
subst 21714 21530 21527 21959 21961
subst 21536 21696 21537 21713 21962
subst 21536 21537 21528 21695 21963
subst 21535 21531 21528 21964 21961
+ 51 231
+ 51 21716
* 21966 21967
+ 51 2681
+ 51 21720
* 21969 21970
= 21971 1
+ 1 21725
+ 51 21973
+ 21967 21974
+ 5 21727
+ 51 21976
+ 21970 21977
= 21978 1
+ 21716 21974
+ 51 21980
+ 21720 21977
+ 51 21982
= 21983 231
= 21982 1
+ 21512 21974
+ 1 21986
+ 563 21977
+ 5 21988
= 21989 8
= 21988 1
+ 21512 21973
+ 51 21992
+ 563 21976
+ 51 21994
= 21995 231
= 21994 1
spec 21749 21725 21750
subst 21997 21743 21525 21754 21998
refl 21993
law 22000
subst 21996 21992 21525 21999 22001
spec 21585 21973 21592
subst 21991 21993 21553 22002 22003
refl 21987
law 22005
subst 21990 21986 21553 22004 22006
spec 21756 21974 21757
subst 21985 21987 21554 22007 22008
subst 21985 21554 21527 21555 22009
refl 21981
law 22011
subst 21984 21980 21527 22010 22012
+ 21970 1
+ 51 21755
= 22014 22015
spec 2703 21716 2704
spec 22016 21974 22017
subst 21979 21981 21528 22013 22018
* 51 21967
* 231 21967
+ 22020 22021
* 51 21970
* 2681 21970
+ 22023 22024
= 22025 1
+ 21967 22021
+ 21970 22024
= 22028 22014
= 22024 1
+ 1 21521
+ 21967 22031
+ 5 21538
+ 21970 22033
= 22034 1
+ 21716 22031
+ 51 22036
+ 21720 22033
+ 51 22038
= 22039 231
= 22038 1
+ 21512 22031
+ 1 22042
+ 563 22033
+ 5 22044
= 22045 8
spec 21749 21521 21750
refl 22043
law 22048
subst 22046 22042 21725 22047 22049
spec 21756 22031 21757
subst 22041 22043 21973 22050 22051
refl 22037
law 22053
subst 22040 22036 21973 22052 22054
spec 22016 22031 22017
subst 22035 22037 21974 22055 22056
* 1 21967
+ 22020 22058
* 5 21970
+ 22023 22060
= 22061 1
+ 21967 22058
+ 21970 22060
= 22064 22014
= 22060 1
+ 52 21798
+ 8384 21800
= 22068 1
+ 1 21798
+ 5 21800
= 22071 8
refl 22070
law 22073
subst 22072 21798 21521 21807 22074
+ 1 21800
= 22068 22076
refl 22067
law 22078
subst 22077 52 1 8387 22079
subst 22069 22070 22031 22075 22080
spec 18398 21716 18399
subst 22066 22067 22031 22081 22082
refl 22063
law 22084
subst 22065 22058 22031 22083 22085
+ 1 22060
= 22061 22087
= 22023 1
+ 2717 21839
+ 2717 21841
= 22091 1
+ 51 21839
+ 51 21841
= 22094 231
refl 22093
law 22096
subst 22095 21839 21716 21868 22097
= 22091 21872
refl 22090
law 22100
subst 22099 2717 51 2730 22101
subst 22092 22093 21967 22098 22102
spec 2735 21716 2741
subst 22089 22090 21967 22103 22104
refl 22059
law 22106
subst 22088 22020 21967 22105 22107
subst 22062 22063 22032 22086 22108
spec 2758 21967 21895
subst 22030 22059 22032 22109 22110
subst 22030 22032 21974 22057 22111
refl 22027
law 22113
subst 22029 22021 21974 22112 22114
+ 1 22024
= 22025 22116
refl 22022
law 22118
subst 22117 22020 21967 22105 22119
subst 22026 22027 21975 22115 22120
* 21969 1
+ 55 2756
= 22122 22123
spec 2759 231 2760
spec 22124 21967 22125
subst 21972 22022 21975 22121 22126
subst 21972 21975 21528 22019 22127
* 193 1
s 22129
* 21966 22130
* 21969 21518
= 22132 22122
= 21518 1
+ 21716 51
+ 21720 51
= 22136 1
+ 51 21512
+ 1 22138
spec 2694 21512 2696
+ 21512 51
+ 1 22141
+ 563 51
+ 5 22143
= 22144 8
= 21583 21919
spec 15 21512 2451
spec 22146 51 22147
refl 22142
law 22149
subst 22145 22141 22138 22148 22150
spec 21756 51 21757
subst 22137 22142 22139 22151 22152
subst 22137 22139 21967 22140 22153
s 21716
= 1 22136
+ 21716 0
s 22157
+ 21720 0
s 22159
= 22160 193
add0 21716
law 22162
refl 22158
law 22164
subst 22161 22157 21716 22163 22165
addS 21716 0
law 22167
subst 22137 22158 22155 22166 22168
refl 22135
law 22170
subst 22156 22135 22155 22169 22171
= 21518 193
= 21517 1
* 231 1
* 2681 5
= 22176 1
+ 55 21512
+ 245 563
= 22179 21919
refl 22178
law 22181
subst 22180 55 1 2724 22182
spec 2758 1 21895
subst 22177 22178 21716 22183 22184
= 21517 64
refl 22129
law 22187
subst 22186 193 231 2632 22188
subst 22174 22175 21716 22185 22189
refl 22130
law 22191
subst 22173 22129 21716 22190 22192
subst 22134 22155 22135 22172 22193
subst 22134 22135 21967 22154 22194
refl 22131
law 22196
subst 22133 22130 21967 22195 22197
* 1 21518
= 21519 22199
s 193
= 15313 1
+ 231 51
+ 2681 51
= 22204 1
+ 51 2608
+ 51 2458
= 22207 231
refl 22206
law 22209
subst 22208 2608 231 2613 22210
spec 2702 51 2705
subst 22205 22206 21966 22211 22212
s 231
= 1 22204
+ 231 0
s 22216
+ 2681 0
s 22218
= 22219 193
add0 231
law 22221
refl 22217
law 22223
subst 22220 22216 231 22222 22224
addS 231 0
law 22226
subst 22205 22217 22214 22225 22227
refl 22203
law 22229
subst 22215 22203 22214 22228 22230
= 15313 193
refl 22201
law 22233
subst 22232 193 231 2632 22234
subst 22202 22214 22203 22231 22235
subst 22202 22203 21966 22213 22236
* 22201 22130
refl 22238
law 22239
subst 22200 22201 21966 22237 22240
subst 21520 22131 21968 22198 22241
subst 21520 21968 21528 22128 22242
subst 21520 21528 21531 21965 22243
subst 21515 193 5 21516 22244
mp 21508 21509 22245
intro 22246
mp 21505 2451 22247
intro 22248
gen 22249
mp 196 21499 22250
intro 22251
dne 22252
intro 22253
gen 22254
mp 571 21497 22255
intro 22256
imp 551 89
all 22258
= 16989 17
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 834 22264
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
* 193 5
spec 541 22270 2451
spec 22269 17 22271
imp 842 89
all 22273
imp 22274 89
spec 22273 1 2451
imp 16996 842
* 604 1
+ 22278 5
= 22279 382
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 14806 22284
imp 22285 89
imp 22286 14815
all 22287
= 544 344
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
imp 270 22293
imp 22294 89
= 344 272
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
imp 270 22300
imp 22301 89
imp 22295 22302
all 22303
all 22304
spec 555 112 2451
spec 22305 17 22306
spec 22288 5 22307
spec 22277 1 22308
mp 551 22309 2451
mp 279 22276 22310
intro 22311
mp 22275 2451 22312
intro 22313
gen 22314
mp 22259 22272 22315
intro 22316
dne 22317
gen 22318
gen 22319
gen 22320
mp 562 22257 22321
intro 22322
mp 550 2451 17135
intro 22324
dne 22325
mp 270 2451 22326
mp 548 2451 2451
intro 22328
intro 22329
mp 550 2451 22330
intro 22331
dne 22332
spec 687 1 2451
= 1 17148
subst 22335 544 127 2451 17156
subst 13268 544 272 17157 22336
mp 273 22334 22337
intro 22338
mp 689 2451 22339
intro 22340
gen 22341
mp 547 22333 22342
intro 22343
dne 22344
mp 276 22327 22345
intro 22346
intro 22347
gen 22348
gen 22349
gen 22350
gen 22351
mp 556 22323 22352
intro 22353
= 530 168
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 528 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 540 22364
all 22365
= 7 168
imp 22367 89
all 22368
imp 22369 89
+ 1403 5
= 22371 0
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
imp 22370 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
ind 540
+ 58 0
= 22383 0
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
imp 466 22388
imp 22389 89
spec 22379 0 2451
mp 466 2451 20750
* 193 0
+ 22393 0
= 22394 0
spec 22385 0 2451
* 6 0
+ 22397 0
= 22398 1
mul0 193
law 22400
add0 22393
law 22402
subst 22399 22393 0 22401 22403
mp 22395 22396 22404
intro 22405
mp 22387 22392 22406
intro 22407
mp 22390 22391 22408
intro 22409
mp 22381 22382 22410
+ 789 5
= 22412 380
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
imp 7955 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
mp 534 2451 2451
intro 22423
intro 22424
mp 536 2451 22425
intro 22426
dne 22427
+ 9461 5
= 22429 342
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 19956 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
= 6 380
imp 22440 89
= 7131 342
imp 22442 89
all 22443
imp 22444 89
+ 789 168
= 22446 380
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22445 22451
imp 22452 89
spec 22437 6 2451
imp 20779 89
imp 22455 7201
imp 13896 22456
spec 210 6 2451
spec 22457 380 22458
mp 16337 22459 2451
mp 22441 22460 2451
mp 22445 2451 22461
+ 529 6
= 22463 168
spec 22448 1 2451
+ 786 168
= 22466 1
s 530
s 17178
= 22469 193
refl 22468
law 22471
subst 22470 530 17 2451 22472
addS 529 5
law 22474
subst 22467 22468 168 22473 22475
mp 22464 22465 22476
intro 22477
mp 22450 22462 22478
intro 22479
mp 22453 22454 22480
intro 22481
mp 22439 2451 22482
intro 22483
+ 789 0
= 22485 380
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
imp 9325 22490
imp 22491 89
spec 22437 0 2451
spec 466 112 2451
mp 9325 2451 22494
* 380 193
+ 22496 0
= 22497 168
spec 22487 193 2451
+ 17581 0
= 22500 1
+ 529 380
= 17426 1
+ 64 1
+ 64 168
= 22504 22505
= 1 342
= 1 168
refl 6
law 22509
subst 22508 6 380 2451 22510
refl 380
law 22512
subst 22507 380 6 22511 22513
+ 58 6
refl 22515
law 22516
subst 22506 6 380 22514 22517
subst 22503 22463 168 22476 22518
mulS 380 1
law 22520
add0 22496
law 22522
subst 22501 22496 22502 22521 22523
subst 22501 22502 168 22519 22524
mp 22498 22499 22525
intro 22526
mp 22489 22495 22527
intro 22528
mp 22492 22493 22529
intro 22530
mp 22439 2451 22531
intro 22532
mp 22441 22484 22533
intro 22534
dne 22535
mp 22439 2451 22536
intro 22537
gen 22538
mp 533 22428 22539
intro 22540
dne 22541
intro 22542
mp 536 2451 17317
intro 22544
dne 22545
mp 528 22543 22546
mp 22422 2451 22547
intro 22548
gen 22549
mp 539 2451 22550
intro 22551
dne 22552
intro 22553
gen 22554
mp 22366 22411 22555
gen 22556
mp 542 22354 22557
intro 22558
imp 7206 510
imp 235 22560
all 22561
imp 22562 514
imp 22563 89
imp 22564 89
imp 235 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 522 22570
all 22571
imp 6579 510
imp 235 22573
all 22574
imp 22575 200
imp 22576 89
imp 22577 89
imp 235 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
ind 522
= 59 168
imp 22585 89
all 22586
imp 22587 89
imp 6579 22588
imp 235 22589
all 22590
imp 102 89
imp 22591 22592
imp 22593 89
imp 22594 89
imp 466 22595
imp 22596 89
spec 22581 193 2451
= 231 0
imp 22599 89
all 22600
imp 22601 89
spec 181 0 2451
imp 108 235
imp 471 22604
all 22605
spec 125 51 2451
spec 22606 1 22607
spec 22605 0 22608
mp 235 22609 2451
mp 6579 22610 2451
mp 22602 22603 22611
intro 22612
dne 22613
intro 22614
intro 22615
gen 22616
mp 22591 2451 22617
mp 102 22618 16971
intro 22619
mp 22594 22392 22620
intro 22621
mp 22597 22598 22622
intro 22623
mp 22583 22584 22624
= 8 342
imp 22626 89
all 22627
imp 22628 89
imp 22629 510
imp 235 22630
all 22631
imp 853 89
imp 22632 22633
imp 22634 89
imp 22635 89
imp 235 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
* 5 168
= 231 22642
imp 22643 89
all 22644
imp 22645 89
* 17 380
= 59 22647
imp 22648 89
all 22649
imp 22650 89
imp 7206 22651
imp 235 22652
all 22653
= 113 22642
imp 22655 89
all 22656
imp 22657 89
imp 22658 89
imp 22654 22659
imp 22660 89
imp 22661 89
imp 22646 22662
imp 22663 89
spec 22639 2801 2451
= 231 168
imp 22666 89
all 22667
imp 22668 89
spec 478 1 2451
spec 477 6 22670
mp 235 22671 2451
spec 466 5 2451
mp 22669 22672 22673
mp 22646 2451 22674
imp 22508 89
= 70 112
imp 22677 89
all 22678
imp 22679 89
= 70 148
imp 22681 89
all 22682
imp 22683 89
imp 22680 22684
spec 491 1 2451
spec 490 5 22686
spec 22685 168 22687
imp 587 639
imp 235 22689
spec 22690 1 2451
mp 235 22691 2451
spec 493 17 20078
spec 209 168 17669
mp 7206 22694 2451
mp 22676 22695 2451
mp 528 22693 22696
mp 506 22692 22697
mp 510 22688 22698
mp 22651 2451 22699
intro 22700
= 64 22642
spec 22649 5 2451
= 3365 22647
subst 6648 1 168 2451 6650
* 1 380
= 529 22706
spec 66 168 2451
spec 22707 5 22708
subst 22704 168 1 22705 22709
mp 22702 22703 22710
intro 22711
mp 22651 2451 22712
intro 22713
mp 22676 22701 22714
intro 22715
dne 22716
intro 22717
intro 22718
gen 22719
mp 22654 2451 22720
= 8 22642
imp 22722 89
all 22723
imp 22724 89
spec 16130 1 16131
spec 17824 2801 22726
mp 121 22727 2451
spec 501 1 2451
spec 500 6 22729
mp 22669 22730 22673
mp 22725 22728 22731
mp 22658 22721 22732
intro 22733
mp 22661 22675 22734
intro 22735
mp 22664 22665 22736
intro 22737
intro 22738
mp 121 2451 2451
intro 22740
intro 22741
mp 515 2451 22742
intro 22743
dne 22744
mp 121 22739 22745
intro 22746
mp 513 2451 2451
intro 22748
intro 22749
mp 515 2451 22750
intro 22751
dne 22752
mp 513 22747 22753
intro 22754
mp 516 2451 2451
intro 22756
intro 22757
mp 518 2451 22758
intro 22759
dne 22760
mp 516 22755 22761
intro 22762
mp 518 2451 16298
intro 22764
dne 22765
mp 235 22763 22766
intro 22767
mp 519 22768 2451
mp 22641 2451 22769
intro 22770
gen 22771
mp 521 2451 22772
intro 22773
dne 22774
intro 22775
gen 22776
mp 22572 22625 22777
gen 22778
mp 524 22559 22779
intro 22780
+ 18338 1
= 22782 69
imp 22783 89
all 22784
imp 22785 89
= 25 18338
imp 22787 89
all 22788
imp 22789 89
= 113 19103
imp 22791 89
all 22792
imp 22793 89
+ 19103 1
= 22795 5
imp 22796 89
all 22797
imp 22798 89
imp 22799 121
imp 22794 22800
spec 17825 8384 17826
spec 22801 59 22802
= 5 8384
spec 17676 8384 17677
= 1 18338
refl 8384
law 22807
subst 22806 8384 5 18356 22808
mp 22804 22805 22809
mp 22790 22803 22810
= 22795 148
imp 22812 89
all 22813
imp 22814 89
imp 235 22815
imp 7717 22816
= 147 19114
imp 22818 89
all 22819
imp 22820 89
imp 108 22821
imp 7773 22822
all 22823
= 3677 112
imp 22825 89
all 22826
imp 22827 89
+ 8485 1
= 22829 148
imp 22830 89
all 22831
imp 22832 89
imp 108 22833
imp 22828 22834
all 22835
all 22836
spec 157 5 2451
spec 22837 5 22838
spec 22824 51 22839
spec 22817 1 22840
mp 8129 22841 16331
mp 235 22842 2451
mp 22786 22811 22843
intro 22844
gen 22845
gen 22846
mp 502 22781 22847
intro 22848
= 2333 2458
imp 22850 89
all 22851
imp 22852 89
= 4298 18
imp 22854 89
all 22855
imp 22856 89
imp 22857 17822
all 22858
spec 166 5 2451
spec 22859 1 22860
spec 164 51 22861
= 169 2458
imp 22863 89
all 22864
imp 22865 89
= 2333 168
imp 22867 89
all 22868
imp 22869 89
= 2210 380
imp 22871 89
all 22872
imp 22873 89
= 2210 5
imp 22875 89
all 22876
imp 22877 89
imp 13896 22878
imp 22874 22879
= 2999 17
imp 22881 89
all 22882
imp 22883 89
imp 108 4233
imp 22884 22885
all 22886
spec 125 2458 2451
spec 22887 6 22888
spec 22880 2608 22889
= 2458 6
imp 20782 22878
spec 110 2458 2451
spec 22892 6 22893
subst 22508 6 2681 20793 22510
subst 20782 2681 6 22895 20780
mp 22891 22894 22896
mp 22870 22890 22897
= 7 2458
imp 22899 89
all 22900
imp 22901 89
= 381 168
imp 22903 89
all 22904
imp 22905 89
imp 186 13896
imp 22906 22907
spec 13901 193 13902
spec 22908 2608 22909
mp 173 22910 2451
= 193 2608
imp 2610 186
spec 110 193 2451
spec 22913 2608 22914
mp 22912 22915 2633
mp 22902 22911 22916
mp 22866 22898 22917
mp 22853 22862 22918
intro 22919
gen 22920
gen 22921
mp 495 22849 22922
intro 22923
= 11715 572
imp 22925 89
all 22926
imp 22927 89
* 112 64
= 22929 69
spec 22926 64 2451
* 127 5523
= 22932 1
* 480 5
* 19114 17
= 22935 3365
refl 22934
law 22937
subst 22936 480 17 2451 22938
= 1 22935
spec 11700 1 11701
spec 19149 5 22941
subst 22940 22934 22929 22942 22938
subst 22933 22934 69 22939 22943
mp 22930 22931 22944
intro 22945
mp 22928 2451 22946
intro 22947
gen 22948
mp 483 2451 22949
intro 22950
dne 22951
intro 22952
gen 22953
gen 22954
gen 22955
mp 492 22924 22956
intro 22957
+ 2717 1
= 22959 69
imp 22960 89
all 22961
imp 22962 89
= 231 2717
imp 22964 89
all 22965
imp 22966 89
= 22959 5
imp 22968 89
all 22969
imp 22970 89
imp 22971 235
imp 22967 22972
spec 22606 2717 22607
spec 22973 59 22974
= 51 2717
= 51 1
imp 22977 235
spec 110 51 2451
spec 22978 2717 22979
= 1 2717
refl 2717
law 22982
subst 22981 2717 51 2730 22983
mp 22976 22980 22984
mp 22967 22975 22985
= 22959 148
imp 22987 89
all 22988
imp 22989 89
imp 235 22990
imp 716 22991
= 17882 19114
imp 22993 89
all 22994
imp 22995 89
imp 108 22996
imp 583 22997
all 22998
spec 17897 5 17898
spec 22999 51 23000
spec 22992 1 23001
mp 471 23002 2451
mp 235 23003 2451
mp 22963 22986 23004
intro 23005
intro 23006
gen 23007
gen 23008
mp 479 22958 23009
intro 23010
imp 97 466
spec 175 0 2451
spec 23012 1 23013
mp 97 23014 6612
gen 23015
mp 467 23011 23016
intro 23017
= 51 252
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
imp 250 23023
imp 23024 89
= 51 272
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 270 23030
imp 23031 89
= 51 291
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 289 23037
imp 23038 89
imp 23032 23039
imp 447 23040
all 23041
all 23042
imp 23025 89
imp 23043 23044
imp 23045 89
imp 23046 89
imp 23025 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
spec 460 51 2451
s 2717
= 244 23054
imp 23055 89
all 23056
imp 23057 89
* 1 23054
+ 23059 51
= 51 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23058 23065
imp 23066 89
* 168 51
s 23068
= 7 23069
imp 23070 89
all 23071
imp 23072 89
* 1 23069
+ 23074 5
= 51 23075
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 23073 23080
imp 23081 89
* 283 51
s 23083
= 282 23084
imp 23085 89
all 23086
imp 23087 89
* 1 23084
+ 23089 280
= 51 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 23088 23095
imp 23096 89
imp 23082 23097
imp 447 23098
all 23099
all 23100
imp 23067 89
imp 23101 23102
imp 23103 89
imp 23104 89
imp 23067 23105
imp 23106 89
spec 23050 51 2451
+ 243 0
= 23109 23054
spec 23056 0 2451
= 23109 1
= 1 23054
= 23054 1
= 23054 193
refl 23054
law 23116
subst 23115 2717 51 2730 23117
subst 23114 243 2679 2788 23118
subst 23113 23054 2679 23119 23117
+ 2679 0
add0 2679
law 23122
= 23109 2618
refl 23109
law 23125
subst 23124 243 2679 2788 23126
subst 23112 23121 2679 23123 23127
subst 23112 2679 23054 23120 23128
mp 23110 23111 23129
intro 23130
mp 23058 2451 23131
* 0 23054
+ 23133 51
= 51 23134
spec 23062 0 2451
= 1 23134
= 23134 1
+ 0 51
spec 3 51 2451
= 23134 2608
= 23133 1
* 0 2679
spec 49 2679 2451
= 23133 48
refl 23133
law 23146
subst 23145 23054 2679 23119 23147
subst 23142 23143 0 23144 23148
refl 23134
law 23150
subst 23141 23133 0 23149 23151
subst 23138 23139 51 23140 23152
subst 23137 23134 51 23153 23151
mp 23135 23136 23154
intro 23155
mp 23064 23132 23156
intro 23157
mp 23067 2451 23158
mp 23101 2451 16381
mp 23067 23160 23158
intro 23161
mp 23104 23159 23162
intro 23163
mp 23107 23108 23164
intro 23165
mp 23052 23053 23166
intro 23167
mp 462 23018 23168
intro 23169
intro 6615
mp 239 2451 23171
spec 13901 1 13902
spec 19850 5 23173
mp 186 23174 2451
mp 204 23175 2451
mp 8124 16367 23176
intro 23177
dne 23178
intro 23179
mp 437 23172 23180
intro 23181
intro 23182
gen 23183
gen 23184
mp 443 23170 23185
intro 23186
spec 8418 1 8419
mp 235 23188 2451
mp 6606 23189 6651
intro 23190
mp 192 6663 23191
intro 23192
gen 23193
mp 237 23187 23194
intro 23195
imp 117 89
= 221 220
* 112 193
= 220 23199
imp 23200 7247
imp 1770 23201
= 23199 221
= 112 5
imp 23203 23204
imp 17822 23205
all 23206
spec 226 5 2451
spec 23207 17 23208
spec 23202 1 23209
imp 22633 587
spec 206 17 2451
spec 23211 5 23212
mp 23197 23213 2451
mp 598 23210 23214
* 112 6
= 1 23216
refl 220
law 23218
subst 23217 220 221 2451 23219
mp 23198 23215 23220
subst 2932 5 17 23221 3325
mp 37 2451 23222
intro 23223
= 23199 220
imp 23225 7245
imp 132 23226
* 127 193
= 23228 221
= 127 5
imp 23229 23230
imp 16127 23231
all 23232
spec 226 17 2451
spec 23233 5 23234
spec 23227 1 23235
mp 117 23236 2451
mp 222 23237 2451
mp 37 2451 23238
intro 23239
mp 23197 23224 23240
intro 23241
dne 23242
intro 23243
gen 23244
gen 23245
gen 23246
mp 230 23196 23247
intro 23248
= 2801 0
= 127 128
= 1 8245
refl 4206
law 23253
subst 23252 4206 112 19252 23254
subst 23251 0 1 6651 23255
subst 8472 113 17 2451 23256
intro 23257
= 22504 0
= 11954 0
imp 23260 191
spec 218 64 2451
spec 23261 1 23262
+ 5523 5
= 23264 1
= 1 22642
mulS 1 5
law 23267
refl 2801
law 23269
subst 23266 2801 22504 23268 23270
subst 23265 2801 0 2451 23271
mp 23259 23263 23272
mp 191 23258 23273
intro 23274
+ 23216 2801
+ 23216 0
= 23276 23277
+ 1 22642
= 23279 2618
= 22642 0
imp 23280 23281
+ 1 22647
= 23283 13
= 22647 5
imp 23284 23285
all 23286
spec 46 2801 2451
spec 23287 0 23288
spec 23282 23216 23289
* 127 168
+ 23291 22642
= 23292 1
* 113 6
* 4297 168
= 23295 1
* 17 6
* 112 168
= 23298 1
+ 23291 0
= 1 23300
add0 23216
law 23302
refl 23277
law 23304
subst 23301 23277 23216 23303 23305
= 1 23291
refl 23216
law 23308
subst 23307 23216 23297 2451 23309
subst 23299 23216 23277 23306 23310
* 1 168
= 23295 23312
refl 23294
law 23314
subst 23313 113 17 2451 23315
subst 23296 23297 23277 23311 23316
+ 5834 112
+ 64 23318
+ 1 23319
= 1 23295
* 4199 2681
+ 5 127
* 23323 4196
= 23324 1
+ 1 64
+ 23326 23318
+ 21013 1
+ 5 11954
= 23328 23329
spec 22 64 18285
spec 23330 23318 23331
* 1 2681
* 112 2681
+ 23333 23334
* 5 4196
* 127 4196
+ 23336 23337
= 23338 1
+ 23326 23334
+ 21013 23337
= 23341 23328
= 23337 1
+ 112 5834
spec 18710 5834 18711
+ 19103 148
* 127 51
+ 23347 146
= 23348 1
+ 112 148
+ 127 146
= 23351 128
refl 23350
law 23353
subst 23352 148 5834 19622 23354
= 23348 21306
spec 53 112 2451
refl 23346
law 23358
subst 23356 19103 112 23357 23359
subst 23349 23350 23344 23355 23360
* 127 231
+ 23347 11715
= 23362 23363
spec 21091 51 21092
spec 23364 5 23365
subst 23343 23346 23344 23361 23366
subst 23343 23344 23318 23345 23367
refl 23340
law 23369
subst 23342 23334 23318 23368 23370
+ 1 23337
= 23338 23372
= 23336 1
+ 52 64
+ 8384 5523
+ 1 5523
= 23376 23377
refl 23375
law 23379
subst 23378 52 1 8387 23380
spec 18398 5 18399
subst 23374 23375 23326 23381 23382
refl 23335
law 23384
subst 23373 23333 23326 23383 23385
subst 23339 23340 23327 23371 23386
* 23323 1
+ 59 11715
= 23388 23389
spec 79 112 18409
spec 23390 2681 23391
subst 23325 23335 23327 23387 23392
subst 23325 23327 23320 23332 23393
* 4199 6
* 23323 168
= 23396 23388
refl 23395
law 23398
subst 23397 6 2681 20793 23399
spec 18710 1 18711
subst 23313 113 4199 23401 23315
subst 23296 23395 23322 23400 23402
subst 23296 23322 23320 23394 23403
subst 23321 23294 23320 23404 23315
+ 23318 23326
+ 11248 127
+ 23407 21013
= 23408 1
+ 64 112
+ 1 23410
+ 5834 23411
+ 5523 127
+ 5 23413
+ 11248 23414
= 23415 1
+ 5834 23410
+ 1 23417
+ 11248 23413
+ 5 23419
= 23420 8
+ 11248 11954
+ 5523 20230
= 23422 23423
spec 21198 64 21199
spec 23424 112 23425
refl 23418
law 23427
subst 23421 23417 23319 23426 23428
spec 21198 1 21199
spec 20232 23410 23430
subst 23416 23418 23320 23429 23431
+ 112 23326
+ 5834 23433
+ 127 21013
+ 11248 23435
= 23436 20230
= 23435 1
+ 112 64
+ 1 23439
+ 127 5523
+ 5 23441
= 23442 8
spec 18710 64 18711
refl 23440
law 23445
subst 23443 23439 23410 23444 23446
spec 4283 64 18730
subst 23438 23440 23411 23447 23448
refl 23434
law 23450
subst 23437 23433 23411 23449 23451
+ 23407 1
+ 11248 128
= 23453 23454
+ 11204 5
+ 23456 1
= 23457 21194
all 23458
spec 23 5834 2451
spec 23459 112 23460
spec 23455 23326 23461
subst 23409 23434 23412 23452 23462
subst 23409 23412 23320 23432 23463
+ 23318 2801
+ 23407 22642
= 23466 23453
= 22642 1
= 22642 59
subst 23469 6 2681 20793 23270
subst 23468 23333 23326 23383 23470
refl 23465
law 23472
subst 23467 2801 23326 23471 23473
= 23292 23279
= 23291 1
= 23291 11715
subst 23477 6 2681 20793 23309
subst 23476 23334 23318 23368 23478
refl 23276
law 23480
subst 23475 23216 23318 23479 23481
subst 23293 23465 23406 23474 23482
subst 23293 23406 23320 23464 23483
subst 23293 23320 23294 23405 23484
subst 23293 23294 23277 23317 23485
mp 23278 23290 23486
mp 23250 23275 23487
mp 7245 2451 23488
intro 23489
gen 23490
mp 116 2451 23491
intro 23492
dne 23493
intro 23494
intro 23495
gen 23496
gen 23497
gen 23498
mp 227 23249 23499
intro 23500
+ 5 193
= 23502 0
= 193 0
imp 23503 23504
imp 217 23505
all 23506
= 2618 0
imp 23508 238
ind 217
mp 23509 23510 23171
= 9 0
nz 8
law 23513
s 18
= 23515 1
+ 17 6
= 1 23517
addS 5 1
law 23519
refl 23502
law 23521
subst 23518 23502 9 23520 23522
subst 23516 23502 0 2451 23523
mp 23512 23514 23524
intro 23525
dne 23526
intro 23527
intro 23528
gen 23529
mp 23507 23511 23530
gen 23531
mp 219 23501 23532
intro 23533
spec 15294 1 15295
mp 108 23535 2451
mp 187 23536 2451
mp 186 23174 23537
mp 204 23538 2451
mp 8124 16367 23539
intro 23540
dne 23541
intro 23542
intro 23543
gen 23544
gen 23545
mp 215 23534 23546
intro 23547
spec 1763 1 2451
= 4495 1
= 1 133
refl 135
law 23552
subst 23551 135 17 2451 23553
subst 2668 17 135 23554 2670
= 4495 128
+ 51 4199
+ 112 193
+ 127 6
= 1 23559
= 23559 1
+ 127 2681
= 23562 1
+ 51 4297
= 23564 231
refl 4279
law 23566
subst 23565 113 4199 23401 23567
+ 127 231
+ 51 128
= 23569 23570
spec 18722 51 18723
spec 23571 1 23572
subst 23563 4279 23557 23568 23573
= 23559 128
refl 23558
law 23576
subst 23575 193 231 2632 23577
subst 23561 4278 23557 23574 23578
subst 23560 23558 23557 23579 23577
+ 18471 5
= 23581 1
+ 18471 1
= 23583 23570
spec 2703 112 2704
spec 23584 1 23585
subst 23582 4279 23557 23568 23586
= 4495 13
refl 381
law 23589
subst 23588 380 4392 19262 23590
subst 23550 4405 23557 23587 23591
subst 23550 23557 23558 23580 23592
subst 23556 193 5 21516 23593
subst 23550 135 17 23555 23594
mp 1728 23549 23595
intro 23596
mp 1765 2451 23597
intro 23598
gen 23599
mp 196 6664 23600
intro 23601
dne 23602
mp 1731 2451 23603
intro 23604
= 112 113
= 1 4206
refl 4204
law 23608
subst 23607 4204 17 4210 23609
subst 23606 0 1 6651 23610
subst 2609 25 5 2451 23611
mp 37 2451 23612
intro 23613
dne 23614
mp 1731 2451 23615
intro 23616
mp 192 23605 23617
intro 23618
dne 23619
mp 1731 2451 23620
intro 23621
gen 23622
mp 107 2451 23623
intro 23624
dne 23625
intro 23626
intro 23627
gen 23628
gen 23629
mp 211 23548 23630
intro 23631
imp 1314 7140
all 23633
imp 206 23634
all 23635
imp 97 89
imp 23637 6579
all 23638
ind 206
mp 97 2451 6612
intro 23641
dne 23642
intro 23643
gen 23644
mp 23639 23640 23645
spec 175 1 2451
spec 174 17 23647
spec 23211 1 2451
= 343 6
imp 23650 89
all 23651
imp 23652 89
imp 853 23653
spec 175 17 2451
spec 23654 1 23655
mp 121 23656 2451
subst 7253 193 5 21516 23657
mp 1731 2451 23658
intro 23659
mp 514 23649 23660
mp 506 23648 23661
subst 22629 193 5 21516 23662
mp 6468 2451 23663
intro 23664
gen 23665
mp 196 6664 23666
intro 23667
dne 23668
mp 7140 2451 23669
intro 23670
spec 97 6 2451
subst 7206 0 1 6651 23672
mp 7140 2451 23673
intro 23674
mp 192 23671 23675
intro 23676
dne 23677
intro 23678
gen 23679
intro 23680
gen 23681
mp 23636 23646 23682
mp 207 23632 23683
intro 23684
imp 23504 89
= 6 193
imp 23687 89
all 23688
imp 23689 89
imp 23686 23690
imp 198 23691
all 23692
imp 238 89
= 0 193
imp 23695 89
all 23696
imp 23697 89
imp 23694 23698
ind 198
mp 238 2451 6615
intro 23701
dne 23702
intro 23703
mp 23699 23700 23704
= 193 193
spec 23688 1 2451
refl 193
law 23708
mp 23706 23707 23709
intro 23710
intro 23711
intro 23712
gen 23713
mp 23693 23705 23714
mp 199 23685 23715
intro 23716
spec 110 1 2451
spec 109 5 23718
subst 2932 5 1 2451 3325
mp 6648 23719 23720
mp 204 23175 23721
mp 8124 16367 23722
intro 23723
intro 23724
gen 23725
gen 23726
mp 190 23717 23727
intro 23728
nz 1
law 23730
= 23502 2620
+ 1 6
= 23733 2618
= 6 0
imp 23734 23735
+ 1 168
= 23737 13
= 168 5
imp 23738 23739
all 23740
spec 46 193 2451
spec 23741 0 23742
spec 23736 5 23743
= 23517 1
= 1 4204
refl 2620
law 23747
subst 23746 2620 5 8379 23748
subst 20764 5 2620 23749 2451
+ 17 2681
= 23751 1
+ 17 231
= 23753 20773
spec 18565 51 18566
spec 23754 1 23755
subst 23752 2693 20761 20771 23756
= 23517 25
subst 23758 193 231 2632 23522
subst 23745 2692 20761 23757 23759
subst 23745 20761 7 20798 23760
subst 23745 7 2620 23750 23761
mp 23732 23744 23762
mp 23504 23731 23763
mp 89 2451 23764
intro 23765
gen 23766
mp 179 2451 23767
intro 23768
dne 23769
intro 23770
gen 23771
mp 182 23729 23772
intro 23773
spec 22904 1 2451
+ 380 5
= 23776 193
= 1 135
refl 25
law 23779
subst 23778 25 5 2451 23780
subst 2932 5 25 23781 3325
= 23776 1
+ 51 42
s 25
s 135
= 1 23786
= 23786 1
+ 42 51
+ 5 112
+ 23790 51
= 23791 1
+ 1 4196
spec 2694 17 2696
+ 1 2324
+ 5 2201
= 23796 8
refl 23795
law 23798
subst 23797 2324 4196 4202 23799
+ 23790 1
= 23801 18563
spec 22 17 18285
spec 23802 51 23803
subst 23792 23795 23793 23800 23804
subst 23792 23793 23784 23794 23805
s 42
= 1 23791
+ 42 0
s 23809
+ 23790 0
s 23811
= 23812 193
add0 42
law 23814
refl 23810
law 23816
subst 23813 23809 42 23815 23817
addS 42 0
law 23819
subst 23792 23810 23807 23818 23820
refl 23789
law 23822
subst 23808 23789 23807 23821 23823
= 23786 193
spec 4200 1 4201
refl 23785
law 23827
subst 23825 25 42 23826 23828
subst 23788 23807 23789 23824 23829
subst 23788 23789 23784 23806 23830
subst 23787 23785 23784 23831 23828
+ 4392 5
= 23833 1
+ 51 135
= 23835 231
refl 20773
law 23837
subst 23836 25 42 23826 23838
spec 4406 1 4407
subst 23834 20773 23784 23839 23840
= 23776 13
refl 169
law 23843
subst 23842 168 4196 4220 23844
subst 23783 20772 23784 23841 23845
subst 23783 23784 23785 23832 23846
subst 23777 25 5 23782 23847
mp 170 23775 23848
intro 23849
mp 22906 2451 23850
intro 23851
gen 23852
mp 107 2451 23853
intro 23854
dne 23855
intro 23856
gen 23857
gen 23858
mp 176 23774 23859
intro 23860
spec 130 1 2451
+ 113 5
= 23863 18
= 4298 113
= 4297 112
imp 23865 23866
= 15833 8
= 15832 5
imp 23868 23869
all 23870
spec 40 113 2451
spec 23871 17 23872
spec 23867 5 23873
+ 4297 17
= 23875 1
+ 1 23790
+ 133 5
= 1 23878
= 23878 1
+ 17 127
+ 23881 5
= 23882 1
+ 5 4199
spec 32 112 18581
+ 17 4297
= 23886 25
refl 18563
law 23888
subst 23887 113 4199 23401 23889
+ 23881 1
+ 17 128
= 23891 23892
spec 18244 112 18245
spec 23893 1 23894
subst 23883 18563 23884 23890 23895
subst 23883 23884 23877 23885 23896
= 23878 13
spec 18710 5 18711
refl 159
law 23900
subst 23898 135 23790 23899 23901
subst 23880 23801 23877 23897 23902
subst 23879 159 23877 23903 23901
+ 4199 5
+ 23323 17
= 23906 1
+ 1 135
+ 5 133
= 23909 8
refl 23908
law 23911
subst 23910 135 23790 23899 23912
+ 23323 1
= 23914 4282
spec 22 112 18285
spec 23915 5 23916
subst 23907 23908 23877 23913 23917
= 23875 42
refl 23863
law 23920
subst 23919 113 4199 23401 23921
subst 23876 23905 23877 23918 23922
subst 23876 23877 159 23904 23923
subst 23876 159 18 2451 23924
mp 23864 23874 23925
mp 114 23862 23926
intro 23927
mp 132 2451 23928
intro 23929
gen 23930
mp 162 2451 23931
intro 23932
dne 23933
intro 23934
gen 23935
gen 23936
gen 23937
mp 167 23861 23938
intro 23939
+ 11704 1
= 23941 146
imp 23942 89
all 23943
imp 23944 89
+ 11706 1
= 23946 11704
imp 23947 89
all 23948
imp 23949 89
+ 5834 11715
+ 11704 23951
= 23952 146
spec 23948 23951 2451
+ 11248 64
+ 11706 23955
= 23956 4374
= 1 18142
refl 698
law 23959
subst 23958 698 127 2451 23960
subst 13219 127 698 23961 13358
* 18142 5
+ 11248 23963
+ 11706 23964
* 18142 1
= 23965 23966
= 1 4297
refl 113
law 23969
subst 23968 113 17 2451 23970
subst 2668 17 113 23971 2670
= 23965 1
+ 5834 11204
+ 11744 23974
+ 64 23975
* 698 113
* 18142 4297
= 1 23978
= 23978 1
+ 5 241
* 23981 4199
+ 17 382
* 23983 23323
= 23984 1
+ 64 5834
+ 11744 11204
+ 23986 23987
+ 5523 11248
+ 9150 11221
+ 23989 23990
= 23991 1
+ 5834 23987
+ 64 23993
+ 11248 23990
+ 5523 23995
= 23996 11954
+ 11248 18216
+ 9150 20230
= 23998 23999
spec 21198 11744 21199
spec 24000 11204 24001
refl 23994
law 24003
subst 23997 23993 23975 24002 24004
+ 23989 1
= 24006 23423
spec 12860 5834 12861
spec 24007 23987 24008
subst 23992 23994 23976 24005 24009
* 5 4199
* 241 4199
+ 24011 24012
* 17 23323
* 382 23323
+ 24014 24015
= 24016 1
+ 23986 24012
+ 23989 24015
= 24019 24006
= 24015 1
+ 11751 11704
+ 9158 11706
= 24023 1
+ 11744 11704
+ 9150 11706
= 24026 18216
refl 24025
law 24028
subst 24027 11704 11204 11709 24029
+ 1 11706
= 24023 24031
refl 24022
law 24033
subst 24032 11751 11744 11756 24034
subst 24024 24025 23987 24030 24035
* 382 8
+ 9158 8464
= 24037 24038
spec 11830 1 11831
spec 24039 112 24040
subst 24021 24022 23987 24036 24041
refl 24018
law 24043
subst 24020 24012 23987 24042 24044
+ 1 24015
= 24016 24046
= 24014 1
+ 59 5834
+ 69 11248
= 24050 21035
refl 24049
law 24052
subst 24051 59 64 5849 24053
spec 72 112 12383
subst 24048 24049 23986 24054 24055
refl 24013
law 24057
subst 24047 24011 23986 24056 24058
subst 24017 24018 23988 24045 24059
* 23983 1
+ 70 8464
= 24061 24062
spec 11998 241 11999
spec 24063 4199 24064
subst 23985 24013 23988 24060 24065
subst 23985 23988 23976 24010 24066
* 23981 113
* 23983 4297
= 24069 24061
refl 24068
law 24071
subst 24070 113 4199 23401 24072
* 1 4297
= 23978 24074
spec 5512 5 5513
refl 23977
law 24077
subst 24075 698 23981 24076 24078
subst 23980 24068 23982 24073 24079
subst 23980 23982 23976 24067 24080
subst 23979 23977 23976 24081 24078
+ 11744 5834
+ 64 24083
+ 11204 24084
+ 9150 11248
+ 5523 24086
+ 11221 24087
= 24088 1
+ 11204 24083
+ 64 24090
+ 11221 24086
+ 5523 24092
= 24093 11954
= 24092 1
+ 11204 5834
+ 11744 24096
+ 11221 11248
+ 9150 24098
= 24099 18216
+ 11221 1
+ 1 11221
= 24101 24102
spec 15 11204 2451
spec 24103 5834 24104
refl 24097
law 24106
subst 24100 24096 23974 24105 24107
+ 11221 18216
+ 9150 24101
= 24109 24110
+ 11242 8
+ 11242 1
+ 5 24113
= 24112 24114
all 24115
spec 34 11204 2451
spec 24116 11744 24117
spec 24111 5834 24118
subst 24095 24097 23975 24108 24119
refl 24091
law 24121
subst 24094 24090 23975 24120 24122
+ 11221 11954
+ 5523 24101
= 24124 24125
spec 24116 64 24117
spec 24126 24083 24127
subst 24089 24091 23976 24123 24128
* 698 1
+ 5834 24130
+ 11204 24131
+ 11221 23964
= 24133 24101
= 23964 1
+ 64 11744
+ 5834 24136
+ 5523 9150
+ 11248 24138
= 24139 1
+ 5834 11744
+ 64 24141
+ 11248 9150
+ 5523 24143
= 24144 11954
spec 21036 11744 21037
refl 24142
law 24147
subst 24145 24141 24083 24146 24148
spec 23424 11744 23425
subst 24140 24142 24084 24149 24150
= 23964 20230
= 23963 1
* 23981 1
* 23983 5
= 24155 1
+ 59 11751
+ 69 9158
= 24158 1
+ 64 11751
+ 5523 9158
= 24161 11954
refl 24160
law 24163
subst 24162 11751 11744 11756 24164
= 24158 12397
refl 24157
law 24167
subst 24166 59 64 5849 24168
subst 24159 24160 24136 24165 24169
spec 24063 1 24064
subst 24156 24157 24136 24170 24171
= 23963 64
refl 24130
law 24174
subst 24173 698 23981 24076 24175
subst 24153 24154 24136 24172 24176
refl 24131
law 24178
subst 24152 24130 24136 24177 24179
subst 24135 24137 24084 24151 24180
refl 24132
law 24182
subst 24134 24131 24084 24181 24183
+ 1 23964
= 23965 24185
+ 11704 24131
refl 24187
law 24188
subst 24186 11704 11204 11709 24189
subst 23973 24132 24085 24184 24190
subst 23973 24085 23976 24129 24191
subst 23973 23976 23977 24082 24192
subst 23967 113 17 23972 24193
subst 23957 698 127 23962 24194
mp 23953 23954 24195
intro 24196
mp 23950 2451 24197
intro 24198
gen 24199
mp 116 2451 24200
intro 24201
dne 24202
mp 23945 2451 24203
intro 24204
gen 24205
mp 131 2451 24206
intro 24207
dne 24208
intro 24209
intro 24210
gen 24211
gen 24212
gen 24213
gen 24214
mp 158 23940 24215
intro 24216
+ 1033 1
= 24218 133
imp 24219 89
all 24220
imp 24221 89
+ 6230 1
= 24223 1033
imp 24224 89
all 24225
imp 24226 89
+ 1033 8
= 24228 133
spec 24225 8 2451
+ 6230 18
= 24231 4199
+ 18142 1
= 24231 24233
= 24231 1
+ 112 241
+ 5 24236
+ 1 24237
+ 698 113
+ 18142 4297
= 1 24240
= 24240 1
+ 23981 4199
+ 23983 23323
= 24244 1
+ 1 24236
+ 5 24246
spec 32 24236 18581
+ 241 4199
+ 5 24249
+ 382 23323
+ 17 24251
= 24252 25
= 24251 1
+ 1 1033
+ 5 6230
= 24256 8
spec 5512 112 5513
refl 24255
law 24259
subst 24257 1033 24236 24258 24260
+ 382 8
+ 5 1104
= 24262 24263
spec 10308 1 10309
spec 24264 112 24265
subst 24254 24255 24246 24261 24266
refl 24250
law 24268
subst 24253 24249 24246 24267 24269
+ 23983 1
+ 17 1104
= 24271 24272
spec 18244 241 18245
spec 24273 4199 24274
subst 24245 24250 24247 24270 24275
subst 24245 24247 24238 24248 24276
+ 23981 113
+ 23983 4297
= 24279 24271
refl 24278
law 24281
subst 24280 113 4199 23401 24282
+ 1 4297
= 24240 24284
refl 24239
law 24286
subst 24285 698 23981 24076 24287
subst 24242 24278 24243 24283 24288
subst 24242 24243 24238 24277 24289
subst 24241 24239 24238 24290 24287
+ 24236 13
+ 127 382
+ 24293 18294
= 24294 1
+ 1 23981
+ 112 24296
+ 5 23983
+ 127 24298
= 24299 1
+ 112 23981
+ 1 24301
+ 127 23983
+ 5 24303
= 24304 8
+ 127 25
= 24306 23892
spec 18722 5 18723
spec 24307 241 24308
refl 24302
law 24310
subst 24305 24301 24237 24309 24311
spec 4283 23981 18730
subst 24300 24302 24238 24312 24313
+ 241 13
+ 112 24315
+ 382 18294
+ 127 24317
= 24318 128
= 24317 1
+ 1 698
+ 5 18142
= 24322 8
refl 24321
law 24324
subst 24323 698 23981 24076 24325
spec 24264 5 24265
subst 24320 24321 24296 24326 24327
refl 24316
law 24329
subst 24319 24315 24296 24328 24330
+ 24293 1
+ 127 1104
= 24332 24333
+ 698 1
= 24335 18719
all 24336
spec 23 112 2451
spec 24337 241 24338
spec 24334 13 24339
subst 24295 24316 24297 24331 24340
subst 24295 24297 24238 24314 24341
+ 24236 8
+ 24293 18
= 24344 24332
refl 24343
law 24346
subst 24345 8 13 18523 24347
+ 1 18
= 24231 24349
refl 24228
law 24351
subst 24350 1033 24236 24258 24352
subst 24235 24343 24292 24348 24353
subst 24235 24292 24238 24342 24354
subst 24235 24238 24239 24291 24355
subst 24234 113 17 23972 24356
subst 24232 698 127 23962 24357
mp 24229 24230 24358
intro 24359
mp 24227 2451 24360
intro 24361
gen 24362
mp 116 2451 24363
intro 24364
dne 24365
mp 24222 2451 24366
intro 24367
gen 24368
mp 131 2451 24369
intro 24370
dne 24371
intro 24372
intro 24373
gen 24374
gen 24375
gen 24376
gen 24377
mp 145 24217 24378
intro 24379
= 4281 17
spec 22826 8 2451
+ 241 18
= 24383 1
= 24383 13
= 1 15832
subst 24386 4297 112 2451 15961
subst 6942 112 4297 24387 6944
+ 1 23323
+ 15832 5
= 1 24390
= 24390 1
+ 16134 5
= 24393 1
+ 5 13334
spec 32 127 18581
+ 17 698
= 24397 25
spec 12840 1 12841
refl 4282
law 24400
subst 24398 128 13334 24399 24401
+ 16134 1
+ 17 3677
= 24403 24404
spec 18244 127 18245
spec 24405 1 24406
subst 24394 4282 24395 24402 24407
subst 24394 24395 24389 24396 24408
= 24390 13
spec 12840 5 12841
refl 4298
law 24412
subst 24410 4297 23323 24411 24413
subst 24392 23914 24389 24409 24414
subst 24391 4298 24389 24415 24413
+ 127 13
+ 241 18294
= 24418 1
+ 5 15832
= 24420 8
refl 24284
law 24422
subst 24421 4297 23323 24411 24423
all 24264
spec 34 127 2451
spec 24425 1 24426
spec 18721 5 24427
subst 24419 24284 24389 24424 24428
= 24383 3677
refl 4281
law 24431
subst 24430 8 13 18523 24432
subst 24384 24417 24389 24429 24433
subst 24384 24389 4298 24416 24434
subst 24385 4297 112 24388 24435
subst 24384 113 17 23972 24436
mp 24381 24382 24437
intro 24438
mp 22828 2451 24439
intro 24440
gen 24441
mp 116 2451 24442
intro 24443
dne 24444
mp 17822 2451 24445
intro 24446
gen 24447
mp 116 2451 24448
intro 24449
dne 24450
intro 24451
intro 24452
gen 24453
gen 24454
gen 24455
mp 126 24380 24456
intro 24457
= 2620 1
spec 106 0 2451
= 4204 1
subst 24461 5 1 2451 8379
mp 24459 24460 24462
intro 24463
intro 24464
gen 24465
gen 24466
mp 111 24458 24467
intro 24468
= 2608 193
spec 100 51 2451
= 1 6
subst 24472 193 231 2632 23709
subst 2617 231 193 24473 2613
mp 24470 24471 24474
intro 24475
gen 24476
mp 103 24469 24477
intro 24478
spec 95 1 2451
spec 3 1 2451
mp 3 24480 24481
intro 24482
gen 24483
mp 98 24479 24484
intro 24485
= 2618 1
spec 90 0 2451
mp 24487 24488 2624
intro 24489
gen 24490
mp 93 24486 24491
intro 24492
* 69 193
* 17 221
= 24494 24495
imp 84 24496
all 24497
* 1 0
* 5 24499
= 411 24500
ind 84
* 69 0
= 24503 1
* 5 0
* 17 0
= 24506 70
= 1 24505
mul0 1
law 24509
refl 24499
law 24511
subst 24508 24499 0 24510 24512
refl 24505
law 24514
subst 24507 0 24499 24513 24515
= 1 24506
mul0 5
law 24518
subst 24517 24505 0 24519 24515
subst 6606 24505 24500 24516 24520
mul0 59
law 24522
subst 24504 0 24500 24521 24523
mp 24501 24502 24524
* 572 6
= 24526 1
+ 82 69
* 572 5
+ 24529 572
= 24530 1
+ 83 69
+ 21439 572
= 24533 1
+ 59 5
* 17 24535
+ 69 17
* 112 24537
= 24538 480
= 1 23297
mulS 5 1
law 24541
refl 221
law 24543
subst 24540 221 24535 24542 24544
refl 24536
law 24546
subst 24539 24535 221 24545 24547
= 1 24538
+ 69 1
* 112 24550
+ 21439 480
= 24551 24552
spec 19117 59 19118
spec 24553 5 24554
subst 24549 24536 24532 24555 24547
subst 24534 24536 24495 24548 24556
= 24530 20570
refl 24528
law 24559
subst 24558 82 83 2451 24560
subst 24531 24532 24495 24557 24561
mulS 69 1
law 24563
subst 24527 24528 24495 24562 24564
intro 24565
gen 24566
mp 24498 24525 24567
gen 24568
gen 24569
mp 87 24493 24570
intro 24571
* 9397 5
= 24573 1
* 1 18
* 5 9397
= 24576 1
+ 3365 64
+ 5834 5523
= 24579 1
+ 70 64
+ 148 5523
+ 148 1
= 24582 24583
spec 66 1 2451
spec 65 5 24585
refl 24581
law 24587
subst 24584 64 59 24586 24588
= 24579 23377
spec 65 17 24585
refl 24578
law 24592
subst 24590 3365 70 24591 24593
subst 24580 24581 77 24589 24594
* 5 113
+ 5834 59
= 24596 24597
spec 73 17 18384
spec 24598 5 24599
subst 24577 24578 77 24595 24600
* 9397 1
* 1 9397
= 24602 24603
spec 66 18 2451
spec 24604 1 24605
subst 24574 24575 77 24601 24606
gen 24607
gen 24608
gen 24609
mp 81 24572 24610
intro 24611
* 17 23502
+ 69 220
= 24613 24614
imp 72 24615
all 24616
* 5 2618
+ 59 24505
= 24618 24619
ind 72
* 17 2620
= 24622 1
= 69 1
+ 59 0
+ 69 0
= 24626 24550
refl 24625
law 24628
subst 24627 0 24505 24520 24629
= 1 24626
add0 59
law 24632
subst 24631 24625 59 24633 24629
subst 24624 24625 24619 24630 24634
= 24622 70
refl 24618
law 24637
subst 24636 2618 1 2624 24638
subst 24623 59 24619 24635 24639
mp 24620 24621 24640
* 112 23517
= 24642 1
* 17 9
* 112 23515
= 24645 1
+ 68 17
* 112 18
+ 24648 112
= 24649 1
+ 71 17
+ 572 148
+ 24652 112
= 24653 1
+ 70 17
+ 69 24655
+ 148 112
+ 572 24657
+ 572 1
= 24658 24659
mulS 17 1
law 24661
subst 23217 220 24655 24662 23219
refl 24656
law 24664
subst 24660 24655 220 24663 24665
+ 24652 1
+ 572 24583
= 24667 24668
+ 13034 5
+ 24670 1
+ 13034 8
= 24671 24672
all 24673
spec 23 69 2451
spec 24674 70 24675
spec 24669 17 24676
subst 24654 24656 24614 24666 24677
= 24649 4199
refl 24647
law 24680
subst 24679 68 71 2451 24681
subst 24650 24651 24614 24678 24682
mulS 17 8
law 24684
subst 24646 24647 24614 24683 24685
= 24642 480
refl 24613
law 24688
subst 24687 23502 9 23520 24689
subst 24643 24644 24614 24686 24690
intro 24691
gen 24692
mp 24617 24641 24693
gen 24694
gen 24695
mp 75 24612 24696
intro 24697
= 221 22270
imp 65 24699
all 24700
= 24499 48
ind 65
= 24505 1
* 0 5
= 1 24705
spec 49 1 2451
refl 48
law 24708
subst 24706 48 0 24707 24709
subst 24704 0 48 24710 24510
mp 24702 24703 24711
= 23297 1
= 24537 1
+ 64 5
= 1 15310
spec 62 1 2451
spec 61 5 24717
refl 22270
law 24719
subst 24716 22270 24715 24718 24720
= 24537 42
refl 24535
law 24723
subst 24722 59 64 2451 24724
subst 24714 24715 22270 24721 24725
subst 24713 24535 22270 24726 24542
intro 24727
gen 24728
mp 24701 24712 24729
gen 24730
mp 67 24698 24731
intro 24732
* 6 193
+ 221 193
= 24734 24735
imp 61 24736
all 24737
+ 24499 0
= 22393 24739
ind 61
= 22397 1
+ 24505 0
= 1 24743
add0 24499
law 24745
refl 24739
law 24747
subst 24744 24739 24499 24746 24748
subst 6606 24499 24739 24749 24513
subst 24742 0 24739 24750 22401
mp 24740 24741 24751
* 168 6
= 24753 1
+ 280 168
= 24755 1
+ 60 6
+ 69 5
+ 24758 168
= 24759 1
+ 60 5
s 24761
+ 24758 17
s 24763
= 24764 1
+ 24535 1
s 24766
+ 24537 5
s 24768
= 24769 1
+ 24535 193
+ 24537 6
= 24772 23733
refl 24771
law 24774
subst 24773 24535 221 24545 24775
= 1 24772
addS 24535 1
law 24778
subst 24777 24771 24767 24779 24775
subst 24770 24771 24735 24776 24780
= 24764 193
+ 24758 1
+ 24550 5
= 24783 24784
+ 668 1
+ 24659 5
= 24786 24787
all 24788
spec 29 59 2451
spec 24789 1 24790
spec 24785 5 24791
refl 24762
law 24793
subst 24782 24761 24766 24792 24794
subst 24765 24767 24735 24781 24795
addS 60 5
law 24797
subst 24760 24762 24735 24796 24798
= 24755 23737
subst 24800 58 60 2451 22517
subst 24756 24757 24735 24799 24801
mulS 6 1
law 24803
subst 24754 22515 24735 24802 24804
intro 24805
gen 24806
mp 24738 24752 24807
gen 24808
mp 63 24733 24809
intro 24810
* 51 193
= 24812 193
imp 56 24813
all 24814
* 51 0
= 24816 0
ind 56
mul0 51
law 24819
mp 24817 24818 24820
* 51 6
= 24822 1
+ 55 51
+ 245 51
= 24825 1
+ 55 0
s 24827
+ 245 0
s 24829
= 24830 1
s 55
= 246 193
refl 24832
law 24834
subst 24833 55 1 2451 24835
= 24830 193
add0 55
law 24838
refl 24828
law 24840
subst 24837 24827 55 24839 24841
subst 24831 24832 193 24836 24842
addS 55 0
law 24844
subst 24826 24828 193 24843 24845
mulS 51 1
law 24847
subst 24823 24824 193 24846 24848
intro 24849
gen 24850
mp 24815 24821 24851
mp 57 24811 24852
intro 24853
= 8384 1
+ 24499 1
+ 24505 5
= 24857 1
= 24857 13
refl 24856
law 24860
subst 24859 24499 0 24510 24861
subst 24858 2 1 24481 24862
mulS 1 0
law 24864
subst 24855 24856 1 24863 24865
gen 24866
mp 54 24854 24867
intro 24868
* 0 193
= 24870 0
imp 49 24871
all 24872
* 0 0
= 24874 0
ind 49
mul0 0
law 24877
mp 24875 24876 24878
* 0 6
= 24880 1
+ 48 0
+ 24705 0
= 24883 1
add0 48
law 24885
subst 24884 48 0 2451 24886
mulS 0 1
law 24888
subst 24881 24882 0 24887 24889
intro 24890
gen 24891
mp 24873 24879 24892
mp 50 24869 24893
intro 24894
= 113 25
imp 24896 7245
= 128 8
imp 24898 23230
all 24899
spec 40 17 2451
spec 24900 5 24901
spec 24897 1 24902
= 135 1
= 23790 1
spec 14 5 2612
subst 24905 13 8 24906 2451
subst 24904 42 8 24907 23826
mp 36 24903 24908
intro 24909
gen 24910
gen 24911
gen 24912
mp 47 24895 24913
intro 24914
+ 17 193
= 24916 23502
imp 24917 37
imp 38 24918
all 24919
= 2620 2618
imp 24921 104
ind 38
subst 24461 2618 1 2624 2451
subst 7818 2620 1 24924 23749
intro 24925
mp 24922 24923 24926
= 23785 9
inj 25 8
law 24929
+ 112 6
= 24931 1
subst 24932 23502 9 23520 2451
= 1 24931
addS 17 1
law 24935
refl 24916
law 24937
subst 24934 24916 23785 24936 24938
subst 23788 24916 9 24933 24939
mp 24928 24930 24940
mp 36 2451 24941
intro 24942
intro 24943
gen 24944
mp 24920 24927 24945
gen 24946
gen 24947
mp 41 24915 24948
intro 24949
+ 112 18
= 24951 1
+ 9397 5
= 24953 1
+ 18294 1
+ 17 112
+ 24956 1
= 24957 18980
spec 18244 17 18245
spec 24958 1 24959
= 24953 13
spec 4200 5 4201
refl 19
law 24963
subst 24961 18 18294 24962 24964
subst 24954 24955 31 24960 24965
= 1 24953
+ 9397 1
= 24968 18979
spec 4300 5 4301
spec 24969 1 24970
subst 24967 19 20 24971 24964
subst 24952 19 31 24966 24972
gen 24973
gen 24974
gen 24975
mp 35 24950 24976
intro 24977
+ 17 13
+ 135 17
= 1 24980
spec 4300 1 4301
spec 18243 5 24982
refl 26
law 24984
subst 24981 26 24979 24983 24985
= 24951 113
refl 20
law 24988
subst 24987 8 13 18523 24989
subst 24952 24979 26 24986 24990
subst 24954 20 26 24991 24971
gen 24992
gen 24993
gen 24994
mp 30 24978 24995
intro 24996
+ 18 193
+ 17 23502
= 24998 24999
imp 21 25000
all 25001
+ 8 0
+ 5 2618
= 25003 25004
ind 21
+ 18 0
= 25007 1
= 18 25
= 1 2620
refl 2618
law 25011
subst 25010 2618 1 2624 25012
subst 25009 1 2618 25013 7965
add0 8
law 25015
subst 25008 8 25004 25014 25016
mp 25005 25006 25017
+ 9397 6
= 25019 1
s 19
s 24953
= 25022 1
s 20
s 24951
= 25025 1
+ 17 9
+ 112 23515
= 25028 113
refl 25027
law 25030
subst 25029 9 23502 23523 25031
= 1 25028
addS 17 8
law 25034
subst 25033 25027 25024 25035 25031
subst 25026 25027 24999 25032 25036
= 25022 193
refl 25021
law 25039
subst 25038 19 20 2451 25040
subst 25023 25024 24999 25037 25041
addS 18 1
law 25043
subst 25020 25021 24999 25042 25044
intro 25045
gen 25046
mp 25002 25018 25047
gen 25048
gen 25049
mp 24 24997 25050
intro 25051
= 23502 20756
imp 14 25053
all 25054
= 2618 2
ind 14
= 1 14329
refl 2
law 25059
subst 25058 2 1 24481 25060
subst 24459 1 2 25061 2624
mp 25056 25057 25062
s 13
= 1 20759
spec 11 1 2451
spec 10 5 25066
subst 25065 20756 25064 25067 20803
= 23515 193
refl 9
law 25070
subst 25069 8 13 2451 25071
subst 23516 25064 20756 25068 25072
subst 23745 9 20756 25073 23520
intro 25074
gen 25075
mp 25055 25063 25076
gen 25077
mp 16 25052 25078
intro 25079
+ 6 193
s 23502
= 25081 25082
imp 10 25083
all 25084
+ 193 0
= 25086 2619
ind 10
+ 6 0
= 25089 1
subst 23687 1 2618 25013 23709
add0 193
law 25092
subst 25090 193 2619 25091 25093
mp 25087 25088 25094
+ 168 6
= 25096 1
s 7
s 20762
= 25099 1
s 9
s 23515
= 25102 193
refl 25101
law 25104
subst 25103 9 23502 23523 25105
= 25099 193
refl 25098
law 25108
subst 25107 7 9 2451 25109
subst 25100 25101 25082 25106 25110
addS 6 1
law 25112
subst 25097 25098 25082 25111 25113
intro 25114
gen 25115
mp 25085 25095 25116
gen 25117
mp 12 25080 25118
intro 25119
+ 0 193
= 25121 193
imp 3 25122
all 25123
+ 0 0
= 25125 0
ind 3
mp 25126 25127 8059
+ 0 6
= 25129 1
s 2
s 14329
= 25132 193
refl 25131
law 25134
subst 25133 2 1 2451 25135
addS 0 1
law 25137
subst 25130 25131 193 25136 25138
intro 25139
gen 25140
mp 25124 25128 25141
mp 4 25120 25142"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n1)))))) :=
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
