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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 9 11
+ 4 2
= 13 1
imp 14 6
all 15
imp 16 6
= 2 0
imp 17 18
imp 19 6
imp 12 20
imp 21 6
s 1
* 23 2
* 4 10
= 24 25
imp 26 6
all 27
imp 28 6
imp 22 29
all 30
all 31"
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
= 59 0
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
+ 1 1
= 5 221
imp 222 89
all 223
imp 224 89
s 51
* 226 1
= 227 5
imp 228 89
all 229
imp 230 89
imp 225 231
imp 231 225
imp 233 89
imp 232 234
imp 235 89
all 236
imp 178 113
all 238
all 239
+ 51 1
= 241 6
imp 242 89
all 243
imp 244 89
all 245
= 226 0
= 1 5
imp 247 248
= 241 226
imp 250 89
all 251
imp 252 89
= 7 226
imp 254 89
all 255
imp 256 89
+ 227 5
= 258 17
imp 259 89
all 260
imp 261 89
imp 262 89
imp 257 263
imp 264 89
imp 253 265
imp 266 89
imp 249 267
imp 268 89
= 1 51
imp 197 270
imp 269 271
all 272
all 273
= 8 0
imp 275 89
all 276
imp 277 89
imp 278 196
all 279
* 117 1
= 281 17
imp 282 89
all 283
imp 284 89
= 281 18
imp 286 89
all 287
imp 288 89
= 281 5
imp 290 89
all 291
imp 292 89
imp 289 293
imp 285 294
all 295
all 296
all 297
imp 289 285
imp 293 299
all 300
all 301
all 302
+ 17 153
+ 0 281
= 304 305
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
= 70 5
imp 313 89
all 314
imp 315 89
imp 312 316
all 317
all 318
* 132 5
+ 117 320
* 132 1
+ 17 322
= 321 323
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
+ 17 320
+ 117 322
= 331 332
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
imp 330 339
all 340
all 341
all 342
= 241 5
imp 344 89
all 345
imp 346 89
imp 347 202
all 348
s 117
= 7 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 5
= 356 17
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
= 7 117
imp 369 89
all 370
imp 371 89
+ 69 1
= 373 117
imp 374 89
imp 372 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 347 383
all 384
all 385
= 17 0
= 5 0
imp 387 388
= 241 117
imp 390 89
all 391
imp 392 89
= 7 132
imp 394 89
all 395
imp 396 89
* 117 17
+ 398 1
= 399 132
imp 400 89
imp 397 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 393 406
imp 407 89
imp 389 408
imp 409 89
imp 377 410
all 411
all 412
all 413
all 414
imp 388 196
= 241 17
imp 417 89
all 418
imp 419 89
imp 420 380
imp 421 89
imp 416 422
imp 423 89
imp 424 89
all 425
imp 426 89
all 427
all 428
= 7 17
imp 430 89
all 431
imp 432 89
imp 205 433
all 434
all 435
s 132
+ 437 1
v n5
s 439
= 438 440
imp 441 89
all 442
imp 443 89
* 437 5
+ 445 117
= 446 439
* 437 1
+ 448 17
= 449 439
imp 450 209
imp 447 451
imp 444 452
all 453
all 454
all 455
all 456
all 457
all 458
+ 350 1
= 460 439
imp 461 89
all 462
imp 463 89
* 132 117
+ 465 17
= 466 439
imp 467 89
imp 464 468
imp 469 89
= 7 439
imp 471 89
all 472
imp 473 89
+ 320 1
= 475 439
imp 476 89
imp 474 477
imp 478 89
= 117 5
= 17 1
imp 481 89
imp 480 482
imp 483 89
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 1 117
imp 387 493
+ 281 5
= 495 132
imp 496 89
all 497
imp 498 89
imp 499 89
imp 372 500
imp 501 89
imp 393 502
imp 503 89
imp 494 504
imp 505 89
imp 506 377
imp 410 507
imp 393 508
all 509
all 510
all 511
all 512
imp 506 374
imp 410 514
all 515
all 516
all 517
all 518
= 1 17
imp 388 520
+ 70 5
= 522 117
imp 523 89
all 524
imp 525 89
imp 526 89
imp 433 527
imp 528 89
imp 420 529
imp 530 89
imp 521 531
imp 532 89
+ 132 281
= 304 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 533 541
all 542
all 543
all 544
imp 377 506
all 546
all 547
all 548
all 549
imp 533 89
all 551
imp 552 89
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 347 559
all 560
all 561
imp 197 113
imp 316 563
all 564
all 565
+ 17 132
* 439 5
+ 567 568
+ 17 117
* 439 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 316 312
all 599
all 600
+ 117 17
+ 602 322
= 321 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 293
imp 293 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 330 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 330 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 372 109
imp 642 643
imp 330 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 281
= 304 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 241 439
imp 701 89
all 702
imp 703 89
= 174 439
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 520
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 474 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 439 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 387 699
+ 281 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 393 766
imp 767 89
imp 758 768
imp 769 89
imp 506 109
imp 770 771
all 772
all 773
all 774
all 775
= 522 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 433 781
imp 782 89
imp 420 783
imp 784 89
imp 416 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 533 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 388 493
= 522 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 433 818
imp 819 89
imp 420 820
imp 821 89
imp 813 822
imp 823 89
imp 824 520
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 269 196
all 832
imp 225 833
imp 833 225
imp 835 89
imp 834 836
imp 837 89
all 838
imp 225 89
imp 269 270
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
+ 151 568
+ 398 571
= 849 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 588 857
all 858
all 859
all 860
all 861
* 17 132
+ 863 568
* 17 117
+ 865 571
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 588 873
all 874
all 875
all 876
all 877
+ 117 735
+ 17 737
= 879 880
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
* 439 117
+ 888 735
+ 151 737
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 887 897
imp 745 898
all 899
all 900
all 901
all 902
all 903
imp 247 520
= 258 117
imp 906 89
all 907
imp 908 89
imp 909 89
imp 257 910
imp 911 89
imp 253 912
imp 913 89
imp 905 914
imp 915 89
imp 916 270
all 917
= 1 69
imp 247 919
= 258 398
imp 921 89
all 922
imp 923 89
imp 924 89
imp 257 925
imp 926 89
imp 253 927
imp 928 89
imp 920 929
imp 930 89
imp 931 270
all 932
imp 842 933
imp 918 934
all 935
all 936
= 69 221
imp 938 89
all 939
imp 940 89
= 17 221
imp 942 89
all 943
imp 944 89
imp 945 89
imp 946 225
imp 941 947
imp 947 941
imp 949 89
imp 948 950
imp 951 89
all 952
all 953
= 51 221
imp 955 89
all 956
imp 957 89
imp 958 89
* 226 5
+ 117 960
+ 17 227
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 945 225
imp 225 945
imp 971 89
imp 970 972
imp 973 89
imp 969 974
imp 974 969
imp 976 89
imp 975 977
imp 978 89
all 979
all 980
+ 138 568
+ 602 571
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 588
all 991
all 992
all 993
all 994
imp 588 990
all 996
all 997
all 998
all 999
= 18 221
imp 1001 89
all 1002
imp 1003 89
imp 1004 974
imp 974 1004
imp 1006 89
imp 1005 1007
imp 1008 89
all 1009
all 1010
+ 5 51
= 1012 221
imp 1013 89
all 1014
imp 1015 89
imp 1016 840
imp 840 1016
imp 1018 89
imp 1017 1019
imp 1020 89
all 1021
* 5 1012
= 1023 221
imp 1024 89
all 1025
imp 1026 89
all 1027
imp 420 344
= 25 51
imp 1030 89
all 1031
imp 1032 89
imp 1033 196
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 941
all 1038
all 1039
= 227 69
imp 1041 89
all 1042
imp 1043 89
imp 941 1044
imp 1044 941
imp 1046 89
imp 1045 1047
hyp
spec 236 59 1049
mp 1045 1049 1049
intro 1051
intro 1052
mp 1048 1050 1053
intro 1054
dne 1055
imp 393 417
= 118 51
imp 1058 89
all 1059
imp 1060 89
imp 1061 196
imp 1062 89
imp 1057 1063
imp 1064 89
= 153 221
imp 1066 89
all 1067
imp 1068 89
imp 1065 1069
spec 1039 5 1049
spec 1070 1 1071
mp 1037 1072 1049
mp 941 1056 1073
intro 1074
gen 1075
gen 1076
intro 1077
imp 420 89
= 0 1
* 5 0
* 17 0
= 1082 70
mp 1034 1049 1049
intro 1084
intro 1085
mp 1036 1049 1086
intro 1087
dne 1088
imp 347 89
= 8 51
imp 1091 89
all 1092
imp 1093 89
imp 1090 1094
spec 211 51 1049
spec 1095 5 1096
mp 1079 1097 1049
mp 1033 1089 1098
refl 1
law 1100
subst 248 1 0 1099 1101
refl 1081
law 1103
subst 1083 0 1 1102 1104
= 1 1082
mul0 5
law 1107
subst 1106 1081 0 1108 1104
subst 1080 1081 59 1105 1109
+ 0 0
= 0 1111
= 0 221
imp 1113 89
spec 1114 0 1049
= 1 1111
add0 0
law 1117
refl 1111
law 1119
subst 1116 1111 0 1118 1120
mp 1112 1115 1121
intro 1122
subst 225 0 59 1110 1123
mp 941 1049 1124
intro 1125
+ 1 51
* 1 1127
= 1023 1
* 241 1
+ 51 5
* 1131 5
= 1132 64
mp 1029 1049 1049
intro 1134
intro 1135
mp 1036 1049 1136
intro 1137
dne 1138
mp 420 1139 1049
refl 1130
law 1141
subst 1133 241 5 1140 1142
* 1 1
+ 1 1144
= 1 1132
= 1132 1
+ 55 1144
* 51 5
* 5 5
+ 1149 1150
+ 1 1150
= 1151 1152
spec 56 1 1049
refl 1148
law 1155
subst 1153 55 1 1154 1156
* 1131 1
+ 55 59
= 1158 1159
all 1160
spec 80 51 1049
spec 1161 1 1162
spec 1160 1 1163
subst 1147 1148 1145 1157 1164
subst 1146 1130 1145 1165 1142
* 1 241
* 5 1131
= 1168 1
+ 52 1144
* 5 51
+ 1171 1150
= 1172 1152
spec 53 1 1049
refl 1170
law 1175
subst 1173 52 1 1174 1176
* 5 241
+ 1171 59
= 1178 1179
spec 74 1 1049
spec 73 51 1181
spec 1180 1 1182
subst 1169 1170 1145 1177 1183
= 1023 59
spec 15 1 1049
spec 14 51 1186
refl 1128
law 1188
subst 1185 1127 241 1187 1189
subst 1129 1167 1145 1184 1190
subst 1129 1145 1130 1166 1191
subst 1129 1130 59 1143 1192
spec 1027 1 1049
subst 225 1128 59 1193 1194
mp 941 1049 1195
intro 1196
mp 1079 1126 1197
intro 1198
dne 1199
intro 1200
gen 1201
gen 1202
mp 1040 1078 1203
intro 1204
imp 1027 1018
imp 1018 1027
imp 1207 89
imp 1206 1208
spec 953 1 1049
spec 952 1127 1210
mp 1207 1049 1049
intro 1212
intro 1213
mp 1209 1211 1214
intro 1215
dne 1216
spec 1021 1 1049
mp 1018 1049 1049
intro 1219
intro 1220
mp 1020 1218 1221
intro 1222
dne 1223
mp 840 1224 1049
intro 1225
mp 1018 1217 1226
gen 1227
mp 1028 1205 1228
intro 1229
imp 225 958
imp 958 225
imp 1232 89
imp 1231 1233
imp 1234 89
imp 1016 1235
imp 1235 1016
imp 1237 89
imp 1236 1238
spec 1010 1 1049
spec 1009 51 1240
mp 1236 1049 1049
intro 1242
intro 1243
mp 1239 1241 1244
intro 1245
dne 1246
mp 1016 1247 1049
mp 1231 1049 1049
intro 1249
intro 1250
mp 1234 1248 1251
intro 1252
dne 1253
mp 225 1254 1049
mp 958 1049 1255
intro 1256
intro 1257
mp 1017 1049 1258
mp 1237 1049 1049
intro 1260
intro 1261
mp 1239 1241 1262
intro 1263
dne 1264
mp 225 1049 1049
intro 1266
dne 1267
intro 1268
mp 1231 1049 1269
mp 958 1049 1049
intro 1271
dne 1272
intro 1273
mp 1232 1270 1274
intro 1275
mp 1235 1265 1276
intro 1277
mp 1018 1259 1278
intro 1279
gen 1280
mp 1022 1230 1281
intro 1282
+ 132 960
= 1284 962
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
= 117 221
imp 1292 89
all 1293
imp 1294 89
imp 1295 225
imp 225 1295
imp 1297 89
imp 1296 1298
imp 1299 89
imp 1291 1300
imp 1300 1291
imp 1302 89
imp 1301 1303
imp 1304 89
spec 980 5 1049
spec 1305 1 1306
mp 975 1049 1049
intro 1308
intro 1309
mp 978 1307 1310
intro 1311
dne 1312
+ 602 960
+ 17 17
+ 1315 227
= 1314 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
+ 138 960
+ 602 227
= 1324 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
+ 117 227
= 1284 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1332 1340
+ 439 17
+ 1342 960
= 1343 1325
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
+ 439 960
= 1351 1333
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1350 1358
all 1359
all 1341
all 1361
spec 994 226 1049
spec 1362 5 1363
spec 1360 1 1364
spec 1341 1 1365
+ 0 960
= 1367 1316
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
+ 0 227
= 1314 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
+ 132 117
+ 1383 960
= 1384 1375
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
= 1367 962
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
= 1384 962
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1398 1405
imp 1391 1406
+ 439 132
+ 1408 960
= 1409 1333
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 1409 962
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 969 1423
imp 1416 1424
all 1425
imp 969 1291
imp 1340 1427
all 1428
all 1429
spec 669 226 1049
spec 1430 8 1431
spec 1426 0 1432
spec 1407 221 1433
= 227 18
imp 1435 89
all 1436
imp 1437 89
+ 17 960
= 1439 1375
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 231 1446
spec 600 226 1049
spec 1447 8 1448
imp 1004 1438
imp 1438 1004
imp 1451 89
imp 1450 1452
spec 236 8 1049
mp 1450 1049 1049
intro 1455
intro 1456
mp 1453 1454 1457
intro 1458
dne 1459
mp 1004 1460 1049
mp 1438 1449 1461
mp 1382 1434 1462
+ 1315 960
= 1464 1375
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
+ 117 117
+ 1472 960
= 1473 962
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
+ 1472 227
= 1439 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1480 1488
= 1439 1333
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 969 1496
all 1497
spec 342 226 1049
spec 1498 221 1499
spec 1489 0 1500
+ 5 5
= 227 1502
imp 1503 89
all 1504
imp 1505 89
spec 1447 221 1448
= 1502 221
imp 1508 89
all 1509
imp 1510 89
imp 1511 1506
imp 1506 1511
imp 1513 89
imp 1512 1514
spec 236 221 1049
mp 1512 1049 1049
intro 1517
intro 1518
mp 1515 1516 1519
intro 1520
dne 1521
= 221 221
spec 1509 1 1049
refl 221
law 1525
mp 1523 1524 1526
intro 1527
mp 1511 1522 1528
mp 1506 1507 1529
mp 1471 1501 1530
mp 1374 1463 1531
mp 1323 1366 1532
mp 969 1313 1533
intro 1534
mp 1005 1049 1535
mp 1451 1049 1049
intro 1537
intro 1538
mp 1453 1454 1539
intro 1540
dne 1541
imp 1446 231
spec 318 226 1049
spec 1543 8 1544
= 1384 1481
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1480 1405
imp 1552 1553
spec 1426 221 1432
spec 1554 0 1555
imp 1340 1332
imp 1358 1350
all 1558
all 1557
all 1560
spec 999 226 1049
spec 1561 5 1562
spec 1559 1 1563
spec 1557 1 1564
mp 976 1049 1049
intro 1566
intro 1567
mp 978 1307 1568
intro 1569
dne 1570
mp 974 1571 1049
mp 969 1565 1572
mp 1323 1556 1573
mp 1471 1574 1530
mp 1382 1545 1575
mp 1438 1542 1576
intro 1577
mp 1006 1536 1578
intro 1579
gen 1580
gen 1581
mp 1011 1283 1582
intro 1583
+ 439 117
+ 1585 735
+ 1383 737
= 1586 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
+ 734 132
v n7
* 1596 5
+ 1595 1597
* 1596 1
+ 1408 1599
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
* 734 17
+ 1585 1608
= 1609 1587
imp 1610 89
all 1611
imp 1612 89
spec 1605 5 1049
spec 1611 1 1049
= 1609 1
+ 580 17
+ 439 1608
+ 1618 117
= 1619 1
+ 581 17
+ 132 735
+ 1622 117
= 1623 1
* 1 439
+ 1625 570
+ 1383 735
= 1 1627
= 1627 1
+ 570 1625
+ 117 132
* 5 734
+ 1631 1632
= 1633 1
+ 1625 117
+ 17 1635
+ 1632 1
+ 117 1637
+ 1632 118
= 1638 1639
+ 132 8
+ 5 133
= 1641 1642
all 1643
spec 34 17 1049
spec 1644 1625 1645
spec 1640 117 1646
+ 117 1625
+ 17 1648
+ 132 1632
+ 117 1650
= 1651 118
+ 1 132
= 133 1653
spec 15 117 1049
spec 1654 1625 1655
refl 1649
law 1657
subst 1652 1648 1635 1656 1658
+ 1631 1
+ 117 133
= 1660 1661
+ 132 5
+ 1663 1
= 1664 1641
all 1665
spec 23 17 1049
spec 1666 117 1667
spec 1662 1625 1668
subst 1634 1649 1636 1659 1669
subst 1634 1636 1626 1647 1670
+ 1631 735
= 1672 1660
* 1 734
= 737 1674
spec 66 439 1049
spec 1675 1 1676
refl 572
law 1678
subst 1673 571 1625 1677 1679
+ 1 735
= 1627 1681
spec 1654 17 1655
refl 983
law 1684
subst 1682 602 570 1683 1685
subst 1629 572 1630 1680 1686
subst 1629 1630 1626 1671 1687
subst 1628 983 1626 1688 1685
+ 1635 17
+ 1632 132
+ 1691 117
= 1692 1
+ 1625 602
+ 1632 1383
= 1695 1637
refl 1694
law 1697
subst 1696 602 570 1683 1698
+ 1691 1
+ 1632 133
= 1700 1701
* 17 1596
+ 1703 5
+ 1704 1
+ 1703 8
= 1705 1706
all 1707
spec 23 1625 1049
spec 1708 117 1709
spec 1702 17 1710
subst 1693 1694 1626 1699 1711
+ 1 117
= 1623 1713
= 1622 1
= 1622 133
refl 581
law 1717
subst 1716 571 1625 1677 1718
subst 1715 1648 1635 1656 1719
refl 1621
law 1721
subst 1714 581 1635 1720 1722
subst 1624 1690 1626 1712 1723
subst 1624 1626 983 1689 1724
= 1619 1713
refl 1617
law 1727
subst 1726 580 581 1049 1728
subst 1620 1621 983 1725 1729
* 5 439
+ 1731 567
= 1 1619
+ 1731 132
+ 1734 17
* 17 734
+ 1736 439
+ 1737 117
= 1738 1
+ 1731 138
+ 1736 1585
+ 1736 1
= 1741 1742
+ 439 1
+ 1 439
= 1744 1745
spec 15 132 1049
spec 1746 17 1747
refl 1740
law 1749
subst 1743 138 567 1748 1750
+ 1737 1
+ 1736 1744
= 1752 1753
* 117 1596
+ 1755 5
+ 1756 1
+ 1755 8
= 1757 1758
all 1759
spec 23 1731 1049
spec 1760 132 1761
spec 1754 17 1762
subst 1739 1740 1732 1751 1763
= 1618 1
+ 132 1731
spec 1746 1731 1747
= 1618 1744
spec 1675 5 1676
refl 580
law 1770
subst 1768 568 1731 1769 1771
subst 1765 1766 1734 1767 1772
subst 1726 580 1734 1773 1728
subst 1620 1735 1732 1764 1774
subst 1733 1617 1732 1775 1728
+ 567 1731
+ 117 439
+ 1778 1736
= 1779 1
+ 17 1734
+ 117 1742
+ 1736 118
= 1782 1783
spec 1644 1731 1645
spec 1784 132 1785
+ 17 1766
+ 439 1736
+ 117 1788
= 1789 118
refl 1787
law 1791
subst 1790 1766 1734 1767 1792
+ 1778 1
+ 117 1744
= 1794 1795
spec 1666 132 1667
spec 1796 1731 1797
subst 1780 1787 1781 1793 1798
subst 1780 1781 1732 1786 1799
+ 1778 1608
= 1801 1794
refl 569
law 1803
subst 1802 568 1731 1769 1804
+ 1 1608
= 1609 1806
refl 982
law 1808
subst 1807 138 567 1748 1809
subst 1616 569 1777 1805 1810
subst 1616 1777 1732 1800 1811
subst 1616 1732 1617 1776 1812
subst 1616 1617 983 1730 1813
mp 984 1615 1814
intro 1815
mp 1613 1614 1816
intro 1817
mp 1607 1049 1818
intro 1819
gen 1820
mp 584 1049 1821
intro 1822
dne 1823
mp 1594 1049 1824
intro 1825
gen 1826
mp 587 1049 1827
intro 1828
dne 1829
intro 1830
gen 1831
gen 1832
gen 1833
gen 1834
mp 1000 1584 1835
intro 1836
+ 734 1597
+ 439 1599
= 1838 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 1618 738
imp 1847 89
all 1848
imp 1849 89
spec 1844 5 1049
spec 1848 1 1049
+ 17 580
+ 17 581
= 1853 1854
+ 1 1618
+ 1 1622
= 1856 1857
= 1618 1622
imp 1858 1859
* 1596 117
+ 734 1861
+ 1 1862
= 1863 13
= 1862 5
imp 1864 1865
all 1866
spec 46 580 1049
spec 1867 581 1868
spec 1860 17 1869
+ 117 1618
= 1871 1
+ 117 1622
= 1 1873
= 1873 1
= 1873 118
refl 1854
law 1877
subst 1876 581 1635 1720 1878
subst 1875 1636 1626 1647 1879
subst 1874 1854 1626 1880 1878
subst 1629 1626 1854 1881 1688
subst 1616 983 1854 1882 1049
= 1 1609
subst 1884 982 1732 1812 1809
= 1871 118
refl 1853
law 1887
subst 1886 580 1734 1773 1888
subst 1872 1781 1732 1786 1889
subst 1872 1732 982 1885 1890
subst 1872 982 1854 1883 1891
mp 1855 1870 1892
mp 582 1852 1893
intro 1894
mp 1850 1851 1895
intro 1896
mp 1846 1049 1897
intro 1898
gen 1899
mp 986 1049 1900
intro 1901
dne 1902
mp 745 1049 1903
intro 1904
gen 1905
mp 989 1049 1906
intro 1907
dne 1908
intro 1909
gen 1910
gen 1911
gen 1912
gen 1913
mp 995 1837 1914
intro 1915
spec 236 1 1049
mp 233 1049 1049
intro 1918
intro 1919
mp 235 1917 1920
intro 1921
dne 1922
spec 1543 1 1544
= 961 1375
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
+ 132 227
= 961 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1291 969
imp 1939 1940
spec 1430 1 1431
spec 1429 5 1942
spec 1941 0 1943
= 1439 1932
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1291 1951
spec 1498 5 1499
spec 1952 1 1953
mp 969 1954 1049
mp 1496 1944 1955
= 227 17
imp 1957 89
all 1958
imp 1959 89
spec 1447 5 1448
imp 945 1960
imp 1960 945
imp 1963 89
imp 1962 1964
spec 236 5 1049
mp 1962 1049 1049
intro 1967
intro 1968
mp 1965 1966 1969
intro 1970
dne 1971
mp 945 1972 1049
mp 1960 1961 1973
mp 1931 1956 1974
mp 1446 1924 1975
mp 231 1923 1976
intro 1977
mp 970 1049 1978
mp 1963 1049 1049
intro 1980
intro 1981
mp 1965 1966 1982
intro 1983
dne 1984
spec 1543 5 1544
= 1351 962
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 969 1993
imp 1358 1994
all 1995
spec 1430 5 1431
spec 1996 1 1997
spec 1428 0 1998
spec 1498 1 1499
spec 1497 5 2000
mp 1496 2001 1955
mp 969 1999 2002
spec 1447 1 1448
mp 232 1049 1049
intro 2005
intro 2006
mp 235 1917 2007
intro 2008
dne 2009
mp 225 2010 1049
mp 231 2004 2011
mp 1446 2003 2012
mp 1931 1986 2013
mp 1960 1985 2014
intro 2015
mp 971 1979 2016
intro 2017
intro 2018
mp 975 1049 2019
+ 51 960
= 2021 962
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
+ 51 227
= 961 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 1284 2029
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2028 1291
imp 2043 2044
spec 1996 51 1997
spec 2045 1 2046
imp 916 89
all 2048
imp 824 89
all 2050
imp 2051 89
spec 554 5 1049
spec 2052 226 2053
imp 247 493
= 258 132
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 257 2060
imp 2061 89
imp 253 2062
imp 2063 89
imp 2055 2064
imp 2065 89
imp 2066 270
imp 1295 89
all 2067
imp 2068 2069
imp 2069 2068
imp 2071 89
imp 2070 2072
spec 847 17 1049
mp 2070 1049 1049
intro 2075
intro 2076
mp 2073 2074 2077
intro 2078
dne 2079
mp 2068 2080 1049
spec 2067 1 2081
mp 916 2082 1049
spec 1497 17 2000
+ 439 227
= 1439 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2066 2092
= 1 132
imp 388 2094
= 522 439
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 433 2100
imp 2101 89
imp 420 2102
imp 2103 89
imp 2095 2104
imp 2105 89
+ 734 281
= 304 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2106 2114
all 2115
spec 544 17 1049
spec 2116 226 2117
spec 2093 1 2118
mp 916 2119 1049
mp 1951 2084 2120
subst 1993 1 51 2083 2121
mp 2043 1049 2122
intro 2123
gen 2124
mp 2049 2054 2125
intro 2126
dne 2127
mp 2036 2047 2128
= 1439 2029
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
spec 1497 51 2000
imp 269 89
all 2138
spec 554 1 1049
spec 553 226 2140
imp 946 918
imp 918 946
imp 2143 89
imp 2142 2144
spec 847 5 1049
mp 2142 1049 1049
intro 2147
intro 2148
mp 2145 2146 2149
intro 2150
dne 2151
imp 1295 945
imp 945 1295
imp 2154 89
imp 2153 2155
mp 2154 1049 1049
intro 2157
intro 2158
mp 2156 1049 2159
intro 2160
dne 2161
mp 945 2162 1049
mp 1295 1049 2163
intro 2164
mp 946 2152 2165
spec 917 1 2166
mp 269 2167 1049
imp 916 1951
+ 439 281
= 304 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 824 2177
all 2178
spec 544 5 1049
spec 2179 226 2180
spec 2169 1 2181
mp 269 2182 1049
mp 1496 2001 2183
subst 1291 1 51 2168 2184
mp 2036 1049 2185
intro 2186
gen 2187
mp 2139 2141 2188
intro 2189
dne 2190
mp 2136 2137 2191
mp 2028 2129 2192
mp 969 1049 2193
intro 2194
= 1284 1375
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 1398 1291
imp 2202 2203
spec 1996 0 1997
spec 2204 1 2205
mp 1931 2206 1974
spec 1497 0 2000
mp 970 1049 1049
intro 2209
intro 2210
mp 973 1049 2211
intro 2212
dne 2213
mp 945 2214 1049
mp 225 2010 2215
mp 231 2004 2216
mp 1446 2208 2217
mp 1398 2207 2218
mp 969 1049 2219
intro 2220
mp 946 2195 2221
intro 2222
dne 2223
intro 2224
mp 976 2020 2225
intro 2226
gen 2227
gen 2228
mp 981 1916 2229
intro 2230
imp 247 270
= 258 51
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 257 2237
imp 2238 89
imp 253 2239
imp 2240 89
imp 2232 2241
imp 2242 89
imp 2243 270
all 2244
imp 959 2245
imp 2245 959
imp 2247 89
imp 2246 2248
spec 847 51 1049
mp 2247 1049 1049
intro 2251
intro 2252
mp 2249 2250 2253
intro 2254
dne 2255
+ 226 1
= 2257 226
imp 2258 89
all 2259
imp 2260 89
= 2021 2029
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
+ 51 69
+ 51 70
= 2269 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
= 2257 5
imp 2278 89
all 2279
imp 2280 89
imp 388 270
= 522 51
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 433 2287
imp 2288 89
imp 420 2289
imp 2290 89
imp 2282 2291
imp 2292 89
imp 2293 270
all 2294
imp 2281 2295
imp 2277 2296
= 2269 805
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2293 520
all 2305
imp 191 2306
imp 2304 2307
all 2308
spec 830 51 1049
spec 2309 51 2310
spec 2297 226 2311
= 1439 962
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
spec 679 226 1049
spec 2319 51 2320
mp 2268 2312 2321
+ 226 0
= 2323 226
spec 2259 0 1049
= 2323 1
+ 51 51
= 1 226
= 1 2327
= 2327 1
+ 51 0
s 2331
= 2332 198
add0 51
law 2334
refl 2332
law 2336
subst 2333 2331 51 2335 2337
addS 51 0
law 2339
subst 2330 2332 226 2338 2340
refl 2327
law 2342
subst 2329 2327 226 2341 2343
refl 226
law 2345
subst 2328 226 2327 2344 2346
+ 2327 0
add0 2327
law 2349
+ 1 0
= 2323 2351
refl 2323
law 2353
subst 2352 226 2327 2344 2354
subst 2326 2348 2327 2350 2355
subst 2326 2327 226 2347 2356
mp 2324 2325 2357
intro 2358
mp 2261 2322 2359
mp 2245 2256 2360
mp 959 2231 2361
intro 2362
imp 941 89
imp 2364 933
imp 933 2364
imp 2366 89
imp 2365 2367
spec 847 59 1049
mp 2366 1049 1049
intro 2370
intro 2371
mp 2368 2369 2372
intro 2373
dne 2374
= 1 153
imp 247 2376
= 258 151
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 257 2382
imp 2383 89
imp 253 2384
imp 2385 89
imp 2377 2386
imp 2387 89
imp 2388 270
all 2389
imp 842 2390
imp 2069 2391
spec 936 5 1049
spec 2392 1 2393
mp 946 2152 1049
mp 918 2394 2395
spec 847 1 1049
mp 843 1049 1049
intro 2398
intro 2399
mp 846 2397 2400
intro 2401
dne 2402
mp 840 2403 1049
mp 842 2396 2404
mp 933 2375 2405
mp 941 2406 1049
intro 2407
dne 2408
intro 2409
intro 2410
mp 948 1049 2411
= 398 221
imp 2413 89
all 2414
imp 2415 89
= 227 398
imp 2417 89
all 2418
imp 2419 89
imp 2416 2420
imp 2420 2416
imp 2422 89
imp 2421 2423
spec 236 69 1049
mp 2422 1049 1049
intro 2426
intro 2427
mp 2424 2425 2428
intro 2429
dne 2430
* 1 17
* 226 2432
= 2433 69
spec 2418 2432 1049
* 5 117
* 226 2436
= 2437 1
* 17 227
* 117 960
= 2440 281
refl 2439
law 2442
subst 2441 227 5 1049 2443
+ 2432 2432
= 1 2440
= 2440 1
* 17 221
* 117 1502
= 2449 1
+ 70 70
+ 153 153
= 2452 1
+ 2432 70
+ 2436 153
+ 2436 1
= 2455 2456
* 1 117
= 281 2458
spec 66 17 1049
spec 2459 1 2460
refl 2454
law 2462
subst 2457 70 2432 2461 2463
+ 1 153
= 2452 2465
refl 2451
law 2467
subst 2466 70 2432 2461 2468
subst 2453 2454 2445 2464 2469
* 117 8
+ 153 281
= 2471 2472
* 132 8
+ 320 322
= 2474 2475
all 2476
spec 74 17 1049
spec 2477 1 2478
spec 2473 1 2479
subst 2450 2451 2445 2470 2480
= 960 1
* 2327 1
* 2327 5
= 2484 1
+ 55 55
+ 1149 1149
= 2487 1
+ 1 55
+ 5 1149
= 2490 8
refl 2489
law 2492
subst 2491 55 1 1154 2493
+ 1 1149
= 2487 2495
refl 2486
law 2497
subst 2496 55 1 1154 2498
subst 2488 2489 221 2494 2499
= 2483 2486
spec 1161 51 1162
spec 2501 1 2502
subst 2485 2486 221 2500 2503
= 960 64
refl 227
law 2506
subst 2505 226 2327 2344 2507
subst 2482 2483 221 2504 2508
subst 2441 227 221 2509 2443
subst 2447 2448 2445 2481 2510
subst 2446 2439 2445 2511 2443
* 2327 2432
* 2327 2436
= 2514 1
* 51 2432
+ 2516 2516
* 51 2436
+ 2518 2518
= 2519 1
+ 2432 2516
+ 2436 2518
= 2522 2456
spec 56 2432 1049
refl 2521
law 2525
subst 2523 2516 2432 2524 2526
+ 1 2518
= 2519 2528
refl 2517
law 2530
subst 2529 2516 2432 2524 2531
subst 2520 2521 2445 2527 2532
spec 2501 2432 2502
subst 2515 2517 2445 2533 2534
* 1 2436
= 2437 2536
refl 2433
law 2538
subst 2537 226 2327 2344 2539
subst 2438 2513 2445 2535 2540
subst 2438 2445 2439 2512 2541
subst 2438 2439 69 2444 2542
mp 2434 2435 2543
intro 2544
mp 2420 2431 2545
mp 2416 1049 2546
intro 2547
gen 2548
mp 230 2011 2549
intro 2550
dne 2551
intro 2552
mp 946 1049 1049
mp 225 2553 2554
mp 941 1049 2555
intro 2556
* 226 64
= 2558 69
spec 2418 64 1049
* 5 17
* 226 2561
= 2562 1
* 227 5
* 960 17
= 2565 2432
refl 2564
law 2567
subst 2566 227 17 1049 2568
+ 64 64
= 1 2565
= 2565 1
* 221 5
* 1502 1
+ 59 59
= 2574 2575
spec 80 1 1049
spec 79 1 2577
spec 2576 5 2578
subst 2566 227 221 2509 2568
subst 2572 2573 2570 2579 2580
subst 2571 2564 2570 2581 2568
* 2327 64
* 2327 2561
= 2584 1
* 51 64
+ 2586 2586
* 51 2561
+ 2588 2588
= 2589 1
+ 64 2586
+ 2561 2588
+ 2561 1
= 2592 2593
spec 56 64 1049
refl 2591
law 2596
subst 2594 2586 64 2595 2597
+ 1 2588
= 2589 2599
refl 2587
law 2601
subst 2600 2586 64 2595 2602
subst 2590 2591 2570 2598 2603
spec 2501 64 2502
subst 2585 2587 2570 2604 2605
* 1 2561
= 2562 2607
refl 2558
law 2609
subst 2608 226 2327 2344 2610
subst 2563 2583 2570 2606 2611
subst 2563 2570 2564 2582 2612
subst 2563 2564 69 2569 2613
mp 2559 2560 2614
intro 2615
mp 2420 2431 2616
mp 2416 1049 2617
intro 2618
gen 2619
mp 1959 1973 2620
intro 2621
dne 2622
mp 941 1049 2623
intro 2624
mp 946 2557 2625
intro 2626
dne 2627
intro 2628
mp 949 2412 2629
intro 2630
gen 2631
gen 2632
mp 954 2363 2633
intro 2634
+ 398 960
= 2636 2029
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
+ 465 69
= 2644 2270
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
= 1 398
imp 388 2652
= 522 465
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 433 2658
imp 2659 89
imp 420 2660
imp 2661 89
imp 2653 2662
imp 2663 89
imp 2664 270
all 2665
imp 2281 2666
imp 2651 2667
* 439 132
+ 2669 69
= 2670 805
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 1 465
imp 388 2678
= 522 2669
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 433 2684
imp 2685 89
imp 420 2686
imp 2687 89
imp 2679 2688
imp 2689 89
imp 2690 520
all 2691
imp 191 2692
imp 2677 2693
all 2694
spec 830 59 1049
spec 2695 51 2696
spec 2668 226 2697
+ 465 960
= 2699 962
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
* 51 51
spec 56 51 1049
+ 2707 227
= 1439 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
refl 59
law 2717
* 51 17
+ 2719 227
= 2699 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 969 2727
imp 2043 2728
= 1351 2029
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
+ 888 960
= 2737 2720
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 969 2744
imp 2736 2745
all 2746
+ 734 960
= 2748 1932
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
* 734 117
+ 2756 960
+ 151 227
= 2757 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 969 2765
imp 2755 2766
all 2767
all 2768
= 1351 1932
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
= 2737 2758
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 969 2783
imp 2776 2784
all 2785
all 2786
all 2787
spec 903 226 1049
spec 2788 5 2789
spec 2769 51 2790
spec 2747 1 2791
spec 2729 51 2792
spec 2067 1 1049
mp 916 2794 1049
subst 1993 1 51 2795 2121
mp 2043 1049 2796
intro 2797
gen 2798
mp 2049 2054 2799
intro 2800
dne 2801
mp 2036 2793 2802
spec 917 1 1049
mp 269 2804 1049
subst 1291 1 51 2805 2184
mp 2036 1049 2806
intro 2807
gen 2808
mp 2139 2141 2809
intro 2810
dne 2811
mp 2136 2803 2812
subst 2716 59 59 2718 2813
subst 2706 2707 51 2708 2814
mp 2643 2698 2815
mp 2261 2816 2359
intro 2817
intro 2818
gen 2819
gen 2820
mp 937 2635 2821
intro 2822
+ 465 735
= 2824 890
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
+ 465 737
= 889 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
* 734 132
+ 2840 1597
+ 2669 1599
= 2841 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
+ 2669 1597
+ 17 1599
= 2850 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
= 2841 2851
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2858 2865
imp 2849 2866
* 1596 439
v n8
* 2869 5
+ 2868 2870
* 2869 1
+ 117 2872
= 2871 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
+ 117 2870
+ 17 2872
= 2881 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 2871 2882
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2889 2896
imp 2880 2897
all 2898
v n9
* 2900 5
+ 132 2901
* 2900 1
+ 117 2903
= 2902 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
+ 117 2901
+ 17 2903
= 2912 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
= 2902 2913
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2920 2927
imp 2911 2928
all 2929
all 2930
spec 669 132 1049
spec 2931 153 2932
spec 2899 69 2933
spec 2867 70 2934
+ 1608 1597
* 439 17
+ 2937 1599
= 2936 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 1846 2945
+ 1596 2870
= 2947 2873
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
* 1596 17
+ 2955 2870
+ 398 2872
= 2956 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2954 2964
all 2965
+ 151 2901
+ 398 2903
= 2967 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2911 2975
all 2976
all 2977
spec 861 132 1049
spec 2978 117 2979
spec 2966 17 2980
spec 2946 5 2981
mp 745 2982 1049
mp 2839 2935 2983
+ 132 1597
+ 117 1599
= 2985 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
+ 863 1597
+ 865 1599
= 2994 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2993 3002
+ 439 2870
= 3004 2873
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
* 17 439
+ 3012 2870
+ 865 2872
= 3013 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3011 3021
all 3022
+ 863 2901
+ 865 2903
= 3024 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2911 3032
all 3033
all 3034
spec 877 132 1049
spec 3035 5 3036
spec 3023 1 3037
spec 3003 17 3038
mp 887 3039 1049
mp 2831 2984 3040
intro 3041
intro 3042
gen 3043
gen 3044
gen 3045
gen 3046
gen 3047
mp 904 2823 3048
intro 3049
* 117 439
+ 3051 735
* 117 132
+ 3053 737
= 3052 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
* 132 734
+ 3062 1597
* 132 439
+ 3064 1599
= 3063 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
* 734 398
+ 3051 3073
= 3074 3054
imp 3075 89
all 3076
imp 3077 89
spec 3070 69 1049
* 439 69
+ 863 3080
* 439 70
+ 865 3082
= 3081 3083
spec 3076 70 1049
= 3074 1
* 17 580
* 117 1618
= 3088 1
* 17 581
* 117 1622
= 3091 1
* 1 3012
+ 3093 865
* 734 153
+ 3053 3095
= 1 3096
= 3096 1
+ 865 3093
+ 3053 1
+ 1 3053
= 3100 3101
spec 15 865 1049
spec 3102 3093 3103
= 3096 3100
= 3095 1
* 439 2432
* 734 2436
= 3108 1
* 1 2937
* 5 2756
= 3111 59
spec 1675 17 1676
refl 3110
law 3114
subst 3112 2937 3012 3113 3115
* 1625 17
* 1632 1
* 5 737
= 3118 3119
spec 86 1 1049
spec 85 439 3121
spec 3120 17 3122
* 571 17
* 735 117
= 3125 2458
refl 3124
law 3127
subst 3126 571 1625 1677 3128
= 1 3125
* 735 1
* 734 59
= 3131 3132
* 1597 1
* 1596 59
= 3134 3135
all 3136
spec 86 439 1049
spec 3137 1 3138
spec 3133 17 3139
subst 3130 3124 3107 3140 3128
subst 3109 3124 3117 3129 3141
subst 3109 3117 3110 3123 3142
subst 3109 3110 3093 3116 3143
= 3095 737
refl 3082
law 3146
subst 3145 70 2432 2461 3147
subst 3106 3107 3093 3144 3148
refl 3083
law 3150
subst 3105 3082 3093 3149 3151
subst 3098 3099 3094 3104 3152
subst 3097 3083 3094 3153 3151
* 17 1635
* 117 1691
= 3156 1
* 17 1625
+ 3158 865
* 117 1632
+ 3160 3053
= 3161 3101
= 3160 1
* 2432 439
* 2436 1
* 5 281
= 3165 3166
spec 85 17 3121
spec 3167 439 3168
* 70 439
* 153 734
= 3171 1674
refl 3170
law 3173
subst 3172 70 2432 2461 3174
= 1 3171
* 153 1
* 117 59
= 3177 3178
* 320 1
* 132 59
= 3180 3181
all 3182
spec 86 17 1049
spec 3183 1 3184
spec 3179 439 3185
subst 3176 3170 3158 3186 3174
subst 3163 3170 3164 3175 3187
subst 3163 3164 3093 3169 3188
refl 3159
law 3190
subst 3162 3158 3093 3189 3191
* 117 1637
+ 3160 281
= 3193 3194
spec 2477 1625 2478
spec 3195 117 3196
subst 3157 3159 3094 3192 3197
= 3091 281
refl 3090
law 3200
subst 3199 581 1635 1720 3201
subst 3092 3155 3094 3198 3202
subst 3092 3094 3083 3154 3203
= 3088 281
refl 3087
law 3206
subst 3205 580 581 1049 3207
subst 3089 3090 3083 3204 3208
* 5 3012
+ 3210 863
= 1 3088
* 17 1734
* 117 1737
= 3214 1
* 17 1731
+ 3216 863
* 117 1736
+ 3218 3051
+ 1 3051
= 3219 3220
= 3218 1
* 2561 439
* 865 1
* 17 281
= 3224 3225
all 3179
spec 86 5 1049
spec 3227 17 3228
spec 3226 439 3229
* 69 439
* 398 734
= 3232 1674
spec 2459 5 2460
refl 3231
law 3235
subst 3233 69 2561 3234 3236
= 1 3232
* 398 1
* 117 70
= 3239 3240
spec 3183 5 3184
spec 3241 439 3242
subst 3238 3231 3216 3243 3236
subst 3222 3231 3223 3237 3244
subst 3222 3223 3210 3230 3245
refl 3217
law 3247
subst 3221 3216 3210 3246 3248
* 117 1742
+ 3218 281
= 3250 3251
spec 2477 1731 2478
spec 3252 132 3253
subst 3215 3217 3211 3249 3254
subst 3205 580 1734 1773 3207
subst 3089 3213 3211 3255 3256
subst 3212 3087 3211 3257 3207
+ 863 3210
+ 3051 1
= 3260 3220
spec 15 863 1049
spec 3261 3210 3262
= 3074 3260
= 3073 1
* 439 2561
* 734 865
= 3267 1
* 5 2937
* 17 2756
= 3270 70
refl 3269
law 3272
subst 3271 2937 3012 3113 3273
* 1731 17
* 1736 1
* 17 737
= 3276 3277
spec 3227 439 3228
spec 3278 17 3279
* 568 17
* 1608 117
= 3282 2458
refl 3281
law 3284
subst 3283 568 1731 1769 3285
= 1 3282
* 1608 1
* 734 70
= 3288 3289
spec 3137 5 3138
spec 3290 17 3291
subst 3287 3281 3266 3292 3285
subst 3268 3281 3275 3286 3293
subst 3268 3275 3269 3280 3294
subst 3268 3269 3210 3274 3295
= 3073 737
refl 3080
law 3298
subst 3297 69 2561 3234 3299
subst 3265 3266 3210 3296 3300
refl 3081
law 3302
subst 3264 3080 3210 3301 3303
subst 3086 3259 3211 3263 3304
subst 3086 3211 3087 3258 3305
subst 3086 3087 3083 3209 3306
mp 3084 3085 3307
intro 3308
mp 3078 3079 3309
intro 3310
mp 3072 1049 3311
intro 3312
gen 3313
mp 584 1049 3314
intro 3315
dne 3316
mp 3061 1049 3317
intro 3318
gen 3319
mp 587 1049 3320
intro 3321
dne 3322
intro 3323
gen 3324
gen 3325
gen 3326
gen 3327
mp 878 3050 3328
intro 3329
+ 888 3073
= 3331 2832
imp 3332 89
all 3333
imp 3334 89
spec 2847 69 1049
+ 151 3080
+ 398 3082
= 3337 3338
spec 3333 70 1049
= 3331 1
* 580 17
* 1618 117
= 3343 1
* 581 17
* 1622 117
= 3346 1
+ 465 3095
= 1 3348
= 3348 1
+ 1 3095
= 3348 3351
* 1 132
= 322 3353
spec 66 117 1049
spec 3354 17 3355
refl 3338
law 3357
subst 3352 398 865 3356 3358
subst 3350 3083 3099 3152 3359
subst 3350 3099 3094 3104 3360
subst 3349 3338 3094 3361 3358
* 1635 17
* 1691 117
= 3364 1
+ 3117 398
* 1632 117
+ 3367 465
= 3368 1
+ 3093 398
* 117 734
* 5 3371
+ 3372 465
+ 3372 1
= 3373 3374
refl 3370
law 3376
subst 3375 398 865 3356 3377
+ 1 465
= 3368 3379
= 3367 1
subst 3381 3110 3093 3116 3123
refl 3366
law 3383
subst 3380 3117 3093 3382 3384
subst 3369 3370 3094 3378 3385
* 1691 1
+ 3118 322
= 3387 3388
* 1704 1
* 1703 1
+ 3391 59
= 3390 3392
all 3393
spec 80 1625 1049
spec 3394 117 3395
spec 3389 17 3396
subst 3365 3366 3094 3386 3397
= 3346 2458
refl 3345
law 3400
subst 3399 581 1635 1720 3401
subst 3347 3363 3094 3398 3402
subst 3347 3094 3338 3362 3403
= 3343 2458
refl 3342
law 3406
subst 3405 580 581 1049 3407
subst 3344 3345 3338 3404 3408
= 1 3343
* 1734 17
* 1737 117
= 3412 1
+ 3275 151
* 1736 117
+ 3415 888
= 3416 1
+ 3210 151
* 17 3371
+ 3419 888
+ 3419 1
= 3420 3421
= 571 1625
spec 66 132 1049
spec 3423 17 3424
refl 3418
law 3426
subst 3422 151 863 3425 3427
+ 1 888
= 3416 3429
= 3415 1
subst 3431 3269 3210 3274 3280
refl 3414
law 3433
subst 3430 3275 3210 3432 3434
subst 3417 3418 3211 3428 3435
* 1737 1
+ 3276 571
= 3437 3438
* 1756 1
* 1755 1
+ 3441 59
= 3440 3442
all 3443
spec 80 1731 1049
spec 3444 132 3445
spec 3439 17 3446
subst 3413 3414 3211 3436 3447
subst 3405 580 1734 1773 3407
subst 3344 3411 3211 3448 3449
subst 3410 3342 3211 3450 3407
+ 1 3073
= 3331 3452
refl 3337
law 3454
subst 3453 151 863 3425 3455
subst 3341 3081 3259 3304 3456
subst 3341 3259 3211 3263 3457
subst 3341 3211 3342 3451 3458
subst 3341 3342 3338 3409 3459
mp 3339 3340 3460
intro 3461
mp 3335 3336 3462
intro 3463
mp 2849 1049 3464
intro 3465
gen 3466
mp 584 1049 3467
intro 3468
dne 3469
mp 2839 1049 3470
intro 3471
gen 3472
mp 587 1049 3473
intro 3474
dne 3475
intro 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 862 3330 3481
intro 3482
imp 916 271
spec 273 5 1049
spec 3484 1 3485
mp 269 3486 1049
imp 196 1960
imp 1960 196
imp 3489 89
imp 3488 3490
= 227 117
imp 3492 89
all 3493
imp 3494 89
imp 196 3495
imp 3495 196
imp 3497 89
imp 3496 3498
imp 3499 89
imp 916 3500
= 70 132
imp 3502 89
all 3503
imp 3504 89
imp 196 3505
imp 3505 196
imp 3507 89
imp 3506 3508
imp 3509 89
imp 824 3510
all 3511
spec 802 5 1049
spec 3512 226 3513
spec 3501 1 3514
mp 269 3515 1049
mp 3488 1049 1049
intro 3517
intro 3518
mp 3491 3516 3519
intro 3520
dne 3521
mp 196 3522 1049
mp 1960 1985 3523
mp 945 1049 3524
intro 3525
mp 197 3487 3526
intro 3527
gen 3528
intro 3529
mp 843 1049 3530
= 0 51
= 241 51
imp 3533 89
all 3534
imp 3535 89
imp 1080 89
imp 347 3537
spec 194 0 1049
spec 3538 51 3539
spec 245 0 1049
mp 3536 3540 3541
imp 916 196
all 3543
imp 945 3544
imp 3544 945
imp 3546 89
imp 3545 3547
spec 838 5 1049
mp 3545 1049 1049
intro 3550
intro 3551
mp 3548 3549 3552
intro 3553
dne 3554
mp 945 3555 1049
spec 3543 1 3556
mp 269 3557 1049
subst 248 1 0 3558 1101
subst 1080 1 51 2805 3559
mp 3532 3542 3560
mp 89 1049 3561
intro 3562
gen 3563
mp 2139 2141 3564
intro 3565
dne 3566
intro 3567
intro 3568
mp 844 3531 3569
intro 3570
gen 3571
mp 848 3483 3572
intro 3573
+ 117 69
+ 0 70
= 3575 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 533 196
all 3584
imp 347 3585
imp 3583 3586
spec 830 1 1049
spec 829 0 3588
spec 3587 226 3589
mp 1446 3590 2012
= 2327 226
spec 251 51 1049
mp 3592 3593 2347
intro 3594
mp 253 3591 3595
intro 3596
mp 834 1049 3597
spec 3543 1 1049
mp 269 3599 1049
subst 1291 1 0 3600 2184
mp 1931 1049 3601
intro 3602
gen 3603
mp 2139 2141 3604
intro 3605
dne 3606
mp 1446 1924 3607
mp 231 1923 3608
intro 3609
mp 835 3598 3610
intro 3611
gen 3612
mp 839 3574 3613
intro 3614
= 460 17
imp 3616 89
all 3617
imp 3618 89
= 174 132
imp 3620 89
all 3621
imp 3622 89
imp 397 109
imp 3623 3624
imp 657 3625
all 3626
spec 647 5 1049
spec 3627 1 3628
spec 645 17 3629
+ 439 153
= 3631 534
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
+ 734 322
= 321 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
+ 734 320
= 3647 323
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 330
imp 3646 3655
+ 117 737
= 1622 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
= 1622 880
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 887 3671
imp 3664 3672
all 3673
all 3674
spec 669 5 1049
spec 3675 1 3676
spec 667 117 3677
spec 3656 17 3678
imp 387 2094
= 495 439
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 372 3685
imp 3686 89
imp 393 3687
imp 3688 89
imp 3680 3689
imp 3690 89
= 331 3639
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3691 3698
= 1 439
imp 388 3700
= 522 734
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 433 3706
imp 3707 89
imp 420 3708
imp 3709 89
imp 3701 3710
imp 3711 89
+ 1596 281
= 304 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3712 3720
all 3721
spec 544 117 1049
spec 3722 5 3723
spec 3699 1 3724
mp 824 3725 1049
mp 2177 3679 3726
mp 3638 3727 1049
mp 541 3630 3728
mp 821 1049 1049
intro 3730
intro 3731
mp 823 1049 3732
intro 3733
dne 3734
= 241 350
imp 3736 89
all 3737
imp 3738 89
= 241 437
imp 3740 89
all 3741
imp 3742 89
= 438 5
imp 3744 89
all 3745
imp 3746 89
imp 3747 347
imp 3743 3748
imp 113 347
imp 420 3750
all 3751
spec 130 51 1049
spec 3752 173 3753
spec 3749 5 3754
= 2 117
imp 3756 89
all 3757
imp 3758 89
imp 102 245
spec 180 0 1049
spec 3760 17 3761
spec 102 17 1049
mp 3759 3762 3763
mp 3739 3755 3764
mp 3619 3765 1049
mp 420 3735 3766
mp 433 1049 1049
intro 3768
intro 3769
mp 819 3767 3770
intro 3771
dne 3772
mp 433 3729 3773
mp 3619 3774 1049
intro 3775
gen 3776
intro 3777
intro 3778
gen 3779
gen 3780
gen 3781
mp 831 3615 3782
intro 3783
+ 132 153
= 3785 305
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
+ 0 322
= 331 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 293
spec 318 5 1049
spec 3801 17 3802
+ 439 320
= 3804 323
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 17 568
= 3812 581
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 657 3819
all 3820
spec 342 5 1049
spec 3821 1 3822
spec 340 17 3823
+ 439 322
= 331 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 506 3832
spec 2116 5 2117
spec 3833 1 3834
mp 533 3835 1049
mp 541 3824 3836
subst 3811 1 0 1049 3837
mp 3792 3803 3838
intro 3839
mp 795 1049 3840
imp 387 196
= 495 0
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 372 3847
imp 3848 89
imp 393 3849
imp 3850 89
imp 3842 3851
imp 3852 89
imp 3853 89
all 3854
imp 787 89
all 3856
imp 3857 89
spec 554 0 1049
spec 3858 5 3859
= 117 0
imp 3861 196
= 241 132
imp 3863 89
all 3864
imp 3865 89
+ 322 5
= 3867 0
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 397 3872
imp 3873 89
imp 3866 3874
imp 3875 89
imp 3862 3876
imp 3877 89
imp 3878 196
spec 789 17 1049
spec 3879 1 3880
mp 3853 3881 1049
= 3804 3793
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 109
imp 109 3889
imp 3891 89
imp 3890 3892
= 17 132
imp 3861 3894
= 460 132
imp 3896 89
all 3897
imp 3898 89
+ 322 117
= 3900 439
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3866 3907
imp 3908 89
imp 3895 3909
imp 3910 89
+ 734 568
+ 0 571
= 3912 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 481
imp 481 3920
imp 3922 89
imp 3921 3923
imp 3924 89
imp 3878 3925
imp 3911 3926
= 5 439
imp 698 3928
= 709 734
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 708 3934
imp 3935 89
imp 704 3936
imp 3937 89
imp 3929 3938
imp 3939 89
imp 698 196
= 722 0
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 474 3946
imp 3947 89
imp 704 3948
imp 3949 89
imp 3941 3950
imp 3951 89
+ 1596 735
+ 0 737
= 3953 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 109
imp 109 3961
imp 3963 89
imp 3962 3964
imp 3965 89
imp 3952 3966
imp 3940 3967
all 3968
= 439 0
= 5 734
imp 3970 3971
= 241 734
imp 3973 89
all 3974
imp 3975 89
= 174 734
imp 3977 89
all 3978
imp 3979 89
+ 737 17
= 3981 1596
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3976 3988
imp 3989 89
imp 3972 3990
imp 3991 89
imp 3970 520
= 7 734
imp 3994 89
all 3995
imp 3996 89
+ 737 5
= 3998 117
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 3976 4005
imp 4006 89
imp 3993 4007
imp 4008 89
+ 2869 1597
+ 132 1599
= 4010 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 109
imp 109 4018
imp 4020 89
imp 4019 4021
imp 4022 89
imp 4009 4023
imp 3992 4024
all 4025
all 4026
= 734 0
imp 4028 699
= 241 1596
imp 4030 89
all 4031
imp 4032 89
= 174 1596
imp 4034 89
all 4035
imp 4036 89
+ 1599 17
= 4038 132
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4033 4045
imp 4046 89
imp 4029 4047
imp 4048 89
imp 4028 520
= 7 1596
imp 4051 89
all 4052
imp 4053 89
+ 1599 5
= 4055 117
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4033 4062
imp 4063 89
imp 4050 4064
imp 4065 89
+ 132 2872
= 3004 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 109
imp 109 4074
imp 4076 89
imp 4075 4077
imp 4078 89
imp 4066 4079
imp 4049 4080
all 4081
all 4082
all 4083
spec 756 17 1049
spec 4084 117 4085
spec 4027 0 4086
spec 3969 5 4087
spec 3927 1 4088
mp 770 4089 1049
mp 3853 4090 1049
mp 3890 1049 1049
intro 4092
intro 4093
mp 3893 4091 4094
intro 4095
dne 4096
= 281 132
imp 4098 89
all 4099
imp 4100 89
= 322 5
imp 4102 89
all 4103
imp 4104 89
= 3812 3913
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4105 4112
spec 600 17 1049
spec 4113 117 4114
mp 4101 4115 1049
mp 3889 4097 4116
subst 481 1 0 3882 4117
mp 388 1049 4118
intro 4119
gen 4120
mp 3855 3860 4121
intro 4122
dne 4123
intro 4124
mp 796 3841 4125
intro 4126
intro 4127
gen 4128
gen 4129
gen 4130
mp 803 3784 4131
intro 4132
= 0 0
imp 388 4134
+ 70 0
= 4136 0
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 420 4141
imp 4142 89
imp 420 4143
imp 4144 89
imp 4135 4145
imp 4146 89
= 759 0
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 642 4152
imp 4153 89
imp 393 4154
imp 4155 89
imp 389 4156
imp 4157 89
imp 3853 109
imp 4158 4159
imp 3861 388
+ 322 17
= 4162 0
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 3623 4167
imp 4168 89
imp 3866 4169
imp 4170 89
imp 4161 4171
imp 4172 89
imp 3878 109
imp 4173 4174
all 4175
all 4160
all 4177
spec 775 0 1049
spec 4178 5 4179
spec 4176 1 4180
spec 4160 0 4181
mp 787 4182 1049
refl 0
law 4184
intro 4185
mp 4135 1049 4186
mp 420 1049 1049
+ 1081 0
= 4189 0
spec 4138 0 1049
+ 1082 0
= 4192 1
= 4192 2351
refl 4189
law 4195
subst 4194 1081 0 1108 4196
subst 4193 1111 0 1118 4197
mp 4190 4191 4198
intro 4199
mp 4140 4188 4200
intro 4201
intro 4202
mp 4144 4187 4203
intro 4204
mp 4147 4183 4205
intro 4206
gen 4207
gen 4208
mp 790 4133 4209
intro 4210
imp 387 89
imp 3899 761
imp 4213 89
= 4162 439
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 3623 4219
imp 4220 89
= 117 17
imp 464 4216
imp 4223 89
imp 4222 89
imp 109 4225
= 438 439
imp 4227 89
all 4228
imp 4229 89
+ 320 117
= 4231 439
imp 4232 89
imp 4230 4233
imp 4234 89
+ 440 1
= 4236 734
imp 4237 89
all 4238
imp 4239 89
+ 2937 132
= 4241 734
imp 4242 89
imp 4240 4243
imp 4244 89
+ 568 1
= 4246 734
imp 4247 89
imp 3997 4248
imp 4249 89
= 132 1
imp 4251 89
imp 37 4252
imp 4253 89
imp 4250 4254
imp 4245 4255
s 734
+ 4257 1
= 4258 1596
imp 4259 89
all 4260
imp 4261 89
+ 2756 439
= 4263 1596
imp 4264 89
imp 4262 4265
imp 4266 89
+ 735 1
= 4268 1596
imp 4269 89
imp 4054 4270
imp 4271 89
= 439 1
imp 4273 89
imp 480 4274
imp 4275 89
imp 4272 4276
imp 4267 4277
all 4278
= 460 2869
imp 4280 89
all 4281
imp 4282 89
* 1596 132
+ 4284 17
= 4285 2869
imp 4286 89
imp 4283 4287
imp 4288 89
= 7 2869
imp 4290 89
all 4291
imp 4292 89
+ 1597 1
= 4294 2869
imp 4295 89
imp 4293 4296
imp 4297 89
= 132 5
imp 4299 482
imp 4300 89
imp 4298 4301
imp 4289 4302
all 4303
all 4304
= 460 2900
imp 4306 89
all 4307
imp 4308 89
* 2869 117
+ 4310 17
= 4311 2900
imp 4312 89
imp 4309 4313
imp 4314 89
= 7 2900
imp 4316 89
all 4317
imp 4318 89
+ 2870 1
= 4320 2900
imp 4321 89
imp 4319 4322
imp 4323 89
imp 4324 484
imp 4315 4325
all 4326
all 4327
all 4328
v n10
= 466 4330
imp 4331 89
imp 464 4332
imp 4333 89
= 475 4330
imp 4335 89
imp 474 4336
imp 4337 89
imp 4338 484
imp 4334 4339
all 4340
all 4341
all 4342
all 4343
spec 491 439 1049
spec 4344 132 4345
spec 4329 5 4346
spec 4305 117 4347
spec 4279 1 4348
spec 4256 17 4349
mp 4235 4350 1049
mp 4224 4351 1049
mp 4222 1049 1049
intro 4353
intro 4354
mp 4226 4352 4355
intro 4356
dne 4357
intro 4358
mp 464 1049 1049
mp 4215 4360 1049
intro 4361
mp 4224 4359 4362
mp 4222 1049 4363
intro 4364
gen 4365
mp 4217 1049 4366
intro 4367
dne 4368
intro 4369
mp 4218 1049 1049
intro 4371
intro 4372
mp 4220 1049 4373
intro 4374
dne 4375
mp 4218 4370 4376
intro 4377
mp 3623 1049 1049
intro 4379
intro 4380
mp 4220 1049 4381
intro 4382
dne 4383
mp 3623 4378 4384
intro 4385
= 5 132
imp 3861 4387
imp 3866 4221
imp 4389 89
imp 4388 4390
mp 4389 1049 1049
intro 4392
intro 4393
mp 4391 1049 4394
intro 4395
dne 4396
= 0 117
imp 4398 89
= 2 132
imp 4400 89
all 4401
imp 4402 89
imp 3537 347
imp 102 4404
spec 215 0 1049
spec 4405 117 4406
spec 102 117 1049
mp 4403 4407 4408
subst 196 0 117 1049 4185
mp 3861 1049 4410
intro 4411
mp 4399 4409 4412
mp 3866 4397 4413
mp 4221 4386 4414
intro 4415
mp 3899 1049 1049
mp 760 4417 1049
intro 4418
mp 4214 4416 4419
mp 37 1049 4420
intro 4421
gen 4422
mp 762 1049 4423
intro 4424
dne 4425
intro 4426
mp 763 1049 1049
intro 4428
intro 4429
mp 765 1049 4430
intro 4431
dne 4432
mp 763 4427 4433
intro 4434
mp 642 1049 1049
intro 4436
intro 4437
mp 765 1049 4438
intro 4439
dne 4440
mp 642 4435 4441
intro 4442
mp 767 1049 1049
intro 4444
intro 4445
mp 769 1049 4446
intro 4447
dne 4448
= 0 17
imp 4450 89
spec 4405 17 4406
mp 3759 4452 3763
subst 196 0 17 1049 4185
mp 387 1049 4454
intro 4455
mp 4451 4453 4456
mp 393 4449 4457
mp 766 4443 4458
mp 109 1049 4459
intro 4460
mp 494 1049 1049
intro 4462
intro 4463
mp 505 1049 4464
intro 4465
dne 4466
mp 387 4467 1049
subst 248 1 117 4468 1101
mp 758 1049 1049
intro 4470
intro 4471
mp 769 1049 4472
intro 4473
dne 4474
mp 387 4475 1049
subst 481 117 1 4469 4476
mp 109 1049 4477
intro 4478
mp 4212 4461 4479
intro 4480
dne 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
gen 4487
mp 776 4211 4488
intro 4489
imp 698 89
= 2985 2851
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 460 734
imp 4499 89
all 4500
imp 4501 89
imp 3997 481
imp 4502 4503
imp 4498 4504
imp 4054 109
imp 4037 4506
imp 2889 4507
all 4508
spec 647 132 1049
spec 4509 5 4510
spec 4505 1 4511
= 736 880
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
+ 439 737
= 879 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
+ 734 1599
= 2985 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
= 1838 2851
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 4498
imp 4535 4543
= 3004 2882
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 2889 4551
imp 3011 4552
all 4553
spec 2931 5 2932
spec 4554 117 4555
spec 4544 1 4556
imp 3970 2094
= 3998 439
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 3997 4563
imp 4564 89
imp 3976 4565
imp 4566 89
imp 4558 4567
imp 4568 89
+ 17 1597
= 4570 4528
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4569 4577
spec 3722 132 3723
spec 4578 5 4579
mp 720 4580 1049
mp 4527 4557 4581
+ 439 1597
= 4583 2851
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 4542
imp 1846 4591
= 2947 2882
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 2889 4599
imp 2954 4600
all 4601
spec 2931 117 2932
spec 4602 17 4603
spec 4592 1 4604
mp 745 4605 1049
+ 17 735
= 4607 738
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
+ 117 1597
= 4615 2851
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
= 4570 2986
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4622 4629
+ 17 2870
= 4631 2873
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 2889 4638
all 4639
spec 342 132 1049
spec 4640 1 4641
spec 4630 17 4642
imp 3970 493
= 3998 132
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 3997 4649
imp 4650 89
imp 3976 4651
imp 4652 89
imp 4644 4653
imp 4654 89
= 4570 1839
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4655 4662
spec 2116 132 2117
spec 4663 1 4664
mp 733 4665 1049
mp 4614 4643 4666
mp 3671 4606 4667
mp 4519 4582 4668
mp 887 4512 4669
mp 717 1049 1049
intro 4671
intro 4672
mp 719 1049 4673
intro 4674
dne 4675
= 0 132
imp 4677 89
= 2 439
imp 4679 89
all 4680
imp 4681 89
spec 4405 132 4406
spec 102 132 1049
mp 4682 4683 4684
subst 196 0 132 1049 4185
mp 698 1049 4686
intro 4687
mp 4678 4685 4688
mp 704 4676 4689
mp 708 1049 1049
intro 4691
intro 4692
mp 715 4690 4693
intro 4694
dne 4695
mp 708 4670 4696
mp 730 1049 1049
intro 4698
intro 4699
mp 732 1049 4700
intro 4701
dne 4702
mp 704 4703 4689
mp 474 1049 1049
intro 4705
intro 4706
mp 728 4704 4707
intro 4708
dne 4709
mp 474 4697 4710
mp 109 1049 4711
intro 4712
mp 721 1049 1049
intro 4714
intro 4715
mp 732 1049 4716
intro 4717
dne 4718
mp 698 4719 1049
subst 248 1 17 4720 1101
+ 439 681
+ 132 48
= 4722 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 4222
imp 4222 4730
imp 4732 89
imp 4731 4733
+ 734 681
= 4735 683
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 4251
imp 4251 4742
imp 4744 89
imp 4743 4745
imp 4746 89
spec 696 117 1049
spec 4747 17 4748
mp 4731 1049 1049
intro 4750
intro 4751
mp 4734 4749 4752
intro 4753
dne 4754
+ 734 69
+ 439 70
= 4756 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
subst 4764 132 0 1049 1049
mp 4730 4755 4765
subst 4251 17 1 4721 4766
mp 700 1049 1049
intro 4768
intro 4769
mp 719 1049 4770
intro 4771
dne 4772
mp 698 4773 1049
subst 481 117 1 4767 4774
mp 109 1049 4775
intro 4776
mp 4491 4713 4777
intro 4778
dne 4779
intro 4780
mp 746 1049 4781
= 879 738
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 736 3657
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
= 1838 4011
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4498 4542
imp 4803 4804
spec 4602 5 4603
spec 4805 17 4806
= 4570 4011
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4498 4814
spec 4640 5 4641
spec 4815 117 4816
mp 4527 4817 4581
mp 4796 4807 4818
refl 5
law 4820
subst 520 5 1 1049 4821
subst 4662 1 5 4822 4666
mp 4789 4819 4823
intro 4824
mp 747 4782 4825
intro 4826
intro 4827
intro 4828
gen 4829
gen 4830
gen 4831
gen 4832
gen 4833
mp 757 4490 4834
intro 4835
* 0 17
+ 132 4837
= 4838 1
= 682 1
+ 17 0
add0 17
law 4842
= 682 118
spec 49 1 1049
refl 683
law 4846
subst 4844 48 0 4845 4847
subst 4840 4841 17 4843 4848
subst 4839 683 17 4849 1049
= 1 4838
+ 117 0
add0 117
law 4853
= 4838 133
spec 49 5 1049
refl 682
law 4857
subst 4855 681 0 4856 4858
subst 4839 4852 117 4854 4859
subst 4851 682 117 4860 4858
subst 4251 682 17 4850 4861
mp 4222 1049 4862
intro 4863
gen 4864
mp 686 1049 4865
intro 4866
dne 4867
mp 37 1049 4868
intro 4869
gen 4870
mp 689 1049 4871
intro 4872
dne 4873
intro 4874
mp 691 1049 4875
+ 132 681
= 4877 683
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
+ 17 681
= 4885 683
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
spec 679 0 1049
spec 4892 5 4893
subst 4884 5 1 1049 4894
intro 4895
mp 692 4876 4896
intro 4897
gen 4898
gen 4899
mp 697 4836 4900
intro 4901
+ 5 1082
+ 5 70
= 4903 4904
imp 4905 89
all 4906
imp 4907 89
spec 676 0 1049
+ 1 1081
= 4910 4910
spec 4906 0 1049
refl 4910
law 4913
mp 4911 4912 4914
intro 4915
mp 4908 4909 4916
intro 4917
gen 4918
gen 4919
mp 680 4902 4920
intro 4921
= 4583 4011
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
+ 439 2872
= 2947 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
+ 2869 2901
+ 734 2903
= 4937 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
* 2869 138
+ 1596 4946
= 4947 4929
imp 4948 89
all 4949
imp 4950 89
spec 4943 140 1049
* 1596 140
+ 734 4953
* 1596 25
+ 132 4955
= 4954 4956
spec 4949 25 1049
= 4947 1
+ 1862 1597
* 2869 132
+ 1596 4961
* 2869 17
+ 4962 4963
= 4964 1
+ 439 2955
+ 4966 1597
+ 734 4310
+ 4968 4963
= 4969 1
+ 4583 2955
+ 734 4963
+ 4972 4310
= 4973 1
+ 4011 2955
+ 3004 4310
= 4976 1
* 1 1596
+ 1703 132
+ 4978 4979
* 2869 140
+ 439 4981
= 1 4982
= 4982 1
+ 4978 1703
+ 132 4985
* 5 2869
* 117 2869
+ 4987 4988
+ 439 4989
= 4990 1
+ 132 1703
+ 4978 4992
+ 439 4988
+ 4987 4994
+ 4987 1
= 4995 4996
spec 1746 1703 1747
refl 4993
law 4999
subst 4997 4992 4979 4998 5000
+ 439 4996
+ 4987 1744
= 5002 5003
+ 734 8
+ 734 1
+ 5 5006
= 5005 5007
all 5008
spec 34 132 1049
spec 5009 4978 5010
spec 5004 1703 5011
subst 4991 4993 4980 5001 5012
= 4982 1744
= 4981 1
* 1596 42
* 2869 629
= 5017 1
+ 1599 2955
+ 2870 4310
= 5020 1
+ 4978 2955
+ 4987 4310
= 5023 4996
* 1 2869
= 2872 5025
spec 66 1596 1049
spec 5026 17 5027
refl 5022
law 5029
subst 5024 2955 1703 5028 5030
+ 1 4310
= 5020 5032
spec 5026 1 5027
refl 5019
law 5035
subst 5033 1599 4978 5034 5036
subst 5021 5022 4985 5031 5037
* 2869 8
+ 2870 2872
= 5039 5040
* 2900 8
+ 2901 2903
= 5042 5043
all 5044
spec 74 1596 1049
spec 5045 1 5046
spec 5041 17 5047
subst 5018 5019 4985 5038 5048
= 4981 2872
= 118 1713
spec 15 17 1049
spec 5051 1 5052
refl 4955
law 5054
subst 5050 25 42 5053 5055
subst 5015 5016 4985 5049 5056
refl 4956
law 5058
subst 5014 4955 4985 5057 5059
subst 4984 4986 4980 5013 5060
subst 4983 4956 4980 5061 5059
+ 4978 132
+ 5063 1703
+ 4987 439
+ 5065 4988
= 5066 1
+ 5065 1
= 5068 5003
* 17 2900
+ 5070 5
+ 5071 1
+ 5070 8
= 5072 5073
all 5074
spec 23 4978 1049
spec 5075 132 5076
spec 5069 1703 5077
subst 5067 4993 4980 5001 5078
+ 5063 2955
+ 5065 4310
= 5081 5068
refl 5080
law 5083
subst 5082 2955 1703 5028 5084
= 4976 5032
= 3004 1
+ 132 4978
spec 1746 4978 1747
= 3004 1744
refl 4011
law 5091
subst 5090 1599 4978 5034 5092
subst 5087 5088 5063 5089 5093
refl 4975
law 5095
subst 5086 4011 5063 5094 5096
subst 4977 5080 5064 5085 5097
subst 4977 5064 4980 5079 5098
subst 4977 4980 4956 5062 5099
= 4973 5032
refl 4971
law 5102
subst 5101 4583 4011 1049 5103
subst 4974 4975 4956 5100 5104
* 5 1596
+ 1703 439
+ 5106 5107
= 1 4973
+ 5106 439
+ 5110 1703
* 17 2869
+ 5112 734
+ 5113 4988
= 5114 1
+ 439 1703
+ 5106 5116
+ 734 4988
+ 5112 5118
+ 5112 1
= 5119 5120
+ 1 734
= 5006 5122
spec 15 439 1049
spec 5123 1703 5124
refl 5117
law 5126
subst 5121 5116 5107 5125 5127
+ 5113 1
+ 5112 5006
= 5129 5130
* 117 2900
+ 5132 5
+ 5133 1
+ 5132 8
= 5134 5135
all 5136
spec 23 5106 1049
spec 5137 439 5138
spec 5131 1703 5139
subst 5115 5117 5108 5128 5140
+ 5110 2955
+ 5113 4310
= 5143 5129
refl 5142
law 5145
subst 5144 2955 1703 5028 5146
= 4972 1
+ 439 5106
spec 5123 5106 5124
= 4972 5006
spec 5026 5 5027
refl 4583
law 5153
subst 5151 1597 5106 5152 5154
subst 5148 5149 5110 5150 5155
subst 5101 4583 5110 5156 5103
subst 4974 5142 5111 5147 5157
subst 4974 5111 5108 5141 5158
subst 5109 4971 5108 5159 5103
+ 5107 5106
+ 4988 734
+ 5162 5112
= 5163 1
+ 1703 5110
+ 4988 5120
+ 4988 1
+ 5112 5167
= 5166 5168
* 132 2900
+ 5170 8
+ 5170 1
+ 5 5172
= 5171 5173
all 5174
spec 34 1703 1049
spec 5175 5106 5176
spec 5169 439 5177
+ 1703 5149
+ 734 5112
+ 4988 5180
= 5181 5167
refl 5179
law 5183
subst 5182 5149 5110 5150 5184
+ 5162 1
+ 4988 5006
= 5186 5187
+ 5170 5
+ 5189 1
= 5190 5171
all 5191
spec 23 1703 1049
spec 5192 439 5193
spec 5188 5106 5194
subst 5164 5179 5165 5185 5195
subst 5164 5165 5108 5178 5196
+ 5107 1597
+ 5162 4963
= 5199 5186
refl 5198
law 5201
subst 5200 1597 5106 5152 5202
+ 1 4963
= 4969 5204
= 4968 1
= 4968 5006
refl 4966
law 5208
subst 5207 2955 1703 5028 5209
subst 5206 5116 5107 5125 5210
refl 4967
law 5212
subst 5205 4966 5107 5211 5213
subst 4970 5198 5161 5203 5214
subst 4970 5161 5108 5197 5215
subst 4970 5108 4971 5160 5216
subst 4970 4971 4956 5105 5217
= 4964 5204
refl 4960
law 5220
subst 5219 1862 4966 1049 5221
subst 4965 4967 4956 5218 5222
+ 1755 734
+ 5106 5224
= 1 4964
+ 5224 5106
* 132 2869
+ 5228 1596
+ 5229 5112
= 5230 1
+ 5106 734
+ 1755 5232
+ 5228 5120
+ 5228 1
+ 5112 5235
= 5234 5236
* 439 2900
+ 5238 8
+ 5238 1
+ 5 5240
= 5239 5241
all 5242
spec 34 1755 1049
spec 5243 5106 5244
spec 5237 734 5245
+ 734 5106
+ 1755 5247
+ 1596 5112
+ 5228 5249
= 5250 5235
+ 1596 1
+ 1 1596
= 5252 5253
spec 15 734 1049
spec 5254 5106 5255
refl 5248
law 5257
subst 5251 5247 5232 5256 5258
+ 5229 1
+ 5228 5252
= 5260 5261
+ 5238 5
+ 5263 1
= 5264 5239
all 5265
spec 23 1755 1049
spec 5266 734 5267
spec 5262 5106 5268
subst 5231 5248 5233 5259 5269
subst 5231 5233 5225 5246 5270
+ 5224 1597
+ 5229 4963
= 5273 5260
refl 5272
law 5275
subst 5274 1597 5106 5152 5276
= 4962 1
+ 734 1755
spec 5254 1755 5255
= 4962 5252
spec 5026 117 5027
refl 1862
law 5283
subst 5281 1861 1755 5282 5284
subst 5278 5279 5224 5280 5285
subst 5219 1862 5224 5286 5221
subst 4965 5272 5227 5277 5287
subst 4965 5227 5225 5271 5288
subst 5226 4960 5225 5289 5221
+ 5106 1755
+ 734 5291
+ 5112 5228
+ 1596 5293
= 5294 1
+ 5106 5279
+ 1596 5228
+ 5112 5297
= 5298 5120
refl 5296
law 5300
subst 5299 5279 5224 5280 5301
+ 1596 5120
+ 5112 5252
= 5303 5304
+ 2869 8
+ 2869 1
+ 5 5307
= 5306 5308
all 5309
spec 34 734 1049
spec 5310 5106 5311
spec 5305 1755 5312
subst 5295 5296 5225 5302 5313
= 4947 5252
= 4946 1
* 1596 629
* 2869 567
= 5318 1
+ 1597 1861
+ 4963 4961
= 5321 1
+ 5106 1861
+ 5112 4961
= 5324 5120
refl 5323
law 5326
subst 5325 1861 1755 5282 5327
+ 1 4961
= 5321 5329
refl 5320
law 5331
subst 5330 1597 5106 5152 5332
subst 5322 5323 5291 5328 5333
* 2869 25
+ 4963 2872
= 5335 5336
spec 5045 5 5046
spec 5337 117 5338
subst 5319 5320 5291 5334 5339
= 4946 2872
spec 1654 5 1655
refl 4953
law 5343
subst 5341 140 629 5342 5344
subst 5316 5317 5291 5340 5345
refl 4954
law 5347
subst 5315 4953 5291 5346 5348
subst 4959 5292 5225 5314 5349
subst 4959 5225 4960 5290 5350
subst 4959 4960 4956 5223 5351
mp 4957 4958 5352
intro 5353
mp 4951 4952 5354
intro 5355
mp 4945 1049 5356
intro 5357
gen 5358
mp 4925 1049 5359
intro 5360
dne 5361
mp 4936 1049 5362
intro 5363
gen 5364
mp 4928 1049 5365
intro 5366
dne 5367
mp 4803 1049 5368
intro 5369
gen 5370
mp 584 1049 5371
intro 5372
dne 5373
mp 4796 1049 5374
intro 5375
gen 5376
mp 587 1049 5377
intro 5378
dne 5379
intro 5380
intro 5381
gen 5382
gen 5383
gen 5384
gen 5385
mp 670 4922 5386
intro 5387
= 8 117
imp 5389 89
all 5390
imp 5391 89
imp 5392 481
imp 126 5393
spec 219 5 1049
spec 5394 1 5395
+ 5 132
= 460 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 126
imp 664 5402
+ 5 439
= 174 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 113
imp 887 5409
all 5410
spec 637 17 1049
spec 5411 5 5412
spec 5403 1 5413
mp 330 5414 1049
= 118 629
imp 5416 89
all 5417
imp 5418 89
= 133 5
imp 5420 89
all 5421
imp 5422 89
= 460 5
imp 5424 89
all 5425
imp 5426 89
imp 5423 5427
imp 3899 5428
= 438 17
imp 5430 89
all 5431
imp 5432 89
imp 113 3747
imp 5433 5434
all 5435
spec 130 6 1049
spec 5436 17 5437
spec 5429 42 5438
mp 642 5439 1049
= 25 42
spec 5417 1 1049
mp 5441 5442 5053
intro 5443
mp 5419 5440 5444
mp 633 5415 5445
mp 113 5396 5446
= 7 570
imp 5448 89
all 5449
imp 5450 89
= 174 5397
imp 5452 89
all 5453
imp 5454 89
imp 5455 113
imp 657 5456
spec 5411 1 5412
spec 5457 5 5458
+ 132 571
= 3812 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 664 5467
= 4607 3657
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 887 5475
all 5476
spec 342 17 1049
spec 5477 5 5478
spec 5468 1 5479
mp 330 5480 1049
mp 339 5459 5481
= 118 570
imp 5483 89
all 5484
imp 5485 89
imp 5423 191
imp 3623 5487
+ 5 17
imp 113 5427
imp 3619 5490
all 5491
spec 130 198 1049
spec 5492 17 5493
spec 5488 5489 5494
mp 372 5495 1049
= 18 5489
spec 5484 5 1049
spec 5051 5 5052
mp 5497 5498 5499
intro 5500
mp 5486 5496 5501
mp 5451 5482 5502
mp 209 5447 5503
intro 5504
intro 5505
intro 5506
gen 5507
gen 5508
gen 5509
mp 648 5388 5510
intro 5511
= 174 17
imp 5513 89
all 5514
imp 5515 89
spec 186 5 1049
+ 629 1
= 5518 17
imp 5519 89
all 5520
imp 5521 89
= 460 567
imp 5523 89
all 5524
imp 5525 89
+ 567 1
= 5527 5
imp 5528 89
all 5529
imp 5530 89
imp 5531 5427
imp 5526 5532
spec 5436 42 5437
spec 5533 5 5534
mp 633 5535 1049
imp 191 5531
imp 657 5537
+ 17 439
+ 5539 1
= 5540 5
imp 5541 89
all 5542
imp 5543 89
imp 191 5544
imp 887 5545
all 5546
spec 627 17 1049
spec 5547 1 5548
spec 5538 5 5549
mp 339 5550 5481
imp 126 89
imp 5552 372
spec 435 5 1049
spec 5553 1 5554
mp 205 5555 1049
mp 433 5551 5556
mp 5522 5536 5557
mp 5516 5517 5558
intro 5559
dne 5560
intro 5561
intro 5562
gen 5563
gen 5564
gen 5565
mp 638 5512 5566
intro 5567
= 25 173
imp 5569 89
all 5570
imp 5571 89
= 118 350
imp 5573 89
all 5574
imp 5575 89
imp 5427 126
imp 5576 5577
= 133 17
imp 5579 89
all 5580
imp 5581 89
imp 113 5423
imp 5582 5583
all 5584
spec 130 5 1049
spec 5585 6 5586
spec 5578 1 5587
spec 107 5 1049
mp 5572 5588 5589
mp 191 5590 1049
= 1660 17
imp 5592 89
all 5593
imp 5594 89
= 164 17
imp 5596 89
all 5597
imp 5598 89
= 1660 140
imp 5600 89
all 5601
imp 5602 89
+ 132 439
+ 5604 1
= 5605 138
imp 5606 89
all 5607
imp 5608 89
= 139 5
imp 5610 89
all 5611
imp 5612 89
= 5605 5
imp 5614 89
all 5615
imp 5616 89
imp 5613 5617
imp 5609 5618
+ 439 734
+ 5620 1
= 5621 17
imp 5622 89
all 5623
imp 5624 89
= 5621 5
imp 5626 89
all 5627
imp 5628 89
imp 113 5629
imp 5625 5630
all 5631
spec 130 570 1049
spec 5632 25 5633
spec 5619 5 5634
= 118 117
imp 5636 89
all 5637
imp 5638 89
= 133 132
imp 5640 89
all 5641
imp 5642 89
= 1744 5
imp 5644 89
all 5645
imp 5646 89
= 5605 1663
imp 5648 89
all 5649
imp 5650 89
imp 5647 5651
imp 5643 5652
= 1744 439
imp 5654 89
all 5655
imp 5656 89
+ 1342 1
+ 439 5
= 5658 5659
imp 5660 89
all 5661
imp 5662 89
imp 113 5663
imp 5657 5664
all 5665
= 5006 117
imp 5667 89
all 5668
imp 5669 89
+ 734 17
+ 5671 1
= 5672 140
imp 5673 89
all 5674
imp 5675 89
imp 113 5676
imp 5670 5677
all 5678
all 5679
spec 149 17 1049
spec 5680 17 5681
spec 5666 117 5682
spec 5653 1 5683
spec 97 17 1049
mp 5639 5684 5685
= 571 5
imp 5687 89
all 5688
imp 5689 89
imp 197 5647
imp 5690 5691
spec 565 117 1049
spec 5692 1 5693
+ 138 571
= 580 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 4105
imp 4105 5702
imp 5704 89
imp 5703 5705
+ 1342 737
= 736 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 5690
imp 5690 5714
imp 5716 89
imp 5715 5717
imp 5718 89
+ 602 1599
= 4615 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
= 737 5
imp 5728 89
all 5729
imp 5730 89
imp 5727 5731
imp 5731 5727
imp 5733 89
imp 5732 5734
imp 5735 89
all 5736
spec 617 117 1049
spec 5737 17 5738
spec 5719 1 5739
mp 5703 1049 1049
intro 5741
intro 5742
mp 5706 5740 5743
intro 5744
dne 5745
= 1 140
refl 25
law 5748
subst 5747 25 5 1049 5749
subst 4519 5 25 5750 1049
mp 5702 5746 5751
mp 4105 5694 5752
mp 197 5753 1049
mp 5423 5686 5754
mp 5603 5635 5755
= 140 1
imp 5757 5613
spec 115 25 1049
spec 5758 5 5759
mp 110 5760 1049
mp 5599 5756 5761
intro 5762
= 117 1
imp 5764 89
imp 3747 5765
spec 194 17 1049
spec 5766 5 5767
mp 3619 5768 1049
= 4852 1
= 4852 118
subst 248 1 0 1049 1101
refl 4841
law 5773
subst 5771 0 1 5772 5774
subst 5770 25 5 1049 5775
= 1 4852
subst 5777 4841 17 4843 5774
subst 5764 4841 5 5776 5778
mp 37 5769 5779
intro 5780
mp 197 5763 5781
mp 5595 1049 5782
intro 5783
gen 5784
mp 112 5591 5785
intro 5786
dne 5787
intro 5788
intro 5789
gen 5790
gen 5791
gen 5792
mp 628 5568 5793
intro 5794
imp 4112 4105
spec 318 17 1049
spec 5796 1 5797
+ 602 320
+ 4852 322
= 5799 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
+ 570 568
+ 4841 571
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
= 649 3913
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5816 5823
+ 567 735
+ 570 737
= 5825 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 3664
all 5834
+ 567 1597
+ 570 1599
= 5836 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 2993
all 5845
all 5846
spec 592 17 1049
spec 5847 1 5848
spec 5835 0 5849
spec 5824 5 5850
+ 1383 568
= 5852 650
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 5 0
= 1 4841
add0 5
law 5862
refl 5860
law 5864
subst 5861 5860 5 5863 5865
refl 8
law 5867
spec 5468 8 5479
mp 610 5869 1049
subst 5467 8 8 5868 5870
subst 5859 5 5860 5866 5871
mp 5807 5851 5872
mp 3800 5798 5873
intro 5874
mp 611 1049 5875
= 5799 332
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
+ 1383 571
= 3812 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5859 5891
spec 5477 8 5478
spec 5892 5 5893
+ 132 0
+ 5895 571
= 3812 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5823 5816
imp 3664 5833
all 5905
imp 2993 5844
all 5907
all 5908
spec 597 17 1049
spec 5909 1 5910
spec 5906 0 5911
spec 5904 5 5912
spec 4113 1 4114
mp 293 5914 1049
mp 3800 5913 5915
subst 5903 8 8 5868 5916
subst 5859 5860 5 5863 5917
mp 5883 5894 5918
intro 5919
mp 612 5876 5920
intro 5921
gen 5922
gen 5923
gen 5924
mp 618 5795 5925
intro 5926
= 321 3793
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
* 117 0
+ 17 5935
= 5936 305
imp 5937 89
all 5938
imp 5939 89
spec 5932 0 1049
= 4903 3576
spec 5938 1 1049
= 5936 1
= 153 1
+ 0 153
= 1 5946
= 5946 1
+ 0 2432
spec 3 2432 1049
= 5946 2
refl 3576
law 5952
subst 5951 70 2432 2461 5953
subst 5948 5949 2432 5950 5954
subst 5947 3576 2432 5955 5953
subst 5945 2432 3576 5956 2461
refl 70
law 5958
subst 2376 70 5 1049 5959
subst 481 70 3576 5957 5960
= 5936 25
mul0 17
law 5963
refl 4903
law 5965
subst 5962 1082 0 5964 5966
subst 5944 5860 5 5863 5967
subst 5944 5 3576 5961 5968
mp 5942 5943 5969
intro 5970
mp 5940 5941 5971
intro 5972
mp 5934 1049 5973
intro 5974
gen 5975
mp 315 1049 5976
intro 5977
dne 5978
intro 5979
gen 5980
gen 5981
mp 601 5927 5982
intro 5983
+ 1778 735
+ 1631 737
= 5985 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
+ 132 734
+ 5994 1597
+ 5604 1599
= 5995 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
= 1801 5986
imp 6004 89
all 6005
imp 6006 89
spec 6001 5 1049
spec 6005 1 1049
= 1801 1
= 1 1672
= 1672 1
subst 6012 1630 1626 1671 1680
subst 6011 572 1626 6013 1679
subst 1875 1626 572 6014 1880
subst 1886 580 581 1049 1888
subst 1872 1854 572 6015 6016
= 1 1871
subst 6018 1853 1732 1890 1888
subst 6010 1777 1732 1800 1805
subst 6010 1732 1853 6019 6020
subst 6010 1853 572 6017 6021
mp 573 6009 6022
intro 6023
mp 6007 6008 6024
intro 6025
mp 6003 1049 6026
intro 6027
gen 6028
mp 584 1049 6029
intro 6030
dne 6031
mp 5993 1049 6032
intro 6033
gen 6034
mp 587 1049 6035
intro 6036
dne 6037
intro 6038
gen 6039
gen 6040
gen 6041
gen 6042
mp 598 5984 6043
intro 6044
subst 6012 1626 1854 1881 6013
subst 6010 572 1854 6046 1049
= 1 1801
subst 6048 569 1732 6020 1804
subst 1872 1732 569 6049 1890
subst 1872 569 1854 6047 6050
mp 1855 1870 6051
mp 582 1852 6052
intro 6053
mp 1850 1851 6054
intro 6055
mp 1846 1049 6056
intro 6057
gen 6058
mp 575 1049 6059
intro 6060
dne 6061
mp 745 1049 6062
intro 6063
gen 6064
mp 578 1049 6065
intro 6066
dne 6067
intro 6068
gen 6069
gen 6070
gen 6071
gen 6072
mp 593 6045 6073
intro 6074
+ 153 1
= 6076 17
imp 6077 89
all 6078
imp 6079 89
= 118 153
imp 6081 89
all 6082
imp 6083 89
= 133 151
imp 6085 89
all 6086
imp 6087 89
= 152 5
imp 6089 89
all 6090
imp 6091 89
imp 6092 5423
imp 6088 6093
= 1744 17
imp 6095 89
all 6096
imp 6097 89
imp 113 5647
imp 6098 6099
all 6100
spec 130 17 1049
spec 6101 70 6102
spec 6094 5 6103
= 133 320
imp 6105 89
all 6106
imp 6107 89
imp 347 6108
spec 561 17 1049
spec 6109 1 6110
spec 4405 1 4406
spec 102 1 1049
mp 102 6112 6113
subst 196 0 1 1049 4185
mp 196 1049 6115
intro 6116
mp 3537 6114 6117
mp 347 6111 6118
mp 6084 6104 6119
imp 5945 6092
spec 115 70 1049
spec 6121 5 6122
mp 313 6123 1049
mp 6080 6120 6124
intro 6125
= 153 281
subst 6127 1 0 1049 5959
subst 5945 1082 0 5964 6128
subst 481 70 0 6129 5960
mp 388 1049 6130
intro 6131
mp 197 6126 6132
mp 122 1049 6133
intro 6134
gen 6135
mp 315 1049 6136
intro 6137
dne 6138
intro 6139
intro 6140
gen 6141
gen 6142
mp 566 6075 6143
intro 6144
* 17 51
+ 6146 1
= 6147 69
imp 6148 89
all 6149
imp 6150 89
= 25 6146
imp 6152 89
all 6153
imp 6154 89
* 117 51
= 118 6156
imp 6157 89
all 6158
imp 6159 89
+ 6156 1
= 6161 5
imp 6162 89
all 6163
imp 6164 89
imp 6165 126
imp 6160 6166
spec 5585 1171 5586
spec 6167 59 6168
= 5 1171
imp 481 126
spec 115 5 1049
spec 6171 1171 6172
= 1 6146
spec 53 5 1049
refl 1171
law 6176
subst 6174 1171 5 6175 6177
mp 6170 6173 6178
mp 6155 6169 6179
= 25 17
imp 6181 89
all 6182
imp 6183 89
= 6161 153
imp 6185 89
all 6186
imp 6187 89
imp 347 6188
imp 5639 6189
= 152 320
imp 6191 89
all 6192
imp 6193 89
imp 113 6194
imp 5643 6195
all 6196
= 1744 117
imp 6198 89
all 6199
imp 6200 89
+ 2937 1
= 6202 153
imp 6203 89
all 6204
imp 6205 89
imp 113 6206
imp 6201 6207
all 6208
all 6209
spec 162 5 1049
spec 6210 5 6211
spec 6197 51 6212
spec 6190 1 6213
spec 97 5 1049
mp 6184 6214 6215
mp 347 6216 1049
mp 6151 6180 6217
intro 6218
gen 6219
gen 6220
mp 562 6145 6221
intro 6222
= 373 132
imp 6224 89
imp 372 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 347 6233
spec 385 5 1049
spec 6234 1 6235
mp 347 6236 6118
imp 506 89
all 6238
imp 6239 89
imp 3861 2094
= 3867 439
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 397 6246
imp 6247 89
imp 3866 6248
imp 6249 89
imp 6241 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
spec 6253 1 1049
imp 403 6252
imp 698 3700
= 722 734
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 474 6263
imp 6264 89
imp 704 6265
imp 6266 89
imp 6258 6267
imp 6268 89
imp 479 6269
all 6270
= 373 734
imp 6272 89
imp 372 6273
imp 6274 89
= 1 734
imp 387 6276
= 495 1596
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 372 6282
imp 6283 89
imp 393 6284
imp 6285 89
imp 6277 6286
imp 6287 89
imp 6275 6288
all 6289
all 6290
spec 549 117 1049
spec 6291 17 6292
spec 6271 5 6293
spec 6257 1 6294
mp 377 6295 1049
mp 506 6256 6296
intro 6297
mp 6255 1049 6298
intro 6299
gen 6300
mp 379 1049 6301
intro 6302
dne 6303
mp 6240 1049 6304
intro 6305
gen 6306
mp 382 6237 6307
intro 6308
dne 6309
mp 553 1049 6310
intro 6311
= 5 5
imp 196 6313
+ 59 17
= 6315 17
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 191 6320
imp 6321 89
imp 347 6322
imp 6323 89
imp 6314 6324
imp 6325 89
spec 551 5 1049
intro 4821
mp 6314 1049 6328
spec 3538 1 3539
mp 347 6330 1049
mp 1080 6331 5772
intro 6332
dne 6333
intro 6334
mp 6323 6329 6335
intro 6336
mp 6326 6327 6337
intro 6338
mp 553 1049 6339
intro 6340
mp 197 6312 6341
intro 6342
dne 6343
gen 6344
gen 6345
mp 555 6223 6346
intro 6347
spec 3538 17 3539
= 241 173
imp 6350 89
all 6351
imp 6352 89
imp 191 347
imp 6353 6354
spec 3752 198 3753
spec 6355 17 6356
spec 3760 1 3761
mp 102 6358 6113
mp 245 6357 6359
mp 372 1049 1049
intro 6361
intro 6362
mp 376 1049 6363
intro 6364
dne 6365
mp 372 6360 6366
mp 393 6349 6367
refl 17
law 6369
subst 493 17 0 1049 6370
mp 4450 6368 6371
intro 6372
dne 6373
intro 6374
mp 494 1049 6375
mp 372 1049 6366
spec 497 5 1049
mp 374 1049 1049
intro 6379
intro 6380
mp 376 1049 6381
intro 6382
dne 6383
mp 374 6378 6384
intro 6385
mp 499 6377 6386
intro 6387
intro 6388
mp 503 6376 6389
intro 6390
intro 6391
gen 6392
gen 6393
gen 6394
gen 6395
mp 550 6348 6396
intro 6397
= 6076 132
imp 6399 89
imp 397 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 393 6405
imp 6406 89
imp 3842 6407
imp 6408 89
imp 6409 89
all 6410
= 373 439
imp 6412 89
imp 372 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 420 6418
imp 6419 89
imp 416 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
spec 428 17 1049
spec 6425 5 6426
= 321 3825
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
spec 6432 1 1049
+ 117 1082
= 4904 6436
spec 536 0 1049
= 304 1
+ 153 17
= 6440 1
+ 132 5935
= 1 6442
= 6442 1
= 6442 133
refl 6436
law 6446
subst 6445 1082 0 5964 6447
subst 6444 4852 117 4854 6448
subst 6443 6436 117 6449 6447
= 152 439
imp 6451 89
imp 474 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 3866 6457
imp 6458 89
imp 4161 6459
imp 6460 89
imp 6252 6399
imp 6461 6462
imp 698 388
= 6202 734
imp 6465 89
imp 3997 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 704 6471
imp 6472 89
imp 6464 6473
imp 6474 89
imp 6269 476
imp 6475 6476
all 6477
= 399 1596
imp 6479 89
imp 397 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 393 6485
imp 6486 89
imp 389 6487
imp 6488 89
imp 6288 6272
imp 6489 6490
all 6491
all 6492
spec 518 117 1049
spec 6493 17 6494
spec 6478 1 6495
spec 6463 5 6496
mp 6409 6497 1049
mp 770 6498 1049
subst 6441 117 6436 6450 6499
+ 2432 5
= 1 6440
= 6440 42
refl 522
law 6504
subst 6503 70 2432 2461 6505
subst 6502 522 6501 6506 6505
+ 5 2432
spec 15 5 1049
spec 5441 2432 6509
= 304 25
refl 4904
law 6512
subst 6511 70 2432 2461 6513
subst 6439 6508 6501 6510 6514
subst 6439 6501 522 6507 6515
subst 6439 522 6436 6500 6516
mp 6437 6438 6517
intro 6518
mp 538 6435 6519
intro 6520
mp 6434 1049 6521
intro 6522
gen 6523
mp 6411 6427 6524
intro 6525
dne 6526
intro 6527
gen 6528
gen 6529
gen 6530
mp 545 6398 6531
intro 6532
imp 3861 387
+ 465 1
= 6535 439
imp 6536 89
imp 474 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 3866 6542
imp 6543 89
imp 6534 6544
imp 6545 89
imp 6252 403
imp 6546 6547
imp 3866 6548
imp 6269 479
imp 6475 6550
imp 704 6551
all 6552
imp 6288 6275
imp 6489 6554
imp 393 6555
all 6556
all 6557
spec 512 117 1049
spec 6558 17 6559
spec 6553 5 6560
spec 6549 1 6561
mp 393 6562 4457
mp 410 6563 1049
mp 506 6564 1049
mp 376 6565 6381
intro 6566
dne 6567
mp 374 1049 6568
intro 6569
+ 398 5
= 6571 1
spec 3 1 1049
= 6571 13
= 398 1
= 398 2432
refl 69
law 6577
subst 6576 17 0 1049 6578
subst 6575 681 0 4856 6579
refl 373
law 6581
subst 6574 69 0 6580 6582
subst 6572 2 1 6573 6583
subst 6572 1 117 4468 6584
mp 374 1049 6585
intro 6586
mp 4212 6570 6587
intro 6588
dne 6589
intro 6590
intro 6591
gen 6592
gen 6593
gen 6594
gen 6595
mp 519 6533 6596
intro 6597
mp 407 1049 1049
intro 6599
intro 6600
mp 409 1049 6601
intro 6602
dne 6603
mp 393 6604 1049
= 6571 132
imp 6606 89
imp 3623 6607
imp 6608 89
+ 2669 1
= 6610 734
imp 6611 89
imp 3997 6612
imp 6613 89
= 5 17
imp 6615 89
imp 5764 6616
+ 465 5
= 6618 439
imp 6619 89
imp 708 6620
imp 6621 89
+ 2669 17
= 6623 734
imp 6624 89
imp 4502 6625
imp 6626 89
imp 4250 4301
imp 6627 6628
= 438 1596
imp 6630 89
all 6631
imp 6632 89
* 734 439
+ 6634 117
= 6635 1596
imp 6636 89
imp 6633 6637
imp 6638 89
= 439 5
imp 6640 5765
imp 6641 89
imp 4272 6642
imp 6639 6643
all 6644
* 1596 734
+ 6646 17
= 6647 2869
imp 6648 89
imp 4283 6649
imp 6650 89
= 734 5
imp 6652 482
imp 6653 89
imp 4298 6654
imp 6651 6655
all 6656
all 6657
spec 4329 117 4346
spec 6658 5 6659
spec 6645 1 6660
spec 6629 17 6661
mp 6622 6662 1049
mp 4224 6663 1049
mp 6615 1049 1049
intro 6665
intro 6666
mp 6617 6664 6667
intro 6668
dne 6669
subst 6614 5 17 6670 1049
intro 6671
mp 4224 6672 4362
mp 470 1049 6673
intro 6674
gen 6675
mp 4217 1049 6676
intro 6677
dne 6678
intro 6679
mp 4218 6680 4376
intro 6681
mp 3623 6682 4384
intro 6683
mp 3866 4397 1049
mp 4221 6684 6685
intro 6686
mp 400 1049 1049
intro 6688
intro 6689
mp 402 1049 6690
intro 6691
dne 6692
mp 400 6687 6693
intro 6694
mp 397 1049 1049
intro 6696
intro 6697
mp 402 1049 6698
intro 6699
dne 6700
mp 397 6695 6701
intro 6702
mp 403 6703 1049
mp 6609 1049 6704
intro 6705
gen 6706
mp 405 6605 6707
intro 6708
dne 6709
intro 6710
intro 6711
intro 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 513 6598 6717
intro 6718
= 439 198
imp 6720 89
all 6721
spec 348 132 1049
spec 3749 132 3754
mp 3739 6724 3764
intro 4360
intro 6726
mp 469 1049 6727
intro 6728
dne 6729
mp 464 6725 6730
mp 704 6723 6731
= 132 17
imp 480 89
imp 6733 6734
imp 6735 89
= 438 6
imp 6737 89
all 6738
imp 6739 89
* 198 132
+ 6741 117
= 6742 734
imp 6743 89
imp 6740 6744
imp 6745 89
* 198 17
+ 6747 5
= 6748 734
imp 6749 89
imp 178 6750
imp 6751 89
= 118 439
imp 6753 89
all 6754
imp 6755 89
= 5006 5
imp 6757 89
all 6758
imp 6759 89
= 8 734
imp 6761 89
all 6762
imp 6763 89
imp 6764 4273
imp 6760 6765
spec 219 132 1049
spec 6766 17 6767
= 460 173
imp 6769 89
all 6770
imp 6771 89
* 6 117
+ 6773 17
= 6774 1596
+ 58 132
= 6776 1596
= 8 132
imp 6778 89
all 6779
imp 6780 89
imp 6777 6781
imp 6775 6782
imp 6772 6783
= 438 350
imp 6785 89
all 6786
imp 6787 89
* 173 5
+ 6789 117
= 6790 2869
* 173 1
+ 6792 439
= 6793 2869
imp 6794 209
imp 6791 6795
imp 6788 6796
all 6797
= 4236 437
imp 6799 89
all 6800
imp 6801 89
* 350 5
+ 6803 132
= 6804 2900
+ 355 17
= 6806 2900
imp 6807 209
imp 6805 6808
imp 6802 6809
all 6810
all 6811
= 446 4330
= 449 4330
imp 6814 209
imp 6813 6815
imp 444 6816
all 6817
all 6818
all 6819
v n11
= 446 6821
= 449 6821
imp 6823 209
imp 6822 6824
imp 444 6825
all 6826
all 6827
all 6828
all 6829
spec 458 734 1049
spec 6830 1 6831
spec 6820 5 6832
spec 6812 117 6833
spec 6798 17 6834
spec 6784 132 6835
mp 178 6836 1049
mp 6749 6837 1049
mp 6743 6838 1049
mp 6201 6768 6839
= 4236 173
imp 6841 89
all 6842
imp 6843 89
* 6 439
+ 6845 132
= 6846 1596
+ 58 17
= 6848 1596
imp 6849 6764
imp 6847 6850
imp 6844 6851
= 4258 350
imp 6853 89
all 6854
imp 6855 89
+ 6789 439
= 6857 2869
+ 6792 117
= 6859 2869
imp 6860 209
imp 6858 6861
imp 6856 6862
all 6863
s 1596
+ 6865 1
= 6866 437
imp 6867 89
all 6868
imp 6869 89
+ 6803 734
= 6871 2900
imp 6872 6808
imp 6870 6873
all 6874
all 6875
spec 6820 117 6832
spec 6876 5 6877
spec 6864 132 6878
spec 6852 17 6879
mp 6740 6880 1049
mp 6743 6881 1049
mp 6749 6882 1049
mp 6756 6840 6883
mp 6733 1049 6884
+ 6741 5
= 6742 6886
= 1653 42
imp 6888 6733
= 1745 13
imp 6890 6640
all 6891
spec 46 117 1049
spec 6892 5 6893
spec 6889 6741 6894
= 6846 1
= 1596 1
= 6774 6848
refl 132
law 6899
subst 3700 132 17 6884 6900
refl 6748
law 6902
subst 6898 17 132 6901 6903
= 1 6774
subst 6905 6748 734 1049 6903
subst 6897 6748 6886 6904 6906
subst 6896 734 6886 6907 1049
mp 6887 6895 6908
mp 480 6885 6909
intro 6910
intro 6911
mp 6749 1049 1049
intro 6913
intro 6914
mp 6751 1049 6915
intro 6916
dne 6917
mp 6749 6912 6918
intro 6919
mp 178 1049 1049
intro 6921
intro 6922
mp 6751 1049 6923
intro 6924
dne 6925
mp 178 6920 6926
intro 6927
+ 2458 17
= 6929 1596
imp 6930 89
imp 5427 6931
imp 6932 89
subst 6933 439 198 1049 1049
mp 6752 6928 6934
intro 6935
mp 6743 1049 1049
intro 6937
intro 6938
mp 6745 1049 6939
intro 6940
dne 6941
mp 6743 6936 6942
intro 6943
mp 6740 1049 1049
intro 6945
intro 6946
mp 6745 1049 6947
intro 6948
dne 6949
mp 6740 6944 6950
intro 6951
= 4236 5
imp 6953 89
all 6954
imp 6955 89
+ 1625 132
= 6957 1596
imp 6958 89
imp 6956 6959
imp 6960 89
subst 6961 439 198 1049 1049
mp 6746 6952 6962
mp 6736 1049 6963
intro 6964
gen 6965
mp 6722 6732 6966
intro 6967
dne 6968
intro 6969
intro 6970
gen 6971
gen 6972
gen 6973
gen 6974
gen 6975
gen 6976
mp 492 6719 6977
intro 6978
* 440 17
+ 6980 132
s 6981
+ 6982 1
= 6983 6981
imp 6984 89
all 6985
imp 6986 89
spec 186 446 1049
* 440 5
+ 6989 117
+ 6990 1
= 6991 6981
imp 6992 89
all 6993
imp 6994 89
= 6983 6990
imp 6996 89
all 6997
imp 6998 89
* 4257 117
+ 7000 439
s 7001
+ 7002 1
* 4257 17
+ 7004 132
= 7003 7005
imp 7006 89
all 7007
imp 7008 89
+ 7005 1
= 7010 5
imp 7011 89
all 7012
imp 7013 89
= 7003 5
imp 7015 89
all 7016
imp 7017 89
imp 7014 7018
imp 7009 7019
* 6865 132
+ 7021 734
s 7022
+ 7023 1
= 7024 17
imp 7025 89
all 7026
imp 7027 89
= 7024 5
imp 7029 89
all 7030
imp 7031 89
imp 113 7032
imp 7028 7033
all 7034
s 446
spec 130 7036 1049
spec 7035 449 7037
spec 7020 446 7038
+ 6980 440
+ 7040 1
= 7041 6990
imp 7042 89
all 7043
imp 7044 89
= 6983 7040
imp 7046 89
all 7047
imp 7048 89
+ 7000 4257
= 7003 7050
imp 7051 89
all 7052
imp 7053 89
+ 7050 1
= 7055 5
imp 7056 89
all 7057
imp 7058 89
imp 7059 7018
imp 7054 7060
+ 445 437
spec 7035 7062 7037
spec 7061 449 7063
+ 6980 437
+ 7065 1
= 7066 7040
imp 7067 89
all 7068
imp 7069 89
= 6983 7065
imp 7071 89
all 7072
imp 7073 89
+ 7000 440
= 7003 7075
imp 7076 89
all 7077
imp 7078 89
+ 7075 1
= 7080 5
imp 7081 89
all 7082
imp 7083 89
imp 7084 7018
imp 7079 7085
+ 445 350
spec 7035 7087 7037
spec 7086 7062 7088
= 7036 7087
= 6982 1
imp 7091 7018
spec 115 7036 1049
spec 7092 7087 7093
= 1 7065
addS 445 117
law 7096
refl 7087
law 7098
subst 7095 7087 7036 7097 7099
mp 7090 7094 7100
mp 7074 7089 7101
+ 6980 1
= 7103 6980
imp 7104 89
all 7105
imp 7106 89
+ 7000 1
= 7108 7000
imp 7109 89
all 7110
imp 7111 89
+ 7000 5
= 7080 7113
imp 7114 89
all 7115
imp 7116 89
imp 6956 7117
imp 7112 7118
+ 7021 1
= 7120 7021
imp 7121 89
all 7122
imp 7123 89
+ 7021 17
+ 7125 1
+ 7021 5
= 7126 7127
imp 7128 89
all 7129
imp 7130 89
imp 113 7131
imp 7124 7132
all 7133
s 2869
* 7135 439
+ 7136 1
= 7137 117
imp 7138 89
all 7139
imp 7140 89
+ 7136 17
+ 7142 1
= 7143 140
imp 7144 89
all 7145
imp 7146 89
imp 113 7147
imp 7141 7148
all 7149
all 7150
spec 149 445 1049
spec 7151 445 7152
spec 7134 350 7153
spec 7119 437 7154
spec 97 445 1049
mp 7107 7155 7156
mp 444 7157 1049
mp 7070 7102 7158
mp 7049 7064 7159
+ 6989 1
= 7161 6990
imp 7162 89
all 7163
imp 7164 89
= 7041 6989
imp 7166 89
all 7167
imp 7168 89
= 7055 7004
imp 7170 89
all 7171
imp 7172 89
+ 7004 1
= 7174 5
imp 7175 89
all 7176
imp 7177 89
imp 7178 7059
imp 7173 7179
+ 7021 6865
+ 7181 1
= 7182 17
imp 7183 89
all 7184
imp 7185 89
= 7182 5
imp 7187 89
all 7188
imp 7189 89
imp 113 7190
imp 7186 7191
all 7192
spec 130 7062 1049
spec 7193 448 7194
spec 7180 449 7195
* 440 173
+ 7197 1
= 7198 6989
imp 7199 89
all 7200
imp 7201 89
= 7041 7197
imp 7203 89
all 7204
imp 7205 89
* 4257 350
= 7055 7207
imp 7208 89
all 7209
imp 7210 89
+ 7207 1
= 7212 5
imp 7213 89
all 7214
imp 7215 89
imp 7216 7059
imp 7211 7217
* 437 6
spec 7193 7219 7194
spec 7218 448 7220
= 7062 7219
= 7040 1
imp 7223 7059
spec 115 7062 1049
spec 7224 7219 7225
= 1 7197
mulS 437 5
law 7228
refl 7219
law 7230
subst 7227 7219 7062 7229 7231
mp 7222 7226 7232
mp 7206 7221 7233
= 4236 440
imp 7235 89
all 7236
imp 7237 89
= 4258 4257
imp 7239 89
all 7240
imp 7241 89
* 4257 5
= 7212 7243
imp 7244 89
all 7245
imp 7246 89
imp 5427 7247
imp 7242 7248
= 6866 6865
imp 7250 89
all 7251
imp 7252 89
* 6865 17
+ 7254 1
* 6865 5
= 7255 7256
imp 7257 89
all 7258
imp 7259 89
imp 113 7260
imp 7253 7261
all 7262
+ 7135 1
= 7264 117
imp 7265 89
all 7266
imp 7267 89
* 7135 17
+ 7269 1
= 7270 153
imp 7271 89
all 7272
imp 7273 89
imp 113 7274
imp 7268 7275
all 7276
all 7277
spec 162 437 1049
spec 7278 437 7279
spec 7263 6 7280
spec 7249 1 7281
spec 97 437 1049
mp 7238 7282 7283
mp 191 7284 1049
mp 7202 7234 7285
mp 7169 7196 7286
= 449 449
spec 7163 17 1049
refl 449
law 7290
mp 7288 7289 7291
intro 7292
mp 7165 7287 7293
mp 7045 7160 7294
mp 6999 7039 7295
= 449 446
= 6990 1
imp 7298 7014
spec 115 449 1049
spec 7299 446 7300
= 1 6981
refl 446
law 7303
subst 7302 446 439 1049 7304
subst 7298 439 446 7305 1049
mp 7297 7301 7306
mp 6995 7296 7307
mp 6987 6988 7308
intro 7309
imp 209 89
spec 435 1 1049
spec 434 5 7312
mp 7311 7313 1049
mp 191 7310 7314
intro 7315
dne 7316
intro 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
gen 7325
mp 459 6979 7326
intro 7327
imp 248 89
spec 215 1 1049
spec 214 5 7330
imp 5552 5392
spec 211 5 1049
spec 7332 1 7333
mp 205 7334 1049
mp 209 7331 7335
spec 6171 1 6172
subst 248 1 5 1049 1101
mp 109 7337 7338
mp 113 1049 7339
intro 7340
mp 7329 7336 7341
intro 7342
gen 7343
gen 7344
mp 436 7328 7345
intro 7346
imp 6411 89
imp 479 89
all 7349
imp 7350 89
imp 3866 7351
imp 7352 89
imp 3862 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
spec 7356 5 1049
imp 403 6546
imp 479 6475
all 7361
imp 6275 6489
all 7363
all 7364
spec 414 117 1049
spec 7365 17 7366
spec 7362 5 7367
spec 7360 1 7368
mp 377 7369 1049
mp 410 7359 7370
intro 7371
mp 7358 1049 7372
intro 7373
gen 7374
mp 379 1049 7375
intro 7376
dne 7377
mp 7348 1049 7378
intro 7379
gen 7380
mp 382 6237 7381
intro 7382
dne 7383
mp 427 1049 7384
intro 7385
imp 196 4134
+ 1081 1
= 7388 17
imp 7389 89
imp 433 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 347 7395
imp 7396 89
imp 7387 7397
imp 7398 89
spec 425 0 1049
mp 7387 1049 4186
mp 7396 7401 6335
intro 7402
mp 7399 7400 7403
intro 7404
mp 427 1049 7405
intro 7406
mp 197 7386 7407
intro 7408
dne 7409
gen 7410
gen 7411
mp 429 7347 7412
intro 7413
mp 389 1049 6375
spec 404 1 1049
mp 377 7416 1049
intro 7417
intro 7418
mp 407 7415 7419
intro 7420
intro 7421
gen 7422
gen 7423
gen 7424
gen 7425
mp 415 7414 7426
intro 7427
spec 348 1 1049
mp 347 7429 1049
imp 6405 89
all 7431
imp 7432 89
imp 6418 89
all 7434
imp 7435 89
subst 520 5 198 1049 4821
= 7 173
imp 7438 89
all 7439
imp 7440 89
+ 6792 5
= 7442 132
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
all 7450
spec 367 1 1049
spec 366 17 7452
= 7 437
imp 7454 89
all 7455
imp 7456 89
+ 6803 1
= 7458 439
imp 7459 89
imp 7457 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
= 7 440
imp 7469 89
all 7470
imp 7471 89
+ 445 1
= 7473 734
imp 7474 89
imp 7472 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
spec 7481 1 1049
= 174 350
imp 7485 89
all 7486
imp 7487 89
imp 7488 7444
imp 7489 89
spec 7463 5 1049
mp 7488 1049 1049
mp 7443 7492 1049
intro 7493
mp 7490 7491 7494
intro 7495
mp 7465 7484 7496
intro 7497
mp 7483 1049 7498
intro 7499
gen 7500
mp 7445 1049 7501
intro 7502
dne 7503
intro 7504
mp 7446 1049 1049
intro 7506
intro 7507
mp 7448 1049 7508
intro 7509
dne 7510
mp 7446 7505 7511
intro 7512
mp 7441 1049 1049
intro 7514
intro 7515
mp 7448 1049 7516
intro 7517
dne 7518
mp 7441 7513 7519
intro 7520
mp 7449 7521 1049
mp 7468 1049 7522
intro 7523
gen 7524
mp 7451 7453 7525
intro 7526
dne 7527
subst 7436 198 5 7437 7528
mp 7433 1049 7529
intro 7530
gen 7531
mp 201 7430 7532
intro 7533
dne 7534
intro 7535
gen 7536
gen 7537
mp 386 7428 7538
intro 7539
= 356 173
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 354 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 366 7550
all 7551
= 7442 0
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7441 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
ind 366
+ 58 0
= 7564 0
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 245 7569
imp 7570 89
spec 7560 0 1049
spec 245 1 1049
mp 245 1049 7573
* 198 0
+ 7575 0
= 7576 0
spec 7566 0 1049
* 6 0
+ 7579 0
= 7580 1
mul0 198
law 7582
add0 7575
law 7584
subst 7581 7575 0 7583 7585
mp 7577 7578 7586
intro 7587
mp 7568 7574 7588
intro 7589
mp 7571 7572 7590
intro 7591
mp 7562 7563 7592
+ 448 5
= 7594 350
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7457 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
mp 360 1049 1049
intro 7605
intro 7606
mp 362 1049 7607
intro 7608
dne 7609
* 440 1
+ 7611 5
= 7612 437
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7472 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
= 6 350
imp 7623 89
s 173
+ 7625 1
= 7626 437
imp 7627 89
all 7628
imp 7629 89
+ 448 173
= 7631 350
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
spec 7620 6 1049
= 174 437
imp 7640 89
all 7641
imp 7642 89
= 173 1
imp 7644 89
s 350
+ 7646 1
= 7647 5
imp 7648 89
all 7649
imp 7650 89
imp 7645 7651
imp 5427 7652
spec 215 6 1049
spec 7653 350 7654
mp 7643 7655 1049
mp 7624 7656 1049
mp 7630 1049 7657
+ 355 6
= 7659 173
spec 7633 1 1049
+ 445 173
= 7662 1
s 356
+ 445 17
s 7665
= 7666 198
refl 7664
law 7668
subst 7667 356 17 1049 7669
addS 355 5
law 7671
subst 7663 7664 173 7670 7672
mp 7660 7661 7673
intro 7674
mp 7635 7658 7675
intro 7676
mp 7638 7639 7677
intro 7678
mp 7622 1049 7679
intro 7680
+ 448 0
= 7682 350
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 3743 7687
imp 7688 89
spec 7620 0 1049
spec 245 117 1049
mp 3743 1049 7691
* 350 198
+ 7693 0
= 7694 173
spec 7684 198 1049
+ 7219 0
= 7697 1
+ 355 350
= 7062 1
+ 64 1
+ 64 173
= 7701 7702
= 1 437
= 1 173
refl 6
law 7706
subst 7705 6 350 1049 7707
refl 350
law 7709
subst 7704 350 6 7708 7710
+ 58 6
refl 7712
law 7713
subst 7703 6 350 7711 7714
subst 7700 7659 173 7673 7715
mulS 350 1
law 7717
add0 7693
law 7719
subst 7698 7693 7699 7718 7720
subst 7698 7699 173 7716 7721
mp 7695 7696 7722
intro 7723
mp 7686 7692 7724
intro 7725
mp 7689 7690 7726
intro 7727
mp 7622 1049 7728
intro 7729
mp 7624 7681 7730
intro 7731
dne 7732
mp 7622 1049 7733
intro 7734
gen 7735
mp 359 7610 7736
intro 7737
dne 7738
intro 7739
mp 354 1049 1049
intro 7741
intro 7742
mp 362 1049 7743
intro 7744
dne 7745
mp 354 7740 7746
mp 7604 1049 7747
intro 7748
gen 7749
mp 365 1049 7750
intro 7751
dne 7752
intro 7753
gen 7754
mp 7552 7593 7755
gen 7756
mp 368 7540 7757
intro 7758
spec 203 1 1049
mp 197 7760 6333
intro 7761
gen 7762
mp 349 7759 7763
intro 7764
= 649 5460
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 1622 4520
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
spec 7777 1 1049
= 323 321
spec 7767 5 1049
+ 132 2937
= 1 7783
refl 321
law 7785
subst 7784 321 323 1049 7786
mp 7781 7782 7787
intro 7788
mp 7769 7780 7789
intro 7790
mp 7779 1049 7791
intro 7792
gen 7793
mp 326 1049 7794
intro 7795
dne 7796
mp 7772 1049 7797
intro 7798
gen 7799
mp 329 1049 7800
intro 7801
dne 7802
intro 7803
gen 7804
gen 7805
gen 7806
mp 343 7765 7807
intro 7808
= 322 117
imp 7810 89
all 7811
imp 7812 89
+ 117 151
= 322 7814
imp 7815 89
all 7816
imp 7817 89
= 322 151
imp 7819 89
all 7820
imp 7821 89
= 571 1663
imp 7823 89
all 7824
imp 7825 89
= 571 132
imp 7827 89
all 7828
imp 7829 89
imp 7826 7830
imp 5690 7831
= 737 18
imp 7833 89
all 7834
imp 7835 89
= 737 17
imp 7837 89
all 7838
imp 7839 89
imp 7836 7840
imp 5731 7841
all 7842
spec 302 117 1049
spec 7843 17 7844
spec 7832 153 7845
= 153 153
spec 7820 5 1049
refl 153
law 7849
mp 7847 7848 7850
intro 7851
mp 7822 7846 7852
= 281 304
spec 7816 1 1049
= 320 1
= 1 7814
refl 304
law 7858
subst 7857 304 305 1049 7859
+ 0 320
= 1 7861
= 7861 1
+ 0 2458
spec 3 2458 1049
= 7861 2
spec 3354 1 3355
refl 305
law 7868
subst 7866 281 2458 7867 7869
subst 7863 7864 2458 7865 7870
subst 7862 305 2458 7871 7869
subst 7856 2458 305 7872 7867
subst 7856 305 304 7860 7873
mp 7854 7855 7874
intro 7875
mp 7818 7853 7876
mp 7813 1049 7877
intro 7878
gen 7879
mp 308 1049 7880
intro 7881
dne 7882
mp 285 1049 7883
intro 7884
gen 7885
mp 311 1049 7886
intro 7887
dne 7888
intro 7889
gen 7890
gen 7891
mp 319 7809 7892
intro 7893
= 281 5489
imp 7895 89
all 7896
imp 7897 89
= 322 17
imp 7899 89
all 7900
imp 7901 89
= 322 18
imp 7903 89
all 7904
imp 7905 89
imp 7906 4105
imp 7902 7907
= 571 17
imp 7909 89
all 7910
imp 7911 89
= 571 18
imp 7913 89
all 7914
imp 7915 89
imp 7916 5690
imp 7912 7917
all 7918
spec 297 17 1049
spec 7919 1 7920
spec 7908 5 7921
mp 293 7922 1049
spec 5441 1 6509
subst 4105 8 13 7924 1049
mp 7898 7923 7925
intro 7926
intro 7927
gen 7928
gen 7929
gen 7930
mp 303 7894 7931
intro 7932
= 322 602
imp 7934 89
all 7935
= 571 117
imp 7937 89
all 7938
imp 7939 89
+ 1383 1
= 7941 132
imp 7942 89
all 7943
imp 7944 89
spec 92 132 1049
subst 5731 0 17 6371 7946
intro 7947
= 118 0
imp 7949 89
all 7950
imp 7951 89
spec 279 17 1049
+ 0 132
= 1660 7954
imp 7955 89
all 7956
imp 7957 89
+ 0 5
= 1664 7959
imp 7960 89
all 7961
imp 7962 89
= 133 0
imp 7964 89
all 7965
imp 7966 89
imp 7963 7967
+ 5659 1
= 7969 18
imp 7970 89
all 7971
imp 7972 89
imp 7973 6098
all 7974
spec 171 17 1049
spec 7975 0 7976
spec 7968 117 7977
= 7941 7954
imp 7979 89
all 7980
imp 7981 89
= 1660 1383
imp 7983 89
all 7984
imp 7985 89
= 5605 1408
imp 7987 89
all 7988
imp 7989 89
+ 1408 1
= 7991 5
imp 7992 89
all 7993
imp 7994 89
imp 7995 5617
imp 7990 7996
+ 0 117
spec 5632 602 5633
spec 7997 7998 7999
= 570 602
= 1631 1
imp 8002 5617
spec 115 570 1049
spec 8003 602 8004
= 1 1383
refl 602
law 8007
subst 8006 602 570 1683 8008
mp 8001 8005 8009
mp 7986 8000 8010
= 133 7954
imp 8012 89
all 8013
imp 8014 89
= 7991 439
imp 8016 89
all 8017
imp 8018 89
imp 5647 7995
imp 8019 8020
+ 734 439
+ 8022 1
= 8023 17
imp 8024 89
all 8025
imp 8026 89
= 8023 5
imp 8028 89
all 8029
imp 8030 89
imp 113 8031
imp 8027 8032
all 8033
spec 130 602 1049
spec 8034 117 8035
spec 8021 7998 8036
mp 7945 8037 1049
= 117 7998
imp 4251 5647
spec 115 117 1049
spec 8040 7998 8041
= 1 7954
spec 3 117 1049
refl 7998
law 8045
subst 8043 7998 117 8044 8046
mp 8039 8042 8047
mp 8015 8038 8048
mp 7982 8011 8049
mp 7958 7978 8050
mp 7952 7953 8051
mp 387 7948 8052
intro 8053
= 4246 132
imp 8055 89
all 8056
imp 8057 89
= 7941 568
imp 8059 89
all 8060
imp 8061 89
= 7991 1608
imp 8063 89
all 8064
imp 8065 89
+ 1608 1
= 8067 5
imp 8068 89
all 8069
imp 8070 89
imp 8071 7995
imp 8066 8072
spec 8034 322 8035
spec 8073 117 8074
= 602 322
= 1383 1
imp 8077 7995
spec 115 602 1049
spec 8078 322 8079
= 1 568
refl 322
law 8082
subst 8081 322 602 1049 8083
mp 8076 8080 8084
mp 8062 8075 8085
= 6202 132
imp 8087 89
all 8088
imp 8089 89
= 4246 2937
imp 8091 89
all 8092
imp 8093 89
= 8067 2756
imp 8095 89
all 8096
imp 8097 89
+ 2756 1
= 8099 5
imp 8100 89
all 8101
imp 8102 89
imp 8103 8071
imp 8098 8104
+ 1861 1
= 8106 17
imp 8107 89
all 8108
imp 8109 89
= 8106 5
imp 8111 89
all 8112
imp 8113 89
imp 113 8114
imp 8110 8115
all 8116
spec 130 322 1049
spec 8117 320 8118
spec 8105 117 8119
= 5006 734
imp 8121 89
all 8122
imp 8123 89
= 8067 735
imp 8125 89
all 8126
imp 8127 89
imp 113 8128
imp 8124 8129
= 5252 1596
imp 8131 89
all 8132
imp 8133 89
+ 2955 1
= 8135 1597
imp 8136 89
all 8137
imp 8138 89
imp 113 8139
imp 8134 8140
all 8141
= 5307 117
imp 8143 89
all 8144
imp 8145 89
+ 4963 1
= 8147 153
imp 8148 89
all 8149
imp 8150 89
imp 113 8151
imp 8146 8152
all 8153
all 8154
spec 162 132 1049
spec 8155 132 8156
spec 8142 1 8157
spec 8130 5 8158
spec 97 132 1049
mp 5657 8159 8160
mp 209 8161 7335
mp 8094 8120 8162
= 320 117
= 2937 1
imp 8165 8103
spec 115 320 1049
spec 8166 117 8167
mp 8164 8168 1049
mp 8090 8163 8169
mp 8058 8086 8170
mp 7945 8054 8171
mp 7940 1049 8172
intro 8173
= 737 132
imp 8175 89
all 8176
imp 8177 89
spec 8176 1 1049
= 5460 1383
= 1681 1653
= 735 132
imp 8181 8182
+ 1 2955
= 8184 13
= 2955 5
imp 8185 8186
all 8187
spec 46 571 1049
spec 8188 117 8189
spec 8183 132 8190
= 736 1
+ 2937 571
+ 2756 735
= 8194 1
* 439 25
* 734 140
= 8197 1
= 8197 737
refl 8196
law 8200
subst 8199 25 5 1049 8201
subst 8198 568 1383 1049 8202
= 1 8197
* 734 118
+ 2756 737
= 8205 8206
* 1596 8
+ 1597 1599
= 8208 8209
all 8210
spec 74 439 1049
spec 8211 17 8212
spec 8207 1 8213
subst 8204 8196 8193 8214 8201
subst 8195 8196 1383 8203 8215
= 736 1681
= 1 2756
refl 2937
law 8219
subst 8218 2937 132 1049 8220
refl 5460
law 8222
subst 8217 132 2937 8221 8223
subst 8192 8193 1383 8216 8224
mp 8180 8191 8225
mp 7937 8179 8226
intro 8227
mp 8178 1049 8228
intro 8229
gen 8230
mp 112 1049 8231
intro 8232
dne 8233
mp 7940 1049 8234
intro 8235
mp 205 8174 8236
intro 8237
dne 8238
mp 7940 1049 8239
intro 8240
gen 8241
mp 7936 1049 8242
intro 8243
dne 8244
mp 7902 1049 8245
intro 8246
gen 8247
mp 284 1049 8248
intro 8249
dne 8250
intro 8251
intro 8252
gen 8253
gen 8254
gen 8255
mp 298 7933 8256
intro 8257
spec 219 1 1049
spec 218 0 8259
mp 278 8260 1049
mp 102 8261 6113
intro 8262
gen 8263
mp 280 8258 8264
intro 8265
spec 218 51 8259
spec 239 1 1049
spec 238 51 8268
mp 266 1049 1049
intro 8270
intro 8271
mp 268 1049 8272
intro 8273
dne 8274
spec 245 51 1049
mp 253 8275 8276
mp 257 1049 1049
intro 8278
intro 8279
mp 264 8277 8280
intro 8281
dne 8282
mp 257 8269 8283
mp 1094 8267 8284
mp 347 8285 6118
intro 8286
intro 8287
gen 8288
gen 8289
mp 274 8266 8290
intro 8291
gen 6359
mp 246 8292 8293
intro 8294
+ 17 51
+ 8296 1
= 8297 1012
imp 8298 89
all 8299
imp 8300 89
= 1664 18
imp 8302 89
all 8303
imp 8304 89
imp 8305 5582
all 8306
spec 171 5 1049
spec 8307 1 8308
spec 169 51 8309
= 174 1012
imp 8311 89
all 8312
imp 8313 89
= 8297 173
imp 8315 89
all 8316
imp 8317 89
+ 117 51
+ 8319 1
= 8320 350
imp 8321 89
all 8322
imp 8323 89
= 8320 5
imp 8325 89
all 8326
imp 8327 89
imp 5427 8328
imp 8324 8329
+ 132 51
+ 8331 1
= 8332 17
imp 8333 89
all 8334
imp 8335 89
= 8332 5
imp 8337 89
all 8338
imp 8339 89
imp 113 8340
imp 8336 8341
all 8342
spec 130 1012 1049
spec 8343 6 8344
spec 8330 1127 8345
= 1012 6
= 8296 1
imp 8348 8328
spec 115 1012 1049
spec 8349 6 8350
spec 5441 51 6509
= 1 8296
s 5860
s 4841
= 8355 198
refl 8354
law 8357
subst 8356 5860 5 5863 8358
addS 5 0
law 8360
subst 8348 8354 6 8359 8361
refl 1012
law 8363
subst 8353 1012 6 8362 8364
subst 7644 1012 1131 8352 8365
subst 7705 6 1131 8366 7707
subst 8348 1131 6 8367 8352
mp 8347 8351 8368
mp 8318 8346 8369
= 7 1012
imp 8371 89
all 8372
imp 8373 89
imp 191 5427
imp 6772 8375
spec 5436 198 5437
spec 8376 1127 8377
mp 178 8378 1049
= 198 1127
= 6 1
imp 8381 191
spec 115 198 1049
spec 8382 1127 8383
= 1 1012
refl 1127
law 8386
subst 8385 1127 241 1187 8387
= 1012 1
s 2351
= 8354 198
add0 1
law 8392
refl 8390
law 8394
subst 8391 2351 1 8393 8395
addS 1 0
law 8397
subst 8389 8390 198 8396 8398
subst 8385 1127 198 8399 8387
subst 8381 1127 241 1187 8400
subst 8381 241 1127 8388 8401
mp 8380 8384 8402
mp 8374 8379 8403
mp 8314 8370 8404
mp 8301 8310 8405
intro 8406
gen 8407
gen 8408
mp 240 8295 8409
intro 8410
spec 1958 1 1049
subst 520 5 221 1049 4821
subst 2482 221 5 8413 2509
mp 228 8412 8414
intro 8415
mp 1960 1049 8416
intro 8417
gen 8418
mp 224 1049 8419
intro 8420
dne 8421
intro 8422
mp 232 1049 8423
spec 943 1 1049
= 1 960
subst 8426 227 5 1049 2507
subst 481 227 221 2509 8427
mp 222 8425 8428
intro 8429
mp 945 1049 8430
intro 8431
gen 8432
mp 230 1049 8433
intro 8434
dne 8435
intro 8436
mp 233 8424 8437
intro 8438
gen 8439
mp 237 8411 8440
intro 8441
spec 5436 1 5437
spec 5491 5 8443
imp 482 5427
imp 126 8445
spec 215 5 1049
spec 8446 1 8447
mp 113 8448 1049
mp 192 8449 1049
mp 191 8444 8450
mp 209 8451 1049
mp 5516 5517 8452
intro 8453
dne 8454
intro 8455
intro 8456
gen 8457
gen 8458
mp 220 8442 8459
intro 8460
mp 197 7760 1049
= 438 117
imp 8463 89
all 8464
imp 8465 89
spec 8464 1 1049
+ 437 5
= 8468 1
= 1 138
refl 140
law 8471
subst 8470 140 17 1049 8472
subst 493 17 140 8473 6370
= 8468 133
+ 51 1713
+ 117 198
+ 132 6
= 1 8478
= 8478 1
+ 117 241
+ 132 1131
= 8482 1
+ 51 118
+ 51 1663
= 8485 241
spec 1654 1 1655
refl 8484
law 8488
subst 8486 118 1713 8487 8489
+ 132 241
+ 51 133
= 8491 8492
+ 439 8
+ 5 1744
= 8494 8495
all 8496
spec 34 117 1049
spec 8497 51 8498
spec 8493 1 8499
subst 8483 8484 8476 8490 8500
= 8478 133
refl 8477
law 8503
subst 8502 198 241 8401 8504
subst 8480 8481 8476 8501 8505
subst 8479 8477 8476 8506 8504
+ 51 117
+ 8508 1
+ 51 132
+ 8510 5
= 8511 1
+ 8510 1
= 8513 8492
+ 1131 1
+ 51 8
= 8515 8516
all 8517
spec 23 51 1049
spec 8518 117 8519
spec 8514 1 8520
subst 8512 8484 8476 8490 8521
= 8468 13
= 437 1
spec 1654 51 1655
= 1 8331
= 8331 1
s 4852
s 5895
= 8529 198
refl 8528
law 8531
subst 8530 4852 117 4854 8532
addS 117 0
law 8534
subst 8527 8528 350 8533 8535
refl 8319
law 8537
subst 8526 8319 350 8536 8538
subst 8524 8319 8508 8525 8539
refl 460
law 8541
subst 8523 350 8508 8540 8542
subst 8469 8509 8476 8522 8543
subst 8469 8476 8477 8507 8544
subst 8475 198 5 7437 8545
subst 8469 140 17 8474 8546
mp 3616 8467 8547
intro 8548
mp 8466 1049 8549
intro 8550
gen 8551
mp 201 8462 8552
intro 8553
dne 8554
mp 3619 1049 8555
intro 8556
= 117 118
subst 8558 0 1 5772 5778
subst 5764 25 5 1049 8559
mp 37 1049 8560
intro 8561
dne 8562
mp 3619 1049 8563
intro 8564
mp 197 8557 8565
intro 8566
dne 8567
mp 3619 1049 8568
intro 8569
gen 8570
mp 112 1049 8571
intro 8572
dne 8573
intro 8574
intro 8575
gen 8576
gen 8577
mp 216 8461 8578
intro 8579
imp 191 89
= 8 173
imp 8582 89
all 8583
imp 8584 89
imp 8581 8585
all 8586
imp 211 8587
all 8588
imp 102 89
imp 8590 278
all 8591
ind 211
mp 102 1049 6113
intro 8594
dne 8595
intro 8596
gen 8597
mp 8592 8593 8598
= 25 350
imp 8600 89
all 8601
imp 8602 89
= 8 437
imp 8604 89
all 8605
imp 8606 89
spec 180 1 1049
spec 179 17 8608
imp 5423 89
imp 8610 6781
spec 8611 1 1049
imp 5423 6740
spec 180 17 1049
spec 8613 1 8614
mp 126 8615 1049
subst 3747 198 5 7437 8616
mp 3619 1049 8617
intro 8618
mp 5552 8612 8619
mp 5392 8609 8620
subst 8607 198 5 7437 8621
mp 8603 1049 8622
intro 8623
gen 8624
mp 201 8462 8625
intro 8626
dne 8627
mp 8585 1049 8628
intro 8629
= 8 350
imp 8631 89
all 8632
imp 8633 89
spec 102 6 1049
subst 8634 0 1 5772 8635
mp 8585 1049 8636
intro 8637
mp 197 8630 8638
intro 8639
dne 8640
intro 8641
gen 8642
intro 8643
gen 8644
mp 8589 8599 8645
mp 212 8580 8646
intro 8647
= 198 0
imp 8649 89
= 6 198
imp 8651 89
all 8652
imp 8653 89
imp 8650 8654
imp 203 8655
all 8656
imp 4134 89
= 0 198
imp 8659 89
all 8660
imp 8661 89
imp 8658 8662
ind 203
mp 4134 1049 4185
intro 8665
dne 8666
intro 8667
mp 8663 8664 8668
= 198 198
spec 8652 1 1049
refl 198
law 8672
mp 8670 8671 8673
intro 8674
intro 8675
intro 8676
gen 8677
mp 8657 8669 8678
mp 204 8648 8679
intro 8680
mp 191 8444 1049
spec 115 1 1049
spec 114 5 8683
mp 248 8684 4822
mp 209 8682 8685
mp 5516 5517 8686
intro 8687
intro 8688
gen 8689
gen 8690
mp 195 8681 8691
intro 8692
nz 1
law 8694
+ 5 198
= 8696 5860
+ 1 6
= 8698 2351
= 6 0
imp 8699 8700
+ 1 173
= 8702 13
= 173 5
imp 8703 8704
all 8705
spec 46 198 1049
spec 8706 0 8707
spec 8701 5 8708
+ 17 6
= 8710 1
+ 173 5
= 8712 1
subst 8713 5 5860 5866 1049
+ 51 13
= 1 8712
+ 51 17
+ 8717 5
= 8718 1
+ 51 18
= 8720 241
refl 8516
law 8722
subst 8721 8 13 7924 8723
+ 8717 1
+ 51 25
= 8725 8726
spec 8518 5 8519
spec 8727 1 8728
subst 8719 8516 8715 8724 8729
= 8712 13
refl 7
law 8732
subst 8731 6 1131 8366 8733
subst 8713 8515 8715 8730 8734
subst 8716 7 8715 8735 8733
+ 5 241
+ 17 1131
= 8738 1
+ 17 241
= 8740 8726
+ 117 8
+ 5 118
= 8742 8743
all 8744
spec 34 5 1049
spec 8745 51 8746
spec 8741 1 8747
subst 8739 8516 8715 8724 8748
= 8710 25
refl 8696
law 8751
subst 8750 198 241 8401 8752
subst 8711 8737 8715 8749 8753
subst 8711 8715 7 8736 8754
subst 8711 7 5860 8714 8755
mp 8697 8709 8756
mp 8649 8695 8757
mp 89 1049 8758
intro 8759
gen 8760
mp 184 1049 8761
intro 8762
dne 8763
intro 8764
gen 8765
mp 187 8693 8766
intro 8767
spec 6770 1 1049
+ 350 5
= 8770 198
subst 520 5 25 5750 4821
= 8770 1
+ 51 42
s 25
s 140
= 1 8776
= 8776 1
+ 42 51
+ 629 51
= 8780 1
+ 1 8717
= 8737 8516
spec 34 1 1049
spec 33 51 8784
spec 8783 17 8785
+ 1 8296
+ 5 8319
= 8788 8
spec 5051 51 5052
refl 8787
law 8791
subst 8789 8296 8717 8790 8792
= 5518 8743
spec 23 1 1049
spec 22 17 8795
spec 8794 51 8796
subst 8781 8787 8782 8793 8797
subst 8781 8782 8774 8786 8798
s 42
= 1 8780
+ 42 0
s 8802
+ 629 0
s 8804
= 8805 198
add0 42
law 8807
refl 8803
law 8809
subst 8806 8802 42 8808 8810
addS 42 0
law 8812
subst 8781 8803 8800 8811 8813
refl 8779
law 8815
subst 8801 8779 8800 8814 8816
= 8776 198
refl 8775
law 8819
subst 8818 25 42 5053 8820
subst 8778 8800 8779 8817 8821
subst 8778 8779 8774 8799 8822
subst 8777 8775 8774 8823 8820
+ 8508 5
= 8825 1
+ 51 140
= 8827 241
refl 8726
law 8829
subst 8828 25 42 5053 8830
= 8509 8484
spec 8518 17 8519
spec 8832 1 8833
subst 8826 8726 8774 8831 8834
= 8770 13
= 350 1
= 1 8319
= 8319 1
= 8528 198
refl 8355
law 8841
subst 8840 4841 17 4843 8842
addS 17 0
law 8844
subst 8839 8355 173 8843 8845
refl 8296
law 8847
subst 8838 8296 173 8846 8848
subst 8837 8296 8717 8790 8849
refl 174
law 8851
subst 8836 173 8717 8850 8852
subst 8773 8725 8774 8835 8853
subst 8773 8774 8775 8824 8854
subst 8771 25 5 8772 8855
mp 175 8769 8856
intro 8857
mp 6772 1049 8858
intro 8859
gen 8860
mp 112 1049 8861
intro 8862
dne 8863
intro 8864
gen 8865
gen 8866
mp 181 8768 8867
intro 8868
spec 135 1 1049
+ 118 5
= 8871 18
= 1664 118
= 1663 117
imp 8873 8874
= 5658 8
= 1342 5
imp 8876 8877
all 8878
spec 40 118 1049
spec 8879 17 8880
spec 8875 5 8881
+ 1663 17
= 8883 1
+ 1 629
+ 138 5
= 1 8886
= 8886 1
+ 567 5
= 8889 1
+ 5 1713
spec 8745 1 8746
spec 32 117 8892
+ 17 1663
= 8894 25
refl 8743
law 8896
subst 8895 118 1713 8487 8897
+ 17 133
= 5527 8899
= 164 8742
all 8901
spec 23 5 1049
spec 8902 117 8903
spec 8900 1 8904
subst 8890 8743 8891 8898 8905
subst 8890 8891 8885 8893 8906
= 8886 13
refl 164
law 8909
subst 8908 140 629 5342 8910
subst 8888 5518 8885 8907 8911
subst 8887 164 8885 8912 8910
+ 1713 5
+ 5397 17
= 8915 1
+ 1 140
+ 5 138
= 8918 8
refl 8917
law 8920
subst 8919 140 629 5342 8921
+ 5397 1
= 8923 1642
spec 22 117 8795
spec 8924 5 8925
subst 8916 8917 8885 8922 8926
= 8883 42
refl 8871
law 8929
subst 8928 118 1713 8487 8930
subst 8884 8914 8885 8927 8931
subst 8884 8885 164 8913 8932
subst 8884 164 18 1049 8933
mp 8872 8882 8934
mp 119 8870 8935
intro 8936
mp 137 1049 8937
intro 8938
gen 8939
mp 167 1049 8940
intro 8941
dne 8942
intro 8943
gen 8944
gen 8945
gen 8946
mp 172 8869 8947
intro 8948
+ 888 1
= 8950 151
imp 8951 89
all 8952
imp 8953 89
+ 2840 1
= 8955 888
imp 8956 89
all 8957
imp 8958 89
+ 2436 322
+ 888 8960
= 8961 151
spec 8957 8960 1049
+ 863 64
+ 2840 8964
= 8965 2458
= 1 5671
refl 5659
law 8968
subst 8967 5659 132 1049 8969
subst 3700 132 5659 8970 6900
* 5671 5
+ 863 8972
+ 2840 8973
* 5671 1
= 8974 8975
= 1 1663
refl 118
law 8978
subst 8977 118 17 1049 8979
subst 493 17 118 8980 6370
= 8974 1
+ 2436 3051
+ 1625 8983
+ 64 8984
* 5659 118
* 5671 1663
= 1 8987
= 8987 1
* 5404 1713
+ 17 734
* 8991 5397
= 8992 1
+ 64 2436
+ 1625 3051
+ 8994 8995
+ 2561 863
+ 1632 3062
+ 8997 8998
= 8999 1
+ 2436 8995
+ 64 9001
+ 863 8998
+ 2561 9003
= 9004 2593
+ 863 1637
+ 863 1
+ 1632 9007
= 9006 9008
+ 3051 8
+ 5 3260
= 9010 9011
all 9012
spec 34 2436 1049
spec 9013 1625 9014
spec 9009 3051 9015
refl 9002
law 9017
subst 9005 9001 8984 9016 9018
+ 8997 1
+ 2561 9007
= 9020 9021
+ 865 5
+ 9023 1
+ 865 8
= 9024 9025
all 9026
spec 23 64 1049
spec 9027 2436 9028
spec 9022 8995 9029
subst 9000 9002 8985 9019 9030
* 5 1713
* 439 1713
+ 9032 9033
* 17 5397
* 734 5397
+ 9035 9036
= 9037 1
+ 8994 9033
+ 8997 9036
= 9040 9020
= 9036 1
+ 571 888
+ 735 2840
= 9044 1
+ 1625 888
+ 1632 2840
= 9047 1637
spec 1675 117 1676
refl 9046
law 9050
subst 9048 888 3051 9049 9051
+ 1 2840
= 9044 9053
refl 9043
law 9055
subst 9054 571 1625 1677 9056
subst 9045 9046 8995 9052 9057
* 734 8
+ 735 737
= 9059 9060
spec 8211 1 8212
spec 9061 117 9062
subst 9042 9043 8995 9058 9063
refl 9039
law 9065
subst 9041 9033 8995 9064 9066
+ 1 9036
= 9037 9068
= 9035 1
+ 59 2436
+ 69 863
+ 1 863
= 9072 9073
= 70 2432
spec 66 5 1049
spec 9075 1 9076
refl 9071
law 9078
subst 9074 59 64 9077 9079
all 2473
spec 74 5 1049
spec 9081 1 9082
spec 72 117 9083
subst 9070 9071 8994 9080 9084
refl 9034
law 9086
subst 9069 9032 8994 9085 9087
subst 9038 9039 8996 9067 9088
* 8991 1
+ 70 737
= 9090 9091
* 140 1
+ 281 59
= 9093 9094
all 9095
spec 80 5 1049
spec 9096 439 9097
spec 9092 1713 9098
subst 8993 9034 8996 9089 9099
subst 8993 8996 8985 9031 9100
* 5404 118
* 8991 1663
= 9103 9090
refl 9102
law 9105
subst 9104 118 1713 8487 9106
* 1 1663
= 8987 9108
spec 5123 5 5124
refl 8986
law 9111
subst 9109 5659 5404 9110 9112
subst 8989 9102 8990 9107 9113
subst 8989 8990 8985 9101 9114
subst 8988 8986 8985 9115 9112
+ 1625 2436
+ 64 9117
+ 3051 9118
+ 1632 863
+ 2561 9120
+ 3062 9121
= 9122 1
+ 3051 9117
+ 64 9124
+ 3062 9120
+ 2561 9126
= 9127 2593
= 9126 1
+ 3051 2436
+ 1625 9130
+ 3062 863
+ 1632 9132
= 9133 1637
+ 3062 1
+ 1 3062
= 9135 9136
spec 15 3051 1049
spec 9137 2436 9138
refl 9131
law 9140
subst 9134 9130 8983 9139 9141
+ 3062 1637
+ 1632 9135
= 9143 9144
* 439 1596
+ 9146 8
+ 9146 1
+ 5 9148
= 9147 9149
all 9150
spec 34 3051 1049
spec 9151 1625 9152
spec 9145 2436 9153
subst 9129 9131 8984 9142 9154
refl 9125
law 9156
subst 9128 9124 8984 9155 9157
+ 3062 2593
+ 2561 9135
= 9159 9160
spec 9151 64 9152
spec 9161 9117 9162
subst 9123 9125 8985 9158 9163
* 5659 1
+ 2436 9165
+ 3051 9166
+ 3062 8973
= 9168 9135
= 8973 1
+ 64 1625
+ 2436 9171
+ 2561 1632
+ 863 9173
= 9174 1
+ 2436 1625
+ 64 9176
+ 863 1632
+ 2561 9178
= 9179 2593
= 9007 9073
spec 15 2436 1049
spec 9181 1625 9182
refl 9177
law 9184
subst 9180 9176 9117 9183 9185
+ 863 2593
= 9187 9021
spec 9013 64 9014
spec 9188 1625 9189
subst 9175 9177 9118 9186 9190
= 8973 9007
= 8972 1
* 5404 1
* 8991 5
= 9195 1
+ 59 571
+ 69 735
= 9198 1
+ 64 571
+ 2561 735
= 9201 2593
refl 9200
law 9203
subst 9202 571 1625 1677 9204
= 9198 1681
refl 9197
law 9207
subst 9206 59 64 9077 9208
subst 9199 9200 9171 9205 9209
spec 9092 1 9098
subst 9196 9197 9171 9210 9211
= 8972 64
refl 9165
law 9214
subst 9213 5659 5404 9110 9215
subst 9193 9194 9171 9212 9216
refl 9166
law 9218
subst 9192 9165 9171 9217 9219
subst 9170 9172 9118 9191 9220
refl 9167
law 9222
subst 9169 9166 9118 9221 9223
+ 1 8973
= 8974 9225
+ 888 9166
refl 9227
law 9228
subst 9226 888 3051 9049 9229
subst 8982 9167 9119 9224 9230
subst 8982 9119 8985 9164 9231
subst 8982 8985 8986 9116 9232
subst 8976 118 17 8981 9233
subst 8966 5659 132 8971 9234
mp 8962 8963 9235
intro 9236
mp 8959 1049 9237
intro 9238
gen 9239
mp 121 1049 9240
intro 9241
dne 9242
mp 8954 1049 9243
intro 9244
gen 9245
mp 136 1049 9246
intro 9247
dne 9248
intro 9249
intro 9250
gen 9251
gen 9252
gen 9253
gen 9254
mp 163 8949 9255
intro 9256
+ 1585 1
= 9258 138
imp 9259 89
all 9260
imp 9261 89
+ 1595 1
= 9263 1585
imp 9264 89
all 9265
imp 9266 89
+ 1585 8
= 9268 138
spec 9265 8 1049
+ 1595 18
= 9271 1713
= 9271 5672
= 9271 1
+ 5 1778
+ 1 9275
+ 5659 118
+ 5671 1663
= 1 9278
= 9278 1
+ 5404 1713
+ 8991 5397
= 9282 1
+ 1 1778
+ 5 9284
spec 32 1778 8892
+ 439 1713
+ 5 9287
+ 734 5397
+ 17 9289
= 9290 25
= 9289 1
+ 1 1585
+ 5 1595
= 9294 8
spec 5123 117 5124
refl 9293
law 9297
subst 9295 1585 1778 9296 9298
+ 1596 8
+ 5 5252
= 9300 9301
all 9302
spec 34 439 1049
spec 9303 1 9304
spec 5008 117 9305
subst 9292 9293 9284 9299 9306
refl 9288
law 9308
subst 9291 9287 9284 9307 9309
+ 8991 1
+ 17 5006
= 9311 9312
spec 8902 439 8903
spec 9313 1713 9314
subst 9283 9288 9285 9310 9315
subst 9283 9285 9276 9286 9316
+ 5404 118
+ 8991 1663
= 9319 9311
refl 9318
law 9321
subst 9320 118 1713 8487 9322
+ 1 1663
= 9278 9324
refl 9277
law 9326
subst 9325 5659 5404 9110 9327
subst 9280 9318 9281 9323 9328
subst 9280 9281 9276 9317 9329
subst 9279 9277 9276 9330 9327
+ 1778 13
+ 5994 5489
= 9333 1
+ 1 5404
+ 117 9335
+ 5 8991
+ 132 9337
= 9338 1
+ 117 5404
+ 1 9340
+ 132 8991
+ 5 9342
= 9343 8
+ 132 25
= 9345 8899
spec 8497 5 8498
spec 9346 439 9347
refl 9341
law 9349
subst 9344 9340 9275 9348 9350
spec 8497 1 8498
spec 1643 5404 9352
subst 9339 9341 9276 9351 9353
+ 439 13
+ 117 9355
+ 734 5489
+ 132 9357
= 9358 133
= 9357 1
+ 1 5659
+ 5 5671
= 9362 8
refl 9361
law 9364
subst 9363 5659 5404 9110 9365
spec 5008 5 9305
subst 9360 9361 9335 9366 9367
refl 9356
law 9369
subst 9359 9355 9335 9368 9370
+ 5994 1
+ 132 5006
= 9372 9373
= 7969 8494
all 9375
spec 23 117 1049
spec 9376 439 9377
spec 9374 13 9378
subst 9334 9356 9336 9371 9379
subst 9334 9336 9276 9354 9380
+ 1778 8
+ 5994 18
= 9383 9372
refl 9382
law 9385
subst 9384 8 13 7924 9386
+ 1 18
= 9271 9388
refl 9268
law 9390
subst 9389 1585 1778 9296 9391
subst 9274 9382 9332 9387 9392
subst 9274 9332 9276 9381 9393
subst 9274 9276 9277 9331 9394
subst 9273 118 17 8981 9395
subst 9272 5659 132 8971 9396
mp 9269 9270 9397
intro 9398
mp 9267 1049 9399
intro 9400
gen 9401
mp 121 1049 9402
intro 9403
dne 9404
mp 9262 1049 9405
intro 9406
gen 9407
mp 136 1049 9408
intro 9409
dne 9410
intro 9411
intro 9412
gen 9413
gen 9414
gen 9415
gen 9416
mp 150 9257 9417
intro 9418
= 1641 17
spec 6199 8 1049
+ 439 18
= 9422 1
= 9422 13
= 1 1342
refl 1663
law 9426
subst 9425 1663 117 1049 9427
refl 117
law 9429
subst 2094 117 1663 9428 9430
+ 1 5397
+ 1342 5
= 1 9433
= 9433 1
+ 5539 5
= 9436 1
+ 5 1653
spec 32 132 8892
+ 17 5659
= 9440 25
spec 1746 1 1747
refl 1642
law 9443
subst 9441 133 1653 9442 9444
+ 17 1744
= 5540 9446
spec 8902 132 8903
spec 9447 1 9448
subst 9437 1642 9438 9445 9449
subst 9437 9438 9432 9439 9450
= 9433 13
spec 1746 5 1747
refl 1664
law 9454
subst 9452 1663 5397 9453 9455
subst 9435 8923 9432 9451 9456
subst 9434 1664 9432 9457 9455
+ 132 13
+ 439 5489
= 9460 1
+ 5 1342
= 9462 8
refl 9324
law 9464
subst 9463 1663 5397 9453 9465
spec 5009 1 5010
spec 8496 5 9467
subst 9461 9324 9432 9466 9468
= 9422 1744
refl 1641
law 9471
subst 9470 8 13 7924 9472
subst 9423 9459 9432 9469 9473
subst 9423 9432 1664 9458 9474
subst 9424 1663 117 9431 9475
subst 9423 118 17 8981 9476
mp 9420 9421 9477
intro 9478
mp 6201 1049 9479
intro 9480
gen 9481
mp 121 1049 9482
intro 9483
dne 9484
mp 5582 1049 9485
intro 9486
gen 9487
mp 121 1049 9488
intro 9489
dne 9490
intro 9491
intro 9492
gen 9493
gen 9494
gen 9495
mp 131 9419 9496
intro 9497
= 5860 1
spec 111 0 1049
= 4841 1
subst 9501 5 1 1049 5863
mp 9499 9500 9502
intro 9503
intro 9504
gen 9505
gen 9506
mp 116 9498 9507
intro 9508
= 1127 198
spec 105 51 1049
= 1 6
subst 9512 198 241 8401 8673
subst 8389 241 198 9513 1187
mp 9510 9511 9514
intro 9515
gen 9516
mp 108 9509 9517
intro 9518
spec 100 1 1049
mp 3 9520 6573
intro 9521
gen 9522
mp 103 9519 9523
intro 9524
= 2351 1
spec 95 0 1049
mp 9526 9527 8393
intro 9528
gen 9529
mp 98 9525 9530
intro 9531
* 1 0
= 9533 0
spec 90 0 1049
mul0 1
law 9536
mp 9534 9535 9537
intro 9538
gen 9539
mp 93 9532 9540
intro 9541
* 69 198
* 5 198
* 17 9544
= 9543 9545
imp 84 9546
all 9547
* 59 0
* 5 9533
= 9549 9550
ind 84
* 69 0
= 9553 1
= 1 1081
refl 9533
law 9556
subst 9555 9533 0 9537 9557
subst 1083 0 9533 9558 1104
subst 1080 1081 9550 9559 1109
mul0 59
law 9561
subst 9554 0 9550 9560 9562
mp 9551 9552 9563
* 398 6
= 9565 1
+ 82 69
* 398 5
+ 9568 398
= 9569 1
+ 83 69
* 117 69
+ 9572 398
= 9573 1
+ 59 5
* 17 9575
+ 69 17
* 117 9577
= 9578 281
* 17 6
= 1 9580
mulS 5 1
law 9582
refl 9544
law 9584
subst 9581 9544 9575 9583 9585
refl 9576
law 9587
subst 9579 9575 9544 9586 9588
= 1 9578
* 117 373
+ 9572 281
= 9591 9592
spec 2477 59 2478
spec 9593 5 9594
subst 9590 9576 9571 9595 9588
subst 9574 9576 9545 9589 9596
+ 1 398
= 9569 9598
refl 9567
law 9600
subst 9599 82 83 1049 9601
subst 9570 9571 9545 9597 9602
mulS 69 1
law 9604
subst 9566 9567 9545 9603 9605
intro 9606
gen 9607
mp 9548 9564 9608
gen 9609
gen 9610
mp 87 9542 9611
intro 9612
* 602 5
= 9614 1
* 1 18
* 5 602
= 9617 1
+ 2432 64
+ 2436 2561
= 9620 1
+ 70 64
+ 153 2561
= 9623 6076
spec 66 1 1049
spec 65 5 9625
refl 9622
law 9627
subst 9624 64 59 9626 9628
+ 1 2561
= 9620 9630
spec 65 17 9625
refl 9619
law 9633
subst 9631 2432 70 9632 9634
subst 9621 9622 77 9629 9635
* 5 118
+ 2436 59
= 9637 9638
spec 73 17 1181
spec 9639 5 9640
subst 9618 9619 77 9636 9641
* 602 1
* 1 602
= 9643 9644
spec 66 18 1049
spec 9645 1 9646
subst 9615 9616 77 9642 9647
gen 9648
gen 9649
gen 9650
mp 81 9613 9651
intro 9652
* 17 8696
* 17 198
+ 69 9655
= 9654 9656
imp 72 9657
all 9658
* 5 2351
+ 59 1081
= 9660 9661
ind 72
* 17 5860
= 9664 1
= 69 1
+ 59 0
+ 69 0
= 9668 373
refl 9667
law 9670
subst 9669 0 1081 1109 9671
= 1 9668
add0 59
law 9674
subst 9673 9667 59 9675 9671
subst 9666 9667 9661 9672 9676
= 9664 70
refl 9660
law 9679
subst 9678 2351 1 8393 9680
subst 9665 59 9661 9677 9681
mp 9662 9663 9682
* 117 8710
= 9684 1
* 17 9
s 18
* 117 9687
= 9688 1
+ 68 17
* 117 18
+ 9691 117
= 9692 1
+ 71 17
+ 398 153
+ 9695 117
= 9696 1
+ 70 17
+ 69 9698
+ 153 117
+ 398 9700
= 9701 399
* 117 6
= 1 9703
mulS 17 1
law 9705
refl 9655
law 9707
subst 9704 9655 9698 9706 9708
refl 9699
law 9710
subst 9702 9698 9655 9709 9711
+ 9695 1
+ 398 6076
= 9713 9714
+ 6618 1
+ 465 8
= 9716 9717
all 9718
spec 23 69 1049
spec 9719 70 9720
spec 9715 17 9721
subst 9697 9699 9656 9712 9722
= 9692 1713
refl 9690
law 9725
subst 9724 68 71 1049 9726
subst 9693 9694 9656 9723 9727
mulS 17 8
law 9729
subst 9689 9690 9656 9728 9730
= 9684 281
addS 5 1
law 9733
refl 9654
law 9735
subst 9732 8696 9 9734 9736
subst 9685 9686 9656 9731 9737
intro 9738
gen 9739
mp 9659 9683 9740
gen 9741
gen 9742
mp 75 9653 9743
intro 9744
* 198 5
= 9544 9746
imp 65 9747
all 9748
= 9533 48
ind 65
= 1081 1
= 1 681
refl 48
law 9754
subst 9753 48 0 4845 9755
subst 9752 0 48 9756 9537
mp 9750 9751 9757
= 9580 1
= 9577 1
+ 64 5
* 6 17
= 1 9762
spec 62 1 1049
spec 61 5 9764
refl 9746
law 9766
subst 9763 9746 9761 9765 9767
= 9577 42
refl 9575
law 9770
subst 9769 59 64 1049 9771
subst 9760 9761 9746 9768 9772
subst 9759 9575 9746 9773 9583
intro 9774
gen 9775
mp 9749 9758 9776
gen 9777
mp 67 9745 9778
intro 9779
* 6 198
+ 9544 198
= 9781 9782
imp 61 9783
all 9784
+ 9533 0
= 7575 9786
ind 61
= 7579 1
= 1 4189
add0 9533
law 9791
refl 9786
law 9793
subst 9790 9786 9533 9792 9794
subst 1080 9533 9786 9795 9558
subst 9789 0 9786 9796 7583
mp 9787 9788 9797
* 173 6
= 9799 1
+ 6789 173
= 9801 1
+ 60 6
+ 69 5
+ 9804 173
= 9805 1
+ 60 5
s 9807
+ 9804 17
s 9809
= 9810 1
+ 9575 1
s 9812
+ 9577 5
s 9814
= 9815 1
+ 9575 198
+ 9577 6
= 9818 8698
refl 9817
law 9820
subst 9819 9575 9544 9586 9821
= 1 9818
addS 9575 1
law 9824
subst 9823 9817 9813 9825 9821
subst 9816 9817 9782 9822 9826
= 9810 198
+ 9804 1
+ 373 5
= 9829 9830
+ 6571 1
+ 399 5
= 9832 9833
all 9834
spec 29 59 1049
spec 9835 1 9836
spec 9831 5 9837
refl 9808
law 9839
subst 9828 9807 9812 9838 9840
subst 9811 9813 9782 9827 9841
addS 60 5
law 9843
subst 9806 9808 9782 9842 9844
= 9801 8702
subst 9846 58 60 1049 7714
subst 9802 9803 9782 9845 9847
mulS 6 1
law 9849
subst 9800 7712 9782 9848 9850
intro 9851
gen 9852
mp 9785 9798 9853
gen 9854
mp 63 9780 9855
intro 9856
* 51 198
= 9858 198
imp 56 9859
all 9860
* 51 0
= 9862 0
ind 56
mul0 51
law 9865
mp 9863 9864 9866
* 51 6
= 9868 1
+ 55 51
+ 1149 51
= 9871 1
+ 55 0
s 9873
+ 1149 0
s 9875
= 9876 1
s 55
s 1149
= 9879 198
refl 9878
law 9881
subst 9880 55 1 1049 9882
= 9876 198
add0 55
law 9885
refl 9874
law 9887
subst 9884 9873 55 9886 9888
subst 9877 9878 198 9883 9889
addS 55 0
law 9891
subst 9872 9874 198 9890 9892
mulS 51 1
law 9894
subst 9869 9870 198 9893 9895
intro 9896
gen 9897
mp 9861 9867 9898
mp 57 9857 9899
intro 9900
= 1171 1
+ 9533 1
+ 1081 5
= 9904 1
= 9904 13
refl 9903
law 9907
subst 9906 9533 0 9537 9908
subst 9905 2 1 6573 9909
mulS 1 0
law 9911
subst 9902 9903 1 9910 9912
gen 9913
mp 54 9901 9914
intro 9915
* 0 198
= 9917 0
imp 49 9918
all 9919
* 0 0
= 9921 0
ind 49
mul0 0
law 9924
mp 9922 9923 9925
* 0 6
= 9927 1
+ 48 0
+ 681 0
= 9930 1
add0 48
law 9932
subst 9931 48 0 1049 9933
mulS 0 1
law 9935
subst 9928 9929 0 9934 9936
intro 9937
gen 9938
mp 9920 9926 9939
mp 50 9916 9940
intro 9941
= 118 25
imp 9943 4222
= 133 8
imp 9945 4299
all 9946
spec 40 17 1049
spec 9947 5 9948
spec 9944 1 9949
= 629 1
spec 14 5 1186
subst 9951 13 8 9952 1049
subst 5757 42 8 9953 5053
mp 36 9950 9954
intro 9955
gen 9956
gen 9957
gen 9958
mp 47 9942 9959
intro 9960
+ 17 198
= 9962 8696
imp 9963 37
imp 38 9964
all 9965
= 5860 2351
imp 9967 109
ind 38
subst 9501 2351 1 8393 1049
subst 481 5860 1 9970 5866
intro 9971
mp 9968 9969 9972
= 8775 9
inj 25 8
law 9975
+ 117 6
= 9977 1
subst 9978 8696 9 9734 1049
= 1 9977
addS 17 1
law 9981
refl 9962
law 9983
subst 9980 9962 8775 9982 9984
subst 8778 9962 9 9979 9985
mp 9974 9976 9986
mp 36 1049 9987
intro 9988
intro 9989
gen 9990
mp 9966 9973 9991
gen 9992
gen 9993
mp 41 9961 9994
intro 9995
+ 117 18
= 9997 1
+ 602 5
= 9999 1
+ 5489 1
+ 17 118
= 619 10002
spec 8902 17 8903
spec 10003 1 10004
= 9999 13
refl 19
law 10007
subst 10006 18 5489 5499 10008
subst 10000 10001 31 10005 10009
= 1 9999
+ 602 1
+ 117 25
= 10012 10013
spec 1666 5 1667
spec 10014 1 10015
subst 10011 19 20 10016 10008
subst 9998 19 31 10010 10017
gen 10018
gen 10019
gen 10020
mp 35 9996 10021
intro 10022
+ 17 13
+ 140 17
= 1 10025
spec 1666 1 1667
spec 8901 5 10027
refl 26
law 10029
subst 10026 26 10024 10028 10030
= 9997 118
refl 20
law 10033
subst 10032 8 13 7924 10034
subst 9998 10024 26 10031 10035
subst 10000 20 26 10036 10016
gen 10037
gen 10038
gen 10039
mp 30 10023 10040
intro 10041
+ 18 198
+ 17 8696
= 10043 10044
imp 21 10045
all 10046
+ 8 0
+ 5 2351
= 10048 10049
ind 21
+ 18 0
= 10052 1
= 18 25
= 1 5860
refl 2351
law 10056
subst 10055 2351 1 8393 10057
subst 10054 1 2351 10058 5868
add0 8
law 10060
subst 10053 8 10049 10059 10061
mp 10050 10051 10062
+ 602 6
= 10064 1
s 19
s 9999
= 10067 1
s 20
s 9997
= 10070 1
+ 17 9
+ 117 9687
= 10073 118
= 1 8710
subst 10075 8696 9 9734 8752
refl 10072
law 10077
subst 10074 9 8696 10076 10078
= 1 10073
addS 17 8
law 10081
subst 10080 10072 10069 10082 10078
subst 10071 10072 10044 10079 10083
= 10067 198
refl 10066
law 10086
subst 10085 19 20 1049 10087
subst 10068 10069 10044 10084 10088
addS 18 1
law 10090
subst 10065 10066 10044 10089 10091
intro 10092
gen 10093
mp 10047 10063 10094
gen 10095
gen 10096
mp 24 10042 10097
intro 10098
+ 198 5
= 8696 10100
imp 14 10101
all 10102
= 2351 2
ind 14
= 1 7959
refl 2
law 10107
subst 10106 2 1 6573 10108
subst 9499 1 2 10109 8393
mp 10104 10105 10110
= 9687 1
s 13
+ 6 17
= 1 10114
spec 11 1 1049
spec 10 5 10116
refl 10100
law 10118
subst 10115 10100 10113 10117 10119
= 9687 198
refl 9
law 10122
subst 10121 8 13 1049 10123
subst 10112 10113 10100 10120 10124
subst 8711 9 10100 10125 9734
intro 10126
gen 10127
mp 10103 10111 10128
gen 10129
mp 16 10099 10130
intro 10131
+ 6 198
s 8696
= 10133 10134
imp 10 10135
all 10136
+ 198 0
= 10138 8390
ind 10
+ 6 0
= 10141 1
subst 8651 1 2351 10058 8673
add0 198
law 10144
subst 10142 198 8390 10143 10145
mp 10139 10140 10146
+ 173 6
= 10148 1
s 7
s 8712
= 10151 1
s 9
s 9687
= 10154 198
refl 10153
law 10156
subst 10155 9 8696 10076 10157
= 10151 198
refl 10150
law 10160
subst 10159 7 9 1049 10161
subst 10152 10153 10134 10158 10162
addS 6 1
law 10164
subst 10149 10150 10134 10163 10165
intro 10166
gen 10167
mp 10137 10147 10168
gen 10169
mp 12 10132 10170
intro 10171
+ 0 198
= 10173 198
imp 3 10174
all 10175
= 1111 0
ind 3
mp 10177 10178 1118
+ 0 6
= 10180 1
s 2
s 7959
= 10183 198
refl 10182
law 10185
subst 10184 2 1 1049 10186
addS 0 1
law 10188
subst 10181 10182 198 10187 10189
intro 10190
gen 10191
mp 10176 10179 10192
mp 4 10172 10193"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = (n0 * n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = (n0 * n1)))))) :=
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
