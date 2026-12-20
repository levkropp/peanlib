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
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
s 9
= 10 8
= 1 8
imp 11 12
+ 9 1
= 14 10
imp 15 4
all 16
imp 17 4
s 0
+ 19 1
= 20 10
imp 21 4
all 22
imp 23 4
* 10 0
+ 25 1
v n2
= 26 27
imp 28 4
imp 24 29
imp 30 4
imp 31 4
all 32
imp 33 4
imp 18 34
imp 35 4
imp 13 36
imp 37 4
* 10 1
= 39 0
imp 38 40
all 41
imp 7 42
all 43"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 17 0
= 5 0
imp 265 266
= 193 98
imp 268 80
all 269
imp 270 80
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 271 284
imp 285 80
imp 267 286
imp 287 80
imp 265 168
+ 134 1
= 290 113
imp 291 80
imp 275 292
imp 293 80
imp 294 80
all 295
imp 296 80
imp 271 297
imp 298 80
imp 289 299
imp 300 80
imp 301 90
imp 288 302
all 303
all 304
all 305
all 306
= 7 98
imp 308 80
all 309
imp 310 80
+ 66 1
= 312 98
imp 313 80
imp 311 314
imp 315 80
imp 316 288
all 317
all 318
all 319
all 320
* 98 1
= 322 17
imp 323 80
all 324
imp 325 80
= 290 17
imp 327 80
imp 275 328
imp 329 80
imp 330 80
all 331
imp 332 80
imp 271 333
imp 334 80
imp 289 335
imp 336 80
= 67 5
imp 337 338
imp 326 339
all 340
all 341
all 342
+ 1 1
= 5 344
imp 345 80
all 346
imp 347 80
s 51
* 349 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 348 354
imp 354 348
imp 356 80
imp 355 357
imp 358 80
all 359
= 349 0
imp 361 168
= 193 349
imp 363 80
all 364
imp 365 80
= 7 349
imp 367 80
all 368
imp 369 80
* 349 5
+ 371 1
= 372 17
imp 373 80
imp 370 374
imp 375 80
imp 376 80
all 377
imp 378 80
imp 366 379
imp 380 80
imp 362 381
imp 382 80
= 350 17
imp 384 80
all 385
imp 386 80
= 350 98
imp 388 80
all 389
imp 390 80
= 372 98
imp 392 80
imp 370 393
imp 394 80
imp 395 80
all 396
imp 397 80
imp 366 398
imp 399 80
imp 362 400
imp 401 80
imp 402 384
imp 391 403
imp 383 351
imp 387 405
all 406
hyp
spec 342 349 408
spec 407 5 409
spec 404 1 410
= 17 344
imp 412 80
all 413
imp 414 80
imp 415 387
imp 387 415
imp 417 80
imp 416 418
spec 359 5 408
mp 416 408 408
intro 421
intro 422
mp 419 420 423
intro 424
dne 425
mp 415 426 408
mp 387 411 427
mp 383 428 408
intro 429
gen 430
intro 431
gen 432
intro 433
spec 385 1 408
= 371 1
= 1 17
refl 5
law 438
subst 437 5 344 408 439
+ 51 51
* 441 1
* 441 5
= 443 1
+ 52 52
* 51 5
+ 446 446
= 447 1
+ 1 52
+ 5 446
= 450 8
spec 53 1 408
refl 449
law 453
subst 451 52 1 452 454
+ 1 446
= 447 456
refl 445
law 458
subst 457 52 1 452 459
subst 448 449 344 455 460
= 442 445
+ 51 5
* 463 1
+ 52 56
= 464 465
all 466
spec 77 51 408
spec 467 51 468
spec 462 1 469
subst 444 445 344 461 470
= 371 61
= 1 441
= 441 1
+ 51 0
s 475
= 476 170
add0 51
law 478
refl 476
law 480
subst 477 475 51 479 481
addS 51 0
law 483
subst 474 476 349 482 484
refl 441
law 486
subst 473 441 349 485 487
refl 350
law 489
subst 472 349 441 488 490
subst 436 442 344 471 491
subst 436 344 5 440 492
mp 351 435 493
intro 494
mp 387 408 495
intro 496
gen 497
mp 347 408 498
intro 499
dne 500
intro 501
mp 355 408 502
spec 413 1 408
= 1 371
subst 505 350 5 408 490
subst 253 350 344 492 506
mp 345 504 507
intro 508
mp 415 408 509
intro 510
gen 511
mp 353 408 512
intro 513
dne 514
intro 515
mp 356 503 516
intro 517
gen 518
mp 360 434 519
intro 520
= 134 17
= 98 0
imp 523 80
= 132 1
* 113 1
= 132 526
imp 523 168
= 193 113
imp 529 80
all 530
imp 531 80
= 247 98
imp 533 80
imp 245 534
imp 535 80
imp 536 80
all 537
imp 538 80
imp 532 539
imp 540 80
imp 528 541
imp 542 80
imp 523 266
= 133 98
imp 545 80
imp 245 546
imp 547 80
imp 548 80
all 549
imp 550 80
imp 532 551
imp 552 80
imp 544 553
imp 554 80
= 113 0
imp 556 265
= 193 209
imp 558 80
all 559
imp 560 80
v n6
= 7 562
imp 563 80
all 564
imp 565 80
* 209 98
+ 567 1
= 568 113
imp 569 80
imp 566 570
imp 571 80
imp 572 80
all 573
imp 574 80
imp 561 575
imp 576 80
imp 557 577
imp 578 80
imp 556 168
* 209 5
+ 581 1
= 582 113
imp 583 80
imp 566 584
imp 585 80
imp 586 80
all 587
imp 588 80
imp 561 589
imp 590 80
imp 580 591
imp 592 80
imp 593 253
imp 579 594
= 209 0
imp 596 266
= 193 562
imp 598 80
all 599
imp 600 80
v n7
= 7 602
imp 603 80
all 604
imp 605 80
* 562 17
+ 607 1
= 608 209
imp 609 80
imp 606 610
imp 611 80
imp 612 80
all 613
imp 614 80
imp 601 615
imp 616 80
imp 597 617
imp 618 80
imp 596 168
* 562 5
+ 621 1
= 622 209
imp 623 80
imp 606 624
imp 625 80
imp 626 80
all 627
imp 628 80
imp 601 629
imp 630 80
imp 620 631
imp 632 80
imp 633 90
imp 619 634
all 635
= 277 562
imp 637 80
imp 275 638
imp 639 80
imp 640 80
all 641
imp 642 80
imp 271 643
imp 644 80
imp 267 645
imp 646 80
= 290 562
imp 648 80
imp 275 649
imp 650 80
imp 651 80
all 652
imp 653 80
imp 271 654
imp 655 80
imp 289 656
imp 657 80
imp 658 90
imp 647 659
all 660
all 661
spec 306 17 408
spec 662 98 663
spec 636 5 664
spec 595 1 665
mp 555 666 408
+ 322 0
= 668 17
imp 669 80
imp 532 670
imp 671 80
imp 556 266
* 209 17
+ 674 1
= 675 113
imp 676 80
imp 566 677
imp 678 80
imp 679 80
all 680
imp 681 80
imp 561 682
imp 683 80
imp 673 684
imp 685 80
imp 536 686
imp 586 619
all 688
= 312 209
imp 690 80
imp 311 691
imp 692 80
imp 693 647
all 694
all 695
spec 320 17 408
spec 696 98 697
spec 689 1 698
spec 687 0 699
= 0 98
imp 701 80
= 2 113
imp 703 80
all 704
imp 705 80
= 0 1
imp 707 80
imp 708 197
imp 88 709
spec 187 0 408
spec 710 98 711
spec 88 98 408
mp 706 712 713
refl 0
law 715
subst 168 0 98 408 716
mp 523 408 717
intro 718
mp 702 714 719
mp 532 408 720
+ 246 0
= 722 1
* 1 98
= 1 246
* 1 113
= 526 726
spec 63 98 408
spec 727 1 728
refl 322
law 730
subst 725 322 724 729 731
+ 724 0
add0 724
law 734
+ 1 0
= 722 736
refl 668
law 738
subst 737 322 724 729 739
subst 723 733 724 735 740
subst 723 724 322 732 741
subst 723 322 17 408 742
mp 669 721 743
intro 744
mp 672 700 745
mp 543 667 746
refl 134
law 748
subst 527 5 1 747 749
subst 525 322 17 408 750
mp 522 408 751
intro 752
* 0 5
* 0 17
= 755 1
= 754 1
= 754 61
= 1 113
refl 98
law 760
subst 759 98 0 408 761
refl 48
law 763
subst 758 0 98 762 764
subst 757 322 17 408 765
= 1 754
spec 49 1 408
subst 767 48 0 768 764
spec 49 5 408
subst 756 0 48 769 770
subst 756 48 17 766 771
* 1 17
= 132 773
subst 774 98 0 408 749
subst 525 754 17 772 775
mp 522 408 776
intro 777
mp 524 753 778
intro 779
dne 780
mp 522 408 781
intro 782
gen 783
mp 325 408 784
intro 785
dne 786
intro 787
intro 788
gen 789
gen 790
gen 791
mp 343 521 792
intro 793
= 0 17
imp 197 708
spec 166 0 408
spec 796 17 797
= 193 6
imp 799 80
all 800
imp 801 80
= 193 145
imp 803 80
all 804
imp 805 80
imp 163 197
imp 806 807
= 193 17
imp 809 80
all 810
imp 811 80
imp 94 197
imp 812 813
all 814
spec 111 51 408
spec 815 170 816
spec 808 17 817
imp 88 802
spec 152 0 408
spec 819 1 820
spec 88 1 408
mp 88 821 822
mp 802 818 823
mp 311 408 408
intro 825
intro 826
mp 315 408 827
intro 828
dne 829
mp 311 824 830
mp 271 798 831
= 1 98
refl 17
law 834
subst 833 17 0 408 835
mp 795 832 836
intro 837
dne 838
intro 839
mp 267 408 840
spec 282 1 408
mp 316 842 408
intro 843
intro 844
mp 285 841 845
intro 846
intro 847
gen 848
gen 849
gen 850
gen 851
mp 321 794 852
intro 853
imp 265 80
mp 285 408 408
intro 856
intro 857
mp 287 408 858
intro 859
dne 860
imp 795 80
= 2 98
imp 863 80
all 864
imp 865 80
spec 710 17 711
spec 88 17 408
mp 866 867 868
subst 168 0 17 408 716
mp 265 408 870
intro 871
mp 862 869 872
mp 271 861 873
= 133 209
imp 875 80
imp 245 876
imp 877 80
imp 878 80
all 879
imp 880 80
imp 532 881
imp 882 80
imp 544 883
mp 882 408 408
intro 885
intro 886
mp 884 408 887
intro 888
dne 889
mp 532 890 720
= 98 17
imp 892 164
= 146 209
imp 894 80
all 895
imp 896 80
+ 236 5
= 898 209
imp 899 80
imp 897 900
imp 901 80
= 231 562
imp 903 80
all 904
imp 905 80
* 209 113
+ 907 17
= 908 562
imp 909 80
imp 906 910
imp 911 80
= 568 562
imp 913 80
imp 566 914
imp 915 80
= 113 98
imp 917 254
imp 918 80
imp 916 919
imp 912 920
= 208 602
imp 922 80
all 923
imp 924 80
* 562 209
+ 926 98
= 927 602
imp 928 80
imp 925 929
imp 930 80
= 622 602
imp 932 80
imp 606 933
imp 934 80
= 209 5
= 98 1
imp 937 80
imp 936 938
imp 939 80
imp 935 940
imp 931 941
all 942
v n8
= 231 944
imp 945 80
all 946
imp 947 80
* 602 562
+ 949 17
= 950 944
imp 951 80
imp 948 952
imp 953 80
= 7 944
imp 955 80
all 956
imp 957 80
* 602 5
+ 959 1
= 960 944
imp 961 80
imp 958 962
imp 963 80
= 562 5
imp 965 254
imp 966 80
imp 964 967
imp 954 968
all 969
all 970
v n9
= 231 972
imp 973 80
all 974
imp 975 80
* 944 98
+ 977 17
= 978 972
imp 979 80
imp 976 980
imp 981 80
= 7 972
imp 983 80
all 984
imp 985 80
* 944 5
+ 987 1
= 988 972
imp 989 80
imp 986 990
imp 991 80
imp 992 256
imp 982 993
all 994
all 995
all 996
v n10
= 237 998
imp 999 80
imp 235 1000
imp 1001 80
= 247 998
imp 1003 80
imp 245 1004
imp 1005 80
imp 1006 256
imp 1002 1007
all 1008
all 1009
all 1010
all 1011
spec 263 209 408
spec 1012 113 1013
spec 997 98 1014
spec 971 5 1015
spec 943 17 1016
spec 921 1 1017
mp 902 1018 408
mp 878 1019 408
mp 892 408 408
intro 1021
intro 1022
mp 893 1020 1023
intro 1024
dne 1025
intro 1026
mp 875 408 408
intro 1028
intro 1029
mp 877 408 1030
intro 1031
dne 1032
mp 875 1027 1033
intro 1034
mp 245 408 408
intro 1036
intro 1037
mp 877 408 1038
intro 1039
dne 1040
mp 245 1035 1041
intro 1042
mp 878 1043 408
mp 892 408 1044
intro 1045
gen 1046
mp 880 891 1047
intro 1048
dne 1049
intro 1050
mp 278 408 408
intro 1052
intro 1053
mp 280 408 1054
intro 1055
dne 1056
mp 278 1051 1057
intro 1058
mp 275 408 408
intro 1060
intro 1061
mp 280 408 1062
intro 1063
dne 1064
mp 275 1059 1065
intro 1066
mp 281 1067 408
mp 37 408 1068
intro 1069
gen 1070
mp 283 874 1071
intro 1072
dne 1073
mp 90 408 1074
intro 1075
= 1 5
mp 289 408 408
intro 1078
intro 1079
mp 300 408 1080
intro 1081
dne 1082
mp 265 1083 408
refl 1
law 1085
subst 1077 1 0 1084 1086
mp 267 408 408
intro 1088
intro 1089
mp 287 408 1090
intro 1091
dne 1092
mp 265 1093 408
subst 253 0 1 1087 1094
mp 90 408 1095
intro 1096
mp 855 1076 1097
intro 1098
dne 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
gen 1105
mp 307 854 1106
intro 1107
= 209 170
imp 1109 80
all 1110
spec 198 113 408
= 193 230
imp 1113 80
all 1114
imp 1115 80
= 193 207
imp 1117 80
all 1118
imp 1119 80
= 208 5
imp 1121 80
all 1122
imp 1123 80
imp 1124 197
imp 1120 1125
spec 815 145 816
spec 1126 113 1127
spec 819 17 820
mp 866 1129 868
mp 1116 1128 1130
mp 235 408 408
intro 1132
intro 1133
mp 240 408 1134
intro 1135
dne 1136
mp 235 1131 1137
mp 561 1112 1138
= 113 17
imp 252 80
imp 1140 1141
imp 1142 80
= 208 6
imp 1144 80
all 1145
imp 1146 80
* 170 113
+ 1148 98
= 1149 562
imp 1150 80
imp 1147 1151
imp 1152 80
* 170 17
+ 1154 5
= 1155 562
imp 1156 80
imp 150 1157
imp 1158 80
= 99 209
imp 1160 80
all 1161
imp 1162 80
+ 209 1
= 1164 98
imp 1165 80
all 1166
imp 1167 80
+ 562 1
= 1169 5
imp 1170 80
all 1171
imp 1172 80
= 8 562
imp 1174 80
all 1175
imp 1176 80
= 209 1
imp 1177 1178
imp 1173 1179
spec 191 113 408
spec 1180 17 1181
= 231 145
imp 1183 80
all 1184
imp 1185 80
* 6 98
+ 1187 17
= 1188 602
+ 55 113
= 1190 602
= 8 113
imp 1192 80
all 1193
imp 1194 80
imp 1191 1195
imp 1189 1196
imp 1186 1197
= 208 230
imp 1199 80
all 1200
imp 1201 80
* 145 5
+ 1203 98
= 1204 944
* 145 1
+ 1206 209
= 1207 944
imp 1208 181
imp 1205 1209
imp 1202 1210
all 1211
+ 210 1
= 1213 207
imp 1214 80
all 1215
imp 1216 80
* 230 5
+ 1218 113
= 1219 972
* 230 1
+ 1221 17
= 1222 972
imp 1223 181
imp 1220 1224
imp 1217 1225
all 1226
all 1227
= 216 998
= 219 998
imp 1230 181
imp 1229 1231
imp 214 1232
all 1233
all 1234
all 1235
v n11
= 216 1237
= 219 1237
imp 1239 181
imp 1238 1240
imp 214 1241
all 1242
all 1243
all 1244
all 1245
spec 228 562 408
spec 1246 1 1247
spec 1236 5 1248
spec 1228 98 1249
spec 1212 17 1250
spec 1198 113 1251
mp 150 1252 408
mp 1156 1253 408
mp 1150 1254 408
mp 1168 1182 1255
= 1213 145
imp 1257 80
all 1258
imp 1259 80
* 6 209
+ 1261 113
= 1262 602
+ 55 17
= 1264 602
imp 1265 1177
imp 1263 1266
imp 1260 1267
s 562
+ 1269 1
= 1270 230
imp 1271 80
all 1272
imp 1273 80
+ 1203 209
= 1275 944
+ 1206 98
= 1277 944
imp 1278 181
imp 1276 1279
imp 1274 1280
all 1281
s 602
+ 1283 1
= 1284 207
imp 1285 80
all 1286
imp 1287 80
+ 1218 562
= 1289 972
imp 1290 1224
imp 1288 1291
all 1292
all 1293
spec 1236 98 1248
spec 1294 5 1295
spec 1282 113 1296
spec 1268 17 1297
mp 1147 1298 408
mp 1150 1299 408
mp 1156 1300 408
mp 1163 1256 1301
mp 1140 408 1302
+ 1148 5
= 1149 1304
+ 1 113
= 1306 42
imp 1307 1140
+ 1 209
= 1309 13
imp 1310 936
all 1311
spec 46 98 408
spec 1312 5 1313
spec 1308 1148 1314
= 1262 1
= 602 1
= 1188 1264
= 1 209
refl 113
law 1320
subst 1319 113 17 1302 1321
refl 1155
law 1323
subst 1318 17 113 1322 1324
= 1 1188
subst 1326 1155 562 408 1324
subst 1317 1155 1304 1325 1327
subst 1316 562 1304 1328 408
mp 1305 1315 1329
mp 252 1303 1330
intro 1331
intro 1332
mp 1156 408 408
intro 1334
intro 1335
mp 1158 408 1336
intro 1337
dne 1338
mp 1156 1333 1339
intro 1340
mp 150 408 408
intro 1342
intro 1343
mp 1158 408 1344
intro 1345
dne 1346
mp 150 1341 1347
intro 1348
= 231 5
imp 1350 80
all 1351
imp 1352 80
+ 724 17
= 1354 602
imp 1355 80
imp 1353 1356
imp 1357 80
subst 1358 209 170 408 408
mp 1159 1349 1359
intro 1360
mp 1150 408 408
intro 1362
intro 1363
mp 1152 408 1364
intro 1365
dne 1366
mp 1150 1361 1367
intro 1368
mp 1147 408 408
intro 1370
intro 1371
mp 1152 408 1372
intro 1373
dne 1374
mp 1147 1369 1375
intro 1376
= 1213 5
imp 1378 80
all 1379
imp 1380 80
* 1 209
+ 1382 113
= 1383 602
imp 1384 80
imp 1381 1385
imp 1386 80
subst 1387 209 170 408 408
mp 1153 1377 1388
mp 1143 408 1389
intro 1390
gen 1391
mp 1111 1139 1392
intro 1393
dne 1394
intro 1395
intro 1396
gen 1397
gen 1398
gen 1399
gen 1400
gen 1401
gen 1402
mp 264 1108 1403
intro 1404
* 210 17
+ 1406 113
s 1407
+ 1408 1
= 1409 1407
imp 1410 80
all 1411
imp 1412 80
spec 158 216 408
* 210 5
+ 1415 98
+ 1416 1
= 1417 1407
imp 1418 80
all 1419
imp 1420 80
= 1409 1416
imp 1422 80
all 1423
imp 1424 80
* 1269 98
+ 1426 209
s 1427
+ 1428 1
* 1269 17
+ 1430 113
= 1429 1431
imp 1432 80
all 1433
imp 1434 80
+ 1431 1
= 1436 5
imp 1437 80
all 1438
imp 1439 80
= 1429 5
imp 1441 80
all 1442
imp 1443 80
imp 1440 1444
imp 1435 1445
* 1283 113
+ 1447 562
s 1448
+ 1449 1
= 1450 17
imp 1451 80
all 1452
imp 1453 80
= 1450 5
imp 1455 80
all 1456
imp 1457 80
imp 94 1458
imp 1454 1459
all 1460
s 216
spec 111 1462 408
spec 1461 219 1463
spec 1446 216 1464
+ 1406 210
+ 1466 1
= 1467 1416
imp 1468 80
all 1469
imp 1470 80
= 1409 1466
imp 1472 80
all 1473
imp 1474 80
+ 1426 1269
= 1429 1476
imp 1477 80
all 1478
imp 1479 80
+ 1476 1
= 1481 5
imp 1482 80
all 1483
imp 1484 80
imp 1485 1444
imp 1480 1486
+ 215 207
spec 1461 1488 1463
spec 1487 219 1489
+ 1406 207
+ 1491 1
= 1492 1466
imp 1493 80
all 1494
imp 1495 80
= 1409 1491
imp 1497 80
all 1498
imp 1499 80
+ 1426 210
= 1429 1501
imp 1502 80
all 1503
imp 1504 80
+ 1501 1
= 1506 5
imp 1507 80
all 1508
imp 1509 80
imp 1510 1444
imp 1505 1511
+ 215 230
spec 1461 1513 1463
spec 1512 1488 1514
= 1462 1513
= 1408 1
imp 1517 1444
spec 96 1462 408
spec 1518 1513 1519
= 1 1491
addS 215 98
law 1522
refl 1513
law 1524
subst 1521 1513 1462 1523 1525
mp 1516 1520 1526
mp 1500 1515 1527
+ 1406 1
= 1529 1406
imp 1530 80
all 1531
imp 1532 80
+ 1426 1
= 1534 1426
imp 1535 80
all 1536
imp 1537 80
+ 1426 5
= 1506 1539
imp 1540 80
all 1541
imp 1542 80
imp 1381 1543
imp 1538 1544
+ 1447 1
= 1546 1447
imp 1547 80
all 1548
imp 1549 80
+ 1447 17
+ 1551 1
+ 1447 5
= 1552 1553
imp 1554 80
all 1555
imp 1556 80
imp 94 1557
imp 1550 1558
all 1559
s 944
* 1561 209
+ 1562 1
= 1563 98
imp 1564 80
all 1565
imp 1566 80
+ 1562 17
+ 1568 1
= 1569 121
imp 1570 80
all 1571
imp 1572 80
imp 94 1573
imp 1567 1574
all 1575
all 1576
spec 130 215 408
spec 1577 215 1578
spec 1560 230 1579
spec 1545 207 1580
spec 83 215 408
mp 1533 1581 1582
mp 214 1583 408
mp 1496 1528 1584
mp 1475 1490 1585
+ 1415 1
= 1587 1416
imp 1588 80
all 1589
imp 1590 80
= 1467 1415
imp 1592 80
all 1593
imp 1594 80
= 1481 1430
imp 1596 80
all 1597
imp 1598 80
+ 1430 1
= 1600 5
imp 1601 80
all 1602
imp 1603 80
imp 1604 1485
imp 1599 1605
+ 1447 1283
+ 1607 1
= 1608 17
imp 1609 80
all 1610
imp 1611 80
= 1608 5
imp 1613 80
all 1614
imp 1615 80
imp 94 1616
imp 1612 1617
all 1618
spec 111 1488 408
spec 1619 218 1620
spec 1606 219 1621
* 210 145
+ 1623 1
= 1624 1415
imp 1625 80
all 1626
imp 1627 80
= 1467 1623
imp 1629 80
all 1630
imp 1631 80
* 1269 230
= 1481 1633
imp 1634 80
all 1635
imp 1636 80
+ 1633 1
= 1638 5
imp 1639 80
all 1640
imp 1641 80
imp 1642 1485
imp 1637 1643
* 207 6
spec 1619 1645 1620
spec 1644 218 1646
= 1488 1645
= 1466 1
imp 1649 1485
spec 96 1488 408
spec 1650 1645 1651
= 1 1623
mulS 207 5
law 1654
refl 1645
law 1656
subst 1653 1645 1488 1655 1657
mp 1648 1652 1658
mp 1632 1647 1659
= 1213 210
imp 1661 80
all 1662
imp 1663 80
= 1270 1269
imp 1665 80
all 1666
imp 1667 80
* 1269 5
= 1638 1669
imp 1670 80
all 1671
imp 1672 80
imp 1353 1673
imp 1668 1674
= 1284 1283
imp 1676 80
all 1677
imp 1678 80
* 1283 17
+ 1680 1
* 1283 5
= 1681 1682
imp 1683 80
all 1684
imp 1685 80
imp 94 1686
imp 1679 1687
all 1688
+ 1561 1
= 1690 98
imp 1691 80
all 1692
imp 1693 80
* 1561 17
+ 1695 1
= 1696 134
imp 1697 80
all 1698
imp 1699 80
imp 94 1700
imp 1694 1701
all 1702
all 1703
spec 143 207 408
spec 1704 207 1705
spec 1689 6 1706
spec 1675 1 1707
spec 83 207 408
mp 1664 1708 1709
mp 163 1710 408
mp 1628 1660 1711
mp 1595 1622 1712
= 219 219
spec 1589 17 408
refl 219
law 1716
mp 1714 1715 1717
intro 1718
mp 1591 1713 1719
mp 1471 1586 1720
mp 1425 1465 1721
= 219 216
= 1416 1
imp 1724 1440
spec 96 219 408
spec 1725 216 1726
= 1 1407
refl 216
law 1729
subst 1728 216 209 408 1730
subst 1724 209 216 1731 408
mp 1723 1727 1732
mp 1421 1722 1733
mp 1413 1414 1734
intro 1735
imp 181 80
spec 205 1 408
spec 204 5 1738
mp 1737 1739 408
mp 163 1736 1740
intro 1741
dne 1742
intro 1743
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
gen 1750
gen 1751
mp 229 1405 1752
intro 1753
imp 1077 80
spec 187 1 408
spec 186 5 1756
imp 107 80
= 8 98
imp 1759 80
all 1760
imp 1761 80
imp 1758 1762
spec 183 5 408
spec 1763 1 1764
mp 177 1765 408
mp 181 1757 1766
imp 253 107
spec 96 5 408
spec 1768 1 1769
subst 1077 1 5 408 1086
mp 90 1770 1771
mp 94 408 1772
intro 1773
mp 1755 1767 1774
intro 1775
gen 1776
gen 1777
mp 206 1754 1778
intro 1779
spec 175 1 408
spec 796 1 797
mp 197 1782 408
subst 1077 1 0 408 1086
mp 707 1783 1784
intro 1785
mp 169 1781 1786
intro 1787
gen 1788
mp 199 1780 1789
intro 1790
= 146 17
imp 1792 80
all 1793
imp 1794 80
spec 158 5 408
= 231 17
imp 1797 80
all 1798
imp 1799 80
imp 94 1353
imp 1800 1801
= 208 17
imp 1803 80
all 1804
imp 1805 80
imp 94 1124
imp 1806 1807
all 1808
spec 111 6 408
spec 1809 1 1810
spec 1802 5 1811
imp 254 1353
imp 107 1813
spec 187 5 408
spec 1814 1 1815
mp 94 1816 408
mp 164 1817 408
mp 163 1812 1818
mp 181 1819 408
mp 1795 1796 1820
intro 1821
dne 1822
intro 1823
intro 1824
gen 1825
gen 1826
mp 192 1791 1827
intro 1828
mp 169 1781 408
= 208 98
imp 1831 80
all 1832
imp 1833 80
spec 1832 1 408
+ 207 5
= 1836 1
= 1 119
refl 121
law 1839
subst 1838 121 17 408 1840
subst 833 17 121 1841 835
= 1836 114
subst 437 5 170 408 439
+ 1 98
+ 51 1845
+ 98 170
+ 113 6
= 1 1848
= 1848 1
+ 98 193
+ 113 463
= 1852 1
+ 51 99
+ 113 5
+ 51 1855
= 1856 193
= 114 1306
spec 15 98 408
spec 1858 1 1859
refl 1854
law 1861
subst 1857 99 1845 1860 1862
+ 113 193
+ 51 114
= 1864 1865
+ 209 8
+ 5 1164
= 1867 1868
all 1869
spec 34 98 408
spec 1870 51 1871
spec 1866 1 1872
subst 1853 1854 1846 1863 1873
= 1848 114
= 6 1
+ 1 51
spec 15 1 408
spec 14 51 1878
+ 5 51
= 1 1880
= 1880 1
s 736
+ 5 0
s 1884
= 1885 170
add0 1
law 1887
refl 1883
law 1889
subst 1886 736 1 1888 1890
addS 1 0
law 1892
subst 1882 1883 170 1891 1893
refl 1877
law 1895
subst 1881 1877 170 1894 1896
subst 1876 1877 193 1879 1897
refl 1847
law 1899
subst 1875 170 193 1898 1900
subst 1850 1851 1846 1874 1901
subst 1849 1847 1846 1902 1900
+ 51 98
+ 1904 1
+ 51 113
+ 1906 5
= 1907 1
+ 1906 1
= 1909 1865
+ 463 1
+ 51 8
= 1911 1912
all 1913
spec 23 51 408
spec 1914 98 1915
spec 1910 1 1916
subst 1908 1854 1846 1863 1917
= 1836 13
= 207 1
+ 98 51
spec 1858 51 1859
+ 113 51
= 1 1923
= 1923 1
+ 98 0
s 1926
+ 113 0
s 1928
= 1929 170
add0 98
law 1931
refl 1927
law 1933
subst 1930 1926 98 1932 1934
addS 98 0
law 1936
subst 1925 1927 230 1935 1937
refl 1921
law 1939
subst 1924 1921 230 1938 1940
subst 1920 1921 1904 1922 1941
refl 231
law 1943
subst 1919 230 1904 1942 1944
subst 1837 1905 1846 1918 1945
subst 1837 1846 1847 1903 1946
subst 1843 170 5 1844 1947
subst 1837 121 17 1842 1948
mp 1797 1835 1949
intro 1950
mp 1834 408 1951
intro 1952
gen 1953
mp 173 1830 1954
intro 1955
dne 1956
mp 1800 408 1957
intro 1958
= 98 99
= 1 1926
+ 17 0
add0 17
law 1963
refl 1962
law 1965
subst 1961 1962 17 1964 1966
subst 1960 0 1 1784 1967
subst 937 25 5 408 1968
mp 37 408 1969
intro 1970
dne 1971
mp 1800 408 1972
intro 1973
mp 169 1959 1974
intro 1975
dne 1976
mp 1800 408 1977
intro 1978
gen 1979
mp 93 408 1980
intro 1981
dne 1982
intro 1983
intro 1984
gen 1985
gen 1986
mp 188 1829 1987
intro 1988
imp 163 80
= 8 145
imp 1991 80
all 1992
imp 1993 80
imp 1990 1994
all 1995
imp 183 1996
all 1997
imp 88 80
= 8 0
imp 2000 80
all 2001
imp 2002 80
imp 1999 2003
all 2004
ind 183
mp 88 408 822
intro 2007
dne 2008
intro 2009
gen 2010
mp 2005 2006 2011
= 25 230
imp 2013 80
all 2014
imp 2015 80
= 8 207
imp 2017 80
all 2018
imp 2019 80
spec 152 1 408
spec 151 17 2021
= 114 5
imp 2023 80
all 2024
imp 2025 80
imp 2026 80
imp 2027 1195
spec 2028 1 408
imp 2026 1147
spec 152 17 408
spec 2030 1 2031
mp 107 2032 408
subst 1124 170 5 1844 2033
mp 1800 408 2034
intro 2035
mp 1758 2029 2036
mp 1762 2022 2037
subst 2020 170 5 1844 2038
mp 2016 408 2039
intro 2040
gen 2041
mp 173 1830 2042
intro 2043
dne 2044
mp 1994 408 2045
intro 2046
= 8 230
imp 2048 80
all 2049
imp 2050 80
spec 88 6 408
subst 2051 0 1 1784 2052
mp 1994 408 2053
intro 2054
mp 169 2047 2055
intro 2056
dne 2057
intro 2058
gen 2059
intro 2060
gen 2061
mp 1998 2012 2062
mp 184 1989 2063
intro 2064
= 170 0
imp 2066 80
= 6 170
imp 2068 80
all 2069
imp 2070 80
imp 2067 2071
imp 175 2072
all 2073
= 0 0
imp 2075 80
= 0 170
imp 2077 80
all 2078
imp 2079 80
imp 2076 2080
ind 175
mp 2075 408 716
intro 2083
dne 2084
intro 2085
mp 2081 2082 2086
= 170 170
spec 2069 1 408
refl 170
law 2090
mp 2088 2089 2091
intro 2092
intro 2093
intro 2094
gen 2095
mp 2074 2087 2096
mp 176 2065 2097
intro 2098
mp 163 1812 408
spec 96 1 408
spec 95 5 2101
subst 437 5 1 408 439
mp 1077 2102 2103
mp 181 2100 2104
mp 1795 1796 2105
intro 2106
intro 2107
gen 2108
gen 2109
mp 167 2099 2110
intro 2111
nz 1
law 2113
+ 5 170
= 2115 1884
+ 1 6
= 2117 736
= 6 0
imp 2118 2119
+ 1 145
= 2121 13
= 145 5
imp 2122 2123
all 2124
spec 46 170 408
spec 2125 0 2126
spec 2120 5 2127
+ 17 6
= 2129 1
+ 145 5
= 2131 1
= 1 1962
add0 5
law 2134
refl 1884
law 2136
subst 2133 1884 5 2135 2137
subst 2132 5 1884 2138 408
+ 51 13
= 1 2131
+ 51 17
+ 2142 5
= 2143 1
+ 51 18
= 2145 193
= 25 42
spec 15 5 408
spec 2147 1 2148
refl 1912
law 2150
subst 2146 8 13 2149 2151
+ 2142 1
+ 51 25
= 2153 2154
spec 1914 5 1915
spec 2155 1 2156
subst 2144 1912 2140 2152 2157
= 2131 13
= 145 1
spec 2147 51 2148
+ 17 51
= 1 2162
= 2162 1
s 1962
= 2165 170
refl 1885
law 2167
subst 2166 1884 5 2135 2168
addS 5 0
law 2170
subst 2164 1885 6 2169 2171
refl 1880
law 2173
subst 2163 1880 6 2172 2174
subst 2160 1880 463 2161 2175
refl 7
law 2177
subst 2159 6 463 2176 2178
subst 2132 1911 2140 2158 2179
subst 2141 7 2140 2180 2178
+ 5 193
+ 17 463
= 2183 1
+ 17 193
= 2185 2154
+ 98 8
+ 5 99
= 2187 2188
all 2189
spec 34 5 408
spec 2190 51 2191
spec 2186 1 2192
subst 2184 1912 2140 2152 2193
= 2129 25
refl 2115
law 2196
subst 2195 170 193 1898 2197
subst 2130 2182 2140 2194 2198
subst 2130 2140 7 2181 2199
subst 2130 7 1884 2139 2200
mp 2116 2128 2201
mp 2066 2114 2202
mp 80 408 2203
intro 2204
gen 2205
mp 156 408 2206
intro 2207
dne 2208
intro 2209
gen 2210
mp 159 2112 2211
intro 2212
spec 1184 1 408
+ 230 5
= 2215 170
= 1 121
refl 25
law 2218
subst 2217 25 5 408 2219
subst 437 5 25 2220 439
= 2215 1
+ 51 42
s 25
s 121
= 1 2225
= 2225 1
+ 42 51
+ 5 98
+ 2229 51
= 2230 1
+ 1 2142
= 2182 1912
spec 34 1 408
spec 33 51 2234
spec 2233 17 2235
+ 1 2162
+ 5 1921
= 2238 8
= 99 1845
spec 15 17 408
spec 2240 51 2241
refl 2237
law 2243
subst 2239 2162 2142 2242 2244
+ 2229 1
= 2246 2188
spec 23 1 408
spec 22 17 2248
spec 2247 51 2249
subst 2231 2237 2232 2245 2250
subst 2231 2232 2223 2236 2251
s 42
= 1 2230
+ 42 0
s 2255
+ 2229 0
s 2257
= 2258 170
add0 42
law 2260
refl 2256
law 2262
subst 2259 2255 42 2261 2263
addS 42 0
law 2265
subst 2231 2256 2253 2264 2266
refl 2228
law 2268
subst 2254 2228 2253 2267 2269
= 2225 170
spec 2240 1 2241
refl 2224
law 2273
subst 2271 25 42 2272 2274
subst 2227 2253 2228 2270 2275
subst 2227 2228 2223 2252 2276
subst 2226 2224 2223 2277 2274
+ 1904 5
= 2279 1
+ 51 121
= 2281 193
refl 2154
law 2283
subst 2282 25 42 2272 2284
= 1905 1854
spec 1914 17 1915
spec 2286 1 2287
subst 2280 2154 2223 2285 2288
= 2215 13
= 230 1
= 1 1921
= 1921 1
= 1927 170
refl 2165
law 2295
subst 2294 1962 17 1964 2296
addS 17 0
law 2298
subst 2293 2165 145 2297 2299
refl 2162
law 2301
subst 2292 2162 145 2300 2302
subst 2291 2162 2142 2242 2303
refl 146
law 2305
subst 2290 145 2142 2304 2306
subst 2222 2153 2223 2289 2307
subst 2222 2223 2224 2278 2308
subst 2216 25 5 2221 2309
mp 147 2214 2310
intro 2311
mp 1186 408 2312
intro 2313
gen 2314
mp 93 408 2315
intro 2316
dne 2317
intro 2318
gen 2319
gen 2320
mp 153 2213 2321
intro 2322
= 568 132
imp 2324 80
all 2325
imp 2326 80
* 562 113
+ 2328 1
= 2329 567
imp 2330 80
all 2331
imp 2332 80
* 5 98
+ 2334 526
+ 567 2335
= 2336 132
spec 2331 2335 408
* 17 113
+ 2339 61
+ 2328 2340
= 2341 724
+ 209 5
+ 562 17
= 1 2344
refl 2343
law 2346
subst 2345 2343 113 408 2347
subst 1319 113 2343 2348 1321
* 2344 5
+ 2339 2350
+ 2328 2351
* 2344 1
= 2352 2353
= 1 1855
refl 99
law 2356
subst 2355 99 17 408 2357
subst 833 17 99 2358 835
= 2352 1
* 98 209
+ 2334 2361
+ 1382 2362
+ 61 2363
* 2343 99
* 2344 1855
= 1 2366
= 2366 1
+ 5 209
* 2369 1845
+ 17 562
+ 5 113
* 2371 2372
= 2373 1
+ 61 2334
+ 1382 2361
+ 2375 2376
* 5 17
+ 2378 2339
* 5 562
* 113 562
+ 2380 2381
+ 2379 2382
= 2383 1
+ 2334 2376
+ 61 2385
+ 2339 2382
+ 2378 2387
+ 2378 1
= 2388 2389
+ 2380 1
+ 2339 2391
+ 2339 1
+ 2380 2393
= 2392 2394
+ 2361 8
+ 2361 1
+ 5 2397
= 2396 2398
all 2399
spec 34 2334 408
spec 2400 1382 2401
spec 2395 2361 2402
refl 2386
law 2404
subst 2390 2385 2363 2403 2405
+ 2379 1
+ 2378 2393
= 2407 2408
* 17 98
+ 2410 5
+ 2411 1
+ 2410 8
= 2412 2413
all 2414
spec 23 61 408
spec 2415 2334 2416
spec 2409 2376 2417
subst 2384 2386 2364 2406 2418
* 5 1845
* 209 1845
+ 2420 2421
* 17 2372
* 562 2372
+ 2423 2424
= 2425 1
+ 2375 2421
+ 2379 2424
= 2428 2407
= 2424 1
* 209 1
+ 2431 567
+ 621 2328
= 2433 1
+ 1382 567
+ 2380 2328
= 2436 2391
* 562 1
* 1 562
= 2438 2439
spec 63 209 408
spec 2440 98 2441
refl 2435
law 2443
subst 2437 567 2361 2442 2444
+ 1 2328
= 2433 2446
spec 2440 1 2441
refl 2432
law 2449
subst 2447 2431 1382 2448 2450
subst 2434 2435 2376 2445 2451
* 562 8
+ 621 2438
= 2453 2454
* 602 8
* 602 1
+ 959 2457
= 2456 2458
all 2459
spec 71 209 408
spec 2460 1 2461
spec 2455 98 2462
subst 2430 2432 2376 2452 2463
refl 2427
law 2465
subst 2429 2421 2376 2464 2466
+ 1 2424
= 2425 2468
= 2423 1
+ 56 2334
+ 66 2339
+ 1 2339
= 2472 2473
= 67 773
spec 63 5 408
spec 2475 1 2476
refl 2471
law 2478
subst 2474 56 61 2477 2479
* 98 8
+ 134 322
= 2481 2482
all 2483
spec 71 5 408
spec 2484 1 2485
spec 69 98 2486
subst 2470 2471 2375 2480 2487
refl 2422
law 2489
subst 2469 2420 2375 2488 2490
subst 2426 2427 2377 2467 2491
* 2371 1
+ 67 2438
= 2493 2494
* 121 1
+ 322 56
= 2496 2497
all 2498
spec 77 5 408
spec 2499 209 2500
spec 2495 1845 2501
subst 2374 2422 2377 2492 2502
subst 2374 2377 2364 2419 2503
* 2369 99
* 2371 1855
= 2506 2493
refl 2505
law 2508
subst 2507 99 1845 1860 2509
* 1 1855
= 2366 2511
+ 1 562
= 1169 2513
spec 15 209 408
spec 2514 5 2515
refl 2365
law 2517
subst 2512 2343 2369 2516 2518
subst 2368 2505 2370 2510 2519
subst 2368 2370 2364 2504 2520
subst 2367 2365 2364 2521 2518
+ 1382 2334
+ 61 2523
+ 2361 2524
+ 2380 2339
+ 2378 2526
+ 2381 2527
= 2528 1
+ 2361 2523
+ 61 2530
+ 2381 2526
+ 2378 2532
= 2533 2389
= 2532 1
+ 2361 2334
+ 1382 2536
+ 2381 2339
+ 2380 2538
= 2539 2391
+ 2381 1
+ 1 2381
= 2541 2542
spec 15 2361 408
spec 2543 2334 2544
refl 2537
law 2546
subst 2540 2536 2362 2545 2547
+ 2381 2391
+ 2380 2541
= 2549 2550
* 209 602
+ 2552 8
+ 2552 1
+ 5 2554
= 2553 2555
all 2556
spec 34 2361 408
spec 2557 1382 2558
spec 2551 2334 2559
subst 2535 2537 2363 2548 2560
refl 2531
law 2562
subst 2534 2530 2363 2561 2563
+ 2381 2389
+ 2378 2541
= 2565 2566
spec 2557 61 2558
spec 2567 2523 2568
subst 2529 2531 2364 2564 2569
* 2343 1
+ 2334 2571
+ 2361 2572
+ 2381 2351
= 2574 2541
= 2351 1
+ 61 1382
+ 2334 2577
+ 2378 2380
+ 2339 2579
= 2580 1
+ 2334 1382
+ 61 2582
+ 2339 2380
+ 2378 2584
= 2585 2389
= 2393 2473
spec 15 2334 408
spec 2587 1382 2588
refl 2583
law 2590
subst 2586 2582 2523 2589 2591
+ 2339 2389
= 2593 2408
spec 2400 61 2401
spec 2594 1382 2595
subst 2581 2583 2524 2592 2596
= 2351 2393
= 2350 1
* 2369 1
* 2371 5
= 2601 1
+ 56 2431
+ 66 621
= 2604 1
+ 61 2431
+ 2378 621
= 2607 2389
refl 2606
law 2609
subst 2608 2431 1382 2448 2610
+ 1 621
= 2604 2612
refl 2603
law 2614
subst 2613 56 61 2477 2615
subst 2605 2606 2577 2611 2616
spec 2495 1 2501
subst 2602 2603 2577 2617 2618
= 2350 61
refl 2571
law 2621
subst 2620 2343 2369 2516 2622
subst 2599 2600 2577 2619 2623
refl 2572
law 2625
subst 2598 2571 2577 2624 2626
subst 2576 2578 2524 2597 2627
refl 2573
law 2629
subst 2575 2572 2524 2628 2630
+ 1 2351
= 2352 2632
+ 567 2572
refl 2634
law 2635
subst 2633 567 2361 2442 2636
subst 2360 2573 2525 2631 2637
subst 2360 2525 2364 2570 2638
subst 2360 2364 2365 2522 2639
subst 2354 99 17 2359 2640
subst 2342 2343 113 2349 2641
mp 2337 2338 2642
intro 2643
mp 2333 408 2644
intro 2645
gen 2646
mp 102 408 2647
intro 2648
dne 2649
mp 2327 408 2650
intro 2651
gen 2652
mp 117 408 2653
intro 2654
dne 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 144 2323 2662
intro 2663
+ 209 98
+ 2665 1
= 2666 119
imp 2667 80
all 2668
imp 2669 80
+ 562 113
+ 2671 1
= 2672 2665
imp 2673 80
all 2674
imp 2675 80
+ 2665 8
= 2677 119
spec 2674 8 408
+ 2671 18
= 2680 1845
+ 2344 1
= 2680 2682
= 2680 1
+ 98 209
+ 5 2685
+ 1 2686
+ 2343 99
+ 2344 1855
= 1 2689
= 2689 1
+ 2369 1845
+ 2371 2372
= 2693 1
+ 1 2685
+ 5 2695
spec 2190 1 2191
spec 32 2685 2697
+ 209 1845
+ 5 2699
+ 562 2372
+ 17 2701
= 2702 25
= 2701 1
+ 1 2665
+ 5 2671
= 2706 8
spec 2514 98 2515
refl 2705
law 2709
subst 2707 2665 2685 2708 2710
+ 562 8
+ 5 1169
= 2712 2713
+ 602 8
+ 602 1
+ 5 2716
= 2715 2717
all 2718
spec 34 209 408
spec 2719 1 2720
spec 2714 98 2721
subst 2704 2705 2695 2711 2722
refl 2700
law 2724
subst 2703 2699 2695 2723 2725
+ 2371 1
+ 17 1169
= 2727 2728
+ 121 1
= 2730 2187
all 2731
spec 23 5 408
spec 2732 209 2733
spec 2729 1845 2734
subst 2694 2700 2696 2726 2735
subst 2694 2696 2687 2698 2736
+ 2369 99
+ 2371 1855
= 2739 2727
refl 2738
law 2741
subst 2740 99 1845 1860 2742
+ 1 1855
= 2689 2744
refl 2688
law 2746
subst 2745 2343 2369 2516 2747
subst 2691 2738 2692 2743 2748
subst 2691 2692 2687 2737 2749
subst 2690 2688 2687 2750 2747
+ 2685 13
+ 113 562
+ 5 17
+ 2753 2754
= 2755 1
+ 1 2369
+ 98 2757
+ 5 2371
+ 113 2759
= 2760 1
+ 98 2369
+ 1 2762
+ 113 2371
+ 5 2764
= 2765 8
+ 113 25
+ 17 114
= 2767 2768
spec 1870 5 1871
spec 2769 209 2770
refl 2763
law 2772
subst 2766 2762 2686 2771 2773
+ 113 8
+ 5 114
= 2775 2776
spec 1870 1 1871
spec 2777 2369 2778
subst 2761 2763 2687 2774 2779
+ 209 13
+ 98 2781
+ 562 2754
+ 113 2783
= 2784 114
= 2783 1
+ 1 2343
+ 5 2344
= 2788 8
refl 2787
law 2790
subst 2789 2343 2369 2516 2791
spec 2714 5 2721
subst 2786 2787 2757 2792 2793
refl 2782
law 2795
subst 2785 2781 2757 2794 2796
+ 2753 1
+ 113 1169
= 2798 2799
+ 2343 1
= 2801 1867
all 2802
spec 23 98 408
spec 2803 209 2804
spec 2800 13 2805
subst 2756 2782 2758 2797 2806
subst 2756 2758 2687 2780 2807
+ 2685 8
+ 2753 18
= 2810 2798
refl 2809
law 2812
subst 2811 8 13 2149 2813
+ 1 18
= 2680 2815
refl 2677
law 2817
subst 2816 2665 2685 2708 2818
subst 2684 2809 2752 2814 2819
subst 2684 2752 2687 2808 2820
subst 2684 2687 2688 2751 2821
subst 2683 99 17 2359 2822
subst 2681 2343 113 2349 2823
mp 2678 2679 2824
intro 2825
mp 2676 408 2826
intro 2827
gen 2828
mp 102 408 2829
intro 2830
dne 2831
mp 2670 408 2832
intro 2833
gen 2834
mp 117 408 2835
intro 2836
dne 2837
intro 2838
intro 2839
gen 2840
gen 2841
gen 2842
gen 2843
mp 131 2664 2844
intro 2845
= 114 17
imp 2847 80
all 2848
imp 2849 80
= 2775 17
spec 1166 8 408
+ 209 18
= 2853 1
= 2853 13
+ 209 17
= 1 2856
refl 1855
law 2858
subst 2857 1855 98 408 2859
subst 759 98 1855 2860 761
+ 1 2372
+ 1855 1
+ 2856 5
= 1 2864
= 2864 1
+ 2372 1
+ 17 209
+ 2868 5
= 2869 1
+ 5 1306
spec 32 113 2697
+ 17 2343
= 2873 25
= 1164 1309
spec 15 113 408
spec 2875 1 2876
refl 2776
law 2878
subst 2874 114 1306 2877 2879
+ 2868 1
+ 17 1164
= 2881 2882
spec 2732 113 2733
spec 2883 1 2884
subst 2870 2776 2871 2880 2885
subst 2870 2871 2862 2872 2886
= 2864 13
spec 2875 5 2876
refl 2863
law 2890
subst 2888 1855 2372 2889 2891
subst 2866 2867 2862 2887 2892
subst 2865 2863 2862 2893 2891
+ 113 13
+ 209 2754
= 2896 1
+ 5 2856
= 2898 8
refl 2744
law 2900
subst 2899 1855 2372 2889 2901
all 2714
spec 34 113 408
spec 2903 1 2904
spec 1869 5 2905
subst 2897 2744 2862 2902 2906
= 2853 1164
refl 2775
law 2909
subst 2908 8 13 2149 2910
subst 2854 2895 2862 2907 2911
subst 2854 2862 2863 2894 2912
subst 2855 1855 98 2861 2913
subst 2854 99 17 2359 2914
mp 2851 2852 2915
intro 2916
mp 1168 408 2917
intro 2918
gen 2919
mp 102 408 2920
intro 2921
dne 2922
mp 2850 408 2923
intro 2924
gen 2925
mp 102 408 2926
intro 2927
dne 2928
intro 2929
intro 2930
gen 2931
gen 2932
gen 2933
mp 112 2846 2934
intro 2935
= 1884 1
spec 92 0 408
= 1962 1
subst 2939 5 1 408 2135
mp 2937 2938 2940
intro 2941
intro 2942
gen 2943
gen 2944
mp 97 2936 2945
intro 2946
spec 86 1 408
spec 3 1 408
mp 3 2948 2949
intro 2950
gen 2951
mp 89 2947 2952
intro 2953
= 736 1
spec 81 0 408
mp 2955 2956 1888
intro 2957
gen 2958
mp 84 2954 2959
intro 2960
+ 98 17
* 2962 5
= 2963 1
* 1 18
* 5 2962
= 2966 1
+ 773 61
+ 2334 2378
= 2969 1
+ 67 61
+ 134 2378
= 2972 290
spec 63 1 408
spec 62 5 2974
refl 2971
law 2976
subst 2973 61 56 2975 2977
+ 1 2378
= 2969 2979
spec 62 17 2974
refl 2968
law 2982
subst 2980 773 67 2981 2983
subst 2970 2971 74 2978 2984
* 5 99
+ 2334 56
= 2986 2987
spec 71 1 408
spec 70 17 2989
spec 2988 5 2990
subst 2967 2968 74 2985 2991
* 2962 1
* 1 2962
= 2993 2994
spec 63 18 408
spec 2995 1 2996
subst 2964 2965 74 2992 2997
gen 2998
gen 2999
gen 3000
mp 78 2961 3001
intro 3002
* 17 2115
* 17 170
+ 66 3005
= 3004 3006
imp 69 3007
all 3008
* 5 736
* 5 0
+ 56 3011
= 3010 3012
ind 69
* 17 1884
= 3015 1
= 66 1
+ 56 0
+ 66 0
= 3019 312
* 17 0
= 1 3021
mul0 5
law 3023
refl 3011
law 3025
subst 3022 3011 0 3024 3026
refl 3018
law 3028
subst 3020 0 3011 3027 3029
= 1 3019
add0 56
law 3032
subst 3031 3018 56 3033 3029
subst 3017 3018 3012 3030 3034
= 3015 67
refl 3010
law 3037
subst 3036 736 1 1888 3038
subst 3016 56 3012 3035 3039
mp 3013 3014 3040
* 98 2129
= 3042 1
* 17 9
s 18
* 98 3045
= 3046 1
+ 65 17
* 98 18
+ 3049 98
= 3050 1
+ 68 17
+ 276 134
+ 3053 98
= 3054 1
+ 67 17
+ 66 3056
+ 134 98
+ 276 3058
= 3059 277
* 98 6
= 1 3061
mulS 17 1
law 3063
refl 3005
law 3065
subst 3062 3005 3056 3064 3066
refl 3057
law 3068
subst 3060 3056 3005 3067 3069
+ 3053 1
+ 276 290
= 3071 3072
+ 898 1
+ 236 8
= 3074 3075
all 3076
spec 23 66 408
spec 3077 67 3078
spec 3073 17 3079
subst 3055 3057 3006 3070 3080
= 3050 1845
refl 3048
law 3083
subst 3082 65 68 408 3084
subst 3051 3052 3006 3081 3085
mulS 17 8
law 3087
subst 3047 3048 3006 3086 3088
= 3042 322
addS 5 1
law 3091
refl 3004
law 3093
subst 3090 2115 9 3092 3094
subst 3043 3044 3006 3089 3095
intro 3096
gen 3097
mp 3009 3041 3098
gen 3099
gen 3100
mp 72 3003 3101
intro 3102
* 5 170
* 170 5
= 3104 3105
imp 62 3106
all 3107
* 1 0
= 3109 48
ind 62
= 3011 1
mul0 1
law 3113
subst 3112 0 48 769 3114
mp 3110 3111 3115
* 17 6
= 3117 1
+ 56 5
+ 66 17
= 3120 1
+ 61 5
* 6 17
= 1 3123
spec 59 1 408
spec 58 5 3125
refl 3105
law 3127
subst 3124 3105 3122 3126 3128
= 3120 42
refl 3119
law 3131
subst 3130 56 61 408 3132
subst 3121 3122 3105 3129 3133
mulS 5 1
law 3135
subst 3118 3119 3105 3134 3136
intro 3137
gen 3138
mp 3108 3116 3139
gen 3140
mp 64 3103 3141
intro 3142
* 6 170
+ 3104 170
= 3144 3145
imp 58 3146
all 3147
* 170 0
+ 3109 0
= 3149 3150
ind 58
* 6 0
= 3153 1
+ 3011 0
= 1 3155
add0 3109
law 3157
refl 3150
law 3159
subst 3156 3150 3109 3158 3160
= 1 3011
refl 3109
law 3163
subst 3162 3109 0 3114 3164
subst 707 3109 3150 3161 3165
mul0 170
law 3167
subst 3154 0 3150 3166 3168
mp 3151 3152 3169
* 145 6
= 3171 1
+ 55 6
+ 1203 145
= 3174 1
+ 57 6
+ 66 5
+ 3177 145
= 3178 1
+ 57 5
s 3180
+ 3177 17
s 3182
= 3183 1
+ 3119 1
s 3185
+ 3120 5
s 3187
= 3188 1
+ 3119 170
+ 3120 6
= 3191 2117
= 1 3117
refl 3104
law 3194
subst 3193 3104 3119 3136 3195
refl 3190
law 3197
subst 3192 3119 3104 3196 3198
= 1 3191
addS 3119 1
law 3201
subst 3200 3190 3186 3202 3198
subst 3189 3190 3145 3199 3203
= 3183 170
+ 3177 1
+ 312 5
= 3206 3207
+ 276 5
+ 3209 1
+ 277 5
= 3210 3211
all 3212
spec 29 56 408
spec 3213 1 3214
spec 3208 5 3215
refl 3181
law 3217
subst 3205 3180 3185 3216 3218
subst 3184 3186 3145 3204 3219
addS 57 5
law 3221
subst 3179 3181 3145 3220 3222
= 3174 2121
refl 3173
law 3225
subst 3224 55 57 408 3226
subst 3175 3176 3145 3223 3227
mulS 6 1
law 3229
subst 3172 3173 3145 3228 3230
intro 3231
gen 3232
mp 3148 3170 3233
gen 3234
mp 60 3143 3235
intro 3236
* 51 170
= 3238 170
imp 53 3239
all 3240
* 51 0
= 3242 0
ind 53
mul0 51
law 3245
mp 3243 3244 3246
* 51 6
= 3248 1
+ 52 51
+ 446 51
= 3251 1
+ 52 0
s 3253
+ 446 0
s 3255
= 3256 1
s 52
s 446
= 3259 170
refl 3258
law 3261
subst 3260 52 1 408 3262
= 3256 170
add0 52
law 3265
refl 3254
law 3267
subst 3264 3253 52 3266 3268
subst 3257 3258 170 3263 3269
addS 52 0
law 3271
subst 3252 3254 170 3270 3272
mulS 51 1
law 3274
subst 3249 3250 170 3273 3275
intro 3276
gen 3277
mp 3241 3247 3278
mp 54 3237 3279
intro 3280
* 0 170
= 3282 0
imp 49 3283
all 3284
* 0 0
= 3286 0
ind 49
mul0 0
law 3289
mp 3287 3288 3290
* 0 6
= 3292 1
+ 48 0
+ 754 0
= 3295 1
add0 48
law 3297
subst 3296 48 0 408 3298
mulS 0 1
law 3300
subst 3293 3294 0 3299 3301
intro 3302
gen 3303
mp 3285 3291 3304
mp 50 3281 3305
intro 3306
= 99 25
imp 3308 892
= 114 8
= 113 5
imp 3310 3311
all 3312
spec 40 17 408
spec 3313 5 3314
spec 3309 1 3315
= 121 1
= 2229 1
spec 14 5 1878
subst 3318 13 8 3319 408
subst 3317 42 8 3320 2272
mp 36 3316 3321
intro 3322
gen 3323
gen 3324
gen 3325
mp 47 3307 3326
intro 3327
+ 17 170
= 3329 2115
imp 3330 37
imp 38 3331
all 3332
= 1884 736
imp 3334 90
ind 38
subst 2939 736 1 1888 408
subst 253 1884 1 3337 2138
intro 3338
mp 3335 3336 3339
= 2224 9
inj 25 8
law 3342
+ 98 6
= 3344 1
subst 3345 2115 9 3092 408
= 1 3344
addS 17 1
law 3348
refl 3329
law 3350
subst 3347 3329 2224 3349 3351
subst 2227 3329 9 3346 3352
mp 3341 3343 3353
mp 36 408 3354
intro 3355
intro 3356
gen 3357
mp 3333 3340 3358
gen 3359
gen 3360
mp 41 3328 3361
intro 3362
+ 98 18
= 3364 1
+ 2962 5
= 3366 1
+ 2754 1
+ 17 98
+ 3369 1
+ 17 99
= 3370 3371
spec 2732 17 2733
spec 3372 1 3373
= 3366 13
spec 2240 5 2241
refl 19
law 3377
subst 3375 18 2754 3376 3378
subst 3367 3368 31 3374 3379
= 1 3366
+ 2962 1
+ 98 25
= 3382 3383
= 2863 2775
all 3385
spec 23 17 408
spec 3386 5 3387
spec 3384 1 3388
subst 3381 19 20 3389 3378
subst 3365 19 31 3380 3390
gen 3391
gen 3392
gen 3393
mp 35 3363 3394
intro 3395
+ 17 13
+ 121 17
= 1 3398
spec 3386 1 3387
spec 2731 5 3400
refl 26
law 3402
subst 3399 26 3397 3401 3403
= 3364 99
refl 20
law 3406
subst 3405 8 13 2149 3407
subst 3365 3397 26 3404 3408
subst 3367 20 26 3409 3389
gen 3410
gen 3411
gen 3412
mp 30 3396 3413
intro 3414
+ 18 170
+ 17 2115
= 3416 3417
imp 21 3418
all 3419
+ 8 0
+ 5 736
= 3421 3422
ind 21
+ 18 0
= 3425 1
= 18 25
= 1 1884
refl 736
law 3429
subst 3428 736 1 1888 3430
refl 8
law 3432
subst 3427 1 736 3431 3433
add0 8
law 3435
subst 3426 8 3422 3434 3436
mp 3423 3424 3437
+ 2962 6
= 3439 1
s 19
s 3366
= 3442 1
s 20
s 3364
= 3445 1
+ 17 9
+ 98 3045
= 3448 99
= 1 2129
subst 3450 2115 9 3092 2197
refl 3447
law 3452
subst 3449 9 2115 3451 3453
= 1 3448
addS 17 8
law 3456
subst 3455 3447 3444 3457 3453
subst 3446 3447 3417 3454 3458
= 3442 170
refl 3441
law 3461
subst 3460 19 20 408 3462
subst 3443 3444 3417 3459 3463
addS 18 1
law 3465
subst 3440 3441 3417 3464 3466
intro 3467
gen 3468
mp 3420 3438 3469
gen 3470
gen 3471
mp 24 3415 3472
intro 3473
+ 170 5
= 2115 3475
imp 14 3476
all 3477
= 736 2
ind 14
+ 0 5
= 1 3481
refl 2
law 3483
subst 3482 2 1 2949 3484
subst 2937 1 2 3485 1888
mp 3479 3480 3486
= 3045 1
s 13
+ 6 17
= 1 3490
spec 11 1 408
spec 10 5 3492
refl 3475
law 3494
subst 3491 3475 3489 3493 3495
= 3045 170
refl 9
law 3498
subst 3497 8 13 408 3499
subst 3488 3489 3475 3496 3500
subst 2130 9 3475 3501 3092
intro 3502
gen 3503
mp 3478 3487 3504
gen 3505
mp 16 3474 3506
intro 3507
+ 6 170
s 2115
= 3509 3510
imp 10 3511
all 3512
+ 170 0
= 3514 1883
ind 10
+ 6 0
= 3517 1
subst 2068 1 736 3431 2091
add0 170
law 3520
subst 3518 170 1883 3519 3521
mp 3515 3516 3522
+ 145 6
= 3524 1
s 7
s 2131
= 3527 1
s 9
s 3045
= 3530 170
refl 3529
law 3532
subst 3531 9 2115 3451 3533
= 3527 170
refl 3526
law 3536
subst 3535 7 9 408 3537
subst 3528 3529 3510 3534 3538
addS 6 1
law 3540
subst 3525 3526 3510 3539 3541
intro 3542
gen 3543
mp 3513 3523 3544
gen 3545
mp 12 3508 3546
intro 3547
+ 0 170
= 3549 170
imp 3 3550
all 3551
+ 0 0
= 3553 0
ind 3
add0 0
law 3556
mp 3554 3555 3557
+ 0 6
= 3559 1
s 2
s 3481
= 3562 170
refl 3561
law 3564
subst 3563 2 1 408 3565
addS 0 1
law 3567
subst 3560 3561 170 3566 3568
intro 3569
gen 3570
mp 3552 3558 3571
mp 4 3548 3572"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n1) = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → (((Nat.succ (Nat.succ 0)) * n1) = n0))))) :=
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
