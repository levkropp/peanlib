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
s 1
v n0
* 2 3
v n1
* 2 5
+ 6 1
= 4 7
bot
imp 8 9
all 10
imp 11 9
imp 12 9
all 13"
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
* 113 17
+ 119 1
* 98 5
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
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
= 7 17
imp 173 80
all 174
imp 175 80
imp 156 176
all 177
all 178
s 51
* 180 1
* 180 5
+ 182 51
= 181 183
imp 184 80
all 185
all 186
imp 186 80
imp 188 80
all 189
hyp
spec 189 1 191
gen 192
intro 193
* 180 17
+ 195 51
= 181 196
imp 197 80
spec 186 5 191
spec 198 1 199
mp 184 200 191
mp 80 191 201
intro 202
gen 203
mp 186 191 204
intro 205
dne 206
intro 207
gen 208
mp 190 194 209
intro 210
imp 160 80
s 196
+ 213 1
= 214 196
imp 215 80
all 216
imp 217 80
spec 145 183 191
+ 196 1
= 220 196
imp 221 80
all 222
imp 223 80
* 180 98
+ 225 51
s 226
+ 227 1
= 228 226
imp 229 80
all 230
imp 231 80
+ 226 1
= 233 5
imp 234 80
all 235
imp 236 80
= 228 5
imp 238 80
all 239
imp 240 80
imp 237 241
imp 232 242
* 180 113
+ 244 51
s 245
+ 246 1
= 247 17
imp 248 80
all 249
imp 250 80
= 247 5
imp 252 80
all 253
imp 254 80
imp 94 255
imp 251 256
all 257
s 183
spec 111 259 191
spec 258 183 260
spec 243 183 261
* 180 132
+ 263 1
= 264 196
imp 265 80
all 266
imp 267 80
= 214 263
imp 269 80
all 270
imp 271 80
s 98
* 180 273
= 228 274
imp 275 80
all 276
imp 277 80
+ 274 1
= 279 5
imp 280 80
all 281
imp 282 80
imp 283 241
imp 278 284
* 180 6
spec 258 286 260
spec 285 183 287
= 259 286
= 213 1
imp 290 241
spec 96 259 191
spec 291 286 292
+ 5 5
+ 51 294
+ 51 295
= 1 263
= 263 1
+ 51 51
+ 51 5
* 299 300
+ 51 17
* 299 302
= 303 1
+ 300 300
+ 302 302
= 306 1
+ 5 300
+ 51 308
+ 17 302
+ 51 310
+ 51 1
= 311 312
+ 17 312
+ 51 25
= 314 315
+ 98 8
+ 5 99
= 317 318
all 319
spec 34 5 191
spec 320 51 321
spec 316 5 322
refl 309
law 324
subst 313 308 295 323 325
+ 302 1
= 327 315
+ 300 1
+ 51 8
= 329 330
all 331
spec 23 51 191
spec 332 5 333
spec 328 300 334
subst 307 309 296 326 335
* 51 300
+ 337 337
* 51 302
+ 339 339
= 340 1
+ 300 337
+ 302 339
= 343 327
= 339 1
* 51 51
* 51 5
+ 346 347
* 51 17
+ 346 349
= 350 1
+ 51 347
+ 51 349
= 353 312
spec 53 5 191
refl 352
law 356
subst 354 347 5 355 357
+ 1 349
= 350 359
spec 53 51 191
refl 348
law 362
subst 360 346 51 361 363
subst 351 352 300 358 364
* 51 312
+ 346 52
= 366 367
* 51 8
+ 347 52
= 369 370
all 371
spec 71 51 191
spec 372 51 373
spec 368 5 374
subst 345 348 300 365 375
refl 342
law 377
subst 344 337 300 376 378
+ 1 339
= 340 380
refl 338
law 382
subst 381 337 300 376 383
subst 341 342 305 379 384
* 299 1
+ 52 52
= 386 387
* 300 1
+ 52 56
= 389 390
all 391
spec 77 51 191
spec 392 51 393
spec 388 300 394
subst 304 338 305 385 395
subst 304 305 296 336 396
* 299 6
* 299 132
= 399 386
= 132 1
+ 5 51
= 25 42
spec 15 5 191
spec 403 51 404
+ 17 51
= 1 406
= 406 1
+ 5 0
s 409
+ 17 0
s 411
= 412 149
add0 5
law 414
refl 410
law 416
subst 413 409 5 415 417
addS 5 0
law 419
subst 408 410 6 418 420
refl 402
law 422
subst 407 402 6 421 423
subst 401 402 300 405 424
refl 398
law 426
subst 400 6 300 425 427
* 1 132
= 263 429
= 1 299
= 299 1
+ 51 0
s 433
= 434 149
add0 51
law 436
refl 434
law 438
subst 435 433 51 437 439
addS 51 0
law 441
subst 432 434 180 440 442
refl 299
law 444
subst 431 299 180 443 445
refl 286
law 447
subst 430 180 299 446 448
subst 298 398 301 428 449
subst 298 301 296 397 450
subst 297 286 296 451 448
+ 295 51
+ 17 17
+ 51 454
+ 455 51
= 456 1
+ 294 51
+ 51 458
+ 454 51
+ 51 460
= 461 312
= 460 1
+ 5 402
+ 17 406
= 465 25
refl 464
law 467
subst 466 402 300 405 468
+ 454 1
+ 17 25
= 470 471
+ 98 5
+ 473 1
= 474 317
all 475
spec 23 5 191
spec 476 5 477
spec 472 51 478
subst 463 464 308 469 479
subst 463 308 295 323 480
refl 459
law 482
subst 462 458 295 481 483
+ 455 1
+ 51 470
= 485 486
spec 332 294 333
spec 487 51 488
subst 457 459 296 484 489
s 295
= 1 456
+ 295 0
s 493
+ 455 0
s 495
= 496 149
add0 295
law 498
refl 494
law 500
subst 497 493 295 499 501
addS 295 0
law 503
subst 457 494 491 502 504
refl 453
law 506
subst 492 453 491 505 507
= 213 149
= 196 1
+ 1 51
= 196 511
= 195 1
* 299 5
* 299 17
= 515 1
+ 347 347
+ 349 349
= 518 1
+ 5 347
+ 17 349
= 521 25
refl 520
law 523
subst 522 347 5 355 524
= 518 359
refl 517
law 527
subst 526 347 5 355 528
subst 519 520 294 525 529
spec 388 5 394
subst 516 517 294 530 531
* 1 17
= 195 533
refl 182
law 535
subst 534 180 299 446 536
subst 513 514 294 532 537
refl 183
law 539
subst 512 182 294 538 540
subst 510 458 295 481 541
refl 259
law 543
subst 509 183 295 542 544
subst 290 491 453 508 545
subst 290 453 296 490 546
subst 290 296 286 452 547
mp 289 293 548
mp 272 288 549
+ 182 1
= 551 196
imp 552 80
all 553
imp 554 80
= 264 182
imp 556 80
all 557
imp 558 80
= 279 195
imp 560 80
all 561
imp 562 80
+ 195 1
= 564 5
imp 565 80
all 566
imp 567 80
imp 568 283
imp 563 569
s 113
* 180 571
+ 572 1
= 573 17
imp 574 80
all 575
imp 576 80
= 573 5
imp 578 80
all 579
imp 580 80
imp 94 581
imp 577 582
all 583
spec 111 286 191
spec 584 181 585
spec 570 183 586
+ 180 1
= 588 180
imp 589 80
all 590
imp 591 80
+ 273 1
= 593 5
imp 594 80
all 595
imp 596 80
= 279 182
imp 598 80
all 599
imp 600 80
imp 597 601
imp 592 602
= 564 182
imp 604 80
all 605
imp 606 80
imp 94 607
imp 592 608
all 609
= 588 98
imp 611 80
all 612
imp 613 80
= 564 121
imp 615 80
all 616
imp 617 80
imp 94 618
imp 614 619
all 620
all 621
spec 130 180 191
spec 622 180 623
spec 610 6 624
spec 603 1 625
spec 83 180 191
mp 592 626 627
spec 178 1 191
spec 177 5 629
mp 212 630 191
mp 168 628 631
mp 559 587 632
= 182 1
imp 634 568
spec 96 181 191
spec 635 183 636
mp 184 637 191
mp 555 633 638
mp 268 550 639
mp 218 262 640
spec 83 183 191
mp 224 641 642
mp 218 219 643
mp 80 191 644
intro 645
s 195
+ 647 1
= 648 195
imp 649 80
all 650
imp 651 80
spec 145 182 191
= 564 195
imp 654 80
all 655
imp 656 80
s 225
+ 658 1
= 659 225
imp 660 80
all 661
imp 662 80
+ 225 1
= 664 5
imp 665 80
all 666
imp 667 80
= 659 5
imp 669 80
all 670
imp 671 80
imp 668 672
imp 663 673
s 244
+ 675 1
= 676 17
imp 677 80
all 678
imp 679 80
= 676 5
imp 681 80
all 682
imp 683 80
imp 94 684
imp 680 685
all 686
s 182
spec 111 688 191
spec 687 182 689
spec 674 182 690
= 551 195
imp 692 80
all 693
imp 694 80
= 648 182
imp 696 80
all 697
imp 698 80
= 659 195
imp 700 80
all 701
imp 702 80
imp 568 672
imp 703 704
spec 687 181 689
spec 705 182 706
= 688 181
= 647 1
imp 709 672
spec 96 688 191
spec 710 181 711
= 1 182
refl 181
law 714
subst 713 181 183 191 715
= 1 196
subst 717 183 295 542 540
s 294
= 1 460
+ 294 0
s 721
+ 454 0
s 723
= 724 149
add0 294
law 726
refl 722
law 728
subst 725 721 294 727 729
addS 294 0
law 731
subst 463 722 719 730 732
refl 458
law 734
subst 720 458 719 733 735
= 647 149
refl 688
law 738
subst 737 182 294 538 739
subst 709 719 458 736 740
subst 709 458 295 481 741
subst 709 295 183 718 742
subst 709 183 181 716 743
mp 708 712 744
mp 699 707 745
spec 610 1 624
spec 609 5 747
mp 592 748 627
mp 160 749 191
mp 695 746 750
mp 652 691 751
spec 83 182 191
mp 657 752 753
mp 652 653 754
mp 80 191 755
intro 756
mp 212 646 757
intro 758
dne 759
intro 760
gen 761
gen 762
mp 187 211 763
intro 764
= 1 5
imp 766 80
spec 171 1 191
spec 170 5 768
imp 107 80
= 8 98
imp 771 80
all 772
imp 773 80
imp 770 774
spec 162 5 191
spec 775 1 776
mp 156 777 191
mp 160 769 778
= 17 1
imp 780 107
spec 96 5 191
spec 781 1 782
refl 1
law 784
subst 766 1 5 191 785
mp 90 783 786
mp 94 191 787
intro 788
mp 767 779 789
intro 790
gen 791
gen 792
mp 179 765 793
intro 794
= 593 17
imp 796 80
all 797
imp 798 80
spec 154 1 191
mp 148 800 191
+ 571 1
= 802 98
imp 803 80
all 804
imp 805 80
spec 804 1 191
+ 571 5
= 808 1
= 1 98
+ 113 17
= 1 811
refl 473
law 813
subst 812 473 17 191 814
refl 17
law 816
subst 810 17 473 815 817
= 808 114
= 1 17
refl 5
law 821
subst 820 5 149 191 822
+ 1 98
+ 51 824
+ 98 149
+ 113 6
= 1 827
= 827 1
+ 98 312
+ 113 300
= 831 1
+ 51 99
+ 113 5
+ 51 834
= 835 312
+ 1 113
= 114 837
spec 15 98 191
spec 838 1 839
refl 833
law 841
subst 836 99 824 840 842
+ 113 312
+ 51 114
= 844 845
v n5
+ 847 8
+ 847 1
+ 5 849
= 848 850
all 851
spec 34 98 191
spec 852 51 853
spec 846 1 854
subst 832 833 825 843 855
= 827 114
= 6 1
spec 15 1 191
spec 14 51 859
= 1 402
= 402 1
+ 1 0
s 863
= 410 149
add0 1
law 866
refl 864
law 868
subst 865 863 1 867 869
addS 1 0
law 871
subst 862 864 149 870 872
refl 511
law 874
subst 861 511 149 873 875
subst 858 511 312 860 876
refl 826
law 878
subst 857 149 312 877 879
subst 829 830 825 856 880
subst 828 826 825 881 879
+ 51 98
+ 883 1
+ 51 113
+ 885 5
= 886 1
+ 885 1
= 888 845
spec 332 98 333
spec 889 1 890
subst 887 833 825 843 891
= 808 13
= 571 1
+ 98 51
spec 838 51 839
+ 113 51
= 1 897
= 897 1
+ 98 0
s 900
+ 113 0
s 902
= 903 149
add0 98
law 905
refl 901
law 907
subst 904 900 98 906 908
addS 98 0
law 910
subst 899 901 273 909 911
refl 895
law 913
subst 898 895 273 912 914
subst 894 895 883 896 915
refl 593
law 917
subst 893 273 883 916 918
subst 809 884 825 892 919
subst 809 825 826 882 920
subst 819 149 5 823 921
subst 809 473 17 818 922
mp 796 807 923
intro 924
mp 806 191 925
intro 926
gen 927
mp 152 801 928
intro 929
dne 930
mp 799 191 931
intro 932
= 98 1
= 98 99
subst 766 1 0 191 785
= 1 900
add0 17
law 938
refl 411
law 940
subst 937 411 17 939 941
subst 935 0 1 936 942
subst 934 25 5 191 943
mp 37 191 944
intro 945
dne 946
mp 799 191 947
intro 948
mp 148 933 949
intro 950
dne 951
mp 799 191 952
intro 953
gen 954
mp 93 191 955
intro 956
dne 957
intro 958
intro 959
gen 960
gen 961
mp 172 795 962
intro 963
imp 168 80
= 8 132
imp 966 80
all 967
imp 968 80
imp 965 969
all 970
imp 162 971
all 972
imp 88 80
= 8 0
imp 975 80
all 976
imp 977 80
imp 974 978
all 979
ind 162
spec 88 1 191
mp 88 191 982
intro 983
dne 984
intro 985
gen 986
mp 980 981 987
= 25 273
imp 989 80
all 990
imp 991 80
= 8 571
imp 993 80
all 994
imp 995 80
spec 139 1 191
spec 138 17 997
= 114 5
imp 999 80
all 1000
imp 1001 80
imp 1002 80
= 8 113
imp 1004 80
all 1005
imp 1006 80
imp 1003 1007
spec 1008 1 191
= 802 5
imp 1010 80
all 1011
imp 1012 80
= 802 6
imp 1014 80
all 1015
imp 1016 80
imp 1002 1017
spec 139 17 191
spec 1018 1 1019
mp 107 1020 191
subst 1013 149 5 823 1021
mp 799 191 1022
intro 1023
mp 770 1009 1024
mp 774 998 1025
subst 996 149 5 823 1026
mp 992 191 1027
intro 1028
gen 1029
mp 152 801 1030
intro 1031
dne 1032
mp 969 191 1033
intro 1034
= 8 273
imp 1036 80
all 1037
imp 1038 80
spec 88 6 191
subst 1039 0 1 936 1040
mp 969 191 1041
intro 1042
mp 148 1035 1043
intro 1044
dne 1045
intro 1046
gen 1047
intro 1048
gen 1049
mp 973 988 1050
mp 163 964 1051
intro 1052
= 149 0
imp 1054 80
= 6 149
imp 1056 80
all 1057
imp 1058 80
imp 1055 1059
imp 154 1060
all 1061
= 0 0
imp 1063 80
= 0 149
imp 1065 80
all 1066
imp 1067 80
imp 1064 1068
ind 154
refl 0
law 1071
mp 1063 191 1072
intro 1073
dne 1074
intro 1075
mp 1069 1070 1076
= 149 149
spec 1057 1 191
refl 149
law 1080
mp 1078 1079 1081
intro 1082
intro 1083
intro 1084
gen 1085
mp 1062 1077 1086
mp 155 1053 1087
intro 1088
nz 1
law 1090
+ 5 149
= 1092 409
+ 1 6
= 1094 863
= 6 0
imp 1095 1096
+ 1 132
= 1098 13
= 132 5
imp 1099 1100
all 1101
spec 46 149 191
spec 1102 0 1103
spec 1097 5 1104
+ 17 6
= 1106 1
+ 132 5
= 1108 1
= 1 411
refl 409
law 1111
subst 1110 409 5 415 1112
subst 1109 5 409 1113 191
+ 51 13
= 1 1108
+ 302 5
= 1117 1
+ 51 18
= 1119 312
spec 403 1 404
refl 330
law 1122
subst 1120 8 13 1121 1123
spec 328 1 334
subst 1118 330 1115 1124 1125
= 1108 13
refl 7
law 1128
subst 1127 6 300 425 1129
subst 1109 329 1115 1126 1130
subst 1116 7 1115 1131 1129
+ 5 312
+ 17 300
= 1134 1
spec 316 1 322
subst 1135 330 1115 1124 1136
= 1106 25
refl 1092
law 1139
subst 1138 149 312 877 1140
subst 1107 1133 1115 1137 1141
subst 1107 1115 7 1132 1142
subst 1107 7 409 1114 1143
mp 1093 1105 1144
mp 1054 1091 1145
mp 80 191 1146
intro 1147
gen 1148
mp 143 191 1149
intro 1150
dne 1151
intro 1152
gen 1153
mp 146 1089 1154
intro 1155
= 593 132
imp 1157 80
all 1158
imp 1159 80
spec 1158 1 191
+ 273 5
= 1162 149
= 1 473
refl 25
law 1165
subst 1164 25 5 191 1166
subst 820 5 25 1167 822
= 1162 1
+ 51 42
s 25
s 473
= 1 1172
= 1172 1
+ 42 51
+ 5 98
+ 1176 51
= 1177 1
+ 1 302
= 1133 330
spec 34 1 191
spec 33 51 1181
spec 1180 17 1182
+ 1 406
+ 5 895
= 1185 8
= 99 824
spec 15 17 191
spec 1187 51 1188
refl 1184
law 1190
subst 1186 406 302 1189 1191
+ 1176 1
= 1193 318
spec 23 1 191
spec 22 17 1195
spec 1194 51 1196
subst 1178 1184 1179 1192 1197
subst 1178 1179 1170 1183 1198
s 42
= 1 1177
+ 42 0
s 1202
+ 1176 0
s 1204
= 1205 149
add0 42
law 1207
refl 1203
law 1209
subst 1206 1202 42 1208 1210
addS 42 0
law 1212
subst 1178 1203 1200 1211 1213
refl 1175
law 1215
subst 1201 1175 1200 1214 1216
= 1172 149
spec 1187 1 1188
refl 1171
law 1220
subst 1218 25 42 1219 1221
subst 1174 1200 1175 1217 1222
subst 1174 1175 1170 1199 1223
subst 1173 1171 1170 1224 1221
+ 883 5
= 1226 1
+ 51 473
= 1228 312
refl 315
law 1230
subst 1229 25 42 1219 1231
= 884 833
spec 332 17 333
spec 1233 1 1234
subst 1227 315 1170 1232 1235
= 1162 13
= 273 1
= 1 895
= 895 1
= 901 149
refl 412
law 1242
subst 1241 411 17 939 1243
addS 17 0
law 1245
subst 1240 412 132 1244 1246
refl 406
law 1248
subst 1239 406 132 1247 1249
subst 1238 406 302 1189 1250
refl 133
law 1252
subst 1237 132 302 1251 1253
subst 1169 327 1170 1236 1254
subst 1169 1170 1171 1225 1255
subst 1163 25 5 1168 1256
mp 134 1161 1257
intro 1258
mp 1160 191 1259
intro 1260
gen 1261
mp 93 191 1262
intro 1263
dne 1264
intro 1265
gen 1266
gen 1267
mp 140 1156 1268
intro 1269
* 847 98
+ 1271 1
= 1272 119
imp 1273 80
all 1274
imp 1275 80
v n6
* 1277 113
+ 1278 1
= 1279 1271
imp 1280 80
all 1281
imp 1282 80
* 5 98
* 113 1
+ 1284 1285
+ 1271 1286
= 1287 119
spec 1281 1286 191
* 17 113
+ 1290 61
+ 1278 1291
* 1 98
= 1292 1293
+ 847 5
= 1 847
+ 1277 17
= 1 1297
refl 1295
law 1299
subst 1298 1295 113 191 1300
refl 113
law 1302
subst 1296 113 1295 1301 1303
* 1297 5
+ 1290 1305
+ 1278 1306
* 1297 1
= 1307 1308
= 1 834
refl 99
law 1311
subst 1310 99 17 191 1312
subst 810 17 99 1313 817
= 1307 1
* 1 847
* 98 847
+ 1284 1317
+ 1316 1318
+ 61 1319
* 1295 99
* 1297 834
= 1 1322
= 1322 1
+ 5 847
* 1325 824
+ 17 1277
+ 5 113
* 1327 1328
= 1329 1
+ 61 1284
+ 1316 1317
+ 1331 1332
* 5 17
+ 1334 1290
* 5 1277
* 113 1277
+ 1336 1337
+ 1335 1338
= 1339 1
+ 1284 1332
+ 61 1341
+ 1290 1338
+ 1334 1343
+ 1334 1
= 1344 1345
+ 1336 1
+ 1290 1347
+ 1290 1
+ 1336 1349
= 1348 1350
+ 1317 8
+ 1317 1
+ 5 1353
= 1352 1354
all 1355
spec 34 1284 191
spec 1356 1316 1357
spec 1351 1317 1358
refl 1342
law 1360
subst 1346 1341 1319 1359 1361
+ 1335 1
+ 1334 1349
= 1363 1364
* 17 98
+ 1366 5
+ 1367 1
+ 1366 8
= 1368 1369
all 1370
spec 23 61 191
spec 1371 1284 1372
spec 1365 1332 1373
subst 1340 1342 1320 1362 1374
* 5 824
* 847 824
+ 1376 1377
* 17 1328
* 1277 1328
+ 1379 1380
= 1381 1
+ 1331 1377
+ 1335 1380
= 1384 1363
= 1380 1
* 847 1
+ 1387 1271
* 1277 5
+ 1389 1278
= 1390 1
+ 1316 1271
+ 1336 1278
= 1393 1347
* 1277 1
* 1 1277
= 1395 1396
spec 63 847 191
spec 1397 98 1398
refl 1392
law 1400
subst 1394 1271 1317 1399 1401
+ 1 1278
= 1390 1403
spec 1397 1 1398
refl 1388
law 1406
subst 1404 1387 1316 1405 1407
subst 1391 1392 1332 1402 1408
* 1277 8
+ 1389 1395
= 1410 1411
v n7
* 1413 8
* 1413 5
* 1413 1
+ 1415 1416
= 1414 1417
all 1418
spec 71 847 191
spec 1419 1 1420
spec 1412 98 1421
subst 1386 1388 1332 1409 1422
refl 1383
law 1424
subst 1385 1377 1332 1423 1425
+ 1 1380
= 1381 1427
= 1379 1
+ 56 1284
+ 66 1290
+ 1 1290
= 1431 1432
= 67 533
spec 63 5 191
spec 1434 1 1435
refl 1430
law 1437
subst 1433 56 61 1436 1438
* 98 8
* 98 1
+ 121 1441
= 1440 1442
all 1443
spec 71 5 191
spec 1444 1 1445
spec 69 98 1446
subst 1429 1430 1331 1439 1447
refl 1378
law 1449
subst 1428 1376 1331 1448 1450
subst 1382 1383 1333 1426 1451
* 1327 1
+ 67 1395
= 1453 1454
* 473 1
+ 1441 56
= 1456 1457
all 1458
spec 77 5 191
spec 1459 847 1460
spec 1455 824 1461
subst 1330 1378 1333 1452 1462
subst 1330 1333 1320 1375 1463
* 1325 99
* 1327 834
= 1466 1453
refl 1465
law 1468
subst 1467 99 824 840 1469
* 1 834
= 1322 1471
+ 1277 1
+ 1 1277
= 1473 1474
spec 15 847 191
spec 1475 5 1476
refl 1321
law 1478
subst 1472 1295 1325 1477 1479
subst 1324 1465 1326 1470 1480
subst 1324 1326 1320 1464 1481
subst 1323 1321 1320 1482 1479
+ 1316 1284
+ 61 1484
+ 1317 1485
+ 1336 1290
+ 1334 1487
+ 1337 1488
= 1489 1
+ 1317 1484
+ 61 1491
+ 1337 1487
+ 1334 1493
= 1494 1345
= 1493 1
+ 1317 1284
+ 1316 1497
+ 1337 1290
+ 1336 1499
= 1500 1347
+ 1337 1
+ 1 1337
= 1502 1503
spec 15 1317 191
spec 1504 1284 1505
refl 1498
law 1507
subst 1501 1497 1318 1506 1508
+ 1337 1347
+ 1336 1502
= 1510 1511
* 847 1413
+ 1513 8
+ 1513 1
+ 5 1515
= 1514 1516
all 1517
spec 34 1317 191
spec 1518 1316 1519
spec 1512 1284 1520
subst 1496 1498 1319 1509 1521
refl 1492
law 1523
subst 1495 1491 1319 1522 1524
+ 1337 1345
+ 1334 1502
= 1526 1527
spec 1518 61 1519
spec 1528 1484 1529
subst 1490 1492 1320 1525 1530
* 1295 1
+ 1284 1532
+ 1317 1533
+ 1337 1306
= 1535 1502
= 1306 1
+ 61 1316
+ 1284 1538
+ 1334 1336
+ 1290 1540
= 1541 1
+ 1284 1316
+ 61 1543
+ 1290 1336
+ 1334 1545
= 1546 1345
= 1349 1432
spec 15 1284 191
spec 1548 1316 1549
refl 1544
law 1551
subst 1547 1543 1484 1550 1552
+ 1290 1345
= 1554 1364
spec 1356 61 1357
spec 1555 1316 1556
subst 1542 1544 1485 1553 1557
= 1306 1349
= 1305 1
* 1325 1
* 1327 5
= 1562 1
+ 56 1387
+ 66 1389
= 1565 1
+ 61 1387
+ 1334 1389
= 1568 1345
refl 1567
law 1570
subst 1569 1387 1316 1405 1571
+ 1 1389
= 1565 1573
refl 1564
law 1575
subst 1574 56 61 1436 1576
subst 1566 1567 1538 1572 1577
spec 1455 1 1461
subst 1563 1564 1538 1578 1579
= 1305 61
refl 1532
law 1582
subst 1581 1295 1325 1477 1583
subst 1560 1561 1538 1580 1584
refl 1533
law 1586
subst 1559 1532 1538 1585 1587
subst 1537 1539 1485 1558 1588
refl 1534
law 1590
subst 1536 1533 1485 1589 1591
+ 1 1306
= 1307 1593
+ 1271 1533
refl 1595
law 1596
subst 1594 1271 1317 1399 1597
subst 1315 1534 1486 1592 1598
subst 1315 1486 1320 1531 1599
subst 1315 1320 1321 1483 1600
subst 1309 99 17 1314 1601
subst 1294 1295 113 1304 1602
mp 1288 1289 1603
intro 1604
mp 1283 191 1605
intro 1606
gen 1607
mp 102 191 1608
intro 1609
dne 1610
mp 1276 191 1611
intro 1612
gen 1613
mp 117 191 1614
intro 1615
dne 1616
intro 1617
intro 1618
gen 1619
gen 1620
gen 1621
gen 1622
mp 131 1270 1623
intro 1624
= 114 17
imp 1626 80
all 1627
imp 1628 80
= 849 98
imp 1630 80
all 1631
imp 1632 80
+ 113 8
= 1634 17
spec 1631 8 191
+ 847 18
= 1637 1
= 1637 13
= 1 113
+ 847 17
= 1 1641
refl 834
law 1643
subst 1642 834 98 191 1644
refl 98
law 1646
subst 1640 98 834 1645 1647
+ 1 1328
+ 834 1
+ 1641 5
= 1 1651
= 1651 1
+ 1328 1
+ 17 847
+ 1655 5
= 1656 1
+ 5 837
spec 320 1 321
spec 32 113 1659
+ 5 114
+ 17 1295
= 1662 25
+ 1 847
= 849 1664
spec 15 113 191
spec 1665 1 1666
refl 1661
law 1668
subst 1663 114 837 1667 1669
+ 1655 1
+ 17 849
= 1671 1672
spec 476 113 477
spec 1673 1 1674
subst 1657 1661 1658 1670 1675
subst 1657 1658 1649 1660 1676
= 1651 13
spec 1665 5 1666
refl 1650
law 1680
subst 1678 834 1328 1679 1681
subst 1653 1654 1649 1677 1682
subst 1652 1650 1649 1683 1681
+ 113 13
+ 5 17
+ 847 1686
= 1687 1
+ 1 834
+ 5 1641
= 1690 8
refl 1689
law 1692
subst 1691 834 1328 1679 1693
+ 1277 8
+ 5 1473
= 1695 1696
all 1697
spec 34 113 191
spec 1698 1 1699
spec 851 5 1700
subst 1688 1689 1649 1694 1701
= 1637 849
refl 1634
law 1704
subst 1703 8 13 1121 1705
subst 1638 1685 1649 1702 1706
subst 1638 1649 1650 1684 1707
subst 1639 834 98 1648 1708
subst 1638 99 17 1314 1709
mp 1635 1636 1710
intro 1711
mp 1633 191 1712
intro 1713
gen 1714
mp 102 191 1715
intro 1716
dne 1717
mp 1629 191 1718
intro 1719
gen 1720
mp 102 191 1721
intro 1722
dne 1723
intro 1724
intro 1725
gen 1726
gen 1727
gen 1728
mp 112 1625 1729
intro 1730
= 409 1
spec 92 0 191
= 411 1
subst 1734 5 1 191 415
mp 1732 1733 1735
intro 1736
intro 1737
gen 1738
gen 1739
mp 97 1731 1740
intro 1741
spec 86 1 191
spec 3 1 191
mp 3 1743 1744
intro 1745
gen 1746
mp 89 1742 1747
intro 1748
= 863 1
spec 81 0 191
mp 1750 1751 867
intro 1752
gen 1753
mp 84 1749 1754
intro 1755
+ 98 17
* 1757 5
= 1758 1
* 1 18
* 5 1757
= 1761 1
+ 533 61
+ 1284 1334
= 1764 1
+ 67 61
+ 121 1334
+ 121 1
= 1767 1768
spec 63 1 191
spec 62 5 1770
refl 1766
law 1772
subst 1769 61 56 1771 1773
+ 1 1334
= 1764 1775
spec 62 17 1770
refl 1763
law 1778
subst 1776 533 67 1777 1779
subst 1765 1766 74 1774 1780
* 5 99
+ 1284 56
= 1782 1783
spec 71 1 191
spec 70 17 1785
spec 1784 5 1786
subst 1762 1763 74 1781 1787
* 1757 1
* 1 1757
= 1789 1790
spec 63 18 191
spec 1791 1 1792
subst 1759 1760 74 1788 1793
gen 1794
gen 1795
gen 1796
mp 78 1756 1797
intro 1798
* 17 1092
* 17 149
+ 66 1801
= 1800 1802
imp 69 1803
all 1804
* 5 863
* 5 0
+ 56 1807
= 1806 1808
ind 69
* 17 409
= 1811 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1815 1816
* 17 0
= 1 1818
mul0 5
law 1820
refl 1807
law 1822
subst 1819 1807 0 1821 1823
refl 1814
law 1825
subst 1817 0 1807 1824 1826
= 1 1815
add0 56
law 1829
subst 1828 1814 56 1830 1826
subst 1813 1814 1808 1827 1831
= 1811 67
refl 1806
law 1834
subst 1833 863 1 867 1835
subst 1812 56 1808 1832 1836
mp 1809 1810 1837
* 98 1106
= 1839 1
* 17 9
s 18
* 98 1842
= 1843 1
+ 65 17
* 98 18
+ 1846 98
= 1847 1
+ 68 17
* 98 17
+ 1850 121
+ 1851 98
= 1852 1
+ 67 17
+ 66 1854
+ 121 98
+ 1850 1856
+ 1850 1
= 1857 1858
* 98 6
= 1 1860
mulS 17 1
law 1862
refl 1801
law 1864
subst 1861 1801 1854 1863 1865
refl 1855
law 1867
subst 1859 1854 1801 1866 1868
+ 1851 1
+ 1850 1768
= 1870 1871
* 113 98
+ 1873 5
+ 1874 1
+ 1873 8
= 1875 1876
all 1877
spec 23 66 191
spec 1878 67 1879
spec 1872 17 1880
subst 1853 1855 1802 1869 1881
= 1847 824
refl 1845
law 1884
subst 1883 65 68 191 1885
subst 1848 1849 1802 1882 1886
mulS 17 8
law 1888
subst 1844 1845 1802 1887 1889
= 1839 1441
addS 5 1
law 1892
refl 1800
law 1894
subst 1891 1092 9 1893 1895
subst 1840 1841 1802 1890 1896
intro 1897
gen 1898
mp 1805 1838 1899
gen 1900
gen 1901
mp 72 1799 1902
intro 1903
* 5 149
* 149 5
= 1905 1906
imp 62 1907
all 1908
* 1 0
= 1910 48
ind 62
= 1807 1
* 0 5
= 1 1914
spec 49 1 191
refl 48
law 1917
subst 1915 48 0 1916 1918
mul0 1
law 1920
subst 1913 0 48 1919 1921
mp 1911 1912 1922
* 17 6
= 1924 1
+ 56 5
+ 66 17
= 1927 1
+ 61 5
* 6 17
= 1 1930
spec 59 1 191
spec 58 5 1932
refl 1906
law 1934
subst 1931 1906 1929 1933 1935
= 1927 42
refl 1926
law 1938
subst 1937 56 61 191 1939
subst 1928 1929 1906 1936 1940
mulS 5 1
law 1942
subst 1925 1926 1906 1941 1943
intro 1944
gen 1945
mp 1909 1923 1946
gen 1947
mp 64 1904 1948
intro 1949
* 6 149
+ 1905 149
= 1951 1952
imp 58 1953
all 1954
* 149 0
+ 1910 0
= 1956 1957
ind 58
* 6 0
= 1960 1
= 0 1
+ 1807 0
= 1 1963
add0 1910
law 1965
refl 1957
law 1967
subst 1964 1957 1910 1966 1968
= 1 1807
refl 1910
law 1971
subst 1970 1910 0 1921 1972
subst 1962 1910 1957 1969 1973
mul0 149
law 1975
subst 1961 0 1957 1974 1976
mp 1958 1959 1977
* 132 6
= 1979 1
+ 55 6
* 132 5
+ 1982 132
= 1983 1
+ 57 6
+ 66 5
+ 1986 132
= 1987 1
+ 57 5
s 1989
+ 1986 17
s 1991
= 1992 1
+ 1926 1
s 1994
+ 1927 5
s 1996
= 1997 1
+ 1926 149
+ 1927 6
= 2000 1094
= 1 1924
refl 1905
law 2003
subst 2002 1905 1926 1943 2004
refl 1999
law 2006
subst 2001 1926 1905 2005 2007
= 1 2000
addS 1926 1
law 2010
subst 2009 1999 1995 2011 2007
subst 1998 1999 1952 2008 2012
= 1992 149
+ 1986 1
+ 1816 5
= 2015 2016
+ 1850 5
+ 2018 1
+ 1858 5
= 2019 2020
all 2021
spec 29 56 191
spec 2022 1 2023
spec 2017 5 2024
refl 1990
law 2026
subst 2014 1989 1994 2025 2027
subst 1993 1995 1952 2013 2028
addS 57 5
law 2030
subst 1988 1990 1952 2029 2031
= 1983 1098
refl 1981
law 2034
subst 2033 55 57 191 2035
subst 1984 1985 1952 2032 2036
mulS 6 1
law 2038
subst 1980 1981 1952 2037 2039
intro 2040
gen 2041
mp 1955 1978 2042
gen 2043
mp 60 1950 2044
intro 2045
* 51 149
= 2047 149
imp 53 2048
all 2049
* 51 0
= 2051 0
ind 53
mul0 51
law 2054
mp 2052 2053 2055
* 51 6
= 2057 1
+ 52 51
+ 347 51
= 2060 1
+ 52 0
s 2062
+ 347 0
s 2064
= 2065 1
s 52
s 347
= 2068 149
refl 2067
law 2070
subst 2069 52 1 191 2071
= 2065 149
add0 52
law 2074
refl 2063
law 2076
subst 2073 2062 52 2075 2077
subst 2066 2067 149 2072 2078
addS 52 0
law 2080
subst 2061 2063 149 2079 2081
mulS 51 1
law 2083
subst 2058 2059 149 2082 2084
intro 2085
gen 2086
mp 2050 2056 2087
mp 54 2046 2088
intro 2089
* 0 149
= 2091 0
imp 49 2092
all 2093
* 0 0
= 2095 0
ind 49
mul0 0
law 2098
mp 2096 2097 2099
* 0 6
= 2101 1
+ 48 0
+ 1914 0
= 2104 1
add0 48
law 2106
subst 2105 48 0 191 2107
mulS 0 1
law 2109
subst 2102 2103 0 2108 2110
intro 2111
gen 2112
mp 2094 2100 2113
mp 50 2090 2114
intro 2115
= 99 25
= 98 17
imp 2117 2118
= 114 8
= 113 5
imp 2120 2121
all 2122
spec 40 17 191
spec 2123 5 2124
spec 2119 1 2125
= 473 1
= 1176 1
spec 14 5 859
subst 2128 13 8 2129 191
subst 2127 42 8 2130 1219
mp 36 2126 2131
intro 2132
gen 2133
gen 2134
gen 2135
mp 47 2116 2136
intro 2137
+ 17 149
= 2139 1092
imp 2140 37
imp 38 2141
all 2142
= 409 863
imp 2144 90
ind 38
subst 1734 863 1 867 191
subst 780 409 1 2147 1113
intro 2148
mp 2145 2146 2149
= 1171 9
inj 25 8
law 2152
+ 98 6
= 2154 1
subst 2155 1092 9 1893 191
= 1 2154
addS 17 1
law 2158
refl 2139
law 2160
subst 2157 2139 1171 2159 2161
subst 1174 2139 9 2156 2162
mp 2151 2153 2163
mp 36 191 2164
intro 2165
intro 2166
gen 2167
mp 2143 2150 2168
gen 2169
gen 2170
mp 41 2138 2171
intro 2172
+ 98 18
= 2174 1
+ 1757 5
= 2176 1
+ 1686 1
+ 17 98
+ 2179 1
+ 17 99
= 2180 2181
spec 476 17 477
spec 2182 1 2183
= 2176 13
spec 1187 5 1188
refl 19
law 2187
subst 2185 18 1686 2186 2188
subst 2177 2178 31 2184 2189
= 1 2176
+ 1757 1
+ 98 25
= 2192 2193
= 1650 1634
all 2195
spec 23 17 191
spec 2196 5 2197
spec 2194 1 2198
subst 2191 19 20 2199 2188
subst 2175 19 31 2190 2200
gen 2201
gen 2202
gen 2203
mp 35 2173 2204
intro 2205
+ 17 13
+ 473 17
= 1 2208
spec 2196 1 2197
spec 475 5 2210
refl 26
law 2212
subst 2209 26 2207 2211 2213
= 2174 99
refl 20
law 2216
subst 2215 8 13 1121 2217
subst 2175 2207 26 2214 2218
subst 2177 20 26 2219 2199
gen 2220
gen 2221
gen 2222
mp 30 2206 2223
intro 2224
+ 18 149
+ 17 1092
= 2226 2227
imp 21 2228
all 2229
+ 8 0
+ 5 863
= 2231 2232
ind 21
+ 18 0
= 2235 1
= 18 25
= 1 409
refl 863
law 2239
subst 2238 863 1 867 2240
refl 8
law 2242
subst 2237 1 863 2241 2243
add0 8
law 2245
subst 2236 8 2232 2244 2246
mp 2233 2234 2247
+ 1757 6
= 2249 1
s 19
s 2176
= 2252 1
s 20
s 2174
= 2255 1
+ 17 9
+ 98 1842
= 2258 99
= 1 1106
subst 2260 1092 9 1893 1140
refl 2257
law 2262
subst 2259 9 1092 2261 2263
= 1 2258
addS 17 8
law 2266
subst 2265 2257 2254 2267 2263
subst 2256 2257 2227 2264 2268
= 2252 149
refl 2251
law 2271
subst 2270 19 20 191 2272
subst 2253 2254 2227 2269 2273
addS 18 1
law 2275
subst 2250 2251 2227 2274 2276
intro 2277
gen 2278
mp 2230 2248 2279
gen 2280
gen 2281
mp 24 2225 2282
intro 2283
+ 149 5
= 1092 2285
imp 14 2286
all 2287
= 863 2
ind 14
+ 0 5
= 1 2291
refl 2
law 2293
subst 2292 2 1 1744 2294
subst 1732 1 2 2295 867
mp 2289 2290 2296
= 1842 1
s 13
+ 6 17
= 1 2300
spec 11 1 191
spec 10 5 2302
refl 2285
law 2304
subst 2301 2285 2299 2303 2305
= 1842 149
refl 9
law 2308
subst 2307 8 13 191 2309
subst 2298 2299 2285 2306 2310
subst 1107 9 2285 2311 1893
intro 2312
gen 2313
mp 2288 2297 2314
gen 2315
mp 16 2284 2316
intro 2317
+ 6 149
s 1092
= 2319 2320
imp 10 2321
all 2322
+ 149 0
= 2324 864
ind 10
+ 6 0
= 2327 1
subst 1056 1 863 2241 1081
add0 149
law 2330
subst 2328 149 864 2329 2331
mp 2325 2326 2332
+ 132 6
= 2334 1
s 7
s 1108
= 2337 1
s 9
s 1842
= 2340 149
refl 2339
law 2342
subst 2341 9 1092 2261 2343
= 2337 149
refl 2336
law 2346
subst 2345 7 9 191 2347
subst 2338 2339 2320 2344 2348
addS 6 1
law 2350
subst 2335 2336 2320 2349 2351
intro 2352
gen 2353
mp 2323 2333 2354
gen 2355
mp 12 2318 2356
intro 2357
+ 0 149
= 2359 149
imp 3 2360
all 2361
+ 0 0
= 2363 0
ind 3
add0 0
law 2366
mp 2364 2365 2367
+ 0 6
= 2369 1
s 2
s 2291
= 2372 149
refl 2371
law 2374
subst 2373 2 1 191 2375
addS 0 1
law 2377
subst 2370 2371 149 2376 2378
intro 2379
gen 2380
mp 2362 2368 2381
mp 4 2358 2382"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) :=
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
