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
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n6
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 1 3
+ 40 1
= 105 106
imp 107 9
all 108
imp 109 9
= 3 0
imp 110 111
+ 106 3
= 113 0
imp 114 9
all 115
imp 116 9
v n7
+ 118 1
+ 119 33
= 120 0
= 24 0
imp 122 9
all 123
imp 124 9
imp 125 69
all 126
all 127
v n5
s 129
+ 130 3
= 131 7
imp 132 9
all 133
imp 134 9
+ 14 129
= 13 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 135 141
imp 142 9
imp 143 9
imp 128 144
imp 145 9
imp 146 9
imp 22 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 152 9
all 153
imp 154 9
v n12
+ 156 1
= 24 157
imp 158 9
all 159
imp 160 9
imp 161 69
all 162
all 163
v n10
+ 165 1
s 166
* 167 5
s 168
= 74 169
imp 170 9
all 171
imp 172 9
* 3 169
+ 174 40
= 13 175
imp 176 9
all 177
imp 178 9
imp 179 9
imp 173 180
imp 181 9
imp 182 9
imp 164 183
imp 184 9
imp 185 9
imp 22 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
= 24 25
imp 195 9
all 196
imp 197 9
imp 198 69
all 199
all 200
s 33
+ 202 3
s 75
* 204 5
s 205
= 203 206
imp 207 9
all 208
imp 209 9
* 3 206
+ 211 33
= 13 212
imp 213 9
all 214
imp 215 9
imp 216 9
imp 210 217
imp 218 9
imp 219 9
imp 201 220
imp 221 9
imp 222 9
imp 22 223
imp 224 9
imp 225 9
all 226
imp 227 9
imp 228 9
all 229
imp 230 9
* 5 3
* 232 40
= 233 13
imp 234 9
imp 231 235
imp 236 9
imp 237 9
imp 194 238
imp 239 9
imp 240 9
imp 155 241
imp 242 9
imp 243 9
imp 121 244
imp 245 9
imp 246 9
all 247
imp 248 9
imp 249 9
all 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 117 258
imp 259 9
imp 112 260
imp 261 9
= 13 232
imp 263 9
imp 262 264
imp 265 9
imp 266 9
imp 104 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 111
all 276
all 277"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 736 234
imp 890 89
all 891
imp 892 89
+ 239 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 289 902
imp 903 89
imp 904 89
imp 247 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 590
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 247 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
= 633 949
imp 986 89
all 987
imp 988 89
+ 954 127
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 947 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 974 104
imp 1009 1010
all 1011
all 1012
all 1013
imp 186 89
imp 1015 204
all 1016
all 1017
imp 843 315
all 1019
all 1020
s 590
+ 1022 1
= 1023 583
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 583 1
= 1030 590
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 286
all 1043
all 1044
+ 634 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 435
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 247 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 286
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 633 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 247 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 761
imp 1113 89
all 1114
imp 1115 89
imp 1116 286
all 1117
all 1118
* 844 5
s 1120
= 736 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 247 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 761
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 435 112
= 1177 583
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 286
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 435
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 247 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 286
all 1219
all 1220
s 761
* 1222 5
s 1223
= 633 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 247 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 736 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 446 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 633 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 583 112
= 1312 590
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 286
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 435
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 247 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 633 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 247 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 435
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 633 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 247 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 435
imp 1501 89
all 1502
imp 1503 89
+ 590 112
= 1505 761
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 286
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 435
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 247 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 633 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 247 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
= 0 0
imp 186 1599
+ 127 112
= 1601 435
= 1046 1224
imp 1603 89
all 1604
imp 1605 89
+ 1229 435
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1221 1615
imp 1616 89
imp 1617 89
imp 247 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 169 794
imp 1627 89
all 1628
imp 1629 89
imp 1630 286
all 1631
all 1632
* 1022 5
s 1634
= 633 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 247 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
* 59 0
= 1661 17
imp 1662 89
imp 1146 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1626 1669
imp 1670 89
imp 1671 89
imp 1602 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 204 1686
imp 1687 89
imp 1600 1688
imp 1689 89
imp 186 1690
all 1691
all 1692
imp 1590 89
imp 1589 1694
imp 1695 89
imp 1696 89
imp 1495 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 191
imp 1267 1706
all 1707
all 1708
all 1709
+ 761 51
= 169 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 286
all 1716
all 1717
+ 583 51
s 1719
* 1720 5
s 1721
= 633 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 127
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1718 1736
imp 1737 89
imp 1738 89
imp 247 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
+ 127 51
= 302 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 191
+ 1748 1
= 1754 0
imp 1755 89
all 1756
imp 1757 89
+ 590 51
+ 1759 112
= 1760 0
= 1046 234
imp 1762 89
all 1763
imp 1764 89
+ 239 435
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1765 1771
imp 1772 89
imp 1773 89
imp 289 1774
imp 1775 89
imp 1776 89
imp 247 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 1084 51
= 169 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 286
all 1791
all 1792
+ 1036 51
s 1794
* 1795 5
s 1796
= 633 1797
imp 1798 89
all 1799
imp 1800 89
* 1 1797
+ 1802 127
= 17 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
imp 1810 89
imp 1793 1811
imp 1812 89
imp 1813 89
imp 247 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 1272
imp 1823 89
imp 1824 89
imp 1785 1825
imp 1826 89
imp 1827 89
imp 1761 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1758 1842
imp 1843 89
imp 1753 1844
imp 1845 89
imp 1846 1694
imp 1847 89
imp 1848 89
imp 1747 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
+ 17 51
= 302 1858
imp 1859 89
all 1860
imp 1861 89
+ 112 51
= 302 1863
imp 1864 89
all 1865
imp 1866 89
+ 794 51
= 169 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 286
all 1873
all 1874
s 1759
* 1876 5
s 1877
= 633 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 127
= 17 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1891 89
imp 1875 1892
imp 1893 89
imp 1894 89
imp 247 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
+ 435 51
= 302 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 191
+ 1904 1
= 1910 0
imp 1911 89
all 1912
imp 1913 89
+ 1711 112
= 1915 0
+ 1047 51
= 169 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 286
all 1922
all 1923
+ 1179 51
s 1925
* 1926 5
s 1927
= 633 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 127
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
imp 1924 1942
imp 1943 89
imp 1944 89
imp 247 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 1272
imp 1954 89
imp 1955 89
imp 1785 1956
imp 1957 89
imp 1958 89
imp 1916 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1914 1973
imp 1974 89
imp 1909 1975
imp 1976 89
imp 1977 1694
imp 1978 89
imp 1979 89
imp 1903 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 191
imp 1867 1989
imp 430 191
= 128 0
imp 1992 89
all 1993
imp 1994 89
= 1505 0
imp 1785 1568
imp 1997 89
imp 1998 89
imp 1996 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1995 2013
imp 2014 89
imp 1991 2015
imp 2016 89
imp 2017 1694
imp 2018 89
imp 2019 89
imp 1495 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 191
imp 311 2029
all 2030
+ 5 51
hyp
spec 1709 0 2033
spec 2031 2032 2034
spec 1990 1 2035
= 302 51
imp 2037 89
all 2038
imp 2039 89
imp 315 315
imp 2040 2041
imp 108 315
imp 311 2043
all 2044
spec 125 51 2033
spec 2045 51 2046
spec 2042 2032 2047
= 51 51
= 51 1
imp 2050 315
spec 110 51 2033
spec 2051 51 2052
refl 51
law 2054
mp 2049 2053 2055
mp 2040 2048 2056
= 169 1858
imp 2058 89
all 2059
imp 2060 89
= 302 168
imp 2062 89
all 2063
imp 2064 89
= 302 369
imp 2066 89
all 2067
imp 2068 89
= 736 5
imp 2070 89
all 2071
imp 2072 89
imp 2073 315
imp 2069 2074
spec 2045 6 2046
spec 2075 2032 2076
spec 306 5 2033
mp 2065 2077 2078
= 6 2032
= 168 1
imp 2081 2073
spec 110 6 2033
spec 2082 2032 2083
+ 51 5
= 1 1858
= 25 42
spec 15 5 2033
spec 2087 51 2088
refl 2032
law 2090
subst 2086 2032 2085 2089 2091
= 1858 1
+ 5 0
s 2094
+ 17 0
s 2096
= 2097 193
add0 5
law 2099
refl 2095
law 2101
subst 2098 2094 5 2100 2102
addS 5 0
law 2104
subst 2093 2095 6 2103 2105
subst 2086 2032 6 2106 2091
subst 2081 2032 2085 2089 2107
subst 2081 2085 2032 2092 2108
mp 2080 2084 2109
mp 2061 2079 2110
mp 1862 2057 2111
mp 1862 2036 2112
mp 1857 2113 2033
intro 2114
gen 2115
gen 2116
intro 2117
imp 974 89
all 2119
spec 888 5 2033
= 17 1
* 1 0
mul0 1
law 2124
imp 1305 1599
imp 1372 1666
imp 2127 89
imp 2128 89
imp 1348 2129
imp 2130 89
imp 2131 89
imp 1313 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1311 2146
imp 2147 89
imp 2126 2148
imp 2149 89
+ 844 1
= 2151 435
imp 2152 89
all 2153
imp 2154 89
imp 2155 191
+ 435 1
= 2157 583
imp 2158 89
all 2159
imp 2160 89
+ 761 112
= 2162 794
= 1046 1087
imp 2164 89
all 2165
imp 2166 89
+ 1092 435
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 1083 2176
imp 2177 89
imp 2178 89
imp 247 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
= 633 1516
imp 2188 89
all 2189
imp 2190 89
+ 1521 127
= 17 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 89
imp 1513 2200
imp 2201 89
imp 2202 89
imp 247 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 1272
imp 2212 89
imp 2213 89
imp 2187 2214
imp 2215 89
imp 2216 89
imp 2163 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2161 2231
imp 2232 89
imp 2156 2233
imp 2234 89
= 112 59
imp 2236 89
imp 2235 2237
imp 2238 89
imp 2239 89
imp 1660 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
+ 1222 1
= 2249 590
imp 2250 89
all 2251
imp 2252 89
imp 2253 191
+ 590 1
= 2255 761
imp 2256 89
all 2257
imp 2258 89
+ 1036 112
= 2260 1179
v n16
= 169 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 286
all 2267
all 2268
s 1076
* 2270 5
s 2271
= 1046 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 435
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 2269 2286
imp 2287 89
imp 2288 89
imp 247 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 633 1050
imp 2298 89
all 2299
imp 2300 89
+ 1055 127
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 2309 89
imp 1045 2310
imp 2311 89
imp 2312 89
imp 247 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 1272
imp 2322 89
imp 2323 89
imp 2297 2324
imp 2325 89
imp 2326 89
imp 2261 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2259 2341
imp 2342 89
imp 2254 2343
imp 2344 89
= 435 59
imp 2346 89
imp 2345 2347
imp 2348 89
imp 2349 89
imp 1372 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2235 2236
imp 1660 2359
imp 2358 2360
all 2361
+ 1187 1
= 2363 761
imp 2364 89
all 2365
imp 2366 89
imp 2367 191
+ 761 1
= 2369 794
imp 2370 89
all 2371
imp 2372 89
+ 1179 112
= 2374 1084
v n17
= 169 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 286
all 2381
all 2382
s 1038
* 2384 5
s 2385
= 1046 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 435
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2383 2400
imp 2401 89
imp 2402 89
imp 247 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
= 633 2272
imp 2412 89
all 2413
imp 2414 89
+ 2277 127
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 89
imp 2269 2424
imp 2425 89
imp 2426 89
imp 247 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 1272
imp 2436 89
imp 2437 89
imp 2411 2438
imp 2439 89
imp 2440 89
imp 2375 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2373 2455
imp 2456 89
imp 2368 2457
imp 2458 89
imp 2459 1460
imp 2460 89
imp 2461 89
imp 1565 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1458 1590
imp 1249 2471
imp 2470 2472
all 2473
all 2474
+ 1321 1
= 2476 583
imp 2477 89
all 2478
imp 2479 89
imp 2480 191
= 1030 1036
imp 2482 89
all 2483
imp 2484 89
= 1035 1047
v n18
= 169 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 286
all 2492
all 2493
s 2262
* 2495 5
s 2496
= 1046 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 435
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
imp 2510 89
imp 2494 2511
imp 2512 89
imp 2513 89
imp 247 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 1437
imp 2523 89
imp 2524 89
imp 2486 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2485 2539
imp 2540 89
imp 2481 2541
imp 2542 89
imp 2543 1460
imp 2544 89
imp 2545 89
imp 1249 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 2249 127
imp 2555 89
all 2556
imp 2557 89
imp 2558 191
= 128 761
imp 2560 89
all 2561
imp 2562 89
= 1505 1179
imp 2297 1568
imp 2565 89
imp 2566 89
imp 2564 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2559 2583
imp 2584 89
imp 2585 1590
imp 1495 2586
imp 2554 2587
all 2588
all 2589
all 2590
spec 1597 112 2033
spec 2591 17 2592
spec 2475 5 2593
spec 2362 1 2594
spec 1593 0 2595
mp 2248 2596 2033
mp 974 2597 2033
= 1046 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 1599
= 8 435
imp 2604 89
all 2605
imp 2606 89
= 1601 761
imp 1541 1669
imp 2609 89
imp 2610 89
imp 2608 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2607 2625
imp 2626 89
imp 2603 2627
imp 2628 89
imp 2602 2629
spec 1692 112 2033
spec 2630 17 2631
mp 1305 2632 2033
mp 2150 2598 2633
subst 2122 2123 0 2125 2634
mp 1306 2033 2635
intro 2636
gen 2637
mp 2120 2121 2638
intro 2639
dne 2640
intro 2641
intro 2642
gen 2643
gen 2644
gen 2645
mp 1710 2118 2646
intro 2647
refl 0
law 2649
intro 2650
mp 1600 2033 2651
= 169 17
imp 2653 89
all 2654
imp 2655 89
spec 181 5 2033
imp 108 2073
imp 1267 2658
= 633 17
imp 2660 89
all 2661
imp 2662 89
= 633 5
imp 2664 89
all 2665
imp 2666 89
imp 108 2667
imp 2663 2668
all 2669
spec 125 6 2033
spec 2670 1 2671
spec 2659 5 2672
mp 186 2673 2033
mp 204 2674 2033
mp 2656 2657 2675
intro 2676
dne 2677
intro 2678
mp 1687 2652 2679
intro 2680
intro 2681
gen 2682
gen 2683
mp 1693 2648 2684
intro 2685
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2690
= 1 17
= 2151 1224
imp 2693 89
all 2694
imp 2695 89
+ 1229 583
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 1221 2705
imp 2706 89
imp 2707 89
imp 247 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 736 1189
imp 2717 89
all 2718
imp 2719 89
+ 1194 112
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 89
imp 1186 2729
imp 2730 89
imp 2731 89
imp 247 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 2122
imp 1214 2741
= 736 1323
imp 2743 89
all 2744
imp 2745 89
+ 1328 112
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 89
imp 1320 2755
imp 2756 89
imp 2757 89
imp 247 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 104
imp 1565 2767
all 2768
spec 1013 435 2033
spec 2769 5 2770
spec 2742 112 2771
mp 1249 2772 2033
mp 2716 2773 2033
refl 5
law 2775
subst 2692 5 112 2774 2776
* 127 1
= 2778 2690
= 1 5
= 17 0
imp 1027 2781
* 59 583
= 2783 17
imp 2784 89
imp 1146 2785
imp 2786 89
imp 2787 89
imp 1112 2788
imp 2789 89
imp 2790 89
imp 1075 2791
imp 2792 89
imp 2793 89
imp 1037 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 1034 2808
imp 2809 89
imp 2782 2810
imp 2811 89
imp 2253 1306
imp 2321 1378
imp 2814 89
imp 2815 89
imp 2297 2816
imp 2817 89
imp 2818 89
imp 2261 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2259 2833
imp 2834 89
imp 2813 2835
imp 2836 89
imp 2345 104
imp 2837 2838
imp 2367 1306
imp 2435 1378
imp 2841 89
imp 2842 89
imp 2411 2843
imp 2844 89
imp 2845 89
imp 2375 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2373 2860
imp 2861 89
imp 2840 2862
imp 2863 89
imp 2459 104
imp 2864 2865
all 2866
= 2476 112
imp 2868 89
all 2869
imp 2870 89
imp 2871 1306
= 113 1036
imp 2873 89
all 2874
imp 2875 89
= 1312 1047
imp 2522 1381
imp 2878 89
imp 2879 89
imp 2877 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2876 2894
imp 2895 89
imp 2872 2896
imp 2897 89
imp 2871 191
imp 2522 1406
imp 2900 89
imp 2901 89
imp 2877 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2876 2916
imp 2917 89
imp 2899 2918
imp 2919 89
imp 2920 104
imp 2898 2921
all 2922
all 2923
spec 1432 583 2033
spec 2924 435 2925
spec 2867 1 2926
spec 2839 17 2927
mp 1458 2928 2033
mp 2812 2929 2033
refl 1
law 2931
subst 2780 1 17 2930 2932
refl 419
law 2934
subst 2779 17 1 2933 2935
subst 2691 112 5 2777 2936
subst 2689 59 419 2937 2033
intro 2938
mp 1459 2033 2033
intro 2940
intro 2941
mp 1461 2033 2942
intro 2943
dne 2944
mp 1459 2939 2945
intro 2946
mp 1458 2033 2033
intro 2948
intro 2949
mp 1461 2033 2950
intro 2951
dne 2952
mp 1458 2947 2953
intro 2954
mp 1462 2033 2033
intro 2956
intro 2957
mp 1464 2033 2958
intro 2959
dne 2960
mp 1462 2955 2961
intro 2962
mp 1249 2033 2033
intro 2964
intro 2965
mp 1464 2033 2966
intro 2967
dne 2968
mp 1249 2963 2969
intro 2970
mp 1465 2971 2033
mp 2688 2033 2972
intro 2973
gen 2974
mp 1467 2033 2975
intro 2976
dne 2977
mp 2687 2033 2978
intro 2979
gen 2980
mp 1470 2033 2981
intro 2982
dne 2983
intro 2984
intro 2985
intro 2986
gen 2987
gen 2988
gen 2989
gen 2990
gen 2991
mp 1598 2686 2992
intro 2993
imp 1305 89
imp 2602 89
imp 2996 2607
spec 1017 112 2033
spec 2997 17 2998
mp 2995 2999 2033
= 736 1224
imp 3001 89
all 3002
imp 3003 89
+ 1229 112
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 1221 3013
imp 3014 89
imp 3015 89
imp 247 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
spec 888 127 2033
= 112 17
= 127 112
imp 1146 89
all 3030
spec 888 17 2033
= 435 127
= 69 193
imp 3034 89
all 3035
= 59 0
imp 3037 89
spec 198 59 2033
= 0 59
= 0 1
imp 3041 89
imp 315 3042
spec 189 0 2033
spec 3043 59 3044
= 302 148
imp 3046 89
all 3047
imp 3048 89
imp 315 3049
imp 564 3050
spec 322 5 2033
spec 3051 1 3052
imp 2766 315
spec 1020 583 2033
spec 3054 5 3055
mp 1372 3056 2033
mp 311 3053 3057
= 736 1635
imp 3059 89
all 3060
imp 3061 89
+ 1640 112
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 1633 3071
imp 3072 89
imp 3073 89
imp 247 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 315
spec 1020 112 2033
spec 3083 1 3084
mp 1146 3085 2033
mp 315 3058 3086
mp 319 3045 3087
= 1 69
refl 59
law 3090
subst 3089 59 0 2033 3091
mp 3040 3088 3092
intro 3093
mp 3038 3039 3094
= 583 435
* 583 193
* 435 193
= 3097 3098
* 590 193
= 3100 3097
= 590 583
imp 3101 3102
* 761 193
= 3104 221
= 761 5
imp 3105 3106
all 3107
spec 229 583 2033
spec 3108 435 3109
spec 3103 1 3110
* 590 1
* 583 1
= 3112 3113
* 590 419
= 3115 1
* 69 583
* 435 69
* 419 590
= 3119 1
= 127 1
* 69 435
* 419 583
= 3123 1
* 17 435
* 5 3125
* 583 419
= 1 3127
= 3127 1
* 5 17
* 435 3130
* 17 112
* 583 3132
= 3133 1
* 435 17
* 5 3135
* 583 112
* 17 3137
= 3138 70
* 1 583
= 3113 3140
spec 66 435 2033
spec 3141 17 3142
refl 3136
law 3144
subst 3139 3135 3125 3143 3145
* 5 435
* 3147 17
* 17 583
* 3149 1
* 17 3113
= 3150 3151
* 148 1
* 112 59
= 3153 3154
all 3155
spec 86 5 2033
spec 3156 435 3157
spec 3152 17 3158
* 435 5
* 3160 17
* 583 17
* 3162 112
* 1 112
= 3163 3164
spec 3141 5 3142
refl 3161
law 3167
subst 3165 3160 3147 3166 3168
= 1 3163
* 3162 1
* 583 70
= 3171 3172
* 590 5
* 3174 1
* 590 59
= 3175 3176
all 3177
spec 86 435 2033
spec 3178 5 3179
spec 3173 17 3180
subst 3170 3161 3131 3181 3168
subst 3134 3161 3148 3169 3182
subst 3134 3148 3136 3159 3183
subst 3134 3136 3126 3146 3184
= 3127 3113
= 324 3164
spec 66 17 2033
spec 3187 5 3188
refl 3118
law 3190
subst 3186 69 3130 3189 3191
subst 3129 3131 3126 3185 3192
subst 3128 3118 3126 3193 3191
* 3130 435
* 3132 1
* 17 324
= 3196 3197
spec 3156 17 3157
spec 3198 435 3199
= 3123 3140
refl 3122
law 3202
subst 3201 69 3130 3189 3203
subst 3124 3195 3126 3200 3204
subst 3124 3126 3118 3194 3205
= 1 3123
= 2151 1516
imp 3208 89
all 3209
imp 3210 89
+ 1521 583
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3219 89
imp 1513 3220
imp 3221 89
imp 3222 89
imp 247 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
+ 590 127
= 3232 761
= 435 0
imp 2367 3234
* 59 794
= 3236 17
imp 3237 89
imp 1146 3238
imp 3239 89
imp 3240 89
imp 2435 3241
imp 3242 89
imp 3243 89
imp 2411 3244
imp 3245 89
imp 3246 89
imp 2375 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 2373 3261
imp 3262 89
imp 3235 3263
imp 3264 89
= 2476 794
imp 3266 89
all 3267
imp 3268 89
= 583 0
imp 3269 3270
+ 794 1
= 3272 1036
imp 3273 89
all 3274
imp 3275 89
+ 1084 112
= 3277 1047
= 633 2386
imp 3279 89
all 3280
imp 3281 89
+ 2391 127
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 2383 3291
imp 3292 89
imp 3293 89
imp 247 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
* 59 1036
= 3303 17
imp 3304 89
imp 1146 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 2522 3311
imp 3312 89
imp 3313 89
imp 3278 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3276 3328
imp 3329 89
imp 3271 3330
imp 3331 89
+ 761 435
= 3333 794
= 1023 1087
imp 3335 89
all 3336
imp 3337 89
+ 1092 590
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 1083 3347
imp 3348 89
imp 3349 89
imp 247 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
* 324 583
= 3359 127
imp 3024 3360
imp 3231 3361
imp 3358 3362
imp 3334 3363
imp 3332 3364
+ 1514 1
= 3366 1036
imp 3367 89
all 3368
imp 3369 89
= 590 0
imp 3370 3371
+ 1036 1
= 3373 1179
imp 3374 89
all 3375
imp 3376 89
+ 1047 112
= 3378 1076
v n19
= 169 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 286
all 3385
all 3386
s 2376
* 3388 5
s 3389
= 1046 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 435
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3387 3404
imp 3405 89
imp 3406 89
imp 247 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 633 2497
imp 3416 89
all 3417
imp 3418 89
+ 2502 127
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 2494 3428
imp 3429 89
imp 3430 89
imp 247 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
* 59 1179
= 3440 17
imp 3441 89
imp 1146 3442
imp 3443 89
imp 3444 89
imp 3439 3445
imp 3446 89
imp 3447 89
imp 3415 3448
imp 3449 89
imp 3450 89
imp 3379 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3377 3465
imp 3466 89
imp 3372 3467
imp 3468 89
+ 794 583
= 3470 1036
= 2249 1050
imp 3472 89
all 3473
imp 3474 89
+ 1055 761
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3475 3481
imp 3482 89
imp 3483 89
imp 1045 3484
imp 3485 89
imp 3486 89
imp 247 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
* 59 590
= 3496 435
imp 2740 3497
imp 1112 3498
imp 3495 3499
imp 3471 3500
imp 3469 3501
all 3502
+ 1085 1
= 3504 1179
imp 3505 89
all 3506
imp 3507 89
= 761 0
imp 3508 3509
+ 1179 1
= 3511 1084
imp 3512 89
all 3513
imp 3514 89
+ 1076 112
= 3516 1038
v n20
= 169 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 286
all 3523
all 3524
s 2487
* 3526 5
s 3527
= 1046 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 435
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
imp 247 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 633 3390
imp 3554 89
all 3555
imp 3556 89
+ 3395 127
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3565 89
imp 3387 3566
imp 3567 89
imp 3568 89
imp 247 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
* 59 1084
= 3578 17
imp 3579 89
imp 1146 3580
imp 3581 89
imp 3582 89
imp 3577 3583
imp 3584 89
imp 3585 89
imp 3553 3586
imp 3587 89
imp 3588 89
imp 3517 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3515 3603
imp 3604 89
imp 3510 3605
imp 3606 89
+ 1036 590
= 3608 1179
imp 2766 1148
imp 2321 3610
imp 2297 3611
imp 3609 3612
imp 3607 3613
all 3614
all 3615
+ 1048 1
= 3617 1084
imp 3618 89
all 3619
imp 3620 89
= 794 0
imp 3621 3622
+ 1084 1
= 3624 1047
imp 3625 89
all 3626
imp 3627 89
+ 1038 112
= 3629 2262
v n21
= 169 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 286
all 3636
all 3637
s 3380
* 3639 5
s 3640
= 1046 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 435
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 3638 3655
imp 3656 89
imp 3657 89
imp 247 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
= 633 3528
imp 3667 89
all 3668
imp 3669 89
+ 3533 127
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 3678 89
imp 3525 3679
imp 3680 89
imp 3681 89
imp 247 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
* 59 1047
= 3691 17
imp 3692 89
imp 1146 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 89
imp 3666 3699
imp 3700 89
imp 3701 89
imp 3630 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3628 3716
imp 3717 89
imp 3623 3718
imp 3719 89
imp 1146 3237
imp 2435 3721
imp 2411 3722
imp 2375 3723
imp 3720 3724
all 3725
all 3726
all 3727
+ 2270 1
= 3729 1047
imp 3730 89
all 3731
imp 3732 89
imp 3733 1028
+ 1047 1
= 3735 1076
imp 3736 89
all 3737
imp 3738 89
+ 2262 112
= 3740 2376
v n22
= 169 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 286
all 3747
all 3748
s 3518
* 3750 5
s 3751
= 1046 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 435
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
imp 3765 89
imp 3749 3766
imp 3767 89
imp 3768 89
imp 247 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
= 633 3641
imp 3778 89
all 3779
imp 3780 89
+ 3646 127
= 17 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3781 3787
imp 3788 89
imp 3789 89
imp 3638 3790
imp 3791 89
imp 3792 89
imp 247 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 1152
imp 3802 89
imp 3803 89
imp 3777 3804
imp 3805 89
imp 3806 89
imp 3741 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3739 3821
imp 3822 89
imp 3734 3823
imp 3824 89
imp 3302 1252
imp 2522 3826
imp 3278 3827
imp 3825 3828
all 3829
all 3830
all 3831
all 3832
+ 2384 1
= 3834 583
imp 3835 89
all 3836
imp 3837 89
imp 3838 1028
= 1030 1038
imp 3840 89
all 3841
imp 3842 89
= 1035 2487
v n23
= 169 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 286
all 3850
all 3851
s 3631
* 3853 5
s 3854
= 1046 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 435
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 247 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 1155
imp 3881 89
imp 3882 89
imp 3844 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3843 3897
imp 3898 89
imp 3839 3899
imp 3900 89
= 1177 1076
imp 3415 1253
imp 3902 3903
imp 3901 3904
all 3905
all 3906
all 3907
all 3908
all 3909
spec 1262 761 2033
spec 3910 590 3911
spec 3833 435 3912
spec 3728 127 3913
spec 3616 112 3914
spec 3503 17 3915
spec 3365 5 3916
mp 3265 3917 2033
mp 3233 3918 2033
mp 3231 3919 2033
mp 1348 3920 2033
mp 1660 3921 2033
subst 3207 3122 112 3922 3203
subst 3121 3122 3118 3206 3923
imp 2367 3270
imp 2435 3308
imp 3926 89
imp 3927 89
imp 2411 3928
imp 3929 89
imp 3930 89
imp 2375 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 2373 3945
imp 3946 89
imp 3925 3947
imp 3948 89
imp 3269 3371
imp 3302 3445
imp 3951 89
imp 3952 89
imp 2522 3953
imp 3954 89
imp 3955 89
imp 3278 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3276 3970
imp 3971 89
imp 3950 3972
imp 3973 89
* 324 590
= 3975 127
imp 3024 3976
imp 3231 3977
imp 3358 3978
imp 3334 3979
imp 3974 3980
imp 3370 3509
imp 3439 3583
imp 3983 89
imp 3984 89
imp 3415 3985
imp 3986 89
imp 3987 89
imp 3379 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3377 4002
imp 4003 89
imp 3982 4004
imp 4005 89
= 1147 435
imp 2740 4007
imp 1112 4008
imp 3495 4009
imp 3471 4010
imp 4006 4011
all 4012
imp 3508 3622
imp 3577 3696
imp 4015 89
imp 4016 89
imp 3553 4017
imp 4018 89
imp 4019 89
imp 3517 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 3515 4034
imp 4035 89
imp 4014 4036
imp 4037 89
imp 2766 3237
imp 2321 4039
imp 2297 4040
imp 3609 4041
imp 4038 4042
all 4043
all 4044
= 1036 0
imp 3621 4046
* 59 1076
= 4048 17
imp 4049 89
imp 1146 4050
imp 4051 89
imp 4052 89
imp 3690 4053
imp 4054 89
imp 4055 89
imp 3666 4056
imp 4057 89
imp 4058 89
imp 3630 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 3628 4073
imp 4074 89
imp 4047 4075
imp 4076 89
imp 1146 3304
imp 2435 4078
imp 2411 4079
imp 2375 4080
imp 4077 4081
all 4082
all 4083
all 4084
spec 3833 583 3912
spec 4085 127 4086
spec 4045 112 4087
spec 4013 17 4088
spec 3981 5 4089
mp 3949 4090 2033
mp 3233 4091 2033
mp 3231 4092 2033
mp 1348 4093 2033
mp 1660 4094 2033
subst 3120 112 3118 3924 4095
* 5 3149
= 1 3119
* 3130 583
spec 3198 583 3199
* 1 590
= 3119 4101
refl 3117
law 4103
subst 4102 69 3130 3189 4104
subst 3120 4099 4097 4100 4105
subst 4098 3117 4097 4106 4104
* 583 3130
* 590 3132
= 4109 1
* 5 3162
* 590 112
* 17 4112
= 4113 70
= 3112 4101
spec 66 583 2033
spec 4115 17 4116
refl 4111
law 4118
subst 4114 3162 3149 4117 4119
* 5 583
* 4121 17
* 17 590
* 4123 1
* 17 3112
= 4124 4125
spec 3156 583 3157
spec 4126 17 4127
* 583 5
* 4129 17
* 590 17
* 4131 112
= 4132 3164
spec 4115 5 4116
refl 4130
law 4135
subst 4133 4129 4121 4134 4136
= 1 4132
* 4131 1
* 590 70
= 4139 4140
* 761 5
* 4142 1
* 761 59
= 4143 4144
all 4145
spec 86 583 2033
spec 4146 5 4147
spec 4141 17 4148
subst 4138 4130 4108 4149 4136
subst 4110 4130 4122 4137 4150
subst 4110 4122 4111 4128 4151
subst 4110 4111 4097 4120 4152
= 3115 3112
* 583 69
refl 4155
law 4156
subst 4154 69 3130 3189 4157
subst 3116 4108 4097 4153 4158
subst 3116 4097 3117 4107 4159
subst 3116 3117 3118 4096 4160
subst 3114 69 193 2033 4161
mp 3099 3111 4162
mp 3096 2033 4163
intro 4164
gen 4165
mp 3036 3095 4166
intro 4167
dne 4168
mp 3033 2033 4169
intro 4170
gen 4171
mp 3031 3032 4172
intro 4173
dne 4174
mp 3029 2033 4175
intro 4176
gen 4177
mp 3026 3027 4178
intro 4179
dne 4180
mp 3028 2033 4181
intro 4182
gen 4183
mp 3026 3027 4184
intro 4185
dne 4186
mp 37 2033 4187
intro 4188
gen 4189
mp 1310 3000 4190
intro 4191
dne 4192
mp 104 2033 4193
intro 4194
imp 1589 191
imp 1499 4196
= 2151 17
imp 4198 89
all 4199
imp 4200 89
imp 4201 191
= 25 583
imp 4203 89
all 4204
imp 4205 89
= 1177 794
imp 2187 1275
imp 4208 89
imp 4209 89
imp 4207 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4206 4224
imp 4225 89
imp 4202 4226
imp 4227 89
imp 4228 191
imp 4201 4229
all 4230
spec 1300 112 2033
spec 4231 17 4232
spec 4197 1 4233
mp 1305 4234 2033
mp 1427 4235 2033
subst 2780 1 0 4236 2932
spec 4197 5 4233
mp 1305 4238 2033
mp 1402 4239 2033
subst 2122 0 1 4237 4240
mp 104 2033 4241
intro 4242
mp 2995 4195 4243
intro 4244
dne 4245
intro 4246
intro 4247
gen 4248
gen 4249
gen 4250
gen 4251
mp 1433 2994 4252
intro 4253
mp 1268 2033 2033
intro 4255
intro 4256
mp 1295 2033 4257
intro 4258
dne 4259
mp 1267 4260 2033
intro 4261
intro 4262
gen 4263
gen 4264
gen 4265
mp 1301 4254 4266
intro 4267
mp 1173 2033 2033
intro 4269
intro 4270
mp 1175 2033 4271
intro 4272
dne 4273
spec 1032 112 2033
mp 1178 4275 2033
intro 4276
mp 1034 4274 4277
= 3122 112
= 3123 127
* 2690 590
= 4281 435
* 435 127
* 4283 761
= 4284 583
* 583 435
* 4286 794
= 4287 1
= 1 590
= 2363 1050
imp 4290 89
all 4291
imp 4292 89
+ 1055 794
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 89
imp 1045 4302
imp 4303 89
imp 4304 89
imp 247 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 2476 2272
imp 4314 89
all 4315
imp 4316 89
+ 2277 1036
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 2269 4326
imp 4327 89
imp 4328 89
imp 247 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
= 736 2272
imp 4338 89
all 4339
imp 4340 89
+ 2277 112
= 17 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 4349 89
imp 2269 4350
imp 4351 89
imp 4352 89
imp 247 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 590 1
imp 4361 4362
imp 4337 4363
= 736 2386
imp 4365 89
all 4366
imp 4367 89
+ 2391 112
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 2383 4377
imp 4378 89
imp 4379 89
imp 247 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 104
imp 3302 4389
all 4390
spec 1013 1036 2033
spec 4391 583 4392
spec 4364 17 4393
mp 4313 4394 2033
mp 1075 4395 2033
refl 583
law 4397
subst 4289 583 17 4396 4398
* 1 435
* 4400 794
= 4401 112
= 1 583
= 2249 1087
imp 4404 89
all 4405
imp 4406 89
+ 1092 761
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4415 89
imp 1083 4416
imp 4417 89
imp 4418 89
imp 247 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
= 736 1050
imp 4428 89
all 4429
imp 4430 89
+ 1055 112
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 1045 4440
imp 4441 89
imp 4442 89
imp 247 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
= 583 1
imp 4451 4452
imp 4313 4453
imp 4361 104
imp 2435 4455
all 4456
spec 1013 794 2033
spec 4457 435 4458
spec 4454 5 4459
mp 4427 4460 2033
mp 1112 4461 2033
refl 435
law 4463
subst 4403 435 5 4462 4464
* 70 794
= 4466 112
= 1 435
= 1023 1323
imp 4469 89
all 4470
imp 4471 89
+ 1328 590
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 89
imp 1320 4481
imp 4482 89
imp 4483 89
imp 247 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
= 2249 1516
imp 4493 89
all 4494
imp 4495 89
+ 1521 761
= 17 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
imp 4504 89
imp 1513 4505
imp 4506 89
imp 4507 89
imp 247 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
= 736 1516
imp 4517 89
all 4518
imp 4519 89
+ 1521 112
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 1513 4529
imp 4530 89
imp 4531 89
imp 247 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 2689
imp 4516 4541
= 736 1087
imp 4543 89
all 4544
imp 4545 89
+ 1092 112
= 17 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4546 4552
imp 4553 89
imp 4554 89
imp 1083 4555
imp 4556 89
imp 4557 89
imp 247 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 104
imp 1112 4567
all 4568
spec 1013 590 2033
spec 4569 127 4570
spec 4542 1 4571
mp 4492 4572 2033
imp 582 286
all 4574
all 4575
* 369 5
s 4577
= 633 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 127
= 17 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
imp 4591 89
imp 4576 4592
imp 4593 89
imp 4594 89
imp 247 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
+ 794 590
= 1035 4604
+ 1 127
+ 1 761
= 4606 4607
= 127 761
imp 4608 4609
+ 1 435
= 4611 13
= 435 5
imp 4612 4613
all 4614
spec 46 112 2033
spec 4615 590 4616
spec 4610 794 4617
+ 1036 127
= 4619 1
+ 1036 761
= 1 4621
refl 4604
law 4623
subst 4622 4604 1036 2033 4624
subst 4620 1036 4604 4625 2033
mp 4605 4618 4626
subst 4603 112 590 4627 2033
mp 2766 4573 4628
refl 127
law 4630
subst 4468 127 1 4629 4631
subst 4467 1 127 4632 2033
subst 4402 5 435 4465 4633
subst 4288 17 583 4399 4634
intro 4635
mp 1148 2033 2033
intro 4637
intro 4638
mp 1150 2033 4639
intro 4640
dne 4641
mp 1148 4636 4642
intro 4643
mp 1146 2033 2033
intro 4645
intro 4646
mp 1150 2033 4647
intro 4648
dne 4649
mp 1146 4644 4650
intro 4651
mp 1151 2033 2033
intro 4653
intro 4654
mp 1153 2033 4655
intro 4656
dne 4657
mp 1151 4652 4658
intro 4659
mp 1112 2033 2033
intro 4661
intro 4662
mp 1153 2033 4663
intro 4664
dne 4665
mp 1112 4660 4666
intro 4667
mp 1154 2033 2033
intro 4669
intro 4670
mp 1156 2033 4671
intro 4672
dne 4673
mp 1154 4668 4674
intro 4675
mp 1075 2033 2033
intro 4677
intro 4678
mp 1156 2033 4679
intro 4680
dne 4681
mp 1075 4676 4682
intro 4683
mp 1157 2033 2033
intro 4685
intro 4686
mp 1159 2033 4687
intro 4688
dne 4689
mp 1157 4684 4690
intro 4691
mp 1037 2033 2033
intro 4693
intro 4694
mp 1159 2033 4695
intro 4696
dne 4697
mp 1037 4692 4698
intro 4699
mp 1160 4700 2033
mp 4285 2033 4701
intro 4702
gen 4703
mp 1162 2033 4704
intro 4705
dne 4706
mp 4282 2033 4707
intro 4708
gen 4709
mp 1165 2033 4710
intro 4711
dne 4712
mp 4280 2033 4713
intro 4714
gen 4715
mp 1168 2033 4716
intro 4717
dne 4718
mp 4279 2033 4719
intro 4720
gen 4721
mp 1171 4278 4722
intro 4723
dne 4724
intro 4725
intro 4726
intro 4727
intro 4728
intro 4729
gen 4730
gen 4731
gen 4732
gen 4733
gen 4734
gen 4735
gen 4736
mp 1263 4268 4737
intro 4738
imp 940 315
all 4740
imp 1020 4741
all 4742
imp 913 315
all 4744
ind 1020
spec 915 1 2033
mp 913 4747 2033
subst 2780 1 51 4748 2932
spec 306 0 2033
subst 315 51 1 4749 4750
intro 4751
gen 4752
mp 4745 4746 4753
= 169 1022
imp 4755 89
all 4756
imp 4757 89
imp 4758 286
all 4759
all 4760
s 634
* 4762 5
s 4763
= 736 4764
imp 4765 89
all 4766
imp 4767 89
* 1 4764
+ 4769 112
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4768 4775
imp 4776 89
imp 4777 89
imp 4761 4778
imp 4779 89
imp 4780 89
imp 247 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 5 374
imp 4790 89
imp 1146 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4789 4796
spec 984 5 2033
spec 4797 1 4798
mp 940 4799 2033
subst 2692 5 975 2033 2776
= 302 632
imp 4802 89
all 4803
imp 4804 89
= 302 639
imp 4806 89
all 4807
imp 4808 89
imp 315 4809
imp 4805 4810
spec 322 168 2033
spec 4811 1 4812
spec 306 17 2033
mp 2069 4813 4814
imp 1146 315
spec 4816 1 2033
mp 974 4817 2033
mp 315 4815 4818
subst 315 975 5 4801 4819
intro 4820
mp 976 2033 2033
intro 4822
intro 4823
mp 978 2033 4824
intro 4825
dne 4826
mp 976 4821 4827
intro 4828
mp 974 2033 2033
intro 4830
intro 4831
mp 978 2033 4832
intro 4833
dne 4834
mp 974 4829 4835
intro 4836
mp 979 4837 2033
mp 311 2033 4838
intro 4839
gen 4840
mp 981 4800 4841
intro 4842
dne 4843
intro 4844
gen 4845
intro 4846
gen 4847
mp 4743 4754 4848
mp 1021 4739 4849
intro 4850
imp 204 89
spec 630 1 2033
spec 629 5 4853
mp 4852 4854 2033
mp 186 2033 4855
intro 4856
dne 4857
intro 4858
gen 4859
gen 4860
mp 1018 4851 4861
intro 4862
= 633 4764
imp 4864 89
all 4865
imp 4866 89
+ 4769 127
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4875 89
imp 4761 4876
imp 4877 89
imp 4878 89
imp 247 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4789 104
imp 4887 4888
all 4889
all 4890
imp 1013 4891
all 4892
= 633 234
imp 4894 89
all 4895
imp 4896 89
+ 239 127
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 289 4906
imp 4907 89
imp 4908 89
imp 247 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 913 104
imp 4917 4918
all 4919
all 4920
ind 1013
spec 915 5 2033
mp 4917 4923 2033
subst 2122 51 1 4749 4924
intro 4925
intro 4926
gen 4927
gen 4928
mp 4921 4922 4929
= 17 374
imp 4931 89
imp 1146 4932
imp 4933 89
imp 4934 89
all 4935
= 169 1222
imp 4937 89
all 4938
imp 4939 89
imp 4940 286
all 4941
all 4942
s 844
* 4944 5
s 4945
= 736 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 112
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
imp 4959 89
imp 4943 4960
imp 4961 89
imp 4962 89
imp 247 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
= 5 642
imp 4972 89
imp 3082 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4971 4978
spec 984 17 2033
spec 4979 5 4980
mp 4887 4981 2033
= 17 642
imp 4983 89
imp 3082 4984
imp 4985 89
imp 4986 89
all 4987
= 633 4946
imp 4989 89
all 4990
imp 4991 89
+ 4951 127
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 89
imp 4943 5001
imp 5002 89
imp 5003 89
imp 247 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
= 169 1187
imp 5013 89
all 5014
imp 5015 89
imp 5016 286
all 5017
all 5018
s 1022
* 5020 5
s 5021
= 736 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 112
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 5035 89
imp 5019 5036
imp 5037 89
imp 5038 89
imp 247 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
* 634 1
= 5 5048
imp 5049 89
imp 3024 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5047 5055
spec 984 112 2033
spec 5056 5 5057
mp 5012 5058 2033
* 634 17
= 5060 1
= 1 112
mp 4983 2033 2033
intro 5063
intro 5064
mp 4985 2033 5065
intro 5066
dne 5067
refl 17
law 5069
subst 5062 17 642 5068 5070
= 5060 5048
imp 3024 2122
imp 1626 5073
imp 2740 104
imp 1372 5075
all 5076
spec 5077 5 2033
spec 5074 1 5078
= 112 639
imp 5080 89
imp 1660 5081
mp 1660 2033 2033
intro 5083
intro 5084
mp 5082 2033 5085
intro 5086
dne 5087
mp 1660 5079 5088
mp 3082 2033 2033
intro 5090
intro 5091
mp 4985 2033 5092
intro 5093
dne 5094
mp 3082 5089 5095
refl 639
law 5097
subst 5072 5 1 5096 5098
subst 5061 642 17 5071 5099
mp 5080 2033 2033
intro 5101
intro 5102
mp 5082 2033 5103
intro 5104
dne 5105
subst 3121 639 17 5100 5106
mp 3028 2033 5107
intro 5108
gen 5109
mp 4988 5059 5110
intro 5111
dne 5112
mp 37 2033 5113
intro 5114
gen 5115
mp 4936 4982 5116
intro 5117
dne 5118
intro 5119
intro 5120
gen 5121
gen 5122
intro 5123
gen 5124
mp 4893 4930 5125
mp 1014 4863 5126
intro 5127
imp 4936 89
= 112 642
imp 5130 89
imp 3082 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
s 5060
= 7 5137
imp 5138 89
all 5139
imp 5140 89
* 1 5137
+ 5142 5
= 112 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
imp 5150 89
all 5151
= 435 259
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 257 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
all 5162
spec 406 5 2033
spec 5163 1 5164
spec 404 112 5165
= 127 5048
imp 5167 89
imp 3024 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
spec 5171 1 2033
= 127 240
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 238 5179
imp 5180 89
= 583 259
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 257 5186
imp 5187 89
= 583 278
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 276 5193
imp 5194 89
imp 5188 5195
imp 1116 5196
all 5197
all 5198
= 169 1121
imp 5200 89
all 5201
imp 5202 89
+ 1126 17
= 127 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 5199 5212
imp 5213 89
imp 5214 89
imp 5181 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
spec 3080 17 2033
* 51 17
s 5222
= 232 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 51
= 112 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
* 270 127
s 5237
= 269 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 267
= 435 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 818 5251
imp 944 5252
all 5253
all 5254
imp 5255 5151
imp 5256 89
imp 5257 89
imp 5236 5258
imp 5259 89
spec 5218 5 2033
mp 5236 2033 2033
= 736 1222
imp 5263 89
all 5264
imp 5265 89
= 7 455
imp 5267 89
all 5268
imp 5269 89
* 1 455
+ 5271 5
= 583 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
+ 4578 1
s 369
* 5281 435
s 5282
= 5280 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 4577
= 583 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5279 5296
imp 5266 5297
* 270 583
s 5299
= 269 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 267
= 590 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 599 5313
imp 5016 5314
all 5315
spec 5316 5 2033
spec 5298 1 5317
= 2255 1022
imp 5319 89
all 5320
imp 5321 89
= 736 761
imp 5323 89
all 5324
imp 5325 89
= 2369 5
imp 5327 89
all 5328
imp 5329 89
imp 5330 2073
imp 5326 5331
spec 2670 583 2671
spec 5332 844 5333
mp 944 5334 2033
spec 102 583 2033
mp 5322 5335 5336
mp 4758 5318 5337
mp 818 5338 2033
intro 5339
intro 5340
gen 5341
gen 5342
mp 5255 2033 5343
mp 5150 5344 2033
intro 5345
mp 5257 5262 5346
intro 5347
mp 5260 5261 5348
intro 5349
mp 5220 5221 5350
intro 5351
mp 3082 2033 5352
+ 949 1
* 4762 17
s 5355
= 5354 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 948
= 112 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
= 633 5356
imp 5370 89
all 5371
imp 5372 89
+ 5361 127
= 112 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
* 4944 112
s 5382
= 1046 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 435
= 127 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
= 7 5383
imp 5397 89
all 5398
imp 5399 89
+ 5388 5
= 127 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 5408 3121
imp 5396 5409
* 5020 127
s 5411
= 169 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 17
= 435 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 7 5412
imp 5426 89
all 5427
imp 5428 89
+ 5417 5
= 435 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 104
imp 5425 5438
all 5439
= 169 455
imp 5441 89
all 5442
imp 5443 89
+ 5271 17
= 583 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5279 104
imp 5452 5453
all 5454
all 5455
= 590 533
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 531 5461
imp 5462 89
= 590 688
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 687 5468
imp 5469 89
imp 5470 104
imp 5463 5471
all 5472
all 5473
all 5474
spec 701 17 2033
spec 5475 5 5476
spec 5456 632 5477
spec 5440 112 5478
spec 5410 642 5479
mp 5381 5480 2033
= 1046 634
imp 5482 89
all 5483
imp 5484 89
= 2151 844
imp 5486 89
all 5487
imp 5488 89
* 844 112
s 5490
= 7 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 5
= 127 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
+ 1121 1
= 5505 5383
imp 5506 89
all 5507
imp 5508 89
+ 5388 1120
= 127 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
imp 5504 5517
imp 5489 5518
imp 4758 5252
all 5520
spec 5521 127 2033
spec 5519 1 5522
spec 92 632 2033
mp 5485 5523 5524
mp 5150 5525 2033
mp 5369 5481 5526
mp 5130 5353 5527
intro 5528
mp 5133 5174 5529
intro 5530
mp 5173 2033 5531
intro 5532
gen 5533
mp 5152 5166 5534
intro 5535
dne 5536
intro 5537
mp 928 2033 2033
intro 5539
intro 5540
mp 930 2033 5541
intro 5542
dne 5543
mp 928 5538 5544
intro 5545
mp 851 2033 2033
intro 5547
intro 5548
mp 930 2033 5549
intro 5550
dne 5551
mp 851 5546 5552
intro 5553
mp 931 2033 2033
intro 5555
intro 5556
mp 933 2033 5557
intro 5558
dne 5559
mp 931 5554 5560
intro 5561
mp 247 2033 2033
intro 5563
intro 5564
mp 933 2033 5565
intro 5566
dne 5567
mp 247 5562 5568
intro 5569
mp 934 5570 2033
mp 5136 2033 5571
intro 5572
gen 5573
mp 936 2033 5574
intro 5575
dne 5576
mp 5129 2033 5577
intro 5578
gen 5579
mp 939 2033 5580
intro 5581
dne 5582
intro 5583
gen 5584
gen 5585
mp 985 5128 5586
intro 5587
= 5 51
= 17 51
= 633 5223
imp 5591 89
all 5592
imp 5593 89
+ 5228 127
= 112 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
= 7 5223
imp 5603 89
all 5604
imp 5605 89
+ 5228 5
= 112 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
= 112 1
imp 5614 5615
imp 5602 5616
* 51 112
s 5618
= 169 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 17
= 127 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
= 7 5619
imp 5633 89
all 5634
imp 5635 89
+ 5624 5
= 127 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5636 5642
imp 5643 89
imp 5644 104
imp 5632 5645
all 5646
= 583 533
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 531 5652
imp 5653 89
= 583 688
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 687 5659
imp 5660 89
imp 5661 104
imp 5654 5662
all 5663
all 5664
all 5665
spec 701 5 2033
spec 5666 1 5667
spec 699 0 5668
spec 5647 17 5669
spec 5617 51 5670
mp 901 5671 2033
mp 247 5672 2033
intro 5673
mp 901 2033 2033
intro 5675
intro 5676
mp 903 2033 5677
intro 5678
dne 5679
mp 901 5674 5680
intro 5681
mp 289 2033 2033
intro 5683
intro 5684
mp 903 2033 5685
intro 5686
dne 5687
mp 289 5682 5688
intro 5689
mp 904 2033 2033
intro 5691
intro 5692
mp 906 2033 5693
intro 5694
dne 5695
mp 904 5690 5696
intro 5697
mp 906 2033 5565
intro 5699
dne 5700
mp 247 5698 5701
intro 5702
mp 907 5703 2033
mp 5590 2033 5704
intro 5705
gen 5706
mp 909 2033 5707
intro 5708
dne 5709
mp 5589 2033 5710
intro 5711
gen 5712
mp 912 2033 5713
intro 5714
dne 5715
intro 5716
gen 5717
mp 916 5588 5718
intro 5719
imp 940 89
all 5721
imp 5722 89
imp 888 5723
all 5724
imp 913 89
all 5726
imp 5727 89
ind 888
spec 5726 51 2033
mp 301 5730 2033
intro 5731
mp 5728 5729 5732
imp 4789 89
all 5734
imp 5735 89
spec 5734 58 2033
* 634 112
s 5738
+ 5739 1
= 5740 4764
imp 5741 89
all 5742
imp 5743 89
+ 4769 5738
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 4761 5753
imp 5754 89
imp 5755 89
imp 247 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 974 5764
spec 884 5 2033
spec 5765 1 5766
mp 843 5767 2033
mp 882 5737 5768
intro 5769
mp 5736 2033 5770
intro 5771
gen 5772
mp 887 2033 5773
intro 5774
dne 5775
intro 5776
gen 5777
mp 5725 5733 5778
mp 889 5720 5779
intro 5780
* 634 127
s 5782
+ 5783 1
= 5784 4764
imp 5785 89
all 5786
imp 5787 89
+ 4769 5782
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
imp 4761 5797
imp 5798 89
imp 5799 89
imp 247 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
* 844 435
s 5809
+ 5810 1
= 5811 4946
imp 5812 89
all 5813
imp 5814 89
+ 4951 5809
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 5823 89
imp 4943 5824
imp 5825 89
imp 5826 89
imp 247 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
= 7 452
imp 5836 89
all 5837
imp 5838 89
* 1 452
+ 5840 5
= 583 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
imp 5848 266
imp 4940 5849
all 5850
all 5851
imp 5852 89
imp 5823 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 599 266
imp 5016 5861
all 5862
all 5863
imp 5864 89
imp 5035 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
* 369 17
= 794 763
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 760 5879
imp 5880 89
imp 5881 266
imp 754 5882
all 5883
all 5884
imp 5885 89
imp 750 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
all 5894
all 5895
spec 786 5 2033
spec 5896 1 5897
spec 784 369 5898
spec 5873 5874 5899
* 1022 583
s 5901
+ 5902 1
= 5903 5022
imp 5904 89
all 5905
imp 5906 89
+ 5027 5901
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 5019 5916
imp 5917 89
imp 5918 89
imp 247 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
= 169 1321
imp 5928 89
all 5929
imp 5930 89
imp 5931 286
all 5932
all 5933
* 1222 590
s 5935
+ 5936 1
s 1222
* 5938 5
s 5939
= 5937 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 5935
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5934 5954
imp 5955 89
imp 5956 89
imp 247 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 112 240
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 238 5970
imp 5971 89
= 435 278
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 276 5977
imp 5978 89
imp 5159 5979
imp 5016 5980
all 5981
all 5982
= 112 5908
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5907 5988
imp 5989 89
imp 5990 89
imp 5983 5991
imp 5992 89
imp 5993 89
imp 5972 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
spec 5963 5 2033
spec 5997 1 2033
= 232 5619
imp 6002 89
all 6003
imp 6004 89
+ 5624 51
= 127 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
= 302 844
imp 6014 89
all 6015
imp 6016 89
= 302 1022
imp 6018 89
all 6019
imp 6020 89
* 51 127
s 6022
= 7 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 5
= 435 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
imp 6036 5614
imp 6021 6037
spec 5851 0 2033
spec 6038 51 6039
spec 306 435 2033
mp 6017 6040 6041
mp 6013 6042 2033
mp 247 2033 6043
= 5 590
imp 6045 89
* 270 435
s 6047
= 269 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 267
= 583 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
+ 270 1
= 6062 1222
imp 6063 89
all 6064
imp 6065 89
+ 5281 1
= 6067 1187
imp 6068 89
all 6069
imp 6070 89
* 5281 583
s 6072
= 7 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 5
= 590 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
* 5281 127
s 6087
= 7 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 5
= 435 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6086 6101
imp 6071 6102
imp 770 5848
imp 5931 6104
all 6105
spec 6106 6 2033
spec 6103 58 6107
= 6067 6
imp 6109 89
all 6110
imp 6111 89
imp 2073 6112
spec 175 6 2033
spec 6113 590 6114
mp 1116 6115 2033
mp 6066 6108 6116
= 736 794
imp 6118 89
all 6119
imp 6120 89
* 369 583
s 6122
= 7 6123
imp 6124 89
all 6125
imp 6126 89
* 1 6123
+ 6128 5
= 590 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6127 6134
imp 6135 89
= 5280 6073
imp 6137 89
all 6138
imp 6139 89
+ 6078 4577
= 590 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6136 6148
imp 6121 6149
* 270 590
s 6151
= 269 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 267
= 761 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 770 6165
imp 1218 6166
all 6167
spec 6168 5 2033
spec 6150 1 6169
mp 1116 6170 2033
all 6106
= 169 1514
imp 6173 89
all 6174
imp 6175 89
imp 6176 804
all 6177
all 6178
= 736 1187
imp 6180 89
all 6181
imp 6182 89
imp 695 6136
imp 6183 6184
imp 6179 6185
= 169 1085
imp 6187 89
all 6188
imp 6189 89
* 168 794
s 6191
= 7 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 5
= 1036 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
imp 6205 770
imp 6190 6206
all 6207
all 6208
imp 5848 770
imp 5931 6210
imp 6209 6211
all 6212
* 168 1036
s 6214
= 7 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 5
= 1179 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
imp 6228 803
imp 582 6229
all 6230
all 6231
imp 599 803
imp 811 6233
imp 6232 6234
all 6235
all 6236
* 168 1179
s 6238
= 7 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 5
= 1084 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
= 1036 592
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 589 6257
imp 6258 89
imp 6252 6259
imp 582 6260
all 6261
all 6262
= 761 714
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 712 6268
imp 6269 89
imp 6270 6205
imp 811 6271
imp 6263 6272
all 6273
all 6274
all 6275
* 168 1084
s 6277
= 7 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 5
= 1047 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
imp 6291 599
imp 582 6292
all 6293
all 6294
imp 818 6228
imp 811 6296
imp 6295 6297
all 6298
all 6299
all 6300
all 6301
= 1076 796
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 793 6307
imp 6308 89
imp 6309 599
imp 582 6310
all 6311
all 6312
= 1084 592
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 589 6318
imp 6319 89
imp 818 6320
imp 811 6321
imp 6313 6322
all 6323
all 6324
all 6325
all 6326
all 6327
spec 827 435 2033
spec 6328 127 6329
spec 6302 112 6330
spec 6276 17 6331
spec 6237 1022 6332
spec 6213 5 6333
spec 6186 1 6334
mp 6172 6335 2033
mp 4940 6336 2033
mp 266 6337 2033
mp 5848 6171 6338
mp 6061 6117 6339
intro 6340
= 25 761
imp 6342 89
all 6343
imp 6344 89
imp 2122 89
imp 6346 2073
imp 121 6347
spec 210 5 2033
spec 6348 590 6349
= 736 6
imp 6351 89
all 6352
imp 6353 89
imp 6354 121
spec 338 5 2033
spec 6355 590 6356
mp 4940 6357 2033
mp 6345 6350 6358
mp 6046 6359 2033
mp 1116 6341 6360
mp 285 2033 6361
intro 6362
* 6 17
s 6364
+ 6365 1
s 6
* 6367 127
s 6368
= 6366 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 6364
= 435 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
subst 2692 5 590 2033 2776
+ 1189 1
s 1187
* 6385 127
s 6386
= 6384 6387
imp 6388 89
all 6389
imp 6390 89
* 1 6387
+ 6392 1188
= 435 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6391 6398
imp 6399 89
* 1222 112
s 6401
= 7 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 5
= 127 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
= 1023 6402
imp 6416 89
all 6417
imp 6418 89
+ 6407 590
= 127 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6419 6425
imp 6426 89
* 1187 127
s 6428
= 2249 6429
imp 6430 89
all 6431
imp 6432 89
* 1 6429
+ 6434 761
= 435 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6433 6440
imp 6441 89
= 7 6429
imp 6443 89
all 6444
imp 6445 89
+ 6434 5
= 435 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6446 6452
imp 6453 89
imp 6454 4362
imp 6442 6455
* 1321 435
s 6457
= 169 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 17
= 583 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
= 7 6458
imp 6472 89
all 6473
imp 6474 89
+ 6463 5
= 583 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 104
imp 6471 6484
all 6485
= 169 6123
imp 6487 89
all 6488
imp 6489 89
+ 6128 17
= 590 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6136 104
imp 6498 6499
all 6500
all 6501
= 761 533
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 531 6507
imp 6508 89
= 761 688
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 687 6514
imp 6515 89
imp 6516 104
imp 6509 6517
all 6518
all 6519
all 6520
spec 701 112 2033
spec 6521 17 6522
spec 6502 590 6523
spec 6486 583 6524
spec 6456 1 6525
* 1222 435
s 6527
= 1023 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 590
= 583 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
= 2249 1222
imp 6542 89
all 6543
imp 6544 89
= 2363 1187
imp 6546 89
all 6547
imp 6548 89
* 1187 583
s 6550
= 7 6551
imp 6552 89
all 6553
imp 6554 89
* 1 6551
+ 6556 5
= 590 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6555 6562
imp 6563 89
imp 6564 6454
imp 6549 6565
spec 6106 590 2033
spec 6566 583 6567
spec 92 1022 2033
mp 6545 6568 6569
mp 6541 6570 2033
mp 6427 6526 6571
= 169 496
imp 6573 89
all 6574
imp 6575 89
* 1 496
+ 6577 17
= 435 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
subst 6585 5 590 2033 2033
mp 6415 6572 6586
subst 6400 583 1 6587 2033
subst 6382 590 5 6383 6588
mp 285 2033 6589
intro 6590
mp 6046 6363 6591
intro 6592
dne 6593
intro 6594
intro 6595
gen 6596
gen 6597
mp 4943 2033 6598
mp 5823 6599 2033
intro 6600
mp 5826 6044 6601
intro 6602
mp 5829 6001 6603
intro 6604
mp 5999 6000 6605
intro 6606
intro 6607
mp 5852 2033 2033
intro 6609
intro 6610
mp 5854 2033 6611
intro 6612
dne 6613
mp 5852 6608 6614
intro 6615
mp 5823 2033 2033
intro 6617
intro 6618
mp 5854 2033 6619
intro 6620
dne 6621
mp 5823 6616 6622
intro 6623
mp 5855 6624 2033
mp 5965 2033 6625
intro 6626
gen 6627
mp 5857 2033 6628
intro 6629
dne 6630
mp 5927 2033 6631
intro 6632
gen 6633
mp 5860 5900 6634
intro 6635
dne 6636
intro 6637
mp 750 2033 2033
intro 6639
intro 6640
mp 833 2033 6641
intro 6642
dne 6643
mp 750 6638 6644
intro 6645
mp 831 2033 2033
intro 6647
intro 6648
mp 833 2033 6649
intro 6650
dne 6651
mp 831 6646 6652
intro 6653
mp 834 2033 2033
intro 6655
intro 6656
mp 836 2033 6657
intro 6658
dne 6659
mp 834 6654 6660
intro 6661
mp 836 2033 5565
intro 6663
dne 6664
mp 247 6662 6665
intro 6666
mp 837 6667 2033
mp 5835 2033 6668
intro 6669
gen 6670
mp 839 2033 6671
intro 6672
dne 6673
mp 5808 2033 6674
intro 6675
gen 6676
mp 842 2033 6677
intro 6678
dne 6679
intro 6680
gen 6681
gen 6682
mp 885 5781 6683
intro 6684
* 369 590
s 6686
= 7 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 5
= 761 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
imp 6700 89
all 6701
imp 803 89
all 6703
imp 6704 89
= 1036 259
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 257 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
all 6715
spec 406 583 2033
spec 6716 435 6717
spec 6705 5 6718
= 169 6687
imp 6720 89
all 6721
imp 6722 89
+ 6692 17
= 761 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
* 632 761
s 6732
= 7 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 5
= 794 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
* 632 583
s 6747
= 169 6748
imp 6749 89
all 6750
imp 6751 89
* 1 6748
+ 6753 17
= 590 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
= 7 6748
imp 6762 89
all 6763
imp 6764 89
+ 6753 5
= 590 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6773 104
imp 6761 6774
* 634 590
s 6776
= 169 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 17
= 761 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
= 7 6777
imp 6791 89
all 6792
imp 6793 89
+ 6782 5
= 761 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 104
imp 6790 6803
all 6804
* 369 761
s 6806
= 169 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 17
= 794 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
= 7 6807
imp 6821 89
all 6822
imp 6823 89
+ 6812 5
= 794 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
imp 6832 104
imp 6820 6833
all 6834
all 6835
= 1036 533
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 531 6841
imp 6842 89
= 1036 688
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 687 6848
imp 6849 89
imp 6850 104
imp 6843 6851
all 6852
all 6853
all 6854
spec 701 435 2033
spec 6855 127 6856
spec 6836 17 6857
spec 6805 1 6858
spec 6775 5 6859
= 736 127
imp 6861 89
all 6862
imp 6863 89
= 633 435
imp 6865 89
all 6866
imp 6867 89
imp 6746 6773
imp 6868 6869
imp 754 6206
all 6871
spec 6872 17 2033
spec 6870 1 6873
mp 6864 6874 2033
mp 6700 6875 2033
mp 5279 6860 6876
mp 5452 6877 2033
subst 6746 1 5 6878 2033
mp 6731 2033 6879
intro 6880
gen 6881
mp 6702 6719 6882
intro 6883
dne 6884
intro 6885
intro 6886
intro 6887
gen 6888
gen 6889
gen 6890
gen 6891
gen 6892
gen 6893
gen 6894
mp 828 6685 6895
intro 6896
imp 434 354
imp 315 6898
all 6899
+ 435 17
+ 6901 1
= 6902 5
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
imp 6909 89
imp 315 6910
imp 6911 89
imp 6912 89
all 6913
+ 1312 1
= 6915 5
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 357 6920
imp 6921 89
imp 6922 89
imp 315 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
spec 367 113 2033
spec 6928 5 6929
imp 803 266
imp 944 6931
all 6932
all 6933
imp 6934 89
imp 997 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 770 721
imp 754 6944
all 6945
all 6946
imp 6947 89
all 6948
= 2157 5
imp 6950 89
all 6951
imp 6952 89
imp 2607 354
imp 315 6954
all 6955
= 1030 5
imp 6957 89
all 6958
imp 6959 89
imp 803 721
imp 944 6961
all 6962
all 6963
imp 6964 89
all 6965
imp 6966 89
imp 6960 6967
imp 6956 6968
imp 315 6969
= 2255 5
imp 6971 89
all 6972
imp 6973 89
imp 6205 721
imp 582 6975
all 6976
all 6977
imp 6978 89
all 6979
imp 6980 89
imp 6974 6981
imp 357 6982
imp 315 6983
all 6984
= 1179 592
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 589 6990
imp 6991 89
imp 6992 721
imp 582 6993
all 6994
all 6995
imp 6996 89
all 6997
imp 6998 89
imp 5330 6999
imp 357 7000
imp 315 7001
all 7002
all 7003
spec 734 127 2033
spec 7004 112 7005
spec 6985 17 7006
spec 6970 1 7007
mp 315 7008 2033
mp 6900 7009 2033
= 2157 6901
imp 7011 89
all 7012
imp 7013 89
= 1030 1312
imp 7015 89
all 7016
imp 7017 89
imp 6919 6960
imp 7018 7019
= 2255 17
imp 7021 89
all 7022
imp 7023 89
imp 108 6974
imp 7024 7025
all 7026
+ 127 5
spec 125 127 2033
spec 7027 7028 7029
spec 7020 1 7030
= 7028 7028
spec 7012 5 2033
refl 7028
law 7034
mp 7032 7033 7035
intro 7036
mp 7014 7031 7037
mp 6906 7038 2033
mp 6953 7010 7039
= 1046 1121
imp 7041 89
all 7042
imp 7043 89
+ 1126 435
= 17 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7044 7050
imp 7051 89
imp 6205 266
imp 1116 7053
all 7054
all 7055
imp 7056 89
imp 7052 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
= 633 5739
imp 7066 89
all 7067
imp 7068 89
* 1 5739
+ 7070 127
= 5 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 127 5841
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 5839 7083
imp 7084 89
= 112 5841
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 5839 7090
imp 7091 89
imp 7085 7092
imp 944 7093
all 7094
all 7095
imp 7096 89
imp 7078 7097
imp 7098 89
imp 7099 89
all 7100
imp 2607 487
imp 315 7102
all 7103
= 8 583
imp 7105 89
all 7106
imp 7107 89
imp 7108 568
imp 315 7109
all 7110
* 844 127
s 7112
= 169 7113
imp 7114 89
all 7115
imp 7116 89
* 1 7113
+ 7118 17
= 5 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7117 7124
imp 7125 89
= 435 592
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 589 7131
imp 7132 89
imp 7133 606
imp 1116 7134
all 7135
all 7136
imp 7137 89
imp 7126 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 350 7143
imp 7111 7144
imp 564 7145
imp 350 439
imp 315 7147
all 7148
= 5 5445
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 5444 7154
imp 7155 89
= 583 763
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 760 7161
imp 7162 89
= 112 763
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 760 7168
imp 7169 89
imp 7163 7170
imp 582 7171
all 7172
all 7173
imp 7174 89
imp 7156 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 434 7180
imp 7149 7181
imp 430 7182
all 7183
spec 622 1 2033
spec 621 5 7185
spec 7184 112 7186
spec 7146 17 7187
mp 311 7188 2033
mp 7104 7189 2033
= 6915 17
imp 7191 89
all 7192
imp 7193 89
= 113 1312
imp 7195 89
all 7196
imp 7197 89
= 128 3232
imp 7199 89
all 7200
imp 7201 89
+ 3232 1
= 7203 5
imp 7204 89
all 7205
imp 7206 89
imp 7207 706
imp 7202 7208
= 2157 17
imp 7210 89
all 7211
imp 7212 89
imp 108 6953
imp 7213 7214
all 7215
spec 125 17 2033
spec 7216 6901 7217
spec 7209 5 7218
+ 17 435
= 7220 6901
spec 7196 435 2033
+ 1 112
= 113 7223
spec 15 17 2033
spec 7224 435 7225
mp 7221 7222 7226
intro 7227
mp 7198 7219 7228
mp 7194 7229 2033
mp 117 7190 7230
= 2151 1635
imp 7232 89
all 7233
imp 7234 89
+ 1640 583
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 6228 266
imp 1630 7244
all 7245
all 7246
imp 7247 89
imp 7243 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
spec 7254 1 2033
imp 803 7092
imp 944 7258
all 7259
all 7260
imp 7261 89
imp 7078 7262
imp 7263 89
spec 7060 17 2033
mp 7078 2033 2033
= 435 6129
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 6127 7271
imp 7272 89
= 127 6129
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 6127 7278
imp 7279 89
imp 7273 7280
imp 5326 7281
= 435 763
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 760 7287
imp 7288 89
imp 7163 7289
imp 1630 7290
all 7291
spec 7292 5 2033
spec 7282 1 7293
mp 944 7294 2033
* 369 794
s 7296
= 7 7297
imp 7298 89
all 7299
imp 7300 89
* 1 7297
+ 7302 5
= 1036 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
imp 7310 7273
imp 5326 7311
imp 6228 7163
imp 1630 7313
all 7314
spec 7315 5 2033
spec 7312 1 7316
mp 944 7317 2033
mp 803 7318 2033
mp 7085 7295 7319
intro 7320
intro 7321
gen 7322
gen 7323
mp 7261 7266 7324
intro 7325
mp 7264 7265 7326
intro 7327
mp 7062 7257 7328
intro 7329
intro 7330
mp 7096 2033 2033
intro 7332
intro 7333
mp 7098 2033 7334
intro 7335
dne 7336
mp 7096 7331 7337
intro 7338
intro 7266
intro 7340
mp 7098 2033 7341
intro 7342
dne 7343
mp 7078 7339 7344
intro 7345
mp 7099 7346 2033
mp 7256 2033 7347
intro 7348
gen 7349
mp 7101 7231 7350
intro 7351
dne 7352
mp 7065 2033 7353
intro 7354
gen 7355
mp 6949 7040 7356
intro 7357
dne 7358
intro 7359
mp 6906 2033 2033
intro 7361
intro 7362
mp 6908 2033 7363
intro 7364
dne 7365
mp 6906 7360 7366
intro 7367
mp 6900 2033 2033
intro 7369
intro 7370
mp 6908 2033 7371
intro 7372
dne 7373
mp 6900 7368 7374
intro 7375
mp 6909 2033 2033
intro 7377
intro 7378
mp 6911 2033 7379
intro 7380
dne 7381
mp 6909 7376 7382
intro 7383
mp 315 2033 2033
intro 7385
intro 7386
mp 6911 2033 7387
intro 7388
dne 7389
mp 315 7384 7390
intro 7391
mp 6912 7392 2033
mp 6943 2033 7393
intro 7394
gen 7395
mp 6914 6930 7396
intro 7397
dne 7398
gen 7399
gen 7400
gen 7401
gen 7402
mp 787 6897 7403
intro 7404
= 169 127
imp 7406 89
all 7407
imp 7408 89
imp 770 7092
imp 7409 7410
all 7411
all 7412
imp 7413 89
all 7414
imp 7415 89
imp 350 7416
all 7417
= 25 17
imp 7419 89
all 7420
imp 7421 89
spec 7417 5 2033
spec 92 5 2033
mp 7422 7423 7424
intro 7425
= 169 632
imp 7427 89
all 7428
imp 7429 89
imp 7430 7410
all 7431
all 7432
imp 7433 89
all 7434
imp 7435 89
imp 494 7436
imp 7417 7437
all 7438
= 2 17
imp 7440 89
all 7441
imp 7442 89
imp 251 722
all 7444
all 7445
imp 7446 89
all 7447
imp 7448 89
imp 7443 7449
ind 7417
= 0 259
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 257 7456
imp 7457 89
imp 5848 7458
imp 251 7459
all 7460
all 7461
spec 7447 0 2033
= 736 0
imp 7464 89
all 7465
imp 7466 89
imp 97 2073
imp 7467 7468
spec 2670 0 2671
spec 7469 5 7470
mp 251 7471 2033
spec 97 5 2033
mp 7443 7472 7473
mp 2656 2657 7474
intro 7475
dne 7476
intro 7477
intro 7478
gen 7479
gen 7480
mp 7462 7463 7481
intro 7482
intro 7483
mp 7450 7451 7484
mp 350 2033 2033
= 169 634
imp 7487 89
all 7488
imp 7489 89
imp 803 606
imp 7490 7491
all 7492
all 7493
imp 7494 89
all 7495
imp 7496 89
imp 6136 89
all 7498
imp 770 89
all 7500
imp 7501 89
= 794 259
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 257 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
all 7512
spec 406 435 2033
spec 7513 127 7514
spec 7502 5 7515
imp 6205 7170
imp 848 7517
all 7518
all 7519
imp 7520 89
all 7521
imp 7522 89
* 632 435
s 7524
= 169 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 17
= 5 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
imp 7289 7170
imp 754 7539
all 7540
all 7541
imp 7542 89
imp 7538 7543
imp 7544 89
imp 7545 89
all 7546
= 302 435
imp 7548 89
all 7549
imp 7550 89
= 59 583
imp 7552 89
all 7553
imp 7554 89
imp 2607 7555
imp 315 7556
all 7557
* 634 583
s 7559
= 169 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 17
= 5 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
= 583 796
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 793 7578
imp 7579 89
= 112 796
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 793 7585
imp 7586 89
imp 7580 7587
imp 944 7588
all 7589
all 7590
imp 7591 89
imp 7573 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 2607 7597
imp 7558 7598
imp 7551 7599
= 302 583
imp 7601 89
all 7602
imp 7603 89
= 59 590
imp 7605 89
all 7606
imp 7607 89
imp 350 7608
imp 315 7609
all 7610
= 5 6724
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 6723 7616
imp 7617 89
= 590 6198
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 6196 7623
imp 7624 89
= 112 6198
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 6196 7630
imp 7631 89
imp 7625 7632
imp 582 7633
all 7634
all 7635
imp 7636 89
imp 7618 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7108 7642
imp 7611 7643
imp 7604 7644
all 7645
= 761 592
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 589 7651
imp 7652 89
imp 7653 606
imp 582 7654
all 7655
all 7656
imp 7657 89
imp 578 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 350 7663
imp 571 7664
imp 564 7665
all 7666
all 7667
spec 622 5 2033
spec 7668 112 7669
spec 7646 17 7670
spec 7600 1 7671
mp 430 7672 2033
= 8 590
imp 7674 89
all 7675
imp 7676 89
imp 7677 7555
imp 315 7678
spec 7679 1 2033
mp 315 7680 2033
= 128 583
imp 7682 89
all 7683
imp 7684 89
= 25 435
imp 7686 89
all 7687
imp 7688 89
imp 6953 108
imp 7689 7690
spec 125 1 2033
spec 124 112 7692
spec 7691 435 7693
mp 434 7694 2033
mp 7685 7695 2033
mp 7108 7681 7696
intro 7697
intro 7698
gen 7699
mp 442 7673 7700
= 2255 127
imp 7702 89
all 7703
imp 7704 89
imp 5330 108
imp 6345 7706
spec 124 583 7692
spec 7707 112 7708
* 632 590
s 7710
= 7 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 5
= 761 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
= 8 761
imp 7725 89
all 7726
imp 7727 89
imp 7724 7728
= 8 794
imp 7730 89
all 7731
imp 7732 89
imp 803 7733
all 7734
= 8 1036
imp 7736 89
all 7737
imp 7738 89
imp 6712 7739
all 7740
all 7741
spec 627 583 2033
spec 7742 435 7743
spec 7735 17 7744
spec 7729 1 7745
mp 6136 7746 2033
mp 7677 7709 7747
mp 7705 7748 2033
mp 434 7701 7749
imp 6228 7587
imp 4758 7751
all 7752
all 7753
imp 7754 89
all 7755
imp 7756 89
spec 7755 1 2033
= 5 435
imp 7759 89
= 736 590
imp 7761 89
all 7762
imp 7763 89
= 583 6825
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 6824 7769
imp 7770 89
= 127 6825
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 6824 7776
imp 7777 89
imp 7771 7778
imp 7764 7779
= 435 6198
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 6196 7785
imp 7786 89
imp 7625 7787
imp 1116 7788
all 7789
spec 7790 5 2033
spec 7780 1 7791
mp 754 7792 2033
* 369 1036
s 7794
= 7 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 5
= 1179 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
imp 7808 7771
imp 7764 7809
imp 6252 7625
imp 1116 7811
all 7812
spec 7813 5 2033
spec 7810 1 7814
mp 754 7815 2033
mp 6205 7816 2033
mp 7289 7793 7817
intro 7818
spec 6348 435 6349
spec 6355 435 6356
mp 848 7821 2033
mp 4206 7820 7822
mp 7760 7823 2033
mp 754 7819 7824
mp 7170 2033 7825
intro 7826
* 6 761
s 7828
= 169 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 17
= 127 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
subst 2692 5 435 2033 2776
* 844 794
s 7844
= 7 7845
imp 7846 89
all 7847
imp 7848 89
* 1 7845
+ 7850 5
= 1036 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
* 1022 761
s 7859
= 7 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 5
= 127 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
= 633 7845
imp 7874 89
all 7875
imp 7876 89
+ 7850 127
= 1036 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
* 1022 1036
s 7886
= 1046 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 435
= 1179 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
= 7 7887
imp 7901 89
all 7902
imp 7903 89
+ 7892 5
= 1179 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 3121
imp 7900 7913
* 1222 1179
s 7915
= 169 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 17
= 1084 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
= 7 7916
imp 7930 89
all 7931
imp 7932 89
+ 7921 5
= 1084 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7933 7939
imp 7940 89
imp 7941 104
imp 7929 7942
all 7943
* 369 1084
s 7945
= 169 7946
imp 7947 89
all 7948
imp 7949 89
* 1 7946
+ 7951 17
= 1047 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7950 7957
imp 7958 89
= 7 7946
imp 7960 89
all 7961
imp 7962 89
+ 7951 5
= 1047 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7963 7969
imp 7970 89
imp 7971 104
imp 7959 7972
all 7973
all 7974
= 1076 533
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 531 7980
imp 7981 89
= 1076 688
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 687 7987
imp 7988 89
imp 7989 104
imp 7982 7990
all 7991
all 7992
all 7993
spec 701 794 2033
spec 7994 761 7995
spec 7975 435 7996
spec 7944 112 7997
spec 7914 1 7998
mp 7885 7999 2033
mp 7858 8000 2033
subst 7873 112 1 8001 2033
intro 8002
* 6 1036
s 8004
= 169 8005
imp 8006 89
all 8007
imp 8008 89
* 1 8005
+ 8010 17
= 1179 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
subst 4403 435 5 7843 4464
subst 8018 5 435 8019 2033
mp 7858 8003 8020
subst 7842 435 5 7843 8021
mp 7170 2033 8022
intro 8023
mp 7760 7827 8024
intro 8025
dne 8026
intro 8027
intro 8028
gen 8029
gen 8030
mp 7520 7758 8031
intro 8032
intro 8033
mp 7542 2033 2033
intro 8035
intro 8036
mp 7544 2033 8037
intro 8038
dne 8039
mp 7542 8034 8040
intro 8041
mp 7538 2033 2033
intro 8043
intro 8044
mp 7544 2033 8045
intro 8046
dne 8047
mp 7538 8042 8048
intro 8049
mp 7545 8050 2033
mp 7757 2033 8051
intro 8052
gen 8053
mp 7547 7750 8054
intro 8055
dne 8056
mp 7523 2033 8057
intro 8058
gen 8059
mp 7499 7516 8060
intro 8061
dne 8062
mp 7497 2033 8063
intro 8064
gen 8065
mp 7415 7486 8066
intro 8067
dne 8068
intro 8069
= 25 168
imp 8071 89
all 8072
imp 8073 89
imp 186 108
imp 8074 8075
spec 124 193 7692
spec 8076 17 8077
spec 102 1 2033
mp 102 8078 8079
mp 494 8080 2033
mp 350 8070 8081
intro 8082
intro 8083
gen 8084
mp 7439 7485 8085
mp 7418 7426 8086
intro 8087
intro 8088
intro 8089
gen 8090
gen 8091
gen 8092
gen 8093
mp 735 7405 8094
intro 8095
+ 541 5
= 8097 435
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 687 8102
imp 8103 89
+ 541 17
= 8105 435
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 531 8110
imp 8111 89
= 736 7525
imp 8113 89
all 8114
imp 8115 89
* 7525 1
+ 8117 112
= 8118 583
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8116 8123
imp 8124 89
= 7 7525
imp 8126 89
all 8127
imp 8128 89
+ 8117 5
= 8130 583
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 8137 2122
imp 8125 8138
* 7560 1
+ 8140 17
= 8141 590
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 7564 8146
imp 8147 89
= 7 7560
imp 8149 89
all 8150
imp 8151 89
+ 8140 5
= 8153 590
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8152 8158
imp 8159 89
imp 8160 104
imp 8148 8161
all 8162
= 658 761
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 657 8168
imp 8169 89
= 375 761
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 373 8175
imp 8176 89
imp 8177 104
imp 8170 8178
all 8179
all 8180
spec 677 127 2033
spec 8181 252 8182
spec 8163 5 8183
spec 8139 1 8184
+ 7530 5
= 583 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8129 8191
imp 8192 89
imp 8193 8137
* 585 1
+ 8195 5
= 8196 590
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 589 8201
imp 8202 89
imp 599 8203
all 8204
= 761 259
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 257 8210
imp 8211 89
= 389 761
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 257 8217
imp 8218 89
imp 8212 8219
all 8220
all 8221
spec 682 127 2033
spec 8222 112 8223
spec 8205 17 8224
spec 8194 5 8225
mp 540 8226 2033
mp 8112 8185 8227
spec 8194 1 8225
mp 695 8229 2033
mp 8104 8228 8230
intro 8231
intro 8232
gen 8233
gen 8234
gen 8235
gen 8236
gen 8237
mp 702 8096 8238
intro 8239
mp 257 2033 2033
intro 8241
intro 8242
mp 265 2033 8243
intro 8244
dne 8245
mp 257 2033 8246
mp 263 2033 2033
intro 8248
intro 8249
mp 265 2033 8250
intro 8251
dne 8252
spec 8107 1 2033
* 499 5
+ 8255 17
= 8256 1
subst 4468 127 259 2033 4631
= 8256 42
= 541 532
spec 66 253 2033
spec 8260 1 8261
refl 389
law 8263
subst 8259 388 258 8262 8264
subst 8257 259 127 8258 8265
mp 390 8254 8266
intro 8267
mp 8109 2033 8268
intro 8269
gen 8270
mp 262 8253 8271
intro 8272
dne 8273
mp 393 8247 8274
intro 8275
intro 8276
gen 8277
gen 8278
gen 8279
gen 8280
mp 683 8240 8281
intro 8282
imp 644 89
all 8284
+ 639 17
= 640 8286
= 4606 7223
imp 8288 3029
spec 4615 17 4616
spec 8289 639 8290
+ 5060 127
= 8292 1
+ 5048 112
+ 5060 112
= 8294 8295
imp 350 2122
imp 121 8297
spec 214 5 2033
spec 8298 1 8299
= 736 634
imp 8301 89
all 8302
imp 8303 89
= 633 844
imp 8305 89
all 8306
imp 8307 89
+ 948 112
= 8309 583
+ 5048 127
= 8311 583
imp 8312 204
imp 8310 8313
imp 8308 8314
= 1046 1022
imp 8316 89
all 8317
imp 8318 89
+ 1120 127
= 8320 590
* 844 1
+ 8322 435
= 8323 590
imp 8324 204
imp 8321 8325
imp 8319 8326
all 8327
= 2151 1222
imp 8329 89
all 8330
imp 8331 89
+ 1634 435
= 8333 761
* 1022 1
+ 8335 17
= 8336 761
imp 8337 204
imp 8334 8338
imp 8332 8339
all 8340
all 8341
= 633 1187
imp 8343 89
all 8344
imp 8345 89
+ 1223 112
= 8347 794
* 1222 1
+ 8349 17
= 8350 794
imp 8351 204
imp 8348 8352
imp 8346 8353
all 8354
all 8355
all 8356
= 640 1036
= 643 1036
imp 8359 204
imp 8358 8360
imp 638 8361
all 8362
all 8363
all 8364
all 8365
spec 652 435 2033
spec 8366 127 8367
spec 8357 17 8368
spec 8342 112 8369
spec 8328 1 8370
spec 8315 5 8371
mp 8304 8372 2033
mp 644 8373 2033
mp 641 8374 2033
mp 108 8300 8375
= 1046 844
imp 8377 89
all 8378
imp 8379 89
= 8292 583
= 8294 583
imp 8382 350
imp 8381 8383
imp 8380 8384
= 2151 1022
imp 8386 89
all 8387
imp 8388 89
+ 1120 435
= 8390 590
+ 8322 127
= 8392 590
imp 8393 204
imp 8391 8394
imp 8389 8395
all 8396
= 1023 1222
imp 8398 89
all 8399
imp 8400 89
+ 1634 583
= 8402 761
imp 8403 8338
imp 8401 8404
all 8405
all 8406
spec 8357 112 8368
spec 8407 17 8408
spec 8397 5 8409
spec 8385 1 8410
mp 638 8411 2033
mp 641 8412 2033
mp 644 8413 2033
mp 204 8376 8414
subst 2692 5 1 8415 2776
subst 2780 1 5 8416 2932
refl 8286
law 8418
subst 8296 5 1 8417 8419
= 1 8309
refl 643
law 8422
subst 8421 643 435 2033 8423
subst 4452 643 8286 8420 8424
subst 8293 435 8286 8425 2033
mp 8287 8291 8426
mp 3028 2033 8427
intro 8428
gen 8429
mp 8285 2033 8430
intro 8431
dne 8432
mp 37 2033 8433
intro 8434
gen 8435
mp 661 2033 8436
intro 8437
dne 8438
intro 8439
mp 669 2033 2033
intro 8441
intro 8442
mp 671 2033 8443
intro 8444
dne 8445
mp 669 8440 8446
intro 8447
mp 373 2033 2033
intro 8449
intro 8450
mp 671 2033 8451
intro 8452
dne 8453
mp 373 8448 8454
intro 8455
mp 672 8456 2033
intro 8457
mp 662 2033 2033
intro 8459
intro 8460
mp 664 2033 8461
intro 8462
dne 8463
mp 662 8458 8464
intro 8465
mp 657 2033 2033
intro 8467
intro 8468
mp 664 2033 8469
intro 8470
dne 8471
mp 657 8466 8472
intro 8473
mp 665 8474 2033
intro 8475
intro 8476
gen 8477
gen 8478
gen 8479
gen 8480
mp 678 8283 8481
intro 8482
s 8292
+ 8484 1
= 8485 8292
imp 8486 89
all 8487
imp 8488 89
spec 181 640 2033
+ 8309 1
= 8491 8292
imp 8492 89
all 8493
imp 8494 89
= 8485 8309
imp 8496 89
all 8497
imp 8498 89
+ 5490 435
s 8500
+ 8501 1
* 844 17
+ 8503 127
= 8502 8504
imp 8505 89
all 8506
imp 8507 89
+ 8504 1
= 8509 5
imp 8510 89
all 8511
imp 8512 89
= 8502 5
imp 8514 89
all 8515
imp 8516 89
imp 8513 8517
imp 8508 8518
* 1022 127
+ 8520 583
s 8521
+ 8522 1
= 8523 17
imp 8524 89
all 8525
imp 8526 89
= 8523 5
imp 8528 89
all 8529
imp 8530 89
imp 108 8531
imp 8527 8532
all 8533
s 640
spec 125 8535 2033
spec 8534 643 8536
spec 8519 640 8537
+ 5060 634
+ 8539 1
= 8540 8309
imp 8541 89
all 8542
imp 8543 89
= 8485 8539
imp 8545 89
all 8546
imp 8547 89
+ 5490 844
= 8502 8549
imp 8550 89
all 8551
imp 8552 89
+ 8549 1
= 8554 5
imp 8555 89
all 8556
imp 8557 89
imp 8558 8517
imp 8553 8559
+ 639 632
spec 8534 8561 8536
spec 8560 643 8562
+ 5060 632
+ 8564 1
= 8565 8539
imp 8566 89
all 8567
imp 8568 89
= 8485 8564
imp 8570 89
all 8571
imp 8572 89
+ 5490 634
= 8502 8574
imp 8575 89
all 8576
imp 8577 89
+ 8574 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
imp 8583 8517
imp 8578 8584
+ 639 369
spec 8534 8586 8536
spec 8585 8561 8587
= 8535 8586
= 8484 1
imp 8590 8517
spec 110 8535 2033
spec 8591 8586 8592
= 1 8564
addS 639 112
law 8595
refl 8586
law 8597
subst 8594 8586 8535 8596 8598
mp 8589 8593 8599
mp 8573 8588 8600
+ 5060 1
= 8602 5060
imp 8603 89
all 8604
imp 8605 89
+ 5490 1
= 8607 5490
imp 8608 89
all 8609
imp 8610 89
+ 5490 5
= 8579 8612
imp 8613 89
all 8614
imp 8615 89
imp 2602 8616
imp 8611 8617
+ 8520 1
= 8619 8520
imp 8620 89
all 8621
imp 8622 89
+ 8520 17
+ 8624 1
+ 8520 5
= 8625 8626
imp 8627 89
all 8628
imp 8629 89
imp 108 8630
imp 8623 8631
all 8632
+ 6527 1
= 8634 112
imp 8635 89
all 8636
imp 8637 89
+ 6527 17
+ 8639 1
= 8640 135
imp 8641 89
all 8642
imp 8643 89
imp 108 8644
imp 8638 8645
all 8646
all 8647
spec 144 639 2033
spec 8648 639 8649
spec 8633 369 8650
spec 8618 632 8651
spec 92 639 2033
mp 8606 8652 8653
mp 638 8654 2033
mp 8569 8601 8655
mp 8548 8563 8656
+ 948 1
= 8658 8309
imp 8659 89
all 8660
imp 8661 89
= 8540 948
imp 8663 89
all 8664
imp 8665 89
= 8554 8503
imp 8667 89
all 8668
imp 8669 89
+ 8503 1
= 8671 5
imp 8672 89
all 8673
imp 8674 89
imp 8675 8558
imp 8670 8676
+ 8520 1022
+ 8678 1
= 8679 17
imp 8680 89
all 8681
imp 8682 89
= 8679 5
imp 8684 89
all 8685
imp 8686 89
imp 108 8687
imp 8683 8688
all 8689
spec 125 8561 2033
spec 8690 642 8691
spec 8677 643 8692
* 634 168
+ 8694 1
= 8695 948
imp 8696 89
all 8697
imp 8698 89
= 8540 8694
imp 8700 89
all 8701
imp 8702 89
* 844 369
= 8554 8704
imp 8705 89
all 8706
imp 8707 89
+ 8704 1
= 8709 5
imp 8710 89
all 8711
imp 8712 89
imp 8713 8558
imp 8708 8714
* 632 6
spec 8690 8716 8691
spec 8715 642 8717
= 8561 8716
= 8539 1
imp 8720 8558
spec 110 8561 2033
spec 8721 8716 8722
= 1 8694
mulS 632 5
law 8725
refl 8716
law 8727
subst 8724 8716 8561 8726 8728
mp 8719 8723 8729
mp 8703 8718 8730
= 8709 1120
imp 8732 89
all 8733
imp 8734 89
imp 2073 8735
imp 5489 8736
= 1023 1022
imp 8738 89
all 8739
imp 8740 89
* 1022 17
+ 8742 1
= 8743 1634
imp 8744 89
all 8745
imp 8746 89
imp 108 8747
imp 8741 8748
all 8749
= 2249 112
imp 8751 89
all 8752
imp 8753 89
* 1222 17
+ 8755 1
= 8756 148
imp 8757 89
all 8758
imp 8759 89
imp 108 8760
imp 8754 8761
all 8762
all 8763
spec 157 632 2033
spec 8764 632 8765
spec 8750 6 8766
spec 8737 1 8767
mp 5485 8768 5524
mp 186 8769 2033
mp 8699 8731 8770
mp 8666 8693 8771
= 643 643
spec 8660 17 2033
mp 8773 8774 8423
intro 8775
mp 8662 8772 8776
mp 8544 8657 8777
mp 8499 8538 8778
= 643 640
= 8309 1
imp 8781 8513
spec 110 643 2033
spec 8782 640 8783
= 1 8292
refl 640
law 8786
subst 8785 640 435 2033 8787
subst 8781 435 640 8788 2033
mp 8780 8784 8789
mp 8495 8779 8790
mp 8489 8490 8791
intro 8792
mp 186 8793 4855
intro 8794
dne 8795
intro 8796
intro 8797
intro 8798
gen 8799
gen 8800
gen 8801
gen 8802
gen 8803
gen 8804
mp 653 8483 8805
intro 8806
imp 2780 89
spec 210 1 2033
spec 209 5 8809
imp 358 350
spec 206 5 2033
spec 8811 1 8812
mp 200 8813 2033
mp 204 8810 8814
imp 2122 121
spec 110 5 2033
spec 8816 1 8817
subst 2780 1 5 2033 2932
mp 104 8818 8819
mp 108 2033 8820
intro 8821
mp 8808 8815 8822
intro 8823
gen 8824
gen 8825
mp 631 8807 8826
intro 8827
+ 5 258
= 8829 127
spec 7687 258 2033
* 5 499
+ 17 8832
= 8833 1
spec 2087 258 2088
subst 8834 259 127 8258 8835
mp 8830 8831 8836
intro 8837
mp 7689 2033 8838
intro 8839
gen 8840
mp 262 8253 8841
intro 8842
dne 8843
intro 8844
gen 8845
gen 8846
gen 8847
gen 8848
mp 628 8828 8849
intro 8850
= 7 127
imp 8852 89
all 8853
imp 8854 89
* 6 435
s 8856
* 8857 1
* 7525 17
s 8859
= 8858 8860
imp 8861 89
all 8862
imp 8863 89
imp 8855 8864
all 8865
imp 8866 89
all 8867
imp 204 439
imp 315 8869
all 8870
* 6 583
s 8872
* 8873 1
* 6123 17
s 8875
= 8874 8876
imp 8877 89
all 8878
imp 8879 89
imp 494 8880
all 8881
imp 8882 89
all 8883
imp 8884 89
imp 8871 8885
imp 430 8886
spec 513 17 2033
spec 8887 5 8888
mp 564 8889 2033
mp 571 8890 2033
+ 7530 112
= 5 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8116 8897
imp 8898 89
imp 770 7170
imp 754 8900
all 8901
all 8902
imp 8903 89
imp 8899 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
s 8255
* 498 435
+ 8911 17
* 8910 8912
+ 435 8913
= 8914 533
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 531 8919
imp 8920 89
* 7560 112
s 8922
* 7559 590
+ 8924 127
* 8923 8925
+ 590 8926
= 8927 592
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 589 8932
imp 8933 89
imp 599 8934
imp 582 8935
all 8936
all 8937
imp 8938 89
imp 8921 8939
imp 8940 89
s 388
* 252 127
+ 8943 5
* 8942 8944
+ 127 8945
spec 8907 8946 2033
= 25 498
imp 8948 89
all 8949
imp 8950 89
imp 121 6354
spec 175 5 2033
spec 8952 252 8953
= 128 498
imp 8955 89
all 8956
imp 8957 89
= 25 127
imp 8959 89
all 8960
imp 8961 89
= 113 435
imp 8963 89
all 8964
imp 8965 89
imp 6953 121
imp 8966 8967
= 128 17
imp 8969 89
all 8970
imp 8971 89
imp 108 706
imp 8972 8973
all 8974
spec 125 5 2033
spec 8975 112 8976
spec 8968 252 8977
mp 8962 8978 2033
+ 6022 1
= 8980 498
imp 8981 89
all 8982
imp 8983 89
= 128 6022
imp 8985 89
all 8986
imp 8987 89
* 51 435
= 2157 8989
imp 8990 89
all 8991
imp 8992 89
+ 8989 1
= 8994 5
imp 8995 89
all 8996
imp 8997 89
imp 8998 6953
imp 8993 8999
= 1030 17
imp 9001 89
all 9002
imp 9003 89
imp 108 6960
imp 9004 9005
all 9006
spec 125 112 2033
spec 9007 5618 9008
spec 9000 252 9009
= 112 5618
imp 3121 6953
spec 110 112 2033
spec 9012 5618 9013
= 1 6022
spec 56 112 2033
refl 5618
law 9017
subst 9015 5618 112 9016 9018
mp 9011 9014 9019
mp 8988 9010 9020
= 128 127
imp 9022 89
all 9023
imp 9024 89
= 8994 639
imp 9026 89
all 9027
imp 9028 89
imp 6953 9029
imp 4805 9030
= 302 634
imp 9032 89
all 9033
imp 9034 89
+ 5222 1
= 9036 948
imp 9037 89
all 9038
imp 9039 89
imp 108 9040
imp 9035 9041
all 9042
= 9036 148
imp 9044 89
all 9045
imp 9046 89
imp 108 9047
imp 564 9048
all 9049
all 9050
spec 157 51 2033
spec 9051 168 9052
spec 9043 112 9053
spec 9031 112 9054
mp 2069 9055 4814
spec 92 112 2033
mp 9025 9056 9057
mp 8984 9021 9058
mp 8958 8979 9059
mp 8951 8954 9060
mp 531 2033 9061
* 1 8944
+ 9063 127
* 9064 253
+ 9065 5
= 8946 9066
spec 8916 9064 2033
s 541
* 9069 8912
+ 435 9070
* 1 8912
+ 9072 435
* 9073 499
+ 9074 17
= 9071 9075
s 8117
* 7524 583
+ 9078 5
* 9077 9079
+ 583 9080
* 1 9079
+ 9082 583
* 9083 7525
+ 9084 5
= 9081 9085
all 9086
s 8140
* 7559 17
+ 9089 5
* 9088 9090
+ 17 9091
* 1 9090
+ 9093 17
* 9094 7560
+ 9095 5
= 9092 9096
all 9097
all 9098
spec 526 252 2033
spec 9099 127 9100
spec 9087 5 9101
spec 9076 1 9102
mp 9067 9068 9103
intro 9104
mp 8918 9062 9105
intro 9106
mp 8921 2033 9107
= 8195 8926
imp 9109 89
all 9110
imp 9111 89
* 6687 1
= 9113 5
imp 9114 89
all 9115
imp 9116 89
+ 761 5
= 9118 6724
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 6723 9123
imp 9124 89
imp 9117 9125
imp 6731 9126
+ 9078 112
* 8860 9128
= 169 6733
imp 9130 89
all 9131
imp 9132 89
+ 6738 17
= 794 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
* 6733 1
= 9142 5
imp 9143 89
all 9144
imp 9145 89
+ 794 5
= 9147 9134
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9133 9152
imp 9153 89
imp 9146 9154
imp 9141 9155
all 9156
= 169 7297
imp 9158 89
all 9159
imp 9160 89
+ 7302 17
= 1036 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9161 9167
imp 9168 89
* 7297 1
= 9170 5
imp 9171 89
all 9172
imp 9173 89
+ 1036 5
= 9175 9162
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9161 9180
imp 9181 89
imp 9174 9182
imp 9169 9183
all 9184
all 9185
= 1179 533
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 531 9191
imp 9192 89
+ 1179 5
= 9194 533
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 531 9199
imp 9200 89
imp 545 9201
imp 9193 9202
all 9203
all 9204
all 9205
spec 559 583 2033
spec 9206 435 9207
spec 9186 5 9208
spec 9157 1 9209
spec 9127 9129 9210
mp 599 9211 2033
= 8195 8923
imp 9213 89
all 9214
imp 9215 89
* 844 590
s 9217
* 9218 127
s 9219
= 9113 9220
imp 9221 89
all 9222
imp 9223 89
* 9220 5
= 9113 9225
imp 9226 89
all 9227
imp 9228 89
imp 9224 9229
= 9142 17
imp 9231 89
all 9232
imp 9233 89
= 9142 69
imp 9235 89
all 9236
imp 9237 89
imp 9234 9238
all 9239
spec 335 8857 2033
spec 9240 8860 9241
spec 9230 9128 9242
= 7 583
imp 9244 89
all 9245
imp 9246 89
* 6 590
s 9248
* 9249 1
= 9250 9220
imp 9251 89
all 9252
imp 9253 89
imp 9247 9254
spec 9255 5 2033
mp 582 9256 2033
mp 9216 9243 9257
mp 9112 9212 9258
intro 9259
intro 9260
gen 9261
gen 9262
mp 8938 9108 9263
intro 9264
mp 8941 8947 9265
intro 9266
mp 8909 2033 9267
intro 9268
gen 9269
mp 8868 8891 9270
intro 9271
dne 9272
intro 9273
intro 9274
intro 9275
gen 9276
gen 9277
gen 9278
gen 9279
mp 623 8851 9280
intro 9281
mp 531 2033 2033
intro 9283
intro 9284
mp 539 2033 9285
intro 9286
dne 9287
mp 531 2033 9288
mp 537 2033 2033
intro 9290
intro 9291
mp 539 2033 9292
intro 9293
dne 9294
+ 583 17
= 9296 8892
imp 9297 89
all 9298
imp 9299 89
= 8117 17
imp 9301 89
all 9302
+ 7565 127
= 1505 9304
imp 9305 89
all 9306
imp 9307 89
* 8 7525
+ 9309 112
= 9296 9310
spec 9306 8 2033
* 18 7560
+ 9313 127
= 7223 9314
* 5 7525
+ 9316 112
subst 4289 583 9317 2033 4398
* 17 7560
+ 9319 127
+ 9320 1
= 9321 9314
* 7560 5
= 1 9323
refl 8117
law 9325
subst 9324 8117 17 2033 9326
subst 5062 17 8117 9327 5070
+ 9320 9323
= 9329 1
* 127 435
* 1 9331
* 5 9331
+ 3147 112
+ 9333 9334
+ 5 9335
+ 4400 9336
+ 9332 9337
+ 1 9338
= 1 9314
= 9314 1
+ 9333 3147
+ 5 9342
+ 4400 9343
+ 9332 9344
+ 1 9345
+ 9346 112
* 435 583
* 5 9348
* 17 9348
+ 9350 3149
+ 17 9351
+ 4121 9352
+ 9349 9353
+ 5 9354
+ 9355 127
= 9356 1
+ 9345 112
+ 1 9358
+ 9354 127
+ 5 9360
= 9361 8
= 9360 1
+ 9344 112
+ 9332 9364
+ 9353 127
+ 9349 9366
+ 9349 1
= 9367 9368
= 9366 1
+ 9343 112
+ 4400 9371
+ 9352 127
+ 4121 9373
+ 4121 1
= 9374 9375
= 9373 1
+ 9342 112
+ 5 9378
+ 9351 127
+ 17 9380
= 9381 25
+ 9351 1
+ 3149 1
+ 9350 9384
= 9383 9385
* 583 590
* 112 9387
+ 9388 5
+ 9389 1
+ 9388 8
= 9390 9391
all 9392
spec 23 9333 2033
spec 9393 3147 9394
spec 9386 112 9395
refl 9379
law 9397
subst 9382 9378 9335 9396 9398
+ 9352 1
+ 17 9383
= 9400 9401
+ 112 8
= 159 9403
all 9404
spec 23 5 2033
spec 9405 9342 9406
spec 9402 112 9407
subst 9377 9379 9336 9399 9408
refl 9372
law 9410
subst 9376 9371 9336 9409 9411
+ 9353 1
+ 4121 9400
= 9413 9414
+ 4123 5
+ 9416 1
+ 4123 8
= 9417 9418
all 9419
spec 23 4400 2033
spec 9420 9343 9421
spec 9415 112 9422
subst 9370 9372 9337 9412 9423
refl 9365
law 9425
subst 9369 9364 9337 9424 9426
+ 9354 1
+ 9349 9413
= 9428 9429
* 17 9387
+ 9431 5
+ 9432 1
+ 9431 8
= 9433 9434
all 9435
spec 23 9332 2033
spec 9436 9344 9437
spec 9430 112 9438
subst 9363 9365 9338 9427 9439
refl 9359
law 9441
subst 9362 9358 9338 9440 9442
+ 9355 1
+ 5 9428
= 9444 9445
spec 23 1 2033
spec 22 9345 9447
spec 9446 112 9448
subst 9357 9359 9339 9443 9449
= 9314 4606
= 9313 1
+ 9331 435
+ 51 9453
* 13 9454
+ 5 17
+ 9348 583
+ 51 9457
* 9456 9458
= 9459 1
+ 9332 4400
+ 1 9461
+ 9462 9343
+ 9349 4121
+ 5 9464
+ 9465 9352
= 9466 1
+ 9461 9343
+ 1 9468
+ 9464 9352
+ 5 9470
= 9471 8
+ 9464 1
+ 9349 9375
= 9473 9474
spec 9436 4400 9437
spec 9475 9343 9476
refl 9469
law 9478
subst 9472 9468 9345 9477 9479
+ 9465 1
+ 5 9473
= 9481 9482
spec 22 9461 9447
spec 9483 9343 9484
subst 9467 9469 9346 9480 9485
* 1 9454
* 5 9454
+ 9487 9488
* 5 9458
* 17 9458
+ 9490 9491
= 9492 1
+ 9462 9488
+ 9465 9491
= 9495 9481
= 9491 1
* 5 51
* 5 9453
+ 9498 9499
* 17 51
* 17 9457
+ 9501 9502
= 9503 1
+ 5 9499
+ 17 9502
= 9506 25
+ 9348 1
* 17 9508
+ 9350 70
= 9509 9510
* 112 8
+ 148 324
= 9512 9513
all 9514
spec 74 5 2033
spec 9515 9331 9516
spec 9511 435 9517
refl 9505
law 9519
subst 9507 9499 9342 9518 9520
+ 1 9502
= 9503 9522
spec 53 5 2033
refl 9500
law 9525
subst 9523 9498 5 9524 9526
subst 9504 9505 9343 9521 9527
* 17 302
+ 9501 70
= 9529 9530
spec 9515 51 9516
spec 9531 9453 9532
subst 9497 9500 9343 9528 9533
refl 9494
law 9535
subst 9496 9488 9343 9534 9536
+ 1 9491
= 9492 9538
= 9490 1
* 1 9453
+ 52 9541
* 5 9457
+ 9498 9543
= 9544 1
+ 1 9541
+ 5 9543
= 9547 8
* 5 9508
+ 9349 59
= 9549 9550
spec 74 1 2033
spec 73 9331 9552
spec 9551 435 9553
refl 9546
law 9555
subst 9548 9541 9461 9554 9556
+ 1 9543
= 9544 9558
spec 53 1 2033
refl 9542
law 9561
subst 9559 52 1 9560 9562
subst 9545 9546 9462 9557 9563
* 5 302
+ 9498 59
= 9565 9566
spec 73 51 9552
spec 9567 9453 9568
subst 9540 9542 9462 9564 9569
refl 9489
law 9571
subst 9539 9487 9462 9570 9572
subst 9493 9494 9463 9537 9573
* 9456 1
+ 59 70
= 9575 9576
spec 80 1 2033
spec 79 5 9578
spec 9577 9454 9579
subst 9460 9489 9463 9574 9580
subst 9460 9463 9346 9486 9581
* 13 7525
* 9456 7560
= 9584 9575
= 7560 1
+ 9453 51
+ 9457 51
= 9588 1
+ 51 435
+ 9331 9590
+ 9348 302
+ 51 9508
= 9592 9593
+ 9387 8
+ 9387 1
+ 5 9596
= 9595 9597
all 9598
spec 34 9331 2033
spec 9599 51 9600
spec 9594 435 9601
+ 9331 1904
+ 9348 1719
= 9604 9508
+ 1 583
= 1030 9606
spec 15 435 2033
spec 9607 51 9608
refl 9603
law 9610
subst 9605 1904 9590 9609 9611
+ 9457 1
+ 9348 1030
= 9613 9614
+ 9387 5
+ 9616 1
= 9617 9595
all 9618
spec 23 9331 2033
spec 9619 435 9620
spec 9615 51 9621
subst 9589 9603 9591 9612 9622
subst 9589 9591 9454 9602 9623
s 9453
= 1 9588
+ 9453 0
s 9627
+ 9457 0
s 9629
= 9630 193
add0 9453
law 9632
refl 9628
law 9634
subst 9631 9627 9453 9633 9635
addS 9453 0
law 9637
subst 9589 9628 9625 9636 9638
refl 9587
law 9640
subst 9626 9587 9625 9639 9641
= 7560 193
= 7559 1
+ 51 127
* 9645 435
* 9590 583
= 9647 1
+ 435 9331
spec 9607 9331 9608
+ 8989 9331
* 51 583
+ 9652 9348
+ 1 9348
= 9653 9654
spec 56 435 2033
refl 9651
law 9657
subst 9655 8989 435 9656 9658
* 9590 1
* 435 1
+ 55 9661
= 9660 9662
* 2085 1
+ 55 59
= 9664 9665
all 9666
spec 80 51 2033
spec 9667 127 9668
spec 9663 435 9669
subst 9648 9651 9649 9659 9670
subst 9648 9649 9453 9650 9671
= 7559 3140
= 634 1
= 2157 4611
spec 15 127 2033
spec 9675 51 9676
= 1 1904
= 1904 1
+ 127 0
s 9680
+ 435 0
s 9682
= 9683 193
add0 127
law 9685
refl 9681
law 9687
subst 9684 9680 127 9686 9688
addS 127 0
law 9690
subst 9679 9681 632 9689 9691
refl 1748
law 9693
subst 9678 1748 632 9692 9694
subst 9674 1748 9645 9677 9695
refl 7524
law 9697
subst 9673 632 9645 9696 9698
subst 9644 9646 9453 9672 9699
refl 7525
law 9701
subst 9643 7524 9453 9700 9702
subst 9586 9625 9587 9642 9703
subst 9586 9587 9454 9624 9704
refl 9583
law 9706
subst 9585 7525 9454 9705 9707
= 9313 7565
spec 2087 1 2088
refl 9309
law 9711
subst 9709 8 13 9710 9712
subst 9452 9583 9455 9708 9713
subst 9452 9455 9346 9582 9714
refl 9310
law 9716
subst 9451 9309 9346 9715 9717
subst 9341 9347 9339 9450 9718
subst 9340 9310 9339 9719 9717
+ 9336 9462
+ 3149 127
+ 9350 9722
+ 17 9723
+ 9724 9465
= 9725 1
+ 4400 9335
+ 9332 9727
+ 1 9728
+ 5 9729
+ 4121 9723
+ 9349 9731
+ 5 9732
+ 17 9733
= 9734 1
+ 5 9728
+ 1 9736
+ 17 9732
+ 5 9738
= 9739 8
= 9738 1
+ 5 9727
+ 9332 9742
+ 17 9731
+ 9349 9744
= 9745 9368
+ 17 9375
+ 4121 25
= 9747 9748
+ 5 113
= 9403 9750
all 9751
spec 34 5 2033
spec 9752 4400 9753
spec 9749 9335 9754
refl 9743
law 9756
subst 9746 9742 9337 9755 9757
+ 17 9368
+ 9349 25
= 9759 9760
spec 9752 9332 9753
spec 9761 9727 9762
subst 9741 9743 9338 9758 9763
refl 9737
law 9765
subst 9740 9736 9338 9764 9766
spec 9752 1 9753
spec 32 9728 9768
subst 9735 9737 9339 9767 9769
+ 9335 9462
+ 5 9771
+ 9723 9465
+ 17 9773
= 9774 25
= 9773 1
+ 4400 9334
+ 9332 9777
+ 1 9778
+ 9333 9779
+ 4121 9722
+ 9349 9781
+ 5 9782
+ 9350 9783
= 9784 1
+ 9333 9778
+ 1 9786
+ 9350 9782
+ 5 9788
= 9789 8
= 9788 1
+ 9333 9777
+ 9332 9792
+ 9350 9781
+ 9349 9794
= 9795 9368
+ 9350 9375
+ 9350 1
+ 4121 9798
= 9797 9799
+ 9388 1
+ 5 9801
= 9391 9802
all 9803
spec 34 9333 2033
spec 9804 4400 9805
spec 9800 9334 9806
refl 9793
law 9808
subst 9796 9792 9727 9807 9809
+ 9350 9368
+ 9349 9798
= 9811 9812
spec 9804 9332 9805
spec 9813 9777 9814
subst 9791 9793 9728 9810 9815
refl 9787
law 9817
subst 9790 9786 9728 9816 9818
+ 9350 8
+ 5 9798
= 9820 9821
spec 9804 1 9805
spec 9822 9778 9823
subst 9785 9787 9729 9819 9824
+ 9334 9462
+ 9333 9826
+ 9722 9465
+ 9350 9828
= 9829 9798
= 9828 1
+ 4400 112
+ 9332 9832
+ 1 9833
+ 3147 9834
+ 4121 127
+ 9349 9836
+ 5 9837
+ 3149 9838
= 9839 1
+ 3147 9833
+ 1 9841
+ 3149 9837
+ 5 9843
= 9844 8
= 9843 1
+ 3147 9832
+ 9332 9847
+ 3149 9836
+ 9349 9849
= 9850 9368
+ 3149 9375
+ 4121 9384
= 9852 9853
* 112 590
+ 9855 8
+ 9855 1
+ 5 9857
= 9856 9858
all 9859
spec 34 3147 2033
spec 9860 4400 9861
spec 9854 112 9862
refl 9848
law 9864
subst 9851 9847 9777 9863 9865
+ 3149 9368
+ 9349 9384
= 9867 9868
spec 9860 9332 9861
spec 9869 9832 9870
subst 9846 9848 9778 9866 9871
refl 9842
law 9873
subst 9845 9841 9778 9872 9874
+ 3149 8
+ 5 9384
= 9876 9877
spec 9860 1 9861
spec 9878 9833 9879
subst 9840 9842 9779 9875 9880
+ 112 9462
+ 3147 9882
+ 127 9465
+ 3149 9884
= 9885 9384
= 9884 1
+ 112 9461
+ 1 9888
+ 127 9464
+ 5 9890
= 9891 8
= 9890 1
+ 112 4400
+ 9332 9894
+ 127 4121
+ 9349 9896
= 9897 9368
= 128 4606
spec 15 112 2033
spec 9899 4400 9900
refl 9895
law 9902
subst 9898 9894 9832 9901 9903
+ 127 9368
+ 9349 128
= 9905 9906
+ 435 8
+ 5 2157
= 9908 9909
all 9910
spec 34 112 2033
spec 9911 9332 9912
spec 9907 4400 9913
subst 9893 9895 9833 9904 9914
refl 9889
law 9916
subst 9892 9888 9833 9915 9917
+ 127 8
+ 5 128
= 9919 9920
spec 9911 1 9912
spec 9921 9461 9922
subst 9887 9889 9834 9918 9923
refl 9883
law 9925
subst 9886 9882 9834 9924 9926
+ 9722 1
+ 3149 128
= 9928 9929
+ 9855 5
+ 9931 1
= 9932 9856
all 9933
spec 23 3147 2033
spec 9934 112 9935
spec 9930 9462 9936
subst 9831 9883 9835 9927 9937
subst 9831 9835 9779 9881 9938
refl 9827
law 9940
subst 9830 9826 9779 9939 9941
+ 9723 1
+ 9350 9928
= 9943 9944
spec 9393 9334 9394
spec 9945 9462 9946
subst 9776 9827 9780 9942 9947
subst 9776 9780 9729 9825 9948
refl 9772
law 9950
subst 9775 9771 9729 9949 9951
+ 9724 1
+ 17 9943
= 9953 9954
spec 9405 9335 9406
spec 9955 9462 9956
subst 9726 9772 9730 9952 9957
subst 9726 9730 9339 9770 9958
+ 9336 8117
+ 9724 9323
= 9961 9953
= 9323 1
* 9454 1
* 9458 5
= 9965 1
* 9453 1
+ 55 9967
* 9457 5
+ 233 9969
= 9970 1
+ 1 9967
+ 5 9969
= 9973 8
= 9969 1
* 9331 1
+ 9976 9661
* 9348 5
+ 9978 4129
= 9979 1
+ 9332 9661
+ 9349 4129
= 9982 9368
spec 3141 1 3142
refl 9981
law 9985
subst 9983 9661 4400 9984 9986
+ 1 4129
= 9979 9988
= 9978 1
* 127 4400
* 435 4121
= 9992 1
* 1 127
* 9994 435
* 3147 1
* 5 9661
= 9996 9997
spec 86 1 2033
spec 85 127 9999
spec 9998 435 10000
* 2778 435
* 3160 583
= 10003 3140
= 9661 4400
spec 66 127 2033
spec 10005 1 10006
refl 10002
law 10008
subst 10004 2778 9994 10007 10009
= 1 10003
* 3160 1
* 435 59
= 10012 10013
* 4129 1
* 583 59
= 10015 10016
all 10017
spec 86 127 2033
spec 10018 1 10019
spec 10014 435 10020
subst 10011 10002 9991 10021 10009
subst 9993 10002 9995 10010 10022
subst 9993 9995 9332 10001 10023
* 127 9661
* 435 4129
= 10026 9661
refl 10025
law 10028
subst 10027 9661 4400 9984 10029
* 9348 1
* 435 3113
= 10031 10032
spec 10018 435 10019
spec 10033 1 10034
subst 9990 10025 9991 10030 10035
subst 9990 9991 9332 10024 10036
refl 9977
law 10038
subst 9989 9976 9332 10037 10039
subst 9980 9981 9461 9987 10040
* 9457 1
+ 10031 3113
= 10042 10043
* 9616 1
* 9387 1
+ 10046 59
= 10045 10047
all 10048
spec 80 9331 2033
spec 10049 435 10050
spec 10044 1 10051
subst 9975 9977 9461 10041 10052
refl 9972
law 10054
subst 9974 9967 9461 10053 10055
+ 1 9969
= 9970 10057
spec 56 1 2033
refl 9968
law 10060
subst 10058 55 1 10059 10061
subst 9971 9972 9462 10056 10062
* 9458 1
+ 55 10042
= 10064 10065
spec 9667 9453 9668
spec 10066 1 10067
subst 9966 9968 9462 10063 10068
= 9323 64
subst 10070 7525 9454 9705 9326
subst 9963 9964 9462 10069 10071
refl 9960
law 10073
subst 9962 8117 9462 10072 10074
+ 1 9323
= 9329 10076
= 9320 1
= 9320 4606
= 9319 1
= 9319 70
refl 9316
law 10082
subst 10081 7525 9454 9705 10083
subst 10080 9488 9343 9534 10084
refl 9317
law 10086
subst 10079 9316 9343 10085 10087
subst 10078 9371 9336 9409 10088
+ 9317 8117
refl 10090
law 10091
subst 10077 9317 9336 10089 10092
subst 9330 9960 9721 10075 10093
subst 9330 9721 9339 9959 10094
subst 9330 9339 9310 9720 10095
subst 9322 8117 17 9328 10096
subst 9315 9317 583 9318 10097
mp 9311 9312 10098
intro 10099
mp 9308 2033 10100
intro 10101
gen 10102
mp 9303 2033 10103
intro 10104
dne 10105
mp 9300 2033 10106
intro 10107
gen 10108
mp 536 9295 10109
intro 10110
dne 10111
mp 550 9289 10112
intro 10113
intro 10114
intro 10115
gen 10116
gen 10117
gen 10118
gen 10119
gen 10120
mp 560 9282 10121
intro 10122
+ 2690 17
* 737 10124
+ 112 10125
= 10126 1
* 5 112
* 1 10128
* 1 3132
* 112 112
* 17 10131
* 1 10132
+ 17 3132
+ 5 10134
+ 10133 10135
+ 10130 10136
+ 10129 10137
+ 64 10138
* 5 10124
+ 10140 112
* 10141 632
+ 10142 17
= 1 10143
= 10143 1
+ 10133 10134
+ 10130 10146
+ 10129 10147
+ 64 10148
+ 10149 5
* 17 127
* 5 10151
* 112 127
* 5 10153
* 127 127
* 112 10155
* 5 10156
+ 112 10153
+ 10157 10158
+ 10154 10159
+ 10152 10160
+ 3130 10161
+ 10162 17
= 10163 1
+ 10148 5
+ 64 10165
+ 10161 17
+ 3130 10167
+ 3130 1
= 10168 10169
= 10167 1
+ 10147 5
+ 10129 10172
+ 10160 17
+ 10152 10174
+ 10152 1
= 10175 10176
= 10174 1
+ 10146 5
+ 10130 10179
+ 10159 17
+ 10154 10181
+ 10154 1
= 10182 10183
= 10181 1
+ 10134 5
+ 10133 10186
+ 10158 17
+ 10157 10188
+ 10157 1
= 10189 10190
= 10188 1
+ 5 3132
+ 17 10193
+ 112 25
+ 17 113
= 10195 10196
all 9921
spec 34 17 2033
spec 10198 5 10199
spec 10197 3132 10200
+ 3132 5
+ 17 10202
+ 10153 17
+ 112 10204
= 10205 113
+ 10153 1
+ 1 10153
= 10207 10208
spec 15 3132 2033
spec 10209 5 10210
refl 10203
law 10212
subst 10206 10202 10193 10211 10213
+ 10158 1
+ 112 10207
= 10215 10216
+ 7028 1
= 10218 9919
all 10219
spec 23 17 2033
spec 10220 3132 10221
spec 10217 5 10222
subst 10192 10203 10194 10214 10223
subst 10192 10194 10135 10201 10224
refl 10187
law 10226
subst 10191 10186 10135 10225 10227
+ 10159 1
+ 10157 10215
= 10229 10230
* 435 435
* 127 10232
* 17 10233
+ 10234 5
+ 10235 1
+ 10234 8
= 10236 10237
all 10238
spec 23 10133 2033
spec 10239 10134 10240
spec 10231 5 10241
subst 10185 10187 10136 10228 10242
refl 10180
law 10244
subst 10184 10179 10136 10243 10245
+ 10160 1
+ 10154 10229
= 10247 10248
* 17 9331
+ 10250 5
+ 10251 1
+ 10250 8
= 10252 10253
all 10254
spec 23 10130 2033
spec 10255 10146 10256
spec 10249 5 10257
subst 10178 10180 10137 10246 10258
refl 10173
law 10260
subst 10177 10172 10137 10259 10261
+ 10161 1
+ 10152 10247
= 10263 10264
* 112 435
* 17 10266
+ 10267 5
+ 10268 1
+ 10267 8
= 10269 10270
all 10271
spec 23 10129 2033
spec 10272 10147 10273
spec 10265 5 10274
subst 10171 10173 10138 10262 10275
refl 10166
law 10277
subst 10170 10165 10138 10276 10278
+ 10162 1
+ 3130 10263
= 10280 10281
+ 10202 1
+ 3132 8
= 10283 10284
all 10285
spec 23 64 2033
spec 10286 10148 10287
spec 10282 5 10288
subst 10164 10166 10139 10279 10289
= 10143 42
= 10142 1
+ 10130 17
+ 64 10293
+ 51 112
* 10294 10295
+ 10154 112
+ 3130 10297
* 10298 9645
= 10299 1
+ 64 10129
+ 10301 10147
+ 3130 10152
+ 10303 1
+ 3130 10176
= 10304 10305
spec 10286 10129 10287
spec 10306 10147 10307
* 64 10295
* 10293 10295
+ 10309 10310
* 3130 9645
* 10297 9645
+ 10312 10313
= 10314 1
+ 10301 10310
+ 10303 10313
= 10317 10304
= 10313 1
+ 10130 10133
+ 10320 10134
+ 10154 10157
+ 10322 1
+ 10154 10190
= 10323 10324
spec 10255 10133 10256
spec 10325 10134 10326
* 10130 10295
* 17 10295
+ 10328 10329
* 10154 9645
* 112 9645
+ 10331 10332
= 10333 1
+ 10320 10329
+ 10322 10332
= 10336 10323
= 10332 1
+ 9501 3132
* 112 51
+ 10340 10153
= 10341 10208
spec 53 17 2033
refl 10339
law 10344
subst 10342 9501 17 10343 10345
* 112 302
+ 10340 324
= 10347 10348
* 127 8
* 127 5
+ 10351 2778
= 10350 10352
all 10353
spec 74 17 2033
spec 10354 51 10355
spec 10349 112 10356
subst 10338 10339 10134 10346 10357
refl 10335
law 10359
subst 10337 10329 10134 10358 10360
+ 1 10332
= 10333 10362
= 10331 1
* 10130 51
* 10130 112
+ 10365 10366
* 10154 51
* 10154 127
+ 10368 10369
= 10370 1
+ 10130 10366
+ 10154 10369
= 10373 10183
= 10369 1
* 3132 112
* 1 10376
* 10153 127
* 5 10378
= 10379 59
* 10153 1
* 112 2778
= 10381 10382
* 10351 1
* 127 59
= 10384 10385
all 10386
spec 86 17 2033
spec 10387 112 10388
spec 10383 112 10389
refl 10377
law 10391
subst 10380 10376 10132 10390 10392
* 10154 1
* 5 10381
= 10394 10395
spec 85 3132 9999
spec 10396 112 10397
subst 10375 10377 10133 10393 10398
refl 10372
law 10400
subst 10374 10366 10133 10399 10401
+ 1 10369
= 10370 10403
spec 53 10130 2033
refl 10367
law 10406
subst 10404 10365 10130 10405 10407
subst 10371 10372 10320 10402 10408
* 10154 302
+ 10368 10394
= 10410 10411
* 10250 8
* 10250 5
* 10250 1
+ 10414 10415
= 10413 10416
all 10417
spec 74 10130 2033
spec 10418 51 10419
spec 10412 112 10420
subst 10364 10367 10320 10409 10421
refl 10330
law 10423
subst 10363 10328 10320 10422 10424
subst 10334 10335 10321 10361 10425
* 10297 1
+ 10394 324
= 10427 10428
* 10251 1
+ 10415 59
= 10430 10431
all 10432
spec 80 10130 2033
spec 10433 17 10434
spec 10429 10295 10435
subst 10319 10330 10321 10426 10436
subst 10319 10321 10147 10327 10437
refl 10316
law 10439
subst 10318 10310 10147 10438 10440
+ 1 10313
= 10314 10442
= 10312 1
* 64 51
* 64 112
+ 10445 10446
* 3130 51
* 3130 127
+ 10448 10449
= 10450 1
+ 64 10446
+ 3130 10449
= 10453 10169
* 3130 1
* 5 70
= 10455 10456
spec 85 5 9999
spec 10457 112 10458
refl 10452
law 10460
subst 10454 10446 10129 10459 10461
+ 1 10449
= 10450 10463
spec 53 64 2033
refl 10447
law 10466
subst 10464 10445 64 10465 10467
subst 10451 10452 10301 10462 10468
* 3130 302
+ 10448 10455
= 10470 10471
* 3132 8
* 3132 5
+ 10474 3196
= 10473 10475
all 10476
spec 74 64 2033
spec 10477 51 10478
spec 10472 112 10479
subst 10444 10447 10301 10469 10480
refl 10311
law 10482
subst 10443 10309 10301 10481 10483
subst 10315 10316 10302 10441 10484
* 10298 1
+ 10455 10427
= 10486 10487
* 10202 1
+ 3196 59
= 10489 10490
all 10491
spec 80 64 2033
spec 10492 10293 10493
spec 10488 10295 10494
subst 10300 10311 10302 10485 10495
subst 10300 10302 10149 10308 10496
* 10294 369
* 10298 632
= 10499 10486
= 632 1
spec 9899 51 9900
= 1 1748
= 1748 1
+ 112 0
s 10505
= 9681 193
add0 112
law 10508
refl 10506
law 10510
subst 10507 10505 112 10509 10511
addS 112 0
law 10513
subst 10504 10506 369 10512 10514
refl 1863
law 10516
subst 10503 1863 369 10515 10517
subst 10501 1863 10295 10502 10518
refl 10498
law 10520
subst 10500 369 10295 10519 10521
* 1 632
= 10142 10523
= 10141 1
+ 64 10130
+ 10526 17
+ 3130 10154
+ 10528 1
+ 3130 10183
= 10529 10530
spec 10286 10130 10287
spec 10531 17 10532
= 10141 7223
= 10140 1
* 1 10193
* 5 25
+ 3130 59
= 10537 10538
spec 73 5 9552
spec 10539 3132 10540
= 10140 59
= 10124 1
= 10124 42
= 2778 9994
spec 66 112 2033
spec 10545 17 10546
refl 516
law 10548
subst 10544 419 3132 10547 10549
subst 10543 10202 10193 10211 10550
refl 519
law 10552
subst 10542 516 10193 10551 10553
subst 10535 10536 10526 10541 10554
refl 520
law 10556
subst 10534 519 10526 10555 10557
subst 10525 10527 10294 10533 10558
refl 521
law 10560
subst 10524 520 10294 10559 10561
subst 10292 10498 10296 10522 10562
subst 10292 10296 10149 10497 10563
refl 522
law 10565
subst 10291 521 10149 10564 10566
subst 10145 10150 10139 10290 10567
subst 10144 522 10139 10568 10566
+ 10133 10193
+ 10130 10570
+ 10129 10571
+ 64 10572
+ 17 10573
+ 17 10153
+ 10157 10575
+ 10154 10576
+ 10152 10577
+ 3130 10578
+ 112 10579
= 10580 1
+ 17 10572
+ 64 10582
+ 112 10578
+ 3130 10584
= 10585 10169
= 10584 1
+ 17 10571
+ 10129 10588
+ 112 10577
+ 10152 10590
= 10591 10176
= 10590 1
+ 17 10570
+ 10130 10594
+ 112 10576
+ 10154 10596
= 10597 10183
= 10596 1
+ 10133 10194
+ 112 10575
+ 10157 10601
= 10602 10190
refl 10600
law 10604
subst 10603 10194 10135 10201 10605
+ 112 10190
+ 10157 113
= 10607 10608
spec 10198 10133 10199
spec 10609 10193 10610
subst 10599 10600 10136 10606 10611
refl 10595
law 10613
subst 10598 10594 10136 10612 10614
+ 112 10183
+ 10154 113
= 10616 10617
spec 10198 10130 10199
spec 10618 10570 10619
subst 10593 10595 10137 10615 10620
refl 10589
law 10622
subst 10592 10588 10137 10621 10623
+ 112 10176
+ 10152 113
= 10625 10626
spec 10198 10129 10199
spec 10627 10571 10628
subst 10587 10589 10138 10624 10629
refl 10583
law 10631
subst 10586 10582 10138 10630 10632
+ 112 10169
+ 3130 113
= 10634 10635
spec 10198 64 10199
spec 10636 10572 10637
subst 10581 10583 10139 10633 10638
= 10126 113
= 10125 1
+ 1 3164
+ 51 10642
* 10643 10193
* 5 127
+ 5 10645
+ 51 10646
* 10647 10575
= 10648 1
+ 10129 10320
+ 64 10650
+ 10193 10651
+ 10152 10322
+ 3130 10653
+ 10575 10654
= 10655 1
+ 10133 3132
+ 10130 10657
+ 10129 10658
+ 64 10659
+ 5 10660
+ 10157 10153
+ 10154 10662
+ 10152 10663
+ 3130 10664
+ 17 10665
= 10666 1
+ 5 10659
+ 64 10668
+ 17 10664
+ 3130 10670
= 10671 10169
= 10670 1
+ 5 10658
+ 10129 10674
+ 17 10663
+ 10152 10676
= 10677 10176
= 10676 1
+ 5 10657
+ 10130 10680
+ 17 10662
+ 10154 10682
= 10683 10183
+ 17 10190
+ 10157 25
= 10685 10686
spec 9752 10133 9753
spec 10687 3132 10688
refl 10681
law 10690
subst 10684 10680 10570 10689 10691
+ 17 10183
+ 10154 25
= 10693 10694
spec 9752 10130 9753
spec 10695 10657 10696
subst 10679 10681 10571 10692 10697
refl 10675
law 10699
subst 10678 10674 10571 10698 10700
+ 17 10176
+ 10152 25
= 10702 10703
spec 9752 10129 9753
spec 10704 10658 10705
subst 10673 10675 10572 10701 10706
refl 10669
law 10708
subst 10672 10668 10572 10707 10709
+ 17 10169
+ 3130 25
= 10711 10712
spec 9752 64 9753
spec 10713 10659 10714
subst 10667 10669 10573 10710 10715
+ 3132 10651
+ 5 10717
+ 10153 10654
+ 17 10719
= 10720 25
= 10719 1
+ 3132 10650
+ 64 10723
+ 10153 10653
+ 3130 10725
= 10726 10169
= 10725 1
+ 3132 10320
+ 10129 10729
+ 10153 10322
+ 10152 10731
= 10732 10176
= 10731 1
+ 3132 10133
+ 10130 10735
+ 10153 10157
+ 10154 10737
= 10738 10183
spec 10209 10133 10210
refl 10736
law 10741
subst 10739 10735 10657 10740 10742
+ 10153 10183
+ 10154 10207
= 10744 10745
+ 9331 8
+ 9331 1
+ 5 10748
= 10747 10749
all 10750
spec 34 3132 2033
spec 10751 10130 10752
spec 10746 10133 10753
subst 10734 10736 10658 10743 10754
refl 10730
law 10756
subst 10733 10729 10658 10755 10757
+ 10153 10176
+ 10152 10207
= 10759 10760
spec 10751 10129 10752
spec 10761 10320 10762
subst 10728 10730 10659 10758 10763
refl 10724
law 10765
subst 10727 10723 10659 10764 10766
+ 10153 10169
+ 3130 10207
= 10768 10769
spec 10751 64 10752
spec 10770 10650 10771
subst 10722 10724 10660 10767 10772
refl 10718
law 10774
subst 10721 10717 10660 10773 10775
+ 10575 1
+ 17 10207
= 10777 10778
spec 9405 3132 9406
spec 10779 10651 10780
subst 10656 10718 10661 10776 10781
subst 10656 10661 10573 10716 10782
* 51 10193
* 10642 10193
+ 10784 10785
* 51 10575
* 10646 10575
+ 10787 10788
= 10789 1
+ 10193 10785
+ 10575 10788
= 10792 10777
= 10788 1
+ 10129 10133
+ 10526 10795
+ 10152 10157
+ 10528 10797
= 10798 1
+ 10130 10795
+ 64 10800
+ 10154 10797
+ 3130 10802
= 10803 10169
+ 10154 10176
+ 10152 10183
= 10805 10806
+ 10250 1
+ 5 10808
= 10253 10809
all 10810
spec 34 10130 2033
spec 10811 10129 10812
spec 10807 10133 10813
refl 10801
law 10815
subst 10804 10800 10650 10814 10816
spec 10531 10795 10532
subst 10799 10801 10651 10817 10818
* 3164 10193
+ 10536 10820
* 5 10575
* 10645 10575
+ 10822 10823
= 10824 1
+ 10526 10820
+ 10528 10823
= 10827 10529
= 10823 1
* 3164 5
* 3164 3132
+ 10830 10831
* 10645 17
* 10645 10153
+ 10833 10834
= 10835 1
+ 10129 10831
+ 10152 10834
= 10838 10176
= 10834 1
* 112 3132
* 1 10841
* 127 10153
* 5 10843
= 10844 59
= 10843 1
* 419 112
* 2690 127
= 10848 9994
refl 10847
law 10850
subst 10849 419 3132 10547 10851
= 1 10848
* 2690 1
* 127 324
= 10854 10855
all 10014
spec 86 112 2033
spec 10857 17 10858
spec 10856 112 10859
subst 10853 10847 10841 10860 10851
subst 10846 10847 10376 10852 10861
subst 10846 10376 10132 10390 10862
refl 10842
law 10864
subst 10845 10841 10132 10863 10865
* 10645 1
* 5 2778
= 10867 10868
spec 85 112 9999
spec 10869 3132 10870
subst 10840 10842 10133 10866 10871
refl 10837
law 10873
subst 10839 10831 10133 10872 10874
+ 1 10834
= 10835 10876
= 10833 1
* 1 148
* 5 146
= 10880 59
spec 10545 5 10546
refl 10879
law 10883
subst 10881 148 10128 10882 10884
spec 10869 5 10870
subst 10878 10879 10129 10885 10886
refl 10832
law 10888
subst 10877 10830 10129 10887 10889
subst 10836 10837 10795 10875 10890
* 10645 25
+ 10833 10867
= 10892 10893
* 3125 8
* 3125 5
* 3125 1
+ 10896 10897
= 10895 10898
all 10899
spec 74 3164 2033
spec 10900 5 10901
spec 10894 3132 10902
subst 10829 10832 10795 10891 10903
refl 10826
law 10905
subst 10828 10820 10795 10904 10906
+ 1 10823
= 10824 10908
refl 10821
law 10910
subst 10909 10536 10526 10541 10911
subst 10825 10826 10796 10907 10912
* 10646 1
+ 59 10867
= 10914 10915
spec 79 3164 9578
spec 10916 10193 10917
subst 10794 10821 10796 10913 10918
subst 10794 10796 10651 10819 10919
refl 10791
law 10921
subst 10793 10785 10651 10920 10922
+ 1 10788
= 10789 10924
= 10787 1
* 51 3132
+ 233 10927
* 51 10153
+ 5222 10929
= 10930 1
+ 5 10927
+ 17 10929
= 10933 25
spec 56 3132 2033
refl 10932
law 10936
subst 10934 10927 3132 10935 10937
+ 1 10929
= 10930 10939
spec 56 5 2033
refl 10928
law 10942
subst 10940 233 5 10941 10943
subst 10931 10932 10193 10938 10944
* 51 25
+ 5222 55
= 10946 10947
* 51 8
+ 233 55
= 10949 10950
all 10951
spec 74 51 2033
spec 10952 5 10953
spec 10948 3132 10954
subst 10926 10928 10193 10945 10955
refl 10786
law 10957
subst 10925 10784 10193 10956 10958
subst 10790 10791 10652 10923 10959
* 10647 1
+ 55 10914
= 10961 10962
spec 9667 10642 9668
spec 10963 10193 10964
subst 10649 10786 10652 10960 10965
subst 10649 10652 10573 10783 10966
* 10643 516
* 10647 10124
= 10969 10961
refl 10968
law 10971
subst 10970 516 10193 10551 10972
* 1 10124
= 10125 10974
= 737 1
+ 10642 51
+ 10646 51
= 10978 1
+ 51 3164
+ 1 10980
+ 5 302
+ 51 8
= 10982 10983
spec 34 1 2033
spec 33 51 10985
spec 10984 3164 10986
+ 3164 51
+ 1 10988
+ 10645 51
+ 5 10990
= 10991 8
+ 10645 1
+ 1 10645
= 10993 10994
spec 15 3164 2033
spec 10995 51 10996
refl 10989
law 10998
subst 10992 10988 10980 10997 10999
+ 10646 1
+ 5 10993
= 11001 11002
spec 22 3164 9447
spec 11003 51 11004
subst 10979 10989 10981 11000 11005
subst 10979 10981 10643 10987 11006
s 10642
= 1 10978
+ 10642 0
s 11010
+ 10646 0
s 11012
= 11013 193
add0 10642
law 11015
refl 11011
law 11017
subst 11014 11010 10642 11016 11018
addS 10642 0
law 11020
subst 10979 11011 11008 11019 11021
refl 10977
law 11023
subst 11009 10977 11008 11022 11024
= 737 193
= 639 1
* 10295 1
* 9645 5
= 11029 1
+ 55 324
+ 233 10351
= 11032 1
+ 1 324
+ 5 10351
= 11035 8
spec 10545 1 10546
refl 11034
law 11038
subst 11036 324 3164 11037 11039
+ 1 10351
= 11032 11041
refl 11031
law 11043
subst 11042 55 1 10059 11044
subst 11033 11034 10642 11040 11045
* 9645 1
+ 55 2778
= 11047 11048
spec 9667 112 9668
spec 11049 1 11050
subst 11030 11031 10642 11046 11051
= 639 64
refl 374
law 11054
subst 11053 369 10295 10519 11055
subst 11027 11028 10642 11052 11056
refl 515
law 11058
subst 11026 374 10642 11057 11059
subst 10976 11008 10977 11025 11060
subst 10976 10977 10643 11007 11061
refl 517
law 11063
subst 10975 515 10643 11062 11064
subst 10641 10968 10644 10973 11065
subst 10641 10644 10573 10967 11066
refl 518
law 11068
subst 10640 517 10573 11067 11069
subst 10127 10574 10139 10639 11070
subst 10127 10139 522 10569 11071
gen 11072
gen 11073
gen 11074
gen 11075
mp 527 10123 11076
intro 11077
imp 494 8864
all 11079
imp 11080 89
all 11081
imp 11082 89
imp 204 11083
all 11084
spec 11084 1 2033
spec 92 1 2033
mp 92 11086 11087
intro 11088
imp 373 8864
all 11090
imp 11091 89
all 11092
imp 11093 89
imp 450 11094
imp 11084 11095
all 11096
= 7 0
imp 11098 89
all 11099
imp 11100 89
imp 11101 505
all 11102
imp 11103 89
all 11104
imp 11105 89
imp 97 11106
ind 11084
* 6 112
s 11109
* 11110 1
* 253 0
s 11112
= 11111 11113
imp 11114 89
all 11115
imp 11116 89
imp 11101 11117
all 11118
spec 11104 0 2033
spec 181 1 2033
imp 97 186
imp 251 11122
all 2659
spec 125 193 2033
spec 11124 0 11125
spec 11123 1 11126
mp 11101 11127 2033
spec 97 1 2033
mp 97 11128 11129
mp 180 11121 11130
intro 11131
dne 11132
intro 11133
gen 11134
mp 11119 11120 11135
intro 11136
intro 11137
mp 11107 11108 11138
spec 8076 5 8077
mp 102 11140 8079
mp 450 11141 2033
mp 204 2033 11142
= 7 632
imp 11144 89
all 11145
imp 11146 89
* 7560 17
s 11148
= 8874 11149
imp 11150 89
all 11151
imp 11152 89
imp 11147 11153
all 11154
imp 11155 89
all 11156
imp 11157 89
* 455 5
= 11159 9077
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
= 113 112
imp 11166 89
all 11167
imp 11168 89
* 585 5
= 11170 9088
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 8855 11177
imp 9025 11178
imp 7558 11179
imp 7551 11180
imp 7108 7608
imp 315 11182
all 11183
* 756 5
s 9113
= 11185 11186
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 450 11193
imp 7689 11194
imp 11184 11195
imp 7604 11196
all 11197
= 302 590
imp 11199 89
all 11200
imp 11201 89
= 59 761
imp 11203 89
all 11204
imp 11205 89
imp 434 11206
imp 315 11207
all 11208
* 789 5
* 6807 1
s 11211
= 11210 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 450 11219
imp 446 11220
imp 11209 11221
imp 11202 11222
all 11223
all 11224
spec 471 112 2033
spec 11225 17 11226
spec 11198 17 11227
spec 11181 5 11228
mp 430 11229 2033
mp 442 11230 2033
spec 92 17 2033
mp 11169 11231 11232
mp 811 11233 2033
= 7 634
imp 11235 89
all 11236
imp 11237 89
* 9218 17
s 11239
= 9250 11240
imp 11241 89
all 11242
imp 11243 89
imp 11238 11244
all 11245
imp 11246 89
all 11247
imp 11248 89
= 7 844
imp 11250 89
all 11251
imp 11252 89
* 7829 1
* 7860 17
s 11255
= 11254 11256
imp 11257 89
all 11258
imp 11259 89
imp 11253 11260
all 11261
imp 11262 89
all 11263
imp 11264 89
* 127 11240
+ 11266 17
* 9218 11267
s 11268
= 9250 11269
imp 11270 89
all 11271
imp 11272 89
imp 11238 11273
all 11274
* 17 9077
+ 11276 1
spec 11263 11277 2033
* 789 1
= 11279 5
imp 11280 89
all 11281
imp 11282 89
s 9323
* 8923 11284
* 112 11284
+ 11286 5
* 7560 11287
s 11288
= 1 11269
* 9218 1
s 11291
* 127 11292
+ 11293 1
* 9218 11294
s 11295
* 9220 11292
= 11296 11297
* 7860 1
s 11299
* 5 11300
+ 11301 1
* 7860 11302
s 11303
* 7860 5
s 11305
* 11306 11300
= 11304 11307
all 11308
spec 482 7560 2033
spec 11309 112 11310
spec 11298 5 11311
refl 11289
law 11313
subst 11290 11289 11285 11312 11314
= 1 127
imp 11316 89
* 9220 11240
= 9250 11318
imp 11319 89
all 11320
imp 11321 89
* 7860 435
s 11323
= 11279 11324
imp 11325 89
all 11326
imp 11327 89
* 11324 5
= 11279 11329
imp 11330 89
all 11331
imp 11332 89
imp 11328 11333
= 9170 17
imp 11335 89
all 11336
imp 11337 89
= 9170 69
imp 11339 89
all 11340
imp 11341 89
imp 11338 11342
all 11343
* 193 583
s 11345
spec 335 11346 2033
spec 11344 8923 11347
spec 11334 11284 11348
= 7 435
imp 11350 89
all 11351
imp 11352 89
= 11254 11324
imp 11354 89
all 11355
imp 11356 89
imp 9247 11357
spec 11358 1 2033
spec 209 127 8809
spec 338 1 2033
spec 337 127 11361
mp 11238 11362 2033
mp 2607 11360 11363
mp 11317 11364 2033
mp 11353 11359 11365
mp 9254 11349 11366
mp 11322 2033 11367
intro 11368
* 7860 112
s 11370
* 11324 11371
= 11254 11372
imp 11373 89
all 11374
imp 11375 89
subst 2780 1 127 2033 2932
* 844 761
s 11378
* 11379 1
= 11380 5
imp 11381 89
all 11382
imp 11383 89
* 11284 8923
= 1 11318
* 9220 1
* 1 9220
= 11387 11388
spec 66 8923 2033
spec 11389 11284 11390
refl 11285
law 11392
subst 11386 11285 11385 11391 11393
* 6777 1
= 11395 11240
imp 11396 89
all 11397
imp 11398 89
= 11380 11371
imp 11400 89
all 11401
imp 11402 89
* 11371 5
= 11380 11404
imp 11405 89
all 11406
imp 11407 89
imp 11403 11408
* 1022 794
s 11410
* 11411 1
= 11412 17
imp 11413 89
all 11414
imp 11415 89
= 11412 69
imp 11417 89
all 11418
imp 11419 89
imp 11416 11420
all 11421
spec 335 6748 2033
spec 11422 11284 11423
spec 11409 8923 11424
* 6748 17
= 11426 11284
spec 11397 17 2033
mp 11427 11428 2033
intro 11429
mp 11399 11425 11430
subst 11384 11385 11285 11394 11431
subst 11376 127 1 11377 11432
mp 11322 2033 11433
intro 11434
mp 11317 11369 11435
intro 11436
dne 11437
subst 11283 11285 11289 11315 11438
intro 11439
gen 11440
mp 11275 11278 11441
intro 11442
mp 11265 2033 11443
intro 11444
gen 11445
mp 11162 2033 11446
intro 11447
dne 11448
mp 11249 2033 11449
intro 11450
gen 11451
mp 11165 11234 11452
intro 11453
dne 11454
mp 11158 2033 11455
intro 11456
gen 11457
mp 11082 11143 11458
intro 11459
dne 11460
intro 11461
intro 11462
gen 11463
mp 11097 11139 11464
mp 11085 11089 11465
intro 11466
intro 11467
gen 11468
gen 11469
mp 514 11078 11470
intro 11471
s 148
* 17 11473
+ 11474 5
* 112 11475
s 11476
= 11477 1
* 17 17
* 5 11479
* 1 11480
* 1 17
+ 11482 3130
+ 11481 11483
+ 51 11484
s 419
* 11486 11473
= 1 11487
= 11487 1
+ 51 3130
+ 51 11482
* 11490 11491
+ 51 3132
+ 51 10128
* 11493 11494
= 11495 1
+ 11481 3130
+ 11491 11497
* 5 10132
+ 11499 3132
+ 11494 11500
= 11501 1
+ 11482 11497
+ 51 11503
+ 10128 11500
+ 51 11505
= 11506 302
+ 11499 1
+ 10128 11508
+ 10128 1
+ 11499 11510
= 11509 11511
+ 10151 8
+ 10151 1
+ 5 11514
= 11513 11515
all 11516
spec 34 11482 2033
spec 11517 11481 11518
spec 11512 3130 11519
refl 11504
law 11521
subst 11507 11503 11484 11520 11522
+ 11494 1
+ 51 11510
= 11524 11525
+ 2085 1
= 11527 10983
all 11528
spec 23 51 2033
spec 11529 11482 11530
spec 11526 11497 11531
subst 11502 11504 11485 11523 11532
* 51 11491
* 3130 11491
+ 11534 11535
* 51 11494
* 3132 11494
+ 11537 11538
= 11539 1
+ 11491 11535
+ 11494 11538
= 11542 11524
= 11538 1
+ 3130 11481
+ 3132 1
+ 1 3132
= 11546 11547
spec 15 3130 2033
spec 11548 11481 11549
* 3130 11482
+ 10448 11551
* 3132 51
* 3132 10128
+ 11553 11554
= 11555 1
+ 3130 11551
+ 3132 11554
= 11558 11546
= 11554 1
* 1 11479
* 5 11561
* 5 10131
* 17 11563
= 11564 1
* 64 11479
spec 10457 11479 10458
* 59 11479
* 69 10131
* 1 10131
= 11569 11570
= 70 11482
spec 66 5 2033
spec 11572 1 11573
refl 11568
law 11575
subst 11571 59 64 11574 11576
= 1 11569
spec 3156 1 3157
spec 84 11479 11579
subst 11578 11568 11562 11580 11576
subst 11565 11568 11566 11577 11581
subst 11565 11566 11481 11567 11582
* 17 11482
* 5 11584
* 112 10128
* 17 11586
= 11587 70
= 11586 1
* 11482 17
* 10128 1
* 5 324
= 11591 11592
spec 85 17 9999
spec 11593 17 11594
* 70 17
* 148 112
= 11597 3164
spec 3187 1 3188
refl 11596
law 11600
subst 11598 70 11482 11599 11601
= 1 11597
spec 10387 1 10388
spec 3155 17 11604
subst 11603 11596 11584 11605 11601
subst 11589 11596 11590 11602 11606
subst 11589 11590 11561 11595 11607
refl 11585
law 11609
subst 11588 11584 11561 11608 11610
spec 3198 11482 3199
subst 11560 11585 11562 11611 11612
subst 11560 11562 11481 11583 11613
refl 11557
law 11615
subst 11559 11551 11481 11614 11616
+ 1 11554
= 11555 11618
spec 53 3130 2033
refl 11552
law 11621
subst 11619 10448 3130 11620 11622
subst 11556 11557 11545 11617 11623
* 3132 302
+ 11553 3196
= 11625 11626
* 10153 8
* 10153 5
+ 11629 10381
= 11628 11630
all 11631
spec 74 3130 2033
spec 11632 51 11633
spec 11627 11482 11634
subst 11544 11552 11545 11624 11635
subst 11544 11545 11497 11550 11636
refl 11541
law 11638
subst 11543 11535 11497 11637 11639
+ 1 11538
= 11539 11641
= 11537 1
* 51 51
* 51 11482
+ 11644 11645
* 51 10128
+ 11644 11647
= 11648 1
+ 51 11645
+ 51 11647
= 11651 302
spec 56 11482 2033
refl 11650
law 11654
subst 11652 11645 11482 11653 11655
+ 1 11647
= 11648 11657
spec 56 51 2033
refl 11646
law 11660
subst 11658 11644 51 11659 11661
subst 11649 11650 11491 11656 11662
* 51 302
+ 11644 55
= 11664 11665
spec 10952 51 10953
spec 11666 11482 11667
subst 11643 11646 11491 11663 11668
refl 11536
law 11670
subst 11642 11534 11491 11669 11671
subst 11540 11541 11498 11640 11672
* 11493 1
+ 55 3196
= 11674 11675
spec 9667 3130 9668
spec 11676 11491 11677
subst 11496 11536 11498 11673 11678
subst 11496 11498 11485 11533 11679
* 11490 473
* 11493 11473
= 11682 11674
= 11473 1
+ 11482 51
+ 1 10128
= 11510 11686
spec 15 11482 2033
spec 11687 51 11688
s 11482
+ 10128 51
= 1 11691
= 11691 1
+ 11482 0
s 11694
+ 10128 0
s 11696
= 11697 193
add0 11482
law 11699
refl 11695
law 11701
subst 11698 11694 11482 11700 11702
addS 11482 0
law 11704
subst 11693 11695 11690 11703 11705
refl 11685
law 11707
subst 11692 11685 11690 11706 11708
= 11473 193
refl 473
law 11711
subst 11710 70 11482 11599 11712
subst 11684 11690 11685 11709 11713
subst 11684 11685 11491 11689 11714
refl 11681
law 11716
subst 11683 473 11491 11715 11717
* 1 11473
= 11487 11719
= 11486 1
+ 3130 51
spec 11548 51 11549
s 3130
+ 3132 51
= 1 11725
= 11725 1
+ 3130 0
s 11728
+ 3132 0
s 11730
= 11731 193
add0 3130
law 11733
refl 11729
law 11735
subst 11732 11728 3130 11734 11736
addS 3130 0
law 11738
subst 11727 11729 11724 11737 11739
refl 11722
law 11741
subst 11726 11722 11724 11740 11742
= 11486 193
refl 478
law 11745
subst 11744 69 3130 3189 11746
subst 11721 11724 11722 11743 11747
subst 11721 11722 11490 11723 11748
refl 479
law 11750
subst 11720 478 11490 11749 11751
subst 11489 11681 11492 11718 11752
subst 11489 11492 11485 11680 11753
subst 11488 479 11485 11754 11751
+ 11484 51
+ 10128 3132
+ 11499 11757
+ 11758 51
= 11759 1
+ 51 11483
+ 11481 11761
+ 11499 302
+ 51 11508
= 11763 11764
* 17 10156
+ 11766 8
+ 11766 1
+ 5 11768
= 11767 11769
all 11770
spec 34 11481 2033
spec 11771 51 11772
spec 11765 11483 11773
+ 11483 51
+ 11481 11775
+ 11757 51
+ 11499 11777
= 11778 11508
= 11777 1
+ 11482 11490
+ 10128 302
= 11782 11525
spec 11517 51 11518
spec 11783 3130 11784
+ 11482 11722
+ 10128 11725
= 11787 11510
refl 11786
law 11789
subst 11788 11722 11490 11723 11790
+ 11757 1
+ 10128 11546
= 11792 11793
+ 10151 5
+ 11795 1
= 11796 11513
all 11797
spec 23 11482 2033
spec 11798 3130 11799
spec 11794 51 11800
subst 11780 11786 11781 11791 11801
subst 11780 11781 11761 11785 11802
refl 11776
law 11804
subst 11779 11775 11761 11803 11805
+ 11758 1
+ 11499 11792
= 11807 11808
+ 11766 5
+ 11810 1
= 11811 11767
all 11812
spec 23 11481 2033
spec 11813 11483 11814
spec 11809 51 11815
subst 11760 11776 11762 11806 11816
subst 11760 11762 11485 11774 11817
s 11484
= 1 11759
+ 11484 0
s 11821
+ 11758 0
s 11823
= 11824 193
add0 11484
law 11826
refl 11822
law 11828
subst 11825 11821 11484 11827 11829
addS 11484 0
law 11831
subst 11760 11822 11819 11830 11832
refl 11756
law 11834
subst 11820 11756 11819 11833 11835
= 11477 193
= 11476 1
* 1 3130
+ 11839 5
+ 1 11840
* 17 11841
* 5 3132
+ 11843 17
+ 5 11844
* 112 11845
= 11846 1
* 17 11840
+ 70 11848
* 112 11844
+ 148 11850
= 11851 1
+ 11482 11848
+ 10128 11850
= 11854 11510
= 11850 1
* 17 11839
+ 11857 69
* 112 11843
+ 11859 419
= 11860 1
+ 11481 69
+ 11499 419
= 11863 11508
refl 11862
law 11865
subst 11864 69 3130 3189 11866
+ 1 419
= 11860 11868
= 11859 1
* 17 3130
* 1 11871
* 5 10841
= 11873 59
= 10841 1
* 3130 17
spec 3198 17 3199
* 69 17
= 10847 3164
refl 11878
law 11880
subst 11879 69 3130 3189 11881
= 1 10847
* 419 1
* 112 70
= 11884 11885
spec 10387 5 10388
spec 11886 17 11887
subst 11883 11878 11871 11888 11881
subst 11875 11878 11876 11882 11889
subst 11875 11876 11480 11877 11890
refl 11872
law 11892
subst 11874 11871 11480 11891 11893
* 11482 3130
spec 11593 3130 11594
* 70 3130
* 148 3132
= 11898 10130
refl 11897
law 11900
subst 11899 70 11482 11599 11901
= 1 11898
spec 3155 3130 11604
subst 11903 11897 11857 11904 11901
subst 11870 11897 11895 11902 11905
subst 11870 11895 11872 11896 11906
subst 11870 11872 11481 11894 11907
refl 11858
law 11909
subst 11869 11857 11481 11908 11910
subst 11861 11862 11497 11867 11911
+ 11843 1
* 112 11913
+ 11859 324
= 11914 11915
spec 10354 11839 10355
spec 11916 5 11917
subst 11856 11858 11497 11912 11918
refl 11853
law 11920
subst 11855 11848 11497 11919 11921
+ 1 11850
= 11851 11923
refl 11849
law 11925
subst 11924 70 11482 11599 11926
subst 11852 11853 11503 11922 11927
spec 10354 1 10355
spec 9514 11840 11929
subst 11847 11849 11503 11928 11930
subst 11847 11503 11484 11520 11931
= 11476 324
= 11475 1
+ 11840 1
+ 11844 5
= 11936 1
+ 11839 13
+ 11843 8
+ 5 11913
= 11939 11940
* 17 10153
+ 11942 8
+ 11942 1
+ 5 11944
= 11943 11945
all 11946
spec 34 11839 2033
spec 11947 1 11948
spec 11941 5 11949
+ 11839 8
+ 11843 18
= 11952 11913
refl 11951
law 11954
subst 11953 8 13 9710 11955
+ 11844 1
+ 11843 25
= 11957 11958
+ 11942 5
+ 11960 1
= 11961 11943
all 11962
spec 23 11839 2033
spec 11963 5 11964
spec 11959 1 11965
subst 11937 11951 11938 11956 11966
subst 11937 11938 11841 11950 11967
= 11475 13
= 11474 1
* 5 11491
* 17 11494
= 11972 1
+ 5 11839
spec 2087 11839 2088
* 5 11482
+ 9498 11976
* 17 10128
+ 9501 11978
= 11979 1
+ 5 11976
+ 17 11978
= 11982 25
= 11978 1
* 64 17
spec 10457 17 10458
* 59 17
* 69 112
= 11988 3164
refl 11987
law 11990
subst 11989 59 64 11574 11991
= 1 11988
spec 84 17 11579
subst 11993 11987 11976 11994 11991
subst 11984 11987 11985 11992 11995
subst 11984 11985 11839 11986 11996
refl 11981
law 11998
subst 11983 11976 11839 11997 11999
+ 1 11978
= 11979 12001
refl 11977
law 12003
subst 12002 9498 5 9524 12004
subst 11980 11981 11974 12000 12005
spec 9531 11482 9532
subst 11973 11977 11974 12006 12007
subst 11973 11974 11840 11975 12008
= 11474 70
refl 474
law 12011
subst 12010 473 11491 11715 12012
subst 11970 11971 11840 12009 12013
refl 475
law 12015
subst 11969 474 11840 12014 12016
subst 11934 11935 11841 11968 12017
refl 476
law 12019
subst 11933 475 11841 12018 12020
subst 11838 11842 11484 11932 12021
refl 477
law 12023
subst 11837 476 11484 12022 12024
subst 11478 11819 11756 11836 12025
subst 11478 11756 11485 11818 12026
subst 11478 11485 479 11755 12027
gen 12028
gen 12029
gen 12030
mp 483 11472 12031
intro 12032
* 6123 5
* 6748 1
s 12035
= 12034 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
= 58 435
imp 12044 89
all 12045
spec 7557 193 2033
spec 306 1 2033
mp 306 12047 12048
imp 706 186
imp 7409 12050
spec 11124 17 11125
spec 12051 112 12052
+ 193 5
= 12054 17
spec 492 5 2033
+ 6 17
= 12057 1
+ 51 13
+ 168 5
= 1 12060
= 12060 1
+ 51 17
+ 12063 5
= 12064 1
+ 51 18
= 12066 302
refl 10983
law 12068
subst 12067 8 13 9710 12069
+ 12063 1
+ 51 25
= 12071 12072
spec 11529 5 11530
spec 12073 1 12074
subst 12065 10983 12059 12070 12075
= 12060 13
refl 7
law 12078
subst 12077 6 2085 2108 12079
subst 12062 11527 12059 12076 12080
subst 12061 7 12059 12081 12079
+ 302 5
spec 11529 1 11530
spec 11528 5 12084
= 12057 42
= 6 1
+ 1 51
spec 15 1 2033
spec 14 51 12089
= 1 2032
= 2032 1
+ 1 0
s 12093
= 2095 193
add0 1
law 12096
refl 12094
law 12098
subst 12095 12093 1 12097 12099
addS 1 0
law 12101
subst 12092 12094 193 12100 12102
refl 12088
law 12104
subst 12091 12088 193 12103 12105
subst 12087 12088 302 12090 12106
refl 12054
law 12108
subst 12086 193 302 12107 12109
subst 12058 12083 12059 12085 12110
subst 12058 12059 7 12082 12111
subst 12058 7 17 2033 12112
mp 12055 12056 12113
intro 12114
mp 494 12053 12115
mp 1311 12116 2033
mp 8855 12049 12117
* 7711 5
s 11395
= 12119 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
* 6123 1
* 6122 6122
* 6122 12129
s 12130
= 12128 12131
imp 12132 89
all 12133
= 302 6122
imp 12135 89
all 12136
imp 12137 89
spec 417 451 2033
spec 4811 435 4812
mp 2069 12140 4814
mp 7604 12141 2033
mp 12138 12139 12142
* 634 761
s 12144
* 12145 5
s 11380
= 12146 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
* 632 17
* 632 7710
* 12155 12156
+ 12157 5
* 7711 12158
= 12159 12120
imp 12160 89
all 12161
imp 12162 89
* 369 6122
* 4577 12164
+ 12165 1
spec 12152 12166 2033
* 6123 12166
* 6748 12165
s 12169
= 12168 12170
spec 12161 12165 2033
= 12159 1
* 6123 12165
+ 12174 12128
* 7711 12157
+ 12176 12119
= 12177 1
+ 12174 12131
* 7710 7710
* 7710 12180
s 12181
+ 12176 12182
= 12183 1
* 584 12165
s 12185
+ 12174 12186
* 6686 12157
s 12188
+ 12176 12189
= 12190 1
+ 6123 584
* 12192 12165
s 12193
+ 7711 6686
* 12195 12157
s 12196
* 1 12157
s 12198
= 12197 12199
= 1 6777
= 6777 1
+ 369 168
* 12203 583
s 12204
+ 632 369
* 12206 590
s 12207
= 12208 1
+ 6122 584
s 12210
= 1 12195
+ 7711 1
+ 7710 1
s 12214
= 12213 12215
spec 11 6122 2033
spec 12216 584 12217
refl 12192
law 12219
subst 12212 12192 12211 12218 12220
= 12208 193
* 12206 1
+ 642 374
= 12223 12224
+ 634 5
* 12226 1
+ 5048 59
= 12227 12228
all 12229
spec 80 369 2033
spec 12230 168 12231
spec 12225 583 12232
refl 12205
law 12234
subst 12222 12204 12210 12233 12235
subst 12209 12211 12192 12221 12236
s 4101
= 6777 12238
+ 369 17
s 12240
= 1 12206
addS 369 17
law 12243
refl 12203
law 12245
subst 12242 12203 12241 12244 12246
= 634 193
+ 632 112
= 1 12249
refl 12240
law 12251
subst 12250 12240 127 2033 12252
refl 632
law 12254
subst 12248 127 12240 12253 12255
subst 9674 12241 12203 12247 12256
refl 6748
law 12258
subst 12239 632 12203 12257 12259
subst 12202 12205 12192 12237 12260
subst 12201 6748 12192 12261 12259
refl 12194
law 12263
subst 12200 12192 6748 12262 12264
+ 12174 12185
s 12266
+ 12176 12188
s 12268
= 12269 193
= 1 12196
* 12195 1
* 7711 1
* 6686 1
+ 12273 12274
= 12272 12275
+ 12145 5
* 12277 1
* 12145 1
+ 12279 59
= 12278 12280
all 12281
spec 80 6123 2033
spec 12282 584 12283
spec 12276 12165 12284
refl 12193
law 12286
subst 12271 12193 12266 12285 12287
refl 12267
law 12289
subst 12270 12266 12193 12288 12290
addS 12174 12185
law 12292
subst 12191 12267 12194 12291 12293
subst 12191 12194 12170 12265 12294
+ 12176 193
= 12183 12296
= 1 12188
= 12188 1
* 168 4577
* 583 12164
* 12300 12301
* 590 12156
* 1 12303
= 12304 12181
* 369 12155
= 1 12306
= 12306 1
* 369 267
* 632 5874
= 12310 642
refl 12309
law 12312
subst 12311 267 583 2033 12313
+ 11843 10128
+ 3130 12315
+ 5 12316
= 1 12310
= 12310 1
+ 5 3130
* 10295 12320
* 9645 10134
= 12322 1
+ 12320 12315
+ 10134 1
+ 17 11546
= 12325 12326
spec 9405 3130 9406
spec 12327 12315 12328
* 51 12320
* 112 12320
+ 12330 12331
* 51 10134
* 127 10134
+ 12333 12334
= 12335 1
+ 12320 12331
+ 10134 12334
= 12338 12325
= 12334 1
+ 10128 11843
+ 1 10151
= 11514 12342
spec 15 10128 2033
spec 12343 11843 12344
* 112 3130
+ 148 12346
* 127 3132
+ 146 12348
= 12349 1
+ 10128 12346
+ 10151 12348
= 12352 11514
= 12348 1
* 5 419
* 17 2690
= 12356 70
refl 12355
law 12358
subst 12357 419 3132 10547 12359
* 10128 17
* 10151 1
* 17 2778
= 12362 12363
spec 3156 112 3157
spec 12364 17 12365
* 148 17
* 146 112
= 12368 3164
refl 12367
law 12370
subst 12369 148 10128 10882 12371
= 1 12368
* 146 1
* 127 70
= 12374 12375
spec 10857 5 10858
spec 12376 17 12377
subst 12373 12367 12346 12378 12371
subst 12354 12367 12361 12372 12379
subst 12354 12361 12355 12366 12380
subst 12354 12355 11843 12360 12381
refl 12351
law 12383
subst 12353 12346 11843 12382 12384
+ 1 12348
= 12349 12386
refl 12347
law 12388
subst 12387 148 10128 10882 12389
subst 12350 12351 12341 12385 12390
* 127 25
+ 146 2778
= 12392 12393
* 435 8
+ 3160 9661
= 12395 12396
all 12397
spec 74 112 2033
spec 12398 5 12399
spec 12394 3130 12400
subst 12340 12347 12341 12391 12401
subst 12340 12341 12315 12345 12402
refl 12337
law 12404
subst 12339 12331 12315 12403 12405
+ 1 12334
= 12335 12407
= 12333 1
* 51 3130
+ 233 12410
+ 5222 10927
= 12412 1
+ 5 12410
+ 17 10927
= 12415 25
spec 56 3130 2033
refl 12414
law 12418
subst 12416 12410 3130 12417 12419
+ 1 10927
= 12412 12421
refl 12411
law 12423
subst 12422 233 5 10941 12424
subst 12413 12414 12320 12420 12425
spec 10948 3130 10954
subst 12409 12411 12320 12426 12427
refl 12332
law 12429
subst 12408 12330 12320 12428 12430
subst 12336 12337 12324 12406 12431
spec 11049 12320 11050
subst 12323 12332 12324 12432 12433
subst 12323 12324 12317 12329 12434
* 10295 267
* 9645 5874
= 12437 11047
= 5874 1
* 12063 5
* 10295 17
= 12441 1
+ 233 69
+ 5222 419
= 12444 1
+ 5 69
+ 17 419
= 12447 25
refl 12446
law 12449
subst 12448 69 3130 3189 12450
= 12444 11868
refl 12443
law 12453
subst 12452 233 5 10941 12454
subst 12445 12446 12320 12451 12455
= 11028 11031
spec 9667 17 9668
spec 12457 5 12458
subst 12442 12443 12320 12456 12459
= 5874 11482
= 369 1
spec 7224 51 7225
= 1 1863
= 1863 1
= 10506 193
add0 17
law 12467
refl 2097
law 12469
subst 12466 2096 17 12468 12470
addS 17 0
law 12472
subst 12465 2097 168 12471 12473
refl 1858
law 12475
subst 12464 1858 168 12474 12476
subst 12462 1858 12063 12463 12477
refl 267
law 12479
subst 12461 168 12063 12478 12480
subst 12439 12440 12320 12460 12481
refl 12436
law 12483
subst 12438 267 12320 12482 12484
* 1 5874
= 12310 12486
subst 12487 369 10295 10519 12313
subst 12319 12436 12321 12485 12488
subst 12319 12321 12317 12435 12489
subst 12318 12309 12317 12490 12313
+ 5 10128
* 12063 12492
+ 17 10151
* 10295 12494
= 12495 1
+ 3130 11843
+ 12492 12497
+ 3132 11942
+ 12494 12499
= 12500 1
+ 10128 12497
+ 5 12502
+ 10151 12499
+ 17 12504
= 12505 25
= 12504 1
+ 3130 12341
+ 10151 11942
+ 3132 12509
= 12510 11546
refl 12508
law 12512
subst 12511 12341 12315 12345 12513
+ 10151 11546
+ 3132 11514
= 12515 12516
+ 10266 8
+ 10266 1
+ 5 12519
= 12518 12520
all 12521
spec 34 10128 2033
spec 12522 3130 12523
spec 12517 11843 12524
subst 12507 12508 12316 12514 12525
refl 12503
law 12527
subst 12506 12502 12316 12526 12528
+ 12494 1
+ 17 11514
= 12530 12531
spec 9405 10128 9406
spec 12532 12497 12533
subst 12501 12503 12317 12529 12534
* 51 12492
* 17 12492
+ 12536 12537
* 51 12494
* 112 12494
+ 12539 12540
= 12541 1
+ 12492 12537
+ 12494 12540
= 12544 12530
= 12540 1
+ 69 11978
* 112 10151
+ 419 12548
= 12549 1
+ 3130 11978
+ 3132 12548
= 12552 11546
= 12548 1
* 3130 112
spec 3198 112 3199
* 419 127
= 12557 9994
refl 11988
law 12559
subst 12558 69 3130 3189 12560
= 1 12557
spec 11886 112 11887
subst 12562 11988 11978 12563 12560
subst 12554 11988 12555 12561 12564
subst 12554 12555 11843 12556 12565
refl 12551
law 12567
subst 12553 11978 11843 12566 12568
+ 1 12548
= 12549 12570
refl 12547
law 12572
subst 12571 69 3130 3189 12573
subst 12550 12551 12497 12569 12574
* 112 25
+ 419 324
= 12576 12577
spec 10354 5 10355
spec 12578 10128 12579
subst 12546 12547 12497 12575 12580
refl 12543
law 12582
subst 12545 12537 12497 12581 12583
+ 1 12540
= 12541 12585
= 12539 1
+ 233 11647
* 51 10151
+ 5222 12589
= 12590 1
+ 5 11647
+ 17 12589
= 12593 25
spec 56 10128 2033
refl 12592
law 12596
subst 12594 11647 10128 12595 12597
+ 1 12589
= 12590 12599
refl 12588
law 12601
subst 12600 233 5 10941 12602
subst 12591 12592 12492 12598 12603
spec 10948 10128 10954
subst 12587 12588 12492 12604 12605
refl 12538
law 12607
subst 12586 12536 12492 12606 12608
subst 12542 12543 12498 12584 12609
spec 12457 12492 12458
subst 12496 12538 12498 12610 12611
subst 12496 12498 12317 12535 12612
* 12063 4577
* 10295 12155
= 12615 11028
= 12155 1
* 10295 5
* 9645 17
= 12619 1
+ 233 148
+ 5222 146
= 12622 1
+ 5 148
+ 17 146
= 12625 25
refl 12624
law 12627
subst 12626 148 10128 10882 12628
+ 1 146
= 12622 12630
refl 12621
law 12632
subst 12631 233 5 10941 12633
subst 12623 12624 12492 12629 12634
spec 11049 5 11050
subst 12620 12621 12492 12635 12636
= 12155 11482
refl 4577
law 12639
subst 12638 369 10295 10519 12640
subst 12617 12618 12492 12637 12641
refl 12614
law 12643
subst 12616 4577 12492 12642 12644
* 1 12155
= 12306 12646
refl 12300
law 12648
subst 12647 168 12063 12478 12649
subst 12308 12614 12493 12645 12650
subst 12308 12493 12317 12613 12651
subst 12308 12317 12309 12491 12652
subst 12308 12309 6122 12314 12653
subst 12307 12300 6122 12654 12649
* 7710 1
= 12656 12181
= 1 12303
= 12303 1
* 583 369
* 12660 6122
* 590 632
* 12662 7710
* 1 7710
= 12663 12664
spec 4115 369 4116
refl 12661
law 12667
subst 12665 12660 6122 12666 12668
= 1 12663
* 12662 1
* 590 642
= 12671 12672
spec 4146 369 4147
spec 12673 6122 12674
subst 12670 12661 12301 12675 12668
subst 12659 12661 12129 12669 12676
refl 12301
law 12678
subst 12658 12301 12129 12677 12679
refl 12130
law 12681
subst 12657 12129 12301 12680 12682
subst 12305 6122 12300 12655 12683
* 12155 1
* 6686 12685
* 12306 3112
= 12686 12687
* 6732 59
* 761 1
* 639 12690
= 12689 12691
all 12692
* 5060 59
* 948 70
= 12694 12695
all 12696
all 12697
spec 425 168 2033
spec 12698 583 12699
spec 12693 4577 12700
spec 12688 12164 12701
subst 12299 12302 12130 12684 12702
refl 12185
law 12704
subst 12298 12185 12130 12703 12705
refl 12179
law 12707
subst 12297 12130 12185 12706 12708
subst 12184 12187 12170 12295 12709
+ 12176 1
= 12177 12711
refl 12175
law 12713
subst 12712 12128 12131 2033 12714
subst 12178 12179 12170 12710 12715
+ 12157 1
* 7711 12717
+ 12176 12273
= 12718 12719
* 12145 8
+ 12146 12279
= 12721 12722
all 12723
spec 74 6123 2033
spec 12724 12165 12725
spec 12720 1 12726
subst 12173 12175 12170 12716 12727
mp 12171 12172 12728
intro 12729
mp 12163 12167 12730
intro 12731
mp 12154 2033 12732
intro 12733
gen 12734
mp 12134 12143 12735
intro 12736
dne 12737
mp 12127 2033 12738
intro 12739
gen 12740
mp 12046 12118 12741
intro 12742
dne 12743
mp 12043 2033 12744
intro 12745
gen 12746
mp 449 2033 12747
intro 12748
dne 12749
intro 12750
intro 12751
intro 12752
intro 12753
gen 12754
gen 12755
gen 12756
gen 12757
mp 472 12033 12758
intro 12759
* 2690 69
= 12761 1
* 112 83
* 112 69
* 127 12764
= 12765 1
* 112 10456
* 146 148
= 1 12768
spec 12376 70 12377
refl 421
law 12771
subst 12769 421 12767 12770 12772
= 12765 2778
= 12764 1
* 17 148
= 1 12776
= 12776 1
= 12776 70
refl 10456
law 12780
subst 12779 70 11482 11599 12781
subst 12778 11976 11839 11997 12782
subst 12777 10456 11839 12783 12781
* 17 64
= 12346 1
* 1 69
= 12355 59
refl 12787
law 12789
subst 12788 69 3130 3189 12790
* 11482 5
spec 11593 5 11594
* 70 5
= 12367 11482
refl 12794
law 12796
subst 12795 70 11482 11599 12797
= 1 12367
spec 3155 5 11604
subst 12799 12794 12785 12800 12797
subst 12786 12794 12792 12798 12801
subst 12786 12792 12787 12793 12802
subst 12786 12787 11839 12791 12803
= 12764 324
refl 83
law 12806
subst 12805 59 64 11574 12807
subst 12775 12785 11839 12804 12808
subst 12775 11839 10456 12784 12809
refl 12763
law 12811
subst 12774 83 10456 12810 12812
subst 12766 12767 421 12773 12813
spec 10856 59 10859
subst 12762 12763 421 12814 12815
gen 12816
gen 12817
gen 12818
gen 12819
mp 426 12760 12820
intro 12821
spec 408 1 2033
mp 315 12823 2033
* 17 11479
s 12825
= 975 12826
imp 12827 89
all 12828
imp 12829 89
s 59
* 6 12831
= 12832 412
spec 12828 12831 2033
s 64
* 193 12835
* 1 1
* 1 12837
s 12838
= 12836 12839
subst 2692 5 193 2033 2776
* 6 5
s 12842
* 6367 12843
= 12844 1
+ 12837 12838
+ 12837 12846
+ 12837 12847
+ 1 12848
+ 1 12849
+ 1 12850
+ 51 12851
+ 51 12852
* 193 193
* 193 12854
s 12855
* 6 6
* 6 12857
s 12858
= 1 12859
= 12859 1
+ 12852 51
+ 410 411
+ 410 12863
+ 410 12864
+ 5 12865
+ 5 12866
+ 5 12867
+ 51 12868
+ 12869 51
= 12870 1
+ 12851 51
+ 51 12872
+ 12868 51
+ 51 12874
= 12875 302
= 12874 1
+ 51 12850
+ 1 12878
spec 10984 12850 10986
+ 12850 51
+ 1 12881
+ 12867 51
+ 5 12883
= 12884 8
= 12883 1
+ 51 12849
+ 1 12887
spec 10984 12849 10986
+ 12849 51
+ 1 12890
+ 12866 51
+ 5 12892
= 12893 8
= 12892 1
+ 51 12848
+ 1 12896
spec 10984 12848 10986
+ 12848 51
+ 1 12899
+ 12865 51
+ 5 12901
= 12902 8
= 12901 1
+ 51 12847
+ 12837 12905
+ 410 302
+ 410 1
+ 51 12908
= 12907 12909
+ 11479 8
+ 11479 1
+ 5 12912
= 12911 12913
all 12914
spec 34 12837 2033
spec 12915 51 12916
spec 12910 12847 12917
+ 12847 51
+ 12837 12919
+ 12864 51
+ 410 12921
= 12922 12908
= 12921 1
+ 51 12846
+ 12837 12925
spec 12910 12846 12917
+ 12846 51
+ 12837 12928
+ 12863 51
+ 410 12930
= 12931 12908
= 12930 1
+ 51 12838
+ 12837 12934
spec 12910 12838 12917
+ 12838 51
+ 12837 12937
+ 411 51
+ 410 12939
= 12940 12908
+ 411 1
+ 1 411
= 12942 12943
spec 15 12838 2033
spec 12944 51 12945
refl 12938
law 12947
subst 12941 12937 12934 12946 12948
+ 12863 1
+ 410 12942
= 12950 12951
+ 11479 5
+ 12953 1
= 12954 12911
all 12955
spec 23 12837 2033
spec 12956 12838 12957
spec 12952 51 12958
subst 12933 12938 12935 12949 12959
subst 12933 12935 12925 12936 12960
refl 12929
law 12962
subst 12932 12928 12925 12961 12963
+ 12864 1
+ 410 12950
= 12965 12966
spec 12956 12846 12957
spec 12967 51 12968
subst 12924 12929 12926 12964 12969
subst 12924 12926 12905 12927 12970
refl 12920
law 12972
subst 12923 12919 12905 12971 12973
+ 12865 1
+ 410 12965
= 12975 12976
spec 12956 12847 12957
spec 12977 51 12978
subst 12904 12920 12906 12974 12979
subst 12904 12906 12896 12918 12980
refl 12900
law 12982
subst 12903 12899 12896 12981 12983
+ 12866 1
+ 5 12975
= 12985 12986
spec 22 12848 9447
spec 12987 51 12988
subst 12895 12900 12897 12984 12989
subst 12895 12897 12887 12898 12990
refl 12891
law 12992
subst 12894 12890 12887 12991 12993
+ 12867 1
+ 5 12985
= 12995 12996
spec 22 12849 9447
spec 12997 51 12998
subst 12886 12891 12888 12994 12999
subst 12886 12888 12878 12889 13000
refl 12882
law 13002
subst 12885 12881 12878 13001 13003
+ 12868 1
+ 5 12995
= 13005 13006
spec 22 12850 9447
spec 13007 51 13008
subst 12877 12882 12879 13004 13009
subst 12877 12879 12852 12880 13010
refl 12873
law 13012
subst 12876 12872 12852 13011 13013
+ 12869 1
+ 51 13005
= 13015 13016
spec 11529 12851 11530
spec 13017 51 13018
subst 12871 12873 12853 13014 13019
s 12852
= 1 12870
+ 12852 0
s 13023
+ 12869 0
s 13025
= 13026 193
add0 12852
law 13028
refl 13024
law 13030
subst 13027 13023 12852 13029 13031
addS 12852 0
law 13033
subst 12871 13024 13021 13032 13034
refl 12862
law 13036
subst 13022 12862 13021 13035 13037
= 12859 193
= 12858 1
+ 1 12837
+ 1 13041
+ 51 13042
* 302 13043
+ 5 410
+ 5 13045
+ 51 13046
* 2085 13047
= 13048 1
+ 1 12847
+ 13043 13050
+ 5 12864
+ 13047 13052
= 13053 1
+ 13042 13050
+ 51 13055
+ 13046 13052
+ 51 13057
= 13058 302
= 13057 1
+ 13041 13050
+ 1 13061
+ 13045 13052
+ 5 13063
= 13064 8
= 13063 1
+ 12837 13050
+ 1 13067
+ 410 13052
+ 5 13069
= 13070 8
+ 410 8
+ 5 12908
= 13072 13073
spec 12915 1 12916
spec 13074 12847 13075
refl 13068
law 13077
subst 13071 13067 12849 13076 13078
+ 13045 1
= 13080 13073
spec 22 12837 9447
spec 13081 13050 13082
subst 13066 13068 12850 13079 13083
refl 13062
law 13085
subst 13065 13061 12850 13084 13086
+ 13046 1
+ 5 13080
= 13088 13089
spec 22 13041 9447
spec 13090 13050 13091
subst 13060 13062 12851 13087 13092
refl 13056
law 13094
subst 13059 13055 12851 13093 13095
+ 13047 1
+ 51 13088
= 13097 13098
spec 11529 13042 11530
spec 13099 13050 13100
subst 13054 13056 12852 13096 13101
* 51 13043
* 1 13043
+ 13103 13104
* 51 13047
* 5 13047
+ 13106 13107
= 13108 1
+ 13043 13104
+ 13047 13107
= 13111 13097
= 13107 1
* 1 13042
+ 52 13114
* 5 13046
+ 9498 13116
= 13117 1
+ 1 13114
+ 5 13116
= 13120 8
= 13116 1
* 1 13041
+ 12837 13123
* 5 13045
+ 410 13125
= 13126 12908
* 5 8
+ 410 59
= 13128 13129
spec 73 1 9552
spec 13130 12837 13131
refl 13124
law 13133
subst 13127 13123 12846 13132 13134
spec 13130 13041 13131
subst 13122 13124 12847 13135 13136
refl 13119
law 13138
subst 13121 13114 12847 13137 13139
+ 1 13116
= 13117 13141
refl 13115
law 13143
subst 13142 52 1 9560 13144
subst 13118 13119 13050 13140 13145
spec 9567 13042 9568
subst 13113 13115 13050 13146 13147
refl 13110
law 13149
subst 13112 13104 13050 13148 13150
+ 1 13107
= 13108 13152
= 13106 1
* 51 13042
+ 11644 13155
* 51 13046
+ 11644 13157
= 13158 1
+ 51 13155
+ 51 13157
= 13161 302
= 13157 1
* 51 13041
+ 55 13164
* 51 13045
+ 233 13166
= 13167 1
+ 1 13164
+ 5 13166
= 13170 8
= 13166 1
* 51 12837
+ 55 13173
* 51 410
+ 233 13175
= 13176 1
+ 1 13173
+ 5 13175
= 13179 8
spec 56 12837 2033
refl 13178
law 13182
subst 13180 13173 12837 13181 13183
+ 1 13175
= 13176 13185
refl 13174
law 13187
subst 13186 55 1 10059 13188
subst 13177 13178 13041 13184 13189
spec 10952 1 10953
spec 10951 12837 13191
subst 13172 13174 13041 13190 13192
refl 13169
law 13194
subst 13171 13164 13041 13193 13195
+ 1 13166
= 13167 13197
refl 13165
law 13199
subst 13198 55 1 10059 13200
subst 13168 13169 13042 13196 13201
spec 10951 13041 13191
subst 13163 13165 13042 13202 13203
refl 13160
law 13205
subst 13162 13155 13042 13204 13206
+ 1 13157
= 13158 13208
refl 13156
law 13210
subst 13209 11644 51 11659 13211
subst 13159 13160 13043 13207 13212
spec 11666 13042 11667
subst 13154 13156 13043 13213 13214
refl 13105
law 13216
subst 13153 13103 13043 13215 13217
subst 13109 13110 13051 13151 13218
spec 9667 1 9668
spec 9666 13043 13220
subst 13049 13105 13051 13219 13221
subst 13049 13051 12852 13102 13222
* 302 12854
* 2085 12857
= 13225 9664
= 12857 1
* 302 302
* 2085 2085
= 13229 1
+ 302 13041
spec 11528 13041 12084
* 1 302
+ 11664 13233
* 51 2085
* 5 2085
+ 13235 13236
= 13237 1
+ 302 13233
+ 2085 13236
= 13240 11527
= 13236 1
+ 52 12837
+ 9498 410
+ 1 410
= 13244 13245
refl 13243
law 13247
subst 13246 52 1 9560 13248
spec 9567 1 9568
subst 13242 13243 13041 13249 13250
refl 13239
law 13252
subst 13241 13233 13041 13251 13253
+ 1 13236
= 13237 13255
= 13235 1
+ 11644 233
= 13258 1
+ 51 55
+ 51 233
= 13261 302
refl 13260
law 13263
subst 13262 55 1 10059 13264
+ 1 233
= 13258 13266
refl 11665
law 13268
subst 13267 11644 51 11659 13269
subst 13259 13260 302 13265 13270
spec 11666 1 11667
subst 13257 11665 302 13271 13272
refl 13234
law 13274
subst 13256 11664 302 13273 13275
subst 13238 13239 13231 13254 13276
spec 9666 302 13220
subst 13230 13234 13231 13277 13278
subst 13230 13231 13043 13232 13279
* 302 193
* 2085 6
= 13282 9664
refl 13281
law 13284
subst 13283 193 302 12107 13285
* 1 6
= 12857 13287
refl 12854
law 13289
subst 13288 193 302 12107 13290
subst 13227 13281 13228 13286 13291
subst 13227 13228 13043 13280 13292
refl 13224
law 13294
subst 13226 12854 13043 13293 13295
* 1 12857
= 12858 13297
refl 12855
law 13299
subst 13298 193 302 12107 13300
subst 13040 13224 13044 13296 13301
subst 13040 13044 12852 13223 13302
refl 12856
law 13304
subst 13039 12855 12852 13303 13305
subst 12861 13021 12862 13038 13306
subst 12861 12862 12853 13020 13307
subst 12860 12856 12853 13308 13305
+ 51 302
+ 51 13041
* 13310 13311
+ 51 2085
+ 51 13045
* 13313 13314
= 13315 1
+ 1 13050
+ 51 13317
+ 13311 13318
+ 5 13052
+ 51 13320
+ 13314 13321
= 13322 1
+ 13041 13318
+ 51 13324
+ 13045 13321
+ 51 13326
= 13327 302
= 13326 1
+ 12837 13318
+ 1 13330
+ 410 13321
+ 5 13332
= 13333 8
= 13332 1
+ 12837 13317
+ 51 13336
+ 410 13320
+ 51 13338
= 13339 302
= 13338 1
spec 13074 13050 13075
subst 13341 13068 12850 13079 13342
refl 13337
law 13344
subst 13340 13336 12850 13343 13345
spec 12910 13317 12917
subst 13335 13337 12878 13346 13347
refl 13331
law 13349
subst 13334 13330 12878 13348 13350
spec 13081 13318 13082
subst 13329 13331 12879 13351 13352
subst 13329 12879 12852 12880 13353
refl 13325
law 13355
subst 13328 13324 12852 13354 13356
+ 13314 1
+ 51 13080
= 13358 13359
spec 11529 13041 11530
spec 13360 13318 13361
subst 13323 13325 12853 13357 13362
* 51 13311
* 302 13311
+ 13364 13365
* 51 13314
* 2085 13314
+ 13367 13368
= 13369 1
+ 13311 13365
+ 13314 13368
= 13372 13358
= 13368 1
+ 1 12846
+ 13311 13375
+ 5 12863
+ 13314 13377
= 13378 1
+ 13041 13375
+ 51 13380
+ 13045 13377
+ 51 13382
= 13383 302
= 13382 1
+ 12837 13375
+ 1 13386
+ 410 13377
+ 5 13388
= 13389 8
spec 13074 12846 13075
refl 13387
law 13392
subst 13390 13386 13050 13391 13393
spec 13081 13375 13082
subst 13385 13387 13317 13394 13395
refl 13381
law 13397
subst 13384 13380 13317 13396 13398
spec 13360 13375 13361
subst 13379 13381 13318 13399 13400
* 1 13311
+ 13364 13402
* 5 13314
+ 13367 13404
= 13405 1
+ 13311 13402
+ 13314 13404
= 13408 13358
= 13404 1
+ 52 13123
+ 9498 13125
= 13412 1
+ 1 13123
+ 5 13125
= 13415 8
refl 13414
law 13417
subst 13416 13123 12846 13132 13418
+ 1 13125
= 13412 13420
refl 13411
law 13422
subst 13421 52 1 9560 13423
subst 13413 13414 13375 13419 13424
spec 9567 13041 9568
subst 13410 13411 13375 13425 13426
refl 13407
law 13428
subst 13409 13402 13375 13427 13429
+ 1 13404
= 13405 13431
= 13367 1
+ 11644 13164
+ 11644 13166
= 13435 1
+ 51 13164
+ 51 13166
= 13438 302
refl 13437
law 13440
subst 13439 13164 13041 13193 13441
= 13435 13197
refl 13434
law 13444
subst 13443 11644 51 11659 13445
subst 13436 13437 13311 13442 13446
spec 11666 13041 11667
subst 13433 13434 13311 13447 13448
refl 13403
law 13450
subst 13432 13364 13311 13449 13451
subst 13406 13407 13376 13430 13452
spec 9666 13311 13220
subst 13374 13403 13376 13453 13454
subst 13374 13376 13318 13401 13455
refl 13371
law 13457
subst 13373 13365 13318 13456 13458
+ 1 13368
= 13369 13460
refl 13366
law 13462
subst 13461 13364 13311 13449 13463
subst 13370 13371 13319 13459 13464
* 13313 1
+ 55 9664
= 13466 13467
spec 9667 302 9668
spec 13468 13311 13469
subst 13316 13366 13319 13465 13470
subst 13316 13319 12853 13363 13471
* 193 1
s 13473
* 13310 13474
* 13313 12843
= 13476 13466
= 12843 1
+ 13041 51
+ 13045 51
= 13480 1
+ 51 12837
+ 1 13482
spec 10984 12837 10986
+ 12837 51
+ 1 13485
+ 410 51
+ 5 13487
= 13488 8
= 12908 13245
spec 15 12837 2033
spec 13490 51 13491
refl 13486
law 13493
subst 13489 13485 13482 13492 13494
spec 13081 51 13082
subst 13481 13486 13483 13495 13496
subst 13481 13483 13311 13484 13497
s 13041
= 1 13480
+ 13041 0
s 13501
+ 13045 0
s 13503
= 13504 193
add0 13041
law 13506
refl 13502
law 13508
subst 13505 13501 13041 13507 13509
addS 13041 0
law 13511
subst 13481 13502 13499 13510 13512
refl 13479
law 13514
subst 13500 13479 13499 13513 13515
= 12843 193
= 12842 1
* 302 1
* 2085 5
= 13520 1
+ 55 12837
+ 233 410
= 13523 13245
refl 13522
law 13525
subst 13524 55 1 10059 13526
spec 9666 1 13220
subst 13521 13522 13041 13527 13528
= 12842 64
refl 13473
law 13531
subst 13530 193 302 12107 13532
subst 13518 13519 13041 13529 13533
refl 13474
law 13535
subst 13517 13473 13041 13534 13536
subst 13478 13499 13479 13516 13537
subst 13478 13479 13311 13498 13538
refl 13475
law 13540
subst 13477 13474 13311 13539 13541
* 1 12843
= 12844 13543
s 193
= 6367 1
+ 302 51
+ 2085 51
= 13548 1
+ 51 12088
+ 51 2032
= 13551 302
refl 13550
law 13553
subst 13552 12088 302 12090 13554
spec 11528 51 12084
subst 13549 13550 13310 13555 13556
s 302
= 1 13548
+ 302 0
s 13560
+ 2085 0
s 13562
= 13563 193
add0 302
law 13565
refl 13561
law 13567
subst 13564 13560 302 13566 13568
addS 302 0
law 13570
subst 13549 13561 13558 13569 13571
refl 13547
law 13573
subst 13559 13547 13558 13572 13574
= 6367 193
refl 13545
law 13577
subst 13576 193 302 12107 13578
subst 13546 13558 13547 13575 13579
subst 13546 13547 13310 13557 13580
* 13545 13474
refl 13582
law 13583
subst 13544 13545 13310 13581 13584
subst 12845 13475 13312 13542 13585
subst 12845 13312 12853 13472 13586
subst 12845 12853 12856 13309 13587
subst 12840 193 5 12841 13588
mp 12833 12834 13589
intro 13590
mp 12830 2033 13591
intro 13592
gen 13593
mp 196 12824 13594
intro 13595
dne 13596
intro 13597
gen 13598
mp 418 12822 13599
intro 13600
spec 198 1 2033
spec 3043 1 3044
mp 315 13603 2033
subst 2780 1 0 2033 2932
mp 3041 13604 13605
intro 13606
mp 192 13602 13607
intro 13608
gen 13609
mp 409 13601 13610
intro 13611
imp 396 89
all 13613
= 8097 17
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 687 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
* 193 5
spec 386 13625 2033
spec 13624 17 13626
imp 695 89
all 13628
imp 13629 89
spec 13628 1 2033
imp 8104 695
* 452 1
+ 13633 5
= 13634 583
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 5839 13639
imp 13640 89
imp 13641 5848
all 13642
= 389 590
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 257 13648
imp 13649 89
= 590 259
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 257 13655
imp 13656 89
imp 13650 13657
all 13658
all 13659
spec 400 112 2033
spec 13660 17 13661
spec 13643 5 13662
spec 13632 1 13663
mp 396 13664 2033
mp 266 13631 13665
intro 13666
mp 13630 2033 13667
intro 13668
gen 13669
mp 13614 13627 13670
intro 13671
dne 13672
gen 13673
gen 13674
gen 13675
mp 407 13612 13676
intro 13677
mp 395 2033 8243
intro 13679
dne 13680
mp 257 2033 13681
mp 393 2033 2033
intro 13683
intro 13684
mp 395 2033 13685
intro 13686
dne 13687
spec 535 1 2033
= 1 8256
subst 13690 389 127 2033 8264
subst 2689 389 259 8265 13691
mp 260 13689 13692
intro 13693
mp 537 2033 13694
intro 13695
gen 13696
mp 392 13688 13697
intro 13698
dne 13699
mp 263 13682 13700
intro 13701
intro 13702
gen 13703
gen 13704
gen 13705
gen 13706
mp 401 13678 13707
intro 13708
= 375 168
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 373 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 385 13719
all 13720
= 7 168
imp 13722 89
all 13723
imp 13724 89
+ 975 5
= 13726 0
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13725 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
ind 385
+ 58 0
= 13738 0
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 306 13743
imp 13744 89
spec 13734 0 2033
mp 306 2033 12048
* 193 0
+ 13748 0
= 13749 0
spec 13740 0 2033
* 6 0
+ 13752 0
= 13753 1
mul0 193
law 13755
add0 13748
law 13757
subst 13754 13748 0 13756 13758
mp 13750 13751 13759
intro 13760
mp 13742 13747 13761
intro 13762
mp 13745 13746 13763
intro 13764
mp 13736 13737 13765
+ 642 5
= 13767 369
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 11147 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
mp 379 2033 2033
intro 13778
intro 13779
mp 381 2033 13780
intro 13781
dne 13782
+ 5048 5
= 13784 632
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 11238 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
= 6 369
imp 13795 89
= 6062 632
imp 13797 89
all 13798
imp 13799 89
+ 642 168
= 13801 369
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13800 13806
imp 13807 89
spec 13792 6 2033
imp 2081 89
= 6067 5
imp 13811 89
all 13812
imp 13813 89
imp 13810 13814
imp 2073 13815
spec 210 6 2033
spec 13816 369 13817
mp 7430 13818 2033
mp 13796 13819 2033
mp 13800 2033 13820
+ 374 6
= 13822 168
spec 13803 1 2033
+ 639 168
= 13825 1
s 375
s 8286
= 13828 193
refl 13827
law 13830
subst 13829 375 17 2033 13831
addS 374 5
law 13833
subst 13826 13827 168 13832 13834
mp 13823 13824 13835
intro 13836
mp 13805 13821 13837
intro 13838
mp 13808 13809 13839
intro 13840
mp 13794 2033 13841
intro 13842
+ 642 0
= 13844 369
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 4805 13849
imp 13850 89
spec 13792 0 2033
spec 306 112 2033
mp 4805 2033 13853
* 369 193
+ 13855 0
= 13856 168
spec 13846 193 2033
+ 8716 0
= 13859 1
+ 374 369
= 8561 1
+ 64 1
+ 64 168
= 13863 13864
= 1 632
= 1 168
refl 6
law 13868
subst 13867 6 369 2033 13869
refl 369
law 13871
subst 13866 369 6 13870 13872
+ 58 6
refl 13874
law 13875
subst 13865 6 369 13873 13876
subst 13862 13822 168 13835 13877
mulS 369 1
law 13879
add0 13855
law 13881
subst 13860 13855 13861 13880 13882
subst 13860 13861 168 13878 13883
mp 13857 13858 13884
intro 13885
mp 13848 13854 13886
intro 13887
mp 13851 13852 13888
intro 13889
mp 13794 2033 13890
intro 13891
mp 13796 13843 13892
intro 13893
dne 13894
mp 13794 2033 13895
intro 13896
gen 13897
mp 378 13783 13898
intro 13899
dne 13900
intro 13901
mp 381 2033 8451
intro 13903
dne 13904
mp 373 13902 13905
mp 13777 2033 13906
intro 13907
gen 13908
mp 384 2033 13909
intro 13910
dne 13911
intro 13912
gen 13913
mp 13721 13766 13914
gen 13915
mp 387 13709 13916
intro 13917
= 8 369
imp 13919 89
all 13920
imp 13921 89
imp 13922 354
imp 315 13923
all 13924
imp 13925 358
imp 13926 89
imp 13927 89
imp 315 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 366 13933
all 13934
imp 216 89
all 13936
imp 13937 89
imp 13938 354
imp 315 13939
all 13940
imp 13941 200
imp 13942 89
imp 13943 89
imp 315 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
ind 366
= 59 168
imp 13951 89
all 13952
imp 13953 89
imp 13938 13954
imp 315 13955
all 13956
imp 102 89
imp 13957 13958
imp 13959 89
imp 13960 89
imp 306 13961
imp 13962 89
spec 13947 193 2033
= 302 0
imp 13965 89
all 13966
imp 13967 89
spec 181 0 2033
spec 2045 1 2046
spec 2044 0 13970
mp 315 13971 2033
mp 13938 13972 2033
mp 13968 13969 13973
intro 13974
dne 13975
intro 13976
intro 13977
gen 13978
mp 13957 2033 13979
mp 102 13980 8079
intro 13981
mp 13960 13747 13982
intro 13983
mp 13963 13964 13984
intro 13985
mp 13949 13950 13986
= 8 632
imp 13988 89
all 13989
imp 13990 89
imp 13991 354
imp 315 13992
all 13993
imp 706 89
imp 13994 13995
imp 13996 89
imp 13997 89
imp 315 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
* 5 168
= 302 14004
imp 14005 89
all 14006
imp 14007 89
* 17 369
= 59 14009
imp 14010 89
all 14011
imp 14012 89
imp 13922 14013
imp 315 14014
all 14015
= 113 14004
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14016 14021
imp 14022 89
imp 14023 89
imp 14008 14024
imp 14025 89
spec 14001 13287 2033
spec 322 1 2033
spec 321 6 14028
mp 315 14029 2033
mp 2065 14030 2078
mp 14008 2033 14031
imp 13867 89
= 70 112
imp 14034 89
all 14035
imp 14036 89
= 70 148
imp 14038 89
all 14039
imp 14040 89
imp 14037 14041
spec 335 1 2033
spec 334 5 14043
spec 14042 168 14044
imp 434 487
imp 315 14046
spec 14047 1 2033
mp 315 14048 2033
spec 337 17 11361
spec 209 168 8809
mp 13922 14051 2033
mp 14033 14052 2033
mp 373 14050 14053
mp 350 14049 14054
mp 354 14045 14055
mp 14013 2033 14056
intro 14057
= 64 14004
spec 14011 5 2033
= 11482 14009
subst 2780 1 168 2033 2932
* 1 369
= 374 14063
spec 66 168 2033
spec 14064 5 14065
subst 14061 168 1 14062 14066
mp 14059 14060 14067
intro 14068
mp 14013 2033 14069
intro 14070
mp 14033 14058 14071
intro 14072
dne 14073
intro 14074
intro 14075
gen 14076
mp 14016 2033 14077
= 8 14004
imp 14079 89
all 14080
imp 14081 89
spec 7216 1 7217
spec 8974 13287 14083
mp 121 14084 2033
spec 345 1 2033
spec 344 6 14086
mp 2065 14087 2078
mp 14082 14085 14088
mp 14020 14078 14089
intro 14090
mp 14023 14032 14091
intro 14092
mp 14026 14027 14093
intro 14094
intro 14095
mp 121 2033 2033
intro 14097
intro 14098
mp 359 2033 14099
intro 14100
dne 14101
mp 121 14096 14102
intro 14103
mp 357 2033 2033
intro 14105
intro 14106
mp 359 2033 14107
intro 14108
dne 14109
mp 357 14104 14110
intro 14111
mp 360 2033 2033
intro 14113
intro 14114
mp 362 2033 14115
intro 14116
dne 14117
mp 360 14112 14118
intro 14119
mp 362 2033 7387
intro 14121
dne 14122
mp 315 14120 14123
intro 14124
mp 363 14125 2033
mp 14003 2033 14126
intro 14127
gen 14128
mp 365 2033 14129
intro 14130
dne 14131
intro 14132
gen 14133
mp 13935 13987 14134
gen 14135
mp 368 13918 14136
intro 14137
+ 9501 1
= 14139 69
imp 14140 89
all 14141
imp 14142 89
= 25 9501
imp 14144 89
all 14145
imp 14146 89
= 113 10340
imp 14148 89
all 14149
imp 14150 89
+ 10340 1
= 14152 5
imp 14153 89
all 14154
imp 14155 89
imp 14156 121
imp 14151 14157
spec 8975 9498 8976
spec 14158 59 14159
= 5 9498
spec 8816 9498 8817
= 1 9501
refl 9498
law 14164
subst 14163 9498 5 9524 14165
mp 14161 14162 14166
mp 14147 14160 14167
= 14152 148
imp 14169 89
all 14170
imp 14171 89
imp 315 14172
imp 11169 14173
= 147 10351
imp 14175 89
all 14176
imp 14177 89
imp 108 14178
imp 9025 14179
all 14180
= 2157 112
imp 14182 89
all 14183
imp 14184 89
+ 3135 1
= 14186 148
imp 14187 89
all 14188
imp 14189 89
imp 108 14190
imp 14185 14191
all 14192
all 14193
spec 157 5 2033
spec 14194 5 14195
spec 14181 51 14196
spec 14174 1 14197
mp 7422 14198 7424
mp 315 14199 2033
mp 14143 14168 14200
intro 14201
gen 14202
gen 14203
mp 346 14138 14204
intro 14205
+ 1858 1
= 14207 2032
imp 14208 89
all 14209
imp 14210 89
= 10218 18
imp 14212 89
all 14213
imp 14214 89
imp 14215 8972
all 14216
spec 166 5 2033
spec 14217 1 14218
spec 164 51 14219
= 169 2032
imp 14221 89
all 14222
imp 14223 89
= 14207 168
imp 14225 89
all 14226
imp 14227 89
+ 1863 1
= 14229 369
imp 14230 89
all 14231
imp 14232 89
= 14229 5
imp 14234 89
all 14235
imp 14236 89
imp 2073 14237
imp 14233 14238
= 1754 17
imp 14240 89
all 14241
imp 14242 89
= 1754 5
imp 14244 89
all 14245
imp 14246 89
imp 108 14247
imp 14243 14248
all 14249
spec 125 2032 2033
spec 14250 6 14251
spec 14239 12088 14252
= 2032 6
imp 2093 14237
spec 110 2032 2033
spec 14255 6 14256
subst 13867 6 2085 2108 13869
subst 2093 2085 6 14258 2089
mp 14254 14257 14259
mp 14228 14253 14260
= 7 2032
imp 14262 89
all 14263
imp 14264 89
= 736 168
imp 14266 89
all 14267
imp 14268 89
imp 186 2073
imp 14269 14270
spec 2670 193 2671
spec 14271 12088 14272
mp 173 14273 2033
= 193 12088
imp 12087 186
spec 110 193 2033
spec 14276 12088 14277
subst 12091 12088 302 12090 12105
subst 12087 302 12088 14279 12107
mp 14275 14278 14280
mp 14265 14274 14281
mp 14224 14261 14282
mp 14211 14220 14283
intro 14284
gen 14285
gen 14286
mp 339 14206 14287
intro 14288
= 2778 419
imp 14290 89
all 14291
imp 14292 89
* 112 64
= 14294 69
spec 14291 64 2033
* 127 3130
= 14297 1
* 324 5
* 10351 17
= 14300 11482
refl 14299
law 14302
subst 14301 324 17 2033 14303
= 1 14300
spec 10857 1 10858
spec 10386 5 14306
subst 14305 14299 14294 14307 14303
subst 14298 14299 69 14304 14308
mp 14295 14296 14309
intro 14310
mp 14293 2033 14311
intro 14312
gen 14313
mp 327 2033 14314
intro 14315
dne 14316
intro 14317
gen 14318
gen 14319
gen 14320
mp 336 14289 14321
intro 14322
+ 11644 1
= 14324 69
imp 14325 89
all 14326
imp 14327 89
= 302 11644
imp 14329 89
all 14330
imp 14331 89
= 14324 5
imp 14333 89
all 14334
imp 14335 89
imp 14336 315
imp 14332 14337
spec 2045 11644 2046
spec 14338 59 14339
= 51 11644
spec 2051 11644 2052
= 1 11644
refl 11644
law 14344
subst 14343 11644 51 11659 14345
mp 14341 14342 14346
mp 14332 14340 14347
= 14324 148
imp 14349 89
all 14350
imp 14351 89
imp 315 14352
imp 564 14353
= 9036 10351
imp 14355 89
all 14356
imp 14357 89
imp 108 14358
imp 430 14359
all 14360
spec 9051 5 9052
spec 14361 51 14362
spec 14354 1 14363
mp 311 14364 2033
mp 315 14365 2033
mp 14328 14348 14366
intro 14367
intro 14368
gen 14369
gen 14370
mp 323 14323 14371
intro 14372
imp 97 306
spec 175 0 2033
spec 14374 1 14375
mp 97 14376 11129
gen 14377
mp 307 14373 14378
intro 14379
= 51 240
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 238 14385
imp 14386 89
= 51 259
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 257 14392
imp 14393 89
= 51 278
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 276 14399
imp 14400 89
imp 14394 14401
imp 251 14402
all 14403
all 14404
imp 14387 89
imp 14405 14406
imp 14407 89
imp 14408 89
imp 14387 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
spec 299 51 2033
s 11644
= 232 14416
imp 14417 89
all 14418
imp 14419 89
* 1 14416
+ 14421 51
= 51 14422
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 14420 14427
imp 14428 89
* 168 51
s 14430
= 7 14431
imp 14432 89
all 14433
imp 14434 89
* 1 14431
+ 14436 5
= 51 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14435 14442
imp 14443 89
* 270 51
s 14445
= 269 14446
imp 14447 89
all 14448
imp 14449 89
* 1 14446
+ 14451 267
= 51 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14450 14457
imp 14458 89
imp 14444 14459
imp 251 14460
all 14461
all 14462
imp 14429 89
imp 14463 14464
imp 14465 89
imp 14466 89
imp 14429 14467
imp 14468 89
spec 14412 51 2033
+ 231 0
= 14471 14416
spec 14418 0 2033
= 14471 1
+ 51 51
= 1 14416
= 14416 1
= 1 14475
= 14475 1
+ 51 0
s 14480
= 14481 193
add0 51
law 14483
refl 14481
law 14485
subst 14482 14480 51 14484 14486
addS 51 0
law 14488
subst 14479 14481 231 14487 14489
refl 14475
law 14491
subst 14478 14475 231 14490 14492
= 14416 193
refl 14416
law 14495
subst 14494 11644 51 11659 14496
subst 14477 231 14475 14493 14497
subst 14476 14416 14475 14498 14496
+ 14475 0
add0 14475
law 14501
= 14471 12093
refl 14471
law 14504
subst 14503 231 14475 14493 14505
subst 14474 14500 14475 14502 14506
subst 14474 14475 14416 14499 14507
mp 14472 14473 14508
intro 14509
mp 14420 2033 14510
* 0 14416
+ 14512 51
= 51 14513
spec 14424 0 2033
= 1 14513
= 14513 1
+ 0 51
spec 3 51 2033
= 14513 12088
= 14512 1
* 0 14475
spec 49 14475 2033
= 14512 48
refl 14512
law 14525
subst 14524 14416 14475 14498 14526
subst 14521 14522 0 14523 14527
refl 14513
law 14529
subst 14520 14512 0 14528 14530
subst 14517 14518 51 14519 14531
subst 14516 14513 51 14532 14530
mp 14514 14515 14533
intro 14534
mp 14426 14511 14535
intro 14536
mp 14429 2033 14537
mp 14463 2033 7481
mp 14429 14539 14537
intro 14540
mp 14466 14538 14541
intro 14542
mp 14469 14470 14543
intro 14544
mp 14414 14415 14545
intro 14546
mp 301 14380 14547
intro 14548
imp 117 89
= 221 220
* 112 193
= 220 14552
= 17 112
imp 14553 14554
imp 1311 14555
= 14552 221
= 112 5
imp 14557 14558
imp 8972 14559
all 14560
spec 226 5 2033
spec 14561 17 14562
spec 14556 1 14563
imp 13995 434
spec 206 17 2033
spec 14565 5 14566
mp 14550 14567 2033
mp 446 14564 14568
* 112 6
= 1 14570
refl 220
law 14572
subst 14571 220 221 2033 14573
mp 14551 14569 14574
subst 2692 5 17 14575 2776
mp 37 2033 14576
intro 14577
= 14552 220
imp 14579 3028
imp 132 14580
* 127 193
= 14582 221
= 127 5
imp 14583 14584
imp 7213 14585
all 14586
spec 226 17 2033
spec 14587 5 14588
spec 14581 1 14589
mp 117 14590 2033
mp 222 14591 2033
mp 37 2033 14592
intro 14593
mp 14550 14578 14594
intro 14595
dne 14596
intro 14597
gen 14598
gen 14599
gen 14600
mp 230 14549 14601
intro 14602
= 13287 0
= 127 128
= 1 9680
refl 10505
law 14607
subst 14606 10505 112 10509 14608
subst 14605 0 1 13605 14609
subst 3121 113 17 2033 14610
intro 14611
= 13863 0
= 10169 0
imp 14614 191
spec 218 64 2033
spec 14615 1 14616
+ 3130 5
= 14618 1
= 1 14004
mulS 1 5
law 14621
refl 13287
law 14623
subst 14620 13287 13863 14622 14624
subst 14619 13287 0 2033 14625
mp 14613 14617 14626
mp 191 14612 14627
intro 14628
+ 14570 13287
+ 14570 0
= 14630 14631
+ 1 14004
= 14633 12093
= 14004 0
imp 14634 14635
+ 1 14009
= 14637 13
= 14009 5
imp 14638 14639
all 14640
spec 46 13287 2033
spec 14641 0 14642
spec 14636 14570 14643
* 127 168
+ 14645 14004
= 14646 1
* 113 6
* 7028 168
= 14649 1
* 17 6
* 112 168
= 14652 1
+ 14645 0
= 1 14654
add0 14570
law 14656
refl 14631
law 14658
subst 14655 14631 14570 14657 14659
= 1 14645
refl 14570
law 14662
subst 14661 14570 14651 2033 14663
subst 14653 14570 14631 14660 14664
* 1 168
= 14649 14666
refl 14648
law 14668
subst 14667 113 17 2033 14669
subst 14650 14651 14631 14665 14670
+ 10128 112
+ 64 14672
+ 1 14673
= 1 14649
* 7223 2085
+ 5 127
* 14677 12063
= 14678 1
+ 1 64
+ 14680 14672
+ 12320 1
+ 5 10169
= 14682 14683
spec 22 64 9447
spec 14684 14672 14685
* 1 2085
* 112 2085
+ 14687 14688
* 5 12063
* 127 12063
+ 14690 14691
= 14692 1
+ 14680 14688
+ 12320 14691
= 14695 14682
= 14691 1
+ 112 10128
spec 9899 10128 9900
+ 10340 148
* 127 51
+ 14701 146
= 14702 1
+ 112 148
+ 127 146
= 14705 128
refl 14704
law 14707
subst 14706 148 10128 10882 14708
= 14702 12630
spec 53 112 2033
refl 14700
law 14712
subst 14710 10340 112 14711 14713
subst 14703 14704 14698 14709 14714
* 127 302
+ 14701 2778
= 14716 14717
spec 12398 51 12399
spec 14718 5 14719
subst 14697 14700 14698 14715 14720
subst 14697 14698 14672 14699 14721
refl 14694
law 14723
subst 14696 14688 14672 14722 14724
+ 1 14691
= 14692 14726
= 14690 1
+ 52 64
+ 9498 3130
+ 1 3130
= 14730 14731
refl 14729
law 14733
subst 14732 52 1 9560 14734
spec 9567 5 9568
subst 14728 14729 14680 14735 14736
refl 14689
law 14738
subst 14727 14687 14680 14737 14739
subst 14693 14694 14681 14725 14740
* 14677 1
+ 59 2778
= 14742 14743
spec 79 112 9578
spec 14744 2085 14745
subst 14679 14689 14681 14741 14746
subst 14679 14681 14674 14686 14747
* 7223 6
* 14677 168
= 14750 14742
refl 14749
law 14752
subst 14751 6 2085 2108 14753
spec 9899 1 9900
subst 14667 113 7223 14755 14669
subst 14650 14749 14676 14754 14756
subst 14650 14676 14674 14748 14757
subst 14675 14648 14674 14758 14669
+ 14672 14680
+ 10151 127
+ 14761 12320
= 14762 1
+ 64 112
+ 1 14764
+ 10128 14765
+ 3130 127
+ 5 14767
+ 10151 14768
= 14769 1
+ 10128 14764
+ 1 14771
+ 10151 14767
+ 5 14773
= 14774 8
+ 10151 10169
+ 3130 11514
= 14776 14777
spec 12522 64 12523
spec 14778 112 14779
refl 14772
law 14781
subst 14775 14771 14673 14780 14782
spec 12522 1 12523
spec 11516 14764 14784
subst 14770 14772 14674 14783 14785
+ 112 14680
+ 10128 14787
+ 127 12320
+ 10151 14789
= 14790 11514
= 14789 1
+ 112 64
+ 1 14793
+ 127 3130
+ 5 14795
= 14796 8
spec 9899 64 9900
refl 14794
law 14799
subst 14797 14793 14764 14798 14800
spec 9921 64 9922
subst 14792 14794 14765 14801 14802
refl 14788
law 14804
subst 14791 14787 14765 14803 14805
+ 14761 1
+ 10151 128
= 14807 14808
+ 10266 5
+ 14810 1
= 14811 12518
all 14812
spec 23 10128 2033
spec 14813 112 14814
spec 14809 14680 14815
subst 14763 14788 14766 14806 14816
subst 14763 14766 14674 14786 14817
+ 14672 13287
+ 14761 14004
= 14820 14807
= 14004 1
= 14004 59
subst 14823 6 2085 2108 14624
subst 14822 14687 14680 14737 14824
refl 14819
law 14826
subst 14821 13287 14680 14825 14827
= 14646 14633
= 14645 1
= 14645 2778
subst 14831 6 2085 2108 14663
subst 14830 14688 14672 14722 14832
refl 14630
law 14834
subst 14829 14570 14672 14833 14835
subst 14647 14819 14760 14828 14836
subst 14647 14760 14674 14818 14837
subst 14647 14674 14648 14759 14838
subst 14647 14648 14631 14671 14839
mp 14632 14644 14840
mp 14604 14629 14841
mp 3028 2033 14842
intro 14843
gen 14844
mp 116 2033 14845
intro 14846
dne 14847
intro 14848
intro 14849
gen 14850
gen 14851
gen 14852
mp 227 14603 14853
intro 14854
+ 5 193
= 14856 0
= 193 0
imp 14857 14858
imp 217 14859
all 14860
= 12093 0
imp 14862 1599
ind 217
mp 14863 14864 2651
= 9 0
nz 8
law 14867
s 18
= 14869 1
+ 17 6
= 1 14871
addS 5 1
law 14873
refl 14856
law 14875
subst 14872 14856 9 14874 14876
subst 14870 14856 0 2033 14877
mp 14866 14868 14878
intro 14879
dne 14880
intro 14881
intro 14882
gen 14883
mp 14861 14865 14884
gen 14885
mp 219 14855 14886
intro 14887
spec 6348 1 6349
mp 108 14889 2033
mp 187 14890 2033
mp 186 2673 14891
mp 204 14892 2033
mp 2656 2657 14893
intro 14894
dne 14895
intro 14896
intro 14897
gen 14898
gen 14899
mp 215 14888 14900
intro 14901
mp 192 13602 2033
spec 1303 1 2033
+ 632 5
= 14905 1
= 1 133
refl 135
law 14908
subst 14907 135 17 2033 14909
subst 5062 17 135 14910 5070
= 14905 128
+ 51 7223
+ 112 193
+ 127 6
= 1 14915
= 14915 1
+ 112 302
+ 127 2085
= 14919 1
+ 51 113
+ 51 7028
= 14922 302
refl 14921
law 14924
subst 14923 113 7223 14755 14925
+ 127 302
+ 51 128
= 14927 14928
spec 9911 51 9912
spec 14929 1 14930
subst 14920 14921 14913 14926 14931
= 14915 128
refl 14914
law 14934
subst 14933 193 302 12107 14935
subst 14917 14918 14913 14932 14936
subst 14916 14914 14913 14937 14935
+ 10295 1
+ 9645 5
= 14940 1
+ 9645 1
= 14942 14928
spec 11529 112 11530
spec 14943 1 14944
subst 14941 14921 14913 14926 14945
= 14905 13
refl 736
law 14948
subst 14947 369 10295 10519 14949
subst 14906 14939 14913 14946 14950
subst 14906 14913 14914 14938 14951
subst 14912 193 5 12841 14952
subst 14906 135 17 14911 14953
mp 1264 14904 14954
intro 14955
mp 1305 2033 14956
intro 14957
gen 14958
mp 196 14903 14959
intro 14960
dne 14961
mp 1267 2033 14962
intro 14963
= 112 113
= 1 10505
refl 2096
law 14967
subst 14966 2096 17 12468 14968
subst 14965 0 1 13605 14969
subst 5615 25 5 2033 14970
mp 37 2033 14971
intro 14972
dne 14973
mp 1267 2033 14974
intro 14975
mp 192 14964 14976
intro 14977
dne 14978
mp 1267 2033 14979
intro 14980
gen 14981
mp 107 2033 14982
intro 14983
dne 14984
intro 14985
intro 14986
gen 14987
gen 14988
mp 211 14902 14989
intro 14990
= 8 168
imp 14992 89
all 14993
imp 14994 89
imp 1015 14995
all 14996
imp 206 14997
all 14998
imp 97 89
imp 15000 13938
all 15001
ind 206
mp 97 2033 11129
intro 15004
dne 15005
intro 15006
gen 15007
mp 15002 15003 15008
= 25 369
imp 15010 89
all 15011
imp 15012 89
spec 175 1 2033
spec 174 17 15014
spec 14565 1 2033
= 633 6
imp 15017 89
all 15018
imp 15019 89
imp 706 15020
spec 175 17 2033
spec 15021 1 15022
mp 121 15023 2033
subst 2667 193 5 12841 15024
mp 1267 2033 15025
intro 15026
mp 358 15016 15027
mp 350 15015 15028
subst 13991 193 5 12841 15029
mp 15013 2033 15030
intro 15031
gen 15032
mp 196 14903 15033
intro 15034
dne 15035
mp 14995 2033 15036
intro 15037
spec 97 6 2033
subst 13922 0 1 13605 15039
mp 14995 2033 15040
intro 15041
mp 192 15038 15042
intro 15043
dne 15044
intro 15045
gen 15046
intro 15047
gen 15048
mp 14999 15009 15049
mp 207 14991 15050
intro 15051
imp 14858 89
= 6 193
imp 15054 89
all 15055
imp 15056 89
imp 15053 15057
imp 198 15058
all 15059
imp 1599 89
= 0 193
imp 15062 89
all 15063
imp 15064 89
imp 15061 15065
ind 198
mp 1599 2033 2650
intro 15068
dne 15069
intro 15070
mp 15066 15067 15071
= 193 193
spec 15055 1 2033
refl 193
law 15075
mp 15073 15074 15076
intro 15077
intro 15078
intro 15079
gen 15080
mp 15060 15072 15081
mp 199 15052 15082
intro 15083
spec 110 1 2033
spec 109 5 15085
subst 2692 5 1 2033 2776
mp 2780 15086 15087
mp 204 2674 15088
mp 2656 2657 15089
intro 15090
intro 15091
gen 15092
gen 15093
mp 190 15084 15094
intro 15095
nz 1
law 15097
= 14856 2094
+ 1 6
= 15100 12093
= 6 0
imp 15101 15102
+ 1 168
= 15104 13
= 168 5
imp 15105 15106
all 15107
spec 46 193 2033
spec 15108 0 15109
spec 15103 5 15110
= 14871 1
= 1 2096
refl 2094
law 15114
subst 15113 2094 5 2100 15115
subst 12062 5 2094 15116 2033
+ 17 2085
= 15118 1
+ 17 302
= 15120 12072
spec 9752 51 9753
spec 15121 1 15122
subst 15119 10983 12059 12070 15123
= 14871 25
subst 15125 193 302 12107 14876
subst 15112 10982 12059 15124 15126
subst 15112 12059 7 12082 15127
subst 15112 7 2094 15117 15128
mp 15099 15111 15129
mp 14858 15098 15130
mp 89 2033 15131
intro 15132
gen 15133
mp 179 2033 15134
intro 15135
dne 15136
intro 15137
gen 15138
mp 182 15096 15139
intro 15140
spec 14267 1 2033
+ 369 5
= 15143 193
= 1 135
refl 25
law 15146
subst 15145 25 5 2033 15147
subst 2692 5 25 15148 2776
= 15143 1
+ 51 42
s 25
s 135
= 1 15153
= 15153 1
+ 42 51
+ 5 112
+ 15157 51
= 15158 1
+ 1 12063
spec 10984 17 10986
+ 1 1858
+ 5 1863
= 15163 8
refl 15162
law 15165
subst 15164 1858 12063 12463 15166
+ 15157 1
= 15168 9750
spec 22 17 9447
spec 15169 51 15170
subst 15159 15162 15160 15167 15171
subst 15159 15160 15151 15161 15172
s 42
= 1 15158
+ 42 0
s 15176
+ 15157 0
s 15178
= 15179 193
add0 42
law 15181
refl 15177
law 15183
subst 15180 15176 42 15182 15184
addS 42 0
law 15186
subst 15159 15177 15174 15185 15187
refl 15156
law 15189
subst 15175 15156 15174 15188 15190
= 15153 193
spec 7224 1 7225
refl 15152
law 15194
subst 15192 25 42 15193 15195
subst 15155 15174 15156 15191 15196
subst 15155 15156 15151 15173 15197
subst 15154 15152 15151 15198 15195
+ 10295 5
= 15200 1
+ 51 135
= 15202 302
refl 12072
law 15204
subst 15203 25 42 15193 15205
= 14939 14921
spec 11529 17 11530
spec 15207 1 15208
subst 15201 12072 15151 15206 15209
= 15143 13
refl 169
law 15212
subst 15211 168 12063 12478 15213
subst 15150 12071 15151 15210 15214
subst 15150 15151 15152 15199 15215
subst 15144 25 5 15149 15216
mp 170 15142 15217
intro 15218
mp 14269 2033 15219
intro 15220
gen 15221
mp 107 2033 15222
intro 15223
dne 15224
intro 15225
gen 15226
gen 15227
mp 176 15141 15228
intro 15229
spec 130 1 2033
+ 113 5
= 15232 18
= 10218 113
= 7028 112
imp 15234 15235
= 6902 8
= 6901 5
imp 15237 15238
all 15239
spec 40 113 2033
spec 15240 17 15241
spec 15236 5 15242
+ 7028 17
= 15244 1
+ 1 15157
+ 133 5
= 1 15247
= 15247 1
+ 17 127
+ 15250 5
= 15251 1
+ 5 7223
spec 32 112 9768
+ 17 7028
= 15255 25
refl 9750
law 15257
subst 15256 113 7223 14755 15258
+ 15250 1
+ 17 128
= 15260 15261
spec 9405 112 9406
spec 15262 1 15263
subst 15252 9750 15253 15259 15264
subst 15252 15253 15246 15254 15265
= 15247 13
spec 9899 5 9900
refl 159
law 15269
subst 15267 135 15157 15268 15270
subst 15249 15168 15246 15266 15271
subst 15248 159 15246 15272 15270
+ 7223 5
+ 14677 17
= 15275 1
+ 1 135
+ 5 133
= 15278 8
refl 15277
law 15280
subst 15279 135 15157 15268 15281
+ 14677 1
= 15283 9920
spec 22 112 9447
spec 15284 5 15285
subst 15276 15277 15246 15282 15286
= 15244 42
refl 15232
law 15289
subst 15288 113 7223 14755 15290
subst 15245 15274 15246 15287 15291
subst 15245 15246 159 15273 15292
subst 15245 159 18 2033 15293
mp 15233 15243 15294
mp 114 15231 15295
intro 15296
mp 132 2033 15297
intro 15298
gen 15299
mp 162 2033 15300
intro 15301
dne 15302
intro 15303
gen 15304
gen 15305
gen 15306
mp 167 15230 15307
intro 15308
* 435 112
+ 15310 1
= 15311 146
imp 15312 89
all 15313
imp 15314 89
* 583 127
+ 15316 1
= 15317 15310
imp 15318 89
all 15319
imp 15320 89
+ 10128 2778
+ 15310 15322
= 15323 146
spec 15319 15322 2033
+ 10151 64
+ 15316 15326
= 15327 3164
= 1 9296
refl 546
law 15330
subst 15329 546 127 2033 15331
subst 4468 127 546 15332 4631
* 9296 5
+ 10151 15334
+ 15316 15335
* 9296 1
= 15336 15337
= 1 7028
refl 113
law 15340
subst 15339 113 17 2033 15341
subst 5062 17 113 15342 5070
= 15336 1
+ 10128 10266
+ 4400 15345
+ 64 15346
* 546 113
* 9296 7028
= 1 15349
= 15349 1
+ 5 435
* 15352 7223
+ 17 583
* 15354 14677
= 15355 1
+ 64 10128
+ 4400 10266
+ 15357 15358
+ 3130 10151
* 127 583
+ 4121 15361
+ 15360 15362
= 15363 1
+ 10128 15358
+ 64 15365
+ 10151 15362
+ 3130 15367
= 15368 10169
+ 10151 9375
+ 4121 11514
= 15370 15371
spec 12522 4400 12523
spec 15372 10266 15373
refl 15366
law 15375
subst 15369 15365 15346 15374 15376
+ 15360 1
= 15378 14777
spec 10286 10128 10287
spec 15379 15358 15380
subst 15364 15366 15347 15377 15381
* 5 7223
* 435 7223
+ 15383 15384
* 17 14677
* 583 14677
+ 15386 15387
= 15388 1
+ 15357 15384
+ 15360 15387
= 15391 15378
= 15387 1
+ 9661 15310
+ 4129 15316
= 15395 1
+ 4400 15310
+ 4121 15316
= 15398 9375
spec 3141 112 3142
refl 15397
law 15401
subst 15399 15310 10266 15400 15402
+ 1 15316
= 15395 15404
refl 15394
law 15406
subst 15405 9661 4400 9984 15407
subst 15396 15397 15358 15403 15408
* 583 8
+ 4129 3113
= 15410 15411
* 590 8
+ 3174 3112
= 15413 15414
all 15415
spec 74 435 2033
spec 15416 1 15417
spec 15412 112 15418
subst 15393 15394 15358 15409 15419
refl 15390
law 15421
subst 15392 15384 15358 15420 15422
+ 1 15387
= 15388 15424
= 15386 1
+ 59 10128
+ 69 10151
= 15428 12342
refl 15427
law 15430
subst 15429 59 64 11574 15431
spec 9515 1 9516
spec 72 112 15433
subst 15426 15427 15357 15432 15434
refl 15385
law 15436
subst 15425 15383 15357 15435 15437
subst 15389 15390 15359 15423 15438
* 15354 1
+ 70 3113
= 15440 15441
* 135 1
+ 324 59
= 15443 15444
all 15445
spec 80 5 2033
spec 15446 435 15447
spec 15442 7223 15448
subst 15356 15385 15359 15439 15449
subst 15356 15359 15347 15382 15450
* 15352 113
* 15354 7028
= 15453 15440
refl 15452
law 15455
subst 15454 113 7223 14755 15456
* 1 7028
= 15349 15458
spec 9607 5 9608
refl 15348
law 15461
subst 15459 546 15352 15460 15462
subst 15351 15452 15353 15457 15463
subst 15351 15353 15347 15451 15464
subst 15350 15348 15347 15465 15462
+ 4400 10128
+ 64 15467
+ 10266 15468
+ 4121 10151
+ 3130 15470
+ 15361 15471
= 15472 1
+ 10266 15467
+ 64 15474
+ 15361 15470
+ 3130 15476
= 15477 10169
= 15476 1
+ 10266 10128
+ 4400 15480
+ 15361 10151
+ 4121 15482
= 15483 9375
+ 15361 1
+ 1 15361
= 15485 15486
spec 15 10266 2033
spec 15487 10128 15488
refl 15481
law 15490
subst 15484 15480 15345 15489 15491
+ 15361 9375
+ 4121 15485
= 15493 15494
* 435 590
+ 15496 8
+ 15496 1
+ 5 15498
= 15497 15499
all 15500
spec 34 10266 2033
spec 15501 4400 15502
spec 15495 10128 15503
subst 15479 15481 15346 15492 15504
refl 15475
law 15506
subst 15478 15474 15346 15505 15507
+ 15361 10169
+ 3130 15485
= 15509 15510
spec 15501 64 15502
spec 15511 15467 15512
subst 15473 15475 15347 15508 15513
* 546 1
+ 10128 15515
+ 10266 15516
+ 15361 15335
= 15518 15485
= 15335 1
+ 64 4400
+ 10128 15521
+ 3130 4121
+ 10151 15523
= 15524 1
+ 10128 4400
+ 64 15526
+ 10151 4121
+ 3130 15528
= 15529 10169
spec 12343 4400 12344
refl 15527
law 15532
subst 15530 15526 15467 15531 15533
spec 14778 4400 14779
subst 15525 15527 15468 15534 15535
= 15335 11514
= 15334 1
* 15352 1
* 15354 5
= 15540 1
+ 59 9661
+ 69 4129
= 15543 1
+ 64 9661
+ 3130 4129
= 15546 10169
refl 15545
law 15548
subst 15547 9661 4400 9984 15549
= 15543 9988
refl 15542
law 15552
subst 15551 59 64 11574 15553
subst 15544 15545 15521 15550 15554
spec 15442 1 15448
subst 15541 15542 15521 15555 15556
= 15334 64
refl 15515
law 15559
subst 15558 546 15352 15460 15560
subst 15538 15539 15521 15557 15561
refl 15516
law 15563
subst 15537 15515 15521 15562 15564
subst 15520 15522 15468 15536 15565
refl 15517
law 15567
subst 15519 15516 15468 15566 15568
+ 1 15335
= 15336 15570
+ 15310 15516
refl 15572
law 15573
subst 15571 15310 10266 15400 15574
subst 15344 15517 15469 15569 15575
subst 15344 15469 15347 15514 15576
subst 15344 15347 15348 15466 15577
subst 15338 113 17 15343 15578
subst 15328 546 127 15333 15579
mp 15324 15325 15580
intro 15581
mp 15321 2033 15582
intro 15583
gen 15584
mp 116 2033 15585
intro 15586
dne 15587
mp 15315 2033 15588
intro 15589
gen 15590
mp 131 2033 15591
intro 15592
dne 15593
intro 15594
intro 15595
gen 15596
gen 15597
gen 15598
gen 15599
mp 158 15309 15600
intro 15601
+ 1177 1
= 15603 133
imp 15604 89
all 15605
imp 15606 89
+ 583 127
+ 15608 1
= 15609 1177
imp 15610 89
all 15611
imp 15612 89
+ 1177 8
= 15614 133
spec 15611 8 2033
+ 15608 18
= 15617 7223
+ 9296 1
= 15617 15619
= 15617 1
+ 112 435
+ 5 15622
+ 1 15623
+ 546 113
+ 9296 7028
= 1 15626
= 15626 1
+ 15352 7223
+ 15354 14677
= 15630 1
+ 1 15622
+ 5 15632
spec 32 15622 9768
+ 435 7223
+ 5 15635
+ 583 14677
+ 17 15637
= 15638 25
= 15637 1
+ 1 1177
+ 5 15608
= 15642 8
spec 9607 112 9608
refl 15641
law 15645
subst 15643 1177 15622 15644 15646
+ 583 8
+ 5 1030
= 15648 15649
+ 590 8
+ 5 2255
= 15651 15652
all 15653
spec 34 435 2033
spec 15654 1 15655
spec 15650 112 15656
subst 15640 15641 15632 15647 15657
refl 15636
law 15659
subst 15639 15635 15632 15658 15660
+ 15354 1
+ 17 1030
= 15662 15663
spec 9405 435 9406
spec 15664 7223 15665
subst 15631 15636 15633 15661 15666
subst 15631 15633 15624 15634 15667
+ 15352 113
+ 15354 7028
= 15670 15662
refl 15669
law 15672
subst 15671 113 7223 14755 15673
+ 1 7028
= 15626 15675
refl 15625
law 15677
subst 15676 546 15352 15460 15678
subst 15628 15669 15629 15674 15679
subst 15628 15629 15624 15668 15680
subst 15627 15625 15624 15681 15678
+ 15622 13
+ 127 583
+ 15684 9456
= 15685 1
+ 1 15352
+ 112 15687
+ 5 15354
+ 127 15689
= 15690 1
+ 112 15352
+ 1 15692
+ 127 15354
+ 5 15694
= 15695 8
+ 127 25
= 15697 15261
spec 9911 5 9912
spec 15698 435 15699
refl 15693
law 15701
subst 15696 15692 15623 15700 15702
spec 9921 15352 9922
subst 15691 15693 15624 15703 15704
+ 435 13
+ 112 15706
+ 583 9456
+ 127 15708
= 15709 128
= 15708 1
+ 1 546
+ 5 9296
= 15713 8
refl 15712
law 15715
subst 15714 546 15352 15460 15716
spec 15650 5 15656
subst 15711 15712 15687 15717 15718
refl 15707
law 15720
subst 15710 15706 15687 15719 15721
+ 15684 1
+ 127 1030
= 15723 15724
+ 546 1
= 15726 9908
all 15727
spec 23 112 2033
spec 15728 435 15729
spec 15725 13 15730
subst 15686 15707 15688 15722 15731
subst 15686 15688 15624 15705 15732
+ 15622 8
+ 15684 18
= 15735 15723
refl 15734
law 15737
subst 15736 8 13 9710 15738
+ 1 18
= 15617 15740
refl 15614
law 15742
subst 15741 1177 15622 15644 15743
subst 15621 15734 15683 15739 15744
subst 15621 15683 15624 15733 15745
subst 15621 15624 15625 15682 15746
subst 15620 113 17 15343 15747
subst 15618 546 127 15333 15748
mp 15615 15616 15749
intro 15750
mp 15613 2033 15751
intro 15752
gen 15753
mp 116 2033 15754
intro 15755
dne 15756
mp 15607 2033 15757
intro 15758
gen 15759
mp 131 2033 15760
intro 15761
dne 15762
intro 15763
intro 15764
gen 15765
gen 15766
gen 15767
gen 15768
mp 145 15602 15769
intro 15770
= 9919 17
spec 14183 8 2033
+ 435 18
= 15774 1
= 15774 13
= 1 6901
subst 15777 7028 112 2033 7035
refl 112
law 15779
subst 11316 112 7028 15778 15780
+ 1 14677
+ 6901 5
= 1 15783
= 15783 1
+ 7220 5
= 15786 1
+ 5 4606
spec 32 127 9768
+ 17 546
= 15790 25
spec 9675 1 9676
refl 9920
law 15793
subst 15791 128 4606 15792 15794
+ 7220 1
+ 17 2157
= 15796 15797
spec 9405 127 9406
spec 15798 1 15799
subst 15787 9920 15788 15795 15800
subst 15787 15788 15782 15789 15801
= 15783 13
spec 9675 5 9676
refl 10218
law 15805
subst 15803 7028 14677 15804 15806
subst 15785 15283 15782 15802 15807
subst 15784 10218 15782 15808 15806
+ 127 13
+ 435 9456
= 15811 1
+ 5 6901
= 15813 8
refl 15675
law 15815
subst 15814 7028 14677 15804 15816
all 15650
spec 34 127 2033
spec 15818 1 15819
spec 9910 5 15820
subst 15812 15675 15782 15817 15821
= 15774 2157
refl 9919
law 15824
subst 15823 8 13 9710 15825
subst 15775 15810 15782 15822 15826
subst 15775 15782 10218 15809 15827
subst 15776 7028 112 15781 15828
subst 15775 113 17 15343 15829
mp 15772 15773 15830
intro 15831
mp 14185 2033 15832
intro 15833
gen 15834
mp 116 2033 15835
intro 15836
dne 15837
mp 8972 2033 15838
intro 15839
gen 15840
mp 116 2033 15841
intro 15842
dne 15843
intro 15844
intro 15845
gen 15846
gen 15847
gen 15848
mp 126 15771 15849
intro 15850
= 2094 1
spec 106 0 2033
= 2096 1
subst 15854 5 1 2033 2100
mp 15852 15853 15855
intro 15856
intro 15857
gen 15858
gen 15859
mp 111 15851 15860
intro 15861
= 12088 193
spec 100 51 2033
= 1 6
subst 15865 193 302 12107 15076
subst 12092 302 193 15866 12090
mp 15863 15864 15867
intro 15868
gen 15869
mp 103 15862 15870
intro 15871
spec 95 1 2033
spec 3 1 2033
mp 3 15873 15874
intro 15875
gen 15876
mp 98 15872 15877
intro 15878
= 12093 1
spec 90 0 2033
mp 15880 15881 12097
intro 15882
gen 15883
mp 93 15879 15884
intro 15885
* 69 193
* 17 221
= 15887 15888
imp 84 15889
all 15890
* 5 2123
= 1661 15892
ind 84
* 69 0
= 15895 1
* 5 0
* 17 0
= 15898 70
= 1 15897
refl 2123
law 15901
subst 15900 2123 0 2125 15902
refl 15897
law 15904
subst 15899 0 2123 15903 15905
= 1 15898
mul0 5
law 15908
subst 15907 15897 0 15909 15905
subst 3041 15897 15892 15906 15910
mul0 59
law 15912
subst 15896 0 15892 15911 15913
mp 15893 15894 15914
* 419 6
= 15916 1
+ 82 69
* 419 5
+ 15919 419
= 15920 1
+ 83 69
+ 12764 419
= 15923 1
+ 59 5
* 17 15925
+ 69 17
* 112 15927
= 15928 324
= 1 14651
mulS 5 1
law 15931
refl 221
law 15933
subst 15930 221 15925 15932 15934
refl 15926
law 15936
subst 15929 15925 221 15935 15937
= 1 15928
+ 69 1
* 112 15940
+ 12764 324
= 15941 15942
spec 10354 59 10355
spec 15943 5 15944
subst 15939 15926 15922 15945 15937
subst 15924 15926 15888 15938 15946
= 15920 11868
refl 15918
law 15949
subst 15948 82 83 2033 15950
subst 15921 15922 15888 15947 15951
mulS 69 1
law 15953
subst 15917 15918 15888 15952 15954
intro 15955
gen 15956
mp 15891 15915 15957
gen 15958
gen 15959
mp 87 15886 15960
intro 15961
+ 112 17
* 15963 5
= 15964 1
* 1 18
* 5 15963
= 15967 1
+ 11482 64
+ 10128 3130
= 15970 1
+ 70 64
+ 148 3130
+ 148 1
= 15973 15974
spec 66 1 2033
spec 65 5 15976
refl 15972
law 15978
subst 15975 64 59 15977 15979
= 15970 14731
spec 65 17 15976
refl 15969
law 15983
subst 15981 11482 70 15982 15984
subst 15971 15972 77 15980 15985
* 5 113
+ 10128 59
= 15987 15988
spec 73 17 9552
spec 15989 5 15990
subst 15968 15969 77 15986 15991
* 15963 1
* 1 15963
= 15993 15994
spec 66 18 2033
spec 15995 1 15996
subst 15965 15966 77 15992 15997
gen 15998
gen 15999
gen 16000
mp 81 15962 16001
intro 16002
* 17 14856
+ 69 220
= 16004 16005
imp 72 16006
all 16007
* 5 12093
+ 59 15897
= 16009 16010
ind 72
* 17 2094
= 16013 1
= 69 1
+ 59 0
+ 69 0
= 16017 15940
refl 16016
law 16019
subst 16018 0 15897 15910 16020
= 1 16017
add0 59
law 16023
subst 16022 16016 59 16024 16020
subst 16015 16016 16010 16021 16025
= 16013 70
refl 16009
law 16028
subst 16027 12093 1 12097 16029
subst 16014 59 16010 16026 16030
mp 16011 16012 16031
* 112 14871
= 16033 1
* 17 9
* 112 14869
= 16036 1
+ 68 17
* 112 18
+ 16039 112
= 16040 1
+ 71 17
+ 419 148
+ 16043 112
= 16044 1
+ 70 17
+ 69 16046
+ 148 112
+ 419 16048
+ 419 1
= 16049 16050
mulS 17 1
law 16052
subst 14571 220 16046 16053 14573
refl 16047
law 16055
subst 16051 16046 220 16054 16056
+ 16043 1
+ 419 15974
= 16058 16059
+ 2690 5
+ 16061 1
+ 2690 8
= 16062 16063
all 16064
spec 23 69 2033
spec 16065 70 16066
spec 16060 17 16067
subst 16045 16047 16005 16057 16068
= 16040 7223
refl 16038
law 16071
subst 16070 68 71 2033 16072
subst 16041 16042 16005 16069 16073
mulS 17 8
law 16075
subst 16037 16038 16005 16074 16076
= 16033 324
refl 16004
law 16079
subst 16078 14856 9 14874 16080
subst 16034 16035 16005 16077 16081
intro 16082
gen 16083
mp 16008 16032 16084
gen 16085
gen 16086
mp 75 16003 16087
intro 16088
= 221 13625
imp 65 16090
all 16091
= 2123 48
ind 65
= 15897 1
* 0 5
= 1 16096
spec 49 1 2033
refl 48
law 16099
subst 16097 48 0 16098 16100
subst 16095 0 48 16101 2125
mp 16093 16094 16102
= 14651 1
= 15927 1
+ 64 5
= 1 6364
spec 62 1 2033
spec 61 5 16108
refl 13625
law 16110
subst 16107 13625 16106 16109 16111
= 15927 42
refl 15925
law 16114
subst 16113 59 64 2033 16115
subst 16105 16106 13625 16112 16116
subst 16104 15925 13625 16117 15932
intro 16118
gen 16119
mp 16092 16103 16120
gen 16121
mp 67 16089 16122
intro 16123
* 6 193
+ 221 193
= 16125 16126
imp 61 16127
all 16128
+ 2123 0
= 13748 16130
ind 61
= 13752 1
+ 15897 0
= 1 16134
add0 2123
law 16136
refl 16130
law 16138
subst 16135 16130 2123 16137 16139
subst 3041 2123 16130 16140 15903
subst 16133 0 16130 16141 13756
mp 16131 16132 16142
* 168 6
= 16144 1
+ 267 168
= 16146 1
+ 60 6
+ 69 5
+ 16149 168
= 16150 1
+ 60 5
s 16152
+ 16149 17
s 16154
= 16155 1
+ 15925 1
s 16157
+ 15927 5
s 16159
= 16160 1
+ 15925 193
+ 15927 6
= 16163 15100
refl 16162
law 16165
subst 16164 15925 221 15935 16166
= 1 16163
addS 15925 1
law 16169
subst 16168 16162 16158 16170 16166
subst 16161 16162 16126 16167 16171
= 16155 193
+ 16149 1
+ 15940 5
= 16174 16175
+ 516 1
+ 16050 5
= 16177 16178
all 16179
spec 29 59 2033
spec 16180 1 16181
spec 16176 5 16182
refl 16153
law 16184
subst 16173 16152 16157 16183 16185
subst 16156 16158 16126 16172 16186
addS 60 5
law 16188
subst 16151 16153 16126 16187 16189
= 16146 15104
subst 16191 58 60 2033 13876
subst 16147 16148 16126 16190 16192
mulS 6 1
law 16194
subst 16145 13874 16126 16193 16195
intro 16196
gen 16197
mp 16129 16143 16198
gen 16199
mp 63 16124 16200
intro 16201
* 51 193
= 16203 193
imp 56 16204
all 16205
* 51 0
= 16207 0
ind 56
mul0 51
law 16210
mp 16208 16209 16211
* 51 6
= 16213 1
+ 55 51
+ 233 51
= 16216 1
+ 55 0
s 16218
+ 233 0
s 16220
= 16221 1
s 55
= 234 193
refl 16223
law 16225
subst 16224 55 1 2033 16226
= 16221 193
add0 55
law 16229
refl 16219
law 16231
subst 16228 16218 55 16230 16232
subst 16222 16223 193 16227 16233
addS 55 0
law 16235
subst 16217 16219 193 16234 16236
mulS 51 1
law 16238
subst 16214 16215 193 16237 16239
intro 16240
gen 16241
mp 16206 16212 16242
mp 57 16202 16243
intro 16244
= 9498 1
+ 2123 1
+ 15897 5
= 16248 1
= 16248 13
refl 16247
law 16251
subst 16250 2123 0 2125 16252
subst 16249 2 1 15874 16253
mulS 1 0
law 16255
subst 16246 16247 1 16254 16256
gen 16257
mp 54 16245 16258
intro 16259
* 0 193
= 16261 0
imp 49 16262
all 16263
* 0 0
= 16265 0
ind 49
mul0 0
law 16268
mp 16266 16267 16269
* 0 6
= 16271 1
+ 48 0
+ 16096 0
= 16274 1
add0 48
law 16276
subst 16275 48 0 2033 16277
mulS 0 1
law 16279
subst 16272 16273 0 16278 16280
intro 16281
gen 16282
mp 16264 16270 16283
mp 50 16260 16284
intro 16285
= 113 25
imp 16287 3028
= 128 8
imp 16289 14584
all 16290
spec 40 17 2033
spec 16291 5 16292
spec 16288 1 16293
= 135 1
= 15157 1
spec 14 5 12089
subst 16296 13 8 16297 2033
subst 16295 42 8 16298 15193
mp 36 16294 16299
intro 16300
gen 16301
gen 16302
gen 16303
mp 47 16286 16304
intro 16305
+ 17 193
= 16307 14856
imp 16308 37
imp 38 16309
all 16310
= 2094 12093
imp 16312 104
ind 38
subst 15854 12093 1 12097 2033
subst 2122 2094 1 16315 15116
intro 16316
mp 16313 16314 16317
= 15152 9
inj 25 8
law 16320
+ 112 6
= 16322 1
subst 16323 14856 9 14874 2033
= 1 16322
addS 17 1
law 16326
refl 16307
law 16328
subst 16325 16307 15152 16327 16329
subst 15155 16307 9 16324 16330
mp 16319 16321 16331
mp 36 2033 16332
intro 16333
intro 16334
gen 16335
mp 16311 16318 16336
gen 16337
gen 16338
mp 41 16306 16339
intro 16340
+ 112 18
= 16342 1
+ 15963 5
= 16344 1
+ 9456 1
+ 17 112
+ 16347 1
= 16348 10196
spec 9405 17 9406
spec 16349 1 16350
= 16344 13
spec 7224 5 7225
refl 19
law 16354
subst 16352 18 9456 16353 16355
subst 16345 16346 31 16351 16356
= 1 16344
+ 15963 1
= 16359 10195
spec 10220 5 10221
spec 16360 1 16361
subst 16358 19 20 16362 16355
subst 16343 19 31 16357 16363
gen 16364
gen 16365
gen 16366
mp 35 16341 16367
intro 16368
+ 17 13
+ 135 17
= 1 16371
spec 10220 1 10221
spec 9404 5 16373
refl 26
law 16375
subst 16372 26 16370 16374 16376
= 16342 113
refl 20
law 16379
subst 16378 8 13 9710 16380
subst 16343 16370 26 16377 16381
subst 16345 20 26 16382 16362
gen 16383
gen 16384
gen 16385
mp 30 16369 16386
intro 16387
+ 18 193
+ 17 14856
= 16389 16390
imp 21 16391
all 16392
+ 8 0
+ 5 12093
= 16394 16395
ind 21
+ 18 0
= 16398 1
= 18 25
= 1 2094
refl 12093
law 16402
subst 16401 12093 1 12097 16403
refl 8
law 16405
subst 16400 1 12093 16404 16406
add0 8
law 16408
subst 16399 8 16395 16407 16409
mp 16396 16397 16410
+ 15963 6
= 16412 1
s 19
s 16344
= 16415 1
s 20
s 16342
= 16418 1
+ 17 9
+ 112 14869
= 16421 113
refl 16420
law 16423
subst 16422 9 14856 14877 16424
= 1 16421
addS 17 8
law 16427
subst 16426 16420 16417 16428 16424
subst 16419 16420 16390 16425 16429
= 16415 193
refl 16414
law 16432
subst 16431 19 20 2033 16433
subst 16416 16417 16390 16430 16434
addS 18 1
law 16436
subst 16413 16414 16390 16435 16437
intro 16438
gen 16439
mp 16393 16411 16440
gen 16441
gen 16442
mp 24 16388 16443
intro 16444
= 14856 12054
imp 14 16446
all 16447
= 12093 2
ind 14
+ 0 5
= 1 16451
refl 2
law 16453
subst 16452 2 1 15874 16454
subst 15852 1 2 16455 12097
mp 16449 16450 16456
s 13
= 1 12057
spec 11 1 2033
spec 10 5 16460
subst 16459 12054 16458 16461 12109
= 14869 193
refl 9
law 16464
subst 16463 8 13 2033 16465
subst 14870 16458 12054 16462 16466
subst 15112 9 12054 16467 14874
intro 16468
gen 16469
mp 16448 16457 16470
gen 16471
mp 16 16445 16472
intro 16473
+ 6 193
s 14856
= 16475 16476
imp 10 16477
all 16478
+ 193 0
= 16480 12094
ind 10
+ 6 0
= 16483 1
subst 15054 1 12093 16404 15076
add0 193
law 16486
subst 16484 193 12094 16485 16487
mp 16481 16482 16488
+ 168 6
= 16490 1
s 7
s 12060
= 16493 1
s 9
s 14869
= 16496 193
refl 16495
law 16498
subst 16497 9 14856 14877 16499
= 16493 193
refl 16492
law 16502
subst 16501 7 9 2033 16503
subst 16494 16495 16476 16500 16504
addS 6 1
law 16506
subst 16491 16492 16476 16505 16507
intro 16508
gen 16509
mp 16479 16489 16510
gen 16511
mp 12 16474 16512
intro 16513
+ 0 193
= 16515 193
imp 3 16516
all 16517
+ 0 0
= 16519 0
ind 3
add0 0
law 16522
mp 16520 16521 16523
+ 0 6
= 16525 1
s 2
s 16451
= 16528 193
refl 16527
law 16530
subst 16529 2 1 2033 16531
addS 0 1
law 16533
subst 16526 16527 193 16532 16534
intro 16535
gen 16536
mp 16518 16524 16537
mp 4 16514 16538"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = 0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((n0 + (Nat.succ 0)) + n4) = 0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = 0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n2)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = 0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n4) = 0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = 0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) ∧ (n1 = (n2 * n3)))))) → (n1 = 0)))) :=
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
