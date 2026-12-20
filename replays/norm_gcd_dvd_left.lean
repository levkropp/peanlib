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
  peanis_table% "v n2
z
= 0 1
v n0
v n1
= 3 4
imp 2 5
s 1
+ 7 3
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 4
+ 15 3
= 16 9
imp 17 11
all 18
imp 19 11
* 9 3
+ 21 4
= 22 0
imp 23 11
all 24
imp 25 11
imp 26 11
imp 20 27
imp 28 11
imp 14 29
imp 30 11
imp 6 31
imp 32 11
= 3 1
imp 33 34
all 35
* 4 3
= 37 9
imp 38 11
all 39
imp 40 11
= 37 0
imp 42 11
all 43
imp 44 11
v n4
= 37 46
imp 47 11
all 48
imp 49 11
imp 41 45
imp 50 51
all 52
imp 53 11
imp 45 54
imp 55 11
imp 56 11
imp 41 57
imp 58 11
= 3 0
imp 59 60
all 61
imp 36 62
all 63
all 64"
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
= 56 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 56 0
imp 85 80
all 86
imp 87 80
all 88
= 8 5
imp 90 80
all 91
imp 92 80
all 93
= 2 5
imp 95 80
all 96
imp 97 80
all 98
= 8 6
imp 100 80
all 101
imp 102 80
all 103
= 5 1
= 25 5
imp 106 80
all 107
imp 108 80
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 80
all 116
imp 117 80
= 114 5
imp 119 80
all 120
imp 121 80
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 80
all 131
imp 132 80
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 80
all 138
imp 139 80
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 80
all 151
imp 152 80
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
+ 136 1
= 160 18
imp 161 80
all 162
imp 163 80
imp 164 118
all 165
all 166
all 167
s 17
+ 169 1
= 170 6
imp 171 80
all 172
imp 173 80
imp 109 174
all 175
all 176
= 7 5
imp 178 80
all 179
imp 180 80
imp 181 80
all 182
= 170 5
imp 184 80
all 185
imp 186 80
imp 105 80
imp 187 188
all 189
all 190
= 1 0
imp 192 80
s 1
= 5 194
imp 195 80
all 196
imp 197 80
imp 193 198
all 199
imp 109 80
= 8 17
imp 202 80
all 203
imp 204 80
imp 201 205
all 206
all 207
imp 188 187
imp 109 209
all 210
all 211
imp 205 105
imp 109 213
all 214
all 215
+ 51 1
= 217 5
imp 218 80
all 219
imp 220 80
= 25 66
imp 222 80
all 223
imp 224 80
imp 221 225
all 226
all 227
= 67 5
imp 229 80
all 230
imp 231 80
imp 193 109
imp 232 233
all 234
all 235
= 48 5
imp 237 80
all 238
imp 239 80
imp 240 192
all 241
= 56 17
imp 243 80
all 244
imp 245 80
imp 246 105
imp 232 247
all 248
all 249
= 67 128
imp 251 80
all 252
imp 253 80
= 67 113
imp 255 80
all 256
imp 257 80
v n5
= 56 259
imp 260 80
all 261
imp 262 80
= 56 128
imp 264 80
all 265
imp 266 80
= 56 113
imp 268 80
all 269
imp 270 80
imp 267 271
imp 263 272
all 273
imp 274 80
imp 258 275
imp 276 80
imp 277 80
imp 254 278
imp 279 80
imp 267 246
imp 263 281
all 282
imp 283 80
imp 271 284
imp 285 80
imp 286 80
imp 267 287
imp 288 80
imp 289 105
imp 280 290
all 291
all 292
all 293
all 294
= 67 17
imp 296 80
all 297
imp 298 80
imp 246 271
imp 271 300
all 301
imp 302 80
imp 232 303
imp 304 80
imp 305 80
imp 299 306
imp 307 80
imp 232 308
all 309
all 310
imp 221 198
all 312
= 217 6
imp 314 80
all 315
imp 316 80
all 317
s 113
= 7 319
imp 320 80
all 321
imp 322 80
* 319 1
+ 324 5
= 325 17
imp 326 80
all 327
imp 328 80
imp 329 80
imp 323 330
imp 331 80
imp 332 80
all 333
imp 334 80
all 335
all 336
= 7 113
imp 338 80
all 339
imp 340 80
+ 66 1
= 342 113
imp 343 80
imp 341 344
imp 345 80
imp 346 80
all 347
imp 348 80
imp 349 80
all 350
imp 351 80
imp 221 352
all 353
all 354
= 17 0
= 1 113
imp 356 357
= 217 113
imp 359 80
all 360
imp 361 80
* 113 1
+ 363 5
= 364 128
imp 365 80
all 366
imp 367 80
imp 368 80
imp 341 369
imp 370 80
imp 362 371
imp 372 80
imp 358 373
imp 374 80
imp 346 375
all 376
all 377
all 378
all 379
= 5 0
= 1 17
imp 381 382
= 217 17
imp 384 80
all 385
imp 386 80
= 7 17
imp 388 80
all 389
imp 390 80
+ 67 5
= 392 113
imp 393 80
all 394
imp 395 80
imp 396 80
imp 391 397
imp 398 80
imp 387 399
imp 400 80
imp 383 401
imp 402 80
imp 403 80
all 404
imp 405 80
all 406
all 407
= 8 0
imp 409 80
all 410
imp 411 80
imp 412 192
all 413
= 363 17
imp 415 80
all 416
imp 417 80
= 363 18
imp 419 80
all 420
imp 421 80
= 363 5
imp 423 80
all 424
imp 425 80
imp 422 426
imp 418 427
all 428
all 429
all 430
imp 422 418
imp 426 432
all 433
all 434
all 435
+ 17 149
+ 0 363
= 437 438
imp 439 80
all 440
imp 441 80
imp 442 80
all 443
imp 444 80
imp 445 232
all 446
all 447
* 128 5
+ 113 449
* 128 1
+ 17 451
= 450 452
imp 453 80
all 454
imp 455 80
imp 456 80
all 457
imp 458 80
+ 17 449
+ 113 451
= 460 461
imp 462 80
all 463
imp 464 80
imp 465 80
all 466
imp 467 80
imp 459 468
all 469
all 470
all 471
imp 356 381
= 7 128
imp 474 80
all 475
imp 476 80
* 113 17
+ 478 1
= 479 128
imp 480 80
imp 477 481
imp 482 80
imp 483 80
all 484
imp 485 80
imp 362 486
imp 487 80
imp 473 488
imp 489 80
imp 346 490
all 491
all 492
all 493
all 494
imp 381 192
imp 387 349
imp 497 80
imp 496 498
imp 499 80
imp 500 80
all 501
imp 502 80
all 503
all 504
imp 201 391
all 506
all 507
s 128
+ 509 1
s 259
= 510 511
imp 512 80
all 513
imp 514 80
* 509 5
+ 516 113
= 517 259
* 509 1
+ 519 17
= 520 259
imp 521 205
imp 518 522
imp 515 523
all 524
all 525
all 526
all 527
all 528
all 529
+ 319 1
= 531 259
imp 532 80
all 533
imp 534 80
* 128 113
+ 536 17
= 537 259
imp 538 80
imp 535 539
imp 540 80
= 7 259
imp 542 80
all 543
imp 544 80
+ 449 1
= 546 259
imp 547 80
imp 545 548
imp 549 80
= 113 5
= 17 1
imp 552 80
imp 551 553
imp 554 80
imp 550 555
imp 541 556
all 557
all 558
all 559
all 560
all 561
all 562
imp 375 346
imp 490 564
imp 362 565
all 566
all 567
all 568
all 569
imp 375 343
imp 490 571
all 572
all 573
all 574
all 575
+ 128 363
= 437 577
imp 578 80
all 579
imp 580 80
imp 581 80
all 582
imp 583 80
imp 403 584
all 585
all 586
all 587
+ 17 128
* 259 5
+ 589 590
+ 17 113
* 259 1
+ 592 593
= 591 594
imp 595 80
all 596
imp 597 80
imp 598 80
all 599
imp 600 80
+ 128 590
+ 113 593
= 602 603
imp 604 80
all 605
imp 606 80
imp 607 80
all 608
imp 609 80
imp 601 610
all 611
all 612
all 613
all 614
imp 610 601
all 616
all 617
all 618
all 619
imp 232 445
all 621
all 622
+ 113 17
+ 624 451
= 450 625
imp 626 80
all 627
imp 628 80
imp 629 80
all 630
imp 631 80
imp 632 426
imp 426 632
imp 634 80
imp 633 635
imp 636 80
all 637
all 638
all 639
+ 592 1
= 641 5
imp 642 80
all 643
imp 644 80
imp 187 645
imp 459 646
all 647
all 648
all 649
+ 5 113
= 170 651
imp 652 80
all 653
imp 654 80
imp 655 109
imp 459 656
all 657
all 658
all 659
= 170 113
imp 661 80
all 662
imp 663 80
imp 341 105
imp 664 665
imp 459 666
all 667
all 668
all 669
+ 113 590
+ 17 593
= 671 672
imp 673 80
all 674
imp 675 80
imp 676 80
all 677
imp 678 80
= 602 672
imp 680 80
all 681
imp 682 80
imp 683 80
all 684
imp 685 80
imp 679 686
imp 610 687
all 688
all 689
all 690
all 691
+ 17 363
= 437 693
imp 694 80
all 695
imp 696 80
imp 697 80
all 698
imp 699 80
all 700
all 701
* 0 5
+ 113 703
+ 17 48
= 704 705
imp 706 80
all 707
imp 708 80
imp 709 80
all 710
imp 711 80
imp 712 105
imp 105 712
imp 714 80
imp 713 715
imp 716 80
all 717
all 718
= 128 0
= 5 113
imp 720 721
= 217 259
imp 723 80
all 724
imp 725 80
= 170 259
imp 727 80
all 728
imp 729 80
+ 593 17
= 731 128
imp 732 80
all 733
imp 734 80
imp 735 80
imp 730 736
imp 737 80
imp 726 738
imp 739 80
imp 722 740
imp 741 80
imp 720 382
+ 593 5
= 744 113
imp 745 80
all 746
imp 747 80
imp 748 80
imp 545 749
imp 750 80
imp 726 751
imp 752 80
imp 743 753
imp 754 80
v n6
* 756 5
+ 259 757
* 756 1
+ 128 759
= 758 760
imp 761 80
all 762
imp 763 80
imp 764 80
all 765
imp 766 80
imp 767 105
imp 105 767
imp 769 80
imp 768 770
imp 771 80
imp 755 772
imp 742 773
all 774
all 775
all 776
all 777
all 778
imp 356 721
+ 363 17
= 781 128
imp 782 80
all 783
imp 784 80
imp 785 80
imp 664 786
imp 787 80
imp 362 788
imp 789 80
imp 780 790
imp 791 80
imp 375 105
imp 792 793
all 794
all 795
all 796
all 797
= 392 0
imp 799 80
all 800
imp 801 80
imp 802 80
imp 391 803
imp 804 80
imp 387 805
imp 806 80
imp 496 807
imp 808 80
imp 809 192
all 810
all 811
imp 192 258
imp 258 192
imp 814 80
imp 813 815
imp 816 80
imp 403 817
all 818
all 819
all 820
= 1 5
imp 356 822
= 364 17
imp 824 80
all 825
imp 826 80
imp 827 80
imp 341 828
imp 829 80
imp 362 830
imp 831 80
imp 823 832
imp 833 80
imp 834 192
all 835
imp 836 232
all 837
all 838
= 363 113
imp 840 80
all 841
imp 842 80
imp 271 267
imp 267 844
all 845
imp 846 80
imp 418 847
imp 848 80
imp 849 80
imp 843 850
imp 851 80
imp 271 246
imp 267 853
all 854
imp 855 80
imp 246 856
imp 857 80
imp 858 80
imp 271 859
imp 860 80
= 67 259
imp 862 80
all 863
imp 864 80
= 56 756
imp 866 80
all 867
imp 868 80
imp 263 271
imp 869 870
all 871
imp 872 80
imp 254 873
imp 874 80
imp 875 80
imp 865 876
imp 877 80
imp 263 246
imp 869 879
all 880
imp 881 80
imp 267 882
imp 883 80
imp 884 80
imp 263 885
imp 886 80
imp 887 105
imp 878 888
all 889
= 67 756
imp 891 80
all 892
imp 893 80
v n7
= 56 895
imp 896 80
all 897
imp 898 80
imp 899 272
all 900
imp 901 80
imp 258 902
imp 903 80
imp 904 80
imp 894 905
imp 906 80
imp 899 281
all 908
imp 909 80
imp 271 910
imp 911 80
imp 912 80
imp 869 913
imp 914 80
imp 915 105
imp 907 916
all 917
all 918
hyp
spec 294 17 920
spec 919 5 921
spec 890 1 922
spec 291 17 923
mp 861 924 920
= 451 5
imp 926 80
all 927
imp 928 80
= 451 128
imp 930 80
all 931
imp 932 80
imp 246 263
imp 263 934
all 935
imp 936 80
imp 929 937
imp 938 80
imp 939 80
imp 933 940
imp 941 80
imp 929 942
spec 310 17 920
spec 943 5 944
= 113 0
imp 946 382
= 217 128
imp 948 80
all 949
imp 950 80
+ 451 5
= 952 113
imp 953 80
all 954
imp 955 80
imp 956 80
imp 477 957
imp 958 80
imp 951 959
imp 960 80
imp 947 961
imp 962 80
imp 963 192
all 964
imp 720 822
= 744 17
imp 967 80
all 968
imp 969 80
imp 970 80
imp 545 971
imp 972 80
imp 726 973
imp 974 80
imp 966 975
imp 976 80
imp 977 192
all 978
imp 979 929
spec 838 17 920
spec 980 5 981
mp 965 982 920
mp 418 945 983
mp 852 925 984
intro 985
gen 986
intro 987
gen 988
gen 989
intro 990
imp 834 80
all 992
spec 407 1 920
spec 406 5 994
imp 192 418
imp 418 192
imp 997 80
imp 996 998
= 451 113
imp 1000 80
all 1001
imp 1002 80
imp 192 1003
imp 1003 192
imp 1005 80
imp 1004 1006
imp 1007 80
imp 963 1008
imp 381 357
= 392 128
imp 1011 80
all 1012
imp 1013 80
imp 1014 80
imp 391 1015
imp 1016 80
imp 387 1017
imp 1018 80
imp 1010 1019
imp 1020 80
imp 192 254
imp 254 192
imp 1023 80
imp 1022 1024
imp 1025 80
imp 1021 1026
all 1027
spec 820 5 920
spec 1028 17 1029
spec 1009 1 1030
mp 834 1031 920
mp 996 920 920
intro 1033
intro 1034
mp 999 1032 1035
intro 1036
dne 1037
spec 964 1 920
mp 834 1039 920
mp 192 1038 1040
mp 418 920 1041
intro 1042
gen 1043
mp 993 995 1044
intro 1045
dne 1046
intro 1047
gen 1048
gen 1049
mp 839 991 1050
intro 1051
+ 128 149
= 1053 438
imp 1054 80
all 1055
imp 1056 80
imp 1057 80
all 1058
imp 1059 80
+ 0 451
= 460 1061
imp 1062 80
all 1063
imp 1064 80
imp 1065 80
all 1066
imp 1067 80
imp 1068 426
spec 447 5 920
spec 1069 17 1070
+ 259 449
= 1072 452
imp 1073 80
all 1074
imp 1075 80
imp 1076 80
all 1077
imp 1078 80
+ 17 590
= 1080 603
imp 1081 80
all 1082
imp 1083 80
imp 1084 80
all 1085
imp 1086 80
imp 679 1087
all 1088
spec 471 5 920
spec 1089 1 1090
spec 469 17 1091
+ 259 451
= 460 1093
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 375 1100
= 1 128
imp 381 1102
= 392 259
imp 1104 80
all 1105
imp 1106 80
imp 1107 80
imp 391 1108
imp 1109 80
imp 387 1110
imp 1111 80
imp 1103 1112
imp 1113 80
+ 756 363
= 437 1115
imp 1116 80
all 1117
imp 1118 80
imp 1119 80
all 1120
imp 1121 80
imp 1114 1122
all 1123
spec 587 17 920
spec 1124 5 1125
spec 1101 1 1126
mp 403 1127 920
mp 584 1092 1128
subst 1079 1 0 920 1129
mp 1060 1071 1130
intro 1131
mp 813 920 1132
imp 356 192
= 364 0
imp 1135 80
all 1136
imp 1137 80
imp 1138 80
imp 341 1139
imp 1140 80
imp 362 1141
imp 1142 80
imp 1134 1143
imp 1144 80
imp 1145 80
all 1146
imp 809 80
all 1148
imp 1149 80
spec 407 0 920
spec 1150 5 1151
imp 946 192
= 952 0
imp 1154 80
all 1155
imp 1156 80
imp 1157 80
imp 477 1158
imp 1159 80
imp 951 1160
imp 1161 80
imp 1153 1162
imp 1163 80
imp 1164 192
spec 811 17 920
spec 1165 1 1166
mp 1145 1167 920
= 1072 1061
imp 1169 80
all 1170
imp 1171 80
imp 1172 80
all 1173
imp 1174 80
imp 1175 105
imp 105 1175
imp 1177 80
imp 1176 1178
= 17 128
imp 946 1180
= 531 128
imp 1182 80
all 1183
imp 1184 80
+ 451 113
= 1186 259
imp 1187 80
all 1188
imp 1189 80
imp 1190 80
imp 1185 1191
imp 1192 80
imp 951 1193
imp 1194 80
imp 1181 1195
imp 1196 80
+ 756 590
+ 0 593
= 1198 1199
imp 1200 80
all 1201
imp 1202 80
imp 1203 80
all 1204
imp 1205 80
imp 1206 552
imp 552 1206
imp 1208 80
imp 1207 1209
imp 1210 80
imp 1164 1211
imp 1197 1212
= 5 259
imp 720 1214
= 731 756
imp 1216 80
all 1217
imp 1218 80
imp 1219 80
imp 730 1220
imp 1221 80
imp 726 1222
imp 1223 80
imp 1215 1224
imp 1225 80
imp 720 192
= 744 0
imp 1228 80
all 1229
imp 1230 80
imp 1231 80
imp 545 1232
imp 1233 80
imp 726 1234
imp 1235 80
imp 1227 1236
imp 1237 80
+ 895 757
+ 0 759
= 1239 1240
imp 1241 80
all 1242
imp 1243 80
imp 1244 80
all 1245
imp 1246 80
imp 1247 105
imp 105 1247
imp 1249 80
imp 1248 1250
imp 1251 80
imp 1238 1252
imp 1226 1253
all 1254
= 259 0
= 5 756
imp 1256 1257
= 217 756
imp 1259 80
all 1260
imp 1261 80
= 170 756
imp 1263 80
all 1264
imp 1265 80
+ 759 17
= 1267 895
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1266 1272
imp 1273 80
imp 1262 1274
imp 1275 80
imp 1258 1276
imp 1277 80
imp 1256 382
= 7 756
imp 1280 80
all 1281
imp 1282 80
+ 759 5
= 1284 113
imp 1285 80
all 1286
imp 1287 80
imp 1288 80
imp 1283 1289
imp 1290 80
imp 1262 1291
imp 1292 80
imp 1279 1293
imp 1294 80
v n8
* 895 5
+ 1296 1297
* 895 1
+ 128 1299
= 1298 1300
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
all 1305
imp 1306 80
imp 1307 105
imp 105 1307
imp 1309 80
imp 1308 1310
imp 1311 80
imp 1295 1312
imp 1278 1313
all 1314
all 1315
= 756 0
imp 1317 721
= 217 895
imp 1319 80
all 1320
imp 1321 80
= 170 895
imp 1323 80
all 1324
imp 1325 80
+ 1299 17
= 1327 128
imp 1328 80
all 1329
imp 1330 80
imp 1331 80
imp 1326 1332
imp 1333 80
imp 1322 1334
imp 1335 80
imp 1318 1336
imp 1337 80
imp 1317 382
= 7 895
imp 1340 80
all 1341
imp 1342 80
+ 1299 5
= 1344 113
imp 1345 80
all 1346
imp 1347 80
imp 1348 80
imp 1343 1349
imp 1350 80
imp 1322 1351
imp 1352 80
imp 1339 1353
imp 1354 80
* 1296 5
+ 259 1356
* 1296 1
+ 128 1358
= 1357 1359
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
all 1364
imp 1365 80
imp 1366 105
imp 105 1366
imp 1368 80
imp 1367 1369
imp 1370 80
imp 1355 1371
imp 1338 1372
all 1373
all 1374
all 1375
spec 778 17 920
spec 1376 113 1377
spec 1316 0 1378
spec 1255 5 1379
spec 1213 1 1380
mp 792 1381 920
mp 1145 1382 920
mp 1176 920 920
intro 1384
intro 1385
mp 1179 1383 1386
intro 1387
dne 1388
= 363 128
imp 1390 80
all 1391
imp 1392 80
= 1080 1199
imp 1394 80
all 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
imp 929 1400
spec 622 17 920
spec 1401 113 1402
mp 1393 1403 920
mp 1175 1389 1404
subst 552 1 0 1168 1405
mp 381 920 1406
intro 1407
gen 1408
mp 1147 1152 1409
intro 1410
dne 1411
intro 1412
mp 814 1133 1413
intro 1414
intro 1415
gen 1416
gen 1417
gen 1418
mp 821 1052 1419
intro 1420
= 0 0
imp 381 1422
+ 67 0
= 1424 0
imp 1425 80
all 1426
imp 1427 80
imp 1428 80
imp 387 1429
imp 1430 80
imp 387 1431
imp 1432 80
imp 1423 1433
imp 1434 80
= 781 0
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
imp 664 1440
imp 1441 80
imp 362 1442
imp 1443 80
imp 473 1444
imp 1445 80
imp 1145 105
imp 1446 1447
imp 946 381
= 170 128
imp 1450 80
all 1451
imp 1452 80
+ 451 17
= 1454 0
imp 1455 80
all 1456
imp 1457 80
imp 1458 80
imp 1453 1459
imp 1460 80
imp 951 1461
imp 1462 80
imp 1449 1463
imp 1464 80
imp 1164 105
imp 1465 1466
all 1467
all 1448
all 1469
spec 797 0 920
spec 1470 5 1471
spec 1468 1 1472
spec 1448 0 1473
mp 809 1474 920
refl 0
law 1476
intro 1477
mp 1423 920 1478
mp 387 920 920
* 5 0
+ 1481 0
= 1482 0
spec 1426 0 920
* 17 0
+ 1485 0
= 1486 1
+ 0 0
add0 0
law 1489
+ 1 0
= 1486 1491
mul0 5
law 1493
refl 1482
law 1495
subst 1492 1481 0 1494 1496
subst 1487 1488 0 1490 1497
mp 1483 1484 1498
intro 1499
mp 1428 1480 1500
intro 1501
intro 1502
mp 1432 1479 1503
intro 1504
mp 1435 1475 1505
intro 1506
gen 1507
gen 1508
mp 812 1421 1509
intro 1510
imp 356 80
imp 1185 783
imp 1513 80
= 1454 259
imp 1515 80
all 1516
imp 1517 80
imp 1518 80
imp 1453 1519
imp 1520 80
= 113 17
imp 535 1516
imp 1523 80
imp 1522 80
imp 105 1525
= 510 259
imp 1527 80
all 1528
imp 1529 80
+ 449 113
= 1531 259
imp 1532 80
imp 1530 1533
imp 1534 80
+ 511 1
= 1536 756
imp 1537 80
all 1538
imp 1539 80
* 259 17
+ 1541 128
= 1542 756
imp 1543 80
imp 1540 1544
imp 1545 80
+ 590 1
= 1547 756
imp 1548 80
imp 1283 1549
imp 1550 80
= 128 1
imp 1552 80
imp 37 1553
imp 1554 80
imp 1551 1555
imp 1546 1556
s 756
+ 1558 1
= 1559 895
imp 1560 80
all 1561
imp 1562 80
* 756 113
+ 1564 259
= 1565 895
imp 1566 80
imp 1563 1567
imp 1568 80
+ 757 1
= 1570 895
imp 1571 80
imp 1343 1572
imp 1573 80
= 259 1
imp 1575 80
imp 551 1576
imp 1577 80
imp 1574 1578
imp 1569 1579
all 1580
= 531 1296
imp 1582 80
all 1583
imp 1584 80
* 895 128
+ 1586 17
= 1587 1296
imp 1588 80
imp 1585 1589
imp 1590 80
= 7 1296
imp 1592 80
all 1593
imp 1594 80
+ 1297 1
= 1596 1296
imp 1597 80
imp 1595 1598
imp 1599 80
= 128 5
imp 1601 553
imp 1602 80
imp 1600 1603
imp 1591 1604
all 1605
all 1606
v n9
= 531 1608
imp 1609 80
all 1610
imp 1611 80
* 1296 113
+ 1613 17
= 1614 1608
imp 1615 80
imp 1612 1616
imp 1617 80
= 7 1608
imp 1619 80
all 1620
imp 1621 80
+ 1356 1
= 1623 1608
imp 1624 80
imp 1622 1625
imp 1626 80
imp 1627 555
imp 1618 1628
all 1629
all 1630
all 1631
v n10
= 537 1633
imp 1634 80
imp 535 1635
imp 1636 80
= 546 1633
imp 1638 80
imp 545 1639
imp 1640 80
imp 1641 555
imp 1637 1642
all 1643
all 1644
all 1645
all 1646
spec 562 259 920
spec 1647 128 1648
spec 1632 5 1649
spec 1607 113 1650
spec 1581 1 1651
spec 1557 17 1652
mp 1535 1653 920
mp 1524 1654 920
mp 1522 920 920
intro 1656
intro 1657
mp 1526 1655 1658
intro 1659
dne 1660
intro 1661
mp 535 920 920
mp 1515 1663 920
intro 1664
mp 1524 1662 1665
mp 1522 920 1666
intro 1667
gen 1668
mp 1517 920 1669
intro 1670
dne 1671
intro 1672
mp 1518 920 920
intro 1674
intro 1675
mp 1520 920 1676
intro 1677
dne 1678
mp 1518 1673 1679
intro 1680
mp 1453 920 920
intro 1682
intro 1683
mp 1520 920 1684
intro 1685
dne 1686
mp 1453 1681 1687
intro 1688
= 5 128
imp 946 1690
imp 951 1521
imp 1692 80
imp 1691 1693
mp 1692 920 920
intro 1695
intro 1696
mp 1694 920 1697
intro 1698
dne 1699
= 0 113
imp 1701 80
= 2 128
imp 1703 80
all 1704
imp 1705 80
= 0 1
imp 1707 80
imp 1708 221
imp 98 1709
spec 211 0 920
spec 1710 113 1711
spec 98 113 920
mp 1706 1712 1713
subst 192 0 113 920 1477
mp 946 920 1715
intro 1716
mp 1702 1714 1717
mp 951 1700 1718
mp 1521 1689 1719
intro 1720
mp 1185 920 920
mp 782 1722 920
intro 1723
mp 1514 1721 1724
mp 37 920 1725
intro 1726
gen 1727
mp 784 920 1728
intro 1729
dne 1730
intro 1731
mp 785 920 920
intro 1733
intro 1734
mp 787 920 1735
intro 1736
dne 1737
mp 785 1732 1738
intro 1739
mp 664 920 920
intro 1741
intro 1742
mp 787 920 1743
intro 1744
dne 1745
mp 664 1740 1746
intro 1747
mp 789 920 920
intro 1749
intro 1750
mp 791 920 1751
intro 1752
dne 1753
= 0 17
imp 1755 80
= 2 113
imp 1757 80
all 1758
imp 1759 80
spec 1710 17 1711
spec 98 17 920
mp 1760 1761 1762
subst 192 0 17 920 1477
mp 356 920 1764
intro 1765
mp 1756 1763 1766
mp 362 1754 1767
mp 788 1748 1768
mp 105 920 1769
intro 1770
mp 358 920 920
intro 1772
intro 1773
mp 374 920 1774
intro 1775
dne 1776
mp 356 1777 920
refl 1
law 1779
subst 822 1 113 1778 1780
mp 780 920 920
intro 1782
intro 1783
mp 791 920 1784
intro 1785
dne 1786
mp 356 1787 920
subst 552 113 1 1781 1788
mp 105 920 1789
intro 1790
mp 1512 1771 1791
intro 1792
dne 1793
intro 1794
intro 1795
gen 1796
gen 1797
gen 1798
gen 1799
mp 798 1511 1800
intro 1801
imp 720 80
+ 113 757
+ 17 759
= 1804 1805
imp 1806 80
all 1807
imp 1808 80
imp 1809 80
all 1810
imp 1811 80
+ 128 1297
+ 17 1299
= 1813 1814
imp 1815 80
all 1816
imp 1817 80
imp 1818 80
all 1819
imp 1820 80
= 531 756
imp 1822 80
all 1823
imp 1824 80
imp 1283 552
imp 1825 1826
imp 1821 1827
+ 113 1356
+ 17 1358
= 1829 1830
imp 1831 80
all 1832
imp 1833 80
imp 1834 80
all 1835
imp 1836 80
imp 1343 105
imp 1326 1838
imp 1837 1839
all 1840
spec 669 128 920
spec 1841 5 1842
spec 1828 1 1843
= 758 1805
imp 1845 80
all 1846
imp 1847 80
imp 1848 80
all 1849
imp 1850 80
+ 259 759
= 1804 1852
imp 1853 80
all 1854
imp 1855 80
imp 1856 80
all 1857
imp 1858 80
+ 756 1299
= 1813 1860
imp 1861 80
all 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
+ 756 1297
= 1868 1814
imp 1869 80
all 1870
imp 1871 80
imp 1872 80
all 1873
imp 1874 80
imp 1875 1821
imp 1867 1876
+ 113 1358
= 1357 1878
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
= 1357 1830
imp 1886 80
all 1887
imp 1888 80
imp 1889 80
all 1890
imp 1891 80
imp 1837 1892
imp 1885 1893
all 1894
* 1608 5
+ 128 1896
* 1608 1
+ 113 1898
= 1897 1899
imp 1900 80
all 1901
imp 1902 80
imp 1903 80
all 1904
imp 1905 80
+ 113 1896
+ 17 1898
= 1907 1908
imp 1909 80
all 1910
imp 1911 80
imp 1912 80
all 1913
imp 1914 80
= 1897 1908
imp 1916 80
all 1917
imp 1918 80
imp 1919 80
all 1920
imp 1921 80
imp 1915 1922
imp 1906 1923
all 1924
all 1925
spec 691 128 920
spec 1926 5 1927
spec 1895 113 1928
spec 1877 1 1929
imp 1256 1102
= 1284 259
imp 1932 80
all 1933
imp 1934 80
imp 1935 80
imp 1283 1936
imp 1937 80
imp 1262 1938
imp 1939 80
imp 1931 1940
imp 1941 80
+ 17 1297
= 1943 1860
imp 1944 80
all 1945
imp 1946 80
imp 1947 80
all 1948
imp 1949 80
imp 1942 1950
= 1 259
imp 381 1952
= 392 756
imp 1954 80
all 1955
imp 1956 80
imp 1957 80
imp 391 1958
imp 1959 80
imp 387 1960
imp 1961 80
imp 1953 1962
imp 1963 80
+ 895 363
= 437 1965
imp 1966 80
all 1967
imp 1968 80
imp 1969 80
all 1970
imp 1971 80
imp 1964 1972
all 1973
spec 587 113 920
spec 1974 128 1975
spec 1951 5 1976
mp 742 1977 920
mp 1859 1930 1978
+ 128 757
= 1980 1805
imp 1981 80
all 1982
imp 1983 80
imp 1984 80
all 1985
imp 1986 80
+ 259 1299
= 1868 1988
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
all 1993
imp 1994 80
+ 259 1297
= 1996 1814
imp 1997 80
all 1998
imp 1999 80
imp 2000 80
all 2001
imp 2002 80
imp 2003 1875
imp 1995 2004
+ 895 1356
= 2006 1878
imp 2007 80
all 2008
imp 2009 80
imp 2010 80
all 2011
imp 2012 80
= 2006 1830
imp 2014 80
all 2015
imp 2016 80
imp 2017 80
all 2018
imp 2019 80
imp 1837 2020
imp 2013 2021
all 2022
spec 1926 113 1927
spec 2023 17 2024
spec 2005 1 2025
mp 767 2026 920
+ 17 757
= 2028 760
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
all 2033
imp 2034 80
+ 113 1297
= 2036 1814
imp 2037 80
all 2038
imp 2039 80
imp 2040 80
all 2041
imp 2042 80
+ 113 1299
= 1943 2044
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
imp 2043 2051
+ 17 1356
= 2053 1878
imp 2054 80
all 2055
imp 2056 80
imp 2057 80
all 2058
imp 2059 80
imp 1837 2060
all 2061
spec 471 128 920
spec 2062 1 2063
spec 2052 17 2064
imp 1256 357
= 1284 128
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
imp 1283 2071
imp 2072 80
imp 1262 2073
imp 2074 80
imp 2066 2075
imp 2076 80
= 1943 1988
imp 2078 80
all 2079
imp 2080 80
imp 2081 80
all 2082
imp 2083 80
imp 2077 2084
spec 1124 128 1125
spec 2085 1 2086
mp 755 2087 920
mp 2035 2065 2088
mp 1987 2027 2089
mp 1851 1979 2090
mp 1812 1844 2091
mp 739 920 920
intro 2093
intro 2094
mp 741 920 2095
intro 2096
dne 2097
= 0 128
imp 2099 80
= 2 259
imp 2101 80
all 2102
imp 2103 80
spec 1710 128 1711
spec 98 128 920
mp 2104 2105 2106
subst 192 0 128 920 1477
mp 720 920 2108
intro 2109
mp 2100 2107 2110
mp 726 2098 2111
mp 730 920 920
intro 2113
intro 2114
mp 737 2112 2115
intro 2116
dne 2117
mp 730 2092 2118
mp 752 920 920
intro 2120
intro 2121
mp 754 920 2122
intro 2123
dne 2124
mp 726 2125 2111
mp 545 920 920
intro 2127
intro 2128
mp 750 2126 2129
intro 2130
dne 2131
mp 545 2119 2132
mp 105 920 2133
intro 2134
mp 743 920 920
intro 2136
intro 2137
mp 754 920 2138
intro 2139
dne 2140
mp 720 2141 920
subst 822 1 17 2142 1780
+ 259 703
+ 128 48
= 2144 2145
imp 2146 80
all 2147
imp 2148 80
imp 2149 80
all 2150
imp 2151 80
imp 2152 1522
imp 1522 2152
imp 2154 80
imp 2153 2155
+ 756 703
= 2157 705
imp 2158 80
all 2159
imp 2160 80
imp 2161 80
all 2162
imp 2163 80
imp 2164 1552
imp 1552 2164
imp 2166 80
imp 2165 2167
imp 2168 80
spec 718 113 920
spec 2169 17 2170
mp 2153 920 920
intro 2172
intro 2173
mp 2156 2171 2174
intro 2175
dne 2176
+ 756 66
+ 259 67
= 2178 2179
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
subst 2186 128 0 920 920
mp 2152 2177 2187
subst 1552 17 1 2143 2188
mp 722 920 920
intro 2190
intro 2191
mp 741 920 2192
intro 2193
dne 2194
mp 720 2195 920
subst 552 113 1 2189 2196
mp 105 920 2197
intro 2198
mp 1803 2135 2199
intro 2200
dne 2201
intro 2202
mp 768 920 2203
= 1804 760
imp 2205 80
all 2206
imp 2207 80
imp 2208 80
all 2209
imp 2210 80
+ 113 759
= 758 2212
imp 2213 80
all 2214
imp 2215 80
imp 2216 80
all 2217
imp 2218 80
= 1868 1300
imp 2220 80
all 2221
imp 2222 80
imp 2223 80
all 2224
imp 2225 80
imp 1821 1875
imp 2226 2227
spec 2023 5 2024
spec 2228 17 2229
= 1943 1300
imp 2231 80
all 2232
imp 2233 80
imp 2234 80
all 2235
imp 2236 80
imp 1821 2237
spec 2062 5 2063
spec 2238 113 2239
mp 1859 2240 1978
mp 2219 2230 2241
refl 5
law 2243
subst 382 5 1 920 2244
subst 2084 1 5 2245 2088
mp 2211 2242 2246
intro 2247
mp 769 2204 2248
intro 2249
intro 2250
intro 2251
gen 2252
gen 2253
gen 2254
gen 2255
gen 2256
mp 779 1802 2257
intro 2258
* 0 17
+ 128 2260
= 2261 1
= 704 1
+ 17 0
add0 17
law 2265
= 704 114
spec 49 1 920
refl 705
law 2269
subst 2267 48 0 2268 2270
subst 2263 2264 17 2266 2271
subst 2262 705 17 2272 920
= 1 2261
+ 113 0
add0 113
law 2276
= 2261 129
spec 49 5 920
refl 704
law 2280
subst 2278 703 0 2279 2281
subst 2262 2275 113 2277 2282
subst 2274 704 113 2283 2281
subst 1552 704 17 2273 2284
mp 1522 920 2285
intro 2286
gen 2287
mp 708 920 2288
intro 2289
dne 2290
mp 37 920 2291
intro 2292
gen 2293
mp 711 920 2294
intro 2295
dne 2296
intro 2297
mp 713 920 2298
+ 128 703
= 2300 705
imp 2301 80
all 2302
imp 2303 80
imp 2304 80
all 2305
imp 2306 80
+ 17 703
= 2308 705
imp 2309 80
all 2310
imp 2311 80
imp 2312 80
all 2313
imp 2314 80
spec 701 0 920
spec 2315 5 2316
subst 2307 5 1 920 2317
intro 2318
mp 714 2299 2319
intro 2320
gen 2321
gen 2322
mp 719 2259 2323
intro 2324
+ 5 1485
+ 5 67
= 2326 2327
imp 2328 80
all 2329
imp 2330 80
spec 698 0 920
+ 1 1481
= 2333 2333
spec 2329 0 920
refl 2333
law 2336
mp 2334 2335 2337
intro 2338
mp 2331 2332 2339
intro 2340
gen 2341
gen 2342
mp 702 2325 2343
intro 2344
= 1996 1300
imp 2346 80
all 2347
imp 2348 80
imp 2349 80
all 2350
+ 259 1358
= 2006 2352
imp 2353 80
all 2354
imp 2355 80
imp 2356 80
all 2357
imp 2358 80
+ 1296 1896
+ 756 1898
= 2360 2361
imp 2362 80
all 2363
imp 2364 80
imp 2365 80
all 2366
imp 2367 80
* 1296 134
+ 895 2369
= 2370 2352
imp 2371 80
all 2372
imp 2373 80
spec 2366 136 920
* 895 136
+ 756 2376
* 895 25
+ 128 2378
= 2377 2379
spec 2372 25 920
= 2370 1
* 895 113
+ 756 2383
+ 2384 1297
* 1296 128
+ 895 2386
* 1296 17
+ 2387 2388
= 2389 1
* 895 17
+ 259 2391
+ 2392 1297
+ 756 1613
+ 2394 2388
= 2395 1
+ 1996 2391
+ 756 2388
+ 2398 1613
= 2399 1
+ 1300 2391
+ 1357 1613
= 2402 1
* 1 895
* 17 895
+ 2405 128
+ 2404 2406
* 1296 136
+ 259 2408
= 1 2409
= 2409 1
+ 2404 2405
+ 128 2412
* 5 1296
* 113 1296
+ 2414 2415
+ 259 2416
= 2417 1
+ 128 2405
+ 2404 2419
+ 259 2415
+ 2414 2421
+ 2414 1
= 2422 2423
+ 259 1
+ 1 259
= 2425 2426
spec 15 128 920
spec 2427 2405 2428
refl 2420
law 2430
subst 2424 2419 2406 2429 2431
+ 259 2423
+ 2414 2425
= 2433 2434
+ 756 8
+ 756 1
+ 5 2437
= 2436 2438
all 2439
spec 34 128 920
spec 2440 2404 2441
spec 2435 2405 2442
subst 2418 2420 2407 2432 2443
= 2409 2425
= 2408 1
* 895 42
* 1296 651
= 2448 1
+ 1299 2391
+ 1356 1613
= 2451 1
+ 2404 2391
+ 2414 1613
= 2454 2423
* 1 1296
= 1358 2456
spec 63 895 920
spec 2457 17 2458
refl 2453
law 2460
subst 2455 2391 2405 2459 2461
+ 1 1613
= 2451 2463
spec 2457 1 2458
refl 2450
law 2466
subst 2464 1299 2404 2465 2467
subst 2452 2453 2412 2462 2468
* 1296 8
+ 1356 1358
= 2470 2471
* 1608 8
+ 1896 1898
= 2473 2474
all 2475
spec 71 895 920
spec 2476 1 2477
spec 2472 17 2478
subst 2449 2450 2412 2469 2479
= 2408 1358
+ 1 113
= 114 2482
spec 15 17 920
spec 2483 1 2484
refl 2378
law 2486
subst 2481 25 42 2485 2487
subst 2446 2447 2412 2480 2488
refl 2379
law 2490
subst 2445 2378 2412 2489 2491
subst 2411 2413 2407 2444 2492
subst 2410 2379 2407 2493 2491
+ 2404 128
+ 2495 2405
+ 2414 259
+ 2497 2415
= 2498 1
+ 2497 1
= 2500 2434
* 17 1608
+ 2502 5
+ 2503 1
+ 2502 8
= 2504 2505
all 2506
spec 23 2404 920
spec 2507 128 2508
spec 2501 2405 2509
subst 2499 2420 2407 2432 2510
+ 2495 2391
+ 2497 1613
= 2513 2500
refl 2512
law 2515
subst 2514 2391 2405 2459 2516
= 2402 2463
= 1357 1
+ 128 2404
spec 2427 2404 2428
= 1357 2425
refl 1300
law 2523
subst 2522 1299 2404 2465 2524
subst 2519 2520 2495 2521 2525
refl 2401
law 2527
subst 2518 1300 2495 2526 2528
subst 2403 2512 2496 2517 2529
subst 2403 2496 2407 2511 2530
subst 2403 2407 2379 2494 2531
= 2399 2463
refl 2397
law 2534
subst 2533 1996 1300 920 2535
subst 2400 2401 2379 2532 2536
* 5 895
+ 2405 259
+ 2538 2539
= 1 2399
+ 2538 259
+ 2542 2405
* 17 1296
+ 2544 756
+ 2545 2415
= 2546 1
+ 259 2405
+ 2538 2548
+ 756 2415
+ 2544 2550
+ 2544 1
= 2551 2552
+ 1 756
= 2437 2554
spec 15 259 920
spec 2555 2405 2556
refl 2549
law 2558
subst 2553 2548 2539 2557 2559
+ 2545 1
+ 2544 2437
= 2561 2562
* 113 1608
+ 2564 5
+ 2565 1
+ 2564 8
= 2566 2567
all 2568
spec 23 2538 920
spec 2569 259 2570
spec 2563 2405 2571
subst 2547 2549 2540 2560 2572
+ 2542 2391
+ 2545 1613
= 2575 2561
refl 2574
law 2577
subst 2576 2391 2405 2459 2578
= 2398 1
+ 259 2538
spec 2555 2538 2556
= 2398 2437
spec 2457 5 2458
refl 1996
law 2585
subst 2583 1297 2538 2584 2586
subst 2580 2581 2542 2582 2587
subst 2533 1996 2542 2588 2535
subst 2400 2574 2543 2579 2589
subst 2400 2543 2540 2573 2590
subst 2541 2397 2540 2591 2535
+ 2539 2538
+ 2415 756
+ 2594 2544
= 2595 1
+ 2405 2542
+ 2415 2552
+ 2415 1
+ 2544 2599
= 2598 2600
* 128 1608
+ 2602 8
+ 2602 1
+ 5 2604
= 2603 2605
all 2606
spec 34 2405 920
spec 2607 2538 2608
spec 2601 259 2609
+ 2405 2581
+ 756 2544
+ 2415 2612
= 2613 2599
refl 2611
law 2615
subst 2614 2581 2542 2582 2616
+ 2594 1
+ 2415 2437
= 2618 2619
+ 2602 5
+ 2621 1
= 2622 2603
all 2623
spec 23 2405 920
spec 2624 259 2625
spec 2620 2538 2626
subst 2596 2611 2597 2617 2627
subst 2596 2597 2540 2610 2628
+ 2539 1297
+ 2594 2388
= 2631 2618
refl 2630
law 2633
subst 2632 1297 2538 2584 2634
+ 1 2388
= 2395 2636
= 2394 1
= 2394 2437
refl 2392
law 2640
subst 2639 2391 2405 2459 2641
subst 2638 2548 2539 2557 2642
refl 2393
law 2644
subst 2637 2392 2539 2643 2645
subst 2396 2630 2593 2635 2646
subst 2396 2593 2540 2629 2647
subst 2396 2540 2397 2592 2648
subst 2396 2397 2379 2537 2649
= 2389 2636
refl 2385
law 2652
subst 2651 2384 2392 920 2653
subst 2390 2393 2379 2650 2654
* 113 895
+ 2656 756
+ 2538 2657
= 1 2389
+ 2657 2538
* 128 1296
+ 2661 895
+ 2662 2544
= 2663 1
+ 2538 756
+ 2656 2665
+ 2661 2552
+ 2661 1
+ 2544 2668
= 2667 2669
* 259 1608
+ 2671 8
+ 2671 1
+ 5 2673
= 2672 2674
all 2675
spec 34 2656 920
spec 2676 2538 2677
spec 2670 756 2678
+ 756 2538
+ 2656 2680
+ 895 2544
+ 2661 2682
= 2683 2668
+ 895 1
+ 1 895
= 2685 2686
spec 15 756 920
spec 2687 2538 2688
refl 2681
law 2690
subst 2684 2680 2665 2689 2691
+ 2662 1
+ 2661 2685
= 2693 2694
+ 2671 5
+ 2696 1
= 2697 2672
all 2698
spec 23 2656 920
spec 2699 756 2700
spec 2695 2538 2701
subst 2664 2681 2666 2692 2702
subst 2664 2666 2658 2679 2703
+ 2657 1297
+ 2662 2388
= 2706 2693
refl 2705
law 2708
subst 2707 1297 2538 2584 2709
= 2387 1
+ 756 2656
spec 2687 2656 2688
= 2387 2685
spec 2457 113 2458
refl 2384
law 2716
subst 2714 2383 2656 2715 2717
subst 2711 2712 2657 2713 2718
subst 2651 2384 2657 2719 2653
subst 2390 2705 2660 2710 2720
subst 2390 2660 2658 2704 2721
subst 2659 2385 2658 2722 2653
+ 2538 2656
+ 756 2724
+ 2544 2661
+ 895 2726
= 2727 1
+ 2538 2712
+ 895 2661
+ 2544 2730
= 2731 2552
refl 2729
law 2733
subst 2732 2712 2657 2713 2734
+ 895 2552
+ 2544 2685
= 2736 2737
+ 1296 8
+ 1296 1
+ 5 2740
= 2739 2741
all 2742
spec 34 756 920
spec 2743 2538 2744
spec 2738 2656 2745
subst 2728 2729 2658 2735 2746
= 2370 2685
= 2369 1
* 895 651
* 1296 589
= 2751 1
+ 1297 2383
+ 2388 2386
= 2754 1
+ 2538 2383
+ 2544 2386
= 2757 2552
refl 2756
law 2759
subst 2758 2383 2656 2715 2760
+ 1 2386
= 2754 2762
refl 2753
law 2764
subst 2763 1297 2538 2584 2765
subst 2755 2756 2724 2761 2766
* 1296 25
+ 2388 1358
= 2768 2769
spec 2476 5 2477
spec 2770 113 2771
subst 2752 2753 2724 2767 2772
= 2369 1358
+ 1 128
= 129 2775
spec 15 113 920
spec 2776 5 2777
refl 2376
law 2779
subst 2774 136 651 2778 2780
subst 2749 2750 2724 2773 2781
refl 2377
law 2783
subst 2748 2376 2724 2782 2784
subst 2382 2725 2658 2747 2785
subst 2382 2658 2385 2723 2786
subst 2382 2385 2379 2655 2787
mp 2380 2381 2788
intro 2789
mp 2374 2375 2790
intro 2791
mp 2368 920 2792
intro 2793
gen 2794
mp 2348 920 2795
intro 2796
dne 2797
mp 2359 920 2798
intro 2799
gen 2800
mp 2351 920 2801
intro 2802
dne 2803
mp 2226 920 2804
intro 2805
gen 2806
mp 606 920 2807
intro 2808
dne 2809
mp 2219 920 2810
intro 2811
gen 2812
mp 609 920 2813
intro 2814
dne 2815
intro 2816
intro 2817
gen 2818
gen 2819
gen 2820
gen 2821
mp 692 2345 2822
intro 2823
= 8 113
imp 2825 80
all 2826
imp 2827 80
imp 2828 552
imp 122 2829
spec 215 5 920
spec 2830 1 2831
+ 5 128
= 531 2833
imp 2834 80
all 2835
imp 2836 80
imp 2837 122
imp 686 2838
+ 5 259
= 170 2840
imp 2841 80
all 2842
imp 2843 80
imp 2844 109
imp 1812 2845
all 2846
spec 659 17 920
spec 2847 5 2848
spec 2839 1 2849
mp 459 2850 920
= 114 651
imp 2852 80
all 2853
imp 2854 80
= 129 5
imp 2856 80
all 2857
imp 2858 80
= 531 5
imp 2860 80
all 2861
imp 2862 80
imp 2859 2863
imp 1185 2864
= 510 17
imp 2866 80
all 2867
imp 2868 80
= 510 5
imp 2870 80
all 2871
imp 2872 80
imp 109 2873
imp 2869 2874
all 2875
spec 126 6 920
spec 2876 17 2877
spec 2865 42 2878
mp 664 2879 920
= 25 42
spec 2853 1 920
mp 2881 2882 2485
intro 2883
mp 2855 2880 2884
mp 655 2851 2885
mp 109 2832 2886
= 7 592
imp 2888 80
all 2889
imp 2890 80
= 170 2833
imp 2892 80
all 2893
imp 2894 80
imp 2895 109
imp 679 2896
spec 2847 1 2848
spec 2897 5 2898
+ 128 593
= 1080 2900
imp 2901 80
all 2902
imp 2903 80
imp 2904 80
all 2905
imp 2906 80
imp 686 2907
= 2028 2212
imp 2909 80
all 2910
imp 2911 80
imp 2912 80
all 2913
imp 2914 80
imp 1812 2915
all 2916
spec 471 17 920
spec 2917 5 2918
spec 2908 1 2919
mp 459 2920 920
mp 468 2899 2921
= 114 592
imp 2923 80
all 2924
imp 2925 80
imp 2859 187
imp 1453 2927
+ 5 17
= 531 17
imp 2930 80
all 2931
imp 2932 80
imp 109 2863
imp 2933 2934
all 2935
spec 126 194 920
spec 2936 17 2937
spec 2928 2929 2938
mp 341 2939 920
= 18 2929
spec 2924 5 920
spec 2483 5 2484
mp 2941 2942 2943
intro 2944
mp 2926 2940 2945
mp 2891 2922 2946
mp 205 2887 2947
intro 2948
intro 2949
intro 2950
gen 2951
gen 2952
gen 2953
mp 670 2824 2954
intro 2955
= 170 17
imp 2957 80
all 2958
imp 2959 80
spec 182 5 920
+ 651 1
= 2962 17
imp 2963 80
all 2964
imp 2965 80
= 531 589
imp 2967 80
all 2968
imp 2969 80
+ 589 1
= 2971 5
imp 2972 80
all 2973
imp 2974 80
imp 2975 2863
imp 2970 2976
spec 2876 42 2877
spec 2977 5 2978
mp 655 2979 920
imp 187 2975
imp 679 2981
+ 17 259
+ 2983 1
= 2984 5
imp 2985 80
all 2986
imp 2987 80
imp 187 2988
imp 1812 2989
all 2990
spec 649 17 920
spec 2991 1 2992
spec 2982 5 2993
mp 468 2994 2921
imp 122 80
imp 2996 341
spec 507 5 920
spec 2997 1 2998
mp 201 2999 920
mp 391 2995 3000
mp 2966 2980 3001
mp 2960 2961 3002
intro 3003
dne 3004
intro 3005
intro 3006
gen 3007
gen 3008
gen 3009
mp 660 2956 3010
intro 3011
= 25 169
imp 3013 80
all 3014
imp 3015 80
= 114 319
imp 3017 80
all 3018
imp 3019 80
imp 2863 122
imp 3020 3021
= 129 17
imp 3023 80
all 3024
imp 3025 80
imp 109 2859
imp 3026 3027
all 3028
spec 126 5 920
spec 3029 6 3030
spec 3022 1 3031
spec 103 5 920
mp 3016 3032 3033
mp 187 3034 920
+ 113 128
+ 3036 1
= 3037 17
imp 3038 80
all 3039
imp 3040 80
= 160 17
imp 3042 80
all 3043
imp 3044 80
= 3037 136
imp 3046 80
all 3047
imp 3048 80
+ 128 259
+ 3050 1
= 3051 134
imp 3052 80
all 3053
imp 3054 80
= 135 5
imp 3056 80
all 3057
imp 3058 80
= 3051 5
imp 3060 80
all 3061
imp 3062 80
imp 3059 3063
imp 3055 3064
+ 259 756
+ 3066 1
= 3067 17
imp 3068 80
all 3069
imp 3070 80
= 3067 5
imp 3072 80
all 3073
imp 3074 80
imp 109 3075
imp 3071 3076
all 3077
spec 126 592 920
spec 3078 25 3079
spec 3065 5 3080
= 114 113
imp 3082 80
all 3083
imp 3084 80
= 129 128
imp 3086 80
all 3087
imp 3088 80
= 2425 5
imp 3090 80
all 3091
imp 3092 80
+ 128 5
= 3051 3094
imp 3095 80
all 3096
imp 3097 80
imp 3093 3098
imp 3089 3099
= 2425 259
imp 3101 80
all 3102
imp 3103 80
+ 259 17
+ 3105 1
+ 259 5
= 3106 3107
imp 3108 80
all 3109
imp 3110 80
imp 109 3111
imp 3104 3112
all 3113
= 2437 113
imp 3115 80
all 3116
imp 3117 80
+ 756 17
+ 3119 1
= 3120 136
imp 3121 80
all 3122
imp 3123 80
imp 109 3124
imp 3118 3125
all 3126
all 3127
spec 145 17 920
spec 3128 17 3129
spec 3114 113 3130
spec 3100 1 3131
spec 93 17 920
mp 3085 3132 3133
= 593 5
imp 3135 80
all 3136
imp 3137 80
imp 193 3093
imp 3138 3139
spec 235 113 920
spec 3140 1 3141
+ 134 593
= 602 3143
imp 3144 80
all 3145
imp 3146 80
imp 3147 80
all 3148
imp 3149 80
imp 3150 929
imp 929 3150
imp 3152 80
imp 3151 3153
+ 3105 759
= 758 3155
imp 3156 80
all 3157
imp 3158 80
imp 3159 80
all 3160
imp 3161 80
imp 3162 3138
imp 3138 3162
imp 3164 80
imp 3163 3165
imp 3166 80
+ 624 1299
= 2036 3168
imp 3169 80
all 3170
imp 3171 80
imp 3172 80
all 3173
imp 3174 80
= 759 5
imp 3176 80
all 3177
imp 3178 80
imp 3175 3179
imp 3179 3175
imp 3181 80
imp 3180 3182
imp 3183 80
all 3184
spec 639 113 920
spec 3185 17 3186
spec 3167 1 3187
mp 3151 920 920
intro 3189
intro 3190
mp 3154 3188 3191
intro 3192
dne 3193
= 1 136
refl 25
law 3196
subst 3195 25 5 920 3197
subst 1851 5 25 3198 920
mp 3150 3194 3199
mp 929 3142 3200
mp 193 3201 920
mp 2859 3134 3202
mp 3049 3081 3203
= 136 1
imp 3205 3059
spec 111 25 920
spec 3206 5 3207
mp 106 3208 920
mp 3045 3204 3209
intro 3210
= 113 1
imp 3212 80
imp 2873 3213
spec 190 17 920
spec 3214 5 3215
mp 2933 3216 920
= 2275 1
= 2275 114
subst 822 1 0 920 1780
refl 2264
law 3221
subst 3219 0 1 3220 3222
subst 3218 25 5 920 3223
= 1 2275
subst 3225 2264 17 2266 3222
subst 3212 2264 5 3224 3226
mp 37 3217 3227
intro 3228
mp 193 3211 3229
mp 3041 920 3230
intro 3231
gen 3232
mp 108 3035 3233
intro 3234
dne 3235
intro 3236
intro 3237
gen 3238
gen 3239
gen 3240
mp 650 3012 3241
intro 3242
imp 1400 929
spec 447 17 920
spec 3244 1 3245
+ 624 449
+ 2275 451
= 3247 3248
imp 3249 80
all 3250
imp 3251 80
imp 3252 80
all 3253
imp 3254 80
+ 592 590
+ 2264 593
= 3256 3257
imp 3258 80
all 3259
imp 3260 80
imp 3261 80
all 3262
imp 3263 80
= 671 1199
imp 3265 80
all 3266
imp 3267 80
imp 3268 80
all 3269
imp 3270 80
imp 3264 3271
+ 589 757
+ 592 759
= 3273 3274
imp 3275 80
all 3276
imp 3277 80
imp 3278 80
all 3279
imp 3280 80
= 1980 2212
imp 3282 80
all 3283
imp 3284 80
imp 3285 80
all 3286
imp 3287 80
imp 3281 3288
all 3289
+ 589 1297
+ 592 1299
= 3291 3292
imp 3293 80
all 3294
imp 3295 80
imp 3296 80
all 3297
imp 3298 80
= 1813 2044
imp 3300 80
all 3301
imp 3302 80
imp 3303 80
all 3304
imp 3305 80
imp 3299 3306
all 3307
all 3308
spec 614 17 920
spec 3309 1 3310
spec 3290 0 3311
spec 3272 5 3312
+ 128 113
+ 3314 590
= 3315 672
imp 3316 80
all 3317
imp 3318 80
imp 3319 80
all 3320
imp 3321 80
+ 5 0
= 1 2264
add0 5
law 3325
refl 3323
law 3327
subst 3324 3323 5 3326 3328
refl 8
law 3330
spec 2908 8 2919
mp 632 3332 920
subst 2907 8 8 3331 3333
subst 3322 5 3323 3329 3334
mp 3255 3313 3335
mp 1068 3246 3336
intro 3337
mp 633 920 3338
= 3247 461
imp 3340 80
all 3341
imp 3342 80
imp 3343 80
all 3344
imp 3345 80
+ 3314 593
= 1080 3347
imp 3348 80
all 3349
imp 3350 80
imp 3351 80
all 3352
imp 3353 80
imp 3322 3354
spec 2917 8 2918
spec 3355 5 3356
+ 128 0
+ 3358 593
= 1080 3359
imp 3360 80
all 3361
imp 3362 80
imp 3363 80
all 3364
imp 3365 80
imp 3271 3264
imp 3288 3281
all 3368
imp 3306 3299
all 3370
all 3371
spec 619 17 920
spec 3372 1 3373
spec 3369 0 3374
spec 3367 5 3375
spec 1401 1 1402
mp 426 3377 920
mp 1068 3376 3378
subst 3366 8 8 3331 3379
subst 3322 3323 5 3326 3380
mp 3346 3357 3381
intro 3382
mp 634 3339 3383
intro 3384
gen 3385
gen 3386
gen 3387
mp 640 3243 3388
intro 3389
= 450 1061
imp 3391 80
all 3392
imp 3393 80
imp 3394 80
all 3395
imp 3396 80
* 113 0
+ 17 3398
= 3399 438
imp 3400 80
all 3401
imp 3402 80
spec 3395 0 920
+ 0 67
= 2326 3405
spec 3401 1 920
= 3399 1
= 149 1
* 1 17
+ 0 149
= 1 3411
= 3411 1
+ 0 3410
spec 3 3410 920
= 3411 2
* 1 113
= 363 3417
spec 63 17 920
spec 3418 1 3419
refl 3405
law 3421
subst 3416 67 3410 3420 3422
subst 3413 3414 3410 3415 3423
subst 3412 3405 3410 3424 3422
subst 3409 3410 3405 3425 3420
= 1 149
refl 67
law 3428
subst 3427 67 5 920 3429
subst 552 67 3405 3426 3430
= 3399 25
mul0 17
law 3433
refl 2326
law 3435
subst 3432 1485 0 3434 3436
subst 3408 3323 5 3326 3437
subst 3408 5 3405 3431 3438
mp 3406 3407 3439
intro 3440
mp 3403 3404 3441
intro 3442
mp 3397 920 3443
intro 3444
gen 3445
mp 231 920 3446
intro 3447
dne 3448
intro 3449
gen 3450
gen 3451
mp 623 3390 3452
intro 3453
+ 113 259
+ 3455 757
+ 3036 759
= 3456 3457
imp 3458 80
all 3459
imp 3460 80
imp 3461 80
all 3462
imp 3463 80
+ 128 756
+ 3465 1297
+ 3050 1299
= 3466 3467
imp 3468 80
all 3469
imp 3470 80
imp 3471 80
all 3472
imp 3473 80
* 756 17
+ 3455 3475
= 3476 3457
imp 3477 80
all 3478
imp 3479 80
spec 3472 5 920
spec 3478 1 920
= 3476 1
+ 17 602
+ 259 3475
+ 113 3485
= 3486 1
+ 17 603
+ 113 1980
= 3489 1
* 1 259
+ 3491 592
+ 3036 757
= 1 3493
= 3493 1
+ 592 3491
* 5 756
+ 3036 3497
= 3498 1
+ 3491 113
+ 17 3500
+ 3497 1
+ 113 3502
+ 3497 114
= 3503 3504
+ 128 8
+ 5 129
= 3506 3507
all 3508
spec 34 17 920
spec 3509 3491 3510
spec 3505 113 3511
+ 113 3491
+ 17 3513
+ 128 3497
+ 113 3515
= 3516 114
spec 2776 3491 2777
refl 3514
law 3519
subst 3517 3513 3500 3518 3520
+ 113 129
= 3037 3522
+ 3094 1
= 3524 3506
all 3525
spec 23 17 920
spec 3526 113 3527
spec 3523 3491 3528
subst 3499 3514 3501 3521 3529
subst 3499 3501 3492 3512 3530
= 3493 3037
* 1 756
= 759 3533
spec 63 259 920
spec 3534 1 3535
refl 594
law 3537
subst 3532 593 3491 3536 3538
subst 3495 3496 3492 3531 3539
subst 3494 594 3492 3540 3538
= 3489 114
= 1980 1
= 1980 129
refl 603
law 3545
subst 3544 593 3491 3536 3546
subst 3543 3513 3500 3518 3547
refl 3488
law 3549
subst 3542 603 3500 3548 3550
subst 3490 3501 3492 3512 3551
subst 3490 3492 594 3541 3552
= 3486 114
refl 3484
law 3555
subst 3554 602 603 920 3556
subst 3487 3488 594 3553 3557
* 5 259
+ 3559 589
= 1 3486
+ 3559 128
+ 17 3562
* 17 756
+ 3564 1
+ 113 3565
+ 3564 114
= 3566 3567
spec 3509 3559 3510
spec 3568 128 3569
= 3485 1
+ 128 3559
spec 2427 3559 2428
= 3485 2425
spec 3534 5 3535
refl 602
law 3576
subst 3574 590 3559 3575 3577
subst 3571 3572 3562 3573 3578
subst 3554 602 3562 3579 3556
subst 3487 3563 3560 3570 3580
subst 3561 3484 3560 3581 3556
+ 589 3559
+ 3455 3564
= 3584 1
+ 17 3572
+ 259 3564
+ 113 3587
= 3588 114
refl 3586
law 3590
subst 3589 3572 3562 3573 3591
+ 3455 1
+ 113 2425
= 3593 3594
spec 3526 128 3527
spec 3595 3559 3596
subst 3585 3586 3563 3592 3597
subst 3585 3563 3560 3570 3598
= 3476 3593
refl 591
law 3601
subst 3600 590 3559 3575 3602
subst 3483 3583 3560 3599 3603
subst 3483 3560 3484 3582 3604
subst 3483 3484 594 3558 3605
mp 595 3482 3606
intro 3607
mp 3480 3481 3608
intro 3609
mp 3474 920 3610
intro 3611
gen 3612
mp 606 920 3613
intro 3614
dne 3615
mp 3464 920 3616
intro 3617
gen 3618
mp 609 920 3619
intro 3620
dne 3621
intro 3622
gen 3623
gen 3624
gen 3625
gen 3626
mp 620 3454 3627
intro 3628
= 3485 760
imp 3630 80
all 3631
imp 3632 80
spec 1993 5 920
spec 3631 1 920
= 3484 3488
+ 1 3485
+ 1 1980
= 3637 3638
= 3485 1980
imp 3639 3640
+ 1 2384
= 3642 13
= 2384 5
imp 3643 3644
all 3645
spec 46 602 920
spec 3646 603 3647
spec 3641 17 3648
= 1 3489
subst 3650 3488 3492 3552 3550
subst 3495 3492 3488 3651 3540
subst 3483 594 3488 3652 920
= 1 3476
subst 3654 591 3560 3604 3602
subst 3487 3560 591 3655 3581
subst 3487 591 3488 3653 3656
mp 3636 3649 3657
mp 604 3635 3658
intro 3659
mp 3633 3634 3660
intro 3661
mp 1995 920 3662
intro 3663
gen 3664
mp 597 920 3665
intro 3666
dne 3667
mp 767 920 3668
intro 3669
gen 3670
mp 600 920 3671
intro 3672
dne 3673
intro 3674
gen 3675
gen 3676
gen 3677
gen 3678
mp 615 3629 3679
intro 3680
+ 149 1
= 3682 128
imp 3683 80
imp 477 3684
imp 3685 80
imp 3686 80
all 3687
imp 3688 80
imp 362 3689
imp 3690 80
imp 1134 3691
imp 3692 80
imp 3693 80
all 3694
= 342 259
imp 3696 80
imp 341 3697
imp 3698 80
imp 3699 80
all 3700
imp 3701 80
imp 387 3702
imp 3703 80
imp 496 3704
imp 3705 80
imp 3706 80
all 3707
imp 3708 80
spec 504 17 920
spec 3709 5 3710
= 450 1093
imp 3712 80
all 3713
imp 3714 80
imp 3715 80
all 3716
imp 3717 80
spec 3716 1 920
+ 113 1485
= 2327 3720
spec 579 0 920
= 437 1
+ 149 17
= 3724 1
+ 128 3398
= 1 3726
= 3726 1
= 3726 129
refl 3720
law 3730
subst 3729 1485 0 3434 3731
subst 3728 2275 113 2277 3732
subst 3727 3720 113 3733 3731
= 148 259
imp 3735 80
imp 545 3736
imp 3737 80
imp 3738 80
all 3739
imp 3740 80
imp 951 3741
imp 3742 80
imp 1449 3743
imp 3744 80
imp 946 1102
= 952 259
imp 3747 80
all 3748
imp 3749 80
imp 3750 80
imp 477 3751
imp 3752 80
imp 951 3753
imp 3754 80
imp 3746 3755
imp 3756 80
imp 3757 3683
imp 3745 3758
imp 720 381
+ 1541 1
= 3761 756
imp 3762 80
imp 1283 3763
imp 3764 80
imp 3765 80
all 3766
imp 3767 80
imp 726 3768
imp 3769 80
imp 3760 3770
imp 3771 80
imp 720 1952
= 744 756
imp 3774 80
all 3775
imp 3776 80
imp 3777 80
imp 545 3778
imp 3779 80
imp 726 3780
imp 3781 80
imp 3773 3782
imp 3783 80
imp 3784 547
imp 3772 3785
all 3786
= 479 895
imp 3788 80
imp 477 3789
imp 3790 80
imp 3791 80
all 3792
imp 3793 80
imp 362 3794
imp 3795 80
imp 473 3796
imp 3797 80
= 1 756
imp 356 3799
= 364 895
imp 3801 80
all 3802
imp 3803 80
imp 3804 80
imp 341 3805
imp 3806 80
imp 362 3807
imp 3808 80
imp 3800 3809
imp 3810 80
= 342 756
imp 3811 3812
imp 3798 3813
all 3814
all 3815
spec 575 113 920
spec 3816 17 3817
spec 3787 1 3818
spec 3759 5 3819
mp 3693 3820 920
mp 792 3821 920
subst 3725 113 3720 3734 3822
+ 3410 5
= 1 3724
= 3724 42
refl 392
law 3827
subst 3826 67 3410 3420 3828
subst 3825 392 3824 3829 3828
+ 5 3410
spec 15 5 920
spec 2881 3410 3832
= 437 25
refl 2327
law 3835
subst 3834 67 3410 3420 3836
subst 3723 3831 3824 3833 3837
subst 3723 3824 392 3830 3838
subst 3723 392 3720 3823 3839
mp 3721 3722 3840
intro 3841
mp 581 3719 3842
intro 3843
mp 3718 920 3844
intro 3845
gen 3846
mp 3695 3711 3847
intro 3848
dne 3849
intro 3850
gen 3851
gen 3852
gen 3853
mp 588 3681 3854
intro 3855
imp 946 356
+ 536 1
= 3858 259
imp 3859 80
imp 545 3860
imp 3861 80
imp 3862 80
all 3863
imp 3864 80
imp 951 3865
imp 3866 80
imp 3857 3867
imp 3868 80
imp 3757 483
imp 3869 3870
imp 951 3871
imp 3784 550
imp 3772 3873
imp 726 3874
all 3875
imp 3812 80
imp 341 3877
imp 3878 80
imp 3811 3879
imp 3798 3880
imp 362 3881
all 3882
all 3883
spec 569 113 920
spec 3884 17 3885
spec 3876 5 3886
spec 3872 1 3887
mp 362 3888 1767
mp 490 3889 920
mp 375 3890 920
mp 343 920 920
intro 3892
intro 3893
mp 345 3891 3894
intro 3895
dne 3896
mp 343 920 3897
intro 3898
+ 478 5
= 3900 1
spec 3 1 920
= 3900 13
= 478 1
= 478 3410
refl 66
law 3906
subst 3905 17 0 920 3907
subst 3904 703 0 2279 3908
refl 342
law 3910
subst 3903 66 0 3909 3911
subst 3901 2 1 3902 3912
subst 3901 1 113 1778 3913
mp 343 920 3914
intro 3915
mp 1512 3899 3916
intro 3917
dne 3918
intro 3919
intro 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 576 3856 3925
intro 3926
mp 487 920 920
intro 3928
intro 3929
mp 489 920 3930
intro 3931
dne 3932
mp 362 3933 920
= 3900 128
imp 3935 80
imp 1453 3936
imp 3937 80
* 259 128
+ 3939 1
= 3940 756
imp 3941 80
imp 1283 3942
imp 3943 80
= 5 17
imp 3945 80
imp 3212 3946
+ 536 5
= 3948 259
imp 3949 80
imp 730 3950
imp 3951 80
+ 3939 17
= 3953 756
imp 3954 80
imp 1825 3955
imp 3956 80
imp 1551 1603
imp 3957 3958
= 510 895
imp 3960 80
all 3961
imp 3962 80
* 756 259
+ 3964 113
= 3965 895
imp 3966 80
imp 3963 3967
imp 3968 80
= 259 5
imp 3970 3213
imp 3971 80
imp 1574 3972
imp 3969 3973
all 3974
* 895 756
+ 3976 17
= 3977 1296
imp 3978 80
imp 1585 3979
imp 3980 80
= 756 5
imp 3982 553
imp 3983 80
imp 1600 3984
imp 3981 3985
all 3986
all 3987
spec 1632 113 1649
spec 3988 5 3989
spec 3975 1 3990
spec 3959 17 3991
mp 3952 3992 920
mp 1524 3993 920
mp 3945 920 920
intro 3995
intro 3996
mp 3947 3994 3997
intro 3998
dne 3999
subst 3944 5 17 4000 920
intro 4001
mp 1524 4002 1665
mp 541 920 4003
intro 4004
gen 4005
mp 1517 920 4006
intro 4007
dne 4008
intro 4009
mp 1518 4010 1679
intro 4011
mp 1453 4012 1687
intro 4013
mp 951 1700 920
mp 1521 4014 4015
intro 4016
mp 480 920 920
intro 4018
intro 4019
mp 482 920 4020
intro 4021
dne 4022
mp 480 4017 4023
intro 4024
mp 477 920 920
intro 4026
intro 4027
mp 482 920 4028
intro 4029
dne 4030
mp 477 4025 4031
intro 4032
mp 483 4033 920
mp 3938 920 4034
intro 4035
gen 4036
mp 485 3934 4037
intro 4038
dne 4039
intro 4040
intro 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
mp 570 3927 4047
intro 4048
= 259 194
imp 4050 80
all 4051
spec 312 128 920
= 217 319
imp 4054 80
all 4055
imp 4056 80
= 217 509
imp 4058 80
all 4059
imp 4060 80
imp 2873 221
imp 4061 4062
imp 109 221
imp 387 4064
all 4065
spec 126 51 920
spec 4066 169 4067
spec 4063 128 4068
imp 98 317
spec 176 0 920
spec 4070 17 4071
mp 1760 4072 1762
mp 4057 4069 4073
intro 1663
intro 4075
mp 540 920 4076
intro 4077
dne 4078
mp 535 4074 4079
mp 726 4053 4080
= 128 17
imp 551 80
imp 4082 4083
imp 4084 80
= 510 6
imp 4086 80
all 4087
imp 4088 80
* 194 128
+ 4090 113
= 4091 756
imp 4092 80
imp 4089 4093
imp 4094 80
* 194 17
+ 4096 5
= 4097 756
imp 4098 80
imp 174 4099
imp 4100 80
= 114 259
imp 4102 80
all 4103
imp 4104 80
= 2425 113
imp 4106 80
all 4107
imp 4108 80
= 2437 5
imp 4110 80
all 4111
imp 4112 80
= 8 756
imp 4114 80
all 4115
imp 4116 80
imp 4117 1575
imp 4113 4118
spec 215 128 920
spec 4119 17 4120
= 531 169
imp 4122 80
all 4123
imp 4124 80
* 6 113
+ 4126 17
= 4127 895
+ 55 128
= 4129 895
= 8 128
imp 4131 80
all 4132
imp 4133 80
imp 4130 4134
imp 4128 4135
imp 4125 4136
= 510 319
imp 4138 80
all 4139
imp 4140 80
* 169 5
+ 4142 113
= 4143 1296
* 169 1
+ 4145 259
= 4146 1296
imp 4147 205
imp 4144 4148
imp 4141 4149
all 4150
= 1536 509
imp 4152 80
all 4153
imp 4154 80
* 319 5
+ 4156 128
= 4157 1608
+ 324 17
= 4159 1608
imp 4160 205
imp 4158 4161
imp 4155 4162
all 4163
all 4164
= 517 1633
= 520 1633
imp 4167 205
imp 4166 4168
imp 515 4169
all 4170
all 4171
all 4172
v n11
= 517 4174
= 520 4174
imp 4176 205
imp 4175 4177
imp 515 4178
all 4179
all 4180
all 4181
all 4182
spec 529 756 920
spec 4183 1 4184
spec 4173 5 4185
spec 4165 113 4186
spec 4151 17 4187
spec 4137 128 4188
mp 174 4189 920
mp 4098 4190 920
mp 4092 4191 920
mp 4109 4121 4192
= 1536 169
imp 4194 80
all 4195
imp 4196 80
* 6 259
+ 4198 128
= 4199 895
+ 55 17
= 4201 895
imp 4202 4117
imp 4200 4203
imp 4197 4204
= 1559 319
imp 4206 80
all 4207
imp 4208 80
+ 4142 259
= 4210 1296
+ 4145 113
= 4212 1296
imp 4213 205
imp 4211 4214
imp 4209 4215
all 4216
s 895
+ 4218 1
= 4219 509
imp 4220 80
all 4221
imp 4222 80
+ 4156 756
= 4224 1608
imp 4225 4161
imp 4223 4226
all 4227
all 4228
spec 4173 113 4185
spec 4229 5 4230
spec 4217 128 4231
spec 4205 17 4232
mp 4089 4233 920
mp 4092 4234 920
mp 4098 4235 920
mp 4105 4193 4236
mp 4082 920 4237
+ 4090 5
= 4091 4239
= 2775 42
imp 4241 4082
= 2426 13
imp 4243 3970
all 4244
spec 46 113 920
spec 4245 5 4246
spec 4242 4090 4247
= 4199 1
= 895 1
= 4127 4201
refl 128
law 4252
subst 1952 128 17 4237 4253
refl 4097
law 4255
subst 4251 17 128 4254 4256
= 1 4127
subst 4258 4097 756 920 4256
subst 4250 4097 4239 4257 4259
subst 4249 756 4239 4260 920
mp 4240 4248 4261
mp 551 4238 4262
intro 4263
intro 4264
mp 4098 920 920
intro 4266
intro 4267
mp 4100 920 4268
intro 4269
dne 4270
mp 4098 4265 4271
intro 4272
mp 174 920 920
intro 4274
intro 4275
mp 4100 920 4276
intro 4277
dne 4278
mp 174 4273 4279
intro 4280
+ 3417 17
= 4282 895
imp 4283 80
imp 2863 4284
imp 4285 80
subst 4286 259 194 920 920
mp 4101 4281 4287
intro 4288
mp 4092 920 920
intro 4290
intro 4291
mp 4094 920 4292
intro 4293
dne 4294
mp 4092 4289 4295
intro 4296
mp 4089 920 920
intro 4298
intro 4299
mp 4094 920 4300
intro 4301
dne 4302
mp 4089 4297 4303
intro 4304
= 1536 5
imp 4306 80
all 4307
imp 4308 80
+ 3491 128
= 4310 895
imp 4311 80
imp 4309 4312
imp 4313 80
subst 4314 259 194 920 920
mp 4095 4305 4315
mp 4085 920 4316
intro 4317
gen 4318
mp 4052 4081 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
gen 4327
gen 4328
gen 4329
mp 563 4049 4330
intro 4331
* 511 17
+ 4333 128
s 4334
+ 4335 1
= 4336 4334
imp 4337 80
all 4338
imp 4339 80
spec 182 517 920
* 511 5
+ 4342 113
+ 4343 1
= 4344 4334
imp 4345 80
all 4346
imp 4347 80
= 4336 4343
imp 4349 80
all 4350
imp 4351 80
* 1558 113
+ 4353 259
s 4354
+ 4355 1
* 1558 17
+ 4357 128
= 4356 4358
imp 4359 80
all 4360
imp 4361 80
+ 4358 1
= 4363 5
imp 4364 80
all 4365
imp 4366 80
= 4356 5
imp 4368 80
all 4369
imp 4370 80
imp 4367 4371
imp 4362 4372
* 4218 128
+ 4374 756
s 4375
+ 4376 1
= 4377 17
imp 4378 80
all 4379
imp 4380 80
= 4377 5
imp 4382 80
all 4383
imp 4384 80
imp 109 4385
imp 4381 4386
all 4387
s 517
spec 126 4389 920
spec 4388 520 4390
spec 4373 517 4391
+ 4333 511
+ 4393 1
= 4394 4343
imp 4395 80
all 4396
imp 4397 80
= 4336 4393
imp 4399 80
all 4400
imp 4401 80
+ 4353 1558
= 4356 4403
imp 4404 80
all 4405
imp 4406 80
+ 4403 1
= 4408 5
imp 4409 80
all 4410
imp 4411 80
imp 4412 4371
imp 4407 4413
+ 516 509
spec 4388 4415 4390
spec 4414 520 4416
+ 4333 509
+ 4418 1
= 4419 4393
imp 4420 80
all 4421
imp 4422 80
= 4336 4418
imp 4424 80
all 4425
imp 4426 80
+ 4353 511
= 4356 4428
imp 4429 80
all 4430
imp 4431 80
+ 4428 1
= 4433 5
imp 4434 80
all 4435
imp 4436 80
imp 4437 4371
imp 4432 4438
+ 516 319
spec 4388 4440 4390
spec 4439 4415 4441
= 4389 4440
= 4335 1
imp 4444 4371
spec 111 4389 920
spec 4445 4440 4446
= 1 4418
addS 516 113
law 4449
refl 4440
law 4451
subst 4448 4440 4389 4450 4452
mp 4443 4447 4453
mp 4427 4442 4454
+ 4333 1
= 4456 4333
imp 4457 80
all 4458
imp 4459 80
+ 4353 1
= 4461 4353
imp 4462 80
all 4463
imp 4464 80
+ 4353 5
= 4433 4466
imp 4467 80
all 4468
imp 4469 80
imp 4309 4470
imp 4465 4471
+ 4374 1
= 4473 4374
imp 4474 80
all 4475
imp 4476 80
+ 4374 17
+ 4478 1
+ 4374 5
= 4479 4480
imp 4481 80
all 4482
imp 4483 80
imp 109 4484
imp 4477 4485
all 4486
s 1296
* 4488 259
+ 4489 1
= 4490 113
imp 4491 80
all 4492
imp 4493 80
+ 4489 17
+ 4495 1
= 4496 136
imp 4497 80
all 4498
imp 4499 80
imp 109 4500
imp 4494 4501
all 4502
all 4503
spec 145 516 920
spec 4504 516 4505
spec 4487 319 4506
spec 4472 509 4507
spec 93 516 920
mp 4460 4508 4509
mp 515 4510 920
mp 4423 4455 4511
mp 4402 4417 4512
+ 4342 1
= 4514 4343
imp 4515 80
all 4516
imp 4517 80
= 4394 4342
imp 4519 80
all 4520
imp 4521 80
= 4408 4357
imp 4523 80
all 4524
imp 4525 80
+ 4357 1
= 4527 5
imp 4528 80
all 4529
imp 4530 80
imp 4531 4412
imp 4526 4532
+ 4374 4218
+ 4534 1
= 4535 17
imp 4536 80
all 4537
imp 4538 80
= 4535 5
imp 4540 80
all 4541
imp 4542 80
imp 109 4543
imp 4539 4544
all 4545
spec 126 4415 920
spec 4546 519 4547
spec 4533 520 4548
* 511 169
+ 4550 1
= 4551 4342
imp 4552 80
all 4553
imp 4554 80
= 4394 4550
imp 4556 80
all 4557
imp 4558 80
* 1558 319
= 4408 4560
imp 4561 80
all 4562
imp 4563 80
+ 4560 1
= 4565 5
imp 4566 80
all 4567
imp 4568 80
imp 4569 4412
imp 4564 4570
* 509 6
spec 4546 4572 4547
spec 4571 519 4573
= 4415 4572
= 4393 1
imp 4576 4412
spec 111 4415 920
spec 4577 4572 4578
= 1 4550
mulS 509 5
law 4581
refl 4572
law 4583
subst 4580 4572 4415 4582 4584
mp 4575 4579 4585
mp 4559 4574 4586
= 1536 511
imp 4588 80
all 4589
imp 4590 80
= 1559 1558
imp 4592 80
all 4593
imp 4594 80
* 1558 5
= 4565 4596
imp 4597 80
all 4598
imp 4599 80
imp 2863 4600
imp 4595 4601
= 4219 4218
imp 4603 80
all 4604
imp 4605 80
* 4218 17
+ 4607 1
* 4218 5
= 4608 4609
imp 4610 80
all 4611
imp 4612 80
imp 109 4613
imp 4606 4614
all 4615
+ 4488 1
= 4617 113
imp 4618 80
all 4619
imp 4620 80
* 4488 17
+ 4622 1
= 4623 149
imp 4624 80
all 4625
imp 4626 80
imp 109 4627
imp 4621 4628
all 4629
all 4630
spec 158 509 920
spec 4631 509 4632
spec 4616 6 4633
spec 4602 1 4634
spec 93 509 920
mp 4591 4635 4636
mp 187 4637 920
mp 4555 4587 4638
mp 4522 4549 4639
= 520 520
spec 4516 17 920
refl 520
law 4643
mp 4641 4642 4644
intro 4645
mp 4518 4640 4646
mp 4398 4513 4647
mp 4352 4392 4648
= 520 517
= 4343 1
imp 4651 4367
spec 111 520 920
spec 4652 517 4653
= 1 4334
refl 517
law 4656
subst 4655 517 259 920 4657
subst 4651 259 517 4658 920
mp 4650 4654 4659
mp 4348 4649 4660
mp 4340 4341 4661
intro 4662
imp 205 80
spec 507 1 920
spec 506 5 4665
mp 4664 4666 920
mp 187 4663 4667
intro 4668
dne 4669
intro 4670
intro 4671
intro 4672
gen 4673
gen 4674
gen 4675
gen 4676
gen 4677
gen 4678
mp 530 4332 4679
intro 4680
imp 822 80
spec 211 1 920
spec 210 5 4683
imp 2996 2828
spec 207 5 920
spec 4685 1 4686
mp 201 4687 920
mp 205 4684 4688
imp 552 122
spec 111 5 920
spec 4690 1 4691
subst 822 1 5 920 1780
mp 105 4692 4693
mp 109 920 4694
intro 4695
mp 4682 4689 4696
intro 4697
gen 4698
gen 4699
mp 508 4681 4700
intro 4701
= 342 128
imp 4703 80
imp 341 4704
imp 4705 80
imp 4706 80
all 4707
imp 4708 80
imp 4709 80
all 4710
imp 4711 80
imp 221 4712
spec 354 5 920
spec 4713 1 4714
spec 1710 1 1711
spec 98 1 920
mp 98 4716 4717
subst 192 0 1 920 1477
mp 192 920 4719
intro 4720
mp 1708 4718 4721
mp 221 4715 4722
imp 3695 80
imp 550 80
all 4725
imp 4726 80
imp 951 4727
imp 4728 80
imp 1153 4729
imp 4730 80
imp 4731 80
all 4732
imp 4733 80
spec 4732 5 920
imp 483 3869
imp 550 3772
all 4737
imp 3879 3798
all 4739
all 4740
spec 494 113 920
spec 4741 17 4742
spec 4738 5 4743
spec 4736 1 4744
mp 346 4745 920
mp 490 4735 4746
intro 4747
mp 4734 920 4748
intro 4749
gen 4750
mp 348 920 4751
intro 4752
dne 4753
mp 4724 920 4754
intro 4755
gen 4756
mp 351 4723 4757
intro 4758
dne 4759
mp 503 920 4760
intro 4761
imp 192 1422
+ 1481 1
= 4764 17
imp 4765 80
imp 391 4766
imp 4767 80
imp 4768 80
all 4769
imp 4770 80
imp 221 4771
imp 4772 80
imp 4763 4773
imp 4774 80
spec 501 0 920
mp 4763 920 1478
imp 221 1708
spec 190 0 920
spec 4778 1 4779
mp 221 4780 920
mp 1707 4781 3220
intro 4782
dne 4783
intro 4784
mp 4772 4777 4785
intro 4786
mp 4775 4776 4787
intro 4788
mp 503 920 4789
intro 4790
mp 193 4762 4791
intro 4792
dne 4793
gen 4794
gen 4795
mp 505 4702 4796
intro 4797
spec 4778 17 4779
= 217 169
imp 4800 80
all 4801
imp 4802 80
imp 187 221
imp 4803 4804
spec 4066 194 4067
spec 4805 17 4806
spec 4070 1 4071
mp 98 4808 4717
mp 317 4807 4809
mp 341 920 920
intro 4811
intro 4812
mp 345 920 4813
intro 4814
dne 4815
mp 341 4810 4816
mp 362 4799 4817
refl 17
law 4819
subst 357 17 0 920 4820
mp 1755 4818 4821
intro 4822
dne 4823
intro 4824
mp 473 920 4825
spec 484 1 920
mp 346 4827 920
intro 4828
intro 4829
mp 487 4826 4830
intro 4831
intro 4832
gen 4833
gen 4834
gen 4835
gen 4836
mp 495 4798 4837
intro 4838
= 671 2900
imp 4840 80
all 4841
imp 4842 80
imp 4843 80
all 4844
imp 4845 80
= 1980 1852
imp 4847 80
all 4848
imp 4849 80
imp 4850 80
all 4851
imp 4852 80
spec 4851 1 920
= 452 450
spec 4841 5 920
+ 128 1541
= 1 4857
refl 450
law 4859
subst 4858 450 452 920 4860
mp 4855 4856 4861
intro 4862
mp 4843 4854 4863
intro 4864
mp 4853 920 4865
intro 4866
gen 4867
mp 455 920 4868
intro 4869
dne 4870
mp 4846 920 4871
intro 4872
gen 4873
mp 458 920 4874
intro 4875
dne 4876
intro 4877
gen 4878
gen 4879
gen 4880
mp 472 4839 4881
intro 4882
+ 113 147
= 451 4884
imp 4885 80
all 4886
imp 4887 80
= 451 147
imp 4889 80
all 4890
imp 4891 80
= 593 3094
imp 4893 80
all 4894
imp 4895 80
= 593 128
imp 4897 80
all 4898
imp 4899 80
imp 4896 4900
imp 3138 4901
= 759 18
imp 4903 80
all 4904
imp 4905 80
= 759 17
imp 4907 80
all 4908
imp 4909 80
imp 4906 4910
imp 3179 4911
all 4912
spec 435 113 920
spec 4913 17 4914
spec 4902 149 4915
= 149 149
spec 4890 5 920
refl 149
law 4919
mp 4917 4918 4920
intro 4921
mp 4892 4916 4922
= 363 437
spec 4886 1 920
= 449 1
= 1 4884
refl 437
law 4928
subst 4927 437 438 920 4929
+ 0 449
= 1 4931
= 4931 1
+ 0 3417
spec 3 3417 920
= 4931 2
* 1 128
= 451 4937
spec 63 113 920
spec 4938 1 4939
refl 438
law 4941
subst 4936 363 3417 4940 4942
subst 4933 4934 3417 4935 4943
subst 4932 438 3417 4944 4942
subst 4926 3417 438 4945 4940
subst 4926 438 437 4930 4946
mp 4924 4925 4947
intro 4948
mp 4888 4923 4949
mp 1003 920 4950
intro 4951
gen 4952
mp 441 920 4953
intro 4954
dne 4955
mp 418 920 4956
intro 4957
gen 4958
mp 444 920 4959
intro 4960
dne 4961
intro 4962
gen 4963
gen 4964
mp 448 4883 4965
intro 4966
= 363 2929
imp 4968 80
all 4969
imp 4970 80
= 451 17
imp 4972 80
all 4973
imp 4974 80
= 451 18
imp 4976 80
all 4977
imp 4978 80
imp 4979 929
imp 4975 4980
= 593 17
imp 4982 80
all 4983
imp 4984 80
= 593 18
imp 4986 80
all 4987
imp 4988 80
imp 4989 3138
imp 4985 4990
all 4991
spec 430 17 920
spec 4992 1 4993
spec 4981 5 4994
mp 426 4995 920
spec 2881 1 3832
subst 929 8 13 4997 920
mp 4971 4996 4998
intro 4999
intro 5000
gen 5001
gen 5002
gen 5003
mp 436 4967 5004
intro 5005
= 451 624
imp 5007 80
all 5008
= 593 113
imp 5010 80
all 5011
imp 5012 80
+ 3314 1
= 5014 128
imp 5015 80
all 5016
imp 5017 80
spec 88 128 920
subst 3179 0 17 4821 5019
intro 5020
= 114 0
imp 5022 80
all 5023
imp 5024 80
spec 413 17 920
+ 0 128
= 3037 5027
imp 5028 80
all 5029
imp 5030 80
+ 0 5
= 3524 5032
imp 5033 80
all 5034
imp 5035 80
= 129 0
imp 5037 80
all 5038
imp 5039 80
imp 5036 5040
+ 3107 1
= 5042 18
imp 5043 80
all 5044
imp 5045 80
= 2425 17
imp 5047 80
all 5048
imp 5049 80
imp 5046 5050
all 5051
spec 167 17 920
spec 5052 0 5053
spec 5041 113 5054
= 5014 5027
imp 5056 80
all 5057
imp 5058 80
= 3037 3314
imp 5060 80
all 5061
imp 5062 80
+ 259 128
= 3051 5064
imp 5065 80
all 5066
imp 5067 80
+ 5064 1
= 5069 5
imp 5070 80
all 5071
imp 5072 80
imp 5073 3063
imp 5068 5074
+ 0 113
spec 3078 624 3079
spec 5075 5076 5077
= 592 624
= 3036 1
imp 5080 3063
spec 111 592 920
spec 5081 624 5082
= 1 3314
spec 2776 17 2777
refl 624
law 5086
subst 5084 624 592 5085 5087
mp 5079 5083 5088
mp 5063 5078 5089
= 129 5027
imp 5091 80
all 5092
imp 5093 80
= 5069 259
imp 5095 80
all 5096
imp 5097 80
imp 3093 5073
imp 5098 5099
+ 756 259
+ 5101 1
= 5102 17
imp 5103 80
all 5104
imp 5105 80
= 5102 5
imp 5107 80
all 5108
imp 5109 80
imp 109 5110
imp 5106 5111
all 5112
spec 126 624 920
spec 5113 113 5114
spec 5100 5076 5115
mp 5018 5116 920
= 113 5076
imp 1552 3093
spec 111 113 920
spec 5119 5076 5120
= 1 5027
spec 3 113 920
refl 5076
law 5124
subst 5122 5076 113 5123 5125
mp 5118 5121 5126
mp 5094 5117 5127
mp 5059 5090 5128
mp 5031 5055 5129
mp 5025 5026 5130
mp 356 5021 5131
intro 5132
= 1547 128
imp 5134 80
all 5135
imp 5136 80
= 5014 590
imp 5138 80
all 5139
imp 5140 80
= 5069 3475
imp 5142 80
all 5143
imp 5144 80
+ 3475 1
= 5146 5
imp 5147 80
all 5148
imp 5149 80
imp 5150 5073
imp 5145 5151
spec 5113 451 5114
spec 5152 113 5153
= 624 451
= 3314 1
imp 5156 5073
spec 111 624 920
spec 5157 451 5158
= 1 590
refl 451
law 5161
subst 5160 451 624 920 5162
mp 5155 5159 5163
mp 5141 5154 5164
= 3761 128
imp 5166 80
all 5167
imp 5168 80
= 1547 1541
imp 5170 80
all 5171
imp 5172 80
= 5146 1564
imp 5174 80
all 5175
imp 5176 80
+ 1564 1
= 5178 5
imp 5179 80
all 5180
imp 5181 80
imp 5182 5150
imp 5177 5183
+ 2383 1
= 5185 17
imp 5186 80
all 5187
imp 5188 80
= 5185 5
imp 5190 80
all 5191
imp 5192 80
imp 109 5193
imp 5189 5194
all 5195
spec 126 451 920
spec 5196 449 5197
spec 5184 113 5198
= 2437 756
imp 5200 80
all 5201
imp 5202 80
= 5146 757
imp 5204 80
all 5205
imp 5206 80
imp 109 5207
imp 5203 5208
= 2685 895
imp 5210 80
all 5211
imp 5212 80
+ 2391 1
= 5214 1297
imp 5215 80
all 5216
imp 5217 80
imp 109 5218
imp 5213 5219
all 5220
= 2740 113
imp 5222 80
all 5223
imp 5224 80
+ 2388 1
= 5226 149
imp 5227 80
all 5228
imp 5229 80
imp 109 5230
imp 5225 5231
all 5232
all 5233
spec 158 128 920
spec 5234 128 5235
spec 5221 1 5236
spec 5209 5 5237
spec 93 128 920
mp 3104 5238 5239
mp 205 5240 4688
mp 5173 5199 5241
= 449 113
= 1541 1
imp 5244 5182
spec 111 449 920
spec 5245 113 5246
mp 5243 5247 920
mp 5169 5242 5248
mp 5137 5165 5249
mp 5018 5133 5250
mp 5013 920 5251
intro 5252
= 759 128
imp 5254 80
all 5255
imp 5256 80
spec 5255 1 920
= 2900 3314
+ 1 757
= 5260 2775
= 757 128
imp 5261 5262
+ 1 2391
= 5264 13
= 2391 5
imp 5265 5266
all 5267
spec 46 593 920
spec 5268 113 5269
spec 5263 128 5270
= 758 1
+ 1541 593
+ 1564 757
= 5274 1
* 259 25
* 756 136
= 5277 1
= 5277 759
refl 5276
law 5280
subst 5279 25 5 920 5281
subst 5278 590 3314 920 5282
= 1 5277
* 756 114
+ 1564 759
= 5285 5286
* 895 8
+ 1297 1299
= 5288 5289
all 5290
spec 71 259 920
spec 5291 17 5292
spec 5287 1 5293
subst 5284 5276 5273 5294 5281
subst 5275 5276 3314 5283 5295
= 758 5260
= 1 1564
refl 1541
law 5299
subst 5298 1541 128 920 5300
refl 2900
law 5302
subst 5297 128 1541 5301 5303
subst 5272 5273 3314 5296 5304
mp 5259 5271 5305
mp 5010 5258 5306
intro 5307
mp 5257 920 5308
intro 5309
gen 5310
mp 108 920 5311
intro 5312
dne 5313
mp 5013 920 5314
intro 5315
mp 201 5253 5316
intro 5317
dne 5318
mp 5013 920 5319
intro 5320
gen 5321
mp 5009 920 5322
intro 5323
dne 5324
mp 4975 920 5325
intro 5326
gen 5327
mp 417 920 5328
intro 5329
dne 5330
intro 5331
intro 5332
gen 5333
gen 5334
gen 5335
mp 431 5006 5336
intro 5337
spec 215 1 920
spec 214 0 5339
mp 412 5340 920
mp 98 5341 4717
intro 5342
gen 5343
mp 414 5338 5344
intro 5345
imp 375 80
all 5347
imp 5348 80
imp 3757 80
all 5350
imp 5351 80
spec 5350 1 920
imp 483 3757
imp 550 3784
all 5355
imp 3879 3811
all 5357
all 5358
spec 379 113 920
spec 5359 17 5360
spec 5356 5 5361
spec 5354 1 5362
mp 346 5363 920
mp 375 5353 5364
intro 5365
mp 5352 920 5366
intro 5367
gen 5368
mp 348 920 5369
intro 5370
dne 5371
mp 5349 920 5372
intro 5373
gen 5374
mp 351 4723 5375
intro 5376
dne 5377
mp 406 920 5378
intro 5379
= 5 5
imp 192 5381
+ 56 17
= 5383 17
imp 5384 80
all 5385
imp 5386 80
imp 5387 80
imp 187 5388
imp 5389 80
imp 221 5390
imp 5391 80
imp 5382 5392
imp 5393 80
spec 404 5 920
intro 2244
mp 5382 920 5396
mp 5391 5397 4785
intro 5398
mp 5394 5395 5399
intro 5400
mp 406 920 5401
intro 5402
mp 193 5380 5403
intro 5404
dne 5405
gen 5406
gen 5407
mp 408 5346 5408
intro 5409
mp 358 920 4825
mp 341 920 4816
spec 366 5 920
mp 345 920 3894
intro 5414
dne 5415
mp 343 5413 5416
intro 5417
mp 368 5412 5418
intro 5419
intro 5420
mp 372 5411 5421
intro 5422
intro 5423
gen 5424
gen 5425
gen 5426
gen 5427
mp 380 5410 5428
intro 5429
spec 312 1 920
mp 221 5431 920
imp 3689 80
all 5433
imp 5434 80
imp 3702 80
all 5436
imp 5437 80
subst 382 5 194 920 2244
= 7 169
imp 5440 80
all 5441
imp 5442 80
+ 4145 5
= 5444 128
imp 5445 80
all 5446
imp 5447 80
imp 5448 80
imp 5443 5449
imp 5450 80
imp 5451 80
all 5452
spec 336 1 920
spec 335 17 5454
= 7 509
imp 5456 80
all 5457
imp 5458 80
+ 4156 1
= 5460 259
imp 5461 80
imp 5459 5462
imp 5463 80
imp 5464 80
all 5465
imp 5466 80
imp 5467 80
all 5468
imp 5469 80
= 7 511
imp 5471 80
all 5472
imp 5473 80
+ 516 1
= 5475 756
imp 5476 80
imp 5474 5477
imp 5478 80
imp 5479 80
all 5480
imp 5481 80
imp 5482 80
all 5483
imp 5484 80
spec 5483 1 920
= 170 319
imp 5487 80
all 5488
imp 5489 80
imp 5490 5446
imp 5491 80
spec 5465 5 920
mp 5490 920 920
mp 5445 5494 920
intro 5495
mp 5492 5493 5496
intro 5497
mp 5467 5486 5498
intro 5499
mp 5485 920 5500
intro 5501
gen 5502
mp 5447 920 5503
intro 5504
dne 5505
intro 5506
mp 5448 920 920
intro 5508
intro 5509
mp 5450 920 5510
intro 5511
dne 5512
mp 5448 5507 5513
intro 5514
mp 5443 920 920
intro 5516
intro 5517
mp 5450 920 5518
intro 5519
dne 5520
mp 5443 5515 5521
intro 5522
mp 5451 5523 920
mp 5470 920 5524
intro 5525
gen 5526
mp 5453 5455 5527
intro 5528
dne 5529
subst 5438 194 5 5439 5530
mp 5435 920 5531
intro 5532
gen 5533
mp 197 5432 5534
intro 5535
dne 5536
intro 5537
gen 5538
gen 5539
mp 355 5430 5540
intro 5541
= 325 169
imp 5543 80
all 5544
imp 5545 80
imp 5546 80
imp 323 5547
imp 5548 80
imp 5549 80
all 5550
imp 5551 80
imp 335 5552
all 5553
= 5444 0
imp 5555 80
all 5556
imp 5557 80
imp 5558 80
imp 5443 5559
imp 5560 80
imp 5561 80
all 5562
imp 5563 80
ind 335
+ 55 0
= 5566 0
imp 5567 80
all 5568
imp 5569 80
imp 5570 80
imp 317 5571
imp 5572 80
spec 5562 0 920
spec 317 1 920
mp 317 920 5575
* 194 0
+ 5577 0
= 5578 0
spec 5568 0 920
* 6 0
+ 5581 0
= 5582 1
mul0 194
law 5584
add0 5577
law 5586
subst 5583 5577 0 5585 5587
mp 5579 5580 5588
intro 5589
mp 5570 5576 5590
intro 5591
mp 5573 5574 5592
intro 5593
mp 5564 5565 5594
+ 519 5
= 5596 319
imp 5597 80
all 5598
imp 5599 80
imp 5600 80
imp 5459 5601
imp 5602 80
imp 5603 80
all 5604
imp 5605 80
mp 329 920 920
intro 5607
intro 5608
mp 331 920 5609
intro 5610
dne 5611
* 511 1
+ 5613 5
= 5614 509
imp 5615 80
all 5616
imp 5617 80
imp 5618 80
imp 5474 5619
imp 5620 80
imp 5621 80
all 5622
imp 5623 80
= 6 319
imp 5625 80
s 169
+ 5627 1
= 5628 509
imp 5629 80
all 5630
imp 5631 80
+ 519 169
= 5633 319
imp 5634 80
all 5635
imp 5636 80
imp 5637 80
imp 5632 5638
imp 5639 80
spec 5622 6 920
= 170 509
imp 5642 80
all 5643
imp 5644 80
= 169 1
imp 5646 80
s 319
+ 5648 1
= 5649 5
imp 5650 80
all 5651
imp 5652 80
imp 5647 5653
imp 2863 5654
spec 211 6 920
spec 5655 319 5656
mp 5645 5657 920
mp 5626 5658 920
mp 5632 920 5659
+ 324 6
= 5661 169
spec 5635 1 920
+ 516 169
= 5664 1
s 325
+ 516 17
s 5667
= 5668 194
refl 5666
law 5670
subst 5669 325 17 920 5671
addS 324 5
law 5673
subst 5665 5666 169 5672 5674
mp 5662 5663 5675
intro 5676
mp 5637 5660 5677
intro 5678
mp 5640 5641 5679
intro 5680
mp 5624 920 5681
intro 5682
+ 519 0
= 5684 319
imp 5685 80
all 5686
imp 5687 80
imp 5688 80
imp 4061 5689
imp 5690 80
spec 5622 0 920
spec 317 113 920
mp 4061 920 5693
* 319 194
+ 5695 0
= 5696 169
spec 5686 194 920
+ 4572 0
= 5699 1
+ 324 319
= 4415 1
+ 61 1
+ 61 169
= 5703 5704
= 1 509
= 1 169
refl 6
law 5708
subst 5707 6 319 920 5709
refl 319
law 5711
subst 5706 319 6 5710 5712
+ 55 6
refl 5714
law 5715
subst 5705 6 319 5713 5716
subst 5702 5661 169 5675 5717
mulS 319 1
law 5719
add0 5695
law 5721
subst 5700 5695 5701 5720 5722
subst 5700 5701 169 5718 5723
mp 5697 5698 5724
intro 5725
mp 5688 5694 5726
intro 5727
mp 5691 5692 5728
intro 5729
mp 5624 920 5730
intro 5731
mp 5626 5683 5732
intro 5733
dne 5734
mp 5624 920 5735
intro 5736
gen 5737
mp 328 5612 5738
intro 5739
dne 5740
intro 5741
mp 323 920 920
intro 5743
intro 5744
mp 331 920 5745
intro 5746
dne 5747
mp 323 5742 5748
mp 5606 920 5749
intro 5750
gen 5751
mp 334 920 5752
intro 5753
dne 5754
intro 5755
gen 5756
mp 5554 5595 5757
gen 5758
mp 337 5542 5759
intro 5760
gen 4809
mp 318 5761 5762
intro 5763
spec 199 1 920
mp 193 5765 4783
intro 5766
gen 5767
mp 313 5764 5768
intro 5769
spec 83 5 920
mp 299 920 5771
mp 232 920 920
intro 920
intro 5774
gen 5775
mp 302 5773 5776
intro 5777
mp 305 5772 5778
intro 5779
intro 5780
gen 5781
gen 5782
mp 311 5770 5783
intro 5784
imp 271 552
imp 426 5786
spec 249 5 920
spec 5787 1 5788
mp 286 920 920
intro 5790
intro 5791
mp 288 920 5792
intro 5793
dne 5794
mp 283 920 920
intro 5796
intro 5797
mp 285 5795 5798
intro 5799
dne 5800
spec 282 5 5801
mp 254 920 920
intro 5803
intro 5804
mp 279 920 5805
intro 5806
dne 5807
mp 254 5802 5808
mp 277 920 920
intro 5810
intro 5811
mp 279 920 5812
intro 5813
dne 5814
mp 258 920 920
intro 5816
intro 5817
mp 276 5815 5818
intro 5819
dne 5820
mp 258 5809 5821
mp 232 5789 5822
mp 274 920 920
intro 5824
intro 5825
mp 276 5815 5826
intro 5827
dne 5828
spec 273 1 5829
mp 267 920 920
intro 5831
intro 5832
mp 288 920 5833
intro 5834
dne 5835
mp 267 5830 5836
mp 271 920 920
intro 5838
intro 5839
mp 285 5795 5840
intro 5841
dne 5842
mp 271 5837 5843
mp 246 5823 5844
intro 5845
intro 5846
gen 5847
gen 5848
gen 5849
gen 5850
mp 295 5785 5851
intro 5852
imp 381 80
imp 193 122
imp 426 5855
spec 235 5 920
spec 5856 1 5857
mp 232 5858 920
mp 193 5859 920
mp 109 2832 5860
spec 235 1 920
spec 234 5 5862
mp 246 5863 920
mp 5854 5864 920
mp 205 5861 5865
mp 105 920 5866
intro 5867
subst 382 5 0 920 2244
subst 105 0 5 5869 920
intro 5870
= 48 17
imp 5872 80
all 5873
imp 5874 80
spec 241 5 920
subst 271 1 0 920 920
mp 5875 5876 5877
mp 381 5871 5878
subst 822 1 5 5879 1780
mp 105 920 5880
intro 5881
mp 193 5868 5882
intro 5883
dne 5884
mp 105 920 5885
intro 5886
subst 552 0 1 3220 920
intro 5888
spec 241 1 920
subst 246 5 0 920 920
mp 240 5890 5891
mp 192 5889 5892
mp 105 920 5893
intro 5894
mp 5854 5887 5895
intro 5896
dne 5897
intro 5898
intro 5899
gen 5900
gen 5901
mp 250 5853 5902
intro 5903
= 1 703
refl 48
law 5906
subst 5905 48 5 920 5907
subst 552 48 0 2268 5908
mp 381 920 5909
intro 5910
gen 5911
mp 239 920 5912
intro 5913
dne 5914
intro 5915
gen 5916
mp 242 5904 5917
intro 5918
= 3682 17
imp 5920 80
all 5921
imp 5922 80
= 114 149
imp 5924 80
all 5925
imp 5926 80
= 129 147
imp 5928 80
all 5929
imp 5930 80
= 148 5
imp 5932 80
all 5933
imp 5934 80
imp 5935 2859
imp 5931 5936
imp 109 3093
imp 5050 5938
all 5939
spec 126 17 920
spec 5940 67 5941
spec 5937 5 5942
= 129 449
imp 5944 80
all 5945
imp 5946 80
imp 221 5947
spec 227 17 920
spec 5948 1 5949
mp 221 5950 4722
mp 5927 5943 5951
imp 3409 5935
spec 111 67 920
spec 5953 5 5954
mp 229 5955 920
mp 5923 5952 5956
intro 5957
= 149 363
subst 5959 1 0 920 3429
subst 3409 1485 0 3434 5960
subst 552 67 0 5961 3430
mp 381 920 5962
intro 5963
mp 193 5958 5964
mp 118 920 5965
intro 5966
gen 5967
mp 231 920 5968
intro 5969
dne 5970
intro 5971
intro 5972
gen 5973
gen 5974
mp 236 5919 5975
intro 5976
* 17 51
+ 5978 1
= 5979 66
imp 5980 80
all 5981
imp 5982 80
= 25 5978
imp 5984 80
all 5985
imp 5986 80
* 113 51
= 114 5988
imp 5989 80
all 5990
imp 5991 80
+ 5988 1
= 5993 5
imp 5994 80
all 5995
imp 5996 80
imp 5997 122
imp 5992 5998
* 5 51
spec 3029 6000 3030
spec 5999 56 6001
= 5 6000
spec 4690 6000 4691
= 1 5978
spec 53 5 920
refl 6000
law 6007
subst 6005 6000 5 6006 6008
mp 6003 6004 6009
mp 5987 6002 6010
= 25 17
imp 6012 80
all 6013
imp 6014 80
= 5993 149
imp 6016 80
all 6017
imp 6018 80
imp 221 6019
imp 3085 6020
= 148 449
imp 6022 80
all 6023
imp 6024 80
imp 109 6025
imp 3089 6026
all 6027
= 3761 149
imp 6029 80
all 6030
imp 6031 80
imp 109 6032
imp 4109 6033
all 6034
all 6035
spec 158 5 920
spec 6036 5 6037
spec 6028 51 6038
spec 6021 1 6039
spec 93 5 920
mp 6015 6040 6041
mp 221 6042 920
mp 5983 6011 6043
intro 6044
gen 6045
gen 6046
mp 228 5977 6047
intro 6048
spec 2876 1 2877
spec 2935 5 6050
imp 553 2863
imp 122 6052
spec 211 5 920
spec 6053 1 6054
mp 109 6055 920
mp 188 6056 920
mp 187 6051 6057
mp 205 6058 920
mp 2960 2961 6059
intro 6060
dne 6061
intro 6062
intro 6063
gen 6064
gen 6065
mp 216 6049 6066
intro 6067
mp 193 5765 920
= 510 113
imp 6070 80
all 6071
imp 6072 80
spec 6071 1 920
+ 509 5
= 6075 1
= 1 134
refl 136
law 6078
subst 6077 136 17 920 6079
subst 357 17 136 6080 4820
= 6075 129
+ 51 2482
+ 113 194
+ 128 6
= 1 6085
= 6085 1
+ 113 217
+ 51 5
+ 128 6089
= 6090 1
+ 51 114
+ 51 3094
= 6093 217
spec 2776 1 2777
refl 6092
law 6096
subst 6094 114 2482 6095 6097
+ 128 217
+ 51 129
= 6099 6100
+ 259 8
+ 5 2425
= 6102 6103
all 6104
spec 34 113 920
spec 6105 51 6106
spec 6101 1 6107
subst 6091 6092 6083 6098 6108
= 6085 129
= 6 1
+ 1 51
spec 15 1 920
spec 14 51 6113
+ 5 51
= 1 6115
= 6115 1
s 1491
s 3323
= 6119 194
add0 1
law 6121
refl 6118
law 6123
subst 6120 1491 1 6122 6124
addS 1 0
law 6126
subst 6117 6118 194 6125 6127
refl 6112
law 6129
subst 6116 6112 194 6128 6130
subst 6111 6112 217 6114 6131
refl 6084
law 6133
subst 6110 194 217 6132 6134
subst 6087 6088 6083 6109 6135
subst 6086 6084 6083 6136 6134
+ 51 113
+ 6138 1
+ 51 128
+ 6140 5
= 6141 1
+ 6140 1
= 6143 6100
+ 6089 1
+ 51 8
= 6145 6146
all 6147
spec 23 51 920
spec 6148 113 6149
spec 6144 1 6150
subst 6142 6092 6083 6098 6151
= 6075 13
= 509 1
+ 113 51
spec 2776 51 2777
+ 128 51
= 1 6157
= 6157 1
s 2275
s 3358
= 6161 194
refl 6160
law 6163
subst 6162 2275 113 2277 6164
addS 113 0
law 6166
subst 6159 6160 319 6165 6167
refl 6155
law 6169
subst 6158 6155 319 6168 6170
subst 6154 6155 6138 6156 6171
refl 531
law 6173
subst 6153 319 6138 6172 6174
subst 6076 6139 6083 6152 6175
subst 6076 6083 6084 6137 6176
subst 6082 194 5 5439 6177
subst 6076 136 17 6081 6178
mp 2930 6074 6179
intro 6180
mp 6073 920 6181
intro 6182
gen 6183
mp 197 6069 6184
intro 6185
dne 6186
mp 2933 920 6187
intro 6188
= 113 114
subst 6190 0 1 3220 3226
subst 3212 25 5 920 6191
mp 37 920 6192
intro 6193
dne 6194
mp 2933 920 6195
intro 6196
mp 193 6189 6197
intro 6198
dne 6199
mp 2933 920 6200
intro 6201
gen 6202
mp 108 920 6203
intro 6204
dne 6205
intro 6206
intro 6207
gen 6208
gen 6209
mp 212 6068 6210
intro 6211
imp 187 80
= 8 169
imp 6214 80
all 6215
imp 6216 80
imp 6213 6217
all 6218
imp 207 6219
all 6220
imp 98 80
imp 6222 412
all 6223
ind 207
mp 98 920 4717
intro 6226
dne 6227
intro 6228
gen 6229
mp 6224 6225 6230
= 25 319
imp 6232 80
all 6233
imp 6234 80
= 8 509
imp 6236 80
all 6237
imp 6238 80
spec 176 1 920
spec 175 17 6240
imp 2859 80
imp 6242 4134
spec 6243 1 920
imp 2859 4089
spec 176 17 920
spec 6245 1 6246
mp 122 6247 920
subst 2873 194 5 5439 6248
mp 2933 920 6249
intro 6250
mp 2996 6244 6251
mp 2828 6241 6252
subst 6239 194 5 5439 6253
mp 6235 920 6254
intro 6255
gen 6256
mp 197 6069 6257
intro 6258
dne 6259
mp 6217 920 6260
intro 6261
= 8 319
imp 6263 80
all 6264
imp 6265 80
spec 98 6 920
subst 6266 0 1 3220 6267
mp 6217 920 6268
intro 6269
mp 193 6262 6270
intro 6271
dne 6272
intro 6273
gen 6274
intro 6275
gen 6276
mp 6221 6231 6277
mp 208 6212 6278
intro 6279
= 194 0
imp 6281 80
= 6 194
imp 6283 80
all 6284
imp 6285 80
imp 6282 6286
imp 199 6287
all 6288
imp 1422 80
= 0 194
imp 6291 80
all 6292
imp 6293 80
imp 6290 6294
ind 199
mp 1422 920 1477
intro 6297
dne 6298
intro 6299
mp 6295 6296 6300
= 194 194
spec 6284 1 920
refl 194
law 6304
mp 6302 6303 6305
intro 6306
intro 6307
intro 6308
gen 6309
mp 6289 6301 6310
mp 200 6280 6311
intro 6312
mp 187 6051 920
spec 111 1 920
spec 110 5 6315
mp 822 6316 2245
mp 205 6314 6317
mp 2960 2961 6318
intro 6319
intro 6320
gen 6321
gen 6322
mp 191 6313 6323
intro 6324
nz 1
law 6326
+ 5 194
= 6328 3323
+ 1 6
= 6330 1491
= 6 0
imp 6331 6332
+ 1 169
= 6334 13
= 169 5
imp 6335 6336
all 6337
spec 46 194 920
spec 6338 0 6339
spec 6333 5 6340
+ 17 6
= 6342 1
+ 169 5
= 6344 1
subst 6345 5 3323 3329 920
+ 51 13
= 1 6344
+ 51 17
+ 6349 5
= 6350 1
+ 51 18
= 6352 217
refl 6146
law 6354
subst 6353 8 13 4997 6355
+ 6349 1
+ 51 25
= 6357 6358
spec 6148 5 6149
spec 6359 1 6360
subst 6351 6146 6347 6356 6361
= 6344 13
spec 2881 51 3832
+ 17 51
= 1 6365
= 6365 1
s 2264
= 6368 194
refl 6119
law 6370
subst 6369 3323 5 3326 6371
addS 5 0
law 6373
subst 6367 6119 6 6372 6374
refl 6115
law 6376
subst 6366 6115 6 6375 6377
subst 5646 6115 6089 6364 6378
refl 7
law 6380
subst 6363 6 6089 6379 6381
subst 6345 6145 6347 6362 6382
subst 6348 7 6347 6383 6381
+ 5 217
+ 17 6089
= 6386 1
+ 17 217
= 6388 6358
+ 113 8
+ 5 114
= 6390 6391
all 6392
spec 34 5 920
spec 6393 51 6394
spec 6389 1 6395
subst 6387 6146 6347 6356 6396
= 6342 25
refl 6328
law 6399
subst 6398 194 217 6132 6400
subst 6343 6385 6347 6397 6401
subst 6343 6347 7 6384 6402
subst 6343 7 3323 6346 6403
mp 6329 6341 6404
mp 6281 6327 6405
mp 80 920 6406
intro 6407
gen 6408
mp 180 920 6409
intro 6410
dne 6411
intro 6412
gen 6413
mp 183 6325 6414
intro 6415
spec 4123 1 920
+ 319 5
= 6418 194
subst 382 5 25 3198 2244
= 6418 1
+ 51 42
s 25
s 136
= 1 6424
= 6424 1
+ 42 51
+ 651 51
= 6428 1
+ 1 6349
= 6385 6146
spec 34 1 920
spec 33 51 6432
spec 6431 17 6433
+ 1 6365
+ 5 6155
= 6436 8
spec 2483 51 2484
refl 6435
law 6439
subst 6437 6365 6349 6438 6440
= 2962 6391
spec 23 1 920
spec 22 17 6443
spec 6442 51 6444
subst 6429 6435 6430 6441 6445
subst 6429 6430 6422 6434 6446
s 42
= 1 6428
+ 42 0
s 6450
+ 651 0
s 6452
= 6453 194
add0 42
law 6455
refl 6451
law 6457
subst 6454 6450 42 6456 6458
addS 42 0
law 6460
subst 6429 6451 6448 6459 6461
refl 6427
law 6463
subst 6449 6427 6448 6462 6464
= 6424 194
refl 6423
law 6467
subst 6466 25 42 2485 6468
subst 6426 6448 6427 6465 6469
subst 6426 6427 6422 6447 6470
subst 6425 6423 6422 6471 6468
+ 6138 5
= 6473 1
+ 51 136
= 6475 217
refl 6358
law 6477
subst 6476 25 42 2485 6478
= 6139 6092
spec 6148 17 6149
spec 6480 1 6481
subst 6474 6358 6422 6479 6482
= 6418 13
= 319 1
= 1 6155
= 6155 1
= 6160 194
refl 6368
law 6489
subst 6488 2264 17 2266 6490
addS 17 0
law 6492
subst 6487 6368 169 6491 6493
refl 6365
law 6495
subst 6486 6365 169 6494 6496
subst 6485 6365 6349 6438 6497
refl 170
law 6499
subst 6484 169 6349 6498 6500
subst 6421 6357 6422 6483 6501
subst 6421 6422 6423 6472 6502
subst 6419 25 5 6420 6503
mp 171 6417 6504
intro 6505
mp 4125 920 6506
intro 6507
gen 6508
mp 108 920 6509
intro 6510
dne 6511
intro 6512
gen 6513
gen 6514
mp 177 6416 6515
intro 6516
spec 131 1 920
+ 114 5
= 6519 18
= 3524 114
= 3094 113
imp 6521 6522
= 3106 8
= 3105 5
imp 6524 6525
all 6526
spec 40 114 920
spec 6527 17 6528
spec 6523 5 6529
+ 3094 17
= 6531 1
+ 1 651
+ 134 5
= 1 6534
= 6534 1
+ 589 5
= 6537 1
+ 5 2482
spec 6393 1 6394
spec 32 113 6540
+ 17 3094
= 6542 25
refl 6391
law 6544
subst 6543 114 2482 6095 6545
+ 17 129
= 2971 6547
= 160 6390
all 6549
spec 23 5 920
spec 6550 113 6551
spec 6548 1 6552
subst 6538 6391 6539 6546 6553
subst 6538 6539 6533 6541 6554
= 6534 13
refl 160
law 6557
subst 6556 136 651 2778 6558
subst 6536 2962 6533 6555 6559
subst 6535 160 6533 6560 6558
+ 2482 5
+ 2833 17
= 6563 1
+ 1 136
+ 5 134
= 6566 8
refl 6565
law 6568
subst 6567 136 651 2778 6569
+ 2833 1
= 6571 3507
spec 22 113 6443
spec 6572 5 6573
subst 6564 6565 6533 6570 6574
= 6531 42
refl 6519
law 6577
subst 6576 114 2482 6095 6578
subst 6532 6562 6533 6575 6579
subst 6532 6533 160 6561 6580
subst 6532 160 18 920 6581
mp 6520 6530 6582
mp 115 6518 6583
intro 6584
mp 133 920 6585
intro 6586
gen 6587
mp 163 920 6588
intro 6589
dne 6590
intro 6591
gen 6592
gen 6593
gen 6594
mp 168 6517 6595
intro 6596
* 259 113
+ 6598 1
= 6599 147
imp 6600 80
all 6601
imp 6602 80
* 756 128
+ 6604 1
= 6605 6598
imp 6606 80
all 6607
imp 6608 80
* 5 113
+ 6610 451
+ 6598 6611
= 6612 147
spec 6607 6611 920
* 17 128
+ 6615 61
+ 6604 6616
= 6617 3417
= 1 3119
refl 3107
law 6620
subst 6619 3107 128 920 6621
subst 1952 128 3107 6622 4253
* 3119 5
+ 6615 6624
+ 6604 6625
* 3119 1
= 6626 6627
= 1 3094
refl 114
law 6630
subst 6629 114 17 920 6631
subst 357 17 114 6632 4820
= 6626 1
* 113 259
+ 6610 6635
+ 3491 6636
+ 61 6637
* 3107 114
* 3119 3094
= 1 6640
= 6640 1
* 2840 2482
+ 17 756
* 6644 2833
= 6645 1
+ 61 6610
+ 3491 6635
+ 6647 6648
* 5 17
+ 6650 6615
* 128 756
+ 3497 6652
+ 6651 6653
= 6654 1
+ 6610 6648
+ 61 6656
+ 6615 6653
+ 6650 6658
+ 6650 1
= 6659 6660
+ 6615 3502
+ 6615 1
+ 3497 6663
= 6662 6664
+ 6635 8
+ 6635 1
+ 5 6667
= 6666 6668
all 6669
spec 34 6610 920
spec 6670 3491 6671
spec 6665 6635 6672
refl 6657
law 6674
subst 6661 6656 6637 6673 6675
+ 6651 1
+ 6650 6663
= 6677 6678
* 17 113
+ 6680 5
+ 6681 1
+ 6680 8
= 6682 6683
all 6684
spec 23 61 920
spec 6685 6610 6686
spec 6679 6648 6687
subst 6655 6657 6638 6676 6688
* 5 2482
* 259 2482
+ 6690 6691
* 17 2833
* 756 2833
+ 6693 6694
= 6695 1
+ 6647 6691
+ 6651 6694
= 6698 6677
= 6694 1
+ 593 6598
+ 757 6604
= 6702 1
+ 3491 6598
+ 3497 6604
= 6705 3502
spec 3534 113 3535
refl 6704
law 6708
subst 6706 6598 6635 6707 6709
+ 1 6604
= 6702 6711
refl 6701
law 6713
subst 6712 593 3491 3536 6714
subst 6703 6704 6648 6710 6715
* 756 8
+ 757 759
= 6717 6718
spec 5291 1 5292
spec 6719 113 6720
subst 6700 6701 6648 6716 6721
refl 6697
law 6723
subst 6699 6691 6648 6722 6724
+ 1 6694
= 6695 6726
= 6693 1
+ 56 6610
+ 66 6615
+ 1 6615
= 6730 6731
= 67 3410
spec 63 5 920
spec 6733 1 6734
refl 6729
law 6736
subst 6732 56 61 6735 6737
* 113 8
+ 149 363
= 6739 6740
all 6741
spec 71 5 920
spec 6742 1 6743
spec 69 113 6744
subst 6728 6729 6647 6738 6745
refl 6692
law 6747
subst 6727 6690 6647 6746 6748
subst 6696 6697 6649 6725 6749
* 6644 1
+ 67 759
= 6751 6752
* 136 1
+ 363 56
= 6754 6755
all 6756
spec 77 5 920
spec 6757 259 6758
spec 6753 2482 6759
subst 6646 6692 6649 6750 6760
subst 6646 6649 6638 6689 6761
* 2840 114
* 6644 3094
= 6764 6751
refl 6763
law 6766
subst 6765 114 2482 6095 6767
* 1 3094
= 6640 6769
spec 2555 5 2556
refl 6639
law 6772
subst 6770 3107 2840 6771 6773
subst 6642 6763 6643 6768 6774
subst 6642 6643 6638 6762 6775
subst 6641 6639 6638 6776 6773
+ 3491 6610
+ 61 6778
+ 6635 6779
+ 3497 6615
+ 6650 6781
+ 6652 6782
= 6783 1
+ 6635 6778
+ 61 6785
+ 6652 6781
+ 6650 6787
= 6788 6660
= 6787 1
+ 6635 6610
+ 3491 6791
+ 6652 6615
+ 3497 6793
= 6794 3502
+ 6652 1
+ 1 6652
= 6796 6797
spec 15 6635 920
spec 6798 6610 6799
refl 6792
law 6801
subst 6795 6791 6636 6800 6802
+ 6652 3502
+ 3497 6796
= 6804 6805
* 259 895
+ 6807 8
+ 6807 1
+ 5 6809
= 6808 6810
all 6811
spec 34 6635 920
spec 6812 3491 6813
spec 6806 6610 6814
subst 6790 6792 6637 6803 6815
refl 6786
law 6817
subst 6789 6785 6637 6816 6818
+ 6652 6660
+ 6650 6796
= 6820 6821
spec 6812 61 6813
spec 6822 6778 6823
subst 6784 6786 6638 6819 6824
* 3107 1
+ 6610 6826
+ 6635 6827
+ 6652 6625
= 6829 6796
= 6625 1
+ 61 3491
+ 6610 6832
+ 6650 3497
+ 6615 6834
= 6835 1
+ 6610 3491
+ 61 6837
+ 6615 3497
+ 6650 6839
= 6840 6660
= 6663 6731
spec 15 6610 920
spec 6842 3491 6843
refl 6838
law 6845
subst 6841 6837 6778 6844 6846
+ 6615 6660
= 6848 6678
spec 6670 61 6671
spec 6849 3491 6850
subst 6836 6838 6779 6847 6851
= 6625 6663
= 6624 1
* 2840 1
* 6644 5
= 6856 1
+ 56 593
+ 66 757
= 6859 1
+ 61 593
+ 6650 757
= 6862 6660
refl 6861
law 6864
subst 6863 593 3491 3536 6865
= 6859 5260
refl 6858
law 6868
subst 6867 56 61 6735 6869
subst 6860 6861 6832 6866 6870
spec 6753 1 6759
subst 6857 6858 6832 6871 6872
= 6624 61
refl 6826
law 6875
subst 6874 3107 2840 6771 6876
subst 6854 6855 6832 6873 6877
refl 6827
law 6879
subst 6853 6826 6832 6878 6880
subst 6831 6833 6779 6852 6881
refl 6828
law 6883
subst 6830 6827 6779 6882 6884
+ 1 6625
= 6626 6886
+ 6598 6827
refl 6888
law 6889
subst 6887 6598 6635 6707 6890
subst 6634 6828 6780 6885 6891
subst 6634 6780 6638 6825 6892
subst 6634 6638 6639 6777 6893
subst 6628 114 17 6633 6894
subst 6618 3107 128 6623 6895
mp 6613 6614 6896
intro 6897
mp 6609 920 6898
intro 6899
gen 6900
mp 117 920 6901
intro 6902
dne 6903
mp 6603 920 6904
intro 6905
gen 6906
mp 132 920 6907
intro 6908
dne 6909
intro 6910
intro 6911
gen 6912
gen 6913
gen 6914
gen 6915
mp 159 6597 6916
intro 6917
+ 259 113
+ 6919 1
= 6920 134
imp 6921 80
all 6922
imp 6923 80
+ 756 128
+ 6925 1
= 6926 6919
imp 6927 80
all 6928
imp 6929 80
+ 6919 8
= 6931 134
spec 6928 8 920
+ 6925 18
= 6934 2482
= 6934 3120
= 6934 1
+ 5 3455
+ 1 6938
+ 3107 114
+ 3119 3094
= 1 6941
= 6941 1
+ 2840 2482
+ 6644 2833
= 6945 1
+ 1 3455
+ 5 6947
spec 32 3455 6540
+ 259 2482
+ 5 6950
+ 756 2833
+ 17 6952
= 6953 25
= 6952 1
+ 1 6919
+ 5 6925
= 6957 8
spec 2555 113 2556
refl 6956
law 6960
subst 6958 6919 3455 6959 6961
+ 895 8
+ 5 2685
= 6963 6964
all 6965
spec 34 259 920
spec 6966 1 6967
spec 2439 113 6968
subst 6955 6956 6947 6962 6969
refl 6951
law 6971
subst 6954 6950 6947 6970 6972
+ 6644 1
+ 17 2437
= 6974 6975
spec 6550 259 6551
spec 6976 2482 6977
subst 6946 6951 6948 6973 6978
subst 6946 6948 6939 6949 6979
+ 2840 114
+ 6644 3094
= 6982 6974
refl 6981
law 6984
subst 6983 114 2482 6095 6985
+ 1 3094
= 6941 6987
refl 6940
law 6989
subst 6988 3107 2840 6771 6990
subst 6943 6981 6944 6986 6991
subst 6943 6944 6939 6980 6992
subst 6942 6940 6939 6993 6990
+ 3455 13
+ 3465 2929
= 6996 1
+ 1 2840
+ 113 6998
+ 5 6644
+ 128 7000
= 7001 1
+ 113 2840
+ 1 7003
+ 128 6644
+ 5 7005
= 7006 8
+ 128 25
= 7008 6547
spec 6105 5 6106
spec 7009 259 7010
refl 7004
law 7012
subst 7007 7003 6938 7011 7013
spec 6105 1 6106
spec 3508 2840 7015
subst 7002 7004 6939 7014 7016
+ 259 13
+ 113 7018
+ 756 2929
+ 128 7020
= 7021 129
= 7020 1
+ 1 3107
+ 5 3119
= 7025 8
refl 7024
law 7027
subst 7026 3107 2840 6771 7028
spec 2439 5 6968
subst 7023 7024 6998 7029 7030
refl 7019
law 7032
subst 7022 7018 6998 7031 7033
+ 3465 1
+ 128 2437
= 7035 7036
= 5042 6102
all 7038
spec 23 113 920
spec 7039 259 7040
spec 7037 13 7041
subst 6997 7019 6999 7034 7042
subst 6997 6999 6939 7017 7043
+ 3455 8
+ 3465 18
= 7046 7035
refl 7045
law 7048
subst 7047 8 13 4997 7049
+ 1 18
= 6934 7051
refl 6931
law 7053
subst 7052 6919 3455 6959 7054
subst 6937 7045 6995 7050 7055
subst 6937 6995 6939 7044 7056
subst 6937 6939 6940 6994 7057
subst 6936 114 17 6633 7058
subst 6935 3107 128 6623 7059
mp 6932 6933 7060
intro 7061
mp 6930 920 7062
intro 7063
gen 7064
mp 117 920 7065
intro 7066
dne 7067
mp 6924 920 7068
intro 7069
gen 7070
mp 132 920 7071
intro 7072
dne 7073
intro 7074
intro 7075
gen 7076
gen 7077
gen 7078
gen 7079
mp 146 6918 7080
intro 7081
= 3506 17
spec 4107 8 920
+ 259 18
= 7085 1
= 7085 13
= 1 3105
refl 3094
law 7089
subst 7088 3094 113 920 7090
refl 113
law 7092
subst 1102 113 3094 7091 7093
+ 1 2833
+ 3105 5
= 1 7096
= 7096 1
+ 2983 5
= 7099 1
+ 5 2775
spec 32 128 6540
+ 17 3107
= 7103 25
spec 2427 1 2428
refl 3507
law 7106
subst 7104 129 2775 7105 7107
+ 17 2425
= 2984 7109
spec 6550 128 6551
spec 7110 1 7111
subst 7100 3507 7101 7108 7112
subst 7100 7101 7095 7102 7113
= 7096 13
spec 2427 5 2428
refl 3524
law 7117
subst 7115 3094 2833 7116 7118
subst 7098 6571 7095 7114 7119
subst 7097 3524 7095 7120 7118
+ 128 13
+ 259 2929
= 7123 1
+ 5 3105
= 7125 8
refl 6987
law 7127
subst 7126 3094 2833 7116 7128
spec 2440 1 2441
spec 6104 5 7130
subst 7124 6987 7095 7129 7131
= 7085 2425
refl 3506
law 7134
subst 7133 8 13 4997 7135
subst 7086 7122 7095 7132 7136
subst 7086 7095 3524 7121 7137
subst 7087 3094 113 7094 7138
subst 7086 114 17 6633 7139
mp 7083 7084 7140
intro 7141
mp 4109 920 7142
intro 7143
gen 7144
mp 117 920 7145
intro 7146
dne 7147
mp 3026 920 7148
intro 7149
gen 7150
mp 117 920 7151
intro 7152
dne 7153
intro 7154
intro 7155
gen 7156
gen 7157
gen 7158
mp 127 7082 7159
intro 7160
= 3323 1
spec 107 0 920
= 2264 1
subst 7164 5 1 920 3326
mp 7162 7163 7165
intro 7166
intro 7167
gen 7168
gen 7169
mp 112 7161 7170
intro 7171
= 6112 194
spec 101 51 920
= 1 6
subst 7175 194 217 6132 6305
subst 6117 217 194 7176 6114
mp 7173 7174 7177
intro 7178
gen 7179
mp 104 7172 7180
intro 7181
spec 96 1 920
mp 3 7183 3902
intro 7184
gen 7185
mp 99 7182 7186
intro 7187
= 1491 1
spec 91 0 920
mp 7189 7190 6122
intro 7191
gen 7192
mp 94 7188 7193
intro 7194
* 1 0
= 7196 0
spec 86 0 920
mul0 1
law 7199
mp 7197 7198 7200
intro 7201
gen 7202
mp 89 7195 7203
intro 7204
spec 81 51 920
spec 53 1 920
mp 53 7206 7207
intro 7208
gen 7209
mp 84 7205 7210
intro 7211
* 624 5
= 7213 1
* 1 18
* 5 624
= 7216 1
+ 3410 61
+ 6610 6650
= 7219 1
+ 67 61
+ 149 6650
= 7222 3682
spec 63 1 920
spec 62 5 7224
refl 7221
law 7226
subst 7223 61 56 7225 7227
+ 1 6650
= 7219 7229
spec 62 17 7224
refl 7218
law 7232
subst 7230 3410 67 7231 7233
subst 7220 7221 74 7228 7234
* 5 114
+ 6610 56
= 7236 7237
spec 71 1 920
spec 70 17 7239
spec 7238 5 7240
subst 7217 7218 74 7235 7241
* 624 1
* 1 624
= 7243 7244
spec 63 18 920
spec 7245 1 7246
subst 7214 7215 74 7242 7247
gen 7248
gen 7249
gen 7250
mp 78 7212 7251
intro 7252
* 17 6328
* 17 194
+ 66 7255
= 7254 7256
imp 69 7257
all 7258
* 5 1491
+ 56 1481
= 7260 7261
ind 69
* 17 3323
= 7264 1
= 66 1
+ 56 0
+ 66 0
= 7268 342
= 1 1485
refl 1481
law 7271
subst 7270 1481 0 1494 7272
refl 7267
law 7274
subst 7269 0 1481 7273 7275
= 1 7268
add0 56
law 7278
subst 7277 7267 56 7279 7275
subst 7266 7267 7261 7276 7280
= 7264 67
refl 7260
law 7283
subst 7282 1491 1 6122 7284
subst 7265 56 7261 7281 7285
mp 7262 7263 7286
* 113 6342
= 7288 1
* 17 9
s 18
* 113 7291
= 7292 1
+ 65 17
* 113 18
+ 7295 113
= 7296 1
+ 68 17
+ 478 149
+ 7299 113
= 7300 1
+ 67 17
+ 66 7302
+ 149 113
+ 478 7304
= 7305 479
* 113 6
= 1 7307
mulS 17 1
law 7309
refl 7255
law 7311
subst 7308 7255 7302 7310 7312
refl 7303
law 7314
subst 7306 7302 7255 7313 7315
+ 7299 1
+ 478 3682
= 7317 7318
+ 3948 1
+ 536 8
= 7320 7321
all 7322
spec 23 66 920
spec 7323 67 7324
spec 7319 17 7325
subst 7301 7303 7256 7316 7326
= 7296 2482
refl 7294
law 7329
subst 7328 65 68 920 7330
subst 7297 7298 7256 7327 7331
mulS 17 8
law 7333
subst 7293 7294 7256 7332 7334
= 7288 363
addS 5 1
law 7337
refl 7254
law 7339
subst 7336 6328 9 7338 7340
subst 7289 7290 7256 7335 7341
intro 7342
gen 7343
mp 7259 7287 7344
gen 7345
gen 7346
mp 72 7253 7347
intro 7348
* 5 194
* 194 5
= 7350 7351
imp 62 7352
all 7353
= 7196 48
ind 62
= 1481 1
subst 5905 48 0 2268 5907
subst 7357 0 48 7358 7200
mp 7355 7356 7359
* 17 6
= 7361 1
+ 56 5
+ 66 17
= 7364 1
+ 61 5
* 6 17
= 1 7367
spec 59 1 920
spec 58 5 7369
refl 7351
law 7371
subst 7368 7351 7366 7370 7372
= 7364 42
refl 7363
law 7375
subst 7374 56 61 920 7376
subst 7365 7366 7351 7373 7377
mulS 5 1
law 7379
subst 7362 7363 7351 7378 7380
intro 7381
gen 7382
mp 7354 7360 7383
gen 7384
mp 64 7349 7385
intro 7386
* 6 194
+ 7350 194
= 7388 7389
imp 58 7390
all 7391
+ 7196 0
= 5577 7393
ind 58
= 5581 1
= 1 1482
add0 7196
law 7398
refl 7393
law 7400
subst 7397 7393 7196 7399 7401
= 1 1481
refl 7196
law 7404
subst 7403 7196 0 7200 7405
subst 1707 7196 7393 7402 7406
subst 7396 0 7393 7407 5585
mp 7394 7395 7408
* 169 6
= 7410 1
+ 4142 169
= 7412 1
+ 57 6
+ 66 5
+ 7415 169
= 7416 1
+ 57 5
s 7418
+ 7415 17
s 7420
= 7421 1
+ 7363 1
s 7423
+ 7364 5
s 7425
= 7426 1
+ 7363 194
+ 7364 6
= 7429 6330
= 1 7361
refl 7350
law 7432
subst 7431 7350 7363 7380 7433
refl 7428
law 7435
subst 7430 7363 7350 7434 7436
= 1 7429
addS 7363 1
law 7439
subst 7438 7428 7424 7440 7436
subst 7427 7428 7389 7437 7441
= 7421 194
+ 7415 1
+ 342 5
= 7444 7445
+ 3900 1
+ 479 5
= 7447 7448
all 7449
spec 29 56 920
spec 7450 1 7451
spec 7446 5 7452
refl 7419
law 7454
subst 7443 7418 7423 7453 7455
subst 7422 7424 7389 7442 7456
addS 57 5
law 7458
subst 7417 7419 7389 7457 7459
= 7412 6334
subst 7461 55 57 920 5716
subst 7413 7414 7389 7460 7462
mulS 6 1
law 7464
subst 7411 5714 7389 7463 7465
intro 7466
gen 7467
mp 7392 7409 7468
gen 7469
mp 60 7387 7470
intro 7471
= 6000 1
+ 7196 1
+ 1481 5
= 7475 1
= 7475 13
refl 7474
law 7478
subst 7477 7196 0 7200 7479
subst 7476 2 1 3902 7480
mulS 1 0
law 7482
subst 7473 7474 1 7481 7483
gen 7484
mp 54 7472 7485
intro 7486
* 0 194
= 7488 0
imp 49 7489
all 7490
* 0 0
= 7492 0
ind 49
mul0 0
law 7495
mp 7493 7494 7496
* 0 6
= 7498 1
+ 48 0
+ 703 0
= 7501 1
add0 48
law 7503
subst 7502 48 0 920 7504
mulS 0 1
law 7506
subst 7499 7500 0 7505 7507
intro 7508
gen 7509
mp 7491 7497 7510
mp 50 7487 7511
intro 7512
= 114 25
imp 7514 1522
= 129 8
imp 7516 1601
all 7517
spec 40 17 920
spec 7518 5 7519
spec 7515 1 7520
= 651 1
spec 14 5 6113
subst 7522 13 8 7523 920
subst 3205 42 8 7524 2485
mp 36 7521 7525
intro 7526
gen 7527
gen 7528
gen 7529
mp 47 7513 7530
intro 7531
+ 17 194
= 7533 6328
imp 7534 37
imp 38 7535
all 7536
= 3323 1491
imp 7538 105
ind 38
subst 7164 1491 1 6122 920
subst 552 3323 1 7541 3329
intro 7542
mp 7539 7540 7543
= 6423 9
inj 25 8
law 7546
+ 113 6
= 7548 1
subst 7549 6328 9 7338 920
= 1 7548
addS 17 1
law 7552
refl 7533
law 7554
subst 7551 7533 6423 7553 7555
subst 6426 7533 9 7550 7556
mp 7545 7547 7557
mp 36 920 7558
intro 7559
intro 7560
gen 7561
mp 7537 7544 7562
gen 7563
gen 7564
mp 41 7532 7565
intro 7566
+ 113 18
= 7568 1
+ 624 5
= 7570 1
+ 2929 1
+ 17 114
= 641 7573
spec 6550 17 6551
spec 7574 1 7575
= 7570 13
refl 19
law 7578
subst 7577 18 2929 2943 7579
subst 7571 7572 31 7576 7580
= 1 7570
+ 624 1
+ 113 25
= 7583 7584
spec 3526 5 3527
spec 7585 1 7586
subst 7582 19 20 7587 7579
subst 7569 19 31 7581 7588
gen 7589
gen 7590
gen 7591
mp 35 7567 7592
intro 7593
+ 17 13
+ 136 17
= 1 7596
spec 3526 1 3527
spec 6549 5 7598
refl 26
law 7600
subst 7597 26 7595 7599 7601
= 7568 114
refl 20
law 7604
subst 7603 8 13 4997 7605
subst 7569 7595 26 7602 7606
subst 7571 20 26 7607 7587
gen 7608
gen 7609
gen 7610
mp 30 7594 7611
intro 7612
+ 18 194
+ 17 6328
= 7614 7615
imp 21 7616
all 7617
+ 8 0
+ 5 1491
= 7619 7620
ind 21
+ 18 0
= 7623 1
= 18 25
= 1 3323
refl 1491
law 7627
subst 7626 1491 1 6122 7628
subst 7625 1 1491 7629 3331
add0 8
law 7631
subst 7624 8 7620 7630 7632
mp 7621 7622 7633
+ 624 6
= 7635 1
s 19
s 7570
= 7638 1
s 20
s 7568
= 7641 1
+ 17 9
+ 113 7291
= 7644 114
= 1 6342
subst 7646 6328 9 7338 6400
refl 7643
law 7648
subst 7645 9 6328 7647 7649
= 1 7644
addS 17 8
law 7652
subst 7651 7643 7640 7653 7649
subst 7642 7643 7615 7650 7654
= 7638 194
refl 7637
law 7657
subst 7656 19 20 920 7658
subst 7639 7640 7615 7655 7659
addS 18 1
law 7661
subst 7636 7637 7615 7660 7662
intro 7663
gen 7664
mp 7618 7634 7665
gen 7666
gen 7667
mp 24 7613 7668
intro 7669
+ 194 5
= 6328 7671
imp 14 7672
all 7673
= 1491 2
ind 14
= 1 5032
refl 2
law 7678
subst 7677 2 1 3902 7679
subst 7162 1 2 7680 6122
mp 7675 7676 7681
= 7291 1
s 13
+ 6 17
= 1 7685
spec 11 1 920
spec 10 5 7687
refl 7671
law 7689
subst 7686 7671 7684 7688 7690
= 7291 194
refl 9
law 7693
subst 7692 8 13 920 7694
subst 7683 7684 7671 7691 7695
subst 6343 9 7671 7696 7338
intro 7697
gen 7698
mp 7674 7682 7699
gen 7700
mp 16 7670 7701
intro 7702
+ 6 194
s 6328
= 7704 7705
imp 10 7706
all 7707
+ 194 0
= 7709 6118
ind 10
+ 6 0
= 7712 1
subst 6283 1 1491 7629 6305
add0 194
law 7715
subst 7713 194 6118 7714 7716
mp 7710 7711 7717
+ 169 6
= 7719 1
s 7
s 6344
= 7722 1
s 9
s 7291
= 7725 194
refl 7724
law 7727
subst 7726 9 6328 7647 7728
= 7722 194
refl 7721
law 7731
subst 7730 7 9 920 7732
subst 7723 7724 7705 7729 7733
addS 6 1
law 7735
subst 7720 7721 7705 7734 7736
intro 7737
gen 7738
mp 7708 7718 7739
gen 7740
mp 12 7703 7741
intro 7742
+ 0 194
= 7744 194
imp 3 7745
all 7746
= 1488 0
ind 3
mp 7748 7749 1490
+ 0 6
= 7751 1
s 2
s 5032
= 7754 194
refl 7753
law 7756
subst 7755 2 1 920 7757
addS 0 1
law 7759
subst 7752 7753 194 7758 7760
intro 7761
gen 7762
mp 7747 7750 7763
mp 4 7743 7764"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → (n2 = 0))) → (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (n2 = n0)))))) :=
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
